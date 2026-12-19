use crate::avm2::activation::Activation;
use crate::avm2::error::{Error, make_error_1107};
use crate::avm2::metadata::Metadata;
use crate::avm2::method::Method;
use crate::avm2::object::{ClassObject, FunctionObject};
use crate::avm2::property::{Property, PropertyClass};
use crate::avm2::property_map::PropertyMap;
use crate::avm2::scope::ScopeChain;
use crate::avm2::traits::{Trait, TraitKind};
use crate::avm2::value::{Value, ValueKey};
use crate::avm2::{Class, Multiname, Namespace, QName};
use crate::context::UpdateContext;
use crate::string::{AvmString, StringContext};
use gc_arena::barrier::{field, unlock};
use gc_arena::lock::Lock;
use gc_arena::{Collect, Gc, Mutation};
use std::collections::HashMap;

#[derive(Collect, Clone, Copy)]
#[collect(no_drop)]
pub struct VTable<'gc>(Gc<'gc, VTableData<'gc>>);

#[derive(Collect, Default)]
#[collect(no_drop)]
struct VTableData<'gc> {
    parent: Option<VTable<'gc>>,

    slot_offset: usize,

    method_offset: usize,

    scope: Option<ScopeChain<'gc>>,

    protected_namespace: Option<Namespace<'gc>>,

    resolved_traits: PropertyMap<'gc, Property>,

    /// Use hashmaps for the metadata tables because metadata will rarely be present on traits
    slot_metadata_table: HashMap<usize, Box<[Metadata<'gc>]>>,

    disp_metadata_table: HashMap<usize, Box<[Metadata<'gc>]>>,

    /// slot_table is indexed by `slot_id - slot_offset`
    slot_table: Box<[SlotInfo<'gc>]>,

    /// method_table is indexed by `disp_id - method_offset`
    method_table: Box<[ClassBoundMethod<'gc>]>,
}

impl PartialEq for VTable<'_> {
    fn eq(&self, other: &Self) -> bool {
        Gc::ptr_eq(self.0, other.0)
    }
}

#[derive(Collect, Clone)]
#[collect(no_drop)]
pub struct SlotInfo<'gc> {
    property_class: Lock<PropertyClass<'gc>>,
    pub default_value: Value<'gc>,
}

// TODO: it would be nice to remove the Option-ness from `scope` field for this
// to be more intuitive and cheaper
#[derive(Collect, Clone)]
#[collect(no_drop)]
pub struct ClassBoundMethod<'gc> {
    pub super_class_obj: Option<ClassObject<'gc>>,
    scope: Lock<Option<ScopeChain<'gc>>>,
    pub method: Method<'gc>,
}

impl<'gc> ClassBoundMethod<'gc> {
    pub fn scope(&self) -> ScopeChain<'gc> {
        self.scope.get().expect("Scope should exists here")
    }
}

impl<'gc> VTable<'gc> {
    pub fn empty(mc: &Mutation<'gc>) -> Self {
        VTable(Gc::new(mc, VTableData::default()))
    }

    fn has_super_protected_traits(
        defining_class_def: Class<'gc>,
        superclass_vtable: Self,
    ) -> bool {
        if let Some(protected_namespace) = defining_class_def.protected_namespace()
            && let Some(super_protected_namespace) = superclass_vtable.0.protected_namespace
            && !protected_namespace.exact_version_match(super_protected_namespace)
        {
            let mut cur = Some(superclass_vtable);
            while let Some(vt) = cur {
                if vt
                    .0
                    .resolved_traits
                    .iter()
                    .any(|(_, ns, _)| ns.exact_version_match(super_protected_namespace))
                {
                    return true;
                }
                cur = vt.0.parent;
            }
        }
        false
    }

    fn can_share_superclass_vtable(
        defining_class_def: Class<'gc>,
        superclass_vtable: Self,
        check_interfaces: bool,
    ) -> bool {
        if !defining_class_def.traits().is_empty() {
            return false;
        }
        if check_interfaces && !defining_class_def.all_interfaces().is_empty() {
            return false;
        }
        !Self::has_super_protected_traits(defining_class_def, superclass_vtable)
    }

    fn can_use_incremental_vtable(
        defining_class_def: Class<'gc>,
        superclass_vtable: Self,
        check_interfaces: bool,
    ) -> bool {
        if check_interfaces && !defining_class_def.all_interfaces().is_empty() {
            return false;
        }
        if Self::has_super_protected_traits(defining_class_def, superclass_vtable) {
            return false;
        }
        // Only use incremental mode if none of this class's traits override or extend
        // an existing trait in the superclass chain.
        for trait_data in defining_class_def.traits() {
            if superclass_vtable.get_qname_trait(trait_data.name()).is_some() {
                return false;
            }
        }
        true
    }

    fn get_qname_trait(self, name: QName<'gc>) -> Option<Property> {
        let mut cur = Some(self);
        while let Some(vt) = cur {
            if let Some(prop) = vt.0.resolved_traits.get(name) {
                return Some(*prop);
            }
            cur = vt.0.parent;
        }
        None
    }

    fn method_count(self) -> usize {
        self.0.method_offset + self.0.method_table.len()
    }

    fn flatten_into(
        self,
        resolved_traits: &mut PropertyMap<'gc, Property>,
        slot_metadata_table: &mut HashMap<usize, Box<[Metadata<'gc>]>>,
        disp_metadata_table: &mut HashMap<usize, Box<[Metadata<'gc>]>>,
        slot_table: &mut Vec<SlotInfo<'gc>>,
        method_table: &mut Vec<ClassBoundMethod<'gc>>,
    ) {
        let mut chain = Vec::new();
        let mut cur = Some(self);
        while let Some(vt) = cur {
            chain.push(vt);
            cur = vt.0.parent;
        }
        chain.reverse();
        for vt in chain {
            for (local_name, ns, prop) in vt.0.resolved_traits.iter() {
                resolved_traits.insert(QName::new(ns, local_name), *prop);
            }
            for (k, v) in &vt.0.slot_metadata_table {
                slot_metadata_table.insert(*k, v.clone());
            }
            for (k, v) in &vt.0.disp_metadata_table {
                disp_metadata_table.insert(*k, v.clone());
            }
            slot_table.extend_from_slice(&vt.0.slot_table);
            method_table.extend_from_slice(&vt.0.method_table);
        }
    }

    /// Builds a new vtable by calculating the flattened list of instance traits
    /// that this class maintains.
    pub fn new(
        defining_class_def: Class<'gc>,
        super_class_obj: Option<ClassObject<'gc>>,
        scope: Option<ScopeChain<'gc>>,
        superclass_vtable: Option<Self>,
        mc: &Mutation<'gc>,
    ) -> Result<Self, VTableInitError> {
        if let Some(super_vt) = superclass_vtable
            && Self::can_share_superclass_vtable(defining_class_def, super_vt, false)
        {
            return Ok(super_vt);
        }

        let incremental = superclass_vtable
            .is_some_and(|svt| Self::can_use_incremental_vtable(defining_class_def, svt, false));
        let this = Self::init_vtable(
            defining_class_def,
            super_class_obj,
            scope,
            superclass_vtable,
            incremental,
        )?;
        Ok(VTable(Gc::new(mc, this)))
    }

    /// Like `VTable::new`, but also copies properties from the defining class' interfaces.
    pub fn new_with_interface_properties(
        defining_class_def: Class<'gc>,
        super_class_obj: Option<ClassObject<'gc>>,
        scope: Option<ScopeChain<'gc>>,
        superclass_vtable: Option<Self>,
        context: &UpdateContext<'gc>,
    ) -> Result<Self, VTableInitError> {
        if let Some(super_vt) = superclass_vtable
            && Self::can_share_superclass_vtable(defining_class_def, super_vt, true)
        {
            return Ok(super_vt);
        }

        let incremental = superclass_vtable
            .is_some_and(|svt| Self::can_use_incremental_vtable(defining_class_def, svt, true));
        let mut this = Self::init_vtable(
            defining_class_def,
            super_class_obj,
            scope,
            superclass_vtable,
            incremental,
        )?;
        if !incremental {
            Self::copy_interface_properties(&mut this, defining_class_def, context);
        }

        Ok(VTable(Gc::new(context.gc(), this)))
    }

    pub fn iter_resolved_traits(self) -> Vec<(AvmString<'gc>, Namespace<'gc>, Property)> {
        if self.0.parent.is_none() {
            return self
                .0
                .resolved_traits
                .iter()
                .map(|(n, ns, p)| (n, ns, *p))
                .collect();
        }
        let mut chain = Vec::new();
        let mut cur = Some(self);
        while let Some(vt) = cur {
            chain.push(vt);
            cur = vt.0.parent;
        }
        chain.reverse();
        let mut out = Vec::new();
        for vt in chain {
            for (n, ns, p) in vt.0.resolved_traits.iter() {
                out.push((n, ns, *p));
            }
        }
        out
    }

    pub fn init_slots(self) -> Box<[Lock<Value<'gc>>]> {
        let total = self.slot_count();
        if total == 0 {
            return Box::new([]);
        }
        if self.0.parent.is_none() {
            return self
                .0
                .slot_table
                .iter()
                .map(|slot_info| Lock::new(slot_info.default_value))
                .collect::<Box<_>>();
        }
        let mut chain = Vec::new();
        let mut cur = Some(self);
        while let Some(vt) = cur {
            chain.push(vt);
            cur = vt.0.parent;
        }
        chain.reverse();
        let mut slots = Vec::with_capacity(total);
        for vt in chain {
            for slot_info in vt.0.slot_table.iter() {
                slots.push(Lock::new(slot_info.default_value));
            }
        }
        slots.into_boxed_slice()
    }

    pub fn get_metadata_for_slot(self, slot_id: usize) -> Option<&'gc [Metadata<'gc>]> {
        let mut cur = Some(self);
        while let Some(vt) = cur {
            if let Some(meta) = Gc::as_ref(vt.0).slot_metadata_table.get(&slot_id) {
                return Some(&**meta);
            }
            if slot_id >= vt.0.slot_offset {
                return None;
            }
            cur = vt.0.parent;
        }
        None
    }

    pub fn get_metadata_for_disp(self, disp_id: usize) -> Option<&'gc [Metadata<'gc>]> {
        let mut cur = Some(self);
        while let Some(vt) = cur {
            if let Some(meta) = Gc::as_ref(vt.0).disp_metadata_table.get(&disp_id) {
                return Some(&**meta);
            }
            if disp_id >= vt.0.method_offset {
                return None;
            }
            cur = vt.0.parent;
        }
        None
    }

    fn find_slot_owner(self, slot_id: usize) -> Option<(VTable<'gc>, usize)> {
        let mut cur = Some(self);
        while let Some(vt) = cur {
            if slot_id >= vt.0.slot_offset {
                let local = slot_id - vt.0.slot_offset;
                if local < vt.0.slot_table.len() {
                    return Some((vt, local));
                }
                return None;
            }
            cur = vt.0.parent;
        }
        None
    }

    pub fn slot_class_name(
        self,
        context: &mut StringContext<'gc>,
        slot_id: usize,
    ) -> AvmString<'gc> {
        let (vt, local) = self.find_slot_owner(slot_id).expect("Invalid slot ID");
        vt.0.slot_table[local]
            .property_class
            .get()
            .get_name(context)
    }

    pub fn get_trait(self, name: &Multiname<'gc>) -> Option<Property> {
        if name.is_attribute() {
            return None;
        }

        let mut cur = Some(self);
        while let Some(vt) = cur {
            if let Some(prop) = vt.0.resolved_traits.get_for_multiname(name) {
                return Some(*prop);
            }
            cur = vt.0.parent;
        }
        None
    }

    /// Coerces `value` to the type of the slot with id `slot_id`
    pub fn coerce_trait_value(
        self,
        slot_id: usize,
        value: Value<'gc>,
        activation: &mut Activation<'_, 'gc>,
    ) -> Result<Value<'gc>, Error<'gc>> {
        let (vt, local) = self.find_slot_owner(slot_id).expect("Invalid slot ID");
        let mut slot_class = vt.0.slot_table[local].property_class.get();

        let (value, changed) = slot_class.coerce(activation, value)?;

        // Calling coerce modified `PropertyClass` to cache the class lookup,
        // so store the new value back in the vtable.
        if changed {
            vt.set_local_slot_class(activation.gc(), local, slot_class);
        }
        Ok(value)
    }

    pub fn has_trait(self, name: &Multiname<'gc>) -> bool {
        self.get_trait(name).is_some()
    }

    pub fn get_method(self, disp_id: usize) -> Option<Method<'gc>> {
        self.get_full_method(disp_id).map(|x| x.method)
    }

    pub fn get_full_method(self, disp_id: usize) -> Option<&'gc ClassBoundMethod<'gc>> {
        let mut cur = Some(self);
        while let Some(vt) = cur {
            if disp_id >= vt.0.method_offset {
                let local = disp_id - vt.0.method_offset;
                return Gc::as_ref(vt.0).method_table.get(local);
            }
            cur = vt.0.parent;
        }
        None
    }

    pub fn slot_count(self) -> usize {
        self.0.slot_offset + self.0.slot_table.len()
    }

    pub fn slot_class(self, slot_id: usize) -> Option<PropertyClass<'gc>> {
        let (vt, local) = self.find_slot_owner(slot_id)?;
        Some(vt.0.slot_table[local].property_class.get())
    }

    fn set_local_slot_class(self, mc: &Mutation<'gc>, local: usize, value: PropertyClass<'gc>) {
        let slots = field!(Gc::write(mc, self.0), VTableData, slot_table).as_deref();
        let slot = &slots[local];
        let slot = unlock!(slot, SlotInfo, property_class);

        slot.set(value);
    }

    pub fn set_slot_class(self, mc: &Mutation<'gc>, slot_id: usize, value: PropertyClass<'gc>) {
        let (vt, local) = self.find_slot_owner(slot_id).expect("Invalid slot ID");
        vt.set_local_slot_class(mc, local, value);
    }

    pub fn replace_scopes_with(self, mc: &Mutation<'gc>, new_scope: ScopeChain<'gc>) {
        let methods = field!(Gc::write(mc, self.0), VTableData, method_table).as_deref();
        for i in 0..methods.len() {
            unlock!(&methods[i], ClassBoundMethod, scope).set(Some(new_scope));
        }
    }

    fn init_vtable(
        defining_class_def: Class<'gc>,
        super_class_obj: Option<ClassObject<'gc>>,
        scope: Option<ScopeChain<'gc>>,
        superclass_vtable: Option<Self>,
        incremental: bool,
    ) -> Result<VTableData<'gc>, VTableInitError> {
        // Let's talk about slot_ids and disp_ids.
        // Specification is one thing, but reality is another.

        // disp_id in FP:
        // It appears that FP completely ignores it and assigns values on its own.
        // Any attempt to use `callmethod` opcode to observe the disp_id fails
        // with VerifyError.
        //
        // disp_id in Ruffle:
        // Let's just do the same. We could go the easy way and always-increment,
        // but reusing same disp_id for overriding virtual methods is a nice idea,
        // both for space savings and lets us still use call_method() internally
        // for virtual dispatch when it's safe to do so.
        // And let's error on every `callmethod` opcode and hope it never ever happens.

        // slot_id in FP:
        // It's a bit more complex here.
        //
        // If class and superclass come from the same ABC (constant pool) or superclass has no slots,
        // then slot_ids are respected; conflicts result in VerifyError.
        // You are only allowed to call `getslot` on the object if calling method,
        // callee's class and all subclasses come from the same ABC (constant pool).
        // (or class has no slots, but then `getslot` fails verification anyway as it's out-of-range)
        //
        // If class and superclass come from different ABC (constant pool) and superclass has slots,
        // then subclass's slot_ids are ignored and assigned automatically.
        // ignored, as in: even if trait's slot_id conflicts, it's not verified at all.
        //
        // In practice, this all means that compiler is allowed to use `getslot`
        // or affect/observe slots in any other way only on classes
        // it had 100% control over slot layout of, on the entire class hierarchy.
        //
        // (*in particular, trying to use `getslot` in script initializer
        //   on class defined in same script also throws VerifyError;
        //   not sure why it's treated as "different constant pool")

        // slot_id in Ruffle:
        // Currently we don't really have ability to "compare abc between
        // methods/activations/traits/etc", so let's do something simpler.
        // We try to respect slot_id whenever possible, but if a conflict arises,
        // let's just auto-assign a higher one.
        // The logic is that if we ever see a conflict, either it's a class that
        // wouldn't have passed verification in the first place, or trying to observe
        // such slot with `getslot` wouldn't have passed verification in the first place.
        // So such SWFs shouldn't be encountered in the wild.
        //
        // Worst-case is that someone can hand-craft such an SWF specifically for Ruffle
        // and be able to access private class members with `getslot/setslot,
        // so long-term it's still something we should verify.
        // (and it's far from the only verification check we lack anyway)

        let mut resolved_traits = PropertyMap::new();
        let mut slot_metadata_table = HashMap::new();
        let mut disp_metadata_table = HashMap::new();
        let mut slot_table = Vec::new();
        let mut method_table = Vec::new();

        // Subclasses cannot "override" slots in superclasses, so we only
        // maintain the list of slots that were declared by the subclass. At the
        // end of this method, we will append this list to `slot_table`.
        let mut new_slots = Vec::new();
        let mut first_slot_offset = 0;
        let mut method_offset = 0;
        let mut parent = None;
        let mut force_auto_assign_slots = false;

        if let Some(superclass_vtable) = superclass_vtable {
            first_slot_offset = superclass_vtable.slot_count();

            if incremental {
                parent = Some(superclass_vtable);
                method_offset = superclass_vtable.method_count();
            } else {
                superclass_vtable.flatten_into(
                    &mut resolved_traits,
                    &mut slot_metadata_table,
                    &mut disp_metadata_table,
                    &mut slot_table,
                    &mut method_table,
                );

                if let Some(protected_namespace) = defining_class_def.protected_namespace()
                    && let Some(super_protected_namespace) = superclass_vtable.0.protected_namespace
                {
                    // Copy all protected traits from superclass
                    // but with this class's protected namespace
                    for (local_name, ns, prop) in superclass_vtable.iter_resolved_traits() {
                        if ns.exact_version_match(super_protected_namespace) {
                            let new_name = QName::new(protected_namespace, local_name);
                            resolved_traits.insert(new_name, prop);
                        }
                    }
                }
            }
        }

        if let Some(defining_tunit) = defining_class_def.translation_unit() {
            let mut current_super_class = defining_class_def.super_class();
            while let Some(super_class) = current_super_class {
                if let Some(super_tunit) = super_class.translation_unit()
                    && !defining_tunit.same_abc(super_tunit)
                    && super_class.vtable().slot_count() != 0
                {
                    // If the superclass of this class comes from a
                    // different ABC, and it has a non-zero slot count,
                    // the slots for this vtable are auto-assigned.
                    force_auto_assign_slots = true;
                    break;
                }
                current_super_class = super_class.super_class();
            }
        }

        for trait_data in defining_class_def.traits() {
            match trait_data.kind() {
                TraitKind::Method { method, .. } => {
                    let entry = ClassBoundMethod {
                        super_class_obj,
                        scope: Lock::new(scope),
                        method: *method,
                    };
                    match resolved_traits.get(trait_data.name()) {
                        Some(Property::Method { disp_id, .. }) => {
                            if let Some(metadata) = trait_data.metadata() {
                                disp_metadata_table.insert(*disp_id, metadata);
                            }

                            method_table[*disp_id] = entry;
                        }
                        // note: ideally overwriting other property types
                        // should be a VerifyError
                        None => {
                            let disp_id = method_offset + method_table.len();
                            method_table.push(entry);
                            resolved_traits
                                .insert(trait_data.name(), Property::new_method(disp_id));

                            if let Some(metadata) = trait_data.metadata() {
                                disp_metadata_table.insert(disp_id, metadata);
                            }
                        }
                        _ => unreachable!(
                            "`Class::validate_class` ensures overridden trait is correct"
                        ),
                    }
                }
                TraitKind::Getter { method, .. } => {
                    let entry = ClassBoundMethod {
                        super_class_obj,
                        scope: Lock::new(scope),
                        method: *method,
                    };
                    match resolved_traits.get_mut(trait_data.name()) {
                        Some(Property::Virtual {
                            get: Some(disp_id), ..
                        }) => {
                            if let Some(metadata) = trait_data.metadata() {
                                disp_metadata_table.insert(*disp_id, metadata);
                            }

                            method_table[*disp_id] = entry;
                        }
                        Some(Property::Virtual { get, .. }) => {
                            let disp_id = method_offset + method_table.len();
                            *get = Some(disp_id);
                            method_table.push(entry);

                            if let Some(metadata) = trait_data.metadata() {
                                disp_metadata_table.insert(disp_id, metadata);
                            }
                        }
                        None => {
                            let disp_id = method_offset + method_table.len();
                            method_table.push(entry);
                            resolved_traits
                                .insert(trait_data.name(), Property::new_getter(disp_id));

                            if let Some(metadata) = trait_data.metadata() {
                                disp_metadata_table.insert(disp_id, metadata);
                            }
                        }
                        _ => unreachable!(
                            "`Class::validate_class` ensures overridden trait is correct"
                        ),
                    }
                }
                TraitKind::Setter { method, .. } => {
                    let entry = ClassBoundMethod {
                        super_class_obj,
                        scope: Lock::new(scope),
                        method: *method,
                    };
                    match resolved_traits.get_mut(trait_data.name()) {
                        Some(Property::Virtual {
                            set: Some(disp_id), ..
                        }) => {
                            if let Some(metadata) = trait_data.metadata() {
                                disp_metadata_table.insert(*disp_id, metadata);
                            }

                            method_table[*disp_id] = entry;
                        }
                        Some(Property::Virtual { set, .. }) => {
                            let disp_id = method_offset + method_table.len();
                            method_table.push(entry);
                            *set = Some(disp_id);

                            if let Some(metadata) = trait_data.metadata() {
                                disp_metadata_table.insert(disp_id, metadata);
                            }
                        }
                        None => {
                            let disp_id = method_offset + method_table.len();
                            method_table.push(entry);
                            resolved_traits
                                .insert(trait_data.name(), Property::new_setter(disp_id));

                            if let Some(metadata) = trait_data.metadata() {
                                disp_metadata_table.insert(disp_id, metadata);
                            }
                        }
                        _ => unreachable!(
                            "`Class::validate_class` ensures overridden trait is correct"
                        ),
                    }
                }
                TraitKind::Slot { slot_id, .. }
                | TraitKind::Const { slot_id, .. }
                | TraitKind::Class { slot_id, .. } => {
                    let slot_id = *slot_id;

                    let default_value = trait_to_default_value(trait_data);

                    let prop_class = match trait_data.kind() {
                        TraitKind::Slot { slot_type, .. } | TraitKind::Const { slot_type, .. } => {
                            *slot_type
                        }
                        TraitKind::Class { class, .. } => PropertyClass::Class(
                            class.c_class().expect("Trait should hold an i_class"),
                        ),
                        _ => unreachable!(),
                    };

                    let slot_info = SlotInfo {
                        property_class: Lock::new(prop_class),
                        default_value,
                    };

                    let new_slot_id = if slot_id == 0 || force_auto_assign_slots {
                        new_slots.push(Some(slot_info));
                        new_slots.len() - 1
                    } else {
                        // it's non-zero, so let's turn it from 1-based to 0-based.
                        let slot_id = slot_id - 1;
                        if slot_id < first_slot_offset {
                            // Conflict: subclass attempted to use slot id of
                            // slot in superclass
                            return Err(VTableInitError::SlotConflict);
                        }

                        // now make the slot id relative to the start of this
                        // subclass's slots
                        let slot_id = slot_id - first_slot_offset;

                        if let Some(Some(_)) = new_slots.get(slot_id) {
                            // Conflict: subclass attempted to use slot id that
                            // it already used
                            return Err(VTableInitError::SlotConflict);
                        } else {
                            if slot_id >= new_slots.len() {
                                new_slots.resize(slot_id + 1, None);
                            }
                            new_slots[slot_id] = Some(slot_info);

                            slot_id
                        }
                    };

                    // Convert new_slot_id to an absolute slot id
                    let new_slot_id = new_slot_id + first_slot_offset;

                    if let Some(metadata) = trait_data.metadata() {
                        slot_metadata_table.insert(new_slot_id, metadata);
                    }

                    let property = match trait_data.kind() {
                        TraitKind::Slot { .. } => Property::new_slot(new_slot_id),
                        TraitKind::Const { .. } | TraitKind::Class { .. } => {
                            Property::new_const_slot(new_slot_id)
                        }
                        _ => unreachable!(),
                    };

                    resolved_traits.insert(trait_data.name(), property);
                }
            }
        }

        // Append the new slots to the slot table now.
        for slot in new_slots {
            if let Some(slot) = slot {
                slot_table.push(slot);
            } else {
                // Gaps in the slot numbering are filled with a default
                // `*`-typed slot, matching avmplus behavior.
                slot_table.push(SlotInfo {
                    property_class: Lock::new(PropertyClass::Any),
                    default_value: Value::Undefined,
                });
            }
        }

        Ok(VTableData {
            parent,
            slot_offset: if incremental { first_slot_offset } else { 0 },
            method_offset,
            scope,
            protected_namespace: defining_class_def.protected_namespace(),
            resolved_traits,
            slot_metadata_table,
            disp_metadata_table,
            slot_table: slot_table.into_boxed_slice(),
            method_table: method_table.into_boxed_slice(),
        })
    }

    fn copy_interface_properties(
        this: &mut VTableData<'gc>,
        class: Class<'gc>,
        context: &UpdateContext<'gc>,
    ) {
        // FIXME - we should only be copying properties for newly-implemented
        // interfaces (i.e. those that were not already implemented by the superclass)
        // Otherwise, our behavior diverges from Flash Player in certain cases.
        // See the ignored test 'tests/tests/swfs/avm2/weird_superinterface_properties/'
        let internal_ns = context.avm2.namespaces.public_vm_internal();
        for interface in class.all_interfaces() {
            for interface_trait in interface.traits() {
                let interface_name = interface_trait.name();
                if !interface_name.namespace().is_public_unnamed() {
                    let public_name = QName::new(internal_ns, interface_name.local_name());
                    if let Some(prop) = this.resolved_traits.get(public_name).copied() {
                        this.resolved_traits.insert(interface_name, prop);
                    }
                }
            }
        }
    }

    /// Retrieve a bound instance method suitable for use as a value.
    ///
    /// This returns the bound `FunctionObject` itself. If a bound method for
    /// the given receiver and method has already been created, this method
    /// will return the existing one instead of creating a new one.
    ///
    /// It is the caller's responsibility to ensure that the `receiver` passed
    /// to this method is not Value::Null or Value::Undefined.
    pub fn get_or_init_bound_method(
        self,
        context: &mut UpdateContext<'gc>,
        receiver: Value<'gc>,
        disp_id: usize,
    ) -> FunctionObject<'gc> {
        let full_method = self.get_full_method(disp_id).expect("Valid disp id passed");

        let mut bound_methods = full_method.method.bound_methods(context.gc());
        let entry = bound_methods.entry(ValueKey(receiver)).or_insert_with(|| {
            FunctionObject::from_method(
                context,
                full_method.method,
                full_method.scope(),
                Some(receiver),
                full_method.super_class_obj,
            )
        });

        *entry
    }

    pub fn public_properties(self) -> impl Iterator<Item = (AvmString<'gc>, Property)> {
        self.iter_resolved_traits()
            .into_iter()
            .filter(|(_, ns, _)| ns.is_public_unnamed())
            .map(|(name, _, prop)| (name, prop))
    }
}

#[derive(Debug)]
pub enum VTableInitError {
    SlotConflict,
}

impl VTableInitError {
    pub fn into_avm<'gc>(self, activation: &mut Activation<'_, 'gc>) -> Error<'gc> {
        match self {
            VTableInitError::SlotConflict => make_error_1107(activation),
        }
    }
}

fn trait_to_default_value<'gc>(trait_data: &Trait<'gc>) -> Value<'gc> {
    match trait_data.kind() {
        TraitKind::Slot { default_value, .. } => *default_value,
        TraitKind::Const { default_value, .. } => *default_value,
        TraitKind::Class { .. } => Value::Null,
        _ => unreachable!(),
    }
}
