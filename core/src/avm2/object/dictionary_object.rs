//! Object representation for `flash.utils.Dictionary`

use crate::avm2::Error;
use crate::avm2::activation::Activation;
use crate::avm2::dynamic_map::DynamicKey;
use crate::avm2::object::script_object::ScriptObjectData;
use crate::avm2::object::{ClassObject, Object, TObject, WeakObject};
use crate::avm2::value::Value;
use crate::string::AvmString;
use core::fmt;
use fnv::FnvHashMap;
use gc_arena::barrier::unlock;
use gc_arena::lock::RefLock;
use gc_arena::{Collect, Gc, GcWeak, Mutation};
use ruffle_common::utils::HasPrefixField;
use std::cell::Cell;

const WEAK_ENUM_OFFSET: u32 = 1 << 30;

/// A class instance allocator that allocates Dictionary objects.
pub fn dictionary_allocator<'gc>(
    class: ClassObject<'gc>,
    activation: &mut Activation<'_, 'gc>,
) -> Result<Object<'gc>, Error<'gc>> {
    let base = ScriptObjectData::new(class);

    Ok(DictionaryObject(Gc::new(
        activation.gc(),
        DictionaryObjectData {
            base,
            weak_keys: Cell::new(false),
            weak_entries: RefLock::new(Vec::new()),
            weak_index: RefLock::new(FnvHashMap::default()),
            weak_inserts_since_prune: Cell::new(0),
        },
    ))
    .into())
}

/// An object that allows associations between objects and values.
///
/// This is implemented by way of "object space", parallel to the property
/// space that ordinary properties live in. This space has no namespaces, and
/// keys are objects instead of strings.
#[derive(Clone, Collect, Copy)]
#[collect(no_drop)]
pub struct DictionaryObject<'gc>(pub Gc<'gc, DictionaryObjectData<'gc>>);

#[derive(Clone, Collect, Copy, Debug)]
#[collect(no_drop)]
pub struct DictionaryObjectWeak<'gc>(pub GcWeak<'gc, DictionaryObjectData<'gc>>);

impl fmt::Debug for DictionaryObject<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DictionaryObject")
            .field("ptr", &Gc::as_ptr(self.0))
            .finish()
    }
}

#[derive(Collect, HasPrefixField)]
#[collect(no_drop)]
#[repr(C, align(8))]
pub struct DictionaryObjectData<'gc> {
    /// Base script object
    base: ScriptObjectData<'gc>,
    #[collect(require_static)]
    weak_keys: Cell<bool>,
    /// Slot list for weak object keys: `Option<(WeakObject, Value)>`.
    /// Using indexed slots keeps enumeration indices stable across removals.
    weak_entries: RefLock<Vec<Option<(WeakObject<'gc>, Value<'gc>)>>>,
    /// Maps `Object::as_ptr() as usize` -> slot index in `weak_entries`.
    #[collect(require_static)]
    weak_index: RefLock<FnvHashMap<usize, usize>>,
    #[collect(require_static)]
    weak_inserts_since_prune: Cell<u32>,
}

impl<'gc> DictionaryObject<'gc> {
    pub fn enable_weak_keys(self) {
        self.0.weak_keys.set(true);
    }

    pub fn is_weak_keys(self) -> bool {
        self.0.weak_keys.get()
    }

    fn prune_weak_entries(self, mc: &Mutation<'gc>) {
        let mut entries = unlock!(Gc::write(mc, self.0), DictionaryObjectData, weak_entries)
            .borrow_mut();
        let mut index = unlock!(Gc::write(mc, self.0), DictionaryObjectData, weak_index)
            .borrow_mut();

        for (slot_idx, slot) in entries.iter_mut().enumerate() {
            if let Some((weak, _)) = slot
                && weak.is_dropped()
            {
                let ptr = weak.as_ptr() as usize;
                if index.get(&ptr).copied() == Some(slot_idx) {
                    index.remove(&ptr);
                }
                *slot = None;
            }
        }

        while entries.last().is_some_and(|s| s.is_none()) {
            entries.pop();
        }
        self.0.weak_inserts_since_prune.set(0);
    }

    /// Retrieve a value in the dictionary's object space.
    pub fn get_property_by_object(self, name: Object<'gc>) -> Value<'gc> {
        if self.0.weak_keys.get() {
            let ptr = name.as_ptr() as usize;
            if let Some(&slot_idx) = self.0.weak_index.borrow().get(&ptr)
                && let Some(Some((weak, val))) = self.0.weak_entries.borrow().get(slot_idx)
                && !weak.is_dropped()
            {
                return *val;
            }
            return Value::Undefined;
        }

        self.base()
            .values()
            .as_deref()
            .and_then(|v| v.get(&DynamicKey::Object(name)))
            .map(|v| v.value)
            .unwrap_or(Value::Undefined)
    }

    /// Set a value in the dictionary's object space.
    pub fn set_property_by_object(self, name: Object<'gc>, value: Value<'gc>, mc: &Mutation<'gc>) {
        if self.0.weak_keys.get() {
            let inserts = self.0.weak_inserts_since_prune.get().wrapping_add(1);
            if inserts >= 64 {
                self.prune_weak_entries(mc);
            } else {
                self.0.weak_inserts_since_prune.set(inserts);
            }

            let ptr = name.as_ptr() as usize;
            let weak = name.downgrade();
            let mut entries = unlock!(Gc::write(mc, self.0), DictionaryObjectData, weak_entries)
                .borrow_mut();
            let mut index = unlock!(Gc::write(mc, self.0), DictionaryObjectData, weak_index)
                .borrow_mut();

            if let Some(&slot_idx) = index.get(&ptr) {
                if let Some(slot) = entries.get_mut(slot_idx) {
                    *slot = Some((weak, value));
                    return;
                }
            }

            let slot_idx = entries.len();
            entries.push(Some((weak, value)));
            index.insert(ptr, slot_idx);
            return;
        }

        self.base()
            .values_mut(mc)
            .insert(DynamicKey::Object(name), value);
    }

    /// Delete a value from the dictionary's object space.
    pub fn delete_property_by_object(self, name: Object<'gc>, mc: &Mutation<'gc>) {
        if self.0.weak_keys.get() {
            let ptr = name.as_ptr() as usize;
            let mut entries = unlock!(Gc::write(mc, self.0), DictionaryObjectData, weak_entries)
                .borrow_mut();
            let mut index = unlock!(Gc::write(mc, self.0), DictionaryObjectData, weak_index)
                .borrow_mut();
            if let Some(slot_idx) = index.remove(&ptr)
                && let Some(slot) = entries.get_mut(slot_idx)
            {
                *slot = None;
            }
            return;
        }

        if let Some(mut values) = self.base().values_mut_if_present(mc) {
            values.remove(&DynamicKey::Object(name));
        }
    }

    pub fn has_property_by_object(self, name: Object<'gc>) -> bool {
        if self.0.weak_keys.get() {
            let ptr = name.as_ptr() as usize;
            if let Some(&slot_idx) = self.0.weak_index.borrow().get(&ptr)
                && let Some(Some((weak, _))) = self.0.weak_entries.borrow().get(slot_idx)
            {
                return !weak.is_dropped();
            }
            return false;
        }

        self.base()
            .values()
            .as_deref()
            .is_some_and(|v| v.contains_key(&DynamicKey::Object(name)))
    }
}

impl<'gc> TObject<'gc> for DictionaryObject<'gc> {
    fn gc_base(&self) -> Gc<'gc, ScriptObjectData<'gc>> {
        HasPrefixField::as_prefix_gc(self.0)
    }

    // Calling `setPropertyIsEnumerable` on a `Dictionary` has no effect -
    // stringified properties are always enumerable.
    fn set_local_property_is_enumerable(
        &self,
        _mc: &Mutation<'gc>,
        _name: AvmString<'gc>,
        _is_enumerable: bool,
    ) {
    }

    fn get_next_enumerant(
        self,
        last_index: u32,
        _activation: &mut Activation<'_, 'gc>,
    ) -> Result<u32, Error<'gc>> {
        if !self.0.weak_keys.get() {
            return Ok(self.base().get_next_enumerant(last_index));
        }

        if last_index < WEAK_ENUM_OFFSET {
            let next_strong = self.base().get_next_enumerant(last_index);
            if next_strong != 0 {
                return Ok(next_strong);
            }
            // Transition to weak entries starting at slot 0
            let entries = self.0.weak_entries.borrow();
            for (i, slot) in entries.iter().enumerate() {
                if let Some((weak, _)) = slot
                    && !weak.is_dropped()
                {
                    return Ok(WEAK_ENUM_OFFSET + i as u32);
                }
            }
            Ok(0)
        } else {
            let start = (last_index - WEAK_ENUM_OFFSET) as usize + 1;
            let entries = self.0.weak_entries.borrow();
            for (i, slot) in entries.iter().enumerate().skip(start) {
                if let Some((weak, _)) = slot
                    && !weak.is_dropped()
                {
                    return Ok(WEAK_ENUM_OFFSET + i as u32);
                }
            }
            Ok(0)
        }
    }

    fn get_enumerant_name(
        self,
        index: u32,
        activation: &mut Activation<'_, 'gc>,
    ) -> Result<Value<'gc>, Error<'gc>> {
        if self.0.weak_keys.get() && index >= WEAK_ENUM_OFFSET {
            let slot_idx = (index - WEAK_ENUM_OFFSET) as usize;
            if let Some(Some((weak, _))) = self.0.weak_entries.borrow().get(slot_idx)
                && let Some(obj) = weak.upgrade(activation.gc())
            {
                return Ok(Value::Object(obj));
            }
            return Ok(Value::Undefined);
        }

        Ok(self.base().get_enumerant_name(index).unwrap_or(Value::Null))
    }

    fn get_enumerant_value(
        self,
        index: u32,
        _activation: &mut Activation<'_, 'gc>,
    ) -> Result<Value<'gc>, Error<'gc>> {
        if self.0.weak_keys.get() && index >= WEAK_ENUM_OFFSET {
            let slot_idx = (index - WEAK_ENUM_OFFSET) as usize;
            if let Some(Some((weak, val))) = self.0.weak_entries.borrow().get(slot_idx)
                && !weak.is_dropped()
            {
                return Ok(*val);
            }
            return Ok(Value::Undefined);
        }

        Ok(self
            .base()
            .values()
            .as_deref()
            .and_then(|v| v.value_at(index as usize))
            .copied()
            .unwrap_or(Value::Undefined))
    }
}
