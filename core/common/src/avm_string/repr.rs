use gc_arena::{Collect, Gc};
use ruffle_wstr::{WStr, WString, panic_on_invalid_length, ptr as wptr, wstr_impl_traits};
use std::cell::Cell;
use std::ops::Deref;
use std::ptr::NonNull;

const INLINE_MAX_BYTES: usize = 20;

/// Internal representation of `AvmAtom`s and (owned) `AvmString`s.
///
/// Using this type directly is dangerous, as it can be used to violate
/// the interning invariants.
#[derive(Collect)]
#[collect(unsafe_drop)]
pub enum AvmStringRepr<'gc> {
    /// Short string stored inline (up to 20 Latin1 bytes or 10 UTF-16 code units).
    Inline {
        #[collect(require_static)]
        buf: [u16; INLINE_MAX_BYTES / 2],
        #[collect(require_static)]
        meta: wptr::WStrMetadata,
        #[collect(require_static)]
        interned: Cell<bool>,
    },
    Heap {
        #[collect(require_static)]
        ptr: NonNull<()>,

        // Length and is_wide bit.
        #[collect(require_static)]
        meta: wptr::WStrMetadata,

        // We abuse WStrMetadata to store capacity and is_interned bit.
        // If a string is Static or Dependent, the capacity should always be 0.
        capacity: Cell<wptr::WStrMetadata>,

        // If a string is Static or Dependent, this should always be 0.
        // If a string is Owned, this indicates used chars, including dependents.
        chars_used: Cell<u32>,

        // If Some, the string is Dependent. The owner is assumed to be non-dynamic.
        owner: Option<Gc<'gc, Self>>,
    },
}

impl<'gc> AvmStringRepr<'gc> {
    pub fn from_raw(s: WString, interned: bool) -> Self {
        let byte_len = s.len() * if s.is_wide() { 2 } else { 1 };
        if byte_len <= INLINE_MAX_BYTES {
            let mut buf = [0u16; INLINE_MAX_BYTES / 2];
            let meta = unsafe { wptr::WStrMetadata::new(s.len(), s.is_wide()) };
            if byte_len > 0 {
                let src = s.as_wstr() as *const WStr as *const () as *const u8;
                unsafe {
                    std::ptr::copy_nonoverlapping(src, buf.as_mut_ptr() as *mut u8, byte_len);
                }
            }
            return Self::Inline {
                buf,
                meta,
                interned: Cell::new(interned),
            };
        }

        let (ptr, meta, cap) = s.into_parts();
        let capacity = Cell::new(wptr::WStrMetadata::new32(cap, interned));
        Self::Heap {
            ptr,
            meta,
            capacity,
            chars_used: Cell::new(meta.len32()),
            owner: None,
        }
    }

    pub fn from_raw_static(s: &'static WStr, interned: bool) -> Self {
        // SAFETY: 'wstr' is a static WStr and doesn't require an owner to stay valid
        unsafe { Self::new_dependent_raw(None, s, interned) }
    }

    pub fn new_dependent(s: Gc<'gc, Self>, start: usize, end: usize) -> Self {
        let wstr = &s.as_ref()[start..end];
        let byte_len = wstr.len() * if wstr.is_wide() { 2 } else { 1 };
        if byte_len <= INLINE_MAX_BYTES {
            let mut buf = [0u16; INLINE_MAX_BYTES / 2];
            let meta = unsafe { wptr::WStrMetadata::new(wstr.len(), wstr.is_wide()) };
            if byte_len > 0 {
                let src = wstr as *const WStr as *const () as *const u8;
                unsafe {
                    std::ptr::copy_nonoverlapping(src, buf.as_mut_ptr() as *mut u8, byte_len);
                }
            }
            return Self::Inline {
                buf,
                meta,
                interned: Cell::new(false),
            };
        }

        let owner = Some(s.owner().unwrap_or(s));
        // Dependent strings are never interned
        let interned = false;
        // SAFETY: 'wstr' is a WStr pointing into 'owner'
        unsafe { Self::new_dependent_raw(owner, wstr, interned) }
    }

    unsafe fn new_dependent_raw(
        owner: Option<Gc<'gc, Self>>,
        wstr: &'gc WStr,
        interned: bool,
    ) -> Self {
        Self::Heap {
            owner,
            ptr: NonNull::from_ref(wstr).cast(),
            // SAFETY: `&WStr` references always have valid metadata
            meta: unsafe { wptr::WStrMetadata::of(wstr) },
            chars_used: Cell::new(0),
            capacity: Cell::new(wptr::WStrMetadata::new32(0, interned)),
        }
    }

    pub fn try_append_inline(left: Gc<'gc, Self>, right: &WStr) -> Option<Self> {
        if left.is_wide() != right.is_wide() {
            return None;
        }

        let char_size = if left.is_wide() { 2 } else { 1 };
        let new_len = left.len() + right.len();
        let new_byte_len = new_len * char_size;
        if new_byte_len <= INLINE_MAX_BYTES {
            let mut buf = [0u16; INLINE_MAX_BYTES / 2];
            let dst = buf.as_mut_ptr() as *mut u8;
            let left_bytes = left.len() * char_size;
            let right_bytes = right.len() * char_size;
            unsafe {
                if left_bytes > 0 {
                    let left_src = left.as_wstr() as *const WStr as *const () as *const u8;
                    std::ptr::copy_nonoverlapping(left_src, dst, left_bytes);
                }
                if right_bytes > 0 {
                    let right_src = right as *const WStr as *const () as *const u8;
                    std::ptr::copy_nonoverlapping(right_src, dst.add(left_bytes), right_bytes);
                }
            }
            return Some(Self::Inline {
                buf,
                meta: unsafe { wptr::WStrMetadata::new(new_len, left.is_wide()) },
                interned: Cell::new(false),
            });
        }

        let left_origin = left.owner().unwrap_or(left);
        let Self::Heap {
            ptr: origin_ptr,
            capacity: origin_cap,
            chars_used: origin_chars_used,
            ..
        } = &*left_origin
        else {
            return None;
        };
        let Self::Heap { ptr: left_ptr_nn, .. } = &*left else {
            return None;
        };

        unsafe {
            let left_origin_ptr = origin_ptr.as_ptr() as *const u8;
            let left_ptr = left_ptr_nn.as_ptr() as *const u8;

            let first_available =
                left_origin_ptr.add(char_size * origin_chars_used.get() as usize);
            let first_requested = left_ptr.add(char_size * left.len());

            let mut chars_available = 0;
            if std::ptr::eq(first_available, first_requested) {
                let left_capacity_end =
                    left_origin_ptr.add(char_size * origin_cap.get().len());
                chars_available =
                    ((left_capacity_end as usize) - (first_available as usize)) / char_size;
            }
            if chars_available >= right.len() {
                let first_available = first_available as *mut u8;
                let right_ptr = right as *const WStr as *const () as *const u8;
                std::ptr::copy_nonoverlapping(right_ptr, first_available, char_size * right.len());

                let new_chars_used: usize = origin_chars_used.get() as usize + right.len();
                if new_chars_used >= u32::MAX as usize {
                    panic_on_invalid_length(new_chars_used);
                }
                origin_chars_used.set(new_chars_used as u32);

                if new_len > WStr::MAX_LEN {
                    panic_on_invalid_length(new_len);
                }

                let new_wstr = wptr::from_raw_parts(
                    left_ptr as *const (),
                    wptr::WStrMetadata::new(new_len, left.is_wide()),
                );
                // Dependent strings are never interned.
                let ret = Self::new_dependent_raw(Some(left_origin), &*new_wstr, false);
                return Some(ret);
            }
        }

        None
    }

    #[inline]
    pub fn is_dependent(&self) -> bool {
        matches!(self, Self::Heap { owner: Some(_), .. })
    }

    #[inline]
    pub fn owner(&self) -> Option<Gc<'gc, Self>> {
        match self {
            Self::Inline { .. } => None,
            Self::Heap { owner, .. } => *owner,
        }
    }

    #[inline]
    pub fn as_wstr(&self) -> &WStr {
        match self {
            Self::Inline { buf, meta, .. } => unsafe {
                &*wptr::from_raw_parts(buf.as_ptr() as *const (), *meta)
            },
            Self::Heap { ptr, meta, .. } => unsafe {
                &*wptr::from_raw_parts(ptr.as_ptr(), *meta)
            },
        }
    }

    pub fn is_interned(&self) -> bool {
        match self {
            Self::Inline { interned, .. } => interned.get(),
            Self::Heap { capacity, .. } => capacity.get().is_wide(),
        }
    }

    pub(crate) fn mark_interned(&self) {
        if self.is_dependent() {
            panic!("bug: we interned a dependent string");
        }
        match self {
            Self::Inline { interned, .. } => interned.set(true),
            Self::Heap { capacity, .. } => {
                let cap = capacity.get();
                let new_cap = wptr::WStrMetadata::new32(cap.len32(), true);
                capacity.set(new_cap);
            }
        }
    }
}

impl Drop for AvmStringRepr<'_> {
    fn drop(&mut self) {
        if let Self::Heap {
            ptr,
            meta,
            capacity,
            owner,
            ..
        } = self
        {
            let cap = capacity.get().len32();
            if cap > 0 {
                debug_assert!(owner.is_none());
                let _ = unsafe { WString::from_parts(*ptr, *meta, cap) };
            }
        }
    }
}

impl Deref for AvmStringRepr<'_> {
    type Target = WStr;
    #[inline]
    fn deref(&self) -> &WStr {
        self.as_wstr()
    }
}

impl Default for AvmStringRepr<'_> {
    #[inline]
    fn default() -> Self {
        Self::from_raw(WString::new(), false)
    }
}

wstr_impl_traits!(impl['gc] for AvmStringRepr<'gc>);
