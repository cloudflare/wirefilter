use crate::{Compare, ContextFamily, LhsValue};
use memchr::memmem::{Finder, FinderBuilder};
use sliceslice::MemchrSearcher;

pub struct EmptySearcher;

impl<F: ContextFamily> Compare<F> for EmptySearcher {
    #[inline]
    fn compare<'ctx, 'data>(&self, _: &LhsValue<'ctx>, _: &'ctx F::Context<'data>) -> bool {
        true
    }
}

pub struct MemmemSearcher(Finder<'static>);

impl MemmemSearcher {
    #[inline]
    pub fn new(needle: Box<[u8]>) -> Self {
        Self(FinderBuilder::new().build_forward_owned(needle))
    }
}

impl<F: ContextFamily> Compare<F> for MemmemSearcher {
    #[inline]
    fn compare<'ctx, 'data>(&self, value: &LhsValue<'ctx>, _: &'ctx F::Context<'data>) -> bool {
        self.0
            .find(match value {
                LhsValue::Bytes(bytes) => bytes,
                _ => unreachable!(),
            })
            .is_some()
    }
}

impl<F: ContextFamily> Compare<F> for MemchrSearcher {
    #[inline]
    fn compare<'ctx, 'data>(&self, value: &LhsValue<'ctx>, _: &'ctx F::Context<'data>) -> bool {
        self.search_in(match value {
            LhsValue::Bytes(bytes) => bytes,
            _ => unreachable!(),
        })
    }
}
