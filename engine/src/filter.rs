//! Each AST expression node gets compiled into a CompiledExpr or a CompiledValueExpr.
//! Therefore, Filter essentially is a public API facade for a tree of Compiled(Value)Exprs.
//! When filter gets executed it calls `execute` method on its root expression which then
//! under the hood propagates field values to its leaves by recursively calling
//! their `execute` methods and aggregating results into a single boolean value
//! as recursion unwinds.

use crate::lhs_types::TypedArray;
use crate::scheme::{Scheme, SchemeMismatchError};
use crate::types::{LhsValue, Type};
use crate::variables::VariableScheme;
use crate::{ContextFamily, ExecutionContextFamily, ExecutionContextReader};
use std::fmt;

type BoxedClosureToOneBool<F> = Box<
    dyn for<'ctx, 'data> Fn(&'ctx <F as ContextFamily>::Context<'data>) -> bool
        + Sync
        + Send
        + 'static,
>;

/// Boxed closure for [`crate::Expr`] AST node that evaluates to a simple [`bool`].
pub struct CompiledOneExpr<F: ContextFamily = ExecutionContextFamily<()>>(BoxedClosureToOneBool<F>);

impl<F: ContextFamily> fmt::Debug for CompiledOneExpr<F> {
    fn fmt(&self, fmt: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt.debug_tuple("CompiledOneExpr")
            .field(&((&*self.0) as *const _))
            .finish()
    }
}

impl<F: ContextFamily> CompiledOneExpr<F> {
    /// Creates a compiled expression IR from a generic closure.
    pub fn new(
        closure: impl for<'ctx, 'data> Fn(&'ctx F::Context<'data>) -> bool + Sync + Send + 'static,
    ) -> Self {
        CompiledOneExpr(Box::new(closure))
    }

    /// Executes the closure against a provided context with values.
    pub fn execute<'ctx, 'data>(&self, ctx: &'ctx F::Context<'data>) -> bool {
        self.0(ctx)
    }

    /// Extracts the underlying boxed closure.
    pub fn into_boxed_closure(self) -> BoxedClosureToOneBool<F> {
        self.0
    }
}

pub(crate) type CompiledVecExprResult = TypedArray<'static, bool>;

type BoxedClosureToVecBool<F> = Box<
    dyn for<'ctx, 'data> Fn(&'ctx <F as ContextFamily>::Context<'data>) -> CompiledVecExprResult
        + Sync
        + Send
        + 'static,
>;

/// Boxed closure for [`crate::Expr`] AST node that evaluates to a list of [`bool`].
pub struct CompiledVecExpr<F: ContextFamily = ExecutionContextFamily<()>>(BoxedClosureToVecBool<F>);

impl<F: ContextFamily> fmt::Debug for CompiledVecExpr<F> {
    fn fmt(&self, fmt: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt.debug_tuple("CompiledVecExpr")
            .field(&((&*self.0) as *const _))
            .finish()
    }
}

impl<F: ContextFamily> CompiledVecExpr<F> {
    /// Creates a compiled expression IR from a generic closure.
    pub fn new(
        closure: impl for<'ctx, 'data> Fn(&'ctx F::Context<'data>) -> CompiledVecExprResult
        + Sync
        + Send
        + 'static,
    ) -> Self {
        CompiledVecExpr(Box::new(closure))
    }

    /// Executes the closure against a provided context with values.
    pub fn execute<'ctx, 'data>(&self, ctx: &'ctx F::Context<'data>) -> CompiledVecExprResult {
        self.0(ctx)
    }

    /// Extracts the underlying boxed closure.
    pub fn into_boxed_closure(self) -> BoxedClosureToVecBool<F> {
        self.0
    }
}

/// Enum of boxed closure for [`crate::Expr`] AST nodes.
pub enum CompiledExpr<F: ContextFamily = ExecutionContextFamily<()>> {
    /// Variant for [`crate::Expr`] AST node that evaluates to a simple [`bool`].
    One(CompiledOneExpr<F>),
    /// Variant for [`crate::Expr`] AST node that evaluates to a list of [`bool`].
    Vec(CompiledVecExpr<F>),
}

impl<F: ContextFamily> fmt::Debug for CompiledExpr<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::One(expr) => f.debug_tuple("One").field(expr).finish(),
            Self::Vec(expr) => f.debug_tuple("Vec").field(expr).finish(),
        }
    }
}

impl<F: ContextFamily> CompiledExpr<F> {
    #[cfg(test)]
    pub(crate) fn execute_one<'ctx, 'data>(&self, ctx: &'ctx F::Context<'data>) -> bool {
        match self {
            CompiledExpr::One(one) => one.execute(ctx),
            CompiledExpr::Vec(_) => unreachable!(),
        }
    }

    #[cfg(test)]
    pub(crate) fn execute_vec<'ctx, 'data>(
        &self,
        ctx: &'ctx F::Context<'data>,
    ) -> CompiledVecExprResult {
        match self {
            CompiledExpr::One(_) => unreachable!(),
            CompiledExpr::Vec(vec) => vec.execute(ctx),
        }
    }
}

pub type CompiledValueResult<'a> = Result<LhsValue<'a>, Type>;

impl<'a> From<LhsValue<'a>> for CompiledValueResult<'a> {
    fn from(value: LhsValue<'a>) -> Self {
        Ok(value)
    }
}

impl From<Type> for CompiledValueResult<'_> {
    fn from(ty: Type) -> Self {
        Err(ty)
    }
}

type BoxedClosureToValue<F> = Box<
    dyn for<'ctx, 'data> Fn(&'ctx <F as ContextFamily>::Context<'data>) -> CompiledValueResult<'ctx>
        + Sync
        + Send
        + 'static,
>;

/// Boxed closure for [`crate::ValueExpr`] AST node that evaluates to an [`LhsValue`].
pub struct CompiledValueExpr<F: ContextFamily = ExecutionContextFamily<()>>(BoxedClosureToValue<F>);

impl<F: ContextFamily> fmt::Debug for CompiledValueExpr<F> {
    fn fmt(&self, fmt: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt.debug_tuple("CompiledValueExpr")
            .field(&((&*self.0) as *const _))
            .finish()
    }
}

impl<F: ContextFamily> CompiledValueExpr<F> {
    /// Creates a compiled expression IR from a generic closure.
    pub fn new(
        closure: impl for<'ctx, 'data> Fn(&'ctx F::Context<'data>) -> CompiledValueResult<'ctx>
        + Sync
        + Send
        + 'static,
    ) -> Self {
        CompiledValueExpr(Box::new(closure))
    }

    /// Executes the closure against a provided context with values.
    pub fn execute<'ctx, 'data>(&self, ctx: &'ctx F::Context<'data>) -> CompiledValueResult<'ctx> {
        self.0(ctx)
    }

    /// Extracts the underlying boxed closure.
    pub fn into_boxed_closure(self) -> BoxedClosureToValue<F> {
        self.0
    }
}

/// An IR for a compiled filter expression.
///
/// Currently it works by creating and combining boxed untyped closures and
/// performing indirect calls between them, which is fairly cheap, but,
/// surely, not as fast as an inline code with real JIT compilers.
///
/// On the other hand, it's much less risky than allocating, trusting and
/// executing code at runtime, because all the code being executed is
/// already statically generated and verified by the Rust compiler and only the
/// data differs. For the same reason, our "compilation" times are much better
/// than with a full JIT compiler as well.
///
/// In the future the underlying representation might change, but for now it
/// provides the best trade-off between safety and performance of compilation
/// and execution.
pub struct Filter<F: ContextFamily = ExecutionContextFamily<()>> {
    root_expr: CompiledOneExpr<F>,
    scheme: Scheme,
    variable_scheme: Option<VariableScheme>,
}

#[inline]
fn schemes_match<C: ExecutionContextReader>(
    scheme: &Scheme,
    variable_scheme: Option<&VariableScheme>,
    ctx: &C,
) -> bool {
    ctx.scheme() == scheme && ctx.variable_scheme() == variable_scheme
}

impl<F: ContextFamily> std::fmt::Debug for Filter<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Filter")
            .field("root", &self.root_expr)
            .field("scheme", &self.scheme)
            .field("variable_scheme", &self.variable_scheme)
            .finish()
    }
}

impl<F: ContextFamily> Filter<F> {
    /// Creates a compiled expression IR from a generic closure.
    pub(crate) fn new(
        root_expr: CompiledOneExpr<F>,
        scheme: Scheme,
        variable_scheme: Option<VariableScheme>,
    ) -> Self {
        Filter {
            root_expr,
            scheme,
            variable_scheme,
        }
    }

    /// Returns the variable scheme registered when the filter was parsed, if any.
    #[inline]
    pub fn variable_scheme(&self) -> Option<&VariableScheme> {
        self.variable_scheme.as_ref()
    }

    /// Executes a compiled filter expression against a provided context with values.
    /// Requires the context to have the same variable scheme. An unassigned
    /// variable panics only if the expression reads it.
    pub fn execute<'ctx, 'data>(
        &self,
        ctx: &'ctx F::Context<'data>,
    ) -> Result<bool, SchemeMismatchError> {
        if !schemes_match(&self.scheme, self.variable_scheme.as_ref(), ctx) {
            Err(SchemeMismatchError)
        } else {
            Ok(self.root_expr.execute(ctx))
        }
    }
}

/// An IR for a compiled value expression.
pub struct FilterValue<F: ContextFamily = ExecutionContextFamily<()>> {
    root_expr: CompiledValueExpr<F>,
    scheme: Scheme,
    variable_scheme: Option<VariableScheme>,
}

impl<F: ContextFamily> FilterValue<F> {
    /// Creates a compiled expression IR from a generic closure.
    pub(crate) fn new(
        root_expr: CompiledValueExpr<F>,
        scheme: Scheme,
        variable_scheme: Option<VariableScheme>,
    ) -> Self {
        FilterValue {
            root_expr,
            scheme,
            variable_scheme,
        }
    }

    /// Returns the variable scheme registered when the value was parsed, if any.
    #[inline]
    pub fn variable_scheme(&self) -> Option<&VariableScheme> {
        self.variable_scheme.as_ref()
    }

    /// Executes a compiled value expression against a provided context with values.
    /// Requires the context to have the same variable scheme. An unassigned
    /// variable panics only if the expression reads it.
    pub fn execute<'ctx, 'data>(
        &self,
        ctx: &'ctx F::Context<'data>,
    ) -> Result<Result<LhsValue<'ctx>, Type>, SchemeMismatchError> {
        if !schemes_match(&self.scheme, self.variable_scheme.as_ref(), ctx) {
            Err(SchemeMismatchError)
        } else {
            Ok(self.root_expr.execute(ctx))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{ExecutionContextFamily, Filter, SchemeMismatchError};
    use crate::execution_context::ExecutionContext;

    #[test]
    fn test_scheme_mismatch() {
        let scheme1 = Scheme! { foo: Int }.build();
        let scheme2 = Scheme! { foo: Int, bar: Int }.build();
        let filter = scheme1.parse("foo == 42").unwrap().compile();
        let ctx = ExecutionContext::new(&scheme2);

        assert_eq!(filter.execute(&ctx), Err(SchemeMismatchError));
    }

    #[test]
    #[should_panic(expected = "Field foo was registered as mandatory but not given a value")]
    fn test_unset_mandatory_field() {
        let scheme = Scheme! { foo: Int }.build();
        let filter = scheme.parse("foo == 42").unwrap().compile();
        let ctx = ExecutionContext::new(&scheme);

        assert_eq!(ctx.get_field_value(scheme.get_field("foo").unwrap()), None);
        let _ = filter.execute(&ctx);
    }

    #[test]
    fn test_invariant_borrowed_context_can_reset_after_evaluation() {
        use crate::{
            Bytes, ContextFamily, DefaultCompiler, ExecutionContextReader, FieldRef, LhsValue,
            ListMatcher, ListRef, Scheme,
        };
        use std::sync::OnceLock;

        struct RequestContext<'data> {
            scheme: &'data Scheme,
            input: &'data [u8],
            value: OnceLock<LhsValue<'data>>,
        }

        impl<'data> RequestContext<'data> {
            fn reset(&mut self, input: &'data [u8]) {
                assert!(self.value.take().is_some());
                self.input = input;
            }
        }

        impl ExecutionContextReader for RequestContext<'_> {
            type UserData = ();

            fn scheme(&self) -> &Scheme {
                self.scheme
            }

            fn get_field_value(&self, field: FieldRef<'_>) -> Option<&LhsValue<'_>> {
                assert_eq!(field.scheme(), self.scheme);
                assert_eq!(field.name(), "payload");
                Some(self.value.get_or_init(|| self.input.into()))
            }

            fn get_list_matcher(&self, _: ListRef<'_>) -> &dyn ListMatcher {
                unreachable!("this scheme has no registered lists")
            }

            fn get_user_data(&self) -> &() {
                &()
            }
        }

        struct RequestContextFamily;

        impl ContextFamily for RequestContextFamily {
            type Context<'data> = RequestContext<'data>;
            type UserData = ();
        }

        let scheme = Scheme! { payload: Bytes }.build();
        let mut compiler = DefaultCompiler::<RequestContextFamily>::new_with_context();
        let filter = scheme
            .parse(r#"payload == "first""#)
            .unwrap()
            .compile_with_compiler(&mut compiler);
        let value_filter = scheme
            .parse_value("payload")
            .unwrap()
            .compile_with_compiler(&mut compiler);

        let first = Box::<str>::from("first");
        let second = Box::<str>::from("second");
        let mut ctx = RequestContext {
            scheme: &scheme,
            input: first.as_bytes(),
            value: OnceLock::new(),
        };
        {
            assert_eq!(filter.execute(&ctx), Ok(true));
            let result = value_filter.execute(&ctx).unwrap().unwrap();
            let LhsValue::Bytes(Bytes::Borrowed(bytes)) = result else {
                panic!("field extraction must preserve borrowed input bytes");
            };
            assert_eq!(bytes, first.as_bytes());
            assert_eq!(bytes.as_ptr(), first.as_bytes().as_ptr());
        }

        // OnceLock makes the request-data lifetime invariant. The evaluation
        // borrow must end before the request data does, allowing this reset.
        ctx.reset(second.as_bytes());
        assert!(ctx.value.get().is_none());
        {
            assert_eq!(filter.execute(&ctx), Ok(false));
            let result = value_filter.execute(&ctx).unwrap().unwrap();
            let LhsValue::Bytes(Bytes::Borrowed(bytes)) = result else {
                panic!("field extraction must preserve borrowed input bytes");
            };
            assert_eq!(bytes, second.as_bytes());
            assert_eq!(bytes.as_ptr(), second.as_bytes().as_ptr());
        }
        ctx.reset(first.as_bytes());
    }

    #[test]
    fn ensure_send_and_sync() {
        fn is_send<T: Send>() {}
        fn is_sync<T: Sync>() {}

        is_send::<Filter<ExecutionContextFamily<std::cell::Cell<usize>>>>();
        is_sync::<Filter<ExecutionContextFamily<std::cell::Cell<usize>>>>();
    }
}
