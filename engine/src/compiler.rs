use crate::{
    ComparisonExpr, CompiledExpr, CompiledValueExpr, ContextFamily, ExecutionContextFamily, Expr,
    FunctionCallArgExpr, FunctionCallExpr, IndexExpr, LogicalExpr, ValueExpr,
};

/// Compiles filter ASTs into expressions for a selected context family.
///
/// [`Self::ContextFamily`] connects this compiler to an [`crate::ExecutionContextReader`]
/// implementation for every request-data lifetime. Custom hooks must return
/// expressions parameterized by the same context family as the compiler.
///
/// Compilers using [`crate::ExecutionContext`] select `ExecutionContextFamily<UserData>`.
/// Application contexts supply their own [`ContextFamily`] implementation; see
/// that trait's example for compiling once and evaluating borrowed requests.
pub trait Compiler: Sized {
    /// Identifies the runtime context accepted by expressions from this compiler.
    ///
    /// This associated type is a compile-time marker, not a context instance.
    /// Its [`ContextFamily::UserData`] determines the available user data.
    type ContextFamily: ContextFamily;

    /// Compiles a [`Expr`] node into a [`CompiledExpr`] (boxed closure).
    #[inline]
    fn compile_expr(&mut self, node: impl Expr) -> CompiledExpr<Self::ContextFamily> {
        node.compile_with_compiler(self)
    }

    /// Compiles a [`LogicalExpr`] node into a [`CompiledExpr`] (boxed closure).
    #[inline]
    fn compile_logical_expr(&mut self, node: LogicalExpr) -> CompiledExpr<Self::ContextFamily> {
        self.compile_expr(node)
    }

    /// Compiles a [`ComparisonExpr`] node into a [`CompiledExpr`] (boxed closure).
    #[inline]
    fn compile_comparison_expr(
        &mut self,
        node: ComparisonExpr,
    ) -> CompiledExpr<Self::ContextFamily> {
        self.compile_expr(node)
    }

    /// Compiles a [`ValueExpr`] node into a [`CompiledValueExpr`] (boxed closure).
    #[inline]
    fn compile_value_expr(
        &mut self,
        node: impl ValueExpr,
    ) -> CompiledValueExpr<Self::ContextFamily> {
        node.compile_with_compiler(self)
    }

    /// Compiles a [`FunctionCallExpr`] node into a [`CompiledValueExpr`] (boxed closure).
    #[inline]
    fn compile_function_call_expr(
        &mut self,
        node: FunctionCallExpr,
    ) -> CompiledValueExpr<Self::ContextFamily> {
        self.compile_value_expr(node)
    }

    /// Compiles a [`FunctionCallArgExpr`] node into a [`CompiledValueExpr`] (boxed closure).
    #[inline]
    fn compile_function_call_arg_expr(
        &mut self,
        node: FunctionCallArgExpr,
    ) -> CompiledValueExpr<Self::ContextFamily> {
        self.compile_value_expr(node)
    }

    /// Compiles a [`IndexExpr`] node into a [`CompiledValueExpr`] (boxed closure).
    #[inline]
    fn compile_index_expr(&mut self, node: IndexExpr) -> CompiledValueExpr<Self::ContextFamily> {
        self.compile_value_expr(node)
    }
}

/// Compiles expressions using Wirefilter's standard evaluation behavior.
///
/// `F` implements [`ContextFamily`] and determines both the context and user-data
/// types. The default `ExecutionContextFamily<()>` uses [`crate::ExecutionContext`]. Use
/// [`Self::new_with_context`] with an explicit marker to target an application
/// context; the [`ContextFamily`] documentation contains a complete example.
pub struct DefaultCompiler<F: ContextFamily = ExecutionContextFamily<()>> {
    _marker: std::marker::PhantomData<fn() -> F>,
}

impl<F: ContextFamily> Copy for DefaultCompiler<F> {}

impl<F: ContextFamily> Clone for DefaultCompiler<F> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<F: ContextFamily> std::fmt::Debug for DefaultCompiler<F> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DefaultCompiler").finish_non_exhaustive()
    }
}

impl<F: ContextFamily> Default for DefaultCompiler<F> {
    #[inline]
    fn default() -> Self {
        Self {
            _marker: std::marker::PhantomData,
        }
    }
}

impl<U: 'static> DefaultCompiler<ExecutionContextFamily<U>> {
    /// Creates a compiler for [`crate::ExecutionContext`].
    #[inline]
    pub fn new() -> Self {
        Self::default()
    }
}

impl<F: ContextFamily> DefaultCompiler<F> {
    /// Creates a compiler for an application-defined context type.
    #[inline]
    pub fn new_with_context() -> Self {
        Self::default()
    }
}

impl<F: ContextFamily> Compiler for DefaultCompiler<F> {
    type ContextFamily = F;
}

#[cfg(test)]
mod tests {
    use super::DefaultCompiler;
    use crate::ExecutionContext;

    #[test]
    fn test_default_compiler_infers_stored_context() {
        let scheme = Scheme! { port: Int }.build();
        let mut compiler = DefaultCompiler::new();
        let filter = scheme
            .parse("port == 443")
            .unwrap()
            .compile_with_compiler(&mut compiler);
        let mut context = ExecutionContext::new_with(&scheme, || ());
        context.set_field_value_from_name("port", 443i64).unwrap();
        assert_eq!(filter.execute(&context), Ok(true));
    }
}
