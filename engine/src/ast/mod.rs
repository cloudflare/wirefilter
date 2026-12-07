pub mod field_expr;
pub mod function_expr;
pub mod index_expr;
pub mod logical_expr;
pub mod parse;
pub mod visitor;

use self::index_expr::IndexExpr;
use self::logical_expr::{LogicalExpr, QuantifierArgExpr, QuantifierOp};
use self::parse::FilterParser;
use self::visitor::{UsesListVisitor, UsesVisitor, Visitor, VisitorMut};
use crate::compiler::{Compiler, DefaultCompiler};
use crate::filter::{CompiledExpr, CompiledValueExpr, Filter, FilterValue};
use crate::lex::{LexErrorKind, LexResult, LexWith};
use crate::scheme::{Scheme, UnknownFieldError};
use crate::types::{GetType, LhsValue, Type, TypeMismatchError};
use crate::variables::VariableScheme;
use serde::Serialize;
use std::fmt::{self, Debug};

/// Trait used to represent node that evaluates to a [`bool`] (or a [`Vec<bool>`]).
pub trait Expr:
    Sized + Eq + Debug + for<'i, 'p, 's> LexWith<'i, &'p FilterParser<'s>> + Serialize
{
    /// Recursively visit all nodes in the AST using a [`Visitor`].
    fn walk<'a, V: Visitor<'a>>(&'a self, visitor: &mut V);
    /// Recursively visit all nodes in the AST using a [`VisitorMut`].
    fn walk_mut<'a, V: VisitorMut<'a>>(&'a mut self, visitor: &mut V);
    /// Compiles current node into a [`CompiledExpr`] using [`Compiler`].
    fn compile_with_compiler<C: Compiler>(self, compiler: &mut C)
    -> CompiledExpr<C::ContextFamily>;
    /// Compiles current node into a [`CompiledExpr`] using [`DefaultCompiler`].
    fn compile(self) -> CompiledExpr {
        let mut compiler = DefaultCompiler::new();
        self.compile_with_compiler(&mut compiler)
    }
}

/// Trait used to represent node that evaluates to an [`crate::LhsValue`].
pub trait ValueExpr:
    Sized + Eq + Debug + for<'i, 'p, 's> LexWith<'i, &'p FilterParser<'s>> + Serialize
{
    /// Recursively visit all nodes in the AST using a [`Visitor`].
    fn walk<'a, V: Visitor<'a>>(&'a self, visitor: &mut V);
    /// Recursively visit all nodes in the AST using a [`VisitorMut`].
    fn walk_mut<'a, V: VisitorMut<'a>>(&'a mut self, visitor: &mut V);
    /// Compiles current node into a [`CompiledValueExpr`] using [`Compiler`].
    fn compile_with_compiler<C: Compiler>(
        self,
        compiler: &mut C,
    ) -> CompiledValueExpr<C::ContextFamily>;
    /// Compiles current node into a [`CompiledValueExpr`] using [`DefaultCompiler`].
    fn compile(self) -> CompiledValueExpr {
        let mut compiler = DefaultCompiler::new();
        self.compile_with_compiler(&mut compiler)
    }
}

/// A parsed filter AST.
///
/// It's attached to its corresponding [`Scheme`](struct@Scheme) because all
/// parsed fields are represented as indices and are valid only when
/// [`crate::ExecutionContext`] is created from the same scheme.
#[derive(PartialEq, Eq, Serialize, Clone, Hash)]
#[serde(transparent)]
pub struct FilterAst {
    #[serde(skip)]
    scheme: Scheme,
    #[serde(skip)]
    variable_scheme: Option<VariableScheme>,
    op: LogicalExpr,
}

impl Debug for FilterAst {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.op.fmt(f)
    }
}

impl<'i, 's> LexWith<'i, &FilterParser<'s>> for FilterAst {
    fn lex_with(input: &'i str, parser: &FilterParser<'s>) -> LexResult<'i, Self> {
        let (op, input) = LogicalExpr::lex_with(input, parser)?;
        // LogicalExpr::lex_with can return an AST where the root is an
        // LogicalExpr::Combining of type [`Array(Bool)`].
        //
        // It must do this because we need to be able to use
        // LogicalExpr::Combining of type [`Array(Bool)`]
        // as arguments to functions, however it should not be valid as a
        // filter expression itself.
        //
        // Here we enforce the constraint that the root of the AST, a
        // LogicalExpr, must evaluate to type [`Bool`].
        let ty = op.get_type();
        match ty {
            Type::Bool => {
                let ast = FilterAst {
                    scheme: parser.scheme.clone(),
                    variable_scheme: parser.variables.clone(),
                    op,
                };
                Ok((ast, input))
            }
            _ => Err((
                LexErrorKind::TypeMismatch(TypeMismatchError {
                    expected: Type::Bool.into(),
                    actual: ty,
                }),
                input,
            )),
        }
    }
}

impl FilterAst {
    /// Returns the associated scheme.
    #[inline]
    pub fn scheme(&self) -> &Scheme {
        &self.scheme
    }

    /// Returns the variable scheme registered with the parser, if any.
    #[inline]
    pub fn variable_scheme(&self) -> Option<&VariableScheme> {
        self.variable_scheme.as_ref()
    }

    /// Returns the associated expression.
    #[inline]
    pub fn expression(&self) -> &LogicalExpr {
        &self.op
    }

    /// Recursively visit all nodes in the AST using a [`Visitor`].
    #[inline]
    pub fn walk<'a, V: Visitor<'a>>(&'a self, visitor: &mut V) {
        visitor.visit_logical_expr(&self.op)
    }

    /// Recursively visit all nodes in the AST using a [`VisitorMut`].
    #[inline]
    pub fn walk_mut<'a, V: VisitorMut<'a>>(&'a mut self, visitor: &mut V) {
        visitor.visit_logical_expr(&mut self.op)
    }

    /// Recursively checks whether a [`FilterAst`] uses a given field name.
    ///
    /// This is useful to lazily initialise expensive fields only if necessary.
    pub fn uses(&self, field_name: &str) -> Result<bool, UnknownFieldError> {
        self.scheme.get_field(field_name).map(|field| {
            let mut visitor = UsesVisitor::new(field);
            self.walk(&mut visitor);
            visitor.uses()
        })
    }

    /// Recursively checks whether a [`FilterAst`] uses a list.
    pub fn uses_list(&self, field_name: &str) -> Result<bool, UnknownFieldError> {
        self.scheme.get_field(field_name).map(|field| {
            let mut visitor = UsesListVisitor::new(field);
            self.walk(&mut visitor);
            visitor.uses()
        })
    }

    /// Compiles a [`FilterAst`] into a [`Filter`] using a specific [`Compiler`].
    pub fn compile_with_compiler<C: Compiler>(self, compiler: &mut C) -> Filter<C::ContextFamily> {
        match compiler.compile_logical_expr(self.op) {
            CompiledExpr::One(one) => Filter::new(one, self.scheme, self.variable_scheme),
            CompiledExpr::Vec(_) => unreachable!(),
        }
    }

    /// Compiles a [`FilterAst`] into a [`Filter`] using the [`DefaultCompiler`].
    pub fn compile(self) -> Filter {
        let mut compiler = DefaultCompiler::new();
        self.compile_with_compiler(&mut compiler)
    }
}

/// The root expression of a parsed value AST.
#[derive(PartialEq, Eq, Serialize, Clone, Hash)]
#[serde(untagged)]
pub enum FilterValueExpr {
    /// An indexed field or function-call expression.
    Index(IndexExpr),
    /// An `any(...)` or `all(...)` quantifier expression.
    Quantifier {
        /// The quantifier operator to apply.
        op: QuantifierOp,
        /// The boolean array expression to reduce.
        arg: Box<QuantifierArgExpr>,
    },
}

impl Debug for FilterValueExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Index(expr) => expr.fmt(f),
            Self::Quantifier { op, arg } => f
                .debug_struct("Quantifier")
                .field("op", op)
                .field("arg", arg)
                .finish(),
        }
    }
}

impl<'i, 's> LexWith<'i, &FilterParser<'s>> for FilterValueExpr {
    fn lex_with(input: &'i str, parser: &FilterParser<'s>) -> LexResult<'i, Self> {
        match IndexExpr::lex_with(input, parser) {
            Ok((expr, rest)) => Ok((FilterValueExpr::Index(expr), rest)),
            Err(index_err) => match LogicalExpr::lex_quantifier(input, parser) {
                Some(result) => {
                    result.map(|((op, arg), rest)| (FilterValueExpr::Quantifier { op, arg }, rest))
                }
                None => Err(index_err),
            },
        }
    }
}

impl ValueExpr for FilterValueExpr {
    fn walk<'a, V: Visitor<'a>>(&'a self, visitor: &mut V) {
        match self {
            Self::Index(expr) => visitor.visit_index_expr(expr),
            Self::Quantifier { arg, .. } => arg.walk(visitor),
        }
    }

    fn walk_mut<'a, V: VisitorMut<'a>>(&'a mut self, visitor: &mut V) {
        match self {
            Self::Index(expr) => visitor.visit_index_expr(expr),
            Self::Quantifier { arg, .. } => arg.walk_mut(visitor),
        }
    }

    fn compile_with_compiler<C: Compiler>(
        self,
        compiler: &mut C,
    ) -> CompiledValueExpr<C::ContextFamily> {
        match self {
            Self::Index(expr) => compiler.compile_index_expr(expr),
            Self::Quantifier { op, arg } => {
                match compiler.compile_logical_expr(LogicalExpr::Quantifier { op, arg }) {
                    CompiledExpr::One(expr) => {
                        CompiledValueExpr::new(move |ctx| LhsValue::from(expr.execute(ctx)).into())
                    }
                    CompiledExpr::Vec(_) => unreachable!(),
                }
            }
        }
    }
}

impl GetType for FilterValueExpr {
    fn get_type(&self) -> Type {
        match self {
            Self::Index(expr) => expr.get_type(),
            Self::Quantifier { .. } => Type::Bool,
        }
    }
}

/// A parsed value AST.
///
/// It's attached to its corresponding [`Scheme`](struct@Scheme) because all
/// parsed fields are represented as indices and are valid only when
/// [`crate::ExecutionContext`] is created from the same scheme.
#[derive(PartialEq, Eq, Serialize, Clone, Hash)]
#[serde(transparent)]
pub struct FilterValueAst {
    #[serde(skip)]
    scheme: Scheme,
    #[serde(skip)]
    variable_scheme: Option<VariableScheme>,
    op: FilterValueExpr,
}

impl Debug for FilterValueAst {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.op.fmt(f)
    }
}

impl<'i, 's> LexWith<'i, &FilterParser<'s>> for FilterValueAst {
    fn lex_with(input: &'i str, parser: &FilterParser<'s>) -> LexResult<'i, Self> {
        let (op, rest) = FilterValueExpr::lex_with(input.trim(), parser)?;
        if let FilterValueExpr::Index(expr) = &op
            && expr.map_each_count() > 0
        {
            Err((
                LexErrorKind::TypeMismatch(TypeMismatchError {
                    expected: expr.get_type().into(),
                    actual: expr.output_type(),
                }),
                input,
            ))
        } else {
            let ast = FilterValueAst {
                scheme: parser.scheme().clone(),
                variable_scheme: parser.variables.clone(),
                op,
            };
            Ok((ast, rest))
        }
    }
}

impl FilterValueAst {
    /// Returns the associated scheme.
    #[inline]
    pub fn scheme(&self) -> &Scheme {
        &self.scheme
    }

    /// Returns the variable scheme registered with the parser, if any.
    #[inline]
    pub fn variable_scheme(&self) -> Option<&VariableScheme> {
        self.variable_scheme.as_ref()
    }

    /// Returns the associated expression.
    #[inline]
    pub fn expression(&self) -> &FilterValueExpr {
        &self.op
    }

    /// Recursively visit all nodes in the AST using a [`Visitor`].
    #[inline]
    pub fn walk<'a, V: Visitor<'a>>(&'a self, visitor: &mut V) {
        visitor.visit_value_expr(&self.op)
    }

    /// Recursively visit all nodes in the AST using a [`VisitorMut`].
    #[inline]
    pub fn walk_mut<'a, V: VisitorMut<'a>>(&'a mut self, visitor: &mut V) {
        visitor.visit_value_expr(&mut self.op)
    }

    /// Recursively checks whether a [`FilterAst`] uses a given field name.
    ///
    /// This is useful to lazily initialise expensive fields only if necessary.
    pub fn uses(&self, field_name: &str) -> Result<bool, UnknownFieldError> {
        self.scheme.get_field(field_name).map(|field| {
            let mut visitor = UsesVisitor::new(field);
            self.walk(&mut visitor);
            visitor.uses()
        })
    }

    /// Recursively checks whether a [`FilterAst`] uses a list.
    pub fn uses_list(&self, field_name: &str) -> Result<bool, UnknownFieldError> {
        self.scheme.get_field(field_name).map(|field| {
            let mut visitor = UsesListVisitor::new(field);
            self.walk(&mut visitor);
            visitor.uses()
        })
    }

    /// Compiles a [`FilterValueAst`] into a [`FilterValue`] using a specific [`Compiler`].
    pub fn compile_with_compiler<C: Compiler>(
        self,
        compiler: &mut C,
    ) -> FilterValue<C::ContextFamily> {
        FilterValue::new(
            compiler.compile_value_expr(self.op),
            self.scheme,
            self.variable_scheme,
        )
    }

    /// Compiles a [`FilterValueAst`] into a [`FilterValue`] using the [`DefaultCompiler`].
    pub fn compile(self) -> FilterValue {
        let mut compiler = DefaultCompiler::new();
        self.compile_with_compiler(&mut compiler)
    }
}

impl GetType for FilterValueAst {
    #[inline]
    fn get_type(&self) -> Type {
        self.op.get_type()
    }
}

#[cfg(test)]
mod context_family_tests {
    use super::*;
    use crate::{
        Bytes, ContextFamily, ExecutionContextReader, FieldRef, FunctionArgs, ListMatcher, ListRef,
        NeverList, SchemeBuilder, SchemeMismatchError, SimpleFunctionArgKind,
        SimpleFunctionDefinition, SimpleFunctionImpl, SimpleFunctionParam, TypedArray, TypedMap,
    };
    use std::cell::Cell;

    #[derive(Clone, Debug, PartialEq, Serialize)]
    struct RequestList;

    impl ListMatcher for RequestList {
        fn match_value(&self, name: &str, value: &LhsValue<'_>) -> bool {
            name == "allowed" && value == &LhsValue::from(b"first".as_slice())
        }

        fn clear(&mut self) {}
    }

    struct RequestContext<'data> {
        scheme: &'data Scheme,
        payload: LhsValue<'data>,
        headers: LhsValue<'data>,
        user_data: Cell<usize>,
        list: RequestList,
    }

    impl<'data> RequestContext<'data> {
        fn new(scheme: &'data Scheme, payload: &'data [u8]) -> Self {
            let mut headers = TypedMap::<TypedArray<'_, Bytes<'_>>>::new();
            headers.insert(
                b"x".as_slice().into(),
                TypedArray::from_iter([Bytes::from(payload)]),
            );
            Self {
                scheme,
                payload: payload.into(),
                headers: headers.into(),
                user_data: Cell::new(0),
                list: RequestList,
            }
        }
    }

    impl ExecutionContextReader for RequestContext<'_> {
        type UserData = Cell<usize>;

        fn scheme(&self) -> &Scheme {
            self.scheme
        }

        fn get_field_value(&self, field: FieldRef<'_>) -> Option<&LhsValue<'_>> {
            assert_eq!(field.scheme(), self.scheme);
            match field.name() {
                "payload" => Some(&self.payload),
                "headers" => Some(&self.headers),
                "optional" | "required" => None,
                _ => unreachable!(),
            }
        }

        fn get_list_matcher(&self, list: ListRef<'_>) -> &dyn ListMatcher {
            assert_eq!(list.scheme(), self.scheme);
            &self.list
        }

        fn get_user_data(&self) -> &Self::UserData {
            &self.user_data
        }
    }

    struct RequestContextFamily;

    impl ContextFamily for RequestContextFamily {
        type Context<'data> = RequestContext<'data>;
        type UserData = Cell<usize>;
    }

    struct RequestCompiler;

    impl Compiler for RequestCompiler {
        type ContextFamily = RequestContextFamily;

        fn compile_index_expr(
            &mut self,
            node: IndexExpr,
        ) -> CompiledValueExpr<Self::ContextFamily> {
            let expr = node.compile_with_compiler(self);
            CompiledValueExpr::<Self::ContextFamily>::new(move |ctx| {
                let reads = ctx.get_user_data();
                reads.set(reads.get() + 1);
                expr.execute(ctx)
            })
        }
    }

    fn identity<'a>(args: FunctionArgs<'_, 'a>) -> Option<LhsValue<'a>> {
        args.next()?.ok()
    }

    fn scheme() -> Scheme {
        let mut builder = SchemeBuilder::new();
        builder.add_field("payload", Type::Bytes).unwrap();
        builder
            .add_field("headers", Type::Map(Type::Array(Type::Bytes.into()).into()))
            .unwrap();
        builder.add_field("required", Type::Bytes).unwrap();
        builder.add_optional_field("optional", Type::Bytes).unwrap();
        builder.add_list(Type::Bytes, NeverList::default()).unwrap();
        builder
            .add_function(
                "identity",
                SimpleFunctionDefinition {
                    params: Box::new([SimpleFunctionParam {
                        arg_kind: SimpleFunctionArgKind::Field,
                        val_type: Type::Bytes,
                    }]),
                    opt_params: Box::new([]),
                    return_type: Type::Bytes,
                    implementation: SimpleFunctionImpl::new(identity),
                },
            )
            .unwrap();
        builder.build()
    }

    #[test]
    fn test_compiled_filters_accept_separately_borrowed_contexts() {
        let scheme = scheme();
        let mut compiler = RequestCompiler;
        let filter = scheme
            .parse(r#"identity(payload) == "first" and any(headers["x"][*] == payload) and payload in $allowed"#)
            .unwrap()
            .compile_with_compiler(&mut compiler);
        let value = scheme
            .parse_value(r#"identity(headers["x"][0])"#)
            .unwrap()
            .compile_with_compiler(&mut compiler);
        let (mapped, rest) = scheme
            .parser()
            .lex_as::<IndexExpr>("headers[*][*]")
            .unwrap();
        assert!(rest.is_empty());
        let mapped = mapped.compile_with_compiler(&mut compiler);

        // Both compiled filters outlive each request's separately owned input.
        // Cell also verifies that evaluation does not require a Sync context.
        for expected in ["first", "second"] {
            let body = Box::<str>::from(expected);
            let ctx = RequestContext::new(&scheme, body.as_bytes());
            assert_eq!(filter.execute(&ctx), Ok(expected == "first"));
            let result = value.execute(&ctx).unwrap().unwrap();
            assert_eq!(result, LhsValue::from(body.as_bytes()));
            let LhsValue::Bytes(Bytes::Borrowed(bytes)) = result else {
                panic!("value extraction should preserve the borrowed request bytes");
            };
            assert_eq!(bytes.as_ptr(), body.as_ptr());
            assert_eq!(
                mapped.execute(&ctx).unwrap(),
                LhsValue::from(TypedArray::from_iter([Bytes::from(body.as_bytes())])),
            );
            assert!(ctx.user_data.get() > 0);
        }
    }

    #[test]
    fn test_custom_context_preserves_missing_values_and_scheme_checks() {
        let scheme = scheme();
        let mut compiler = DefaultCompiler::<RequestContextFamily>::new_with_context();
        let optional_filter = scheme
            .parse(r#"optional == "first""#)
            .unwrap()
            .compile_with_compiler(&mut compiler);
        let optional_value = scheme
            .parse_value("optional")
            .unwrap()
            .compile_with_compiler(&mut compiler);
        let required_filter = scheme
            .parse(r#"required == "first""#)
            .unwrap()
            .compile_with_compiler(&mut compiler);
        let body = Box::<str>::from("first");
        let ctx = RequestContext::new(&scheme, body.as_bytes());
        assert_eq!(optional_filter.execute(&ctx), Ok(false));
        assert_eq!(optional_value.execute(&ctx), Ok(Err(Type::Bytes)));
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(
                || required_filter.execute(&ctx)
            ))
            .is_err()
        );

        let other_scheme = self::scheme();
        let other_ctx = RequestContext::new(&other_scheme, body.as_bytes());
        assert_eq!(
            optional_filter.execute(&other_ctx),
            Err(SchemeMismatchError)
        );
        assert_eq!(optional_value.execute(&other_ctx), Err(SchemeMismatchError));
    }
}
