use super::field_expr::{ComparisonExpr, ComparisonOpExpr, ScalarExpr, ScalarIntExpr};
use super::function_expr::{FunctionCallArgExpr, FunctionCallExpr};
use super::index_expr::IndexExpr;
use super::logical_expr::LogicalExpr;
use super::{Expr, ValueExpr};
use crate::{Field, FieldRef, Function, Variable};

/// Trait used to immutably visit all nodes in the AST.
pub trait Visitor<'a>: Sized {
    // `Expr` node visitor methods

    /// Visit [`Expr`] node.
    #[inline]
    fn visit_expr(&mut self, node: &'a impl Expr) {
        node.walk(self)
    }

    /// Visit [`LogicalExpr`] node.
    #[inline]
    fn visit_logical_expr(&mut self, node: &'a LogicalExpr) {
        self.visit_expr(node)
    }

    /// Visit [`ComparisonExpr`] node.
    #[inline]
    fn visit_comparison_expr(&mut self, node: &'a ComparisonExpr) {
        self.visit_expr(node)
    }

    // `ValueExpr` node visitor methods

    /// Visit [`ValueExpr`] node.
    #[inline]
    fn visit_value_expr(&mut self, node: &'a impl ValueExpr) {
        node.walk(self)
    }

    /// Visit [`IndexExpr`] node.
    #[inline]
    fn visit_index_expr(&mut self, node: &'a IndexExpr) {
        self.visit_value_expr(node)
    }

    /// Visit [`ScalarExpr`] node.
    #[inline]
    fn visit_scalar_expr(&mut self, node: &'a ScalarExpr) {
        self.visit_index_expr(node.as_index_expr())
    }

    /// Visit [`ScalarIntExpr`] node.
    #[inline]
    fn visit_scalar_int_expr(&mut self, node: &'a ScalarIntExpr) {
        self.visit_index_expr(node.as_index_expr())
    }

    /// Visit [`FunctionCallExpr`] node.
    #[inline]
    fn visit_function_call_expr(&mut self, node: &'a FunctionCallExpr) {
        self.visit_value_expr(node)
    }

    /// Visit [`FunctionCallArgExpr`] node.
    #[inline]
    fn visit_function_call_arg_expr(&mut self, node: &'a FunctionCallArgExpr) {
        self.visit_value_expr(node)
    }

    // Leaf node visitor methods

    /// Visit [`Field`] node.
    #[inline]
    fn visit_field(&mut self, _: &'a Field) {}

    /// Visit [`Function`] node.
    #[inline]
    fn visit_function(&mut self, _: &'a Function) {}

    /// Visit a variable reference.
    #[inline]
    fn visit_variable(&mut self, _: &'a Variable) {}

    // TODO: add visitor methods for literals?
}

/// Trait used to mutably visit all nodes in the AST.
///
/// Note that this trait is dangerous and any modification
/// to the AST should be done with caution and respect
/// some invariants such as keeping type coherency.
pub trait VisitorMut<'a>: Sized {
    // `Expr` node visitor methods

    /// Visit [`Expr`] node.
    #[inline]
    fn visit_expr(&mut self, node: &'a mut impl Expr) {
        node.walk_mut(self)
    }

    /// Visit [`LogicalExpr`] node.
    #[inline]
    fn visit_logical_expr(&mut self, node: &'a mut LogicalExpr) {
        self.visit_expr(node)
    }

    /// Visit [`ComparisonExpr`] node.
    #[inline]
    fn visit_comparison_expr(&mut self, node: &'a mut ComparisonExpr) {
        self.visit_expr(node)
    }

    // `ValueExpr` node visitor methods

    /// Visit [`ValueExpr`] node.
    #[inline]
    fn visit_value_expr(&mut self, node: &'a mut impl ValueExpr) {
        node.walk_mut(self)
    }

    /// Visit [`IndexExpr`] node.
    #[inline]
    fn visit_index_expr(&mut self, node: &'a mut IndexExpr) {
        self.visit_value_expr(node)
    }

    /// Visit [`ScalarExpr`] node without exposing its validated inner expression.
    #[inline]
    fn visit_scalar_expr(&mut self, node: &'a mut ScalarExpr) {
        node.walk_mut(self)
    }

    /// Visit [`ScalarIntExpr`] node without exposing its validated inner expression.
    #[inline]
    fn visit_scalar_int_expr(&mut self, node: &'a mut ScalarIntExpr) {
        node.walk_mut(self)
    }

    /// Visit [`FunctionCallExpr`] node.
    #[inline]
    fn visit_function_call_expr(&mut self, node: &'a mut FunctionCallExpr) {
        self.visit_value_expr(node)
    }

    /// Visit [`FunctionCallArgExpr`] node.
    #[inline]
    fn visit_function_call_arg_expr(&mut self, node: &'a mut FunctionCallArgExpr) {
        self.visit_value_expr(node)
    }

    // Leaf node visitor methods

    /// Visit [`Field`] node.
    #[inline]
    fn visit_field(&mut self, _: &'a Field) {}

    /// Visit [`Function`] node.
    #[inline]
    fn visit_function(&mut self, _: &'a Function) {}

    /// Visit a variable reference.
    #[inline]
    fn visit_variable(&mut self, _: &'a Variable) {}

    // TODO: add visitor methods for literals?
}

/// Recursively check if a [`Field`] is being used.
pub(crate) struct UsesVisitor<'s> {
    field: FieldRef<'s>,
    uses: bool,
}

impl<'s> UsesVisitor<'s> {
    pub fn new(field: FieldRef<'s>) -> Self {
        Self { field, uses: false }
    }

    pub fn uses(&self) -> bool {
        self.uses
    }
}

impl Visitor<'_> for UsesVisitor<'_> {
    fn visit_expr(&mut self, node: &impl Expr) {
        // Stop visiting the AST once we have found one occurrence of the field
        if !self.uses {
            node.walk(self)
        }
    }

    fn visit_value_expr(&mut self, node: &impl ValueExpr) {
        // Stop visiting the AST once we have found one occurrence of the field
        if !self.uses {
            node.walk(self)
        }
    }

    fn visit_field(&mut self, f: &Field) {
        if self.field == *f {
            self.uses = true;
        }
    }
}

/// Recursively check if a [`Field`] is being used in a list comparison.
pub(crate) struct UsesListVisitor<'s> {
    field: FieldRef<'s>,
    uses: bool,
}

impl<'s> UsesListVisitor<'s> {
    pub fn new(field: FieldRef<'s>) -> Self {
        Self { field, uses: false }
    }

    pub fn uses(&self) -> bool {
        self.uses
    }
}

impl Visitor<'_> for UsesListVisitor<'_> {
    fn visit_expr(&mut self, node: &impl Expr) {
        // Stop visiting the AST once we have found one occurrence of the field
        if !self.uses {
            node.walk(self)
        }
    }

    fn visit_value_expr(&mut self, node: &impl ValueExpr) {
        // Stop visiting the AST once we have found one occurrence of the field
        if !self.uses {
            node.walk(self)
        }
    }

    fn visit_comparison_expr(&mut self, comparison_expr: &ComparisonExpr) {
        if let ComparisonOpExpr::InList { .. } = comparison_expr.op {
            let mut visitor = UsesVisitor::new(self.field);
            visitor.visit_comparison_expr(comparison_expr);
            if visitor.uses {
                self.uses = true;
            }
        }
        if !self.uses {
            comparison_expr.walk(self)
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        AlwaysList, Scheme, SimpleFunctionArgKind, SimpleFunctionDefinition, SimpleFunctionImpl,
        SimpleFunctionParam, Type,
    };
    use std::sync::LazyLock;

    static SCHEME: LazyLock<Scheme> = LazyLock::new(|| {
        let mut builder = Scheme! {
            http.headers: Map(Bytes),
            http.request.headers.names: Array(Bytes),
            http.request.headers.values: Array(Bytes),
            http.host: Bytes,
            ip.addr: Ip,
            ssl: Bool,
            tcp.port: Int,
        };
        builder
            .add_function(
                "echo",
                SimpleFunctionDefinition {
                    params: Box::new([SimpleFunctionParam {
                        arg_kind: SimpleFunctionArgKind::Field,
                        val_type: Type::Bytes,
                    }]),
                    opt_params: Box::new([]),
                    return_type: Type::Bytes,
                    implementation: SimpleFunctionImpl::new(|args| args.next()?.ok()),
                },
            )
            .unwrap();
        builder.add_list(Type::Bytes, AlwaysList {}).unwrap();
        builder.build()
    });

    #[test]
    fn test_uses_visitor_simple() {
        let ast = SCHEME.parse(r#"http.host == "test""#).unwrap();
        for field in SCHEME.fields() {
            assert_eq!(ast.uses(field.name()), Ok(field.name() == "http.host"));
        }
    }

    #[test]
    fn test_uses_list_visitor_simple() {
        let ast = SCHEME.parse(r#"http.host in $test"#).unwrap();
        for field in SCHEME.fields() {
            assert_eq!(ast.uses(field.name()), Ok(field.name() == "http.host"));
        }
    }

    #[test]
    fn test_uses_visitor_function() {
        let ast = SCHEME.parse(r#"echo(http.host) == "test""#).unwrap();
        for field in SCHEME.fields() {
            assert_eq!(ast.uses(field.name()), Ok(field.name() == "http.host"));
        }
    }

    #[test]
    fn test_uses_list_visitor_function() {
        let ast = SCHEME.parse(r#"echo(http.host) in $test"#).unwrap();
        for field in SCHEME.fields() {
            assert_eq!(ast.uses(field.name()), Ok(field.name() == "http.host"));
        }
    }

    #[test]
    fn test_uses_visitor_mapeach() {
        let ast = SCHEME
            .parse(r#"echo(echo(http.headers[*])[*])[0] == "test""#)
            .unwrap();
        for field in SCHEME.fields() {
            assert_eq!(ast.uses(field.name()), Ok(field.name() == "http.headers"));
        }
    }

    #[test]
    fn test_uses_list_visitor_mapeach() {
        let ast = SCHEME
            .parse(r#"echo(echo(http.headers[*])[*])[0] in $test"#)
            .unwrap();
        for field in SCHEME.fields() {
            assert_eq!(ast.uses(field.name()), Ok(field.name() == "http.headers"));
        }
    }
}
