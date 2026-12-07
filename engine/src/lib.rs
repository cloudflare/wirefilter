//! This is the main crate for the filter engine.
//!
//! It contains public APIs for parsing filter syntax, compiling them into
//! an executable IR and, finally, executing filters against provided values.
//!
//! # Example
//!
//! ```
//! use wirefilter::{ExecutionContext, Scheme};
//!
//! fn main() -> Result<(), Box<dyn std::error::Error>> {
//!     // Create a map of possible filter fields.
//!     let scheme = Scheme! {
//!         http.method: Bytes,
//!         http.ua: Bytes,
//!         port: Int,
//!     }
//!     .build();
//!
//!     // Parse a Wireshark-like expression into an AST.
//!     let ast = scheme.parse(
//!         r#"
//!             http.method != "POST" &&
//!             not http.ua matches "(googlebot|facebook)" &&
//!             port in {80 443}
//!         "#,
//!     )?;
//!
//!     println!("Parsed filter representation: {:?}", ast);
//!
//!     // Compile the AST into an executable filter.
//!     let filter = ast.compile();
//!
//!     // Set runtime field values to test the filter against.
//!     let mut ctx = ExecutionContext::new(&scheme);
//!
//!     ctx.set_field_value(scheme.get_field("http.method").unwrap(), "GET")?;
//!
//!     ctx.set_field_value(
//!         scheme.get_field("http.ua").unwrap(),
//!         "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:66.0) Gecko/20100101 Firefox/66.0",
//!     )?;
//!
//!     ctx.set_field_value(scheme.get_field("port").unwrap(), 443)?;
//!
//!     // Execute the filter with given runtime values.
//!     println!("Filter matches: {:?}", filter.execute(&ctx)?); // true
//!
//!     // Amend one of the runtime values and execute the filter again.
//!     ctx.set_field_value(scheme.get_field("port").unwrap(), 8080)?;
//!
//!     println!("Filter matches: {:?}", filter.execute(&ctx)?); // false
//!
//!     Ok(())
//! }
//! ```
//! # Application-defined contexts
//!
//! Implement [`ExecutionContextReader`] to read fields, list matchers, and user data
//! from an application struct. [`ContextFamily`] connects that struct's request
//! lifetime to the compiler, allowing a compiled filter to be reused across
//! requests. Its documentation includes a complete example. [`ExecutionContext`]
//! remains the default through [`ExecutionContextFamily`].
#![warn(missing_docs)]
#![warn(rust_2018_idioms)]
#![allow(clippy::upper_case_acronyms)]
#![allow(clippy::needless_raw_string_hashes)]

#[macro_use]
mod lex;

#[macro_use]
mod scheme;

mod ast;
mod compiler;
mod execution_context;
mod filter;
mod functions;
mod lhs_types;
mod list_matcher;
mod panic;
mod range_set;
mod rhs_types;
mod searcher;
mod strict_partial_ord;
mod types;
mod variables;

pub use self::ast::field_expr::{
    ComparisonExpr, ComparisonOpExpr, ComparisonRhs, IdentifierExpr, IntOp, IntRhs, OrderingOp,
    ScalarExpr, ScalarIntExpr,
};
pub use self::ast::function_expr::{FunctionCallArgExpr, FunctionCallExpr};
pub use self::ast::index_expr::{Compare, IndexExpr};
pub use self::ast::logical_expr::{
    LogicalExpr, LogicalOp, ParenthesizedExpr, QuantifierArgExpr, QuantifierOp, UnaryOp,
};
pub use self::ast::parse::{FilterParser, ParseError, ParserSettings};
pub use self::ast::visitor::{Visitor, VisitorMut};
pub use self::ast::{Expr, FilterAst, FilterValueAst, FilterValueExpr, ValueExpr};
pub use self::compiler::{Compiler, DefaultCompiler};
pub use self::execution_context::{
    ContextFamily, ExecutionContext, ExecutionContextFamily, ExecutionContextGuard,
    ExecutionContextReader, InvalidListMatcherError, SetFieldValueError, VariableContext,
    VariableContextFamily,
};
pub use self::filter::{
    CompiledExpr, CompiledOneExpr, CompiledValueExpr, CompiledVecExpr, Filter, FilterValue,
};
pub use self::functions::{
    CompiledFunction, ConcatFunction, FunctionArgInvalidConstantError, FunctionArgKind,
    FunctionArgKindMismatchError, FunctionArgs, FunctionDefinition, FunctionDefinitionContext,
    FunctionParam, FunctionParamError, SimpleFunctionArgKind, SimpleFunctionDefinition,
    SimpleFunctionImpl, SimpleFunctionOptParam, SimpleFunctionParam,
};
pub use self::lex::LexErrorKind;
pub use self::lhs_types::{Array, Bytes, Map, MapIter, TypedArray, TypedMap};
pub use self::list_matcher::{
    AlwaysList, AlwaysListMatcher, ListDefinition, ListMatcher, NeverList, NeverListMatcher,
};
pub use self::panic::{
    PanicCatcherFallbackMode, catch_panic, panic_catcher_disable, panic_catcher_enable,
    panic_catcher_get_backtrace, panic_catcher_set_fallback_mode, panic_catcher_set_hook,
};
pub use self::rhs_types::{
    BytesExpr, BytesFormat, CompiledRegex, CompiledWildcard, ExplicitIpRange, IntRange, IpCidr,
    IpRange, Regex, RegexError, RegexFormat, Wildcard,
};
pub use self::scheme::{
    Field, FieldIndex, FieldRedefinitionError, FieldRef, Function, FunctionRedefinitionError,
    FunctionRef, IdentifierRedefinitionError, IdentifierRegistrationError, IndexAccessError, List,
    ListRef, Scheme, SchemeBuilder, SchemeMismatchError, UnknownFieldError, VariablePrefixError,
};
pub use self::types::{
    CompoundType, ExpectedType, ExpectedTypeList, GetType, LhsValue, LiteralSet, LiteralValue,
    Type, TypeMismatchError,
};
pub use self::variables::{
    SetVariableValueError, Variable, VariableName, VariableRef, VariableScheme,
    VariableSchemeError, VariableSchemeMismatchError, VariableValue, VariableValues,
};
