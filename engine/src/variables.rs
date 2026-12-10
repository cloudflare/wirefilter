use crate::Scheme;
use crate::types::{GetType, LhsValue, Type};
use serde::de::Error as _;
use serde::ser::SerializeStruct;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::borrow::Borrow;
use std::collections::HashMap;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::str::FromStr;
use std::sync::Arc;
use thiserror::Error;

#[derive(Debug)]
struct VariableSchemeInner {
    scheme: Scheme,
    entries: Box<[(VariableName, Type)]>,
    names: HashMap<VariableName, usize>,
}

/// An unprefixed variable name: `[A-Za-z_][A-Za-z0-9_]*`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize)]
#[serde(transparent)]
pub struct VariableName(Box<str>);

impl VariableName {
    /// Returns the validated name without the configured reference prefix.
    #[inline]
    pub fn as_str(&self) -> &str {
        &self.0
    }

    #[inline]
    pub(crate) fn is_valid(name: &str) -> bool {
        let mut bytes = name.bytes();
        matches!(bytes.next(), Some(b) if b.is_ascii_alphabetic() || b == b'_')
            && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
    }

    /// Returns the owned name.
    #[inline]
    pub fn into_string(self) -> String {
        self.0.into()
    }
}

impl TryFrom<String> for VariableName {
    type Error = VariableSchemeError;

    fn try_from(name: String) -> Result<Self, Self::Error> {
        if Self::is_valid(&name) {
            Ok(Self(name.into_boxed_str()))
        } else {
            Err(VariableSchemeError::InvalidName(name))
        }
    }
}

impl FromStr for VariableName {
    type Err = VariableSchemeError;

    #[inline]
    fn from_str(name: &str) -> Result<Self, Self::Err> {
        Self::try_from(name.to_owned())
    }
}

impl<'de> Deserialize<'de> for VariableName {
    #[inline]
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Self::try_from(String::deserialize(deserializer)?).map_err(D::Error::custom)
    }
}

impl Borrow<str> for VariableName {
    #[inline]
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl fmt::Display for VariableName {
    #[inline]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// The typed variables available to a parser and execution context.
#[derive(Clone, Debug)]
pub struct VariableScheme(Arc<VariableSchemeInner>);

impl PartialEq for VariableScheme {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for VariableScheme {}

impl Hash for VariableScheme {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        Arc::as_ptr(&self.0).hash(state);
    }
}

/// An invalid variable scheme or declaration.
#[derive(Debug, PartialEq, Eq, Error)]
pub enum VariableSchemeError {
    /// The scheme has no variable prefix configured.
    #[error("variable prefix is not configured")]
    MissingPrefix,
    /// Variable names must start with a letter or underscore and contain ASCII word characters.
    #[error("invalid variable name {0}")]
    InvalidName(String),
    /// A declaration used the same name twice.
    #[error("duplicate variable name {0}")]
    DuplicateName(String),
    /// Prototype variables support only scalar types.
    #[error("unsupported type {1:?} for variable {0}")]
    UnsupportedType(String, Type),
}

impl VariableScheme {
    /// Creates variables for one Wirefilter scheme in declaration order.
    /// Separate variable schemes have separate identities. Nonempty declarations
    /// require a configured variable prefix on the Wirefilter scheme.
    pub fn new(
        scheme: &Scheme,
        declarations: impl IntoIterator<Item = (String, Type)>,
    ) -> Result<Self, VariableSchemeError> {
        let mut entries = Vec::new();
        let mut names = HashMap::new();
        for (name, ty) in declarations {
            if scheme.variable_prefix().is_empty() {
                return Err(VariableSchemeError::MissingPrefix);
            }
            let name = VariableName::try_from(name)?;
            if !matches!(ty, Type::Bool | Type::Int | Type::Ip | Type::Bytes) {
                return Err(VariableSchemeError::UnsupportedType(name.into_string(), ty));
            }
            if names.insert(name.clone(), entries.len()).is_some() {
                return Err(VariableSchemeError::DuplicateName(name.into_string()));
            }
            entries.push((name, ty));
        }
        Ok(Self(Arc::new(VariableSchemeInner {
            scheme: scheme.clone(),
            entries: entries.into_boxed_slice(),
            names,
        })))
    }

    /// Returns the Wirefilter scheme that defines the variable reference prefix.
    #[inline]
    pub fn scheme(&self) -> &Scheme {
        &self.0.scheme
    }

    /// Returns a variable by its unprefixed name.
    #[inline]
    pub fn get(&self, name: &str) -> Option<VariableRef<'_>> {
        self.0.names.get(name).map(|&index| VariableRef {
            variable_scheme: self,
            index,
        })
    }

    /// Returns the number of declared variables.
    #[inline]
    pub fn len(&self) -> usize {
        self.0.entries.len()
    }

    /// Returns whether the variable scheme has no variables.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0.entries.is_empty()
    }

    /// Iterates through variables in declaration order.
    #[inline]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = VariableRef<'_>> {
        (0..self.len()).map(|index| VariableRef {
            variable_scheme: self,
            index,
        })
    }
}

/// A borrowed typed variable reference.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VariableRef<'s> {
    variable_scheme: &'s VariableScheme,
    index: usize,
}

impl<'s> VariableRef<'s> {
    /// Returns the unprefixed variable name.
    #[inline]
    pub fn name(&self) -> &'s str {
        self.variable_scheme.0.entries[self.index].0.as_str()
    }

    /// Returns its slot index within this variable scheme.
    #[inline]
    pub fn index(&self) -> usize {
        self.index
    }

    /// Returns the defining variable scheme.
    #[inline]
    pub fn variable_scheme(&self) -> &VariableScheme {
        self.variable_scheme
    }

    /// Returns the Wirefilter scheme that defines the variable reference prefix.
    #[inline]
    pub fn scheme(&self) -> &Scheme {
        self.variable_scheme.scheme()
    }

    /// Converts to an owned [`Variable`].
    #[inline]
    pub fn to_owned(&self) -> Variable {
        Variable {
            variable_scheme: self.variable_scheme.clone(),
            index: self.index,
        }
    }
}

impl GetType for VariableRef<'_> {
    #[inline]
    fn get_type(&self) -> Type {
        self.variable_scheme.0.entries[self.index].1
    }
}

/// An owned typed variable reference in a parsed AST.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Variable {
    variable_scheme: VariableScheme,
    index: usize,
}

impl Variable {
    /// Returns the unprefixed variable name.
    #[inline]
    pub fn name(&self) -> &str {
        self.variable_scheme.0.entries[self.index].0.as_str()
    }

    /// Returns the slot index within its variable scheme.
    #[inline]
    pub fn index(&self) -> usize {
        self.index
    }

    /// Returns the defining variable scheme.
    #[inline]
    pub fn variable_scheme(&self) -> &VariableScheme {
        &self.variable_scheme
    }

    /// Returns a borrowed reference to this variable.
    #[inline]
    pub fn as_ref(&self) -> VariableRef<'_> {
        VariableRef {
            variable_scheme: &self.variable_scheme,
            index: self.index,
        }
    }

    /// Returns the Wirefilter scheme that defines the variable reference prefix.
    #[inline]
    pub fn scheme(&self) -> &Scheme {
        self.variable_scheme.scheme()
    }
}

impl GetType for Variable {
    #[inline]
    fn get_type(&self) -> Type {
        self.variable_scheme.0.entries[self.index].1
    }
}

impl fmt::Display for Variable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.scheme().variable_prefix())?;
        f.write_str(self.name())
    }
}

/// A variable reference belongs to a different variable scheme than the values.
#[derive(Debug, PartialEq, Eq, Error)]
#[error("variable belongs to a different variable scheme")]
pub struct VariableSchemeMismatchError;

/// An invalid value supplied for a variable.
#[derive(Debug, PartialEq, Eq, Error)]
pub enum SetVariableValueError {
    /// The variable belongs to a different variable scheme.
    #[error(transparent)]
    SchemeMismatch(#[from] VariableSchemeMismatchError),
    /// A present value differs from the variable's declared type.
    #[error("value for variable {name} has type {actual:?}, expected {expected:?}")]
    TypeMismatch {
        /// Variable name without its configured reference prefix.
        name: String,
        /// Declared type.
        expected: Type,
        /// Supplied type.
        actual: Type,
    },
}

/// One variable's assignment state. An assigned `None` is nil.
#[derive(Clone, Debug, PartialEq)]
enum VariableSlot<'e> {
    Unassigned,
    Assigned(Option<LhsValue<'e>>),
}

/// The assignment state returned when reading a variable from a context.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum VariableValue<'a> {
    /// No value, including nil, has been assigned.
    Unassigned,
    /// An assigned value, or an explicitly assigned nil.
    Assigned(Option<&'a LhsValue<'a>>),
}

impl<'e> VariableSlot<'e> {
    #[inline]
    fn as_ref(&self) -> VariableValue<'_> {
        match self {
            Self::Unassigned => VariableValue::Unassigned,
            Self::Assigned(value) => VariableValue::Assigned(value.as_ref()),
        }
    }

    #[inline]
    fn value(&self, name: &str) -> Option<&LhsValue<'e>> {
        match self {
            Self::Unassigned => panic!("variable {name} has not been assigned"),
            Self::Assigned(value) => value.as_ref(),
        }
    }
}

/// Values for one variable scheme, checked as they are assigned.
#[derive(Clone, Debug, PartialEq)]
pub struct VariableValues<'e> {
    variable_scheme: VariableScheme,
    values: Box<[VariableSlot<'e>]>,
}

impl<'e> VariableValues<'e> {
    /// Creates unassigned values for every variable in the variable scheme.
    pub fn new(variable_scheme: &VariableScheme) -> Self {
        Self {
            variable_scheme: variable_scheme.clone(),
            values: vec![VariableSlot::Unassigned; variable_scheme.len()].into_boxed_slice(),
        }
    }

    /// Returns the variable scheme that defines these values.
    #[inline]
    pub fn variable_scheme(&self) -> &VariableScheme {
        &self.variable_scheme
    }

    pub(crate) fn iter_assigned(&self) -> impl Iterator<Item = (&str, Option<&LhsValue<'e>>)> {
        self.variable_scheme
            .0
            .entries
            .iter()
            .zip(&self.values)
            .filter_map(|((name, _), slot)| match slot {
                VariableSlot::Unassigned => None,
                VariableSlot::Assigned(value) => Some((name.as_str(), value.as_ref())),
            })
    }

    /// Removes all assignments while keeping the variable scheme and slots.
    #[inline]
    pub(crate) fn clear(&mut self) {
        self.values
            .iter_mut()
            .for_each(|slot| *slot = VariableSlot::Unassigned);
    }

    /// Converts borrowed values into owned values.
    pub fn into_owned(self) -> VariableValues<'static> {
        VariableValues {
            variable_scheme: self.variable_scheme,
            values: self
                .values
                .into_iter()
                .map(|slot| match slot {
                    VariableSlot::Unassigned => VariableSlot::Unassigned,
                    VariableSlot::Assigned(value) => {
                        VariableSlot::Assigned(value.map(LhsValue::into_owned))
                    }
                })
                .collect(),
        }
    }

    /// Returns the value of an assigned variable, or `None` if it was assigned nil.
    ///
    /// # Panics
    ///
    /// Panics if the variable has not been assigned.
    pub fn get(
        &self,
        variable: VariableRef<'_>,
    ) -> Result<Option<&LhsValue<'e>>, VariableSchemeMismatchError> {
        if self.variable_scheme != *variable.variable_scheme() {
            return Err(VariableSchemeMismatchError);
        }
        Ok(self.values[variable.index()].value(variable.name()))
    }

    /// Returns whether a variable has been assigned, including an assigned nil.
    pub fn is_assigned(
        &self,
        variable: VariableRef<'_>,
    ) -> Result<bool, VariableSchemeMismatchError> {
        if self.variable_scheme != *variable.variable_scheme() {
            return Err(VariableSchemeMismatchError);
        }
        Ok(matches!(
            self.values[variable.index()],
            VariableSlot::Assigned(_)
        ))
    }

    /// Assigns or replaces a typed value. `None` assigns nil.
    pub fn set(
        &mut self,
        variable: VariableRef<'_>,
        value: Option<LhsValue<'e>>,
    ) -> Result<(), SetVariableValueError> {
        if self.variable_scheme != *variable.variable_scheme() {
            return Err(VariableSchemeMismatchError.into());
        }
        if let Some(value) = &value {
            let expected = variable.get_type();
            let actual = value.get_type();
            if expected != actual {
                return Err(SetVariableValueError::TypeMismatch {
                    name: variable.name().to_owned(),
                    expected,
                    actual,
                });
            }
        }
        self.values[variable.index()] = VariableSlot::Assigned(value);
        Ok(())
    }

    #[inline]
    pub(crate) fn get_owned_state(&self, variable: &Variable) -> VariableValue<'_> {
        assert_eq!(self.variable_scheme, *variable.variable_scheme());
        self.values[variable.index()].as_ref()
    }
}

impl Serialize for Variable {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let prefix = self.scheme().variable_prefix();
        let mut value = serializer.serialize_struct("Variable", 2)?;
        let name = format!("{prefix}{}", self.name());
        value.serialize_field("variable", &name)?;
        value.serialize_field("type", &self.get_type())?;
        value.end()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ContextFamily, DefaultCompiler, ExecutionContext, ExecutionContextFamily,
        ExecutionContextReader, FieldRef, IdentifierRegistrationError, LhsValue, ListMatcher,
        ListRef, SchemeBuilder, SchemeMismatchError, VariableContext, VariableContextFamily,
        VariablePrefixError,
    };

    struct TestVariableContext<'a> {
        context: &'a ExecutionContext<'static>,
        variable_scheme: &'a VariableScheme,
        assigned_nil: bool,
    }

    impl ExecutionContextReader for TestVariableContext<'_> {
        type UserData = ();

        fn scheme(&self) -> &Scheme {
            self.context.scheme()
        }

        fn variable_scheme(&self) -> Option<&VariableScheme> {
            Some(self.variable_scheme)
        }

        fn get_field_value(&self, field: FieldRef<'_>) -> Option<&LhsValue<'_>> {
            self.context.get_field_value(field)
        }

        fn get_list_matcher(&self, list: ListRef<'_>) -> &dyn ListMatcher {
            self.context.get_list_matcher(list)
        }

        fn get_user_data(&self) -> &() {
            self.context.get_user_data()
        }

        fn get_variable_value(&self, _: &Variable) -> VariableValue<'_> {
            if self.assigned_nil {
                VariableValue::Assigned(None)
            } else {
                VariableValue::Unassigned
            }
        }
    }

    struct TestVariableContextFamily;

    impl ContextFamily for TestVariableContextFamily {
        type Context<'data> = TestVariableContext<'data>;
        type UserData = ();
    }

    fn prefixed_scheme(mut builder: SchemeBuilder) -> Scheme {
        builder.set_variable_prefix("cf.var").unwrap();
        builder.build()
    }

    #[test]
    fn compiled_expressions_retain_the_parsers_variable_scheme() {
        let scheme = prefixed_scheme(Scheme! { flag: Bool });
        let variables = VariableScheme::new(&scheme, [("number".to_owned(), Type::Int)]).unwrap();
        let parser = crate::FilterParser::with_variables(&scheme, &variables);

        let filter_ast = parser.parse("flag").unwrap();
        assert_eq!(filter_ast.variable_scheme(), Some(&variables));
        let filter = filter_ast.compile();
        assert_eq!(filter.variable_scheme(), Some(&variables));

        let value_ast = parser.parse_value("cf.var.number").unwrap();
        assert_eq!(value_ast.variable_scheme(), Some(&variables));
        let value = value_ast.compile();
        assert_eq!(value.variable_scheme(), Some(&variables));

        let parser = crate::FilterParser::new(&scheme);
        assert_eq!(
            parser.parse("flag").unwrap().compile().variable_scheme(),
            None
        );
        assert_eq!(
            parser
                .parse_value("flag")
                .unwrap()
                .compile()
                .variable_scheme(),
            None
        );
    }

    #[test]
    fn compiled_expressions_reject_values_from_another_variable_scheme() {
        let scheme = prefixed_scheme(Scheme! { flag: Bool });
        let expected = VariableScheme::new(&scheme, [("number".to_owned(), Type::Int)]).unwrap();
        let other = VariableScheme::new(&scheme, [("number".to_owned(), Type::Int)]).unwrap();
        let parser = crate::FilterParser::with_variables(&scheme, &expected);
        let filter = parser.parse("cf.var.number == 7").unwrap().compile();
        let value = parser.parse_value("cf.var.number").unwrap().compile();
        let plain_filter = scheme.parse("flag").unwrap().compile();
        let plain_value = scheme.parse_value("flag").unwrap().compile();

        let mut context = ExecutionContext::new(&scheme);
        context.set_field_value_from_name("flag", true).unwrap();
        assert_eq!(filter.execute(&context), Err(SchemeMismatchError));
        assert_eq!(value.execute(&context), Err(SchemeMismatchError));
        assert_eq!(plain_filter.execute(&context), Ok(true));

        let mut other_values = VariableValues::new(&other);
        other_values
            .set(other.get("number").unwrap(), Some(LhsValue::from(7i64)))
            .unwrap();
        context.replace_variable_values(Some(other_values));
        assert_eq!(filter.execute(&context), Err(SchemeMismatchError));
        assert_eq!(value.execute(&context), Err(SchemeMismatchError));

        let mut expected_values = VariableValues::new(&expected);
        expected_values
            .set(expected.get("number").unwrap(), Some(LhsValue::from(7i64)))
            .unwrap();
        context.replace_variable_values(Some(expected_values));
        assert_eq!(filter.execute(&context), Ok(true));
        assert_eq!(value.execute(&context), Ok(Ok(LhsValue::from(7i64))));
        assert_eq!(plain_filter.execute(&context), Err(SchemeMismatchError));
        assert_eq!(plain_value.execute(&context), Err(SchemeMismatchError));
    }

    #[test]
    fn variable_name_validates_and_round_trips_as_a_string() {
        for name in ["a", "_", "A_9"] {
            assert_eq!(name.parse::<VariableName>().unwrap().as_str(), name);
            let parsed: VariableName = serde_json::from_str(&format!("\"{name}\"")).unwrap();
            assert_eq!(parsed.as_str(), name);
            assert_eq!(
                serde_json::to_string(&parsed).unwrap(),
                format!("\"{name}\"")
            );
        }
        for name in ["", "1a", "a-b", "a.b", "café"] {
            assert!(name.parse::<VariableName>().is_err(), "{name}");
            assert!(VariableName::try_from(name.to_owned()).is_err(), "{name}");
            assert!(
                serde_json::from_str::<VariableName>(&format!("\"{name}\"")).is_err(),
                "{name}"
            );
        }
    }

    #[test]
    fn test_variable_declarations_require_a_prefix() {
        let scheme = Scheme! { name: Bytes }.build();
        assert_eq!(
            VariableScheme::new(&scheme, [("name".to_owned(), Type::Bytes)]).unwrap_err(),
            VariableSchemeError::MissingPrefix
        );
        assert!(VariableScheme::new(&scheme, []).is_ok());
    }

    #[test]
    fn validates_declarations_and_parses_typed_references() {
        let scheme = prefixed_scheme(Scheme! { actual: Int });
        assert_eq!(
            VariableScheme::new(&scheme, [("1bad".to_owned(), Type::Int)]).unwrap_err(),
            VariableSchemeError::InvalidName("1bad".to_owned())
        );
        assert_eq!(
            VariableScheme::new(
                &scheme,
                [("one".to_owned(), Type::Int), ("one".to_owned(), Type::Int),]
            )
            .unwrap_err(),
            VariableSchemeError::DuplicateName("one".to_owned())
        );
        let variables = VariableScheme::new(&scheme, [("number".to_owned(), Type::Int)]).unwrap();
        let number = variables.get("number").unwrap();
        assert_eq!(number.scheme(), &scheme);
        assert_eq!(number.to_owned().scheme(), &scheme);
        let parser = scheme.parser();
        assert!(
            parser
                .parse("cf.var.number == actual")
                .unwrap_err()
                .is_unknown_variable()
        );
        let parser = crate::FilterParser::with_variables(&scheme, &variables);
        let ast = parser.parse("cf.var.number == actual").unwrap();
        assert!(ast.uses("actual").unwrap());
        assert!(
            parser
                .parse("cf.var.unknown == 1")
                .unwrap_err()
                .is_unknown_variable()
        );
        assert!(
            parser
                .parse("actual == cf.var.unknown")
                .unwrap_err()
                .is_unknown_variable()
        );
        assert!(
            parser
                .parse_value("cf.var.unknown")
                .unwrap_err()
                .is_unknown_variable()
        );
        assert!(
            parser
                .parse("actual == 1 and (cf.var.unknown == 2)")
                .unwrap_err()
                .is_unknown_variable()
        );
        assert!(
            !parser
                .parse("missing == 1")
                .unwrap_err()
                .is_unknown_variable()
        );
        assert!(parser.parse("cf.var.number == \"one\"").is_err());
        assert!(parser.parse("cf.var.number[0] == 1").is_err());
        let serialized = serde_json::to_string(&ast).unwrap();
        assert!(serialized.contains("cf.var.number"));
        assert!(serialized.contains("Int"));
    }

    #[test]
    fn test_variable_scheme_rejects_another_wirefilter_scheme() {
        let scheme = prefixed_scheme(Scheme! { actual: Int });
        let variables = VariableScheme::new(&scheme, [("number".to_owned(), Type::Int)]).unwrap();
        let clone = scheme.clone();
        crate::FilterParser::with_variables(&clone, &variables)
            .parse("cf.var.number == 1")
            .unwrap();

        let other = prefixed_scheme(Scheme! { actual: Int });
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                crate::FilterParser::with_variables(&other, &variables)
            }))
            .is_err()
        );
    }

    #[test]
    fn variable_values_are_typed_and_replaceable() {
        let scheme = prefixed_scheme(Scheme! { actual: Int });
        let first = VariableScheme::new(&scheme, [("number".to_owned(), Type::Int)]).unwrap();
        let second = VariableScheme::new(&scheme, [("number".to_owned(), Type::Bytes)]).unwrap();
        let first_filter = crate::FilterParser::with_variables(&scheme, &first)
            .parse("cf.var.number == actual")
            .unwrap()
            .compile();
        let second_filter = crate::FilterParser::with_variables(&scheme, &second)
            .parse("cf.var.number == \"eight\"")
            .unwrap()
            .compile();
        let mut ctx = ExecutionContext::new(&scheme);
        ctx.set_field_value_from_name("actual", 7).unwrap();
        assert_eq!(first_filter.execute(&ctx), Err(SchemeMismatchError));

        let first_variable = first.get("number").unwrap();
        let second_variable = second.get("number").unwrap();
        let first_variable_owned = first_variable.to_owned();
        assert_eq!(
            ctx.get_variable_value(&first_variable_owned),
            VariableValue::Unassigned
        );
        let mut first_values = VariableValues::new(&first);
        assert!(matches!(
            first_values.set(first_variable, Some(LhsValue::from("wrong"))),
            Err(SetVariableValueError::TypeMismatch { .. })
        ));
        assert_eq!(first_values.is_assigned(first_variable), Ok(false));
        assert_eq!(
            first_values.get(second_variable),
            Err(VariableSchemeMismatchError)
        );
        assert_eq!(
            first_values.is_assigned(second_variable),
            Err(VariableSchemeMismatchError)
        );
        assert_eq!(
            first_values.set(second_variable, Some(LhsValue::from("eight"))),
            Err(SetVariableValueError::SchemeMismatch(
                VariableSchemeMismatchError
            ))
        );
        first_values
            .set(first_variable, Some(LhsValue::from(7i64)))
            .unwrap();
        assert_eq!(first_values.is_assigned(first_variable), Ok(true));
        assert!(matches!(
            first_values.set(first_variable, Some(LhsValue::from("wrong"))),
            Err(SetVariableValueError::TypeMismatch { .. })
        ));
        assert_eq!(
            first_values
                .get(first_variable)
                .unwrap()
                .unwrap()
                .get_type(),
            Type::Int
        );
        assert!(ctx.replace_variable_values(Some(first_values)).is_none());
        assert_eq!(
            ctx.get_variable_value(&first_variable_owned),
            VariableValue::Assigned(Some(&LhsValue::from(7i64)))
        );
        assert_eq!(first_filter.execute(&ctx), Ok(true));
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                ctx.get_variable_value(&second_variable.to_owned())
            }))
            .is_err()
        );
        assert_eq!(second_filter.execute(&ctx), Err(SchemeMismatchError));

        let mut second_values = VariableValues::new(&second);
        second_values
            .set(second_variable, Some(LhsValue::from("eight")))
            .unwrap();
        let previous = ctx.replace_variable_values(Some(second_values));
        assert_eq!(
            serde_json::to_value(&ctx).unwrap()["cf.var.number"],
            "eight"
        );
        assert_eq!(first_filter.execute(&ctx), Err(SchemeMismatchError));
        assert_eq!(second_filter.execute(&ctx), Ok(true));
        ctx.replace_variable_values(previous);
        assert_eq!(first_filter.execute(&ctx), Ok(true));
        assert_eq!(second_filter.execute(&ctx), Err(SchemeMismatchError));

        let mut nil_values = VariableValues::new(&first);
        nil_values.set(first_variable, None).unwrap();
        let previous = ctx.replace_variable_values(Some(nil_values));
        assert_eq!(
            ctx.get_variable_value(&first_variable_owned),
            VariableValue::Assigned(None)
        );
        assert_eq!(first_filter.execute(&ctx), Ok(false));
        ctx.replace_variable_values(previous);
        assert_eq!(first_filter.execute(&ctx), Ok(true));
        ctx.replace_variable_values(None);
        assert_eq!(
            ctx.get_variable_value(&first_variable_owned),
            VariableValue::Unassigned
        );
        assert_eq!(first_filter.execute(&ctx), Err(SchemeMismatchError));
    }

    #[test]
    fn test_unassigned_variable_panics_only_when_read() {
        let scheme = prefixed_scheme(Scheme! { flag: Bool });
        let variables = VariableScheme::new(&scheme, [("number".to_owned(), Type::Int)]).unwrap();
        let number = variables.get("number").unwrap();
        let parser = crate::FilterParser::with_variables(&scheme, &variables);
        let filter = parser
            .parse("flag or cf.var.number == 1")
            .unwrap()
            .compile();
        let value = parser.parse_value("cf.var.number").unwrap().compile();
        let mut values = VariableValues::new(&variables);

        assert_eq!(values.is_assigned(number), Ok(false));
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| values.get(number))).is_err()
        );

        let mut ctx = ExecutionContext::new(&scheme);
        ctx.set_field_value_from_name("flag", true).unwrap();
        assert_eq!(filter.execute(&ctx), Err(SchemeMismatchError));
        assert_eq!(value.execute(&ctx), Err(SchemeMismatchError));
        ctx.replace_variable_values(Some(values));
        assert_eq!(filter.execute(&ctx), Ok(true));
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| value.execute(&ctx))).is_err()
        );
        ctx.set_field_value_from_name("flag", false).unwrap();
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| filter.execute(&ctx)))
                .is_err()
        );

        values = ctx.replace_variable_values(None).unwrap();
        values.set(number, None).unwrap();
        assert_eq!(values.is_assigned(number), Ok(true));
        assert_eq!(values.get(number), Ok(None));
        ctx.replace_variable_values(Some(values));
        assert_eq!(filter.execute(&ctx), Ok(false));
        assert_eq!(value.execute(&ctx), Ok(Err(Type::Int)));
    }

    #[test]
    fn rewritten_filter_does_not_require_removed_variable() {
        struct KeepLastOperand;

        impl<'a> crate::VisitorMut<'a> for KeepLastOperand {
            fn visit_logical_expr(&mut self, expr: &'a mut crate::LogicalExpr) {
                if let crate::LogicalExpr::Combining { items, .. } = expr {
                    *expr = items.last().unwrap().clone();
                }
            }
        }

        let scheme = prefixed_scheme(Scheme! { flag: Bool });
        let variables = VariableScheme::new(&scheme, [("number".to_owned(), Type::Int)]).unwrap();
        let mut ast = crate::FilterParser::with_variables(&scheme, &variables)
            .parse("cf.var.number == 1 or flag")
            .unwrap();
        ast.walk_mut(&mut KeepLastOperand);
        let filter = ast.compile();
        let mut ctx = ExecutionContext::new(&scheme);
        ctx.set_field_value_from_name("flag", true).unwrap();
        ctx.replace_variable_values(Some(VariableValues::new(&variables)));
        assert_eq!(filter.execute(&ctx), Ok(true));
    }

    #[test]
    fn test_custom_reader_unassigned_variable_panics_when_read() {
        let scheme = prefixed_scheme(Scheme! { flag: Bool });
        let variables = VariableScheme::new(&scheme, [("number".to_owned(), Type::Int)]).unwrap();
        let filter = crate::FilterParser::with_variables(&scheme, &variables)
            .parse("flag or cf.var.number == 1")
            .unwrap()
            .compile_with_compiler(
                &mut DefaultCompiler::<TestVariableContextFamily>::new_with_context(),
            );
        let mut stored: ExecutionContext<'static> = ExecutionContext::new(&scheme);
        stored.set_field_value_from_name("flag", true).unwrap();
        let context = TestVariableContext {
            context: &stored,
            variable_scheme: &variables,
            assigned_nil: false,
        };
        assert_eq!(filter.execute(&context), Ok(true));

        stored.set_field_value_from_name("flag", false).unwrap();
        let context = TestVariableContext {
            context: &stored,
            variable_scheme: &variables,
            assigned_nil: false,
        };
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| filter.execute(&context)))
                .is_err()
        );
        let context = TestVariableContext {
            context: &stored,
            variable_scheme: &variables,
            assigned_nil: true,
        };
        assert_eq!(filter.execute(&context), Ok(false));
    }

    #[test]
    fn borrowed_variable_values_can_be_reused_without_copying() {
        let scheme = prefixed_scheme(Scheme! { actual: Bytes });
        let variables = VariableScheme::new(&scheme, [("name".to_owned(), Type::Bytes)]).unwrap();
        let filter = crate::FilterParser::with_variables(&scheme, &variables)
            .parse("cf.var.name == actual")
            .unwrap()
            .compile_with_compiler(&mut DefaultCompiler::<
                VariableContextFamily<ExecutionContextFamily<()>>,
            >::new_with_context());

        let mut stored = ExecutionContext::new(&scheme);
        stored.set_field_value_from_name("actual", "alice").unwrap();

        let name = Box::<str>::from("alice");
        let mut values = VariableValues::new(&variables);
        values
            .set(
                variables.get("name").unwrap(),
                Some(LhsValue::from(name.as_ref())),
            )
            .unwrap();
        let borrowed = VariableContext::new(&stored, Some(&values));
        assert_eq!(filter.execute(&borrowed), Ok(true));

        let mut other_values = VariableValues::new(&variables);
        other_values
            .set(variables.get("name").unwrap(), Some(LhsValue::from("bob")))
            .unwrap();
        assert_eq!(
            filter.execute(&VariableContext::new(&stored, Some(&other_values))),
            Ok(false)
        );
        let different_scheme =
            VariableScheme::new(&scheme, [("name".to_owned(), Type::Bytes)]).unwrap();
        let different_values = VariableValues::new(&different_scheme);
        assert_eq!(
            filter.execute(&VariableContext::new(&stored, Some(&different_values))),
            Err(SchemeMismatchError)
        );
        let unassigned_values = VariableValues::new(&variables);
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                filter.execute(&VariableContext::new(&stored, Some(&unassigned_values)))
            }))
            .is_err()
        );
    }

    #[test]
    fn test_assigned_nil_uses_optional_field_semantics() {
        for nil_not_equal_behavior in [true, false] {
            let mut builder = SchemeBuilder::new();
            builder.set_nil_not_equal_behavior(nil_not_equal_behavior);
            let scheme = prefixed_scheme(builder);
            let variables =
                VariableScheme::new(&scheme, [("number".to_owned(), Type::Int)]).unwrap();
            let parser = crate::FilterParser::with_variables(&scheme, &variables);
            let equals = parser.parse("cf.var.number == 1").unwrap().compile();
            let not_equals = parser.parse("cf.var.number != 1").unwrap().compile();
            let value = parser.parse_value("cf.var.number").unwrap().compile();
            let mut ctx = ExecutionContext::new(&scheme);
            let mut values = VariableValues::new(&variables);
            values.set(variables.get("number").unwrap(), None).unwrap();
            ctx.replace_variable_values(Some(values));
            assert_eq!(equals.execute(&ctx), Ok(false));
            assert_eq!(not_equals.execute(&ctx), Ok(nil_not_equal_behavior));
            assert_eq!(value.execute(&ctx), Ok(Err(Type::Int)));
        }
    }

    #[test]
    fn variables_work_on_both_comparison_sides() {
        let mut builder = Scheme! { count: Int, host: Bytes };
        builder
            .add_function("concat", crate::ConcatFunction::new())
            .unwrap();
        let scheme = prefixed_scheme(builder);
        let variables = VariableScheme::new(
            &scheme,
            [
                ("number".to_owned(), Type::Int),
                ("name".to_owned(), Type::Bytes),
            ],
        )
        .unwrap();
        let parser = crate::FilterParser::with_variables(&scheme, &variables);
        let left = parser.parse("cf.var.number == count").unwrap().compile();
        let right = parser.parse("count == cf.var.number").unwrap().compile();
        let bytes = parser.parse("host == cf.var.name").unwrap().compile();
        let function = parser
            .parse("concat(cf.var.name, \".\") == \"example.com.\"")
            .unwrap()
            .compile();
        assert!(
            parser
                .parse("concat(cf.var.unknown, \".\") == \"example.com.\"")
                .unwrap_err()
                .is_unknown_variable()
        );
        let mut ctx = ExecutionContext::new(&scheme);
        ctx.set_field_value_from_name("count", 42).unwrap();
        ctx.set_field_value_from_name("host", "example.com")
            .unwrap();
        let mut values = VariableValues::new(&variables);
        values
            .set(
                variables.get("number").unwrap(),
                Some(LhsValue::from(42i64)),
            )
            .unwrap();
        values
            .set(
                variables.get("name").unwrap(),
                Some(LhsValue::from("example.com")),
            )
            .unwrap();
        ctx.replace_variable_values(Some(values));
        assert_eq!(left.execute(&ctx), Ok(true));
        assert_eq!(right.execute(&ctx), Ok(true));
        assert_eq!(bytes.execute(&ctx), Ok(true));
        assert_eq!(function.execute(&ctx), Ok(true));
    }

    #[test]
    fn test_configurable_prefix_and_malformed_references() {
        let mut builder = Scheme! { actual: Int };
        builder.set_variable_prefix("tenant.vars").unwrap();
        let scheme = builder.build();
        assert_eq!(scheme.variable_prefix(), "tenant.vars.");
        let variables = VariableScheme::new(&scheme, [("number".to_owned(), Type::Int)]).unwrap();
        assert_eq!(
            variables.get("number").unwrap().to_owned().to_string(),
            "tenant.vars.number"
        );
        let parser = crate::FilterParser::with_variables(&scheme, &variables);
        let ast = parser.parse("actual == tenant.vars.number").unwrap();
        assert!(
            serde_json::to_string(&ast)
                .unwrap()
                .contains("tenant.vars.number")
        );
        assert!(
            parser
                .parse("tenant.vars.missing == 1")
                .unwrap_err()
                .is_unknown_variable()
        );

        for reference in [
            "tenant.vars.1bad",
            "tenant.vars.number.extra",
            "tenant.vars.",
        ] {
            let input = format!("{reference} == 1");
            let error = parser.parse(&input).unwrap_err();
            assert_eq!(
                error.kind,
                crate::lex::LexErrorKind::InvalidVariableReference
            );
            assert_eq!(error.span_start, 0);
            assert_eq!(error.span_len, reference.len());
        }
        assert!(parser.parse("%number == 1").is_err());

        let mut builder = SchemeBuilder::new();
        builder.set_variable_prefix("tenant_var_").unwrap();
        let scheme = builder.build();
        let variables = VariableScheme::new(&scheme, [("number".to_owned(), Type::Int)]).unwrap();
        assert_eq!(
            variables.get("number").unwrap().to_owned().to_string(),
            "tenant_var_.number"
        );
        let parser = crate::FilterParser::with_variables(&scheme, &variables);
        let ast = parser.parse("tenant_var_.number == 1").unwrap();
        assert!(
            serde_json::to_string(&ast)
                .unwrap()
                .contains("tenant_var_.number")
        );
    }

    #[test]
    fn test_variable_prefix_can_be_disabled_and_reserves_exact_prefix() {
        let mut builder = SchemeBuilder::new();
        builder.add_field("cf.var.number", Type::Int).unwrap();
        let scheme = builder.build();
        assert_eq!(scheme.variable_prefix(), "");
        assert_eq!(
            VariableScheme::new(&scheme, [("number".to_owned(), Type::Int)]).unwrap_err(),
            VariableSchemeError::MissingPrefix
        );
        let ast = scheme.parser().parse("cf.var.number == 1").unwrap();
        assert!(ast.uses("cf.var.number").unwrap());

        let mut builder = SchemeBuilder::new();
        assert_eq!(
            builder.set_variable_prefix("cf..var"),
            Err(VariablePrefixError::InvalidPrefix("cf..var".into()))
        );
        assert_eq!(
            builder.set_variable_prefix("cf.var."),
            Err(VariablePrefixError::InvalidPrefix("cf.var.".into()))
        );
        assert_eq!(
            builder.set_variable_prefix("1var_"),
            Err(VariablePrefixError::InvalidPrefix("1var_".into()))
        );
        builder.set_variable_prefix("cf.var").unwrap();
        builder.add_field("cf.var", Type::Int).unwrap();
        for name in ["cf.var.number", "cf.var.other"] {
            assert_eq!(
                builder.add_field(name, Type::Int),
                Err(IdentifierRegistrationError::ReservedForVariables(
                    name.into()
                ))
            );
            assert_eq!(
                builder.add_optional_field(name, Type::Int),
                Err(IdentifierRegistrationError::ReservedForVariables(
                    name.into()
                ))
            );
            assert_eq!(
                builder.add_function(name, crate::ConcatFunction::new()),
                Err(IdentifierRegistrationError::ReservedForVariables(
                    name.into()
                ))
            );
        }
        builder.add_field("cf.variable.number", Type::Int).unwrap();

        let mut builder = SchemeBuilder::new();
        builder.set_variable_prefix("cf.var").unwrap();
        assert_eq!(builder.build().variable_prefix(), "cf.var.");

        let mut builder = SchemeBuilder::new();
        builder.set_variable_prefix("tenant_var_").unwrap();
        assert_eq!(
            builder.add_field("tenant_var_.number", Type::Int),
            Err(IdentifierRegistrationError::ReservedForVariables(
                "tenant_var_.number".into()
            ))
        );
        builder.add_field("tenant_var_number", Type::Int).unwrap();
        builder.set_variable_prefix("").unwrap();
        builder.add_field("tenant_var_.number", Type::Int).unwrap();
        assert_eq!(builder.build().variable_prefix(), "");

        let mut builder = SchemeBuilder::new();
        builder.add_field("cf.var.number", Type::Int).unwrap();
        assert_eq!(
            builder.set_variable_prefix("cf.var"),
            Err(VariablePrefixError::ExistingIdentifier(
                "cf.var.number".into()
            ))
        );
        let mut builder = SchemeBuilder::new();
        builder
            .add_function("cf.var.number", crate::ConcatFunction::new())
            .unwrap();
        assert_eq!(
            builder.set_variable_prefix("cf.var"),
            Err(VariablePrefixError::ExistingIdentifier(
                "cf.var.number".into()
            ))
        );
        let mut builder = SchemeBuilder::new();
        builder
            .add_function("cf.var", crate::ConcatFunction::new())
            .unwrap();
        builder.set_variable_prefix("cf.var").unwrap();
    }
}
