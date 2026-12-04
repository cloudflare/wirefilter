use crate::scheme::{Field, List, Scheme, SchemeMismatchError};
use crate::types::{GetType, LhsValue, LhsValueSeed, Type, TypeMismatchError};
use crate::{FieldRef, ListMatcher, ListRef, UnknownFieldError};
use serde::Serialize;
use serde::de::{self, DeserializeSeed, Deserializer, MapAccess, SeqAccess, Visitor};
use serde::ser::{SerializeMap, SerializeSeq, Serializer};
use std::borrow::Cow;
use std::fmt;
use std::fmt::Debug;
use std::marker::PhantomData;
use thiserror::Error;

/// An error that occurs when setting the field value in the [`crate::ExecutionContext`].
#[derive(Debug, PartialEq, Eq, Error)]
pub enum SetFieldValueError {
    /// An error that occurs when trying to assign a value of the wrong type to a field.
    #[error("{0}")]
    TypeMismatch(#[source] TypeMismatchError),

    /// An error that occurs when trying to set the value of a field from a different scheme.
    #[error("{0}")]
    SchemeMismatch(#[source] SchemeMismatchError),

    /// An error that occurs when specifying an unknown field name.
    #[error("{0}")]
    UnknownField(#[source] UnknownFieldError),
}

/// An error that occurs when previously defined list gets redefined.
#[derive(Debug, PartialEq, Eq, Error)]
#[error("Invalid list matcher {matcher} for list {list}")]
pub struct InvalidListMatcherError {
    matcher: Box<str>,
    list: Box<str>,
}

/// An execution context stores an associated [`struct@crate::Scheme`] and a
/// set of runtime values to execute [`crate::Filter`] against.
///
/// It acts as a map in terms of public API, but provides a constant-time
/// index-based access to values for a filter during execution.
#[derive(Debug, PartialEq)]
pub struct ExecutionContext<'e, U = ()> {
    scheme: Scheme,
    values: Box<[Option<LhsValue<'e>>]>,
    list_matchers: Box<[Box<dyn ListMatcher>]>,
    user_data: U,
}

impl<'e, U> ExecutionContext<'e, U> {
    /// Creates an execution context associated with a given scheme.
    ///
    /// This scheme will be used for resolving any field names and indices.
    pub fn new(scheme: &Scheme) -> Self
    where
        U: Default,
    {
        Self::new_with(scheme, Default::default)
    }

    /// Creates an execution context associated with a given scheme.
    ///
    /// This scheme will be used for resolving any field names and indices.
    pub fn new_with(scheme: &Scheme, f: impl FnOnce() -> U) -> Self {
        ExecutionContext {
            scheme: scheme.clone(),
            values: vec![None; scheme.field_count()].into(),
            list_matchers: scheme
                .lists()
                .map(|list| list.definition().new_matcher())
                .collect(),
            user_data: f(),
        }
    }

    /// Returns the associated scheme.
    pub fn scheme(&self) -> &Scheme {
        &self.scheme
    }

    /// Sets a runtime value for a given field name.
    pub fn set_field_value<'v: 'e, V: Into<LhsValue<'v>>>(
        &mut self,
        field: FieldRef<'_>,
        value: V,
    ) -> Result<Option<LhsValue<'e>>, SetFieldValueError> {
        if self.scheme != *field.scheme() {
            return Err(SetFieldValueError::SchemeMismatch(SchemeMismatchError));
        }
        let value = value.into();

        let field_type = field.get_type();
        let value_type = value.get_type();

        if field_type == value_type {
            Ok(self.values[field.index()].replace(value))
        } else {
            Err(SetFieldValueError::TypeMismatch(TypeMismatchError {
                expected: field_type.into(),
                actual: value_type,
            }))
        }
    }

    /// Clears a field's runtime value, returning the previous value.
    pub fn clear_field_value(
        &mut self,
        field: FieldRef<'_>,
    ) -> Result<Option<LhsValue<'e>>, SchemeMismatchError> {
        if self.scheme != *field.scheme() {
            return Err(SchemeMismatchError);
        }
        Ok(self.values[field.index()].take())
    }

    /// Sets a runtime value for a given field name.
    pub fn set_field_value_from_name<'v: 'e, V: Into<LhsValue<'v>>>(
        &mut self,
        name: &str,
        value: V,
    ) -> Result<Option<LhsValue<'e>>, SetFieldValueError> {
        let field = self
            .scheme
            .get_field(name)
            .map_err(SetFieldValueError::UnknownField)?;
        let value = value.into();

        let field_type = field.get_type();
        let value_type = value.get_type();

        if field_type == value_type {
            Ok(self.values[field.index()].replace(value))
        } else {
            Err(SetFieldValueError::TypeMismatch(TypeMismatchError {
                expected: field_type.into(),
                actual: value_type,
            }))
        }
    }

    #[inline]
    pub(crate) fn get_field_value_unchecked(&self, field: &Field) -> Option<&LhsValue<'_>> {
        // This is safe because this code is reachable only from Filter::execute
        // which already performs the scheme compatibility check, but check that
        // invariant holds in the future at least in the debug mode.
        debug_assert!(self.scheme() == field.scheme());

        // For now we panic in this, but later we are going to align behaviour
        // with wireshark: resolve all subexpressions that don't have RHS value
        // to `false`.
        match self.values[field.index()].as_ref() {
            Some(value) => Some(value),
            None => {
                if field.optional() {
                    None
                } else {
                    panic!(
                        "Field {} was registered as mandatory but not given a value",
                        field.name()
                    );
                }
            }
        }
    }

    /// Get the value of a field.
    pub fn get_field_value(&self, field: FieldRef<'_>) -> Option<&LhsValue<'_>> {
        assert!(self.scheme() == field.scheme());

        self.values[field.index()].as_ref()
    }

    #[inline]
    pub(crate) fn get_list_matcher_unchecked(&self, list: &List) -> &dyn ListMatcher {
        debug_assert!(self.scheme() == list.scheme());

        &*self.list_matchers[list.index()]
    }

    /// Get the list matcher object for the specified list type.
    pub fn get_list_matcher(&self, list: ListRef<'_>) -> &dyn ListMatcher {
        assert!(self.scheme() == list.scheme());

        &*self.list_matchers[list.index()]
    }

    /// Get the list matcher object for the specified type.
    pub fn get_list_matcher_from_type(&self, ty: &Type) -> Option<&dyn ListMatcher> {
        let list = self.scheme.get_list(ty)?;
        Some(&*self.list_matchers[list.index()])
    }

    /// Get the list matcher object for the specified list type.
    pub fn get_list_matcher_mut(&mut self, list: ListRef<'_>) -> &mut dyn ListMatcher {
        assert!(self.scheme() == list.scheme());

        &mut *self.list_matchers[list.index()]
    }

    /// Get the list matcher object for the specified type.
    pub fn get_list_matcher_mut_from_type(&mut self, ty: &Type) -> Option<&mut dyn ListMatcher> {
        let list = self.scheme.get_list(ty)?;
        Some(&mut *self.list_matchers[list.index()])
    }

    /// Get immutable reference to user data stored in
    /// this execution context with [`ExecutionContext::new_with`].
    #[inline]
    pub fn get_user_data(&self) -> &U {
        &self.user_data
    }

    /// Get mutable reference to user data stored in
    /// this execution context with [`ExecutionContext::new_with`].
    #[inline]
    pub fn get_user_data_mut(&mut self) -> &mut U {
        &mut self.user_data
    }

    /// Extract all values and list data into a new [`ExecutionContext`].
    #[inline]
    pub fn take_with<T>(self, default: impl Fn(U) -> T) -> ExecutionContext<'e, T> {
        ExecutionContext {
            scheme: self.scheme,
            values: self.values,
            list_matchers: self.list_matchers,
            user_data: default(self.user_data),
        }
    }

    /// Temporarily borrow all values and list data into a new [`ExecutionContext`].
    #[inline]
    pub fn borrow_with<T>(&mut self, user_data: T) -> ExecutionContextGuard<'_, 'e, U, T> {
        ExecutionContextGuard::new(self, user_data)
    }

    /// Clone the current [`ExecutionContext`] into a new one.
    #[inline]
    pub fn clone_with<T>(&self, user_data: T) -> ExecutionContext<'e, T> {
        ExecutionContext {
            scheme: self.scheme.clone(),
            values: self.values.clone(),
            list_matchers: self.list_matchers.clone(),
            user_data,
        }
    }

    /// Clears the execution context, removing all values and lists
    /// while retaining the allocated memory.
    #[inline]
    pub fn clear(&mut self) {
        self.values.iter_mut().for_each(|value| *value = None);
        self.list_matchers
            .iter_mut()
            .for_each(|list_matcher| list_matcher.clear());
    }
}

impl<U> ExecutionContextReader for ExecutionContext<'_, U> {
    type UserData = U;

    #[inline]
    fn get_field_value_unchecked(&self, field: &Field) -> Option<&LhsValue<'_>> {
        ExecutionContext::get_field_value_unchecked(self, field)
    }

    #[inline]
    fn get_list_matcher_unchecked(&self, list: &List) -> &dyn ListMatcher {
        ExecutionContext::get_list_matcher_unchecked(self, list)
    }

    #[inline]
    fn scheme(&self) -> &Scheme {
        ExecutionContext::scheme(self)
    }

    #[inline]
    fn get_field_value(&self, field: FieldRef<'_>) -> Option<&LhsValue<'_>> {
        ExecutionContext::get_field_value(self, field)
    }

    #[inline]
    fn get_list_matcher(&self, list: ListRef<'_>) -> &dyn ListMatcher {
        ExecutionContext::get_list_matcher(self, list)
    }

    #[inline]
    fn get_user_data(&self) -> &U {
        ExecutionContext::get_user_data(self)
    }
}

/// Guard over a temporarily borrowed [`ExecutionContext`].
/// When the guard is dropped, the original [`ExecutionContext`]
/// is restored.
pub struct ExecutionContextGuard<'a, 'e, U, T> {
    old: &'a mut ExecutionContext<'e, U>,
    new: ExecutionContext<'e, T>,
}

impl<'a, 'e, U, T> ExecutionContextGuard<'a, 'e, U, T> {
    fn new(old: &'a mut ExecutionContext<'e, U>, user_data: T) -> Self {
        let scheme = old.scheme().clone();
        let values = std::mem::take(&mut old.values);
        let list_matchers = std::mem::take(&mut old.list_matchers);

        let new = ExecutionContext {
            scheme,
            values,
            list_matchers,
            user_data,
        };

        Self { old, new }
    }
}

impl<'e, U, T> std::ops::Deref for ExecutionContextGuard<'_, 'e, U, T> {
    type Target = ExecutionContext<'e, T>;

    fn deref(&self) -> &Self::Target {
        &self.new
    }
}

impl<U, T> std::ops::DerefMut for ExecutionContextGuard<'_, '_, U, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.new
    }
}

impl<U, T> Drop for ExecutionContextGuard<'_, '_, U, T> {
    fn drop(&mut self) {
        self.old.values = std::mem::take(&mut self.new.values);
        self.old.list_matchers = std::mem::take(&mut self.new.list_matchers);
    }
}

struct ListMatcherData<'a>(ListRef<'a>);

impl<'de> DeserializeSeed<'de> for ListMatcherData<'_> {
    type Value = Box<dyn ListMatcher>;

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: Deserializer<'de>,
    {
        use serde::de::Error;

        let mut erased = <dyn erased_serde::Deserializer<'_>>::erase(deserializer);
        self.0
            .definition()
            .deserialize_matcher(self.0.get_type(), &mut erased)
            .map_err(D::Error::custom)
    }
}

struct ListMatcherEntry<'a>(&'a Scheme, &'a mut [Box<dyn ListMatcher>]);

impl<'de> DeserializeSeed<'de> for ListMatcherEntry<'_> {
    type Value = ();

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct ListMatcherEntryVisitor<'a>(&'a Scheme, &'a mut [Box<dyn ListMatcher>]);

        impl<'de> Visitor<'de> for ListMatcherEntryVisitor<'_> {
            type Value = ();

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(formatter, "list matcher data")
            }

            fn visit_map<M>(self, mut access: M) -> Result<(), M::Error>
            where
                M: MapAccess<'de>,
            {
                use serde::de::Error;

                let Some(key) = access.next_key::<Cow<'_, str>>()? else {
                    return Err(M::Error::missing_field("type"));
                };

                if key != "type" {
                    return Err(M::Error::unknown_field(&key, &["type", "data"]));
                }

                let ty = access.next_value::<Type>()?;

                let Some(list) = self.0.get_list(&ty) else {
                    return Err(M::Error::custom(format!("no list defined for type {ty}")));
                };

                let Some(key) = access.next_key::<Cow<'_, str>>()? else {
                    return Err(M::Error::missing_field("data"));
                };

                if key != "data" {
                    return Err(M::Error::unknown_field(&key, &["type", "data"]));
                }

                let matcher = access.next_value_seed(ListMatcherData(list))?;

                self.1[list.index()] = matcher;

                Ok(())
            }
        }

        const FIELDS: &[&str] = &["type", "data"];
        deserializer.deserialize_struct(
            "ListMatcher",
            FIELDS,
            ListMatcherEntryVisitor(self.0, self.1),
        )
    }
}

struct ListMatcherSlice<'a>(&'a Scheme, &'a mut [Box<dyn ListMatcher>]);

impl<'de> DeserializeSeed<'de> for ListMatcherSlice<'_> {
    type Value = ();

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct ListMatcherSliceVisitor<'a>(&'a Scheme, &'a mut [Box<dyn ListMatcher>]);

        impl<'de> Visitor<'de> for ListMatcherSliceVisitor<'_> {
            type Value = ();

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(formatter, "a list of list matcher data")
            }

            fn visit_seq<S>(self, mut access: S) -> Result<(), S::Error>
            where
                S: SeqAccess<'de>,
            {
                while let Some(()) = access.next_element_seed(ListMatcherEntry(self.0, self.1))? {}

                Ok(())
            }
        }

        deserializer.deserialize_seq(ListMatcherSliceVisitor(self.0, self.1))
    }
}

impl Serialize for ListMatcherSlice<'_> {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        #[derive(Serialize)]
        struct TypedListMatcher<'a> {
            #[serde(rename = "type")]
            ty: Type,
            data: &'a dyn erased_serde::Serialize,
        }

        let mut seq = serializer.serialize_seq(Some(self.1.len()))?;
        for list in self.0.lists() {
            let matcher = &*self.1[list.index()] as &dyn erased_serde::Serialize;
            seq.serialize_element(&TypedListMatcher {
                ty: list.get_type(),
                data: matcher,
            })?;
        }
        seq.end()
    }
}

impl<'de, U> DeserializeSeed<'de> for &mut ExecutionContext<'de, U> {
    type Value = ();

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct ExecutionContextVisitor<'de, 'a, U>(&'a mut ExecutionContext<'de, U>);

        impl<'de, U> Visitor<'de> for ExecutionContextVisitor<'de, '_, U> {
            type Value = ();

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(formatter, "a serialized execution context")
            }

            fn visit_map<M>(self, mut access: M) -> Result<(), M::Error>
            where
                M: MapAccess<'de>,
            {
                while let Some(key) = access.next_key::<Cow<'_, str>>()? {
                    if key == "$lists" {
                        // Deserialize lists
                        access.next_value_seed(ListMatcherSlice(
                            &self.0.scheme,
                            &mut self.0.list_matchers,
                        ))?;
                    } else {
                        let field = self
                            .0
                            .scheme
                            .get_field(&key)
                            .map_err(|_| de::Error::custom(format!("unknown field: {key}")))?;
                        let value = access
                            .next_value_seed::<LhsValueSeed<'_>>(LhsValueSeed(&field.get_type()))?;
                        self.0
                            .set_field_value_from_name(&key, value)
                            .map_err(|e| match e {
                                SetFieldValueError::UnknownField(UnknownFieldError) => {
                                    de::Error::custom(format!("unknown field name `{key}`",))
                                }
                                SetFieldValueError::TypeMismatch(e) => de::Error::custom(format!(
                                    "invalid type: {:?}, expected {:?}",
                                    e.actual, e.expected
                                )),
                                SetFieldValueError::SchemeMismatch(_) => unreachable!(),
                            })?;
                    }
                }

                Ok(())
            }
        }

        deserializer.deserialize_map(ExecutionContextVisitor(self))
    }
}

impl<U> Serialize for ExecutionContext<'_, U> {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let mut map = serializer.serialize_map(Some(self.values.len()))?;
        for field in self.scheme().fields() {
            if let Some(Some(value)) = self.values.get(field.index()) {
                map.serialize_entry(field.name(), value)?;
            }
        }

        struct ListMatcherSlice<'a>(&'a Scheme, &'a [Box<dyn ListMatcher>]);

        #[derive(Serialize)]
        struct TypedListMatcher<'a> {
            #[serde(rename = "type")]
            ty: Type,
            data: &'a dyn erased_serde::Serialize,
        }

        impl Serialize for ListMatcherSlice<'_> {
            fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
            where
                S: Serializer,
            {
                let mut seq = serializer.serialize_seq(Some(self.1.len()))?;
                for list in self.0.lists() {
                    let matcher = &*self.1[list.index()] as &dyn erased_serde::Serialize;
                    seq.serialize_element(&TypedListMatcher {
                        ty: list.get_type(),
                        data: matcher,
                    })?;
                }
                seq.end()
            }
        }

        if !self.list_matchers.is_empty() {
            map.serialize_entry(
                "$lists",
                &ListMatcherSlice(&self.scheme, &self.list_matchers),
            )?;
        }
        map.end()
    }
}

/// Read access to the runtime data used when evaluating filters.
///
/// Implement this trait on an application context to expose its scheme, field
/// values, list matchers, and user data. Implement [`ContextFamily`] on a marker
/// type to compile filters for that context. [`ExecutionContext`] provides the
/// default implementation, and references to any implementation also implement
/// this trait.
///
/// # Values and lifetimes
///
/// Returned references borrow `self`, independently of the lifetime of the
/// field or list handle. Field values may own their contents or borrow request
/// data; neither requires copying into an [`ExecutionContext`]. The inner
/// lifetime of the returned [`LhsValue`] is also tied to the borrow of `self`.
///
/// This read interface permits borrowed user-data types. Compiled filters use
/// [`ContextFamily::UserData`], whose type must be `'static`; a context can still
/// borrow an instance of that user-data type for one evaluation.
///
/// # Implementation contract
///
/// - The scheme must describe the fields and lists exposed by the context.
///   Clones of the same [`struct@Scheme`] share its identity; independently constructed
///   schemes are not interchangeable even when their definitions are identical.
/// - Present field values must have their registered Wirefilter types.
/// - Checked field and list getters must reject handles from another scheme.
/// - An unset field returns `None` from the checked getter, including a mandatory
///   field. The execution accessor additionally rejects missing mandatory fields.
///
/// The default execution accessors enforce these checks through the checked
/// getters. Implementations may override them to avoid repeated scheme checks
/// after [`crate::Filter::execute`] or [`crate::FilterValue::execute`] has checked
/// compatibility. They must preserve the missing-mandatory-field behavior.
///
/// Storage, population, mutation, and user-data preparation are application
/// responsibilities. This trait requires neither `Send` nor `Sync`; the caller
/// must satisfy any threading requirements of the environment running a filter.
pub trait ExecutionContextReader {
    /// Application data available to custom evaluation logic.
    type UserData;

    /// Returns the scheme describing this context's fields and lists.
    fn scheme(&self) -> &Scheme;

    /// Returns a field's value, or `None` if it has not been provided.
    ///
    /// A returned value must have the type registered for `field`. An unset
    /// mandatory field also returns `None`; checking whether an expression
    /// requires that value is the evaluator's responsibility.
    ///
    /// # Panics
    ///
    /// Panics if `field` belongs to a different scheme.
    fn get_field_value(&self, field: FieldRef<'_>) -> Option<&LhsValue<'_>>;

    /// Returns the matcher for a registered list type.
    ///
    /// # Panics
    ///
    /// Panics if `list` belongs to a different scheme.
    fn get_list_matcher(&self, list: ListRef<'_>) -> &dyn ListMatcher;

    /// Returns the matcher for `ty`, or `None` if no list is registered for it.
    #[inline]
    fn get_list_matcher_from_type(&self, ty: &Type) -> Option<&dyn ListMatcher> {
        let list = self.scheme().get_list(ty)?;
        Some(self.get_list_matcher(list))
    }

    /// Returns the application data associated with this context.
    fn get_user_data(&self) -> &Self::UserData;

    /// Reads a field during evaluation after scheme compatibility was checked.
    ///
    /// The caller must supply a field from this context's scheme. Implementations
    /// may omit that check, but must still panic if a mandatory field is absent.
    /// The default implementation delegates to the checked accessor.
    ///
    /// # Panics
    ///
    /// Panics if a mandatory field has not been provided. May also panic for a
    /// field from a different scheme.
    #[inline]
    fn get_field_value_unchecked(&self, field: &Field) -> Option<&LhsValue<'_>> {
        debug_assert!(self.scheme() == field.scheme());
        match self.get_field_value(field.as_ref()) {
            Some(value) => Some(value),
            None if field.optional() => None,
            None => panic!(
                "Field {} was registered as mandatory but not given a value",
                field.name()
            ),
        }
    }

    /// Reads a list matcher after scheme compatibility was checked.
    ///
    /// The caller must supply a list from this context's scheme. Implementations
    /// may omit that check. The default delegates to the checked accessor.
    ///
    /// # Panics
    ///
    /// May panic if the list belongs to a different scheme.
    #[inline]
    fn get_list_matcher_unchecked(&self, list: &List) -> &dyn ListMatcher {
        debug_assert!(self.scheme() == list.scheme());
        self.get_list_matcher(list.as_ref())
    }
}

impl<C: ExecutionContextReader + ?Sized> ExecutionContextReader for &C {
    type UserData = C::UserData;

    #[inline]
    fn scheme(&self) -> &Scheme {
        (**self).scheme()
    }

    #[inline]
    fn get_field_value(&self, field: FieldRef<'_>) -> Option<&LhsValue<'_>> {
        (**self).get_field_value(field)
    }

    #[inline]
    fn get_list_matcher(&self, list: ListRef<'_>) -> &dyn ListMatcher {
        (**self).get_list_matcher(list)
    }

    #[inline]
    fn get_list_matcher_from_type(&self, ty: &Type) -> Option<&dyn ListMatcher> {
        (**self).get_list_matcher_from_type(ty)
    }

    #[inline]
    fn get_user_data(&self) -> &Self::UserData {
        (**self).get_user_data()
    }

    #[inline]
    fn get_field_value_unchecked(&self, field: &Field) -> Option<&LhsValue<'_>> {
        (**self).get_field_value_unchecked(field)
    }

    #[inline]
    fn get_list_matcher_unchecked(&self, list: &List) -> &dyn ListMatcher {
        (**self).get_list_matcher_unchecked(list)
    }
}

/// Identifies the context type a compiler targets for each request-data lifetime.
///
/// [`ExecutionContextReader`] describes reads from a context instance. `ContextFamily`
/// connects that implementation to compilation through [`Self::Context`], for
/// example `type Context<'data> = RequestContext<'data>`. The marker identifies
/// one context type across borrow lifetimes; it does not group runtime contexts.
///
/// Compiled filters are parameterized by this marker and accept a fresh context
/// borrow on each execution. Field and list reads use static dispatch. No context
/// instance is retained by the compiled filter.
///
/// The request-data lifetime is independent of the shorter borrow used for an
/// evaluation. Returned field references and computed [`LhsValue`]s are tied to
/// that evaluation borrow, so a filter can outlive the requests it evaluates.
/// The `'static` bounds on this trait and [`Self::UserData`] apply to their types,
/// not to individual requests, context values, or user-data instances.
///
/// # Borrowed request context
///
/// This example reuses stored scheme/list/user-data state while reading a field
/// directly from each request. The filter is compiled before either request.
///
/// ```
/// use wirefilter::{
///     ContextFamily, DefaultCompiler, ExecutionContext, ExecutionContextReader, FieldRef,
///     LhsValue, ListMatcher, ListRef, Scheme,
/// };
///
/// struct RequestContext<'data> {
///     state: &'data ExecutionContext<'static>,
///     host: &'data LhsValue<'data>,
/// }
///
/// impl ExecutionContextReader for RequestContext<'_> {
///     type UserData = ();
///
///     fn scheme(&self) -> &Scheme {
///         self.state.scheme()
///     }
///
///     fn get_field_value(&self, field: FieldRef<'_>) -> Option<&LhsValue<'_>> {
///         assert_eq!(self.scheme(), field.scheme());
///         match field.name() {
///             "host" => Some(self.host),
///             _ => None,
///         }
///     }
///
///     fn get_list_matcher(&self, list: ListRef<'_>) -> &dyn ListMatcher {
///         self.state.get_list_matcher(list)
///     }
///
///     fn get_user_data(&self) -> &() {
///         self.state.get_user_data()
///     }
/// }
///
/// struct RequestContextFamily;
/// impl ContextFamily for RequestContextFamily {
///     type Context<'data> = RequestContext<'data>;
///     type UserData = ();
/// }
///
/// let scheme = Scheme! { host: Bytes }.build();
/// let filter = scheme
///     .parse(r#"host == "example.com""#)
///     .unwrap()
///     .compile_with_compiler(&mut DefaultCompiler::<RequestContextFamily>::new_with_context());
/// let state = ExecutionContext::new(&scheme);
/// for (host, expected) in [("example.com", true), ("example.net", false)] {
///     let host = Box::<str>::from(host);
///     let value = LhsValue::from(host.as_bytes());
///     let context = RequestContext {
///         state: &state,
///         host: &value,
///     };
///     assert_eq!(filter.execute(&context).unwrap(), expected);
/// }
/// ```
///
/// # Owned and stored contexts
///
/// A context type that contains no request borrows can map every lifetime to the
/// same type: `type Context<'data> = OwnedContext`. It still implements
/// [`ExecutionContextReader`] and supplies the same user-data type as its marker.
///
/// [`ExecutionContextFamily<U>`] selects [`ExecutionContext<'data, U>`]. Compiled
/// expressions and filters default to `ExecutionContextFamily<()>`;
/// [`crate::FilterAst::compile`] uses that default. To use stored values with
/// custom user data, select `ExecutionContextFamily<MyUserData>`.
/// [`crate::DefaultCompiler::new`] can infer its stored user-data type from use.
/// Custom compilers select their marker through [`crate::Compiler::ContextFamily`].
pub trait ContextFamily: 'static {
    /// Data available to compiler customizations during execution.
    type UserData: 'static;

    /// Context whose field values may borrow application data for `'data`.
    type Context<'data>: ExecutionContextReader<UserData = Self::UserData>;
}

/// Selects the stored [`ExecutionContext`] for each request-data lifetime.
///
/// `ExecutionContextFamily<U>::Context<'data>` is `ExecutionContext<'data, U>`.
/// This marker is the default on compiled filters and expressions; constructing
/// a context still uses [`ExecutionContext::new`] or [`ExecutionContext::new_with`].
pub struct ExecutionContextFamily<U = ()>(PhantomData<fn() -> U>);

impl<U: 'static> ContextFamily for ExecutionContextFamily<U> {
    type Context<'data> = ExecutionContext<'data, U>;
    type UserData = U;
}

#[test]
fn test_clear_field_value() {
    let scheme = Scheme! { body: Bytes, flag: Bool }.build();
    let foreign_scheme = Scheme! { body: Bytes }.build();
    let body = scheme.get_field("body").unwrap();
    let flag = scheme.get_field("flag").unwrap();
    let mut ctx = ExecutionContext::<()>::new(&scheme);
    ctx.set_field_value(body, "payload").unwrap();
    ctx.set_field_value(flag, true).unwrap();

    assert_eq!(
        ctx.clear_field_value(foreign_scheme.get_field("body").unwrap()),
        Err(SchemeMismatchError),
    );
    assert_eq!(ctx.get_field_value(body), Some(&LhsValue::from("payload")));
    assert_eq!(
        ctx.clear_field_value(body),
        Ok(Some(LhsValue::from("payload")))
    );
    assert_eq!(ctx.get_field_value(body), None);
    assert_eq!(ctx.get_field_value(flag), Some(&LhsValue::Bool(true)));
    assert_eq!(ctx.clear_field_value(body), Ok(None));
    ctx.set_field_value(body, "replacement").unwrap();
    assert_eq!(
        ctx.get_field_value(body),
        Some(&LhsValue::from("replacement"))
    );
}

#[test]
fn test_field_value_type_mismatch() {
    use crate::types::Type;

    let scheme = Scheme! { foo: Int }.build();

    let mut ctx = ExecutionContext::<()>::new(&scheme);

    assert_eq!(
        ctx.set_field_value(scheme.get_field("foo").unwrap(), LhsValue::Bool(false)),
        Err(SetFieldValueError::TypeMismatch(TypeMismatchError {
            expected: Type::Int.into(),
            actual: Type::Bool,
        }))
    );
}

#[test]
fn test_scheme_mismatch() {
    let scheme = Scheme! { foo: Bool }.build();

    let mut ctx = ExecutionContext::<()>::new(&scheme);

    let scheme2 = Scheme! { foo: Bool }.build();

    assert_eq!(
        ctx.set_field_value(scheme2.get_field("foo").unwrap(), LhsValue::Bool(false)),
        Err(SetFieldValueError::SchemeMismatch(SchemeMismatchError {}))
    );
}

#[test]
fn test_serde() {
    use crate::lhs_types::{Array, TypedMap};
    use std::net::IpAddr;
    use std::str::FromStr;

    let scheme = Scheme! {
        bool: Bool,
        ip: Ip,
        str: Bytes,
        bytes: Bytes,
        num: Int,
        min_num: Int,
        max_num: Int,
        arr: Array(Bool),
        map: Map(Int),
    }
    .build();

    let mut ctx = ExecutionContext::<()>::new(&scheme);

    assert_eq!(
        ctx.set_field_value(scheme.get_field("bool").unwrap(), LhsValue::Bool(false)),
        Ok(None),
    );

    assert_eq!(
        ctx.set_field_value(
            scheme.get_field("ip").unwrap(),
            LhsValue::Ip(IpAddr::from_str("127.0.0.1").unwrap())
        ),
        Ok(None),
    );

    assert_eq!(
        ctx.set_field_value(scheme.get_field("str").unwrap(), "a string"),
        Ok(None),
    );
    assert_eq!(
        ctx.set_field_value(scheme.get_field("bytes").unwrap(), &b"a\xFF\xFFb"[..]),
        Ok(None),
    );

    assert_eq!(
        ctx.set_field_value(scheme.get_field("num").unwrap(), 42),
        Ok(None),
    );

    assert_eq!(
        ctx.set_field_value(scheme.get_field("min_num").unwrap(), i64::MIN),
        Ok(None),
    );

    assert_eq!(
        ctx.set_field_value(scheme.get_field("max_num").unwrap(), i64::MAX),
        Ok(None),
    );

    assert_eq!(
        ctx.set_field_value(scheme.get_field("arr").unwrap(), {
            Array::from_iter([false, true])
        }),
        Ok(None),
    );

    assert_eq!(
        ctx.set_field_value(scheme.get_field("map").unwrap(), {
            let mut map = TypedMap::<i64>::new();
            map.insert(b"leet".to_vec().into(), 1337);
            map.insert(b"tabs".to_vec().into(), 25);
            map
        }),
        Ok(None),
    );

    let json = assert_json!(
        ctx,
        {
            "bool": false,
            "ip": "127.0.0.1",
            "str": "a string",
            "bytes": [97, 255, 255, 98],
            "num": 42,
            "min_num": i64::MIN,
            "max_num": i64::MAX,
            "arr": [false, true],
            "map": {
                "leet": 1337,
                "tabs": 25,
            }
        }
    )
    .to_string();

    let mut ctx2 = ExecutionContext::new(&scheme);
    let mut deserializer = serde_json::Deserializer::from_str(&json);
    ctx2.deserialize(&mut deserializer).unwrap();
    assert_eq!(ctx, ctx2);

    let mut ctx2 = ExecutionContext::new(&scheme);
    let mut deserializer = serde_json::Deserializer::from_slice(json.as_bytes());
    ctx2.deserialize(&mut deserializer).unwrap();
    assert_eq!(ctx, ctx2);

    let mut ctx3 = ExecutionContext::new(&scheme);
    let mut deserializer = serde_json::Deserializer::from_reader(json.as_bytes());
    ctx3.deserialize(&mut deserializer).unwrap();
    assert_eq!(ctx, ctx3);

    assert_eq!(
        ctx.set_field_value(scheme.get_field("map").unwrap(), {
            let mut map = TypedMap::<i64>::new();
            map.insert(b"leet".to_vec().into(), 1337);
            map.insert(b"tabs".to_vec().into(), 25);
            map.insert(b"a\xFF\xFFb".to_vec().into(), 17);
            map
        }),
        Ok(Some({
            let mut map = TypedMap::<i64>::new();
            map.insert(b"leet".to_vec().into(), 1337);
            map.insert(b"tabs".to_vec().into(), 25);
            map.into()
        })),
    );

    let json = assert_json!(
        ctx,
        {
            "bool": false,
            "ip": "127.0.0.1",
            "str": "a string",
            "bytes": [97, 255, 255, 98],
            "num": 42,
            "min_num": i64::MIN,
            "max_num": i64::MAX,
            "arr": [false, true],
            "map": [
                ["leet", 1337],
                ["tabs", 25],
                [[97, 255, 255, 98], 17]
            ]
        }
    )
    .to_string();

    let mut ctx2 = ExecutionContext::new(&scheme);
    let mut deserializer = serde_json::Deserializer::from_str(&json);
    ctx2.deserialize(&mut deserializer).unwrap();
    assert_eq!(ctx, ctx2);

    let mut ctx2 = ExecutionContext::new(&scheme);
    let mut deserializer = serde_json::Deserializer::from_slice(json.as_bytes());
    ctx2.deserialize(&mut deserializer).unwrap();
    assert_eq!(ctx, ctx2);

    let mut ctx3 = ExecutionContext::new(&scheme);
    let mut deserializer = serde_json::Deserializer::from_reader(json.as_bytes());
    ctx3.deserialize(&mut deserializer).unwrap();
    assert_eq!(ctx, ctx3);
}

#[test]
fn test_clear() {
    use std::net::IpAddr;
    use std::str::FromStr;

    let scheme = Scheme! {
        bool: Bool,
        ip: Ip,
    }
    .build();

    let bool_field = scheme.get_field("bool").unwrap();
    let ip_field = scheme.get_field("ip").unwrap();

    let mut ctx = ExecutionContext::<'_, ()>::new(&scheme);

    assert_eq!(
        ctx.set_field_value(bool_field, LhsValue::Bool(false)),
        Ok(None),
    );

    assert_eq!(
        ctx.set_field_value(
            ip_field,
            LhsValue::Ip(IpAddr::from_str("127.0.0.1").unwrap())
        ),
        Ok(None),
    );

    assert_eq!(
        ctx.get_field_value(bool_field),
        Some(&LhsValue::Bool(false))
    );
    assert_eq!(
        ctx.get_field_value(ip_field),
        Some(&LhsValue::Ip(IpAddr::from_str("127.0.0.1").unwrap()))
    );

    ctx.clear();

    assert_eq!(ctx.get_field_value(bool_field), None);
    assert_eq!(ctx.get_field_value(ip_field), None);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bytes, ExecutionContext, NeverList};

    fn scheme() -> Scheme {
        let mut builder = Scheme! { payload: Bytes, missing: Bool };
        builder.add_list(Type::Bytes, NeverList::default()).unwrap();
        builder.build()
    }

    // The result must outlive the temporary field handle without requiring
    // either the context or its user data to be 'static.
    fn read_payload<C: ExecutionContextReader + ?Sized>(ctx: &C) -> &LhsValue<'_> {
        let field = ctx.scheme().get_field("payload").unwrap().to_owned();
        ctx.get_field_value(field.as_ref()).unwrap()
    }

    #[test]
    fn test_borrowed_reads() {
        let scheme = scheme();
        let payload = Box::<str>::from("request payload");
        let user_data = Box::<str>::from("request data");
        let mut stored = ExecutionContext::new_with(&scheme, || user_data.as_ref());
        stored
            .set_field_value_from_name("payload", payload.as_bytes())
            .unwrap();

        let concrete_value = read_payload(&stored);
        let ctx: &dyn ExecutionContextReader<UserData = &str> = &stored;
        let value = read_payload(ctx);
        assert!(std::ptr::eq(concrete_value, value));
        assert!(matches!(value, LhsValue::Bytes(Bytes::Borrowed(_))));
        assert_eq!(value, &LhsValue::from(payload.as_bytes()));
        assert_eq!(ctx.scheme(), &scheme);
        assert_eq!(*ctx.get_user_data(), user_data.as_ref());

        let missing = scheme.get_field("missing").unwrap();
        assert!(!missing.optional());
        assert_eq!(ctx.get_field_value(missing), None);

        let matcher = ctx.get_list_matcher_from_type(&Type::Bytes).unwrap();
        assert!(!matcher.match_value("example", value));
        assert!(ctx.get_list_matcher_from_type(&Type::Int).is_none());
        assert!(std::ptr::eq(
            matcher,
            ctx.get_list_matcher(scheme.get_list(&Type::Bytes).unwrap()),
        ));

        stored.clear();
        assert!(
            ExecutionContextReader::get_field_value(&stored, scheme.get_field("payload").unwrap(),)
                .is_none()
        );
    }

    #[test]
    #[should_panic]
    fn test_field_scheme_mismatch() {
        let stored = ExecutionContext::<()>::new(&scheme());
        let other = scheme();
        ExecutionContextReader::get_field_value(&stored, other.get_field("payload").unwrap());
    }

    #[test]
    #[should_panic]
    fn test_list_scheme_mismatch() {
        let stored = ExecutionContext::<()>::new(&scheme());
        let other = scheme();
        ExecutionContextReader::get_list_matcher(&stored, other.get_list(&Type::Bytes).unwrap());
    }
}
