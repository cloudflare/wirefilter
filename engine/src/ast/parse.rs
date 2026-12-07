use super::{FilterAst, FilterValueAst};
use crate::VariableScheme;
use crate::lex::{LexErrorKind, LexResult, LexWith, complete};
use crate::scheme::Scheme;
use std::cmp::{max, min};
use std::error::Error;
use std::fmt::{self, Debug, Display, Formatter};

/// An opaque filter parsing error associated with the original input.
///
/// For now, you can just print it in a debug or a human-readable fashion.
#[derive(Debug, PartialEq)]
pub struct ParseError<'i> {
    /// The error that occurred when parsing the input
    pub(crate) kind: LexErrorKind,

    /// The input that caused the parse error
    pub(crate) input: &'i str,

    /// The line number on the input where the error occurred
    pub(crate) line_number: usize,

    /// The start of the bad input
    pub(crate) span_start: usize,

    /// The number of characters that span the bad input
    pub(crate) span_len: usize,
}

impl Error for ParseError<'_> {}

impl<'i> ParseError<'i> {
    /// Returns whether parsing failed on an undeclared variable reference.
    pub fn is_unknown_variable(&self) -> bool {
        matches!(self.kind, LexErrorKind::UnknownVariable)
    }

    /// Create a new ParseError for the input, LexErrorKind and span in the
    /// input.
    pub fn new(mut input: &'i str, (kind, span): (LexErrorKind, &'i str)) -> Self {
        let input_range = input.as_ptr() as usize..=input.as_ptr() as usize + input.len();
        assert!(
            input_range.contains(&(span.as_ptr() as usize))
                && input_range.contains(&(span.as_ptr() as usize + span.len()))
        );
        let mut span_start = span.as_ptr() as usize - input.as_ptr() as usize;

        let (line_number, line_start) = input[..span_start]
            .match_indices('\n')
            .map(|(pos, _)| pos + 1)
            .scan(0, |line_number, line_start| {
                *line_number += 1;
                Some((*line_number, line_start))
            })
            .last()
            .unwrap_or_default();

        input = &input[line_start..];

        span_start -= line_start;
        let mut span_len = span.len();

        if let Some(line_end) = input.find('\n') {
            input = &input[..line_end];
            span_len = min(span_len, line_end - span_start);
        }

        ParseError {
            kind,
            input,
            line_number,
            span_start,
            span_len,
        }
    }
}

impl Display for ParseError<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        writeln!(
            f,
            "Filter parsing error ({}:{}):",
            self.line_number + 1,
            self.span_start + 1
        )?;

        writeln!(f, "{}", self.input)?;

        for _ in 0..self.span_start {
            write!(f, " ")?;
        }

        for _ in 0..max(1, self.span_len) {
            write!(f, "^")?;
        }

        writeln!(f, " {}", self.kind)?;

        Ok(())
    }
}

/// Parser settings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParserSettings {
    /// Approximate size limit of the compiled regular expression.
    /// Default: 10MB
    pub regex_compiled_size_limit: usize,
    /// Approximate size of the cache used by the DFA of a regex.
    /// Default: 2MB
    pub regex_dfa_size_limit: usize,
    /// Capacity of the managed Cache pool.
    /// Default: 8
    pub regex_pool_capacity: usize,
    /// Maximum number of star metacharacters allowed in a wildcard.
    /// Default: unlimited
    pub wildcard_star_limit: usize,
    /// Maximum nesting depth allowed while parsing.
    /// Default: 128
    pub max_nesting_depth: u16,
}

impl Default for ParserSettings {
    #[inline]
    fn default() -> Self {
        Self {
            // Default value extracted from the regex crate.
            regex_compiled_size_limit: 10 * (1 << 20),
            // Default value extracted from the regex crate.
            regex_dfa_size_limit: 2 * (1 << 20),
            // Default value extracted from the regex crate.
            regex_pool_capacity: 8,
            wildcard_star_limit: usize::MAX,
            max_nesting_depth: 128,
        }
    }
}

/// A structure used to drive parsing of an expression into a [`FilterAst`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FilterParser<'s> {
    pub(crate) scheme: &'s Scheme,
    pub(crate) variables: Option<VariableScheme>,
    pub(crate) settings: ParserSettings,
    current_nesting_depth: u16,
}

impl<'s> FilterParser<'s> {
    /// Creates a new parser with default settings.
    #[inline]
    pub fn new(scheme: &'s Scheme) -> Self {
        Self {
            scheme,
            variables: None,
            settings: ParserSettings::default(),
            current_nesting_depth: 0,
        }
    }

    /// Creates a new parser with the specified settings.
    #[inline]
    pub fn with_settings(scheme: &'s Scheme, settings: ParserSettings) -> Self {
        Self {
            scheme,
            variables: None,
            settings,
            current_nesting_depth: 0,
        }
    }

    /// Returns the [`Scheme`](struct@Scheme) for which this parser has been constructor for.
    #[inline]
    pub fn scheme(&self) -> &'s Scheme {
        self.scheme
    }

    /// Creates a parser with a variable scheme.
    ///
    /// # Panics
    ///
    /// Panics if the variables belong to a different Wirefilter scheme.
    pub fn with_variables(scheme: &'s Scheme, variables: &VariableScheme) -> Self {
        assert_eq!(scheme, variables.scheme());
        Self {
            scheme,
            variables: Some(variables.clone()),
            settings: ParserSettings::default(),
            current_nesting_depth: 0,
        }
    }

    /// Registers a variable scheme on this parser.
    ///
    /// # Panics
    ///
    /// Panics if the variables belong to a different Wirefilter scheme.
    pub fn set_variables(&mut self, variables: &VariableScheme) {
        assert_eq!(self.scheme, variables.scheme());
        self.variables = Some(variables.clone());
    }

    #[inline]
    pub(crate) fn lex_as<'i, L: for<'p> LexWith<'i, &'p FilterParser<'s>>>(
        &self,
        input: &'i str,
    ) -> LexResult<'i, L> {
        L::lex_with(input, self)
    }

    #[inline]
    pub(crate) fn with_increased_nesting<'i>(
        &self,
        span: &'i str,
    ) -> Result<Self, (LexErrorKind, &'i str)> {
        if self.current_nesting_depth >= self.settings.max_nesting_depth {
            Err((
                LexErrorKind::NestingLimitExceeded {
                    limit: self.settings.max_nesting_depth,
                },
                span,
            ))
        } else {
            let mut nested = self.clone();
            nested.current_nesting_depth += 1;
            Ok(nested)
        }
    }

    /// Parses a filter expression into an AST form.
    pub fn parse<'i>(&self, input: &'i str) -> Result<FilterAst, ParseError<'i>> {
        complete(self.lex_as(input.trim())).map_err(|err| ParseError::new(input, err))
    }

    /// Parses a value expression into an AST form.
    pub fn parse_value<'i>(&self, input: &'i str) -> Result<FilterValueAst, ParseError<'i>> {
        complete(self.lex_as(input.trim())).map_err(|err| ParseError::new(input, err))
    }

    /// Retrieve parser settings.
    #[inline]
    pub fn settings(&self) -> &ParserSettings {
        &self.settings
    }

    /// Set the approximate size limit of the compiled regular expression.
    #[inline]
    pub fn regex_set_compiled_size_limit(&mut self, regex_compiled_size_limit: usize) {
        self.settings.regex_compiled_size_limit = regex_compiled_size_limit;
    }

    /// Get the approximate size limit of the compiled regular expression.
    #[inline]
    pub fn regex_get_compiled_size_limit(&self) -> usize {
        self.settings.regex_compiled_size_limit
    }

    /// Set the approximate size of the cache used by the DFA of a regex.
    #[inline]
    pub fn regex_set_dfa_size_limit(&mut self, regex_dfa_size_limit: usize) {
        self.settings.regex_dfa_size_limit = regex_dfa_size_limit;
    }

    /// Get the approximate size of the cache used by the DFA of a regex.
    #[inline]
    pub fn regex_get_dfa_size_limit(&self) -> usize {
        self.settings.regex_dfa_size_limit
    }

    /// Set capacity of the managed Cache pool.
    #[inline]
    pub fn regex_set_pool_capacity(&mut self, pool_capacity: usize) {
        self.settings.regex_pool_capacity = pool_capacity;
    }

    /// Get capacity of the managed Cache pool.
    #[inline]
    pub fn regex_get_pool_capacity(&self) -> usize {
        self.settings.regex_pool_capacity
    }

    /// Set the maximum number of star metacharacters allowed in a wildcard.
    #[inline]
    pub fn wildcard_set_star_limit(&mut self, wildcard_star_limit: usize) {
        self.settings.wildcard_star_limit = wildcard_star_limit;
    }

    /// Get the maximum number of star metacharacters allowed in a wildcard.
    #[inline]
    pub fn wildcard_get_star_limit(&self) -> usize {
        self.settings.wildcard_star_limit
    }

    /// Set the maximum nesting depth allowed while parsing.
    #[inline]
    pub fn set_max_nesting_depth(&mut self, max_nesting_depth: u16) {
        self.settings.max_nesting_depth = max_nesting_depth;
    }

    /// Get the maximum nesting depth allowed while parsing.
    #[inline]
    pub fn max_nesting_depth(&self) -> u16 {
        self.settings.max_nesting_depth
    }
}
