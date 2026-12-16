//! Error type.

use core::fmt;

/// Errors returned by the provers and by `Trans`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The witness does not open the statement it is supposed to open.
    InvalidWitness,
    /// A disjunction needs at least one statement.
    EmptyDisjunction,
    /// The witness index is out of range for the number of statements.
    IndexOutOfRange {
        /// The index that was given.
        index: usize,
        /// The number of statements.
        len: usize,
    },
    /// Inputs that must have equal lengths do not.
    LengthMismatch,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::InvalidWitness => write!(f, "witness does not open the statement"),
            Error::EmptyDisjunction => write!(f, "a disjunction needs at least one statement"),
            Error::IndexOutOfRange { index, len } => {
                write!(f, "witness index {index} out of range for {len} statements")
            }
            Error::LengthMismatch => write!(f, "input lengths do not match"),
        }
    }
}

impl std::error::Error for Error {}
