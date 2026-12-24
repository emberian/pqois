//! Native kernel admission, symbolic cell identities, and transport between cells.
//!
//! A cell is a statement: what its ports conserve, who signs for its actions, how its holder leaves. That
//! statement is quantified over every hash and never changes. What runs the cell (a verifier, its key, a
//! way to keep its state) can be replaced by anything a Lean kernel is shown a proof about:
//!
//! * [`export`] is the policy gate: what a certificate may declare, read line by line;
//! * [`kernels`] runs `con-ron-core` on it, over the signature checked once and within a budget of steps;
//! * [`theory`] is the genesis signature `lean/Pqois.lean`, which says what a verifier program means, what
//!   a floor is, and what must be proved of an implementation (`Admits`), of a change of representation
//!   (`Migrates`), and of a checker for one that nobody shows (`MigratesBy`, `Settles`);
//! * [`program`] runs the very program a certificate is about, on 256-bit words, with Keccak for the hash;
//! * [`certificate`] checks certificates, and accounts by name for whatever they assume;
//! * [`signature`] signs steps with the keys of a cell's ports;
//! * [`cell`] and [`ledger`] hold cells, replace what runs them, and step several at once, under one
//!   `pqois-witness` authority or across several by its atomic commit;
//! * [`clearing`] lets a cell carry batches that `pqois-clearing` certifies.
#![forbid(unsafe_code)]

pub mod cell;
pub mod certificate;
pub mod clearing;
pub mod export;
pub mod kernels;
pub mod ledger;
pub mod program;
pub mod signature;
pub mod theory;
pub mod word;
