//! The kernel: `con-ron-core`, over a base that is checked once.
//!
//! `con-ron-core` is a port of a Lean kernel with a consistency proof, itself proved against that kernel. A
//! [`Base`] is the genesis signature after it has been checked: its terms and its environment, frozen. A
//! certificate is checked as declarations that continue it, each against the environment the last one left,
//! in a layer that is dropped with the check. Nothing of the base is read or checked again.
//!
//! **What the kernel says does not depend on the node.** No clock is read. A check has a budget of steps and
//! of nested frames ([`MAX_STEPS`], [`MAX_FRAMES`]), counted by the copy of the kernel in
//! `vendor/con-ron-core`, and a certificate that spends it is refused by every node
//! ([`KernelError::Exhausted`]). A node that lacks the memory or the threads for a check within the budget
//! stops, and says nothing.

use crate::export::GateError;
use con_ron_core::arena::monad::AState;
use con_ron_core::arena::nat_op_pin_set::INatOpPinSet;
use con_ron_core::arena::store::PersTier;
use con_ron_core::arena::{checker, core, justify, pins, stream_index};
use con_ron_core::frontend::id_table::IdTable;
use con_ron_core::frontend::{export_c, nat_op_ground::DeclUsedConsts, prelude, prepare};
use con_ron_core::kernel::{core_types::CheckError, env::CheckMode, pins_decode};
use con_ron_core::meter;
use con_ron_core::ron::{hashmap::Dup, hashmap::HashMap, nat};

/// Steps a certificate may take. A step is an entry of one of the kernel's recursive functions, a term made,
/// or sixteen limbs of arithmetic.
pub const MAX_STEPS: u64 = 1 << 25;
/// Frames of the kernel's recursion that a certificate may have open at once.
pub const MAX_FRAMES: u32 = 1 << 16;
/// Largest numeral a proof may compute.
pub const MAX_NAT_BYTES: u64 = 4_096;
/// Address space of a checking thread's stack. The hostile proofs of the tests reach [`MAX_FRAMES`] on a
/// sixteenth of it.
const STACK_BYTES: usize = 1 << 30;

/// Why a proof is not accepted. Every node says the same of the same certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KernelError {
    /// The gate does not let the file through to the kernel.
    Gate(GateError),
    /// The kernel says no, in its own words.
    Refused(String),
    /// The check takes more steps or frames than a certificate may.
    Exhausted,
}

impl From<GateError> for KernelError {
    fn from(e: GateError) -> Self {
        Self::Gate(e)
    }
}

/// What a check took.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cost {
    pub steps: u64,
    pub frames: u32,
}

/// Declarations that the kernel has checked, frozen, for others to continue.
pub struct Base {
    tier: PersTier,
    pins: pins::Pins,
    operations: Vec<INatOpPinSet>,
    /// The entries of the file by number, for the lines that follow to mention.
    read: export_c::StateD,
    declared: u64,
}

impl Base {
    /// Check a whole export file, Lean's own library in it included, from nothing.
    pub fn check(text: &str) -> Result<Self, KernelError> {
        metered(u64::MAX, u32::MAX, || {
            let (none, mut st) = (PersTier::empty(), AState::empty());
            pins::intern_reserved_pins(&none, &mut st)?;
            let built_in = prelude::builtin_prelude_e(&none, &mut st).map_err(first)?;
            let mut read = export_c::state_d_init(&none, &mut st.store)?;
            feed(&none, &mut st, &mut read, text, 0)?;
            let parsed = std::mem::take(&mut read.decls);
            let decls = prepare::prepare_d(&none, &mut st, built_in, parsed, &DeclUsedConsts)?.decls;
            let operations = pins_decode::decode_embedded()?;
            let largest = nat::from_u64(MAX_NAT_BYTES);
            let operations = checker::intern_all_pins(&none, &mut st, &operations, &largest)?;
            let index = stream_index::build_index(&none, &mut st, stream_index::stream_index_empty(), &decls, 0);
            let tier = checker::freeze_tier(&mut st.store, index.map_err(first)?);
            let mut worker = checker::worker_state(&st.pins);
            let declared = decls.len() as u64;
            for k in 0..declared {
                checker::run_job(&tier, &mut worker, &CheckMode::Verified, &operations, None, &decls, k).map_err(first)?;
            }
            Ok(Self { tier, pins: st.pins, operations, read, declared })
        })
        .map(|(base, _)| base)
    }

    /// Check lines that continue the file, within the budget of a certificate.
    pub fn extend(&self, lines: &str) -> Result<Cost, KernelError> {
        let ((), cost) = metered(MAX_STEPS, MAX_FRAMES, || {
            // A worker of the kernel's own driver, but that what it reads and what it makes of it share one
            // layer, which lasts for the certificate and not for one declaration.
            let mut st = checker::worker_state(&self.pins);
            let (names, levels, exprs) = (copy(&self.read.names), copy(&self.read.levels), copy(&self.read.exprs));
            let mut read = export_c::StateD { names, levels, exprs, decls: Vec::new() };
            feed(&self.tier, &mut st, &mut read, lines, 1)?;
            let mut env = stream_index::stream_index_view(&self.tier, self.declared);
            for d in &read.decls {
                // What was found out about terms may be otherwise in a larger environment.
                st.memos.reset();
                core::flush_caches(&mut st);
                let (tier, pins) = (&self.tier, &self.operations);
                env = justify::check_record(tier, &mut st, &CheckMode::Verified, pins, None, env, d)?;
            }
            Ok(())
        })?;
        Ok(cost)
    }
}

/// Read lines of an export file. `before` is how many there were.
fn feed(
    tier: &PersTier,
    st: &mut AState,
    read: &mut export_c::StateD,
    text: &str,
    before: u64,
) -> Result<(), CheckError> {
    let (_, end) = export_c::feed_chunk(tier, st, read, text.as_bytes(), 0, before).map_err(first)?;
    if end == text.len() { Ok(()) } else { Err(CheckError::Invalid("an unfinished line".chars().map(u32::from).collect())) }
}

/// The entries of a file. The gate has them numbered without gaps.
fn copy<T: Dup>(t: &IdTable<T>) -> IdTable<T> {
    IdTable { dense: t.dense.iter().map(T::dup2).collect(), sparse: HashMap::new() }
}

/// An error without its place in the file.
fn first((e, _): (CheckError, u64)) -> CheckError {
    e
}

/// Run a check on a thread of its own, with a budget.
fn metered<T: Send>(
    steps: u64,
    frames: u32,
    check: impl FnOnce() -> Result<T, CheckError> + Send,
) -> Result<(T, Cost), KernelError> {
    std::thread::scope(|s| {
        let run = std::thread::Builder::new().stack_size(STACK_BYTES).spawn_scoped(s, move || {
            meter::allow(steps, frames);
            let verdict = check();
            // The budget first: a check that has spent it has no verdict.
            if meter::spent() {
                return Err(KernelError::Exhausted);
            }
            let cost = Cost { steps: steps - meter::left(), frames: meter::deepest() };
            verdict.map(|v| (v, cost)).map_err(|e| KernelError::Refused(words(e)))
        });
        // No verdict of its own: every node that has the thread says something else.
        let run = run.expect("a node has a thread to check on");
        // Arithmetic in the kernel is checked, and what overflows is not accepted.
        run.join().unwrap_or_else(|_| Err(KernelError::Refused("the kernel stopped".into())))
    })
}

fn words(e: CheckError) -> String {
    let (CheckError::NotImplemented(m) | CheckError::Invalid(m) | CheckError::Internal(m) | CheckError::Native(m)) = e;
    m.into_iter().filter_map(char::from_u32).collect()
}
