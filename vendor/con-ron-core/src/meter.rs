//! A count of the checker's work, and of how deep it has recursed.
//!
//! con-ron bounds neither: its fuel is `2^62`, so that a proof which is slow to check is stopped by whoever
//! waits, and one which is deep by the end of the stack. Both depend on the machine. Here a check has a
//! budget of steps and of nested frames, which are functions of the declarations alone, so that every node
//! that runs the same declarations stops at the same point.
//!
//! A step is an entry of a recursive or fuelled function of the checker, a node put in the arena, or sixteen
//! limbs of a product or of a normalised number. The counters belong to the thread. **A check that has
//! spent its budget has no verdict**: from then on functions return early, some of them with a value and
//! not an error, so whoever sets a budget has to ask [`spent`] before they believe an `Ok`. Up to there the
//! checker does what it does without this module.

use crate::kernel::core_types::CheckError;
use std::cell::Cell;

struct Meter {
    /// Steps left. At zero the budget is spent.
    left: Cell<u64>,
    depth: Cell<u32>,
    deepest: Cell<u32>,
    limit: Cell<u32>,
}

thread_local! {
    static METER: Meter = const {
        Meter { left: Cell::new(u64::MAX), depth: Cell::new(0), deepest: Cell::new(0), limit: Cell::new(u32::MAX) }
    };
}

/// Give this thread `steps` steps and `depth` nested frames from here.
pub fn allow(steps: u64, depth: u32) {
    METER.with(|m| {
        m.left.set(steps);
        m.depth.set(0);
        m.deepest.set(0);
        m.limit.set(depth);
    })
}

/// Whether the budget is spent.
#[inline]
pub fn spent() -> bool {
    left() == 0
}

/// Steps left.
#[inline]
pub fn left() -> u64 {
    METER.with(|m| m.left.get())
}

/// The most frames there have been at once.
pub fn deepest() -> u32 {
    METER.with(|m| m.deepest.get())
}

/// Count `n` steps.
#[inline]
pub fn charge(n: u64) {
    METER.with(|m| m.left.set(m.left.get().saturating_sub(n)))
}

/// A frame of the checker's recursion, until it is dropped.
pub struct Frame(());

impl Frame {
    /// Count a step and a frame. Too many frames spend the whole budget.
    #[inline]
    pub fn enter() -> Frame {
        METER.with(|m| {
            let depth = m.depth.get() + 1;
            m.depth.set(depth);
            if depth > m.deepest.get() {
                m.deepest.set(depth);
            }
            m.left.set(if depth > m.limit.get() { 0 } else { m.left.get().saturating_sub(1) });
        });
        Frame(())
    }
}

impl Drop for Frame {
    #[inline]
    fn drop(&mut self) {
        METER.with(|m| m.depth.set(m.depth.get() - 1))
    }
}

/// What a function that can fail says when the budget is spent.
#[cold]
pub fn refusal() -> CheckError {
    CheckError::Native("the budget is spent".chars().map(|c| c as u32).collect())
}
