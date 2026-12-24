# The kernel, with a budget

`con-ron-core` is [`leanprover/con-ron`](https://github.com/leanprover/con-ron)'s crate of that name at
`204009c7a601a060ccbbfb5c823013f36bf48591`, under its own license (Apache 2.0), with `con-ron-core.patch`
applied. `./verify.sh` fetches that commit, applies the patch and compares.

**Why.** Published, the kernel stops when its fuel of `2^62` or its stack is used up. The first never happens and
the second depends on the machine, so nodes would need a clock to get rid of a proof that takes for ever, and
would disagree about proofs near the limit. The patch adds `src/meter.rs`, which counts steps and nested frames,
and has the kernel's recursive functions enter a frame of it.

**What it may do to a verdict.** While there is budget left every function does what it did. When there is none,
those that can fail do, and the loops over universe levels end early. The caller asks the meter before it believes
an answer (`pqois_kernel::kernels`), so the patch can turn an acceptance into a refusal and nothing else. What
con-ron proves of its code is about the published text, and carries over by that argument and not by a new run of
its proof. The tests of `pqois-kernel` compare the two on every shipped certificate and on changed ones.

**What else the proof takes for granted.** Its model is of checked arithmetic. The workspace's release profile
turns `overflow-checks` on for this crate. A workspace that depends on `pqois-kernel` has to do the same, since
cargo reads profiles from the root alone.
