//! Runs both kernels on the export file on standard input, for `pqois_kernel::kernels::isolate`.
fn main() -> std::process::ExitCode {
    pqois_kernel::kernels::worker()
}
