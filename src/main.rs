mod agent;
mod deps;
mod fs;
mod index;
mod lsp;
mod parse;
mod query;
mod resolve;
mod ty;

use std::path::PathBuf;
use std::time::Instant;

fn main() {
    let mut config = lsp::ServerConfig::default();
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--version" | "-V" => {
                println!("rusant {}", env!("CARGO_PKG_VERSION"));
                return;
            }
            "agent" => {
                let mut root = None;
                while let Some(a) = args.next() {
                    if a == "--root" {
                        root = args.next().map(PathBuf::from);
                    }
                }
                let root = root.unwrap_or_else(|| std::env::current_dir().unwrap());
                if let Err(err) = agent::run_stdio(&root) {
                    eprintln!("rusant agent error: {err}");
                    std::process::exit(1);
                }
                return;
            }
            "--bench" => {
                let dir = args
                    .next()
                    .map(PathBuf::from)
                    .unwrap_or_else(|| std::env::current_dir().unwrap());
                run_bench(&dir);
                return;
            }
            "--exclude-tests" => config.exclude_tests = true,
            "--include-tests" => config.exclude_tests = false,
            _ => {}
        }
    }

    if let Err(err) = lsp::run_stdio(config) {
        eprintln!("rusant error: {err}");
        std::process::exit(1);
    }
}

fn run_bench(dir: &std::path::Path) {
    let t0 = Instant::now();
    let idx = index::WorkspaceIndex::scan(dir);
    let scan_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let def_count: usize = idx.files.iter().map(|f| f.summary.defs.len()).sum();
    let impl_count: usize = idx.files.iter().map(|f| f.summary.impls.len()).sum();
    let trait_count: usize = idx
        .files
        .iter()
        .flat_map(|f| f.summary.defs.iter())
        .filter(|d| d.kind == parse::DefKind::Trait)
        .count();

    let t_sym = Instant::now();
    let syms = query::workspace_symbols(&idx, "search");
    let sym_ms = t_sym.elapsed().as_secs_f64() * 1000.0;

    let rss_mib = process_rss_mib();
    println!(
        "workspace: {}\ncrates: {}, files: {}, defs: {}, impls: {}, traits: {}\nscan: {:.1} ms\nworkspace/symbol(\"search\"): {} hits in {:.2} ms\nrss: {:.1} MiB",
        dir.display(),
        idx.crates.len(),
        idx.files.len(),
        def_count,
        impl_count,
        trait_count,
        scan_ms,
        syms.len(),
        sym_ms,
        rss_mib,
    );
}

fn process_rss_mib() -> f64 {
    let pid = std::process::id().to_string();
    let Ok(out) = std::process::Command::new("ps")
        .args(["-o", "rss=", "-p", &pid])
        .output()
    else {
        return 0.0;
    };
    let s = String::from_utf8_lossy(&out.stdout);
    let kib: f64 = s.trim().parse().unwrap_or(0.0);
    kib / 1024.0
}
