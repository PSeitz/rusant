use std::path::PathBuf;
use std::sync::Arc;

use crate::fs::MemoryFileSystem;
use crate::index::WorkspaceIndex;
use crate::parse::{LineIndex, Position, Span};
use crate::query::{
    ReferenceOptions, RenameEdit, definition, hover, implementation, inlay_hints, prepare_rename,
    references, rename, type_definition, workspace_symbols,
};

fn memory_index(root: PathBuf, files: Vec<(PathBuf, String)>) -> WorkspaceIndex {
    let fs = MemoryFileSystem::with_os_fallback(&root);
    for (path, src) in files {
        fs.write(path, src);
    }
    WorkspaceIndex::scan_with_fs(&root, Arc::new(fs))
}

fn find_pos(src: &str, needle: &str) -> Position {
    let idx = src.find(needle).expect("needle not found");
    LineIndex::new(src).position(src, idx as u32)
}

fn find_pos_in(src: &str, context: &str, needle: &str) -> Position {
    let ctx_idx = src.find(context).expect("context not found");
    let rel = src[ctx_idx..]
        .find(needle)
        .expect("needle not found in context");
    LineIndex::new(src).position(src, (ctx_idx + rel) as u32)
}

#[test]
fn resolves_disabled_cfg_code() {
    let path = PathBuf::from("/ws/src/simd.rs");
    let src = r#"
#[cfg(target_arch = "x86_64")]
pub fn avx2_scan(buf: &[u8]) -> usize {
    buf.len()
}

#[cfg(target_arch = "x86_64")]
pub fn run_x86(buf: &[u8]) -> usize {
    avx2_scan(buf)
}
"#;
    let mut idx = memory_index(PathBuf::from("/ws"), vec![(path.clone(), src.to_string())]);
    let pos = find_pos_in(src, "avx2_scan(buf)", "avx2_scan");
    let locs = definition(&mut idx, &path, pos);
    assert_eq!(locs.len(), 1);
    assert_eq!(locs[0].span.start, find_pos(src, "avx2_scan(buf: &[u8])"));
}

#[test]
fn resolves_dyn_trait_params_fields_and_implementations() {
    let storage_path = PathBuf::from("/ws/src/storage.rs");
    let storage_src = r#"
/// Base storage capability.
pub trait BaseStore {
    fn sync(&self);
}

pub trait Storage: BaseStore {
    /// Fetch a key from storage.
    fn get(&self, key: &str) -> Vec<u8>;
}

pub struct S3Storage;

impl S3Storage {
    pub async fn new() -> Result<Self, ()> {
        Ok(Self)
    }
}

impl Storage for S3Storage {
    fn get(&self, _key: &str) -> Vec<u8> {
        Vec::new()
    }
}

pub struct MemStorage;

impl Storage for MemStorage {
    fn get(&self, _key: &str) -> Vec<u8> {
        Vec::new()
    }
}
"#;
    let app_path = PathBuf::from("/ws/src/app.rs");
    let app_src = r#"
use std::sync::Arc;
use crate::storage::{S3Storage, Storage};

pub struct App {
    pub store: Arc<dyn Storage + Send + Sync>,
}

impl App {
    pub fn fetch_via_field(&self) -> Vec<u8> {
        self.store.get("a")
    }

    pub fn sync_via_supertrait(&self) {
        self.store.sync();
    }
}

pub fn fetch_via_param(store: &dyn Storage) -> Vec<u8> {
    store.get("b")
}

pub fn fetch_via_generic<S: Storage>(store: &S) -> Vec<u8> {
    store.get("c")
}

pub async fn fetch_via_constructor() -> Result<Vec<u8>, ()> {
    let s = S3Storage::new().await?;
    Ok(s.get("d"))
}
"#;
    let mut idx = memory_index(
        PathBuf::from("/ws"),
        vec![
            (storage_path.clone(), storage_src.to_string()),
            (app_path.clone(), app_src.to_string()),
        ],
    );

    // 1. `self.store.get("a")` -> real `Arc::deref` -> `Storage::get`
    let p1 = find_pos_in(app_src, "self.store.get", "get");
    let l1 = definition(&mut idx, &app_path, p1);
    assert_eq!(l1.len(), 1);
    assert_eq!(l1[0].path, storage_path);
    assert_eq!(
        l1[0].span.start,
        find_pos_in(storage_src, "trait Storage", "get")
    );

    // 2. Supertrait call `self.store.sync()` -> `BaseStore::sync`
    let p2 = find_pos_in(app_src, "self.store.sync", "sync");
    let l2 = definition(&mut idx, &app_path, p2);
    assert_eq!(l2.len(), 1);
    assert_eq!(
        l2[0].span.start,
        find_pos_in(storage_src, "trait BaseStore", "sync")
    );

    // 3. `&dyn Storage` param `store.get("b")` -> `Storage::get`
    let p3 = find_pos_in(app_src, "store.get(\"b\")", "get");
    let l3 = definition(&mut idx, &app_path, p3);
    assert_eq!(l3.len(), 1);
    assert_eq!(
        l3[0].span.start,
        find_pos_in(storage_src, "trait Storage", "get")
    );

    // 4. Generic bound `S: Storage` -> `store.get("c")` -> `Storage::get`
    let p4 = find_pos_in(app_src, "store.get(\"c\")", "get");
    let l4 = definition(&mut idx, &app_path, p4);
    assert_eq!(l4.len(), 1);
    assert_eq!(
        l4[0].span.start,
        find_pos_in(storage_src, "trait Storage", "get")
    );

    // 5. Constructor return type `S3Storage::new().await?` -> `s.get("d")` -> `S3Storage::get`
    let p5 = find_pos_in(app_src, "s.get(\"d\")", "get");
    let l5 = definition(&mut idx, &app_path, p5);
    assert_eq!(l5.len(), 1);
    assert_eq!(
        l5[0].span.start,
        find_pos_in(storage_src, "impl Storage for S3Storage", "get")
    );

    // 6. `textDocument/implementation` on `store.get("b")` -> both S3Storage::get and MemStorage::get
    let impls = implementation(&mut idx, &app_path, p3);
    assert_eq!(impls.len(), 2);

    // 7. `textDocument/implementation` on `trait Storage` -> both impl blocks
    let p_trait = find_pos_in(storage_src, "pub trait Storage", "Storage");
    let trait_impls = implementation(&mut idx, &storage_path, p_trait);
    assert_eq!(trait_impls.len(), 2);

    // 8. `textDocument/hover` on `self.store.get("a")` shows doc comment and signature
    let h = hover(&mut idx, &app_path, p1).expect("hover info");
    assert!(h.markdown.contains("fn get(&self, key: &str) -> Vec<u8>"));
    assert!(h.markdown.contains("Fetch a key from storage."));

    // 9. `textDocument/typeDefinition` on local `s` -> `struct S3Storage`
    let p_s = find_pos_in(app_src, "Ok(s.get", "s.");
    let tdefs = type_definition(&mut idx, &app_path, p_s);
    assert_eq!(tdefs.len(), 1);
    assert_eq!(
        tdefs[0].span.start,
        find_pos_in(storage_src, "pub struct S3Storage", "S3Storage")
    );
}

#[test]
fn handles_broken_wip_syntax_and_live_edits() {
    let path = PathBuf::from("/ws/src/wip.rs");
    let broken_src = r#"
pub struct Engine {
    pub count: usize,
}

impl Engine {
    pub fn start(&self) {}
}

pub fn test_wip(e: &Engine) {
    let broken = ;
    e.start(
    let unfinished =
}
"#;
    let mut idx = memory_index(
        PathBuf::from("/ws"),
        vec![(path.clone(), broken_src.to_string())],
    );
    let pos = find_pos_in(broken_src, "e.start(", "start");
    let locs = definition(&mut idx, &path, pos);
    assert_eq!(locs.len(), 1);
    assert_eq!(locs[0].span.start, find_pos(broken_src, "start(&self)"));

    let edited = format!(
        "{}\nimpl Engine {{ pub fn stop(&self) {{}} }}\nfn caller(e: &Engine) {{ e.stop(); }}\n",
        broken_src
    );
    idx.set_file_text(&path, edited.clone());
    let p_stop = find_pos_in(&edited, "e.stop()", "stop");
    let stop_locs = definition(&mut idx, &path, p_stop);
    assert_eq!(stop_locs.len(), 1);
    assert_eq!(stop_locs[0].span.start, find_pos(&edited, "stop(&self)"));
}

#[test]
fn references_skips_comments_and_strings() {
    let path = PathBuf::from("/ws/src/refs.rs");
    let src = r#"
// needle in comment
pub fn needle() {
    let s = "needle in string";
    needle();
}
"#;
    let mut idx = memory_index(PathBuf::from("/ws"), vec![(path.clone(), src.to_string())]);
    let pos = find_pos_in(src, "pub fn needle", "needle");
    let refs = references(
        &mut idx,
        &path,
        pos,
        ReferenceOptions {
            include_declaration: true,
            exclude_tests: false,
        },
    );
    assert_eq!(refs.len(), 2);
}

#[test]
fn use_alias_and_shadowing_work() {
    let a_path = PathBuf::from("/ws/src/a.rs");
    let a_src = "pub struct RealType; impl RealType { pub fn ping(&self) {} }";
    let b_path = PathBuf::from("/ws/src/b.rs");
    let b_src = r#"
use crate::a::RealType as AliasType;

pub fn demo(x: AliasType) {
    let x = x.ping();
}
"#;
    let mut idx = memory_index(
        PathBuf::from("/ws"),
        vec![
            (a_path.clone(), a_src.to_string()),
            (b_path.clone(), b_src.to_string()),
        ],
    );
    let p_x = find_pos_in(b_src, "x.ping()", "x");
    let x_locs = definition(&mut idx, &b_path, p_x);
    assert_eq!(x_locs.len(), 1);
    assert_eq!(x_locs[0].span.start, find_pos_in(b_src, "demo(x:", "x"));

    let p_ping = find_pos_in(b_src, "x.ping()", "ping");
    let ping_locs = definition(&mut idx, &b_path, p_ping);
    assert_eq!(ping_locs.len(), 1);
    assert_eq!(ping_locs[0].path, a_path);
    assert_eq!(ping_locs[0].span.start, find_pos(a_src, "ping(&self)"));
}

#[test]
fn disambiguates_identical_type_and_method_names_across_modules() {
    let a_path = PathBuf::from("/ws/src/mod_a.rs");
    let a_src = r#"
pub struct Error;
impl Error {
    pub fn code(&self) -> u32 { 1 }
}
"#;
    let b_path = PathBuf::from("/ws/src/mod_b.rs");
    let b_src = r#"
pub struct Error;
impl Error {
    pub fn code(&self) -> u32 { 2 }
}
"#;
    let main_path = PathBuf::from("/ws/src/main.rs");
    let main_src = r#"
use crate::mod_b::Error;

fn check(e: Error) -> u32 {
    e.code()
}
"#;
    let mut idx = memory_index(
        PathBuf::from("/ws"),
        vec![
            (a_path.clone(), a_src.to_string()),
            (b_path.clone(), b_src.to_string()),
            (main_path.clone(), main_src.to_string()),
        ],
    );

    let pos = find_pos_in(main_src, "e.code()", "code");
    let locs = definition(&mut idx, &main_path, pos);
    assert_eq!(locs.len(), 1);
    assert_eq!(locs[0].path, b_path);
    assert_eq!(locs[0].span.start, find_pos(b_src, "code(&self)"));
}

#[test]
fn generics_custom_deref_and_reexports() {
    let inner_path = PathBuf::from("/ws/src/inner.rs");
    let inner_src = r#"
pub struct Leaf {
    pub val: usize,
}
impl Leaf {
    pub fn leaf_op(&self) -> usize { self.val }
}
"#;
    let lib_path = PathBuf::from("/ws/src/lib.rs");
    let lib_src = r#"
pub use crate::inner::Leaf;

pub struct Wrapper<T> {
    pub item: T,
}

impl<T> Wrapper<T> {
    pub fn into_inner(self) -> T { self.item }
}

impl<T> std::ops::Deref for Wrapper<T> {
    type Target = T;
    fn deref(&self) -> &T { &self.item }
}

fn use_wrapper(w: Wrapper<Leaf>) -> usize {
    let a = w.leaf_op();
    let b = w.val;
    let leaf = w.into_inner();
    a + b + leaf.leaf_op()
}
"#;
    let mut idx = memory_index(
        PathBuf::from("/ws"),
        vec![
            (inner_path.clone(), inner_src.to_string()),
            (lib_path.clone(), lib_src.to_string()),
        ],
    );

    // 1. Custom `Deref` method resolution `w.leaf_op()` -> `Leaf::leaf_op`
    let p_deref_m = find_pos_in(lib_src, "w.leaf_op()", "leaf_op");
    let l1 = definition(&mut idx, &lib_path, p_deref_m);
    assert_eq!(l1.len(), 1);
    assert_eq!(l1[0].path, inner_path);
    assert_eq!(l1[0].span.start, find_pos(inner_src, "leaf_op(&self)"));

    // 2. Custom `Deref` field access `w.val` -> `Leaf::val`
    let p_deref_f = find_pos_in(lib_src, "w.val", "val");
    let l2 = definition(&mut idx, &lib_path, p_deref_f);
    assert_eq!(l2.len(), 1);
    assert_eq!(l2[0].path, inner_path);
    assert_eq!(l2[0].span.start, find_pos_in(inner_src, "pub val:", "val"));

    // 3. Generic return type substitution `let leaf = w.into_inner(); leaf.leaf_op()`
    let p_gen = find_pos_in(lib_src, "leaf.leaf_op()", "leaf_op");
    let l3 = definition(&mut idx, &lib_path, p_gen);
    assert_eq!(l3.len(), 1);
    assert_eq!(l3[0].path, inner_path);
    assert_eq!(l3[0].span.start, find_pos(inner_src, "leaf_op(&self)"));
}

#[test]
fn for_loop_iter_map_closures_indexing_and_patterns() {
    let path = PathBuf::from("/ws/src/iter_test.rs");
    let src = r#"
#[derive(Clone)]
pub struct Bar;
impl Bar {
    pub fn baz(&self) {}
}

pub struct Foo {
    pub bar: Bar,
}
impl Foo {
    pub fn make_bar(&self) -> Bar {
        self.bar.clone()
    }
}

pub fn test_all(xs: Vec<Foo>, opt: Option<(Foo, Bar)>) {
    for f in &xs {
        let _ = f.make_bar();
    }
    for b in xs.iter().map(|x| x.make_bar()) {
        b.baz();
    }
    let first = &xs[0];
    let _ = first.make_bar();
    if let Some((f2, b2)) = opt {
        let _ = f2.make_bar();
        b2.baz();
    }
    let cloned = Bar.clone();
    cloned.baz();
}
"#;
    let mut idx = memory_index(PathBuf::from("/ws"), vec![(path.clone(), src.to_string())]);

    let bar_baz = find_pos(src, "baz(&self)");
    let foo_make = find_pos(src, "make_bar(&self)");

    // 1. `for f in &xs` -> `f: &Foo` -> `f.make_bar()`
    let l1 = definition(
        &mut idx,
        &path,
        find_pos_in(src, "f.make_bar()", "make_bar"),
    );
    assert_eq!(l1.len(), 1);
    assert_eq!(l1[0].span.start, foo_make);

    // 2. `xs.iter().map(|x| x.make_bar())` -> closure param `x: &Foo` -> `x.make_bar()`
    let l2 = definition(
        &mut idx,
        &path,
        find_pos_in(src, "x.make_bar()", "make_bar"),
    );
    assert_eq!(l2.len(), 1);
    assert_eq!(l2[0].span.start, foo_make);

    // 3. `for b in xs.iter().map(...)` -> `b: Bar` -> `b.baz()`
    let l3 = definition(&mut idx, &path, find_pos_in(src, "b.baz()", "baz"));
    assert_eq!(l3.len(), 1);
    assert_eq!(l3[0].span.start, bar_baz);

    // 4. `let first = &xs[0]; first.make_bar()`
    let l4 = definition(
        &mut idx,
        &path,
        find_pos_in(src, "first.make_bar()", "make_bar"),
    );
    assert_eq!(l4.len(), 1);
    assert_eq!(l4[0].span.start, foo_make);

    // 5. `if let Some((f2, b2)) = opt` -> `f2: Foo`, `b2: Bar`
    let l5 = definition(
        &mut idx,
        &path,
        find_pos_in(src, "f2.make_bar()", "make_bar"),
    );
    assert_eq!(l5.len(), 1);
    assert_eq!(l5[0].span.start, foo_make);

    let l6 = definition(&mut idx, &path, find_pos_in(src, "b2.baz()", "baz"));
    assert_eq!(l6.len(), 1);
    assert_eq!(l6[0].span.start, bar_baz);

    // 6. `#[derive(Clone)]` -> `let cloned = Bar.clone(); cloned.baz()`
    let l7 = definition(&mut idx, &path, find_pos_in(src, "cloned.baz()", "baz"));
    assert_eq!(l7.len(), 1);
    assert_eq!(l7[0].span.start, bar_baz);
}

#[test]
fn extension_trait_requires_import_in_scope() {
    let ext_path = PathBuf::from("/ws/src/ext.rs");
    let ext_src = r#"
pub trait StrExt {
    fn shout(&self) -> usize;
}
impl StrExt for str {
    fn shout(&self) -> usize { 1 }
}
"#;
    let a_path = PathBuf::from("/ws/src/with_import.rs");
    let a_src = r#"
use crate::ext::StrExt;
pub fn ok(s: &str) -> usize { s.shout() }
"#;
    let b_path = PathBuf::from("/ws/src/without_import.rs");
    let b_src = r#"
pub fn nope(s: &str) -> usize { s.shout() }
"#;
    let mut idx = memory_index(
        PathBuf::from("/ws"),
        vec![
            (ext_path.clone(), ext_src.to_string()),
            (a_path.clone(), a_src.to_string()),
            (b_path.clone(), b_src.to_string()),
        ],
    );

    let l_ok = definition(&mut idx, &a_path, find_pos_in(a_src, "s.shout()", "shout"));
    assert_eq!(l_ok.len(), 1);
    assert_eq!(l_ok[0].path, ext_path);
    assert_eq!(
        l_ok[0].span.start,
        find_pos_in(ext_src, "impl StrExt for str", "shout")
    );

    let l_nope = definition(&mut idx, &b_path, find_pos_in(b_src, "s.shout()", "shout"));
    assert!(l_nope.is_empty());
}

#[test]
fn match_enum_struct_patterns_range_slice_and_turbofish() {
    let path = PathBuf::from("/ws/src/patterns.rs");
    let src = r#"
pub struct Item;
impl Item {
    pub fn mark(&self) {}
}

pub struct Pair<A, B> {
    pub left: A,
    pub right: B,
}

pub enum Msg<T> {
    One(T),
    Named { payload: T },
}

pub fn make_default<T: Default>() -> T {
    T::default()
}

impl Default for Item {
    fn default() -> Self { Item }
}

pub fn run(msg: Msg<Item>, pair: Pair<Item, Vec<Item>>) {
    match msg {
        Msg::One(x) => x.mark(),
        Msg::Named { payload } => payload.mark(),
    }
    let Pair { left, right } = pair;
    left.mark();
    let sub = &right[0..1];
    for elem in sub {
        elem.mark();
    }
    let made = make_default::<Item>();
    made.mark();
}
"#;
    let mut idx = memory_index(PathBuf::from("/ws"), vec![(path.clone(), src.to_string())]);
    let item_mark = find_pos(src, "mark(&self)");

    for ctx in [
        "x.mark()",
        "payload.mark()",
        "left.mark()",
        "elem.mark()",
        "made.mark()",
    ] {
        let locs = definition(&mut idx, &path, find_pos_in(src, ctx, "mark"));
        assert_eq!(locs.len(), 1, "failed for {ctx}");
        assert_eq!(locs[0].span.start, item_mark, "wrong target for {ctx}");
    }
}

#[test]
fn semantic_references_disambiguates_same_name_functions_methods_and_shadowed_locals() {
    let bin_a = PathBuf::from("/ws/src/bin/bin_a.rs");
    let src_a = r#"
fn helper() {}

pub struct Alpha;
impl Alpha {
    pub fn run(&self) {}
}

pub struct Beta;
impl Beta {
    pub fn run(&self) {}
}

fn caller_a(a: Alpha, b: Beta) {
    helper();
    a.run();
    b.run();
    let x = 1u32;
    let _ = x;
    let x = 2u32;
    let _ = x + x;
}
"#;
    let bin_b = PathBuf::from("/ws/src/bin/bin_b.rs");
    let src_b = r#"
fn helper() {}

fn caller_b() {
    helper();
}
"#;
    let mut idx = memory_index(
        PathBuf::from("/ws"),
        vec![
            (bin_a.clone(), src_a.to_string()),
            (bin_b.clone(), src_b.to_string()),
        ],
    );

    // 1. `gr` on `fn helper()` in bin_a (include_declaration = false) -> ONLY `helper();` in bin_a.
    let refs_from_def = references(
        &mut idx,
        &bin_a,
        find_pos(src_a, "helper() {}"),
        ReferenceOptions::default(),
    );
    assert_eq!(refs_from_def.len(), 1);
    assert_eq!(refs_from_def[0].path, bin_a);
    assert_eq!(refs_from_def[0].span.start, find_pos(src_a, "helper();"));

    // 2. `gr` on call `helper();` in bin_a (include_declaration = false) -> ONLY call site, no def, no bin_b.
    let refs_from_call = references(
        &mut idx,
        &bin_a,
        find_pos(src_a, "helper();"),
        ReferenceOptions::default(),
    );
    assert_eq!(refs_from_call.len(), 1);
    assert_eq!(refs_from_call[0].path, bin_a);
    assert_eq!(refs_from_call[0].span.start, find_pos(src_a, "helper();"));

    // 3. `gr` on `Alpha::run` -> ONLY `a.run()`, NOT `b.run()` or `Beta::run`.
    let refs_alpha_run = references(
        &mut idx,
        &bin_a,
        find_pos_in(src_a, "a.run()", "run"),
        ReferenceOptions::default(),
    );
    assert_eq!(refs_alpha_run.len(), 1);
    assert_eq!(
        refs_alpha_run[0].span.start,
        find_pos_in(src_a, "a.run()", "run")
    );

    // 4. `gr` on shadowed local `let x = 2u32` -> ONLY the 2 uses on `let _ = x + x;`.
    let refs_x2 = references(
        &mut idx,
        &bin_a,
        find_pos_in(src_a, "let x = 2u32", "x"),
        ReferenceOptions::default(),
    );
    assert_eq!(refs_x2.len(), 2);
}

#[test]
fn const_match_pattern_macro_args_self_hover_and_io_result() {
    let path = PathBuf::from("/ws/src/basics.rs");
    let src = r#"
use std::io;

const MAGIC: u8 = 0x42;

pub struct Boxed;
impl Boxed {
    pub fn value(&self) -> u64 { 1 }
}

pub struct Other;
impl Other {
    pub fn value(&self) -> u64 { 2 }
}

fn load() -> io::Result<Boxed> {
    Ok(Boxed)
}

pub fn check(tag: u8, o: Other) {
    let b = load().unwrap();
    let xs = vec![b];
    match tag {
        MAGIC => {
            println!("{} {}", xs[0].value(), o.value());
        }
        _ => {}
    }
}
"#;
    let mut idx = memory_index(PathBuf::from("/ws"), vec![(path.clone(), src.to_string())]);

    // 1. `MAGIC` in `match` arm: `gd` jumps to `const MAGIC`, `gr` on `const MAGIC` finds the arm.
    let magic_def = find_pos(src, "MAGIC: u8");
    let magic_arm = find_pos(src, "MAGIC =>");
    let gd_magic = definition(&mut idx, &path, magic_arm);
    assert_eq!(gd_magic.len(), 1);
    assert_eq!(gd_magic[0].span.start, magic_def);
    let gr_magic = references(&mut idx, &path, magic_def, ReferenceOptions::default());
    assert_eq!(gr_magic.len(), 1);
    assert_eq!(gr_magic[0].span.start, magic_arm);

    // 2. `io::Result<Boxed>` expands cleanly so `load().unwrap()` -> `Boxed` -> `vec![b]` -> `xs[0].value()` inside `println!`.
    let boxed_val = find_pos(src, "value(&self) -> u64 { 1 }");
    let gd_in_macro = definition(&mut idx, &path, find_pos_in(src, "xs[0].value()", "value"));
    assert_eq!(gd_in_macro.len(), 1);
    assert_eq!(gd_in_macro[0].span.start, boxed_val);

    // 3. `gr` on `Boxed::value` finds `xs[0].value()` inside `println!` and excludes `o.value()`.
    let gr_val = references(&mut idx, &path, boxed_val, ReferenceOptions::default());
    assert_eq!(gr_val.len(), 1);
    assert_eq!(
        gr_val[0].span.start,
        find_pos_in(src, "xs[0].value()", "value")
    );

    // 4. Hover on `&self` in method signature shows `&Boxed`.
    let h_self = hover(
        &mut idx,
        &path,
        find_pos_in(src, "value(&self) -> u64 { 1 }", "self"),
    )
    .expect("hover on &self");
    assert!(
        h_self.markdown.contains("&Boxed"),
        "got: {}",
        h_self.markdown
    );
}

#[test]
fn generic_assoc_type_bounds_and_custom_derive() {
    let path = PathBuf::from("/ws/src/lib.rs");
    let src = r#"
pub trait Producer {
    type Output;
    fn next_val(&self) -> Self::Output;
}

pub trait Source {
    type Elem;
    type Cursor: Producer<Output = Self::Elem>;
}

pub struct Payload;
impl Payload {
    pub fn inspect(&self) {}
}

pub struct MacroCursor<T>(T);
pub struct Bucket<T>(T);

impl<T> Source for Bucket<T> {
    type Elem = T;
    type Cursor = MacroCursor<T>;
}

pub trait CustomSerialize {
    fn to_bytes(&self) -> Payload;
}

#[derive(CustomSerialize)]
pub struct Record;

pub fn demo(c: MacroCursor<Payload>, r: Record) {
    let p = c.next_val();
    p.inspect();
    let b = r.to_bytes();
    b.inspect();
}
"#;
    let mut idx = memory_index(PathBuf::from("/ws"), vec![(path.clone(), src.to_string())]);

    let inspect_def = find_pos(src, "inspect(&self)");

    // 1. `MacroCursor<Payload>` has no explicit `impl Producer`, only `Source::Cursor: Producer<Output = Self::Elem>`.
    let gd_p = definition(&mut idx, &path, find_pos_in(src, "p.inspect()", "inspect"));
    assert_eq!(gd_p.len(), 1);
    assert_eq!(gd_p[0].span.start, inspect_def);

    // 2. Custom `#[derive(CustomSerialize)]` resolves `r.to_bytes()` -> `Payload` -> `b.inspect()`.
    let gd_b = definition(&mut idx, &path, find_pos_in(src, "b.inspect()", "inspect"));
    assert_eq!(gd_b.len(), 1);
    assert_eq!(gd_b[0].span.start, inspect_def);
}

#[test]
fn references_exclude_tests_filters_test_files_modules_and_attrs() {
    let lib_path = PathBuf::from("/ws/src/lib.rs");
    let sub_tests_path = PathBuf::from("/ws/src/sub_tests.rs");
    let integ_path = PathBuf::from("/ws/tests/integration.rs");

    let lib_src = r#"
#[cfg(test)]
mod sub_tests;

pub fn work() {}

pub fn prod_caller() {
    work();
}

#[cfg(not(test))]
pub fn non_test_caller() {
    work();
}

#[test]
fn unit_test_fn() {
    work();
}

#[tokio::test]
async fn async_test_fn() {
    work();
}

#[cfg(test)]
mod tests {
    use super::work;
    fn helper() {
        work();
    }
    #[test]
    fn t() {
        helper();
    }
}
"#;
    let sub_tests_src = r#"
use crate::work;
fn from_cfg_test_file() {
    work();
}
"#;
    let integ_src = r#"
fn from_integration_test() {
    crate::work();
}
"#;
    let mut idx = memory_index(
        PathBuf::from("/ws"),
        vec![
            (lib_path.clone(), lib_src.to_string()),
            (sub_tests_path.clone(), sub_tests_src.to_string()),
            (integ_path.clone(), integ_src.to_string()),
        ],
    );

    let work_def = find_pos_in(lib_src, "pub fn work()", "work");

    // With exclude_tests = false: all usages (prod + not(test) + unit_test + async_test + inline cfg(test) + sub_tests.rs + tests/integration.rs).
    let all = references(
        &mut idx,
        &lib_path,
        work_def,
        ReferenceOptions {
            include_declaration: false,
            exclude_tests: false,
        },
    );
    assert!(all.len() >= 7, "expected >= 7 refs, got {all:?}");

    // With exclude_tests = true: ONLY `prod_caller` and `#[cfg(not(test))] non_test_caller`.
    let prod_only = references(
        &mut idx,
        &lib_path,
        work_def,
        ReferenceOptions {
            include_declaration: false,
            exclude_tests: true,
        },
    );
    assert_eq!(prod_only.len(), 2, "got {prod_only:?}");
    assert_eq!(
        prod_only[0].span.start,
        find_pos_in(lib_src, "prod_caller() {\n    work();", "work")
    );
    assert_eq!(
        prod_only[1].span.start,
        find_pos_in(lib_src, "non_test_caller() {\n    work();", "work")
    );

    // Target defined inside `#[cfg(test)]` still finds its test references even with exclude_tests = true.
    let helper_def = find_pos_in(lib_src, "fn helper()", "helper");
    let helper_refs = references(
        &mut idx,
        &lib_path,
        helper_def,
        ReferenceOptions {
            include_declaration: false,
            exclude_tests: true,
        },
    );
    assert_eq!(helper_refs.len(), 1);
}

fn apply_edits(src: &str, edits: &[RenameEdit]) -> String {
    let li = LineIndex::new(src);
    let mut byte_edits: Vec<(usize, usize, &str)> = edits
        .iter()
        .map(|e| {
            let s = li.byte_offset(src, e.span.start).unwrap() as usize;
            let en = li.byte_offset(src, e.span.end).unwrap() as usize;
            (s, en, e.new_text.as_str())
        })
        .collect();
    byte_edits.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));
    let mut out = src.to_string();
    for (s, en, rep) in byte_edits {
        out.replace_range(s..en, rep);
    }
    out
}

#[test]
fn rename_handles_shorthand_fields_locals_trait_impls_and_tests() {
    let path = PathBuf::from("/ws/src/lib.rs");
    let src = r#"
pub struct Foo {
    pub bar: i32,
}

pub trait Greeter {
    fn greet(&self) -> i32;
}

impl Greeter for Foo {
    fn greet(&self) -> i32 {
        self.bar
    }
}

pub fn make(bar: i32) -> i32 {
    let f = Foo { bar };
    let Foo { mut bar } = f;
    bar += 1;
    let g = Foo { bar: bar };
    g.greet() + g.bar
}

#[cfg(test)]
mod tests {
    use super::{Foo, Greeter};
    #[test]
    fn t() {
        let f = Foo { bar: 1 };
        let _ = f.greet();
    }
}
"#;
    let mut idx = memory_index(PathBuf::from("/ws"), vec![(path.clone(), src.to_string())]);

    // 1. Rename field `Foo::bar` -> `count` preserves shorthand in both expr and pat.
    let field_pos = find_pos_in(src, "pub bar: i32", "bar");
    assert_eq!(
        prepare_rename(&mut idx, &path, field_pos).map(|(_, n)| n),
        Some("bar".to_string())
    );
    let edits = rename(&mut idx, &path, field_pos, "count").unwrap();
    assert_eq!(edits.len(), 1);
    let after_field = apply_edits(src, &edits[0].1);
    assert!(after_field.contains("pub count: i32,"), "{after_field}");
    assert!(after_field.contains("self.count"), "{after_field}");
    assert!(
        after_field.contains("let f = Foo { count: bar };"),
        "{after_field}"
    );
    assert!(
        after_field.contains("let Foo { count: mut bar } = f;"),
        "{after_field}"
    );
    assert!(
        after_field.contains("let g = Foo { count: bar };"),
        "{after_field}"
    );
    assert!(after_field.contains("g.greet() + g.count"), "{after_field}");
    // Test block was also updated!
    assert!(
        after_field.contains("let f = Foo { count: 1 };"),
        "{after_field}"
    );

    // 2. Rename local param `bar` -> `val` turns `Foo { bar }` into `Foo { bar: val }`.
    let param_pos = find_pos_in(src, "make(bar: i32)", "bar");
    let edits = rename(&mut idx, &path, param_pos, "val").unwrap();
    let after_param = apply_edits(src, &edits[0].1);
    assert!(after_param.contains("make(val: i32)"), "{after_param}");
    assert!(
        after_param.contains("let f = Foo { bar: val };"),
        "{after_param}"
    );
    assert!(
        after_param.contains("let Foo { mut bar } = f;"),
        "{after_param}"
    );

    // 3. Rename shadowed pattern binding `bar += 1` -> `n` turns `Foo { mut bar }` into `Foo { bar: mut n }`.
    let pat_use_pos = find_pos_in(src, "bar += 1", "bar");
    let edits = rename(&mut idx, &path, pat_use_pos, "n").unwrap();
    let after_pat = apply_edits(src, &edits[0].1);
    assert!(
        after_pat.contains("let Foo { bar: mut n } = f;"),
        "{after_pat}"
    );
    assert!(after_pat.contains("n += 1;"), "{after_pat}");
    assert!(after_pat.contains("let g = Foo { bar: n };"), "{after_pat}");

    // 4. Rename trait method starting from `impl Greeter for Foo` updates trait, impl, prod call, AND test call.
    let impl_greet = find_pos_in(src, "fn greet(&self) -> i32 {", "greet");
    let edits = rename(&mut idx, &path, impl_greet, "hello").unwrap();
    let after_trait = apply_edits(src, &edits[0].1);
    assert!(
        after_trait.contains("fn hello(&self) -> i32;"),
        "{after_trait}"
    );
    assert!(
        after_trait.contains("fn hello(&self) -> i32 {"),
        "{after_trait}"
    );
    assert!(after_trait.contains("g.hello() + g.bar"), "{after_trait}");
    assert!(after_trait.contains("let _ = f.hello();"), "{after_trait}");

    // 5. Reject keywords and invalid identifiers.
    assert!(rename(&mut idx, &path, field_pos, "fn").is_err());
    assert!(rename(&mut idx, &path, field_pos, "123").is_err());
    assert!(prepare_rename(&mut idx, &path, find_pos_in(src, "self.bar", "self")).is_none());
}

#[test]
fn inlay_hints_cover_lets_patterns_closures_and_chains() {
    let path = PathBuf::from("/ws/src/lib.rs");
    let src = r#"
pub struct Item { pub id: u64 }
pub struct Boxed(pub Item);
impl Boxed {
    pub fn into_item(self) -> Item { self.0 }
}
pub fn make() -> Boxed { Boxed(Item { id: 1 }) }

pub fn demo(items: Vec<Item>, opt: Option<Item>) -> u64 {
    let annotated: u64 = 42;
    let inferred = make();
    let (a, b) = (annotated, inferred);
    let _ = b.into_item();
    let chained = make()
        .into_item()
        .id;
    for it in items {
        let _ = it.id;
    }
    if let Some(found) = opt {
        let _ = found.id;
    }
    let m = match opt {
        Some(v) => v.id,
        None => 0,
    };
    let mapped = [Item { id: 2 }].iter().map(|elem| elem.id);
    let _ = (a, chained, m, mapped);
    0
}
"#;
    let mut idx = memory_index(PathBuf::from("/ws"), vec![(path.clone(), src.to_string())]);
    let full = Span {
        start: Position { line: 0, col: 0 },
        end: Position { line: 200, col: 0 },
    };
    let hints = inlay_hints(&mut idx, &path, full);
    let lines: Vec<&str> = src.lines().collect();
    let rendered: Vec<String> = hints
        .iter()
        .map(|h| {
            let line = lines[h.pos.line as usize];
            let prefix = &line[..h.pos.col as usize];
            format!(
                "L{}: {}[{}]",
                h.pos.line,
                prefix.trim(),
                if h.padding_left {
                    format!(" {}", h.label)
                } else {
                    h.label.clone()
                }
            )
        })
        .collect();
    let joined = rendered.join("\n");

    // Explicit type annotations are skipped.
    assert!(!joined.contains("let annotated"), "{joined}");
    // Unannotated let, tuple pattern, for loop, if-let, match arm, closure param, and multi-line chain.
    assert!(joined.contains("let inferred[: Boxed]"), "{joined}");
    assert!(joined.contains("let (a[: u64]"), "{joined}");
    assert!(joined.contains("let (a, b[: Boxed]"), "{joined}");
    assert!(joined.contains("let chained[: u64]"), "{joined}");
    assert!(joined.contains("let chained = make()[ Boxed]"), "{joined}");
    assert!(joined.contains(".into_item()[ Item]"), "{joined}");
    assert!(joined.contains("for it[: Item]"), "{joined}");
    assert!(joined.contains("if let Some(found[: Item]"), "{joined}");
    assert!(joined.contains("Some(v[: Item]"), "{joined}");
    // Enum variant `None` in match arm is not annotated.
    assert!(!joined.contains("None["), "{joined}");
    assert!(joined.contains("|elem[: &Item]"), "{joined}");

    // Viewport range filtering only returns hints inside the requested span.
    let narrow_line = lines
        .iter()
        .position(|l| l.contains("let inferred = make();"))
        .unwrap() as u32;
    let narrow = inlay_hints(
        &mut idx,
        &path,
        Span {
            start: Position {
                line: narrow_line,
                col: 0,
            },
            end: Position {
                line: narrow_line + 1,
                col: 0,
            },
        },
    );
    assert_eq!(narrow.len(), 1, "{narrow:?}");
    assert_eq!(narrow[0].label, ": Boxed");
}

#[test]
fn references_follow_use_aliases_and_track_live_edits() {
    let lib_rs = "\
pub mod inner {
    pub struct Origin;
}
pub use inner::Origin as MidAlias;
";
    let user_rs = "\
use crate::MidAlias as FinalAlias;

fn take(x: FinalAlias) -> FinalAlias {
    x
}
";
    let other_rs = "\
struct FinalAlias;
fn unrelated(_: FinalAlias) {}
";

    let root = PathBuf::from("/ws");
    let lib_p = root.join("src/lib.rs");
    let user_p = root.join("src/user.rs");
    let other_p = root.join("src/other.rs");
    let mut idx = memory_index(
        root,
        vec![
            (lib_p.clone(), lib_rs.to_string()),
            (user_p.clone(), user_rs.to_string()),
            (other_p.clone(), other_rs.to_string()),
        ],
    );

    // 1. References from `Origin` follow transitive aliases (`MidAlias` -> `FinalAlias`)
    //    and ignore the unrelated `struct FinalAlias` in `other.rs`.
    let origin_pos = find_pos(lib_rs, "Origin;");
    let refs_from_origin = references(
        &mut idx,
        &lib_p,
        origin_pos,
        ReferenceOptions {
            include_declaration: true,
            exclude_tests: false,
        },
    );
    assert!(
        refs_from_origin
            .iter()
            .any(|l| l.path == user_p && l.span.start.line == 2),
        "expected FinalAlias param hit in user.rs: {refs_from_origin:?}"
    );
    assert!(
        !refs_from_origin.iter().any(|l| l.path == other_p),
        "unrelated FinalAlias in other.rs should not match: {refs_from_origin:?}"
    );

    // 2. Definition & references starting from the `as FinalAlias` token and its call site.
    let as_alias_pos = find_pos(user_rs, "FinalAlias;");
    let def_loc = definition(&mut idx, &user_p, as_alias_pos);
    assert_eq!(def_loc.len(), 1, "{def_loc:?}");
    assert_eq!(def_loc[0].path, lib_p);
    assert_eq!(def_loc[0].span.start.line, 1);

    let refs_from_alias = references(
        &mut idx,
        &user_p,
        find_pos(user_rs, "FinalAlias)"),
        ReferenceOptions {
            include_declaration: true,
            exclude_tests: false,
        },
    );
    assert!(
        refs_from_alias
            .iter()
            .any(|l| l.path == lib_p && l.span.start.line == 1),
        "expected Origin def hit when querying from FinalAlias: {refs_from_alias:?}"
    );

    // 3. Renaming `Origin` edits `Origin` tokens only, leaving `MidAlias`/`FinalAlias` intact.
    let edits = rename(&mut idx, &lib_p, origin_pos, "RenamedOrigin").unwrap();
    assert!(
        edits.iter().all(|(p, _)| *p == lib_p),
        "renaming Origin should not touch user.rs alias call sites: {edits:?}"
    );

    // 4. Live edits update the inverted index: adding a reference finds it, removing it drops it.
    let extra_p = idx.root.join("src/extra.rs");
    idx.set_file_text(
        &extra_p,
        "use crate::inner::Origin;\nfn f(_: Origin) {}\n".into(),
    );
    let refs_after_add = references(
        &mut idx,
        &lib_p,
        origin_pos,
        ReferenceOptions {
            include_declaration: false,
            exclude_tests: false,
        },
    );
    assert!(
        refs_after_add.iter().any(|l| l.path == extra_p),
        "expected live-added file in references: {refs_after_add:?}"
    );

    idx.set_file_text(&extra_p, "fn f() {}\n".into());
    let refs_after_remove = references(
        &mut idx,
        &lib_p,
        origin_pos,
        ReferenceOptions {
            include_declaration: false,
            exclude_tests: false,
        },
    );
    assert!(
        !refs_after_remove.iter().any(|l| l.path == extra_p),
        "removed reference should not appear after reindex: {refs_after_remove:?}"
    );
}

#[test]
fn aliased_impls_traits_variants_modules_macros_and_alias_rename() {
    let lib_p = PathBuf::from("/ws/src/lib.rs");
    let lib_rs = r#"
pub mod core_types {
    pub struct Foo;
    pub enum Color { Red, Blue }
    pub trait Greeter {
        fn greet(&self) -> u32;
    }
}

pub mod impls {
    use crate::core_types::{Foo as MyFoo, Greeter as MyGreeter};
    pub type TypeFoo = crate::core_types::Foo;

    impl MyFoo {
        pub fn from_use_alias(&self) -> u32 { 1 }
    }
    impl TypeFoo {
        pub fn from_type_alias(&self) -> u32 { 2 }
    }
    impl MyGreeter for MyFoo {
        fn greet(&self) -> u32 { 3 }
    }
}

pub mod caller {
    use crate::core_types::Color::Red as Crimson;
    use crate::core_types as ct;
    use crate::core_types::Foo as LocalFoo;

    pub fn use_all(f: ct::Foo) -> u32 {
        let _c = Crimson;
        let _ = format!("{:?}", LocalFoo);
        f.from_use_alias() + f.from_type_alias()
    }
}

pub mod unrelated_alias {
    use crate::core_types::Foo as LocalFoo;
    pub fn keep(_: LocalFoo) {}
}
"#;
    let mut idx = memory_index(PathBuf::from("/ws"), vec![(lib_p.clone(), lib_rs.into())]);

    // 1. Methods from both `impl MyFoo` (use alias) and `impl TypeFoo` (type alias) resolve.
    let d1 = definition(&mut idx, &lib_p, find_pos(lib_rs, "from_use_alias()"));
    assert_eq!(d1.len(), 1, "{d1:?}");
    assert_eq!(d1[0].span.start, find_pos(lib_rs, "from_use_alias(&self)"));

    let d2 = definition(&mut idx, &lib_p, find_pos(lib_rs, "from_type_alias()"));
    assert_eq!(d2.len(), 1, "{d2:?}");
    assert_eq!(d2[0].span.start, find_pos(lib_rs, "from_type_alias(&self)"));

    // 2. `implementation` on `Foo` finds all 3 impl blocks (use alias, type alias, trait impl).
    let foo_impls = implementation(&mut idx, &lib_p, find_pos(lib_rs, "Foo;"));
    assert_eq!(foo_impls.len(), 3, "{foo_impls:?}");

    // 3. `implementation` on `Greeter` and `references` on `Greeter::greet` find `impl MyGreeter`.
    let greeter_impls = implementation(&mut idx, &lib_p, find_pos(lib_rs, "Greeter {"));
    assert_eq!(greeter_impls.len(), 1, "{greeter_impls:?}");
    let greet_refs = references(
        &mut idx,
        &lib_p,
        find_pos(lib_rs, "greet(&self) -> u32;"),
        ReferenceOptions {
            include_declaration: true,
            exclude_tests: false,
        },
    );
    assert!(
        greet_refs
            .iter()
            .any(|l| l.span.start == find_pos(lib_rs, "greet(&self) -> u32 { 3 }")),
        "expected aliased trait impl method in references: {greet_refs:?}"
    );

    // 4. Enum variant alias (`Red as Crimson`) found in references from both sides.
    let red_refs = references(
        &mut idx,
        &lib_p,
        find_pos(lib_rs, "Red,"),
        ReferenceOptions {
            include_declaration: true,
            exclude_tests: false,
        },
    );
    assert!(
        red_refs
            .iter()
            .any(|l| l.span.start == find_pos(lib_rs, "Crimson;")),
        "expected variant alias use in references: {red_refs:?}"
    );

    // 5. Module alias (`core_types as ct`) finds `mod core_types` when queried from `ct`.
    let mod_refs = references(
        &mut idx,
        &lib_p,
        find_pos(lib_rs, "ct::Foo"),
        ReferenceOptions {
            include_declaration: true,
            exclude_tests: false,
        },
    );
    assert!(
        mod_refs
            .iter()
            .any(|l| l.span.start == find_pos(lib_rs, "core_types {")),
        "expected mod core_types from alias ct: {mod_refs:?}"
    );

    // 6. Aliased reference inside macro call (`format!("{:?}", LocalFoo)`).
    let foo_refs = references(
        &mut idx,
        &lib_p,
        find_pos(lib_rs, "Foo;"),
        ReferenceOptions {
            include_declaration: true,
            exclude_tests: false,
        },
    );
    assert!(
        foo_refs
            .iter()
            .any(|l| l.span.start == find_pos(lib_rs, "LocalFoo);")),
        "expected aliased Foo inside format! macro: {foo_refs:?}"
    );

    // 7. Renaming `LocalFoo` in `caller` must NOT touch `LocalFoo` in `unrelated_alias`.
    let alias_edits = rename(
        &mut idx,
        &lib_p,
        find_pos_in(lib_rs, "pub mod caller", "LocalFoo;"),
        "CallerFoo",
    )
    .unwrap();
    let spans: Vec<_> = alias_edits
        .iter()
        .flat_map(|(_, es)| es.iter().map(|e| e.span.start))
        .collect();
    assert!(
        spans.contains(&find_pos_in(lib_rs, "pub mod caller", "LocalFoo;")),
        "{spans:?}"
    );
    assert!(spans.contains(&find_pos(lib_rs, "LocalFoo);")), "{spans:?}");
    assert!(
        !spans.contains(&find_pos_in(lib_rs, "pub mod unrelated_alias", "LocalFoo;")),
        "unrelated module alias must not be renamed: {spans:?}"
    );
    assert!(
        !spans.contains(&find_pos(lib_rs, "LocalFoo) {}")),
        "unrelated module alias use must not be renamed: {spans:?}"
    );
}

#[test]
fn body_scoped_uses_and_local_items_do_not_leak() {
    let lib_p = PathBuf::from("/ws/src/lib.rs");
    let lib_rs = r#"
pub mod other {
    pub struct Helper;
    impl Helper {
        pub fn val(&self) -> i32 { 42 }
    }
    pub trait Ext {
        fn ext_val(&self) -> i32;
    }
    impl Ext for super::Owner {
        fn ext_val(&self) -> i32 { 7 }
    }
}

pub struct Owner;

impl Owner {
    pub fn inside_method(&self) -> i32 {
        use crate::other::Helper as MethodHelper;
        use crate::other::Ext;
        let h = MethodHelper;
        h.val() + self.ext_val()
    }

    pub fn sibling_method(&self) -> i32 {
        self.ext_val()
    }
}

pub fn with_local() -> i32 {
    use crate::other::Helper as FnHelper;
    struct LocalBox { n: i32 }
    impl LocalBox {
        fn get(&self) -> i32 { self.n }
    }
    let _h = FnHelper;
    let b = LocalBox { n: 5 };
    b.get()
}

pub fn sibling_fn() {
    let _: FnHelper;
    let _: LocalBox;
}
"#;
    let mut idx = memory_index(PathBuf::from("/ws"), vec![(lib_p.clone(), lib_rs.into())]);

    // 1. `use` inside `impl` method resolves both value and extension trait method.
    let h_val = definition(&mut idx, &lib_p, find_pos_in(lib_rs, "h.val()", "val"));
    assert_eq!(h_val.len(), 1, "{h_val:?}");
    assert_eq!(h_val[0].span.start, find_pos(lib_rs, "val(&self)"));

    let ext_in_m = definition(
        &mut idx,
        &lib_p,
        find_pos_in(lib_rs, "self.ext_val()\n    }", "ext_val"),
    );
    assert_eq!(ext_in_m.len(), 1, "{ext_in_m:?}");

    // 2. Extension trait imported inside `inside_method` must NOT leak into `sibling_method`.
    let ext_in_sibling = definition(
        &mut idx,
        &lib_p,
        find_pos_in(lib_rs, "pub fn sibling_method", "ext_val"),
    );
    assert!(
        ext_in_sibling.is_empty(),
        "method-local trait import leaked into sibling method: {ext_in_sibling:?}"
    );

    // 3. `references` on `Helper` finds both `MethodHelper` (inside impl method) and `FnHelper`.
    let helper_refs = references(
        &mut idx,
        &lib_p,
        find_pos(lib_rs, "Helper;"),
        ReferenceOptions {
            include_declaration: true,
            exclude_tests: false,
        },
    );
    assert!(
        helper_refs
            .iter()
            .any(|l| l.span.start == find_pos(lib_rs, "MethodHelper;")),
        "missing impl-method-local alias in references: {helper_refs:?}"
    );
    assert!(
        helper_refs
            .iter()
            .any(|l| l.span.start == find_pos(lib_rs, "FnHelper;")),
        "missing fn-local alias in references: {helper_refs:?}"
    );

    // 4. Local struct + local impl inside `with_local` resolves, does NOT leak to `sibling_fn`
    //    and does NOT pollute `workspace_symbols`.
    let get_def = definition(&mut idx, &lib_p, find_pos_in(lib_rs, "b.get()", "get"));
    assert_eq!(get_def.len(), 1, "{get_def:?}");
    assert_eq!(get_def[0].span.start, find_pos(lib_rs, "get(&self)"));

    let leaked_alias = definition(
        &mut idx,
        &lib_p,
        find_pos_in(lib_rs, "pub fn sibling_fn", "FnHelper"),
    );
    assert!(
        leaked_alias.is_empty(),
        "fn-local use alias leaked into sibling fn: {leaked_alias:?}"
    );
    let leaked_struct = definition(
        &mut idx,
        &lib_p,
        find_pos_in(lib_rs, "pub fn sibling_fn", "LocalBox"),
    );
    assert!(
        leaked_struct.is_empty(),
        "fn-local struct leaked into sibling fn: {leaked_struct:?}"
    );
    assert!(
        !workspace_symbols(&idx, "LocalBox")
            .iter()
            .any(|s| s.name == "LocalBox"),
        "local struct should not appear in workspace_symbols"
    );
}

#[test]
fn resolver_preserves_cross_namespace_imports_and_pub_only_isolation() {
    let lib_p = PathBuf::from("/ws/src/lib.rs");
    let lib_rs = r#"
pub mod macros {
    #[macro_export]
    macro_rules! Dual { () => {}; }
}

pub mod dual {
    pub trait Dual {}
    pub use crate::macros::Dual;
}

pub mod use_dual {
    use crate::dual::Dual;
    pub fn run() {
        Dual!();
    }
}

pub mod priv_mod {
    pub mod hidden {
        pub struct Secret;
    }
    use hidden::Secret;
    pub fn inside() -> Secret { Secret }
}

pub mod outsider {
    pub use crate::priv_mod::*;
}
"#;
    let mut idx = memory_index(PathBuf::from("/ws"), vec![(lib_p.clone(), lib_rs.into())]);

    // 1. `use crate::dual::Dual;` resolves BOTH `trait Dual` (Type) and `macro_rules! Dual` (Macro).
    let dual_defs = definition(
        &mut idx,
        &lib_p,
        find_pos_in(lib_rs, "use crate::dual::Dual;", "Dual;"),
    );
    assert_eq!(dual_defs.len(), 2, "expected trait + macro: {dual_defs:?}");

    // 2. `Dual!()` resolves to the macro.
    let macro_def = definition(&mut idx, &lib_p, find_pos(lib_rs, "Dual!()"));
    assert_eq!(macro_def.len(), 1, "{macro_def:?}");
    assert_eq!(macro_def[0].span.start, find_pos(lib_rs, "Dual { ()"));

    // 3. `pub_only = true` lookup failure (via outsider glob) must not poison `priv_mod::inside`.
    let inside_def = definition(
        &mut idx,
        &lib_p,
        find_pos_in(lib_rs, "pub fn inside()", "Secret {"),
    );
    assert_eq!(inside_def.len(), 1, "{inside_def:?}");
    assert_eq!(inside_def[0].span.start, find_pos(lib_rs, "Secret;"));
}

struct MemoryWorkspace {
    root: PathBuf,
    fs: MemoryFileSystem,
}

impl MemoryWorkspace {
    fn new(root: &str) -> Self {
        let root = PathBuf::from(root);
        let fs = MemoryFileSystem::new(&root);
        Self { root, fs }
    }

    fn write(&self, rel: &str, content: &str) -> PathBuf {
        self.fs.write(self.root.join(rel), content)
    }

    fn remove(&self, rel: &str) {
        self.fs.remove(self.root.join(rel));
    }

    fn symlink(&self, link: &str, target: &str) {
        self.fs.symlink(link, target);
    }

    fn scan(&self) -> WorkspaceIndex {
        WorkspaceIndex::scan_with_fs(&self.root, Arc::new(self.fs.clone()))
    }
}

#[test]
fn file_deletion_cfg_test_removal_path_attr_and_multi_target_crates() {
    let ws = MemoryWorkspace::new("/ws");
    ws.write(
        "Cargo.toml",
        "[package]\nname = \"demo-pkg\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    let lib_rs = r#"
pub struct LibItem;
fn priv_parent() {}

#[path = "alt/custom.rs"]
mod custom;

#[cfg(test)]
mod toggled;
"#;
    let main_rs = r#"
mod cli;
use demo_pkg::LibItem;
fn main() {
    let _ = LibItem;
    crate::cli::run();
}
"#;
    let cli_rs = "pub fn run() {}\n";
    let custom_rs = "pub fn call_parent() { super::priv_parent(); }\n";
    let toggled_rs = "pub fn use_lib() { let _ = crate::LibItem; }\n";
    let test_it_rs = r#"
mod helpers;
use demo_pkg::LibItem;
fn it() {
    let _ = LibItem;
    crate::helpers::setup();
}
"#;
    let helpers_rs = "pub fn setup() {}\n";

    let lib_p = ws.write("src/lib.rs", lib_rs);
    let main_p = ws.write("src/main.rs", main_rs);
    let cli_p = ws.write("src/cli.rs", cli_rs);
    let custom_p = ws.write("src/alt/custom.rs", custom_rs);
    let toggled_p = ws.write("src/toggled.rs", toggled_rs);
    let test_it_p = ws.write("tests/it.rs", test_it_rs);
    let helpers_p = ws.write("tests/helpers/mod.rs", helpers_rs);
    let mut idx = ws.scan();

    // 1. Multi-target separation: `src/main.rs` resolves `crate::cli::run` and `demo_pkg::LibItem`.
    let cli_def = definition(&mut idx, &main_p, find_pos(main_rs, "run()"));
    assert_eq!(cli_def.len(), 1, "{cli_def:?}");
    assert_eq!(cli_def[0].path, cli_p);

    let lib_from_main = definition(&mut idx, &main_p, find_pos(main_rs, "LibItem;"));
    assert_eq!(lib_from_main.len(), 1, "{lib_from_main:?}");
    assert_eq!(lib_from_main[0].path, lib_p);

    // 2. Integration test `tests/it.rs` resolves `crate::helpers::setup` AND `demo_pkg::LibItem`.
    let helper_def = definition(&mut idx, &test_it_p, find_pos(test_it_rs, "setup()"));
    assert_eq!(helper_def.len(), 1, "{helper_def:?}");
    assert_eq!(helper_def[0].path, helpers_p);

    let lib_from_test = definition(&mut idx, &test_it_p, find_pos(test_it_rs, "LibItem;"));
    assert_eq!(lib_from_test.len(), 1, "{lib_from_test:?}");
    assert_eq!(lib_from_test[0].path, lib_p);

    // 3. `#[path = "alt/custom.rs"]` finds references to private parent fn `priv_parent`.
    let priv_refs = references(
        &mut idx,
        &lib_p,
        find_pos(lib_rs, "priv_parent()"),
        ReferenceOptions {
            include_declaration: false,
            exclude_tests: true,
        },
    );
    assert!(
        priv_refs.iter().any(|l| l.path == custom_p),
        "expected #[path] child module reference to private parent fn: {priv_refs:?}"
    );

    // 4. Removing `#[cfg(test)]` from `mod toggled;` makes `toggled.rs` visible with `exclude_tests: true`.
    let refs_before = references(
        &mut idx,
        &lib_p,
        find_pos(lib_rs, "LibItem;"),
        ReferenceOptions {
            include_declaration: false,
            exclude_tests: true,
        },
    );
    assert!(!refs_before.iter().any(|l| l.path == toggled_p));
    assert!(!refs_before.iter().any(|l| l.path == test_it_p));

    let lib_rs_no_cfg = lib_rs.replace("#[cfg(test)]\nmod toggled;", "mod toggled;");
    idx.set_file_text(&lib_p, lib_rs_no_cfg);
    let refs_after_toggle = references(
        &mut idx,
        &lib_p,
        find_pos(lib_rs, "LibItem;"),
        ReferenceOptions {
            include_declaration: false,
            exclude_tests: true,
        },
    );
    assert!(
        refs_after_toggle.iter().any(|l| l.path == toggled_p),
        "removing #[cfg(test)] should unmark test_modules: {refs_after_toggle:?}"
    );

    // 5. Deleting `toggled.rs` from disk + `reload_from_disk` clears all ghost references & symbols.
    ws.remove("src/toggled.rs");
    idx.reload_from_disk(&toggled_p);
    let refs_after_delete = references(
        &mut idx,
        &lib_p,
        find_pos(lib_rs, "LibItem;"),
        ReferenceOptions {
            include_declaration: false,
            exclude_tests: false,
        },
    );
    assert!(
        !refs_after_delete.iter().any(|l| l.path == toggled_p),
        "deleted file should not remain in references: {refs_after_delete:?}"
    );
    assert!(
        !workspace_symbols(&idx, "use_lib")
            .iter()
            .any(|s| s.name == "use_lib"),
        "deleted file symbols should be removed from workspace_symbols"
    );
}

#[test]
fn resolver_depth_truncation_does_not_poison_shorter_path() {
    // 16 glob hops reach `m15` right at the depth limit (16), where `m15`'s glob to `leaf`
    // is truncated (>16). The second glob in `entry` enters `m15` directly at depth 1 inside
    // the SAME `Resolver` call and must still find `leaf::Target`.
    let mut src = String::from("pub mod leaf { pub struct Target; }\n");
    for i in 0..15 {
        src.push_str(&format!(
            "pub mod m{i} {{ pub use crate::m{}::*; }}\n",
            i + 1
        ));
    }
    src.push_str("pub mod m15 { pub use crate::leaf::*; }\n");
    src.push_str(
        r#"
pub mod entry {
    pub use crate::m0::*;
    pub use crate::m15::*;
    pub fn probe() -> Target { Target }
}
"#,
    );
    let lib_p = PathBuf::from("/ws/src/lib.rs");
    let mut idx = memory_index(PathBuf::from("/ws"), vec![(lib_p.clone(), src.clone())]);

    let defs = definition(&mut idx, &lib_p, find_pos(&src, "Target {"));
    assert_eq!(
        defs.len(),
        1,
        "depth-truncated lookup poisoned m15: {defs:?}"
    );
    assert_eq!(defs[0].span.start, find_pos(&src, "Target;"));
}

#[test]
fn associated_type_bounds_resolve_through_trait_and_type_aliases() {
    // `Elem` has no explicit `impl Inner for Elem`; the solver must infer `Elem: Inner<Out = Val>`
    // via `Outer::Item: AliasedInner<Out = Val>` and `impl AliasedOuter for Holder { type Item = ElemAlias; }`.
    let lib_p = PathBuf::from("/ws/src/lib.rs");
    let lib_rs = r#"
pub mod traits {
    pub struct Val;
    impl Val {
        pub fn ping(&self) -> u32 { 7 }
    }
    pub trait Inner {
        type Out;
        fn produce(&self) -> Self::Out;
    }
}

pub mod outer_mod {
    use crate::traits::Inner as AliasedInner;
    pub trait Outer {
        type Item: AliasedInner<Out = crate::traits::Val>;
    }
}

pub mod impl_mod {
    use crate::outer_mod::Outer as AliasedOuter;
    pub struct Holder;
    pub struct Elem;
    pub type ElemAlias = Elem;
    impl AliasedOuter for Holder {
        type Item = ElemAlias;
    }
}

pub fn call_ping(e: impl_mod::Elem) -> u32 {
    use traits::Inner;
    e.produce().ping()
}
"#;
    let mut idx = memory_index(PathBuf::from("/ws"), vec![(lib_p.clone(), lib_rs.into())]);

    let ping_def = definition(&mut idx, &lib_p, find_pos(lib_rs, "ping()\n"));
    assert_eq!(ping_def.len(), 1, "{ping_def:?}");
    assert_eq!(ping_def[0].span.start, find_pos(lib_rs, "ping(&self)"));
}

#[test]
fn extern_crate_alias_removed_on_live_edit_stops_resolving() {
    let ws = MemoryWorkspace::new("/ws");
    ws.write(
        "Cargo.toml",
        "[workspace]\nmembers = [\"dep_lib\", \"app\"]\nresolver = \"2\"\n",
    );
    ws.write(
        "dep_lib/Cargo.toml",
        "[package]\nname = \"dep-lib\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    let dep_rs = "pub struct Widget;\n";
    let dep_p = ws.write("dep_lib/src/lib.rs", dep_rs);

    ws.write(
        "app/Cargo.toml",
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\ndep-lib = { path = \"../dep_lib\" }\n",
    );
    let app_rs = r#"
extern crate dep_lib as aliased_dep;
pub fn make() -> aliased_dep::Widget {
    aliased_dep::Widget
}
"#;
    let app_p = ws.write("app/src/lib.rs", app_rs);
    let mut idx = ws.scan();

    let before = definition(&mut idx, &app_p, find_pos(app_rs, "Widget {"));
    assert_eq!(before.len(), 1, "{before:?}");
    assert_eq!(before[0].path, dep_p);

    let edited = app_rs.replace("extern crate dep_lib as aliased_dep;\n", "");
    idx.set_file_text(&app_p, edited.clone());

    let after = definition(&mut idx, &app_p, find_pos(&edited, "Widget {"));
    assert!(
        after.is_empty(),
        "removed `extern crate` alias must not keep resolving: {after:?}"
    );
}

#[test]
fn unsaved_file_through_symlink_and_all_cargo_targets() {
    let ws = MemoryWorkspace::new("/ws");
    ws.write(
        "Cargo.toml",
        "[package]\nname = \"demo-pkg\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    let lib_rs = "pub struct LibItem;\n";
    let tool_rs = "use demo_pkg::LibItem;\nfn main() { let _ = LibItem; }\n";
    let sub_main_rs = "mod helper;\nuse demo_pkg::LibItem;\nfn main() { let _ = LibItem; crate::helper::work(); }\n";
    let sub_helper_rs = "pub fn work() {}\n";
    let example_rs = "use demo_pkg::LibItem;\nfn main() { let _ = LibItem; }\n";
    let bench_rs = "use demo_pkg::LibItem;\nfn main() { let _ = LibItem; }\n";

    let lib_p = ws.write("src/lib.rs", lib_rs);
    let tool_p = ws.write("src/bin/tool.rs", tool_rs);
    let sub_main_p = ws.write("src/bin/sub_bin/main.rs", sub_main_rs);
    let sub_helper_p = ws.write("src/bin/sub_bin/helper.rs", sub_helper_rs);
    let example_p = ws.write("examples/ex.rs", example_rs);
    let bench_p = ws.write("benches/perf.rs", bench_rs);

    let mut idx = ws.scan();

    // Every single-file and directory Cargo target resolves `demo_pkg::LibItem` AND its own modules.
    for (p, src) in [
        (&tool_p, tool_rs),
        (&sub_main_p, sub_main_rs),
        (&example_p, example_rs),
        (&bench_p, bench_rs),
    ] {
        let d = definition(&mut idx, p, find_pos(src, "LibItem;"));
        assert_eq!(d.len(), 1, "expected LibItem from {p:?}: {d:?}");
        assert_eq!(d[0].path, lib_p);
    }
    let work_def = definition(&mut idx, &sub_main_p, find_pos(sub_main_rs, "work()"));
    assert_eq!(work_def.len(), 1, "{work_def:?}");
    assert_eq!(work_def[0].path, sub_helper_p);

    // Opening an unsaved file via a symlinked directory path and later saving it on disk
    // must map to the exact same FileId with zero duplicate references.
    ws.symlink("/linked", "/ws");
    let unsaved_via_link = PathBuf::from("/linked/src/new_unsaved.rs");
    let unsaved_src = "use crate::LibItem;\npub fn fresh() -> LibItem { LibItem }\n";
    idx.set_file_text(&unsaved_via_link, unsaved_src.into());
    let fid_before = idx
        .file_id(&unsaved_via_link)
        .expect("unsaved file indexed");

    // Now write the file to the virtual filesystem under the real path and close/reload the buffer.
    let real_saved_p = ws.write("src/new_unsaved.rs", unsaved_src);
    idx.close_file(&unsaved_via_link);
    idx.reload_from_disk(&real_saved_p);

    assert_eq!(
        idx.file_id(&real_saved_p),
        Some(fid_before),
        "unsaved symlink path and saved canonical path must share one FileId"
    );
    let refs = references(
        &mut idx,
        &lib_p,
        find_pos(lib_rs, "LibItem;"),
        ReferenceOptions {
            include_declaration: false,
            exclude_tests: false,
        },
    );
    let new_file_hits: Vec<_> = refs.iter().filter(|l| l.path == real_saved_p).collect();
    assert_eq!(
        new_file_hits.len(),
        3,
        "expected exactly 3 references in new_unsaved.rs (no duplicate FileId): {new_file_hits:?}"
    );
}

struct TestFixture {
    index: WorkspaceIndex,
    path: PathBuf,
    src: String,
}

impl TestFixture {
    fn single_file_isolated(src: &str) -> Self {
        let root = PathBuf::from("/ws");
        let path = PathBuf::from("/ws/src/lib.rs");
        let fs = MemoryFileSystem::new(&root);
        fs.write(path.clone(), src.to_string());
        let index = WorkspaceIndex::scan_with_fs(&root, Arc::new(fs));
        Self {
            index,
            path,
            src: src.to_string(),
        }
    }

    fn single_file(src: &str) -> Self {
        let path = PathBuf::from("/ws/src/lib.rs");
        let index = memory_index(PathBuf::from("/ws"), vec![(path.clone(), src.to_string())]);
        Self {
            index,
            path,
            src: src.to_string(),
        }
    }

    fn hover_in(&mut self, context: &str, needle: &str) -> String {
        let pos = find_pos_in(&self.src, context, needle);
        hover(&mut self.index, &self.path, pos)
            .unwrap_or_else(|| panic!("expected hover for `{needle}` in `{context}`"))
            .markdown
    }

    fn def_in(&mut self, context: &str, needle: &str) -> Position {
        let pos = find_pos_in(&self.src, context, needle);
        let locs = definition(&mut self.index, &self.path, pos);
        assert_eq!(
            locs.len(),
            1,
            "expected 1 definition for `{needle}` in `{context}`, got {locs:?}"
        );
        locs[0].span.start
    }
}

#[test]
fn async_block_and_async_closure_resolve_future_output() {
    let mut f = TestFixture::single_file(
        r#"
pub struct Item {
    pub id: u32,
}

pub async fn demo(flag: bool) {
    let a = async { Item { id: 1 } }.await;
    let _x = a.id;

    let b = async {
        if flag {
            return Item { id: 2 };
        }
        Item { id: 3 }
    }
    .await;
    let _y = b.id;

    let make = async |v: u32| Item { id: v };
    let c = make(7).await;
    let _z = c.id;
}
"#,
    );
    let id_def = find_pos(&f.src, "id: u32");
    assert_eq!(f.def_in("let _x = a.id", "id"), id_def);
    assert_eq!(f.def_in("let _y = b.id", "id"), id_def);
    assert_eq!(f.def_in("let _z = c.id", "id"), id_def);
    assert!(f.hover_in("let _x = a.id", "_x").contains("u32"));
    assert!(f.hover_in("let _z = c.id", "_z").contains("u32"));
}

#[test]
fn inherent_impl_bounds_disambiguate_methods() {
    let mut f = TestFixture::single_file(
        r#"
pub trait Alpha {}
pub trait Beta {}
pub struct A;
pub struct B;
pub struct C;
impl Alpha for A {}
impl Beta for B {}

pub struct Left;
pub struct Right;
pub struct Fallback;
pub struct Wrap<T>(pub T);

impl<T: Alpha> Wrap<T> {
    pub fn pick(&self) -> Left { Left }
}

impl<T: Beta> Wrap<T> {
    pub fn pick(&self) -> Right { Right }
}

pub trait FallbackExt {
    fn pick(&self) -> Fallback;
}
impl FallbackExt for Wrap<C> {
    fn pick(&self) -> Fallback { Fallback }
}

pub fn demo(wa: Wrap<A>, wb: Wrap<B>, wc: Wrap<C>) {
    let l = wa.pick();
    let r = wb.pick();
    let fb = wc.pick();
    let _ = (l, r, fb);
}
"#,
    );
    assert_eq!(
        f.def_in("let l = wa.pick()", "pick"),
        find_pos(&f.src, "pick(&self) -> Left")
    );
    assert_eq!(
        f.def_in("let r = wb.pick()", "pick"),
        find_pos(&f.src, "pick(&self) -> Right")
    );
    assert_eq!(
        f.def_in("let fb = wc.pick()", "pick"),
        find_pos(&f.src, "pick(&self) -> Fallback { Fallback }")
    );
    assert!(f.hover_in("l = wa.pick()", "l").contains("Left"));
    assert!(f.hover_in("r = wb.pick()", "r").contains("Right"));
    assert!(f.hover_in("fb = wc.pick()", "fb").contains("Fallback"));
}

#[test]
fn operator_overloading_resolves_custom_output_types() {
    let mut f = TestFixture::single_file(
        r#"
use core::ops::{Add, Neg, Sub};

pub struct Point;
pub struct Delta {
    pub mag: i32,
}
pub struct Inverted {
    pub back: bool,
}

impl Sub<Point> for Point {
    type Output = Delta;
    fn sub(self, _rhs: Point) -> Delta { Delta { mag: 1 } }
}

impl Add<Delta> for Point {
    type Output = Point;
    fn add(self, _rhs: Delta) -> Point { Point }
}

impl Neg for Delta {
    type Output = Inverted;
    fn neg(self) -> Inverted { Inverted { back: true } }
}

pub fn demo(p1: Point, p2: Point) {
    let d = p1 - p2;
    let _m = d.mag;
    let moved = Point + d;
    let inv = -Delta { mag: 2 };
    let _b = inv.back;
    let shifted = 1u64 << 3u32;
    let _ = (moved, shifted);
}
"#,
    );
    assert_eq!(
        f.def_in("let _m = d.mag", "mag"),
        find_pos(&f.src, "mag: i32")
    );
    assert_eq!(
        f.def_in("let _b = inv.back", "back"),
        find_pos(&f.src, "back: bool")
    );
    assert!(f.hover_in("let d = p1 - p2", "d").contains("Delta"));
    assert!(
        f.hover_in("let moved = Point + d", "moved")
            .contains("Point")
    );
    assert!(f.hover_in("let inv = -Delta", "inv").contains("Inverted"));
    assert!(f.hover_in("let shifted = 1u64", "shifted").contains("u64"));
}

#[test]
fn trait_impl_specificity_prefers_concrete_over_generic_and_blanket() {
    let mut f = TestFixture::single_file(
        r#"
pub trait Tag {
    type Out;
}

pub struct Special;
pub struct Other;
pub struct Boxed<T>(pub T);

pub struct GenericOut;
pub struct WrapOut;
pub struct SpecialOut;

// Deliberately declare blanket and generic impls BEFORE the concrete impl.
impl<T> Tag for T {
    type Out = GenericOut;
}
impl<T> Tag for Boxed<T> {
    type Out = WrapOut;
}
impl Tag for Boxed<Special> {
    type Out = SpecialOut;
}

pub fn tag_out<T: Tag>(_v: T) -> T::Out {
    loop {}
}

pub fn demo() {
    let a = tag_out(Boxed(Special));
    let b = tag_out(Boxed(Other));
    let c = tag_out(Other);
    let _ = (a, b, c);
}
"#,
    );
    let ha = f.hover_in("a = tag_out", "a");
    let hb = f.hover_in("b = tag_out", "b");
    let hc = f.hover_in("c = tag_out", "c");
    assert!(ha.contains("SpecialOut"), "a hover: {ha}");
    assert!(hb.contains("WrapOut"), "b hover: {hb}");
    assert!(hc.contains("GenericOut"), "c hover: {hc}");
}

#[test]
fn deref_and_array_to_slice_coercions_infer_generics() {
    let mut f = TestFixture::single_file(
        r#"
use core::ops::Deref;

pub struct Item {
    pub tag: u16,
}

pub struct Holder<T>(pub T);

impl<T> Deref for Holder<T> {
    type Target = T;
    fn deref(&self) -> &T { &self.0 }
}

pub fn first<T>(s: &[T]) -> &T {
    &s[0]
}

pub fn borrow_ref<T>(x: &T) -> &T {
    x
}

pub fn demo(v: Vec<Item>, arr: [Item; 2], h: Holder<Item>) {
    let from_vec = first(&v);
    let _t1 = from_vec.tag;
    let from_arr = first(&arr);
    let _t2 = from_arr.tag;
    let from_holder: &Item = borrow_ref(&h);
    let _t3 = from_holder.tag;
}
"#,
    );
    let tag_def = find_pos(&f.src, "tag: u16");
    assert_eq!(f.def_in("let _t1 = from_vec.tag", "tag"), tag_def);
    assert_eq!(f.def_in("let _t2 = from_arr.tag", "tag"), tag_def);
    assert_eq!(f.def_in("let _t3 = from_holder.tag", "tag"), tag_def);
    assert!(
        f.hover_in("let from_vec = first", "from_vec")
            .contains("&Item")
    );
    assert!(
        f.hover_in("let from_arr = first", "from_arr")
            .contains("&Item")
    );
}

#[test]
fn generic_associated_types_and_chained_associated_types() {
    let mut f = TestFixture::single_file(
        r#"
pub struct Payload {
    pub code: u8,
}

pub struct Wrapped<T> {
    pub inner: T,
}

pub trait Lending {
    type Item<U>;
    fn get<U>(&self, v: U) -> Self::Item<U>;
}

pub struct Store;

impl Lending for Store {
    type Item<U> = Wrapped<U>;
    fn get<U>(&self, v: U) -> Self::Item<U> {
        Wrapped { inner: v }
    }
}

pub trait MyIter {
    type Item;
}

pub struct PayloadIter;
impl MyIter for PayloadIter {
    type Item = Payload;
}

pub trait Container {
    type Iter: MyIter;
}

pub struct Bucket;
impl Container for Bucket {
    type Iter = PayloadIter;
}

pub fn first_item<C: Container>(_c: C) -> C::Iter::Item {
    loop {}
}

pub fn demo(s: Store, b: Bucket) {
    let w = s.get(Payload { code: 9 });
    let _c1 = w.inner.code;
    let p = first_item(b);
    let _c2 = p.code;
}
"#,
    );
    let code_def = find_pos(&f.src, "code: u8");
    assert_eq!(f.def_in("let _c1 = w.inner.code", "code"), code_def);
    assert_eq!(f.def_in("let _c2 = p.code", "code"), code_def);
    assert!(
        f.hover_in("let w = s.get", "w")
            .contains("Wrapped<Payload>")
    );
    assert!(f.hover_in("let p = first_item", "p").contains("Payload"));
}

#[test]
fn call_hierarchy_prepare_incoming_and_outgoing() {
    let mut f = TestFixture::single_file(
        r#"
macro_rules! wrap_call {
    ($e:expr) => { $e };
}

pub struct Worker;
pub struct OtherWorker;

pub trait Runner {
    fn step(&self);
}

impl Worker {
    pub fn new() -> Self {
        Self
    }
    pub fn run(&self) {
        self.step();
    }
}

impl Runner for Worker {
    fn step(&self) {
        leaf();
    }
}

impl Runner for OtherWorker {
    fn step(&self) {}
}

pub fn call_other(o: &OtherWorker) {
    o.step();
}

pub fn leaf() -> u32 {
    1
}

pub fn apply(cb: fn() -> u32) -> u32 {
    cb()
}

pub fn caller_multi(w: &Worker) -> u32 {
    use crate::leaf as renamed_leaf;
    let a = leaf();
    let b = renamed_leaf();
    let c = apply(leaf);
    let d = wrap_call!(leaf());
    w.run();
    a + b + c + d
}

pub fn generic_runner<R: Runner>(r: &R) {
    r.step();
}

pub fn outer_with_nested() {
    fn inner() {
        leaf();
    }
    inner();
}

pub fn recurse(n: u32) -> u32 {
    if n == 0 { 0 } else { recurse(n - 1) }
}

#[test]
fn test_leaf() {
    leaf();
}
"#,
    );

    // 1. prepareCallHierarchy on definition, call site, non-callable, and body fallback
    let prep_leaf = super::prepare_call_hierarchy(
        &mut f.index,
        &f.path,
        find_pos_in(&f.src, "pub fn leaf", "leaf"),
    );
    assert_eq!(prep_leaf.len(), 1);
    assert_eq!(prep_leaf[0].name, "leaf");
    assert_eq!(prep_leaf[0].kind, crate::parse::DefKind::Function);

    let prep_from_call = super::prepare_call_hierarchy(
        &mut f.index,
        &f.path,
        find_pos_in(&f.src, "let a = leaf()", "leaf"),
    );
    assert_eq!(prep_from_call, prep_leaf);

    let prep_step = super::prepare_call_hierarchy(
        &mut f.index,
        &f.path,
        find_pos_in(&f.src, "fn step(&self) {", "step"),
    );
    assert_eq!(prep_step.len(), 1);
    assert_eq!(prep_step[0].name, "<Worker as Runner>::step");
    assert_eq!(prep_step[0].kind, crate::parse::DefKind::Method);
    assert_eq!(prep_step[0].detail, None);

    let prep_new = super::prepare_call_hierarchy(
        &mut f.index,
        &f.path,
        find_pos_in(&f.src, "pub fn new()", "new"),
    );
    assert_eq!(prep_new.len(), 1);
    assert_eq!(prep_new[0].name, "Worker::new");
    assert_eq!(prep_new[0].kind, crate::parse::DefKind::Function);

    let prep_run = super::prepare_call_hierarchy(
        &mut f.index,
        &f.path,
        find_pos_in(&f.src, "pub fn run(&self)", "run"),
    );
    assert_eq!(prep_run.len(), 1);
    assert_eq!(prep_run[0].name, "Worker::run");
    assert_eq!(prep_run[0].kind, crate::parse::DefKind::Method);

    let prep_trait_step = super::prepare_call_hierarchy(
        &mut f.index,
        &f.path,
        find_pos_in(&f.src, "fn step(&self);", "step"),
    );
    assert_eq!(prep_trait_step.len(), 1);
    assert_eq!(prep_trait_step[0].name, "Runner::step");
    assert_eq!(prep_trait_step[0].kind, crate::parse::DefKind::Method);

    // Non-callable top-level struct produces no call hierarchy item.
    assert!(
        super::prepare_call_hierarchy(
            &mut f.index,
            &f.path,
            find_pos_in(&f.src, "pub struct Worker", "Worker"),
        )
        .is_empty()
    );

    // Non-callable local inside a function falls back to the enclosing function.
    let prep_fallback = super::prepare_call_hierarchy(
        &mut f.index,
        &f.path,
        find_pos_in(&f.src, "let a = leaf()", "a"),
    );
    assert_eq!(prep_fallback.len(), 1);
    assert_eq!(prep_fallback[0].name, "caller_multi");

    // 2. incomingCalls for `leaf` (exclude_tests = true):
    //    - `<Worker as Runner>::step` (1 call), `caller_multi` (4 calls: leaf(), renamed_leaf(), apply(leaf), wrap_call!(leaf()),
    //      NOT counting `use crate::leaf as renamed_leaf`), `inner` (1 call, NOT attributed to outer_with_nested).
    let leaf_pos = prep_leaf[0].selection_span.start;
    let inc_no_tests = super::incoming_calls(&mut f.index, &f.path, leaf_pos, true);
    let inc_summary: Vec<(&str, usize)> = inc_no_tests
        .iter()
        .map(|c| (c.from.name.as_str(), c.from_ranges.len()))
        .collect();
    assert_eq!(
        inc_summary,
        vec![
            ("<Worker as Runner>::step", 1),
            ("caller_multi", 4),
            ("inner", 1),
        ],
        "unexpected incoming calls without tests: {inc_summary:?}"
    );

    // Including tests adds `test_leaf`.
    let inc_with_tests = super::incoming_calls(&mut f.index, &f.path, leaf_pos, false);
    assert!(inc_with_tests.iter().any(|c| c.from.name == "test_leaf"));

    // Trait impl method incomingCalls finds concrete (`Worker::run`) and generic (`generic_runner`)
    // callers, while excluding unrelated sibling impl callers (`call_other` on `OtherWorker`).
    let step_inc = super::incoming_calls(
        &mut f.index,
        &f.path,
        prep_step[0].selection_span.start,
        true,
    );
    let step_callers: Vec<&str> = step_inc.iter().map(|c| c.from.name.as_str()).collect();
    assert_eq!(step_callers, vec!["Worker::run", "generic_runner"]);

    // Querying the trait method `Runner::step` itself includes all impls' concrete callers too.
    let trait_step_inc = super::incoming_calls(
        &mut f.index,
        &f.path,
        prep_trait_step[0].selection_span.start,
        true,
    );
    let trait_step_callers: Vec<&str> = trait_step_inc
        .iter()
        .map(|c| c.from.name.as_str())
        .collect();
    assert_eq!(
        trait_step_callers,
        vec!["Worker::run", "call_other", "generic_runner"]
    );

    // Self-recursive function appears as its own incoming and outgoing caller.
    let recurse_pos = find_pos_in(&f.src, "pub fn recurse", "recurse");
    let rec_in = super::incoming_calls(&mut f.index, &f.path, recurse_pos, true);
    assert_eq!(rec_in.len(), 1);
    assert_eq!(rec_in[0].from.name, "recurse");
    assert_eq!(rec_in[0].from_ranges.len(), 1);
    let rec_out = super::outgoing_calls(&mut f.index, &f.path, recurse_pos);
    assert_eq!(rec_out.len(), 1);
    assert_eq!(rec_out[0].to.name, "recurse");

    // 3. outgoingCalls for `caller_multi`:
    //    `leaf` (4 call sites incl. alias, callback, macro arg), `apply` (1), `wrap_call` (1), `Worker::run` (1).
    let caller_pos = find_pos_in(&f.src, "pub fn caller_multi", "caller_multi");
    let out = super::outgoing_calls(&mut f.index, &f.path, caller_pos);
    let out_summary: Vec<(&str, usize)> = out
        .iter()
        .map(|c| (c.to.name.as_str(), c.from_ranges.len()))
        .collect();
    assert_eq!(
        out_summary,
        vec![
            ("leaf", 4),
            ("apply", 1),
            ("wrap_call", 1),
            ("Worker::run", 1),
        ],
        "unexpected outgoing calls: {out_summary:?}"
    );

    // Nested `fn inner` calls do not leak into `outer_with_nested`'s outgoing calls.
    let outer_pos = find_pos_in(&f.src, "pub fn outer_with_nested", "outer_with_nested");
    let outer_out = super::outgoing_calls(&mut f.index, &f.path, outer_pos);
    let outer_callees: Vec<&str> = outer_out.iter().map(|c| c.to.name.as_str()).collect();
    assert_eq!(outer_callees, vec!["inner"]);

    // Trait method declaration without default body has no outgoing calls.
    let trait_step_pos = find_pos_in(&f.src, "fn step(&self);", "step");
    assert!(super::outgoing_calls(&mut f.index, &f.path, trait_step_pos).is_empty());
}

#[test]
fn cyclic_glob_imports_terminate_without_exponential_blowup() {
    // 8 modules each glob-importing 3 others in a dense cycle (3^16 > 43M paths without memoization).
    let mut src = String::from("pub mod target { pub fn real_fn() -> u32 { 42 } }\n");
    for i in 0..8 {
        let a = (i + 1) % 8;
        let b = (i + 2) % 8;
        let c = (i + 3) % 8;
        src.push_str(&format!(
            "pub mod m{i} {{\n    pub use super::m{a}::*;\n    pub use super::m{b}::*;\n    pub use super::m{c}::*;\n"
        ));
        if i == 7 {
            src.push_str("    pub use super::target::*;\n");
        }
        src.push_str("}\n");
    }
    src.push_str(
        r#"
use m0::*;
pub fn caller() {
    let _x = nonexistent_symbol();
    let _y = real_fn();
}
"#,
    );

    let mut f = TestFixture::single_file_isolated(&src);
    let start = std::time::Instant::now();
    // Missing symbol through dense cyclic globs must fail fast, not spin for 3^16 steps.
    assert!(
        super::definition(
            &mut f.index,
            &f.path,
            find_pos_in(&f.src, "nonexistent_symbol()", "nonexistent_symbol"),
        )
        .is_empty()
    );
    assert!(
        start.elapsed() < std::time::Duration::from_secs(1),
        "cyclic glob lookup took too long: {:?}",
        start.elapsed()
    );

    // Real symbol reachable through the same cyclic glob graph still resolves cleanly.
    assert_eq!(
        f.def_in("let _y = real_fn()", "real_fn"),
        find_pos_in(&f.src, "pub fn real_fn", "real_fn")
    );
}

#[test]
fn cyclic_blanket_trait_impls_terminate_and_preserve_specificity() {
    let mut f = TestFixture::single_file_isolated(
        r#"
pub struct Good;
pub struct NoImpl;
pub struct GoodHit { pub ok: u32 }
pub struct FallbackHit { pub bad: u32 }
pub struct Wrap<T>(pub T);
pub struct Boxed<T>(pub T);

pub trait A {
    type Item;
    fn a_item(&self) -> Self::Item;
}

pub trait B {
    type Out;
    fn b_out(&self) -> Self::Out;
}

pub trait C {
    fn c_call(&self) -> u32;
}

// Mutually recursive and multi-blanket impls that would branch exponentially on failing lookups.
impl<T: A> B for T {
    type Out = T::Item;
    fn b_out(&self) -> Self::Out { loop {} }
}
impl<T: B> A for T {
    type Item = T::Out;
    fn a_item(&self) -> Self::Item { loop {} }
}
impl<T: A> A for &T {
    type Item = T::Item;
    fn a_item(&self) -> Self::Item { loop {} }
}
impl<T: A> A for &mut T {
    type Item = T::Item;
    fn a_item(&self) -> Self::Item { loop {} }
}
impl<T: A> A for Wrap<T> {
    type Item = T::Item;
    fn a_item(&self) -> Self::Item { loop {} }
}
impl<T: B> A for Boxed<T> {
    type Item = T::Out;
    fn a_item(&self) -> Self::Item { loop {} }
}
impl<T: A> C for T where T::Item: C {
    fn c_call(&self) -> u32 { 0 }
}

// Concrete impl declared AFTER all blanket impls must still win.
impl A for Good {
    type Item = GoodHit;
    fn a_item(&self) -> Self::Item { GoodHit { ok: 1 } }
}

pub fn check(g: Wrap<&Good>, missing: NoImpl, wrapped_missing: Wrap<&Boxed<NoImpl>>) {
    let hit = g.a_item();
    let _v1 = hit.ok;
    let via_b = g.b_out();
    let _v2 = via_b.ok;
    let _m1 = missing.a_item();
    let _m2 = missing.c_call();
    let _m3 = wrapped_missing.a_item();
    let _m4 = wrapped_missing.b_out();
}
"#,
    );

    let start = std::time::Instant::now();
    let full = Span {
        start: Position { line: 0, col: 0 },
        end: Position { line: 1000, col: 0 },
    };
    // Failing lookups on cyclic blanket impls must terminate quickly instead of spinning.
    let _ = super::inlay_hints(&mut f.index, &f.path, full);
    for (line, tok) in [
        ("let _m1 = missing.a_item()", "a_item"),
        ("let _m2 = missing.c_call()", "c_call"),
        ("let _m3 = wrapped_missing.a_item()", "a_item"),
        ("let _m4 = wrapped_missing.b_out()", "b_out"),
    ] {
        let _ = super::hover(&mut f.index, &f.path, find_pos_in(&f.src, line, tok));
    }
    assert!(
        start.elapsed() < std::time::Duration::from_secs(2),
        "cyclic blanket trait lookup took too long: {:?}",
        start.elapsed()
    );

    // Concrete impl still wins over blanket impls declared before it, including through Wrap<&Good> and B.
    let ok_def = find_pos_in(&f.src, "pub ok: u32", "ok");
    assert_eq!(f.def_in("let _v1 = hit.ok", "ok"), ok_def);
    assert_eq!(f.def_in("let _v2 = via_b.ok", "ok"), ok_def);
}

#[test]
fn prop_random_trait_impl_graphs_terminate_and_ignore_order() {
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }
        fn range(&mut self, upper: usize) -> usize {
            (self.next() as usize) % upper
        }
        fn shuffle<T>(&mut self, slice: &mut [T]) {
            for i in (1..slice.len()).rev() {
                let j = self.range(i + 1);
                slice.swap(i, j);
            }
        }
    }

    let trait_names = ["Tr0", "Tr1", "Tr2"];
    let mut rng = Rng(0x5EED_CAFE_1234_5678);
    let total_start = std::time::Instant::now();

    for case in 0..40 {
        let num_traits = 2 + rng.range(2); // 2..=3 traits
        let mut impls: Vec<String> = Vec::new();

        // Always include one concrete impl for Tr0 so we can assert specificity + order independence.
        impls.push(
            "impl Tr0 for Concrete {\n    type Out = ConcreteHit;\n    fn get(&self) -> Self::Out { ConcreteHit }\n}"
                .to_string(),
        );

        // Generate 6..=12 random generic/blanket/cyclic impls with optional recursive & assoc bounds.
        let num_impls = 6 + rng.range(7);
        for _ in 0..num_impls {
            let tr = trait_names[rng.range(num_traits)];
            let bound_tr = trait_names[rng.range(num_traits)];
            let self_kind = rng.range(5);
            let target = match self_kind {
                0 => "T",
                1 => "&T",
                2 => "&mut T",
                3 => "Wrap<T>",
                _ => "Wrap<&T>",
            };
            let use_bound = rng.range(4) != 0;
            let use_assoc_where = use_bound && rng.range(3) == 0;
            let out_ty = match rng.range(3) {
                0 if use_bound => "T::Out".to_string(),
                1 => "WrapHit".to_string(),
                _ => "BlanketHit".to_string(),
            };
            let generic = if use_bound {
                format!("<T: {bound_tr}>")
            } else {
                "<T>".to_string()
            };
            let where_clause = if use_assoc_where {
                let assoc_tr = trait_names[rng.range(num_traits)];
                format!(" where T::Out: {assoc_tr}")
            } else {
                String::new()
            };
            impls.push(format!(
                "impl{generic} {tr} for {target}{where_clause} {{\n    type Out = {out_ty};\n    fn get(&self) -> Self::Out {{ loop {{}} }}\n}}"
            ));
        }

        let build_src = |ordered_impls: &[String]| -> String {
            let mut src = String::from(
                "pub struct Concrete;\npub struct Missing;\npub struct ConcreteHit;\npub struct WrapHit;\npub struct BlanketHit;\npub struct Wrap<T>(pub T);\n",
            );
            for tr in &trait_names[..num_traits] {
                src.push_str(&format!(
                    "pub trait {tr} {{\n    type Out;\n    fn get(&self) -> Self::Out;\n}}\n"
                ));
            }
            for imp in ordered_impls {
                src.push_str(imp);
                src.push('\n');
            }
            src.push_str(
                r#"
pub fn probe(c: Concrete, w: Wrap<Concrete>, m: Missing, wm: Wrap<&Missing>) {
    let c_out: <Concrete as Tr0>::Out = Tr0::get(&c);
    let w_out = <Wrap<Concrete> as Tr0>::get(&w);
    let m_out = <Missing as Tr0>::get(&m);
    let wm_out = <Wrap<&Missing> as Tr0>::get(&wm);
    let _ = (c_out, w_out, m_out, wm_out);
}
"#,
            );
            src
        };

        let mut order_a = impls.clone();
        rng.shuffle(&mut order_a);
        let mut order_b = impls;
        rng.shuffle(&mut order_b);

        let src_a = build_src(&order_a);
        let src_b = build_src(&order_b);

        let case_start = std::time::Instant::now();
        let mut fa = TestFixture::single_file_isolated(&src_a);
        let mut fb = TestFixture::single_file_isolated(&src_b);
        let full = Span {
            start: Position { line: 0, col: 0 },
            end: Position { line: 1000, col: 0 },
        };

        // 1. Concrete impl always wins over every blanket/generic impl in both orderings.
        let hover_a = super::hover(
            &mut fa.index,
            &fa.path,
            find_pos_in(&fa.src, "let c_out:", "c_out"),
        )
        .map(|h| h.markdown)
        .unwrap_or_default();
        let hover_b = super::hover(
            &mut fb.index,
            &fb.path,
            find_pos_in(&fb.src, "let c_out:", "c_out"),
        )
        .map(|h| h.markdown)
        .unwrap_or_default();
        assert!(
            hover_a.contains("ConcreteHit") && hover_b.contains("ConcreteHit"),
            "case {case}: concrete impl did not win.\nhover_a={hover_a:?}\nhover_b={hover_b:?}\nsrc_a:\n{src_a}"
        );
        assert_eq!(
            hover_a, hover_b,
            "case {case}: Concrete hover depended on impl order.\nsrc_a:\n{src_a}\nsrc_b:\n{src_b}"
        );

        // 2. Failing lookups and inlay hints terminate rapidly without panicking.
        let _ = super::inlay_hints(&mut fa.index, &fa.path, full);
        let _ = super::inlay_hints(&mut fb.index, &fb.path, full);
        let _ = super::hover(
            &mut fa.index,
            &fa.path,
            find_pos_in(&fa.src, "let wm_out =", "wm_out"),
        );
        assert!(
            case_start.elapsed() < std::time::Duration::from_secs(2),
            "case {case}: random trait graph took too long ({:?}):\n{src_a}",
            case_start.elapsed()
        );
    }

    assert!(
        total_start.elapsed() < std::time::Duration::from_secs(10),
        "40 random trait graphs took too long: {:?}",
        total_start.elapsed()
    );
}

#[test]
fn references_narrow_by_receiver_type_and_follow_producers_and_globs() {
    let root = PathBuf::from("/ws");
    let lib_path = PathBuf::from("/ws/src/lib.rs");
    let producer_path = PathBuf::from("/ws/src/producer.rs");
    let consumer_path = PathBuf::from("/ws/src/consumer.rs");
    let glob_path = PathBuf::from("/ws/src/glob_caller.rs");

    let lib_src = r#"
pub mod producer;
pub mod consumer;
pub mod glob_caller;
pub mod noise0; pub mod noise1; pub mod noise2; pub mod noise3; pub mod noise4;
pub mod noise5; pub mod noise6; pub mod noise7; pub mod noise8; pub mod noise9;

pub struct Ring {
    pub count: usize,
}
impl Ring {
    pub fn new() -> Self { Self { count: 0 } }
    pub fn len(&self) -> usize { self.count }
}

pub trait CustomCollect {
    fn collect(&self) -> usize;
}
pub trait SubCollect: CustomCollect {}
impl CustomCollect for Ring {
    fn collect(&self) -> usize { self.count }
}
impl SubCollect for Ring {}
pub trait RingExt {
    fn into_ring(self) -> Ring;
}
impl RingExt for usize {
    fn into_ring(self) -> Ring { Ring { count: self } }
}
"#;
    let producer_src = r#"
use crate::{CustomCollect, Ring};

pub struct Holder {
    pub inner: Ring,
}

pub struct DerefWrap(Ring);
impl std::ops::Deref for DerefWrap {
    type Target = Ring;
    fn deref(&self) -> &Self::Target { &self.0 }
}

pub fn make_ring() -> Ring { Ring::new() }
pub fn make_dyn() -> Box<dyn CustomCollect> { Box::new(Ring::new()) }
pub fn make_wrap() -> DerefWrap { DerefWrap(Ring::new()) }
pub fn via_local_alias() -> Ring {
    type LocalRing = Ring;
    LocalRing::new()
}
"#;
    // Consumer NEVER mentions `Ring` or `CustomCollect` directly; reaches them via producers,
    // Deref, trait method decl `RingExt::into_ring`, and supertrait `SubCollect`.
    let consumer_src = r#"
use crate::{RingExt, SubCollect};
use crate::producer::{Holder, make_dyn, make_ring, make_wrap};

pub fn use_all<T: SubCollect>(h: Holder, sub: &T) -> usize {
    let a = make_ring().len();
    let b = h.inner.len();
    let c = make_wrap().len();
    let d = 7usize.into_ring().len();
    let e = h.inner.count;
    let f = make_dyn().collect();
    let g = sub.collect();
    let k = <T as SubCollect>::collect(sub);
    a + b + c + d + e + f + g + k
}
"#;
    let glob_src = r#"
use crate::*;

pub fn via_glob(r: &Ring) -> usize {
    r.collect()
}
"#;

    let mut files = vec![
        (lib_path.clone(), lib_src.to_string()),
        (producer_path.clone(), producer_src.to_string()),
        (consumer_path.clone(), consumer_src.to_string()),
        (glob_path.clone(), glob_src.to_string()),
    ];
    // Add 10 unrelated noise files containing `new`, `len`, `count`, `collect` so narrowing triggers (> 8 files).
    for i in 0..10 {
        files.push((
            PathBuf::from(format!("/ws/src/noise{i}.rs")),
            format!(
                "pub struct Noise{i} {{ pub count: usize }}\nimpl Noise{i} {{\n    pub fn new() -> Self {{ Self {{ count: 0 }} }}\n    pub fn len(&self) -> usize {{ self.count }}\n    pub fn collect(&self) -> usize {{ self.count }}\n}}\npub fn f{i}() -> usize {{ let n = Noise{i}::new(); n.len() + n.count + n.collect() }}\n"
            ),
        ));
    }

    let mut idx = memory_index(root, files);
    let opts = ReferenceOptions {
        include_declaration: false,
        exclude_tests: true,
    };

    // 1. Inherent `self` method `Ring::len` found across producer, fn-return, pub field, Deref, and trait method decl.
    let len_refs = references(
        &mut idx,
        &lib_path,
        find_pos_in(lib_src, "pub fn len(", "len"),
        opts,
    );
    assert_eq!(
        len_refs.len(),
        4,
        "expected 4 Ring::len calls in consumer (make_ring, h.inner, make_wrap, into_ring), got: {len_refs:?}"
    );
    assert!(len_refs.iter().all(|l| l.path == consumer_path));

    // 2. Inherent associated fn `Ring::new` found in producer.rs including private `type LocalRing = Ring`.
    let new_refs = references(
        &mut idx,
        &lib_path,
        find_pos_in(lib_src, "pub fn new(", "new"),
        opts,
    );
    assert_eq!(
        new_refs.len(),
        4,
        "expected 4 Ring::new calls in producer (incl. LocalRing::new), got: {new_refs:?}"
    );
    assert!(new_refs.iter().all(|l| l.path == producer_path));

    // 3. Struct field `Ring.count` found in consumer.rs via `h.inner.count` + lib.rs.
    let field_refs = references(
        &mut idx,
        &lib_path,
        find_pos_in(lib_src, "pub count:", "count"),
        opts,
    );
    assert!(
        field_refs.iter().any(|l| l.path == consumer_path),
        "expected h.inner.count in consumer.rs, got: {field_refs:?}"
    );

    // 4. Non-prelude trait method `CustomCollect::collect` found via glob, `Box<dyn Trait>`,
    // supertrait `T: SubCollect`, and UFCS `<T as SubCollect>::collect` (regression for cursor_idx panic).
    let col_refs = references(
        &mut idx,
        &lib_path,
        find_pos_in(lib_src, "fn collect(&self) -> usize;", "collect"),
        opts,
    );
    let consumer_col_hits = col_refs.iter().filter(|l| l.path == consumer_path).count();
    assert!(
        consumer_col_hits >= 2,
        "expected dyn + supertrait collect calls in consumer, got: {col_refs:?}"
    );
    assert!(
        col_refs.iter().any(|l| l.path == glob_path),
        "missing glob-imported trait call: {col_refs:?}"
    );

    // Direct goto-definition on `<T as SubCollect>::collect` must not panic on TYPE_ANCHOR path segments.
    let _ = definition(
        &mut idx,
        &consumer_path,
        find_pos_in(consumer_src, "<T as SubCollect>::collect", "collect"),
    );
}

/// Minimal deterministic PRNG for reproducible property tests.
struct PropRng(u64);

impl PropRng {
    fn new(seed: u64) -> Self {
        Self(seed | 1)
    }
    fn next_u64(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
    fn coin(&mut self, num: usize, den: usize) -> bool {
        self.usize(den) < num
    }
    fn pick<'a, T>(&mut self, slice: &'a [T]) -> &'a T {
        &slice[self.usize(slice.len())]
    }
}

/// Compositional random multi-file Rust workspace generator for general LSP property tests.
/// Produces arbitrary combinations of modules, `use` trees/globs/aliases, structs/enums/type aliases,
/// traits/supertraits/impls/`Deref`, and recursive expressions/statements.
fn gen_random_workspace(rng: &mut PropRng, n_mods: usize) -> Vec<(PathBuf, String)> {
    const TYPE_NAMES: &[&str] = &["Alpha", "Beta", "Gamma", "Delta"];
    const TRAIT_NAMES: &[&str] = &["TraitA", "TraitB", "TraitC"];
    const METHOD_NAMES: &[&str] = &["new", "len", "get", "work", "into_inner"];
    const FIELD_NAMES: &[&str] = &["val", "inner", "count", "item"];

    let mut files = Vec::with_capacity(n_mods + 1);
    let mut lib_src = String::new();
    for m in 0..n_mods {
        lib_src.push_str(&format!("pub mod m{m};\n"));
    }

    // Track items declared in earlier modules so later modules can import, wrap, alias, or call them.
    struct DeclType {
        mod_idx: usize,
        name: String,
        assoc_methods: Vec<String>,
    }
    struct DeclTrait {
        mod_idx: usize,
        name: String,
        methods: Vec<String>,
    }
    struct DeclFn {
        mod_idx: usize,
        name: String,
    }

    let mut types: Vec<DeclType> = Vec::new();
    let mut traits: Vec<DeclTrait> = Vec::new();
    let mut fns: Vec<DeclFn> = Vec::new();

    fn gen_expr(
        rng: &mut PropRng,
        depth: usize,
        locals: &[String],
        types: &[DeclType],
        traits: &[DeclTrait],
        fns: &[DeclFn],
    ) -> String {
        if depth == 0 {
            if !locals.is_empty() && rng.coin(2, 3) {
                return rng.pick(locals).clone();
            }
            if !types.is_empty() && rng.coin(1, 2) {
                let t = rng.pick(types);
                if let Some(m) = t.assoc_methods.first() {
                    return if rng.coin(1, 4) {
                        format!("::crate::m{}::{}::{m}()", t.mod_idx, t.name)
                    } else {
                        format!("{}::{m}()", t.name)
                    };
                }
            }
            if !fns.is_empty() && rng.coin(1, 2) {
                let f = rng.pick(fns);
                return format!("{}()", f.name);
            }
            return format!("{}usize", rng.usize(10));
        }
        match rng.usize(10) {
            0 if !locals.is_empty() => {
                let recv = gen_expr(rng, depth - 1, locals, types, traits, fns);
                let m = *rng.pick(METHOD_NAMES);
                format!("({recv}).{m}()")
            }
            1 if !locals.is_empty() => {
                let recv = gen_expr(rng, depth - 1, locals, types, traits, fns);
                let f = *rng.pick(FIELD_NAMES);
                format!("({recv}).{f}")
            }
            2 if !types.is_empty() && !traits.is_empty() => {
                let t = rng.pick(types);
                let tr = rng.pick(traits);
                let m = tr.methods.first().map_or("work", String::as_str);
                let arg = gen_expr(rng, depth - 1, locals, types, traits, fns);
                format!("<{} as {}>::{m}(&{arg})", t.name, tr.name)
            }
            3 => {
                let cond = rng.coin(1, 2);
                let a = gen_expr(rng, depth - 1, locals, types, traits, fns);
                let b = gen_expr(rng, depth - 1, locals, types, traits, fns);
                format!("if {cond} {{ {a} }} else {{ {b} }}")
            }
            4 => {
                let body = gen_expr(rng, depth - 1, locals, types, traits, fns);
                let arg = gen_expr(rng, 0, locals, types, traits, fns);
                format!("(|x| {{ let _ = x; {body} }})({arg})")
            }
            5 => {
                let scrut = gen_expr(rng, depth - 1, locals, types, traits, fns);
                let arm = gen_expr(rng, depth - 1, locals, types, traits, fns);
                format!("match {scrut} {{ _ => {arm} }}")
            }
            6 => {
                let inner = gen_expr(rng, depth - 1, locals, types, traits, fns);
                format!("vec![{inner}]")
            }
            7 => {
                let inner = gen_expr(rng, depth - 1, locals, types, traits, fns);
                format!("{{ let tmp = {inner}; tmp }}")
            }
            8 if !types.is_empty() => {
                let t = rng.pick(types);
                let m = *rng.pick(METHOD_NAMES);
                format!("{}::<usize>::{m}()", t.name)
            }
            _ => gen_expr(rng, 0, locals, types, traits, fns),
        }
    }

    for m in 0..n_mods {
        let mut src = String::new();
        // Random imports from earlier modules (direct, aliased, glob, leading `::`, nested).
        for prev in 0..m {
            match rng.usize(5) {
                0 => src.push_str(&format!("use crate::m{prev}::*;\n")),
                1 => src.push_str(&format!("use super::m{prev}::*;\n")),
                2 => {
                    if let Some(t) = types.iter().find(|t| t.mod_idx == prev) {
                        if rng.coin(1, 2) {
                            src.push_str(&format!(
                                "use crate::m{prev}::{} as Alias_{m}_{prev};\n",
                                t.name
                            ));
                        } else {
                            src.push_str(&format!("use ::crate::m{prev}::{{{}}};\n", t.name));
                        }
                    }
                }
                3 => {
                    if let Some(f) = fns.iter().find(|f| f.mod_idx == prev) {
                        src.push_str(&format!("use crate::m{prev}::{};\n", f.name));
                    }
                }
                _ => {}
            }
        }

        // Optionally declare a trait (possibly with a supertrait from an earlier module).
        if rng.coin(1, 2) {
            let tr_name = format!("{}_{m}", rng.pick(TRAIT_NAMES));
            let super_clause = if !traits.is_empty() && rng.coin(1, 2) {
                let base = rng.pick(&traits);
                format!(": crate::m{}::{}", base.mod_idx, base.name)
            } else {
                String::new()
            };
            let mname = (*rng.pick(METHOD_NAMES)).to_string();
            let ret_ty = if !types.is_empty() && rng.coin(1, 3) {
                let t = rng.pick(&types);
                format!("crate::m{}::{}", t.mod_idx, t.name)
            } else {
                "usize".to_string()
            };
            src.push_str(&format!(
                "pub trait {tr_name}{super_clause} {{\n    type Assoc;\n    fn {mname}(&self) -> {ret_ty};\n}}\n"
            ));
            traits.push(DeclTrait {
                mod_idx: m,
                name: tr_name,
                methods: vec![mname],
            });
        }

        // Declare a struct (record or tuple) with fields possibly referencing earlier types.
        let ty_name = format!("{}_{m}", rng.pick(TYPE_NAMES));
        let is_tuple = rng.coin(1, 3);
        let field_name = (*rng.pick(FIELD_NAMES)).to_string();
        let field_ty = if !types.is_empty() && rng.coin(1, 2) {
            let t = rng.pick(&types);
            format!("crate::m{}::{}", t.mod_idx, t.name)
        } else {
            "usize".to_string()
        };
        if is_tuple {
            src.push_str(&format!("pub struct {ty_name}(pub {field_ty});\n"));
        } else {
            src.push_str(&format!(
                "pub struct {ty_name} {{ pub {field_name}: {field_ty}, pub extra: usize }}\n"
            ));
        }

        // Inherent impl with `new` + a `&self` method.
        let self_m = (*rng.pick(&METHOD_NAMES[1..])).to_string();
        let init_val = if field_ty == "usize" {
            "0usize".to_string()
        } else {
            format!("{field_ty}::new()")
        };
        let ctor_body = if is_tuple {
            format!("Self({init_val})")
        } else {
            format!("Self {{ {field_name}: {init_val}, extra: 1 }}")
        };
        let self_body = if is_tuple { "0" } else { "self.extra" };
        src.push_str(&format!(
            "impl {ty_name} {{\n    pub fn new() -> Self {{ {ctor_body} }}\n    pub fn {self_m}(&self) -> usize {{ {self_body} }}\n}}\n"
        ));

        // Optionally impl `Deref` to an earlier type.
        if !types.is_empty() && !is_tuple && field_ty != "usize" && rng.coin(1, 3) {
            src.push_str(&format!(
                "impl std::ops::Deref for {ty_name} {{\n    type Target = {field_ty};\n    fn deref(&self) -> &Self::Target {{ &self.{field_name} }}\n}}\n"
            ));
        }

        // Optionally impl an existing trait for this struct.
        if !traits.is_empty() && rng.coin(2, 3) {
            let tr = rng.pick(&traits);
            let tr_m = &tr.methods[0];
            src.push_str(&format!(
                "impl crate::m{}::{} for {ty_name} {{\n    type Assoc = Self;\n    fn {tr_m}(&self) -> usize {{ 1 }}\n}}\n",
                tr.mod_idx, tr.name
            ));
        }

        // Optionally declare a pub or private type alias to an earlier type.
        if !types.is_empty() && rng.coin(1, 2) {
            let t = rng.pick(&types);
            let vis = if rng.coin(1, 2) { "pub " } else { "" };
            src.push_str(&format!(
                "{vis}type TyAlias_{m} = crate::m{}::{};\n",
                t.mod_idx, t.name
            ));
        }

        // Declare a producer function returning this or an earlier type, plus a driver with recursive exprs.
        let prod_fn = format!("make_{m}");
        let ret_t = if !types.is_empty() && rng.coin(1, 2) {
            let t = rng.pick(&types);
            format!("crate::m{}::{}", t.mod_idx, t.name)
        } else {
            ty_name.clone()
        };
        src.push_str(&format!(
            "pub fn {prod_fn}() -> {ret_t} {{ {ret_t}::new() }}\n"
        ));
        fns.push(DeclFn {
            mod_idx: m,
            name: prod_fn,
        });

        let mut locals = vec!["v0".to_string(), "v1".to_string()];
        src.push_str(&format!(
            "pub fn driver_{m}(v0: {ty_name}) -> usize {{\n    let v1 = {ret_t}::new();\n"
        ));
        if rng.coin(1, 3) {
            src.push_str(&format!(
                "    type LocalAlias = {ty_name};\n    let _ = LocalAlias::new();\n"
            ));
        }
        let n_stmts = 2 + rng.usize(4);
        for s_idx in 0..n_stmts {
            let expr = gen_expr(rng, 2, &locals, &types, &traits, &fns);
            let bind = format!("x{s_idx}");
            src.push_str(&format!("    let {bind} = {expr};\n"));
            locals.push(bind);
        }
        src.push_str(&format!("    let _ = v0.{self_m}();\n    0\n}}\n"));

        types.push(DeclType {
            mod_idx: m,
            name: ty_name,
            assoc_methods: vec!["new".to_string()],
        });

        files.push((PathBuf::from(format!("/ws/src/m{m}.rs")), src));
    }

    files.insert(0, (PathBuf::from("/ws/src/lib.rs"), lib_src));
    files
}

fn token_positions(src: &str) -> Vec<Position> {
    use ra_ap_syntax::{AstNode, SyntaxKind};
    let sf = crate::parse::parse_source_file(src);
    let li = crate::parse::LineIndex::new(src);
    let mut positions: Vec<Position> = sf
        .syntax()
        .descendants_with_tokens()
        .filter_map(|el| el.into_token())
        .filter(|t| {
            matches!(
                t.kind(),
                SyntaxKind::IDENT | SyntaxKind::SELF_TYPE_KW | SyntaxKind::SELF_KW
            )
        })
        .map(|t| li.position(src, u32::from(t.text_range().start())))
        .collect();
    positions.dedup();
    positions
}

fn randomly_corrupt(rng: &mut PropRng, src: &str) -> String {
    let mut out = src.to_string();
    match rng.usize(4) {
        0 => {
            // Truncate at a random char boundary (simulates mid-edit EOF).
            let mut cut = rng.usize(out.len().max(1));
            while cut > 0 && !out.is_char_boundary(cut) {
                cut -= 1;
            }
            out.truncate(cut);
        }
        1 => {
            // Insert multi-byte UTF-8 / incomplete delimiter at a random char boundary.
            let mut at = rng.usize(out.len().max(1));
            while at > 0 && !out.is_char_boundary(at) {
                at -= 1;
            }
            let junk = *rng.pick(&["<T as >::", "::", "foo!(\"é", "Self::", "impl { ", "use ::"]);
            out.insert_str(at, junk);
        }
        2 => {
            // Delete a random slice between two char boundaries.
            let mut a = rng.usize(out.len().max(1));
            let mut b = rng.usize(out.len().max(1));
            if a > b {
                std::mem::swap(&mut a, &mut b);
            }
            while a > 0 && !out.is_char_boundary(a) {
                a -= 1;
            }
            while b > a && !out.is_char_boundary(b) {
                b -= 1;
            }
            out.replace_range(a..b, "");
        }
        _ => {
            // Replace a random token with malformed syntax.
            out.push_str("\nfn wip<T>() { let _ = <T as >::x; let _ = bar!(\"é");
        }
    }
    out
}

#[test]
fn prop_random_workspaces_satisfy_general_lsp_invariants() {
    use crate::query::{incoming_calls, outgoing_calls, prepare_call_hierarchy};
    use ra_ap_syntax::AstNode;

    let opts = ReferenceOptions {
        include_declaration: true,
        exclude_tests: true,
    };
    let start = std::time::Instant::now();
    let mut seed0_rng = PropRng::new(0x51A7_0001u64);
    let initial_files = gen_random_workspace(&mut seed0_rng, 10);
    let mut idx = memory_index(PathBuf::from("/ws"), initial_files);

    for seed in 0..5u64 {
        let mut rng = PropRng::new(0x51A7_0001u64.wrapping_add(seed * 9973));
        // 10 modules so candidate file counts exceed narrowing thresholds naturally.
        let files = gen_random_workspace(&mut rng, 10);
        if seed > 0 {
            for (p, s) in &files {
                idx.set_file_text(p, s.clone());
            }
        }

        // Invariants 1-4 across sampled files & tokens:
        // - no query panics,
        // - narrowed `references` == un-narrowed `references`,
        // - `references` reflexivity (every named workspace `definition` finds itself),
        // - `rename` & call hierarchy never panic.
        for (path, src) in &files {
            let sf = crate::parse::parse_source_file(src);
            let li = crate::parse::LineIndex::new(src);
            let _ = inlay_hints(&mut idx, path, li.span(src, sf.syntax().text_range()));

            let positions = token_positions(src);
            let step = (positions.len() / 6).max(1);
            for pos in positions.into_iter().step_by(step) {
                let defs = definition(&mut idx, path, pos);
                let _ = hover(&mut idx, path, pos);

                let narrowed = references(&mut idx, path, pos, opts);
                let full = crate::query::references_unnarrowed(&mut idx, path, pos, opts);
                assert_eq!(
                    narrowed,
                    full,
                    "seed {seed}: narrowing mismatch at {}:{}:{}",
                    path.display(),
                    pos.line + 1,
                    pos.col
                );

                // Reflexivity: for every named workspace definition (non-empty span, excluding
                // file-root module jumps at 0:0), `references(..., include_declaration: true)`
                // must include the declaration itself.
                for d in &defs {
                    if d.path.starts_with("/ws/") && d.span.start != d.span.end {
                        let d_refs = references(&mut idx, &d.path, d.span.start, opts);
                        assert!(
                            d_refs.iter().any(|r| r.path == d.path && r.span == d.span),
                            "seed {seed}: definition at {}:{}:{} not found in its own references: {d_refs:?}",
                            d.path.display(),
                            d.span.start.line + 1,
                            d.span.start.col
                        );
                    }
                }

                let _ = rename(&mut idx, path, pos, "renamed_sym");
                for item in prepare_call_hierarchy(&mut idx, path, pos) {
                    let _ = incoming_calls(&mut idx, &item.path, item.selection_span.start, true);
                    let _ = outgoing_calls(&mut idx, &item.path, item.selection_span.start);
                }
            }
        }

        // Invariant 5: live corruption/truncation never panics any query, and on the final seed
        // verify the incrementally updated index matches a freshly scanned WorkspaceIndex.
        let edit_i = 1 + rng.usize(files.len() - 1);
        let (edit_path, orig_src) = files[edit_i].clone();
        let mutated = randomly_corrupt(&mut rng, &orig_src);

        idx.set_file_text(&edit_path, mutated.clone());
        let mut fresh_idx = (seed == 4).then(|| {
            let mut fresh_files = files.clone();
            fresh_files[edit_i].1 = mutated.clone();
            memory_index(PathBuf::from("/ws"), fresh_files)
        });

        let sf = crate::parse::parse_source_file(&mutated);
        let li = crate::parse::LineIndex::new(&mutated);
        let _ = inlay_hints(
            &mut idx,
            &edit_path,
            li.span(&mutated, sf.syntax().text_range()),
        );

        let mut_positions = token_positions(&mutated);
        let step = (mut_positions.len() / 6).max(1);
        for pos in mut_positions.into_iter().step_by(step) {
            let def_inc = definition(&mut idx, &edit_path, pos);
            let refs_inc = references(&mut idx, &edit_path, pos, opts);
            let _ = hover(&mut idx, &edit_path, pos);
            if let Some(fidx) = fresh_idx.as_mut() {
                assert_eq!(
                    def_inc,
                    definition(fidx, &edit_path, pos),
                    "seed {seed}: incremental definition diverged from fresh index at {}:{}:{}",
                    edit_path.display(),
                    pos.line + 1,
                    pos.col
                );
                assert_eq!(
                    refs_inc,
                    references(fidx, &edit_path, pos, opts),
                    "seed {seed}: incremental references diverged from fresh index at {}:{}:{}",
                    edit_path.display(),
                    pos.line + 1,
                    pos.col
                );
            }
        }
    }

    assert!(
        start.elapsed() < std::time::Duration::from_secs(45),
        "general workspace prop tests took too long: {:?}",
        start.elapsed()
    );
}

#[test]
fn prop_self_hosted_corpus_queries_and_corruptions_never_panic() {
    use crate::query::{incoming_calls, outgoing_calls, prepare_call_hierarchy};

    // Load rusant's own production source files into an in-memory workspace (real Rust syntax corpus).
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let rel_files = [
        "src/main.rs",
        "src/fs.rs",
        "src/deps.rs",
        "src/parse.rs",
        "src/index.rs",
        "src/resolve.rs",
        "src/lsp.rs",
        "src/ty/mod.rs",
        "src/ty/infer.rs",
        "src/query.rs",
    ];
    let mut files = Vec::new();
    for rel in rel_files {
        let content = std::fs::read_to_string(manifest_dir.join(rel)).expect("read own src");
        files.push((PathBuf::from("/self").join(rel), content));
    }
    let mut idx = memory_index(PathBuf::from("/self"), files.clone());
    let mut rng = PropRng::new(0xC0DE_B00C_9999);
    let opts = ReferenceOptions {
        include_declaration: true,
        exclude_tests: true,
    };

    // Sweep sampled positions across real production files for panics & narrowing equivalence.
    for (path, src) in &files {
        let positions = token_positions(src);
        let samples = 3.min(positions.len());
        for _ in 0..samples {
            let pos = *rng.pick(&positions);
            let _ = definition(&mut idx, path, pos);
            let _ = hover(&mut idx, path, pos);
            let narrowed = references(&mut idx, path, pos, opts);
            let full = crate::query::references_unnarrowed(&mut idx, path, pos, opts);
            assert_eq!(
                narrowed,
                full,
                "self-hosted narrowing mismatch at {}:{}:{}",
                path.display(),
                pos.line + 1,
                pos.col
            );
            for item in prepare_call_hierarchy(&mut idx, path, pos) {
                let _ = incoming_calls(&mut idx, &item.path, item.selection_span.start, true);
                let _ = outgoing_calls(&mut idx, &item.path, item.selection_span.start);
            }
        }
    }

    // Apply random corruptions/truncations to copies of real files and ensure zero panics.
    for _ in 0..5 {
        let (path, orig) = rng.pick(&files).clone();
        let broken = randomly_corrupt(&mut rng, &orig);
        idx.set_file_text(&path, broken.clone());
        let positions = token_positions(&broken);
        if let Some(&pos) = (!positions.is_empty()).then(|| rng.pick(&positions)) {
            let win = Span {
                start: Position {
                    line: pos.line.saturating_sub(15),
                    col: 0,
                },
                end: Position {
                    line: pos.line + 15,
                    col: 0,
                },
            };
            let _ = inlay_hints(&mut idx, &path, win);
        }
        for _ in 0..5.min(positions.len()) {
            let pos = *rng.pick(&positions);
            let _ = definition(&mut idx, &path, pos);
            let _ = hover(&mut idx, &path, pos);
            let _ = references(&mut idx, &path, pos, opts);
        }
        idx.set_file_text(&path, orig);
    }
}

#[test]
fn disambiguates_multiple_generic_trait_impls_on_same_self_type() {
    let mut f = TestFixture::single_file(
        r#"
pub struct MsgA;
pub struct MsgB;
pub struct OutA;
pub struct OutB;

pub trait Handler<M> {
    type Output;
    fn handle(&self, msg: M) -> Self::Output;
}

pub struct Actor;

impl Handler<MsgA> for Actor {
    type Output = OutA;
    fn handle(&self, _msg: MsgA) -> OutA {
        OutA
    }
}

impl Handler<MsgB> for Actor {
    type Output = OutB;
    fn handle(&self, _msg: MsgB) -> OutB {
        OutB
    }
}

pub fn send_a(a: &Actor) -> OutA {
    let res_a = a.handle(MsgA);
    res_a
}

pub fn send_b(a: &Actor) -> OutB {
    let res_b = a.handle(MsgB);
    res_b
}

pub trait ConvertFrom<T> {
    fn convert_from(v: T) -> Self;
}

pub struct Target;

impl ConvertFrom<MsgA> for Target {
    fn convert_from(_v: MsgA) -> Self { Target }
}

impl ConvertFrom<MsgB> for Target {
    fn convert_from(_v: MsgB) -> Self { Target }
}

pub fn make_target() -> Target {
    Target::convert_from(MsgB)
}

pub trait ViewAs<T> {
    fn view_as(&self) -> T;
}

pub struct Buf;

impl ViewAs<OutA> for Buf {
    fn view_as(&self) -> OutA { OutA }
}

impl ViewAs<OutB> for Buf {
    fn view_as(&self) -> OutB { OutB }
}

pub fn read_view(b: &Buf) -> OutB {
    let v: OutB = b.view_as();
    v
}

pub fn generic_send<A: Handler<MsgA, Output = OutA> + Handler<MsgB, Output = OutB>>(a: &A) -> OutB {
    let out = a.handle(MsgB);
    out
}

pub trait ConvertInto<T> {
    fn convert_into(self) -> T;
}

impl<T, U: ConvertFrom<T>> ConvertInto<U> for T {
    fn convert_into(self) -> U {
        U::convert_from(self)
    }
}

pub fn via_into() -> Target {
    let t: Target = MsgB.convert_into();
    t
}
"#,
    );

    // 1. Method call on same Self with two generic trait impls disambiguates by argument type.
    let def_b = definition(
        &mut f.index,
        &f.path,
        find_pos_in(&f.src, "a.handle(MsgB)", "handle"),
    );
    assert_eq!(def_b.len(), 1);
    assert_eq!(
        def_b[0].span.start,
        find_pos_in(&f.src, "fn handle(&self, _msg: MsgB)", "handle")
    );

    // Return type resolves to the matching impl's Output (OutB, not OutA).
    let hov_b = hover(
        &mut f.index,
        &f.path,
        find_pos_in(&f.src, "let res_b = a.handle(MsgB)", "res_b"),
    )
    .expect("hover on res_b");
    assert!(hov_b.markdown.contains("OutB"), "{}", hov_b.markdown);

    // incoming_calls on Handler<MsgB>::handle finds send_b and generic_send (not send_a).
    let inc_b = super::incoming_calls(
        &mut f.index,
        &f.path,
        find_pos_in(&f.src, "fn handle(&self, _msg: MsgB)", "handle"),
        true,
    );
    let mut callers: Vec<&str> = inc_b.iter().map(|c| c.from.name.as_str()).collect();
    callers.sort();
    assert_eq!(callers, vec!["generic_send", "send_b"]);

    // 2. Associated function call (like Target::from(MsgB)) disambiguates by argument type.
    let def_from = definition(
        &mut f.index,
        &f.path,
        find_pos_in(&f.src, "Target::convert_from(MsgB)", "convert_from"),
    );
    assert_eq!(def_from.len(), 1);
    assert_eq!(
        def_from[0].span.start,
        find_pos_in(&f.src, "fn convert_from(_v: MsgB)", "convert_from")
    );

    // 3. Zero-arg generic trait method (like AsRef) disambiguates by expected return type.
    let def_view = definition(
        &mut f.index,
        &f.path,
        find_pos_in(&f.src, "b.view_as()", "view_as"),
    );
    assert_eq!(def_view.len(), 1);
    assert_eq!(
        def_view[0].span.start,
        find_pos_in(&f.src, "fn view_as(&self) -> OutB", "view_as")
    );

    // 4. Generic param with multiple bounds on the same trait disambiguates by argument type.
    let hov_gen = hover(
        &mut f.index,
        &f.path,
        find_pos_in(&f.src, "let out = a.handle(MsgB)", "out"),
    )
    .expect("hover on generic out");
    assert!(hov_gen.markdown.contains("OutB"), "{}", hov_gen.markdown);

    // 5. Blanket Into<U> resolves via expected return type.
    let def_into = definition(
        &mut f.index,
        &f.path,
        find_pos_in(&f.src, "MsgB.convert_into()", "convert_into"),
    );
    assert_eq!(def_into.len(), 1);
    assert_eq!(
        def_into[0].span.start,
        find_pos_in(&f.src, "fn convert_into(self) -> U", "convert_into")
    );
}

#[test]
fn external_disk_shrink_never_panics_and_refresh_updates_index() {
    let padding = "// ".to_string() + &"x".repeat(400) + "\n";
    let caller_v1 =
        format!("use crate::helper;\n{padding}pub fn old_caller() -> u32 {{ helper() }}\n");
    let caller_v2 = "use crate::helper;\npub fn new_caller() -> u32 { helper() }\n";
    let lib_src = "mod caller;\npub fn helper() -> u32 { 1 }\n";

    let root = PathBuf::from("/ws");
    let fs = MemoryFileSystem::new(&root);
    fs.write(
        root.join("Cargo.toml"),
        "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n",
    );
    let lib_path = fs.write(root.join("src/lib.rs"), lib_src);
    let caller_path = fs.write(root.join("src/caller.rs"), &caller_v1);
    let mut index = WorkspaceIndex::scan_with_fs(&root, Arc::new(fs.clone()));
    let helper_pos = find_pos_in(lib_src, "pub fn helper", "helper");

    // Simulate an external edit shrinking caller.rs on disk without editor notification.
    // Even before refresh_modified_files (mid-query race), stale Def::range must never panic.
    let old_caller_fid = index.file_id(&caller_path).unwrap();
    let old_caller_def = crate::index::DefRef {
        file_id: old_caller_fid,
        def_idx: 0,
    };
    let old_caller_pos = find_pos_in(&caller_v1, "pub fn old_caller", "old_caller");
    fs.write(&caller_path, caller_v2);

    assert!(
        index
            .syntax_at(old_caller_fid, index.get_def(old_caller_def).range)
            .is_none()
    );
    let _ = super::outgoing_calls(&mut index, &caller_path, old_caller_pos);
    let _ = super::incoming_calls(&mut index, &lib_path, helper_pos, true);
    let _ = hover(&mut index, &caller_path, old_caller_pos);

    // After refresh_modified_files, stale defs are reindexed from disk and queries see new_caller.
    index.refresh_modified_files(None);
    let inc = super::incoming_calls(&mut index, &lib_path, helper_pos, true);
    assert_eq!(inc.len(), 1);
    assert_eq!(inc[0].from.name, "new_caller");

    let new_caller_pos = find_pos_in(caller_v2, "pub fn new_caller", "new_caller");
    let out = super::outgoing_calls(&mut index, &caller_path, new_caller_pos);
    assert_eq!(out.len(), 1);
    assert_eq!(out[0].to.name, "helper");

    // Open unsaved editor buffers must not be overwritten by refresh_modified_files.
    let unsaved = "use crate::helper;\npub fn unsaved_caller() -> u32 { helper() }\n";
    index.set_file_text(&caller_path, unsaved.to_string());
    fs.write(&caller_path, "pub fn disk_only() {}\n");
    index.refresh_modified_files(None);
    let inc_open = super::incoming_calls(&mut index, &lib_path, helper_pos, true);
    assert_eq!(inc_open.len(), 1);
    assert_eq!(inc_open[0].from.name, "unsaved_caller");

    // Closing the buffer and deleting the file on disk removes stale references on refresh.
    index.close_file(&caller_path);
    fs.remove(&caller_path);
    index.refresh_modified_files(None);
    assert!(super::incoming_calls(&mut index, &lib_path, helper_pos, true).is_empty());
}
