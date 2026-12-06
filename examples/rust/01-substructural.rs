use std::collections::BTreeSet;
fn valid(ctx: &[char], uses: &[char], mode: &str) -> bool {
    let declared: BTreeSet<_> = ctx.iter().copied().collect();
    let actual: BTreeSet<_> = uses.iter().copied().collect();
    assert_eq!(declared.len(), ctx.len());
    if actual.len() != uses.len() { return false; }
    match mode {
        "linear" => declared == actual,
        "affine" => actual.is_subset(&declared),
        "ordered" => ctx == uses,
        _ => panic!("unknown mode"),
    }
}
fn main() {
    assert!(valid(&['a', 'b'], &['b', 'a'], "linear"));
    assert!(!valid(&['a', 'b'], &['b', 'a'], "ordered"));
    assert!(!valid(&['a', 'b'], &['a', 'a'], "affine"));
    assert!(!valid(&['a', 'b'], &['b'], "linear"));
    assert!(valid(&['a', 'b'], &['b'], "affine"));
    println!("Same usages can satisfy linear typing but not the ordered rule.");
}
