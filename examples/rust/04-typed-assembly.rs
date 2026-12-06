use std::collections::BTreeMap;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ty { Int, Tuple }
fn check_transfer<'a>(
    entry: &[(&'a str, Ty)], assignments: &[(&'a str, Ty)], required: &[(&str, Ty)],
) -> bool {
    let mut registers: BTreeMap<_, _> = entry.iter().copied().collect();
    registers.extend(assignments.iter().copied());
    required.iter().all(|(r, t)| registers.get(*r) == Some(t))
}
fn main() {
    use Ty::{Int, Tuple};
    assert!(check_transfer(&[("a", Int)], &[("b", Tuple)], &[("a", Int), ("b", Tuple)]));
    assert!(!check_transfer(&[("a", Int)], &[("a", Tuple)], &[("a", Int)]));
    assert!(!check_transfer(&[], &[], &[("b", Tuple)]));
    println!("Block typing rejects wrong and missing target registers.");
}
