use std::collections::BTreeMap;
#[derive(Clone, Copy)]
enum Instruction { Set(&'static str, i32), DivideBy(&'static str) }
#[derive(PartialEq, Eq)]
enum Claim { KnownNonzero, KnownZero, DivisorNonzero }
fn verify(prog: &[Instruction], proof: &[Claim]) -> bool {
    if prog.len() != proof.len() { return false; }
    let mut registers = BTreeMap::new();
    for (op, claim) in prog.iter().zip(proof) {
        let checked = match *op {
            Instruction::Set(r, n) => {
                registers.insert(r, n != 0);
                if n == 0 { Claim::KnownZero } else { Claim::KnownNonzero }
            }
            Instruction::DivideBy(r) => {
                if registers.get(r) != Some(&true) { return false; }
                Claim::DivisorNonzero
            }
        };
        if &checked != claim { return false; }
    }
    true
}
fn main() {
    use Claim::{DivisorNonzero, KnownNonzero, KnownZero};
    use Instruction::{DivideBy, Set};
    let prog = [Set("r", 3), DivideBy("r")];
    assert!(verify(&prog, &[KnownNonzero, DivisorNonzero]));
    assert!(!verify(&[Set("r", 0), prog[1]], &[KnownZero, DivisorNonzero]));
    assert!(!verify(&prog, &[KnownNonzero]));
    println!("Certificate checked against the exact instruction sequence.");
}
