fn extensional<A: Copy, B: Eq>(f: impl Fn(A) -> B, g: impl Fn(A) -> B, domain: &[A]) -> bool {
    domain.iter().copied().all(|x| f(x) == g(x))
}
fn main() {
    let domain = [false, true];
    let table = [false, true];
    assert!(extensional(|b| table[b as usize], |b| b, &domain));
    assert!(!extensional(|b: bool| !b, |b| b, &domain));
    assert!(extensional(|_| (), |_| (), &domain));
    println!("Different function bodies can have the same observations.");
}
