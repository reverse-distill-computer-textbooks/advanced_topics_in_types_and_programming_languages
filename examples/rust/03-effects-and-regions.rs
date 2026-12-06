use std::collections::BTreeSet;
enum Expr {
    Int,
    Read(&'static str),
    Sum(Box<Expr>, Box<Expr>),
}
fn effects(e: &Expr) -> BTreeSet<&'static str> {
    match e {
        Expr::Int => BTreeSet::new(),
        Expr::Read(r) => BTreeSet::from([*r]),
        Expr::Sum(a, b) => effects(a).union(&effects(b)).copied().collect(),
    }
}
fn can_escape(local: &str, body: &Expr) -> bool {
    !effects(body).contains(local)
}
fn main() {
    let pair = Expr::Sum(Box::new(Expr::Read("local")), Box::new(Expr::Read("outer")));
    assert_eq!(effects(&pair), BTreeSet::from(["local", "outer"]));
    assert!(!can_escape("local", &pair));
    assert!(can_escape("unused", &pair));
    assert!(can_escape("local", &Expr::Int));
    println!("A closure cannot escape a region that its body may read.");
}
