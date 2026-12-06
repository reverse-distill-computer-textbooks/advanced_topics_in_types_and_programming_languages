use std::collections::BTreeMap;
#[derive(Clone, Debug, PartialEq, Eq)]
enum Ty { Var(u32), Int, Bool, Arrow(Box<Ty>, Box<Ty>) }
fn arrow(a: Ty, b: Ty) -> Ty { Ty::Arrow(Box::new(a), Box::new(b)) }
fn resolve(t: Ty, env: &BTreeMap<u32, Ty>) -> Ty {
    match t {
        Ty::Var(v) => env.get(&v).map_or(Ty::Var(v), |t| resolve(t.clone(), env)),
        Ty::Arrow(a, b) => arrow(resolve(*a, env), resolve(*b, env)),
        t => t,
    }
}
fn occurs(v: u32, t: &Ty) -> bool {
    match t {
        Ty::Var(w) => v == *w,
        Ty::Arrow(a, b) => occurs(v, a) || occurs(v, b),
        _ => false,
    }
}
fn unify(a: Ty, b: Ty) -> Option<BTreeMap<u32, Ty>> {
    let (mut env, mut work) = (BTreeMap::new(), vec![(a,b)]);
    while let Some((a,b)) = work.pop() {
        let (a,b) = (resolve(a, &env), resolve(b, &env));
        if a == b { continue; }
        match (a,b) {
            (Ty::Var(v), t) | (t, Ty::Var(v)) => {
                if occurs(v, &t) { return None; }
                env.insert(v, t);
            }
            (Ty::Arrow(a,b), Ty::Arrow(c,d)) => work.extend([(*a,*c),(*b,*d)]),
            _ => return None,
        }
    }
    Some(env)
}
fn main() {
    use Ty::{Bool, Int, Var};
    assert_eq!(unify(arrow(Var(0), Var(0)), arrow(Int, Int)), Some(BTreeMap::from([(0, Int)])));
    assert!(unify(arrow(Var(0), Var(0)), arrow(Int, Bool)).is_none());
    assert!(unify(Var(0), arrow(Var(0), Int)).is_none());
    println!("Unifier accepts consistent equations and rejects occurs-check failure.");
}
