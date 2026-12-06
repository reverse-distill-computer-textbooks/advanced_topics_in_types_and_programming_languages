use std::collections::{BTreeMap, BTreeSet};
fn canonical<'a>(mut typ: &'a str, aliases: &BTreeMap<&'a str, &'a str>) -> Result<&'a str, &'static str> {
    let mut seen = BTreeSet::new();
    while let Some(&target) = aliases.get(typ) {
        if !seen.insert(typ) { return Err("cyclic definition"); }
        typ = target;
    }
    Ok(typ)
}
fn main() {
    assert_eq!(canonical("Meters", &BTreeMap::from([("Meters", "Int")])), Ok("Int"));
    assert_eq!(canonical("Meters", &BTreeMap::new()), Ok("Meters"));
    assert!(canonical("A", &BTreeMap::from([("A", "B"), ("B", "A")])).is_err());
    println!("Only an exposed definition allows normalization to Int.");
}
