struct Vector<const N: usize>([i32; N]);
impl<const N: usize> Vector<N> {
    fn concat<const M: usize, const OUT: usize>(self, other: Vector<M>) -> Option<Vector<OUT>> {
        // Stable Rust does not generally accept N + M as a generic array length.
        if N.checked_add(M)? != OUT { return None; }
        let values: Vec<_> = self.0.into_iter().chain(other.0).collect();
        Some(Vector(values.try_into().ok()?))
    }
    fn at(&self, i: usize) -> Option<i32> {
        self.0.get(i).copied()
    }
}
fn main() {
    let x: Vector<3> = Vector([3, 4]).concat(Vector([5])).unwrap();
    assert_eq!(x.at(2), Some(5));
    assert_eq!(x.at(3), None);
    assert!(Vector([3, 4]).concat::<1, 2>(Vector([5])).is_none());
    println!("Array length is static; the sum relation is checked dynamically.");
}
