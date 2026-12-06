use std::rc::Rc;
struct Module(Rc<()>);
struct Token(Rc<()>, i32);
impl Module {
    fn new() -> Self { Self(Rc::new(())) }
    fn create(&self, value: i32) -> Token { Token(Rc::clone(&self.0), value) }
    fn consume(&self, token: Token) -> Option<i32> {
        Rc::ptr_eq(&self.0, &token.0).then_some(token.1)
    }
}
fn main() {
    let (a, b) = (Module::new(), Module::new());
    assert_eq!(a.consume(a.create(10)), Some(10));
    assert_eq!(b.consume(a.create(10)), None);
    println!("Same data shape does not imply same exported type identity.");
}
