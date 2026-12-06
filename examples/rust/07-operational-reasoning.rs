use std::collections::VecDeque;
#[derive(Default)]
struct TwoStacks { front: Vec<u8>, back: Vec<u8> }
impl TwoStacks {
    fn append(&mut self, v: u8) { self.back.push(v); }
    fn pop(&mut self) -> Option<u8> {
        if self.front.is_empty() {
            self.front.extend(self.back.drain(..).rev());
        }
        self.front.pop()
    }
}
fn main() {
    for mut trace in 0usize..729 {
        let (mut flat, mut split) = (VecDeque::new(), TwoStacks::default());
        for _ in 0..6 {
            match (trace % 3) as u8 {
                0 => assert_eq!(flat.pop_front(), split.pop()),
                x => { flat.push_back(x); split.append(x); }
            }
            trace /= 3;
        }
    }
    println!("729 six-command contexts fail to distinguish the queues.");
}
