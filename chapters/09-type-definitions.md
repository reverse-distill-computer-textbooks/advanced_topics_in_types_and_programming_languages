# 9. Type Definitions

Original study notes keyed to the chapter by Christopher A. Stone. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

## 9.1 Definitional equality in contexts

A context entry can state that t is defined to be A, while an abstract declaration says only which kind t has. Either can be well-kinded; the equality information is what changes available conversions.

## 9.2 When module interfaces carry equations

Compare an opaque signature type t with an interface exposing t = List(Int). A manifest equation lets independently written clients agree on type identity and construct suitable values where permitted; hiding it permits implementations to change representation.

## 9.3 Singleton kinds

A singleton kind can classify constructors equivalent to a particular constructor at an underlying kind. This internalizes type equations in general kinding machinery. At higher kinds, equivalence can involve extensional behavior, so syntactically unequal constructors may still belong.

## 9.4 Reading notes

Distinguish definitional equality from runtime coercion: the former need not change data representation at all. Type alias, nominal newtype, and abstract interface declarations convey different equality contracts.

## Check yourself

Can a client assume N is interchangeable with Int after reading an implementation instead of its opaque signature? No: the client type theory only knows exported equations, even if a human knows the representation.

## Paired lab

Separate visible aliases from opaque type stamps. These labs are small, original models, not full implementations of the chapter calculi.

- [Python source](../examples/python/09-type-definitions.py)
- [Rust source](../examples/rust/09-type-definitions.rs)
