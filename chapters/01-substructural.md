# 1. Substructural Type Systems

Original study notes keyed to the chapter by David Walker. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

## 1.1 Structural rules as permissions

A standard typing context permits weakening (ignore an assumption), contraction (reuse it), and exchange (reorder it). Restricting these rules turns variable use into a resource accounting judgment. Linear means exactly once, affine at most once, and relevant at least once. These counts apply to the model's typing derivation, not inherently to CPU loads or reference counts.

## 1.2 Splitting a linear context

Write Γ; Δ ⊢ e : A, with reusable Γ and linear Δ. In a pair, split Δ into disjoint Δ₁ and Δ₂ and type each component independently; both sides together must consume all of Δ. λx.x is admissible when x is linear; λx.(x,x) is not. Add explicit borrowing or shared values rather than letting the pair silently duplicate ownership.

## 1.3 Variants and extensions

A modality can distinguish duplicable values from linear ones. Sum branches each need a compatible resource discipline: only one branch executes, so requiring both separately to use a resource is not duplication. Affine weakening makes exceptional exits easier to express; it no longer proves exact-once consumption.

## 1.4 Ordered contexts

When exchange is unavailable, Δ is a sequence rather than a set. Composition can split only into compatible ordered pieces. This is useful for stack-like resources; knowing the same identifiers are used is not enough if the order is wrong.

## 1.5 Applications

Use ownership-like restrictions for handles, protocols, memory management, and state transitions. Applying an exact-once discipline to an application that freely copies immutable values raises annotation cost without buying a useful guarantee.

## 1.6 Reading notes

Distinguish the discipline from its implementation. Moving Rust values often illustrates affine use, but ordinary Rust values may be dropped and may explicitly clone under additional contracts; that is not exact-once use.

## Check yourself

Does an affine checker prove that a completion token is consumed? No: it proves at most one use, and zero is admissible.

## Paired lab

Check exact-use, affine, and ordered usage declarations. These labs are small, original models, not full implementations of the chapter calculi.

- [Python source](../examples/python/01-substructural.py)
- [Rust source](../examples/rust/01-substructural.rs)
