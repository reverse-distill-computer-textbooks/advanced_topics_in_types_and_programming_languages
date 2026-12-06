# 4. Typed Assembly Language

Original study notes keyed to the chapter by Greg Morrisett. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

## 4.1 Control-flow contracts

Executable blocks can declare entry assumptions about machine state. A typed branch is accepted only if the source establishes the target requirements; the target's machine address alone is not enough.

## 4.2 Small typed instruction set

Type each instruction as a transformation from one register environment to the next. Verify a block left to right and check terminal transfers against declared entry types. An indirect jump needs a typed target value, not a bare integer.

## 4.3 Bringing memory into the model

Distinguish initialized words, tuple-shaped heap data, and code pointers. A load requires the right kind of pointer and a field guaranteed initialized; this is a positive safety property of the abstract machine, not a recipe for bypassing an actual verifier.

## 4.4 Refining heap typing

An allocation starts with uninitialized slots. Stores establish the type of a selected field, and control-flow joins must retain only guarantees valid on all incoming paths. The runtime layout and verifier's abstract tags are different layers.

## 4.5 Preserving types through compilation

Closure conversion makes environments explicit. Calling conventions map source argument/result types into registers and heap layouts. A compiler pass must translate both code and its typing evidence.

## 4.6 Extending the target

Polymorphic calls need a representation for code generic over types; exceptions and calling conventions may need additional invariants. A narrow verifier may be attractive precisely because extensions become part of its trusted reasoning.

## 4.7 Engineering the verifier

Define how external calls, data layout, machine instructions, and linking connect to the formal model. Loading mutually dependent modules requires checking their import/export contracts, not just running the checker in isolation.

## 4.8 Takeaway

Preservation argues instruction steps keep an abstract state valid; progress prevents a well-typed nonfinal state from getting stuck under the modeled semantics. Use both to articulate the guarantee.

## Check yourself

Why type-check the target code when the source was well typed? Because mistakes during lowering or linking can violate source assumptions, and the downstream consumer may trust only its verifier.

## Paired lab

Verify register preconditions at control-flow transfers. These labs are small, original models, not full implementations of the chapter calculi.

- [Python source](../examples/python/04-typed-assembly.py)
- [Rust source](../examples/rust/04-typed-assembly.rs)
