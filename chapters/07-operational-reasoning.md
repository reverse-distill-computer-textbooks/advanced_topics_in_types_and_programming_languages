# 7. Typed Operational Reasoning

Original study notes keyed to the chapter by Andrew Pitts. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

## 7.1 Why reason operationally

Define program meaning through evaluation and what a surrounding program can observe. This handles representations absent from the public interface and can model divergence explicitly.

## 7.2 Roadmap

Connect contextual equivalence, which quantifies over contexts, to a compositional logical relation whose proof obligations follow the types.

## 7.3 Motivating representations

A queue implemented as a list or as two stacks can agree at its interface without storing the same machine data. Choose a relation on hidden representations that matches their abstract sequence.

## 7.4 Language semantics

Combine typed functions, polymorphism, records, abstract packages, and recursion. Specify what counts as termination or an observable result before comparing terms; evaluation strategy affects equivalence.

## 7.5 Quantifying over typed contexts

Two programs are contextually equivalent if no common closing observation context can distinguish them. A context must type-check at the advertised interface, so reading a hidden field is not a valid distinguishing context.

## 7.6 Operational logical relation

Choose a relation on hidden representations and prove that exported operations take related arguments to related results. With recursion, the relation must also handle evaluation and termination appropriately; naive structural recursion over terms is not enough.

## 7.7 Extensionality

A reasoning rule may reduce equivalence of functions to behavior on inputs, or of abstract packages to preservation of a representation relation. It must be justified for the language's observations; effects or strict evaluation may invalidate a familiar pure rule.

## 7.8 Limits and notes

A trace test finds mismatches but cannot prove universal contextual equivalence. Prove representation independence when clients may quantify over arbitrary legal sequences.

## Check yourself

What could distinguish two extensionally equal functions once effects are observable? Their effects, errors, evaluation order, or termination behavior during a call.

## Paired lab

Test representation independence of two queue implementations on bounded traces. These labs are small, original models, not full implementations of the chapter calculi.

- [Python source](../examples/python/07-operational-reasoning.py)
- [Rust source](../examples/rust/07-operational-reasoning.rs)
