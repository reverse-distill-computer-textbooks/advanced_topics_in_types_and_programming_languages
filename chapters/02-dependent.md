# 2. Dependent Types

Original study notes keyed to the chapter by David Aspinall and Martin Hofmann. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

## 2.1 Motivation through indexed data

Ordinary list types cannot express a length equality. Vec(A,n) can: appending Vec(A,m) and Vec(A,n) yields Vec(A,m+n), so membership and indexing obligations can be checked against the known length index.

## 2.2 First-order dependency

A dependent function Π(x:A).B(x) returns a type that may mention the input value. Applying f to a produces B(a), not an unresolved B(x). First-order dependent calculi often restrict the terms admitting dependency to keep the relevant substitution and typing tractable.

## 2.3 Metatheory

Substitution must respect dependencies in later context entries as well as in the result type. For a normalizing, confluent calculus one can use unique normal forms modulo α for definitional equality; the particular calculus, not the existence of Π, guarantees these properties.

## 2.4 Deciding conversion

For an introduction, check against an expected type; for an elimination, synthesize a type and expose its head constructor by reduction. A term of Vec(A,1+1) can check at Vec(A,2) when both indices convert. A theorem saying m+n=n+m is not automatically definitional equality.

## 2.5 Dependent pairs

Σ(x:A).B(x) stores a value and another value whose type depends on it. For example, pack n and Vec(A,n); a caller can recover n while preserving the correspondence with the vector. Plain product A×B is the constant-family case.

## 2.6 Calculus of Constructions

CoC combines polymorphism, higher-order type operators, and term-dependent types in one framework. Terms can stand for proofs under propositions-as-types. Do not confuse a proof term with the proposition it inhabits.

## 2.7 Pure type systems

Sort axioms specify which sorts inhabit others, and product rules specify allowed dependencies. Changing these rules can carve out smaller calculi. Universes or sort restrictions matter: unrestricted self-typing is not an innocent convenience.

## 2.8 Programming with indices

An index can rule out meaningless cases, such as taking the head of a statically known empty vector. Reach for it when invariants affect APIs and recur across many callers; simple runtime validation can be better for one external boundary.

## 2.9 Implementation

Elaboration solves implicit parameters; the kernel checks explicit terms and conversion. Some proof arguments can be erased when irrelevant to computation; relevant indices must be retained when runtime decisions depend on them.

## 2.10 Further reading strategy

Practice separately: write a dependent function signature, derive an application by substitution, and decide whether a disputed equality is conversion or requires an explicit proof.

## Check yourself

If Vec(A,n+0) is not definitionally equal to Vec(A,n), what can make a conversion valid? A proof of index equality and an explicit transport between the type family’s fibers.

## Paired lab

Represent vectors indexed by length and check concatenation/indexing contracts. These labs are small, original models, not full implementations of the chapter calculi.

- [Python source](../examples/python/02-dependent.py)
- [Rust source](../examples/rust/02-dependent.rs)
