# 6. Logical Relations and a Case Study in Equivalence Checking

Original study notes keyed to the chapter by Karl Crary. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

## 6.1 Deciding an intended equivalence

The question is whether expressions of the same type agree according to chosen equations. Unit, for example, may identify expressions for reasons a syntactic comparator would miss.

## 6.2 Syntax-only strategies

Normalize and compare canonical forms when the equational theory has the required properties. β reduction alone does not capture all extensional equalities: a function f and λx.f x can have different shapes.

## 6.3 Use the expected type

At an arrow, apply both terms to a fresh variable and compare the results at the codomain; at Unit the type determines the observable result in a suitable pure calculus. Type structure drives the comparison rule.

## 6.4 A checking algorithm

Reduce far enough to expose the head where needed, use type-directed comparison for known arrows, and compare neutral heads and spines accordingly. Ensure fresh identifiers cannot capture free variables.

## 6.5 Where an informal completeness proof fails

An algorithm need not directly have all closure rules stated by declarative equivalence. In particular, contexts and substitution interact with the introduction of fresh variables; induction on one syntax term alone may not suffice.

## 6.6 Relations indexed by types

Define relation at Int by value equality and at A→B by sending related arguments to related results. The function clause quantifies over semantic related inputs, not merely textually identical inputs.

## 6.7 Monotonicity in worlds

A world can record a typing context. Under consistent context extension, earlier relations should remain available; function tests in all future worlds support proofs that introduce fresh variables later.

## 6.8 Connecting relational and algorithmic judgments

A bridge lemma relates extensional behavior at each type to the comparison judgment. Prove the needed directions with suitable assumptions about neutrality, weak-head evaluation, and typing rather than equating the judgments by definition.

## 6.9 Fundamental property

Show well-typed terms preserve the logical relation under related substitutions. Applying this to related environments supports equivalence and completeness arguments; it is not tested by checking one closed term.

## 6.10 Proof checklist

Write the world order, each indexed relation, the fundamental lemma, and the final adequacy bridge explicitly. A finite lab checks a particular finite instance, not the complete calculus.

## Check yourself

Why is equality on functions not just equality on bodies? The bodies may use different names, reduce differently, or implement the same mapping without identical syntax.

## Paired lab

Compare functions at a finite extensional function type. These labs are small, original models, not full implementations of the chapter calculi.

- [Python source](../examples/python/06-logical-relations.py)
- [Rust source](../examples/rust/06-logical-relations.rs)
