# 2. Dependent Types

Original study notes keyed to the chapter by David Aspinall and Martin Hofmann. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

## Learning outcomes

After working through these notes you should be able to:

- Explain dependent function types `Πx:S.T` and dependent pair types `Σx:S.T`, and why typing an application substitutes the argument into the result type.
- Write the rules of the first-order dependent calculus λLF (kinds, types, terms and the three equality judgments) and build typing derivations that use conversion.
- State the main metatheorems (substitution, agreement, uniqueness of types, subject reduction, strong normalization, decidability) and sketch why they hold.
- Describe an algorithmic type checker: synthesis, weak-head normalization and algorithmic equality.
- Present the Calculus of Constructions as a pure type system, place systems on the lambda cube, and encode data and logic in it.
- Distinguish definitional from propositional equality when programming with indexed types such as length-indexed vectors.

Notation: `A → B` abbreviates `Πx:A.B` when `x` does not occur in `B`. `[x ↦ s]T` is capture-avoiding substitution. Rules are written premises / dashes / conclusion.

## 2.1 Motivation: types that mention values

Ordinary types cannot say "a list of length 3". A *dependent type* is a type that contains (depends on) a term. Typical uses:

- **Indexed data.** `Vector n` is the type of lists of length `n`. Then `cons : Πn:Nat. Nat → Vector n → Vector (succ n)` records that `cons` adds one to the length, and a `head` that only accepts `Vector (succ n)` can never be applied to an empty vector.
- **Precise specifications.** `append : Πm:Nat. Πn:Nat. Vector m → Vector n → Vector (m + n)`.
- **Propositions as types.** A type can state a proposition (`Eq Nat (m + n) (n + m)`), and a term of that type is a proof. Proof assistants (Coq, Lean, Agda) are dependently typed programming languages.
- **Logical frameworks.** The Edinburgh Logical Framework (LF), the calculus λLF below, represents the judgments of an object logic as types and derivations as terms.

The price: types now contain computation, so deciding whether two types are equal requires deciding whether two *terms* are equal. That question (definitional equality) is the technical core of the chapter.

## 2.2 The calculus λLF

### Syntax

```text
t ::= x | λx:T. t | t t                    terms
T ::= X | Πx:T. T | T t                    types (type families applied to terms)
K ::= * | Πx:T. K                          kinds
Γ ::= ∅ | Γ, x:T | Γ, X::K                 contexts
```

`*` is the kind of proper types. A *type family* such as `Vector` has a kind like `Πn:Nat. *`: given a term `n : Nat` it yields a type. λLF has no type-level λ: families are introduced as constants (variables in Γ), and dependency is only on terms ("first-order dependency").

### Judgments

```text
Γ ⊢ K                 K is a well-formed kind
Γ ⊢ T :: K            T has kind K
Γ ⊢ t : T             t has type T
Γ ⊢ K ≡ K'            kind equality
Γ ⊢ S ≡ T :: K        type equality
Γ ⊢ s ≡ t : T         term equality (definitional equality)
```

Contexts must be well formed: each entry's type or kind is well formed in the preceding context, which is why substitution later has to act on the rest of the context too.

### Kind formation and kinding

```text
           ⊢ Γ ok                         Γ ⊢ T :: *     Γ, x:T ⊢ K
Wf-Star   ---------             Wf-Pi    ----------------------------
           Γ ⊢ *                          Γ ⊢ Πx:T. K

           X::K ∈ Γ                       Γ ⊢ T1 :: *     Γ, x:T1 ⊢ T2 :: *
K-Var     -------------         K-Pi     ------------------------------------
           Γ ⊢ X :: K                     Γ ⊢ Πx:T1. T2 :: *

           Γ ⊢ S :: Πx:T. K     Γ ⊢ t : T           Γ ⊢ T :: K     Γ ⊢ K ≡ K'
K-App     -------------------------------   K-Conv  ---------------------------
           Γ ⊢ S t :: [x ↦ t]K                       Γ ⊢ T :: K'
```

### Typing

```text
           x:T ∈ Γ                        Γ ⊢ S :: *     Γ, x:S ⊢ t : T
T-Var     -----------           T-Abs    ---------------------------------
           Γ ⊢ x : T                      Γ ⊢ λx:S. t : Πx:S. T

           Γ ⊢ t1 : Πx:S. T     Γ ⊢ t2 : S          Γ ⊢ t : T     Γ ⊢ T ≡ T' :: *
T-App     ------------------------------   T-Conv  -------------------------------
           Γ ⊢ t1 t2 : [x ↦ t2] T                   Γ ⊢ t : T'
```

T-App is the defining rule of dependent types: the result type is the codomain *with the actual argument substituted*. T-Conv lets a term move between types that are definitionally equal.

### Equality

Each equality judgment is an equivalence (reflexive, symmetric, transitive) and a congruence (compatible with every syntactic former). The computational rules are β and η:

```text
          Γ, x:S ⊢ t : T     Γ ⊢ s : S
Q-Beta   -------------------------------------------
          Γ ⊢ (λx:S. t) s ≡ [x ↦ s] t : [x ↦ s] T

          Γ ⊢ t : Πx:S. T     x not free in t
Q-Eta    --------------------------------------
          Γ ⊢ λx:S. t x ≡ t : Πx:S. T
```

Congruence at the type level, the rule used most in practice:

```text
          Γ ⊢ S1 ≡ S2 :: Πx:T. K     Γ ⊢ t1 ≡ t2 : T
QT-App   -----------------------------------------------
          Γ ⊢ S1 t1 ≡ S2 t2 :: [x ↦ t1] K
```

plus `QT-Pi` (`Πx:S1.T1 ≡ Πx:S2.T2` when `S1 ≡ S2` and `T1 ≡ T2` under `x:S1`) and the analogous rule `QK-Pi` for kinds.

### A running signature

All examples use this context, which declares natural numbers and vectors of naturals:

```text
Γ0 = Nat :: *,
     zero : Nat,
     succ : Nat → Nat,
     Vector :: Πn:Nat. *,
     nil  : Vector zero,
     cons : Πn:Nat. Nat → Vector n → Vector (succ n)
```

## 2.3 Worked derivations

### Example 1: building a one-element vector

Show `Γ0 ⊢ cons zero zero nil : Vector (succ zero)`. Write `cons`'s type in full as `Πn:Nat. Πh:Nat. Πv:Vector n. Vector (succ n)`.

```text
1. Γ0 ⊢ cons : Πn:Nat. Πh:Nat. Πv:Vector n. Vector (succ n)      T-Var
2. Γ0 ⊢ zero : Nat                                               T-Var
3. Γ0 ⊢ cons zero : Πh:Nat. Πv:Vector zero. Vector (succ zero)   T-App 1,2   [n ↦ zero]
4. Γ0 ⊢ cons zero zero : Πv:Vector zero. Vector (succ zero)      T-App 3,2   (h not free)
5. Γ0 ⊢ nil : Vector zero                                        T-Var
6. Γ0 ⊢ cons zero zero nil : Vector (succ zero)                  T-App 4,5
```

The only real work was step 3: substituting `zero` for `n` turned the requirement "a vector of length n" into "a vector of length zero", which `nil` satisfies in step 6 *syntactically*. Had we written `cons (succ zero) zero nil`, step 6 would need `nil : Vector (succ zero)`, which is false: `zero` and `succ zero` are distinct normal forms, so not definitionally equal.

### Example 2: abstraction over the index

Show `Γ0 ⊢ λn:Nat. λv:Vector n. cons n zero v : Πn:Nat. Πv:Vector n. Vector (succ n)`.

```text
Let Γ1 = Γ0, n:Nat   and   Γ2 = Γ1, v:Vector n.

a. Γ1 ⊢ Vector n :: *         K-App: Vector :: Πn:Nat.*, n : Nat, kind [n ↦ n]* = *
b. Γ2 ⊢ cons n : Πh:Nat. Πv':Vector n. Vector (succ n)     T-App, [n ↦ n]
c. Γ2 ⊢ cons n zero : Πv':Vector n. Vector (succ n)        T-App
d. Γ2 ⊢ cons n zero v : Vector (succ n)                    T-App with v : Vector n
e. Γ1 ⊢ λv:Vector n. cons n zero v : Πv:Vector n. Vector (succ n)       T-Abs, uses (a)
f. Γ0 ⊢ λn:Nat. λv:Vector n. ... : Πn:Nat. Πv:Vector n. Vector (succ n)  T-Abs, Nat :: *
```

Note that `v`'s type mentions the earlier binder `n`: contexts are ordered and later entries depend on earlier ones.

### Example 3: conversion

Let `w` be a variable with `w : Vector (succ (succ zero))`, and let `two' = (λx:Nat. succ x) (succ zero)`. We show `w : Vector two'`.

```text
1. ⊢ (λx:Nat. succ x) (succ zero) ≡ succ (succ zero) : Nat          Q-Beta
2. ⊢ Vector ≡ Vector :: Πn:Nat. *                                    reflexivity
3. ⊢ Vector two' ≡ Vector (succ (succ zero)) :: *                    QT-App 2,1
4. ⊢ Vector (succ (succ zero)) ≡ Vector two' :: *                    symmetry
5. ⊢ w : Vector two'                                                 T-Conv (w's type), 4
```

Every time a type contains a reducible term, T-Conv is how a term is moved to the equal type.

## 2.4 Metatheory of λLF

Let `J` range over the right-hand sides of all judgments.

1. **Weakening.** If `Γ, Δ ⊢ J` and `Γ, x:S, Δ` is well formed, then `Γ, x:S, Δ ⊢ J`.
2. **Substitution.** If `Γ, x:S, Δ ⊢ J` and `Γ ⊢ s : S` then `Γ, [x ↦ s]Δ ⊢ [x ↦ s]J`. The substitution also acts on `Δ`, because later entries may mention `x`. Proof: induction on the first derivation; the T-App case uses the identity `[x ↦ s]([y ↦ t]T) = [y ↦ [x ↦ s]t]([x ↦ s]T)`.
3. **Agreement (validity).** If `Γ ⊢ t : T` then `Γ ⊢ T :: *`; if `Γ ⊢ T :: K` then `Γ ⊢ K`; if `Γ ⊢ s ≡ t : T` then both sides have type `T`.
4. **Inversion and Π-injectivity.** If `Γ ⊢ λx:S.t : U` then `U ≡ Πx:S.T` for some `T` with `Γ, x:S ⊢ t : T`. If `Πx:S1.T1 ≡ Πx:S2.T2` then `S1 ≡ S2` and `T1 ≡ T2`. Injectivity is *not* obvious from the declarative rules, since transitivity could route the equality through arbitrary intermediate types. It is proved via confluence or via the algorithm of 2.5.
5. **Uniqueness of types.** If `Γ ⊢ t : T1` and `Γ ⊢ t : T2` then `Γ ⊢ T1 ≡ T2 :: *`.
6. **Subject reduction.** If `Γ ⊢ t : T` and `t → t'` (β) then `Γ ⊢ t' : T`. The β case uses inversion on the λ, Π-injectivity to align the argument type, and the substitution lemma.
7. **Strong normalization.** Every well-typed term has no infinite reduction sequence. Proof by *dependency erasure* to the simply typed lambda calculus: map each type to a simple type by forgetting term arguments,

   ```text
   |X| = X        |Πx:S. T| = |S| → |T|        |T t| = |T|
   ```

   and terms to themselves with erased annotations. If `Γ ⊢ t : T` then `|Γ| ⊢ |t| : |T|` in the simply typed calculus, because definitionally equal types have the *same* erasure (equality only changes term arguments, which erasure discards). Each β-step of `t` is a β-step of `|t|`, so an infinite reduction in λLF would give one in the simply typed calculus, which is strongly normalizing.
8. **Confluence.** β-reduction is Church–Rosser; with η it is confluent on well-typed terms (on raw terms with type annotations, βη fails to be confluent).
9. **Decidability.** All judgments of λLF are decidable (by the algorithm below).

## 2.5 Algorithmic typing and deciding equality

### Weak head normal forms

Weak head reduction contracts only the leftmost-outermost redex:

```text
(λx:S. t) s u1 ... un   →wh   ([x ↦ s] t) u1 ... un
```

A term is in weak head normal form (whnf) if it is `λx:S.t` or a *neutral* term `x u1 ... un`. In a strongly normalizing calculus, computing the whnf always terminates.

### Algorithmic term equality `Γ ⊢ s ⇔ t`

```text
1. Reduce both sides to whnf.
2. Compare the head forms:
   x u1..un  ⇔  x v1..vn      if ui ⇔ vi for all i        (same head variable, same arity)
   λx:S. s'  ⇔  λx:T. t'      if s' ⇔ t'
   λx:S. s'  ⇔  t  (t neutral) if s' ⇔ t x                (η, x fresh)
   s  ⇔  λx:T. t' (s neutral) if s x ⇔ t'                 (η, symmetric)
   anything else: not equal.
```

Types are compared structurally, using term equality for the term arguments: `X ⇔ X`; `Πx:S1.T1 ⇔ Πx:S2.T2` iff `S1 ⇔ S2` and `T1 ⇔ T2`; `S t ⇔ S' t'` iff `S ⇔ S'` and `t ⇔ t'`. In λLF there are no type-level redexes, so types need no normalization of their own.

### Type synthesis `Γ ⊢ t ⇒ T`

```text
           x:T ∈ Γ                        Γ ⊢ S ⇒ *     Γ, x:S ⊢ t ⇒ T
SA-Var    -----------          SA-Abs    ---------------------------------
           Γ ⊢ x ⇒ T                      Γ ⊢ λx:S. t ⇒ Πx:S. T

           Γ ⊢ t1 ⇒ Πx:S1. T     Γ ⊢ t2 ⇒ S2     Γ ⊢ S1 ⇔ S2
SA-App    -----------------------------------------------------
           Γ ⊢ t1 t2 ⇒ [x ↦ t2] T
```

There is no conversion rule: conversion is used only in SA-App, exactly where two types must meet. In richer systems (CoC, or λLF plus definitions or type-level λ) the type synthesized for `t1` may not *look* like a Π; then one first reduces it to whnf to expose the Π.

**Theorem.** (Soundness) If `Γ ⊢ t ⇒ T` then `Γ ⊢ t : T`. (Completeness) If `Γ ⊢ t : T` then `Γ ⊢ t ⇒ T'` for some `T'` with `Γ ⊢ T ≡ T' :: *`. (Equality) For well-typed `s, t : T`, `Γ ⊢ s ⇔ t` terminates and succeeds iff `Γ ⊢ s ≡ t : T`.

Why: termination of `⇔` follows from strong normalization (whnf computation terminates and the comparison recurses on subterms of normal forms). Soundness of `⇔` is easy (each step is a valid equality). Completeness of `⇔` is the hard part: one proves it either via confluence (two equal well-typed terms have a common reduct, and η is handled by the extensionality clauses) or via a Kripke logical relation indexed by (erased) types, the same technique as in the equivalence-checking chapter of this book ([chapter 6 notes](06-logical-relations.md)).

### Worked run

Check `Γ0, w : Vector (succ (succ zero)) ⊢ (λu:Vector two'. u) w ⇒ ?` with `two'` from Example 3.

```text
1. SA-Abs: Vector two' ⇒ * (Vector :: Πn:Nat.*, two' ⇒ Nat), and u ⇒ Vector two'
   so  λu:Vector two'. u  ⇒  Πu:Vector two'. Vector two'
2. w ⇒ Vector (succ (succ zero))
3. SA-App: need  Vector two' ⇔ Vector (succ (succ zero))
   heads Vector = Vector; compare  two' ⇔ succ (succ zero):
     whnf of two' = (λx:Nat. succ x)(succ zero) →wh succ (succ zero)
     both are  succ applied to one argument; compare  succ zero ⇔ succ zero: equal
4. Result: Vector two'   (which is ≡ Vector (succ (succ zero)))
```

## 2.6 Dependent sums

```text
           Γ ⊢ S :: *     Γ, x:S ⊢ T :: *
K-Sigma   ---------------------------------
           Γ ⊢ Σx:S. T :: *

           Γ ⊢ Σx:S. T :: *     Γ ⊢ s : S     Γ ⊢ t : [x ↦ s] T
T-Pair    --------------------------------------------------------
           Γ ⊢ (s, t : Σx:S. T) : Σx:S. T

           Γ ⊢ p : Σx:S. T                  Γ ⊢ p : Σx:S. T
T-Proj1   -----------------      T-Proj2   ------------------------
           Γ ⊢ p.1 : S                      Γ ⊢ p.2 : [x ↦ p.1] T

Q-Proj1   (s, t).1 ≡ s          Q-Proj2   (s, t).2 ≡ t          Q-SurjPair   (p.1, p.2) ≡ p
```

- A value of `Σn:Nat. Vector n` is a vector packaged with its length; `p.2 : Vector p.1` keeps the connection.
- The ordinary product `S × T` is the special case where `x` does not occur in `T`.
- **Why the annotation on pairs:** `(zero, nil)` has type `Σn:Nat. Vector n` (take `T = Vector n`, and `[n ↦ zero]T = Vector zero`) but also `Σn:Nat. Vector zero` (constant family). The type cannot be synthesized from the components; it must be given or checked against.
- **Strong vs weak sums.** The rules above (with `.2` mentioning `p.1`) are *strong* sums: the witness can be projected. A *weak* sum (an existential `∃x:S.T`) is eliminated by `open p as (x, y) in t`, whose result type must not mention `x`; it hides the witness and is what data abstraction uses. Strong sums that quantify over a large domain and still land in an impredicative sort (for example `ΣA:*. T` living in `*` itself) make the system inconsistent, much like `* : *`; so in CoC such sums at `*` are only available in the weak, impredicatively encoded form.

## 2.7 The Calculus of Constructions

CoC removes the distinction between the levels of λLF: types may be abstracted over types, families may be defined by λ, and terms may be abstracted over types. It unifies System F (polymorphism), Fω (type operators) and λLF (dependency). It is most cleanly given as a pure type system.

### Pure type systems

A PTS is specified by a set of sorts `S`, axioms `A ⊆ S × S` and rules `R ⊆ S × S × S`. Terms and types share one syntax:

```text
A, B, a, b ::= s | x | Πx:A. B | λx:A. b | a b
```

```text
                                            Γ ⊢ A : s
Axiom    ⊢ s1 : s2    ((s1, s2) ∈ A)      Start   ------------------   (x fresh)
                                                   Γ, x:A ⊢ x : A

          Γ ⊢ a : B     Γ ⊢ A : s                  Γ ⊢ A : s1     Γ, x:A ⊢ B : s2
Weaken   ------------------------          Product ---------------------------------   ((s1,s2,s3) ∈ R)
          Γ, x:A ⊢ a : B                            Γ ⊢ Πx:A. B : s3

          Γ, x:A ⊢ b : B     Γ ⊢ Πx:A. B : s       Γ ⊢ f : Πx:A. B     Γ ⊢ a : A
Abs      --------------------------------- App   -------------------------------
          Γ ⊢ λx:A. b : Πx:A. B                    Γ ⊢ f a : [x ↦ a] B

          Γ ⊢ a : A     Γ ⊢ B : s     A =β B
Conv     -----------------------------------
          Γ ⊢ a : B
```

A rule `(s1, s2)` abbreviates `(s1, s2, s2)`. The rule `(s1, s2)` permits functions from things classified by `s1` to things classified by `s2`.

### The lambda cube

Take sorts `*` (types) and `□` (kinds), axiom `* : □`, and always the rule `(*, *)`.

| System | Extra rules beyond (*,*) | Adds |
|---|---|---|
| λ→ (simply typed) | none | terms depending on terms |
| λ2 (System F) | (□, *) | terms depending on types: `ΠA:*. A → A` |
| λω (weak) | (□, □) | types depending on types: `λA:*. A → A : * → *` |
| λP (≈ λLF) | (*, □) | types depending on terms: `Vector : Nat → *` |
| λω = Fω | (□, *), (□, □) | polymorphism and type operators |
| CoC (λC) | all four | everything |

Other PTSs: λ* has the single sort `*`, axiom `* : *` and rule `(*, *)`. It is inconsistent (Girard's paradox gives a closed term of every type) and not normalizing. Practical systems (ECC, the calculus of inductive constructions) use an infinite predicative hierarchy `Type0 : Type1 : ...` instead.

**PTS metatheory.** For every PTS: substitution, subject reduction, and confluence of β on raw terms. For *functional* PTSs (axioms and rules are partial functions, as in the cube), types are unique up to `=β`. Strong normalization holds for all eight cube systems but not for every PTS (λ* fails).

### Worked derivation: the polymorphic identity in CoC

Show `⊢ λA:*. λx:A. x : ΠA:*. A → A`.

```text
1. ⊢ * : □                                       Axiom
2. A:* ⊢ A : *                                    Start (1)
3. A:*, x:A ⊢ x : A                               Start (2)
4. A:*, x:A ⊢ A : *                               Weaken (2, 2)
5. A:* ⊢ Πx:A. A : *                              Product (2, 4), rule (*,*)
6. A:* ⊢ λx:A. x : Πx:A. A                        Abs (3, 5)
7. ⊢ ΠA:*. Πx:A. A : *                            Product (1, 5), rule (□,*)
8. ⊢ λA:*. λx:A. x : ΠA:*. A → A                  Abs (6, 7)
```

Step 7 lands in `*`: a type quantifying over all types is itself a type. This is *impredicativity*, inherited from System F.

### Encodings in CoC

```text
Nat   = ΠA:*. (A → A) → A → A                        Church numerals
zero  = λA:*. λs:A → A. λz:A. z
succ  = λn:Nat. λA:*. λs:A → A. λz:A. s (n A s z)
plus  = λm:Nat. λn:Nat. λA:*. λs:A → A. λz:A. m A s (n A s z)

False = ΠA:*. A
And   = λP:*. λQ:*. ΠC:*. (P → Q → C) → C
Eq    = λA:*. λx:A. λy:A. ΠP:A → *. P x → P y        Leibniz equality
refl  = λA:*. λx:A. λP:A → *. λh:P x. h  :  ΠA:*. Πx:A. Eq A x x
```

`Eq` has kind `ΠA:*. A → A → *`; forming it uses the rule `(*, □)` (a type depending on a term) and `(□, □)`. `refl` typechecks because `Eq A x x =β ΠP:A → *. P x → P x`, so T-Conv applies.

Known limitation: induction over Church numerals cannot be proved inside CoC. Practical systems add primitive inductive types (2.9).

**Logical consistency.** There is no closed term of `False = ΠA:*. A`. Sketch: by strong normalization and subject reduction, such a term would have a closed normal form of that type. Inverting the typing rules, a closed normal term of a Π-type must be a λ, so it is `λA:*. t` with `A:* ⊢ t : A` and `t` normal. A normal term in that context is a λ (impossible: `A` is not a Π-type, and not convertible to one), a sort or a Π-type (whose types are sorts, not `A`), or a variable applied to arguments; the only variable is `A`, whose type is `*`, not `A`. Contradiction. Consistency is therefore a corollary of normalization, which is why `Type : Type` (no normalization) destroys the logic.

## 2.8 Definitional versus propositional equality

- **Definitional (judgmental) equality** `≡` is the equality the type checker decides by computation (β, η, and unfolding of definitions and recursors). It is used silently by T-Conv.
- **Propositional equality** `Eq A x y` is a type; to use it you need a proof term and must apply it explicitly.

Leibniz equality gives an explicit coercion ("transport") between types in a family:

```text
transport : ΠA:*. ΠP:A → *. Πx:A. Πy:A. Eq A x y → P x → P y
transport = λA:*. λP:A → *. λx:A. λy:A. λe:Eq A x y. e P
```

If `plus n zero ≡ n` is not definitional (see 2.9), a vector of type `Vector (plus n zero)` is coerced to `Vector n` by `transport Nat Vector (plus n zero) n proof v`, where `proof` is an inductive proof of the equation.

Why not make every provable equation definitional? Then deciding `≡` would mean deciding arbitrary theorems about programs, which is undecidable. The design rule: `≡` must be decidable, so it is limited to computation on terms (plus η), and everything else becomes a proof obligation.

## 2.9 Programming with dependent types

Add natural numbers as a primitive inductive type with a *dependent eliminator* (proof by induction and definition by recursion in one constant):

```text
Nat :: *     zero : Nat     succ : Nat → Nat
natrec : ΠP:Nat → *. P zero → (Πn:Nat. P n → P (succ n)) → Πn:Nat. P n

natrec P z s zero      ≡  z                              (ι-reduction)
natrec P z s (succ n)  ≡  s n (natrec P z s n)
```

The *motive* `P` says what is being computed or proved for each `n`. With constant motive `λ_:Nat. Nat`, `natrec` is ordinary primitive recursion.

### Addition, by recursion on the first argument

```text
plus = λm:Nat. λn:Nat. natrec (λ_:Nat. Nat) n (λk:Nat. λr:Nat. succ r) m
```

Then, definitionally,

```text
plus zero n      ≡ n
plus (succ m) n  ≡ succ (plus m n)
```

Worked computation (write `S = λk:Nat. λr:Nat. succ r`, `M = λ_:Nat. Nat`, `1 = succ zero`, `2 = succ 1`):

```text
plus 1 1
→β*  natrec M 1 S (succ zero)
→ι   S zero (natrec M 1 S zero)
→β   succ (natrec M 1 S zero)
→ι   succ 1   =   2
```

So `Vector (plus 1 1) ≡ Vector 2` is a *definitional* equality and T-Conv accepts it without any proof.

But `plus n zero` with `n` a variable is stuck: `natrec M zero S n` cannot reduce because `n` is not a constructor. `plus n zero ≡ n` is false definitionally and must be proved by induction:

```text
natrec (λn:Nat. Eq Nat (plus n zero) n)
       (refl Nat zero)                                      base: plus zero zero ≡ zero
       (λn:Nat. λih:Eq Nat (plus n zero) n. cong succ ih)   step: plus (succ n) zero ≡ succ (plus n zero)
```

where `cong f : Eq A x y → Eq B (f x) (f y)` is itself defined from `transport`.

### Vectors and append

With vectors over an element type `A` (`Vec :: * → Nat → *`, `vnil : Vec A zero`, `vcons : Πn:Nat. A → Vec A n → Vec A (succ n)` and an eliminator by recursion on the vector), we can write

```text
append : ΠA:*. Πm:Nat. Πn:Nat. Vec A m → Vec A n → Vec A (plus m n)
append A zero     n vnil            w  =  w
append A (succ k) n (vcons k a v)   w  =  vcons (plus k n) a (append A k n v w)
```

Check each clause against the declared result type:

- First clause: required `Vec A (plus zero n)`; we return `w : Vec A n`; since `plus zero n ≡ n`, T-Conv accepts.
- Second clause: required `Vec A (plus (succ k) n) ≡ Vec A (succ (plus k n))`; the recursive call has type `Vec A (plus k n)`, so `vcons (plus k n) a (...) : Vec A (succ (plus k n))`. Accepted.

Both checks succeed *because* `plus` recurses on its first argument, the same argument `append` recurses on. Had `plus` recursed on its second argument, both clauses would need explicit `transport` with inductive proofs. Choosing definitions so that the needed equations hold definitionally is the main craft of dependently typed programming.

### Safe head and impossible cases

`head : ΠA:*. Πn:Nat. Vec A (succ n) → A` has no case for `vnil`, because `vnil : Vec A zero` and `zero` cannot be equal to `succ n`. To justify the missing case formally one needs `zero ≠ succ n`, which requires a *large elimination* (defining a type by recursion on `Nat`, e.g. a family that is `False` at `zero` and `True` at `succ n`). Languages with dependent pattern matching (Agda, Idris, Coq's `match` with return clauses) perform this reasoning automatically.

### Lighter-weight alternatives

- **Restricted index languages** (Dependent ML): indices come from a decidable domain such as linear integer arithmetic, not arbitrary programs. Type checking generates constraints like `m + n = n + m` that an automatic solver discharges, so `Vec (m+n)` versus `Vec (n+m)` needs no proof term.
- **Unrestricted recursion in types** (as in Cayenne) makes type checking undecidable: checking `≡` may run a non-terminating program. Total languages (Coq, Agda, Epigram) keep it decidable by requiring all functions to terminate.

## 2.10 Implementing dependent types

- **Bidirectional checking.** Introductions (λ, pairs) are *checked* against a known type; eliminations (variables, applications, projections) *synthesize* a type, which is whnf-reduced to expose its head (Π or Σ). Conversion is checked only at the switch from synthesis to checking. This is why pairs need annotations only when nothing is known about the expected type.
- **Elaboration.** Users omit arguments that are determined by others (the `n` in `cons n a v`). The elaborator inserts metavariables and solves them by unification. Higher-order unification is undecidable in general, so systems use decidable fragments (Miller's pattern fragment) plus heuristics. The kernel then re-checks the fully explicit term: only the small kernel must be trusted.
- **Representation.** de Bruijn indices or locally nameless terms avoid capture during the many substitutions; conversion is implemented by weak-head normalization and structural comparison, or by normalization by evaluation.
- **Erasure.** Proof terms and indices that do not affect computation can be erased before running the program (Coq's extraction erases `Prop`). An index that the program branches on, such as the `n` passed to `replicate n x`, must be kept.

## Common mistakes and exam traps

- Forgetting the substitution in T-App: the type of `f a` is `[x ↦ a]T`, not `T`.
- Treating every true equation as definitional. `plus n zero ≡ n` fails for variable `n` with first-argument recursion; it needs an inductive proof and a transport.
- Forgetting that substitution acts on the rest of the context: `Γ, x:S, Δ ⊢ J` becomes `Γ, [x↦s]Δ ⊢ [x↦s]J`.
- Confusing a proposition with its proof: `Eq Nat 2 2` is a type; `refl Nat 2` is a term of it.
- Believing pairs can always synthesize their type. `(zero, nil)` fits both `Σn:Nat. Vector n` and `Σn:Nat. Vector zero`.
- Mixing up the cube axes: `(□, *)` is polymorphism (terms abstract over types), `(*, □)` is dependency (types abstract over terms), `(□, □)` is type operators.
- Thinking `* : *` is a harmless convenience. It makes the logic inconsistent and breaks normalization, and with it the decidability of type checking.
- Claiming Π-injectivity is immediate from the equality rules. It needs confluence or a complete algorithm.

## Cheat sheet

```text
λLF:  t ::= x | λx:T.t | t t     T ::= X | Πx:T.T | T t     K ::= * | Πx:T.K
T-App:      t1 : Πx:S.T,  t2 : S   ⇒  t1 t2 : [x↦t2]T
K-App:      S :: Πx:T.K,  t : T    ⇒  S t :: [x↦t]K
T-Conv:     t : T,  T ≡ T'         ⇒  t : T'
≡ generated by β (and η) + congruence; decidable via SN + CR
Metatheory: weakening, substitution (also on Δ), agreement, uniqueness of types,
            subject reduction (needs Π-injectivity), SN by erasure to STLC
Algorithm:  synthesize; whnf to expose Π; compare argument types with ⇔;
            ⇔: whnf both, same head & args, λ vs λ, η for λ vs neutral
Σ:  (s,t : Σx:S.T) needs t : [x↦s]T;  p.1 : S;  p.2 : [x↦p.1]T
PTS: sorts, axioms, rules (s1,s2,s3); cube: (*,*) always; (□,*) poly; (□,□) operators; (*,□) dependency
CoC: all four rules; impredicative; Leibniz Eq = λA x y. ΠP:A→*. P x → P y
Consistency of CoC ⇐ SN;  * : * inconsistent (Girard)
Definitional vs propositional: choose recursion so needed equations compute; else transport
```

## Practice problems

**Problem 1 (application).** In `Γ0`, give the type of `cons (succ zero) zero (cons zero zero nil)` with every substitution shown.

**Solution.** From Example 1, `cons zero zero nil : Vector (succ zero)`. Then `cons (succ zero) : [n ↦ succ zero](Πh:Nat. Πv:Vector n. Vector (succ n)) = Πh:Nat. Πv:Vector (succ zero). Vector (succ (succ zero))`. Applying it to `zero : Nat` gives `Πv:Vector (succ zero). Vector (succ (succ zero))`, and applying that to the inner vector (whose type matches exactly) gives `Vector (succ (succ zero))`.

**Problem 2 (sums).** Give two different types `Σx:S.T` for the pair `(zero, nil)` and explain what this shows about type synthesis.

**Solution.** `Σn:Nat. Vector n`, since `[n ↦ zero](Vector n) = Vector zero ∋ nil`; and `Σn:Nat. Vector zero`, the constant family, since `[n ↦ zero](Vector zero) = Vector zero`. Neither is more general than the other, so a pair's type cannot be synthesized from its components; it must be annotated or checked against an expected type.

**Problem 3 (cube).** For each term, name the smallest corner of the lambda cube where it is typable and the rule that forces it: (a) `λA:*. λx:A. x`; (b) `λA:*. A → A`; (c) `λx:Nat. Vector x` given `Nat : *`, `Vector : Nat → *`; (d) `Eq`.

**Solution.** (a) λ2, rule `(□, *)`, needed to form its type `ΠA:*. A → A : *`. (b) The term has type `* → *`, a kind; forming `Π_:*. *` needs `(□, □)`, so λω (weak). (c) Its type `Nat → *` needs `(*, □)`: λP. (d) `Eq : ΠA:*. A → A → *` needs `(*, □)` for `A → *` and `(□, □)` for abstracting over `A : *` at the kind level; its body `ΠP:A → *. P x → P y : *` also uses `(□, *)`. All of these are present only in CoC.

**Problem 4 (proof term).** Construct a CoC term of type `ΠA:*. Πx:A. Πy:A. Eq A x y → Eq A y x` and check it.

**Solution.** `sym = λA:*. λx:A. λy:A. λe:Eq A x y. e (λz:A. Eq A z x) (refl A x)`. Check: `e : ΠP:A → *. P x → P y`. With `P = λz:A. Eq A z x` (which has type `A → *`), `e P : P x → P y`, and by β, `P x =β Eq A x x` and `P y =β Eq A y x`. So `e P : Eq A x x → Eq A y x` (via Conv). Since `refl A x : Eq A x x`, the application has type `Eq A y x`, as required.

**Problem 5 (definitional vs propositional).** With `plus` recursing on its first argument, which of the following hold by T-Conv alone, for variables `m, n`? (a) `Vec A (plus zero n) ≡ Vec A n`; (b) `Vec A (plus n zero) ≡ Vec A n`; (c) `Vec A (plus (succ m) n) ≡ Vec A (succ (plus m n))`; (d) `Vec A (plus 2 2) ≡ Vec A 4`.

**Solution.** (a) Yes: `natrec M n S zero →ι n`. (b) No: `natrec M zero S n` is stuck on the variable `n`; it needs an inductive proof of `Eq Nat (plus n zero) n` plus `transport`. (c) Yes: one ι-step and one β-step. (d) Yes: closed numerals compute fully, `plus 2 2 →* 4`.

**Problem 6 (erasure).** Compute `|Πn:Nat. Vector n → Vector (succ n)|` and explain why the erasure argument proves strong normalization of λLF.

**Solution.** `|Πn:Nat. Πv:Vector n. Vector (succ n)| = |Nat| → |Vector n| → |Vector (succ n)| = Nat → Vector → Vector`, where `Vector` is now a base type. Erasure maps every λLF typing derivation to a simply typed one (equal types erase to the same simple type, so T-Conv disappears), and maps each β-step to a β-step. An infinite reduction from a well-typed λLF term would therefore be an infinite reduction from a simply typed term, contradicting strong normalization of the simply typed lambda calculus.

**Problem 7 (algorithm).** Run the algorithmic equality on `(λf:Nat → Nat. f) succ` versus `λy:Nat. succ y`.

**Solution.** The whnf of the left side is `succ` (one β-step), a neutral term with head `succ` and no arguments. The right side is a λ. Use the η clause: compare `succ y` (the neutral side applied to the fresh `y`) with the body `succ y`. Same head `succ`, one argument each, `y ⇔ y`. Equal. With β alone (no η) the algorithm would wrongly report them different, since `succ` and `λy. succ y` are distinct β-normal forms.

**Problem 8 (consistency).** Why does strong normalization imply that CoC has no closed proof of `False = ΠA:*. A`, and why does this argument fail for λ*?

**Solution.** By SN and subject reduction a closed proof would have a closed normal form of type `ΠA:*. A`. That normal form must be `λA:*. t` with `A:* ⊢ t : A` and `t` normal; but a normal term in that context is a λ (impossible: `A` is not a Π-type) or headed by a variable, and the only variable `A` has type `*`, not `A`. In λ*, `* : *` makes Girard's paradox typable: there is a closed term of every type, and it has no normal form. The argument fails exactly because normalization fails.

## Check yourself

If `Vec(A, n+0)` is not definitionally equal to `Vec(A, n)`, what can make a conversion valid? A proof of the index equality `n+0 = n` and an explicit transport between the type family's fibers (2.8).

## Paired lab

Represent vectors indexed by length and check concatenation/indexing contracts. These labs are small, original models, not full implementations of the chapter calculi.

- [Python source](../examples/python/02-dependent.py)
- [Rust source](../examples/rust/02-dependent.rs)
