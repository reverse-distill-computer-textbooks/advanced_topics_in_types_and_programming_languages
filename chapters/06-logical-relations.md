# 6. Logical Relations and a Case Study in Equivalence Checking

Original study notes keyed to the chapter by Karl Crary. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

The chapter uses one concrete problem to teach the method of **logical relations**: deciding when two terms of a simply typed λ-calculus are equal under an equational theory that includes **extensionality** (η for functions and "all terms of type Unit are equal"). A type-directed algorithm is easy to write and easy to prove sound; proving it **complete** is where a naive induction fails and a Kripke logical relation succeeds. The notes follow that arc and add a short warm-up (normalisation by Tait's method), labelled as companion material. Rule names are the notes' own.

## Learning outcomes

After working through these notes you should be able to:

- State the declarative equivalence rules for a simply typed λ-calculus with base type, Unit and functions, including the extensionality and Unit rules.
- Explain why "normalise both terms and compare" fails for this theory, and why the comparison must be **type-directed**.
- Run the algorithm (weak-head reduction + algorithmic equivalence `⇔` + structural equivalence `↔`) by hand on examples, and predict when it fails.
- Prove the algorithm sound, and explain exactly where a direct completeness proof breaks.
- Define a (Kripke) logical relation by induction on types; prove monotonicity, weak-head closure, the Main Lemma and the Fundamental Theorem; derive completeness and decidability.
- Use the same technique to prove normalisation, and extend it to new type constructors.

## 6.1 The language and its declarative equivalence

```text
types     T ::= b | Unit | T1 → T2              (b: a base type with no special equations)
terms     M ::= x | λx:T.M | M1 M2 | ⟨⟩
contexts  Γ ::= · | Γ, x:T
```

Typing is the usual simply typed λ-calculus, with `Γ ⊢ ⟨⟩ : Unit`. Terms of type `b` are built from variables (open terms); that is enough to make the problem interesting.

Declarative equivalence `Γ ⊢ M ≡ N : T` is the least relation closed under:

```text
Γ ⊢ M : T                Γ ⊢ N ≡ M : T              Γ ⊢ M ≡ N : T    Γ ⊢ N ≡ O : T
------------- (Q-REFL)   ------------- (Q-SYMM)     ------------------------------- (Q-TRANS)
Γ ⊢ M ≡ M : T            Γ ⊢ M ≡ N : T              Γ ⊢ M ≡ O : T

Γ ⊢ M1 ≡ N1 : T1→T2    Γ ⊢ M2 ≡ N2 : T1              Γ, x:T1 ⊢ M ≡ N : T2
--------------------------------------- (Q-APP)       ---------------------------------- (Q-ABS)
Γ ⊢ M1 M2 ≡ N1 N2 : T2                                Γ ⊢ λx:T1.M ≡ λx:T1.N : T1→T2

Γ, x:T1 ⊢ M : T2    Γ ⊢ N : T1
------------------------------------ (Q-BETA)
Γ ⊢ (λx:T1.M) N ≡ M[N/x] : T2

Γ, x:T1 ⊢ M x ≡ N x : T2     x ∉ FV(M) ∪ FV(N)        Γ ⊢ M : Unit    Γ ⊢ N : Unit
--------------------------------------------- (Q-EXT)   ---------------------------- (Q-UNIT)
Γ ⊢ M ≡ N : T1→T2                                     Γ ⊢ M ≡ N : Unit
```

- **Q-EXT (extensionality)**: functions that agree on a fresh argument are equal. It implies η: `Γ ⊢ λy:T1. M y ≡ M : T1→T2` (apply both sides to a fresh `x`; the left β-reduces to `M x`).
- **Q-UNIT**: Unit has exactly one value, so *all* terms of type Unit are equal, including a variable `x : Unit` and `⟨⟩`.

The question: **given `Γ ⊢ M : T` and `Γ ⊢ N : T`, decide whether `Γ ⊢ M ≡ N : T`.** Such checks are at the heart of type checkers for languages where types contain terms (dependent types, singleton kinds in module systems), where type equality must be decided.

## 6.2 First try: normalise and compare (fails)

Idea: β-normalise both terms and compare up to renaming of bound variables. This is **sound** (β-steps are valid equations) but **incomplete** for our theory:

- `f : b→b ⊢ f ≡ λy:b. f y : b→b` by η, but `f` and `λy:b. f y` are distinct β-normal forms.
- `x : Unit ⊢ x ≡ ⟨⟩ : Unit` by Q-UNIT, but `x` and `⟨⟩` are distinct normal forms.

η could be patched by η-expanding as well (η-long normal forms), but the Unit rule cannot be handled by any *untyped* rewriting: whether a variable may be replaced by `⟨⟩` depends on its **type**, and inside a term like `f x` the comparison must know that the argument position has type Unit. So the comparison has to be driven by types.

## 6.3 The algorithm: type-directed and structural equivalence

### Weak-head reduction

```text
(λx:T.M) N  →wh  M[N/x]                 M →wh M'  ⇒  M N →wh M' N
```

Only the head of an application spine is reduced; nothing under a λ or inside an argument. Weak-head reduction is **deterministic**. Write `M ⇓ N` if `M →wh* N` and `N` cannot take a `→wh` step. Weak-head normal forms of well-typed terms are λ-abstractions, `⟨⟩`, and **paths**:

```text
paths   P ::= x | P M          (a variable applied to zero or more arguments)
```

### Two mutually recursive judgments

```text
Γ ⊢ M ⇔ N : T     algorithmic (type-directed) equivalence;  T is an INPUT
Γ ⊢ P ↔ Q : T     structural equivalence of paths;          T is an OUTPUT
```

```text
M ⇓ P      N ⇓ Q      Γ ⊢ P ↔ Q : b
----------------------------------- (A-BASE)
Γ ⊢ M ⇔ N : b

------------------- (A-UNIT)
Γ ⊢ M ⇔ N : Unit

Γ, x:T1 ⊢ M x ⇔ N x : T2      x ∉ dom(Γ)
----------------------------------------- (A-ARROW)
Γ ⊢ M ⇔ N : T1→T2

x:T ∈ Γ
------------------ (P-VAR)
Γ ⊢ x ↔ x : T

Γ ⊢ P ↔ Q : T1→T2      Γ ⊢ M ⇔ N : T1
--------------------------------------- (P-APP)
Γ ⊢ P M ↔ Q N : T2
```

Reading it as a procedure:

- At **arrow** type: invent a fresh variable, apply both sides, compare at the result type. (This is extensionality, run backwards.)
- At **Unit**: answer *yes* immediately (Q-UNIT).
- At **base** type: reduce both to weak-head normal form. Well-typed terms of type `b` in normal form are paths; compare them structurally.
- **Paths**: the heads must be the *same variable*, the spines must have the same length, and the arguments are compared pairwise **with `⇔` at the argument types**, which come from the head variable's type in `Γ`. This is how types re-enter inside arguments.

The algorithm fails (answers *no*) when no rule applies: different head variables, different spine lengths, or (at base type) a non-path normal form, which cannot happen for well-typed input. It is the algorithm itself, not typing, that determines the rules; the claims below are about well-typed inputs.

### Worked example 1: Unit inside an argument

`Γ = f : Unit→b`. Decide `Γ ⊢ λx:Unit. f x ⇔ λx:Unit. f ⟨⟩ : Unit→b`.

```text
λx:Unit. f x  ⇔  λx:Unit. f ⟨⟩  : Unit→b
  A-ARROW, fresh y:Unit:   (λx:Unit. f x) y  ⇔  (λx:Unit. f ⟨⟩) y  : b
    A-BASE: weak-head reduce:  (λx. f x) y →wh f y        (path)
                               (λx. f ⟨⟩) y →wh f ⟨⟩      (path)
      P-APP:  f y  ↔  f ⟨⟩
        P-VAR:  f ↔ f : Unit→b              (f:Unit→b ∈ Γ)
        A-UNIT: y ⇔ ⟨⟩ : Unit               (argument type Unit, from f's type)
      result type b ✓
```

Equivalent. Normalise-and-compare would have said *no*.

### Worked example 2: η inside an argument, and a failure

`Γ = g : (b→b)→b, f : b→b`. Decide `g f ⇔ g (λz:b. (λw:b. f w) z) : b`.

```text
g f  ⇔  g (λz. (λw. f w) z)  : b
  A-BASE: both sides are already paths (no →wh step)
    P-APP:  g f ↔ g (λz. (λw. f w) z)
      P-VAR: g ↔ g : (b→b)→b
      f ⇔ λz. (λw. f w) z  : b→b                       (argument type b→b)
        A-ARROW, fresh x:b:  f x ⇔ (λz. (λw. f w) z) x  : b
          A-BASE: f x is a path;  (λz.(λw. f w) z) x →wh (λw. f w) x →wh f x
            P-APP: f ↔ f : b→b,   x ⇔ x : b  (A-BASE, then P-VAR x ↔ x : b)  ✓
```

Equivalent (two β-steps and one η inside an argument).

Now `Γ = f : b→b→b, a : b`, decide `λy:b. f y a ⇔ λy:b. f a y : b→b`:

```text
A-ARROW, fresh x:b:  (λy. f y a) x ⇔ (λy. f a y) x : b
  A-BASE: reduce to the paths  f x a  and  f a x
    P-APP: f x a ↔ f a x  needs  f x ↔ f a
      P-APP: f ↔ f : b→b→b,  then  x ⇔ a : b
        A-BASE: x ↔ a  — different head variables: NO RULE APPLIES  ✗
```

Not equivalent: correct, since the two functions differ whenever `f` is not symmetric. (All three traces were reproduced by a small implementation of the algorithm.)

## 6.4 Soundness of the algorithm (the easy direction)

**Theorem (soundness).** (1) If `Γ ⊢ M : T`, `Γ ⊢ N : T` and `Γ ⊢ M ⇔ N : T`, then `Γ ⊢ M ≡ N : T`. (2) If `Γ ⊢ P : T1`, `Γ ⊢ Q : T2` and `Γ ⊢ P ↔ Q : T`, then `T1 = T2 = T` and `Γ ⊢ P ≡ Q : T`.

Lemmas used: **subject reduction** for `→wh` (if `Γ ⊢ M : T` and `M →wh M'` then `Γ ⊢ M' : T`), and **reduction is equivalence** (if `Γ ⊢ M : T` and `M →wh M'` then `Γ ⊢ M ≡ M' : T`, by Q-BETA under Q-APP congruences).

*Proof* by simultaneous induction on the algorithmic derivations.

- A-BASE: `M ≡ P` (reduction is equivalence, repeated with Q-TRANS), `P ≡ Q` by IH(2) (both are well typed by subject reduction), `Q ≡ N` similarly with Q-SYMM; chain with Q-TRANS.
- A-UNIT: Q-UNIT.
- A-ARROW: by weakening `Γ, x:T1 ⊢ M x : T2` and the same for `N`; IH gives `M x ≡ N x : T2`; Q-EXT (with `x` fresh) gives `M ≡ N`.
- P-VAR: Q-REFL; the type is the declared one.
- P-APP: IH(2) on the heads gives that they have the same arrow type `T1→T2` and are equivalent; IH(1) on the arguments; Q-APP. ∎

## 6.5 Completeness: where the direct proof fails

**Goal (completeness).** If `Γ ⊢ M ≡ N : T` then `Γ ⊢ M ⇔ N : T`.

Natural attempt: induction on the derivation of `M ≡ N`.

- Q-SYMM and Q-TRANS need symmetry and transitivity of `⇔`. These are provable (by induction on algorithmic derivations, using determinacy of `→wh`), so they are not the real problem.
- **Q-APP is the real problem.** The induction hypotheses give `Γ ⊢ M1 ⇔ N1 : T1→T2`, which (by A-ARROW) means `Γ, x:T1 ⊢ M1 x ⇔ N1 x : T2` for a fresh `x`, and `Γ ⊢ M2 ⇔ N2 : T1`. We need `Γ ⊢ M1 M2 ⇔ N1 N2 : T2`. That requires substituting `M2` for `x` on the left and `N2` on the right *inside an algorithmic derivation*, and the substituted terms may create new β-redexes, changing the whole shape of the derivation. Nothing in the hypothesis controls this.
- Q-BETA has the same issue: we need to know that substituting into `M` behaves well.

The induction hypothesis is **too weak at arrow types**: knowing that two functions are algorithmically equivalent on a fresh variable does not tell us they are equivalent on *equivalent arguments*. The fix is to strengthen the hypothesis to exactly what Q-APP needs, by defining it by induction on the type. That is a logical relation.

## 6.6 Logical relations: the technique, with a warm-up (companion material)

A **logical relation** is a family of predicates (or relations) indexed by types, defined by induction on the type so that:

- at **base** types it is the property you actually want;
- at **arrow** types it says "maps related arguments to related results".

Proofs then have three ingredients: (i) related terms have the property you want (usually easy, by induction on the type); (ii) the **fundamental theorem**: every well-typed term is related to itself, *under any related substitution for its free variables* (by induction on the typing derivation); (iii) combine them.

### Warm-up: every closed well-typed term weak-head normalises

Let "M halts" mean `M ⇓ V` for some `V`. A direct induction on typing fails at application: knowing `M1` and `M2` halt says nothing about `M1 M2` (it may β-reduce to a term that does not). Define, on **closed** terms:

```text
R_b         = { M | ⊢ M : b and M halts }
R_Unit      = { M | ⊢ M : Unit and M halts }
R_{T1→T2}   = { M | ⊢ M : T1→T2, M halts, and for all N ∈ R_T1:  M N ∈ R_T2 }
```

(With no constants, `R_b` is empty, since there are no closed terms of type `b`; the clause matters once base constants are added.)

1. **Halting.** Every `M ∈ R_T` halts (built into each clause).
2. **Backward closure.** If `⊢ M : T`, `M →wh M'` and `M' ∈ R_T`, then `M ∈ R_T`. (Induction on `T`; at arrows use `M N →wh M' N`.)
3. **Fundamental lemma.** If `x1:T1, ..., xn:Tn ⊢ M : T` and `Ni ∈ R_Ti` for all `i`, then `M[N̄/x̄] ∈ R_T`. Induction on the typing derivation:
   - variable: `xi[N̄/x̄] = Ni ∈ R_Ti`.
   - `⟨⟩`: halts immediately.
   - application `M1 M2`: by IH `M1[N̄/x̄] ∈ R_{T1→T2}` and `M2[N̄/x̄] ∈ R_T1`, so by the arrow clause the application is in `R_T2`. *This is the case that the plain induction could not do.*
   - abstraction `λx:T1.M`: the substituted λ halts (it is already in weak-head normal form). For `N ∈ R_T1`, `(λx.M[N̄/x̄]) N →wh M[N̄/x̄, N/x]`, which is in `R_T2` by IH with the extended substitution; by backward closure the application is in `R_T2`.
4. **Corollary** (`n = 0`): every closed well-typed term is in `R_T`, hence halts.

The equivalence proof below has the same structure, with three changes: relations instead of predicates, **open** terms (so a context is part of the index), and the base clause is "algorithmically equivalent" instead of "halts".

## 6.7 The Kripke logical relation for equivalence

Define `Γ ⊢ M is N [T]` by induction on `T`:

```text
Γ ⊢ M is N [b]        iff  Γ ⊢ M ⇔ N : b
Γ ⊢ M is N [Unit]     iff  always
Γ ⊢ M is N [T1→T2]    iff  for every Γ' ⊇ Γ and all M', N':
                              Γ' ⊢ M' is N' [T1]   implies   Γ' ⊢ M M' is N N' [T2]
```

(The terms of interest are well typed; the relation is used only for such terms.) Extend it to substitutions: `Δ ⊢ γ is δ [Γ]` iff `Δ ⊢ γ(x) is δ(x) [T]` for every `x:T ∈ Γ`.

**Why quantify over all extensions `Γ' ⊇ Γ` (the "Kripke" part)?** Contexts play the role of *possible worlds*, ordered by extension. The algorithm introduces fresh variables at arrow types (A-ARROW), so to show two functions algorithmically equivalent we must apply them to a *new* variable `x` that is **not in** `Γ`. A definition that only quantified over arguments related in `Γ` itself could not be used on `x`. Quantifying over future worlds also makes **monotonicity** hold by construction at arrow types.

**Lemma (monotonicity).** If `Γ ⊢ M is N [T]` and `Γ' ⊇ Γ` then `Γ' ⊢ M is N [T]`.
*Proof.* Case on `T`. At `b`: weakening for `⇔` (induction on the algorithmic derivation, renaming the fresh variable in A-ARROW away from the new context). At Unit: trivial. At `T1→T2`: any `Γ'' ⊇ Γ'` also satisfies `Γ'' ⊇ Γ`, so the arrow clause for `Γ` gives the one for `Γ'`. ∎

**Lemma (weak-head closure).** If `Γ ⊢ M is N [T]`, `M' →wh* M` and `N' →wh* N`, then `Γ ⊢ M' is N' [T]`.
*Proof.* Induction on `T`. At `b`: `M ⇓ P` and `M' →wh* M`, so `M' ⇓ P` (same for `N'`), and A-BASE gives `M' ⇔ N' : b` from the same structural premise. At Unit: trivial. At `T1→T2`: given `Γ' ⊇ Γ` and `Γ' ⊢ M1 is N1 [T1]`, we know `Γ' ⊢ M M1 is N N1 [T2]`; since `M' M1 →wh* M M1` (congruence rule of `→wh`) and similarly for `N'`, the IH at `T2` gives `Γ' ⊢ M' M1 is N' N1 [T2]`. ∎

**Lemma (symmetry and transitivity).** The logical relation is symmetric and transitive at every type.
*Proof.* Induction on `T`. At `b`, use symmetry/transitivity of `⇔`. At Unit, trivial. Arrow, transitivity: suppose `M is N` and `N is O` at `T1→T2`, and `Γ' ⊢ M' is O' [T1]` with `Γ' ⊇ Γ`. By IH (symmetry then transitivity at `T1`), `Γ' ⊢ M' is M' [T1]`. Then `M M' is N M'` (from `M is N`) and `N M' is O O'` (from `N is O`), and IH transitivity at `T2` gives `M M' is O O'`. Symmetry is similar. ∎

## 6.8 The Main Lemma: connecting the relation and the algorithm

**Main Lemma.** For every type `T`:
1. If `Γ ⊢ M is N [T]` then `Γ ⊢ M ⇔ N : T`.
2. If `Γ ⊢ P ↔ Q : T` then `Γ ⊢ P is Q [T]`.

The two parts are proved **simultaneously by induction on `T`**, because each part's arrow case uses the other part at a smaller type.

*Base `b`.* (1) is the definition. (2) Paths are in weak-head normal form, so `P ⇓ P`, `Q ⇓ Q`, and A-BASE turns `P ↔ Q : b` into `P ⇔ Q : b`, which is the definition.

*Unit.* (1) A-UNIT. (2) Trivial by definition.

*Arrow `T1→T2`.*
(1) Assume `Γ ⊢ M is N [T1→T2]`. Let `Γ' = Γ, x:T1` with `x` fresh. By P-VAR, `Γ' ⊢ x ↔ x : T1`; by **part (2)** at the smaller type `T1`, `Γ' ⊢ x is x [T1]`. Since `Γ' ⊇ Γ`, the arrow clause gives `Γ' ⊢ M x is N x [T2]`. By part (1) at `T2`, `Γ' ⊢ M x ⇔ N x : T2`, and A-ARROW gives `Γ ⊢ M ⇔ N : T1→T2`. *(Here the Kripke quantification is essential: `x` lives only in the extended world.)*
(2) Assume `Γ ⊢ P ↔ Q : T1→T2`. Let `Γ' ⊇ Γ` and `Γ' ⊢ M' is N' [T1]`. By **part (1)** at `T1`, `Γ' ⊢ M' ⇔ N' : T1`. By weakening, `Γ' ⊢ P ↔ Q : T1→T2`. P-APP gives `Γ' ⊢ P M' ↔ Q N' : T2`, and part (2) at `T2` gives `Γ' ⊢ P M' is Q N' [T2]`. ∎

Part (2) is what makes the identity substitution related (variables are paths); part (1) is what lets us read off algorithmic equivalence at the end.

## 6.9 The Fundamental Theorem

**Fundamental Theorem.** Suppose `Δ ⊢ γ is δ [Γ]`.
1. If `Γ ⊢ M : T` then `Δ ⊢ M[γ] is M[δ] [T]`.
2. If `Γ ⊢ M ≡ N : T` then `Δ ⊢ M[γ] is N[δ] [T]`.

*Proof* by induction on the typing and equivalence derivations. Representative cases (write `Mγ` for `M[γ]`):

- **Variable** `x:T ∈ Γ`: `γ(x) is δ(x) [T]` is the assumption.
- **`⟨⟩`**, **Q-UNIT**: trivial at Unit.
- **Application** (typing, or Q-APP): IH gives `Δ ⊢ M1γ is N1δ [T1→T2]` and `Δ ⊢ M2γ is N2δ [T1]`; instantiate the arrow clause with `Γ' = Δ`.
- **Abstraction** (typing, or Q-ABS): need `Δ ⊢ λx.Mγ is λx.Nδ [T1→T2]`. Take `Δ' ⊇ Δ` and `Δ' ⊢ M' is N' [T1]`. By monotonicity `Δ' ⊢ γ is δ [Γ]`, so the extended substitutions `γ[x↦M']` and `δ[x↦N']` are related at `Γ, x:T1`. The IH gives `Δ' ⊢ Mγ[M'/x] is Nδ[N'/x] [T2]`. Each side is one `→wh` step from `(λx.Mγ) M'` and `(λx.Nδ) N'`, so weak-head closure finishes the case.
- **Q-BETA**: need `Δ ⊢ (λx.Mγ)(Nγ) is Mδ[Nδ/x] [T2]`. IH(1) on `N`: `Nγ is Nδ [T1]`; so `γ[x↦Nγ]` and `δ[x↦Nδ]` are related; IH(1) on `M` gives `Mγ[Nγ/x] is Mδ[Nδ/x]`; the left side is the `→wh` contractum of `(λx.Mγ)(Nγ)`; weak-head closure.
- **Q-EXT**: need `Δ ⊢ Mγ is Nδ [T1→T2]`. Take `Δ' ⊇ Δ` and related `M', N'` at `T1`. The extended substitutions are related at `Γ, x:T1` (monotonicity), and the IH on the premise `M x ≡ N x` gives `(M x)γ[x↦M'] is (N x)δ[x↦N'] [T2]`, i.e. `Mγ M' is Nδ N' [T2]` because `x ∉ FV(M) ∪ FV(N)`. That is the arrow clause.
- **Q-SYMM**: from `Γ ⊢ N ≡ M : T`. By symmetry, `Δ ⊢ δ is γ [Γ]`; IH with the substitutions swapped gives `Nδ is Mγ`; symmetry gives `Mγ is Nδ`.
- **Q-TRANS**: from `M ≡ N` and `N ≡ O`. IH with `(γ, δ)`: `Mγ is Nδ`. From `γ is δ` get `δ is γ` (symmetry), then `δ is δ` (transitivity). IH with `(δ, δ)`: `Nδ is Oδ`. Transitivity: `Mγ is Oδ`.
- **Q-REFL**: part (1). ∎

The Q-SYMM and Q-TRANS cases are why symmetry and transitivity of the logical relation were proved first, and why the theorem is stated for *two different* substitutions `γ`, `δ`.

## 6.10 Completeness, decidability and consequences

**Theorem (completeness).** If `Γ ⊢ M ≡ N : T` then `Γ ⊢ M ⇔ N : T`.
*Proof.* For each `x:T' ∈ Γ`, `Γ ⊢ x ↔ x : T'` (P-VAR), so by Main Lemma (2) `Γ ⊢ x is x [T']`: the identity substitution satisfies `Γ ⊢ id is id [Γ]`. The Fundamental Theorem gives `Γ ⊢ M is N [T]`, and Main Lemma (1) gives `Γ ⊢ M ⇔ N : T`. ∎

**Corollary (algorithm correct).** For `Γ ⊢ M : T` and `Γ ⊢ N : T`: `Γ ⊢ M ≡ N : T` iff `Γ ⊢ M ⇔ N : T`.

**Theorem (decidability).** Declarative equivalence of well-typed terms is decidable.
*Proof sketch.* By the corollary it suffices that running the algorithm on `(M, N)` terminates. By completeness applied to `Q-REFL`, there are finite derivations of `Γ ⊢ M ⇔ M : T` and `Γ ⊢ N ⇔ N : T`. The algorithm is syntax-directed and (since `→wh` is deterministic) deterministic, and every weak-head reduction and every recursive call it makes on `(M, N)` corresponds to a step in those two finite derivations (the left components follow the derivation for `M`, the right ones the derivation for `N`). By induction on those derivations, the run on `(M, N)` either finishes them in step or stops early at a mismatch. Either way it terminates. ∎

**Corollary (normalisation for free).** Every well-typed term of base type weak-head normalises: `Γ ⊢ M ⇔ M : b` by completeness, and A-BASE requires `M ⇓ P`. In particular weak-head reduction of well-typed terms never runs forever (compare the warm-up in §6.6).

**Summary of the proof architecture.**

```text
         Fundamental Theorem                Main Lemma (1)
M ≡ N  ─────────────────────►  M is N  ───────────────────►  M ⇔ N
       (needs: id is id, from Main Lemma (2); monotonicity;
        weak-head closure; symmetry & transitivity of "is")
M ⇔ N  ─────────────────────►  M ≡ N        soundness, direct induction
```

**Extensions.** The method scales: add a clause per type constructor (e.g. products: `M is N [T1×T2]` iff `fst M is fst N [T1]` and `snd M is snd N [T2]`), add the corresponding algorithmic rule, and re-prove the Main Lemma cases. The same Kripke-relation technique underlies equivalence checking for richer theories such as singleton kinds and dependent types, where it is used to show that type checking is decidable.

## Common mistakes and exam traps

- **Defining the relation by induction on terms instead of types.** It must be by induction on types; the arrow clause refers to arbitrary related arguments, not subterms.
- Forgetting **Kripke quantification**. Without "for all `Γ' ⊇ Γ`", Main Lemma (1) at arrow type cannot use the fresh variable `x`, and monotonicity fails.
- Proving the two Main Lemma parts separately. They depend on each other at smaller types; prove them **simultaneously** by induction on `T`.
- Stating the Fundamental Theorem with one substitution, or only for closed terms. Q-SYMM and Q-TRANS need two substitutions, and the identity substitution on open terms is how completeness is obtained.
- Mixing up the modes: `⇔` *checks* against a given type; `↔` *synthesises* the type from the head variable. At base type the algorithm must reduce to weak-head normal form first.
- Claiming "normalise and compare" is complete. It fails for η and for Unit; Unit cannot be fixed without types.
- Thinking soundness is the hard direction. Soundness is a routine induction; **completeness** needs the logical relation.
- Forgetting that the algorithm reduces only at the **head** (weak head): it never reduces under λ or in arguments; arguments are compared later, type-directed.

## Cheat sheet

```text
equations         β, congruences, refl/symm/trans, EXT: (M x ≡ N x ⇒ M ≡ N), UNIT: any two Unit terms ≡
→wh               (λx.M) N → M[N/x];  M → M' ⇒ M N → M' N        paths P ::= x | P M
⇔ (type in)       b: reduce both to paths, P ↔ Q : b     Unit: yes     T1→T2: fresh x, M x ⇔ N x : T2
↔ (type out)      x ↔ x : Γ(x);   P M ↔ Q N : T2 if P ↔ Q : T1→T2 and M ⇔ N : T1
relation          [b] = ⇔ ;  [Unit] = all ;  [T1→T2]: ∀Γ'⊇Γ. M' is N' [T1] ⇒ M M' is N N' [T2]
lemmas            monotonicity; weak-head closure; symmetry & transitivity
Main Lemma        (1) is ⇒ ⇔      (2) ↔ ⇒ is        simultaneous induction on T
Fundamental Thm   γ is δ [Γ]  ⇒  (Γ ⊢ M : T ⇒ Mγ is Mδ)  and  (M ≡ N ⇒ Mγ is Nδ)
completeness      id is id (ML2) → FT → ML1          decidability: run beside derivations of M⇔M, N⇔N
```

## Practice problems

**1. (Recall.)** State both parts of the Main Lemma and explain why they must be proved together.

**Solution.** (1) If `Γ ⊢ M is N [T]` then `Γ ⊢ M ⇔ N : T`. (2) If `Γ ⊢ P ↔ Q : T` then `Γ ⊢ P is Q [T]`. At arrow type, part (1) needs the fresh variable to be related to itself, which is part (2) at the domain type; part (2) needs the arguments to be algorithmically equivalent, which is part (1) at the domain type. So each part's arrow case uses the other part at a smaller type, and a single simultaneous induction on `T` handles both.

**2. (Run the algorithm.)** With `Γ = x : Unit→Unit, f : (Unit→Unit)→b`, decide `Γ ⊢ f x ⇔ f (λu:Unit. ⟨⟩) : b`.

**Solution.** Both sides are paths. P-APP: `f ↔ f : (Unit→Unit)→b` by P-VAR, then `x ⇔ λu:Unit.⟨⟩ : Unit→Unit`. A-ARROW with fresh `y : Unit`: `x y ⇔ (λu.⟨⟩) y : Unit`, which A-UNIT accepts immediately (no reduction needed). So they are equivalent: every function `Unit → Unit` equals the constant function returning `⟨⟩`, by extensionality plus the Unit rule.

**3. (Run the algorithm, failing case.)** With `Γ = f : b→b→b, a : b`, are `λy:b. f y a` and `λy:b. f a y` equivalent? Justify the answer both algorithmically and semantically.

**Solution.** Algorithmically (worked example 2): after the fresh variable `x`, the paths `f x a` and `f a x` are compared; P-APP reaches `x ⇔ a : b`, i.e. `x ↔ a`, and no rule applies to different variables. So no. Semantically: by soundness and completeness the algorithm's *no* means not provably equivalent. Concretely, interpret `b` as the integers and `f` as subtraction: the first function is `y ↦ y − a`, the second `y ↦ a − y`, which differ at `y = a + 1`. So no sound theory could identify them.

**4. (Weak-head closure.)** Prove the arrow case of weak-head closure in full.

**Solution.** Assume `Γ ⊢ M is N [T1→T2]`, `M' →wh* M`, `N' →wh* N`. To show `Γ ⊢ M' is N' [T1→T2]`, let `Γ' ⊇ Γ` and `Γ' ⊢ M1 is N1 [T1]`. From the assumption, `Γ' ⊢ M M1 is N N1 [T2]`. By the congruence rule of `→wh`, each step `M' →wh M''` gives `M' M1 →wh M'' M1`, so `M' M1 →wh* M M1`; likewise `N' N1 →wh* N N1`. The induction hypothesis at the smaller type `T2` gives `Γ' ⊢ M' M1 is N' N1 [T2]`. Since `Γ'`, `M1`, `N1` were arbitrary, the arrow clause holds.

**5. (Fundamental Theorem case.)** Prove the Q-ABS case of the Fundamental Theorem.

**Solution.** The premise is `Γ, x:T1 ⊢ M ≡ N : T2`; assume `Δ ⊢ γ is δ [Γ]` (rename `x` so it is fresh for `Δ`, `γ`, `δ`). We must show `Δ ⊢ λx:T1.Mγ is λx:T1.Nδ [T1→T2]`. Let `Δ' ⊇ Δ` and `Δ' ⊢ M' is N' [T1]`. By monotonicity, `Δ' ⊢ γ is δ [Γ]`, hence `Δ' ⊢ γ[x↦M'] is δ[x↦N'] [Γ, x:T1]`. The IH gives `Δ' ⊢ Mγ[M'/x] is Nδ[N'/x] [T2]`. Since `(λx.Mγ) M' →wh Mγ[M'/x]` and `(λx.Nδ) N' →wh Nδ[N'/x]`, weak-head closure gives `Δ' ⊢ (λx.Mγ) M' is (λx.Nδ) N' [T2]`, which is what the arrow clause requires.

**6. (Why Kripke?)** Suppose the arrow clause were "for all `M', N'` with `Γ ⊢ M' is N' [T1]`, `Γ ⊢ M M' is N N' [T2]`" (no context extension). Which step of the completeness proof breaks?

**Solution.** Main Lemma (1) at arrow type. To conclude `Γ ⊢ M ⇔ N : T1→T2` via A-ARROW we must show `Γ, x:T1 ⊢ M x ⇔ N x : T2` for a *fresh* `x`. The non-Kripke clause only lets us apply `M` and `N` to arguments related in `Γ`, and `x ∉ Γ`, so we cannot instantiate it with `x`. (Trying to first weaken the relation to `Γ, x:T1` needs monotonicity, which for this clause is not provable: the hypothesis talks about `Γ` only, and arguments in the larger context may mention `x`.) The Kripke clause makes monotonicity hold by construction and allows the instantiation.

**7. (Normalisation warm-up.)** Explain why "if `⊢ M : T` then `M` halts" cannot be proved by induction on the typing derivation directly, and show how the application case goes with the relation `R`.

**Solution.** In the application case `M1 M2` the IH only says that `M1` and `M2` halt. But `M1` may halt at `λx.M'`, and `M'[M2/x]` is a new term that is not a subterm, so nothing is known about it (indeed in an untyped setting `(λx.x x)(λx.x x)` has halting parts but diverges). With the relation: the strengthened IH says `M1[N̄/x̄] ∈ R_{T1→T2}` and `M2[N̄/x̄] ∈ R_T1`; the arrow clause of `R` *directly* gives `(M1 M2)[N̄/x̄] ∈ R_T2`, and every member of `R_T2` halts. The work moves to the abstraction case, where the IH is available for the body under any related substitution.

**8. (Extension to products.)** Add `T1 × T2` with pairs `⟨M, N⟩`, projections `fst`, `snd`, β-rules `fst ⟨M, N⟩ ≡ M`, `snd ⟨M, N⟩ ≡ N`, and extensionality `fst M ≡ fst N ∧ snd M ≡ snd N ⇒ M ≡ N`. Give the new algorithmic rules, the relation clause, and the Main Lemma (1) case.

**Solution.** Weak-head reduction adds `fst ⟨M, N⟩ →wh M`, `snd ⟨M, N⟩ →wh N`, and `M →wh M' ⇒ fst M →wh fst M'` (same for `snd`). Paths add `fst P | snd P`. Rules:

```text
Γ ⊢ fst M ⇔ fst N : T1     Γ ⊢ snd M ⇔ snd N : T2           Γ ⊢ P ↔ Q : T1×T2
----------------------------------------------- (A-PROD)     ------------------------ (P-FST)   (P-SND similar)
Γ ⊢ M ⇔ N : T1×T2                                            Γ ⊢ fst P ↔ fst Q : T1
```

Relation: `Γ ⊢ M is N [T1×T2]` iff `Γ ⊢ fst M is fst N [T1]` and `Γ ⊢ snd M is snd N [T2]`. Main Lemma (1): from the two components, IH(1) at `T1` and `T2` gives `fst M ⇔ fst N : T1` and `snd M ⇔ snd N : T2`; A-PROD concludes. (Part (2): from `P ↔ Q : T1×T2`, P-FST/P-SND and IH(2) give the two clauses.) Monotonicity and weak-head closure extend by the evident induction.

## Paired lab

Compare functions at a finite extensional function type. These labs are small, original models, not full implementations of the chapter calculi.

- [Python source](../examples/python/06-logical-relations.py)
- [Rust source](../examples/rust/06-logical-relations.rs)
