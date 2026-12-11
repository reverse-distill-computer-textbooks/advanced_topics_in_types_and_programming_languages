# 1. Substructural Type Systems

Original study notes keyed to the chapter by David Walker. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

## Learning outcomes

After working through these notes you should be able to:

- State the three structural rules (exchange, weakening, contraction) and say which of them linear, affine, relevant and ordered systems keep.
- Write down the typing rules of a qualified linear lambda calculus (qualifiers, containment, context splitting) and build or refute typing derivations with them.
- Explain the store-based operational semantics in which linear values are freed at their unique use, and state preservation, progress and the "no linear garbage" corollary with proof sketches.
- Run the algorithmic (input/output context) linear type checker by hand and explain why it is needed.
- Extend the system to the four-point qualifier lattice (un, aff, rel, lin) and to ordered types, and explain the applications: deallocation, memory reuse, strong update, reference counting, protocols.

Notation: everything is plain text. `Γ ⊢ t : T` is a typing judgment; rules are written as premises over a line of dashes over the conclusion.

## 1.1 Structural rules as permissions

In the simply typed lambda calculus a context Γ is a list of assumptions `x:T`, and three properties hold. In the ordinary calculus they are *admissible* (provable about the rules), not rules you apply explicitly. A substructural system is obtained by *withholding* some of them.

```text
Exchange     Γ1, x:T1, y:T2, Γ2 ⊢ t : T
            ----------------------------
             Γ1, y:T2, x:T1, Γ2 ⊢ t : T

Weakening    Γ1, Γ2 ⊢ t : T
            ----------------------
             Γ1, x:T1, Γ2 ⊢ t : T

Contraction  Γ1, x:T2, y:T2, Γ2 ⊢ t : T
            --------------------------------
             Γ1, x:T2, Γ2 ⊢ [y ↦ x] t : T
```

Read them as permissions about variable use:

- Exchange: the order of assumptions does not matter.
- Weakening: an assumption may go unused (it can be thrown away).
- Contraction: an assumption may be used twice (it can be duplicated).

| Discipline | Exchange | Weakening | Contraction | Each variable used |
|---|---|---|---|---|
| unrestricted (ordinary) | yes | yes | yes | any number of times |
| affine | yes | yes | no | at most once |
| relevant | yes | no | yes | at least once |
| linear | yes | no | no | exactly once |
| ordered | no | no | no | exactly once, in order |

Why bother? If the type system guarantees that a value has exactly one reference and that reference is used exactly once, then the moment it is used it is dead. The implementation can free it, reuse its memory, or change its type in place (a *strong update*), and an API can force a protocol (open, then use, then close exactly once). The counts are properties of the typing derivation, not of machine loads: compiled code may read a linear variable several times, as long as the source program "consumes" it once.

## 1.2 The linear lambda calculus: syntax and qualifiers

We use a small calculus in which every value-forming expression carries a *qualifier* saying whether the resulting value is linear or unrestricted.

```text
q ::= lin | un                         qualifiers
b ::= true | false
t ::= x                                variable
    | q b                              boolean, allocated with qualifier q
    | if t then t else t
    | q <t, t>                         pair
    | split t as x, y in t             pair elimination
    | q λx:T. t                        function
    | t t                              application
P ::= Bool | T * T | T → T             pretypes
T ::= q P                              types: a qualifier on a pretype
Γ ::= ∅ | Γ, x:T                       contexts (variables distinct)
```

Pairs are eliminated with `split` (a pattern match that binds both components) rather than with projections `fst`/`snd`: `fst` would throw away the second component, which is weakening.

### Containment

Order qualifiers by restrictiveness: `un ⊑ lin` (and `q ⊑ q`). We write `q(T)` and `q(Γ)` for the *containment predicates*:

```text
q(q' P)  holds iff  q' ⊑ q        "a q-container may hold a q'-value"
q(Γ)     holds iff  q(T) for every x:T in Γ
```

So `lin(T)` holds for every `T`, while `un(T)` holds only when `T` is unrestricted. Two invariants follow:

1. An unrestricted pair cannot contain a linear component. Otherwise we could copy the pair (allowed, it is `un`) and so copy the linear component.
2. An unrestricted function cannot capture a linear free variable. Otherwise calling the function twice would use the captured value twice.

(Some presentations write the order the other way round. Only the meaning matters: unrestricted things may not hold linear things.)

### Context splitting

Linear assumptions must be divided between subterms; unrestricted ones are copied to both. The judgment `Γ = Γ1 ∘ Γ2` is defined by:

```text
M-Empty   ∅ = ∅ ∘ ∅

          Γ = Γ1 ∘ Γ2
M-Un     --------------------------------------------------
          Γ, x:un P = (Γ1, x:un P) ∘ (Γ2, x:un P)

          Γ = Γ1 ∘ Γ2
M-Lin1   ----------------------------------
          Γ, x:lin P = (Γ1, x:lin P) ∘ Γ2

          Γ = Γ1 ∘ Γ2
M-Lin2   ----------------------------------
          Γ, x:lin P = Γ1 ∘ (Γ2, x:lin P)
```

M-Un is where contraction lives (the unrestricted binding is duplicated). There is no rule that sends a linear binding to both sides, and no rule that drops one.

## 1.3 Typing rules

```text
          un(Γ1, Γ2)
T-Var    ----------------------------
          Γ1, x:T, Γ2 ⊢ x : T

          un(Γ)
T-Bool   ----------------------
          Γ ⊢ q b : q Bool

          Γ1 ⊢ t1 : q Bool     Γ2 ⊢ t2 : T     Γ2 ⊢ t3 : T
T-If     ------------------------------------------------------
          Γ1 ∘ Γ2 ⊢ if t1 then t2 else t3 : T

          Γ1 ⊢ t1 : T1     Γ2 ⊢ t2 : T2     q(T1)     q(T2)
T-Pair   ------------------------------------------------------
          Γ1 ∘ Γ2 ⊢ q <t1, t2> : q (T1 * T2)

          Γ1 ⊢ t1 : q (T1 * T2)     Γ2, x:T1, y:T2 ⊢ t2 : T
T-Split  ------------------------------------------------------
          Γ1 ∘ Γ2 ⊢ split t1 as x, y in t2 : T

          q(Γ)     Γ, x:T1 ⊢ t2 : T2
T-Abs    ------------------------------------------
          Γ ⊢ q λx:T1. t2 : q (T1 → T2)

          Γ1 ⊢ t1 : q (T11 → T12)     Γ2 ⊢ t2 : T11
T-App    ------------------------------------------------
          Γ1 ∘ Γ2 ⊢ t1 t2 : T12
```

How to read the side conditions:

- **T-Var and T-Bool** demand `un` of the leftover context: a linear assumption that is not used is an error (no weakening). Everything that is left over must be unrestricted.
- **T-If** gives the *same* context `Γ2` to both branches. Only one branch runs, so each branch must consume exactly the linear resources in `Γ2`; this is not duplication.
- **T-Pair** splits the context and checks containment.
- **T-Split** adds the components to the context of the body; if the pair was linear it is consumed by `split`.
- **T-Abs** checks `q(Γ)`: an `un` function's whole context must be unrestricted (invariant 2). Note the rule does *not* split: the closure captures all of `Γ`.
- **T-App** works for either qualifier of the function; applying a linear function consumes it.

## 1.4 Worked derivations

### Example 1: swapping a linear pair (succeeds)

Let `B = lin Bool` and `L = lin (B * B)`. We show

```text
∅ ⊢ un λp:L. split p as x, y in lin <y, x>  :  un (L → L)
```

Step 1, the body of the split. The context `x:B, y:B` must be split so that `y` goes left and `x` goes right: from `∅ = ∅ ∘ ∅`, M-Lin2 gives `x:B = ∅ ∘ (x:B)`, then M-Lin1 gives `x:B, y:B = (y:B) ∘ (x:B)`. Order in the halves does not matter because exchange holds.

```text
 un(∅)                 un(∅)
---------- T-Var      ---------- T-Var
y:B ⊢ y : B           x:B ⊢ x : B          lin(B)   lin(B)
-------------------------------------------------------------- T-Pair
x:B, y:B ⊢ lin <y, x> : lin (B * B)
```

Step 2, the split. The context `p:L` splits as `(p:L) ∘ ∅`; the left half types `p`, the right half (empty, extended with x and y) types the body.

```text
 un(∅)
---------- T-Var
p:L ⊢ p : lin (B * B)          ∅, x:B, y:B ⊢ lin <y, x> : L   (step 1)
--------------------------------------------------------------------- T-Split
p:L ⊢ split p as x, y in lin <y, x> : L
```

Step 3, the abstraction: `un(∅)` holds trivially, so T-Abs gives `∅ ⊢ un λp:L. ... : un (L → L)`. The function itself may be unrestricted (called many times) because it captures nothing; each call consumes its own argument. Check: `p`, `x`, `y` are each used exactly once.

### Example 2: duplication is rejected

`∅ ⊢ un λx:lin Bool. lin <x, x> : ?` fails. T-Pair needs `x:lin Bool = Γ1 ∘ Γ2` with `Γ1 ⊢ x` and `Γ2 ⊢ x`. The only splittings are `(x:lin Bool) ∘ ∅` and `∅ ∘ (x:lin Bool)`; in each, one side lacks `x`, so T-Var cannot fire there. No derivation exists.

### Example 3: discarding is rejected

`∅ ⊢ un λx:lin Bool. un true` fails: after T-Abs we need `x:lin Bool ⊢ un true : un Bool`, and T-Bool requires `un(x:lin Bool)`, which is false.

### Example 4: capturing a linear variable

With `y:lin Bool` in scope:

- `y:lin Bool ⊢ un λz:un Bool. y : un (un Bool → lin Bool)` fails: T-Abs requires `un(y:lin Bool)`.
- `y:lin Bool ⊢ lin λz:un Bool. y : lin (un Bool → lin Bool)` succeeds: `lin(y:lin Bool)` holds, and in the body `y:lin Bool, z:un Bool ⊢ y` is fine because the leftover `z` is unrestricted.

The second closure may be called only once, which is exactly what makes it safe to have captured `y`.

### Example 5: branches must agree

`c:un Bool, x:lin Bool ⊢ if c then x else lin false : lin Bool` fails. Whatever the split, `c` is copied to both halves (M-Un). If `x` goes to the guard's half, T-Var for `c` sees a linear leftover. If `x` goes to `Γ2`, the else-branch must be typed under `c:un Bool, x:lin Bool`, and T-Bool needs `un` of that, which fails because `x` is not used. Fix: `if c then x else (if x then lin false else lin true)`, where both branches consume `x`.

## 1.5 Operational semantics: linear values are freed when used

To show what linearity buys at run time we evaluate in a store `S` mapping variables (locations) to heap values. Every qualified introduction form allocates; every elimination of a linear value deallocates.

```text
v ::= q b | q <x, y> | q λx:T. t          heap values (components are locations)
S ::= ∅ | S, x ↦ v
E ::= [ ] | if E then t else t | q <E, t> | q <x, E>
    | split E as x, y in t | E t | x E     evaluation contexts (left to right)

S ~lin x = S with the binding of x removed
S ~un  x = S
```

```text
E-Alloc   (S; v) → (S, x ↦ v; x)                         x fresh, v a heap value

          S(x) = q true
E-IfT    ----------------------------------------------------
          (S; if x then t1 else t2) → (S ~q x; t1)

          S(x) = q false
E-IfF    ----------------------------------------------------
          (S; if x then t1 else t2) → (S ~q x; t2)

          S(x) = q <y1, y2>
E-Split  ------------------------------------------------------------------
          (S; split x as z1, z2 in t) → (S ~q x; [z1 ↦ y1][z2 ↦ y2] t)

          S(x1) = q λy:T. t
E-App    ----------------------------------------------
          (S; x1 x2) → (S ~q x1; [y ↦ x2] t)

          (S; t) → (S'; t')
E-Ctx    ------------------------------
          (S; E[t]) → (S'; E[t'])
```

A program has finished when it is a single location `x` (its result is `S(x)`).

### Typing configurations

A store is typed by the context of the locations it makes available to the program:

```text
           ⊢ ∅ : ∅

           ⊢ S : Γ1 ∘ Γ2      Γ1 ⊢ v : q P
           -----------------------------------
           ⊢ (S, x ↦ v) : Γ2, x : q P

           ⊢ S : Γ      Γ ⊢ t : T
           ------------------------
           ⊢ (S; t) : T
```

The middle rule is the heart: the linear locations referenced *by the new heap value v* (those in `Γ1`) are removed from what the program can see. So every linear location is "owned" by exactly one thing: either the program text or one later heap value.

### Metatheory

**Lemma (substitution).** If `Γ1, x:T' ⊢ t : T` and `Γ2 ⊢ y : T'` and `Γ1 ∘ Γ2` is defined, then `Γ1 ∘ Γ2 ⊢ [x ↦ y] t : T`. Proof by induction on the derivation of `t`, following which side of each split `x` was sent to. If `T'` is linear, `x` lies in exactly one half of every split, so the linear `y` also ends up used once.

**Theorem (preservation).** If `⊢ (S; t) : T` and `(S; t) → (S'; t')` then `⊢ (S'; t') : T`.

Sketch, by cases on the step.
- E-Alloc: the part of the context that typed `v` inside `t` is exactly what the new store binding consumes (middle store rule); the program now sees `x : q P` in its place.
- E-App with `q = lin`: the closure `lin λy:T.t` is removed from the store. The linear locations it captured were owned by that store entry; they are now handed to the program, which is exactly what the body `t` needs (T-Abs typed `t` under the captured context plus `y`). The argument `x2` is substituted for `y` by the substitution lemma.
- E-App with `q = un`: the closure stays; it captured only unrestricted locations (T-Abs side condition `un(Γ)`), so the body can be instantiated again later without duplicating anything linear.
- E-Split and E-If are analogous; E-Ctx uses a lemma that splits the typing of `E[t]` into a typing of `t` and of the context.

**Theorem (progress).** If `⊢ (S; t) : T` then either `t` is a location or there are `S'`, `t'` with `(S; t) → (S'; t')`. Sketch: canonical forms. If a well-typed `split x ...` is in redex position, `x : q (T1*T2)` is in the program's context, so `x` is bound in `S` to a pair (store typing) and has not been freed: a freed linear location can no longer be in the program's context, because the step that freed it also removed it from the context.

**Corollary (no use after free).** A linear location is never dereferenced after it is deallocated: deallocation happens only at the single use, and by progress plus preservation no later step needs it.

**Corollary (no linear garbage).** If `⊢ (∅; t) : un Bool` and `(∅; t) →* (S; x)` then `S` contains no linear values. Reason: by preservation `⊢ (S; x) : un Bool`, so the program's context has no linear bindings (T-Var demands an unrestricted leftover). Every linear store entry must therefore be owned by a later linear entry, since unrestricted entries cannot own linear ones (containment and the `un(Γ)` check of T-Abs). The most recently allocated linear entry has no candidate owner, a contradiction; so there are no linear entries at all.

## 1.6 Algorithmic linear type checking

The declarative rules are not an algorithm: T-Pair, T-App, T-If and T-Split each require guessing a split `Γ = Γ1 ∘ Γ2`, and with n linear variables there are 2ⁿ candidates. The fix is to *thread* the context: check the first subterm with the whole context and let it return what it did not use.

The judgment `Γin ⊢ t : T ; Γout` means: under `Γin`, `t` has type `T`, and `Γout` is `Γin` minus the linear bindings that `t` used.

```text
A-UVar   Γ1, x:un P, Γ2 ⊢ x : un P ; Γ1, x:un P, Γ2

A-LVar   Γ1, x:lin P, Γ2 ⊢ x : lin P ; Γ1, Γ2

A-Bool   Γ ⊢ q b : q Bool ; Γ

          Γ1 ⊢ t1 : q Bool ; Γ2     Γ2 ⊢ t2 : T ; Γ3     Γ2 ⊢ t3 : T ; Γ3
A-If     ------------------------------------------------------------------
          Γ1 ⊢ if t1 then t2 else t3 : T ; Γ3

          Γ1 ⊢ t1 : T1 ; Γ2     Γ2 ⊢ t2 : T2 ; Γ3     q(T1)     q(T2)
A-Pair   -------------------------------------------------------------
          Γ1 ⊢ q <t1, t2> : q (T1 * T2) ; Γ3

          Γ1 ⊢ t1 : q (T1 * T2) ; Γ2     Γ2, x:T1, y:T2 ⊢ t2 : T ; Γ3
A-Split  ---------------------------------------------------------------
          Γ1 ⊢ split t1 as x, y in t2 : T ; Γ3 ÷ (x:T1, y:T2)

          Γ1, x:T1 ⊢ t2 : T2 ; Γ2     q = un  implies  Γ1 = Γ2 ÷ (x:T1)
A-Abs    ----------------------------------------------------------------
          Γ1 ⊢ q λx:T1. t2 : q (T1 → T2) ; Γ2 ÷ (x:T1)

          Γ1 ⊢ t1 : q (T11 → T12) ; Γ2     Γ2 ⊢ t2 : T11 ; Γ3
A-App    -------------------------------------------------------
          Γ1 ⊢ t1 t2 : T12 ; Γ3
```

Context difference `Γ ÷ Γ'` removes the bindings introduced by a binder, checking along the way that linear ones were used up:

```text
Γ ÷ ∅ = Γ

Γ1 ÷ Γ2 = Γ3      (x:lin P) not in Γ3
----------------------------------------
Γ1 ÷ (Γ2, x:lin P) = Γ3

Γ1 ÷ Γ2 = Γ3      Γ3 = Γ4, x:un P, Γ5
----------------------------------------
Γ1 ÷ (Γ2, x:un P) = Γ4, Γ5
```

What each check does:

- A-LVar deletes the variable from the output, so a second use finds nothing (no contraction).
- The `÷` side condition "x:lin P not in Γ3" fails if a linear binder was never used (no weakening).
- In A-If both branches must return the *same* `Γ3`: they consumed the same linear variables.
- In A-Abs the extra check for `q = un` says the body consumed nothing from outside except its own parameter, i.e. the closure captured no linear variables.
- A whole program is accepted when `∅ ⊢ t : T ; ∅`.

**Theorem (soundness and completeness of the algorithm).** Assume all bound variables are distinct.
- Soundness: if `Γ ⊢ t : T ; Γ'` then `Γ = Γu ∘ Γ'` for some `Γu` with `Γu ⊢ t : T`; `Γ'` keeps all of `Γ`'s unrestricted bindings.
- Completeness: if `Γ1 ⊢ t : T` and `Γ = Γ1 ∘ Γ2` then `Γ ⊢ t : T ; Γ2` (up to the order of bindings).
- In particular `∅ ⊢ t : T ; ∅` iff `∅ ⊢ t : T`.

Both directions are inductions on derivations; the key fact is that the leftover context returned by a subterm is exactly the half of a split that the sibling subterm would have received.

### Worked run of the algorithm

Example 1 again, with `B = lin Bool`, `L = lin (B * B)`:

```text
1. A-Abs: check body under  p:L
2.   A-Split: t1 = p.  A-LVar:  p:L ⊢ p : L ; ∅          (p removed)
3.   body under  ∅, x:B, y:B
4.     A-Pair: t1 = y.  A-LVar:  x:B, y:B ⊢ y : B ; x:B
5.             t2 = x.  A-LVar:  x:B ⊢ x : B ; ∅
6.             lin(B), lin(B) hold.  Result: lin (B * B), output ∅
7.   ∅ ÷ (x:B, y:B): neither x nor y is still present, so the result is ∅
8. A-Abs: output ∅ ÷ (p:L) = ∅. q = un, so check  Γ1 = Γ2 ÷ (p:L):
   Γ1 = ∅ and ∅ ÷ (p:L) = ∅.  OK.
Result:  ∅ ⊢ un λp:L. ... : un (L → L) ; ∅     accepted
```

Example 2, `un λx:lin Bool. lin <x, x>`: the first `x` gives output `∅`; checking the second `x` under `∅` finds no `x`, so no A-Var rule applies: rejected.

Example 3, `un λx:lin Bool. un true`: A-Bool returns `x:lin Bool` unchanged, and `(x:lin Bool) ÷ (x:lin Bool)` fails because `x` is still present: rejected as "linear variable unused".

## 1.7 Affine and relevant types: a four-point lattice

Generalise the qualifiers to `q ::= un | aff | rel | lin`, ordered by restrictiveness:

```text
        lin
       /   \
     aff   rel
       \   /
        un
```

| Qualifier | Weakening (may drop) | Contraction (may copy) |
|---|---|---|
| un | yes | yes |
| aff | yes | no |
| rel | no | yes |
| lin | no | no |

Changes to the rules:

- **Splitting:** a binding whose qualifier allows contraction (`un`, `rel`) is copied to both halves; `aff` and `lin` bindings go to exactly one half.
- **Leaves (T-Var, T-Bool):** the leftover context must allow weakening, i.e. every leftover binding is `un` or `aff`.
- **Containment:** `q(q' P)` iff `q' ⊑ q`. An `aff` pair may hold `un` or `aff` parts but not `rel` (dropping the pair would drop a must-use part); a `rel` pair may hold `un` or `rel` parts but not `aff` (copying the pair would copy an at-most-once part). An `un` container holds only `un`, and a `lin` container holds anything.

Uses. Affine types fit things that must not be used twice but may be abandoned, such as one-shot continuations, unique ownership in languages that run destructors implicitly (moving a Rust value is affine use; Rust then drops unused values automatically, so the source language has weakening), or resources reclaimed by a garbage collector. Relevant types fit "must be looked at" values, such as an error result that must be checked. Linear types are needed when both mistakes matter, such as a file handle that must be closed exactly once, or a manually managed block that must be freed exactly once.

## 1.8 Extensions and variations

**Sums.** Add `T1 + T2` with injections `q inl t`, `q inr t` and

```text
          Γ1 ⊢ t : q (T1 + T2)     Γ2, x:T1 ⊢ t1 : T     Γ2, y:T2 ⊢ t2 : T
T-Case   ------------------------------------------------------------------
          Γ1 ∘ Γ2 ⊢ case t of inl x ⇒ t1 | inr y ⇒ t2 : T
```

As with `if`, both branches share `Γ2`. Recursive types (for example a linear list `lin (Unit + (T * list))`) need the containment check to hold at every unfolding.

**Polymorphism.** A type variable must say whether its instances may be copied. Two common designs: quantify over pretypes, `∀a. q a`, so the qualifier stays visible; or add qualifier variables, `∀ρ. ρ (...)`, with constraints such as `ρ1 ⊑ ρ2` to express containment generically. A function like `λx. <x, x>` is only polymorphic over unrestricted types.

**Arrays and other mutable data (companion).** A linear array may be updated in place because nobody else can see the old version. Every operation must hand the array back, for example

```text
aget : lin (lin (Array T) * un Int) → lin (lin (Array T) * T)     only if un(T)
swap : lin (lin (Array T) * un Int * T) → lin (lin (Array T) * T) any T
```

Reading out a linear element without replacing it would leave the array with a "hole", so linear elements are accessed by `swap`.

**Temporary aliasing (borrowing).** Threading a value back out of every operation is tedious. A construct such as `let! x = ... in t` (Wadler) lets `t` treat a linear `x` as read-only and copyable, provided the result of `t` cannot contain `x`; afterwards `x` is linear again. Rust's shared borrows are a refined descendant of this idea.

## 1.9 Ordered types

Withhold exchange too. Qualifiers become `un ⊑ lin ⊑ ord`, and the context is a sequence whose ordered bindings must be used exactly once and in order. Splitting must keep ordered bindings in two contiguous runs, all of `Γ1`'s before all of `Γ2`'s:

```text
          Γ = Γ1 ∘ Γ2      Γ2 contains no ord binding
M-Ord1   ---------------------------------------------
          Γ, x:ord P = (Γ1, x:ord P) ∘ Γ2

          Γ = Γ1 ∘ Γ2
M-Ord2   ---------------------------------
          Γ, x:ord P = Γ1 ∘ (Γ2, x:ord P)
```

(`un` and `lin` bindings split as before.) Since the left subterm of a pair or application gets `Γ1`, we have

```text
x:ord A, y:ord B ⊢ ord <x, y> : ord (ord A * ord B)     derivable
x:ord A, y:ord B ⊢ ord <y, x> : ...                    not derivable
```

The second fails because `y` would have to go left and `x` right, but M-Ord1 forbids putting `y` in `Γ1` once the earlier `x` is in `Γ2`.

Interpretation: ordered values can be stack-allocated. The context order mirrors the stack layout, from older (deeper) to newer cells. Because ordered values are consumed in an order compatible with that layout, adjacent stack cells can be packaged into a pair *where they lie* and the stack is freed by popping, with no general-purpose deallocation. Resources that must be used in a fixed sequence (protocol steps, stack frames) fit this discipline. This is the same check as the "ordered" mode of the paired lab, where the usage sequence must equal the context sequence.

## 1.10 Applications: memory, reference counting, protocols

**Explicit deallocation.** Section 1.5 already shows the main application: the elimination of a linear value is its last use, so the compiler can free it there. There are no dangling pointers (no use after free) and no leaks of linear data.

**Memory reuse (in-place update).** When a linear pair is split, its cell is dead. If the body immediately allocates another value of the same size, it can write into the dead cell instead of calling the allocator. For example `split p as x, y in lin <y, x>` can be compiled to "swap the two fields of p in place". A `map` over a linear list can rebuild the list in the old list's cells, which turns a functional program into an in-place loop.

**Strong update.** If `r` is a linear reference to a cell holding an `Int`, nobody else can observe the cell, so storing a `Bool` into it and giving `r` a new type `ref Bool` is safe. With shared references, changing the type of a cell is unsound.

**Reference counting (companion presentation).** Make every reference to a shared object linear and provide two explicit operations:

```text
dup  : lin (Rc T) → lin (lin (Rc T) * lin (Rc T))   increments the count
drop : lin (Rc T) → un Unit                          decrements; frees at zero
```

Because the references are linear, the type checker guarantees that every reference is passed on, duplicated through `dup`, or released through `drop` exactly once. Hence the run-time count equals the number of live references, and an object is freed exactly when its count reaches zero. Linearity also lets the compiler cancel adjacent `dup`/`drop` pairs safely, and when the count of an object being consumed is 1, its memory can be reused in place, combining the previous two ideas.

**Protocols and capabilities.** A linear token that is consumed and re-issued by each operation encodes a state machine: `open : un Path → lin File`, `read : lin File → lin (lin File * un String)`, `close : lin File → un Unit`. Reading after closing is a type error because the token is gone; forgetting to close is a type error because the token would be left over.

## Common mistakes and exam traps

- Confusing affine with linear. Affine permits zero uses, so it cannot prove that a completion token, a lock release or a `free` actually happens.
- Thinking `if` duplicates resources. Both branches are typed with the same `Γ2` because exactly one executes; each branch must use all of `Γ2`'s linear bindings.
- Forgetting containment. Without the `q(T1), q(T2)` checks, an `un` pair holding a linear value could be copied, breaking linearity.
- Forgetting the `q(Γ)` check in T-Abs. An `un` closure capturing a linear variable is the classic hole.
- Treating the context split as order-preserving in the linear system. With exchange, any distribution of the linear bindings is allowed; only the ordered system constrains it.
- Using projections `fst`/`snd` on linear pairs. Projection discards the other component (weakening); use `split`.
- Saying the algorithm "just counts occurrences". Occurrence counting is wrong for `if`/`case` (a variable occurring once in each branch is used once) and for closures (an `un` closure body may mention a linear variable once yet be called many times).
- Claiming linearity forbids the machine from reading a value twice. Linearity constrains the source derivation, not the generated code.

## Cheat sheet

```text
Structural rules:  exchange (order), weakening (drop), contraction (copy)
linear: neither W nor C   affine: W only   relevant: C only   ordered: none, not even exchange
Containment:  q(q' P) iff q' ⊑ q;   un ⊑ aff ⊑ lin,  un ⊑ rel ⊑ lin,  un ⊑ lin ⊑ ord
Splitting:    copy un (and rel) bindings; send lin (and aff) bindings to one side
Leaves:       T-Var, T-Bool need an un (or aff) leftover context
T-Abs:        q(Γ) — un closures capture only un variables
Algorithm:    Γin ⊢ t : T ; Γout,  thread contexts left to right,
              A-LVar deletes,  ÷ checks binders were used,  A-If branches return same Γout,
              un λ must not consume outer linear variables.  Accept iff ∅ ⊢ t : T ; ∅
Semantics:    values allocated in store; eliminating a q-value does S ~q x (frees if lin)
Metatheory:   substitution lemma, preservation, progress  ⇒  no use after free;
              result of type un Bool  ⇒  no linear values left in the store
Applications: dealloc, in-place reuse, strong update, exact refcounts, protocol tokens,
              ordered ⇒ stack allocation
```

## Practice problems

**Problem 1 (recall).** Which structural rules does each of affine, relevant, linear and ordered typing withhold, and what does each guarantee about variable use?

**Solution.** Affine withholds contraction (used at most once). Relevant withholds weakening (used at least once). Linear withholds both (exactly once). Ordered withholds both and exchange too (exactly once, in the order of the context). All of them keep exchange except ordered.

**Problem 2 (derivation).** Let `B = lin Bool`. Give a derivation of `f : lin (B → B), x : B ⊢ f x : B`, showing the context split.

**Solution.** We need `f:lin(B→B), x:B = Γ1 ∘ Γ2` with `Γ1 = f:lin(B→B)` and `Γ2 = x:B`: from `∅ = ∅∘∅`, M-Lin1 for `f` gives `(f) ∘ ∅`, then M-Lin2 for `x` gives `(f) ∘ (x)`. Then:

```text
 un(∅)                                  un(∅)
---------------------------- T-Var     -------------- T-Var
f:lin(B→B) ⊢ f : lin(B → B)            x:B ⊢ x : B
---------------------------------------------------- T-App
f:lin(B→B), x:B ⊢ f x : B
```

**Problem 3 (refutation).** Is `x : lin Bool ⊢ un λy:un Bool. if y then x else x : un (un Bool → lin Bool)` derivable? If not, give the smallest change that makes it derivable and say why.

**Solution.** Not derivable: T-Abs for an `un` function requires `un(x:lin Bool)`, which is false. The body by itself is fine: under `x:lin Bool, y:un Bool`, `y` is copied to both halves (M-Un) and `x` goes to `Γ2`; each branch uses `x` once. Changing the qualifier to `lin λy:un Bool. ...` makes it derivable, with type `lin (un Bool → lin Bool)`. The resulting closure can be applied only once, so `x` is used once.

**Problem 4 (algorithm).** Run the algorithmic checker on `∅ ⊢ un λx:lin Bool. un λy:un Bool. x : ?` and decide whether it is accepted.

**Solution.** Outer A-Abs checks the inner function under `x:lin Bool`. Inner A-Abs checks `x` under `x:lin Bool, y:un Bool`: A-LVar returns output `y:un Bool`. Then `(y:un Bool) ÷ (y:un Bool) = ∅` succeeds, so the inner output is `∅`. The inner function is `un`, so we check `Γ1 = Γ2 ÷ (y:un Bool)`, i.e. `x:lin Bool = ∅`: false. Rejected, because the inner `un` closure consumed the outer linear `x`. With `lin λy:un Bool. x` the inner check is skipped; the inner output is `∅`, the outer difference `∅ ÷ (x:lin Bool) = ∅` succeeds, and the outer function is `un` with `Γ1 = ∅ = ∅ ÷ (x:lin Bool)`: accepted, with type `un (lin Bool → lin (un Bool → lin Bool))`.

**Problem 5 (semantics).** Evaluate `(∅; split (lin <un true, un false>) as a, b in a)` step by step and show the final store. Does the "no linear garbage" corollary apply?

**Solution.** Writing `ℓ` for fresh locations:

```text
(∅; split lin<un true, un false> as a,b in a)
→ (ℓ1↦un true; split lin<ℓ1, un false> as a,b in a)                 E-Alloc in q<E,t>
→ (ℓ1↦un true, ℓ2↦un false; split lin<ℓ1, ℓ2> as a,b in a)          E-Alloc in q<x,E>
→ (ℓ1↦un true, ℓ2↦un false, ℓ3↦lin<ℓ1,ℓ2>; split ℓ3 as a,b in a)    E-Alloc
→ (ℓ1↦un true, ℓ2↦un false; ℓ1)                                      E-Split, ℓ3 freed
```

The linear pair cell `ℓ3` is deallocated at its only use. The term is typable at `un Bool` (`b : un Bool` may be dropped), so the corollary applies, and indeed the final store holds only unrestricted values. `ℓ2` is unrestricted garbage, which a garbage collector, not the linear system, would reclaim.

**Problem 6 (lattice).** In the four-qualifier system, which of these are well formed? (a) `aff (rel Bool * un Bool)`, (b) `rel (rel Bool * un Bool)`, (c) `lin (aff Bool * rel Bool)`, (d) `un (aff Bool * un Bool)`.

**Solution.** Using `q(q' P)` iff `q' ⊑ q`: (a) needs `rel ⊑ aff`, false: ill formed (dropping the pair would drop a must-use value). (b) `rel ⊑ rel` and `un ⊑ rel`: well formed. (c) `lin` contains anything: well formed. (d) needs `aff ⊑ un`, false: ill formed (copying the pair would copy an affine value).

**Problem 7 (ordered).** In the ordered system, with context `a:ord A, b:ord B, c:ord C`, which of the following can be typed (all pairs `ord`): (i) `<a, <b, c>>`, (ii) `<<a, b>, c>`, (iii) `<a, <c, b>>`, (iv) `<b, <a, c>>`?

**Solution.** The left component of a pair must use a prefix of the ordered bindings and the right component the remaining suffix. (i) `a | b, c`, then `b | c`: yes. (ii) `a, b | c`, then `a | b`: yes. (iii) `a | b, c`, but the inner pair needs `c | b`: no. (iv) the left component `b` would have to be a prefix, but `a` precedes it: no. Ordered typing accepts exactly the trees whose leaves, read left to right, are `a b c`.

**Problem 8 (application).** Explain why a reference-counting scheme in which references are *unrestricted* cannot guarantee exact counts, while the linear scheme of 1.10 can.

**Solution.** With unrestricted references the program may copy a reference implicitly (contraction) or forget one (weakening) without executing any code. The count is then not updated: copying leaves it too low, so the object may be freed while still reachable (use after free); forgetting leaves it too high (a leak). Under linear typing the only ways to create or destroy a reference are `dup` and `drop`, which update the count, so the invariant "count = number of live references" is preserved by every step.

## Check yourself

Does an affine checker prove that a completion token is consumed? No: it proves at most one use, and zero is admissible.

## Paired lab

Check exact-use, affine, and ordered usage declarations. These labs are small, original models, not full implementations of the chapter calculi.

- [Python source](../examples/python/01-substructural.py)
- [Rust source](../examples/rust/01-substructural.rs)
