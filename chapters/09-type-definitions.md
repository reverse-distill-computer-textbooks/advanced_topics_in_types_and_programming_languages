# 9. Type Definitions

Original study notes keyed to the chapter by Christopher A. Stone. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

Notation used throughout: `★` is the kind of ordinary types (often written `*` or `Type`), `T :: K` reads "constructor T has kind K", `≡` is definitional (type-level) equivalence, `≤` is subkinding, `S(T)` is the singleton kind of T, and `Γ` is a typing context. Section numbers below are this guide's own, not the book's.

## Learning outcomes

After working through this note you should be able to:

- Explain what a *type definition* adds to a type system (an equation, not a new type and not a runtime coercion), and contrast transparent, abstract and nominal type declarations.
- Write the kinding, equivalence and typing rules for a language with definitions in the context, and decide equivalence in it by expanding definitions and normalising.
- State the rules for singleton kinds `S(T)`, dependent function kinds `ΠX::K₁.K₂` and dependent pair kinds `ΣX::K₁.K₂`, including subkinding and the derived higher-order singletons `S(T :: K)`.
- Explain why equivalence with singletons is *kind-dependent and extensional*, and run the kind-directed equivalence algorithm (weak-head normalisation, natural kinds, structural path comparison) by hand.
- Translate module interfaces with manifest (`type t = ...`) and abstract (`type t`) components into kinds, and explain strengthening (selfification), sharing and functor signatures in those terms.

## 9.1 What a type definition is

A type definition such as `type meters = int` introduces a **name** together with an **equation**: wherever `meters` appears, the type checker may replace it by `int` and vice versa. Three different declarations are easy to confuse:

| Declaration | What the checker knows about `t` | Can a value of type `int` be used as a `t`? |
|---|---|---|
| Transparent definition (alias) `type t = int` | `t ≡ int` | Yes, silently |
| Abstract declaration `type t` | only that `t` is a type (`t :: ★`) | No |
| Nominal / generative datatype `datatype t = Mk of int` | `t` is a fresh type, different from every other | Only through the constructor `Mk` |

**Definitional equality is not a coercion.** If `t ≡ int`, then a value of type `t` *is* an integer: no conversion code runs, and the representation is identical. A definition only enlarges the set of typings the checker will accept. In contrast a nominal datatype or a Haskell-style `newtype` is a new type; moving between it and `int` needs an explicit (possibly free at runtime) constructor.

**Who knows the equation matters.** If a module implements `t` as `int` but its interface says only `type t`, a client cannot use `t` and `int` interchangeably, even if a human reading the implementation knows they are the same. The type theory only uses equations that are in scope in the client's context. This is the whole basis of type abstraction (see chapter 8).

The chapter studies three increasingly expressive ways to account for definitions:

1. Definitions recorded in the typing context (`X :: K = T`).
2. Definitions inside module interfaces (manifest type components).
3. Singleton kinds, which internalise the equation into the kind system so that one general mechanism covers both.

## 9.2 Definitions in the typing context

### The base calculus

Start from a type-level lambda calculus (as in System Fω) plus term-level polymorphism:

```text
Kinds         K ::= ★ | K₁ ⇒ K₂
Constructors  T ::= X | Int | Bool | T₁ → T₂ | ∀X::K.T | λX::K.T | T₁ T₂
Terms         e ::= x | λx:T.e | e₁ e₂ | ΛX::K.e | e [T] | let type X = T in e | ...
Contexts      Γ ::= · | Γ, x:T | Γ, X::K | Γ, X::K = T
```

The new context entry `X :: K = T` says "X is a constructor of kind K, and it is defined to be T". Well-formedness requires `T` to be well kinded in the part of `Γ` *before* the entry, so definitions can only mention earlier names; there are no recursive definitions.

### Rules

Kinding of a defined variable is the same as for an abstract one:

```text
  X::K ∈ Γ   or   X::K=T ∈ Γ
  ─────────────────────────────  (K-Var)
          Γ ⊢ X :: K
```

Definitional equivalence `Γ ⊢ T₁ ≡ T₂ :: K` is the least congruence (reflexive, symmetric, transitive, closed under every constructor former) containing β, η, and one new axiom, δ ("delta"), which unfolds a definition:

```text
  X::K=T ∈ Γ
  ────────────────── (Q-Def, δ)
  Γ ⊢ X ≡ T :: K

  Γ, X::K₁ ⊢ T₁ :: K₂     Γ ⊢ T₂ :: K₁
  ─────────────────────────────────────── (Q-Beta)
  Γ ⊢ (λX::K₁.T₁) T₂ ≡ T₁[T₂/X] :: K₂

  Γ ⊢ T₁ ≡ T₁' :: ★     Γ ⊢ T₂ ≡ T₂' :: ★
  ─────────────────────────────────────── (Q-Arrow)
  Γ ⊢ T₁ → T₂ ≡ T₁' → T₂' :: ★
```

Equivalence is used by a conversion rule at the term level:

```text
  Γ ⊢ e : T₁      Γ ⊢ T₁ ≡ T₂ :: ★
  ───────────────────────────────── (T-Conv)
  Γ ⊢ e : T₂
```

And a local definition extends the context:

```text
  Γ ⊢ T :: K     Γ, X::K=T ⊢ e : U     Γ ⊢ U :: ★
  ───────────────────────────────────────────────── (T-LetType)
  Γ ⊢ let type X = T in e : U
```

The last premise `Γ ⊢ U :: ★` (U is well formed *without* X) prevents the definition from escaping its scope. That is not a restriction in practice: because `X ≡ T` inside the body, T-Conv can always rewrite a body type `U'` that mentions X into `U'[T/X]`, which no longer does.

### Deciding equivalence: expand, then normalise

Because definitions are acyclic and each refers only to earlier names, we can remove them all. Define the expansion of a constructor under `Γ` by repeatedly replacing each defined variable by its definition, latest first. Two facts make this a decision procedure:

- **Elimination of definitions.** `Γ ⊢ T₁ ≡ T₂ :: K` holds iff `Γ⁻ ⊢ exp(T₁) ≡ exp(T₂) :: K`, where `Γ⁻` is `Γ` with definitions deleted and `exp` substitutes them away. (Proof idea: each δ-step becomes a reflexivity step after expansion; conversely the expanded judgement can be re-read in Γ because `X ≡ T` there.)
- **Normalisation.** The type level of Fω is a simply typed lambda calculus (kinds play the role of simple types), so βη-reduction on well-kinded constructors is strongly normalising and confluent. Two constructors are equivalent iff their βη-normal forms are identical up to renaming of bound variables.

So: expand definitions, normalise, compare syntactically.

**Cost.** Full expansion can blow up exponentially. With `X₁ = X₀ × X₀`, `X₂ = X₁ × X₁`, …, `Xₙ = Xₙ₋₁ × Xₙ₋₁`, the context has size O(n) but `exp(Xₙ)` contains 2ⁿ copies of `X₀`. Practical checkers therefore expand **lazily**: weak-head normalise only as much as needed, and first test whether the two sides are syntactically the same variable (`Xₙ` vs `Xₙ` succeeds immediately). When two *different* defined variables meet, expand the one defined **later** in the context: it may unfold to the earlier one, but never the other way round.

### Worked example 1: lazy expansion

Context `Γ = Y :: ★ = Int, Z :: ★ = Y → Y, W :: ★ = Int → Y`. Decide `Γ ⊢ Z ≡ W :: ★`.

```text
Z vs W           both defined, different; W is later -> expand W
Z vs Int → Y     Z is a defined variable, other side is an arrow -> expand Z
Y → Y vs Int → Y compare componentwise
  Y vs Int       expand Y -> Int vs Int    equal
  Y vs Y         same variable             equal
Result: Z ≡ W.
```

Check by full expansion: `exp(Z) = Int → Int` and `exp(W) = Int → Int`. Same normal form, so the answer is right.

## 9.3 Definitions in module interfaces

In ML-style modules (chapter 8), a signature can declare a type component either abstractly or **manifestly**:

```ocaml
module type ABSTRACT = sig type t  val zero : t  val succ : t -> t end
module type MANIFEST = sig type t = int  val zero : t  val succ : t -> t end
```

A signature with some manifest components is often called **translucent**: neither fully transparent (all definitions visible) nor fully opaque.

Key rules, stated informally:

- **Matching / signature subtyping.** A manifest specification `type t = T` is more informative than `type t`, so a structure matching `MANIFEST` also matches `ABSTRACT` (forgetting the equation). The converse fails. Components may also be dropped or reordered, and value types compared after using the equations in scope.
- **Sealing.** `M :> S` checks that `M` matches `S` and then lets clients see only `S`. Sealing with `ABSTRACT` hides `t = int`; sealing with `MANIFEST` exposes it.
- **Paths.** Clients name a module's type component by a path such as `M.t`. If the signature of `M` says `type t = int`, then `M.t ≡ int` is an available equation, exactly like a context definition `M.t :: ★ = int`.
- **Strengthening (selfification).** If a module *variable or path* `P` has signature `sig type t  ... end`, the checker may also give it `sig type t = P.t  ... end`. This records that "the t of P is P.t", so that two uses of the same path agree, and so that `module N = P` gives `N.t ≡ P.t`, not a fresh abstract type.
- **Sharing.** A constraint such as `S with type t = int` or `sharing type A.t = B.t` adds an equation to an otherwise abstract specification.

Modules are therefore a second place where type definitions live. Singleton kinds unify both treatments.

## 9.4 Singleton kinds

### Syntax and intended meaning

```text
Kinds  K ::= ★ | S(T) | ΠX::K₁.K₂ | ΣX::K₁.K₂
Constructors add:  ⟨T₁, T₂⟩ | π₁ T | π₂ T
```

- `S(T)` (T of kind ★) is the kind of types **equivalent to T**. A variable `X :: S(Int)` is an abstract-looking variable that the checker nevertheless knows to be `Int`. So the context entry `X :: ★ = T` is now just `X :: S(T)`; definitions need no special syntax.
- `ΠX::K₁.K₂` is a **dependent** function kind: the kind of the result may mention the argument. Ordinary `K₁ ⇒ K₂` is the special case where X does not occur in K₂.
- `ΣX::K₁.K₂` is a **dependent pair** kind, the kind of pairs whose second component's kind may mention the first. These model the static (type) part of modules with several type components.

Dependency only matters because of singletons: without `S(·)`, nothing inside a kind can mention a constructor, so `ΠX::K₁.K₂` would always collapse to `K₁ ⇒ K₂`.

Example: `ΠX::★.S(X → X)` is the kind of type operators F such that `F A ≡ A → A` for every A, so `λX::★. X → X` has it. `ΣX::★.S(List X)` is the kind of pairs `⟨A, List A⟩`.

### Rules for singletons

```text
  Γ ⊢ T :: ★
  ────────────── (Wf-S)          S(T) is a well-formed kind
  Γ ⊢ S(T) kind

  Γ ⊢ T :: ★
  ────────────── (K-S-Intro)     every type is in its own singleton
  Γ ⊢ T :: S(T)

  Γ ⊢ T₁ :: S(T₂)
  ───────────────────── (Q-S-Elim)   membership in S(T₂) means equivalence to T₂
  Γ ⊢ T₁ ≡ T₂ :: ★

  Γ ⊢ T₁ :: S(T)    Γ ⊢ T₂ :: S(T)
  ─────────────────────────────────── (Q-S)   any two members are equal at S(T)
  Γ ⊢ T₁ ≡ T₂ :: S(T)
```

Subkinding and subsumption:

```text
  Γ ⊢ T :: ★                      Γ ⊢ T₁ ≡ T₂ :: ★
  ────────────── (Sk-S-Star)       ─────────────────── (Sk-S-S)
  Γ ⊢ S(T) ≤ ★                    Γ ⊢ S(T₁) ≤ S(T₂)

  Γ ⊢ K₁' ≤ K₁     Γ, X::K₁' ⊢ K₂ ≤ K₂'
  ───────────────────────────────────────── (Sk-Pi)   contravariant domain, covariant codomain
  Γ ⊢ ΠX::K₁.K₂ ≤ ΠX::K₁'.K₂'

  Γ ⊢ K₁ ≤ K₁'     Γ, X::K₁ ⊢ K₂ ≤ K₂'
  ───────────────────────────────────────── (Sk-Sigma)  covariant in both
  Γ ⊢ ΣX::K₁.K₂ ≤ ΣX::K₁'.K₂'

  Γ ⊢ T :: K₁     Γ ⊢ K₁ ≤ K₂
  ──────────────────────────── (K-Sub)
  Γ ⊢ T :: K₂
```

`S(T) ≤ ★` is **forgetting a definition**: it is the kind-level counterpart of sealing a module with an abstract signature. The reverse, `★ ≤ S(T)`, never holds.

Extensionality rules for higher kinds (these replace η):

```text
  Γ, X::K₁ ⊢ T X ≡ U X :: K₂     Γ ⊢ T :: ΠX::K₁.K₂     Γ ⊢ U :: ΠX::K₁.K₂
  ──────────────────────────────────────────────────────────────────────────── (Q-Ext-Pi)
  Γ ⊢ T ≡ U :: ΠX::K₁.K₂

  Γ ⊢ π₁T ≡ π₁U :: K₁     Γ ⊢ π₂T ≡ π₂U :: K₂[π₁T/X]
  ───────────────────────────────────────────────────── (Q-Ext-Sigma)
  Γ ⊢ T ≡ U :: ΣX::K₁.K₂
```

There is a matching kinding rule that lets a constructor of a Π-kind be given a *more precise* Π-kind when all its applications have more precise kinds (if `T :: ΠX::K₁.K₂'` and `Γ, X::K₁ ⊢ T X :: K₂`, then `T :: ΠX::K₁.K₂`), and similarly for Σ via projections. This is what makes the next definition work.

### Higher-order singletons are definable

Only `S(T)` with T :: ★ is primitive. "The kind of constructors equivalent to T at kind K" is defined by recursion on K:

```text
S(T :: ★)            = S(T)
S(T :: S(U))         = S(T)
S(T :: ΠX::K₁.K₂)    = ΠX::K₁. S(T X :: K₂)
S(T :: ΣX::K₁.K₂)    = S(π₁T :: K₁) × S(π₂T :: K₂[π₁T/X])
```

(`K × K'` is Σ with no dependency.) Two properties justify the name:

- If `Γ ⊢ T :: K` then `Γ ⊢ T :: S(T :: K)` (T is in its own singleton).
- If `Γ ⊢ U :: S(T :: K)` then `Γ ⊢ U ≡ T :: K` (members are equal to T).

Example: `S((λX::★. X → X) :: ★ ⇒ ★) = ΠX::★. S((λX::★. X → X) X)`, which is the same kind as `ΠX::★.S(X → X)` because β-equivalent types give equivalent singletons.

### Consequence: equivalence depends on the kind

With singletons the question "are T and U equivalent?" has no answer until you say **at which kind**. Smaller kinds give more equations.

#### Worked example 2: same pair, two kinds

Let `F = λX::★. X` and `G = λX::★. Int`.

At kind `★ ⇒ ★`: by Q-Ext-Pi we would need `X::★ ⊢ F X ≡ G X :: ★`, i.e. `X ≡ Int` for an unknown X. That is false, so **F ≢ G at ★ ⇒ ★**.

At kind `ΠX::S(Int).★`: first, both F and G have this kind, because `★ ⇒ ★ ≤ ΠX::S(Int).★` by Sk-Pi (domain contravariance needs `S(Int) ≤ ★`, which is Sk-S-Star; codomains are both ★). Now apply Q-Ext-Pi:

```text
Γ, X::S(Int) ⊢ F X ≡ G X :: ★
  F X ≡ X      by β
  G X ≡ Int    by β
  X ≡ Int      by Q-S-Elim, since X :: S(Int)
So F X ≡ G X, hence  F ≡ G :: ΠX::S(Int).★
```

Check: the two functions agree on every argument the smaller kind allows (only Int and things equal to it), so they really are indistinguishable there.

This is why a "normalise each side and compare" algorithm cannot work directly: the normal forms `λX.X` and `λX.Int` differ, yet the constructors are equivalent at one kind. Equivalence is **context-sensitive** (it depends on singleton assumptions like `X :: S(Int)`) and **kind-sensitive**.

### Definitions as ordinary quantification

Since `X :: ★ = T` is just `X :: S(T)`, a local type definition is a polymorphic function applied to the defining type:

```text
let type X = T in e    ≈    (ΛX::S(T). e) [T]
```

The instantiation is well kinded because `T :: S(T)` (K-S-Intro). Inside e, `X ≡ T` by Q-S-Elim, which is exactly what T-LetType provided. Likewise, a polymorphic function of type `∀X::S(Int). X → X` can only be instantiated at types equivalent to Int.

## 9.5 Deciding equivalence with singletons: the kind-directed algorithm

The decision procedure (due to Stone and Harper) has the same shape as the type-directed equivalence algorithm for terms in chapter 6. It has three parts.

### Natural kinds and paths

A **path** is a variable applied to arguments and projected: `P ::= X | P T | π₁ P | π₂ P`. Its **natural kind** is computed from the context without using subsumption:

```text
natkind(X)      = Γ(X)
natkind(P T)    = K₂[T/X]       if natkind(P) = ΠX::K₁.K₂
natkind(π₁ P)   = K₁            if natkind(P) = ΣX::K₁.K₂
natkind(π₂ P)   = K₂[π₁P/X]     if natkind(P) = ΣX::K₁.K₂
```

The natural kind is the most precise kind the context directly gives a path.

### Weak-head normalisation

Weak-head reduction performs, at the head only:

- β: `(λX::K.T) U ↦ T[U/X]`, and `πᵢ⟨T₁,T₂⟩ ↦ Tᵢ`;
- **singleton expansion**: if P is a path whose natural kind is `S(T)`, then `P ↦ T`. (This replaces δ-unfolding of definitions.)

Repeat until neither applies. The result is a base type (`Int`, `T₁ → T₂`, `∀X::K.T`, …) or a path whose natural kind is not a singleton.

### Algorithmic equivalence `Γ ⊢ T ⇔ U :: K` (kind-directed)

```text
K = S(V):          succeed immediately (both are already known to be ≡ V)
K = ΠX::K₁.K₂:     check  Γ, X::K₁ ⊢ T X ⇔ U X :: K₂        (X fresh)
K = ΣX::K₁.K₂:     check  Γ ⊢ π₁T ⇔ π₁U :: K₁  and  Γ ⊢ π₂T ⇔ π₂U :: K₂[π₁T/X]
K = ★:             weak-head normalise T to T', U to U', then
                     Int vs Int                     succeed
                     T₁→T₂ vs U₁→U₂                 T₁ ⇔ U₁ :: ★ and T₂ ⇔ U₂ :: ★
                     ∀X::K.T₁ vs ∀X::K'.U₁          K, K' equivalent kinds and
                                                    Γ, X::K ⊢ T₁ ⇔ U₁ :: ★
                     path P vs path Q               Γ ⊢ P ↔ Q ↑ K'' for some K''
                     anything else                  fail
```

Structural path equivalence `Γ ⊢ P ↔ Q ↑ K` compares two weak-head-normal paths spine by spine and returns their (natural) kind:

```text
X ↔ X ↑ Γ(X)
P₁ T₁ ↔ P₂ T₂ ↑ K₂[T₁/X]     if P₁ ↔ P₂ ↑ ΠX::K₁.K₂ and T₁ ⇔ T₂ :: K₁
π₁P₁ ↔ π₁P₂ ↑ K₁             if P₁ ↔ P₂ ↑ ΣX::K₁.K₂
π₂P₁ ↔ π₂P₂ ↑ K₂[π₁P₁/X]     if P₁ ↔ P₂ ↑ ΣX::K₁.K₂
```

Notice the two modes: ⇔ is driven by the **kind** (it eta-expands at Π and Σ, and stops at singletons), while ↔ is driven by the **structure** of paths (and the arguments are compared at the kinds the path's natural kind dictates).

### Why it is correct

- **Soundness**: every algorithmic step corresponds to a declarative rule (Q-Ext-Pi, Q-Ext-Sigma, Q-S, β, Q-S-Elim, congruence). So if the algorithm says yes, the declarative judgement is derivable.
- **Completeness and termination**: proved with a Kripke-style logical relation indexed by kinds (the technique of chapter 6). One shows every well-formed constructor is related to itself by the relation, and that related constructors are algorithmically equivalent. The proof also yields that the algorithm is symmetric and transitive, which is not obvious from the rules because of the kind `K₂[π₁T/X]` chosen in the Σ case and the asymmetric reading of natural kinds.
- **Consequence**: definitional equivalence, and hence type checking for the whole calculus, is decidable.

Kind checking also needs **subkinding** to be decided: `S(T) ≤ S(U)` reduces to `T ⇔ U :: ★`; `S(T) ≤ ★` always; `★ ≤ S(T)` never; Π and Σ by the variance rules.

#### Worked example 3: running the algorithm

Context `Γ = Y :: S(Int), F :: ΠX::★.S(X → Y)`. Decide `Γ ⊢ F Bool ⇔ Bool → Int :: ★`.

```text
kind is ★ -> weak-head normalise both sides
  F Bool is a path; natkind(F Bool) = S(X → Y)[Bool/X] = S(Bool → Y)
  singleton expansion: F Bool ↦ Bool → Y      (head is now an arrow, stop)
  Bool → Int is already in weak-head normal form
compare arrows at ★:
  Bool ⇔ Bool :: ★      both base, equal
  Y ⇔ Int :: ★          whnf(Y): natkind(Y) = S(Int), so Y ↦ Int;  Int vs Int, equal
Result: equivalent.
```

Check against the declarative rules: `F Bool :: S(Bool → Y)` by application, so `F Bool ≡ Bool → Y` (Q-S-Elim), and `Y ≡ Int` (Q-S-Elim), so `F Bool ≡ Bool → Int` by congruence. Same answer.

#### Worked example 4: extensionality inside the algorithm

Decide `· ⊢ λX::★.X ⇔ λX::★.Int :: ΠX::S(Int).★` (worked example 2, now mechanically).

```text
kind is Π -> add X::S(Int) and compare applications at ★
  (λX.X) X   whnf by β: X;  natkind(X) = S(Int) so X ↦ Int
  (λX.Int) X whnf by β: Int
  Int vs Int equal
Result: equivalent at ΠX::S(Int).★
```

At kind `★ ⇒ ★` the same steps give `X` (natural kind ★, no expansion) versus `Int`: a path against a base type, so the algorithm fails, as it should.

## 9.6 Connection to module type components

Singleton and dependent kinds give a precise account of the type part of ML modules (the **phase-splitting** view: a module splits into a static constructor part and a dynamic term part; see chapter 8 for the phase distinction).

### Signatures as kinds

Translate each type specification of a signature into a kind for its static part:

```text
sig type t                    ↦   ★
sig type t = int              ↦   S(Int)
sig type t  type u = t list   ↦   ΣX::★. S(List X)
sig type t = int  type u      ↦   ΣX::S(Int). ★      (equivalently S(Int) × ★)
```

Then module concepts become kind concepts:

| Module concept | Kind-level counterpart |
|---|---|
| Manifest component `type t = T` | singleton `S(T)` |
| Signature subtyping (forget an equation) | subkinding `S(T) ≤ ★` |
| Path `M.t` | projection `π₁ M_static` |
| Strengthening `P : sig type t = P.t ... end` | `P :: S(P :: K)` (higher-order singleton) |
| `with type t = T` / sharing | replace a ★ by `S(T)`, or `S(B.t)` |
| Functor signature whose result type depends on the argument | dependent `Π` kind |
| Applicative functor equation `F(A).t ≡ F(B).t` when `A.t ≡ B.t` | congruence of application |

**Strengthening is a higher-order singleton.** If `P :: ΣX::★.★` (a module with two abstract types) then `S(P :: ΣX::★.★) = S(π₁P) × S(π₂P)`, i.e. "a module whose t is P.t and whose u is P.u". This is why `module N = P` should make `N.t ≡ P.t`: N's static part is given kind `S(P :: K)`.

**Functors.** The ML functor

```ocaml
module MkList (X : sig type t end) : sig type t = X.t list end = ...
```

has static part of kind `ΠX::★. S(List X)`. Applying it to a module A gives `MkList(A).t ≡ List A.t` by the application rule and Q-S-Elim, which is the transparency a client expects. A generative functor, by contrast, would declare the result kind as ★ (abstract), so each application's type is unknown.

#### Worked example 5: does this client type-check?

```ocaml
module type S = sig type t  type u = t * t  val mk : t -> u end
module M : S = struct type t = int  type u = int * int  let mk x = (x, x) end
let f (p : M.t * M.t) = p
let g (x : M.t) = f (M.mk x)
let h = M.mk 3
```

Static part of S: `ΣX::★. S(X × X)`. For M (a path), strengthening gives `M.t :: S(M.t)` and `M.u :: S(M.t × M.t)`.

- `g`: `M.mk x : M.u`, and `M.u ≡ M.t × M.t` (Q-S-Elim), so `f` accepts it. **Type-checks.**
- `h`: needs `3 : M.t`, i.e. `Int ≡ M.t`. The only known fact is `M.t :: ★` (sealing forgot `t = int`). Weak-head normalisation of `M.t` makes no progress (natural kind is not a singleton), so `M.t` vs `Int` fails. **Rejected**, exactly as abstraction intends.

## Common mistakes and exam traps

- **Treating a definition as a conversion.** `type t = int` adds `t ≡ int`; it neither creates a new type nor inserts runtime code.
- **Forgetting the kind in an equivalence question.** With singletons, "is λX.X ≡ λX.Int?" is ill-posed; it is false at `★ ⇒ ★` and true at `ΠX::S(Int).★`.
- **Getting Π-variance backwards.** The domain is contravariant: `★ ⇒ ★ ≤ ΠX::S(Int).★` because `S(Int) ≤ ★`. A function that accepts every type can be used where one accepting only Int is required, not vice versa.
- **Thinking `★ ≤ S(T)`.** Subkinding only forgets information. An abstract type cannot be promoted to a known one.
- **Normalise-and-compare with singletons.** Fails because equivalence needs η-expansion and singleton expansion that depend on the kind and context. Use the kind-directed algorithm.
- **Expanding definitions eagerly.** Correct but can be exponential; compare variable names first and expand the later definition.
- **Losing strengthening.** Without selfification, `module N = P` would make `N.t` a fresh abstract type, breaking code that mixes N and P.
- **Scope escape in `let type`.** The result type must be well formed outside the definition; use T-Conv to substitute the definition first.
- **Confusing abstract specification with nominal generativity.** An abstract `type t` hides an equation that may exist; a datatype is a new type with no equation to anything.

## Cheat sheet

```text
Definitions in context     X::K=T ∈ Γ  ⇒  Γ ⊢ X ≡ T :: K   (δ)
Decide (no singletons)     expand definitions (lazily, later-first) + βη-normalise + compare

Singletons                 T :: ★ ⇒ T :: S(T)          T :: S(U) ⇒ T ≡ U :: ★
Subkinding                 S(T) ≤ ★ ;  S(T) ≤ S(U) iff T ≡ U ;  Π: contra/co ;  Σ: co/co
Definitions as singletons  X::★=T  ≈  X::S(T);   let type X = T in e ≈ (ΛX::S(T).e)[T]
Higher-order singletons    S(T::★)=S(T)   S(T::ΠX::K₁.K₂)=ΠX::K₁.S(T X::K₂)
                           S(T::ΣX::K₁.K₂)=S(π₁T::K₁) × S(π₂T::K₂[π₁T/X])
Extensionality             equal at Π iff equal on a fresh argument; at Σ iff projections equal

Algorithm (kind-directed)  S(V): yes | Π: apply to fresh X | Σ: project | ★: whnf, compare heads
whnf                       β at head + (path with natural kind S(T) ↦ T)
Paths                      compare spines; arguments compared at domain kinds of natural kind
Correctness                sound (each step derivable); complete + terminating via Kripke logical relation

Modules                    manifest = S(T); abstract = ★; signature with several types = Σ;
                           functor result depending on argument = Π; strengthening = S(P::K)
```

## Practice problems

**1. (Recall.)** Give the context entry and the singleton-kind encoding for the local definition `let type Pair = Int × Int in e`, and state which rule makes `Pair ≡ Int × Int` available inside e.

**Solution.** Context entry `Pair :: ★ = Int × Int`, with rule Q-Def (δ). With singletons, `Pair :: S(Int × Int)` and the equation comes from Q-S-Elim. As a term, `(ΛPair::S(Int × Int). e) [Int × Int]`, well kinded because `Int × Int :: S(Int × Int)` by K-S-Intro.

**2. (Subkinding.)** For each pair, say whether the first kind is a subkind of the second, with a reason.
(a) `S(Int)` vs `★`. (b) `★` vs `S(Int)`. (c) `ΠX::★.S(X)` vs `★ ⇒ ★`. (d) `ΠX::S(Int).★` vs `★ ⇒ ★`. (e) `ΣX::S(Int).S(X → X)` vs `ΣX::★.★`.

**Solution.** (a) Yes, Sk-S-Star. (b) No; subkinding never adds an equation. (c) Yes: domains equal; codomain `S(X) ≤ ★`. (d) No: Π is contravariant in the domain, so we would need `★ ≤ S(Int)`, which is false. (e) Yes: Σ is covariant in both components, `S(Int) ≤ ★` and `S(X → X) ≤ ★`.

**3. (Computing higher-order singletons.)** Compute `S(T :: K)` for `T = λX::★. List X` and `K = ★ ⇒ ★`, simplifying with β. Then compute `S(P :: ΣX::★.(★ ⇒ ★))` for a variable P.

**Solution.** `S(T :: ΠX::★.★) = ΠX::★. S(T X :: ★) = ΠX::★. S((λX::★.List X) X)`, which equals `ΠX::★.S(List X)` because `(λX::★.List X) X ≡ List X` and equivalent types give equivalent singletons (Sk-S-S in both directions). For the pair: `S(π₁P :: ★) × S(π₂P :: ★ ⇒ ★) = S(π₁P) × ΠY::★.S((π₂P) Y)`.

**4. (Kind-dependent equivalence.)** Let `F = λX::★. X → X` and `G = λX::★. Bool → X`. Are they equivalent at `★ ⇒ ★`? At `ΠX::S(Bool).★`? Show the algorithm's steps.

**Solution.** At `★ ⇒ ★`: add `X::★`, compare `X → X` vs `Bool → X` at ★: arrows, so compare `X ⇔ Bool`. whnf(X) = X (natural kind ★, no expansion); a path against a base type fails. **Not equivalent.** At `ΠX::S(Bool).★` (both have this kind by Sk-Pi since `S(Bool) ≤ ★`): add `X::S(Bool)`, compare `X → X` vs `Bool → X`: first components `X ⇔ Bool`: whnf(X) = Bool (natural kind S(Bool)), Bool vs Bool equal; second components `X ⇔ X` equal. **Equivalent.**

**5. (Running the algorithm with paths.)** Context `Γ = Y :: ★, G :: ΠX::★.S(X × Y), H :: ★ ⇒ ★`. Decide (a) `G Int ⇔ Int × Y :: ★`, (b) `H (G Int) ⇔ H (Int × Y) :: ★`, (c) `H Int ⇔ H Y :: ★`.

**Solution.** (a) natkind(G Int) = S(Int × Y), so G Int ↦ Int × Y; compare products componentwise: Int ⇔ Int, Y ⇔ Y (same variable, kind ★). **Yes.** (b) Both sides are paths with head H (natural kind ★ ⇒ ★, not a singleton, so no expansion). Structural comparison: H ↔ H ↑ ΠX::★.★, then compare arguments at the domain kind ★: `G Int ⇔ Int × Y :: ★`, which is (a). **Yes**, at kind ★. (c) Paths H Int and H Y: arguments `Int ⇔ Y :: ★`, where whnf(Y) = Y is a path with natural kind ★: base type vs path, **No**.

**6. (Lazy expansion cost.)** With `X₀ :: ★`, and `Xᵢ :: ★ = Xᵢ₋₁ × Xᵢ₋₁` for i = 1..n, how many occurrences of `X₀` does the full expansion of `Xₙ` contain? How much work does a lazy checker need for `Xₙ ≡ Xₙ`, and for `Xₙ ≡ Xₙ₋₁ × Xₙ₋₁`?

**Solution.** Each level doubles the count, so `2ⁿ` occurrences. `Xₙ ≡ Xₙ`: one step (same variable, reflexivity). `Xₙ ≡ Xₙ₋₁ × Xₙ₋₁`: expand `Xₙ` once (it is a variable facing a product) to `Xₙ₋₁ × Xₙ₋₁`, then compare components, each the same variable: constant work, versus exponential for eager expansion.

**7. (Modules.)** Given

```ocaml
module type ORD = sig type t  val le : t -> t -> bool end
module IntOrd : ORD with type t = int = struct type t = int let le = (<=) end
module Set (O : ORD) : sig type elt = O.t  type set  val add : elt -> set -> set end = ...
module S1 = Set(IntOrd)
```

(a) Give the static kind of `ORD with type t = int`. (b) Give the static kind of `Set`'s result as a function of its argument. (c) Does `S1.add 3` type-check? (d) Is `S1.set ≡ int list` known to clients?

**Solution.** (a) `S(Int)`. (b) `ΠO::★. (S(O) × ★)`: elt is manifest (equal to the argument's t), set is abstract. (c) Yes: `S1.elt ≡ IntOrd.t` (from the singleton for elt applied to IntOrd), and `IntOrd.t ≡ Int` (its signature's singleton), so `3 : S1.elt`. The argument is acceptable because `S(Int) ≤ ★`. (d) No: `set` has kind ★ in the result kind, so no equation for it is exported, whatever the implementation does.

**8. (Check yourself, from the original note.)** Can a client assume `N.t` is interchangeable with `Int` after reading an implementation instead of its opaque signature?

**Solution.** No. The client's context gives `N.t` only the kind recorded in the signature (★ if opaque). Equivalence uses only equations in the context, so `N.t ⇔ Int :: ★` fails at the path-versus-base step, regardless of what a human knows about the implementation.

## Paired lab

Separate visible aliases from opaque type stamps. The lab's `canonical` function is the "expand definitions" step of §9.2 (including rejection of cyclic definitions, which well-formed contexts rule out). These labs are small, original models, not full implementations of the chapter calculi.

- [Python source](../examples/python/09-type-definitions.py)
- [Rust source](../examples/rust/09-type-definitions.rs)
