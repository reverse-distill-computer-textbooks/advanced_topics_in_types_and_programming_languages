# 10. The Essence of ML Type Inference

Original study notes keyed to the chapter by François Pottier and Didier Rémy. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

Notation: `t` is a term, `T` a type, `α, β, γ` type variables, `σ` a type scheme, `Γ` a typing environment, `C` a constraint, `ftv(·)` free type variables, `ᾱ` a list of variables, `⊩` constraint entailment. Section numbers below are this guide's own, not the book's. Where a rule is given "in a standard presentation", the book's exact formulation may differ in inessential details.

## Learning outcomes

After working through this note you should be able to:

- State the Damas–Milner (Hindley–Milner) type system, explain let-polymorphism and generalisation, and say exactly which type variables may be generalised and why.
- Explain why unrestricted generalisation is unsound with mutable references and how the value restriction (and its relaxed variant) fixes it.
- Write the constraint language (equations, `∃`, `let`, instance constraints `x ⪯ T`), the HM(X) typing rules, and the constraint generation function `⟦t : T⟧` for every construct.
- Solve unification constraints by rewriting (multi-equations, decomposition, clash, occurs check) and explain the union-find implementation and level-based generalisation.
- State soundness/completeness of constraint generation, principal types, solver correctness and type soundness, and say which theorem answers which question.
- Extend inference with algebraic data types, recursive types and extensible records with rows, including row unification.

## 10.1 ML-the-calculus

The core language is the untyped lambda calculus with `let` and constants:

```text
t ::= x | c | λx.t | t₁ t₂ | let x = t₁ in t₂
v ::= λx.t | c v₁ … vₖ   (partial applications of constructors/primitives, up to arity)
```

Evaluation is call-by-value: `(λx.t) v → t[v/x]`, `let x = v in t → t[v/x]`, plus δ-rules for constants (e.g. `+ 1 2 → 3`). When references are added, constants `ref`, `!`, `:=` act on a store of locations `ℓ`.

Types and schemes (with type constructors F such as `→`, `Int`, `List`, `×`):

```text
T ::= α | F T₁ … Tₙ          e.g. α → Int,  List (α × β)
σ ::= ∀ᾱ.T                    a type scheme (quantifiers only at the outside)
```

`let` is the only place polymorphism is introduced; λ-bound variables are always monomorphic. That restriction ("rank-1" or "prenex" polymorphism) is what makes complete inference possible: full System F type inference is undecidable.

## 10.2 The Damas–Milner type system

A scheme `∀ᾱ.T` has **instances** `T[T̄/ᾱ]` (substitute any types for the quantified variables). Generalisation of T in Γ quantifies everything not free in the environment:

```text
gen(Γ, T) = ∀ᾱ.T    where ᾱ = ftv(T) \ ftv(Γ)
```

### Declarative rules

```text
  Γ(x) = σ                       Γ ⊢ t : ∀ᾱ.T
  ─────────── (DM-Var)           ──────────────────── (DM-Inst)
  Γ ⊢ x : σ                      Γ ⊢ t : T[T̄/ᾱ]

  Γ ⊢ t : T     ᾱ ∩ ftv(Γ) = ∅
  ───────────────────────────── (DM-Gen)
  Γ ⊢ t : ∀ᾱ.T

  Γ, x:T₁ ⊢ t : T₂                     Γ ⊢ t₁ : T₁ → T₂    Γ ⊢ t₂ : T₁
  ───────────────────── (DM-Abs)       ─────────────────────────────── (DM-App)
  Γ ⊢ λx.t : T₁ → T₂                   Γ ⊢ t₁ t₂ : T₂

  Γ ⊢ t₁ : σ     Γ, x:σ ⊢ t₂ : T
  ─────────────────────────────── (DM-Let)
  Γ ⊢ let x = t₁ in t₂ : T
```

Constants get closed schemes from an initial environment, e.g. `+ : Int → Int → Int`, `ref : ∀α. α → Ref α`, `Nil : ∀α. List α`.

### Why the side condition on DM-Gen

If α is free in Γ, some λ-bound variable has a type mentioning α, and α stands for one fixed (unknown) type throughout that function body. Quantifying it would claim the expression works for *every* α, which is false. Example: in `λx. let y = x in (y 1, y true)`, `x : α` is in Γ, so `y : α` cannot become `∀α.α`. Then `y 1` forces `α = Int → β` and `y true` forces `α = Bool → γ`, a clash. The program is rejected, correctly: it would apply the same unknown function to both an Int and a Bool.

### Syntax-directed version (the one algorithms follow)

Merge Inst into Var and Gen into Let:

```text
  Γ(x) = ∀ᾱ.T
  ───────────────────── (Var')        instantiate with fresh/any types at every use
  Γ ⊢ x : T[T̄/ᾱ]

  Γ ⊢ t₁ : T₁     Γ, x : gen(Γ, T₁) ⊢ t₂ : T₂
  ────────────────────────────────────────────── (Let')
  Γ ⊢ let x = t₁ in t₂ : T₂
```

The two systems derive the same judgements of the form `Γ ⊢ t : T`.

### Worked example 1: a Damas–Milner derivation

Infer `let id = λx.x in (id 1, id true)` with `(·,·) : ∀αβ. α → β → α × β`.

```text
1. Γ₀ = {}.  x : α ⊢ x : α                     (Var')
2. ⊢ λx.x : α → α                               (Abs)
3. gen({}, α → α) = ∀α. α → α                   (α not free in the empty Γ)
4. Γ₁ = id : ∀α. α → α
5. Γ₁ ⊢ id : Int → Int                          (Var', α := Int)
   Γ₁ ⊢ id 1 : Int                              (App)
6. Γ₁ ⊢ id : Bool → Bool                        (Var', α := Bool, a separate instance)
   Γ₁ ⊢ id true : Bool                          (App)
7. Γ₁ ⊢ (id 1, id true) : Int × Bool            (App twice, pair at α := Int, β := Bool)
8. ⊢ let id = λx.x in (id 1, id true) : Int × Bool   (Let')
```

Contrast `λid. (id 1, id true)`: id is λ-bound, so `id : α` is monomorphic and both uses must agree, giving `α = Int → β = Bool → γ`, a clash on `Int` vs `Bool`. Rejected.

### Principal types and Algorithm W

**Theorem (principal types, Damas–Milner).** If `Γ ⊢ t : T` for some T, there is a scheme σ such that `Γ ⊢ t : σ` and every type T' with `Γ ⊢ t : T'` is an instance of σ (relative to Γ). An algorithm computes σ or reports failure.

Algorithm W (Damas and Milner) computes it by walking the term, generating fresh variables and composing most general unifiers as it goes; Milner's Algorithm J does the same with an imperative, mutable substitution (the union-find approach of §10.6). The constraint-based approach below separates *what* must hold (generation) from *how* to find it (solving), which makes the metatheory and extensions cleaner.

## 10.3 The value restriction

### The problem

With references, `ref : ∀α. α → Ref α`, `! : ∀α. Ref α → α`, `:= : ∀α. Ref α → α → Unit`. Consider:

```ocaml
let r = ref [] in        (* ref [] : Ref (List α) ; generalise?  r : ∀α. Ref (List α) *)
r := [1];                (* instance α := Int  : store a list of Ints           *)
not (List.hd !r)         (* instance α := Bool : read it back as a list of Bools *)
```

If `r` were generalised, both lines type-check, but at run time `not` is applied to the integer 1: a crash. Damas–Milner's Let rule is sound for a pure language because `let x = t₁ in t₂` behaves like `t₂[t₁/x]`, where each copy of `t₁` is evaluated separately. With effects, `t₁` is evaluated **once** and the single cell it allocates is shared by all uses, so different instances interfere.

### The fix

**Value restriction (Wright; used by SML '97 and OCaml):** in `let x = t₁ in t₂`, generalise the type of `t₁` only if `t₁` is a syntactic **value** (non-expansive: a variable, constant, λ-abstraction, constructor applied to values, …). Otherwise give x a monomorphic type; its free variables are "weak" (OCaml prints `'_weak1`) and get fixed by the first use.

```text
  Γ ⊢ t₁ : T₁    Γ, x : σ ⊢ t₂ : T₂    σ = gen(Γ, T₁) if t₁ is a value, σ = T₁ otherwise
  ──────────────────────────────────────────────────────────────────────────────────────── (Let-VR)
  Γ ⊢ let x = t₁ in t₂ : T₂
```

A λ-abstraction is safe to generalise because evaluating it allocates nothing; any cell is created afresh at each *call*.

Cost: some pure programs lose polymorphism. `let f = List.map (fun x -> x)` is an application, so `f : '_a list -> '_a list`. The standard fix is **η-expansion**: `let f = fun l -> List.map (fun x -> x) l` is a value and gets `∀α. List α → List α`.

**Relaxed value restriction (Garrigue, used in OCaml):** even for a non-value, generalise type variables that occur only in **covariant** positions of T₁ (not to the left of an arrow, not under an invariant constructor like `Ref`). Such a variable cannot describe the contents of any cell the expression allocated. So `let l = (fun x -> x) []` gets `∀α. List α`, while `let r = ref []` still gets a weak `Ref (List '_a)` because `Ref` is invariant.

## 10.4 Constraints

The key move of the chapter: reduce "is t well typed?" to "is this constraint satisfiable?". In a standard presentation:

```text
C ::= true | false
    | T₁ = T₂                    equation (more generally a predicate P T̄, e.g. T₁ ≤ T₂)
    | C₁ ∧ C₂
    | ∃ᾱ.C                       existential: "there are types ᾱ such that C"
    | x ⪯ T                      instance: "T is an instance of the scheme of x"
    | let x : σ in C             binds x to a scheme inside C

σ ::= ∀ᾱ[C].T                    constrained scheme: T for any ᾱ satisfying C
```

`∀ᾱ.T` is the special case `∀ᾱ[true].T`.

**Meaning.** A ground assignment φ maps type variables to ground types. `φ ⊢ T₁ = T₂` iff `φ(T₁)` and `φ(T₂)` are the same tree. `∧` and `∃` are as in logic. The instance constraint and `let` are explained by expansion:

```text
(∀ᾱ[C].T) ⪯ T'        stands for   ∃ᾱ.(C ∧ T = T')         (ᾱ fresh)
let x : σ in C'        is equivalent to   ∃σ ∧ C'[σ/x]
∃(∀ᾱ[C].T)            stands for   ∃ᾱ.C                    ("σ has at least one instance")
```

So `x ⪯ T` inside `let x : ∀α[C₁].α in C₂` means "take a fresh copy of C₁ and α, and require that α equals T". The `∃σ` conjunct makes sure the bound expression's constraint is checked even if x is never used, so `let x = (1 2) in 3` is still rejected.

**Entailment** `C₁ ⊩ C₂`: every φ satisfying C₁ satisfies C₂. **Equivalence** `C₁ ≡ C₂`: entailment both ways. Useful laws:

```text
∃α.(α = T ∧ C) ≡ C[T/α]          if α ∉ ftv(T)              (eliminate a solved variable)
∃α.C ≡ C                          if α ∉ ftv(C)
(∃α.C₁) ∧ C₂ ≡ ∃α.(C₁ ∧ C₂)       if α ∉ ftv(C₂)              (scope extrusion)
let x : ∀ᾱ[C₁].T in C₂ ≡ C₂       if x is not used in C₂ and ∃ᾱ.C₁ ≡ true
```

Why `let` in constraints, and not just a bag of equations? Because polymorphism needs each use of x to get its *own copy* of x's constraint. Substituting copies everywhere is correct but can blow up the constraint exponentially; `let` keeps the constraint linear in the size of the program and lets the solver simplify the shared constraint once, then copy only its small solved form.

## 10.5 HM(X): the typing rules

HM(X) is a family of type systems parameterised by a constraint domain X (which predicates exist and what they mean). With equality only, `HM(=)` is Damas–Milner; with subtyping `≤`, it gives structural subtyping; with row equations, extensible records. Judgements have the form `C, Γ ⊢ t : σ`, read "under any assignment satisfying C, t has scheme σ in Γ". A standard set of rules:

```text
  Γ(x) = σ      C ⊩ ∃σ                       C, (Γ, z:T) ⊢ t : T'
  ───────────────────── (Var)                 ───────────────────────── (Abs)
  C, Γ ⊢ x : σ                                C, Γ ⊢ λz.t : T → T'

  C, Γ ⊢ t₁ : T → T'     C, Γ ⊢ t₂ : T        C, Γ ⊢ t₁ : σ     C, (Γ, z:σ) ⊢ t₂ : T
  ───────────────────────────────── (App)     ──────────────────────────────────── (Let)
  C, Γ ⊢ t₁ t₂ : T'                           C, Γ ⊢ let z = t₁ in t₂ : T

  C ∧ D, Γ ⊢ t : T     ᾱ ∩ ftv(C, Γ) = ∅      C, Γ ⊢ t : ∀ᾱ[D].T
  ──────────────────────────────── (Gen)      ─────────────────────── (Inst)
  C ∧ ∃ᾱ.D, Γ ⊢ t : ∀ᾱ[D].T                   C ∧ D, Γ ⊢ t : T

  C, Γ ⊢ t : T     C ⊩ T ≤ T'                 C, Γ ⊢ t : σ     ᾱ ∩ ftv(Γ, σ) = ∅
  ───────────────────────── (Sub)             ──────────────────────────────── (Exists)
  C, Γ ⊢ t : T'                               ∃ᾱ.C, Γ ⊢ t : σ
```

- **Gen** moves the part D of the constraint that talks only about the generalised variables ᾱ into the scheme; what remains outside is only that D is satisfiable for some ᾱ.
- **Inst** pays for using a scheme by adding its constraint (with ᾱ renamed as needed).
- **Sub** is where the domain X enters; in HM(=), `≤` is just `=` and Sub is trivial.
- **Exists** hides auxiliary variables that appear in neither Γ nor the result.

Requirements on X for the theory to go through: the constraint logic must interpret `=` as a congruence on types, support `∃`, and (for principal types and an algorithm) have a decidable satisfiability check that computes solved forms. Swapping X is not free: each domain needs its own solver and its own soundness argument for the constants.

## 10.6 Constraint generation

`⟦t : T⟧` is a constraint that holds exactly when t has type T. It is defined by structural recursion; all introduced variables are fresh.

```text
⟦x : T⟧              = x ⪯ T
⟦c : T⟧              = c ⪯ T                      (c's scheme comes from the initial env)
⟦λz.t : T⟧           = ∃α₁α₂.( let z : α₁ in ⟦t : α₂⟧  ∧  α₁ → α₂ ≤ T )
⟦t₁ t₂ : T⟧          = ∃α.( ⟦t₁ : α → T⟧ ∧ ⟦t₂ : α⟧ )
⟦let z = t₁ in t₂ : T⟧ = let z : ∀α[⟦t₁ : α⟧].α in ⟦t₂ : T⟧
```

(In HM(=), read `≤` as `=`. A λ-bound z gets the monomorphic scheme `α₁`, i.e. `∀∅[true].α₁`; then `z ⪯ T` simplifies to `α₁ = T`.)

Properties:

- **Size.** `⟦t : T⟧` is linear in the size of t: every construct contributes a constant amount, and `let` does not duplicate `⟦t₁ : α⟧`.
- **Soundness and completeness of generation.** For every Γ, C, t, T: `C, Γ ⊢ t : T` holds iff `C ⊩ let Γ in ⟦t : T⟧`. In particular, for a closed program, t is well typed iff `∃α.⟦t : α⟧` is satisfiable (with the initial environment bound by `let`).
- **Principal scheme.** If t is well typed, `∀α[⟦t : α⟧].α` is a principal scheme: any typing of t is an instance of it. Solving `⟦t : α⟧` to a solved form and reading off α's value gives the familiar Damas–Milner principal type.
- **Error locations.** Generated constraints can carry the source position of the subterm they came from; when solving reaches `false`, the failing equation points back to code (the original note's tip about source ranges).

### Worked example 2: generation and solving for `λf.λx. f (f x)`

Generate `⟦λf.λx.f (f x) : α₀⟧`:

```text
∃α₁α₂.( let f:α₁ in
          ∃α₃α₄.( let x:α₃ in
                    ∃α₅.( f ⪯ α₅ → α₄  ∧  ∃α₆.( f ⪯ α₆ → α₅  ∧  x ⪯ α₆ ) )
                  ∧ α₃ → α₄ = α₂ )
        ∧ α₁ → α₂ = α₀ )
```

Since f and x are λ-bound (monomorphic), `f ⪯ T` becomes `α₁ = T` and `x ⪯ T` becomes `α₃ = T`. Floating the ∃'s out (all names are fresh):

```text
∃α₁…α₆. ( α₁ = α₅ → α₄  ∧  α₁ = α₆ → α₅  ∧  α₃ = α₆  ∧  α₃ → α₄ = α₂  ∧  α₁ → α₂ = α₀ )
```

Solve:

```text
Fuse the two equations on α₁:      α₁ = α₅ → α₄ = α₆ → α₅
Decompose (both are arrows):        α₅ = α₆   and   α₄ = α₅
So α₄ = α₅ = α₆, and α₃ = α₆:       all four are one class; call it γ
Then  α₁ = γ → γ,  α₂ = α₃ → α₄ = γ → γ,  α₀ = α₁ → α₂ = (γ → γ) → γ → γ
```

No clash and no cycle, so the constraint is satisfiable. Principal type: `∀γ. (γ → γ) → γ → γ`. Check: f is applied to x and then to its own result, so f's argument and result types must coincide, and x has that type too.

### Worked example 3: let-polymorphism inside the constraint

`⟦let id = λx.x in id id : α₀⟧ = let id : ∀β[⟦λx.x : β⟧].β in ⟦id id : α₀⟧`.

```text
⟦λx.x : β⟧ = ∃γ₁γ₂.(let x:γ₁ in x ⪯ γ₂ ∧ γ₁ → γ₂ = β)
           ≡ ∃γ₁γ₂.(γ₁ = γ₂ ∧ γ₁ → γ₂ = β)
           ≡ ∃γ.(β = γ → γ)
So id's scheme is ∀β[∃γ. β = γ → γ].β, which is equivalent to ∀γ. γ → γ.

⟦id id : α₀⟧ = ∃α₁.( id ⪯ α₁ → α₀  ∧  id ⪯ α₁ )
  id ⪯ α₁ → α₀  ≡  ∃γ'.(α₁ → α₀ = γ' → γ')   ≡  α₁ = α₀            (first copy)
  id ⪯ α₁       ≡  ∃γ''.(α₁ = γ'' → γ'')                             (second, independent copy)
Together:  α₀ = α₁ = γ'' → γ''.
```

Result type `γ'' → γ''`, so `let id = λx.x in id id : ∀γ. γ → γ`. The two uses got **independent** copies γ' and γ'' of id's variable; with a single shared γ we would need `γ = γ → γ`, an occurs-check failure, which is exactly what happens for `λid. id id`.

## 10.7 Solving constraints

### Unification as constraint rewriting

A **multi-equation** `T₁ = T₂ = … = Tₙ` asserts all members equal; it generalises an equation and is what a union-find class represents. A **unification problem** `U` is built from true, false, multi-equations, `∧` and `∃`. A standard set of rewriting rules (each rewrites a constraint to an equivalent one):

```text
(Fuse)      α = ε₁  ∧  α = ε₂                       →  α = ε₁ = ε₂
(Stutter)   α = α = ε                                →  α = ε
(Decompose) F T₁…Tₙ = F T₁'…Tₙ' = ε                  →  F T₁…Tₙ = ε  ∧  T₁ = T₁' ∧ … ∧ Tₙ = Tₙ'
(Clash)     F T̄ = G T̄' = ε          with F ≠ G       →  false
(Name)      F(…, T, …) = ε          T not a variable →  ∃β.( F(…, β, …) = ε  ∧  β = T )
(Trivial)   T                       (one member)     →  true
(Cycle)     U where some α is required to equal a term
            strictly containing α (occurs check)     →  false
(False)     false ∧ U  or  ∃ᾱ.false                  →  false
(Extrude)   (∃ᾱ.U₁) ∧ U₂            ᾱ ∉ ftv(U₂)      →  ∃ᾱ.(U₁ ∧ U₂)
```

**Solved form:** `∃ᾱ.(ε₁ ∧ … ∧ εₖ)` where each multi-equation contains at most one non-variable term, no variable appears in two multi-equations, and the "α is defined in terms of β" relation is acyclic. A solved form is satisfiable, and orienting each multi-equation (every variable := the non-variable member) gives a **most general unifier**.

**Solver theorem.** Rewriting terminates (Name only introduces variables for existing subterms; Decompose shrinks terms), every rule preserves meaning, and every normal form is either `false` or a solved form. Hence unification is decidable and yields most general unifiers.

### Worked example 4: unification by rewriting

Solve `α → β = γ → (γ → Int)  ∧  β = Bool → δ`.

```text
Decompose arrows:    α = γ  ∧  β = γ → Int  ∧  β = Bool → δ
Fuse on β:           β = γ → Int = Bool → δ
Decompose:           β = γ → Int  ∧  γ = Bool  ∧  Int = δ
Solved:              α = γ = Bool,   β = Bool → Int,   δ = Int
```

Check: `α → β = Bool → (Bool → Int)` and `γ → (γ → Int) = Bool → (Bool → Int)`; `Bool → δ = Bool → Int = β`. Both equations hold.

Failure examples: `Int → α = Bool → β` hits Clash (`Int` vs `Bool`); `α = α → β` hits Cycle (no finite type satisfies it).

### Union-find implementation

- Each type variable is a node; a class's representative carries a **descriptor**: at most one structure `F β̄` (by Name, children are themselves nodes), plus bookkeeping (rank for union-by-rank, level for generalisation).
- `unify(a, b)`: find both representatives; if equal, stop; else union them (Fuse). If both carry structure: same head ⇒ unify children pairwise (Decompose), different heads ⇒ report a clash. If one carries structure, the merged class keeps it.
- With path compression and union by rank, a sequence of n operations costs O(n·α(n)) (α = inverse Ackermann), essentially linear.
- The occurs check is the expensive part if done eagerly at every binding (it traverses the term). Efficient solvers postpone it: cycles are detected later, for example during generalisation, by a depth-first search over the term graph. (Dropping it altogether gives equi-recursive types, §10.9.)

### Solving `let` constraints: generalisation with levels

To solve `let x : ∀α[C₁].α in C₂`:

1. Solve C₁ in the current context, giving a solved form.
2. Determine which variables of the solution are **local**: not reachable from variables of the enclosing context (those are the variables free in Γ). Local variables can be generalised; this is the constraint-level version of `ftv(T) \ ftv(Γ)`.
3. Keep the simplified scheme `∀(local vars).T` for x, and push the non-local parts of the solution to the enclosing context.
4. Solve C₂; each `x ⪯ T` copies (instantiates) the small solved scheme with fresh variables for the local ones and unifies the copy with T.

**Levels (ranks)** make step 2 cheap. Keep a current level n, incremented when the solver enters the right-hand side of a `let`. Each fresh variable records the level at which it was created. When unification merges classes, the result gets the **minimum** level of the two (a variable that becomes connected to an outer variable becomes outer); when a variable is bound to a structure, the levels inside the structure are lowered to it. On leaving the right-hand side, variables whose level is still greater than the outer level are exactly the generalisable ones.

#### Worked example 5: levels prevent wrong generalisation

`λx. let y = λz. x z in (y, y)`.

```text
level 0: x : α (level 0)
enter let rhs (level 1): z : β (level 1), result δ (level 1)
   x z  generates  α = β → δ   -> α is level 0, so β and δ are lowered to level 0
leave rhs: y : β → δ; no variable has level 1, so nothing is generalised
(y, y) : (β → δ) × (β → δ)
whole term : (β → δ) → (β → δ) × (β → δ)
```

This agrees with Damas–Milner: β and δ occur in `Γ = x : β → δ`, so they may not be generalised. (Check against an implementation: an HM checker returns `('a -> 'b) -> ('a -> 'b) * ('a -> 'b)`.)

### Complexity

Constraint generation is linear, and unification is nearly linear, but `let` can make principal types huge: ML typability is DEXPTIME-complete (Kfoury, Tiuryn and Urzyczyn; Mairson). The blow-up comes from nested lets:

```text
let x₀ = λy.(y, y) in
let x₁ = λy. x₀ (x₀ y) in
let x₂ = λy. x₁ (x₁ y) in …
```

`x₀ : α → α × α` (2 leaves), `x₁ : α → (α × α) × (α × α)` (4 leaves), `x₂` has 16 leaves; in general `xₙ`'s type has 2^(2ⁿ) leaves when printed as a tree, and size about 2ⁿ as a shared graph. In practice programs do not nest like this, and ML inference is fast.

## 10.8 Metatheory: which theorem says what

| Statement | What it guarantees |
|---|---|
| Generation sound and complete: `C, Γ ⊢ t : T` iff `C ⊩ let Γ in ⟦t : T⟧` | the constraint captures the type system exactly; no typing is lost and none invented |
| Solver correct: rewriting terminates and preserves equivalence; normal forms are false or solved | the algorithm decides satisfiability, hence typability |
| Principal types: a typable t has a scheme of which every typing is an instance | inference never has to guess; the result can be reused at any use site |
| Type soundness: subject reduction (types preserved by evaluation) + progress (a well-typed closed term is a value or steps) | well-typed programs do not go wrong |

Type soundness for ML-the-calculus is proved once for HM(X), assuming each constant's δ-rules respect its scheme (e.g. `+` maps two Ints to an Int), and for references assuming a typed store and the value restriction (or another restriction on generalisation). Note the difference between the first and last rows: soundness of *constraint generation* relates two descriptions of the same type system; *type soundness* relates the type system to execution. Principality is a third, separate property about generality.

## 10.9 Extensions

### Algebraic data types and pattern matching

A declaration `type 'a list = Nil | Cons of 'a * 'a list` adds constants `Nil : ∀α. List α`, `Cons : ∀α. α × List α → List α`, and a case construct whose constraint requires the scrutinee to have the datatype's type and each branch to have the result type, with pattern variables bound monomorphically. Datatypes are **iso-recursive and nominal**: `List α` is a type constructor, the recursion is hidden behind it, and the occurs check stays.

### Recursive types

If unification simply omits the occurs check, it solves equations over **regular (possibly infinite) trees**, i.e. equi-recursive types `μα.T`. Then `λx. x x` gets type `(μα. α → β) → β`: from `x : α` and `x x`, `α = α → β`, whose solution is `α = μα.α → β`. Union-find handles this naturally (a cycle in the graph is just a cyclic type). The catch: many genuine mistakes (forgetting an argument) now type-check with strange cyclic types, which is why ML compilers keep the occurs check by default (OCaml offers `-rectypes`) and use datatypes for recursion.

### Records with rows

Fixed records can be datatypes, but a function such as `fun r -> r.a` should work on *any* record with a field a. **Row polymorphism** (Rémy) does this inside HM(X) with equations only, no subtyping.

```text
Row terms   R ::= ρ | (ℓ : T ; R) | ∂T       ρ a row variable; ∂T = "every other field has type T"
Field types T ::= … | Pre T | Abs            present with type T, or absent
Record type Π R
```

Equational theory of rows (this is the domain X):

```text
(ℓ₁ : T₁ ; ℓ₂ : T₂ ; R) = (ℓ₂ : T₂ ; ℓ₁ : T₁ ; R)     ℓ₁ ≠ ℓ₂      (fields commute)
∂T = (ℓ : T ; ∂T)                                                  (expand the default)
```

To rule out duplicate labels, rows are **sorted** by the set of labels they must not mention: in `(a : T ; ρ)`, ρ has a sort that excludes `a`. Operations get ordinary schemes:

```text
{}              : Π(∂Abs)
_.ℓ  (access)   : ∀αρ. Π(ℓ : Pre α ; ρ) → α
{_ with ℓ = _}  : ∀αβρ. Π(ℓ : β ; ρ) → α → Π(ℓ : Pre α ; ρ)      (add or overwrite ℓ)
```

Unification gains one rule, **Mutate**, for rows whose leading labels differ:

```text
(ℓ : T ; R) = (ℓ' : T' ; R')     ℓ ≠ ℓ'
  →  ∃ρ.( R = (ℓ' : T' ; ρ)  ∧  R' = (ℓ : T ; ρ) )
```

Each side is told it contains the other's field, and they share a fresh tail ρ.

#### Worked example 6: row inference

`λr. (r.a + 1, r.b)` with `r : α`.

```text
r.a + 1:   α = Π(a : Pre γ₁ ; ρ₁),   γ₁ = Int
r.b:       α = Π(b : Pre γ₂ ; ρ₂)
Fuse on α, then decompose Π:   (a : Pre Int ; ρ₁) = (b : Pre γ₂ ; ρ₂)
Mutate (a ≠ b):  ρ₁ = (b : Pre γ₂ ; ρ₃),   ρ₂ = (a : Pre Int ; ρ₃)
So α = Π(a : Pre Int ; b : Pre γ₂ ; ρ₃)
Type:  ∀γ₂ρ₃. Π(a : Pre Int ; b : Pre γ₂ ; ρ₃) → Int × γ₂
```

Apply it to `{a = 1; b = true; c = ()}` of type `Π(a : Pre Int ; b : Pre Bool ; c : Pre Unit ; ∂Abs)`: unification gives `γ₂ = Bool`, `ρ₃ = (c : Pre Unit ; ∂Abs)`. Accepted, result `Int × Bool`. Apply it to `{b = true}` of type `Π(b : Pre Bool ; ∂Abs)`: after commuting, `a` must come from `∂Abs`, which expands to `(a : Abs ; ∂Abs)`, and `Abs = Pre Int` clashes. Rejected: "field a missing".

### Subtyping (briefly)

Choosing X = structural subtyping inequalities `T₁ ≤ T₂` keeps the same generation function (the `≤` in the λ case now matters) but needs a different solver (closure of inequality constraints plus simplification); constraints can no longer be reduced to a single most general substitution, so schemes keep residual constraints `∀ᾱ[C].T`. This is exactly why HM(X) uses constrained schemes.

## Common mistakes and exam traps

- **Generalising variables free in Γ.** Only `ftv(T) \ ftv(Γ)`; forgetting this makes `λx. let y = x in (y 1, y true)` wrongly typable.
- **Expecting λ-bound polymorphism.** `λf. (f 1, f true)` is untypable in ML even though it is safe; only `let` generalises.
- **Instantiating once per scheme instead of once per use.** Each occurrence of a let-bound variable gets fresh copies of the quantified variables.
- **Forgetting the value restriction applies to applications that look harmless.** `let f = map id` is not generalised; η-expand.
- **Thinking the value restriction concerns the body.** It concerns the *bound* expression `t₁` in `let x = t₁ in t₂`.
- **Dropping `∃σ` in `let` constraints.** Without it an unused ill-typed binding would be accepted.
- **Confusing the three theorems.** Constraint-generation soundness ≠ type soundness ≠ principality.
- **Skipping the occurs check.** `α = α → β` has no finite solution; accepting it means you are silently using recursive types.
- **Clash vs cycle.** Different head constructors give Clash; a variable equal to a term containing it gives Cycle.
- **Assuming inference is polynomial.** Unification is near-linear, but ML typability is DEXPTIME-complete because of nested lets.
- **Rows: forgetting the shared fresh tail in Mutate,** or allowing a label to occur twice in a row (sorts forbid it).

## Cheat sheet

```text
DM:        Var' instantiates fresh at every use;  Let' generalises gen(Γ,T) = ∀(ftv T \ ftv Γ).T
VR:        generalise only if t₁ is a syntactic value; relaxed: also covariant-only variables
Constraints C ::= true | false | T=T | C∧C | ∃ᾱ.C | x⪯T | let x:σ in C ;  σ ::= ∀ᾱ[C].T
           σ ⪯ T' = ∃ᾱ.(C ∧ T = T') ;  let x:σ in C ≡ ∃σ ∧ C[σ/x]
Generation ⟦x:T⟧ = x⪯T
           ⟦λz.t:T⟧ = ∃α₁α₂.(let z:α₁ in ⟦t:α₂⟧ ∧ α₁→α₂ ≤ T)
           ⟦t₁ t₂:T⟧ = ∃α.(⟦t₁:α→T⟧ ∧ ⟦t₂:α⟧)
           ⟦let z=t₁ in t₂:T⟧ = let z:∀α[⟦t₁:α⟧].α in ⟦t₂:T⟧
Theorems   C,Γ ⊢ t:T ⟺ C ⊩ let Γ in ⟦t:T⟧ ; principal scheme ∀α[⟦t:α⟧].α ; type soundness
Unify      Fuse, Stutter, Decompose, Clash(false), Name, Trivial, Cycle(false); solved form ⇒ mgu
Impl.      union-find O(n α(n)); deferred occurs check; levels: min on merge, generalise level > outer
Cost       ML typability DEXPTIME-complete (nested lets), linear in practice
Rows       (ℓ₁:T₁;ℓ₂:T₂;R) = (ℓ₂:T₂;ℓ₁:T₁;R);  ∂T = (ℓ:T;∂T);  Mutate gives shared fresh tail
           r.ℓ : Π(ℓ:Pre α; ρ) → α
Rec types  drop occurs check ⇒ regular trees;  λx.x x : (μα.α→β)→β
```

## Practice problems

**1. (Inference by hand.)** Infer the principal type of `S = λf.λg.λx. f x (g x)`.

**Solution.** Let `f : α_f, g : α_g, x : α_x`. `g x` gives `α_g = α_x → β`. `f x` gives `α_f = α_x → γ`, and `(f x)(g x)` gives `γ = β → δ`. The body has type δ. So `S : (α_x → β → δ) → (α_x → β) → α_x → δ`, i.e. `∀abc. (a → b → c) → (a → b) → a → c`. (An HM implementation agrees.)

**2. (λ versus let.)** Explain, using constraints, why `let f = λx.x in (f 1, f true)` is typable and `(λf. (f 1, f true)) (λx.x)` is not, although they compute the same thing.

**Solution.** In the let version, `⟦·⟧` produces `let f : ∀β[∃γ. β = γ → γ].β in …`; the two occurrences `f ⪯ Int → α₁` and `f ⪯ Bool → α₂` each take a fresh copy γ', γ'' of γ, giving `γ' = Int`, `γ'' = Bool`: satisfiable, type `Int × Bool`. In the λ version, f is bound by `let f : α_f in …` with a monomorphic scheme, so both occurrences produce `α_f = Int → α₁` and `α_f = Bool → α₂`; Fuse and Decompose yield `Int = Bool`: Clash.

**3. (Occurs check and recursive types.)** Generate and solve the constraint for `λx. x x`. What happens with the occurs check, and what type results without it?

**Solution.** `⟦λx.x x : α₀⟧ ≡ ∃α₁α₂.(∃α₃.(α₁ = α₃ → α₂ ∧ α₁ = α₃) ∧ α₁ → α₂ = α₀)`. Fuse on α₁: `α₁ = α₃ = α₃ → α₂`, so α₃ equals a term containing α₃: Cycle, unsatisfiable, the term is rejected. Without the occurs check, over regular trees `α₃ = μα.α → α₂`, and `α₀ = α₁ → α₂ = (μα.α → β) → β` (writing β for α₂).

**4. (Generalisation and Γ.)** Is `λx. let y = x in (y 1, y true)` typable? What about `let y = λx.x in λz. (y 1, y true)`? Justify with the generalisation side condition.

**Solution.** First: no. When `let y = x` is processed, `x : α` is in Γ, so `gen(Γ, α) = α` (no quantifier). Both uses of y must then equal α, giving `α = Int → β = Bool → γ`, a Clash. Second: yes. `λx.x : α → α` is generalised in the empty Γ to `∀α.α → α`; each use instantiates separately; result `∀δ. δ → Int × Bool` (z is unused, so its type δ is free).

**5. (Value restriction.)** Under the strict value restriction, which of these bindings are generalised, and what type do they get? Repeat under the relaxed restriction.
(a) `let a = []` (b) `let b = ref []` (c) `let c = (fun x -> x) (fun y -> y)` (d) `let d = fun z -> (fun x -> x) z`.

**Solution.** Strict: (a) value (constructor) ⇒ `∀α. List α`. (b) application ⇒ not generalised: `Ref (List '_a)`. (c) application ⇒ not generalised: `'_a → '_a`. (d) a λ-abstraction, hence a value ⇒ `∀α. α → α`. Relaxed: (a), (d) unchanged. (b) α occurs under the invariant `Ref`, so still weak. (c) α occurs to the left of an arrow (contravariant) as well as to the right, so still weak. (A checker that implements the strict rule reports `('a -> 'a) * ('a -> 'a)` for `(c, c)`, showing the shared weak variable, and `('a -> 'a) * ('b -> 'b)` for `(d, d)`.)

**6. (Unification with union-find.)** Solve, or show unsatisfiable: (a) `α → (β → α) = (γ → γ) → δ ∧ δ = Int → ε`; (b) `α = β → γ ∧ β = γ → Int ∧ γ = α`.

**Solution.** (a) Decompose: `α = γ → γ`, `β → α = δ`. Fuse on δ: `δ = β → α = Int → ε`; Decompose: `β = Int`, `α = ε`. So `ε = α = γ → γ`, `δ = Int → (γ → γ)`, `β = Int`, γ free. Satisfiable, with mgu `α, ε := γ → γ; β := Int; δ := Int → γ → γ`. (b) Substituting the class of γ: `α = β → α`, i.e. α occurs in its own definition (via `γ = α`): Cycle. Unsatisfiable (no finite solution; over regular trees it would be solvable).

**7. (Rows.)** (a) Give the principal type of `λr. r.x`. (b) Solve `Π(x : Pre Int ; ρ₁) = Π(y : Pre Bool ; ρ₂)`. (c) Is `(λr. r.x) {y = true}` typable?

**Solution.** (a) `∀αρ. Π(x : Pre α ; ρ) → α`. (b) Decompose Π, then Mutate: `ρ₁ = (y : Pre Bool ; ρ₃)`, `ρ₂ = (x : Pre Int ; ρ₃)`; both sides become `Π(x : Pre Int ; y : Pre Bool ; ρ₃)`. (c) No: `{y = true} : Π(y : Pre Bool ; ∂Abs)`. Unifying with `Π(x : Pre α ; ρ)` mutates `∂Abs` to `(x : Abs ; ∂Abs)`, and `Abs = Pre α` is a Clash: field x is absent.

**8. (Exponential types.)** For `let x₀ = λy.(y, y) in let x₁ = λy. x₀ (x₀ y) in x₁`, give the type and count its leaves. How many leaves does `x₃` have?

**Solution.** `x₀ : α → α × α`. `x₁ y = x₀ (x₀ y)`: `x₀ y : α × α`, then `x₀` of that gives `(α × α) × (α × α)`, so `x₁ : ∀α. α → (α × α) × (α × α)`, 4 leaves. Each level squares the leaf count (`Lₖ = Lₖ₋₁²`, `L₀ = 2`), so `L₂ = 16`, `L₃ = 256`.

**9. (Check yourself, from the original note.)** Why is a let-bound identity usable at `Int → Int` and `Bool → Bool` in the same body?

**Solution.** Its type is generalised to `∀α. α → α` (α is not free in Γ), and in constraint form every occurrence `id ⪯ T` creates a fresh copy of α. The two uses therefore produce independent equations (`α' = Int`, `α'' = Bool`) that never need to unify with each other.

## Paired lab

Unify first-order types with an occurs check. The lab's `unify` is the Decompose/Clash/Cycle core of §10.7, implemented with an explicit substitution rather than union-find. These labs are small, original models, not full implementations of the chapter calculi.

- [Python source](../examples/python/10-ml-inference.py)
- [Rust source](../examples/rust/10-ml-inference.rs)
