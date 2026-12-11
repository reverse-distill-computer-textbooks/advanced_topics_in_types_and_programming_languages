# 3. Effect Types and Region-Based Memory Management

Original study notes keyed to the chapter by Fritz Henglein, Henning Makholm, and Henning Niss. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

## Learning outcomes

After working through these notes you should be able to:

- Annotate types with labels to track value flow, and explain why subtyping and polymorphism over labels improve precision.
- Write the rules of a type-and-effect system (`Γ ⊢ e : τ ! φ`) with latent effects on arrows, subeffecting and effect masking, and derive the effect of a small program.
- Infer effects by constraint generation and least solution, including effect variables and effect polymorphism.
- Present the Tofte–Talpin region calculus: `letregion`, allocation `at ρ`, `get`/`put` effects, region polymorphism and polymorphic recursion; type-check programs in it and explain why it is sound (including the dangling-pointer subtlety).
- Describe region inference and its refinements, and assess region-based memory management in practice.

Notation: plain text; rules are written premises / dashes / conclusion. `frv(X)` is the set of region variables free in `X`, counting those inside latent effects.

## 3.1 Beyond the result type

A type such as `int → int` describes what a computation returns. An *effect* describes what it does on the way: which memory it reads, writes or allocates, which exceptions it may raise, whether it does I/O. A *type-and-effect system* proves judgments

```text
Γ ⊢ e : τ ! φ          "e has type τ, and evaluating e has at most the effects φ"
```

Effects are static over-approximations: `φ` may list an effect that never happens, but never omits one that does. Typical uses:

- **Optimization.** An expression with empty effect can be removed if its value is unused, hoisted out of loops, or memoized. Two expressions whose effects do not conflict (no write to a region the other reads or writes) can be reordered or run in parallel.
- **Memory management.** If a computation's remaining effects do not mention region ρ, nothing left to run will touch ρ, so ρ can be deallocated. This is the bridge to regions (3.5).
- **Documentation and checking.** Checked exceptions in Java are an effect system for exceptions.

Effects need not capture order or count: the set-based effects in these notes say *which* things may happen, not in which order or how many times. Richer effect algebras (sequences, counts, behaviours) exist but are not needed here.

## 3.2 Value flow by typing with labels

Before effects, a simpler annotation: label each construction site and let types record which sites a value may come from.

```text
e ::= n | x | λ^ℓ x. e | e e                   ℓ ranges over labels (program points)
τ ::= int | (τ → τ)^L                           L a set of labels

           Γ, x:τ1 ⊢ e : τ2     ℓ ∈ L                Γ ⊢ e1 : (τ1 → τ2)^L     Γ ⊢ e2 : τ1
F-Abs     ----------------------------     F-App   ----------------------------------------
           Γ ⊢ λ^ℓ x. e : (τ1 → τ2)^L                Γ ⊢ e1 e2 : τ2

           Γ ⊢ e : τ     τ ≤ τ'
F-Sub     ---------------------         int ≤ int
           Γ ⊢ e : τ'                   (τ1 → τ2)^L ≤ (τ1' → τ2')^L'  iff  τ1' ≤ τ1, τ2 ≤ τ2', L ⊆ L'
```

**Soundness.** If `⊢ e : (τ1 → τ2)^L` and `e` evaluates to `λ^ℓ x. e'`, then `ℓ ∈ L`. It follows from subject reduction: labels are never invented by evaluation. So at a call `e1 e2` with `e1 : (...)^L`, only functions labelled in `L` can be called, which is control-flow analysis by typing. Under-approximating `L` would be unsound, which is why at a join (two branches of an `if`, two values passed to the same parameter) the sets must be unioned (by subtyping) rather than chosen.

**Worked example: precision.** Consider

```text
let id = λ¹x. x in
let g  = id (λ²a. a) in
let h  = id (λ³b. b) in
g 0
```

- *Monomorphic labels.* `id` gets one type `(T → T)^{1}` with `T = (int → int)^L`. Both arguments must be subtypes of `T`, so `{2} ⊆ L` and `{3} ⊆ L`; the least choice is `L = {2,3}`. Then `g : (int → int)^{2,3}` and the analysis says `g 0` may call λ³, which is imprecise.
- *Label polymorphism.* Give `id : ∀L. ((int → int)^L → (int → int)^L)^{1}`. Each use instantiates `L` separately: `g : (int → int)^{2}`, `h : (int → int)^{3}`. Now the analysis is exact.
- *Unification instead of subtyping* (equality constraints only) is cheaper but would also merge the labels of everything that flows into the same variable.

The same three precision levels reappear in region inference: regions are a coarse value-flow analysis (a region variable names a set of allocation points), and region polymorphism plays the role of label polymorphism.

## 3.3 Type-and-effect systems

### Language and types

A call-by-value lambda calculus with references, where every reference cell lives in an abstract region ρ:

```text
e ::= x | n | λx. e | e e | let x = e in e | ref_ρ e | !e | e := e
τ ::= int | unit | τ --φ--> τ | ref_ρ τ                   φ is the latent effect of the arrow
φ ::= ∅ | {alloc(ρ)} | {read(ρ)} | {write(ρ)} | ε | φ ∪ φ  ε is an effect variable
```

The *latent effect* on an arrow is what happens when the function is *called*. Creating the function has no effect; that is the whole point of the annotation.

### Rules

```text
           Γ(x) = τ                                    Γ, x:τ1 ⊢ e : τ2 ! φ
E-Var     ------------------              E-Abs      ----------------------------------
           Γ ⊢ x : τ ! ∅                               Γ ⊢ λx. e : τ1 --φ--> τ2 ! ∅

           Γ ⊢ e1 : τ1 --φ--> τ2 ! φ1     Γ ⊢ e2 : τ1 ! φ2
E-App     ------------------------------------------------------
           Γ ⊢ e1 e2 : τ2 ! φ1 ∪ φ2 ∪ φ

           Γ ⊢ e1 : τ1 ! φ1     Γ, x:τ1 ⊢ e2 : τ2 ! φ2
E-Let     -----------------------------------------------
           Γ ⊢ let x = e1 in e2 : τ2 ! φ1 ∪ φ2

           Γ ⊢ e : τ ! φ                               Γ ⊢ e : ref_ρ τ ! φ
E-Ref     -------------------------------------  E-Deref ------------------------------
           Γ ⊢ ref_ρ e : ref_ρ τ ! φ ∪ {alloc(ρ)}      Γ ⊢ !e : τ ! φ ∪ {read(ρ)}

           Γ ⊢ e1 : ref_ρ τ ! φ1     Γ ⊢ e2 : τ ! φ2
E-Assign  ------------------------------------------------------
           Γ ⊢ e1 := e2 : unit ! φ1 ∪ φ2 ∪ {write(ρ)}

           Γ ⊢ e : τ ! φ     τ ≤ τ'     φ ⊆ φ'
E-Sub     ----------------------------------        τ1 --φ--> τ2 ≤ τ1' --φ'--> τ2'
           Γ ⊢ e : τ' ! φ'                          iff τ1' ≤ τ1, τ2 ≤ τ2', φ ⊆ φ'

           Γ ⊢ e : τ ! φ     ρ ∉ frv(Γ, τ)
E-Mask    ----------------------------------------
           Γ ⊢ e : τ ! φ \ {alloc(ρ), read(ρ), write(ρ)}
```

- E-App adds three things: evaluating the function, evaluating the argument, and running the body (latent effect).
- E-Sub (*subeffecting*) is needed so that both branches of a conditional, or two functions stored in the same place, can be given one type: `if b then (λx. x) else (λx. !r)` has type `int --{read(ρ)}--> int` after weakening the first function's empty latent effect.
- E-Mask (*effect masking*, from Lucassen and Gifford's FX) says: if ρ appears neither in the context nor in the result type, then no one outside `e` can ever observe ρ, so its effects are private and can be dropped.

**Soundness.** Instrument the semantics so that each step records the effect it performs (`alloc`, `read`, `write` on a concrete region). Without masking: if `Γ ⊢ e : τ ! φ` then every effect recorded while evaluating `e` (to a value) is in `φ` (under the substitution of concrete regions for region variables). With masking the statement is restricted to the *observable* effects, those on regions visible in `Γ` or `τ`. Proof: subject reduction for the instrumented semantics, where the invariant is "effects still to come ⊆ φ minus effects already performed".

### Worked example: an effect derivation

`Γ = r : ref_ρ int`, and `+` is a pure primitive.

```text
1. Γ ⊢ r : ref_ρ int ! ∅                                    E-Var
2. Γ ⊢ !r : int ! {read(ρ)}                                 E-Deref 1
3. Γ ⊢ !r + 1 : int ! {read(ρ)}                             pure primitive
4. Γ ⊢ r := !r + 1 : unit ! {read(ρ), write(ρ)}             E-Assign 1, 3
5. ∅ ⊢ λr. r := !r + 1 : ref_ρ int --{read(ρ),write(ρ)}--> unit ! ∅    E-Abs
```

### Worked example: masking a private reference

```text
e = let x = ref_ρ 0 in (let u = (x := 1) in !x)
```

```text
x : ref_ρ int ⊢ x := 1 : unit ! {write(ρ)}
x : ref_ρ int, u : unit ⊢ !x : int ! {read(ρ)}
inner let:     x : ref_ρ int ⊢ ... : int ! {write(ρ), read(ρ)}
ref_ρ 0 : ref_ρ int ! {alloc(ρ)}
outer let:     ∅ ⊢ e : int ! {alloc(ρ), write(ρ), read(ρ)}
E-Mask:        ρ ∉ frv(∅, int), so  ∅ ⊢ e : int ! ∅
```

Although `e` uses state internally, it is observably pure. This is the same idea as Haskell's `runST`, and it is exactly the condition under which the cell could be allocated in a temporary region freed when `e` finishes.

### Effect polymorphism

Higher-order functions must be polymorphic in effects, or every use would be forced to the union of all effects:

```text
apply : ∀α β ε. (α --ε--> β) --∅--> α --ε--> β
map   : ∀α β ε. (α --ε--> β) --∅--> list α --ε--> list β
```

`map f xs` then has exactly the effect of `f`, not that of every function ever passed to `map`.

## 3.4 Effect inference

Programmers do not write effects; they are inferred by extending Hindley–Milner inference with effect variables and inclusion constraints (the approach of Talpin and Jouvelot).

1. Annotate every arrow in every type with a *fresh effect variable*: types are `τ --ε--> τ`, never arrows with explicit sets. This keeps unification syntactic (effect variables unify by renaming) and guarantees principal types.
2. Run ordinary type inference. Wherever the rules would put a set `φ` on an arrow, emit the constraint `φ ⊆ ε` instead.
3. The effect of each expression is a set of atomic effects and effect variables, computed bottom-up by the rules of 3.3.
4. Solve the inclusion constraints by their *least* solution: start with every `ε = ∅` and repeatedly add whatever a constraint's left-hand side requires, until nothing changes. This terminates because the effects that can occur form a finite lattice for a given program.
5. At `let`, generalize the type variables, region variables and effect variables not free in the environment (together with the constraints mentioning them).

### Worked example

Infer the type and effects of `twice = λf. λx. f (f x)`.

```text
Assume f : α_f, x : α_x.
Inner application  f x:
    unify α_f = α_x --ε1--> β1          effect: ∅ ∪ ∅ ∪ {ε1} = {ε1}
Outer application  f (f x):
    unify α_f = β1 --ε1--> β2   with   α_x --ε1--> β1
          ⇒ α_x = β1 and β1 = β2.  Call this type α.
    effect: ∅ ∪ {ε1} ∪ {ε1} = {ε1}
λx: fresh latent variable ε2, constraint {ε1} ⊆ ε2.
    type α --ε2--> α, effect ∅
λf: fresh latent variable ε3, constraint ∅ ⊆ ε3.
    type (α --ε1--> α) --ε3--> (α --ε2--> α), effect ∅
Least solution: ε3 = ∅, ε2 = {ε1}.
Generalize:  twice : ∀α ε1. (α --ε1--> α) --∅--> (α --ε1--> α)
```

Check: applying `twice` to `λr. r := !r + 1` (latent effect `{read(ρ), write(ρ)}`) instantiates `ε1` to that set, so `twice inc` has latent effect `{read(ρ), write(ρ)}`, as expected. Calling `f` twice does not double the effect: sets record possibility, not count.

**Effects and generalization (trap).** In ML, `let r = ref [] in ...` must not be generalized to `∀α. ref (list α)`, or a program could store an `int list` and read a `bool list`. An effect system gives a principled criterion: do not generalize a type variable that occurs in the `alloc` effect of the bound expression. ML's simpler *value restriction* generalizes only syntactic values.

## 3.5 Region-based memory management

**Idea.** Memory is divided into *regions*. Every allocation names the region it goes into. Regions are created and destroyed in LIFO order by the lexically scoped construct

```text
letregion ρ in e
```

which creates a fresh region, binds ρ to it, evaluates `e`, and then deallocates the whole region in one step. At run time the regions form a stack; individual objects are never freed, and there is no garbage collector.

**Trade-offs.**

- Allocation and deallocation are constant time (bump pointer allocation; freeing a region frees all of its objects together).
- Memory usage is predictable: it follows the program's block structure.
- Danger: a region lives as long as its *longest-lived* object, so one long-lived value can keep many short-lived neighbours alive. Badly placed regions cause space leaks, especially in long-running loops.
- Safety is not automatic: deallocating a region that something will still read is a dangling-pointer bug. The Tofte–Talpin type system rules this out statically.

## 3.6 The Tofte–Talpin region calculus

### Syntax

```text
e ::= x | n | e + e
    | (e, e) at ρ | #1 e | #2 e                  pairs are boxed: allocated in region ρ
    | λx. e at ρ | e e                            closures are boxed too
    | let x = e in e | if e then e else e
    | letregion ρ in e
    | letrec f [ρ1, ..., ρk] (x) at ρ = e in e    region-polymorphic recursive function
    | f [ρ1', ..., ρk'] at ρ                       region application: builds a closure at ρ
```

### Types and effects

```text
μ ::= int | (τ, ρ)                     a value: unboxed int, or a boxed value stored in ρ
τ ::= μ × μ | μ --φ--> μ               boxed types
φ ::= set of atomic effects  get(ρ), put(ρ), ε
σ ::= ∀ρ1..ρk ε1..εm. τ                type schemes (region and effect polymorphism)
```

`put(ρ)` means "allocates in ρ", `get(ρ)` means "reads from ρ". (Tofte and Talpin write latent effects as *arrow effects* `ε.φ`: an effect variable `ε` that names the set `φ`, which makes effect unification manageable. We write the latent set directly.) Because `frv` includes regions in latent effects, a function type mentions every region its body may touch.

### Typing rules

The judgment is `TE ⊢ e : μ, φ`.

```text
           TE(x) = μ                                TE ⊢ e1 : int, φ1    TE ⊢ e2 : int, φ2
R-Var     --------------   R-Int  TE ⊢ n : int, ∅   -------------------------------------- R-Plus
           TE ⊢ x : μ, ∅                             TE ⊢ e1 + e2 : int, φ1 ∪ φ2

           TE ⊢ e1 : μ1, φ1     TE ⊢ e2 : μ2, φ2
R-Pair    -----------------------------------------------------------
           TE ⊢ (e1, e2) at ρ : (μ1 × μ2, ρ), φ1 ∪ φ2 ∪ {put(ρ)}

           TE ⊢ e : (μ1 × μ2, ρ), φ
R-Proj    -------------------------------------      (i = 1, 2)
           TE ⊢ #i e : μi, φ ∪ {get(ρ)}

           TE, x:μ1 ⊢ e : μ2, φ     φ ⊆ φ'
R-Abs     ---------------------------------------------------
           TE ⊢ λx. e at ρ : (μ1 --φ'--> μ2, ρ), {put(ρ)}

           TE ⊢ e1 : (μ1 --φ--> μ2, ρ), φ1     TE ⊢ e2 : μ1, φ2
R-App     -------------------------------------------------------
           TE ⊢ e1 e2 : μ2, φ1 ∪ φ2 ∪ φ ∪ {get(ρ)}

           TE ⊢ e : μ, φ     ρ ∉ frv(TE, μ)
R-Reg     ----------------------------------------------------
           TE ⊢ letregion ρ in e : μ, φ \ {get(ρ), put(ρ)}

           TE, f : (∀ρ⃗ ε⃗. τ, ρ0) ⊢ λx. e1 at ρ0 : (τ, ρ0), φ1
           ρ⃗, ε⃗ not free in TE or φ1          TE, f : (∀ρ⃗ ε⃗. τ, ρ0) ⊢ e2 : μ, φ2
R-Letrec  -------------------------------------------------------------------------
           TE ⊢ letrec f [ρ⃗] (x) at ρ0 = e1 in e2 : μ, φ1 ∪ φ2

           TE(f) = (∀ρ1..ρk ε⃗. τ, ρ0)     S = [ρ1 ↦ ρ1', ..., ρk ↦ ρk', ε⃗ ↦ φ⃗]
R-RApp    ---------------------------------------------------------------------
           TE ⊢ f [ρ1', ..., ρk'] at ρ : (S τ, ρ), {get(ρ0), put(ρ)}
```

(`let`, `if` and effect weakening are as in 3.3.) Notes:

- R-Abs: building a closure only allocates it (`put(ρ)`); the body's effect becomes latent.
- R-App: calling a closure reads it (`get(ρ)`) and performs its latent effect.
- R-Reg is the key rule. The side condition `ρ ∉ frv(TE, μ)` says that neither the result nor anything in scope outside can *according to its type* refer to ρ. Effects on ρ are then masked, exactly like E-Mask.
- R-Letrec type-checks the body with `f` already polymorphic in `ρ⃗`. A recursive call may therefore instantiate the region parameters differently from the outer call: *polymorphic recursion in regions*. This is essential (see Example D), and it is why the type schemes must be given or found by fixed-point iteration (3.7) instead of ordinary HM unification.
- R-RApp instantiates the scheme and allocates a specialised closure at `ρ`.

### Dynamic semantics (small-step, companion presentation)

A store maps region names `r` to regions, each region mapping offsets to values; a boxed value is a pointer `(r, o)`. Dead regions are recorded as such.

```text
(R; letregion ρ in e)          → (R[r ↦ {}]; region r in [ρ ↦ r] e)     r fresh
(R; region r in v)              → (R[r ↦ dead]; v)                       v a value
(R; (v1, v2) at r)              → (R[r ↦ R(r) + {o ↦ (v1, v2)}]; (r, o))  r live, o fresh
(R; #i (r, o))                  → (R; vi)          if r live and R(r)(o) = (v1, v2)
(R; (λx. e at r))               → allocate a closure in r, as for pairs
(R; (r, o) v)                   → (R; [x ↦ v] e)   if r live and R(r)(o) = λx. e
```

An access to a dead region has no rule: the program is *stuck*, which models a memory error.

### Soundness

**Theorem.** If `∅ ⊢ e : μ, φ` then evaluation of `e` never gets stuck: in particular it never reads from or allocates in a deallocated region.

Proof idea (the syntactic version later given by Helsen and Thiemann and by Calcagno et al., simpler than Tofte and Talpin's original):

1. Type run-time terms with the set `L` of live regions. The key invariant of preservation is: *the effect of the remaining computation mentions only live regions*, `φ ⊆ effects on L`.
2. Entering `letregion` adds a fresh live region, so the invariant holds trivially.
3. Leaving `region r in v` kills `r`. The continuation's effect cannot mention `r`: it was typed outside the `letregion`, where `r`'s variable was not in scope, and the result `v` has type `μ` with `r ∉ frv(μ)` by R-Reg. So every future `get` and `put` is on a live region.
4. Progress: a well-typed redex whose `get`/`put` effect is on a live region can step.

**The dangling-pointer subtlety.** The invariant is about *effects*, not about pointers. A value may legitimately contain a pointer into a dead region, as long as no future effect dereferences it:

```text
letregion ρ1 in
  let x = (3, 4) at ρ1 in
  λy. (let z = x in y) at ρ0
```

The closure captures `x` (a pointer into ρ1) but never reads it, so its type is `(int --∅--> int, ρ0)`, which does not mention ρ1. R-Reg accepts, ρ1 is freed, and the returned closure holds a dangling pointer. This is safe because it is never followed. Consequently the soundness proof cannot use the naive invariant "every pointer in a well-typed value points to a live region". Tofte and Talpin used a co-inductively defined consistency relation between values and types instead; later work types dangling pointers explicitly. It also matters for any garbage collector combined with regions: a collector that traces the dangling pointer would crash, which is why such systems must prevent or tolerate dangling pointers.

### Worked examples

**Example A: a local region.**

```text
letregion ρ1 in #1 ((5, 6) at ρ1)

(5, 6) at ρ1            : (int × int, ρ1), {put(ρ1)}                 R-Pair
#1 ((5, 6) at ρ1)       : int, {put(ρ1), get(ρ1)}                    R-Proj
letregion ρ1 in ...     : int, ∅          since ρ1 ∉ frv(∅, int)    R-Reg
```

Run: create `r1`, store the pair at `(r1, 0)`, read 5, kill `r1`, return 5. The whole program is pure from the outside and leaves no garbage.

**Example B: an escaping value is rejected.** `letregion ρ1 in (5, 6) at ρ1`: the body has type `(int × int, ρ1)`, and R-Reg needs `ρ1 ∉ frv(int × int, ρ1)`, which is false. Fix: put the result in an outer region, `letregion ρ1 in (#1 ((5, 6) at ρ1), 7) at ρ0`, of type `(int × int, ρ0)` with effect `{put(ρ0)}`.

**Example C: latent effects block escape.**

```text
letregion ρ1 in
  let x = (5, 6) at ρ1 in
  λy. #1 x at ρ0
```

`#1 x` has effect `{get(ρ1)}`, so the closure has type `(int --{get(ρ1)}--> int, ρ0)`. Now `ρ1 ∈ frv` of the result type (inside the latent effect), and R-Reg rejects the program. That is right: calling the closure after the region dies would read freed memory. Compare with the dangling-pointer program above, where the latent effect was empty.

**Example D: region polymorphism and polymorphic recursion.**

```text
letrec sum [ρ] (p) at ρ0 =
    if #1 p = 0 then #2 p
    else letregion ρ' in
           (sum [ρ'] at ρ') ((#1 p - 1, #2 p + #1 p) at ρ')
in ...
```

Typing, with the declared scheme `sum : (∀ρ. (int × int, ρ) --{get(ρ), get(ρ0)}--> int, ρ0)`:

```text
p : (int × int, ρ)
#1 p, #2 p                           effect {get(ρ)}
sum [ρ'] at ρ'                       : ((int × int, ρ') --{get(ρ'), get(ρ0)}--> int, ρ'),
                                        effect {get(ρ0), put(ρ')}                       R-RApp
(#1 p - 1, #2 p + #1 p) at ρ'        : (int × int, ρ'), effect {get(ρ), put(ρ')}
the call                              : int, effect {get(ρ0), put(ρ'), get(ρ), get(ρ')}  R-App
letregion ρ'                          : int, effect {get(ρ0), get(ρ)}                      R-Reg
both branches of if                   : int, effect ⊆ {get(ρ), get(ρ0)}
```

The body's effect matches the declared latent effect, so R-Letrec accepts. The recursive call instantiates the quantified ρ with the *new* region ρ', so each level's argument pair lives in its own region, freed when that level returns. Without polymorphic recursion, the recursive call would have to use the caller's ρ, every intermediate pair would accumulate in one region, and memory use would grow until the outermost call finished. Without region polymorphism at all, every caller of `sum` would have to put its argument in one fixed region, which then must live as long as the longest-lived caller.

## 3.7 Region inference

ML programmers write ordinary ML; the compiler (the ML Kit) inserts regions. The Tofte–Birkedal region inference algorithm, in outline:

1. **Start from the ML-typed program.** Region inference refines the HM types; it never rejects a well-typed ML program.
2. **Spread fresh variables.** Give every allocation point a fresh region variable and every arrow a fresh effect variable, producing region-annotated types for every subexpression.
3. **Unify where values meet.** When a value flows into a place (an argument into a parameter, two branches into one result), unify their region-annotated types, merging region variables and effect variables. This is equality-based value flow (3.2): one region holds everything that may flow to the same place.
4. **Collect effects** bottom-up with the rules of 3.6, as inclusion constraints on effect variables, and solve them by least solution (3.4).
5. **Generalize recursive functions.** For `letrec f`, quantify the region and effect variables not free in the environment. Because the body may use `f` at a different instance (polymorphic recursion), iterate: assume a scheme, infer the body, generalize, and repeat until the scheme is stable. Tofte and Birkedal showed this iteration terminates, because the scheme's shape is bounded by the underlying ML type.
6. **Insert `letregion`.** For each subexpression `e`, wrap `letregion ρ in e` for every region variable ρ that occurs in the effect of `e` but not free in the environment or the result type. Doing this at the smallest such subexpression gives the shortest region lifetimes the analysis can justify.

**Worked example.** Infer regions for `let p = (5, 6) in #2 p + 1`:

```text
Step 2: (5, 6) at ρ1                     p : (int × int, ρ1)
Step 4: let ...      : int, effect {put(ρ1), get(ρ1)}
Step 6: ρ1 occurs in the effect, not in TE (empty) nor in int:
        letregion ρ1 in let p = (5, 6) at ρ1 in #2 p + 1
```

Inference finds a *safe* placement, not necessarily the *best* one: the result is only as good as the lexical-scope approximation and the unification-based flow analysis allow. Typical problems and the refinements the ML Kit adds:

- **Tail-recursive loops** that allocate in a region passed around the loop keep every iteration's data until the loop ends. *Storage mode analysis* finds allocation points where the region's old contents are dead and resets the region before allocating (`attop` versus `atbot`).
- **Multiplicity inference** finds regions that receive only one allocation (`put` at most once); these have statically known size and can be stack-allocated.
- **Dropping regions** removes region parameters that a function never uses, which saves passing them at run time.
- Programmers still restructure code (for example copying a result out of a big temporary region) to get good space behaviour. Region profiling tools exist for this reason.

## 3.8 More powerful models and practical systems

**Beyond lexical lifetimes.**

- Aiken, Fähndrich and Levien decouple region creation and destruction from the `letregion` block: allocate a region as late as possible and free it as early as possible, guided by a constraint analysis.
- The Capability Calculus (Crary, Walker and Morrisett) keeps regions safe without lexical scoping by tracking *capabilities* to access each region. A capability is consumed when the region is freed, using linear or affine reasoning as in [chapter 1](01-substructural.md), so regions can be freed in any order and used in typed intermediate languages (compare [chapter 4](04-typed-assembly.md)).
- Region systems with imperative region operations (`newregion`, `freeregion` as statements, with the type system tracking each region's state at each program point) are a further step in the same direction. They need flow-sensitive typing, since a region variable is live at some points and dead at others.

**Practical systems.**

- The ML Kit compiles full Standard ML with region inference; later versions combine regions with a garbage collector for data whose lifetime regions approximate badly.
- Cyclone (a safe C dialect) has lexical regions, dynamic regions and a garbage-collected heap region, with region annotations on pointer types and an *outlives* relation between regions, mostly inferred within functions.
- RC (Gay and Aiken) gives C programmers explicit regions with reference counts on regions, so freeing a region that is still referenced is detected.
- Real-time Java's scoped memory areas use run-time checks on assignments instead of static types.
- Rust's lifetimes are close relatives: a lifetime parameter is a region variable, and `'a: 'b` is an outlives constraint. Rust frees individual objects, however, not whole regions.

**Assessment.** Regions give predictable, GC-free memory management with cheap allocation and bulk freeing, and suit phase-structured programs (a compiler pass, a request handler). They behave badly when lifetimes do not nest with program structure, for example when data persists across iterations or requests. Measure high-water memory on realistic workloads rather than trusting the analysis to be optimal.

## Common mistakes and exam traps

- Forgetting latent effects when checking R-Reg: `frv(μ)` includes regions inside arrow effects. A closure that *reads* ρ cannot escape `letregion ρ` even if its argument and result types do not mention ρ.
- Believing region typing rules out dangling pointers. It rules out *dereferencing* them; well-typed programs may hold dangling pointers that are never followed.
- Treating effects as ordered or counted. `{read(ρ), write(ρ)}` says nothing about order or multiplicity.
- Under-approximating effects or labels at joins. Soundness needs unions (subeffecting, subtyping), never a choice of one branch.
- Confusing the effect of *creating* a closure (`put(ρ)` for its region) with the effect of *calling* it (`get(ρ)` plus the latent effect).
- Thinking region inference minimizes memory. It finds a safe placement under lexical scoping and unification; it can leak badly in loops.
- Forgetting why polymorphic recursion is needed: without it, recursive calls share the caller's regions and intermediate data cannot be freed per call.
- Writing `letregion ρ` around an expression whose environment mentions ρ: the side condition checks `TE` as well as the result type.

## Cheat sheet

```text
Judgment:      Γ ⊢ e : τ ! φ        latent effect on arrows: τ1 --φ--> τ2
App effect:    φ_fun ∪ φ_arg ∪ φ_latent       Abs effect: ∅ (latent effect moves into the type)
Refs:          ref_ρ: alloc(ρ)   !: read(ρ)   :=: write(ρ)
Subeffecting:  φ ⊆ φ' ;  arrows covariant in latent effect
Masking:       ρ ∉ frv(Γ, τ)  ⇒  drop all effects on ρ
Inference:     fresh ε on every arrow; HM unification; inclusion constraints φ ⊆ ε;
               least solution by iteration; generalize ε, ρ not free in Γ
Value flow:    labels on λ; (τ→τ)^L; subtyping L ⊆ L'; polymorphism for precision
Tofte–Talpin:  μ = int | (τ, ρ);  put(ρ) alloc, get(ρ) read
               closure creation: {put ρ};  call: φ_latent ∪ {get ρ_closure}
               letregion ρ in e : requires ρ ∉ frv(TE, μ); removes get/put(ρ)
               letrec f[ρ⃗]: region polymorphism + polymorphic recursion
               f[ρ⃗'] at ρ : {get ρ0, put ρ}
Soundness:     remaining effects mention only live regions ⇒ no access to dead regions;
               dangling pointers allowed if never dereferenced
Inference:     spread fresh ρ/ε, unify at flows, collect effects, fixpoint for letrec,
               insert letregion at smallest subexpression; ML Kit: storage modes,
               multiplicity inference, dropping regions
```

## Practice problems

**Problem 1 (recall).** What is the difference between the effect in `Γ ⊢ e : τ ! φ` and the latent effect in `τ1 --φ'--> τ2`? Give an expression where the two differ.

**Solution.** `φ` is what evaluating `e` itself may do; `φ'` is what calling the function may do. For `λr. !r`, the judgment is `∅ ⊢ λr. !r : ref_ρ τ --{read(ρ)}--> τ ! ∅`: building the closure does nothing, but calling it reads ρ.

**Problem 2 (derivation).** With `Γ = r : ref_ρ int, s : ref_σ int`, derive the type and effect of `λu. s := !r`, then of `(λu. s := !r) 0`.

**Solution.** `!r : int ! {read(ρ)}`, so `s := !r : unit ! {read(ρ), write(σ)}` (E-Assign). E-Abs: `λu. s := !r : int --{read(ρ), write(σ)}--> unit ! ∅` (taking `u : int`). For the application, E-App adds the function's effect `∅`, the argument's `∅` and the latent effect: `unit ! {read(ρ), write(σ)}`. E-Mask cannot remove either effect, because both ρ and σ occur in `Γ`.

**Problem 3 (inference).** Infer the principal type of `compose = λf. λg. λx. f (g x)` with effect variables.

**Solution.** `g x` forces `g : α --ε1--> β`, effect `{ε1}`. `f (g x)` forces `f : β --ε2--> γ`, effect `{ε1, ε2}`. `λx` gets latent variable `ε3 ⊇ {ε1, ε2}`; `λg` and `λf` get latent variables with no constraints, solved to `∅`. Result: `compose : ∀α β γ ε1 ε2. (β --ε2--> γ) --∅--> (α --ε1--> β) --∅--> (α --{ε1, ε2}--> γ)`. The composite's effect is the union of the two functions' effects.

**Problem 4 (regions).** Which of these are accepted by the Tofte–Talpin rules? Justify each. (a) `letregion ρ1 in (#1 ((1, 2) at ρ1) + 3)`; (b) `letregion ρ1 in λy. y at ρ1`; (c) `letregion ρ1 in let x = (1, 2) at ρ1 in λy. (#2 x + y) at ρ0`; (d) `letregion ρ1 in let x = (1, 2) at ρ1 in (λy. y at ρ1) (#1 x)`.

**Solution.** (a) Accepted: the body has type `int` and effect `{put(ρ1), get(ρ1)}`; ρ1 is masked. (b) Rejected: the closure is allocated in ρ1, so the result type `(int --∅--> int, ρ1)` mentions ρ1. (c) Rejected: the closure lives in ρ0, but its latent effect `{get(ρ1)}` mentions ρ1. (d) Accepted: the closure in ρ1 is created and called inside the region; the result is `int`, and the effect `{put(ρ1), get(ρ1)}` is masked.

**Problem 5 (dangling pointers).** Explain why the program `letregion ρ1 in let x = (3, 4) at ρ1 in λy. (let z = x in y) at ρ0` is accepted, what is dangerous about it, and why the type system is still sound.

**Solution.** Binding `z = x` has no effect (variables have effect `∅`), so the closure's latent effect is `∅` and its type `(int --∅--> int, ρ0)` does not mention ρ1; R-Reg accepts. After `letregion` ends, the closure's environment holds a pointer into the dead region ρ1. Soundness is about accesses: every future `get`/`put` is in the remaining computation's effect, which mentions only live regions, and calling the closure performs no `get(ρ1)`. The danger is to anything that follows pointers without regard to effects, such as a tracing garbage collector or a debugger.

**Problem 6 (polymorphic recursion).** In Example D, suppose region polymorphism were restricted to be *monomorphic inside the recursive definition* (the recursive call must use the same ρ as the outer call). Where would the intermediate pairs be allocated, and what happens to memory use for `sum (n, 0)`?

**Solution.** The recursive call's argument would have to be in ρ (the region of the outer argument), so the pair would be written `(... ) at ρ` and no inner `letregion` could be introduced (ρ is free in the environment). All n intermediate pairs would live in ρ until the outermost caller's region dies: memory grows linearly in n. With polymorphic recursion each level's pair is in its own region ρ', freed as that level returns.

**Problem 7 (value flow).** Using labelled types with subtyping but monomorphic `let`, compute the label set of `k` in `let ap = λ¹f. f in let k = ap (λ²a. a) in let m = ap (λ³b. b) in k`. How does label polymorphism change the answer?

**Solution.** `ap : (T → T)^{1}` for one `T = (int → int)^L`. The two calls require `{2} ⊆ L` and `{3} ⊆ L`; the least solution is `L = {2, 3}`, so `k : (int → int)^{2,3}`. With `ap : ∀L. ((int → int)^L → (int → int)^L)^{1}`, the first call instantiates `L = {2}`, so `k : (int → int)^{2}`, which is exact.

**Problem 8 (region inference).** Run the last step of region inference (letregion insertion) on `λx. let p = (x, x) at ρ2 in #1 p` stored at ρ0, where ρ2 is the region variable inferred for the pair. Where is `letregion ρ2` placed, and what is the function's type?

**Solution.** Inside the body, the `let` has effect `{put(ρ2), get(ρ2)}` and type `int`; the environment is `x : int`, which does not mention ρ2. So `letregion ρ2` wraps the `let`: `λx. letregion ρ2 in let p = (x, x) at ρ2 in #1 p at ρ0`. The latent effect after masking is `∅`, and the function's type is `(int --∅--> int, ρ0)` with creation effect `{put(ρ0)}`. Each call creates and frees its own temporary region.

## Check yourself

An effect says a closure may read region r. Can a caller invoke it after r is released? No. The read is part of the closure's latent effect, so r appears in the closure's type, and R-Reg refuses to end r's `letregion` while the closure is still in scope (Example C). A pointer to r that is never read is a different matter (3.6, dangling-pointer subtlety).

## Paired lab

Infer simple region read effects and check lifetime escape. These labs are small, original models, not full implementations of the chapter calculi.

- [Python source](../examples/python/03-effects-and-regions.py)
- [Rust source](../examples/rust/03-effects-and-regions.rs)
