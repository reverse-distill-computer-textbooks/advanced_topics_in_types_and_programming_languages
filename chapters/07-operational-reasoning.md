# 7. Typed Operational Reasoning

Original study notes keyed to the chapter by Andrew Pitts. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

## Learning outcomes

After working through this note you should be able to:

- State the definition of contextual (observational) equivalence for a typed call-by-value language, explain why it is the right notion of program equality, and explain why it is hard to prove directly.
- Use the frame-stack semantics and the termination relation ⟨S, e⟩↓, and prove simple equivalences (β-value, CBV η for values) with ciu-equivalence.
- Define the ⊤⊤-closure ("biorthogonal") operation on relations, prove its basic properties, and write out the operationally based logical relation Δ for a polymorphic language with records, ∀, ∃ and recursive functions.
- Explain the proof structure ≅ctx ⊆ ≅ciu ⊆ Δ ⊆ ≅ctx, including how recursion is handled.
- Apply the extensionality principles and relational parametricity to derive free theorems (for example the inhabitants of ∀α. α → α) and to prove representation independence of abstract data types (∃-packages).

Notation used throughout: e ⇓ v means "e evaluates to the value v", e⇓ means "e terminates", e⇑ means "e diverges", ≅ is contextual equivalence, and Ω_τ is a divergent term of type τ. Math is written in plain Unicode.

## 7.1 Why reason operationally

Compilers, refactoring tools and programmers all rely on facts such as "these two pieces of code are interchangeable". The precise meaning of "interchangeable" is **contextual equivalence**: no program that uses one of them can tell it apart from the other. There are two broad ways to justify such facts:

- **Denotational**: give a mathematical model (domains, relations over domains) and show the two terms denote the same element. This is powerful, but building a model in which equality coincides with contextual equivalence (a fully abstract model) is hard for a language with polymorphism and recursion.
- **Operational** (this chapter): work directly with the evaluation relation of the language. Everything is defined from syntax and reduction rules, so the meta-theory is elementary (induction on derivations, no domain theory), and recursion and divergence are handled explicitly.

The payoff in a typed language is that types restrict contexts. A client of an abstract type ∃α.τ cannot inspect the hidden representation, so two quite different implementations can be contextually equivalent. Proving this is **representation independence**. Its polymorphic cousin is **relational parametricity** (Reynolds), whose consequences are Wadler-style **free theorems**.

## 7.2 Roadmap of the theory

```text
   contextual equivalence ≅ctx      (the notion we care about; quantifies over ALL contexts)
            │  ⊆  easy: a frame stack plus a closing substitution is a special context
            ▼
   ciu-equivalence ≅ciu            (only "closed instantiations of uses": stacks + substitutions)
            │  ⊆  Δ is closed under replacing a term by a ciu-equivalent one
            ▼
   logical relation Δ              (defined by induction on types, using ⊤⊤-closure)
            │  ⊆  fundamental property ⇒ Δ is a congruence; ⊤⊤ ⇒ Δ is adequate
            ▼
   contextual equivalence ≅ctx
```

The cycle shows that all three relations coincide. In practice: to **disprove** an equivalence, give one distinguishing context; to **prove** one, use ciu for "local" facts such as β-steps, or the logical relation for anything involving functions, polymorphism or abstract types, usually through the derived extensionality principles of 7.7.

## 7.3 Motivating examples

These are the kinds of questions the theory answers.

1. **Counters.** Type `Counter = ∃α. {zero : α, inc : α → α, get : α → int}`.
   - Package A: α = int, zero = 0, inc = λx. x + 1, get = λx. x.
   - Package B: α = int, zero = 0, inc = λx. x − 1, get = λx. −x.

   The stored integers differ (A stores 3 where B stores −3), yet no client can tell. Proved in Worked Example 7.3.
2. **Booleans as integers.** `∃α. {tt : α, ff : α, not : α → α, test : α → bool}` implemented by bool, or by int with tt = 1, ff = 0 and "any non-zero integer means true". The representation relation is many-to-one (Practice Problem 6).
3. **Polymorphic identity.** What can a closed value of type ∀α. α → α do? Without recursion it can only be the identity. With recursion it can also diverge, at two different moments (Worked Example 7.2).
4. **A non-example.** In call-by-value, `(λx:int. 0) e` is *not* equivalent to `0` in general: take e = Ω_int.

## 7.4 The language (called PolyFix in these notes)

A call-by-value language with possibly recursive functions, records, booleans and integers, and System-F-style ∀ and ∃ types.

```text
Types     τ ::= α | bool | int | τ → τ | {ℓ1:τ1, …, ℓn:τn} | ∀α.τ | ∃α.τ
Terms     e ::= x | true | false | if e then e else e | n | e op e
              | fun f(x:τ):τ' = e            (recursive function; f may occur in e)
              | e e | {ℓ1=e1, …, ℓn=en} | e.ℓ
              | Λα.e | e τ | pack τ, e as ∃α.τ' | open e as α, x in e
Values    v ::= true | false | n | fun f(x:τ):τ' = e | {ℓ1=v1, …, ℓn=vn}
              | Λα.e | pack τ, v as ∃α.τ'
```

Ordinary λx:τ. e abbreviates `fun f(x:τ):τ' = e` with f not free in e, and `e1; e2` abbreviates `(λ_. e2) e1`. A divergent term at any type: `Ω_τ = (fun f(x:{}):τ = f x) {}`.

Selected typing rules (Γ holds both type variables and term variables):

```text
          Γ, f:τ→τ', x:τ ⊢ e : τ'                    Γ ⊢ e1 : τ→τ'    Γ ⊢ e2 : τ
(T-Fun) ───────────────────────────────── (T-App) ──────────────────────────────
         Γ ⊢ fun f(x:τ):τ' = e : τ → τ'                   Γ ⊢ e1 e2 : τ'

            Γ, α ⊢ e : τ                       Γ ⊢ e : ∀α.τ    ftv(τ') ⊆ Γ
(T-TAbs) ────────────────────    (T-TApp) ──────────────────────────────────
          Γ ⊢ Λα.e : ∀α.τ                     Γ ⊢ e τ' : τ[τ'/α]

             Γ ⊢ e : τ[τ'/α]                     Γ ⊢ e1 : ∃α.τ   Γ, α, x:τ ⊢ e2 : τ2   α ∉ ftv(τ2)
(T-Pack) ───────────────────────────────── (T-Open) ───────────────────────────────────────────
          Γ ⊢ pack τ', e as ∃α.τ : ∃α.τ              Γ ⊢ open e1 as α, x in e2 : τ2
```

The side condition α ∉ ftv(τ2) in T-Open is what stops the hidden type from leaking out of its scope.

### Reductions and frame stacks

Basic reductions (redex r → r'):

```text
if true then e1 else e2 → e1        if false then e1 else e2 → e2      n1 op n2 → n (the arithmetic result)
(fun f(x:τ):τ' = e) v  → e[v/x, (fun f(x:τ):τ' = e)/f]
{…, ℓ=v, …}.ℓ          → v
(Λα.e) τ               → e[τ/α]
open (pack τ, v as ∃α.τ') as α, x in e → e[τ/α, v/x]
```

Instead of evaluation contexts, the development uses **frame stacks**. An evaluation frame is a term with one hole in evaluation position:

```text
F ::= (− e) | (v −) | if − then e1 else e2 | (− op e) | (v op −) | −.ℓ | − τ
    | {ℓ1=v1, …, ℓi=−, ℓi+1=ei+1, …} | pack τ, − as ∃α.τ' | open − as α, x in e
S ::= Id | S ∘ F            (a stack is a list of frames; the last frame is the innermost)
```

A stack stands for the evaluation context obtained by plugging its frames into each other. The machine state is a pair ⟨S, e⟩, and **termination** ⟨S, e⟩↓ is defined inductively:

```text
                        ⟨S, F[v]⟩↓              ⟨S∘F, e⟩↓   (e not a value)       r → r'   ⟨S, r'⟩↓
(↓Id) ⟨Id, v⟩↓  (↓Pop) ───────────  (↓Push) ──────────────────────────  (↓Red) ──────────────────
                        ⟨S∘F, v⟩↓               ⟨S, F[e]⟩↓                           ⟨S, r⟩↓
```

Read bottom-up, the rules are a deterministic abstract machine: pop a frame when the focus is a value, push a frame when the focus is a compound non-value, reduce when the focus is a redex. For a closed term, e⇓ iff ⟨Id, e⟩↓.

Two lemmas you will use constantly:

- **(L-Frame)** ⟨S, F[e]⟩↓ ⇔ ⟨S∘F, e⟩↓ for every term e. (If e is not a value this is ↓Push and its inversion; if e is a value it is ↓Pop and its inversion.)
- **(L-Eval)** ⟨S, e⟩↓ ⇔ ∃v. (e ⇓ v and ⟨S, v⟩↓). In particular, if e⇑ then ⟨S, e⟩↓ fails for every S. (Proof: induction on derivations; the machine must reduce e to a value on top of S before it can touch S.)

## 7.5 Contextual equivalence

### Definition

A context C[−] is a term with a hole, possibly under binders and possibly occurring several times. For Γ ⊢ e1 : τ and Γ ⊢ e2 : τ:

```text
Γ ⊢ e1 ≅ctx e2 : τ   iff   for every context C[−] such that ∅ ⊢ C[e1] : τ' and ∅ ⊢ C[e2] : τ'
                           (for some type τ'),   C[e1]⇓  ⇔  C[e2]⇓.
```

Observing only termination is enough. To observe "the result is the integer 3" use the context `if C[−] = 3 then 0 else Ω_int`; to observe a boolean use `if C[−] then 0 else Ω_int`. Only **well-typed** contexts count, and that is exactly why abstraction works: a context cannot apply integer addition to a value of abstract type α.

Key properties (exam favourites):

- ≅ctx is an equivalence relation and a **congruence**: it is compatible with every term constructor, so e1 ≅ e2 implies C[e1] ≅ C[e2].
- It is **adequate**: for closed terms, e1 ≅ e2 implies (e1⇓ ⇔ e2⇓).
- It is the **largest** adequate congruence. So any adequate congruence you can build is a sound proof method for ≅ctx.

### Why it is hard to prove directly

To show e1 ≅ e2 you must consider every context. Induction on the structure of C does not go through: a context may put the hole under a binder (`fun g(y) = … − …`), duplicate it, pass the resulting function to an unknown function, store it in a record, pack it, and call it recursively an unbounded number of times. An induction hypothesis about a smaller context says nothing about how the surrounding program will later use the function it built. We need a relation that is (a) closed under all constructs and (b) checkable by looking at behaviour. ciu-equivalence and Δ provide this.

Disproving is easy: exhibit one context. Testing many contexts (the paired lab runs 729 traces) can only ever disprove. It never proves an equivalence quantified over all contexts.

### Kleene equivalence is too fine

For closed terms, Kleene equivalence says e1 ≅kl e2 iff for all values v, e1 ⇓ v ⇔ e2 ⇓ v (the same syntactic result, or both diverge). It is fine at ground types but wrong at function types: `fun f(x:int):int = x + 0` and `fun f(x:int):int = x` are different values, so not Kleene-equivalent, but they are contextually equivalent. We must compare *uses* of values, not their syntax.

### ciu-equivalence

"ciu" stands for **c**losed **i**nstantiations of **u**ses (Mason and Talcott's terminology).

```text
Γ ⊢ e1 ≅ciu e2 : τ   iff   for every closing substitution σ (closed types for the type variables of Γ,
                           closed values of the right types for the term variables of Γ)
                           and every well-typed frame stack S accepting τσ:
                               ⟨S, e1σ⟩↓  ⇔  ⟨S, e2σ⟩↓.
```

Compared with contexts, a stack places the term in evaluation position exactly once, and a substitution closes it with values. Only these "uses" are tested.

**Theorem (ciu).** Γ ⊢ e1 ≅ctx e2 : τ ⇔ Γ ⊢ e1 ≅ciu e2 : τ.

- (⇒) is easy. Say Γ = x:τ1 (the general case is the same). Given σ = [u/x] and a stack S, use the context `C[−] = S[(λx:τ1. −) u]`. By L-Frame and one β-step, ⟨Id, C[e]⟩↓ ⇔ ⟨S, (λx.e) u⟩↓ ⇔ ⟨S, e[u/x]⟩↓. So ctx-equivalent terms are ciu-equivalent. Type variables are closed the same way, with Λα.− applied to a type.
- (⇐) is the hard direction: it amounts to proving that ≅ciu is a congruence. One route is Howe's method. The route in this chapter's development is through the logical relation (7.6) and the cycle of 7.2.

### Worked Example 7.1: β-value is a contextual equivalence; general β is not

Claim. Write F for `fun f(x:τ):τ' = e`. If Γ ⊢ F v : τ' with v a value, then

```text
Γ ⊢ F v  ≅ctx  e[v/x, F/f] : τ'.
```

Proof via ciu. Fix a closing σ and a stack S. Substitution commutes with the redex, so (F v)σ = (Fσ)(vσ) is a redex that reduces in one step to (e[v/x, F/f])σ.

1. (⇐) If ⟨S, (e[v/x,F/f])σ⟩↓ then ⟨S, (F v)σ⟩↓ by rule ↓Red.
2. (⇒) If ⟨S, (F v)σ⟩↓, the last rule of its derivation must be ↓Red: the term is not a value, and ↓Push does not apply because both immediate subterms are values. Reduction is deterministic, so the premise is ⟨S, (e[v/x,F/f])σ⟩↓.

So the two terms are ciu-equivalent, hence contextually equivalent. The same argument shows that **every reduction step is a contextual equivalence**: e → e' implies e ≅ e'.

Non-example: `(λx:int. 0) Ω_int` versus `0`. The empty context distinguishes them: the first diverges because CBV evaluates the argument first; the second terminates. So β with non-value arguments fails in call-by-value.

### CBV η holds only for values

For a value v of type τ → τ', `v ≅ λx:τ. v x` holds (by function extensionality in 7.7: applied to any value u, both sides reduce to v u). For a general term e it fails: `Ω_{int→int}` diverges, but `λx:int. Ω_{int→int} x` is a value, so the empty context distinguishes them.

## 7.6 An operationally based logical relation

### Relations, stacks, and ⊤⊤-closure

For closed types τ1, τ2 let **Rel(τ1, τ2)** be the set of all relations r between closed values of type τ1 and closed values of type τ2.

```text
For r ∈ Rel(τ1,τ2):
  r^⊤   = { (S1,S2) |  ∀(v1,v2) ∈ r.   ⟨S1,v1⟩↓ ⇔ ⟨S2,v2⟩↓ }     stacks that cannot tell r-related values apart
  r^⊤⊤  = { (e1,e2) |  ∀(S1,S2) ∈ r^⊤. ⟨S1,e1⟩↓ ⇔ ⟨S2,e2⟩↓ }     closed terms of types τ1 and τ2

r is ⊤⊤-closed   iff   r = r^⊤⊤ ∩ (Values × Values).
```

This "orthogonal of the orthogonal" pattern is often called biorthogonality. The ⊤⊤-closure of a relation on values is a relation on *terms*: it says when two computations "behave like r-related values".

Basic facts (Practice Problem 3 asks you to prove them):

- (⊤1) r ⊆ r^⊤⊤. If (v1,v2) ∈ r and (S1,S2) ∈ r^⊤, the definition of r^⊤ gives exactly ⟨S1,v1⟩↓ ⇔ ⟨S2,v2⟩↓.
- (⊤2) r ⊆ r' implies r'^⊤ ⊆ r^⊤ (more pairs to respect, so fewer stacks qualify). Hence (−)^⊤⊤ is monotone.
- (⊤3) r^⊤⊤⊤ = r^⊤.
- (⊤4) (Id, Id) ∈ r^⊤ for every r, because ⟨Id, v⟩↓ always holds. Hence (e1,e2) ∈ r^⊤⊤ implies e1⇓ ⇔ e2⇓.

**Characterisation lemma.** If r is ⊤⊤-closed, then for closed terms

```text
(e1,e2) ∈ r^⊤⊤  ⇔  (e1⇑ and e2⇑)  or  (e1 ⇓ v1, e2 ⇓ v2 and (v1,v2) ∈ r).
```

Proof. (⇐) If both diverge, then by L-Eval neither ⟨S1,e1⟩↓ nor ⟨S2,e2⟩↓ ever holds, so the biconditional is true for every stack pair. If ei ⇓ vi with (v1,v2) ∈ r, then ⟨Si,ei⟩↓ ⇔ ⟨Si,vi⟩↓ by L-Eval, and (S1,S2) ∈ r^⊤ makes the two sides agree. (⇒) By ⊤4, both terminate or both diverge. If e1 ⇓ v1 and e2 ⇓ v2, L-Eval shows that (v1,v2) passes the same stack tests as (e1,e2), so (v1,v2) ∈ r^⊤⊤. They are values and r is ⊤⊤-closed, so (v1,v2) ∈ r. ∎

So for ⊤⊤-closed relations, r^⊤⊤ is the familiar "both diverge, or both converge to related values". Defining it via stacks is what gives, for free, the closure properties needed for recursion (below) and for the proof that Δ = ≅ctx.

**Example: the identity relation on int is ⊤⊤-closed.** Let r = {(n,n)}. Suppose (n, m) ∈ r^⊤⊤ with n ≠ m. The stack S whose frames build `if (− = n) then 0 else Ω_int` respects r: on a pair (k,k) both sides behave identically. But ⟨S, n⟩↓ holds while ⟨S, m⟩↓ fails, so (S,S) ∈ r^⊤ distinguishes n from m. Contradiction. Hence r^⊤⊤ ∩ Values² = r. The same trick works for bool.

**Graph lemma.** For any closed value h : τ1 → τ2, the relation `r_h = {(u, w) | h u ≅ctx w}` is ⊤⊤-closed.

Proof. For any stack S of the right type, the pair (S ∘ (h −), S) is in r_h^⊤: for (u,w) ∈ r_h, ⟨S∘(h −), u⟩↓ ⇔ ⟨S, h u⟩↓ ⇔ ⟨S, w⟩↓, by L-Frame and then by ciu applied to h u ≅ w. Now if (u,w) ∈ r_h^⊤⊤, testing it on these stack pairs gives ⟨S, h u⟩↓ ⇔ ⟨S, w⟩↓ for all S. That is h u ≅ciu w, hence h u ≅ctx w, so (u,w) ∈ r_h. ∎

This lemma makes free theorems usable: graphs of functions are legal relations to instantiate ∀ with. Taking h to be the identity shows that ≅ctx restricted to values is ⊤⊤-closed.

### Definition of the logical relation Δ

Let τ be a type whose free type variables are among ᾱ = α1 … αn. Given closed types ρ̄1, ρ̄2 and ⊤⊤-closed relations r̄ with ri ∈ Rel(ρ1i, ρ2i), define Δ_τ(r̄) ∈ Rel(τ[ρ̄1/ᾱ], τ[ρ̄2/ᾱ]) by induction on τ:

```text
Δ_αi(r̄)              = ri
Δ_bool(r̄)            = {(true,true), (false,false)}
Δ_int(r̄)             = {(n,n) | n an integer}
Δ_{ℓ1:σ1,…,ℓk:σk}(r̄)  = {({ℓj = uj}, {ℓj = wj}) | ∀j. (uj, wj) ∈ Δ_σj(r̄)}
Δ_{σ→σ'}(r̄)          = {(v1,v2) | ∀(u1,u2) ∈ Δ_σ(r̄).  (v1 u1, v2 u2) ∈ Δ_σ'(r̄)^⊤⊤}
Δ_{∀α.σ}(r̄)          = {(v1,v2) | ∀ closed π1, π2, ∀ ⊤⊤-closed r ∈ Rel(π1,π2).
                                     (v1 π1, v2 π2) ∈ Δ_σ(r̄, r)^⊤⊤}
Δ_{∃α.σ}(r̄)          = ( {(pack π1, u1 as …, pack π2, u2 as …) |
                            ∃ ⊤⊤-closed r ∈ Rel(π1,π2). (u1,u2) ∈ Δ_σ(r̄, r)} )^⊤⊤ ∩ Values²
```

Points to notice:

- The function and ∀ clauses relate *applications* through the ⊤⊤-lifting, because applications are computations that may diverge.
- The ∀ clause quantifies over **all ⊤⊤-closed relations** between **all pairs of types**, not just identities. That is parametricity: a polymorphic value must behave uniformly with respect to any relation.
- The ∃ clause says two packages are related when *some* relation between the hidden representations makes the operations related. The outer ⊤⊤ makes the result ⊤⊤-closed.
- **Lemma:** every Δ_τ(r̄) is ⊤⊤-closed. (The base and variable cases are shown above; for → and ∀, build stacks that apply the value to related arguments or types; for records, use projection stacks; ∃ holds by construction.)

Extension to open terms. For Γ = ᾱ, x1:τ1, …, xm:τm:

```text
Γ ⊢ e1 Δ e2 : τ  iff  for all closed ρ̄1, ρ̄2, all ⊤⊤-closed r̄, and all (u1j,u2j) ∈ Δ_τj(r̄):
                      (e1[ρ̄1/ᾱ, ū1/x̄],  e2[ρ̄2/ᾱ, ū2/x̄])  ∈  Δ_τ(r̄)^⊤⊤.
```

### Fundamental property

**Theorem (fundamental property, or parametricity).** If Γ ⊢ e : τ then Γ ⊢ e Δ e : τ.

The proof is by induction on the typing derivation, with one **compatibility lemma** per typing rule. The recurring technique is **stack building**. The application case is written out below because it is the template for the others.

### Worked derivation: the application case

Assume (IH) Γ ⊢ e1 Δ e1 : σ → σ' and Γ ⊢ e2 Δ e2 : σ. Fix related closing substitutions. Write e1', e1'' for the two closed instances of e1 and e2', e2'' for those of e2, so (e1', e1'') ∈ (Δ_{σ→σ'})^⊤⊤ and (e2', e2'') ∈ (Δσ)^⊤⊤. Here Δσ abbreviates Δ_σ(r̄). Goal: (e1' e2', e1'' e2'') ∈ (Δσ')^⊤⊤. So take (S1, S2) ∈ (Δσ')^⊤ and show ⟨S1, e1' e2'⟩↓ ⇔ ⟨S2, e1'' e2''⟩↓.

```text
Step 1.  For function values (f1,f2) ∈ Δ_{σ→σ'}, the stack pair (S1∘(f1 −), S2∘(f2 −)) is in (Δσ)^⊤.
         For (u1,u2) ∈ Δσ:
           ⟨S1∘(f1 −), u1⟩↓ ⇔ ⟨S1, f1 u1⟩↓          (L-Frame)
                            ⇔ ⟨S2, f2 u2⟩↓          ((f1 u1, f2 u2) ∈ (Δσ')^⊤⊤ and (S1,S2) ∈ (Δσ')^⊤)
                            ⇔ ⟨S2∘(f2 −), u2⟩↓      (L-Frame)
Step 2.  Hence, for such (f1,f2):
           ⟨S1, f1 e2'⟩↓ ⇔ ⟨S1∘(f1 −), e2'⟩↓ ⇔ ⟨S2∘(f2 −), e2''⟩↓ ⇔ ⟨S2, f2 e2''⟩↓
         by L-Frame, then (e2', e2'') ∈ (Δσ)^⊤⊤ tested on the stacks of Step 1, then L-Frame.
Step 3.  By L-Frame, ⟨S1∘(− e2'), f1⟩↓ ⇔ ⟨S1, f1 e2'⟩↓, so Step 2 says exactly that
         (S1∘(− e2'), S2∘(− e2'')) ∈ (Δ_{σ→σ'})^⊤.
Step 4.  ⟨S1, e1' e2'⟩↓ ⇔ ⟨S1∘(− e2'), e1'⟩↓ ⇔ ⟨S2∘(− e2''), e1''⟩↓ ⇔ ⟨S2, e1'' e2''⟩↓
         by L-Frame, then (e1', e1'') ∈ (Δ_{σ→σ'})^⊤⊤ tested on the stacks of Step 3, then L-Frame. ∎
```

We never needed to know whether e1' or e2' terminate. The stacks carry "the rest of the computation", and ⊤⊤ does the bookkeeping. The order of the steps mirrors left-to-right CBV evaluation: function first, then argument.

### Handling recursion

The case `fun f(x:σ):σ' = e` is where operational methods have to work hardest. The definition of Δ_{σ→σ'} talks about applications of the function, and those applications unfold the function itself, so plain induction on types is not enough. The argument uses **finite approximants**:

```text
F0      = fun g(x:σ):σ' = g x               diverges on every argument
F(k+1)  = fun g(x:σ):σ' = e[Fk/f]           unfold the body k+1 times, then give up
F       = fun f(x:σ):σ' = e                 the real function
```

1. **Unwinding lemma** (operational, by induction on termination derivations): for any stack S and term e' with f free, ⟨S, e'[F/f]⟩↓ ⇔ ∃k. ⟨S, e'[Fk/f]⟩↓. A terminating run uses only finitely many unfoldings; conversely, an approximant run that terminates never reached its "give up" point, so it behaves as F.
2. By induction on k, using the outer induction hypothesis for the body e, the approximants on the two sides are related at σ → σ'. (k = 0: both always diverge, and divergent pairs lie in every r^⊤⊤.)
3. **Admissibility comes free with ⊤⊤.** Take related arguments (u1,u2) and (S1,S2) ∈ (Δσ')^⊤. If ⟨S1, F u1⟩↓ then by unwinding ⟨S1, Fk u1⟩↓ for some k. By step 2, ⟨S2, Fk' u2⟩↓ (Fk' is the k-th approximant on the right). By the easy half of unwinding, ⟨S2, F' u2⟩↓. The other direction is symmetric. So (F, F') ∈ Δ_{σ→σ'}.

Because ⊤⊤-relations are defined by termination, which is finitary, they are automatically closed under these limits of approximants. In a denotational setting you would have to impose admissibility on relations by hand.

### Theorem: Δ coincides with contextual equivalence

**Theorem.** Γ ⊢ e1 ≅ctx e2 : τ ⇔ Γ ⊢ e1 Δ e2 : τ.

Proof outline (the cycle of 7.2):

1. **≅ctx ⊆ ≅ciu**: shown in 7.5.
2. **≅ciu ⊆ Δ**: let e1 ≅ciu e2. By the fundamental property, e2 Δ e2. For related closing substitutions σ1, σ2 and (S1,S2) in the relevant ⊤-relation: ⟨S1, e1σ1⟩↓ ⇔ ⟨S1, e2σ1⟩↓ (ciu) ⇔ ⟨S2, e2σ2⟩↓ (e2 Δ e2). So e1 Δ e2.
3. **Δ ⊆ ≅ctx**: the compatibility lemmas make Δ a congruence, so e1 Δ e2 implies C[e1] Δ C[e2] for every context. For closed C[ei] at a closed type, ⊤4 gives C[e1]⇓ ⇔ C[e2]⇓. Hence e1 ≅ctx e2.

Corollary: the hard (⇐) direction of the ciu theorem.

## 7.7 Extensionality and parametricity

### Operational extensionality principles

From Δ = ≅ctx and the shape of each clause of Δ we read off, for closed values:

```text
(Ext-Base)   at bool/int:          v1 ≅ v2  ⇔  v1 = v2
(Ext-Rec)    at {ℓj : σj}:         v1 ≅ v2  ⇔  ∀j. v1.ℓj ≅ v2.ℓj
(Ext-Fun)    at σ → σ':            v1 ≅ v2  ⇔  ∀ closed values u : σ.  v1 u ≅ v2 u
(Ext-∀)      at ∀α.σ:              v1 ≅ v2  ⇔  ∀ closed types π.  v1 π ≅ v2 π
(Ext-∃)      at ∃α.σ:              pack π1, u1 ≅ pack π2, u2   IF  there is a ⊤⊤-closed r ∈ Rel(π1,π2)
                                   with (u1,u2) ∈ Δ_σ(r)
```

Why Ext-Fun (⇐) holds: let (u1,u2) ∈ Δ_σ, that is u1 ≅ u2. Then v1 u1 ≅ v2 u1 (hypothesis) and v2 u1 ≅ v2 u2 (congruence), so v1 u1 ≅ v2 u2, which is the → clause of Δ. Ext-Fun tests only **values** u: in CBV a non-value argument is evaluated first, so values are enough. Ext-∀ (⇐) is similar: (v2 π1, v2 π2) ∈ Δ_σ(r)^⊤⊤ by the fundamental property, and v1 π1 ≅ v2 π1 lets us replace the left component.

The ∀ clause with arbitrary relations gives much more than Ext-∀: it gives **relational parametricity**, from which free theorems follow. The ∃ clause gives the **representation independence** principle Ext-∃.

Recipe for a free theorem:

1. Write down the fundamental property for the polymorphic value: (v, v) ∈ Δ_{∀α.σ}.
2. Instantiate α with two types and a well-chosen ⊤⊤-closed relation, typically the graph r_h of a function (graph lemma).
3. Unfold Δ_σ and use the characterisation lemma ("both diverge, or both converge to related values") at each application.
4. Translate "related by r_h" back into a contextual equivalence.

### Worked Example 7.2: the inhabitants of ∀α. α → α

Claim: every closed value v : ∀α. α → α is contextually equivalent to exactly one of

```text
(a)  Λα. Ω_{α→α}          diverges as soon as it is instantiated
(b)  Λα. λx:α. Ω_α        instantiation succeeds, application diverges
(c)  Λα. λx:α. x          the identity
```

Proof.

1. Fix any closed type π and closed value u : π. Let unit = {}, the empty record type, whose only closed value is {}. Define r = {({}, w) | w ≅ctx u} ∈ Rel(unit, π). This is the graph r_h of h = λ_:unit. u, so it is ⊤⊤-closed.
2. Fundamental property: (v, v) ∈ Δ_{∀α.α→α}. Instantiate with unit, π and r: (v unit, v π) ∈ Δ_{α→α}(r)^⊤⊤.
3. Apply the characterisation lemma. Whether v unit terminates depends only on v, not on π or u.
   - If v unit ⇑ then v π ⇑, for every π. Two divergent closed terms are ciu-equivalent (L-Eval), so v π ≅ (Λα.Ω_{α→α}) π for every π, and by Ext-∀ v ≅ (a).
   - Otherwise v unit ⇓ g1 and v π ⇓ g2 with (g1, g2) ∈ Δ_{α→α}(r). Since ({}, u) ∈ r, we get (g1 {}, g2 u) ∈ r^⊤⊤.
4. Apply the characterisation lemma again. Whether g1 {} terminates also depends only on v.
   - If g1 {} ⇑ then g2 u ⇑ for every π and u. By Ext-Fun, v π ≅ g2 ≅ λx:π. Ω_π ≅ (b) π, and by Ext-∀ v ≅ (b).
   - If g1 {} ⇓ {} then g2 u ⇓ w with ({}, w) ∈ r, that is w ≅ u. So v π u ≅ u for every π and u. By Ext-Fun v π ≅ λx:π. x, and by Ext-∀ v ≅ (c).
5. The three are pairwise inequivalent. The context `(λy:int→int. 0) (− int)` terminates for (b) and (c) but not (a). The context `(− int) 5` terminates for (c) only. ∎

Without fix only (c) would remain: recursion adds exactly the divergent options.

### Worked Example 7.3: representation independence of counters

Packages from 7.3: `A = pack int, {zero=0, inc=λx.x+1, get=λx.x}` and `B = pack int, {zero=0, inc=λx.x−1, get=λx.−x}`, both of type `∃α.{zero:α, inc:α→α, get:α→int}`. Integers are mathematical integers here; with fixed-width arithmetic, overflow behaviour would also have to be checked.

1. Choose r = {(n, −n) | n an integer} ∈ Rel(int, int). It is the graph of h = λx:int. −x (h n ≅ m iff m = −n, by Ext-Base), so it is ⊤⊤-closed.
2. Check that the records of operations are in Δ_σ(r), where σ = {zero:α, inc:α→α, get:α→int}, field by field:
   - zero: (0, 0) ∈ r, since −0 = 0. ✓
   - inc: take (n, −n) ∈ r. A's inc n ⇓ n+1. B's inc (−n) ⇓ −n−1 = −(n+1). The results are in r, so the applications are in r^⊤⊤. ✓
   - get: take (n, −n) ∈ r. A's get n ⇓ n. B's get (−n) ⇓ −(−n) = n. Equal integers are in Δ_int. ✓
3. By Ext-∃, A ≅ctx B.

Sanity check with a client: `open − as α, c in c.get (c.inc (c.inc c.zero))` returns 2 for A. For B: zero = 0, inc gives −1, inc gives −2, get gives 2. Same.

A failing variant: B' = `pack int, {zero=0, inc=λx.x−1, get=λx.x}`. No relation can work: get forces related pairs to be equal integers, but inc applied to the related pair (0,0) forces (1, −1) to be related. The client above distinguishes them (2 versus −2).

### Worked Example 7.4: a free theorem with a totality side-condition

Let v : ∀α. (α → α) → α → α (the shape of a Church numeral). Let h : π1 → π2 be a closed value that is **total** (h u terminates for every value u), and let g1 : π1 → π1 and g2 : π2 → π2 satisfy h (g1 u) ≅ g2 (h u) for every u. Then for every u : π1:

```text
h (v π1 g1 u)  ≅ctx  v π2 g2 (h u)
```

Derivation.

1. Use r = r_h (graph lemma). Because h is total, for each u there is a w with h u ⇓ w, and then (u, w) ∈ r.
2. Show (g1, g2) ∈ Δ_{α→α}(r). Take (u, w) ∈ r. By congruence and the hypothesis, g2 w ≅ g2 (h u) ≅ h (g1 u).
   - If g1 u ⇑ then h (g1 u) ⇑ (CBV evaluates the argument first), so g2 w ⇑: both diverge.
   - If g1 u ⇓ u' then h (g1 u) ≅ h u', which terminates with some w' by totality. So g2 w ⇓ w'' with w'' ≅ w' ≅ h u', i.e. (u', w'') ∈ r. ✓
3. Fundamental property at π1, π2 and r, then apply to (g1, g2) and (u, w), using the characterisation lemma after each application: either v π1 g1 u and v π2 g2 w both diverge, or they converge to u'' and w'' with h u'' ≅ w''.
4. In the first case both sides of the claim diverge. In the second, h (v π1 g1 u) ≅ h u'' ≅ w'' ≅ v π2 g2 w ≅ v π2 g2 (h u). ∎

Totality was used in step 2. If h u' could diverge while g2 w terminates, the pair would not be in r^⊤⊤. This is the CBV analogue of the strictness side-conditions on free theorems in lazy languages with fix: **recursion weakens free theorems**, and the side-conditions record exactly how.

## 7.8 Limits, effects, and testing

- The results here are for a **pure**, deterministic CBV language in which the only observable effect is non-termination. L-Eval and the characterisation lemma rely on determinism.
- With **mutable state**, ciu must also quantify over stores, and logical relations must be indexed by "worlds" that describe invariants on the heap (Kripke-style relations). Familiar pure laws can fail: two functions that return the same values are no longer equivalent if one of them also writes to a shared reference. Local state can still be hidden, but proving it needs those richer relations (companion material).
- Any effect a context can observe (exceptions, output, evaluation order of arguments) becomes part of "behaviour", so every extensionality law must be re-justified for it.
- Bounded testing, as in the paired lab, explores finitely many contexts. It finds counterexamples but is not a proof.

## Common mistakes and exam traps

- **Forgetting that contexts must be well-typed.** The whole point of abstraction is that ill-typed "contexts" (for example adding 1 to a value of abstract type) do not count.
- **Using full β or η in CBV.** β needs a value argument; η needs a value function. Ω is the standard counterexample for both.
- **Thinking a finite set of tests proves ≅.** It can only disprove.
- **Defining the function clause on syntactically equal arguments.** The clause quantifies over all *related* arguments (u1,u2) ∈ Δσ. That is what makes the relation compositional.
- **Quantifying over arbitrary relations in ∀.** In this setting the quantification is over ⊤⊤-closed relations; arbitrary relations are not closed under ≅ and the proofs break. Use the graph lemma to produce legal ones.
- **Forgetting divergence in free theorems.** With fix, ∀α.α→α has three inhabitants up to ≅, not one, and the Church-numeral free theorem needs h to be total.
- **Mixing up r^⊤ (pairs of stacks) and r^⊤⊤ (pairs of terms).**
- **Assuming Kleene equivalence works at higher types.** It compares function values syntactically and is too fine.

## Cheat sheet

```text
⟨S,e⟩↓ rules:  ⟨Id,v⟩↓;  ⟨S∘F,v⟩↓ ⇐ ⟨S,F[v]⟩↓;  ⟨S,F[e]⟩↓ ⇐ ⟨S∘F,e⟩↓ (e non-value);  ⟨S,r⟩↓ ⇐ r→r', ⟨S,r'⟩↓
L-Frame:  ⟨S,F[e]⟩↓ ⇔ ⟨S∘F,e⟩↓          L-Eval:  ⟨S,e⟩↓ ⇔ ∃v. e⇓v ∧ ⟨S,v⟩↓

≅ctx : all well-typed contexts, observe termination; the largest adequate congruence
≅ciu : all closing value substitutions σ and stacks S: ⟨S,e1σ⟩↓ ⇔ ⟨S,e2σ⟩↓
Theorem: ≅ctx = ≅ciu = Δ;  every reduction step is an equivalence

r^⊤ = stack pairs agreeing on r-related values;  r^⊤⊤ = term pairs agreeing on all r^⊤ stack pairs
r ⊆ r^⊤⊤;   r^⊤⊤⊤ = r^⊤;   (Id,Id) ∈ r^⊤
r ⊤⊤-closed ⇒ (e1,e2) ∈ r^⊤⊤ ⇔ both ⇑, or both ⇓ to r-related values
Graph lemma: {(u,w) | h u ≅ w} is ⊤⊤-closed for any closed function value h

Δ_α = r;  Δ_int, Δ_bool = identity;  records fieldwise
Δ_{σ→σ'} = {(v1,v2) | related args give applications in Δσ'^⊤⊤}
Δ_{∀α.σ} = {(v1,v2) | ∀π1,π2, ∀ ⊤⊤-closed r. (v1 π1, v2 π2) ∈ Δσ(r)^⊤⊤}
Δ_{∃α.σ} = (packs whose contents are Δσ(r)-related for SOME ⊤⊤-closed r)^⊤⊤
Fundamental property: Γ ⊢ e:τ ⇒ e Δ e.   Recursion: approximants + unwinding + ⊤⊤ admissibility

Extensionality: functions on values; ∀ on types; records fieldwise; ∃ via a simulation relation
CBV β only for value arguments;  CBV η only for value functions
∀α.α→α up to ≅:  Λα.Ω,  Λα.λx.Ω,  Λα.λx.x
```

## Practice problems

**Problem 1 (recall).** Define Γ ⊢ e1 ≅ctx e2 : τ. Explain why it is enough to observe termination even if we really want to compare integer results, and name three properties that characterise ≅ctx.

**Solution.** For all well-typed closing contexts C, C[e1]⇓ ⇔ C[e2]⇓. To observe "the result is k" at int, wrap the program in `if − = k then 0 else Ω_int`, which terminates iff the result is k; so comparing results reduces to comparing termination. ≅ctx is a congruence, it is adequate (closed equivalent terms agree on termination), and it is the largest relation with both properties.

**Problem 2 (CBV laws).** For each pair, say whether it is a contextual equivalence and justify: (a) `(λx:int. 0) 5` vs `0`; (b) `(λx:int. 0) e` vs `0` for an arbitrary closed e : int; (c) `v` vs `λx:int. v x` for a closed value v : int → int; (d) `e` vs `λx:int. e x` for an arbitrary closed e : int → int.

**Solution.** (a) Yes: it is one β-value step, and every reduction step is a contextual equivalence (Worked Example 7.1). (b) Not in general: with e = Ω_int the left side diverges in the empty context while 0 terminates. It does hold for every terminating e: if e ⇓ n then (λx.0) e ≅ (λx.0) n ≅ 0, using that reductions are equivalences and congruence. (c) Yes: both are values, and for any value u, `(λx. v x) u → v u`, so they agree on all value arguments and Ext-Fun applies. (d) No: e = Ω_{int→int} diverges, while `λx. Ω_{int→int} x` is a value.

**Problem 3 (⊤⊤ algebra).** Prove (i) r ⊆ r^⊤⊤, (ii) r ⊆ r' ⇒ r'^⊤ ⊆ r^⊤, (iii) r^⊤⊤⊤ = r^⊤, (iv) (Id, Id) ∈ r^⊤.

**Solution.** (i) Let (v1,v2) ∈ r. For any (S1,S2) ∈ r^⊤, the definition of r^⊤ applied to the pair (v1,v2) gives ⟨S1,v1⟩↓ ⇔ ⟨S2,v2⟩↓. So (v1,v2) ∈ r^⊤⊤. (ii) A stack pair that respects every pair in r' respects every pair in the smaller r. (iii) The argument of (i) works with stacks and terms swapped, so r^⊤ ⊆ (r^⊤)^⊤⊤ = r^⊤⊤⊤. Conversely, (i) gives r ⊆ r^⊤⊤, and (ii) turns this into (r^⊤⊤)^⊤ ⊆ r^⊤, that is r^⊤⊤⊤ ⊆ r^⊤. (iv) For any values v1, v2, both ⟨Id,v1⟩↓ and ⟨Id,v2⟩↓ hold by ↓Id, so the biconditional holds.

**Problem 4 (closedness).** (a) Show that the empty relation ∅ ∈ Rel(int,int) is ⊤⊤-closed. (b) Let id1 = `fun f(x:int):int = x` and id2 = `fun f(x:int):int = x + 0`. Show that r = {(id1, id1)} is not ⊤⊤-closed.

**Solution.** (a) ∅^⊤ contains every stack pair. Let S2 = Id ∘ (k −) with k = `fun g(y:int):int = g y`, so ⟨S2, v⟩↓ fails for every v. Then (Id, S2) ∈ ∅^⊤, and for any values v1, v2, ⟨Id, v1⟩↓ holds but ⟨S2, v2⟩↓ fails, so (v1,v2) ∉ ∅^⊤⊤. Hence ∅^⊤⊤ contains no pair of values, i.e. ∅^⊤⊤ ∩ Values² = ∅. (b) id2 ≅ctx id1 by Ext-Fun (for every n both applications return n). For (S1,S2) ∈ r^⊤ we have ⟨S1,id1⟩↓ ⇔ ⟨S2,id1⟩↓, and by ciu ⟨S1,id2⟩↓ ⇔ ⟨S1,id1⟩↓. So (id2, id1) ∈ r^⊤⊤ ∩ Values², but it is not in r. Moral: ⊤⊤-closed relations are closed under ≅ on each side.

**Problem 5 (free theorem).** Classify the closed values of type ∀α. α → α → α up to ≅ctx.

**Solution.** Adapt Worked Example 7.2, using bool on the left so that the two arguments can be told apart. Fix π and values u, u' : π, and let r = {(true, w) | w ≅ u} ∪ {(false, w) | w ≅ u'} ∈ Rel(bool, π). It is the graph of h = λb:bool. if b then u else u', so it is ⊤⊤-closed. The fundamental property gives (v bool, v π) ∈ Δ_{α→α→α}(r)^⊤⊤. Whether v bool, then (v bool) true, then (v bool) true false terminate depends only on v, and each "both diverge" case gives a uniform divergence on the right. In the fully terminating case v bool true false ⇓ b, and v π u u' ⇓ w with (b, w) ∈ r: if b = true then w ≅ u, and if b = false then w ≅ u'. Again b is fixed by v alone. So up to ≅ there are five classes: `Λα.Ω_{α→α→α}`, `Λα.λx.Ω_{α→α}`, `Λα.λx.λy.Ω_α`, `Λα.λx.λy.x`, `Λα.λx.λy.y`. They are distinct: contexts can count how many applications succeed and, with π = int, which argument is returned.

**Problem 6 (representation independence).** Show that these packages are contextually equivalent at `∃α.{tt:α, ff:α, not:α→α, test:α→bool}`: P = `pack bool, {tt=true, ff=false, not=λb. if b then false else true, test=λb. b}` and Q = `pack int, {tt=1, ff=0, not=λn. if n = 0 then 1 else 0, test=λn. if n = 0 then false else true}`.

**Solution.** Use r = {(true, n) | n ≠ 0} ∪ {(false, 0)} ∈ Rel(bool, int). It is ⊤⊤-closed: it is the converse of the graph of Q's test function, and the definitions of ⊤ and ⊤⊤ are symmetric, so the converse of a ⊤⊤-closed relation is ⊤⊤-closed. Check each field. tt: (true, 1), and 1 ≠ 0 ✓. ff: (false, 0) ✓. not: from (true, n) with n ≠ 0, P gives false and Q gives 0, and (false, 0) ∈ r ✓; from (false, 0), P gives true and Q gives 1, and (true, 1) ∈ r ✓. test: from (true, n≠0) both give true ✓; from (false, 0) both give false ✓. By Ext-∃, P ≅ Q. The relation is many-to-one: Q's value 7 is never produced by the operations but is still related to true, which is harmless.

**Problem 7 (proof or counterexample).** Two counter packages at `∃α.{zero:α, inc:α→α, get:α→int}`: C2 = `pack int, {zero=0, inc=λx.x+2, get=λx. x div 2}`, and C2' is the same but with get = λx.x. Which one is equivalent to package A of Worked Example 7.3?

**Solution.** C2 ≅ A, with r = {(n, 2n)}, the graph of λx.2·x, which is ⊤⊤-closed. zero: (0,0) = (0, 2·0) ✓. inc: (n, 2n) goes to (n+1, 2n+2) = (n+1, 2(n+1)) ✓. get: A gives n, C2 gives 2n div 2 = n ✓. C2' is not equivalent: the client `open − as α, c in c.get (c.inc c.zero)` returns 1 for A and 2 for C2'. Wrapped as `if (…) = 1 then 0 else Ω_int`, it terminates on A and diverges on C2'.

**Problem 8 (structure of the theory).** Explain in a few sentences why induction on contexts does not prove ≅ctx directly, and how the logical-relation route avoids the problem.

**Solution.** A context can place the term under binders, duplicate it, and let unknown code call the resulting function arbitrarily often, including recursively, so the behaviour of C[e] is not determined by any structurally smaller instance. The logical relation instead fixes a meaning for each *type*: related functions map related arguments to related results, related packages admit a simulation relation, and so on. The fundamental property shows that every typed term respects this meaning, which gives compatibility with every term constructor, i.e. Δ is a congruence. ⊤⊤-closure makes Δ adequate and closed under ciu-equivalence, and makes the recursion case work through approximants. The cycle ≅ctx ⊆ ≅ciu ⊆ Δ ⊆ ≅ctx then turns the type-directed checks into a proof of contextual equivalence.

**Problem 9 (from the original check).** What could distinguish two extensionally equal functions once effects are observable?

**Solution.** Their effects, errors, evaluation order, or termination behaviour during a call. In a pure language, Ext-Fun says agreement on all argument values is enough. With state, a context can also observe writes, reads of shared references, or how many times a function is called, so equal input-output behaviour no longer implies ≅.

## Paired lab

Test representation independence of two queue implementations on bounded traces. These labs are small, original models, not full implementations of the chapter calculi. Relate the lab to Worked Example 7.3: the lab checks finitely many client contexts, while Ext-∃ with the relation "the list xs is related to the pair of stacks (front, back) when xs = reverse(front) followed by back" (Python lists, top of stack last) proves equivalence for all clients.

- [Python source](../examples/python/07-operational-reasoning.py)
- [Rust source](../examples/rust/07-operational-reasoning.rs)
