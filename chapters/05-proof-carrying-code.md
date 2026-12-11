# 5. Proof-Carrying Code

Original study notes keyed to the chapter by George Necula. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

The notes develop proof-carrying code (PCC) on a small assembly language of their own design: a safety policy, a verification-condition generator (VCGen) in weakest-precondition style, a soundness argument, proofs represented as terms of the logical framework LF, and how proofs are produced. The language, predicate names and rule names are the notes' own; the architecture is the standard one.

## Learning outcomes

After working through these notes you should be able to:

- Describe the PCC protocol between code producer and code consumer, and say exactly which components are trusted.
- Formalise a safety policy as (i) an instrumented machine, (ii) a logic of safety predicates with axioms, and (iii) a pre/postcondition interface.
- Compute a verification condition by symbolic execution for straight-line code, branches and loops with invariants, and decide whether it is provable.
- Sketch the soundness proof "provable VC ⇒ safe execution".
- Represent logical formulas and proofs in LF (judgments as types, higher-order abstract syntax) and explain why proof checking is LF type checking.
- Compare PCC with typed assembly language and with foundational PCC, and explain how proofs are generated (certifying compilers, theorem provers) and kept small.

## 5.1 The PCC architecture

A **code consumer** (an OS kernel, a browser, a database server) wants to run code from an untrusted **code producer** without run-time checks and without trusting the producer's tools. PCC splits the work:

```text
              PRODUCER (untrusted)                       CONSUMER (trusted)
source ──► certifying compiler ──► code + invariants ──────────► VCGen ──► VC
                                          │                                │
                         VCGen ──► VC ──► prover ──► proof ──────► proof checker: does proof : VC ?
                                                                           │ yes
                                                                      install & run natively
```

1. The consumer **publishes a safety policy**: the logic (predicates and axioms), the VCGen, and the interface (precondition the consumer guarantees on entry, postcondition it demands on exit).
2. The producer compiles its program, adds **annotations** (loop invariants), runs the same VCGen itself, **proves** the resulting VC, and ships code + annotations + proof.
3. The consumer **recomputes** the VC from the code it actually received (never trusting a VC sent by the producer), and **checks** the proof against it. Checking is fast and simple; proving may be slow and clever, but it is the producer's problem.

**Trusted computing base (TCB)**: the VCGen, the proof checker, the logic's axioms (they must be sound for the intended meaning of the predicates), the formal policy itself and the machine model. **Untrusted**: the compiler, the invariants, the prover, the proof, the transport channel.

**Tamper-proofness.** If anyone modifies the code, the invariants or the proof in transit, then either the proof no longer checks against the recomputed VC (rejected), or it still checks, in which case the modified program is *also* safe. No cryptography or trust in the producer is needed for safety (authenticity of *who* wrote the code is a separate question).

**Advantages**: no run-time overhead (checks are done once, statically), the policy is flexible (any property expressible in the logic), and the checker is small and generic. **Costs**: proofs can be large, someone must generate them, and the VCGen is in the TCB.

## 5.2 Formalising the safety policy

### A small assembly language

```text
expressions   e ::= n | r | e1 + e2 | e1 − e2 | e1 × e2 | sel(m, e)
conditions    b ::= e1 = e2 | e1 < e2 | e1 ≥ e2 | ...
instructions  (numbered 0, 1, 2, ...)
   r := e                 register assignment
   r := e1 / e2           division (policy: divisor ≠ 0)
   r := mem[e]            load
   mem[e1] := e2          store
   if b goto L            conditional branch
   goto L                 unconditional jump
   INV P                  annotation: loop invariant P (a no-op at run time)
   return
registers     r0, ..., r7 plus a pseudo-register rM holding the whole memory
```

Memory is a value `m` with McCarthy's array operations: `sel(m, a)` is the contents of address `a`, and `upd(m, a, v)` is the memory after writing `v` to `a`. Axioms: `sel(upd(m, a, v), a) = v` and `a ≠ b ⇒ sel(upd(m, a, v), b) = sel(m, b)`.

### Three parts of a policy

1. **Instrumented operational semantics.** The machine has a state `(pc, ρ)` where `ρ` gives every register (and `rM`). A load from address `a` *gets stuck* (an error) unless the policy's predicate `saferd(m, a)` is true in the current memory; a store of `v` to `a` needs `safewr(m, a, v)`; a division needs a nonzero divisor. "Safe" means: from any start state satisfying the precondition, the machine never reaches an error.
2. **A logic.** First-order formulas over expressions with ∧, ⇒, ∀, arithmetic, and the policy predicates. The policy contributes **axioms** describing when the predicates hold. For example, with `arr(a, n)` meaning "`a` is the base of `n` readable integer cells" (word addressing):

```text
arr(a, n)    0 ≤ i    i < n                 arr(a, n)    0 ≤ i    i < n
------------------------------ (RD-ARR)      ------------------------------ (TY-ARR)
saferd(m, a + i)                             sel(m, a + i) : int

e1 : int    e2 : int                        
------------------- (TY-PLUS)               ------- (TY-NUM)
e1 + e2 : int                               n : int
```

   Here `e : τ` is just another predicate ("typing" is expressed *inside* the logic). Arithmetic facts (`0 ≤ i ⇒ 0 ≤ i + 1`, etc.) come from standard axioms or a trusted arithmetic decision procedure.
3. **The interface**: a precondition `Pre` the consumer guarantees when it calls the code (e.g. `arr(r0, r1)`: `r0` points to an array of length `r1`) and a postcondition `Post` the code must establish on `return` (e.g. `r2 : int`).

**Soundness requirement on the axioms**: each axiom must be true in the intended model (e.g. if `arr(a, n)` holds of the real memory layout and `0 ≤ i < n`, then the hardware access to `a + i` really is allowed). A false axiom makes the whole system unsound, which is why the axioms are in the TCB.

## 5.3 Verification-condition generation

The VCGen **symbolically executes** the code. It keeps a symbolic register map `ρ` (each register mapped to an expression over the initial values) and produces a formula that, if valid, implies every check on the path succeeds. This is exactly Dijkstra's **weakest precondition**, computed forward by substitution.

### Definition

```text
SE(i, ρ) =  case instruction i of
  r := e          →  SE(i+1, ρ[r ↦ ρ(e)])
  r := e1 / e2    →  ρ(e2) ≠ 0  ∧  SE(i+1, ρ[r ↦ ρ(e1)/ρ(e2)])
  r := mem[e]     →  saferd(ρ(rM), ρ(e))  ∧  SE(i+1, ρ[r ↦ sel(ρ(rM), ρ(e))])
  mem[e1] := e2   →  safewr(ρ(rM), ρ(e1), ρ(e2))  ∧  SE(i+1, ρ[rM ↦ upd(ρ(rM), ρ(e1), ρ(e2))])
  if b goto L     →  (ρ(b) ⇒ SE(L, ρ))  ∧  (¬ρ(b) ⇒ SE(i+1, ρ))
  goto L          →  SE(L, ρ)
  INV P           →  P[ρ]                       (prove the invariant here, then STOP)
  return          →  Post[ρ]

VC  =  ∀x̄. Pre[x̄] ⇒ SE(0, id)
     ∧  for each instruction i of the form INV P:   ∀x̄. P[x̄] ⇒ SE(i+1, id)
```

`id` maps every register to a variable of the same name (written `r0, r1, ...`, `rM`); `P[ρ]` substitutes `ρ(r)` for each register `r` in `P`; `x̄` are all register variables.

Key points:

- **Why invariants?** Without them, symbolic execution around a loop never terminates. An `INV` is a **cut point**: the path ends by *proving* the invariant, and a separate VC starts at the invariant with *all registers universally quantified* (they hold "unknown values satisfying P"). The consumer checks, as a well-formedness condition, that every cycle of the control-flow graph passes through an `INV`, so `SE` terminates.
- **Path sensitivity.** The branch rule puts the branch condition into the hypotheses, so a check after `if r1 = 0 goto L` may use `r1 ≠ 0` on the fall-through path.
- **Invariants are untrusted.** A false invariant cannot be exploited: either it is not established on entry (first VC part unprovable) or not preserved (second part unprovable).
- **Invariants must be strong enough.** After the cut, *only* what `P` says is known. Forgetting to restate `arr(r0, r1)` in the invariant makes the loop body's `saferd` unprovable.

### Worked example 1: summing an array

```text
Pre  = arr(r0, r1)                  ; r0 = base address, r1 = length
Post = r2 : int

0: r2 := 0                          ; s := 0
1: r3 := 0                          ; i := 0
2: INV  arr(r0, r1) ∧ 0 ≤ r3 ∧ r2 : int
3: if r3 ≥ r1 goto 8                ; exit when i ≥ n
4: r4 := mem[r0 + r3]               ; x := a[i]
5: r2 := r2 + r4                    ; s := s + x
6: r3 := r3 + 1                     ; i := i + 1
7: goto 2
8: return
```

**Part 1: from the entry.** `SE(0, id)`: instruction 0 gives `ρ1 = id[r2 ↦ 0]`, instruction 1 gives `ρ2 = ρ1[r3 ↦ 0]`, instruction 2 is `INV P`, so we emit `P[ρ2]`:

```text
VC1 = ∀r0 r1 ... . arr(r0, r1) ⇒ ( arr(r0, r1) ∧ 0 ≤ 0 ∧ 0 : int )
```

Provable: the first conjunct is the hypothesis, `0 ≤ 0` is arithmetic, `0 : int` is TY-NUM.

**Part 2: from the invariant.** Assume `P[id] = arr(r0, r1) ∧ 0 ≤ r3 ∧ r2 : int`; compute `SE(3, id)`:

```text
3: (r3 ≥ r1 ⇒ SE(8, id))  ∧  (¬(r3 ≥ r1) ⇒ SE(4, id))
8: SE(8, id) = Post[id] = r2 : int
4: SE(4, id) = saferd(rM, r0 + r3) ∧ SE(5, ρ)          with ρ = id[r4 ↦ sel(rM, r0 + r3)]
5,6:  ρ' = ρ[r2 ↦ r2 + sel(rM, r0 + r3)][r3 ↦ r3 + 1]
7,2: goto 2 reaches INV: emit P[ρ'] = arr(r0, r1) ∧ 0 ≤ r3 + 1 ∧ r2 + sel(rM, r0 + r3) : int

VC2 = ∀r0 r1 r2 r3 r4 rM.  arr(r0, r1) ∧ 0 ≤ r3 ∧ r2 : int ⇒
        ( r3 ≥ r1 ⇒ r2 : int )
      ∧ ( ¬(r3 ≥ r1) ⇒ saferd(rM, r0 + r3)
                       ∧ arr(r0, r1) ∧ 0 ≤ r3 + 1 ∧ r2 + sel(rM, r0 + r3) : int )
```

**Proof of VC2.** Introduce the variables and hypotheses H1 `arr(r0, r1)`, H2 `0 ≤ r3`, H3 `r2 : int`.

- Exit branch: `r2 : int` is H3.
- Body branch: assume H4 `¬(r3 ≥ r1)`, so by arithmetic `r3 < r1`.
  - `saferd(rM, r0 + r3)` by RD-ARR from H1, H2, H4'.
  - `arr(r0, r1)` is H1; `0 ≤ r3 + 1` from H2 by arithmetic.
  - `sel(rM, r0 + r3) : int` by TY-ARR from H1, H2, H4'; then TY-PLUS with H3 gives `r2 + sel(rM, r0 + r3) : int`.

The VC is `VC1 ∧ VC2`, both proved, so the code is accepted.

**The buggy version.** Change line 3 to `if r3 > r1 goto 8` (off-by-one). The body branch now assumes `¬(r3 > r1)`, i.e. `r3 ≤ r1`, but RD-ARR needs `r3 < r1`. The case `r3 = r1` (reading one cell past the end) is a genuine counterexample, so no proof exists and the code cannot be certified. PCC caught the out-of-bounds read without running the program.

### Worked example 2: division (a whole round trip)

```text
Pre  = r1 > 0          Post = true
0: r2 := r1 + 1
1: r3 := 10 / r2
2: return
```

`SE(0, id)`: `ρ = id[r2 ↦ r1 + 1]`; the division emits `r1 + 1 ≠ 0`; return emits `true`. So

```text
VC = ∀r1. r1 > 0 ⇒ (r1 + 1 ≠ 0 ∧ true)
```

It is valid (if `r1 > 0` then `r1 + 1 > 1`, which is nonzero). With the weaker `Pre = r1 ≥ −1` the VC is invalid: `r1 = −1` makes the divisor `0`. The LF proof of the valid VC appears in §5.5.

## 5.4 Soundness: why a provable VC implies safety

**Theorem.** Assume the axioms are true in the intended model. If `VC(Prog)` is provable, then for every initial state satisfying `Pre`, execution of `Prog` never reaches an error state, and if it reaches `return`, `Post` holds.

**Proof sketch.** Provable implies true (soundness of the logic). Define the invariant on concrete execution states:

> At every step, with the machine at `pc = i` and concrete register values `S`, there is a symbolic map `ρ` and an assignment `σ` of values to the variables such that `σ(ρ(r)) = S(r)` for every register (including memory), and the formula `SE(i, ρ)` is **true** under `σ`.

- *Initially* `pc = 0`, `ρ = id`, `σ = S`. `Pre` is true, so `SE(0, id)` is true by the first VC part.
- *Assignment* `r := e`: `SE(i, ρ) = SE(i+1, ρ[r ↦ ρ(e)])`, and the new concrete value of `r` is `σ(ρ(e))`. Invariant kept with the same `σ`.
- *Load* `r := mem[e]`: `SE(i, ρ)` true means `saferd(σ(ρ(rM)), σ(ρ(e)))` is true of the real memory and address, so the instrumented machine does **not** get stuck (this is the "progress" half). The loaded value is `sel` of memory at that address, matching the new `ρ`. The second conjunct is the invariant for `i+1`.
- *Branch*: exactly one of `ρ(b)`, `¬ρ(b)` is true under `σ`; the corresponding implication gives the invariant at the actual successor.
- *INV P* at `i`: `P[ρ]` is true under `σ`. Pick a fresh assignment `σ'` mapping each register variable to its current concrete value; then `P[id]` is true under `σ'`, and the second VC part gives `SE(i+1, id)` true under `σ'`. Invariant restored with `ρ = id`.
- *return*: `Post[ρ]` true under `σ` means `Post` holds of the final state.

By induction on the number of steps the invariant holds forever, and each potentially unsafe instruction's check is a conjunct of a true formula. ∎

Notice the shape: this is a **preservation + progress** argument, as for a type system, with "VC true" playing the role of "well typed". It also shows exactly where each trusted piece is used: the VCGen's definition (each case), the logic's soundness (provable ⇒ true), and the axioms' truth (e.g. `saferd` true ⇒ hardware access allowed).

## 5.5 Representing and checking proofs: LF

The consumer must check a proof mechanically, with a checker that is small, generic (independent of the policy), and fast. PCC uses the **Edinburgh Logical Framework (LF)**, a dependently typed λ-calculus, with the idea of **judgments as types**: a formula `A` is encoded as an LF term, the judgment "A is provable" as the LF *type* `pf A`, and a proof as an LF *term* of that type. Then:

> **Proof checking = LF type checking.** The proof `p` is accepted iff `⊢Σ p : pf ⌜VC⌝` in the signature `Σ`.

### The signature: syntax, connectives, rules

```text
exp    : type.                          % expressions
pred   : type.                          % formulas
pf     : pred → type.                   % "is provable"  (a type family)

plus   : exp → exp → exp.        n0 : exp.   n1 : exp.   ...
and    : pred → pred → pred.     imp : pred → pred → pred.
all    : (exp → pred) → pred.           % higher-order abstract syntax for ∀
gt, ge, lt, le, ne : exp → exp → pred.        tt : pred.
arr    : exp → exp → pred.          saferd : exp → exp → pred.     neg : exp → exp.

% natural-deduction rules, one constant per rule (implicit arguments A, B, P omitted)
andI   : pf A → pf B → pf (and A B).
andEl  : pf (and A B) → pf A.            andEr : pf (and A B) → pf B.
impI   : (pf A → pf B) → pf (imp A B).   impE  : pf (imp A B) → pf A → pf B.
allI   : (Πx:exp. pf (P x)) → pf (all P).
allE   : pf (all P) → Πe:exp. pf (P e).
ttI    : pf tt.

% policy/arithmetic axioms (trusted!)
gt_inc : pf (gt X n0) → pf (gt (plus X n1) n0).     % X > 0 ⇒ X+1 > 0
gt_ne  : pf (gt X n0) → pf (ne X n0).               % X > 0 ⇒ X ≠ 0
rd_arr : pf (arr A N) → pf (le n0 I) → pf (lt I N) → pf (saferd M (plus A I)).
```

Three encoding techniques to know:

- **Higher-order abstract syntax (HOAS).** `∀x. A` becomes `all (λx:exp. ⌜A⌝)`. Object-level binding *is* LF binding, so α-conversion and capture-avoiding substitution come free: instantiating a ∀ is LF application.
- **Hypothetical judgments as LF functions.** A proof of `A ⇒ B` is a function from proofs of `A` to proofs of `B` (`impI`). Discharged hypotheses are LF variables.
- **Dependent types for rules with side conditions.** `allI` takes a function `Πx:exp. pf (P x)`: a proof that works *for every* `x`, which is how the "x fresh" side condition of ∀-introduction is enforced automatically.

### Worked example 2, continued: the proof term

The VC `∀r1. r1 > 0 ⇒ (r1 + 1 ≠ 0 ∧ true)` is encoded as

```text
all (λr1:exp. imp (gt r1 n0) (and (ne (plus r1 n1) n0) tt))
```

and the proof is

```text
allI (λr1:exp. impI (λh:pf (gt r1 n0). andI (gt_ne (gt_inc h)) ttI))
```

Type checking it, inside out:

```text
h                       : pf (gt r1 n0)                        (λ-bound hypothesis)
gt_inc h                : pf (gt (plus r1 n1) n0)               (X := r1)
gt_ne (gt_inc h)        : pf (ne (plus r1 n1) n0)               (X := plus r1 n1)
andI (...) ttI          : pf (and (ne (plus r1 n1) n0) tt)
impI (λh. ...)          : pf (imp (gt r1 n0) (and ...))
allI (λr1. ...)         : pf (all (λr1. imp (gt r1 n0) (and ...)))   = pf ⌜VC⌝  ✓
```

If someone had sent the same proof for the weaker precondition `r1 ≥ −1`, the type of `h` would be `pf (ge r1 (neg n1))`, and `gt_inc h` would fail to type-check: the proof is rejected.

### Why LF?

- The checker is **small and policy-independent**: a few hundred lines of LF type checking. A new policy only changes the signature `Σ` (and the VCGen).
- LF type checking is **decidable** and needs no proof search.
- **Size** is the main practical problem: fully explicit LF terms repeat the formulas (every implicit argument such as `A`, `B`, `X` above). Remedies: *implicit LF*, omitting arguments the checker can reconstruct by unification; and **oracle-based checking**, where the checker is a nondeterministic logic program that searches for the proof and the "proof" shipped is just the sequence of choices it should make (often a few bits per step). Both make proofs a modest fraction of the code size instead of a multiple of it.

## 5.6 Producing proofs

- A **certifying compiler** compiles a type-safe source language and emits the invariants itself. Because the source is well typed, invariants can be read off the types: "at this loop head, `r0` is an array of length `r1`, `r3` is a non-negative index, `r2` holds an int". The producer never has to invent invariants by hand.
- An automatic **theorem prover** then proves the VC. The VCs produced from type-safe code are shallow: mostly type-checking-like goals (`e : τ`), plus linear arithmetic for bounds and equality reasoning about `sel`/`upd`. Provers combine goal-directed search over the policy rules with **proof-producing decision procedures** (congruence closure, linear arithmetic) so that every step yields an LF proof term.
- **Incompleteness is harmless**: if the prover fails, the program is not certified (a safe program may be rejected), but nothing unsafe is ever accepted, because the consumer checks independently.
- Proof generation can be expensive; it happens once, at the producer, possibly offline.

## 5.7 Beyond type safety, and comparisons

### Other policies

Any property that can be expressed as "a condition holds at each step" (a **safety property**) fits: memory reads/writes confined to given regions, no access to certain registers, interrupt-flag discipline, data-format invariants on outputs, and **resource bounds**. Example: to bound the number of memory reads by `K`, add a ghost register `rC` with `Pre` including `rC = 0` (and, for the array example, `r1 ≤ K`), make the load case emit `rC < K` and update `rC ↦ rC + 1`; loop invariants then must bound `rC` (e.g. `rC = r3 ∧ r3 ≤ r1 ≤ K` in the array example). Liveness properties (termination, eventual response) do not fit directly, except via such counters.

### PCC versus TAL

| | Typed assembly language (Ch. 4) | Proof-carrying code |
|---|---|---|
| Evidence shipped | type annotations on labels | invariants + a proof term |
| Policy | fixed by the type system (type safety) | any policy expressible in the logic |
| What checks it | type checker = specialised VCGen + proof checker in one | generic VCGen + generic LF checker |
| TCB | type checker, runtime | VCGen, LF checker, policy axioms, runtime |
| Evidence size | modest, regular | can be large; needs compression |
| Analogy | the type annotations are a proof in a *fixed* logic | the "types" are just one possible policy |

The two are closely related: a TAL label type is a loop invariant, and TAL type checking is VC generation and checking fused into one pass for one particular logic. PCC trades a larger, more complex TCB (the VCGen, which must deal with real instruction semantics) for flexibility.

### Foundational PCC

The VCGen is a large, subtle trusted component. **Foundational PCC** removes it: the policy and the machine semantics are defined directly in a higher-order logic, and the producer proves "this machine code, run from these states, never violates the policy" as a theorem about the semantics. The TCB shrinks to the logic, the machine definition and the proof checker. The price is much larger and harder proofs (typically built by proving a typed assembly language sound once, inside the logic, and then generating proofs from type annotations).

## Common mistakes and exam traps

- **"The consumer checks the producer's VC."** No: the consumer recomputes the VC from the received code. A VC supplied by the producer could be about a different program.
- **"PCC proves the program correct."** It proves only the *stated policy* (e.g. memory safety). A program that sums the wrong elements, but within bounds, is accepted.
- **"Invariants are trusted."** No; a wrong invariant makes the VC unprovable. What *is* trusted is the VCGen's requirement that every loop be cut by an invariant.
- Forgetting that after a cut point **all registers are fresh**: facts not in the invariant are lost (the classic "invariant too weak" failure).
- Forgetting the branch condition in the hypotheses, or putting it on the wrong branch.
- Writing `SE` for a store but forgetting to update `rM`; then later loads read the old memory.
- Thinking the prover is in the TCB. It is not; only the checker is.
- Thinking a false policy axiom is harmless "because proofs are checked". A false axiom lets valid-looking proofs of false VCs through: axioms are trusted.

## Cheat sheet

```text
protocol      consumer publishes policy (logic+axioms, VCGen, Pre/Post);
              producer ships code + invariants + proof; consumer recomputes VC, checks proof : pf VC
TCB           VCGen, proof checker (LF), axioms, machine model    | untrusted: compiler, prover, proof, invariants
SE(i, ρ)      r := e → SE(i+1, ρ[r↦ρ(e)])
              r := mem[e] → saferd(ρ(rM),ρ(e)) ∧ SE(i+1, ρ[r ↦ sel(ρ(rM),ρ(e))])
              mem[e1] := e2 → safewr(...) ∧ SE(i+1, ρ[rM ↦ upd(ρ(rM),ρ(e1),ρ(e2))])
              if b goto L → (ρ(b) ⇒ SE(L,ρ)) ∧ (¬ρ(b) ⇒ SE(i+1,ρ))
              INV P → P[ρ]          return → Post[ρ]
VC            ∀x̄. Pre ⇒ SE(0, id)   ∧   ∀ INV P at i:  ∀x̄. P ⇒ SE(i+1, id)
soundness     invariant "SE(pc, ρ) true under σ, σ∘ρ = current state" preserved by each step
LF            formula A ↦ term; "A provable" ↦ type pf A; proof ↦ term; checking = type checking
              HOAS: ∀ = all (λx. ...); ⇒-intro = LF function; ∀-intro = dependent Π function
size          implicit arguments, oracle-based checking
vs TAL        TAL = fixed logic, fused VCGen+checker; PCC = general logic, VCGen trusted; FPCC removes VCGen
```

## Practice problems

**1. (Recall.)** List four components that are trusted in PCC and four that are not.

**Solution.** Trusted: VCGen (including its well-formedness checks such as "every loop has an invariant"), the LF proof checker, the signature of policy and arithmetic axioms, the formal machine model/policy semantics (and the hardware/OS loader). Untrusted: the compiler, the loop invariants, the theorem prover, the proof itself (also the network channel and the producer's identity).

**2. (Straight-line VC.)** Compute and prove the VC for

```text
Pre  = arr(r0, 2)          Post = r3 : int
0: r1 := mem[r0 + 0]
1: r2 := mem[r0 + 1]
2: r3 := r1 + r2
3: return
```

**Solution.** `SE(0, id)` emits `saferd(rM, r0 + 0)`, sets `r1 ↦ sel(rM, r0 + 0)`; instruction 1 emits `saferd(rM, r0 + 1)`, sets `r2 ↦ sel(rM, r0 + 1)`; instruction 2 sets `r3 ↦ sel(rM, r0+0) + sel(rM, r0+1)`; return emits `Post`.

```text
VC = ∀r0 rM. arr(r0, 2) ⇒ saferd(rM, r0 + 0) ∧ saferd(rM, r0 + 1)
                          ∧ sel(rM, r0 + 0) + sel(rM, r0 + 1) : int
```

Proof: RD-ARR with `i = 0` (`0 ≤ 0`, `0 < 2`) and `i = 1` (`0 ≤ 1`, `1 < 2`); TY-ARR twice gives both `sel` terms type `int`; TY-PLUS combines them. Note that loads do not modify `rM`, so both `sel`s are on the same memory.

**3. (Branches.)** With `Pre = true`, `Post = true`, compute the VC of the code below and say whether it is provable.

```text
0: if r1 = 0 goto 3
1: r2 := 100 / r1
2: return
3: r2 := 0
4: return
```

**Solution.** `SE(0, id) = (r1 = 0 ⇒ SE(3, id)) ∧ (¬(r1 = 0) ⇒ SE(1, id))`. `SE(3, id) = SE(4, id[r2 ↦ 0]) = true`. `SE(1, id) = r1 ≠ 0 ∧ true`. So `VC = ∀r1. true ⇒ ((r1 = 0 ⇒ true) ∧ (¬(r1 = 0) ⇒ (r1 ≠ 0 ∧ true)))`, which is provable since `¬(r1 = 0)` is `r1 ≠ 0`. The guard is what makes the division safe; the branch rule's hypotheses carry it.

**4. (Weak invariant.)** In worked example 1, replace the invariant by `0 ≤ r3 ∧ r2 : int`. Which part of the VC becomes unprovable, and why is that not a flaw in the VCGen?

**Solution.** VC1 is still provable. In VC2 the hypotheses no longer include `arr(r0, r1)`: all registers are universally quantified at the cut, so `r0` and `r1` are arbitrary. The body branch needs `saferd(rM, r0 + r3)`, and RD-ARR needs `arr(r0, r1)`, which cannot be derived. This is correct behaviour: the VCGen only knows what the invariant says; across loop iterations the register values are not tracked, so facts about unmodified registers must be restated.

**5. (Tampering.)** An attacker intercepts the certified array-summing program and changes instruction 3 to `if r3 > r1 goto 8`, leaving the proof unchanged. What happens at the consumer? What if instead the attacker changes instruction 5 to `r2 := r2 + r2`?

**Solution.** The consumer recomputes the VC from the modified code. For the `>` change, the body branch hypothesis becomes `¬(r3 > r1)`, so the VC differs from the one the proof proves; the old proof term's type does not match `pf ⌜VC'⌝`, and the code is rejected (and indeed no proof of `VC'` exists, since `r3 = r1` is a counterexample). For the `r2 := r2 + r2` change, the VC changes too (the invariant conjunct at the back edge becomes `r2 + r2 : int`), so the old proof also fails to check; but `VC''` *is* provable, so a re-proved version would be accepted, correctly, because doubling an int is still memory-safe (wrong answer, safe program).

**6. (LF.)** In the signature of §5.5, give a proof term of `∀x. (P x ∧ Q x) ⇒ (Q x ∧ P x)` (with `P, Q : exp → pred`), and show its type.

**Solution.**

```text
allI (λx:exp. impI (λh:pf (and (P x) (Q x)). andI (andEr h) (andEl h)))
```

`andEr h : pf (Q x)`, `andEl h : pf (P x)`, so `andI ... : pf (and (Q x) (P x))`; `impI` gives `pf (imp (and (P x) (Q x)) (and (Q x) (P x)))`; `allI` gives `pf (all (λx. imp ...))`, the encoding of the formula.

**7. (PCC vs TAL.)** A colleague says "TAL is just PCC with a fixed policy." Give one sense in which this is right and two differences that matter in practice.

**Solution.** Right: a TAL label type is an invariant at a cut point, and TAL checking computes and discharges the per-instruction obligations of type safety, i.e. it is a fused VCGen and proof checker for one fixed logic (the type system), with the annotations as a compact proof. Differences: (a) policy flexibility: PCC can certify bounds, resource or data-format properties beyond what the TAL type system expresses; (b) TCB and evidence: PCC trusts a general VCGen and axioms and ships explicit proofs that need compression, while TAL trusts one specialised checker and ships smaller, more regular annotations.

**8. (Policy design.)** Modify `SE` so that the policy also requires that the code writes only to addresses in a region `[lo, hi)` given in registers `r6`, `r7`, and say what changes in the interface.

**Solution.** Replace the store case by

```text
mem[e1] := e2  →  ρ(r6) ≤ ρ(e1) ∧ ρ(e1) < ρ(r7) ∧ SE(i+1, ρ[rM ↦ upd(ρ(rM), ρ(e1), ρ(e2))])
```

(or define `safewr(m, a, v)` by the axiom `lo ≤ a ∧ a < hi ⇒ safewr(m, a, v)` with `lo, hi` fixed constants). The precondition should state that `r6 ≤ r7` and that the region is writable memory, and because the code could overwrite `r6`/`r7`, either the VCGen should refer to their *initial* values (keep `lo`, `hi` as ghost variables) or invariants must restate them, otherwise the code could move the region.

## Paired lab

Check certificates for a tiny straight-line arithmetic language. These labs are small, original models, not full implementations of the chapter calculi.

- [Python source](../examples/python/05-proof-carrying-code.py)
- [Rust source](../examples/rust/05-proof-carrying-code.rs)
