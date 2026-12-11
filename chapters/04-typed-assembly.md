# 4. Typed Assembly Language

Original study notes keyed to the chapter by Greg Morrisett. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

The notes build two small typed assembly languages in the style of the chapter: **TAL-0** (registers and code only: control-flow safety) and **TAL-1** (adds a heap, tuples, a stack and enough type structure to compile a functional language). Rule names and some design details below are the notes' own presentation; where a choice is one of several reasonable variants this is said explicitly.

## Learning outcomes

After working through these notes you should be able to:

- Explain why one would type-check *machine code* rather than trust the compiler, and what the trusted computing base becomes.
- Write down the syntax, the rewriting (operational) semantics and the typing rules of a TAL-0-style language, and type-check a block of code by hand, including jumps, branches and polymorphic code labels.
- State progress and preservation for TAL-0, name the lemmas they rest on (canonical forms, register-file subtyping, type substitution) and prove representative cases.
- Explain shared versus unique pointers, strong versus weak update, and why aliasing forces the distinction.
- Type stack-based procedure calls with stack polymorphism, and closures with existential types.
- Describe what extra type machinery real targets need (arrays, sums, recursive types, exceptions, linking) and the engineering issues of a real TAL.

## 4.1 Why type assembly code?

A compiler for a safe language guarantees safety *of the source*. Between the source and the bits that run lie many passes (closure conversion, register allocation, instruction selection, optimisation, linking). A bug in any pass can turn a safe program into an unsafe one. Two options:

1. **Trust the compiler.** The trusted computing base (TCB) is then the whole compiler plus runtime.
2. **Certify the output.** Have the compiler emit *types* alongside machine code, and run a small, independent **type checker on the target code**. The TCB shrinks to that checker (plus the runtime, e.g. the garbage collector, and the model of the machine).

Option 2 is *typed assembly language* (TAL). It is also a way for an untrusted party to ship code (mobile code, kernel extensions): the receiver checks the types and runs the code at full speed with no run-time sandboxing. It is the type-system cousin of proof-carrying code (Chapter 5).

What a TAL type system must express that a source type system does not:

- **Control flow is explicit.** There are no nested expressions or returns, only labels, jumps and branches. A label's type must say what the register file must look like on entry (a precondition on machine state).
- **Calling conventions are explicit.** A return address is just a value in a register; its type is a code type.
- **Memory layout is explicit.** Allocation, initialisation and the stack are visible, so types must track uninitialised and aliased storage.

Key design principle: types are *erased*. Type annotations, instantiations, `pack`, `unpack` and `commit` cost nothing at run time.

## 4.2 TAL-0: syntax and machine semantics

TAL-0 has a fixed set of registers, integers and code labels, and three kinds of instruction.

```text
registers      r  ::= r1 | r2 | ... | rk
integers       n
labels         ℓ
operands       v  ::= n | ℓ | r | v[τ]          (v[τ]: type instantiation, added with polymorphism)
arithmetic     aop ::= add | sub | mul
instructions   ι  ::= aop rd, rs, v | bnz r, v | mov rd, v
sequences      I  ::= jmp v | ι ; I             (every block ends in a jump)
word values    w  ::= n | ℓ
heap           H  ::= {ℓ1 ↦ I1, ..., ℓm ↦ Im}   (code only; never changes in TAL-0)
register file  R  ::= {r1 ↦ w1, ..., rk ↦ wk}
machine state  M  ::= (H, R, I)                 (I = instructions still to execute)
```

Operand evaluation `R̂(v)` looks a register up and leaves constants alone: `R̂(n) = n`, `R̂(ℓ) = ℓ`, `R̂(r) = R(r)`, `R̂(v[τ]) = R̂(v)` (types are erased).

Rewriting rules (small-step):

```text
(H, R, mov rd, v ; I)      →  (H, R[rd ↦ R̂(v)], I)

(H, R, aop rd, rs, v ; I)  →  (H, R[rd ↦ n1 ⊕ n2], I)
                               if R(rs) = n1 and R̂(v) = n2   (⊕ is +, −, × for add, sub, mul)

(H, R, bnz r, v ; I)       →  (H, R, I)       if R(r) = 0
(H, R, bnz r, v ; I)       →  (H, R, I')      if R(r) = n ≠ 0, R̂(v) = ℓ and H(ℓ) = I'

(H, R, jmp v)              →  (H, R, I')      if R̂(v) = ℓ and H(ℓ) = I'
```

`bnz` = "branch if not zero". A state with no applicable rule is **stuck**; stuck states are the run-time errors the type system must rule out. Examples: `add r1, r2, r3` when `R(r3)` is a label (arithmetic on a code pointer); `jmp r1` when `R(r1) = 42` (jump to a non-label); `bnz r1, v` when `R(r1)` is a label; `jmp ℓ` when `ℓ ∉ dom(H)`.

TAL-0 has no `halt`: a well-typed program runs forever, looping through code. (Adding `halt` with a required final register type is a routine extension; the safety theorem then says "never stuck before halting".)

## 4.3 TAL-0 type system

### Types

```text
τ ::= int | code(Γ) | α | ∀α.τ        word types
Γ ::= {r1:τ1, ..., rn:τn}             register-file type (finite map; registers not listed are "don't care")
Ψ ::= {ℓ1:τ1, ..., ℓm:τm}             heap (label) type
Δ ::= α1, ..., αn                     type variables in scope
```

`code(Γ)` is the type of a label (or register holding a label) that may be jumped to when the current register file satisfies `Γ`. It is a *continuation type*: there is no result type because code never returns, it only jumps onward.

### Judgments

```text
Δ ⊢ Γ1 ≤ Γ2           register-file subtyping
Ψ; Δ; Γ ⊢ v : τ       operand v has type τ in register file Γ
Ψ; Δ ⊢ ι : Γ1 → Γ2    instruction ι transforms register-file type Γ1 into Γ2
Ψ; Δ; Γ ⊢ I           sequence I is safe to run when the registers satisfy Γ   ("I : code(Γ)")
⊢ H : Ψ    Ψ ⊢ R : Γ    ⊢ M       heap, register file, whole machine
```

### Register-file subtyping (width subtyping: "forget registers")

```text
dom(Γ2) ⊆ dom(Γ1)     Γ1(r) = Γ2(r) for every r ∈ dom(Γ2)
------------------------------------------------------------ (S-REGFILE)
                     Δ ⊢ Γ1 ≤ Γ2
```

A register file that knows more can be used where one knowing less is expected. Word types themselves are compared for equality (up to renaming of bound type variables); there is no depth subtyping in this presentation.

### Operands

```text
------------------ (T-INT)       ------------------- (T-LAB)  ℓ ∈ dom(Ψ)
Ψ;Δ;Γ ⊢ n : int                  Ψ;Δ;Γ ⊢ ℓ : Ψ(ℓ)

------------------- (T-REG)  r ∈ dom(Γ)
Ψ;Δ;Γ ⊢ r : Γ(r)

Ψ;Δ;Γ ⊢ v : ∀α.τ      Δ ⊢ τ'  (free type variables of τ' are in Δ)
------------------------------------------------------------------- (T-INST)
Ψ;Δ;Γ ⊢ v[τ'] : τ[τ'/α]
```

### Instructions

```text
Ψ;Δ;Γ ⊢ rs : int     Ψ;Δ;Γ ⊢ v : int
-------------------------------------- (T-AOP)
Ψ;Δ ⊢ aop rd, rs, v : Γ → Γ[rd : int]

Ψ;Δ;Γ ⊢ v : τ
-------------------------------------- (T-MOV)
Ψ;Δ ⊢ mov rd, v : Γ → Γ[rd : τ]

Ψ;Δ;Γ ⊢ r : int     Ψ;Δ;Γ ⊢ v : code(Γ')     Δ ⊢ Γ ≤ Γ'
--------------------------------------------------------- (T-BNZ)
Ψ;Δ ⊢ bnz r, v : Γ → Γ
```

`Γ[rd : τ]` overwrites (or adds) the entry for `rd`: registers are *re-typed* on every write. This is a big difference from source-language variables.

### Sequences

```text
Ψ;Δ ⊢ ι : Γ → Γ2      Ψ;Δ;Γ2 ⊢ I
----------------------------------- (T-SEQ)
Ψ;Δ;Γ ⊢ ι ; I

Ψ;Δ;Γ ⊢ v : code(Γ')      Δ ⊢ Γ ≤ Γ'
------------------------------------- (T-JMP)
Ψ;Δ;Γ ⊢ jmp v
```

The procedure for checking a block is therefore: start with the block's declared `Γ`, walk the instructions left to right updating `Γ`, and at every `bnz` and at the final `jmp` check that the current `Γ` is a subtype of the target's precondition.

### Heaps, register files, machines

```text
dom(H) = dom(Ψ)    for each ℓ: Ψ(ℓ) = ∀α1...∀αn.code(Γ)  and  Ψ; α1,...,αn; Γ ⊢ H(ℓ)
------------------------------------------------------------------------------------- (T-HEAP)
⊢ H : Ψ

for each r ∈ dom(Γ):  Ψ ⊢ R(r) : Γ(r)
-------------------------------------- (T-REGFILE)
Ψ ⊢ R : Γ

⊢ H : Ψ      Ψ ⊢ R : Γ      Ψ;·;Γ ⊢ I
--------------------------------------- (T-MACH)
⊢ (H, R, I)
```

Word values are typed by `Ψ ⊢ n : int`, `Ψ ⊢ ℓ : Ψ(ℓ)` and, because instantiation is erased at run time, `Ψ ⊢ w : ∀α.τ ⇒ Ψ ⊢ w : τ[τ'/α]` for closed `τ'`.

Note the shape of T-HEAP: every block is checked **once**, against its declared type, with its quantified variables abstract. Loops are therefore no problem: a back-edge is just a jump whose target type was declared up front. The label types `Ψ` play the role of loop invariants, and the compiler supplies them.

### Polymorphism over register contents: callee-saves

Why `∀α`? Consider a procedure that does not care what is in register `r5` but promises to leave it intact for its caller. Give it

```text
f : ∀α. code{ r1:int, r5:α, r4: code{ r1:int, r5:α } }
```

Inside `f`, `α` is abstract. The only value of type `α` the code can ever hold is the one it was given, so whatever is in `r5` when `f` jumps to `r4` must be (a copy of) the caller's original `r5`. Attempting `mov r5, 0` changes `r5` to `int`, and `int ≠ α`, so the final `jmp r4` fails S-REGFILE. A caller holding, say, a code pointer of type `code{...}` in `r5` jumps to `f[code{...}]`. This is how TAL types **callee-saves registers**; the same idea for stacks (§4.7) protects the caller's frames.

## 4.4 Worked example 1: a multiplication loop

Compute `r3 := r1 × r2` by repeated addition and return to the address in `r4`.

```text
prod:  mov r3, 0             ; acc := 0
       jmp loop
loop:  bnz r1, body          ; if r1 ≠ 0 goto body
       jmp r4                ; otherwise return
body:  add r3, r3, r2        ; acc := acc + r2
       sub r1, r1, 1         ; r1 := r1 − 1
       jmp loop
```

Label types (`Γk` is the return register-file type):

```text
Γk    = { r3:int }
prod : code{ r1:int, r2:int, r4:code(Γk) }
loop : code{ r1:int, r2:int, r3:int, r4:code(Γk) }
body : code{ r1:int, r2:int, r3:int, r4:code(Γk) }
```

Why does `r4`'s type not mention `r4`? It would have to be `code{..., r4: code{..., r4: ...}}`, an infinite type. Instead the return type simply omits `r4`; subtyping lets the callee jump to `r4` while `r4` (and anything else) is still in the register file, because extra registers are forgotten.

**Checking `prod`.** Start with `Γ0 = {r1:int, r2:int, r4:code(Γk)}`.

```text
mov r3, 0   : by T-INT, 0 : int; by T-MOV, Γ0 → Γ1 = {r1:int, r2:int, r3:int, r4:code(Γk)}
jmp loop    : by T-LAB, loop : code(Γloop) with Γloop = Γ1.  Γ1 ≤ Γloop (equal).  T-JMP ✓
```

**Checking `loop`.** Start with `Γloop`.

```text
bnz r1, body : r1 : int ✓; body : code(Γbody), Γloop ≤ Γbody (equal) ✓  ⇒ Γloop → Γloop
jmp r4       : by T-REG, r4 : code{r3:int}.  Γloop ≤ {r3:int}: dom {r3} ⊆ dom Γloop and
               Γloop(r3) = int ✓.  T-JMP ✓
```

**Checking `body`.** Start with `Γbody`.

```text
add r3, r3, r2 : r3 : int, r2 : int ✓ ⇒ Γbody → Γbody[r3:int] = Γbody
sub r1, r1, 1  : r1 : int, 1 : int ✓  ⇒ Γbody
jmp loop       : Γbody ≤ Γloop ✓
```

All three blocks check, so with a heap containing them `⊢ H : Ψ`. Running from `R = {r1 ↦ 3, r2 ↦ 5, r4 ↦ k}` (with `k : code{r3:int}` in the heap): `prod` executes 2 instructions, each of the 3 loop iterations executes `bnz, add, sub, jmp` (12), and the exit executes `bnz` (falls through) and `jmp r4` (2): 16 steps, arriving at `k` with `r3 = 15`, `r1 = 0`. (Checked with a small interpreter and checker.)

**A rejected variant.** Delete `mov r3, 0` from `prod` (forgetting to initialise the accumulator). Then at `jmp loop` the register file is `{r1:int, r2:int, r4:code(Γk)}`, which lacks `r3`, so it is *not* `≤ Γloop` and T-JMP fails. The checker caught a use of an uninitialised register. It would *not* catch `mov r3, 1` (wrong initial value): TAL guarantees safety, not correctness.

**Polymorphic variant (callee-saves `r5`).** Use

```text
prod : ∀α. code{ r1:int, r2:int, r5:α, r4:code{r3:int, r5:α} }
loop : ∀α. code{ r1:int, r2:int, r3:int, r5:α, r4:code{r3:int, r5:α} }
body : (same as loop)
```

and instantiate at every internal transfer: `jmp loop[α]`, `bnz r1, body[α]`. Inside `prod`, `α ∈ Δ`, and `loop[α]` has exactly the precondition `{..., r5:α, ...}` we hold. The exit `jmp r4` now also checks `r5 : α`.

## 4.5 Type soundness of TAL-0

**Theorem (soundness).** If `⊢ M` and `M →* M'`, then `M'` is not stuck.

It follows from two lemmas, exactly as for a source language:

- **Progress.** If `⊢ M` then there is `M'` with `M → M'`.
- **Preservation.** If `⊢ M` and `M → M'` then `⊢ M'`.

(By induction on the number of steps every reachable state is well typed, hence can step.)

Supporting lemmas, all assuming `⊢ H : Ψ` and `Ψ ⊢ R : Γ`:

1. **Canonical forms.** If `Ψ;·;Γ ⊢ v : int` then `R̂(v)` is an integer. If `Ψ;·;Γ ⊢ v : code(Γ')` then `R̂(v) = ℓ` for some `ℓ ∈ dom(H)` and `Ψ;·;Γ' ⊢ H(ℓ)`.
   *Proof idea.* Case on the operand rule. For a register use `Ψ ⊢ R(r) : Γ(r)`; for a label use T-LAB. For the code case, `Ψ(ℓ) = ∀ᾱ.code(Γ0)` and the instantiations give `Γ' = Γ0[τ̄/ᾱ]`; T-HEAP gives `Ψ; ᾱ; Γ0 ⊢ H(ℓ)`, and lemma 3 substitutes. Integers can never have a code type and labels never have type `int`, because T-INT and T-LAB are the only rules producing those types.
2. **Register-file subtyping.** If `Ψ ⊢ R : Γ1` and `Γ1 ≤ Γ2` then `Ψ ⊢ R : Γ2`. (Γ2 asks about fewer registers, at the same types.)
3. **Type substitution.** If `Ψ; Δ,α; Γ ⊢ I` and `Δ ⊢ τ` then `Ψ; Δ; Γ[τ/α] ⊢ I[τ/α]`. (Induction on the derivation; the interesting rule is T-INST, which needs `(τ1[τ2/β])[τ/α] = (τ1[τ/α])[τ2[τ/α]/β]`.)
4. **Register update.** If `Ψ ⊢ R : Γ` and `Ψ ⊢ w : τ` then `Ψ ⊢ R[r ↦ w] : Γ[r : τ]`.

**Progress, case `aop rd, rs, v ; I`.** T-SEQ and T-AOP give `rs : int` and `v : int` under `Γ`. Canonical forms: `R(rs)` and `R̂(v)` are integers, so the arithmetic rule fires.

**Progress, case `jmp v`.** T-JMP gives `v : code(Γ')`; canonical forms give `R̂(v) = ℓ ∈ dom(H)`, so the jump rule fires. Case `bnz r, v`: `R(r)` is an integer; if it is 0 the fall-through rule fires, otherwise argue as for `jmp`.

**Preservation, case `jmp v`.** We step to `(H, R, H(ℓ))`. `H` is unchanged so `⊢ H : Ψ` still holds. From T-JMP, `Γ ≤ Γ'`; by lemma 2, `Ψ ⊢ R : Γ'`. Canonical forms gives `Ψ;·;Γ' ⊢ H(ℓ)`. So T-MACH holds with register-file type `Γ'`. (The machine's register-file type *changes* across the step: preservation only asks for *some* type.)

**Preservation, case `mov rd, v ; I`.** By T-SEQ and T-MOV, `v : τ` and `Ψ;·;Γ[rd:τ] ⊢ I`. Since `Ψ ⊢ R̂(v) : τ` (for a register, from `Ψ ⊢ R : Γ`), lemma 4 gives `Ψ ⊢ R[rd ↦ R̂(v)] : Γ[rd:τ]`. Done.

What soundness gives you: the program never jumps into data, never does arithmetic on code pointers, never uses a register whose contents are unknown. What it does *not* give: termination, functional correctness, or any resource bound.

## 4.6 TAL-1: memory, aliasing and strong update

TAL-1 adds a heap of mutable tuples (and, in §4.7, a stack). The central problem is **initialisation**: a freshly allocated block contains garbage, and we want to fill it field by field, changing each field's type as we go. Changing the type of a location ("strong update") is only sound if nobody else can see that location.

### Syntax additions

```text
heap values      h ::= I | ⟨w1, ..., wn⟩            code blocks or tuples
word values      w ::= n | ℓ | ?                     ? = uninitialised junk
instructions     ι ::= ... | ld rd, rs[i] | st rd[i], rs | malloc rd, n | commit rd
                       | salloc n | sfree n          (stack; §4.7)
types            τ ::= ... | ptr(σ) | uptr(σ) | junk
allocated types  σ ::= ε | τ | σ1, σ2 | ρ            sequences of field types; ρ a sequence variable
```

`ptr(σ)` is a **shared** pointer: it may be aliased freely, and its fields' types never change. `uptr(σ)` is a **unique** pointer: the machine holds exactly one reference to the block, so its field types may change. `junk` types a field that has not been initialised. (In this presentation `malloc` fills new fields with a junk value; a variant that zero-fills and types new fields `int` works the same way.)

### Semantics (new rules)

```text
(H, R, malloc rd, n ; I)    → (H[ℓ ↦ ⟨?, ..., ?⟩], R[rd ↦ ℓ], I)     ℓ fresh, n fields
(H, R, ld rd, rs[i] ; I)    → (H, R[rd ↦ wi], I)
                               if R(rs) = ℓ, H(ℓ) = ⟨w0, ..., wn−1⟩, 0 ≤ i < n
(H, R, st rd[i], rs ; I)    → (H[ℓ ↦ ⟨w0, ..., R(rs), ..., wn−1⟩], R, I)   (field i replaced)
                               if R(rd) = ℓ, H(ℓ) = ⟨w0, ..., wn−1⟩, 0 ≤ i < n
(H, R, commit rd ; I)       → (H, R, I)                               (type-level only)
```

There is no `free`: shared heap memory is assumed to be reclaimed by a garbage collector, which is part of the TCB.

### Typing rules (new)

```text
--------------------------------------------------- (T-MALLOC)
Ψ;Δ ⊢ malloc rd, n : Γ → Γ[rd : uptr(junk, ..., junk)]          (n copies)

Γ(rs) = ptr(τ0, ..., τi, σ)  or  uptr(τ0, ..., τi, σ)     τi ≠ junk
--------------------------------------------------------------------- (T-LD)
Ψ;Δ ⊢ ld rd, rs[i] : Γ → Γ[rd : τi]

Γ(rd) = uptr(τ0, ..., τi, σ)    Γ(rs) = τ    τ is not a uptr type
--------------------------------------------------------------------- (T-ST-U)   strong update
Ψ;Δ ⊢ st rd[i], rs : Γ → Γ[rd : uptr(τ0, ..., τi−1, τ, σ)]

Γ(rd) = ptr(τ0, ..., τi, σ)     Γ(rs) = τi
--------------------------------------------------------------------- (T-ST-S)   weak update
Ψ;Δ ⊢ st rd[i], rs : Γ → Γ

Γ(rd) = uptr(σ)
------------------------------------------- (T-COMMIT)
Ψ;Δ ⊢ commit rd : Γ → Γ[rd : ptr(σ)]
```

Writing `ptr(τ0, ..., τi, σ)` means the field types are known at least up to index `i` (so the access is in bounds); the tail `σ` may be unknown (`ρ`). Moving a unique pointer must not duplicate it, so for `Γ(rs) = uptr(σ)` the move rule is `mov rd, rs : Γ → Γ[rd : uptr(σ)][rs : junk]`, and unique pointers may not be stored into memory (side condition of T-ST-U). Forgetting a unique pointer (dropping its register by subtyping) is fine: the block just becomes garbage.

### Why shared pointers only allow weak update

Suppose T-ST-U also applied to `ptr`. Then:

```text
; r1, r2 : ptr(int), and both hold the same label ℓ (aliases)
st r1[0], k          ; k a code label: r1 : ptr(code(...)) by the (unsound) strong update
ld r3, r2[0]         ; the type of r2 still says ptr(int), so r3 : int
add r3, r3, 1        ; well-typed, but r3 actually holds a label: STUCK
```

The checker tracks types per *register*, but the store changed the *location*. Strong update is only sound when the register is the sole path to the location, which is what `uptr` guarantees. Once initialisation is finished, `commit` turns the pointer into a `ptr`, after which it may be copied and stored anywhere but its field types are frozen.

### Soundness for TAL-1

Progress and preservation are stated as before. The heap typing splits: shared locations get fixed types in `Ψ`, while the types of uniquely owned locations are carried by the register file (`Γ(r) = uptr(σ)` describes `H(R(r))`). The extra invariant needed for preservation is:

> **Uniqueness invariant.** If `Γ(r) = uptr(σ)` and `R(r) = ℓ`, then `ℓ` occurs nowhere else in the machine state: not in another register, not in any heap tuple.

With it, the strong-update case of preservation is easy: only `r`'s type mentions `ℓ`, and the rule updates exactly that type. The `commit` case moves `ℓ` from the unique part into `Ψ` (the new `Ψ'` extends `Ψ`, and every old typing fact stays valid; "heap types only grow" is the usual monotonicity property). The `ld` case uses `τi ≠ junk` to know the loaded word is well typed (junk words have only type `junk`, which is never read). Progress for `ld`/`st` uses the "known up to index i" condition to show the index is in bounds.

## 4.7 Stacks and stack polymorphism

A stack is just a uniquely owned, growable tuple pointed to by a distinguished register `sp`. With `sp : uptr(σ)`, `σ` is the **stack type**, listing the slot types from the top down.

```text
(H, R, salloc n ; I) → (H[ℓ ↦ ⟨?,...,?, w̄⟩], R, I)   if R(sp) = ℓ, H(ℓ) = ⟨w̄⟩  (n junk slots pushed)
(H, R, sfree n ; I)  → (H[ℓ ↦ ⟨w̄'⟩], R, I)          if R(sp) = ℓ, H(ℓ) = ⟨w1,...,wn, w̄'⟩

Γ(sp) = uptr(σ)
-------------------------------------------------- (T-SALLOC)
Ψ;Δ ⊢ salloc n : Γ → Γ[sp : uptr(junk, ..., junk, σ)]     (n junks)

Γ(sp) = uptr(τ1, ..., τn, σ)
-------------------------------------------------- (T-SFREE)
Ψ;Δ ⊢ sfree n : Γ → Γ[sp : uptr(σ)]
```

Stack slots are read and written with `ld rd, sp[i]` and `st sp[i], rs`, using the `uptr` rules, so a slot can change type (it may hold an int now and a return address later). Because the stack is unique, popping and reusing frames is safe without garbage collection.

**Stack polymorphism.** A procedure should work whatever the caller's stack looks like below its arguments, and must leave that part alone. Quantify over the tail with a sequence variable `ρ`:

```text
inc : ∀ρ. code{ sp: uptr(int, ρ), ra: code{ r1:int, sp: uptr(ρ) } }

inc:  ld  r1, sp[0]      ; r1 : int          (T-LD: slot 0 has type int)
      add r1, r1, 1      ; r1 : int
      sfree 1            ; sp : uptr(ρ)      (T-SFREE with n = 1)
      jmp ra             ; {sp:uptr(ρ), ra:..., r1:int} ≤ {r1:int, sp:uptr(ρ)} ✓
```

`inc` cannot read below its argument: T-LD needs a known field type at the index, and everything below index 0 is the abstract `ρ`. It also must return with exactly `uptr(ρ)`, i.e. it must pop its argument and leave the caller's frames intact. This is the stack analogue of callee-saves.

A caller (with one saved int already in its own frame):

```text
main : code{ sp: uptr(int) }
main:  salloc 1          ; sp : uptr(junk, int)
       mov r1, 41        ; r1 : int
       st  sp[0], r1     ; strong update: sp : uptr(int, int)
       mov ra, after     ; ra : code{ r1:int, sp:uptr(int) }
       jmp inc[int]      ; instantiate ρ := int (the caller's frame)

after : code{ r1:int, sp: uptr(int) }
```

Check the jump: `inc[int] : code{sp: uptr(int, int), ra: code{r1:int, sp:uptr(int)}}`, and the current register file `{sp: uptr(int,int), r1:int, ra: code{r1:int, sp:uptr(int)}}` is a subtype ✓. At `after`, `r1 = 42` and the caller's saved slot is untouched.

## 4.8 Compiling to TAL-1: closures with existential types

To compile a higher-order language, a function value becomes a **closure**: a pair of a code pointer and an environment. Closures of the same source type can have different environment types, so the target type must *hide* the environment. That is an existential:

```text
τ ::= ... | ∃α.τ

Ψ;Δ;Γ ⊢ v : τ[τ'/α]
---------------------------------------------- (T-PACK)          operand form; erased at run time
Ψ;Δ;Γ ⊢ pack[τ', v] as ∃α.τ : ∃α.τ

Γ(r) = ∃α.τ      α ∉ Δ      Ψ; Δ,α; Γ[r : τ] ⊢ I
-------------------------------------------------- (T-UNPACK)
Ψ; Δ; Γ ⊢ unpack α, r ; I
```

Type translation (one simple calling convention: environment in `r1`, argument in `r2`, return address in `ra`, result in `r1`):

```text
⟦int⟧      = int
⟦T1 → T2⟧ = ∃α. ptr( code{ r1:α, r2:⟦T1⟧, ra: code{ r1:⟦T2⟧ } },  α )
```

The code part expects *its own* environment type `α`, and since `α` is opaque, a caller cannot do anything with the environment except hand it back to the matching code: closures cannot be mixed up or inspected.

### Worked example 2: compiling `λy:int. x + y` with `x` free

Code for the body (the environment is just the integer `x`):

```text
ℓadd : code{ r1:int, r2:int, ra: code{r1:int} }
ℓadd:  add r1, r1, r2           ; r1 := env + arg
       jmp ra                   ; {r1:int, r2:int, ra:...} ≤ {r1:int} ✓
```

Building the closure, with `x` in `r6 : int`. Let `C(α) = code{r1:α, r2:int, ra:code{r1:int}}`.

```text
malloc r5, 2                     ; r5 : uptr(junk, junk)
st r5[0], ℓadd                   ; r5 : uptr(C(int), junk)        (ℓadd : C(int))
st r5[1], r6                     ; r5 : uptr(C(int), int)
commit r5                        ; r5 : ptr(C(int), int)
mov r5, pack[int, r5] as ∃α.ptr(C(α), α)
                                 ; T-PACK: ptr(C(α), α)[int/α] = ptr(C(int), int) ✓
                                 ; r5 : ⟦int → int⟧
```

Applying the closure in `r5` to `4`, returning to `ℓk : code{r1:int}`:

```text
unpack β, r5                     ; Δ = β;  r5 : ptr(C(β), β)
ld  r7, r5[0]                    ; r7 : C(β) = code{r1:β, r2:int, ra:code{r1:int}}
ld  r1, r5[1]                    ; r1 : β
mov r2, 4                        ; r2 : int
mov ra, ℓk                       ; ra : code{r1:int}
jmp r7                           ; current Γ has r1:β, r2:int, ra:code{r1:int} ≤ precondition of C(β) ✓
```

At run time `r1 = x`, `r2 = 4`, control reaches `ℓadd`, which computes `x + 4` and jumps to `ℓk`. The calling code never learned that `β = int`.

A full compiler also uses stack types (so that continuations need not be heap-allocated), recursive types for recursive functions and data, and polymorphism to translate source polymorphism. A typical pass structure: CPS or stack-based conversion → closure conversion (introduces ∃) → hoisting (all code becomes top-level labels) → allocation (introduces `malloc`, `st`, `commit`) → code generation. Each pass is **type-preserving**: it translates typing derivations as well as terms, so the output comes with types.

## 4.9 Scaling up and real-world issues

Extensions a realistic TAL needs (standard techniques, summarised):

- **Recursive types** `μα.τ` with explicit `fold`/`unfold` coercions (erased), for lists, trees and recursive closures. They also allow a return-address type to mention its own register.
- **Sums / tagged unions.** A branch on a tag must refine the type of the data in the other fields. This needs singleton integer types (`S(n)`: the type of exactly the integer `n`) or union types refined by the branch.
- **Arrays.** A load with a *register* index needs a bounds check whose result the type system understands, i.e. dependent types over integers (as in dependently typed assembly language, DTAL) or a checked-load instruction treated as primitive.
- **Exceptions.** A handler is a code pointer stored on the stack (or in a register) with a stack type describing the frame it expects; raising pops to it.
- **Source polymorphism and objects**: encoded with higher-rank quantifiers and existentials.

Engineering issues in a real TAL for a commodity processor (TALx86 targeted a subset of IA-32 and was fed by a safe C dialect, Popcorn):

- Real instructions are messier: condition codes set by `cmp` and consumed by a later conditional jump, variable-length instructions, alignment, many addressing modes. The type system must give types to condition codes or restrict instruction pairs.
- **Annotation size and checking time**: every label needs a type and types repeat heavily; implementations share and abbreviate types and give only block-entry types, recomputing the types between instructions.
- **Separate compilation and linking**: each module has an interface of imported and exported labels with types; the linker checks that imports match exports (type-checked linking). Otherwise two separately verified modules can still be combined unsafely.
- **Runtime interface**: the garbage collector, allocation primitives and foreign/OS calls are trusted and given types by fiat; they belong to the TCB.

TAL versus a bytecode verifier: the JVM verifier checks similar register/stack typing for a high-level bytecode but must then trust the JIT that produces machine code; TAL checks the machine code itself.

## Common mistakes and exam traps

- **"Well-typed TAL code computes the right answer."** No. Soundness is *memory and control-flow safety* (never stuck); `prod` with `mov r3, 1` is well typed and wrong.
- Forgetting that **register types change** at every write: `Γ` before and after `mov r1, ℓ` differ.
- Checking a jump with type *equality* instead of **subtyping**: the current register file may know more than the target requires.
- Thinking a return-address type can mention its own register. Not without recursive types; omit it.
- Treating `∀α` as "any type the callee picks". The **caller** instantiates; the callee must treat `α` as opaque, which is exactly what forces it to preserve the value.
- Allowing strong update through a `ptr`. Only `uptr` permits type-changing stores; aliasing breaks it.
- Copying a `uptr` with `mov` and keeping both registers typed `uptr`: breaks the uniqueness invariant.
- Believing types cost something at run time. `[τ]`, `pack`, `unpack`, `commit` are erased.
- In preservation, forgetting that the register-file type *after* a jump is the target's `Γ'`, not the old `Γ`.

## Cheat sheet

```text
TAL-0 types      τ ::= int | code(Γ) | α | ∀α.τ          Γ: reg → τ    Ψ: label → τ
instr typing     Ψ;Δ ⊢ ι : Γ1 → Γ2        block typing  Ψ;Δ;Γ ⊢ I  ("I : code(Γ)")
key rules        aop: rs,v : int ⇒ Γ[rd:int]      mov: v:τ ⇒ Γ[rd:τ]
                 bnz r,v: r:int, v:code(Γ'), Γ ≤ Γ' ⇒ Γ → Γ
                 jmp v: v:code(Γ'), Γ ≤ Γ'       Γ1 ≤ Γ2 iff Γ1 ⊇ Γ2 (as maps)
heap             each label checked once against its declared (possibly ∀) type
soundness        progress + preservation; lemmas: canonical forms, Γ-subtyping, type subst., reg update
TAL-1 adds       ptr(σ) shared (weak update), uptr(σ) unique (strong update), junk, commit
                 malloc rd,n ⇒ uptr(junk^n);  ld needs τi ≠ junk;  no free (GC)
stack            sp : uptr(σ); salloc n pushes junk^n; sfree n pops n; ∀ρ makes caller frames opaque
closures         ⟦T1→T2⟧ = ∃α. ptr(code{r1:α, r2:⟦T1⟧, ra:code{r1:⟦T2⟧}}, α); pack/unpack erased
```

## Practice problems

**1. (Recall.)** State progress and preservation for TAL-0. Give three distinct stuck states.

**Solution.** Progress: if `⊢ M` then `M → M'` for some `M'`. Preservation: if `⊢ M` and `M → M'` then `⊢ M'`. Stuck states: `(H, R, jmp r1)` with `R(r1) = 7`; `(H, R, add r1, r2, r3 ; I)` with `R(r3) = ℓ`; `(H, R, bnz r1, ℓ ; I)` with `R(r1)` a label (or with `R(r1) = 5` and `ℓ ∉ dom(H)`).

**2. (Find the type error.)** Check `ℓ : code{r1:int, r2:code{r1:int}}` against

```text
ℓ:  mov r3, r2
    add r1, r1, r3
    jmp r2
```

**Solution.** Start with `Γ = {r1:int, r2:code{r1:int}}`. `mov r3, r2` gives `Γ[r3 : code{r1:int}]`. `add r1, r1, r3` needs `r3 : int` by T-AOP, but `r3 : code{r1:int}`: rejected at the second instruction. Running it would get stuck doing arithmetic on a label, which is exactly what T-AOP prevents.

**3. (Write code to a type.)** Write blocks of type `∀α. code{r1:α, r2:int, r3:code{r1:α}}` that loop `r2` times (for `r2 ≥ 0`) doing nothing else, then return. Explain why inserting `mov r1, 0` anywhere would be rejected.

**Solution.**

```text
spin : ∀α. code{ r1:α, r2:int, r3:code{r1:α} }
spin:  bnz r2, dec[α]          ; precondition of dec[α] equals the current Γ ✓
       jmp r3                  ; Γ ≤ {r1:α} ✓
dec  : ∀α. code{ r1:α, r2:int, r3:code{r1:α} }
dec:   sub r2, r2, 1
       jmp spin[α]
```

After `mov r1, 0` we have `r1 : int`, and every path leaves through `r3 : code{r1:α}` or through `spin[α]`/`dec[α]`, whose preconditions demand `r1 : α`. `int` and the type variable `α` are different types, so S-REGFILE fails. Conceptually: the caller may instantiate `α` with a code type and later jump through `r1`; returning `0` there would make it stuck.

**4. (Preservation case.)** Prove the preservation case for `bnz r, v ; I` when `R(r) ≠ 0`.

**Solution.** From T-SEQ and T-BNZ: `r : int`, `v : code(Γ')`, `Γ ≤ Γ'`, and the instruction maps `Γ → Γ`. The step goes to `(H, R, H(ℓ))` with `R̂(v) = ℓ`. The heap is unchanged, so `⊢ H : Ψ`. Lemma 2 with `Γ ≤ Γ'` gives `Ψ ⊢ R : Γ'`. Canonical forms (code case) gives `Ψ;·;Γ' ⊢ H(ℓ)`. Hence `⊢ (H, R, H(ℓ))` by T-MACH with `Γ'`. (When `R(r) = 0` the new state is `(H, R, I)`, and `Ψ;·;Γ ⊢ I` comes directly from T-SEQ.)

**5. (Aliasing.)** Why does TAL-1 need both `ptr` and `uptr`? Could we use only one?

**Solution.** `uptr` allows strong update because it is the only reference; this is needed to initialise a freshly allocated block field by field (`junk` → real types). But data in a functional language are shared (a list tail referenced by several lists, an environment captured by two closures), so after initialisation we need freely copyable pointers, and those can only support type-preserving (weak) stores, otherwise the aliasing counterexample of §4.6 gets stuck. With only `uptr` a pointer could never be duplicated, so sharing is impossible. With only `ptr` blocks could never be initialised incrementally (all fields would have to be supplied atomically at allocation).

**6. (Stack typing.)** Write and type-check `add2 : ∀ρ. code{sp: uptr(int, int, ρ), ra: code{r1:int, sp:uptr(ρ)}}` that pops two arguments and returns their sum in `r1`.

**Solution.**

```text
add2:  ld  r1, sp[0]     ; T-LD, slot 0 : int  ⇒ r1 : int
       ld  r2, sp[1]     ; T-LD, slot 1 : int  ⇒ r2 : int
       add r1, r1, r2    ; r1 : int
       sfree 2           ; sp : uptr(int,int,ρ) ⇒ uptr(ρ)
       jmp ra            ; {sp:uptr(ρ), r1:int, r2:int, ra:...} ≤ {r1:int, sp:uptr(ρ)} ✓
```

With `sfree 1` instead, `sp : uptr(int, ρ)`, which is not `uptr(ρ)`, so the return is rejected: the type system enforces the convention that the callee pops its arguments.

**7. (Closures.)** Under the translation of §4.8, two closures of source type `int → int` have environments of types `int` and `ptr(int, int)`. Show both get the same TAL-1 type, and explain why a caller cannot call one closure's code with the other's environment.

**Solution.** Each is `pack[τenv, p] as ∃α.ptr(C(α), α)` with `p : ptr(C(τenv), τenv)`; T-PACK checks `ptr(C(α), α)[τenv/α] = ptr(C(τenv), τenv)`, which holds for `τenv = int` and for `τenv = ptr(int,int)`, and the result type `∃α.ptr(C(α), α)` is the same in both cases. Unpacking closure 1 introduces a fresh `β1`, closure 2 a fresh `β2`. The code from closure 1 has type `C(β1)` and needs `r1 : β1`; the environment from closure 2 has type `β2 ≠ β1`. So the mismatched call fails S-REGFILE at the `jmp`.

**8. (Concept.)** "Since the source program was type-checked, checking the target is redundant." Refute this in three sentences.

**Solution.** Compilation passes (closure conversion, register allocation, optimisation) and linking can introduce bugs that break source invariants, so a well-typed source does not imply a safe binary. The code consumer may not trust (or even have) the producer's compiler, but it can run a small independent target type checker, which shrinks the trusted computing base from "the whole compiler" to "checker + runtime". Target types also let the consumer check separately compiled modules at link time.

## Paired lab

Verify register preconditions at control-flow transfers. These labs are small, original models, not full implementations of the chapter calculi.

- [Python source](../examples/python/04-typed-assembly.py)
- [Rust source](../examples/rust/04-typed-assembly.rs)
