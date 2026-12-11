# 8. Design Considerations for ML-Style Module Systems

Original study notes keyed to the chapter by Robert Harper and Benjamin C. Pierce. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

## Learning outcomes

After working through this note you should be able to:

- Explain structures, signatures and functors, and check by hand whether a structure matches a signature (realization, width and depth matching, polymorphic instances, functor contravariance).
- Distinguish opaque and manifest (transparent) type components, transparent and opaque ascription (sealing), and explain translucent sums / manifest types and the strengthening ("selfification") rule.
- State the phase distinction, phase-split a structure or functor into a static (type-level) and dynamic (value-level) part, and explain why it forbids types that depend on run-time computation.
- Use sharing constraints and `where type` / `with type` to express type equalities between modules, and explain fibered versus parameterized signature families.
- Compare generative and applicative functors (including when applicative functors are unsound for abstraction), first-class and second-class modules, and explain the avoidance problem.
- Read and write small OCaml and SML module programs and predict exactly which lines type-check.

The code below uses OCaml unless marked SML. No OCaml or SML compiler was available when these notes were written, so the expected compiler behaviour is stated from the languages' specifications; check it yourself in a toplevel (`ocaml`, or an SML system such as SML/NJ or Poly/ML).

## 8.1 Basic modularity: interfaces and implementations

A large program is split into **components** that communicate only through **interfaces**. ML separates two languages:

- The **core language**: types and expressions (`int`, `'a list`, `fun x -> x + 1`).
- The **module language**: **structures** (implementations: packages of type, value and module definitions), **signatures** (interfaces: specifications of those components), and **functors** (functions from structures to structures).

```ocaml
module type COUNTER = sig        (* a signature *)
  type t                         (* opaque type specification: clients do not learn what t is *)
  val zero : t
  val inc  : t -> t
  val get  : t -> int
end

module Up : COUNTER = struct     (* a structure, sealed with COUNTER *)
  type t = int
  let zero = 0
  let inc n = n + 1
  let get n = n
end

module Down : COUNTER = struct
  type t = int
  let zero = 0
  let inc n = n - 1
  let get n = - n
end

let () =
  Printf.printf "%d %d\n" (Up.get (Up.inc (Up.inc Up.zero)))
                          (Down.get (Down.inc (Down.inc Down.zero)))
(* prints: 2 2 *)

(* let bad = Up.inc 3           rejected: 3 has type int, but Up.inc expects Up.t        *)
(* let mix = Up.get Down.zero   rejected: Down.t and Up.t are different abstract types    *)
```

The governing principle is **representation independence**: a client type-checked against COUNTER works with *any* structure matching COUNTER, so Up can be replaced by Down without the client noticing. Chapter 7 proves the corresponding semantic fact (these two counters are contextually equivalent).

## 8.2 Typing modules and signature matching

### A small module calculus

```text
Paths       p ::= X | p.X                          (module variables and projections)
Modules     M ::= p | struct D1 … Dn end | M :> S | functor (X : S) -> M | M1 (M2)
Decls       D ::= type t = τ | val x = e | module X = M
Signatures  S ::= sig Spec1 … Specn end | functor (X : S1) -> S2
Specs    Spec ::= type t | type t = τ | val x : σ | module X : S
Core types  τ ::= … | p.t                          (type projection only from a PATH)
```

A signature is a **dependent record type**: later specifications may mention earlier type components (`val zero : t`), and in a functor signature the result may mention the parameter (`functor (X : S) -> sig type u = X.t end`).

### Module typing rules (simplified)

```text
            Γ(X) = S                         Γ ⊢ M : S    Γ ⊢ S ≤ S'
(M-Var)  ───────────            (M-Sub)  ────────────────────────────
          Γ ⊢ X : S                           Γ ⊢ M : S'

           Γ ⊢ p : sig … type t … end                          Γ ⊢ M : S
(M-Self) ─────────────────────────────────── (p a path)  (M-Seal) ────────────────
           Γ ⊢ p : sig … type t = p.t … end                     Γ ⊢ (M :> S) : S

             Γ, X : S ⊢ M : R                                 Γ ⊢ F : functor (X : S) -> R    Γ ⊢ p : S
(M-Fct) ──────────────────────────────────────────  (M-App) ─────────────────────────────────────────
         Γ ⊢ functor (X : S) -> M : functor (X : S) -> R                  Γ ⊢ F (p) : R[p/X]

            Γ ⊢ p : sig … type t = τ … end
(Eq-Path) ─────────────────────────────────
                    Γ ⊢ p.t ≡ τ
```

- **M-Self (strengthening, "selfification")**: an abstract type component of a *named* module p is known to equal p.t. This is what makes `module B = A` give B.t = A.t.
- **M-Seal**: the sealed module has *only* the information in S. A sealed expression is not a path, so its types can only be named after binding it: `module X = (M :> S)` creates a new abstract type X.t.
- **M-App** substitutes the argument *path* into the result. For a non-path argument there is nothing to substitute, which leads to the avoidance problem (8.9).

### Signature matching (subsignature) rules

```text
(Sub-Sig)   sig D1 … Dm end ≤ sig E1 … En end  if every Ej has a same-named, same-sort Di (extra Di are
            forgotten: WIDTH), and, after substituting S1's type definitions for S2's type names
            (the REALIZATION), Di ≤ Ej for each matched pair (DEPTH).

(Spec-Abs)  type t ≤ type t              type t = τ ≤ type t           (any definition meets an opaque spec)
(Spec-Man)  type t = τ ≤ type t = τ'     if τ ≡ τ'
            type t ≤ type t = τ'         only if t ≡ τ' is already provable (e.g. via strengthening)
(Spec-Val)  val x : σ1 ≤ val x : σ2      if σ2 is an instance of σ1 (σ1 at least as polymorphic)
(Spec-Mod)  module X : S1 ≤ module X : S2   if S1 ≤ S2

                       Γ ⊢ S2' ≤ S2          Γ, X : S2' ⊢ R ≤ R'
(Sub-Fct)  ──────────────────────────────────────────────────────────
           Γ ⊢ functor (X : S2) -> R  ≤  functor (X : S2') -> R'
```

Functor signatures are **contravariant in the parameter** and covariant in the result, exactly like function types.

### Worked Example 8.1: matching and sealing, step by step

```ocaml
module M = struct
  type t = int
  let zero = 0
  let inc n = n + 1
  let get n = n
  let secret = 42
end
```

1. **Principal signature** inferred for M (the most specific one):
   `sig type t = int  val zero : int  val inc : int -> int  val get : int -> int  val secret : int end`.
2. **Match against COUNTER.** Realization: t ↦ int (from M's definition).
   - `type t = int ≤ type t` by Spec-Abs. ✓
   - `val zero : int ≤ val zero : t`: after realization the spec reads `int`. ✓
   - `inc : int -> int ≤ inc : t -> t` becomes `int -> int`. ✓
   - `get : int -> int ≤ get : t -> int` becomes `int -> int`. ✓
   - `secret` has no spec in COUNTER: forgotten by width. ✓
3. **Seal**: `module C = (M : COUNTER)` (OCaml) or `structure C :> COUNTER = M` (SML). Clients see only COUNTER: C.t is abstract, `C.secret` does not exist, and `C.inc 3` is rejected.
4. **Transparent ascription (SML only)**: `structure T : COUNTER = M` checks the same matching but *keeps* the realization, so T.t = int is still visible and `T.inc 3` is accepted. T.secret is still hidden (width).

A value-spec subtlety: a structure with `let id x = x` (type `'a -> 'a`) matches `val id : int -> int`, but a structure with `let id (x : int) = x` does not match `val id : 'a -> 'a`.

### Evaluation of modules

Type-checking happens entirely before evaluation. At run time, structures are evaluated top to bottom (each `let` may have effects), and a functor body is evaluated **every time the functor is applied**. Re-running effects on each application is one reason for generative functors (8.8).

## 8.3 Compilation and linking

- **Separate compilation**: a unit is type-checked and compiled using only the *signatures* of the units it depends on (in OCaml, a `.ml` file is compiled against the compiled `.mli` interfaces of its dependencies). Clients do not need the implementation's source.
- **What a signature must say**: everything clients may rely on. If clients must know `t = int` (to pass ints, or so that the compiler can specialize code), the signature must say `type t = int`; otherwise say `type t`. A signature that is too weak makes clients fail to type-check; one that is too strong leaks the representation.
- **Principal signatures**: separate compilation against a signature loses nothing only if every module has a most specific signature that the compiler can compute and write out. This property is threatened by the avoidance problem (8.9).
- **Linking as functor application**: a unit with free references to other units behaves like a functor over their signatures; linking applies these functors in dependency order. Plain ML linking forbids cycles; recursive modules (8.9) are a separate, harder feature.
- **Recompilation cut-off**: if an implementation changes but its interface does not, clients need not be re-type-checked. Cross-module inlining weakens this in practice, because the compiled client depends on more than the interface.

## 8.4 The phase distinction

**Principle.** Every module has a **static part** (its type components, known at compile time) and a **dynamic part** (its value components, computed at run time). Type checking may use only static information: whether two types are equal must never depend on running code.

Consequences:

- Type projection is allowed only from paths (determinate modules). A conditional module `if b then M1 else M2` (not legal ML) would have a type component that depends on the run-time value of b, so `(if b then M1 else M2).t` cannot be compared statically.
- Functors must take static input to static output: the static part of F(A) may depend only on the static part of A.

**Phase splitting** makes this precise (Harper, Mitchell and Moggi showed that a module calculus with structures and functors can be translated this way into a core calculus). A structure becomes a pair (types, values). A functor becomes a pair (type-level function, polymorphic value-level function).

### Worked Example 8.2: phase-splitting a functor

```ocaml
module type ELT = sig type t val x : t end

module Pair (X : ELT) = struct
  type u = X.t * X.t
  let y = (X.x, X.x)
end

module A = struct type t = int let x = 3 end
module PA = Pair (A)
let () = let (a, b) = PA.y in Printf.printf "%d %d\n" a b     (* prints: 3 3 *)
```

1. Signature of Pair: `functor (X : ELT) -> sig type u = X.t * X.t  val y : u end`.
2. **Static part**: a type-level function `Pair_s = λt. t × t`, of kind `Type ⇒ Type`. Because u is manifest, the static part is fully known.
3. **Dynamic part**: a polymorphic function `Pair_d = Λt. λx:t. (x, x)`, of type `∀t. t → t × t`. The value part receives the static part of its argument as a type argument.
4. **Application Pair(A)**: static part `Pair_s(int) = int × int`, so PA.u ≡ int * int (clients may use PA.y as a pair of ints). Dynamic part `Pair_d [int] 3 ⇒ (3, 3)`.
5. Check: the static result was computed without evaluating anything, and no type depends on the value 3.

A sealed functor result (`... -> sig type u val y : u end`) phase-splits the same way, except that the static part is hidden from clients: they see an abstract type in place of `int × int`.

## 8.5 Abstract type components, manifest types and sealing

### Opaque, manifest, translucent

- **Opaque** spec `type t`: the type exists, its identity is hidden.
- **Manifest** (transparent) spec `type t = τ`: the equation is part of the interface. This is a **type abbreviation in a signature**.
- **Translucent** signatures mix the two freely: `sig type key = string  type 'a table  val find : key -> 'a table -> 'a option end`. Harper and Lillibridge called such dependent record types **translucent sums**; Leroy's **manifest types** are the same idea. A type-theoretic reading uses **singleton kinds**: `type t = int` means t has kind S(int), the kind whose only member is int, while `type t` has kind Type.

The point of translucency is control: the programmer decides, component by component, which equations clients may use.

### Ascription: transparent versus opaque

| Construct | SML | OCaml |
|---|---|---|
| Opaque ascription (sealing) | `structure C :> S = M` | `module C : S = M` or `(M : S)` |
| Transparent ascription | `structure C : S = M` | no direct equivalent; use manifest specs, e.g. `S with type t = int` |
| Add an equation to a signature | `S where type t = int` | `S with type t = int` |

In OCaml, ascription hides exactly the type definitions that the signature does not state, so OCaml ascription behaves as opaque for abstract specs. SML's transparent `:` keeps all type definitions visible; it only restricts which components exist and specializes polymorphic value types.

### Strengthening in action

```ocaml
module A : sig type t val x : t val f : t -> int end = struct
  type t = int  let x = 7  let f n = n * 2
end
module B = A                  (* B : sig type t = A.t  val x : A.t  val f : A.t -> int end *)
let ok = A.f B.x              (* accepted: B.t = A.t by strengthening; value 14 *)
module C = (A : sig type t val x : t val f : t -> int end)
                              (* OCaml: C has exactly the given signature, so C.t is a NEW abstract type *)
(* let bad = A.f C.x             rejected: C.x : C.t, but A.f expects A.t *)
```

Without strengthening, every alias would create a new abstract type, breaking the intuitive rule that a name for a module is just a name. Contrast: an explicit ascription in OCaml (line C), or SML's `:>`, seals the module again and creates a genuinely new abstract type, even when the thing sealed is a path. In SML, the transparent `structure C : S = A` would instead keep C.t = A.t.

### Determinate and indeterminate modules

A module expression is **determinate** if its type components are statically fixed. Paths are determinate. Sealed expressions, and anything whose type components could depend on computation (first-class module unpacking, generative functor applications), are **indeterminate**: each evaluation may yield "different" types, so the type system must treat their types as fresh and abstract. Only after binding an indeterminate module to a name (which makes a path) can its types be referred to. That is why type projection is restricted to paths.

## 8.6 Module hierarchies and sharing

Structures can contain substructures, giving hierarchical namespaces (`Compiler.Front.Lexer.next`). The classic difficulty is the **diamond**: two components built independently on a common base must agree on the base's types when they are combined.

```sml
(* SML *)
signature SYMBOL = sig
  type symbol
  val intern : string -> symbol
  val name   : symbol -> string
end
signature LEXER  = sig structure Sym : SYMBOL  val next  : string -> Sym.symbol list end
signature PARSER = sig structure Sym : SYMBOL  type ast  val parse : Sym.symbol list -> ast end

functor Front (structure L : LEXER
               structure P : PARSER
               sharing type L.Sym.symbol = P.Sym.symbol) =
struct
  fun run s = P.parse (L.next s)
end
```

Without the `sharing` line, `P.parse (L.next s)` is rejected: L.Sym.symbol and P.Sym.symbol are two unrelated abstract types. The constraint says the functor may be applied only to arguments in which they are equal, and inside the body it may assume so.

The OCaml version states the equality with `with type` on the second parameter:

```ocaml
module Front (L : LEXER) (P : PARSER with type Sym.symbol = L.Sym.symbol) = struct
  let run s = P.parse (L.next s)
end
```

Applying `Front` to a lexer and a parser built from the *same* symbol module (so both Sym.symbol types strengthen to the same path) type-checks; applying it to a parser built over a different symbol module is rejected at the application.

## 8.7 Signature families: fibration versus parameterization

Often we want a *family* of signatures, such as "queues of elements of type τ", for every τ. Two designs:

- **Parameterization**: the signature takes the type as a parameter, as in a hypothetical `QUEUE(elt)`. You must decide in advance which components are parameters, and in hierarchies the parameter lists grow and must be threaded everywhere.
- **Fibration** (the ML choice): one signature with an abstract component, specialized afterwards:

```ocaml
module type QUEUE = sig
  type elt
  type q
  val empty : q
  val push  : elt -> q -> q
  val pop   : q -> (elt * q) option
end
module type INT_QUEUE = QUEUE with type elt = int   (* a fibre of the family *)
```

With fibration, *any* abstract component can be specialized later by `with type` / `where type`, and sharing between several modules is expressed by equations rather than by threading parameters. The cost is that the family structure is implicit, so the type checker must reason about equations attached to signatures.

## 8.8 Module families: functors, generative and applicative

A functor is a function from structures to structures. Its signature is a dependent function type: `functor (X : S) -> R`, where R may mention X's types.

```ocaml
module type ORD = sig type t val compare : t -> t -> int end

module MakeSet (O : ORD) : sig
  type elt = O.t                (* manifest: result explicitly depends on the argument *)
  type set                      (* opaque: representation hidden *)
  val empty  : set
  val add    : elt -> set -> set
  val member : elt -> set -> bool
end = struct
  type elt = O.t
  type set = elt list
  let empty = []
  let add x s = if List.exists (fun y -> O.compare x y = 0) s then s else x :: s
  let member x s = List.exists (fun y -> O.compare x y = 0) s
end

module IntOrd = struct type t = int let compare = compare end
module S1 = MakeSet (IntOrd)
let () = Printf.printf "%b\n" (S1.member 2 (S1.add 2 S1.empty))     (* prints: true *)
```

### Generative versus applicative

The question: if F is applied twice to the same argument, are the resulting abstract types equal?

- **Generative** (SML): each application creates **fresh** abstract types. `MkSet(IntOrd).set` from two applications are different types.
- **Applicative** (OCaml's default): the abstract type of `F(p)` is the path type `F(p).t`, so two applications to the **same path** give **equal** types.

### Worked Example 8.3: predicting which lines type-check

OCaml (applicative):

```ocaml
module S1 = MakeSet (IntOrd)
module S2 = MakeSet (IntOrd)
let a : S1.set = S2.add 1 S1.empty          (* accepted: S1.set = MakeSet(IntOrd).set = S2.set *)

module S3 = MakeSet (struct type t = int let compare = compare end)
(* let b = S3.add 1 S1.empty                   rejected: the argument is not a path, so S3.set
                                               is a fresh abstract type, unrelated to S1.set *)
```

Step by step for line `a`: S1 is a path, so by strengthening S1.set ≡ MakeSet(IntOrd).set; likewise S2.set ≡ MakeSet(IntOrd).set; the two are the same path type, so the types match. For S3 the argument is a structure literal; no path names the result's type, so it must be treated as new.

SML (generative):

```sml
functor MkSet (O : ORD) :> SET where type elem = O.t = struct (* … list-based … *) end
structure T1 = MkSet (IntOrd)
structure T2 = MkSet (IntOrd)
(* T1.add (1, T2.empty)   rejected: T1.set and T2.set are distinct abstract types *)
val ok = T1.member (1, T1.add (1, T1.empty))   (* accepted: elem = int is manifest *)
```

(Here SET is assumed to declare `type elem` and `type set`, with curried-or-tupled operations as you prefer; the point is which type equalities hold.)

OCaml can also declare a **generative** functor by giving it a unit parameter: `module F () = struct … end`, applied as `F ()`. Each application then yields fresh types.

### When applicative functors are unsound for abstraction

Applicativity is safe when the functor body is pure. If the body creates **state**, two applications to the same argument share type identity but not state, and invariants tied to the state break:

```ocaml
module type TABLE = sig
  type key
  val add  : string -> key
  val find : key -> string
end

module MakeTable (U : sig end) : TABLE = struct
  type key = int
  let tbl  = Hashtbl.create 16           (* fresh table on EVERY application *)
  let next = ref 0
  let add s = let k = !next in incr next; Hashtbl.add tbl k s; k
  let find k = Hashtbl.find tbl k        (* invariant: every key was issued by THIS table *)
end

module U  = struct end
module T1 = MakeTable (U)
module T2 = MakeTable (U)
let k = T1.add "hello"
(* let s = T2.find k   type-checks (T1.key = T2.key applicatively) but raises Not_found at run time *)
```

The abstraction was supposed to guarantee "a key is always valid in its table", and applicativity lets a key from T1 reach T2. With the generative version `module MakeTable () : TABLE = …` and `T1 = MakeTable ()`, `T2 = MakeTable ()`, the line `T2.find k` is rejected at compile time. Rule of thumb: **use generative functors when the body allocates state or otherwise depends on effects; applicative functors are convenient for pure functors such as set or map constructors**, where sharing types between applications is exactly what you want.

### Higher-order functors

A functor may take or return functors (`functor (F : functor (X : ORD) -> SET) -> …`). With generative semantics the result of applying a functor parameter is always opaque. With applicative semantics, more equalities propagate (`F(X).set` can be expressed even when F is a parameter), which makes higher-order functors much more useful but complicates the theory.

## 8.9 Advanced topics

### First-class versus second-class modules

In standard ML (SML '97) modules are **second-class**: they cannot be passed to core-language functions, stored in data structures, or chosen by a run-time conditional. This keeps the phase distinction trivial: every module's static part is known at compile time.

**First-class modules** (OCaml packages, or modules as existential types in type theory) let a module become a value. The phase distinction is preserved by treating **unpacking like opening an existential**: each unpacking yields fresh abstract types.

```ocaml
let pick (up : bool) : (module COUNTER) =
  if up then (module Up : COUNTER) else (module Down : COUNTER)

let twice (module C : COUNTER) = C.get (C.inc (C.inc C.zero))   (* result type int: no type escapes *)

let () = Printf.printf "%d %d\n" (twice (pick true)) (twice (pick false))   (* prints: 2 2 *)

(* let leak (module C : COUNTER) = C.zero
     rejected: its type would be C.t, which would escape the scope of C *)
```

The run-time choice is allowed because nothing static depends on it: inside `twice`, C.t is a fresh abstract type.

### The avoidance problem

When a module or value whose signature mentions a **local** module X is used outside X's scope, the type checker must find a signature that **avoids** X, ideally the *least* (most informative) such signature, so that principal signatures still exist.

### Worked Example 8.4: avoidance, three cases

Let X be local, with `X : sig type t  val v : t  val show : t -> string end` (sealed, so X.t is abstract), and consider the body's signature outside X's scope.

1. **Easy: the type has a local name.** Body `struct type u = X.t  let w = X.v  let s = X.show end` has signature `sig type u = X.t  val w : X.t  val s : X.t -> string end`. Rewrite X.t as u and drop the equation: `sig type u  val w : u  val s : u -> string end`. This is a supersignature (forgetting an equation is allowed by Spec-Abs) and it is the least one. Principal. ✓
2. **No name.** Body `struct let w = X.v end` has signature `sig val w : X.t end`. Without X there is no type to give w: ML core types have no subtyping and no "some type" type, and `sig type u val w : u end` is not a supersignature (it adds a component). So no X-free supersignature exists, and the program is rejected. In OCaml:

   ```ocaml
   let f () =
     let module X = (struct type t = int let v = 3 end : sig type t val v : t end) in
     X.v
   (* rejected: the type constructor X.t would escape its scope *)
   ```
3. **Contravariant position.** Body containing `module G : functor (Y : sig type s = X.t end) -> sig end`. A supersignature may only *shrink* G's parameter signature (contravariance), and every subsignature of `sig type s = X.t end` must still fix s = X.t. No X-free candidate exists.

In richer systems (higher-order functors, singleton kinds) there can be several incomparable X-free supersignatures with no least one; then principal signatures fail. Responses in practice: reject the program and ask for an annotation (OCaml's escape errors), require explicit signatures at such points, or extend the internal type language with existentially hidden components so that a best signature always exists.

### Recursive modules

Recursive modules (OCaml's `module rec A : SA = … and B : SB = …`) let mutually dependent components be defined across module boundaries. They require explicit signatures, raise questions about which components may be used before they are initialized, and complicate type identity (a module must see its own abstract types consistently from inside and outside). They are outside classic ML and remain an area where designs differ.

## 8.10 Relation to existing languages

- **SML '97**: second-class modules; generative functors; transparent `:` and opaque `:>` ascription; `sharing type` and `where type`; first-order functors only in the standard (some implementations add higher-order functors).
- **OCaml**: applicative functors by default, generative functors with `()`; ascription opaque for abstract specs; `with type` (and `with module`) to add equations; first-class modules; recursive modules; higher-order functors.
- **Haskell**: module export lists provide abstraction (export a type without its constructors), but there are no functors or signatures as in ML; type classes cover some functor use cases (one instance per type, resolved implicitly).
- **Rust traits and associated types** sketch part of this design space, but they do not implement arbitrary ML signatures or generative functor application. Compare by feature, not by name: an associated type is like a manifest-or-abstract type component of an interface; a generic function bounded by a trait is like a functor applied implicitly, but there is no sealing that creates a fresh type identity per application.

## 8.11 Reading recipe

For any unfamiliar module example:

1. Write the principal signature of each structure.
2. Mark which type equalities each consumer knows (manifest, strengthened through paths, added by `with`/`where`/`sharing`) and which are hidden (sealed, opaque).
3. For each functor application, ask whether the argument is a path and whether the functor is generative or applicative.
4. For each local module, check whether its types escape (avoidance).

## Common mistakes and exam traps

- **SML `:` versus `:>`.** Transparent ascription keeps `t = int` visible; only `:>` hides it.
- **Thinking equal representations give equal types.** Two sealed modules that both use int for `t` have unrelated abstract types (see the check question below).
- **Forgetting strengthening.** `module B = A` does *not* create a new type; `module B = (struct … end : S)` does.
- **Projecting types from non-paths.** `(F (struct … end)).t` is not a legal type in OCaml; bind the module first.
- **Getting functor subtyping backwards.** Parameter signatures are contravariant: a functor that accepts *more* arguments is a subtype.
- **Assuming applicative functors are always safe.** They break abstraction invariants when the body is stateful.
- **Confusing phase distinction with separate compilation.** The phase distinction is about types never depending on run-time values; separate compilation is about compiling against interfaces. They support each other but are different properties.
- **Believing first-class modules break type abstraction.** Unpacking yields fresh abstract types, exactly like opening an existential.

## Cheat sheet

```text
Structure = implementation; signature = interface (dependent record type); functor = structure → structure
Matching S1 ≤ S2: width (forget extras) + depth (each spec met) after REALIZATION of S2's types by S1's
   type t = τ ≤ type t;  type t = τ ≤ type t = τ' iff τ ≡ τ';  val x:σ1 ≤ val x:σ2 iff σ2 instance of σ1
   functor (X:S) -> R ≤ functor (X:S') -> R'  iff  S' ≤ S  and  R ≤ R'
Strengthening: p : sig type t … end  ⇒  p : sig type t = p.t … end   (aliases preserve identity)
Sealing M :> S: only S's info survives; result is indeterminate, so bind it to name its types
Translucent = mix of opaque `type t` and manifest `type t = τ` (singleton kind S(τ))
Phase distinction: types never depend on run-time values; phase split = (static part, dynamic part)
   functor ↦ (λt. static result,  Λt. λx. dynamic result)
Sharing / where type / with type: add type equations; ML signature families are FIBERED
Generative (SML; OCaml F ()): fresh types per application — needed if body has state
Applicative (OCaml F(p)):     F(p).t = F(p).t for the same PATH p; non-path argument ⇒ fresh type
Second-class (SML) vs first-class (OCaml packages: unpack = open existential, fresh types)
Avoidance: find least supersignature not mentioning local X; may not exist ⇒ reject / annotate
```

## Practice problems

**Problem 1 (matching).** Let S_A = `sig type t = int  val f : t -> t end` and S_O = `sig type t  val f : t -> t end`. (a) Is S_A ≤ S_O? (b) Is S_O ≤ S_A? (c) Does `struct type t = bool let f x = not x let g = 1 end` match S_O? Does it match S_A?

**Solution.** (a) Yes: `type t = int ≤ type t` (Spec-Abs) with realization t ↦ int; then `val f : int -> int ≤ val f : int -> int`. (b) No: `type t ≤ type t = int` would need t ≡ int, which is not provable for an opaque t. (c) The principal signature is `sig type t = bool  val f : bool -> bool  val g : int end`. Against S_O: realization t ↦ bool, f matches, g is forgotten (width): yes. Against S_A: `type t = bool ≤ type t = int` needs bool ≡ int: no.

**Problem 2 (transparent versus opaque).** In SML, given `structure M = struct type t = int  val x = 5  fun f n = n + 1 end` and `signature S = sig type t  val x : t  val f : t -> t end`, say which lines are accepted: (i) `structure T : S = M;  val a = T.f 3;` (ii) `structure O :> S = M;  val b = O.f 3;` (iii) `val c = O.f O.x;` (iv) `val d = T.f O.x;`

**Solution.** (i) Accepted: transparent ascription keeps T.t = int, so 3 : T.t; a = 4. (ii) Rejected: O.t is abstract and 3 : int. (iii) Accepted: O.x : O.t and O.f : O.t -> O.t; the value is 6, but clients cannot print it as an int without an exported conversion. (iv) Rejected: T.f expects T.t (= int) but O.x : O.t, which is abstract and different from int.

**Problem 3 (phase splitting).** Phase-split

```ocaml
module Wrap (X : sig type t val x : t val combine : t -> t -> t end) = struct
  type w = X.t list
  let one  = [X.x]
  let two  = [X.combine X.x X.x]
end
```

and compute both parts of `Wrap (struct type t = string let x = "a" let combine = (^) end)`.

**Solution.** Static part: `Wrap_s = λt. t list`, of kind `Type ⇒ Type`. Dynamic part: `Wrap_d = Λt. λr:{x : t, combine : t → t → t}. {one = [r.x], two = [r.combine r.x r.x]}`, of type `∀t. {x:t, combine:t→t→t} → {one : t list, two : t list}`. For the application: static `Wrap_s(string) = string list`, so the result's w ≡ string list. Dynamic: `one = ["a"]` and `two = ["a" ^ "a"] = ["aa"]`. No type depended on the strings.

**Problem 4 (generative versus applicative).** With MakeSet and IntOrd as in 8.8, in OCaml, which lines are accepted?

```ocaml
module P = MakeSet (IntOrd)
module Q = MakeSet (IntOrd)
module R = MakeSet (struct type t = int let compare = compare end)
let l1 = P.add 1 Q.empty
let l2 = R.add 1 R.empty
let l3 = R.add 1 P.empty
let l4 = P.member 1 l1
```

**Solution.** l1 accepted: P.set ≡ MakeSet(IntOrd).set ≡ Q.set (applicative, same path). l2 accepted (same module R). l3 rejected: R's argument is not a path, so R.set is fresh. l4 accepted, with value true: l1 has type Q.set, which equals P.set, and elt = int is manifest. In SML with a generative, opaquely sealed MkSet, l1 would be rejected (P.set and Q.set would be distinct), and so would l4, because it uses l1.

**Problem 5 (sharing).** A functor `Link` takes `D : DB` and `C : CACHE`, where both signatures contain a substructure `K : sig type key val hash : key -> int end`, and its body passes keys from D to C. Write the parameter specification in SML and in OCaml, and explain what happens at an application where D.K and C.K are two separately sealed modules.

**Solution.** SML: `functor Link (structure D : DB  structure C : CACHE  sharing type D.K.key = C.K.key) = struct … end`. OCaml: `module Link (D : DB) (C : CACHE with type K.key = D.K.key) = struct … end`. If D.K and C.K are two separately sealed modules, their key types are distinct abstract types, so the application is rejected: the sharing equation cannot be verified. The fix is to build both D and C from the same key module (for example, functors applied to a common `K`), so that both key types strengthen to the same path `K.key`.

**Problem 6 (functor subtyping).** Is `functor (X : sig type t  val x : t end) -> sig val n : int  val m : int end` a subsignature of `functor (X : sig type t  val x : t  val y : t end) -> sig val n : int end`?

**Solution.** Yes. Parameter (contravariant): we need `sig type t val x : t val y : t end ≤ sig type t val x : t end`, which holds by width. Result (covariant, under the assumption X has the smaller parameter signature): `sig val n : int val m : int end ≤ sig val n : int end` by width. A functor that demands less of its argument and promises more about its result can be used wherever the other is expected.

**Problem 7 (avoidance).** For a local sealed module `X : sig type t  val v : t  val eq : t -> t -> bool end`, give the least X-free supersignature, or explain why none exists, for bodies with signatures (a) `sig type a = X.t  type b = X.t  val v : a  val eq : b -> b -> bool end`, (b) `sig val same : bool end`, (c) `sig val eqv : X.t -> bool end`.

**Solution.** (a) `sig type a  type b = a  val v : a  val eq : a -> a -> bool end`. The equation b = a must be kept, otherwise information is lost: `eq v v` type-checks in the original and must still type-check. (b) The signature does not mention X at all, so it is its own least X-free supersignature. (c) None exists: X.t occurs in a value type and has no local name, and core types have no subtyping, so the program is rejected (OCaml reports that X.t would escape its scope). Adding `type u = X.t` to the body would turn it into case (a).

**Problem 8 (phase distinction and first-class modules).** Explain why SML forbids `structure M = if b then M1 else M2`, and how OCaml's first-class modules allow choosing an implementation at run time without breaking the phase distinction.

**Solution.** If the conditional were allowed with M bound as a path, M.t would be M1.t or M2.t depending on the run-time value of b, so type equality would depend on evaluation, which violates the phase distinction (and in general is undecidable). OCaml lets you choose a *package* value `(module M1 : S)` or `(module M2 : S)` at run time, but unpacking it (`let module M = (val p : S) in …` or a `(module M : S)` pattern) gives M.t a **fresh abstract type** that equals nothing else, just like opening an existential. No static fact depends on b.

**Problem 9 (from the original check).** If two sealed modules both internally use int for their token type, can clients exchange tokens?

**Solution.** Not without an exposed equality or an explicitly exported conversion. Each sealing creates its own abstract type, so `A.token` and `B.token` are different types even though both are int inside. To allow exchange, expose the equation (e.g. `S with type token = int`, or a sharing constraint tying both to a common path), or export functions `to_int`/`of_int`.

## Paired lab

Bind a module interface to a specific hidden representation identity. These labs are small, original models, not full implementations of the chapter calculi. The lab's run-time "stamp" mimics what sealing and generative functors do statically: two modules with the same data shape still issue tokens of different identities (compare Problem 9 and the MakeTable example).

- [Python source](../examples/python/08-module-systems.py)
- [Rust source](../examples/rust/08-module-systems.rs)
