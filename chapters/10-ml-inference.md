# 10. The Essence of ML Type Inference

Original study notes keyed to the chapter by François Pottier and Didier Rémy. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

## 10.1 The ML core

Hindley–Milner infers polymorphic schemes for let-bound expressions in a suitable pure core. Instantiate a scheme freshly at each use, but do not generalize variables free in the surrounding environment.

## 10.2 Constraint language

Generate equations such as α = Int or α = β→γ and scope constraints over type variables. Let-polymorphism adds more than a global bag of equations because a binding changes variable quantification.

## 10.3 HM(X)

Parameterize the inference framework by a constraint domain X with appropriate algebraic and logical properties. This makes the relationship between solved constraints and types explicit; swapping the domain is not free of metatheoretic obligations.

## 10.4 Generating constraints

For e₁ e₂, invent a result type α and require type(e₁) = type(e₂)→α. Variables instantiate existing schemes; abstractions introduce local type assumptions. Use source ranges when generating constraints to improve error reports.

## 10.5 Relating inference to execution

Constraint soundness says a satisfying assignment yields a valid typing derivation. Type safety connects well-typed programs to execution. Principality makes a distinct claim about generality of inferred types.

## 10.6 Solving equations

Unify equal heads structurally and bind variables only after an occurs check. α = α→β yields no finite simple type. Share substitutions efficiently and normalize when applying them to diagnostics or schemes.

## 10.7 Effects and practical ML

Unrestricted generalization in the presence of mutable cells can let incompatible instances access the same cell. A value restriction prevents unsafe generalization, with language-specific refinements that recover flexibility.

## 10.8 Rows

Represent an extensible record type by known labeled fields and a row variable. A function projecting x may work with {x:Int | ρ}, allowing other fields while keeping type constraints on x. Duplicate labels and row equality require explicit rules.

## Check yourself

Why is standard let identity usable at Int→Int and Bool→Bool? Its generalized scheme ∀α. α→α is instantiated with separate fresh variables at each use; the two applications need not unify their argument types.

## Paired lab

Unify first-order types with an occurs check. These labs are small, original models, not full implementations of the chapter calculi.

- [Python source](../examples/python/10-ml-inference.py)
- [Rust source](../examples/rust/10-ml-inference.rs)
