# 3. Effect Types and Region-Based Memory Management

Original study notes keyed to the chapter by Fritz Henglein, Henning Makholm, and Henning Niss. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

## 3.1 Beyond the result type

A type such as Int describes possible results, while an effect annotation can describe reads, writes, allocations, or exceptions. Useful when proving transformations or lifetimes, not when annotations fail to distinguish the behaviors in question.

## 3.2 Value flow labels

Attach labels to allocation or construction sites. Propagate them through assignments and calls to approximate where a value could have come from. At a join, union the possibilities; underapproximation is unsafe for ruling out aliasing.

## 3.3 Effect composition

A judgment Γ ⊢ e : A ! ε separates value shape from abstract effects. Sequential evaluation combines both effect sets, and a function’s effect may be latent until it is called. Set-valued effects do not capture order unless the effect algebra explicitly does so.

## 3.4 Regions

Allocate groups of objects in named regions and reclaim a whole region at its lifetime boundary. This amortizes freeing, but one long-lived object can force a region to outlive many short-lived neighbors.

## 3.5 Tofte–Talpin analysis

A variant of a typing judgment tracks where values reside and which operations may touch which regions. Region-local lifetime constructs rely on checking that returned values and computations cannot subsequently refer to deallocated storage.

## 3.6 Inferring region assignments

Create variables for allocation locations and generate constraints from calls and value flow. Solve constraints conservatively, then introduce lifetimes consistent with the usage approximation. Inference is a search for safe placement, not proof that the chosen placement minimizes memory.

## 3.7 More expressive region models

Region polymorphism allows a function to work with different caller-supplied regions. More sophisticated lifetime/effect models can improve reuse while retaining sound bounds, at the cost of analysis and annotation complexity.

## 3.8 Practical assessment

Test high-water memory and allocation behavior on realistic workload phases. An arena reclaimed in bulk is often a good fit for request-scoped compiler data but a poor fit if pointers routinely persist across requests.

## Check yourself

An effect says a closure may read region r. Can a caller invoke it after r is released? No unless the effect contract or transformation rules establish that path cannot occur.

## Paired lab

Infer simple region read effects and check lifetime escape. These labs are small, original models, not full implementations of the chapter calculi.

- [Python source](../examples/python/03-effects-and-regions.py)
- [Rust source](../examples/rust/03-effects-and-regions.rs)
