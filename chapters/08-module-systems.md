# 8. Design Considerations for ML-Style Module Systems

Original study notes keyed to the chapter by Robert Harper and Benjamin C. Pierce. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

## 8.1 Interfaces and implementations

A structure supplies values and types; a signature specifies their interface. Restrict access to unexported representation details so components can evolve independently.

## 8.2 Typing modules and evaluating terms

Signature matching checks whether a structure exports what is requested. Initialization of a component can have runtime effects, distinct from static validation of its signature.

## 8.3 Compilation and linking

Compile against signatures for independent builds. Linking checks identity and matching requirements; an interface hash alone must reflect meaningful assumptions about exported representations.

## 8.4 Static and dynamic phases

A module's types should generally be knowable without running arbitrary module initialization. A phase boundary enables deterministic type checks and separate compilation.

## 8.5 Abstract types and sharing

Opaque sealing hides representation equality and prevents accidental mixing of values. A sharing constraint can expose a required equality between abstract components of otherwise separate modules.

## 8.6 Nested components

Nested structures support hierarchical namespaces. Accessing type components through stable paths may preserve identity across imports; aliases must not accidentally manufacture fresh types.

## 8.7 Parameterized signatures

A family of interfaces can express that output types depend on a supplied module or type. Use this when a specification should be reused across implementations while preserving exact interfaces.

## 8.8 Module functions

A functor maps modules to modules. Generative designs can produce fresh abstract type identities per application; applicative designs can preserve identity for appropriate same-path applications. This choice affects interoperability and strengthens or relaxes abstraction.

## 8.9 Advanced design trade-offs

Higher-order modules, separate compilation, and recursive modules interact with initialization and type identity. Specify the stage at which recursive components may be referenced.

## 8.10 Comparing language mechanisms

Rust traits and associated types sketch part of this design space, but they do not implement arbitrary ML signatures or generative functor application. Make comparison by feature, not by name.

## 8.11 Reading recipe

For any unfamiliar module example, mark which equalities the consumer knows, which are hidden, and whether matching depends on a functor's argument identity.

## Check yourself

If two sealed modules both internally use Int for their token type, can clients exchange tokens? Not without an exposed equality or an explicitly exported conversion.

## Paired lab

Bind a module interface to a specific hidden representation identity. These labs are small, original models, not full implementations of the chapter calculi.

- [Python source](../examples/python/08-module-systems.py)
- [Rust source](../examples/rust/08-module-systems.rs)
