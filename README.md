# Advanced Topics in Types and Programming Languages: Study Notes

Independent learning companion to [Advanced Topics in Types and Programming Languages](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf) by editor Benjamin C. Pierce. Follows the five parts and ten chapters of the MIT Press volume, published in December 2004 with a 2005 copyright.

The Pages reader has not been published. Read the Markdown chapters below, or run the same site locally.

## How to study

Read the chapter for the idea, then run the same lab in Python and Rust. Predict the result first. Change one assumption (such as the workload or failure schedule) and explain what changed. The labs are deliberately small teaching models, not production implementations.

- [Runnable examples and prerequisites](examples/README.md)
- Chapter index below. The browser reader uses the same `chapters.json` for its sidebar, section navigation, and search.

To run the reader on your computer, clone the repo and run:

```sh
python3 -m http.server 8000
```

Open [localhost:8000](http://localhost:8000/). If the browser cannot load the syntax-highlighting or Markdown libraries, the Markdown chapters are still available directly in the repository.

## Chapters

- [1. Substructural Type Systems](chapters/01-substructural.md)
- [2. Dependent Types](chapters/02-dependent.md)
- [3. Effect Types and Region-Based Memory Management](chapters/03-effects-and-regions.md)
- [4. Typed Assembly Language](chapters/04-typed-assembly.md)
- [5. Proof-Carrying Code](chapters/05-proof-carrying-code.md)
- [6. Logical Relations and a Case Study in Equivalence Checking](chapters/06-logical-relations.md)
- [7. Typed Operational Reasoning](chapters/07-operational-reasoning.md)
- [8. Design Considerations for ML-Style Module Systems](chapters/08-module-systems.md)
- [9. Type Definitions](chapters/09-type-definitions.md)
- [10. The Essence of ML Type Inference](chapters/10-ml-inference.md)

## Attribution

The notes, exercises, and code here are original study material. They are not the textbook or the publisher's code, figures, or exercises. The book title and authors identify the reference. The [MIT license](LICENSE) applies only to original material in this repository.
