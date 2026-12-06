# 5. Proof-Carrying Code

Original study notes keyed to the chapter by George Necula. See the [editor's section map](https://www.cis.upenn.edu/~bcpierce/attapl/frontmatter.pdf).

## 5.1 Proof producer and checker

Ship a program with evidence of compliance with a consumer's stated policy. The producer may perform difficult search, while the consumer checks evidence with a smaller trusted implementation.

## 5.2 Stating what safety means

Pick a semantic policy with observable obligations. For a toy arithmetic language, division needs a nonzero denominator; for richer systems, state precisely what operations and environmental assumptions the policy covers.

## 5.3 Computing verification obligations

Reason backward from a postcondition or generate per-instruction obligations forward. At a join, the proof context must account for every incoming edge, and at loops a supplied invariant can avoid enumerating all iterations.

## 5.4 Why acceptance implies policy

Prove that each verified step preserves the policy invariant, and establish the starting invariant from program premises. A solver merely declaring success is not the soundness argument; trust is concentrated in checking and the modeled semantics.

## 5.5 Proof representation

Give checked rule applications a compact, unambiguous syntax and tie the certificate to the exact code. A format that leaves premises or substitutions ambiguous complicates the checker and its proof.

## 5.6 Building certificates

A source type derivation, symbolic computation, or theorem prover can generate certificates. Proof search may be slow or incomplete without compromising soundness if the checker independently rejects invalid evidence.

## 5.7 Policies outside simple types

An explicitly modeled resource budget or information-flow policy can use the same producer/checker split. More expansive policies mean richer semantics and potentially more expensive evidence.

## 5.8 Takeaway

Ask separately what is guaranteed, who supplies evidence, and what remains trusted. A certificate cannot guarantee behavior that its semantics or policy does not express.

## Check yourself

Can a proof for program P be reused after editing P? Only if checked again against the new program or connected to it by checked proof evidence.

## Paired lab

Check certificates for a tiny straight-line arithmetic language. These labs are small, original models, not full implementations of the chapter calculi.

- [Python source](../examples/python/05-proof-carrying-code.py)
- [Rust source](../examples/rust/05-proof-carrying-code.rs)
