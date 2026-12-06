# Paired labs

From the repo root, use Python 3.10+ and a stable Rust compiler with edition 2021:

```sh
python3 examples/python/10-ml-inference.py
rustc --edition=2021 examples/rust/10-ml-inference.rs -o /tmp/attapl-inference
/tmp/attapl-inference
sh examples/check.sh
```

The labs have no external dependencies and make their assertions on bounded examples. In particular, the region model tracks reads only, the assembly lab checks just register-transfer preconditions in a toy machine, the certificate lab checks the nonzero-divisor obligation only, and the inference lab unifies monotypes rather than implementing all of HM(X). The two-queue lab enumerates short traces rather than proving contextual equivalence. Python's dynamic stamps and Rust's reference identities illustrate generativity without reimplementing an ML module system.
