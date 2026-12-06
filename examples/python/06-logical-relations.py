def extensional(f, g, domain):
    return all(f(x) == g(x) for x in domain)

# Here the domain is all Bool values, not a sample of integers.
domain = [False, True]
assert extensional(lambda b: not not b, lambda b: b, domain)
assert not extensional(lambda b: not b, lambda b: b, domain)
assert extensional(lambda b: (), lambda b: tuple(), domain)
print("Different function bodies can have the same observations.")
