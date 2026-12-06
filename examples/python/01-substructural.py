from collections import Counter

def valid(ctx, uses, mode):
    if len(ctx) != len(set(ctx)):
        raise ValueError("context names must be unique")
    need, used = Counter(ctx), Counter(uses)
    if mode == "linear":
        return need == used
    if mode == "affine":
        return all(value <= need[name] for name, value in used.items())
    if mode == "ordered":
        return ctx == uses
    raise ValueError("unknown mode")

assert valid(["a", "b"], ["b", "a"], "linear")
assert not valid(["a", "b"], ["b", "a"], "ordered")
assert not valid(["a", "b"], ["a", "a"], "affine")
assert not valid(["a", "b"], ["b"], "linear")
assert valid(["a", "b"], ["b"], "affine")
print("Same usages can satisfy linear typing but not the ordered rule.")
