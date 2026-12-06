def canonical(typ, aliases):
    seen = set()
    while typ in aliases:
        if typ in seen:
            raise ValueError("cyclic definition")
        seen.add(typ)
        typ = aliases[typ]
    return typ

assert canonical("Meters", {"Meters": "Int"}) == "Int"
assert canonical("Meters", {}) != "Int"
try:
    canonical("A", {"A": "B", "B": "A"})
except ValueError:
    pass
else:
    raise AssertionError("accepted cyclic definition")
print("Only an exposed definition allows normalization to Int.")
