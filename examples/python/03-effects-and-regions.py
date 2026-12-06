def effects(expr):
    op, *args = expr
    if op == "int":
        return frozenset()
    if op == "read":
        return frozenset({args[0]})
    if op == "sum":
        return effects(args[0]) | effects(args[1])
    raise ValueError(op)

def closure_can_escape(local_region, body):
    return local_region not in effects(body)

latent = ("sum", ("read", "local"), ("read", "outer"))
assert effects(latent) == {"local", "outer"}
assert not closure_can_escape("local", latent)
assert closure_can_escape("unused", latent)
print("A closure cannot escape a region that its body may read.")
