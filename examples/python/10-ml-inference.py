def resolve(t, env):
    if t[0] == "v" and t[1] in env:
        return resolve(env[t[1]], env)
    if t[0] == "arrow":
        return ("arrow", resolve(t[1], env), resolve(t[2], env))
    return t

def occurs(v, t):
    return (t == ("v", v) or
            (t[0] == "arrow" and (occurs(v, t[1]) or occurs(v, t[2]))))

def unify(left, right):
    env, todo = {}, [(left, right)]
    while todo:
        a, b = [resolve(t, env) for t in todo.pop()]
        if a == b:
            continue
        if b[0] == "v":
            a, b = b, a
        if a[0] == "v":
            if occurs(a[1], b):
                return None
            env[a[1]] = b
        elif a[0] == b[0] == "arrow":
            todo.extend(zip(a[1:], b[1:]))
        else:
            return None
    return env

a, i, b = ("v", 0), ("Int",), ("Bool",)
assert unify(("arrow", a, a), ("arrow", i, i)) == {0: i}
assert unify(("arrow", a, a), ("arrow", i, b)) is None
assert unify(a, ("arrow", a, i)) is None
print("Unifier accepts consistent equations and rejects occurs-check failure.")
