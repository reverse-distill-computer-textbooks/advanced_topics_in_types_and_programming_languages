def verify(program, proof):
    if len(program) != len(proof):
        return False
    registers = {}
    for (op, dst, arg), claim in zip(program, proof):
        if op == "set":
            registers[dst] = arg != 0
            checked = ("known_nonzero" if arg != 0 else "known_zero")
        elif op == "divide_by":
            if not registers.get(arg):
                return False
            checked = "divisor_nonzero"
        else:
            return False
        if checked != claim:
            return False
    return True

ok = [("set", "r", 3), ("divide_by", None, "r")]
proof = ["known_nonzero", "divisor_nonzero"]
assert verify(ok, proof)
assert not verify([("set", "r", 0), ok[1]], ["known_zero", proof[1]])
assert not verify(ok, proof[:1])
print("Certificate checked against the exact instruction sequence.")
