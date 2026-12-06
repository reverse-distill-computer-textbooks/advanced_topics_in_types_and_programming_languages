def check_transfer(entry, assignments, required):
    registers = dict(entry)
    for dst, typ in assignments:
        registers[dst] = typ
    return all(registers.get(r) == typ for r, typ in required.items())

assert check_transfer({"a": "int"}, [("b", "tuple")], {"a": "int", "b": "tuple"})
assert not check_transfer({"a": "int"}, [("a", "tuple")], {"a": "int"})
assert not check_transfer({}, [], {"b": "tuple"})
print("Block typing rejects wrong and missing target registers.")
