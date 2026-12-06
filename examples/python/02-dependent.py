from dataclasses import dataclass

@dataclass(frozen=True)
class Vector:
    n: int
    data: tuple

    def __post_init__(self):
        if self.n != len(self.data):
            raise ValueError("length index and representation disagree")

    def at(self, i):
        if 0 <= i < self.n:
            return self.data[i]
        raise IndexError(i)

    def concat(self, other):
        return Vector(self.n + other.n, self.data + other.data)

a = Vector(2, (3, 4)).concat(Vector(1, (5,)))
assert a.n == 3 and a.at(2) == 5
for attempt in [lambda: a.at(-1), lambda: Vector(2, (1,))]:
    try:
        attempt()
    except (IndexError, ValueError):
        pass
    else:
        raise AssertionError("invalid indexed operation accepted")
print("Indices agree with the representation in the dynamic model.")
