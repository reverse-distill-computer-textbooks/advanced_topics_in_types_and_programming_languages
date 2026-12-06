class Module:
    def __init__(self):
        self.stamp = object()

    def create(self, value):
        return self.stamp, value

    def consume(self, token):
        stamp, value = token
        if stamp is not self.stamp:
            raise TypeError("different abstract token identity")
        return value

a, b = Module(), Module()
assert a.consume(a.create(10)) == 10
try:
    b.consume(a.create(10))
except TypeError:
    pass
else:
    raise AssertionError("unexpected representation equality")
print("Same data shape does not imply same exported type identity.")
