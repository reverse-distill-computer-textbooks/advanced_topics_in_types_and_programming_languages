from collections import deque
from itertools import product

class TwoStacks:
    def __init__(self):
        self.front, self.back = [], []

    def append(self, item):
        self.back.append(item)

    def popleft(self):
        if not self.front:
            self.front, self.back = self.back[::-1], []
        return self.front.pop()

def observe(factory, trace):
    q = factory()
    result = []
    for op in trace:
        if op is None:
            try:
                result.append(q.popleft())
            except IndexError:
                result.append("empty")
        else:
            q.append(op)
    return result

for trace in product([None, 1, 2], repeat=6):
    assert observe(deque, trace) == observe(TwoStacks, trace)
print("729 six-command contexts fail to distinguish the queues.")
