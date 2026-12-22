"""Exact 4x4 answer: the fewest fixed positions that determine every sudoku grid. Standard library only."""
from itertools import combinations, product

CELLS = list(product(range(4), repeat=2))
PATTERN = ["#...", ".#..", "...#", "..##"]


def sees(a, b):
    return a[0] == b[0] or a[1] == b[1] or (a[0] // 2, a[1] // 2) == (b[0] // 2, b[1] // 2)


def grids(prefix=()):
    if len(prefix) == 16:
        yield prefix
        return
    used = {prefix[i] for i in range(len(prefix)) if sees(CELLS[i], CELLS[len(prefix)])}
    for d in set(range(4)) - used:
        yield from grids(prefix + (d,))


ALL = list(grids())


def determines(positions):
    return len({tuple(g[i] for i in positions) for g in ALL}) == len(ALL)


print("grids:", len(ALL))
for k in range(1, 6):
    print(k, "positions:", sum(determines(p) for p in combinations(range(16), k)), "sets determine every grid")
print("paper's pattern works:", determines([4 * r + c for r, c in CELLS if PATTERN[r][c] == "#"]))
