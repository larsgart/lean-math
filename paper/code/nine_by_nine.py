"""Check that 50 fixed positions determine every 9x9 sudoku grid, and that none of the 50 can be dropped.

Run: uv run --no-project --with python-sat python paper/code/nine_by_nine.py
Two grids share their variables on the clue positions and must differ elsewhere; UNSAT means no such pair.
"""
from itertools import combinations, product

from pysat.solvers import Solver

PATTERN = ["#.###....", "######...", "######...", "###..####", "##...#.##",
           "#####.#.#", "...##.#.#", "...######", "...#.####"]
CELLS = list(product(range(9), repeat=2))
CLUES = {(r, c) for r, c in CELLS if PATTERN[r][c] == "#"}
HOUSES = ([[(i, j) for j in range(9)] for i in range(9)] + [[(i, j) for i in range(9)] for j in range(9)]
          + [[(3 * a + i, 3 * b + j) for i in range(3) for j in range(3)] for a in range(3) for b in range(3)])


def ambiguous(clues, solver):
    """Do two different grids agree on every position in `clues`?"""
    ids = {}

    def var(*key):
        return ids.setdefault(key, len(ids) + 1)

    def has(grid, cell, digit):
        return var(0 if cell in clues else grid, cell, digit)

    with Solver(name=solver) as s:
        for g in (0, 1):
            for x in CELLS:
                s.add_clause([has(g, x, d) for d in range(9)])
                for d, e in combinations(range(9), 2):
                    s.add_clause([-has(g, x, d), -has(g, x, e)])
            for house, d in product(HOUSES, range(9)):
                s.add_clause([has(g, x, d) for x in house])
                for x, y in combinations(house, 2):
                    s.add_clause([-has(g, x, d), -has(g, y, d)])
        for c in range(9):  # relabelling digits, grid 0 may be assumed to have row 4 equal to 0..8
            s.add_clause([has(0, (4, c), c)])
        differ = []
        for x, d in product(set(CELLS) - clues, range(9)):
            z = var("differ", x, d)
            differ.append(z)
            s.add_clause([-z, has(0, x, d)])
            s.add_clause([-z, -has(1, x, d)])
        s.add_clause(differ)
        return s.solve()


print("positions:", len(CLUES))
for solver in ("cadical153", "glucose4", "maplechrono"):
    print(f"{solver}: two grids agree on them:", ambiguous(CLUES, solver))
print("ambiguous after dropping one position:",
      sum(ambiguous(CLUES - {x}, "cadical153") for x in CLUES), "of", len(CLUES))
