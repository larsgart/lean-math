# lean-math

Lean 4 + Mathlib workspace. Proofs live in `LeanMath/`, one topic per file. Each file starts with `import Mathlib` and wraps its contents in `namespace LeanMath` (bare names collide with Mathlib's).

## Loop

1. **Explore** when the claim is uncertain: test small cases or hunt for a counterexample with `uv run python` (sympy, scipy, networkx, z3).
2. **State** the theorem in Lean with `sorry`, and check that the statement says what was asked: hypotheses satisfiable, no truncated `ℕ` subtraction or division, `x / 0 = 0` accounted for.
3. **Search** Mathlib before proving: `lean_local_search`, `lean_loogle`, `lean_leansearch`, or `exact?`.
4. **Prove** in small steps: split into `have … := by sorry`, fill one at a time, and look at `lean_goal` instead of guessing the state. A hook builds each `.lean` file after Edit/Write and reports errors. Edits made through Bash skip the hook.
5. **Verify** with `./verify LeanMath/Foo.lean`. A proof is done only when this prints PASS.

## Rules

- Keep the agreed statement fixed. If it is false or needs another hypothesis, say so and show why; never weaken it quietly.
- `./verify` proves the Lean statement, not that it matches the informal claim. When reporting a result, quote the final Lean statement and mention any modelling choices.
- No `axiom`, `native_decide`, or `debug.skipKernelTC`. If a proof is unfinished, leave the `sorry` and report it as open.
- The `lean_loogle`, `lean_leansearch` and similar search tools send the query to public servers. `lean_local_search` stays on this machine.

## Upgrading

Set the same version in `lean-toolchain` and the `rev` in `lakefile.toml`, then run `lake update` and `./verify`.
