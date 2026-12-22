import Mathlib

/-! Smoke test for the setup: a small theorem that exercises Mathlib and its tactics. -/

namespace LeanMath

/-- The sum of the first `n` odd numbers is `n ^ 2`. -/
theorem sum_first_odds (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Two-variable AM-GM, in the form without square roots. -/
theorem four_mul_le_sq_add (a b : ℝ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

end LeanMath
