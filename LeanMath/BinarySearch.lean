import Mathlib

/-!
# Binary search takes `O(log n)` steps

`search` is binary search on an array, instrumented to count probes. A probe reads one array
element and compares it with the target, so running time is proportional to the probe count when
reads and comparisons take constant time.
-/

namespace LeanMath.BinarySearch

open Asymptotics Filter

variable {α : Type*} [LinearOrder α]

/-- Binary search for `x` in `a[lo:hi]`. Returns the index found, if any, and the probe count. -/
def searchRange (a : Array α) (x : α) (lo hi : ℕ) (h : hi ≤ a.size) : Option ℕ × ℕ :=
  if hlt : lo < hi then
    let mid := lo + (hi - lo) / 2
    if a[mid] = x then (some mid, 1)
    else if a[mid] < x then
      let r := searchRange a x (mid + 1) hi h
      (r.1, r.2 + 1)
    else
      let r := searchRange a x lo mid (by omega)
      (r.1, r.2 + 1)
  else (none, 0)
termination_by hi - lo

/-- Binary search over the whole array. -/
def search (a : Array α) (x : α) : Option ℕ × ℕ := searchRange a x 0 a.size le_rfl

/-- The index returned by binary search. -/
def result (a : Array α) (x : α) : Option ℕ := (search a x).1

/-- The number of probes binary search makes. -/
def probes (a : Array α) (x : α) : ℕ := (search a x).2

/-- `a` is in ascending order. -/
def Ascending (a : Array α) : Prop :=
  ∀ (i j : ℕ) (hij : i ≤ j) (hj : j < a.size), a[i] ≤ a[j]

/-! ### Correctness -/

theorem searchRange_some (a : Array α) (x : α) (lo hi : ℕ) (h : hi ≤ a.size) (i : ℕ)
    (hi' : (searchRange a x lo hi h).1 = some i) : a[i]? = some x := by
  fun_induction searchRange a x lo hi h with
  | case1 lo hi h hlt mid heq =>
    obtain rfl : mid = i := by simpa using hi'
    rw [Array.getElem?_eq_getElem (by omega), heq]
  | case2 lo hi h hlt mid hne hmid r ih => exact ih hi'
  | case3 lo hi h hlt mid hne hmid r ih => exact ih hi'
  | case4 => simp at hi'

theorem searchRange_none (a : Array α) (x : α) (ha : Ascending a) (lo hi : ℕ) (h : hi ≤ a.size)
    (hn : (searchRange a x lo hi h).1 = none) (i : ℕ) (hl : lo ≤ i) (hr : i < hi) :
    a[i] ≠ x := by
  fun_induction searchRange a x lo hi h with
  | case1 => simp at hn
  | case2 lo hi h hlt mid hne hmid r ih =>
    by_cases hc : mid + 1 ≤ i
    · exact ih hn hc hr
    · exact ((ha i mid (by omega) (by omega)).trans_lt hmid).ne
  | case3 lo hi h hlt mid hne hmid r ih =>
    by_cases hc : i < mid
    · exact ih hn hl hc
    · have hgt : x < a[mid] := lt_of_le_of_ne (not_lt.mp hmid) (Ne.symm hne)
      exact (hgt.trans_le (ha mid i (by omega) (by omega))).ne'
  | case4 => omega

/-- If binary search returns an index, the target is there. -/
theorem result_some {a : Array α} {x : α} {i : ℕ} (h : result a x = some i) : a[i]? = some x :=
  searchRange_some a x 0 a.size le_rfl i h

/-- On an ascending array, binary search fails exactly when the target is absent. -/
theorem result_eq_none_iff {a : Array α} (ha : Ascending a) (x : α) :
    result a x = none ↔ x ∉ a := by
  constructor
  · intro h hx
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
    exact searchRange_none a _ ha 0 a.size le_rfl h i (Nat.zero_le i) hi rfl
  · intro hx
    by_contra h
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp h
    exact hx (Array.mem_of_getElem? (result_some hi))

/-! ### Complexity -/

/-- Each probe at least halves the range, so a range shorter than `2 ^ k` needs at most `k`. -/
theorem searchRange_probes_le (a : Array α) (x : α) (k lo hi : ℕ) (h : hi ≤ a.size)
    (hk : hi - lo < 2 ^ k) : (searchRange a x lo hi h).2 ≤ k := by
  induction k generalizing lo hi with
  | zero =>
    have hlt : ¬lo < hi := by simp at hk; omega
    simp [searchRange, hlt]
  | succ k ih =>
    rw [pow_succ] at hk
    rw [searchRange]
    split_ifs with hlt
    · dsimp only
      split_ifs
      · simp
      · exact Nat.succ_le_succ (ih _ _ _ (by omega))
      · exact Nat.succ_le_succ (ih _ _ _ (by omega))
    · simp

/-- Explicit bound: at most `⌊log₂ n⌋ + 1` probes on an array of size `n`. -/
theorem probes_le (a : Array α) (x : α) : probes a x ≤ Nat.log 2 a.size + 1 :=
  searchRange_probes_le a x _ 0 a.size le_rfl (Nat.lt_pow_succ_log_self one_lt_two _)

/-- **Binary search is `O(log n)`**, uniformly over all arrays `a` and targets `x`, as the array
size `n = a.size` tends to infinity. -/
theorem probes_isBigO_log :
    (fun p : Array α × α => (probes p.1 p.2 : ℝ))
      =O[comap (fun p => p.1.size) atTop] (fun p => Real.log p.1.size) := by
  refine IsBigO.of_bound 3 ?_
  filter_upwards [preimage_mem_comap (Ici_mem_atTop 3)] with ⟨a, x⟩ hn
  have hn : 3 ≤ a.size := hn
  have hlog : 1 ≤ Real.log a.size := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : (3 : ℝ) ≤ a.size := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  have h1 : (probes a x : ℝ) ≤ Nat.log 2 a.size + 1 := by exact_mod_cast probes_le a x
  have h2 : (Nat.log 2 a.size : ℝ) ≤ Real.log a.size / Real.log 2 := by
    simpa [Real.logb] using Real.natLog_le_logb a.size 2
  have h3 : Real.log a.size / Real.log 2 ≤ 2 * Real.log a.size := by
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]
    nlinarith [Real.log_two_gt_d9]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith)]
  linarith

end LeanMath.BinarySearch
