import Mathlib

/-!
# How many clues does a "last empty cell" sudoku need?

The simplest sudoku move fills a cell that is the only empty one in its row, column or box.
On an `n² × n²` board, a puzzle solvable by this move alone has at most `3n² - 2n` empty cells,
and this is sharp for every `n`. For the ordinary `9 × 9` board: 21 empty cells, so 60 clues.

* `Fillable.card_le`: the upper bound, by linear algebra over `ℚ`.
* `template_fillable`, `template_card`: a set of positions attaining it.
* `Fillable.unique`: such a set of empty cells can be recovered in *every* sudoku grid.
-/

namespace LeanMath.Sudoku

/-- A row, a column or a digit. As a row it is (band, row within the band), as a column
(stack, column within the stack). There are `n²` of each. -/
abbrev Line (n : ℕ) := Fin n × Fin n

/-- A cell of the `n² × n²` board: its row and its column. -/
abbrev Cell (n : ℕ) := Line n × Line n

/-- The rows, columns and boxes of the board. -/
inductive House (n : ℕ)
  | row (r : Line n)
  | col (c : Line n)
  | box (band stack : Fin n)

/-- The `n²` cells of a house. -/
def House.cell {n : ℕ} : House n → Line n → Cell n
  | row r, d => (r, d)
  | col c, d => (d, c)
  | box b s, d => ((b, d.1), (s, d.2))

/-- A completed sudoku grid: no digit repeats in any house. -/
def IsSudoku {n : ℕ} (S : Cell n → Line n) : Prop :=
  ∀ h : House n, Function.Injective (S ∘ h.cell)

/-- The empty cells `U` can all be filled, one at a time, each being the last empty cell of some
house when it is filled. -/
inductive Fillable {n : ℕ} : Finset (Cell n) → Prop
  | done : Fillable ∅
  | fill {U : Finset (Cell n)} (x : Cell n) (hx : x ∈ U) (h : House n) (hxh : ∃ d, h.cell d = x)
      (last : ∀ d, h.cell d ∈ U → h.cell d = x) (rest : Fillable (U.erase x)) : Fillable U

variable {n : ℕ}

theorem House.cell_injective (h : House n) : Function.Injective h.cell := by
  rintro ⟨a, b⟩ ⟨c, d⟩ hd
  cases h <;> simp_all [House.cell]

/-- Sudoku grids exist for every `n`, so the statements below are not vacuous. -/
theorem exists_isSudoku (n : ℕ) : ∃ S : Cell n → Line n, IsSudoku S := by
  cases n with
  | zero => exact ⟨fun x => x.1, fun _ a => a.1.elim0⟩
  | succ m =>
    refine ⟨fun x => (x.1.2 + x.2.1, x.1.1 + x.2.2), ?_⟩
    rintro (r | c | ⟨b, s⟩) ⟨p, q⟩ ⟨p', q'⟩ h <;> simp_all [House.cell]

/-- If the empty cells are fillable, the clues determine the grid, whatever the grid is. -/
theorem Fillable.unique {U : Finset (Cell n)} (hU : Fillable U) {S T : Cell n → Line n}
    (hS : IsSudoku S) (hT : IsSudoku T) (hST : ∀ x ∉ U, S x = T x) : S = T := by
  induction hU with
  | done => exact funext fun x => hST x (Finset.notMem_empty x)
  | @fill U x hx h hxh last rest ih =>
    apply ih
    intro y hy
    by_cases hyx : y = x
    · subst hyx
      obtain ⟨d, hd⟩ := (Finite.injective_iff_surjective.mp (hT h)) (S y)
      obtain ⟨e, he⟩ := hxh
      have hd : T (h.cell d) = S y := hd
      by_cases hdU : h.cell d ∈ U
      · rw [last d hdU] at hd; exact hd.symm
      · rw [← hST _ hdU, ← he] at hd
        have : d = e := hS h hd
        subst this
        rw [he] at hdU
        exact absurd hx hdU
    · exact hST y fun hyU => hy (Finset.mem_erase.mpr ⟨hyx, hyU⟩)

/-! ### Upper bound -/

/-- A weighting of the empty cells with total zero in every house is zero. -/
theorem Fillable.eq_zero {U : Finset (Cell n)} (hU : Fillable U) (v : Cell n → ℚ)
    (hv : ∀ x ∉ U, v x = 0) (hsum : ∀ h : House n, ∑ d, v (h.cell d) = 0) : v = 0 := by
  induction hU with
  | done => exact funext fun x => hv x (Finset.notMem_empty x)
  | @fill U x hx h hxh last rest ih =>
    apply ih
    intro y hy
    by_cases hyx : y = x
    · subst hyx
      obtain ⟨e, he⟩ := hxh
      have := hsum h
      rw [Finset.sum_eq_single e ?_ (by simp), he] at this
      · exact this
      · intro d _ hde
        apply hv
        intro hdU
        exact hde (h.cell_injective ((last d hdU).trans he.symm))
    · exact hv y fun hyU => hy (Finset.mem_erase.mpr ⟨hyx, hyU⟩)

/-- Enough houses to control all of them: every box, and every row (column) but the last one of
each band (stack). There are `3n² - 2n`, where `n = m + 1`. -/
abbrev Key (m : ℕ) :=
  (Fin (m + 1) × Fin m) ⊕ (Fin (m + 1) × Fin m) ⊕ (Fin (m + 1) × Fin (m + 1))

theorem card_key (m : ℕ) : Fintype.card (Key m) + 2 * (m + 1) = 3 * (m + 1) ^ 2 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

def Key.house {m : ℕ} : Key m → House (m + 1)
  | .inl (b, i) => .row (b, i.castSucc)
  | .inr (.inl (s, j)) => .col (s, j.castSucc)
  | .inr (.inr (b, s)) => .box b s

/-- The rows of a band cover the same cells as its boxes, so the last row's total follows from
the others; likewise for columns. -/
theorem sum_eq_zero_of_key {m : ℕ} (v : Cell (m + 1) → ℚ)
    (hv : ∀ k : Key m, ∑ d, v (k.house.cell d) = 0) (h : House (m + 1)) :
    ∑ d, v (h.cell d) = 0 := by
  have hbox (b s) : ∑ i, ∑ j, v ((b, i), (s, j)) = 0 := by
    simpa [Key.house, House.cell, Fintype.sum_prod_type] using hv (.inr (.inr (b, s)))
  have hrow (b) (i : Fin m) : ∑ s, ∑ j, v ((b, i.castSucc), (s, j)) = 0 := by
    simpa [Key.house, House.cell, Fintype.sum_prod_type] using hv (.inl (b, i))
  have hcol (s) (j : Fin m) : ∑ b, ∑ i, v ((b, i), (s, j.castSucc)) = 0 := by
    simpa [Key.house, House.cell, Fintype.sum_prod_type] using hv (.inr (.inl (s, j)))
  cases h with
  | box b s => simpa [House.cell, Fintype.sum_prod_type] using hbox b s
  | row r =>
    obtain ⟨b, i⟩ := r
    simp only [House.cell, Fintype.sum_prod_type]
    refine Fin.lastCases ?_ (fun i => hrow b i) i
    have key : ∑ i, ∑ s, ∑ j, v ((b, i), (s, j)) = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun s _ => hbox b s
    rw [Fin.sum_univ_castSucc] at key
    simpa [hrow] using key
  | col c =>
    obtain ⟨s, j⟩ := c
    simp only [House.cell, Fintype.sum_prod_type]
    refine Fin.lastCases ?_ (fun j => hcol s j) j
    have key : ∑ j, ∑ b, ∑ i, v ((b, i), (s, j)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Finset.sum_comm]; exact hbox b s
    rw [Fin.sum_univ_castSucc] at key
    simpa [hcol] using key

/-- **Upper bound.** At most `3n² - 2n` empty cells can be filled by last-empty-cell moves. -/
theorem Fillable.card_le {U : Finset (Cell n)} (hU : Fillable U) :
    U.card + 2 * n ≤ 3 * n ^ 2 := by
  cases n with
  | zero => simp [Finset.eq_empty_of_isEmpty U]
  | succ m =>
    let ext : (U → ℚ) →ₗ[ℚ] (Cell (m + 1) → ℚ) :=
      LinearMap.pi fun x => if hx : x ∈ U then LinearMap.proj ⟨x, hx⟩ else 0
    let total : (Cell (m + 1) → ℚ) →ₗ[ℚ] (Key m → ℚ) :=
      LinearMap.pi fun k => ∑ d, LinearMap.proj (k.house.cell d)
    have hinj : Function.Injective (total ∘ₗ ext) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      have h0 : ext w = 0 := by
        refine hU.eq_zero _ (fun x hx => ?_) (sum_eq_zero_of_key _ fun k => ?_)
        · simp [ext, hx]
        · simpa [total] using congrFun hw k
      funext y
      have := congrFun h0 y.1
      simpa [ext] using this
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
    have := card_key m
    omega

/-! ### A set of positions attaining the bound -/

/-- Fillability from a schedule: each empty cell has a house whose other empty cells all come
strictly earlier. -/
theorem fillable_of_schedule (time : Cell n → ℕ) (U : Finset (Cell n))
    (hU : ∀ x ∈ U, ∃ h : House n, (∃ d, h.cell d = x) ∧
      ∀ d, h.cell d ∈ U → h.cell d ≠ x → time (h.cell d) < time x) : Fillable U := by
  induction hk : U.card generalizing U with
  | zero => rw [Finset.card_eq_zero.mp hk]; exact .done
  | succ k ih =>
    obtain ⟨x, hx, hmin⟩ := U.exists_min_image time (Finset.card_pos.mp (by omega))
    obtain ⟨h, hxh, hh⟩ := hU x hx
    refine .fill x hx h hxh (fun d hd => ?_) (ih _ (fun y hy => ?_) ?_)
    · by_contra hne
      exact absurd (hh d hd hne) (not_lt.mpr (hmin _ hd))
    · obtain ⟨h', hy', hh'⟩ := hU y (Finset.mem_of_mem_erase hy)
      exact ⟨h', hy', fun d hd => hh' d (Finset.mem_of_mem_erase hd)⟩
    · rw [Finset.card_erase_of_mem hx, hk]; rfl

/-- The template's empty cells: the last corner of every box, plus the rest of the last column of
the first stack, plus the rest of the last row of the first band. -/
def templateCell {m : ℕ} : Key m → Cell (m + 1)
  | .inl (b, i) => ((b, i.castSucc), (0, Fin.last m))
  | .inr (.inl (s, j)) => ((0, Fin.last m), (s, j.castSucc))
  | .inr (.inr (b, s)) => ((b, Fin.last m), (s, Fin.last m))

theorem templateCell_injective {m : ℕ} : Function.Injective (templateCell (m := m)) := by
  rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩) h <;>
    simp_all [templateCell, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

def template (m : ℕ) : Finset (Cell (m + 1)) := Finset.univ.image templateCell

theorem template_card (m : ℕ) : (template m).card + 2 * (m + 1) = 3 * (m + 1) ^ 2 := by
  rw [template, Finset.card_image_of_injective _ templateCell_injective, Finset.card_univ, card_key]

theorem template_fillable (m : ℕ) : Fillable (template m) := by
  refine fillable_of_schedule
    (fun x => if x.1.2 = Fin.last m ∧ x.2.2 = Fin.last m then 1 else 0) _ fun x hx => ?_
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨k.house, ?_, fun d hd hne => ?_⟩
  · rcases k with ⟨b, i⟩ | ⟨s, j⟩ | ⟨b, s⟩
    exacts [⟨(0, Fin.last m), rfl⟩, ⟨(0, Fin.last m), rfl⟩, ⟨(Fin.last m, Fin.last m), rfl⟩]
  · obtain ⟨k', -, hk'⟩ := Finset.mem_image.mp hd
    obtain ⟨p, q⟩ := d
    rcases k with ⟨b, i⟩ | ⟨s, j⟩ | ⟨b, s⟩ <;> rcases k' with ⟨b', i'⟩ | ⟨s', j'⟩ | ⟨b', s'⟩ <;>
      simp_all [Key.house, House.cell, templateCell, Prod.ext_iff, eq_comm]

/-! ### Conclusions -/

/-- **Main theorem.** `3n² - 2n` is exactly the largest number of empty cells in a puzzle solvable
by last-empty-cell moves on an `n² × n²` board. -/
theorem isGreatest_empty (n : ℕ) :
    IsGreatest {k | ∃ U : Finset (Cell n), Fillable U ∧ U.card = k} (3 * n ^ 2 - 2 * n) := by
  constructor
  · cases n with
    | zero => exact ⟨∅, .done, rfl⟩
    | succ m => exact ⟨template m, template_fillable m, by have := template_card m; omega⟩
  · rintro _ ⟨U, hU, rfl⟩
    have := hU.card_le
    omega

/-- On the `9 × 9` board, a puzzle solvable by last-empty-cell moves has at least 60 clues, and
60 is attained. -/
theorem isLeast_clues_nine :
    IsLeast {k | ∃ U : Finset (Cell 3), Fillable U ∧ Uᶜ.card = k} 60 := by
  have hc (U : Finset (Cell 3)) : Uᶜ.card = 81 - U.card := by simp [Finset.card_compl]
  constructor
  · exact ⟨template 2, template_fillable 2, by have := template_card 2; rw [hc]; omega⟩
  · rintro _ ⟨U, hU, rfl⟩
    have := hU.card_le
    rw [hc]; omega

/-- There are 60 positions on the `9 × 9` board whose digits determine every sudoku grid. -/
theorem sixty_positions_suffice : ∃ C : Finset (Cell 3), C.card = 60 ∧
    ∀ S T : Cell 3 → Line 3, IsSudoku S → IsSudoku T → (∀ x ∈ C, S x = T x) → S = T := by
  obtain ⟨U, hU, hc⟩ := isLeast_clues_nine.1
  exact ⟨Uᶜ, hc, fun S T hS hT h => hU.unique hS hT fun x hx => h x (Finset.mem_compl.mpr hx)⟩

end LeanMath.Sudoku
