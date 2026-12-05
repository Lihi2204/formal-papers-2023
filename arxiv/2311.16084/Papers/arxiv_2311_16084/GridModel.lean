module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Kuklinski, Nick Vogel, "Blind Number
   Sequencing", arXiv:2311.16084, https://arxiv.org/abs/2311.16084. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_16084/README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2311_16084.BlindGame

import Mathlib.Data.Fin.VecNotation

/-!
# Blind Number Sequencing: Grid Variant and Greedy Inequality Metric

Formalizes the `n × n` grid variant of blind number sequencing and the greedy cell-inequality
probability metric from Section 6 of Kuklinski and Vogel, *Blind Number Sequencing*
(`arXiv:2311.16084`), together with the `5 × 5` grid example and probability bounds.

## Main declarations

- `Papers.arxiv_2311_16084.GridState`: partial `n × n` grid of values in `(0, 1)` strictly
  increasing along the product order.
- `Papers.arxiv_2311_16084.CanInsertGrid`, `Papers.arxiv_2311_16084.insertGrid`,
  `Papers.arxiv_2311_16084.gridCellLower`, `Papers.arxiv_2311_16084.gridCellUpper`:
  valid cell insertion and interval bounds (`canInsertGrid_iff_mem_Ioo`).
- `Papers.arxiv_2311_16084.gridInequalitiesSatisfied` and
  `Papers.arxiv_2311_16084.gridInequalitiesProb`: event and probability under
  `uniformPiMeasure` that remaining draws admit a matching into the empty cell intervals.
- `Papers.arxiv_2311_16084.fig6GridState`, `Papers.arxiv_2311_16084.fig6_canInsert_170_iff`,
  `Papers.arxiv_2311_16084.fig6After31`,
  `Papers.arxiv_2311_16084.fig6After31_interval_counts`,
  and `Papers.arxiv_2311_16084.fig6After31_inequalitiesProb_bounds`: the `5 × 5` grid example
  with 170 placed at `(3, 1)` (1-based) and rigorous bounds `0.84 < p < 0.93`.

## Source correspondence

- `main.tex` (Section 6, lines 217–237).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section 5).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open TauCeti.Probability (uniformMeasure uniformMeasure_apply)

namespace Papers.arxiv_2311_16084

/-! ### Grid States and Cell Inequality Bounds -/

/-- A partial `n × n` grid state with entries in `(0, 1)` strictly increasing along the
coordinatewise partial order on `Fin n × Fin n`. -/
@[ext]
structure GridState (n : ℕ) where
  /-- Optional placed real number in cell `(i, j)`. -/
  entries : Fin n → Fin n → Option ℝ
  /-- Every placed entry lies in `(0, 1)`. -/
  entries_mem_Ioo : ∀ {i j x}, entries i j = some x → x ∈ Ioo (0 : ℝ) 1
  /-- Placed entries strictly increase along `(i₁ ≤ i₂ ∧ j₁ ≤ j₂)` for distinct cells. -/
  entries_strictMono : ∀ {i₁ j₁ i₂ j₂ x y},
    i₁ ≤ i₂ → j₁ ≤ j₂ → (i₁, j₁) ≠ (i₂, j₂) →
      entries i₁ j₁ = some x → entries i₂ j₂ = some y → x < y

/-- The empty `n × n` grid state. -/
def emptyGridState (n : ℕ) : GridState n where
  entries _ _ := none
  entries_mem_Ioo h := by cases h
  entries_strictMono _ _ _ h := by cases h

@[simp]
theorem emptyGridState_entries (n : ℕ) (i j : Fin n) :
    (emptyGridState n).entries i j = none := by rfl

/-- Predicate stating that `x` can be validly inserted at empty cell `(i, j)` of `g`. -/
def CanInsertGrid {n : ℕ} (g : GridState n) (i j : Fin n) (x : ℝ) : Prop :=
  g.entries i j = none ∧ x ∈ Ioo (0 : ℝ) 1 ∧
    (∀ i₁ j₁ y, i₁ ≤ i → j₁ ≤ j → g.entries i₁ j₁ = some y → y < x) ∧
    (∀ i₂ j₂ y, i ≤ i₂ → j ≤ j₂ → g.entries i₂ j₂ = some y → x < y)

/-- Characterization of `CanInsertGrid`. -/
theorem canInsertGrid_iff {n : ℕ} (g : GridState n) (i j : Fin n) (x : ℝ) :
    CanInsertGrid g i j x ↔
      g.entries i j = none ∧ x ∈ Ioo (0 : ℝ) 1 ∧
        (∀ i₁ j₁ y, i₁ ≤ i → j₁ ≤ j → g.entries i₁ j₁ = some y → y < x) ∧
        (∀ i₂ j₂ y, i ≤ i₂ → j ≤ j₂ → g.entries i₂ j₂ = some y → x < y) := by rfl

/-- Update grid state `g` by placing `x` at empty cell `(i, j)`. -/
def insertGrid {n : ℕ} (g : GridState n) (i j : Fin n) (x : ℝ)
    (h : CanInsertGrid g i j x) : GridState n where
  entries a b := if a = i ∧ b = j then some x else g.entries a b
  entries_mem_Ioo {a b y} hy := by
    by_cases hab : a = i ∧ b = j
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hab hn), Option.some.injEq] at hy
      exact hy ▸ h.2.1
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hab)] at hy
      exact g.entries_mem_Ioo hy
  entries_strictMono {a₁ b₁ a₂ b₂ u v} ha hb hne hu hv := by
    by_cases h₁ : a₁ = i ∧ b₁ = j <;> by_cases h₂ : a₂ = i ∧ b₂ = j
    · exact absurd (Prod.ext (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm)) hne
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h₁ hn), Option.some.injEq] at hu
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h₂)] at hv
      exact hu ▸ h.2.2.2 a₂ b₂ v (h₁.1 ▸ ha) (h₁.2 ▸ hb) hv
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h₁)] at hu
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h₂ hn), Option.some.injEq] at hv
      exact hv ▸ h.2.2.1 a₁ b₁ u (h₂.1 ▸ ha) (h₂.2 ▸ hb) hu
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h₁)] at hu
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h₂)] at hv
      exact g.entries_strictMono ha hb hne hu hv

@[simp]
theorem insertGrid_entries {n : ℕ} (g : GridState n) (i j : Fin n) (x : ℝ)
    (h : CanInsertGrid g i j x) (a b : Fin n) :
    (insertGrid g i j x h).entries a b = if a = i ∧ b = j then some x else g.entries a b := by
  rfl

theorem insertGrid_entries_self {n : ℕ} (g : GridState n) (i j : Fin n) (x : ℝ)
    (h : CanInsertGrid g i j x) :
    (insertGrid g i j x h).entries i j = some x := by
  simp

theorem insertGrid_entries_of_ne {n : ℕ} (g : GridState n) (i j : Fin n) (x : ℝ)
    (h : CanInsertGrid g i j x) {a b : Fin n} (hab : (a, b) ≠ (i, j)) :
    (insertGrid g i j x h).entries a b = g.entries a b := by
  have hnot : ¬ (a = i ∧ b = j) := fun h' ↦ hab (Prod.ext h'.1 h'.2)
  simp [hnot]

/-- Lower bound induced at cell `(i, j)` by `0` and placed entries at `(i₁, j₁) ≤ (i, j)`. -/
def gridCellLower {n : ℕ} (g : GridState n) (i j : Fin n) : ℝ :=
  (Finset.univ : Finset (Fin n × Fin n)).fold max (0 : ℝ) fun p ↦
    if p.1 ≤ i ∧ p.2 ≤ j then (g.entries p.1 p.2).getD 0 else 0

/-- Definitional expansion of `gridCellLower`. -/
theorem gridCellLower_def {n : ℕ} (g : GridState n) (i j : Fin n) :
    gridCellLower g i j = (Finset.univ : Finset (Fin n × Fin n)).fold max (0 : ℝ) fun p ↦
      if p.1 ≤ i ∧ p.2 ≤ j then (g.entries p.1 p.2).getD 0 else 0 := by rfl

/-- Upper bound induced at cell `(i, j)` by `1` and placed entries at `(i, j) ≤ (i₂, j₂)`. -/
def gridCellUpper {n : ℕ} (g : GridState n) (i j : Fin n) : ℝ :=
  (Finset.univ : Finset (Fin n × Fin n)).fold min (1 : ℝ) fun p ↦
    if i ≤ p.1 ∧ j ≤ p.2 then (g.entries p.1 p.2).getD 1 else 1

/-- Definitional expansion of `gridCellUpper`. -/
theorem gridCellUpper_def {n : ℕ} (g : GridState n) (i j : Fin n) :
    gridCellUpper g i j = (Finset.univ : Finset (Fin n × Fin n)).fold min (1 : ℝ) fun p ↦
      if i ≤ p.1 ∧ j ≤ p.2 then (g.entries p.1 p.2).getD 1 else 1 := by rfl

theorem zero_le_gridCellLower {n : ℕ} (g : GridState n) (i j : Fin n) :
    0 ≤ gridCellLower g i j := by
  rw [gridCellLower_def, Finset.le_fold_max]; exact Or.inl le_rfl

theorem gridCellUpper_le_one {n : ℕ} (g : GridState n) (i j : Fin n) :
    gridCellUpper g i j ≤ 1 := by
  rw [gridCellUpper_def, Finset.fold_min_le]; exact Or.inl le_rfl

theorem le_gridCellLower_of_entries {n : ℕ} {g : GridState n} {i j i₁ j₁ : Fin n} {y : ℝ}
    (hi : i₁ ≤ i) (hj : j₁ ≤ j) (hy : g.entries i₁ j₁ = some y) :
    y ≤ gridCellLower g i j := by
  rw [gridCellLower_def, Finset.le_fold_max]
  exact Or.inr ⟨(i₁, j₁), Finset.mem_univ _, by simp [hi, hj, hy]⟩

theorem gridCellUpper_le_of_entries {n : ℕ} {g : GridState n} {i j i₂ j₂ : Fin n} {y : ℝ}
    (hi : i ≤ i₂) (hj : j ≤ j₂) (hy : g.entries i₂ j₂ = some y) :
    gridCellUpper g i j ≤ y := by
  rw [gridCellUpper_def, Finset.fold_min_le]
  exact Or.inr ⟨(i₂, j₂), Finset.mem_univ _, by simp [hi, hj, hy]⟩

theorem gridCellLower_le_iff {n : ℕ} {g : GridState n} {i j : Fin n} {a : ℝ} :
    gridCellLower g i j ≤ a ↔
      0 ≤ a ∧ ∀ i₁ j₁ y, i₁ ≤ i → j₁ ≤ j → g.entries i₁ j₁ = some y → y ≤ a := by
  rw [gridCellLower_def, Finset.fold_max_le]
  refine ⟨fun ⟨ha, hall⟩ ↦ ⟨ha, fun i₁ j₁ y hi hj hy ↦ ?_⟩,
    fun ⟨ha, hall⟩ ↦ ⟨ha, fun ⟨i₁, j₁⟩ _ ↦ ?_⟩⟩
  · have h := hall (i₁, j₁) (Finset.mem_univ _)
    simpa [hi, hj, hy] using h
  · split_ifs with h
    · cases hy : g.entries i₁ j₁ with
      | none => simpa [hy] using ha
      | some y => simpa [hy] using hall i₁ j₁ y h.1 h.2 hy
    · exact ha

theorem gridCellLower_lt_iff {n : ℕ} {g : GridState n} {i j : Fin n} {x : ℝ} :
    gridCellLower g i j < x ↔
      0 < x ∧ ∀ i₁ j₁ y, i₁ ≤ i → j₁ ≤ j → g.entries i₁ j₁ = some y → y < x := by
  rw [gridCellLower_def, Finset.fold_max_lt]
  refine ⟨fun ⟨hx, hall⟩ ↦ ⟨hx, fun i₁ j₁ y hi hj hy ↦ ?_⟩,
    fun ⟨hx, hall⟩ ↦ ⟨hx, fun ⟨i₁, j₁⟩ _ ↦ ?_⟩⟩
  · have h := hall (i₁, j₁) (Finset.mem_univ _)
    simpa [hi, hj, hy] using h
  · split_ifs with h
    · cases hy : g.entries i₁ j₁ with
      | none => simpa [hy] using hx
      | some y => simpa [hy] using hall i₁ j₁ y h.1 h.2 hy
    · exact hx

theorem le_gridCellUpper_iff {n : ℕ} {g : GridState n} {i j : Fin n} {a : ℝ} :
    a ≤ gridCellUpper g i j ↔
      a ≤ 1 ∧ ∀ i₂ j₂ y, i ≤ i₂ → j ≤ j₂ → g.entries i₂ j₂ = some y → a ≤ y := by
  rw [gridCellUpper_def, Finset.le_fold_min]
  refine ⟨fun ⟨ha, hall⟩ ↦ ⟨ha, fun i₂ j₂ y hi hj hy ↦ ?_⟩,
    fun ⟨ha, hall⟩ ↦ ⟨ha, fun ⟨i₂, j₂⟩ _ ↦ ?_⟩⟩
  · have h := hall (i₂, j₂) (Finset.mem_univ _)
    simpa [hi, hj, hy] using h
  · split_ifs with h
    · cases hy : g.entries i₂ j₂ with
      | none => simpa [hy] using ha
      | some y => simpa [hy] using hall i₂ j₂ y h.1 h.2 hy
    · exact ha

theorem lt_gridCellUpper_iff {n : ℕ} {g : GridState n} {i j : Fin n} {x : ℝ} :
    x < gridCellUpper g i j ↔
      x < 1 ∧ ∀ i₂ j₂ y, i ≤ i₂ → j ≤ j₂ → g.entries i₂ j₂ = some y → x < y := by
  rw [gridCellUpper_def, Finset.lt_fold_min]
  refine ⟨fun ⟨hx, hall⟩ ↦ ⟨hx, fun i₂ j₂ y hi hj hy ↦ ?_⟩,
    fun ⟨hx, hall⟩ ↦ ⟨hx, fun ⟨i₂, j₂⟩ _ ↦ ?_⟩⟩
  · have h := hall (i₂, j₂) (Finset.mem_univ _)
    simpa [hi, hj, hy] using h
  · split_ifs with h
    · cases hy : g.entries i₂ j₂ with
      | none => simpa [hy] using hx
      | some y => simpa [hy] using hall i₂ j₂ y h.1 h.2 hy
    · exact hx

@[simp]
theorem gridCellLower_empty (n : ℕ) (i j : Fin n) :
    gridCellLower (emptyGridState n) i j = 0 := by
  refine le_antisymm (gridCellLower_le_iff.2 ⟨le_rfl, fun _ _ _ _ _ hy ↦ by cases hy⟩)
    (zero_le_gridCellLower _ _ _)

@[simp]
theorem gridCellUpper_empty (n : ℕ) (i j : Fin n) :
    gridCellUpper (emptyGridState n) i j = 1 := by
  refine le_antisymm (gridCellUpper_le_one _ _ _)
    (le_gridCellUpper_iff.2 ⟨le_rfl, fun _ _ _ _ _ hy ↦ by cases hy⟩)

/-- For any empty cell `(i, j)`, the induced lower bound is strictly less than the induced
upper bound. -/
theorem gridCellLower_lt_gridCellUpper {n : ℕ} {g : GridState n} {i j : Fin n}
    (h : g.entries i j = none) :
    gridCellLower g i j < gridCellUpper g i j := by
  refine lt_gridCellUpper_iff.2 ⟨?_, fun i₂ j₂ y₂ hi₂ hj₂ hy₂ ↦ ?_⟩
  · exact gridCellLower_lt_iff.2 ⟨zero_lt_one, fun _ _ y hi hj hy ↦ (g.entries_mem_Ioo hy).2⟩
  · refine gridCellLower_lt_iff.2 ⟨(g.entries_mem_Ioo hy₂).1, fun i₁ j₁ y₁ hi₁ hj₁ hy₁ ↦ ?_⟩
    have hne : (i₁, j₁) ≠ (i₂, j₂) := by
      intro heq
      have he₁ : i₁ = i₂ := congrArg Prod.fst heq
      have he₂ : j₁ = j₂ := congrArg Prod.snd heq
      have hi' : i₁ = i := le_antisymm hi₁ (he₁ ▸ hi₂)
      have hj' : j₁ = j := le_antisymm hj₁ (he₂ ▸ hj₂)
      rw [hi', hj', h] at hy₁
      cases hy₁
    exact g.entries_strictMono (hi₁.trans hi₂) (hj₁.trans hj₂) hne hy₁ hy₂

/-- Insertion validity at `(i, j)` is equivalent to `(i, j)` being empty and `x` lying in
`(gridCellLower g i j, gridCellUpper g i j)`. -/
theorem canInsertGrid_iff_mem_Ioo {n : ℕ} (g : GridState n) (i j : Fin n) (x : ℝ) :
    CanInsertGrid g i j x ↔
      g.entries i j = none ∧ x ∈ Ioo (gridCellLower g i j) (gridCellUpper g i j) := by
  simp only [canInsertGrid_iff, mem_Ioo, gridCellLower_lt_iff, lt_gridCellUpper_iff]
  tauto

/-! ### Greedy Inequality Metric -/

/-- The finite set of empty cell coordinates in grid state `g`. -/
def emptyGridCells {n : ℕ} (g : GridState n) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ (g.entries p.1 p.2).isNone

@[simp]
theorem mem_emptyGridCells {n : ℕ} {g : GridState n} {p : Fin n × Fin n} :
    p ∈ emptyGridCells g ↔ g.entries p.1 p.2 = none := by
  simp [emptyGridCells, Option.isNone_iff_eq_none]

/-- The number of remaining empty cells in grid state `g`. -/
def remainingGridCount {n : ℕ} (g : GridState n) : ℕ :=
  (emptyGridCells g).card

/-- Definitional expansion of `remainingGridCount`. -/
theorem remainingGridCount_def {n : ℕ} (g : GridState n) :
    remainingGridCount g = (emptyGridCells g).card := by rfl

/-- Event that a vector `y` of remaining draws admits a bijection to the empty cells of `g`
such that every draw satisfies the induced cell bounds. -/
def gridInequalitiesSatisfied {n : ℕ} (g : GridState n)
    (y : Fin (remainingGridCount g) → ℝ) : Prop :=
  ∃ e : Fin (remainingGridCount g) ≃ emptyGridCells g,
    ∀ t, y t ∈ Ioo (gridCellLower g (e t).1.1 (e t).1.2)
      (gridCellUpper g (e t).1.1 (e t).1.2)

/-- Characterization of `gridInequalitiesSatisfied`. -/
theorem gridInequalitiesSatisfied_iff {n : ℕ} (g : GridState n)
    (y : Fin (remainingGridCount g) → ℝ) :
    gridInequalitiesSatisfied g y ↔
      ∃ e : Fin (remainingGridCount g) ≃ emptyGridCells g,
        ∀ t, y t ∈ Ioo (gridCellLower g (e t).1.1 (e t).1.2)
          (gridCellUpper g (e t).1.1 (e t).1.2) := by rfl

/-- For every grid state `g`, the greedy inequality event is Borel measurable. -/
theorem measurableSet_gridInequalitiesSatisfied {n : ℕ} (g : GridState n) :
    MeasurableSet {y : Fin (remainingGridCount g) → ℝ | gridInequalitiesSatisfied g y} := by
  have : Finite (Fin (remainingGridCount g) ≃ emptyGridCells g) :=
    Finite.of_injective (fun e t ↦ e t) fun e₁ e₂ h ↦ Equiv.ext (congrFun h)
  rw [show {y : Fin (remainingGridCount g) → ℝ | gridInequalitiesSatisfied g y} =
      ⋃ e : Fin (remainingGridCount g) ≃ emptyGridCells g,
        Set.univ.pi fun t ↦ Ioo (gridCellLower g (e t).1.1 (e t).1.2)
          (gridCellUpper g (e t).1.1 (e t).1.2) by
    ext y; simp [gridInequalitiesSatisfied_iff]]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

/-- Probability under i.i.d. `Uniform(0, 1)` draws that the remaining numbers satisfy the
inequalities induced by grid state `g`. -/
def gridInequalitiesProb {n : ℕ} (g : GridState n) : ℝ :=
  (uniformPiMeasure (remainingGridCount g)).real {y | gridInequalitiesSatisfied g y}

/-- Definitional expansion of `gridInequalitiesProb`. -/
theorem gridInequalitiesProb_def {n : ℕ} (g : GridState n) :
    gridInequalitiesProb g =
      (uniformPiMeasure (remainingGridCount g)).real {y | gridInequalitiesSatisfied g y} := by
  rfl

theorem gridInequalitiesProb_nonneg {n : ℕ} (g : GridState n) :
    0 ≤ gridInequalitiesProb g :=
  measureReal_nonneg

theorem gridInequalitiesProb_le_one {n : ℕ} (g : GridState n) :
    gridInequalitiesProb g ≤ 1 :=
  measureReal_le_one

/-! ### Binomial and Partition Count Helpers -/

private noncomputable def countIn {n : ℕ} (S : Set ℝ) (y : Fin n → ℝ) : ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun t : Fin n ↦ y t ∈ S).card

private lemma countIn_eq_card_filter {n : ℕ} (S : Set ℝ) (y : Fin n → ℝ)
    [DecidablePred fun t : Fin n ↦ y t ∈ S] :
    countIn S y = (Finset.univ.filter fun t : Fin n ↦ y t ∈ S).card := by
  dsimp only [countIn]
  congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma countIn_le {n : ℕ} (S : Set ℝ) (y : Fin n → ℝ) : countIn S y ≤ n := by
  classical
  rw [countIn_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

private lemma countIn_union_of_disjoint {n : ℕ} {A B : Set ℝ} (hAB : Disjoint A B)
    (y : Fin n → ℝ) :
    countIn (A ∪ B) y = countIn A y + countIn B y := by
  classical
  simp only [countIn_eq_card_filter]
  have hsplit : (Finset.univ.filter fun t : Fin n ↦ y t ∈ A ∪ B) =
      (Finset.univ.filter fun t : Fin n ↦ y t ∈ A) ∪
      (Finset.univ.filter fun t : Fin n ↦ y t ∈ B) := by
    ext t; simp [Set.mem_union]
  have hdisj : Disjoint (Finset.univ.filter fun t : Fin n ↦ y t ∈ A)
      (Finset.univ.filter fun t : Fin n ↦ y t ∈ B) := by
    rw [Finset.disjoint_left]; intro t htA htB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htA htB
    exact Set.disjoint_left.1 hAB htA htB
  rw [hsplit, Finset.card_union_of_disjoint hdisj]

private lemma uniformMeasure_real_Ioo {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    (uniformMeasure 0 1).real (Ioo a b) = b - a := by
  rw [measureReal_def, uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
    Set.inter_eq_left.2 (show Ioo a b ⊆ Ioc 0 1 from
      fun x hx ↦ ⟨ha.trans_lt hx.1, hx.2.le.trans hb⟩),
    Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma uniformPiMeasure_countIn_disjoint_zero_eq (n k : ℕ) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    MeasurableSet {y : Fin n → ℝ | (∀ t, y t ∉ A) ∧ countIn B y = k} ∧
      (uniformPiMeasure n).real {y : Fin n → ℝ | (∀ t, y t ∉ A) ∧ countIn B y = k} =
        (n.choose k : ℝ) * ((uniformMeasure 0 1).real B) ^ k *
          (1 - (uniformMeasure 0 1).real A - (uniformMeasure 0 1).real B) ^ (n - k) := by
  classical
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  let piece (T : Finset (Fin n)) : Set (Fin n → ℝ) :=
    Set.univ.pi fun t ↦ if t ∈ T then B else (A ∪ B)ᶜ
  have hEq : {y : Fin n → ℝ | (∀ t, y t ∉ A) ∧ countIn B y = k} =
      ⋃ T ∈ P, piece T := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, P, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, piece, mem_univ_pi]
    constructor
    · rintro ⟨hyA, hyB⟩
      refine ⟨Finset.univ.filter fun t : Fin n ↦ y t ∈ B, ?_, fun t ↦ ?_⟩
      · rw [← countIn_eq_card_filter]; exact hyB
      · split_ifs with ht
        · exact (Finset.mem_filter.1 ht).2
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact fun hmem ↦ hmem.elim (hyA t) ht
    · rintro ⟨T, hT, hyT⟩
      have hcard : (Finset.univ.filter fun t : Fin n ↦ y t ∈ B) = T := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h := hyT t
        by_cases ht : t ∈ T
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ht hn)] at h
          exact ⟨fun _ ↦ ht, fun _ ↦ h⟩
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp ht)] at h
          exact ⟨fun hb ↦ absurd (Or.inr hb) h, fun hmem ↦ absurd hmem ht⟩
      refine ⟨fun t htA ↦ ?_, ?_⟩
      · have h := hyT t
        split_ifs at h with ht
        · exact Set.disjoint_left.1 hAB htA h
        · exact h (Or.inl htA)
      · rw [countIn_eq_card_filter, hcard, hT]
  have hm : ∀ T ∈ P, MeasurableSet (piece T) := fun T _ ↦
    MeasurableSet.univ_pi fun t ↦ by
      split_ifs
      · exact hB
      · exact (hA.union hB).compl
  refine ⟨hEq ▸ MeasurableSet.biUnion (Set.to_countable _) hm, ?_⟩
  have hdisj : (P : Set (Finset (Fin n))).PairwiseDisjoint piece := by
    intro T₁ hT₁ T₂ hT₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    have hcard₁ : T₁.card = k := (Finset.mem_powersetCard.1 hT₁).2
    have hcard₂ : T₂.card = k := (Finset.mem_powersetCard.1 hT₂).2
    have hnsub : ¬ T₁ ⊆ T₂ := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard₁, hcard₂]))
    obtain ⟨t, ht₁, ht₂⟩ := Finset.not_subset.1 hnsub
    have h1 : y t ∈ B := by simpa [ht₁] using hy₁ t trivial
    have h2 : y t ∈ (A ∪ B)ᶜ := by simpa [ht₂] using hy₂ t trivial
    exact h2 (Or.inr h1)
  have hcompl : (uniformMeasure 0 1).real (A ∪ B)ᶜ =
      1 - (uniformMeasure 0 1).real A - (uniformMeasure 0 1).real B := by
    rw [measureReal_compl (hA.union hB), measureReal_union hAB hB, measureReal_def, measure_univ,
      ENNReal.toReal_one]
    ring
  have heach : ∀ T ∈ P, (uniformPiMeasure n).real (piece T) =
      ((uniformMeasure 0 1).real B) ^ k *
        (1 - (uniformMeasure 0 1).real A - (uniformMeasure 0 1).real B) ^ (n - k) := by
    intro T hT
    have hcard : T.card = k := (Finset.mem_powersetCard.1 hT).2
    dsimp only [piece]
    rw [measureReal_def, uniformPiMeasure_pi, ENNReal.toReal_prod]
    simp only [← measureReal_def]
    have hite : ∀ t : Fin n,
        (uniformMeasure 0 1).real (if t ∈ T then B else (A ∪ B)ᶜ) =
          if t ∈ T then (uniformMeasure 0 1).real B else (uniformMeasure 0 1).real (A ∪ B)ᶜ :=
      fun t ↦ by split_ifs <;> rfl
    simp_rw [hite, Finset.prod_ite, Finset.prod_const]
    have h1 : (Finset.univ.filter fun t : Fin n ↦ t ∈ T).card = k := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hcard]
    have h2 : (Finset.univ.filter fun t : Fin n ↦ ¬ t ∈ T).card = n - k := by
      rw [← Finset.sdiff_eq_filter, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, hcard]
    rw [h1, h2, hcompl]
  rw [hEq, measureReal_biUnion_finset hdisj hm, Finset.sum_congr rfl heach, Finset.sum_const,
    nsmul_eq_mul, show P.card = n.choose k by simp [P, Finset.card_powersetCard]]
  ring

private lemma uniformPiMeasure_countIn_eq (n k : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet {y : Fin n → ℝ | countIn B y = k} ∧
      (uniformPiMeasure n).real {y : Fin n → ℝ | countIn B y = k} =
        (n.choose k : ℝ) * ((uniformMeasure 0 1).real B) ^ k *
          (1 - (uniformMeasure 0 1).real B) ^ (n - k) := by
  have h := uniformPiMeasure_countIn_disjoint_zero_eq n k MeasurableSet.empty hB
    (Set.empty_disjoint B)
  simpa [measureReal_empty] using h

private lemma uniformPiMeasure_countIn_ge_eq_sub (n m : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet {y : Fin n → ℝ | m ≤ countIn B y} ∧
      (uniformPiMeasure n).real {y : Fin n → ℝ | m ≤ countIn B y} =
        1 - ∑ k ∈ Finset.range m,
          (n.choose k : ℝ) * ((uniformMeasure 0 1).real B) ^ k *
            (1 - (uniformMeasure 0 1).real B) ^ (n - k) := by
  have hlt : {y : Fin n → ℝ | countIn B y < m} =
      ⋃ k ∈ Finset.range m, {y : Fin n → ℝ | countIn B y = k} := by
    ext y; simp
  have hm : ∀ k ∈ Finset.range m, MeasurableSet {y : Fin n → ℝ | countIn B y = k} :=
    fun k _ ↦ (uniformPiMeasure_countIn_eq n k hB).1
  have hdisj : ((Finset.range m : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun k ↦ {y : Fin n → ℝ | countIn B y = k} := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro y ha hb; exact hab (ha.symm.trans hb)
  have hltm : MeasurableSet {y : Fin n → ℝ | countIn B y < m} :=
    hlt ▸ MeasurableSet.biUnion (Set.to_countable _) hm
  have hcompl : {y : Fin n → ℝ | m ≤ countIn B y} = {y : Fin n → ℝ | countIn B y < m}ᶜ := by
    ext y; simp
  refine ⟨hcompl ▸ hltm.compl, ?_⟩
  rw [hcompl, measureReal_compl hltm, hlt, measureReal_biUnion_finset hdisj hm,
    measureReal_def, measure_univ, ENNReal.toReal_one]
  exact congrArg (1 - ·) (Finset.sum_congr rfl fun k _ ↦ (uniformPiMeasure_countIn_eq n k hB).2)

private lemma uniformPiMeasure_countIn_ge_eq_sum_Ico (n m : ℕ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    (uniformPiMeasure n).real {y : Fin n → ℝ | m ≤ countIn B y} =
      ∑ k ∈ Finset.Ico m (n + 1),
        (n.choose k : ℝ) * ((uniformMeasure 0 1).real B) ^ k *
          (1 - (uniformMeasure 0 1).real B) ^ (n - k) := by
  have hEq : {y : Fin n → ℝ | m ≤ countIn B y} =
      ⋃ k ∈ Finset.Ico m (n + 1), {y : Fin n → ℝ | countIn B y = k} := by
    ext y; simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_Ico]
    exact ⟨fun hm ↦ ⟨countIn B y, ⟨hm, Nat.lt_succ_of_le (countIn_le B y)⟩, rfl⟩,
      fun ⟨k, hk, heq⟩ ↦ heq ▸ hk.1⟩
  have hm : ∀ k ∈ Finset.Ico m (n + 1), MeasurableSet {y : Fin n → ℝ | countIn B y = k} :=
    fun k _ ↦ (uniformPiMeasure_countIn_eq n k hB).1
  have hdisj : ((Finset.Ico m (n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun k ↦ {y : Fin n → ℝ | countIn B y = k} := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro y ha hb; exact hab (ha.symm.trans hb)
  rw [hEq, measureReal_biUnion_finset hdisj hm]
  exact Finset.sum_congr rfl fun k _ ↦ (uniformPiMeasure_countIn_eq n k hB).2

/-! ### Five-by-Five Grid Example and Inequality Probability Bounds -/

private lemma fig6GridState_entries_eq_some_aux {i j : Fin 5} {x : ℝ} :
    (if i = 1 ∧ j = 0 then some ((130 : ℝ) / 1000)
     else if i = 1 ∧ j = 4 then some ((573 : ℝ) / 1000)
     else if i = 2 ∧ j = 4 then some ((761 : ℝ) / 1000)
     else none) = some x ↔
      (i = 1 ∧ j = 0 ∧ x = 130 / 1000) ∨
      (i = 1 ∧ j = 4 ∧ x = 573 / 1000) ∨
      (i = 2 ∧ j = 4 ∧ x = 761 / 1000) := by
  fin_cases i <;> fin_cases j <;> simp [eq_comm]

/-- Initial `5 × 5` grid state with three placed entries `0.130`, `0.573`, and `0.761`. -/
def fig6GridState : GridState 5 where
  entries i j :=
    if i = 1 ∧ j = 0 then some ((130 : ℝ) / 1000)
    else if i = 1 ∧ j = 4 then some ((573 : ℝ) / 1000)
    else if i = 2 ∧ j = 4 then some ((761 : ℝ) / 1000)
    else none
  entries_mem_Ioo {i j x} hx := by
    rcases fig6GridState_entries_eq_some_aux.1 hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      norm_num
  entries_strictMono {i₁ j₁ i₂ j₂ x y} hi hj hne hx hy := by
    rcases fig6GridState_entries_eq_some_aux.1 hx with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases fig6GridState_entries_eq_some_aux.1 hy with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    all_goals first
      | exact absurd rfl hne
      | (exfalso; revert hi hj; decide)
      | norm_num

private lemma fig6GridState_entries_eq_some {i j : Fin 5} {x : ℝ} :
    fig6GridState.entries i j = some x ↔
      (i = 1 ∧ j = 0 ∧ x = 130 / 1000) ∨
      (i = 1 ∧ j = 4 ∧ x = 573 / 1000) ∨
      (i = 2 ∧ j = 4 ∧ x = 761 / 1000) :=
  fig6GridState_entries_eq_some_aux

/-- Exact characterization of the 19 valid positions for inserting `170 / 1000` into
`fig6GridState` (leaving out the 3 occupied cells and 3 cells violating order constraints). -/
theorem fig6_canInsert_170_iff (i j : Fin 5) :
    CanInsertGrid fig6GridState i j ((170 : ℝ) / 1000) ↔
      (i, j) ∉ ({(0, 0), (1, 0), (1, 4), (2, 4), (3, 4), (4, 4)} : Finset (Fin 5 × Fin 5)) := by
  have hdec : CanInsertGrid fig6GridState i j ((170 : ℝ) / 1000) ↔
      ¬ ((i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 4)) ∧
      ¬ (1 ≤ i ∧ 4 ≤ j) ∧ ¬ (2 ≤ i ∧ 4 ≤ j) ∧ ¬ (i ≤ 1 ∧ j ≤ 0) := by
    rw [canInsertGrid_iff]
    constructor
    · rintro ⟨hempty, _, hlo, hhi⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          simp [fig6GridState] at hempty
      · rintro ⟨hi, hj⟩
        have hlt := hlo 1 4 (573 / 1000) hi hj
          (fig6GridState_entries_eq_some.2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        norm_num at hlt
      · rintro ⟨hi, hj⟩
        have hlt := hlo 2 4 (761 / 1000) hi hj
          (fig6GridState_entries_eq_some.2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
        norm_num at hlt
      · rintro ⟨hi, hj⟩
        have hlt := hhi 1 0 (130 / 1000) hi hj
          (fig6GridState_entries_eq_some.2 (Or.inl ⟨rfl, rfl, rfl⟩))
        norm_num at hlt
    · rintro ⟨hne, h14, h24, h10⟩
      refine ⟨?_, by norm_num, fun i₁ j₁ y hi hj hy ↦ ?_, fun i₂ j₂ y hi hj hy ↦ ?_⟩
      · cases h : fig6GridState.entries i j with
        | none => rfl
        | some x =>
          rcases fig6GridState_entries_eq_some.1 h with
            ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp at hne
      · rcases fig6GridState_entries_eq_some.1 hy with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · norm_num
        · exact absurd ⟨hi, hj⟩ h14
        · exact absurd ⟨hi, hj⟩ h24
      · rcases fig6GridState_entries_eq_some.1 hy with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd ⟨hi, hj⟩ h10
        · norm_num
        · norm_num
  rw [hdec]
  fin_cases i <;> fin_cases j <;> decide

/-- The `5 × 5` grid state after placing `0.170` at row 3, column 1 (0-based `(2, 0)`). -/
def fig6After31 : GridState 5 :=
  insertGrid fig6GridState ⟨2, by decide⟩ ⟨0, by decide⟩ ((170 : ℝ) / 1000)
    ((fig6_canInsert_170_iff ⟨2, by decide⟩ ⟨0, by decide⟩).2 (by decide))

private lemma fig6After31_entries_eq_some {i j : Fin 5} {x : ℝ} :
    fig6After31.entries i j = some x ↔
      (i = 1 ∧ j = 0 ∧ x = 130 / 1000) ∨
      (i = 1 ∧ j = 4 ∧ x = 573 / 1000) ∨
      (i = 2 ∧ j = 4 ∧ x = 761 / 1000) ∨
      (i = 2 ∧ j = 0 ∧ x = 170 / 1000) := by
  dsimp only [fig6After31]
  rw [insertGrid_entries]
  by_cases h : i = ⟨2, by decide⟩ ∧ j = ⟨0, by decide⟩
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), Option.some.injEq]
    have hi : i = 2 := h.1; have hj : j = 0 := h.2
    subst hi; subst hj
    simp [eq_comm]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), fig6GridState_entries_eq_some]
    have hnot : ¬ (i = 2 ∧ j = 0) := h
    tauto

private def fig6EmptyFinset : Finset (Fin 5 × Fin 5) :=
  ({(0, 0), (0, 1), (0, 2), (0, 3), (0, 4),
    (1, 1), (1, 2), (1, 3),
    (2, 1), (2, 2), (2, 3),
    (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (4, 3),
    (3, 4), (4, 4)} : Finset (Fin 5 × Fin 5))

private lemma emptyGridCells_fig6After31 :
    emptyGridCells fig6After31 = fig6EmptyFinset := by
  ext ⟨i, j⟩
  rw [mem_emptyGridCells]
  have hnone : fig6After31.entries i j = none ↔
      ¬ ((i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 4) ∨ (i = 2 ∧ j = 0)) := by
    cases h : fig6After31.entries i j with
    | none =>
      refine iff_of_true rfl ?_
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · have hs := fig6After31_entries_eq_some.2 (Or.inl ⟨rfl, rfl, rfl⟩)
        rw [h] at hs; cases hs
      · have hs := fig6After31_entries_eq_some.2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        rw [h] at hs; cases hs
      · have hs := fig6After31_entries_eq_some.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        rw [h] at hs; cases hs
      · have hs := fig6After31_entries_eq_some.2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
        rw [h] at hs; cases hs
    | some y =>
      refine iff_of_false (by simp) ?_
      rcases fig6After31_entries_eq_some.1 h with
        ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp
  rw [hnone]
  fin_cases i <;> fin_cases j <;> decide

/-- After placing `170 / 1000` at `(3, 1)`, 21 empty cells remain. -/
theorem fig6After31_remainingGridCount : remainingGridCount fig6After31 = 21 := by
  rw [remainingGridCount_def, emptyGridCells_fig6After31]
  decide

private lemma fig6After31_gridCellLower_eq (i j : Fin 5) :
    gridCellLower fig6After31 i j =
      if 2 ≤ i ∧ 4 ≤ j then (761 : ℝ) / 1000
      else if 2 ≤ i then 170 / 1000
      else if 1 ≤ i ∧ 4 ≤ j then 573 / 1000
      else if 1 ≤ i then 130 / 1000
      else 0 := by
  refine le_antisymm ?_ ?_
  · refine gridCellLower_le_iff.2 ⟨by split_ifs <;> norm_num, fun i₁ j₁ y hi hj hy ↦ ?_⟩
    rcases fig6After31_entries_eq_some.1 hy with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · split_ifs <;> norm_num
    · split_ifs <;> first | (norm_num; done) | (exfalso; tauto)
    · split_ifs <;> first | (norm_num; done) | (exfalso; tauto)
    · split_ifs <;> norm_num
  · split_ifs with h1 h2 h3 h4
    · exact le_gridCellLower_of_entries h1.1 h1.2
        (fig6After31_entries_eq_some.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
    · exact le_gridCellLower_of_entries h2 (Fin.zero_le j)
        (fig6After31_entries_eq_some.2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
    · exact le_gridCellLower_of_entries h3.1 h3.2
        (fig6After31_entries_eq_some.2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    · exact le_gridCellLower_of_entries h4 (Fin.zero_le j)
        (fig6After31_entries_eq_some.2 (Or.inl ⟨rfl, rfl, rfl⟩))
    · exact zero_le_gridCellLower _ _ _

private lemma fig6After31_gridCellUpper_eq (i j : Fin 5) :
    gridCellUpper fig6After31 i j =
      if i ≤ 1 ∧ j ≤ 0 then (130 : ℝ) / 1000
      else if i ≤ 2 ∧ j ≤ 0 then 170 / 1000
      else if i ≤ 1 then 573 / 1000
      else if i ≤ 2 then 761 / 1000
      else 1 := by
  refine le_antisymm ?_ ?_
  · split_ifs with h1 h2 h3 h4
    · exact gridCellUpper_le_of_entries h1.1 h1.2
        (fig6After31_entries_eq_some.2 (Or.inl ⟨rfl, rfl, rfl⟩))
    · exact gridCellUpper_le_of_entries h2.1 h2.2
        (fig6After31_entries_eq_some.2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
    · exact gridCellUpper_le_of_entries h3 (Fin.le_last j)
        (fig6After31_entries_eq_some.2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    · exact gridCellUpper_le_of_entries h4 (Fin.le_last j)
        (fig6After31_entries_eq_some.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
    · exact gridCellUpper_le_one _ _ _
  · refine le_gridCellUpper_iff.2 ⟨by split_ifs <;> norm_num, fun i₂ j₂ y hi hj hy ↦ ?_⟩
    rcases fig6After31_entries_eq_some.1 hy with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · split_ifs <;> first | (norm_num; done) | (exfalso; tauto)
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · split_ifs <;> first | (norm_num; done) | (exfalso; tauto)

private lemma mem_fig6EmptyFinset_iff (i j : Fin 5) :
    (i, j) ∈ fig6EmptyFinset ↔
      ¬ ((i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 4) ∨ (i = 2 ∧ j = 0)) := by
  decide +revert

/-- Exact distribution of the 21 empty cells of `fig6After31` across the six induced open
intervals `(0, 130/1000)`, `(0, 573/1000)`, `(130/1000, 573/1000)`, `(170/1000, 761/1000)`,
`(170/1000, 1)`, and `(761/1000, 1)`. -/
theorem fig6After31_interval_counts :
    ({p ∈ (emptyGridCells fig6After31 : Set (Fin 5 × Fin 5)) |
        gridCellLower fig6After31 p.1 p.2 = 0 ∧
        gridCellUpper fig6After31 p.1 p.2 = 130 / 1000}).ncard = 1 ∧
    ({p ∈ (emptyGridCells fig6After31 : Set (Fin 5 × Fin 5)) |
        gridCellLower fig6After31 p.1 p.2 = 0 ∧
        gridCellUpper fig6After31 p.1 p.2 = 573 / 1000}).ncard = 4 ∧
    ({p ∈ (emptyGridCells fig6After31 : Set (Fin 5 × Fin 5)) |
        gridCellLower fig6After31 p.1 p.2 = 130 / 1000 ∧
        gridCellUpper fig6After31 p.1 p.2 = 573 / 1000}).ncard = 3 ∧
    ({p ∈ (emptyGridCells fig6After31 : Set (Fin 5 × Fin 5)) |
        gridCellLower fig6After31 p.1 p.2 = 170 / 1000 ∧
        gridCellUpper fig6After31 p.1 p.2 = 761 / 1000}).ncard = 3 ∧
    ({p ∈ (emptyGridCells fig6After31 : Set (Fin 5 × Fin 5)) |
        gridCellLower fig6After31 p.1 p.2 = 170 / 1000 ∧
        gridCellUpper fig6After31 p.1 p.2 = 1}).ncard = 8 ∧
    ({p ∈ (emptyGridCells fig6After31 : Set (Fin 5 × Fin 5)) |
        gridCellLower fig6After31 p.1 p.2 = 761 / 1000 ∧
        gridCellUpper fig6After31 p.1 p.2 = 1}).ncard = 2 := by
  have hcount : ∀ (l u : ℝ) (S : Finset (Fin 5 × Fin 5)),
      (∀ p : Fin 5 × Fin 5, (p ∈ emptyGridCells fig6After31 ∧
        gridCellLower fig6After31 p.1 p.2 = l ∧
        gridCellUpper fig6After31 p.1 p.2 = u) ↔ p ∈ S) →
      ({p ∈ (emptyGridCells fig6After31 : Set (Fin 5 × Fin 5)) |
        gridCellLower fig6After31 p.1 p.2 = l ∧
        gridCellUpper fig6After31 p.1 p.2 = u}).ncard = S.card := by
    intro l u S hS
    rw [show {p ∈ (emptyGridCells fig6After31 : Set (Fin 5 × Fin 5)) |
        gridCellLower fig6After31 p.1 p.2 = l ∧
        gridCellUpper fig6After31 p.1 p.2 = u} = (S : Set (Fin 5 × Fin 5)) by
      ext p; exact hS p, Set.ncard_coe_finset]
  have hSA : ∀ i j : Fin 5,
      ((i, j) ∈ ({(0, 0)} : Finset (Fin 5 × Fin 5))) ↔ i = 0 ∧ j = 0 := by decide
  have hSB : ∀ i j : Fin 5,
      ((i, j) ∈ ({(0, 1), (0, 2), (0, 3), (0, 4)} : Finset (Fin 5 × Fin 5))) ↔
        i = 0 ∧ 1 ≤ j := by decide
  have hSC : ∀ i j : Fin 5,
      ((i, j) ∈ ({(1, 1), (1, 2), (1, 3)} : Finset (Fin 5 × Fin 5))) ↔
        i = 1 ∧ 1 ≤ j ∧ j ≤ 3 := by decide
  have hSD : ∀ i j : Fin 5,
      ((i, j) ∈ ({(2, 1), (2, 2), (2, 3)} : Finset (Fin 5 × Fin 5))) ↔
        i = 2 ∧ 1 ≤ j ∧ j ≤ 3 := by decide
  have hSE : ∀ i j : Fin 5,
      ((i, j) ∈ ({(3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (4, 3)} :
        Finset (Fin 5 × Fin 5))) ↔ 3 ≤ i ∧ j ≤ 3 := by decide
  have hSF : ∀ i j : Fin 5,
      ((i, j) ∈ ({(3, 4), (4, 4)} : Finset (Fin 5 × Fin 5))) ↔ 3 ≤ i ∧ j = 4 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcount _ _ {(0, 0)} (fun ⟨i, j⟩ ↦ ?_)]; · decide
    rw [emptyGridCells_fig6After31, mem_fig6EmptyFinset_iff, fig6After31_gridCellLower_eq,
      fig6After31_gridCellUpper_eq, hSA]
    fin_cases i <;> fin_cases j <;> simp
  · rw [hcount _ _ {(0, 1), (0, 2), (0, 3), (0, 4)} (fun ⟨i, j⟩ ↦ ?_)]; · decide
    rw [emptyGridCells_fig6After31, mem_fig6EmptyFinset_iff, fig6After31_gridCellLower_eq,
      fig6After31_gridCellUpper_eq, hSB]
    fin_cases i <;> fin_cases j <;> simp
  · rw [hcount _ _ {(1, 1), (1, 2), (1, 3)} (fun ⟨i, j⟩ ↦ ?_)]; · decide
    rw [emptyGridCells_fig6After31, mem_fig6EmptyFinset_iff, fig6After31_gridCellLower_eq,
      fig6After31_gridCellUpper_eq, hSC]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · rw [hcount _ _ {(2, 1), (2, 2), (2, 3)} (fun ⟨i, j⟩ ↦ ?_)]; · decide
    rw [emptyGridCells_fig6After31, mem_fig6EmptyFinset_iff, fig6After31_gridCellLower_eq,
      fig6After31_gridCellUpper_eq, hSD]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · rw [hcount _ _ {(3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (4, 3)}
      (fun ⟨i, j⟩ ↦ ?_)]; · decide
    rw [emptyGridCells_fig6After31, mem_fig6EmptyFinset_iff, fig6After31_gridCellLower_eq,
      fig6After31_gridCellUpper_eq, hSE]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · rw [hcount _ _ {(3, 4), (4, 4)} (fun ⟨i, j⟩ ↦ ?_)]; · decide
    rw [emptyGridCells_fig6After31, mem_fig6EmptyFinset_iff, fig6After31_gridCellLower_eq,
      fig6After31_gridCellUpper_eq, hSF]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

private def fig6EmptySeq : Fin 21 → Fin 5 × Fin 5 :=
  ![(0, 0),
    (0, 1), (0, 2), (0, 3), (0, 4),
    (1, 1), (1, 2), (1, 3),
    (2, 1), (2, 2), (2, 3),
    (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (4, 3),
    (3, 4), (4, 4)]

private lemma fig6EmptySeq_inj : Function.Injective fig6EmptySeq := by decide

private lemma fig6EmptySeq_mem (r : Fin 21) : fig6EmptySeq r ∈ fig6EmptyFinset := by
  fin_cases r <;> decide

private lemma fig6EmptySeq_bounds (r : Fin 21) :
    (r.1 = 0 → gridCellLower fig6After31 (fig6EmptySeq r).1 (fig6EmptySeq r).2 = 0 ∧
      gridCellUpper fig6After31 (fig6EmptySeq r).1 (fig6EmptySeq r).2 = 130 / 1000) ∧
    (1 ≤ r.1 → r.1 < 5 →
      gridCellLower fig6After31 (fig6EmptySeq r).1 (fig6EmptySeq r).2 = 0 ∧
      gridCellUpper fig6After31 (fig6EmptySeq r).1 (fig6EmptySeq r).2 = 573 / 1000) ∧
    (5 ≤ r.1 → r.1 < 8 →
      gridCellLower fig6After31 (fig6EmptySeq r).1 (fig6EmptySeq r).2 = 130 / 1000 ∧
      gridCellUpper fig6After31 (fig6EmptySeq r).1 (fig6EmptySeq r).2 = 573 / 1000) ∧
    (8 ≤ r.1 → r.1 < 11 →
      gridCellLower fig6After31 (fig6EmptySeq r).1 (fig6EmptySeq r).2 = 170 / 1000 ∧
      gridCellUpper fig6After31 (fig6EmptySeq r).1 (fig6EmptySeq r).2 = 761 / 1000) ∧
    (11 ≤ r.1 → r.1 < 19 →
      gridCellLower fig6After31 (fig6EmptySeq r).1 (fig6EmptySeq r).2 = 170 / 1000 ∧
      gridCellUpper fig6After31 (fig6EmptySeq r).1 (fig6EmptySeq r).2 = 1) ∧
    (19 ≤ r.1 →
      gridCellLower fig6After31 (fig6EmptySeq r).1 (fig6EmptySeq r).2 = 761 / 1000 ∧
      gridCellUpper fig6After31 (fig6EmptySeq r).1 (fig6EmptySeq r).2 = 1) := by
  fin_cases r <;>
    simp [fig6EmptySeq, fig6After31_gridCellLower_eq, fig6After31_gridCellUpper_eq]

private lemma fig6_bucket_equiv {I₀ I₁ I₂ I₃ I₄ : Set ℝ}
    (hd01 : Disjoint I₀ I₁) (hd02 : Disjoint I₀ I₂) (hd03 : Disjoint I₀ I₃)
    (hd04 : Disjoint I₀ I₄) (hd12 : Disjoint I₁ I₂) (hd13 : Disjoint I₁ I₃)
    (hd14 : Disjoint I₁ I₄) (hd23 : Disjoint I₂ I₃) (hd24 : Disjoint I₂ I₄)
    (hd34 : Disjoint I₃ I₄)
    {y : Fin 21 → ℝ} (hyU : ∀ t, y t ∈ I₀ ∪ I₁ ∪ I₂ ∪ I₃ ∪ I₄) :
    ∃ σ : Fin 21 ≃ Fin 21, ∀ r : Fin 21,
      (r.1 < countIn I₀ y → y (σ r) ∈ I₀) ∧
      (countIn I₀ y ≤ r.1 → r.1 < countIn I₀ y + countIn I₁ y → y (σ r) ∈ I₁) ∧
      (countIn I₀ y + countIn I₁ y ≤ r.1 →
        r.1 < countIn I₀ y + countIn I₁ y + countIn I₂ y → y (σ r) ∈ I₂) ∧
      (countIn I₀ y + countIn I₁ y + countIn I₂ y ≤ r.1 →
        r.1 < countIn I₀ y + countIn I₁ y + countIn I₂ y + countIn I₃ y → y (σ r) ∈ I₃) ∧
      (countIn I₀ y + countIn I₁ y + countIn I₂ y + countIn I₃ y ≤ r.1 → y (σ r) ∈ I₄) := by
  classical
  let T₀ := Finset.univ.filter fun t : Fin 21 ↦ y t ∈ I₀
  let T₁ := Finset.univ.filter fun t : Fin 21 ↦ y t ∈ I₁
  let T₂ := Finset.univ.filter fun t : Fin 21 ↦ y t ∈ I₂
  let T₃ := Finset.univ.filter fun t : Fin 21 ↦ y t ∈ I₃
  let T₄ := Finset.univ.filter fun t : Fin 21 ↦ y t ∈ I₄
  let T : Fin 5 → Finset (Fin 21)
    | 0 => T₀ | 1 => T₁ | 2 => T₂ | 3 => T₃ | 4 => T₄
  have hpart : T₀ ∪ T₁ ∪ T₂ ∪ T₃ ∪ T₄ = Finset.univ := by
    ext t; simp only [T₀, T₁, T₂, T₃, T₄, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    simpa [Set.mem_union, or_assoc] using hyU t
  have hdisj_fin : ∀ {A B : Set ℝ} (_ : Disjoint A B),
      Disjoint (Finset.univ.filter fun t : Fin 21 ↦ y t ∈ A)
        (Finset.univ.filter fun t : Fin 21 ↦ y t ∈ B) := by
    intro A B hAB
    rw [Finset.disjoint_left]; intro t htA htB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htA htB
    exact Set.disjoint_left.1 hAB htA htB
  have hT_disj : ∀ a b : Fin 5, a ≠ b → Disjoint (T a) (T b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [T]
    · exact absurd rfl hab
    · exact hdisj_fin hd01
    · exact hdisj_fin hd02
    · exact hdisj_fin hd03
    · exact hdisj_fin hd04
    · exact (hdisj_fin hd01).symm
    · exact absurd rfl hab
    · exact hdisj_fin hd12
    · exact hdisj_fin hd13
    · exact hdisj_fin hd14
    · exact (hdisj_fin hd02).symm
    · exact (hdisj_fin hd12).symm
    · exact absurd rfl hab
    · exact hdisj_fin hd23
    · exact hdisj_fin hd24
    · exact (hdisj_fin hd03).symm
    · exact (hdisj_fin hd13).symm
    · exact (hdisj_fin hd23).symm
    · exact absurd rfl hab
    · exact hdisj_fin hd34
    · exact (hdisj_fin hd04).symm
    · exact (hdisj_fin hd14).symm
    · exact (hdisj_fin hd24).symm
    · exact (hdisj_fin hd34).symm
    · exact absurd rfl hab
  have hsum : T₀.card + T₁.card + T₂.card + T₃.card + T₄.card = 21 := by
    change (T 0).card + (T 1).card + (T 2).card + (T 3).card + (T 4).card = 21
    rw [← Finset.card_union_of_disjoint (hT_disj 0 1 (by decide)),
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.2
        ⟨hT_disj 0 2 (by decide), hT_disj 1 2 (by decide)⟩),
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.2
        ⟨Finset.disjoint_union_left.2 ⟨hT_disj 0 3 (by decide), hT_disj 1 3 (by decide)⟩,
          hT_disj 2 3 (by decide)⟩),
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.2
        ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
          ⟨hT_disj 0 4 (by decide), hT_disj 1 4 (by decide)⟩,
          hT_disj 2 4 (by decide)⟩, hT_disj 3 4 (by decide)⟩),
      show T 0 = T₀ from rfl, show T 1 = T₁ from rfl, show T 2 = T₂ from rfl,
      show T 3 = T₃ from rfl, show T 4 = T₄ from rfl, hpart, Finset.card_univ, Fintype.card_fin]
  let idx (r : Fin 21) : Fin 5 :=
    if r.1 < T₀.card then 0
    else if r.1 < T₀.card + T₁.card then 1
    else if r.1 < T₀.card + T₁.card + T₂.card then 2
    else if r.1 < T₀.card + T₁.card + T₂.card + T₃.card then 3
    else 4
  let off : Fin 5 → ℕ
    | 0 => 0
    | 1 => T₀.card
    | 2 => T₀.card + T₁.card
    | 3 => T₀.card + T₁.card + T₂.card
    | 4 => T₀.card + T₁.card + T₂.card + T₃.card
  have hlt_sub : ∀ r : Fin 21, off (idx r) ≤ r.1 ∧ r.1 - off (idx r) < (T (idx r)).card := by
    intro r
    dsimp only [idx]
    split_ifs <;> dsimp only [off, T] <;> omega
  let f : Fin 21 → Fin 21 := fun r ↦
    (T (idx r)).orderEmbOfFin rfl ⟨r.1 - off (idx r), (hlt_sub r).2⟩
  have hf_mem : ∀ r : Fin 21, f r ∈ T (idx r) := fun r ↦ Finset.orderEmbOfFin_mem _ _ _
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hidx : idx a = idx b := by
      by_contra hne
      exact Finset.disjoint_left.1 (hT_disj (idx a) (idx b) hne)
        (hf_mem a) (hab ▸ hf_mem b)
    have ha_le : off (idx a) ≤ a.1 := (hlt_sub a).1
    have hb_le : off (idx a) ≤ b.1 := hidx ▸ (hlt_sub b).1
    have hab' : (T (idx a)).orderEmbOfFin rfl ⟨a.1 - off (idx a), (hlt_sub a).2⟩ =
        (T (idx a)).orderEmbOfFin rfl ⟨b.1 - off (idx a), hidx ▸ (hlt_sub b).2⟩ := by
      simpa [f, hidx] using hab
    have heq := (T (idx a)).orderEmbOfFin rfl |>.injective hab'
    simp only [Fin.mk.injEq] at heq
    exact Fin.ext (by omega)
  have hc0 : countIn I₀ y = T₀.card := countIn_eq_card_filter I₀ y
  have hc1 : countIn I₁ y = T₁.card := countIn_eq_card_filter I₁ y
  have hc2 : countIn I₂ y = T₂.card := countIn_eq_card_filter I₂ y
  have hc3 : countIn I₃ y = T₃.card := countIn_eq_card_filter I₃ y
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, rfl⟩),
    fun r ↦ ?_⟩
  simp only [Equiv.ofBijective_apply, hc0, hc1, hc2, hc3]
  have hr := hf_mem r
  refine ⟨fun h0 ↦ ?_, fun h0 h1 ↦ ?_, fun h1 h2 ↦ ?_, fun h2 h3 ↦ ?_, fun h3 ↦ ?_⟩
  · have hidx : idx r = 0 := by dsimp only [idx]; split_ifs; rfl
    rw [hidx] at hr; exact (Finset.mem_filter.1 hr).2
  · have hidx : idx r = 1 := by dsimp only [idx]; split_ifs <;> first | rfl | (exfalso; omega)
    rw [hidx] at hr; exact (Finset.mem_filter.1 hr).2
  · have hidx : idx r = 2 := by dsimp only [idx]; split_ifs <;> first | rfl | (exfalso; omega)
    rw [hidx] at hr; exact (Finset.mem_filter.1 hr).2
  · have hidx : idx r = 3 := by dsimp only [idx]; split_ifs <;> first | rfl | (exfalso; omega)
    rw [hidx] at hr; exact (Finset.mem_filter.1 hr).2
  · have hidx : idx r = 4 := by dsimp only [idx]; split_ifs <;> first | rfl | (exfalso; omega)
    rw [hidx] at hr; exact (Finset.mem_filter.1 hr).2

/-- Explicit rigorous bounds `0.84 < p < 0.93` on the greedy cell-inequality satisfaction
probability after placing `170 / 1000` at `(3, 1)` (0-based `(2, 0)`). -/
theorem fig6After31_inequalitiesProb_bounds :
    84 / 100 < gridInequalitiesProb fig6After31 ∧
      gridInequalitiesProb fig6After31 < 93 / 100 := by
  classical
  let I₀ : Set ℝ := Ioo 0 ((130 : ℝ) / 1000)
  let I₁ : Set ℝ := Ioo ((130 : ℝ) / 1000) ((170 : ℝ) / 1000)
  let I₂ : Set ℝ := Ioo ((170 : ℝ) / 1000) ((573 : ℝ) / 1000)
  let I₃ : Set ℝ := Ioo ((573 : ℝ) / 1000) ((761 : ℝ) / 1000)
  let I₄ : Set ℝ := Ioo ((761 : ℝ) / 1000) 1
  let U : Set ℝ := I₀ ∪ I₁ ∪ I₂ ∪ I₃ ∪ I₄
  have hm0 : MeasurableSet I₀ := measurableSet_Ioo
  have hm1 : MeasurableSet I₁ := measurableSet_Ioo
  have hm2 : MeasurableSet I₂ := measurableSet_Ioo
  have hm3 : MeasurableSet I₃ := measurableSet_Ioo
  have hm4 : MeasurableSet I₄ := measurableSet_Ioo
  have hd01 : Disjoint I₀ I₁ := Set.Ioo_disjoint_Ioo.2 (by norm_num)
  have hd02 : Disjoint I₀ I₂ := Set.Ioo_disjoint_Ioo.2 (by norm_num)
  have hd03 : Disjoint I₀ I₃ := Set.Ioo_disjoint_Ioo.2 (by norm_num)
  have hd04 : Disjoint I₀ I₄ := Set.Ioo_disjoint_Ioo.2 (by norm_num)
  have hd12 : Disjoint I₁ I₂ := Set.Ioo_disjoint_Ioo.2 (by norm_num)
  have hd13 : Disjoint I₁ I₃ := Set.Ioo_disjoint_Ioo.2 (by norm_num)
  have hd14 : Disjoint I₁ I₄ := Set.Ioo_disjoint_Ioo.2 (by norm_num)
  have hd23 : Disjoint I₂ I₃ := Set.Ioo_disjoint_Ioo.2 (by norm_num)
  have hd24 : Disjoint I₂ I₄ := Set.Ioo_disjoint_Ioo.2 (by norm_num)
  have hd34 : Disjoint I₃ I₄ := Set.Ioo_disjoint_Ioo.2 (by norm_num)
  have hμ0 : (uniformMeasure 0 1).real I₀ = 130 / 1000 := by
    rw [uniformMeasure_real_Ioo (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hμ1 : (uniformMeasure 0 1).real I₁ = 40 / 1000 := by
    rw [uniformMeasure_real_Ioo (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hμ2 : (uniformMeasure 0 1).real I₂ = 403 / 1000 := by
    rw [uniformMeasure_real_Ioo (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hμ3 : (uniformMeasure 0 1).real I₃ = 188 / 1000 := by
    rw [uniformMeasure_real_Ioo (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hμ4 : (uniformMeasure 0 1).real I₄ = 239 / 1000 := by
    rw [uniformMeasure_real_Ioo (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hμU : (uniformMeasure 0 1).real U = 1 := by
    dsimp only [U]
    rw [measureReal_union
        (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left hd04 hd14) hd24) hd34)
        hm4,
      measureReal_union (Disjoint.union_left (Disjoint.union_left hd03 hd13) hd23) hm3,
      measureReal_union (Disjoint.union_left hd02 hd12) hm2,
      measureReal_union hd01 hm1, hμ0, hμ1, hμ2, hμ3, hμ4]
    norm_num
  have hμU_pi : (uniformPiMeasure 21).real (Set.univ.pi fun _ : Fin 21 ↦ U) = 1 := by
    rw [measureReal_def, uniformPiMeasure_pi, ENNReal.toReal_prod]
    simp only [← measureReal_def, hμU, Finset.prod_const_one]
  let e21 : Fin (remainingGridCount fig6After31) ≃ Fin 21 :=
    finCongr fig6After31_remainingGridCount
  let W : Set (Fin 21 → ℝ) := {y | gridInequalitiesSatisfied fig6After31 (y ∘ e21)}
  have hprob_eq : gridInequalitiesProb fig6After31 = (uniformPiMeasure 21).real W := by
    rw [gridInequalitiesProb_def]
    let Φ : (Fin (remainingGridCount fig6After31) → ℝ) ≃ᵐ (Fin 21 → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e21
    have hmp : MeasurePreserving Φ (uniformPiMeasure (remainingGridCount fig6After31))
        (uniformPiMeasure 21) := by
      simp only [uniformPiMeasure_def]
      exact measurePreserving_piCongrLeft (fun _ ↦ uniformMeasure 0 1) e21
    have hcomp : ∀ u : Fin (remainingGridCount fig6After31) → ℝ, Φ u ∘ e21 = u := fun u ↦ by
      ext t
      simpa [Φ] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) e21 u t
    have hpre : Φ ⁻¹' W = {y | gridInequalitiesSatisfied fig6After31 y} := by
      ext u; simp only [mem_preimage, mem_ofPred_eq, W, hcomp]
    have hWm : MeasurableSet W := by
      have hW_eq : W = Φ.symm ⁻¹' {y | gridInequalitiesSatisfied fig6After31 y} := by
        ext y; simp [← hpre]
      rw [hW_eq]
      exact (measurableSet_gridInequalitiesSatisfied fig6After31).preimage Φ.symm.measurable
    rw [← hpre, measureReal_def, hmp.measure_preimage hWm.nullMeasurableSet, ← measureReal_def]
  rw [hprob_eq]
  let E0 : Set (Fin 21 → ℝ) := {y | countIn I₀ y = 0}
  let E40 : Set (Fin 21 → ℝ) := {y | countIn I₄ y = 0}
  let E41 : Set (Fin 21 → ℝ) := {y | countIn I₄ y = 1}
  let E4 : Set (Fin 21 → ℝ) := E40 ∪ E41
  have hE0m : MeasurableSet E0 := (uniformPiMeasure_countIn_eq 21 0 hm0).1
  have hE40m : MeasurableSet E40 := (uniformPiMeasure_countIn_eq 21 0 hm4).1
  have hE41m : MeasurableSet E41 := (uniformPiMeasure_countIn_eq 21 1 hm4).1
  have hE4m : MeasurableSet E4 := hE40m.union hE41m
  have hE4_disj : Disjoint E40 E41 := by
    rw [Set.disjoint_left]; intro y h0 h1; exact absurd (h0.symm.trans h1) (by decide)
  have hP_E0 : (uniformPiMeasure 21).real E0 = (870 / 1000 : ℝ) ^ 21 := by
    rw [(uniformPiMeasure_countIn_eq 21 0 hm0).2, hμ0]; norm_num
  have hP_E4 : (uniformPiMeasure 21).real E4 =
      (761 / 1000 : ℝ) ^ 21 + 21 * (239 / 1000 : ℝ) * (761 / 1000 : ℝ) ^ 20 := by
    rw [measureReal_union hE4_disj hE41m, (uniformPiMeasure_countIn_eq 21 0 hm4).2,
      (uniformPiMeasure_countIn_eq 21 1 hm4).2, hμ4]
    norm_num
  have hP_E0_inter_E4 : (uniformPiMeasure 21).real (E0 ∩ E4) =
      (631 / 1000 : ℝ) ^ 21 + 21 * (239 / 1000 : ℝ) * (631 / 1000 : ℝ) ^ 20 := by
    have hsplit : E0 ∩ E4 = (E0 ∩ E40) ∪ (E0 ∩ E41) := by ext y; simp [E4, and_or_left]
    have hdisj : Disjoint (E0 ∩ E40) (E0 ∩ E41) :=
      hE4_disj.mono inter_subset_right inter_subset_right
    have hz0 : E0 ∩ E40 = {y : Fin 21 → ℝ | (∀ t, y t ∉ I₀) ∧ countIn I₄ y = 0} := by
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq, E0, E40, countIn_eq_card_filter,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
    have hz1 : E0 ∩ E41 = {y : Fin 21 → ℝ | (∀ t, y t ∉ I₀) ∧ countIn I₄ y = 1} := by
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq, E0, E41, countIn_eq_card_filter,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
    have hm_z1 : MeasurableSet (E0 ∩ E41) := by
      rw [hz1]; exact (uniformPiMeasure_countIn_disjoint_zero_eq 21 1 hm0 hm4 hd04).1
    rw [hsplit, measureReal_union hdisj hm_z1, hz0, hz1,
      (uniformPiMeasure_countIn_disjoint_zero_eq 21 0 hm0 hm4 hd04).2,
      (uniformPiMeasure_countIn_disjoint_zero_eq 21 1 hm0 hm4 hd04).2, hμ0, hμ4]
    norm_num
  let G0 : Set (Fin 21 → ℝ) := {y | 1 ≤ countIn I₀ y ∧ 2 ≤ countIn I₄ y}
  have hG0_compl : G0 = (E0 ∪ E4)ᶜ := by
    ext y
    simp only [G0, E0, E4, E40, E41, mem_compl_iff, mem_union, mem_ofPred_eq]
    omega
  have hP_G0 : (uniformPiMeasure 21).real G0 =
      1 - (870 / 1000 : ℝ) ^ 21 -
        ((761 / 1000 : ℝ) ^ 21 + 21 * (239 / 1000 : ℝ) * (761 / 1000 : ℝ) ^ 20) +
        ((631 / 1000 : ℝ) ^ 21 + 21 * (239 / 1000 : ℝ) * (631 / 1000 : ℝ) ^ 20) := by
    rw [hG0_compl, measureReal_compl (hE0m.union hE4m), measureReal_def, measure_univ,
      ENNReal.toReal_one]
    have hIE := measureReal_union_add_inter (μ := uniformPiMeasure 21) (s := E0) (t := E4) hE4m
    linarith [hIE, hP_E0, hP_E4, hP_E0_inter_E4]
  have hW_sub : W ⊆ G0 := by
    intro y ⟨e, he⟩
    let c₀ : emptyGridCells fig6After31 := ⟨(0, 0), by rw [emptyGridCells_fig6After31]; decide⟩
    let c₄₁ : emptyGridCells fig6After31 := ⟨(3, 4), by rw [emptyGridCells_fig6After31]; decide⟩
    let c₄₂ : emptyGridCells fig6After31 := ⟨(4, 4), by rw [emptyGridCells_fig6After31]; decide⟩
    let t₀ := e21 (e.symm c₀)
    let t₄₁ := e21 (e.symm c₄₁)
    let t₄₂ := e21 (e.symm c₄₂)
    have hy₀ : y t₀ ∈ I₀ := by
      have h := he (e.symm c₀)
      simpa [t₀, c₀, fig6After31_gridCellLower_eq, fig6After31_gridCellUpper_eq, I₀] using h
    have hy₄₁ : y t₄₁ ∈ I₄ := by
      have h := he (e.symm c₄₁)
      simpa [t₄₁, c₄₁, fig6After31_gridCellLower_eq, fig6After31_gridCellUpper_eq, I₄] using h
    have hy₄₂ : y t₄₂ ∈ I₄ := by
      have h := he (e.symm c₄₂)
      simpa [t₄₂, c₄₂, fig6After31_gridCellLower_eq, fig6After31_gridCellUpper_eq, I₄] using h
    have hne : t₄₁ ≠ t₄₂ := by
      intro heq
      have h1 := e21.injective heq
      have h2 := e.symm.injective h1
      exact absurd (congrArg Subtype.val h2) (by decide)
    refine ⟨?_, ?_⟩
    · rw [countIn_eq_card_filter, Finset.one_le_card]
      exact ⟨t₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy₀⟩⟩
    · rw [countIn_eq_card_filter]
      have hsub : ({t₄₁, t₄₂} : Finset (Fin 21)) ⊆
          Finset.univ.filter fun t : Fin 21 ↦ y t ∈ I₄ := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ‹_›⟩
      calc 2 = ({t₄₁, t₄₂} : Finset (Fin 21)).card := (Finset.card_pair hne).symm
        _ ≤ (Finset.univ.filter fun t : Fin 21 ↦ y t ∈ I₄).card := Finset.card_le_card hsub
  have hub : (uniformPiMeasure 21).real W < 93 / 100 := by
    have hle : (uniformPiMeasure 21).real W ≤ (uniformPiMeasure 21).real G0 :=
      measureReal_mono hW_sub
    rw [hP_G0] at hle
    linarith [show 1 - (870 / 1000 : ℝ) ^ 21 -
        ((761 / 1000 : ℝ) ^ 21 + 21 * (239 / 1000 : ℝ) * (761 / 1000 : ℝ) ^ 20) +
        ((631 / 1000 : ℝ) ^ 21 + 21 * (239 / 1000 : ℝ) * (631 / 1000 : ℝ) ^ 20) < 93 / 100 by
      norm_num]
  let B1 : Set (Fin 21 → ℝ) := {y | 6 ≤ countIn I₀ y}
  let B2 : Set (Fin 21 → ℝ) := {y | 9 ≤ countIn (I₀ ∪ I₁) y}
  let B3 : Set (Fin 21 → ℝ) := {y | 11 ≤ countIn I₄ y}
  let B4 : Set (Fin 21 → ℝ) := {y | 14 ≤ countIn (I₃ ∪ I₄) y}
  let Uall : Set (Fin 21 → ℝ) := Set.univ.pi fun _ : Fin 21 ↦ U
  let G : Set (Fin 21 → ℝ) := G0 ∩ Uall
  have hPG : (uniformPiMeasure 21).real G = (uniformPiMeasure 21).real G0 := by
    have hU_compl : (uniformPiMeasure 21).real Uallᶜ = 0 := by
      rw [measureReal_compl (MeasurableSet.univ_pi fun _ ↦
        (((hm0.union hm1).union hm2).union hm3).union hm4), hμU_pi,
        measureReal_def, measure_univ, ENNReal.toReal_one, sub_self]
    have hG_diff : G0 \ G ⊆ Uallᶜ := fun y ⟨_, hnG⟩ hyU ↦ hnG ⟨‹_›, hyU⟩
    have hG_sub : G ⊆ G0 := inter_subset_left
    have hdiff0 : (uniformPiMeasure 21).real (G0 \ G) = 0 :=
      le_antisymm ((measureReal_mono hG_diff).trans_eq hU_compl) measureReal_nonneg
    have hmG0 : MeasurableSet G0 := by
      rw [hG0_compl]; exact (hE0m.union hE4m).compl
    have hmG : MeasurableSet G := hmG0.inter
      (MeasurableSet.univ_pi fun _ ↦ (((hm0.union hm1).union hm2).union hm3).union hm4)
    have hadd := measureReal_sdiff_add_inter (μ := uniformPiMeasure 21) (s := G0) (t := G) hmG
    rw [inter_eq_right.2 hG_sub, hdiff0, zero_add] at hadd
    exact hadd
  have hG_sub : G ⊆ W ∪ B1 ∪ B2 ∪ B3 ∪ B4 := by
    intro y ⟨⟨hc0_lo, hc4_lo⟩, hyU_mem⟩
    by_cases h1 : y ∈ B1; · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
    by_cases h2 : y ∈ B2; · exact Or.inl (Or.inl (Or.inr h2))
    by_cases h3 : y ∈ B3; · exact Or.inl (Or.inr h3)
    by_cases h4 : y ∈ B4; · exact Or.inr h4
    left; left; left; left
    have hc0_hi : countIn I₀ y ≤ 5 := by
      have : countIn I₀ y < 6 := by simpa [B1] using h1
      omega
    have hc01_hi : countIn I₀ y + countIn I₁ y ≤ 8 := by
      have : countIn (I₀ ∪ I₁) y < 9 := by simpa [B2] using h2
      rw [countIn_union_of_disjoint hd01] at this; omega
    have hc4_hi : countIn I₄ y ≤ 10 := by
      have : countIn I₄ y < 11 := by simpa [B3] using h3
      omega
    have hc34_hi : countIn I₃ y + countIn I₄ y ≤ 13 := by
      have : countIn (I₃ ∪ I₄) y < 14 := by simpa [B4] using h4
      rw [countIn_union_of_disjoint hd34] at this; omega
    have hyU : ∀ t, y t ∈ U := fun t ↦ hyU_mem t trivial
    have hsum_counts :
        countIn I₀ y + countIn I₁ y + countIn I₂ y + countIn I₃ y + countIn I₄ y = 21 := by
      rw [← countIn_union_of_disjoint hd01,
        ← countIn_union_of_disjoint (Disjoint.union_left hd02 hd12),
        ← countIn_union_of_disjoint (Disjoint.union_left (Disjoint.union_left hd03 hd13) hd23),
        ← countIn_union_of_disjoint (Disjoint.union_left (Disjoint.union_left
          (Disjoint.union_left hd04 hd14) hd24) hd34)]
      rw [countIn_eq_card_filter, Finset.filter_true_of_mem (fun t _ ↦ hyU t),
        Finset.card_univ, Fintype.card_fin]
    obtain ⟨σ, hσ⟩ := fig6_bucket_equiv hd01 hd02 hd03 hd04 hd12 hd13 hd14 hd23 hd24 hd34 hyU
    let eCell : Fin 21 ≃ emptyGridCells fig6After31 :=
      Equiv.ofBijective (fun r ↦ ⟨fig6EmptySeq r,
        emptyGridCells_fig6After31 ▸ fig6EmptySeq_mem r⟩)
        ((Fintype.bijective_iff_injective_and_card _).2
          ⟨fun a b h ↦ fig6EmptySeq_inj (congrArg Subtype.val h),
           by rw [Fintype.card_fin, Fintype.card_coe, ← remainingGridCount_def,
                fig6After31_remainingGridCount]⟩)
    let e : Fin (remainingGridCount fig6After31) ≃ emptyGridCells fig6After31 :=
      e21.trans (σ.symm.trans eCell)
    refine ⟨e, fun t ↦ ?_⟩
    let r : Fin 21 := σ.symm (e21 t)
    have ht_eq : y (σ r) = (y ∘ e21) t := by
      simp only [Function.comp_apply, r, Equiv.apply_symm_apply]
    have hcell_eq : (e t).1 = fig6EmptySeq r := rfl
    rw [← ht_eq, hcell_eq]
    have hbuck := hσ r
    have hcell := fig6EmptySeq_bounds r
    by_cases hr0 : r.1 = 0
    · obtain ⟨hl, hu⟩ := hcell.1 hr0
      rw [hl, hu]; exact hbuck.1 (by omega)
    · by_cases hr5 : r.1 < 5
      · obtain ⟨hl, hu⟩ := hcell.2.1 (by omega) hr5
        rw [hl, hu]
        by_cases h0 : r.1 < countIn I₀ y
        · have hy := hbuck.1 h0; exact ⟨hy.1, hy.2.trans (by norm_num)⟩
        · by_cases h1' : r.1 < countIn I₀ y + countIn I₁ y
          · have hy := hbuck.2.1 (by omega) h1'
            exact ⟨(by norm_num : (0 : ℝ) < 130 / 1000).trans hy.1, hy.2.trans (by norm_num)⟩
          · have hy := hbuck.2.2.1 (by omega) (by omega)
            exact ⟨(by norm_num : (0 : ℝ) < 170 / 1000).trans hy.1, hy.2⟩
      · by_cases hr8 : r.1 < 8
        · obtain ⟨hl, hu⟩ := hcell.2.2.1 (by omega) hr8
          rw [hl, hu]
          by_cases h1' : r.1 < countIn I₀ y + countIn I₁ y
          · have hy := hbuck.2.1 (by omega) h1'
            exact ⟨hy.1, hy.2.trans (by norm_num)⟩
          · have hy := hbuck.2.2.1 (by omega) (by omega)
            exact ⟨(by norm_num : (130 : ℝ) / 1000 < 170 / 1000).trans hy.1, hy.2⟩
        · by_cases hr11 : r.1 < 11
          · obtain ⟨hl, hu⟩ := hcell.2.2.2.1 (by omega) hr11
            rw [hl, hu]
            by_cases h2' : r.1 < countIn I₀ y + countIn I₁ y + countIn I₂ y
            · have hy := hbuck.2.2.1 (by omega) h2'
              exact ⟨hy.1, hy.2.trans (by norm_num)⟩
            · have hy := hbuck.2.2.2.1 (by omega) (by omega)
              exact ⟨(by norm_num : (170 : ℝ) / 1000 < 573 / 1000).trans hy.1, hy.2⟩
          · by_cases hr19 : r.1 < 19
            · obtain ⟨hl, hu⟩ := hcell.2.2.2.2.1 (by omega) hr19
              rw [hl, hu]
              by_cases h2' : r.1 < countIn I₀ y + countIn I₁ y + countIn I₂ y
              · have hy := hbuck.2.2.1 (by omega) h2'
                exact ⟨hy.1, hy.2.trans (by norm_num)⟩
              · by_cases h3' : r.1 < countIn I₀ y + countIn I₁ y + countIn I₂ y + countIn I₃ y
                · have hy := hbuck.2.2.2.1 (by omega) h3'
                  exact ⟨(by norm_num : (170 : ℝ) / 1000 < 573 / 1000).trans hy.1,
                    hy.2.trans (by norm_num)⟩
                · have hy := hbuck.2.2.2.2 (by omega)
                  exact ⟨(by norm_num : (170 : ℝ) / 1000 < 761 / 1000).trans hy.1, hy.2⟩
            · obtain ⟨hl, hu⟩ := hcell.2.2.2.2.2 (by omega)
              rw [hl, hu]; exact hbuck.2.2.2.2 (by omega)
  have hunion_le : (uniformPiMeasure 21).real G ≤
      (uniformPiMeasure 21).real W + (uniformPiMeasure 21).real B1 +
      (uniformPiMeasure 21).real B2 + (uniformPiMeasure 21).real B3 +
      (uniformPiMeasure 21).real B4 := by
    calc (uniformPiMeasure 21).real G
        ≤ (uniformPiMeasure 21).real (W ∪ B1 ∪ B2 ∪ B3 ∪ B4) := measureReal_mono hG_sub
      _ ≤ (uniformPiMeasure 21).real (W ∪ B1 ∪ B2 ∪ B3) + (uniformPiMeasure 21).real B4 :=
          measureReal_union_le _ _
      _ ≤ (uniformPiMeasure 21).real (W ∪ B1 ∪ B2) + (uniformPiMeasure 21).real B3 +
          (uniformPiMeasure 21).real B4 := by
          linarith [measureReal_union_le (μ := uniformPiMeasure 21) (W ∪ B1 ∪ B2) B3]
      _ ≤ (uniformPiMeasure 21).real (W ∪ B1) + (uniformPiMeasure 21).real B2 +
          (uniformPiMeasure 21).real B3 + (uniformPiMeasure 21).real B4 := by
          linarith [measureReal_union_le (μ := uniformPiMeasure 21) (W ∪ B1) B2]
      _ ≤ _ := by linarith [measureReal_union_le (μ := uniformPiMeasure 21) W B1]
  have hμ01 : (uniformMeasure 0 1).real (I₀ ∪ I₁) = 170 / 1000 := by
    rw [measureReal_union hd01 hm1, hμ0, hμ1]; norm_num
  have hμ34 : (uniformMeasure 0 1).real (I₃ ∪ I₄) = 427 / 1000 := by
    rw [measureReal_union hd34 hm4, hμ3, hμ4]; norm_num
  have hPB1 : (uniformPiMeasure 21).real B1 = 1 - ∑ k ∈ Finset.range 6,
      (Nat.choose 21 k : ℝ) * (130 / 1000 : ℝ) ^ k * (1 - 130 / 1000 : ℝ) ^ (21 - k) := by
    rw [(uniformPiMeasure_countIn_ge_eq_sub 21 6 hm0).2, hμ0]
  have hPB2 : (uniformPiMeasure 21).real B2 = 1 - ∑ k ∈ Finset.range 9,
      (Nat.choose 21 k : ℝ) * (170 / 1000 : ℝ) ^ k * (1 - 170 / 1000 : ℝ) ^ (21 - k) := by
    rw [(uniformPiMeasure_countIn_ge_eq_sub 21 9 (hm0.union hm1)).2, hμ01]
  have hPB3 : (uniformPiMeasure 21).real B3 = 1 - ∑ k ∈ Finset.range 11,
      (Nat.choose 21 k : ℝ) * (239 / 1000 : ℝ) ^ k * (1 - 239 / 1000 : ℝ) ^ (21 - k) := by
    rw [(uniformPiMeasure_countIn_ge_eq_sub 21 11 hm4).2, hμ4]
  have hPB4 : (uniformPiMeasure 21).real B4 = ∑ k ∈ Finset.Ico 14 22,
      (Nat.choose 21 k : ℝ) * (427 / 1000 : ℝ) ^ k * (1 - 427 / 1000 : ℝ) ^ (21 - k) := by
    rw [uniformPiMeasure_countIn_ge_eq_sum_Ico 21 14 (hm3.union hm4), hμ34]
  have hIco : (Finset.Ico 14 22 : Finset ℕ) = {14, 15, 16, 17, 18, 19, 20, 21} := by decide
  have hnum : (84 : ℝ) / 100 <
      (1 - (870 / 1000 : ℝ) ^ 21 -
        ((761 / 1000 : ℝ) ^ 21 + 21 * (239 / 1000 : ℝ) * (761 / 1000 : ℝ) ^ 20) +
        ((631 / 1000 : ℝ) ^ 21 + 21 * (239 / 1000 : ℝ) * (631 / 1000 : ℝ) ^ 20)) -
      (1 - ∑ k ∈ Finset.range 6,
        (Nat.choose 21 k : ℝ) * (130 / 1000 : ℝ) ^ k * (1 - 130 / 1000 : ℝ) ^ (21 - k)) -
      (1 - ∑ k ∈ Finset.range 9,
        (Nat.choose 21 k : ℝ) * (170 / 1000 : ℝ) ^ k * (1 - 170 / 1000 : ℝ) ^ (21 - k)) -
      (1 - ∑ k ∈ Finset.range 11,
        (Nat.choose 21 k : ℝ) * (239 / 1000 : ℝ) ^ k * (1 - 239 / 1000 : ℝ) ^ (21 - k)) -
      (∑ k ∈ Finset.Ico 14 22,
        (Nat.choose 21 k : ℝ) * (427 / 1000 : ℝ) ^ k * (1 - 427 / 1000 : ℝ) ^ (21 - k)) := by
    rw [hIco]
    norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero]
  refine ⟨?_, hub⟩
  linarith [hunion_le, hPG, hP_G0, hPB1, hPB2, hPB3, hPB4, hnum]

end Papers.arxiv_2311_16084
