module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Vishwas Kalani, Meghana M.
   Reddy, Wouter Meulemans, Bettina Speckmann, Miloš Stojaković, "Optimizing Symbol Visibility
   through Displacement", arXiv:2310.01147, https://arxiv.org/abs/2310.01147, DOI:
   https://doi.org/10.1016/j.amc.2025.129529. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01147.Defs

import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Visibility Length API, Symmetries, and Sublayout Monotonicity

This module proves the core geometric and measure-theoretic API for `visibleLeftLen`,
`visibleRightLen`, `visibleBottomLen`, `visibleTopLen`, `visiblePerimeter`, and `gap`
on top of the definitions in `Papers.arxiv_2310_01147.Defs`.

## Main results

- `volume_real_eq_max_sub_of_Ioo_subset_Icc`: sandwich characterization reducing 1D visible
  boundary sets to closed-form interval lengths.
- Side-length upper and lower bounds (`visibleLeftLen_le_sub_of_above`,
  `visibleTopLen_le_sub_of_left`, `le_visibleLeftLen_of_Ioo`, etc.).
- `Layout.visPerim_le_two_of_bracketed_ul_dr` and `Layout.visPerim_le_two_of_bracketed_dl_ur`:
  local bracketing lemmas powering Proposition 1, Lemma 6, and Lemma 7.
- `Layout.reflectX`, `StripInstance.reflectY`, `Layout.reflectY`: horizontal and vertical
  reflections preserving visible perimeter, gaps, and uniform spacing.
- `Layout.restrict`: sublayout restriction preserving monotonicity of visible perimeter and gap.
- `Layout.squareGap_properStaircaseUpRight`: exact gap formula for proper up-right staircases.
-/

public section

namespace Papers.arxiv_2310_01147

open MeasureTheory Set

section Helpers

/-- Sandwich lemma: if a set `V ⊆ ℝ` satisfies `Ioo lo hi ⊆ V ⊆ Icc lo hi`, then its real
Lebesgue measure equals `max (hi - lo) 0`. -/
theorem volume_real_eq_max_sub_of_Ioo_subset_Icc {lo hi : ℝ} {V : Set ℝ}
    (hlo : Ioo lo hi ⊆ V) (hhi : V ⊆ Icc lo hi) :
    volume.real V = max (hi - lo) 0 := by
  have h1 : volume (Ioo lo hi) ≤ volume V := measure_mono hlo
  have h2 : volume V ≤ volume (Icc lo hi) := measure_mono hhi
  rw [Real.volume_Ioo] at h1
  rw [Real.volume_Icc] at h2
  have heq : volume V = ENNReal.ofReal (hi - lo) := le_antisymm h2 h1
  simp [Measure.real, heq, ENNReal.toReal_ofReal']

/-- Upper bound via `Icc` containment: if `V ⊆ Icc lo hi`, then
`volume.real V ≤ max (hi - lo) 0`. -/
theorem volume_real_le_max_sub_of_subset_Icc {lo hi : ℝ} {V : Set ℝ}
    (hV : V ⊆ Icc lo hi) : volume.real V ≤ max (hi - lo) 0 := by
  have hfin : volume (Icc lo hi) ≠ ⊤ := by rw [Real.volume_Icc]; simp
  calc volume.real V = (volume V).toReal := rfl
    _ ≤ (volume (Icc lo hi)).toReal := ENNReal.toReal_mono hfin (measure_mono hV)
    _ = max (hi - lo) 0 := Real.volume_real_Icc

/-- Lower bound via `Ioo` containment: if `Ioo lo hi ⊆ V` and `V ⊆ Icc a b`, then
`max (hi - lo) 0 ≤ volume.real V`. -/
theorem max_sub_le_volume_real_of_Ioo_subset {lo hi a b : ℝ} {V : Set ℝ}
    (hlo : Ioo lo hi ⊆ V) (hbdd : V ⊆ Icc a b) :
    max (hi - lo) 0 ≤ volume.real V := by
  have hfin : volume V ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; simp) (measure_mono hbdd)
  calc max (hi - lo) 0 = (volume (Ioo lo hi)).toReal := Real.volume_real_Ioo.symm
    _ ≤ (volume V).toReal := ENNReal.toReal_mono hfin (measure_mono hlo)

end Helpers

namespace StripInstance

variable {n : ℕ} (inst : StripInstance n)

/-- Distinct indices have distinct `y`-coordinates. -/
theorem y_ne_of_ne {i j : Fin n} (hij : i ≠ j) : inst.y i ≠ inst.y j :=
  inst.hy_strictMono.injective.ne hij

/-- `y i < y j` iff `i < j`. -/
theorem y_lt_iff {i j : Fin n} : inst.y i < inst.y j ↔ i < j :=
  inst.hy_strictMono.lt_iff_lt

/-- `y i ≤ y j` iff `i ≤ j`. -/
theorem y_le_iff {i j : Fin n} : inst.y i ≤ inst.y j ↔ i ≤ j :=
  inst.hy_strictMono.le_iff_le

/-- In a uniformly spaced instance, `y j - y i = ((j : ℝ) - (i : ℝ)) / k`. -/
theorem IsUniformSpacing.y_sub_eq {inst : StripInstance n} {k : ℝ}
    (hu : inst.IsUniformSpacing k) (i j : Fin n) :
    inst.y j - inst.y i = ((j.1 : ℝ) - (i.1 : ℝ)) / k := by
  have hu' := inst.isUniformSpacing_iff.mp hu
  have step : ∀ m (hm : m < n),
      inst.y ⟨m, hm⟩ = inst.y ⟨0, Nat.zero_lt_of_lt hm⟩ + (m : ℝ) / k := by
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
      intro hm
      have hm' : m < n := Nat.lt_of_succ_lt hm
      have h1 := hu'.2 ⟨m, hm'⟩ hm
      have h2 := ih hm'
      push_cast
      linarith [add_div (m : ℝ) 1 k]
  have hi := step i.1 i.2
  have hj := step j.1 j.2
  have hsub : ((j.1 : ℝ) - (i.1 : ℝ)) / k = (j.1 : ℝ) / k - (i.1 : ℝ) / k := sub_div _ _ _
  linarith

/-- Uniformly spaced coordinates grow linearly from `y 0`. -/
theorem IsUniformSpacing.y_eq_add {inst : StripInstance n} {k : ℝ}
    (hu : inst.IsUniformSpacing k) (hn : 0 < n) (i : Fin n) :
    inst.y i = inst.y (⟨0, hn⟩ : Fin n) + (i.1 : ℝ) / k := by
  have h := hu.y_sub_eq (⟨0, hn⟩ : Fin n) i
  simp only [Nat.cast_zero, sub_zero] at h
  linarith

/-- Vertical reflection `y ↦ h - y` of a `StripInstance n`, reversing indices via `Fin.rev`. -/
noncomputable def reflectY : StripInstance n where
  w := inst.w
  h := inst.h
  y i := inst.h - inst.y i.rev
  hw_gt := inst.hw_gt
  hw_le := inst.hw_le
  hh_gt := inst.hh_gt
  hy_strictMono := fun a b hab ↦ by
    have hrev : b.rev < a.rev := Fin.rev_lt_rev.mpr hab
    linarith [inst.hy_strictMono hrev]
  hy_lo i := by linarith [inst.hy_hi i.rev]
  hy_hi i := by linarith [inst.hy_lo i.rev]

/-- `reflectY` preserves strip width `w`. -/
theorem reflectY_w : inst.reflectY.w = inst.w := by rfl

/-- `reflectY` maps `y i` to `h - y i.rev`. -/
theorem reflectY_y (i : Fin n) : inst.reflectY.y i = inst.h - inst.y i.rev := by rfl

/-- Vertical reflection preserves uniform spacing. -/
theorem reflectY_isUniformSpacing {k : ℝ} (hu : inst.IsUniformSpacing k) :
    inst.reflectY.IsUniformSpacing k := by
  have hu' := inst.isUniformSpacing_iff.mp hu
  rw [inst.reflectY.isUniformSpacing_iff]
  refine ⟨hu'.1, fun i hi ↦ ?_⟩
  simp only [StripInstance.reflectY]
  have h1 : (⟨i.1 + 1, hi⟩ : Fin n).rev.1 + 1 < n := by
    simp only [Fin.rev, Fin.val_mk]
    omega
  have h2 : i.rev = ⟨(⟨i.1 + 1, hi⟩ : Fin n).rev.1 + 1, h1⟩ := by
    ext
    simp only [Fin.rev, Fin.val_mk]
    omega
  rw [h2]
  have hstep := hu'.2 (⟨i.1 + 1, hi⟩ : Fin n).rev h1
  linarith

end StripInstance

namespace Layout

variable {n : ℕ} {inst : StripInstance n}

/-- Any two centroids lie within horizontal distance `w - 1`. -/
theorem x_sub_le_w_sub_one (L : Layout inst) (i j : Fin n) : L.x i - L.x j ≤ inst.w - 1 := by
  linarith [L.hx_hi i, L.hx_lo j]

/-- Any two centroids lie within horizontal distance `1` (since `w ≤ 2`). -/
theorem x_sub_le_one (L : Layout inst) (i j : Fin n) : L.x i - L.x j ≤ 1 := by
  linarith [L.x_sub_le_w_sub_one i j, inst.hw_le]

/-- Absolute horizontal distance between any two centroids is at most `1`. -/
theorem abs_x_sub_le_one (L : Layout inst) (i j : Fin n) : |L.x i - L.x j| ≤ 1 :=
  abs_le.mpr ⟨by linarith [L.x_sub_le_one j i], L.x_sub_le_one i j⟩

/-- `behind` is irreflexive. -/
theorem behind_irrefl (L : Layout inst) (i : Fin n) : ¬ L.behind i i := by
  rw [L.behind_iff]
  exact lt_irrefl _

/-- `behind` is transitive. -/
theorem behind_trans (L : Layout inst) {i j k : Fin n} (h1 : L.behind i j) (h2 : L.behind j k) :
    L.behind i k := by
  rw [L.behind_iff] at h1 h2 ⊢
  exact lt_trans h1 h2

/-- `behind` is asymmetric. -/
theorem behind_asymm (L : Layout inst) {i j : Fin n} (h : L.behind i j) : ¬ L.behind j i := by
  rw [L.behind_iff] at h ⊢
  exact lt_asymm h

/-- Distinct squares are comparable in the stacking order. -/
theorem behind_or_behind_of_ne (L : Layout inst) {i j : Fin n} (hij : i ≠ j) :
    L.behind i j ∨ L.behind j i := by
  simp only [L.behind_iff]
  exact lt_or_gt_of_ne (L.rank.injective.ne hij)

/-- The bottom square is behind every other square. -/
theorem behind_bottom_of_ne (L : Layout inst) (hn : 0 < n) {i : Fin n} (hi : i ≠ L.bottom hn) :
    L.behind (L.bottom hn) i := by
  rw [L.behind_iff, L.rank_bottom hn]
  have hne : L.rank i ≠ ⟨0, hn⟩ := fun h ↦ hi ((L.eq_bottom_iff hn).mpr h)
  exact Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne))

/-- No square is in front of the top square. -/
theorem not_behind_top (L : Layout inst) (hn : 0 < n) (j : Fin n) : ¬ L.behind (L.top hn) j := by
  rw [L.behind_iff, L.rank_top hn, not_lt]
  exact Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (L.rank j).2)

/-- Every visible left-side set lies in its unit interval. -/
theorem visibleLeftSet_subset (L : Layout inst) (i : Fin n) :
    L.visibleLeftSet i ⊆ Icc (inst.y i - 1 / 2) (inst.y i + 1 / 2) :=
  fun _ ht ↦ let h := L.mem_visibleLeftSet_iff.mp ht; ⟨h.1, h.2.1⟩

/-- Every visible right-side set lies in its unit interval. -/
theorem visibleRightSet_subset (L : Layout inst) (i : Fin n) :
    L.visibleRightSet i ⊆ Icc (inst.y i - 1 / 2) (inst.y i + 1 / 2) :=
  fun _ ht ↦ let h := L.mem_visibleRightSet_iff.mp ht; ⟨h.1, h.2.1⟩

/-- Every visible bottom-side set lies in its unit interval. -/
theorem visibleBottomSet_subset (L : Layout inst) (i : Fin n) :
    L.visibleBottomSet i ⊆ Icc (L.x i - 1 / 2) (L.x i + 1 / 2) :=
  fun _ ht ↦ let h := L.mem_visibleBottomSet_iff.mp ht; ⟨h.1, h.2.1⟩

/-- Every visible top-side set lies in its unit interval. -/
theorem visibleTopSet_subset (L : Layout inst) (i : Fin n) :
    L.visibleTopSet i ⊆ Icc (L.x i - 1 / 2) (L.x i + 1 / 2) :=
  fun _ ht ↦ let h := L.mem_visibleTopSet_iff.mp ht; ⟨h.1, h.2.1⟩

/-- Left visible length is nonnegative. -/
theorem visibleLeftLen_nonneg (L : Layout inst) (i : Fin n) : 0 ≤ L.visibleLeftLen i := by
  rw [L.visibleLeftLen_eq_volume]; exact ENNReal.toReal_nonneg

/-- Right visible length is nonnegative. -/
theorem visibleRightLen_nonneg (L : Layout inst) (i : Fin n) : 0 ≤ L.visibleRightLen i := by
  rw [L.visibleRightLen_eq_volume]; exact ENNReal.toReal_nonneg

/-- Bottom visible length is nonnegative. -/
theorem visibleBottomLen_nonneg (L : Layout inst) (i : Fin n) : 0 ≤ L.visibleBottomLen i := by
  rw [L.visibleBottomLen_eq_volume]; exact ENNReal.toReal_nonneg

/-- Top visible length is nonnegative. -/
theorem visibleTopLen_nonneg (L : Layout inst) (i : Fin n) : 0 ≤ L.visibleTopLen i := by
  rw [L.visibleTopLen_eq_volume]; exact ENNReal.toReal_nonneg

/-- Left visible length is at most `1`. -/
theorem visibleLeftLen_le_one (L : Layout inst) (i : Fin n) : L.visibleLeftLen i ≤ 1 := by
  rw [L.visibleLeftLen_eq_volume]
  have h := volume_real_le_max_sub_of_subset_Icc (L.visibleLeftSet_subset i)
  have hsub : (inst.y i + 1 / 2) - (inst.y i - 1 / 2) = 1 := by ring
  rw [hsub, max_eq_left zero_le_one] at h
  exact h

/-- Right visible length is at most `1`. -/
theorem visibleRightLen_le_one (L : Layout inst) (i : Fin n) : L.visibleRightLen i ≤ 1 := by
  rw [L.visibleRightLen_eq_volume]
  have h := volume_real_le_max_sub_of_subset_Icc (L.visibleRightSet_subset i)
  have hsub : (inst.y i + 1 / 2) - (inst.y i - 1 / 2) = 1 := by ring
  rw [hsub, max_eq_left zero_le_one] at h
  exact h

/-- Bottom visible length is at most `1`. -/
theorem visibleBottomLen_le_one (L : Layout inst) (i : Fin n) : L.visibleBottomLen i ≤ 1 := by
  rw [L.visibleBottomLen_eq_volume]
  have h := volume_real_le_max_sub_of_subset_Icc (L.visibleBottomSet_subset i)
  have hsub : (L.x i + 1 / 2) - (L.x i - 1 / 2) = 1 := by ring
  rw [hsub, max_eq_left zero_le_one] at h
  exact h

/-- Top visible length is at most `1`. -/
theorem visibleTopLen_le_one (L : Layout inst) (i : Fin n) : L.visibleTopLen i ≤ 1 := by
  rw [L.visibleTopLen_eq_volume]
  have h := volume_real_le_max_sub_of_subset_Icc (L.visibleTopSet_subset i)
  have hsub : (L.x i + 1 / 2) - (L.x i - 1 / 2) = 1 := by ring
  rw [hsub, max_eq_left zero_le_one] at h
  exact h

/-- Every square has visible perimeter at most `4`. -/
theorem visiblePerimeter_le_four (L : Layout inst) (i : Fin n) : L.visiblePerimeter i ≤ 4 := by
  rw [L.visiblePerimeter_eq_sum]
  linarith [L.visibleLeftLen_le_one i, L.visibleRightLen_le_one i,
    L.visibleBottomLen_le_one i, L.visibleTopLen_le_one i]

/-- Every square has gap at most `2`. -/
theorem squareGap_le_two (L : Layout inst) (i : Fin n) : L.squareGap i ≤ 2 := by
  rw [L.squareGap_eq_sub]
  linarith [L.visiblePerimeter_le_four i]

/-- Every layout has gap at most `2`. -/
theorem gap_le_two (L : Layout inst) (hn : 0 < n) : L.gap hn ≤ 2 :=
  le_trans (L.gap_le hn ⟨0, hn⟩) (L.squareGap_le_two ⟨0, hn⟩)

/-- A completely covered left side has visible length `0`. -/
theorem visibleLeftLen_eq_zero_of_covered (L : Layout inst) {i : Fin n}
    (h : L.leftSideCovered i) : L.visibleLeftLen i = 0 := by
  rw [L.visibleLeftLen_eq_volume, L.leftSideCovered_iff.mp h]
  simp [Measure.real]

/-- A completely covered right side has visible length `0`. -/
theorem visibleRightLen_eq_zero_of_covered (L : Layout inst) {i : Fin n}
    (h : L.rightSideCovered i) : L.visibleRightLen i = 0 := by
  rw [L.visibleRightLen_eq_volume, L.rightSideCovered_iff.mp h]
  simp [Measure.real]

section SideBounds

/-! ### Explicit upper and lower bounds on each visible side length -/

private theorem volume_real_le_sub_of_upper {s : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hlo : ∀ t ∈ s, a ≤ t) (hhi : ∀ t ∈ s, b < t → False) :
    MeasureTheory.volume.real s ≤ b - a := by
  have hsub : s ⊆ Icc a b := fun t ht ↦ ⟨hlo t ht, not_lt.mp (hhi t ht)⟩
  have h := volume_real_le_max_sub_of_subset_Icc hsub
  rwa [max_eq_left (sub_nonneg.mpr hab)] at h

private theorem volume_real_le_sub_of_lower {s : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hlo : ∀ t ∈ s, t < a → False) (hhi : ∀ t ∈ s, t ≤ b) :
    MeasureTheory.volume.real s ≤ b - a := by
  have hsub : s ⊆ Icc a b := fun t ht ↦ ⟨not_lt.mp (hlo t ht), hhi t ht⟩
  have h := volume_real_le_max_sub_of_subset_Icc hsub
  rwa [max_eq_left (sub_nonneg.mpr hab)] at h

/-- Upper bound on `visibleLeftLen i` from a square `j` in front, to the left, and above `i`. -/
theorem visibleLeftLen_le_sub_of_above (L : Layout inst) {i j : Fin n}
    (hb : L.behind i j) (hx : L.x j ≤ L.x i) (hy : inst.y i < inst.y j) :
    L.visibleLeftLen i ≤ inst.y j - inst.y i := by
  rw [L.visibleLeftLen_eq_volume]
  refine (volume_real_le_sub_of_upper (a := inst.y i - 1 / 2) (b := inst.y j - 1 / 2)
    (by linarith) (fun t ht ↦ (L.mem_visibleLeftSet_iff.mp ht).1)
    fun t ht hgt ↦ ?_).trans_eq (by ring)
  have ht' := L.mem_visibleLeftSet_iff.mp ht
  exact ht'.2.2 j hb (L.mem_square_iff.mpr
    ⟨by linarith, by linarith [L.x_sub_le_one i j], le_of_lt hgt, by linarith [ht'.2.1]⟩)

/-- Upper bound on `visibleLeftLen i` from a square `j` in front, to the left, and below `i`. -/
theorem visibleLeftLen_le_sub_of_below (L : Layout inst) {i j : Fin n}
    (hb : L.behind i j) (hx : L.x j ≤ L.x i) (hy : inst.y j < inst.y i) :
    L.visibleLeftLen i ≤ inst.y i - inst.y j := by
  rw [L.visibleLeftLen_eq_volume]
  refine (volume_real_le_sub_of_lower (a := inst.y j + 1 / 2) (b := inst.y i + 1 / 2)
    (by linarith) (fun t ht hlt ↦ ?_)
    fun t ht ↦ (L.mem_visibleLeftSet_iff.mp ht).2.1).trans_eq (by ring)
  have ht' := L.mem_visibleLeftSet_iff.mp ht
  exact ht'.2.2 j hb (L.mem_square_iff.mpr
    ⟨by linarith, by linarith [L.x_sub_le_one i j], by linarith [ht'.1], le_of_lt hlt⟩)

/-- If two squares `j₁` (below) and `j₂` (above) in front of `i` both lie weakly to the left
of `i` with `y j₂ - y j₁ ≤ 1`, then the entire left side of `i` is covered. -/
theorem leftSideCovered_of_pair (L : Layout inst) {i j₁ j₂ : Fin n}
    (hb₁ : L.behind i j₁) (hb₂ : L.behind i j₂)
    (hx₁ : L.x j₁ ≤ L.x i) (hx₂ : L.x j₂ ≤ L.x i)
    (hy₁ : inst.y j₁ < inst.y i) (hy₂ : inst.y i < inst.y j₂)
    (hspan : inst.y j₂ - inst.y j₁ ≤ 1) : L.leftSideCovered i := by
  rw [L.leftSideCovered_iff, Set.eq_empty_iff_forall_notMem]
  intro t ht
  have ht' := L.mem_visibleLeftSet_iff.mp ht
  by_cases hle : t ≤ inst.y j₁ + 1 / 2
  · exact ht'.2.2 j₁ hb₁ (L.mem_square_iff.mpr
      ⟨by dsimp only; linarith, by dsimp only; linarith [L.x_sub_le_one i j₁],
       by dsimp only; linarith [ht'.1], by dsimp only; exact hle⟩)
  · exact ht'.2.2 j₂ hb₂ (L.mem_square_iff.mpr
      ⟨by dsimp only; linarith, by dsimp only; linarith [L.x_sub_le_one i j₂],
       by dsimp only; linarith, by dsimp only; linarith [ht'.2.1]⟩)

/-- Upper bound on `visibleRightLen i` from a square `j` in front, to the right, and above `i`. -/
theorem visibleRightLen_le_sub_of_above (L : Layout inst) {i j : Fin n}
    (hb : L.behind i j) (hx : L.x i ≤ L.x j) (hy : inst.y i < inst.y j) :
    L.visibleRightLen i ≤ inst.y j - inst.y i := by
  rw [L.visibleRightLen_eq_volume]
  refine (volume_real_le_sub_of_upper (a := inst.y i - 1 / 2) (b := inst.y j - 1 / 2)
    (by linarith) (fun t ht ↦ (L.mem_visibleRightSet_iff.mp ht).1)
    fun t ht hgt ↦ ?_).trans_eq (by ring)
  have ht' := L.mem_visibleRightSet_iff.mp ht
  exact ht'.2.2 j hb (L.mem_square_iff.mpr
    ⟨by linarith [L.x_sub_le_one j i], by linarith, le_of_lt hgt, by linarith [ht'.2.1]⟩)

/-- Upper bound on `visibleRightLen i` from a square `j` in front, to the right, and below `i`. -/
theorem visibleRightLen_le_sub_of_below (L : Layout inst) {i j : Fin n}
    (hb : L.behind i j) (hx : L.x i ≤ L.x j) (hy : inst.y j < inst.y i) :
    L.visibleRightLen i ≤ inst.y i - inst.y j := by
  rw [L.visibleRightLen_eq_volume]
  refine (volume_real_le_sub_of_lower (a := inst.y j + 1 / 2) (b := inst.y i + 1 / 2)
    (by linarith) (fun t ht hlt ↦ ?_)
    fun t ht ↦ (L.mem_visibleRightSet_iff.mp ht).2.1).trans_eq (by ring)
  have ht' := L.mem_visibleRightSet_iff.mp ht
  exact ht'.2.2 j hb (L.mem_square_iff.mpr
    ⟨by linarith [L.x_sub_le_one j i], by linarith, by linarith [ht'.1], le_of_lt hlt⟩)

/-- If two squares `j₁` (below) and `j₂` (above) in front of `i` both lie weakly to the right
of `i` with `y j₂ - y j₁ ≤ 1`, then the entire right side of `i` is covered. -/
theorem rightSideCovered_of_pair (L : Layout inst) {i j₁ j₂ : Fin n}
    (hb₁ : L.behind i j₁) (hb₂ : L.behind i j₂)
    (hx₁ : L.x i ≤ L.x j₁) (hx₂ : L.x i ≤ L.x j₂)
    (hy₁ : inst.y j₁ < inst.y i) (hy₂ : inst.y i < inst.y j₂)
    (hspan : inst.y j₂ - inst.y j₁ ≤ 1) : L.rightSideCovered i := by
  rw [L.rightSideCovered_iff, Set.eq_empty_iff_forall_notMem]
  intro t ht
  have ht' := L.mem_visibleRightSet_iff.mp ht
  by_cases hle : t ≤ inst.y j₁ + 1 / 2
  · exact ht'.2.2 j₁ hb₁ (L.mem_square_iff.mpr
      ⟨by dsimp only; linarith [L.x_sub_le_one j₁ i], by dsimp only; linarith,
       by dsimp only; linarith [ht'.1], by dsimp only; exact hle⟩)
  · exact ht'.2.2 j₂ hb₂ (L.mem_square_iff.mpr
      ⟨by dsimp only; linarith [L.x_sub_le_one j₂ i], by dsimp only; linarith,
       by dsimp only; linarith, by dsimp only; linarith [ht'.2.1]⟩)

/-- Upper bound on `visibleTopLen i` from an overlapping square `j` in front, above, and to the
left of `i`. -/
theorem visibleTopLen_le_sub_of_left (L : Layout inst) {i j : Fin n}
    (hb : L.behind i j) (hx : L.x j ≤ L.x i)
    (hy₁ : inst.y i < inst.y j) (hy₂ : inst.y j ≤ inst.y i + 1) :
    L.visibleTopLen i ≤ L.x i - L.x j := by
  rw [L.visibleTopLen_eq_volume]
  refine (volume_real_le_sub_of_lower (a := L.x j + 1 / 2) (b := L.x i + 1 / 2)
    (by linarith) (fun t ht hlt ↦ ?_)
    fun t ht ↦ (L.mem_visibleTopSet_iff.mp ht).2.1).trans_eq (by ring)
  have ht' := L.mem_visibleTopSet_iff.mp ht
  exact ht'.2.2 j hb (L.mem_square_iff.mpr
    ⟨by linarith [ht'.1], le_of_lt hlt, by linarith, by linarith⟩)

/-- Upper bound on `visibleTopLen i` from an overlapping square `j` in front, above, and to the
right of `i`. -/
theorem visibleTopLen_le_sub_of_right (L : Layout inst) {i j : Fin n}
    (hb : L.behind i j) (hx : L.x i ≤ L.x j)
    (hy₁ : inst.y i < inst.y j) (hy₂ : inst.y j ≤ inst.y i + 1) :
    L.visibleTopLen i ≤ L.x j - L.x i := by
  rw [L.visibleTopLen_eq_volume]
  refine (volume_real_le_sub_of_upper (a := L.x i - 1 / 2) (b := L.x j - 1 / 2)
    (by linarith) (fun t ht ↦ (L.mem_visibleTopSet_iff.mp ht).1)
    fun t ht hgt ↦ ?_).trans_eq (by ring)
  have ht' := L.mem_visibleTopSet_iff.mp ht
  exact ht'.2.2 j hb (L.mem_square_iff.mpr
    ⟨le_of_lt hgt, by linarith [ht'.2.1], by linarith, by linarith⟩)

/-- If two overlapping squares above `i` bracket `x i`, the entire top side of `i` is covered. -/
theorem visibleTopLen_eq_zero_of_pair (L : Layout inst) {i j₁ j₂ : Fin n}
    (hb₁ : L.behind i j₁) (hb₂ : L.behind i j₂)
    (hx₁ : L.x j₁ ≤ L.x i) (hx₂ : L.x i ≤ L.x j₂)
    (hy₁ : inst.y i < inst.y j₁) (hy₁' : inst.y j₁ ≤ inst.y i + 1)
    (hy₂ : inst.y i < inst.y j₂) (hy₂' : inst.y j₂ ≤ inst.y i + 1) :
    L.visibleTopLen i = 0 := by
  have hemp : L.visibleTopSet i = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro t ht
    have ht' := L.mem_visibleTopSet_iff.mp ht
    by_cases hle : t ≤ L.x j₁ + 1 / 2
    · exact ht'.2.2 j₁ hb₁ (L.mem_square_iff.mpr
        ⟨by linarith [ht'.1], hle, by linarith, by linarith⟩)
    · exact ht'.2.2 j₂ hb₂ (L.mem_square_iff.mpr
        ⟨by linarith [L.x_sub_le_one j₂ j₁], by linarith [ht'.2.1], by linarith, by linarith⟩)
  rw [L.visibleTopLen_eq_volume, hemp]
  simp [Measure.real]

/-- Upper bound on `visibleBottomLen i` from an overlapping square `j` in front, below, and to the
left of `i`. -/
theorem visibleBottomLen_le_sub_of_left (L : Layout inst) {i j : Fin n}
    (hb : L.behind i j) (hx : L.x j ≤ L.x i)
    (hy₁ : inst.y j < inst.y i) (hy₂ : inst.y i ≤ inst.y j + 1) :
    L.visibleBottomLen i ≤ L.x i - L.x j := by
  rw [L.visibleBottomLen_eq_volume]
  refine (volume_real_le_sub_of_lower (a := L.x j + 1 / 2) (b := L.x i + 1 / 2)
    (by linarith) (fun t ht hlt ↦ ?_)
    fun t ht ↦ (L.mem_visibleBottomSet_iff.mp ht).2.1).trans_eq (by ring)
  have ht' := L.mem_visibleBottomSet_iff.mp ht
  exact ht'.2.2 j hb (L.mem_square_iff.mpr
    ⟨by linarith [ht'.1], le_of_lt hlt, by linarith, by linarith⟩)

/-- Upper bound on `visibleBottomLen i` from an overlapping square `j` in front, below, and to the
right of `i`. -/
theorem visibleBottomLen_le_sub_of_right (L : Layout inst) {i j : Fin n}
    (hb : L.behind i j) (hx : L.x i ≤ L.x j)
    (hy₁ : inst.y j < inst.y i) (hy₂ : inst.y i ≤ inst.y j + 1) :
    L.visibleBottomLen i ≤ L.x j - L.x i := by
  rw [L.visibleBottomLen_eq_volume]
  refine (volume_real_le_sub_of_upper (a := L.x i - 1 / 2) (b := L.x j - 1 / 2)
    (by linarith) (fun t ht ↦ (L.mem_visibleBottomSet_iff.mp ht).1)
    fun t ht hgt ↦ ?_).trans_eq (by ring)
  have ht' := L.mem_visibleBottomSet_iff.mp ht
  exact ht'.2.2 j hb (L.mem_square_iff.mpr
    ⟨le_of_lt hgt, by linarith [ht'.2.1], by linarith, by linarith⟩)

/-- If two overlapping squares below `i` bracket `x i`, the entire bottom side of `i` is
covered. -/
theorem visibleBottomLen_eq_zero_of_pair (L : Layout inst) {i j₁ j₂ : Fin n}
    (hb₁ : L.behind i j₁) (hb₂ : L.behind i j₂)
    (hx₁ : L.x j₁ ≤ L.x i) (hx₂ : L.x i ≤ L.x j₂)
    (hy₁ : inst.y j₁ < inst.y i) (hy₁' : inst.y i ≤ inst.y j₁ + 1)
    (hy₂ : inst.y j₂ < inst.y i) (hy₂' : inst.y i ≤ inst.y j₂ + 1) :
    L.visibleBottomLen i = 0 := by
  have hemp : L.visibleBottomSet i = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro t ht
    have ht' := L.mem_visibleBottomSet_iff.mp ht
    by_cases hle : t ≤ L.x j₁ + 1 / 2
    · exact ht'.2.2 j₁ hb₁ (L.mem_square_iff.mpr
        ⟨by linarith [ht'.1], hle, by linarith, by linarith⟩)
    · exact ht'.2.2 j₂ hb₂ (L.mem_square_iff.mpr
        ⟨by linarith [L.x_sub_le_one j₂ j₁], by linarith [ht'.2.1], by linarith, by linarith⟩)
  rw [L.visibleBottomLen_eq_volume, hemp]
  simp [Measure.real]

/-- Lower bound on `visibleLeftLen i` from an open subinterval avoiding all squares in front. -/
theorem le_visibleLeftLen_of_Ioo (L : Layout inst) {i : Fin n} {a b : ℝ}
    (ha : inst.y i - 1 / 2 ≤ a) (hb : b ≤ inst.y i + 1 / 2)
    (havoid : ∀ j, L.behind i j → L.x j ≤ L.x i →
      (inst.y j < inst.y i → inst.y j + 1 / 2 ≤ a) ∧
      (inst.y i < inst.y j → b ≤ inst.y j - 1 / 2)) :
    b - a ≤ L.visibleLeftLen i := by
  rw [L.visibleLeftLen_eq_volume]
  have hsub : Ioo a b ⊆ L.visibleLeftSet i := by
    intro t ⟨hta, htb⟩
    rw [L.mem_visibleLeftSet_iff]
    refine ⟨by linarith, by linarith, fun j hbj hmem ↦ ?_⟩
    have hm := L.mem_square_iff.mp hmem
    have hx : L.x j ≤ L.x i := by linarith [hm.1]
    have hne : inst.y j ≠ inst.y i := inst.y_ne_of_ne fun h ↦ L.behind_irrefl i (h ▸ hbj)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [(havoid j hbj hx).1 hlt, hm.2.2.2]
    · linarith [(havoid j hbj hx).2 hgt, hm.2.2.1]
  exact le_trans (le_max_left _ _)
    (max_sub_le_volume_real_of_Ioo_subset hsub (L.visibleLeftSet_subset i))

/-- Lower bound on `visibleRightLen i` from an open subinterval avoiding all squares in front. -/
theorem le_visibleRightLen_of_Ioo (L : Layout inst) {i : Fin n} {a b : ℝ}
    (ha : inst.y i - 1 / 2 ≤ a) (hb : b ≤ inst.y i + 1 / 2)
    (havoid : ∀ j, L.behind i j → L.x i ≤ L.x j →
      (inst.y j < inst.y i → inst.y j + 1 / 2 ≤ a) ∧
      (inst.y i < inst.y j → b ≤ inst.y j - 1 / 2)) :
    b - a ≤ L.visibleRightLen i := by
  rw [L.visibleRightLen_eq_volume]
  have hsub : Ioo a b ⊆ L.visibleRightSet i := by
    intro t ⟨hta, htb⟩
    rw [L.mem_visibleRightSet_iff]
    refine ⟨by linarith, by linarith, fun j hbj hmem ↦ ?_⟩
    have hm := L.mem_square_iff.mp hmem
    have hx : L.x i ≤ L.x j := by linarith [hm.2.1]
    have hne : inst.y j ≠ inst.y i := inst.y_ne_of_ne fun h ↦ L.behind_irrefl i (h ▸ hbj)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [(havoid j hbj hx).1 hlt, hm.2.2.2]
    · linarith [(havoid j hbj hx).2 hgt, hm.2.2.1]
  exact le_trans (le_max_left _ _)
    (max_sub_le_volume_real_of_Ioo_subset hsub (L.visibleRightSet_subset i))

/-- Lower bound on `visibleTopLen i` from an open subinterval avoiding all squares in front. -/
theorem le_visibleTopLen_of_Ioo (L : Layout inst) {i : Fin n} {a b : ℝ}
    (ha : L.x i - 1 / 2 ≤ a) (hb : b ≤ L.x i + 1 / 2)
    (havoid : ∀ j, L.behind i j → inst.y i < inst.y j → inst.y j ≤ inst.y i + 1 →
      (L.x j ≤ L.x i → L.x j + 1 / 2 ≤ a) ∧
      (L.x i ≤ L.x j → b ≤ L.x j - 1 / 2)) :
    b - a ≤ L.visibleTopLen i := by
  rw [L.visibleTopLen_eq_volume]
  have hsub : Ioo a b ⊆ L.visibleTopSet i := by
    intro t ⟨hta, htb⟩
    rw [L.mem_visibleTopSet_iff]
    refine ⟨by linarith, by linarith, fun j hbj hmem ↦ ?_⟩
    have hm := L.mem_square_iff.mp hmem
    have hy1 : inst.y i < inst.y j := by
      have hne : inst.y j ≠ inst.y i := inst.y_ne_of_ne fun h ↦ L.behind_irrefl i (h ▸ hbj)
      have hle : inst.y i ≤ inst.y j := by linarith [hm.2.2.2]
      exact lt_of_le_of_ne hle hne.symm
    have hy2 : inst.y j ≤ inst.y i + 1 := by linarith [hm.2.2.1]
    rcases le_total (L.x j) (L.x i) with hle | hge
    · linarith [(havoid j hbj hy1 hy2).1 hle, hm.2.1]
    · linarith [(havoid j hbj hy1 hy2).2 hge, hm.1]
  exact le_trans (le_max_left _ _)
    (max_sub_le_volume_real_of_Ioo_subset hsub (L.visibleTopSet_subset i))

/-- Lower bound on `visibleBottomLen i` from an open subinterval avoiding all squares in front. -/
theorem le_visibleBottomLen_of_Ioo (L : Layout inst) {i : Fin n} {a b : ℝ}
    (ha : L.x i - 1 / 2 ≤ a) (hb : b ≤ L.x i + 1 / 2)
    (havoid : ∀ j, L.behind i j → inst.y j < inst.y i → inst.y i ≤ inst.y j + 1 →
      (L.x j ≤ L.x i → L.x j + 1 / 2 ≤ a) ∧
      (L.x i ≤ L.x j → b ≤ L.x j - 1 / 2)) :
    b - a ≤ L.visibleBottomLen i := by
  rw [L.visibleBottomLen_eq_volume]
  have hsub : Ioo a b ⊆ L.visibleBottomSet i := by
    intro t ⟨hta, htb⟩
    rw [L.mem_visibleBottomSet_iff]
    refine ⟨by linarith, by linarith, fun j hbj hmem ↦ ?_⟩
    have hm := L.mem_square_iff.mp hmem
    have hy1 : inst.y j < inst.y i := by
      have hne : inst.y j ≠ inst.y i := inst.y_ne_of_ne fun h ↦ L.behind_irrefl i (h ▸ hbj)
      have hle : inst.y j ≤ inst.y i := by linarith [hm.2.2.1]
      exact lt_of_le_of_ne hle hne
    have hy2 : inst.y i ≤ inst.y j + 1 := by linarith [hm.2.2.2]
    rcases le_total (L.x j) (L.x i) with hle | hge
    · linarith [(havoid j hbj hy1 hy2).1 hle, hm.2.1]
    · linarith [(havoid j hbj hy1 hy2).2 hge, hm.1]
  exact le_trans (le_max_left _ _)
    (max_sub_le_volume_real_of_Ioo_subset hsub (L.visibleBottomSet_subset i))

/-- If no overlapping square in front of `i` lies weakly left of `i`, then
`visibleLeftLen i = 1`. -/
theorem visibleLeftLen_eq_one_of_forall (L : Layout inst) {i : Fin n}
    (h : ∀ j, L.behind i j → L.x j ≤ L.x i → 1 ≤ |inst.y j - inst.y i|) :
    L.visibleLeftLen i = 1 := by
  apply le_antisymm (L.visibleLeftLen_le_one i)
  have hge := L.le_visibleLeftLen_of_Ioo (i := i) (a := inst.y i - 1 / 2) (b := inst.y i + 1 / 2)
    le_rfl le_rfl (fun j hbj hx ↦ by
      have habs := h j hbj hx
      constructor <;> intro hy
      · rw [abs_of_neg (by linarith)] at habs; linarith
      · rw [abs_of_pos (by linarith)] at habs; linarith)
  linarith

/-- If no overlapping square in front of `i` lies weakly right of `i`, then
`visibleRightLen i = 1`. -/
theorem visibleRightLen_eq_one_of_forall (L : Layout inst) {i : Fin n}
    (h : ∀ j, L.behind i j → L.x i ≤ L.x j → 1 ≤ |inst.y j - inst.y i|) :
    L.visibleRightLen i = 1 := by
  apply le_antisymm (L.visibleRightLen_le_one i)
  have hge := L.le_visibleRightLen_of_Ioo (i := i) (a := inst.y i - 1 / 2) (b := inst.y i + 1 / 2)
    le_rfl le_rfl (fun j hbj hx ↦ by
      have habs := h j hbj hx
      constructor <;> intro hy
      · rw [abs_of_neg (by linarith)] at habs; linarith
      · rw [abs_of_pos (by linarith)] at habs; linarith)
  linarith

/-- If no square in front of `i` lies within distance `1` below `i`, then
`visibleBottomLen i = 1`. -/
theorem visibleBottomLen_eq_one_of_forall (L : Layout inst) {i : Fin n}
    (h : ∀ j, L.behind i j → inst.y j < inst.y i → inst.y j + 1 < inst.y i) :
    L.visibleBottomLen i = 1 := by
  apply le_antisymm (L.visibleBottomLen_le_one i)
  have hge := L.le_visibleBottomLen_of_Ioo (i := i) (a := L.x i - 1 / 2) (b := L.x i + 1 / 2)
    le_rfl le_rfl (fun j hbj hy1 hy2 ↦ by exfalso; linarith [h j hbj hy1])
  linarith

/-- If no square in front of `i` lies within distance `1` above `i`, then
`visibleTopLen i = 1`. -/
theorem visibleTopLen_eq_one_of_forall (L : Layout inst) {i : Fin n}
    (h : ∀ j, L.behind i j → inst.y i < inst.y j → inst.y i + 1 < inst.y j) :
    L.visibleTopLen i = 1 := by
  apply le_antisymm (L.visibleTopLen_le_one i)
  have hge := L.le_visibleTopLen_of_Ioo (i := i) (a := L.x i - 1 / 2) (b := L.x i + 1 / 2)
    le_rfl le_rfl (fun j hbj hy1 hy2 ↦ by exfalso; linarith [h j hbj hy1])
  linarith

/-- The top square has visible perimeter `4`. -/
theorem visiblePerimeter_top (L : Layout inst) (hn : 0 < n) :
    L.visiblePerimeter (L.top hn) = 4 := by
  rw [L.visiblePerimeter_eq_sum]
  have hL : L.visibleLeftLen (L.top hn) = 1 :=
    L.visibleLeftLen_eq_one_of_forall fun j hj _ ↦ (L.not_behind_top hn j hj).elim
  have hR : L.visibleRightLen (L.top hn) = 1 :=
    L.visibleRightLen_eq_one_of_forall fun j hj _ ↦ (L.not_behind_top hn j hj).elim
  have hB : L.visibleBottomLen (L.top hn) = 1 :=
    L.visibleBottomLen_eq_one_of_forall fun j hj _ ↦ (L.not_behind_top hn j hj).elim
  have hT : L.visibleTopLen (L.top hn) = 1 :=
    L.visibleTopLen_eq_one_of_forall fun j hj _ ↦ (L.not_behind_top hn j hj).elim
  linarith

/-- The top square has gap `2`. -/
theorem squareGap_top (L : Layout inst) (hn : 0 < n) : L.squareGap (L.top hn) = 2 := by
  rw [L.squareGap_eq_sub, L.visiblePerimeter_top hn]
  norm_num

end SideBounds

section Bracketing

/-- Local bracketing lemma (core engine of Proposition 1, Lemma 6, and Lemma 7):
if two overlapping squares `j₁` (left-above) and `j₂` (right-below) in front of `i` satisfy
`x j₁ ≤ x i ≤ x j₂`, `y j₂ < y i < y j₁`, and `y j₁ - y j₂ ≤ 1`, then `visiblePerimeter i ≤ 2`. -/
theorem visPerim_le_two_of_bracketed_ul_dr (L : Layout inst) {i j₁ j₂ : Fin n}
    (hb₁ : L.behind i j₁) (hb₂ : L.behind i j₂)
    (hx₁ : L.x j₁ ≤ L.x i) (hx₂ : L.x i ≤ L.x j₂)
    (hy₁ : inst.y i < inst.y j₁) (hy₂ : inst.y j₂ < inst.y i)
    (hspan : inst.y j₁ - inst.y j₂ ≤ 1) :
    L.visiblePerimeter i ≤ 2 := by
  have hL := L.visibleLeftLen_le_sub_of_above hb₁ hx₁ hy₁
  have hR := L.visibleRightLen_le_sub_of_below hb₂ hx₂ hy₂
  have hT := L.visibleTopLen_le_sub_of_left hb₁ hx₁ hy₁ (by linarith)
  have hB := L.visibleBottomLen_le_sub_of_right hb₂ hx₂ hy₂ (by linarith)
  rw [L.visiblePerimeter_eq_sum]
  linarith [L.x_sub_le_one j₂ j₁]

/-- Symmetric local bracketing lemma: if `j₁` (left-below) and `j₂` (right-above) in front of `i`
satisfy `x j₁ ≤ x i ≤ x j₂`, `y j₁ < y i < y j₂`, and `y j₂ - y j₁ ≤ 1`, then
`visiblePerimeter i ≤ 2`. -/
theorem visPerim_le_two_of_bracketed_dl_ur (L : Layout inst) {i j₁ j₂ : Fin n}
    (hb₁ : L.behind i j₁) (hb₂ : L.behind i j₂)
    (hx₁ : L.x j₁ ≤ L.x i) (hx₂ : L.x i ≤ L.x j₂)
    (hy₁ : inst.y j₁ < inst.y i) (hy₂ : inst.y i < inst.y j₂)
    (hspan : inst.y j₂ - inst.y j₁ ≤ 1) :
    L.visiblePerimeter i ≤ 2 := by
  have hL := L.visibleLeftLen_le_sub_of_below hb₁ hx₁ hy₁
  have hR := L.visibleRightLen_le_sub_of_above hb₂ hx₂ hy₂
  have hB := L.visibleBottomLen_le_sub_of_left hb₁ hx₁ hy₁ (by linarith)
  have hT := L.visibleTopLen_le_sub_of_right hb₂ hx₂ hy₂ (by linarith)
  rw [L.visiblePerimeter_eq_sum]
  linarith [L.x_sub_le_one j₂ j₁]

end Bracketing

section Corners

/-- Characterization of covering the bottom-left corner of `s_i`. -/
theorem cornerCovered_bottomLeft_iff (L : Layout inst) (i : Fin n) :
    L.cornerCovered i .bottomLeft ↔
      ∃ j, L.behind i j ∧ L.x j ≤ L.x i ∧ inst.y j < inst.y i ∧ inst.y i ≤ inst.y j + 1 := by
  rw [L.cornerCovered_iff]
  constructor
  · rintro ⟨j, hbj, hmem⟩
    rw [L.cornerPoint_bottomLeft, L.mem_square_iff] at hmem
    have hne : inst.y j ≠ inst.y i := inst.y_ne_of_ne fun h ↦ L.behind_irrefl i (h ▸ hbj)
    refine ⟨j, hbj, by linarith [hmem.1], ?_, by linarith [hmem.2.2.2]⟩
    exact lt_of_le_of_ne (by linarith [hmem.2.2.1]) hne
  · rintro ⟨j, hbj, hx, hy1, hy2⟩
    refine ⟨j, hbj, ?_⟩
    rw [L.cornerPoint_bottomLeft, L.mem_square_iff]
    exact ⟨by linarith, by linarith [L.x_sub_le_one i j], by linarith, by linarith⟩

/-- Characterization of covering the bottom-right corner of `s_i`. -/
theorem cornerCovered_bottomRight_iff (L : Layout inst) (i : Fin n) :
    L.cornerCovered i .bottomRight ↔
      ∃ j, L.behind i j ∧ L.x i ≤ L.x j ∧ inst.y j < inst.y i ∧ inst.y i ≤ inst.y j + 1 := by
  rw [L.cornerCovered_iff]
  constructor
  · rintro ⟨j, hbj, hmem⟩
    rw [L.cornerPoint_bottomRight, L.mem_square_iff] at hmem
    have hne : inst.y j ≠ inst.y i := inst.y_ne_of_ne fun h ↦ L.behind_irrefl i (h ▸ hbj)
    refine ⟨j, hbj, by linarith [hmem.2.1], ?_, by linarith [hmem.2.2.2]⟩
    exact lt_of_le_of_ne (by linarith [hmem.2.2.1]) hne
  · rintro ⟨j, hbj, hx, hy1, hy2⟩
    refine ⟨j, hbj, ?_⟩
    rw [L.cornerPoint_bottomRight, L.mem_square_iff]
    exact ⟨by linarith [L.x_sub_le_one j i], by linarith, by linarith, by linarith⟩

/-- Characterization of covering the top-left corner of `s_i`. -/
theorem cornerCovered_topLeft_iff (L : Layout inst) (i : Fin n) :
    L.cornerCovered i .topLeft ↔
      ∃ j, L.behind i j ∧ L.x j ≤ L.x i ∧ inst.y i < inst.y j ∧ inst.y j ≤ inst.y i + 1 := by
  rw [L.cornerCovered_iff]
  constructor
  · rintro ⟨j, hbj, hmem⟩
    rw [L.cornerPoint_topLeft, L.mem_square_iff] at hmem
    have hne : inst.y j ≠ inst.y i := inst.y_ne_of_ne fun h ↦ L.behind_irrefl i (h ▸ hbj)
    refine ⟨j, hbj, by linarith [hmem.1], ?_, by linarith [hmem.2.2.1]⟩
    exact lt_of_le_of_ne (by linarith [hmem.2.2.2]) hne.symm
  · rintro ⟨j, hbj, hx, hy1, hy2⟩
    refine ⟨j, hbj, ?_⟩
    rw [L.cornerPoint_topLeft, L.mem_square_iff]
    exact ⟨by linarith, by linarith [L.x_sub_le_one i j], by linarith, by linarith⟩

/-- Characterization of covering the top-right corner of `s_i`. -/
theorem cornerCovered_topRight_iff (L : Layout inst) (i : Fin n) :
    L.cornerCovered i .topRight ↔
      ∃ j, L.behind i j ∧ L.x i ≤ L.x j ∧ inst.y i < inst.y j ∧ inst.y j ≤ inst.y i + 1 := by
  rw [L.cornerCovered_iff]
  constructor
  · rintro ⟨j, hbj, hmem⟩
    rw [L.cornerPoint_topRight, L.mem_square_iff] at hmem
    have hne : inst.y j ≠ inst.y i := inst.y_ne_of_ne fun h ↦ L.behind_irrefl i (h ▸ hbj)
    refine ⟨j, hbj, by linarith [hmem.2.1], ?_, by linarith [hmem.2.2.1]⟩
    exact lt_of_le_of_ne (by linarith [hmem.2.2.2]) hne.symm
  · rintro ⟨j, hbj, hx, hy1, hy2⟩
    refine ⟨j, hbj, ?_⟩
    rw [L.cornerPoint_topRight, L.mem_square_iff]
    exact ⟨by linarith [L.x_sub_le_one j i], by linarith, by linarith, by linarith⟩

/-- A covered left side implies both left corners are covered. -/
theorem leftSideCovered_corners (L : Layout inst) {i : Fin n} (h : L.leftSideCovered i) :
    L.cornerCovered i .bottomLeft ∧ L.cornerCovered i .topLeft := by
  rw [L.leftSideCovered_iff, Set.eq_empty_iff_forall_notMem] at h
  constructor
  · have h1 := h (inst.y i - 1 / 2)
    rw [L.mem_visibleLeftSet_iff] at h1
    push Not at h1
    obtain ⟨j, hbj, hmem⟩ := h1 le_rfl (by linarith)
    exact L.cornerCovered_iff.mpr ⟨j, hbj, by rwa [L.cornerPoint_bottomLeft]⟩
  · have h2 := h (inst.y i + 1 / 2)
    rw [L.mem_visibleLeftSet_iff] at h2
    push Not at h2
    obtain ⟨j, hbj, hmem⟩ := h2 (by linarith) le_rfl
    exact L.cornerCovered_iff.mpr ⟨j, hbj, by rwa [L.cornerPoint_topLeft]⟩

/-- A covered right side implies both right corners are covered. -/
theorem rightSideCovered_corners (L : Layout inst) {i : Fin n} (h : L.rightSideCovered i) :
    L.cornerCovered i .bottomRight ∧ L.cornerCovered i .topRight := by
  rw [L.rightSideCovered_iff, Set.eq_empty_iff_forall_notMem] at h
  constructor
  · have h1 := h (inst.y i - 1 / 2)
    rw [L.mem_visibleRightSet_iff] at h1
    push Not at h1
    obtain ⟨j, hbj, hmem⟩ := h1 le_rfl (by linarith)
    exact L.cornerCovered_iff.mpr ⟨j, hbj, by rwa [L.cornerPoint_bottomRight]⟩
  · have h2 := h (inst.y i + 1 / 2)
    rw [L.mem_visibleRightSet_iff] at h2
    push Not at h2
    obtain ⟨j, hbj, hmem⟩ := h2 (by linarith) le_rfl
    exact L.cornerCovered_iff.mpr ⟨j, hbj, by rwa [L.cornerPoint_topRight]⟩

/-- A square with a completely covered left side is a standard bad square. -/
theorem isStandardBadSquare_of_leftSideCovered (L : Layout inst) {i : Fin n}
    (h : L.leftSideCovered i) : L.IsStandardBadSquare i := by
  have ⟨hbl, htl⟩ := L.leftSideCovered_corners h
  rw [L.isStandardBadSquare_iff, L.isBadSquare_iff]
  exact ⟨⟨.bottomLeft, .topLeft, by decide, hbl, htl⟩, Or.inl h⟩

/-- A square with a completely covered right side is a standard bad square. -/
theorem isStandardBadSquare_of_rightSideCovered (L : Layout inst) {i : Fin n}
    (h : L.rightSideCovered i) : L.IsStandardBadSquare i := by
  have ⟨hbr, htr⟩ := L.rightSideCovered_corners h
  rw [L.isStandardBadSquare_iff, L.isBadSquare_iff]
  exact ⟨⟨.bottomRight, .topRight, by decide, hbr, htr⟩, Or.inr h⟩

end Corners

section Reflections

/-- Horizontal reflection `x ↦ w - x` of a layout within the same strip instance. -/
noncomputable def reflectX (L : Layout inst) : Layout inst where
  x i := inst.w - L.x i
  rank := L.rank
  hx_lo i := by linarith [L.hx_hi i]
  hx_hi i := by linarith [L.hx_lo i]

/-- Reflection `x ↦ w - x` swaps `visibleLeftSet` and `visibleRightSet`. -/
theorem reflectX_visibleLeftSet (L : Layout inst) (i : Fin n) :
    L.reflectX.visibleLeftSet i = L.visibleRightSet i := by
  ext t
  rw [L.reflectX.mem_visibleLeftSet_iff, L.mem_visibleRightSet_iff]
  simp only [reflectX, Layout.behind_iff, Layout.mem_square_iff]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun j hbj hmem ↦ h3 j hbj ?_⟩ <;>
    exact ⟨by linarith [hmem.2.1], by linarith [hmem.1], hmem.2.2.1, hmem.2.2.2⟩

/-- Reflection `x ↦ w - x` swaps `visibleRightSet` and `visibleLeftSet`. -/
theorem reflectX_visibleRightSet (L : Layout inst) (i : Fin n) :
    L.reflectX.visibleRightSet i = L.visibleLeftSet i := by
  ext t
  rw [L.reflectX.mem_visibleRightSet_iff, L.mem_visibleLeftSet_iff]
  simp only [reflectX, Layout.behind_iff, Layout.mem_square_iff]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun j hbj hmem ↦ h3 j hbj ?_⟩ <;>
    exact ⟨by linarith [hmem.2.1], by linarith [hmem.1], hmem.2.2.1, hmem.2.2.2⟩

private theorem volume_real_preimage_sub (c : ℝ) (s : Set ℝ) :
    volume.real ((fun t : ℝ ↦ c - t) ⁻¹' s) = volume.real s := by
  have h1 : (fun t : ℝ ↦ c - t) = (fun t ↦ c + t) ∘ (fun t ↦ (-1 : ℝ) * t) := by
    ext t; simp [sub_eq_add_neg]
  rw [h1, Set.preimage_comp]
  simp only [Measure.real, Real.volume_preimage_mul_left (a := (-1 : ℝ)) (by norm_num),
    MeasureTheory.measure_preimage_add]
  norm_num

/-- Horizontal reflection preserves `visibleBottomLen`. -/
theorem reflectX_visibleBottomLen (L : Layout inst) (i : Fin n) :
    L.reflectX.visibleBottomLen i = L.visibleBottomLen i := by
  have hset : L.reflectX.visibleBottomSet i =
      (fun t : ℝ ↦ inst.w - t) ⁻¹' L.visibleBottomSet i := by
    ext t
    rw [mem_preimage, L.reflectX.mem_visibleBottomSet_iff, L.mem_visibleBottomSet_iff]
    simp only [reflectX, Layout.behind_iff, Layout.mem_square_iff]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;>
      refine ⟨by linarith, by linarith, fun j hbj hmem ↦ h3 j hbj ?_⟩ <;>
      exact ⟨by linarith [hmem.2.1], by linarith [hmem.1], hmem.2.2.1, hmem.2.2.2⟩
  rw [L.reflectX.visibleBottomLen_eq_volume, hset, volume_real_preimage_sub,
    ← L.visibleBottomLen_eq_volume]

/-- Horizontal reflection preserves `visibleTopLen`. -/
theorem reflectX_visibleTopLen (L : Layout inst) (i : Fin n) :
    L.reflectX.visibleTopLen i = L.visibleTopLen i := by
  have hset : L.reflectX.visibleTopSet i = (fun t : ℝ ↦ inst.w - t) ⁻¹' L.visibleTopSet i := by
    ext t
    rw [mem_preimage, L.reflectX.mem_visibleTopSet_iff, L.mem_visibleTopSet_iff]
    simp only [reflectX, Layout.behind_iff, Layout.mem_square_iff]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;>
      refine ⟨by linarith, by linarith, fun j hbj hmem ↦ h3 j hbj ?_⟩ <;>
      exact ⟨by linarith [hmem.2.1], by linarith [hmem.1], hmem.2.2.1, hmem.2.2.2⟩
  rw [L.reflectX.visibleTopLen_eq_volume, hset, volume_real_preimage_sub,
    ← L.visibleTopLen_eq_volume]

/-- Horizontal reflection preserves `visiblePerimeter`. -/
theorem reflectX_visiblePerimeter (L : Layout inst) (i : Fin n) :
    L.reflectX.visiblePerimeter i = L.visiblePerimeter i := by
  rw [L.reflectX.visiblePerimeter_eq_sum, L.visiblePerimeter_eq_sum,
    L.reflectX.visibleLeftLen_eq_volume, reflectX_visibleLeftSet, ← L.visibleRightLen_eq_volume,
    L.reflectX.visibleRightLen_eq_volume, reflectX_visibleRightSet, ← L.visibleLeftLen_eq_volume,
    reflectX_visibleBottomLen, reflectX_visibleTopLen]
  ring

/-- Horizontal reflection preserves `squareGap`. -/
theorem reflectX_squareGap (L : Layout inst) (i : Fin n) :
    L.reflectX.squareGap i = L.squareGap i := by
  rw [L.reflectX.squareGap_eq_sub, L.squareGap_eq_sub, reflectX_visiblePerimeter]

/-- Horizontal reflection preserves layout `gap`. -/
theorem reflectX_gap (L : Layout inst) (hn : 0 < n) : L.reflectX.gap hn = L.gap hn := by
  apply le_antisymm
  · rw [L.le_gap_iff]
    intro i
    rw [← reflectX_squareGap]
    exact L.reflectX.gap_le hn i
  · rw [L.reflectX.le_gap_iff]
    intro i
    rw [reflectX_squareGap]
    exact L.gap_le hn i

/-- Horizontal reflection swaps `leftSideCovered` and `rightSideCovered`. -/
theorem reflectX_leftSideCovered_iff (L : Layout inst) (i : Fin n) :
    L.reflectX.leftSideCovered i ↔ L.rightSideCovered i := by
  rw [L.reflectX.leftSideCovered_iff, L.rightSideCovered_iff, reflectX_visibleLeftSet]

/-- Horizontal reflection swaps `rightSideCovered` and `leftSideCovered`. -/
theorem reflectX_rightSideCovered_iff (L : Layout inst) (i : Fin n) :
    L.reflectX.rightSideCovered i ↔ L.leftSideCovered i := by
  rw [L.reflectX.rightSideCovered_iff, L.leftSideCovered_iff, reflectX_visibleRightSet]

/-- Vertical reflection of a layout, reversing square indices via `Fin.rev`. -/
noncomputable def reflectY (L : Layout inst) : Layout inst.reflectY where
  x i := L.x i.rev
  rank := Fin.revPerm.trans L.rank
  hx_lo i := L.hx_lo i.rev
  hx_hi i := L.hx_hi i.rev

/-- `reflectY` preserves `behind` along `Fin.rev`. -/
theorem reflectY_behind_iff (L : Layout inst) (i j : Fin n) :
    L.reflectY.behind i j ↔ L.behind i.rev j.rev := by
  rw [L.reflectY.behind_iff, L.behind_iff]
  rfl

/-- `reflectY` sends the top square of `L` to `(L.top hn).rev`. -/
theorem reflectY_top (L : Layout inst) (hn : 0 < n) :
    L.reflectY.top hn = (L.top hn).rev := by
  symm
  rw [L.reflectY.eq_top_iff hn]
  simp only [reflectY, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
  exact L.rank_top hn

/-- `reflectY` preserves `visibleLeftLen` at `i.rev`. -/
theorem reflectY_visibleLeftLen (L : Layout inst) (i : Fin n) :
    L.reflectY.visibleLeftLen i = L.visibleLeftLen i.rev := by
  have hset : L.reflectY.visibleLeftSet i =
      (fun t : ℝ ↦ inst.h - t) ⁻¹' L.visibleLeftSet i.rev := by
    ext t
    rw [mem_preimage, L.reflectY.mem_visibleLeftSet_iff, L.mem_visibleLeftSet_iff]
    simp only [reflectY, StripInstance.reflectY, Layout.behind_iff, Layout.mem_square_iff,
      Equiv.trans_apply, Fin.revPerm_apply]
    constructor <;> rintro ⟨h1, h2, h3⟩
    · refine ⟨by linarith, by linarith, fun j hbj hmem ↦ ?_⟩
      have h3' := h3 j.rev (by simpa using hbj)
      apply h3'
      simpa using (show L.x j - 1 / 2 ≤ L.x i.rev - 1 / 2 ∧ L.x i.rev - 1 / 2 ≤ L.x j + 1 / 2 ∧
        inst.h - inst.y j - 1 / 2 ≤ t ∧ t ≤ inst.h - inst.y j + 1 / 2 from
        ⟨hmem.1, hmem.2.1, by linarith [hmem.2.2.2], by linarith [hmem.2.2.1]⟩)
    · refine ⟨by linarith, by linarith, fun j hbj hmem ↦ h3 j.rev hbj ?_⟩
      exact ⟨hmem.1, hmem.2.1, by linarith [hmem.2.2.2], by linarith [hmem.2.2.1]⟩
  rw [L.reflectY.visibleLeftLen_eq_volume, hset, volume_real_preimage_sub,
    ← L.visibleLeftLen_eq_volume]

/-- `reflectY` preserves `visibleRightLen` at `i.rev`. -/
theorem reflectY_visibleRightLen (L : Layout inst) (i : Fin n) :
    L.reflectY.visibleRightLen i = L.visibleRightLen i.rev := by
  have hset : L.reflectY.visibleRightSet i =
      (fun t : ℝ ↦ inst.h - t) ⁻¹' L.visibleRightSet i.rev := by
    ext t
    rw [mem_preimage, L.reflectY.mem_visibleRightSet_iff, L.mem_visibleRightSet_iff]
    simp only [reflectY, StripInstance.reflectY, Layout.behind_iff, Layout.mem_square_iff,
      Equiv.trans_apply, Fin.revPerm_apply]
    constructor <;> rintro ⟨h1, h2, h3⟩
    · refine ⟨by linarith, by linarith, fun j hbj hmem ↦ ?_⟩
      have h3' := h3 j.rev (by simpa using hbj)
      apply h3'
      simpa using (show L.x j - 1 / 2 ≤ L.x i.rev + 1 / 2 ∧ L.x i.rev + 1 / 2 ≤ L.x j + 1 / 2 ∧
        inst.h - inst.y j - 1 / 2 ≤ t ∧ t ≤ inst.h - inst.y j + 1 / 2 from
        ⟨hmem.1, hmem.2.1, by linarith [hmem.2.2.2], by linarith [hmem.2.2.1]⟩)
    · refine ⟨by linarith, by linarith, fun j hbj hmem ↦ h3 j.rev hbj ?_⟩
      exact ⟨hmem.1, hmem.2.1, by linarith [hmem.2.2.2], by linarith [hmem.2.2.1]⟩
  rw [L.reflectY.visibleRightLen_eq_volume, hset, volume_real_preimage_sub,
    ← L.visibleRightLen_eq_volume]

/-- `reflectY` swaps `visibleBottomSet` and `visibleTopSet`. -/
theorem reflectY_visibleBottomSet (L : Layout inst) (i : Fin n) :
    L.reflectY.visibleBottomSet i = L.visibleTopSet i.rev := by
  ext t
  rw [L.reflectY.mem_visibleBottomSet_iff, L.mem_visibleTopSet_iff]
  simp only [reflectY, StripInstance.reflectY, Layout.behind_iff, Layout.mem_square_iff,
    Equiv.trans_apply, Fin.revPerm_apply]
  constructor <;> rintro ⟨h1, h2, h3⟩
  · refine ⟨h1, h2, fun j hbj hmem ↦ ?_⟩
    have h3' := h3 j.rev (by simpa using hbj)
    apply h3'
    simpa using (show L.x j - 1 / 2 ≤ t ∧ t ≤ L.x j + 1 / 2 ∧
      inst.h - inst.y j - 1 / 2 ≤ inst.h - inst.y i.rev - 1 / 2 ∧
      inst.h - inst.y i.rev - 1 / 2 ≤ inst.h - inst.y j + 1 / 2 from
      ⟨hmem.1, hmem.2.1, by linarith [hmem.2.2.2], by linarith [hmem.2.2.1]⟩)
  · refine ⟨h1, h2, fun j hbj hmem ↦ h3 j.rev hbj ?_⟩
    exact ⟨hmem.1, hmem.2.1, by linarith [hmem.2.2.2], by linarith [hmem.2.2.1]⟩

/-- `reflectY` swaps `visibleTopSet` and `visibleBottomSet`. -/
theorem reflectY_visibleTopSet (L : Layout inst) (i : Fin n) :
    L.reflectY.visibleTopSet i = L.visibleBottomSet i.rev := by
  ext t
  rw [L.reflectY.mem_visibleTopSet_iff, L.mem_visibleBottomSet_iff]
  simp only [reflectY, StripInstance.reflectY, Layout.behind_iff, Layout.mem_square_iff,
    Equiv.trans_apply, Fin.revPerm_apply]
  constructor <;> rintro ⟨h1, h2, h3⟩
  · refine ⟨h1, h2, fun j hbj hmem ↦ ?_⟩
    have h3' := h3 j.rev (by simpa using hbj)
    apply h3'
    simpa using (show L.x j - 1 / 2 ≤ t ∧ t ≤ L.x j + 1 / 2 ∧
      inst.h - inst.y j - 1 / 2 ≤ inst.h - inst.y i.rev + 1 / 2 ∧
      inst.h - inst.y i.rev + 1 / 2 ≤ inst.h - inst.y j + 1 / 2 from
      ⟨hmem.1, hmem.2.1, by linarith [hmem.2.2.2], by linarith [hmem.2.2.1]⟩)
  · refine ⟨h1, h2, fun j hbj hmem ↦ h3 j.rev hbj ?_⟩
    exact ⟨hmem.1, hmem.2.1, by linarith [hmem.2.2.2], by linarith [hmem.2.2.1]⟩

/-- `reflectY` preserves `visiblePerimeter`. -/
theorem reflectY_visiblePerimeter (L : Layout inst) (i : Fin n) :
    L.reflectY.visiblePerimeter i = L.visiblePerimeter i.rev := by
  rw [L.reflectY.visiblePerimeter_eq_sum, L.visiblePerimeter_eq_sum,
    reflectY_visibleLeftLen, reflectY_visibleRightLen,
    L.reflectY.visibleBottomLen_eq_volume, reflectY_visibleBottomSet, ← L.visibleTopLen_eq_volume,
    L.reflectY.visibleTopLen_eq_volume, reflectY_visibleTopSet, ← L.visibleBottomLen_eq_volume]
  ring

/-- `reflectY` preserves `squareGap`. -/
theorem reflectY_squareGap (L : Layout inst) (i : Fin n) :
    L.reflectY.squareGap i = L.squareGap i.rev := by
  rw [L.reflectY.squareGap_eq_sub, L.squareGap_eq_sub, reflectY_visiblePerimeter]

/-- `reflectY` preserves layout `gap`. -/
theorem reflectY_gap (L : Layout inst) (hn : 0 < n) : L.reflectY.gap hn = L.gap hn := by
  apply le_antisymm
  · rw [L.le_gap_iff]
    intro i
    have h := L.reflectY.gap_le hn i.rev
    simpa [reflectY_squareGap] using h
  · rw [L.reflectY.le_gap_iff]
    intro i
    rw [reflectY_squareGap]
    exact L.gap_le hn i.rev

/-- `reflectY` swaps bottom/top corners while preserving `IsBadSquare`. -/
theorem reflectY_isBadSquare_iff (L : Layout inst) (i : Fin n) :
    L.reflectY.IsBadSquare i ↔ L.IsBadSquare i.rev := by
  let flip : Corner ≃ Corner :=
    { toFun := fun c ↦ match c with
        | .bottomLeft => .topLeft
        | .bottomRight => .topRight
        | .topLeft => .bottomLeft
        | .topRight => .bottomRight
      invFun := fun c ↦ match c with
        | .bottomLeft => .topLeft
        | .bottomRight => .topRight
        | .topLeft => .bottomLeft
        | .topRight => .bottomRight
      left_inv := fun c ↦ by cases c <;> rfl
      right_inv := fun c ↦ by cases c <;> rfl }
  have hcov : ∀ c, L.reflectY.cornerCovered i c ↔ L.cornerCovered i.rev (flip c) := by
    intro c
    cases c
    · change L.reflectY.cornerCovered i .bottomLeft ↔ L.cornerCovered i.rev .topLeft
      rw [cornerCovered_bottomLeft_iff, cornerCovered_topLeft_iff]
      simp only [reflectY, StripInstance.reflectY, Layout.behind_iff, Equiv.trans_apply,
        Fin.revPerm_apply]
      constructor
      · rintro ⟨j, hbj, hx, hy1, hy2⟩
        exact ⟨j.rev, hbj, hx, by linarith, by linarith⟩
      · rintro ⟨j, hbj, hx, hy1, hy2⟩
        exact ⟨j.rev, by simpa using hbj, by simpa using hx, by simpa using by linarith,
          by simpa using by linarith⟩
    · change L.reflectY.cornerCovered i .bottomRight ↔ L.cornerCovered i.rev .topRight
      rw [cornerCovered_bottomRight_iff, cornerCovered_topRight_iff]
      simp only [reflectY, StripInstance.reflectY, Layout.behind_iff, Equiv.trans_apply,
        Fin.revPerm_apply]
      constructor
      · rintro ⟨j, hbj, hx, hy1, hy2⟩
        exact ⟨j.rev, hbj, hx, by linarith, by linarith⟩
      · rintro ⟨j, hbj, hx, hy1, hy2⟩
        exact ⟨j.rev, by simpa using hbj, by simpa using hx, by simpa using by linarith,
          by simpa using by linarith⟩
    · change L.reflectY.cornerCovered i .topLeft ↔ L.cornerCovered i.rev .bottomLeft
      rw [cornerCovered_topLeft_iff, cornerCovered_bottomLeft_iff]
      simp only [reflectY, StripInstance.reflectY, Layout.behind_iff, Equiv.trans_apply,
        Fin.revPerm_apply]
      constructor
      · rintro ⟨j, hbj, hx, hy1, hy2⟩
        exact ⟨j.rev, hbj, hx, by linarith, by linarith⟩
      · rintro ⟨j, hbj, hx, hy1, hy2⟩
        exact ⟨j.rev, by simpa using hbj, by simpa using hx, by simpa using by linarith,
          by simpa using by linarith⟩
    · change L.reflectY.cornerCovered i .topRight ↔ L.cornerCovered i.rev .bottomRight
      rw [cornerCovered_topRight_iff, cornerCovered_bottomRight_iff]
      simp only [reflectY, StripInstance.reflectY, Layout.behind_iff, Equiv.trans_apply,
        Fin.revPerm_apply]
      constructor
      · rintro ⟨j, hbj, hx, hy1, hy2⟩
        exact ⟨j.rev, hbj, hx, by linarith, by linarith⟩
      · rintro ⟨j, hbj, hx, hy1, hy2⟩
        exact ⟨j.rev, by simpa using hbj, by simpa using hx, by simpa using by linarith,
          by simpa using by linarith⟩
  rw [L.reflectY.isBadSquare_iff, L.isBadSquare_iff]
  constructor
  · rintro ⟨c₁, c₂, hne, hc₁, hc₂⟩
    exact ⟨flip c₁, flip c₂, flip.injective.ne hne, (hcov c₁).mp hc₁, (hcov c₂).mp hc₂⟩
  · rintro ⟨c₁, c₂, hne, hc₁, hc₂⟩
    exact ⟨flip.symm c₁, flip.symm c₂, flip.symm.injective.ne hne,
      (hcov _).mpr (by simpa using hc₁), (hcov _).mpr (by simpa using hc₂)⟩

end Reflections

section Sublayout

/-- Build the induced rank permutation on `Fin m` from an injective embedding `e : Fin m → Fin n`
and a rank permutation `rank : Equiv.Perm (Fin n)`. -/
noncomputable def restrictRank {m n : ℕ} (e : Fin m → Fin n) (he : Function.Injective e)
    (rank : Equiv.Perm (Fin n)) : Equiv.Perm (Fin m) :=
  let f : Fin m ↪ Fin n := ⟨fun a ↦ rank (e a), rank.injective.comp he⟩
  (Equiv.ofBijective (fun a : Fin m ↦ (⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩ :
    Finset.univ.image f)) ⟨fun a b h ↦ f.injective (Subtype.ext_iff.mp h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨a, rfl⟩⟩).trans
    (Finset.orderIsoOfFin (Finset.univ.image f) (by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin])).symm.toEquiv

/-- `restrictRank` preserves strict rank comparison. -/
theorem restrictRank_lt_iff {m n : ℕ} (e : Fin m → Fin n) (he : Function.Injective e)
    (rank : Equiv.Perm (Fin n)) (a b : Fin m) :
    restrictRank e he rank a < restrictRank e he rank b ↔ rank (e a) < rank (e b) := by
  unfold restrictRank
  simp only [Equiv.trans_apply, OrderIso.toEquiv_symm]
  let f : Fin m ↪ Fin n := ⟨fun x ↦ rank (e x), rank.injective.comp he⟩
  let iso := (Finset.orderIsoOfFin (Finset.univ.image f) (by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin])).symm
  change iso ⟨f a, _⟩ < iso ⟨f b, _⟩ ↔ f a < f b
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, iso.le_iff_le, iso.le_iff_le]
  rfl

/-- Restrict a layout `L` to a sub-instance `inst'` embedded via an injective map
`e : Fin m → Fin n` with uniform vertical shift. -/
noncomputable def restrict {m n : ℕ} {inst : StripInstance n} {inst' : StripInstance m}
    (L : Layout inst) (e : Fin m → Fin n) (he : Function.Injective e)
    (hw : inst.w = inst'.w) : Layout inst' where
  x a := L.x (e a)
  rank := restrictRank e he L.rank
  hx_lo a := L.hx_lo (e a)
  hx_hi a := hw ▸ L.hx_hi (e a)

/-- `restrict` preserves `behind` along `e`. -/
theorem restrict_behind_iff {m n : ℕ} {inst : StripInstance n} {inst' : StripInstance m}
    (L : Layout inst) (e : Fin m → Fin n) (he : Function.Injective e)
    (hw : inst.w = inst'.w) (a b : Fin m) :
    (L.restrict e he hw).behind a b ↔ L.behind (e a) (e b) := by
  rw [(L.restrict e he hw).behind_iff, L.behind_iff]
  exact restrictRank_lt_iff e he L.rank a b

/-- Removing squares can only increase or preserve each square's visible perimeter. -/
theorem visiblePerimeter_le_restrict {m n : ℕ} {inst : StripInstance n} {inst' : StripInstance m}
    (L : Layout inst) (e : Fin m → Fin n) (he : Function.Injective e)
    (hw : inst.w = inst'.w) (shift : ℝ) (hy : ∀ a, inst'.y a = inst.y (e a) - shift)
    (a : Fin m) :
    L.visiblePerimeter (e a) ≤ (L.restrict e he hw).visiblePerimeter a := by
  have hfinL : volume ((L.restrict e he hw).visibleLeftSet a) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; simp)
      (measure_mono ((L.restrict e he hw).visibleLeftSet_subset a))
  have hfinR : volume ((L.restrict e he hw).visibleRightSet a) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; simp)
      (measure_mono ((L.restrict e he hw).visibleRightSet_subset a))
  have hfinB : volume ((L.restrict e he hw).visibleBottomSet a) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; simp)
      (measure_mono ((L.restrict e he hw).visibleBottomSet_subset a))
  have hfinT : volume ((L.restrict e he hw).visibleTopSet a) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; simp)
      (measure_mono ((L.restrict e he hw).visibleTopSet_subset a))
  have hL : L.visibleLeftLen (e a) ≤ (L.restrict e he hw).visibleLeftLen a := by
    rw [L.visibleLeftLen_eq_volume, (L.restrict e he hw).visibleLeftLen_eq_volume]
    have hshift : volume.real (L.visibleLeftSet (e a)) =
        volume.real ((fun t : ℝ ↦ t + shift) ⁻¹' L.visibleLeftSet (e a)) := by
      simp [Measure.real, MeasureTheory.measure_preimage_add_right]
    rw [hshift]
    apply ENNReal.toReal_mono hfinL
    apply measure_mono
    intro t ht
    have ht' := L.mem_visibleLeftSet_iff.mp ht
    rw [(L.restrict e he hw).mem_visibleLeftSet_iff]
    refine ⟨by linarith [ht'.1, hy a], by linarith [ht'.2.1, hy a], fun b hba hmem ↦ ?_⟩
    have hbe : L.behind (e a) (e b) := (L.restrict_behind_iff e he hw a b).mp hba
    have hm := (L.restrict e he hw).mem_square_iff.mp hmem
    exact ht'.2.2 (e b) hbe (L.mem_square_iff.mpr
      ⟨hm.1, hm.2.1, by linarith [hm.2.2.1, hy b], by linarith [hm.2.2.2, hy b]⟩)
  have hR : L.visibleRightLen (e a) ≤ (L.restrict e he hw).visibleRightLen a := by
    rw [L.visibleRightLen_eq_volume, (L.restrict e he hw).visibleRightLen_eq_volume]
    have hshift : volume.real (L.visibleRightSet (e a)) =
        volume.real ((fun t : ℝ ↦ t + shift) ⁻¹' L.visibleRightSet (e a)) := by
      simp [Measure.real, MeasureTheory.measure_preimage_add_right]
    rw [hshift]
    apply ENNReal.toReal_mono hfinR
    apply measure_mono
    intro t ht
    have ht' := L.mem_visibleRightSet_iff.mp ht
    rw [(L.restrict e he hw).mem_visibleRightSet_iff]
    refine ⟨by linarith [ht'.1, hy a], by linarith [ht'.2.1, hy a], fun b hba hmem ↦ ?_⟩
    have hbe : L.behind (e a) (e b) := (L.restrict_behind_iff e he hw a b).mp hba
    have hm := (L.restrict e he hw).mem_square_iff.mp hmem
    exact ht'.2.2 (e b) hbe (L.mem_square_iff.mpr
      ⟨hm.1, hm.2.1, by linarith [hm.2.2.1, hy b], by linarith [hm.2.2.2, hy b]⟩)
  have hB : L.visibleBottomLen (e a) ≤ (L.restrict e he hw).visibleBottomLen a := by
    rw [L.visibleBottomLen_eq_volume, (L.restrict e he hw).visibleBottomLen_eq_volume]
    apply ENNReal.toReal_mono hfinB
    apply measure_mono
    intro t ht
    have ht' := L.mem_visibleBottomSet_iff.mp ht
    rw [(L.restrict e he hw).mem_visibleBottomSet_iff]
    refine ⟨ht'.1, ht'.2.1, fun b hba hmem ↦ ?_⟩
    have hbe : L.behind (e a) (e b) := (L.restrict_behind_iff e he hw a b).mp hba
    have hm := (L.restrict e he hw).mem_square_iff.mp hmem
    exact ht'.2.2 (e b) hbe (L.mem_square_iff.mpr
      ⟨hm.1, hm.2.1, by linarith [hm.2.2.1, hy a, hy b], by linarith [hm.2.2.2, hy a, hy b]⟩)
  have hT : L.visibleTopLen (e a) ≤ (L.restrict e he hw).visibleTopLen a := by
    rw [L.visibleTopLen_eq_volume, (L.restrict e he hw).visibleTopLen_eq_volume]
    apply ENNReal.toReal_mono hfinT
    apply measure_mono
    intro t ht
    have ht' := L.mem_visibleTopSet_iff.mp ht
    rw [(L.restrict e he hw).mem_visibleTopSet_iff]
    refine ⟨ht'.1, ht'.2.1, fun b hba hmem ↦ ?_⟩
    have hbe : L.behind (e a) (e b) := (L.restrict_behind_iff e he hw a b).mp hba
    have hm := (L.restrict e he hw).mem_square_iff.mp hmem
    exact ht'.2.2 (e b) hbe (L.mem_square_iff.mpr
      ⟨hm.1, hm.2.1, by linarith [hm.2.2.1, hy a, hy b], by linarith [hm.2.2.2, hy a, hy b]⟩)
  rw [L.visiblePerimeter_eq_sum, (L.restrict e he hw).visiblePerimeter_eq_sum]
  linarith

/-- Removing squares can only increase or preserve the layout gap. -/
theorem gap_le_restrict {m n : ℕ} {inst : StripInstance n} {inst' : StripInstance m}
    (L : Layout inst) (hn : 0 < n) (hm : 0 < m)
    (e : Fin m → Fin n) (he : Function.Injective e)
    (hw : inst.w = inst'.w) (shift : ℝ) (hy : ∀ a, inst'.y a = inst.y (e a) - shift) :
    L.gap hn ≤ (L.restrict e he hw).gap hm := by
  rw [(L.restrict e he hw).le_gap_iff]
  intro a
  have h1 := L.gap_le hn (e a)
  have h2 := L.visiblePerimeter_le_restrict e he hw shift hy a
  rw [L.squareGap_eq_sub] at h1
  rw [(L.restrict e he hw).squareGap_eq_sub]
  linarith

end Sublayout

section ProperStaircase

/-- Exact gap of a non-top square `i` in a proper up-right staircase when the next square
`i + 1` overlaps vertically (`y (i + 1) ≤ y i + 1`). -/
theorem squareGap_properStaircaseUpRight (L : Layout inst)
    (hL : L.IsProperStaircaseUpRight) {i : Fin n} (hi : i.1 + 1 < n)
    (hdy : inst.y ⟨i.1 + 1, hi⟩ ≤ inst.y i + 1) :
    L.squareGap i = (L.x ⟨i.1 + 1, hi⟩ - L.x i) + (inst.y ⟨i.1 + 1, hi⟩ - inst.y i) := by
  have hL' := L.isProperStaircaseUpRight_iff.mp hL
  let j : Fin n := ⟨i.1 + 1, hi⟩
  have hij : i < j := Nat.lt_succ_self i.1
  have hbj : L.behind i j := by
    rw [L.behind_iff, hL'.2 i, hL'.2 j]
    exact hij
  have hxj : L.x i < L.x j := hL'.1 hij
  have hyj : inst.y i < inst.y j := inst.hy_strictMono hij
  have hLeft : L.visibleLeftLen i = 1 :=
    L.visibleLeftLen_eq_one_of_forall fun r hbr hxr ↦ by
      have hir : i < r := by
        rw [L.behind_iff, hL'.2 i, hL'.2 r] at hbr
        exact hbr
      exfalso
      linarith [hL'.1 hir]
  have hBot : L.visibleBottomLen i = 1 :=
    L.visibleBottomLen_eq_one_of_forall fun r hbr hyr ↦ by
      have hir : i < r := by
        rw [L.behind_iff, hL'.2 i, hL'.2 r] at hbr
        exact hbr
      exfalso
      linarith [inst.hy_strictMono hir]
  have hRight : L.visibleRightLen i = inst.y j - inst.y i := by
    apply le_antisymm (L.visibleRightLen_le_sub_of_above hbj (le_of_lt hxj) hyj)
    have hge := L.le_visibleRightLen_of_Ioo (i := i)
      (a := inst.y i - 1 / 2) (b := inst.y j - 1 / 2) le_rfl (by linarith) (fun r hbr _ ↦ by
        have hir : i < r := by
          rw [L.behind_iff, hL'.2 i, hL'.2 r] at hbr
          exact hbr
        have hjr : j ≤ r := Nat.succ_le_of_lt hir
        constructor
        · intro hyr; exfalso; linarith [inst.hy_strictMono hir]
        · intro _; linarith [inst.hy_strictMono.monotone hjr])
    linarith
  have hTop : L.visibleTopLen i = L.x j - L.x i := by
    apply le_antisymm (L.visibleTopLen_le_sub_of_right hbj (le_of_lt hxj) hyj hdy)
    have hge := L.le_visibleTopLen_of_Ioo (i := i)
      (a := L.x i - 1 / 2) (b := L.x j - 1 / 2) le_rfl (by linarith [L.x_sub_le_one j i])
      (fun r hbr _ _ ↦ by
        have hir : i < r := by
          rw [L.behind_iff, hL'.2 i, hL'.2 r] at hbr
          exact hbr
        have hjr : j ≤ r := Nat.succ_le_of_lt hir
        constructor
        · intro hxr; exfalso; linarith [hL'.1 hir]
        · intro _; linarith [hL'.1.monotone hjr])
    linarith
  rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum]
  linarith

/-- Lower bound on the gap of any non-top square in a proper up-right staircase, valid for
arbitrary strip height `h > 1` (whether or not `y (i + 1) ≤ y i + 1`). -/
theorem squareGap_ge_properStaircaseUpRight (L : Layout inst)
    (hL : L.IsProperStaircaseUpRight) {i : Fin n} (hi : i.1 + 1 < n) :
    (L.x ⟨i.1 + 1, hi⟩ - L.x i) + min 1 (inst.y ⟨i.1 + 1, hi⟩ - inst.y i) ≤ L.squareGap i := by
  have hL' := L.isProperStaircaseUpRight_iff.mp hL
  let j : Fin n := ⟨i.1 + 1, hi⟩
  by_cases hdy : inst.y j ≤ inst.y i + 1
  · rw [L.squareGap_properStaircaseUpRight hL hi hdy, min_eq_right (by linarith)]
  · push Not at hdy
    have hLeft : L.visibleLeftLen i = 1 :=
      L.visibleLeftLen_eq_one_of_forall fun r hbr hxr ↦ by
        have hir : i < r := by rw [L.behind_iff, hL'.2 i, hL'.2 r] at hbr; exact hbr
        exfalso; linarith [hL'.1 hir]
    have hBot : L.visibleBottomLen i = 1 :=
      L.visibleBottomLen_eq_one_of_forall fun r hbr hyr ↦ by
        have hir : i < r := by rw [L.behind_iff, hL'.2 i, hL'.2 r] at hbr; exact hbr
        exfalso; linarith [inst.hy_strictMono hir]
    have hRight : L.visibleRightLen i = 1 :=
      L.visibleRightLen_eq_one_of_forall fun r hbr _ ↦ by
        have hir : i < r := by rw [L.behind_iff, hL'.2 i, hL'.2 r] at hbr; exact hbr
        have hjr : j ≤ r := Nat.succ_le_of_lt hir
        rw [abs_of_pos (by linarith [inst.hy_strictMono hir])]
        linarith [inst.hy_strictMono.monotone hjr]
    have hTop : L.visibleTopLen i = 1 :=
      L.visibleTopLen_eq_one_of_forall fun r hbr _ ↦ by
        have hir : i < r := by rw [L.behind_iff, hL'.2 i, hL'.2 r] at hbr; exact hbr
        have hjr : j ≤ r := Nat.succ_le_of_lt hir
        linarith [inst.hy_strictMono.monotone hjr]
    rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum, hLeft, hBot, hRight, hTop,
      min_eq_left (by linarith)]
    linarith [L.x_sub_le_one j i]

end ProperStaircase

end Layout

section SupGap

variable {n : ℕ} (inst : StripInstance n)

/-- The set of gaps of all layouts is bounded above by `2`. -/
theorem StripInstance.bddAbove_gapRange (hn : 0 < n) :
    BddAbove (Set.range fun L : Layout inst ↦ L.gap hn) :=
  ⟨2, fun _ ⟨L, hL⟩ ↦ hL ▸ L.gap_le_two hn⟩

/-- Every layout has gap at most `inst.supGap hn`. -/
theorem Layout.gap_le_supGap {inst : StripInstance n} (L : Layout inst) (hn : 0 < n) :
    L.gap hn ≤ inst.supGap hn := by
  rw [inst.supGap_eq]
  exact le_csSup (inst.bddAbove_gapRange hn) ⟨L, rfl⟩

/-- Any layout exists (e.g., placing all squares at `x = 1/2` with identity rank). -/
noncomputable def StripInstance.trivialLayout : Layout inst where
  x _ := 1 / 2
  rank := Equiv.refl (Fin n)
  hx_lo _ := le_rfl
  hx_hi _ := by linarith [inst.hw_gt]

/-- `inst.supGap hn` is at most any upper bound valid for all layouts. -/
theorem StripInstance.supGap_le (hn : 0 < n) {c : ℝ} (h : ∀ L : Layout inst, L.gap hn ≤ c) :
    inst.supGap hn ≤ c := by
  rw [inst.supGap_eq]
  exact csSup_le ⟨_, ⟨inst.trivialLayout, rfl⟩⟩ fun _ ⟨L, hL⟩ ↦ hL ▸ h L

end SupGap

end Papers.arxiv_2310_01147
