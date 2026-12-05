module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-!
# Axis-Parallel Rectangle Packing

Local formalization of axis-parallel rectangle packing inside `[0, W] × [0, H]` and its
total-area upper bound `∑ i ∈ s, w i * h i ≤ W * H`.
-/

@[expose] public section

namespace Papers.arxiv_2309_02453.EuclideanGeometry

open MeasureTheory

/-- A family of axis-parallel rectangles with widths `w`, heights `h`, and bottom-left corners
`(x i, y i)` forms an axis-parallel rectangle packing inside `[0, W] × [0, H]` if `0 ≤ W`,
`0 ≤ H`, every positive-area rectangle lies inside `[0, W] × [0, H]`, and any two distinct
positive-area rectangles are separated along the `x`- or `y`-axis. -/
def IsAxisParallelRectPacking {ι : Type*} (w h : ι → ℝ) (W H : ℝ) (x y : ι → ℝ) : Prop :=
  0 ≤ W ∧ 0 ≤ H ∧
  (∀ i, 0 < w i ∧ 0 < h i →
    0 ≤ x i ∧ x i + w i ≤ W ∧ 0 ≤ y i ∧ y i + h i ≤ H) ∧
  (∀ i j, i ≠ j → 0 < w i ∧ 0 < h i → 0 < w j ∧ 0 < h j →
    x i + w i ≤ x j ∨ x j + w j ≤ x i ∨ y i + h i ≤ y j ∨ y j + h j ≤ y i)

/-- The total area of any finite subset of nonnegative-dimension rectangles in an axis-parallel
rectangle packing inside `[0, W] × [0, H]` is at most `W * H`. -/
theorem sum_mul_le_mul_of_isAxisParallelRectPacking {ι : Type*} {w h : ι → ℝ} {W H : ℝ}
    {x y : ι → ℝ} (hpack : IsAxisParallelRectPacking w h W H x y) (s : Finset ι)
    (hnn : ∀ i ∈ s, 0 ≤ w i ∧ 0 ≤ h i) :
    ∑ i ∈ s, w i * h i ≤ W * H := by
  classical
  let sPos : Finset ι := s.filter fun i ↦ 0 < w i ∧ 0 < h i
  have hsum_eq : ∑ i ∈ s, w i * h i = ∑ i ∈ sPos, w i * h i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    split_ifs with hpos
    · rfl
    · rcases not_and_or.mp hpos with hw | hh
      · have hw0 : w i = 0 := le_antisymm (le_of_not_gt hw) (hnn i hi).1
        simp [hw0]
      · have hh0 : h i = 0 := le_antisymm (le_of_not_gt hh) (hnn i hi).2
        simp [hh0]
  rw [hsum_eq]
  let R : ι → Set (ℝ × ℝ) := fun i ↦
    Set.Ioo (x i) (x i + w i) ×ˢ Set.Ioo (y i) (y i + h i)
  let B : Set (ℝ × ℝ) := Set.Ioo 0 W ×ˢ Set.Ioo 0 H
  have hmeas : ∀ i ∈ sPos, MeasurableSet (R i) := fun _ _ ↦
    measurableSet_Ioo.prod measurableSet_Ioo
  have hdisj : (sPos : Set ι).PairwiseDisjoint R := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro p hpi hpj
    have hiPos : 0 < w i ∧ 0 < h i := (Finset.mem_filter.mp hi).2
    have hjPos : 0 < w j ∧ 0 < h j := (Finset.mem_filter.mp hj).2
    rcases hpack.2.2.2 i j hij hiPos hjPos with h1 | h2 | h3 | h4
    · linarith [hpi.1.2, hpj.1.1]
    · linarith [hpj.1.2, hpi.1.1]
    · linarith [hpi.2.2, hpj.2.1]
    · linarith [hpj.2.2, hpi.2.1]
  have hsub : (⋃ i ∈ sPos, R i) ⊆ B := by
    refine Set.iUnion₂_subset fun i hi p hp ↦ ?_
    have hbox := hpack.2.2.1 i (Finset.mem_filter.mp hi).2
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hvolR : ∀ i ∈ sPos, volume (R i) = ENNReal.ofReal (w i * h i) := by
    intro i hi
    have hiPos : 0 < w i ∧ 0 < h i := (Finset.mem_filter.mp hi).2
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      add_sub_cancel_left, add_sub_cancel_left, ← ENNReal.ofReal_mul hiPos.1.le]
  have hvolB : volume B = ENNReal.ofReal (W * H) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      sub_zero, sub_zero, ← ENNReal.ofReal_mul hpack.1]
  have hle : ENNReal.ofReal (∑ i ∈ sPos, w i * h i) ≤ ENNReal.ofReal (W * H) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i hi ↦
      mul_nonneg (Finset.mem_filter.mp hi).2.1.le (Finset.mem_filter.mp hi).2.2.le)]
    calc ∑ i ∈ sPos, ENNReal.ofReal (w i * h i)
        = ∑ i ∈ sPos, volume (R i) := Finset.sum_congr rfl fun i hi ↦ (hvolR i hi).symm
      _ = volume (⋃ i ∈ sPos, R i) := (measure_biUnion_finset hdisj hmeas).symm
      _ ≤ volume B := measure_mono hsub
      _ = ENNReal.ofReal (W * H) := hvolB
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hpack.1 hpack.2.1)).mp hle

end Papers.arxiv_2309_02453.EuclideanGeometry
