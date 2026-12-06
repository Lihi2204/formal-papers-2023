/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Teresa Chiri, Kenneth D Czuprynski,
   Ludmil T Zikatanov, "Weakly coupled systems of eikonal equations in path-planning problems"
   (arXiv metadata title: "Weakly coupled systems of eikonal equations for autonomous vehicles"),
   arXiv:2310.02966v2, https://arxiv.org/abs/2310.02966v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Clamping Projection and Banach Fixed-Point Singular Supersolution on `[0, 1]`

This module constructs the unit-interval clamping projection (`clamp01`) and a self-similar
Banach fixed-point singular supersolution (`cantorSuper`) on `[0, 1]` satisfying
`cantorSuper' x = 2 * dist(x, C)^(-1/4)` on `(0, 1) \ C` while admitting no differentiable
touching from below at any interior point `x ∈ C ∩ (0, 1)`. Together with `TauCeti.cantorFunction`,
these serve as the sub- and supersolution pair in `errata_cp_counterexample_non_lipschitz_speed`
(`Errata.lean`).

## Main declarations

* `Papers.arxiv_2310_02966.clamp01`, `Papers.arxiv_2310_02966.clamp01_mem_Icc`,
  `Papers.arxiv_2310_02966.clamp01_eq_self`, `Papers.arxiv_2310_02966.continuous_clamp01`,
  `Papers.arxiv_2310_02966.monotone_clamp01`.
* `Papers.arxiv_2310_02966.middleThirdAntideriv`, `Papers.arxiv_2310_02966.cantorSuper`,
  `Papers.arxiv_2310_02966.continuous_cantorSuper`,
  `Papers.arxiv_2310_02966.cantorSuper_zero`, `Papers.arxiv_2310_02966.cantorSuper_one_pos`,
  `Papers.arxiv_2310_02966.cantorSuper_one_third`,
  `Papers.arxiv_2310_02966.monotoneOn_cantorSuper`,
  `Papers.arxiv_2310_02966.hasDerivAt_cantorSuper_of_notMem`,
  `Papers.arxiv_2310_02966.deriv_cantorSuper`,
  `Papers.arxiv_2310_02966.contDiffOn_cantorSuper`,
  `Papers.arxiv_2310_02966.cantorSuper_not_touchesFromBelow`.

## Source correspondence

Supporting analysis for the Hölder-speed counterexample to Theorem 1 (Comparison Principle,
Section III) of `arXiv:2310.02966v2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02966

open Filter Metric Set Topology

private lemma ite_true_eq {α : Sort*} {P : Prop} [Decidable P] (a b : α) (h : P) :
    (if P then a else b) = a := by split_ifs; rfl

private lemma ite_false_eq {α : Sort*} {P : Prop} [Decidable P] (a b : α) (h : ¬ P) :
    (if P then a else b) = b := by split_ifs; rfl

/-! ### 1. Unit-Interval Clamping and Piecewise-Thirds Helpers -/

section IntervalHelpers

private lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet :=
  Set.mem_iInter.mpr fun n ↦ by
    induction n with
    | zero => exact ⟨zero_le_one, le_rfl⟩
    | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

private lemma one_third_mem_cantorSet : (1 / 3 : ℝ) ∈ cantorSet := by
  rw [cantorSet_eq_union_halves]; exact Or.inl ⟨1, one_mem_cantorSet, by norm_num⟩

private lemma two_thirds_mem_cantorSet : (2 / 3 : ℝ) ∈ cantorSet := by
  rw [cantorSet_eq_union_halves]; exact Or.inr ⟨0, zero_mem_cantorSet, by norm_num⟩

private lemma one_third_mem_preCantorSet (n : ℕ) : (1 / 3 : ℝ) ∈ preCantorSet n :=
  Set.mem_iInter.mp one_third_mem_cantorSet n

private lemma two_thirds_mem_preCantorSet (n : ℕ) : (2 / 3 : ℝ) ∈ preCantorSet n :=
  Set.mem_iInter.mp two_thirds_mem_cantorSet n

/-- Clamping projection `x ↦ max 0 (min 1 x)` onto the unit interval `[0, 1]`. -/
@[expose, nolint defsWithUnderscore]
def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Definitional unfolding of `clamp01`. -/
theorem clamp01_def (x : ℝ) : clamp01 x = max 0 (min 1 x) := rfl

@[simp, grind =]
theorem clamp01_apply (x : ℝ) : clamp01 x = max 0 (min 1 x) := rfl

/-- `clamp01 x` always lies in `Set.Icc 0 1`. -/
theorem clamp01_mem_Icc (x : ℝ) : clamp01 x ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [clamp01, mem_Icc, le_max_iff, le_refl, true_or, max_le_iff, zero_le_one,
    min_le_iff, and_self]

/-- On `Set.Icc 0 1`, `clamp01` acts as the identity. -/
theorem clamp01_eq_self {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clamp01 x = x := by
  simp [clamp01, min_eq_right hx.2, max_eq_right hx.1]

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

theorem monotone_clamp01 : Monotone clamp01 :=
  fun _ _ hxy ↦ max_le_max le_rfl (min_le_min le_rfl hxy)

private def piecewiseThirds (f₁ f₂ f₃ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then f₁ x else if x ≤ 2 / 3 then f₂ x else f₃ x

private lemma eqOn_piecewiseThirds_left (f₁ f₂ f₃ : ℝ → ℝ) :
    Set.EqOn (piecewiseThirds f₁ f₂ f₃) f₁ (Set.Iic (1 / 3)) := fun _ hx ↦ ite_true_eq _ _ hx

private lemma eqOn_piecewiseThirds_mid {f₁ f₂ f₃ : ℝ → ℝ} (h13 : f₁ (1 / 3) = f₂ (1 / 3)) :
    Set.EqOn (piecewiseThirds f₁ f₂ f₃) f₂ (Set.Icc (1 / 3) (2 / 3)) := fun x hx ↦ by
  dsimp only [piecewiseThirds]; split_ifs with h1 h2
  · rw [le_antisymm h1 hx.1, h13]
  · rfl
  · exact absurd hx.2 h2

private lemma eqOn_piecewiseThirds_right {f₁ f₂ f₃ : ℝ → ℝ} (h23 : f₂ (2 / 3) = f₃ (2 / 3)) :
    Set.EqOn (piecewiseThirds f₁ f₂ f₃) f₃ (Set.Ici (2 / 3)) := fun x hx ↦ by
  have hx' : (2 / 3 : ℝ) ≤ x := hx; dsimp only [piecewiseThirds]; split_ifs with h1 h2
  · linarith
  · rw [le_antisymm h2 hx', h23]
  · rfl

private lemma continuous_piecewiseThirds {f₁ f₂ f₃ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Iic (1 / 3))) (hf₂ : ContinuousOn f₂ (Set.Icc (1 / 3) (2 / 3)))
    (hf₃ : ContinuousOn f₃ (Set.Ici (2 / 3)))
    (h13 : f₁ (1 / 3) = f₂ (1 / 3)) (h23 : f₂ (2 / 3) = f₃ (2 / 3)) :
    Continuous (piecewiseThirds f₁ f₂ f₃) := by
  rw [← continuousOn_univ]
  have huniv : (Set.Iic (1 / 3 : ℝ) ∪ Set.Icc (1 / 3) (2 / 3)) ∪ Set.Ici (2 / 3) = Set.univ := by
    ext x; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    exact (le_total x (1 / 3)).elim (fun h ↦ Or.inl (Or.inl h)) fun h1 ↦
      (le_total x (2 / 3)).elim (fun h2 ↦ Or.inl (Or.inr ⟨h1, h2⟩)) Or.inr
  rw [← huniv]
  exact ((hf₁.congr (eqOn_piecewiseThirds_left f₁ f₂ f₃)).union_of_isClosed
    (hf₂.congr (eqOn_piecewiseThirds_mid h13)) isClosed_Iic isClosed_Icc).union_of_isClosed
    (hf₃.congr (eqOn_piecewiseThirds_right h23)) (isClosed_Iic.union isClosed_Icc) isClosed_Ici

private lemma monotone_piecewiseThirds {f₁ f₂ f₃ : ℝ → ℝ}
    (hf₁ : MonotoneOn f₁ (Set.Iic (1 / 3))) (hf₂ : MonotoneOn f₂ (Set.Icc (1 / 3) (2 / 3)))
    (hf₃ : MonotoneOn f₃ (Set.Ici (2 / 3)))
    (h13 : f₁ (1 / 3) = f₂ (1 / 3)) (h23 : f₂ (2 / 3) = f₃ (2 / 3)) :
    Monotone (piecewiseThirds f₁ f₂ f₃) := by
  have hIic23 : Set.Iic (1 / 3 : ℝ) ∪ Set.Icc (1 / 3) (2 / 3) = Set.Iic (2 / 3) := by
    ext x; simp only [mem_union, mem_Iic, mem_Icc]
    exact ⟨by rintro (h | ⟨_, h⟩) <;> linarith,
      fun h ↦ (le_total x (1 / 3)).elim Or.inl fun h1 ↦ Or.inr ⟨h1, h⟩⟩
  have hm12 : MonotoneOn (piecewiseThirds f₁ f₂ f₃) (Set.Iic (2 / 3)) := by
    rw [← hIic23]
    exact _root_.MonotoneOn.union_right (hf₁.congr (eqOn_piecewiseThirds_left f₁ f₂ f₃).symm)
      (hf₂.congr (eqOn_piecewiseThirds_mid h13).symm) isGreatest_Iic
      ⟨⟨le_rfl, by norm_num⟩, fun _ hy ↦ hy.1⟩
  rw [← monotoneOn_univ, ← Set.Iic_union_Ici (a := (2 / 3 : ℝ))]
  exact _root_.MonotoneOn.union_right hm12 (hf₃.congr (eqOn_piecewiseThirds_right h23).symm)
    isGreatest_Iic isLeast_Ici

end IntervalHelpers

/-! ### 2. Singular Supersolution via Banach Fixed Point -/

section SingularSupersolution

private lemma mem_cantorSet_le_or_ge {y : ℝ} (hy : y ∈ cantorSet) : y ≤ 1 / 3 ∨ 2 / 3 ≤ y := by
  rw [cantorSet_eq_union_halves] at hy
  rcases hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · exact Or.inl (by linarith [(cantorSet_subset_unitInterval hz).2])
  · exact Or.inr (by linarith [(cantorSet_subset_unitInterval hz).1])

private lemma infDist_cantorSet_middle {x : ℝ} (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 2 / 3) :
    Metric.infDist x cantorSet = min (x - 1 / 3) (2 / 3 - x) := by
  refine le_antisymm (le_min
    ((Metric.infDist_le_dist_of_mem one_third_mem_cantorSet).trans_eq
      (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]))
    ((Metric.infDist_le_dist_of_mem two_thirds_mem_cantorSet).trans_eq
      (by rw [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]))) ?_
  rw [Metric.le_infDist ⟨0, zero_mem_cantorSet⟩]; intro y hy
  rcases mem_cantorSet_le_or_ge hy with hy1 | hy2
  · exact (min_le_left _ _).trans ((by linarith : x - 1 / 3 ≤ x - y).trans
      ((le_abs_self _).trans_eq (Real.dist_eq x y).symm))
  · exact (min_le_right _ _).trans ((by linarith : 2 / 3 - x ≤ -(x - y)).trans
      ((neg_le_abs _).trans_eq (Real.dist_eq x y).symm))

private lemma infDist_cantorSet_left {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3) :
    Metric.infDist x cantorSet = (1 / 3 : ℝ) * Metric.infDist (3 * x) cantorSet := by
  have hscale : ∀ z, dist x (z / 3) = (1 / 3 : ℝ) * dist (3 * x) z := fun z ↦ by
    rw [Real.dist_eq, Real.dist_eq, show x - z / 3 = (1 / 3) * (3 * x - z) by ring,
      abs_mul, abs_of_pos (by norm_num)]
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz, hz_eq⟩ :=
      isCompact_cantorSet.exists_infDist_eq_dist ⟨0, zero_mem_cantorSet⟩ (3 * x)
    exact (Metric.infDist_le_dist_of_mem (by
      rw [cantorSet_eq_union_halves]; exact Or.inl ⟨z, hz, rfl⟩)).trans_eq (by rw [hscale, hz_eq])
  · obtain ⟨y, hy, hy_eq⟩ := isCompact_cantorSet.exists_infDist_eq_dist ⟨0, zero_mem_cantorSet⟩ x
    rw [hy_eq]; rw [cantorSet_eq_union_halves] at hy
    rcases hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · have hle := Metric.infDist_le_dist_of_mem hz (x := 3 * x); rw [hscale]; linarith
    · have hz' := cantorSet_subset_unitInterval hz
      have h1 : (1 / 3 : ℝ) ≤ dist x ((2 + z) / 3) := by
        rw [Real.dist_eq]; exact le_trans (by linarith [hz'.1]) (neg_le_abs _)
      have h2 : Metric.infDist (3 * x) cantorSet ≤ 1 :=
        (Metric.infDist_le_dist_of_mem one_mem_cantorSet).trans_eq
          (by rw [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]) |>.trans (by linarith)
      linarith

private lemma infDist_cantorSet_right {x : ℝ} (hx2 : 2 / 3 ≤ x) (hx1 : x ≤ 1) :
    Metric.infDist x cantorSet = (1 / 3 : ℝ) * Metric.infDist (3 * x - 2) cantorSet := by
  have hscale : ∀ z, dist x ((2 + z) / 3) = (1 / 3 : ℝ) * dist (3 * x - 2) z := fun z ↦ by
    rw [Real.dist_eq, Real.dist_eq, show x - (2 + z) / 3 = (1 / 3) * ((3 * x - 2) - z) by ring,
      abs_mul, abs_of_pos (by norm_num)]
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz, hz_eq⟩ :=
      isCompact_cantorSet.exists_infDist_eq_dist ⟨0, zero_mem_cantorSet⟩ (3 * x - 2)
    exact (Metric.infDist_le_dist_of_mem (by
      rw [cantorSet_eq_union_halves]; exact Or.inr ⟨z, hz, rfl⟩)).trans_eq (by rw [hscale, hz_eq])
  · obtain ⟨y, hy, hy_eq⟩ := isCompact_cantorSet.exists_infDist_eq_dist ⟨0, zero_mem_cantorSet⟩ x
    rw [hy_eq]; rw [cantorSet_eq_union_halves] at hy
    rcases hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · have hz' := cantorSet_subset_unitInterval hz
      have h1 : (1 / 3 : ℝ) ≤ dist x (z / 3) := by
        rw [Real.dist_eq]; exact le_trans (by linarith [hz'.2]) (le_abs_self _)
      have h2 : Metric.infDist (3 * x - 2) cantorSet ≤ 1 :=
        (Metric.infDist_le_dist_of_mem zero_mem_cantorSet).trans_eq
          (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]) |>.trans (by linarith)
      linarith
    · have hle := Metric.infDist_le_dist_of_mem hz (x := 3 * x - 2); rw [hscale]; linarith

/-- Explicit antiderivative on `[1/3, 2/3]` of `2 * (Metric.infDist x {1/3, 2/3}) ^ (-1/4)`,
extended continuously by `0` on `(-∞, 1/3]` and constantly on `[2/3, ∞)`. -/
@[nolint defsWithUnderscore]
def middleThirdAntideriv (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then (8 / 3 : ℝ) * (max 0 (x - 1 / 3)) ^ ((3 : ℝ) / 4)
  else (16 / 3 : ℝ) * (1 / 6 : ℝ) ^ ((3 : ℝ) / 4) -
    (8 / 3 : ℝ) * (max 0 (2 / 3 - x)) ^ ((3 : ℝ) / 4)

private lemma middleThirdAntideriv_of_le_one_third {x : ℝ} (hx : x ≤ 1 / 3) :
    middleThirdAntideriv x = 0 := by
  rw [middleThirdAntideriv, ite_true_eq _ _ (by linarith),
    max_eq_left (by linarith), Real.zero_rpow (by norm_num), mul_zero]

private lemma middleThirdAntideriv_of_two_thirds_le {x : ℝ} (hx : 2 / 3 ≤ x) :
    middleThirdAntideriv x = (16 / 3 : ℝ) * (1 / 6 : ℝ) ^ ((3 : ℝ) / 4) := by
  rw [middleThirdAntideriv, ite_false_eq _ _ (by linarith),
    max_eq_left (by linarith), Real.zero_rpow (by norm_num), mul_zero, sub_zero]

private lemma middleThirdAntideriv_one_half :
    middleThirdAntideriv (1 / 2) = (8 / 3 : ℝ) * (1 / 6 : ℝ) ^ ((3 : ℝ) / 4) := by
  rw [middleThirdAntideriv, ite_true_eq _ _ (by norm_num),
    show (1 / 2 : ℝ) - 1 / 3 = 1 / 6 by norm_num, max_eq_right (by norm_num)]

private lemma middleThirdAntideriv_eqOn_Ici : Set.EqOn middleThirdAntideriv
    (fun z ↦ (16 / 3 : ℝ) * (1 / 6 : ℝ) ^ ((3 : ℝ) / 4) -
      (8 / 3 : ℝ) * (max 0 (2 / 3 - z)) ^ ((3 : ℝ) / 4)) (Set.Ici (1 / 2)) := fun z hz ↦ by
  rcases eq_or_lt_of_le hz with rfl | hz'
  · dsimp only; rw [middleThirdAntideriv_one_half, show (2 / 3 : ℝ) - 1 / 2 = 1 / 6 by norm_num,
      max_eq_right (by norm_num)]; ring
  · exact ite_false_eq _ _ (not_le.mpr hz')

private lemma continuous_middleThirdAntideriv : Continuous middleThirdAntideriv := by
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (1 / 2 : ℝ))]
  refine ContinuousOn.union_of_isClosed
    (ContinuousOn.congr (f := fun x : ℝ ↦ (8 / 3 : ℝ) * (max 0 (x - 1 / 3)) ^ ((3 : ℝ) / 4))
      (continuous_const.mul ((continuous_const.max (continuous_id.sub continuous_const)).rpow_const
        fun _ ↦ Or.inr (by norm_num))).continuousOn
      (fun y (hy : y ≤ 1 / 2) ↦ by
        dsimp only [middleThirdAntideriv]; split_ifs <;> simp_all))
    (ContinuousOn.congr (f := fun x : ℝ ↦ (16 / 3 : ℝ) * (1 / 6 : ℝ) ^ ((3 : ℝ) / 4) -
        (8 / 3 : ℝ) * (max 0 (2 / 3 - x)) ^ ((3 : ℝ) / 4))
      (continuous_const.sub (continuous_const.mul
        ((continuous_const.max (continuous_const.sub continuous_id)).rpow_const
          fun _ ↦ Or.inr (by norm_num)))).continuousOn middleThirdAntideriv_eqOn_Ici)
    isClosed_Iic isClosed_Ici

private lemma monotone_middleThirdAntideriv : Monotone middleThirdAntideriv := by
  rw [← monotoneOn_univ, ← Set.Iic_union_Ici (a := (1 / 2 : ℝ))]
  refine _root_.MonotoneOn.union_right ?_ ?_ isGreatest_Iic isLeast_Ici
  · intro x (hx : x ≤ 1 / 2) y (hy : y ≤ 1 / 2) hxy
    dsimp only [middleThirdAntideriv]; rw [ite_true_eq _ _ hx, ite_true_eq _ _ hy]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_max_left _ _) (max_le_max le_rfl (by linarith)) (by norm_num))
      (by norm_num)
  · intro x hx y hy hxy
    rw [middleThirdAntideriv_eqOn_Ici hx, middleThirdAntideriv_eqOn_Ici hy]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_max_left _ _) (max_le_max le_rfl (by linarith)) (by norm_num))
      (by norm_num)) _

private lemma hasDerivAt_middleThirdAntideriv_left {x : ℝ} (hx : 1 / 3 < x) :
    HasDerivAt (fun y ↦ (8 / 3 : ℝ) * (y - 1 / 3) ^ ((3 : ℝ) / 4))
      (2 * (x - 1 / 3) ^ (-(1 : ℝ) / 4)) x := by
  have h := (Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 4)
    (Or.inl (by linarith : x - 1 / 3 ≠ 0))).comp x ((hasDerivAt_id x).sub_const (1 / 3))
  have hval : (8 / 3 : ℝ) * ((3 : ℝ) / 4 * (x - 1 / 3) ^ ((3 : ℝ) / 4 - 1) * 1) =
      2 * (x - 1 / 3) ^ (-(1 : ℝ) / 4) := by
    have hexp : (3 : ℝ) / 4 - 1 = -(1 : ℝ) / 4 := by norm_num
    rw [hexp]; ring
  exact hval ▸ h.const_mul (8 / 3 : ℝ)

private lemma hasDerivAt_middleThirdAntideriv_right {x : ℝ} (hx : x < 2 / 3) :
    HasDerivAt (fun y ↦ (16 / 3 : ℝ) * (1 / 6 : ℝ) ^ ((3 : ℝ) / 4) -
        (8 / 3 : ℝ) * (2 / 3 - y) ^ ((3 : ℝ) / 4))
      (2 * (2 / 3 - x) ^ (-(1 : ℝ) / 4)) x := by
  have h := (Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 4)
    (Or.inl (by linarith : 2 / 3 - x ≠ 0))).comp x ((hasDerivAt_id x).const_sub (2 / 3))
  have hval : -((8 / 3 : ℝ) * ((3 : ℝ) / 4 * (2 / 3 - x) ^ ((3 : ℝ) / 4 - 1) * -1)) =
      2 * (2 / 3 - x) ^ (-(1 : ℝ) / 4) := by
    have hexp : (3 : ℝ) / 4 - 1 = -(1 : ℝ) / 4 := by norm_num
    rw [hexp]; ring
  exact hval ▸ (h.const_mul (8 / 3 : ℝ)).const_sub ((16 / 3 : ℝ) * (1 / 6 : ℝ) ^ ((3 : ℝ) / 4))

private lemma hasDerivAt_middleThirdAntideriv {x : ℝ} (hx1 : 1 / 3 < x) (hx2 : x < 2 / 3) :
    HasDerivAt middleThirdAntideriv (2 * (Metric.infDist x cantorSet) ^ (-(1 : ℝ) / 4)) x := by
  rw [infDist_cantorSet_middle (le_of_lt hx1) (le_of_lt hx2)]
  rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
  · rw [min_eq_left (by linarith)]
    exact (hasDerivAt_middleThirdAntideriv_left hx1).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hx1, hlt⟩) fun y hy ↦ by
        rw [middleThirdAntideriv, ite_true_eq _ _ (by linarith [hy.2]),
          max_eq_right (by linarith [hy.1])])
  · rw [show min ((1 / 2 : ℝ) - 1 / 3) (2 / 3 - 1 / 2) = 1 / 6 by norm_num]
    have hL : HasDerivWithinAt middleThirdAntideriv
        (2 * (1 / 6 : ℝ) ^ (-(1 : ℝ) / 4)) (Set.Iic (1 / 2)) (1 / 2) := by
      have h0 := hasDerivAt_middleThirdAntideriv_left (by norm_num : (1 / 3 : ℝ) < 1 / 2)
      rw [show (1 / 2 : ℝ) - 1 / 3 = 1 / 6 by norm_num] at h0
      exact h0.hasDerivWithinAt.congr_of_eventuallyEq
        (eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioc (1 / 3) (1 / 2), Ioc_mem_nhdsLE (by norm_num),
          fun y hy ↦ by rw [middleThirdAntideriv, ite_true_eq _ _ hy.2,
            max_eq_right (by linarith [hy.1])]⟩)
        (by rw [middleThirdAntideriv_one_half, show (1 / 2 : ℝ) - 1 / 3 = 1 / 6 by norm_num])
    have hR : HasDerivWithinAt middleThirdAntideriv
        (2 * (1 / 6 : ℝ) ^ (-(1 : ℝ) / 4)) (Set.Ici (1 / 2)) (1 / 2) := by
      have h0 := hasDerivAt_middleThirdAntideriv_right (by norm_num : (1 / 2 : ℝ) < 2 / 3)
      rw [show (2 / 3 : ℝ) - 1 / 2 = 1 / 6 by norm_num] at h0
      refine h0.hasDerivWithinAt.congr_of_eventuallyEq
        (eventuallyEq_iff_exists_mem.mpr ⟨Set.Ico (1 / 2) (2 / 3), Ico_mem_nhdsGE (by norm_num),
          fun y hy ↦ ?_⟩)
        (by rw [middleThirdAntideriv_one_half, show (2 / 3 : ℝ) - 1 / 2 = 1 / 6 by norm_num]; ring)
      rcases eq_or_lt_of_le hy.1 with rfl | hy1
      · dsimp only
        rw [middleThirdAntideriv_one_half, show (2 / 3 : ℝ) - 1 / 2 = 1 / 6 by norm_num]; ring
      · rw [middleThirdAntideriv, ite_false_eq _ _ (not_le.mpr hy1),
          max_eq_right (by linarith [hy.2])]
    exact (hL.union hR).hasDerivAt (by simp [Set.Iic_union_Ici])
  · rw [min_eq_right (by linarith)]
    exact (hasDerivAt_middleThirdAntideriv_right hx2).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hgt, hx2⟩) fun y hy ↦ by
        rw [middleThirdAntideriv, ite_false_eq _ _ (not_le.mpr hy.1),
          max_eq_right (by linarith [hy.2])])

private def alphaSuper : ℝ := (3 : ℝ) ^ (-(3 : ℝ) / 4)

private lemma alphaSuper_pos : 0 < alphaSuper := by dsimp only [alphaSuper]; positivity

private lemma alphaSuper_lt_half : alphaSuper < 1 / 2 := by
  have hpow : alphaSuper ^ 4 < (1 / 2 : ℝ) ^ 4 := by
    dsimp only [alphaSuper]
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (-(3 : ℝ) / 4)) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  exact (pow_lt_pow_iff_left₀ (le_of_lt alphaSuper_pos) (by norm_num) (by norm_num)).mp hpow

private abbrev ptZero : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩

private abbrev ZeroStartC01 : Type :=
  {h : C(Set.Icc (0 : ℝ) 1, ℝ) // h ptZero = 0}

private def ptOne : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩

private def ptClamp (x : ℝ) : Set.Icc (0 : ℝ) 1 := ⟨clamp01 x, clamp01_mem_Icc x⟩

private lemma ptClamp_eq_ptZero {x : ℝ} (hx : x = 0) : ptClamp x = ptZero := by
  subst hx; exact Subtype.ext (clamp01_eq_self ⟨le_rfl, zero_le_one⟩)

private lemma ptClamp_eq_ptOne {x : ℝ} (hx : x = 1) : ptClamp x = ptOne := by
  subst hx; exact Subtype.ext (clamp01_eq_self ⟨zero_le_one, le_rfl⟩)

private lemma continuous_eval_I01 (z : Set.Icc (0 : ℝ) 1) :
    Continuous (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f z) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
    simpa using ContinuousMap.dist_apply_le_dist (f := f) (g := g) z).continuous

private lemma completeSpace_zeroStartC01 : CompleteSpace ZeroStartC01 :=
  (isClosed_singleton.preimage (continuous_eval_I01 ptZero)).isComplete.completeSpace_coe

private def superRaw (h : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : ℝ) : ℝ :=
  piecewiseThirds (fun y ↦ alphaSuper * h (ptClamp (3 * y)))
    (fun y ↦ alphaSuper * h ptOne + middleThirdAntideriv y)
    (fun y ↦ alphaSuper * h ptOne + middleThirdAntideriv (2 / 3) +
      alphaSuper * h (ptClamp (3 * y - 2))) x

private lemma continuous_superRaw (h : ZeroStartC01) : Continuous (superRaw h.1) := by
  refine continuous_piecewiseThirds
    (continuous_const.mul (h.1.continuous.comp (Continuous.subtype_mk
      (continuous_clamp01.comp (continuous_const.mul continuous_id)) _))).continuousOn
    (continuous_const.add continuous_middleThirdAntideriv).continuousOn
    (continuous_const.add (continuous_const.mul (h.1.continuous.comp (Continuous.subtype_mk
      (continuous_clamp01.comp ((continuous_const.mul continuous_id).sub continuous_const))
      _)))).continuousOn ?_ ?_
  · rw [ptClamp_eq_ptOne (by norm_num), middleThirdAntideriv_of_le_one_third le_rfl, add_zero]
  · rw [ptClamp_eq_ptZero (by norm_num), h.2, mul_zero, add_zero]

private def superOperator (h : ZeroStartC01) : ZeroStartC01 :=
  ⟨⟨fun x ↦ superRaw h.1 x.1, (continuous_superRaw h).comp continuous_subtype_val⟩, by
    change superRaw h.1 0 = 0
    dsimp only [superRaw, piecewiseThirds]
    rw [ite_true_eq _ _ (by norm_num : (0 : ℝ) ≤ 1 / 3),
      ptClamp_eq_ptZero (by norm_num), h.2, mul_zero]⟩

private lemma contractingWith_superOperator :
    ContractingWith ⟨2 * alphaSuper, (mul_pos zero_lt_two alphaSuper_pos).le⟩ superOperator := by
  have hlip_nonneg : (0 : ℝ) ≤ 2 * alphaSuper := (mul_pos zero_lt_two alphaSuper_pos).le
  refine ⟨by change 2 * alphaSuper < 1; linarith [alphaSuper_lt_half], fun h₁ h₂ ↦ ?_⟩
  rw [edist_dist, edist_dist]
  have hdist_le : dist (superOperator h₁) (superOperator h₂) ≤ 2 * alphaSuper * dist h₁ h₂ := by
    rw [Subtype.dist_eq, Subtype.dist_eq]
    refine (ContinuousMap.dist_le (mul_nonneg hlip_nonneg dist_nonneg)).mpr fun ⟨x, _⟩ ↦ ?_
    rw [Real.dist_eq]
    change |superRaw h₁.1 x - superRaw h₂.1 x| ≤ 2 * alphaSuper * dist h₁.1 h₂.1
    dsimp only [superRaw, piecewiseThirds]
    have hd1 := ContinuousMap.dist_apply_le_dist (f := h₁.1) (g := h₂.1) ptOne
    rw [Real.dist_eq] at hd1; split_ifs
    · rw [← mul_sub, abs_mul, abs_of_pos alphaSuper_pos]
      have hd := ContinuousMap.dist_apply_le_dist (f := h₁.1) (g := h₂.1) (ptClamp (3 * x))
      rw [Real.dist_eq] at hd
      nlinarith [alphaSuper_pos, dist_nonneg (x := h₁.1) (y := h₂.1)]
    · rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos alphaSuper_pos]
      nlinarith [alphaSuper_pos, dist_nonneg (x := h₁.1) (y := h₂.1)]
    · have hsub : (alphaSuper * h₁.1 ptOne + middleThirdAntideriv (2 / 3) +
          alphaSuper * h₁.1 (ptClamp (3 * x - 2))) -
          (alphaSuper * h₂.1 ptOne + middleThirdAntideriv (2 / 3) +
          alphaSuper * h₂.1 (ptClamp (3 * x - 2))) =
          alphaSuper * ((h₁.1 ptOne - h₂.1 ptOne) +
          (h₁.1 (ptClamp (3 * x - 2)) - h₂.1 (ptClamp (3 * x - 2)))) := by ring
      rw [hsub, abs_mul, abs_of_pos alphaSuper_pos]
      have hd2 := ContinuousMap.dist_apply_le_dist (f := h₁.1) (g := h₂.1) (ptClamp (3 * x - 2))
      rw [Real.dist_eq] at hd2
      have habs := abs_add_le (h₁.1 ptOne - h₂.1 ptOne)
        (h₁.1 (ptClamp (3 * x - 2)) - h₂.1 (ptClamp (3 * x - 2)))
      nlinarith [alphaSuper_pos, dist_nonneg (x := h₁.1) (y := h₂.1)]
  let K : NNReal := ⟨2 * alphaSuper, hlip_nonneg⟩
  have hK : (K : ENNReal) = ENNReal.ofReal (2 * alphaSuper) := ENNReal.ofReal_coe_nnreal.symm
  calc ENNReal.ofReal (dist (superOperator h₁) (superOperator h₂))
      ≤ ENNReal.ofReal (2 * alphaSuper * dist h₁ h₂) := ENNReal.ofReal_le_ofReal hdist_le
    _ = (K : ENNReal) * ENNReal.ofReal (dist h₁ h₂) := by
        rw [ENNReal.ofReal_mul hlip_nonneg, hK]

private def cantorSuperFixed : ZeroStartC01 :=
  have _ := completeSpace_zeroStartC01
  have : Nonempty ZeroStartC01 := ⟨⟨0, rfl⟩⟩
  contractingWith_superOperator.fixedPoint superOperator

/-- Singular supersolution on `[0, 1]` constructed as the Banach fixed point of the self-similar
middle-third operator `superOperator`. -/
@[nolint defsWithUnderscore]
def cantorSuper (x : ℝ) : ℝ := cantorSuperFixed.1 (ptClamp x)

theorem continuous_cantorSuper : Continuous cantorSuper :=
  cantorSuperFixed.1.continuous.comp (Continuous.subtype_mk continuous_clamp01 _)

@[simp]
theorem cantorSuper_zero : cantorSuper 0 = 0 := by
  dsimp only [cantorSuper]
  rw [ptClamp_eq_ptZero rfl]
  exact cantorSuperFixed.2

private lemma cantorSuper_eq_self {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cantorSuper x = piecewiseThirds (fun y ↦ alphaSuper * cantorSuper (3 * y))
      (fun y ↦ alphaSuper * cantorSuper 1 + middleThirdAntideriv y)
      (fun y ↦ alphaSuper * cantorSuper 1 + middleThirdAntideriv (2 / 3) +
        alphaSuper * cantorSuper (3 * y - 2)) x := by
  have _ := completeSpace_zeroStartC01
  have : Nonempty ZeroStartC01 := ⟨⟨0, rfl⟩⟩
  have hfix : superOperator cantorSuperFixed = cantorSuperFixed :=
    contractingWith_superOperator.fixedPoint_isFixedPt
  have hval : (superOperator cantorSuperFixed).1 ⟨x, hx⟩ = cantorSuperFixed.1 ⟨x, hx⟩ :=
    ContinuousMap.congr_fun (congrArg Subtype.val hfix) ⟨x, hx⟩
  change superRaw cantorSuperFixed.1 x = cantorSuperFixed.1 ⟨x, hx⟩ at hval
  have hpt : ptClamp x = ⟨x, hx⟩ := Subtype.ext (clamp01_eq_self hx)
  have hpt1 : ptClamp 1 = ptOne := ptClamp_eq_ptOne rfl
  simp only [cantorSuper, hpt, hpt1]
  exact hval.symm

/-- Self-similarity value `cantorSuper (1 / 3) = 3^(-3/4) * cantorSuper 1`. -/
theorem cantorSuper_one_third :
    cantorSuper (1 / 3) = (3 : ℝ) ^ (-(3 : ℝ) / 4) * cantorSuper 1 := by
  rw [cantorSuper_eq_self ⟨by norm_num, by norm_num⟩, piecewiseThirds,
    ite_true_eq _ _ (by norm_num), show (3 : ℝ) * (1 / 3) = 1 by norm_num]; rfl

/-- Strict positivity of `M := cantorSuper 1`. -/
theorem cantorSuper_one_pos : 0 < cantorSuper 1 := by
  have h1 := cantorSuper_eq_self ⟨zero_le_one, le_rfl⟩
  rw [piecewiseThirds, ite_false_eq _ _ (by norm_num), ite_false_eq _ _ (by norm_num),
    show (3 : ℝ) * 1 - 2 = 1 by norm_num] at h1
  have h2 : (1 - 2 * alphaSuper) * cantorSuper 1 = middleThirdAntideriv (2 / 3) := by linarith
  have h12 : 0 < 1 - 2 * alphaSuper := by linarith [alphaSuper_lt_half]
  have hg23 : 0 < middleThirdAntideriv (2 / 3) := by
    rw [middleThirdAntideriv_of_two_thirds_le le_rfl]; positivity
  nlinarith

theorem monotoneOn_cantorSuper : MonotoneOn cantorSuper (Set.Icc 0 1) := by
  have _ := completeSpace_zeroStartC01
  have : Nonempty ZeroStartC01 := ⟨⟨0, rfl⟩⟩
  have hiter : ∀ n : ℕ,
      Monotone (fun x : Set.Icc (0 : ℝ) 1 ↦ (superOperator^[n] ⟨0, rfl⟩).1 x) := by
    intro n; induction n with
    | zero => intro _ _ _; simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']; set fn : ZeroStartC01 := superOperator^[n] ⟨0, rfl⟩
      intro x y hxy
      change superRaw fn.1 x.1 ≤ superRaw fn.1 y.1
      refine (monotone_piecewiseThirds
        (fun a _ b _ hab ↦ mul_le_mul_of_nonneg_left
          (ih (Subtype.mk_le_mk.mpr (monotone_clamp01 (by linarith)))) (le_of_lt alphaSuper_pos))
        (fun _ _ _ _ h ↦ add_le_add_right (monotone_middleThirdAntideriv h) _)
        (fun a _ b _ hab ↦ add_le_add_right (mul_le_mul_of_nonneg_left
          (ih (Subtype.mk_le_mk.mpr (monotone_clamp01 (by linarith)))) (le_of_lt alphaSuper_pos)) _)
        (by change alphaSuper * fn.1 (ptClamp (3 * (1 / 3))) =
              alphaSuper * fn.1 ptOne + middleThirdAntideriv (1 / 3)
            rw [ptClamp_eq_ptOne (by norm_num),
              middleThirdAntideriv_of_le_one_third le_rfl, add_zero])
        (by change alphaSuper * fn.1 ptOne + middleThirdAntideriv (2 / 3) =
              alphaSuper * fn.1 ptOne + middleThirdAntideriv (2 / 3) +
              alphaSuper * fn.1 (ptClamp (3 * (2 / 3) - 2))
            rw [ptClamp_eq_ptZero (by norm_num), fn.2, mul_zero, add_zero]))
        (Subtype.coe_le_coe.mpr hxy)
  have htend := contractingWith_superOperator.tendsto_iterate_fixedPoint ⟨0, rfl⟩
  intro x hx y hy hxy
  have hx' : ptClamp x = ⟨x, hx⟩ := Subtype.ext (clamp01_eq_self hx)
  have hy' : ptClamp y = ⟨y, hy⟩ := Subtype.ext (clamp01_eq_self hy)
  simp only [cantorSuper, hx', hy']
  have hpt : ∀ z : Set.Icc (0 : ℝ) 1, Tendsto (fun n ↦ (superOperator^[n] ⟨0, rfl⟩).1 z) atTop
      (𝓝 (cantorSuperFixed.1 z)) := fun z ↦
    (continuous_eval_I01 z).tendsto cantorSuperFixed.1 |>.comp
      ((continuous_subtype_val.tendsto cantorSuperFixed).comp htend)
  exact le_of_tendsto_of_tendsto (hpt ⟨x, hx⟩) (hpt ⟨y, hy⟩)
    (Eventually.of_forall fun n ↦ hiter n (Subtype.mk_le_mk.mpr hxy))

private lemma alphaSuper_mul_three_div_rpow {d : ℝ} (hd : 0 ≤ d) :
    alphaSuper * ((2 / d ^ ((1 : ℝ) / 4)) * 3) = 2 / ((1 / 3 : ℝ) * d) ^ ((1 : ℝ) / 4) := by
  have h1 : alphaSuper * 3 = (3 : ℝ) ^ ((1 : ℝ) / 4) := by
    dsimp only [alphaSuper]; conv_lhs => arg 2; rw [← Real.rpow_one (3 : ℝ)]
    rw [← Real.rpow_add (by norm_num)]; norm_num
  rw [Real.mul_rpow (by norm_num) hd,
    show (1 / 3 : ℝ) ^ ((1 : ℝ) / 4) = ((3 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ by
      rw [one_div, Real.inv_rpow (by norm_num)],
    show alphaSuper * ((2 / d ^ ((1 : ℝ) / 4)) * 3) =
      (alphaSuper * 3) * (2 / d ^ ((1 : ℝ) / 4)) by ring, h1]
  field_simp

private lemma hasDerivAt_cantorSuper_of_notMem_preCantorSet :
    ∀ n : ℕ, ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ∉ preCantorSet n →
      HasDerivAt cantorSuper (2 / (Metric.infDist x cantorSet) ^ ((1 : ℝ) / 4)) x
  | 0, x, hx, hnot => absurd ⟨le_of_lt hx.1, le_of_lt hx.2⟩ hnot
  | n + 1, x, hx, hnot => by
    have hne13 : x ≠ 1 / 3 := fun h ↦ hnot (h ▸ one_third_mem_preCantorSet (n + 1))
    have hne23 : x ≠ 2 / 3 := fun h ↦ hnot (h ▸ two_thirds_mem_preCantorSet (n + 1))
    rcases lt_or_gt_of_ne hne13 with hlt13 | hgt13
    · have ih := hasDerivAt_cantorSuper_of_notMem_preCantorSet n (3 * x)
        ⟨by linarith [hx.1], by linarith⟩ fun h ↦ hnot (Or.inl ⟨3 * x, h, by ring⟩)
      have hcomp : HasDerivAt (fun y ↦ alphaSuper * cantorSuper (3 * y))
          (alphaSuper * ((2 / (Metric.infDist (3 * x) cantorSet) ^ ((1 : ℝ) / 4)) * 3)) x := by
        simpa [Function.comp_def] using
          (ih.comp x ((hasDerivAt_id x).const_mul 3)).const_mul alphaSuper
      have hev : cantorSuper =ᶠ[𝓝 x] (fun y ↦ alphaSuper * cantorSuper (3 * y)) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hx.1, hlt13⟩) fun y hy ↦ by
          rw [cantorSuper_eq_self ⟨le_of_lt hy.1, by linarith [hy.2]⟩, piecewiseThirds,
            ite_true_eq _ _ (by linarith [hy.2])]
      refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [infDist_cantorSet_left (le_of_lt hx.1) (le_of_lt hlt13)]
      exact alphaSuper_mul_three_div_rpow Metric.infDist_nonneg
    · rcases lt_or_gt_of_ne hne23 with hlt23 | hgt23
      · have hg := (hasDerivAt_middleThirdAntideriv hgt13 hlt23).const_add
          (alphaSuper * cantorSuper 1)
        have hev : cantorSuper =ᶠ[𝓝 x]
            (fun y ↦ alphaSuper * cantorSuper 1 + middleThirdAntideriv y) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hgt13, hlt23⟩) fun y hy ↦ by
            rw [cantorSuper_eq_self ⟨by linarith [hy.1], by linarith [hy.2]⟩, piecewiseThirds,
              ite_false_eq _ _ (not_le.mpr hy.1), ite_true_eq _ _ (by linarith [hy.2])]
        refine (hg.congr_of_eventuallyEq hev).congr_deriv ?_
        rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg Metric.infDist_nonneg]; ring
      · have ih := hasDerivAt_cantorSuper_of_notMem_preCantorSet n (3 * x - 2)
          ⟨by linarith, by linarith [hx.2]⟩ fun h ↦ hnot (Or.inr ⟨3 * x - 2, h, by ring⟩)
        have hcomp : HasDerivAt (fun y ↦ alphaSuper * cantorSuper 1 + middleThirdAntideriv (2 / 3) +
            alphaSuper * cantorSuper (3 * y - 2))
            (alphaSuper * ((2 / (Metric.infDist (3 * x - 2) cantorSet) ^
              ((1 : ℝ) / 4)) * 3)) x := by
          simpa [Function.comp_def] using
            ((ih.comp x (((hasDerivAt_id x).const_mul 3).sub_const 2)).const_mul
              alphaSuper).const_add (alphaSuper * cantorSuper 1 + middleThirdAntideriv (2 / 3))
        have hev : cantorSuper =ᶠ[𝓝 x] (fun y ↦ alphaSuper * cantorSuper 1 +
            middleThirdAntideriv (2 / 3) + alphaSuper * cantorSuper (3 * y - 2)) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hgt23, hx.2⟩) fun y hy ↦ by
            rw [cantorSuper_eq_self ⟨by linarith [hy.1], le_of_lt hy.2⟩, piecewiseThirds,
              ite_false_eq _ _ (by linarith [hy.1]), ite_false_eq _ _ (not_le.mpr hy.1)]
        refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
        rw [infDist_cantorSet_right (le_of_lt hgt23) (le_of_lt hx.2)]
        exact alphaSuper_mul_three_div_rpow Metric.infDist_nonneg

/-- On `(0, 1) \ cantorSet`, `cantorSuper` is differentiable with derivative
`2 / (Metric.infDist x cantorSet) ^ (1 / 4)`. -/
theorem hasDerivAt_cantorSuper_of_notMem {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1 \ cantorSet) :
    HasDerivAt cantorSuper (2 / (Metric.infDist x cantorSet) ^ ((1 : ℝ) / 4)) x := by
  have hx2 := hx.2; simp only [cantorSet, Set.mem_iInter, not_forall] at hx2
  obtain ⟨n, hn⟩ := hx2; exact hasDerivAt_cantorSuper_of_notMem_preCantorSet n x hx.1 hn

theorem deriv_cantorSuper {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1 \ cantorSet) :
    deriv cantorSuper x = 2 / (Metric.infDist x cantorSet) ^ ((1 : ℝ) / 4) :=
  (hasDerivAt_cantorSuper_of_notMem hx).deriv

/-- `cantorSuper` is `C^1` on `(0, 1) \ cantorSet`. -/
theorem contDiffOn_cantorSuper :
    ContDiffOn ℝ 1 cantorSuper (Set.Ioo (0 : ℝ) 1 \ cantorSet) := by
  have hopen : IsOpen (Set.Ioo (0 : ℝ) 1 \ cantorSet) := isOpen_Ioo.sdiff isClosed_cantorSet
  rw [contDiffOn_one_iff_derivWithin hopen.uniqueDiffOn]
  refine ⟨fun x hx ↦ (hasDerivAt_cantorSuper_of_notMem hx).differentiableAt.differentiableWithinAt,
    ?_⟩
  have hcont : ContinuousOn (fun x : ℝ ↦ 2 / (Metric.infDist x cantorSet) ^ ((1 : ℝ) / 4))
      (Set.Ioo (0 : ℝ) 1 \ cantorSet) :=
    ContinuousOn.div continuousOn_const
      ((Metric.continuous_infDist_pt cantorSet).continuousOn.rpow_const
        fun _ _ ↦ Or.inr (by norm_num)) fun _ hx ↦ ne_of_gt (Real.rpow_pos_of_pos
        ((isClosed_cantorSet.notMem_iff_infDist_pos ⟨0, zero_mem_cantorSet⟩).mp hx.2) _)
  exact hcont.congr fun x hx ↦ (derivWithin_of_isOpen hopen hx).trans (deriv_cantorSuper hx)

private def cantorPrefix (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, Real.ofDigitsTerm (cantorToTernary x).get i

private lemma cantorSequence_eq_prefix_add (x : ℝ) (n : ℕ) :
    x = cantorPrefix x n + (3⁻¹ : ℝ) ^ n * (cantorSequence x).get n := by
  have h := cantorSequence_eq_self_sub_sum_cantorToTernary x n
  change (cantorSequence x).get n = (x - cantorPrefix x n) * 3 ^ n at h
  rw [inv_pow]
  have hpow : (3 : ℝ) ^ n ≠ 0 := by positivity
  field_simp; linarith

private lemma cantorPrefix_le_one_sub_pow (x : ℝ) (n : ℕ) :
    cantorPrefix x n ≤ 1 - (3⁻¹ : ℝ) ^ n := by
  induction n with
  | zero => simp [cantorPrefix]
  | succ n ih =>
    rw [cantorPrefix, Finset.sum_range_succ]
    change cantorPrefix x n + Real.ofDigitsTerm (cantorToTernary x).get n ≤ 1 - (3⁻¹ : ℝ) ^ (n + 1)
    have hterm : Real.ofDigitsTerm (cantorToTernary x).get n ≤ 2 * (3⁻¹ : ℝ) ^ (n + 1) := by
      rw [Real.ofDigitsTerm, inv_pow]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_of_lt_succ ((cantorToTernary x).get n).isLt) (by positivity)
    rw [pow_succ'] at hterm ⊢; linarith

private lemma cantorPrefix_mem_Icc (x : ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cantorPrefix x n + (3⁻¹ : ℝ) ^ n * t ∈ Set.Icc (0 : ℝ) 1 := by
  have hsum_nonneg : 0 ≤ cantorPrefix x n :=
    Finset.sum_nonneg fun _ _ ↦ Real.ofDigitsTerm_nonneg
  have hpow_nonneg : (0 : ℝ) ≤ (3⁻¹ : ℝ) ^ n := by positivity
  have hmul : (3⁻¹ : ℝ) ^ n * t ≤ (3⁻¹ : ℝ) ^ n := mul_le_of_le_one_right hpow_nonneg ht.2
  exact ⟨add_nonneg hsum_nonneg (mul_nonneg hpow_nonneg ht.1),
    by linarith [cantorPrefix_le_one_sub_pow x n]⟩

private lemma iterate_get_add {α : Type*} (f : α → α) (x : α) (a b : ℕ) :
    (Stream'.iterate f ((Stream'.iterate f x).get a)).get b =
      (Stream'.iterate f x).get (a + b) := by
  induction a generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Stream'.get_succ_iterate, ih (f x), Nat.succ_add, ← Stream'.get_succ_iterate]

private lemma cantorPrefix_succ (x : ℝ) (n : ℕ) :
    cantorPrefix x (n + 1) =
      Real.ofDigitsTerm (cantorToTernary x).get 0 +
        (1 / 3 : ℝ) * cantorPrefix (cantorStep x) n := by
  simp only [cantorPrefix, Finset.sum_range_succ', Finset.mul_sum]; rw [add_comm]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htern : (cantorToTernary x).get (i + 1) = (cantorToTernary (cantorStep x)).get i := by
    simp only [cantorToTernary, cantorToBinary, cantorSequence, Stream'.get_map,
      Stream'.get_succ_iterate]
  simp only [htern, Real.ofDigitsTerm]; ring

private lemma cantorSuper_affine_scale :
    ∀ n : ℕ, ∀ x ∈ cantorSet, ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      cantorSuper (cantorPrefix x n + (3⁻¹ : ℝ) ^ n * t) = C + alphaSuper ^ n * cantorSuper t
  | 0, x, _ => ⟨0, fun t _ ↦ by simp [cantorPrefix]⟩
  | n + 1, x, hx => by
    obtain ⟨C', hC'⟩ := cantorSuper_affine_scale n (cantorStep x) (cantorStep_mem_cantorSet hx)
    have hmem := fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) ↦ cantorPrefix_mem_Icc (cantorStep x) n ht
    by_cases hleft : x ∈ Set.Icc (0 : ℝ) (1 / 3)
    · have hd0 : Real.ofDigitsTerm (cantorToTernary x).get 0 = 0 := by
        dsimp only [cantorToTernary, cantorToBinary, cantorSequence, Real.ofDigitsTerm,
          Stream'.get_map]
        rw [Stream'.get_zero_iterate, ite_true_eq _ _ hleft]; norm_num
      refine ⟨alphaSuper * C', fun t ht ↦ ?_⟩; have hm := hmem t ht
      rw [show cantorPrefix x (n + 1) + (3⁻¹ : ℝ) ^ (n + 1) * t =
          (1 / 3 : ℝ) * (cantorPrefix (cantorStep x) n + (3⁻¹ : ℝ) ^ n * t) by
          rw [cantorPrefix_succ, hd0, zero_add]; ring,
        cantorSuper_eq_self ⟨by linarith [hm.1], by linarith [hm.2]⟩, piecewiseThirds,
        ite_true_eq _ _ (by linarith [hm.2]),
        show 3 * ((1 / 3 : ℝ) * (cantorPrefix (cantorStep x) n + (3⁻¹ : ℝ) ^ n * t)) =
          cantorPrefix (cantorStep x) n + (3⁻¹ : ℝ) ^ n * t by ring, hC' t ht, pow_succ']; ring
    · have hd0 : Real.ofDigitsTerm (cantorToTernary x).get 0 = 2 / 3 := by
        dsimp only [cantorToTernary, cantorToBinary, cantorSequence, Real.ofDigitsTerm,
          Stream'.get_map]
        rw [Stream'.get_zero_iterate, ite_false_eq _ _ hleft]; norm_num
      refine ⟨alphaSuper * cantorSuper 1 + middleThirdAntideriv (2 / 3) + alphaSuper * C',
        fun t ht ↦ ?_⟩; have hm := hmem t ht
      have h23 : alphaSuper * cantorSuper 1 + middleThirdAntideriv (2 / 3) =
          alphaSuper * cantorSuper 1 + middleThirdAntideriv (2 / 3) +
            alphaSuper * cantorSuper (3 * (2 / 3) - 2) := by
        rw [show (3 : ℝ) * (2 / 3) - 2 = 0 by norm_num, cantorSuper_zero, mul_zero, add_zero]
      rw [show cantorPrefix x (n + 1) + (3⁻¹ : ℝ) ^ (n + 1) * t =
          (2 + (cantorPrefix (cantorStep x) n + (3⁻¹ : ℝ) ^ n * t)) / 3 by
          rw [cantorPrefix_succ, hd0]; ring,
        cantorSuper_eq_self ⟨by linarith [hm.1], by linarith [hm.2]⟩,
        eqOn_piecewiseThirds_right h23 (by linarith [hm.1] : (2 / 3 : ℝ) ≤
          (2 + (cantorPrefix (cantorStep x) n + (3⁻¹ : ℝ) ^ n * t)) / 3),
        show 3 * ((2 + (cantorPrefix (cantorStep x) n + (3⁻¹ : ℝ) ^ n * t)) / 3) - 2 =
          cantorPrefix (cantorStep x) n + (3⁻¹ : ℝ) ^ n * t by ring, hC' t ht, pow_succ']; ring

private lemma three_inv_pow_rpow_three_fourths (n : ℕ) :
    ((3⁻¹ : ℝ) ^ n) ^ ((3 : ℝ) / 4) = alphaSuper ^ n := by
  dsimp only [alphaSuper]
  rw [inv_pow, ← Real.rpow_natCast (3 : ℝ) n, ← Real.rpow_neg (by norm_num),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((3 : ℝ) ^ (-(3 : ℝ) / 4)) n,
    ← Real.rpow_mul (by norm_num)]; congr 1; ring

private lemma cantorSuper_two_thirds_sub_one_half :
    cantorSuper (2 / 3) - cantorSuper (1 / 2) = (8 / 3 : ℝ) * (1 / 6 : ℝ) ^ ((3 : ℝ) / 4) := by
  rw [cantorSuper_eq_self (x := (2 / 3 : ℝ)) ⟨by norm_num, by norm_num⟩,
    cantorSuper_eq_self (x := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩,
    piecewiseThirds, piecewiseThirds,
    ite_false_eq _ _ (by norm_num : ¬ (2 / 3 : ℝ) ≤ 1 / 3), ite_true_eq _ _ le_rfl,
    ite_false_eq _ _ (by norm_num : ¬ (1 / 2 : ℝ) ≤ 1 / 3),
    ite_true_eq _ _ (by norm_num : (1 / 2 : ℝ) ≤ 2 / 3),
    middleThirdAntideriv_of_two_thirds_le le_rfl, middleThirdAntideriv_one_half]; ring

private lemma cantorSuper_right_endpoint_diff (k : ℕ) :
    cantorSuper (2 / 3) - cantorSuper (2 / 3 - (1 / 6 : ℝ) * (3⁻¹ : ℝ) ^ k) =
      (8 / 3 : ℝ) * ((1 / 6 : ℝ) * (3⁻¹ : ℝ) ^ k) ^ ((3 : ℝ) / 4) := by
  have hpow_le : (3⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h16_le : (1 / 6 : ℝ) * (3⁻¹ : ℝ) ^ k ≤ 1 / 6 := by nlinarith
  have hmem_mid : 2 / 3 - (1 / 6 : ℝ) * (3⁻¹ : ℝ) ^ k ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) :=
    ⟨by linarith, by nlinarith [show (0 : ℝ) ≤ (3⁻¹ : ℝ) ^ k by positivity]⟩
  rw [cantorSuper_eq_self (x := (2 / 3 : ℝ)) ⟨by norm_num, by norm_num⟩,
    cantorSuper_eq_self (x := 2 / 3 - (1 / 6 : ℝ) * (3⁻¹ : ℝ) ^ k)
      ⟨by linarith [hmem_mid.1], by linarith [hmem_mid.2]⟩,
    piecewiseThirds, piecewiseThirds,
    ite_false_eq _ _ (by norm_num : ¬ (2 / 3 : ℝ) ≤ 1 / 3), ite_true_eq _ _ le_rfl,
    ite_false_eq _ _ (by linarith [hmem_mid.1]), ite_true_eq _ _ hmem_mid.2,
    middleThirdAntideriv_of_two_thirds_le le_rfl,
    middleThirdAntideriv_eqOn_Ici (by linarith [h16_le] :
      (1 / 2 : ℝ) ≤ 2 / 3 - (1 / 6 : ℝ) * (3⁻¹ : ℝ) ^ k)]
  dsimp only
  rw [show 2 / 3 - (2 / 3 - (1 / 6 : ℝ) * (3⁻¹ : ℝ) ^ k) =
      (1 / 6 : ℝ) * (3⁻¹ : ℝ) ^ k by ring, max_eq_right (by positivity)]; ring

private lemma cantorSuper_left_increment_seq {x : ℝ} (hxC : x ∈ cantorSet)
    (hxIoo : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∃ y : ℕ → ℝ, (∀ k, y k ∈ Set.Ioo (0 : ℝ) 1 ∧ y k < x) ∧
      Tendsto y atTop (𝓝 x) ∧
      ∀ k, c * (x - y k) ^ ((3 : ℝ) / 4) ≤ cantorSuper x - cantorSuper (y k) := by
  let b : ℕ → Bool := (cantorToBinary x).get
  have hex_true : ∃ n, b n = true := by
    by_contra! hall
    have htern : (cantorToTernary x).get = fun _ ↦ (0 : Fin 3) := by
      ext n; simp [cantorToTernary, b, hall n]
    have hx0 : x = 0 := by
      rw [← ofDigits_cantorToTernary hxC, htern]; simp [Real.ofDigits, Real.ofDigitsTerm]
    linarith [hxIoo.1]
  let c : ℝ := (8 / 3 : ℝ) * alphaSuper
  refine ⟨c, mul_pos (by norm_num) alphaSuper_pos, ?_⟩
  by_cases hinf : ∀ N : ℕ, ∃ n ≥ N, b n = true
  · choose n hn_ge hn_true using hinf
    have hxn_ge : ∀ k, 2 / 3 ≤ (cantorSequence x).get (n k) := fun k ↦ by
      have hnot : (cantorSequence x).get (n k) ∉ Set.Icc (0 : ℝ) (1 / 3) := by
        have hb := hn_true k; dsimp only [b, cantorToBinary, Stream'.get_map] at hb
        by_cases hmem : (cantorSequence x).get (n k) ∈ Set.Icc (0 : ℝ) (1 / 3)
        · rw [ite_true_eq _ _ hmem] at hb; simp at hb
        · exact hmem
      exact (mem_cantorSet_le_or_ge (cantorSequence_mem_cantorSet hxC (n k))).resolve_left
        fun hle ↦ hnot ⟨(cantorSet_subset_unitInterval (cantorSequence_mem_cantorSet hxC (n k))).1,
          hle⟩
    refine ⟨fun k ↦ cantorPrefix x (n k) + (1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ (n k),
      fun k ↦ ?_, ?_, fun k ↦ ?_⟩
    · have hpre_nonneg : 0 ≤ cantorPrefix x (n k) :=
        Finset.sum_nonneg fun _ _ ↦ Real.ofDigitsTerm_nonneg
      have hpos_pow : (0 : ℝ) < (3⁻¹ : ℝ) ^ (n k) := by positivity
      have hlt : cantorPrefix x (n k) + (1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ (n k) < x := by
        conv_rhs => rw [cantorSequence_eq_prefix_add x (n k)]
        nlinarith [hxn_ge k]
      exact ⟨⟨add_pos_of_nonneg_of_pos hpre_nonneg (mul_pos (by norm_num) hpos_pow),
        hlt.trans hxIoo.2⟩, hlt⟩
    · rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 1 / 2))
        (by norm_num : (3⁻¹ : ℝ) < 1)
      refine ⟨K, fun k hk ↦ ?_⟩
      have hxn_le := (cantorSet_subset_unitInterval (cantorSequence_mem_cantorSet hxC (n k))).2
      have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 3⁻¹) (by norm_num)
        (le_trans hk (hn_ge k))
      rw [Real.dist_eq]; conv_lhs => arg 1; arg 2; rw [cantorSequence_eq_prefix_add x (n k)]
      rw [show (cantorPrefix x (n k) + (1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ (n k)) -
          (cantorPrefix x (n k) + (3⁻¹ : ℝ) ^ (n k) * (cantorSequence x).get (n k)) =
          -((3⁻¹ : ℝ) ^ (n k) * ((cantorSequence x).get (n k) - 1 / 2)) by ring,
        abs_neg, abs_mul, abs_of_pos (by positivity), abs_of_pos (by linarith [hxn_ge k])]
      nlinarith [hxn_le, show (0 : ℝ) < (3⁻¹ : ℝ) ^ (n k) by positivity]
    · obtain ⟨C, hC⟩ := cantorSuper_affine_scale (n k) x hxC
      have hseq_eq := cantorSequence_eq_prefix_add x (n k)
      have hxn_mem := cantorSet_subset_unitInterval (cantorSequence_mem_cantorSet hxC (n k))
      have hsuper_eq : cantorSuper x -
          cantorSuper (cantorPrefix x (n k) + (1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ (n k)) =
          alphaSuper ^ (n k) *
            (cantorSuper ((cantorSequence x).get (n k)) - cantorSuper (1 / 2)) := by
        conv_lhs => arg 1; arg 1; rw [hseq_eq]
        rw [hC _ hxn_mem, mul_comm (1 / 2 : ℝ) ((3⁻¹ : ℝ) ^ (n k)),
          hC _ ⟨by norm_num, by norm_num⟩]; ring
      have hmono : (8 / 3 : ℝ) * (1 / 6 : ℝ) ^ ((3 : ℝ) / 4) ≤
          cantorSuper ((cantorSequence x).get (n k)) - cantorSuper (1 / 2) := by
        rw [← cantorSuper_two_thirds_sub_one_half]
        linarith [monotoneOn_cantorSuper ⟨by norm_num, by norm_num⟩ hxn_mem (hxn_ge k)]
      have hdx_le : 2 * (x - (cantorPrefix x (n k) + (1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ (n k))) ≤
          (3⁻¹ : ℝ) ^ (n k) := by
        conv_lhs => arg 2; arg 1; rw [hseq_eq]
        nlinarith [hxn_mem.2, show (0 : ℝ) < (3⁻¹ : ℝ) ^ (n k) by positivity]
      have hdx_nonneg : 0 ≤ x - (cantorPrefix x (n k) + (1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ (n k)) := by
        conv_rhs => arg 1; rw [hseq_eq]
        nlinarith [hxn_ge k, show (0 : ℝ) < (3⁻¹ : ℝ) ^ (n k) by positivity]
      have hrpow : (2 : ℝ) ^ ((3 : ℝ) / 4) *
          (x - (cantorPrefix x (n k) + (1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ (n k))) ^ ((3 : ℝ) / 4) ≤
          alphaSuper ^ (n k) := by
        rw [← Real.mul_rpow (by norm_num) hdx_nonneg, ← three_inv_pow_rpow_three_fourths]
        exact Real.rpow_le_rpow (mul_nonneg (by norm_num) hdx_nonneg) hdx_le (by norm_num)
      have hconst_id :
          c = ((8 / 3 : ℝ) * (1 / 6 : ℝ) ^ ((3 : ℝ) / 4)) * (2 : ℝ) ^ ((3 : ℝ) / 4) := by
        dsimp only [c, alphaSuper]; rw [mul_assoc (8 / 3 : ℝ),
          ← Real.mul_rpow (by norm_num) (by norm_num), show (1 / 6 : ℝ) * 2 = 3⁻¹ by norm_num,
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; norm_num
      have h2_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (by norm_num) _
      have h16_nonneg : (0 : ℝ) ≤ (1 / 6 : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (by norm_num) _
      have hmul := mul_le_mul hmono hrpow
        (mul_nonneg h2_nonneg (Real.rpow_nonneg hdx_nonneg _))
        (by linarith [hmono, mul_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 3) h16_nonneg])
      rw [hsuper_eq, hconst_id]; linarith
  · push Not at hinf; obtain ⟨N₀, hN₀⟩ := hinf; obtain ⟨n₀, hn₀⟩ := hex_true
    have hne : (Finset.filter (fun n ↦ b n = true) (Finset.range N₀)).Nonempty :=
      ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_not_ge fun h ↦ hN₀ n₀ h hn₀), hn₀⟩⟩
    let N := (Finset.filter (fun n ↦ b n = true) (Finset.range N₀)).max' hne
    have hN_true : b N = true := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    have hN_max : ∀ m > N, b m = false := fun m hm ↦ by
      by_contra htrue; have hm_true : b m = true := Bool.eq_true_of_not_eq_false htrue
      exact not_lt_of_ge (Finset.le_max' _ m (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_of_not_ge fun h ↦ hN₀ m h hm_true), hm_true⟩)) hm
    have hxN_succ : (cantorSequence x).get (N + 1) = 0 := by
      have hzC := cantorSequence_mem_cantorSet hxC (N + 1)
      have htern :
          (cantorToTernary ((cantorSequence x).get (N + 1))).get = fun _ ↦ (0 : Fin 3) := by
        ext m; have hb : (cantorToBinary ((cantorSequence x).get (N + 1))).get m =
            b (N + 1 + m) := by
          dsimp only [cantorToBinary, cantorSequence, b, Stream'.get_map]; rw [iterate_get_add]
        simp [cantorToTernary, hb, hN_max (N + 1 + m) (by omega)]
      rw [← ofDigits_cantorToTernary hzC, htern]; simp [Real.ofDigits, Real.ofDigitsTerm]
    have hxN : (cantorSequence x).get N = 2 / 3 := by
      have hsucc := cantorSequence_get_succ x N
      have hternN : (cantorToTernary x).get N = (2 : Fin 3) := by simp [cantorToTernary, b, hN_true]
      dsimp only [Real.ofDigitsTerm] at hsucc; rw [hxN_succ, hternN] at hsucc
      norm_num at hsucc
      have hne3 : (3 : ℝ) ^ N ≠ 0 := by positivity
      have hinv3 : (3 : ℝ) ^ N * ((3 : ℝ) ^ N)⁻¹ = 1 := mul_inv_cancel₀ hne3
      linear_combination hsucc + 2 * (3 : ℝ)⁻¹ * hinv3
    have hx_eq : x = cantorPrefix x N + (2 / 3 : ℝ) * (3⁻¹ : ℝ) ^ N := by
      have h := cantorSequence_eq_prefix_add x N; rw [hxN] at h; linarith
    let y : ℕ → ℝ := fun k ↦ x - (1 / 6 : ℝ) * (3⁻¹ : ℝ) ^ (k + N)
    refine ⟨y, fun k ↦ ?_, ?_, fun k ↦ ?_⟩
    · have hpre_nonneg : 0 ≤ cantorPrefix x N :=
        Finset.sum_nonneg fun _ _ ↦ Real.ofDigitsTerm_nonneg
      have hpow_le := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 3⁻¹) (by norm_num)
        (Nat.le_add_left N k)
      have hstep_pos : 0 < (1 / 6 : ℝ) * (3⁻¹ : ℝ) ^ (k + N) := by positivity
      have hy_pos : 0 < y k := by
        dsimp only [y]; rw [hx_eq]; nlinarith [show (0 : ℝ) < (3⁻¹ : ℝ) ^ N by positivity]
      exact ⟨⟨hy_pos, by dsimp only [y]; linarith [hxIoo.2]⟩, by dsimp only [y]; linarith⟩
    · have hzero : Tendsto (fun k ↦ (1 / 6 : ℝ) * (3⁻¹ : ℝ) ^ (k + N)) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = (1 / 6 : ℝ) * 0 by ring]
        exact tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num)).comp (tendsto_add_atTop_nat N))
      simpa [y] using tendsto_const_nhds.sub hzero
    · obtain ⟨C, hC⟩ := cantorSuper_affine_scale N x hxC
      have hpow_le : (3⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have ht1 : 2 / 3 - (1 / 6 : ℝ) * (3⁻¹ : ℝ) ^ k ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith, by nlinarith [show (0 : ℝ) ≤ (3⁻¹ : ℝ) ^ k by positivity]⟩
      have hy_eq :
          y k = cantorPrefix x N + (3⁻¹ : ℝ) ^ N * (2 / 3 - (1 / 6 : ℝ) * (3⁻¹ : ℝ) ^ k) := by
        calc y k = (cantorPrefix x N + (2 / 3 : ℝ) * (3⁻¹ : ℝ) ^ N) -
              (1 / 6 : ℝ) * (3⁻¹ : ℝ) ^ (k + N) := congrArg (· - _) hx_eq
          _ = cantorPrefix x N + (3⁻¹ : ℝ) ^ N * (2 / 3 - (1 / 6 : ℝ) * (3⁻¹ : ℝ) ^ k) := by
              rw [pow_add]; ring
      have hsuper_sub : cantorSuper x - cantorSuper (y k) = alphaSuper ^ N *
          (cantorSuper (2 / 3) - cantorSuper (2 / 3 - (1 / 6 : ℝ) * (3⁻¹ : ℝ) ^ k)) := by
        conv_lhs => arg 1; arg 1; rw [hx_eq, mul_comm (2 / 3 : ℝ) ((3⁻¹ : ℝ) ^ N)]
        rw [hy_eq, hC _ ⟨by norm_num, by norm_num⟩, hC _ ht1]; ring
      rw [hsuper_sub, cantorSuper_right_endpoint_diff k,
        show x - y k = (3⁻¹ : ℝ) ^ N * ((1 / 6 : ℝ) * (3⁻¹ : ℝ) ^ k) by
          dsimp only [y]; rw [pow_add]; ring,
        Real.mul_rpow (by positivity) (by positivity), three_inv_pow_rpow_three_fourths]
      have hc_le : c ≤ 8 / 3 := by dsimp only [c]; linarith [alphaSuper_lt_half]
      have hrpow_nonneg : 0 ≤ alphaSuper ^ N * ((1 / 6 : ℝ) * (3⁻¹ : ℝ) ^ k) ^ ((3 : ℝ) / 4) :=
        mul_nonneg (pow_nonneg (le_of_lt alphaSuper_pos) N) (Real.rpow_nonneg (by positivity) _)
      nlinarith

/-- At every point `x ∈ cantorSet ∩ Set.Ioo 0 1`, no differentiable function touches
`y ↦ cantorSuper (clamp01 y) - M` from below on `Set.Ioo 0 1`. -/
theorem cantorSuper_not_touchesFromBelow {x : ℝ} (hxC : x ∈ cantorSet)
    (hxIoo : x ∈ Set.Ioo (0 : ℝ) 1) (M : ℝ) {φ : ℝ → ℝ} (hφ : DifferentiableAt ℝ φ x)
    (hmin : IsLocalMinOn (fun y ↦ cantorSuper (clamp01 y) - M - φ y) (Set.Ioo 0 1) x) :
    False := by
  obtain ⟨c, hc, y, hyIoo, hy_lim, hy_inc⟩ := cantorSuper_left_increment_seq hxC hxIoo
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.eventually_nhds_iff.mp (hmin.isLocalMin (isOpen_Ioo.mem_nhds hxIoo))
  have hbound : ∀ᶠ z in 𝓝[≠] x, |slope φ x z| ≤ |deriv φ x| + 1 := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.mp hφ.hasDerivAt)
      (Metric.closedBall_mem_nhds (deriv φ x) zero_lt_one)] with z hz
    change slope φ x z ∈ Metric.closedBall (deriv φ x) 1 at hz
    rw [Metric.mem_closedBall, Real.dist_eq] at hz
    linarith [abs_sub_abs_le_abs_sub (slope φ x z) (deriv φ x)]
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hbound
  obtain ⟨δ₂, hδ₂, hball₂⟩ := hbound
  have hpow_lim : Tendsto (fun k ↦ (x - y k) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ x - y k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := x)).sub hy_lim
    rw [← Real.zero_rpow (by norm_num : (1 : ℝ) / 4 ≠ 0)]
    exact (Real.continuous_rpow_const (q := (1 : ℝ) / 4)).tendsto 0 |>.comp hsub
  have hsmall_pow : ∀ᶠ k in atTop, (|deriv φ x| + 1) * (x - y k) ^ ((1 : ℝ) / 4) < c :=
    (by simpa using tendsto_const_nhds.mul hpow_lim :
      Tendsto (fun k ↦ (|deriv φ x| + 1) * (x - y k) ^ ((1 : ℝ) / 4)) atTop (𝓝 0))
      (Iio_mem_nhds hc)
  have hnear : ∀ᶠ k in atTop, dist (y k) x < min δ₁ δ₂ :=
    Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hy_lim (min δ₁ δ₂) (lt_min hδ₁ hδ₂))
  obtain ⟨k, hk_near, hk_pow⟩ := (hnear.and hsmall_pow).exists
  have hmin_k := hball₁ (lt_of_lt_of_le hk_near (min_le_left _ _)); dsimp only at hmin_k
  rw [clamp01_eq_self ⟨le_of_lt hxIoo.1, le_of_lt hxIoo.2⟩,
    clamp01_eq_self ⟨le_of_lt (hyIoo k).1.1, le_of_lt (hyIoo k).1.2⟩] at hmin_k
  have hpos_k : 0 < x - y k := sub_pos.mpr (hyIoo k).2
  have hphi_k : φ x - φ (y k) ≤ (|deriv φ x| + 1) * (x - y k) := by
    have hdiv := hball₂ (lt_of_lt_of_le hk_near (min_le_right _ _)) (ne_of_lt (hyIoo k).2)
    rw [slope_def_field, ← neg_sub (φ x) (φ (y k)), ← neg_sub x (y k), neg_div_neg_eq] at hdiv
    exact (div_le_iff₀ hpos_k).mp (le_trans (le_abs_self _) hdiv)
  have hinc_k : c * (x - y k) ^ ((3 : ℝ) / 4) ≤ (|deriv φ x| + 1) * (x - y k) := by
    linarith [hy_inc k]
  have hsplit : x - y k = (x - y k) ^ ((1 : ℝ) / 4) * (x - y k) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hpos_k]; norm_num
  conv_rhs at hinc_k => rw [hsplit, ← mul_assoc]
  have hcontra := le_of_mul_le_mul_right hinc_k (Real.rpow_pos_of_pos hpos_k _)
  linarith

end SingularSupersolution

end Papers.arxiv_2310_02966

end
