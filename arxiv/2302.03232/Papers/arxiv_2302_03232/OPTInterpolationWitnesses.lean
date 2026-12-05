module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Bai, Ivan Medri, Rocio Diaz Martin,
   Rana Muhammad Shahroz Khan, Soheil Kolouri, "Linear Optimal Partial Transport Embedding",
   arXiv:2302.03232 (v5), https://arxiv.org/abs/2302.03232. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03232.DiscreteOPT

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Concrete 2D Joint Non-Vacuity Witness for OPT and LOPT Interpolating Curves

This module provides a concrete two-dimensional joint non-vacuity witness for the Section 3.5
(`arxiv.tex:L630-755`) OPT and LOPT interpolating curves of Y. Bai, I. Medri, R. Diaz Martin,
R. M. S. Khan, and S. Kolouri, *Linear Optimal Partial Transport Embedding*, `arXiv:2302.03232v5`
(`arxiv.tex`), proved under standard Lean axioms:

* `exists_optAndLoptInterpolatingCurve_witness`: joint witness on a nonempty convex compact
  domain with active transport and mass destruction for `optInterpolatingCurve` and nonempty
  transport, destruction, and creation index sets for `loptInterpolatingCurve`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_03232

open MeasureTheory Set
open scoped ENNReal

private def w2Pt2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

private theorem w2Pt2_sub_norm_sq (a b c d : ℝ) :
    ‖w2Pt2 a b - w2Pt2 c d‖ ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [w2Pt2, Fin.sum_univ_two]

private def w2Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 10

private def w2X₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k ↦
  if k = 0 then w2Pt2 0 0 else if k = 1 then w2Pt2 3 0 else w2Pt2 0 4

private def w2P₀ : Fin 3 → ℝ := fun _ ↦ 2

private def w2Xᵢ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun n ↦
  if n = 0 then w2Pt2 0 1 else if n = 1 then w2Pt2 3 1 else w2Pt2 6 0

private def w2Pᵢ : Fin 3 → ℝ := fun n ↦ if n = 0 then 2 else 1

private def w2Xⱼ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun m ↦
  if m = 0 then w2Pt2 0 (-1) else if m = 1 then w2Pt2 0 5 else w2Pt2 0 8

private def w2Pⱼ : Fin 3 → ℝ := fun m ↦ if m = 1 then 2 else 1

private def w2Γᵢ : Fin 3 → Fin 3 → ℝ := fun n m ↦
  if n = 0 ∧ m = 0 then 2 else if n = 1 ∧ m = 1 then 1 else 0

private def w2Γⱼ : Fin 3 → Fin 3 → ℝ := fun n m ↦
  if n = 0 ∧ m = 0 then 1 else if n = 2 ∧ m = 1 then 2 else 0

private def w2Γᵢⱼ : Fin 3 → Fin 3 → ℝ := fun n m ↦ if n = 0 ∧ m = 0 then 1 else 0

private theorem w2_mem_ball (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≤ 100) : w2Pt2 a b ∈ w2Ω := by
  rw [w2Ω, Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖w2Pt2 a b‖ ^ 2 ≤ 10 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [w2Pt2, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    linarith
  nlinarith [norm_nonneg (w2Pt2 a b)]

private theorem w2_inj_x₀ : Function.Injective w2X₀ := by
  intro a b hab; fin_cases a <;> fin_cases b <;> try rfl
  all_goals exact False.elim (by
    have hs := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 + 10 * v 1) hab
    norm_num [w2X₀, w2Pt2] at hs)

private theorem w2_inj_xᵢ : Function.Injective w2Xᵢ := by
  intro a b hab; fin_cases a <;> fin_cases b <;> try rfl
  all_goals exact False.elim (by
    have hs := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 + 10 * v 1) hab
    norm_num [w2Xᵢ, w2Pt2] at hs)

private theorem w2_inj_xⱼ : Function.Injective w2Xⱼ := by
  intro a b hab; fin_cases a <;> fin_cases b <;> try rfl
  all_goals exact False.elim (by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hab
    norm_num [w2Xⱼ, w2Pt2] at h1)

private theorem w2_hγᵢ : IsDiscreteSubCoupling w2P₀ w2Pᵢ w2Γᵢ :=
  isDiscreteSubCoupling_iff.mpr ⟨fun n m ↦ by fin_cases n <;> fin_cases m <;> norm_num [w2Γᵢ],
    fun n ↦ by fin_cases n <;> (rw [Fin.sum_univ_three]; norm_num [w2Γᵢ, w2P₀]),
    fun m ↦ by fin_cases m <;> (rw [Fin.sum_univ_three]; norm_num [w2Γᵢ, w2Pᵢ])⟩

private theorem w2_hγⱼ : IsDiscreteSubCoupling w2P₀ w2Pⱼ w2Γⱼ :=
  isDiscreteSubCoupling_iff.mpr ⟨fun n m ↦ by fin_cases n <;> fin_cases m <;> norm_num [w2Γⱼ],
    fun n ↦ by fin_cases n <;> (rw [Fin.sum_univ_three]; norm_num [w2Γⱼ, w2P₀]),
    fun m ↦ by fin_cases m <;> (rw [Fin.sum_univ_three]; norm_num [w2Γⱼ, w2Pⱼ])⟩

private theorem w2_hγᵢⱼ : IsDiscreteSubCoupling w2Pᵢ w2Pⱼ w2Γᵢⱼ :=
  isDiscreteSubCoupling_iff.mpr ⟨fun n m ↦ by fin_cases n <;> fin_cases m <;> norm_num [w2Γᵢⱼ],
    fun n ↦ by fin_cases n <;> (rw [Fin.sum_univ_three]; norm_num [w2Γᵢⱼ, w2Pᵢ]),
    fun m ↦ by fin_cases m <;> (rw [Fin.sum_univ_three]; norm_num [w2Γᵢⱼ, w2Pⱼ])⟩

private theorem w2_distSq_i (n m : Fin 3) :
    ‖w2X₀ n - w2Xᵢ m‖ ^ 2 =
      if n = 0 then (if m = 0 then 1 else if m = 1 then 10 else 36)
      else if n = 1 then (if m = 0 then 10 else if m = 1 then 1 else 9)
      else (if m = 0 then 9 else if m = 1 then 18 else 52) := by
  fin_cases n <;> fin_cases m <;>
    (dsimp only [w2X₀, w2Xᵢ]; norm_num [w2Pt2_sub_norm_sq])

private theorem w2_distSq_j (n m : Fin 3) :
    ‖w2X₀ n - w2Xⱼ m‖ ^ 2 =
      if n = 0 then (if m = 0 then 1 else if m = 1 then 25 else 64)
      else if n = 1 then (if m = 0 then 10 else if m = 1 then 34 else 73)
      else (if m = 0 then 25 else if m = 1 then 1 else 16) := by
  fin_cases n <;> fin_cases m <;>
    (dsimp only [w2X₀, w2Xⱼ]; norm_num [w2Pt2_sub_norm_sq])

private theorem w2_distSq_ij (n m : Fin 3) :
    ‖w2Xᵢ n - w2Xⱼ m‖ ^ 2 =
      if n = 0 then (if m = 0 then 4 else if m = 1 then 16 else 49)
      else if n = 1 then (if m = 0 then 13 else if m = 1 then 25 else 58)
      else (if m = 0 then 37 else if m = 1 then 61 else 100) := by
  fin_cases n <;> fin_cases m <;>
    (dsimp only [w2Xᵢ, w2Xⱼ]; norm_num [w2Pt2_sub_norm_sq])

private theorem w2_hoptᵢ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal 3)
    (MeasureTheory.discreteCouplingMeasure w2X₀ w2Xᵢ w2Γᵢ)
    (MeasureTheory.finiteProbMeasure w2X₀ w2P₀) (MeasureTheory.finiteProbMeasure w2Xᵢ w2Pᵢ) := by
  rw [isOptimalSubCoupling_discreteCouplingMeasure_iff (by norm_num : (0 : ℝ) ≤ 3)
    w2X₀ w2P₀ w2Xᵢ w2Pᵢ w2_hγᵢ]
  intro γ hγ
  have h00 : γ 0 0 ≤ 2 := by
    have hc := hγ.col_sum_le 0; rw [Fin.sum_univ_three] at hc; norm_num [w2Pᵢ] at hc
    linarith [hγ.nonneg 1 0, hγ.nonneg 2 0]
  have h11 : γ 1 1 ≤ 1 := by
    have hc := hγ.col_sum_le 1; rw [Fin.sum_univ_three] at hc; norm_num [w2Pᵢ] at hc
    linarith [hγ.nonneg 0 1, hγ.nonneg 2 1]
  rw [discreteOPTPlanCost_of_nonneg 3 w2X₀ w2_hγᵢ.left_nonneg w2Xᵢ w2_hγᵢ.right_nonneg
      w2_hγᵢ.nonneg,
    discreteOPTPlanCost_of_nonneg 3 w2X₀ w2_hγᵢ.left_nonneg w2Xᵢ w2_hγᵢ.right_nonneg hγ.nonneg]
  simp_rw [w2_distSq_i]
  simp only [Fin.sum_univ_three, Fin.isValue]
  norm_num [w2Γᵢ, w2P₀, w2Pᵢ]
  linarith [h00, h11, hγ.nonneg 0 1, hγ.nonneg 0 2, hγ.nonneg 1 0, hγ.nonneg 1 2,
    hγ.nonneg 2 0, hγ.nonneg 2 1, hγ.nonneg 2 2]

private theorem w2_hoptⱼ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal 3)
    (MeasureTheory.discreteCouplingMeasure w2X₀ w2Xⱼ w2Γⱼ)
    (MeasureTheory.finiteProbMeasure w2X₀ w2P₀) (MeasureTheory.finiteProbMeasure w2Xⱼ w2Pⱼ) := by
  rw [isOptimalSubCoupling_discreteCouplingMeasure_iff (by norm_num : (0 : ℝ) ≤ 3)
    w2X₀ w2P₀ w2Xⱼ w2Pⱼ w2_hγⱼ]
  intro γ hγ
  have h00 : γ 0 0 ≤ 1 := by
    have hc := hγ.col_sum_le 0; rw [Fin.sum_univ_three] at hc; norm_num [w2Pⱼ] at hc
    linarith [hγ.nonneg 1 0, hγ.nonneg 2 0]
  have h21 : γ 2 1 ≤ 2 := by
    have hc := hγ.col_sum_le 1; rw [Fin.sum_univ_three] at hc; norm_num [w2Pⱼ] at hc
    linarith [hγ.nonneg 0 1, hγ.nonneg 1 1]
  rw [discreteOPTPlanCost_of_nonneg 3 w2X₀ w2_hγⱼ.left_nonneg w2Xⱼ w2_hγⱼ.right_nonneg
      w2_hγⱼ.nonneg,
    discreteOPTPlanCost_of_nonneg 3 w2X₀ w2_hγⱼ.left_nonneg w2Xⱼ w2_hγⱼ.right_nonneg hγ.nonneg]
  simp_rw [w2_distSq_j]
  simp only [Fin.sum_univ_three, Fin.isValue]
  norm_num [w2Γⱼ, w2P₀, w2Pⱼ]
  linarith [h00, h21, hγ.nonneg 0 1, hγ.nonneg 0 2, hγ.nonneg 1 0, hγ.nonneg 1 1,
    hγ.nonneg 1 2, hγ.nonneg 2 0, hγ.nonneg 2 2]

private theorem w2_hoptᵢⱼ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal 3)
    (MeasureTheory.discreteCouplingMeasure w2Xᵢ w2Xⱼ w2Γᵢⱼ)
    (MeasureTheory.finiteProbMeasure w2Xᵢ w2Pᵢ) (MeasureTheory.finiteProbMeasure w2Xⱼ w2Pⱼ) := by
  rw [isOptimalSubCoupling_discreteCouplingMeasure_iff (by norm_num : (0 : ℝ) ≤ 3)
    w2Xᵢ w2Pᵢ w2Xⱼ w2Pⱼ w2_hγᵢⱼ]
  intro γ hγ
  have h00 : γ 0 0 ≤ 1 := by
    have hc := hγ.col_sum_le 0; rw [Fin.sum_univ_three] at hc; norm_num [w2Pⱼ] at hc
    linarith [hγ.nonneg 1 0, hγ.nonneg 2 0]
  rw [discreteOPTPlanCost_of_nonneg 3 w2Xᵢ w2_hγᵢⱼ.left_nonneg w2Xⱼ w2_hγᵢⱼ.right_nonneg
      w2_hγᵢⱼ.nonneg,
    discreteOPTPlanCost_of_nonneg 3 w2Xᵢ w2_hγᵢⱼ.left_nonneg w2Xⱼ w2_hγᵢⱼ.right_nonneg hγ.nonneg]
  simp_rw [w2_distSq_ij]
  simp only [Fin.sum_univ_three, Fin.isValue]
  norm_num [w2Γᵢⱼ, w2Pᵢ, w2Pⱼ]
  linarith [h00, hγ.nonneg 0 1, hγ.nonneg 0 2, hγ.nonneg 1 0, hγ.nonneg 1 1,
    hγ.nonneg 1 2, hγ.nonneg 2 0, hγ.nonneg 2 1, hγ.nonneg 2 2]

/-- Concrete 2D joint non-vacuity witness (`d = 2`, `N₀ = 3`, `Nᵢ = 3`, `Nⱼ = 3`, `lam = 3`) on the
nonempty convex compact closed ball `Ω = Metric.closedBall 0 10`, with injective support arrays
`x₀, xᵢ, xⱼ` in `Ω`, strictly positive weights, and optimal discrete sub-couplings `γᵢ, γⱼ, γᵢⱼ`
simultaneously realizing:
1. Active transport and active mass destruction for
   `isContinuityEquationWithSignedSource_optInterpolatingCurve` between `μᵢ` and `μ̂ⱼ`; and
2. Nonempty transport, destruction, and creation index sets (`loptTransportSet`, `loptDestroySet`,
   `loptCreateSet`) with nontrivial geodesic displacement for `loptInterpolatingCurve`. -/
theorem exists_optAndLoptInterpolatingCurve_witness :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (lam : ℝ)
      (x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (p₀ : Fin 3 → ℝ)
      (xᵢ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (pᵢ : Fin 3 → ℝ)
      (xⱼ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (pⱼ : Fin 3 → ℝ)
      (γᵢ : Fin 3 → Fin 3 → ℝ) (γⱼ : Fin 3 → Fin 3 → ℝ) (γᵢⱼ : Fin 3 → Fin 3 → ℝ),
      Ω.Nonempty ∧ Convex ℝ Ω ∧ IsCompact Ω ∧
      0 < lam ∧
      Function.Injective x₀ ∧ Function.Injective xᵢ ∧ Function.Injective xⱼ ∧
      (∀ k, x₀ k ∈ Ω) ∧ (∀ n, xᵢ n ∈ Ω) ∧ (∀ m, xⱼ m ∈ Ω) ∧
      (∀ k, 0 < p₀ k) ∧ (∀ n, 0 < pᵢ n) ∧ (∀ m, 0 < pⱼ m) ∧
      IsDiscreteSubCoupling p₀ pᵢ γᵢ ∧ IsDiscreteSubCoupling p₀ pⱼ γⱼ ∧
      IsDiscreteSubCoupling pᵢ pⱼ γᵢⱼ ∧
      MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam)
        (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ)
        (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xᵢ pᵢ) ∧
      MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam)
        (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ)
        (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ) ∧
      MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam)
        (MeasureTheory.discreteCouplingMeasure xᵢ xⱼ γᵢⱼ)
        (MeasureTheory.finiteProbMeasure xᵢ pᵢ) (MeasureTheory.finiteProbMeasure xⱼ pⱼ) ∧
      (∃ n : Fin 3, 0 < optBarycentricWeight γᵢⱼ n ∧
        optBarycentricPoint xᵢ xⱼ γᵢⱼ n ≠ xᵢ n ∧
        optBarycentricWeight γᵢⱼ n < pᵢ n) ∧
      (let qᵢ := optBarycentricWeight γᵢ
       let qⱼ := optBarycentricWeight γⱼ
       let uᵢ := discreteLOPTVelocity x₀ xᵢ γᵢ
       let uⱼ := discreteLOPTVelocity x₀ xⱼ γⱼ
       (loptTransportSet qᵢ qⱼ).Nonempty ∧
       (loptDestroySet qᵢ qⱼ).Nonempty ∧
       (loptCreateSet qᵢ qⱼ).Nonempty ∧
       ∃ k ∈ loptTransportSet qᵢ qⱼ, uᵢ k ≠ uⱼ k) := by
  have hqi0 : optBarycentricWeight w2Γᵢ 0 = 2 := by
    rw [optBarycentricWeight_apply, Fin.sum_univ_three]; norm_num [w2Γᵢ]
  have hqi1 : optBarycentricWeight w2Γᵢ 1 = 1 := by
    rw [optBarycentricWeight_apply, Fin.sum_univ_three]; norm_num [w2Γᵢ]
  have hqi2 : optBarycentricWeight w2Γᵢ 2 = 0 := by
    rw [optBarycentricWeight_apply, Fin.sum_univ_three]; norm_num [w2Γᵢ]
  have hqj0 : optBarycentricWeight w2Γⱼ 0 = 1 := by
    rw [optBarycentricWeight_apply, Fin.sum_univ_three]; norm_num [w2Γⱼ]
  have hqj1 : optBarycentricWeight w2Γⱼ 1 = 0 := by
    rw [optBarycentricWeight_apply, Fin.sum_univ_three]; norm_num [w2Γⱼ]
  have hqj2 : optBarycentricWeight w2Γⱼ 2 = 2 := by
    rw [optBarycentricWeight_apply, Fin.sum_univ_three]; norm_num [w2Γⱼ]
  have hqij0 : optBarycentricWeight w2Γᵢⱼ 0 = 1 := by
    rw [optBarycentricWeight_apply, Fin.sum_univ_three]; norm_num [w2Γᵢⱼ]
  have hpij0 : optBarycentricPoint w2Xᵢ w2Xⱼ w2Γᵢⱼ 0 = w2Pt2 0 (-1) := by
    rw [optBarycentricPoint_of_pos _ _ _ (by linarith [hqij0]), Fin.sum_univ_three]
    ext k; fin_cases k <;> simp [hqij0, w2Γᵢⱼ, w2Xⱼ, w2Pt2]
  have hpij0_ne : optBarycentricPoint w2Xᵢ w2Xⱼ w2Γᵢⱼ 0 ≠ w2Xᵢ 0 := fun h ↦ by
    rw [hpij0] at h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num [w2Xᵢ, w2Pt2] at h1
  have hpi0 : optBarycentricPoint w2X₀ w2Xᵢ w2Γᵢ 0 = w2Pt2 0 1 := by
    rw [optBarycentricPoint_of_pos _ _ _ (by linarith [hqi0]), Fin.sum_univ_three]
    ext k; fin_cases k <;> simp [hqi0, w2Γᵢ, w2Xᵢ, w2Pt2]
  have hpj0 : optBarycentricPoint w2X₀ w2Xⱼ w2Γⱼ 0 = w2Pt2 0 (-1) := by
    rw [optBarycentricPoint_of_pos _ _ _ (by linarith [hqj0]), Fin.sum_univ_three]
    ext k; fin_cases k <;> simp [hqj0, w2Γⱼ, w2Xⱼ, w2Pt2]
  have hu0_ne : discreteLOPTVelocity w2X₀ w2Xᵢ w2Γᵢ 0 ≠
      discreteLOPTVelocity w2X₀ w2Xⱼ w2Γⱼ 0 := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num [discreteLOPTVelocity_apply, hpi0, hpj0, w2Pt2] at h1
  refine ⟨w2Ω, 3, w2X₀, w2P₀, w2Xᵢ, w2Pᵢ, w2Xⱼ, w2Pⱼ, w2Γᵢ, w2Γⱼ, w2Γᵢⱼ,
    Metric.nonempty_closedBall.mpr (by norm_num), convex_closedBall 0 10, isCompact_closedBall 0 10,
    by norm_num, w2_inj_x₀, w2_inj_xᵢ, w2_inj_xⱼ,
    fun k ↦ by dsimp only [w2X₀]; split_ifs <;> exact w2_mem_ball _ _ (by norm_num),
    fun n ↦ by dsimp only [w2Xᵢ]; split_ifs <;> exact w2_mem_ball _ _ (by norm_num),
    fun m ↦ by dsimp only [w2Xⱼ]; split_ifs <;> exact w2_mem_ball _ _ (by norm_num),
    fun k ↦ by fin_cases k <;> norm_num [w2P₀],
    fun n ↦ by fin_cases n <;> norm_num [w2Pᵢ],
    fun m ↦ by fin_cases m <;> norm_num [w2Pⱼ],
    w2_hγᵢ, w2_hγⱼ, w2_hγᵢⱼ, w2_hoptᵢ, w2_hoptⱼ, w2_hoptᵢⱼ,
    ⟨0, by linarith [hqij0], hpij0_ne, by rw [hqij0]; norm_num [w2Pᵢ]⟩,
    ⟨0, mem_loptTransportSet.mpr (by norm_num [hqi0, hqj0])⟩,
    ⟨1, mem_loptDestroySet.mpr (by norm_num [hqi1, hqj1])⟩,
    ⟨2, mem_loptCreateSet.mpr (by norm_num [hqi2, hqj2])⟩,
    ⟨0, mem_loptTransportSet.mpr (by norm_num [hqi0, hqj0]), hu0_ne⟩⟩

end Papers.arxiv_2302_03232
