/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper M Everink, Yiqiu Dong, Martin S
   Andersen, "Sparse Bayesian inference with regularized Gaussian distributions *",
   arXiv:2302.07012, https://arxiv.org/abs/2302.07012, DOI:
   https://doi.org/10.1088/1361-6420/acf9c5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07012.PolyhedralDecomposition

import Papers.arxiv_2302_07012.AppendixMeasureTopology
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Bayesian Linear Inverse Problems: Overdetermined Posteriors and Source-Condition Support

This module formalizes Subsections 3.1 (*Overdetermined randomization*) and 3.2 (*Underdetermined
randomization*, through the general source-condition support theorem) of Jasper M. Everink,
Yiqiu Dong, and Martin S. Andersen, *Sparse Bayesian Inference with Regularized Gaussian
Distributions* (`arXiv:2302.07012v1`), under standard Lean axioms.

## Main declarations

* **Overdetermined randomization (Subsection 3.1)**:
  `Papers.arxiv_2302_07012.jointPrecision`, `Papers.arxiv_2302_07012.jointPosteriorMean`,
  `Papers.arxiv_2302_07012.posDef_jointPrecision_iff`,
  `Papers.arxiv_2302_07012.jointLeastSquares_minimizers_eq_variableMetricProxSet`,
  `Papers.arxiv_2302_07012.hasLaw_jointPosteriorMean`,
  `Papers.arxiv_2302_07012.hasLaw_randomizedRegularizedLeastSquares`, and
  `Papers.arxiv_2302_07012.cond_overdetermined_eq_withDensity_and_likelihood_ratio`
  (face-conditional
  posterior density and prior ratio).
* **Underdetermined randomization & source-condition support (Subsection 3.2)**:
  `Papers.arxiv_2302_07012.underdetermined_quadratic_splitting`,
  `Papers.arxiv_2302_07012.underdeterminedObj`, `Papers.arxiv_2302_07012.underdeterminedMinSet`,
  `Papers.arxiv_2302_07012.underdeterminedSol`,
  `Papers.arxiv_2302_07012.IsWellPosedUnderdetermined`,
  `Papers.arxiv_2302_07012.wellPosed_underdetermined_of_coercive_unique`,
  `Papers.arxiv_2302_07012.mem_underdeterminedMinSet_iff_mem_subdifferential`,
  `Papers.arxiv_2302_07012.exists_perturbation_mem_underdeterminedMinSet_iff`,
  `Papers.arxiv_2302_07012.exists_perturbation_eq_underdeterminedSol_iff`,
  `Papers.arxiv_2302_07012.support_underdeterminedSol_eq_closure`, and
  `Papers.arxiv_2302_07012.support_hasLaw_underdeterminedSol_eq_closure`.

## Source correspondence

Read against `arXiv:2302.07012v1` (`main.tex`, lines 605–697):
* `\label{sec:inverse_problems}`, `\eqref{eq:perturbed_regularized_linear_least_squares_2}`,
  `\eqref{eq:big_proximal}`, and
  `\eqref{eq:conditional_prior}` (`main.tex:605–650`):
  `Papers.arxiv_2302_07012.jointPrecision`, `Papers.arxiv_2302_07012.jointPosteriorMean`,
  `Papers.arxiv_2302_07012.posDef_jointPrecision_iff`,
  `Papers.arxiv_2302_07012.jointLeastSquares_minimizers_eq_variableMetricProxSet`,
  `Papers.arxiv_2302_07012.hasLaw_jointPosteriorMean`,
  `Papers.arxiv_2302_07012.hasLaw_randomizedRegularizedLeastSquares`,
  `Papers.arxiv_2302_07012.cond_overdetermined_eq_withDensity_and_likelihood_ratio`.
* `\label{subsec:underdetermined_random}`, `\eqref{eq:underdetermined}`,
  `\eqref{eq:underdetermined_proximal}`, and `\label{lem:source_condition}` (`main.tex:651–697`):
  `Papers.arxiv_2302_07012.underdetermined_quadratic_splitting`,
  `Papers.arxiv_2302_07012.underdeterminedObj`, `Papers.arxiv_2302_07012.underdeterminedMinSet`,
  `Papers.arxiv_2302_07012.underdeterminedSol`,
  `Papers.arxiv_2302_07012.IsWellPosedUnderdetermined`,
  `Papers.arxiv_2302_07012.wellPosed_underdetermined_of_coercive_unique`,
  `Papers.arxiv_2302_07012.mem_underdeterminedMinSet_iff_mem_subdifferential`,
  `Papers.arxiv_2302_07012.exists_perturbation_mem_underdeterminedMinSet_iff`,
  `Papers.arxiv_2302_07012.exists_perturbation_eq_underdeterminedSol_iff`,
  `Papers.arxiv_2302_07012.support_underdeterminedSol_eq_closure`,
  `Papers.arxiv_2302_07012.support_hasLaw_underdeterminedSol_eq_closure`.

## Formalization Notes

None (polyhedral support cone geometry and the Corollary 3.2 Part 2 counterexamples are formalized
in `Papers.arxiv_2302_07012.UnderdeterminedSupport`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Module Set
open scoped ENNReal NNReal Matrix InnerProductSpace RealInnerProductSpace Pointwise Topology

namespace Papers.arxiv_2302_07012

open ProbabilityTheory

private lemma ereal_add_coe_le_iff {a b : EReal} (c : ℝ) :
    a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b := by
  have hcancel (t : EReal) : t + (c : EReal) + ((-c : ℝ) : EReal) = t := by
    cases t with
    | bot | top => simp
    | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  refine ⟨fun h ↦ ?_, fun h ↦ add_le_add_left h (c : EReal)⟩
  have h' := add_le_add_left h ((-c : ℝ) : EReal)
  rwa [hcancel a, hcancel b] at h'

/-! ### Overdetermined randomization for Bayesian linear inverse problems -/

section OverdeterminedRandomization

/-- Joint precision matrix `lam • (Aᵀ * A) + δ • (Lᵀ * L)` for randomized linear least squares
with forward operator `A` and regularizing operator `L`. -/
def jointPrecision {ι κ ν : Type*} [Fintype κ] [Fintype ν]
    (lam : ℝ) (A : Matrix κ ι ℝ) (δ : ℝ) (L : Matrix ν ι ℝ) : Matrix ι ι ℝ :=
  lam • (Aᵀ * A) + δ • (Lᵀ * L)

/-- Definitional unfolding of `Papers.arxiv_2302_07012.jointPrecision`. -/
theorem jointPrecision_def {ι κ ν : Type*} [Fintype κ] [Fintype ν]
    (lam : ℝ) (A : Matrix κ ι ℝ) (δ : ℝ) (L : Matrix ν ι ℝ) :
    jointPrecision lam A δ L = lam • (Aᵀ * A) + δ • (Lᵀ * L) := by rfl

/-- Joint posterior mean `(jointPrecision lam A δ L)⁻¹ (lam Aᵀ b + δ Lᵀ c)` for overdetermined
randomization. -/
def jointPosteriorMean {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (lam : ℝ) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (δ : ℝ) (L : Matrix ν ι ℝ) (c : EuclideanSpace ℝ ν) : EuclideanSpace ℝ ι := by
  classical
  exact ((jointPrecision lam A δ L)⁻¹.toEuclideanLin)
    (lam • Aᵀ.toEuclideanLin b + δ • Lᵀ.toEuclideanLin c)

/-- Definitional unfolding of `Papers.arxiv_2302_07012.jointPosteriorMean`. -/
theorem jointPosteriorMean_def {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (lam : ℝ) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (δ : ℝ) (L : Matrix ν ι ℝ) (c : EuclideanSpace ℝ ν) :
    jointPosteriorMean lam A b δ L c = by
      classical
      exact ((jointPrecision lam A δ L)⁻¹.toEuclideanLin)
        (lam • Aᵀ.toEuclideanLin b + δ • Lᵀ.toEuclideanLin c) := by rfl

@[simp]
theorem jointPrecision_transpose {ι κ ν : Type*} [Fintype κ] [Fintype ν]
    (lam : ℝ) (A : Matrix κ ι ℝ) (δ : ℝ) (L : Matrix ν ι ℝ) :
    (jointPrecision lam A δ L)ᵀ = jointPrecision lam A δ L := by
  simp [jointPrecision_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul]

private lemma quad_eq_norm_sq {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (M : Matrix α ι ℝ) (v : EuclideanSpace ℝ ι) :
    star v.ofLp ⬝ᵥ (Mᵀ * M) *ᵥ v.ofLp = ‖M.toEuclideanLin v‖ ^ 2 := by
  classical
  have hM : (Mᵀ * M).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  have hw := Matrix.weightedNorm_eq_norm_toEuclideanLin (M := Mᵀ * M) rfl v
  have hsq := Matrix.weightedNorm_sq_of_posSemidef hM v
  have hin : ⟪v, (Mᵀ * M).toEuclideanLin v⟫_ℝ = star v.ofLp ⬝ᵥ (Mᵀ * M) *ᵥ v.ofLp := by
    simpa [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM (Mᵀ * M) v v
  rw [hw, hin] at hsq; exact hsq.symm

/-- For positive weights `0 < lam` and `0 < δ`, `jointPrecision lam A δ L` is positive definite
if and only if `ker A ⊓ ker L = ⊥`. -/
theorem posDef_jointPrecision_iff {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (A : Matrix κ ι ℝ) (L : Matrix ν ι ℝ) :
    (jointPrecision lam A δ L).PosDef ↔
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ := by
  classical
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun hker ↦ ⟨jointPrecision_transpose lam A δ L, fun x hx ↦ ?_⟩⟩
  · rw [eq_bot_iff]; intro v hv
    rcases eq_or_ne v 0 with rfl | hv0; · simp
    exfalso
    have hv_of : v.ofLp ≠ 0 := fun h ↦ hv0 (PiLp.ext fun i ↦ congrFun h i)
    have hdot := hpos hv_of
    rw [jointPrecision_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      quad_eq_norm_sq A v, quad_eq_norm_sq L v] at hdot
    have hAv : A.toEuclideanLin v = 0 := LinearMap.mem_ker.mp hv.1
    have hLv : L.toEuclideanLin v = 0 := LinearMap.mem_ker.mp hv.2
    rw [hAv, hLv] at hdot; simp at hdot
  · let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hv0 : v ≠ 0 := fun h ↦ hx (funext fun i ↦ congrArg (fun u : EuclideanSpace ℝ ι ↦ u i) h)
    rw [jointPrecision_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      quad_eq_norm_sq A v, quad_eq_norm_sq L v]
    have hne : A.toEuclideanLin v ≠ 0 ∨ L.toEuclideanLin v ≠ 0 := by
      by_contra h; push Not at h
      have hmem : v ∈ LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin :=
        ⟨LinearMap.mem_ker.mpr h.1, LinearMap.mem_ker.mpr h.2⟩
      rw [hker, Submodule.mem_bot] at hmem; exact hv0 hmem
    rcases hne with hA | hL
    · exact add_pos_of_pos_of_nonneg (mul_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr hA)))
        (mul_nonneg hδ.le (sq_nonneg _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hlam.le (sq_nonneg _))
        (mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hL)))

private lemma mul_inv_of_posDef' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private lemma inv_mul_of_posDef' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private lemma one_toEuclideanLin' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma jointPosteriorMean_eq_dec {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
    (lam : ℝ) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (δ : ℝ) (L : Matrix ν ι ℝ) (c : EuclideanSpace ℝ ν) :
    jointPosteriorMean lam A b δ L c =
      (jointPrecision lam A δ L)⁻¹.toEuclideanLin
        (lam • Aᵀ.toEuclideanLin b + δ • Lᵀ.toEuclideanLin c) := by
  rw [jointPosteriorMean_def]
  congr!

private lemma gram_inner_eq_norm_sq {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (M : Matrix α ι ℝ) (w : EuclideanSpace ℝ ι) :
    ⟪w, (Mᵀ * M).toEuclideanLin w⟫_ℝ = ‖M.toEuclideanLin w‖ ^ 2 := by
  classical
  have h1 : (Mᵀ * M).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  rw [← Matrix.weightedNorm_eq_norm_toEuclideanLin (M := Mᵀ * M) rfl w,
    Matrix.weightedNorm_sq_of_posSemidef h1]

private lemma jointPrecision_norm_sq {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] (lam δ : ℝ) (A : Matrix κ ι ℝ) (L : Matrix ν ι ℝ)
    (w : EuclideanSpace ℝ ι) :
    ⟪w, (jointPrecision lam A δ L).toEuclideanLin w⟫_ℝ =
      lam * ‖A.toEuclideanLin w‖ ^ 2 + δ * ‖L.toEuclideanLin w‖ ^ 2 := by
  classical
  rw [jointPrecision_def, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, gram_inner_eq_norm_sq A w, gram_inner_eq_norm_sq L w]

/-- **Equivalence between overdetermined regularized least squares and variable-metric proximal
minimization.** For `0 < lam`, `0 < δ`, and `ker A ⊓ ker L = ⊥`, the minimizers of
`x ↦ f x + (lam / 2) * ‖A x - bHat‖ ^ 2 + (δ / 2) * ‖L x - cHat‖ ^ 2` coincide with
`TauCeti.variableMetricProxSet` for `(jointPrecision lam A δ L, f, jointPosteriorMean ...)`. -/
theorem jointLeastSquares_minimizers_eq_variableMetricProxSet
    {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι]
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) {A : Matrix κ ι ℝ} {L : Matrix ν ι ℝ}
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    (f : EuclideanSpace ℝ ι → EReal) (bHat : EuclideanSpace ℝ κ) (cHat : EuclideanSpace ℝ ν) :
    {x | ∀ z, f x + (((lam / 2 : ℝ) * ‖A.toEuclideanLin x - bHat‖ ^ 2 +
        (δ / 2 : ℝ) * ‖L.toEuclideanLin x - cHat‖ ^ 2 : ℝ) : EReal) ≤
      f z + (((lam / 2 : ℝ) * ‖A.toEuclideanLin z - bHat‖ ^ 2 +
        (δ / 2 : ℝ) * ‖L.toEuclideanLin z - cHat‖ ^ 2 : ℝ) : EReal)} =
      TauCeti.variableMetricProxSet (jointPrecision lam A δ L) f
        (jointPosteriorMean lam A bHat δ L cHat) := by
  classical
  let P := jointPrecision lam A δ L
  have hP_pd : P.PosDef := (posDef_jointPrecision_iff hlam hδ A L).mpr hker
  let xStar := jointPosteriorMean lam A bHat δ L cHat
  have hxStar : P.toEuclideanLin xStar =
      lam • Aᵀ.toEuclideanLin bHat + δ • Lᵀ.toEuclideanLin cHat := by
    dsimp only [xStar]; rw [jointPosteriorMean_eq_dec]
    rw [← Matrix.mul_toEuclideanLin_apply, mul_inv_of_posDef' hP_pd, one_toEuclideanLin']
  have hP_symm (w : EuclideanSpace ℝ ι) :
      ⟪xStar, P.toEuclideanLin w⟫_ℝ = ⟪w, P.toEuclideanLin xStar⟫_ℝ := by
    calc ⟪xStar, P.toEuclideanLin w⟫_ℝ = ⟪Pᴴ.toEuclideanLin xStar, w⟫_ℝ := by
          rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      _ = ⟪w, P.toEuclideanLin xStar⟫_ℝ := by rw [hP_pd.isHermitian.eq, real_inner_comm]
  have hcross (w : EuclideanSpace ℝ ι) :
      ⟪w, P.toEuclideanLin xStar⟫_ℝ =
        lam * ⟪A.toEuclideanLin w, bHat⟫_ℝ + δ * ⟪L.toEuclideanLin w, cHat⟫_ℝ := by
    rw [hxStar, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      ← Matrix.conjTranspose_eq_transpose_of_trivial A,
      ← Matrix.conjTranspose_eq_transpose_of_trivial L,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]
  let constTerm : ℝ :=
    (lam / 2) * ‖bHat‖ ^ 2 + (δ / 2) * ‖cHat‖ ^ 2 - (1 / 2) * ⟪xStar, P.toEuclideanLin xStar⟫_ℝ
  have hquad (w : EuclideanSpace ℝ ι) :
      (lam / 2) * ‖A.toEuclideanLin w - bHat‖ ^ 2 + (δ / 2) * ‖L.toEuclideanLin w - cHat‖ ^ 2 =
        (1 / 2) * Matrix.weightedNorm P (w - xStar) ^ 2 + constTerm := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hP_pd.posSemidef, map_sub, inner_sub_left,
      inner_sub_right, inner_sub_right, jointPrecision_norm_sq lam δ A L w, hP_symm w, hcross w,
      norm_sub_sq_real (A.toEuclideanLin w) bHat, norm_sub_sq_real (L.toEuclideanLin w) cHat]
    dsimp only [constTerm]; ring
  ext x; rw [TauCeti.mem_variableMetricProxSet_iff, mem_ofPred_eq]; refine forall_congr' fun z ↦ ?_
  rw [TauCeti.variableMetricProxObj_def, TauCeti.variableMetricProxObj_def, hquad x, hquad z,
    EReal.coe_add, EReal.coe_add, ← add_assoc, ← add_assoc]
  exact ereal_add_coe_le_iff constTerm

private lemma hasLaw_scaled_matrix_gaussian {ι α Ω₀ : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {P_mat : Matrix ι ι ℝ} (hP_pd : P_mat.PosDef) {lam : ℝ} (hlam : 0 < lam)
    (A : Matrix α ι ℝ) {b : EuclideanSpace ℝ α} {bHat : Ω₀ → EuclideanSpace ℝ α}
    (hb : HasLaw bHat (multivariateGaussian b (lam⁻¹ • 1)) P) :
    HasLaw (fun ω ↦ (lam • (P_mat⁻¹ * Aᵀ)).toEuclideanLin (bHat ω))
      (multivariateGaussian ((lam • (P_mat⁻¹ * Aᵀ)).toEuclideanLin b)
        (lam • (P_mat⁻¹ * (Aᵀ * A) * P_mat⁻¹))) P := by
  let M : Matrix ι α ℝ := lam • (P_mat⁻¹ * Aᵀ)
  have h1 := HasLaw.comp (hasLaw_map (P := multivariateGaussian b (lam⁻¹ • 1))
    (X := M.toEuclideanLin.toContinuousLinearMap) (by fun_prop)) hb
  rw [show (multivariateGaussian b (lam⁻¹ • 1)).map M.toEuclideanLin.toContinuousLinearMap =
      (multivariateGaussian b (lam⁻¹ • 1)).map (fun x ↦ M.toEuclideanLin x + 0) by simp] at h1
  rw [TauCeti.Probability.map_affine_multivariateGaussian b
    (Matrix.PosSemidef.one.smul (inv_nonneg.mpr hlam.le)) M 0, add_zero] at h1
  have hcov_id : M * (lam⁻¹ • (1 : Matrix α α ℝ)) * Mᵀ = lam • (P_mat⁻¹ * (Aᵀ * A) * P_mat⁻¹) := by
    have hP_tr : P_mat⁻¹ᵀ = P_mat⁻¹ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hP_pd.inv.isHermitian.eq]
    have hMT : Mᵀ = lam • (A * P_mat⁻¹) := by
      simp [M, Matrix.transpose_smul, Matrix.transpose_mul, hP_tr]
    rw [hMT]
    calc (lam • (P_mat⁻¹ * Aᵀ)) * (lam⁻¹ • (1 : Matrix α α ℝ)) * (lam • (A * P_mat⁻¹))
        = (lam * (lam⁻¹ * lam)) • (P_mat⁻¹ * Aᵀ * (A * P_mat⁻¹)) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      _ = lam • (P_mat⁻¹ * (Aᵀ * A) * P_mat⁻¹) := by
            rw [inv_mul_cancel₀ hlam.ne', mul_one]; simp only [Matrix.mul_assoc]
  rw [hcov_id] at h1
  exact h1.congr (Eventually.of_forall fun ω ↦ by simp [M])

/-- Exact Gaussian law of the randomized `jointPosteriorMean` when `bHat ~ N(b, lam⁻¹ • 1)` and
`cHat ~ N(c, δ⁻¹ • 1)` are independent. -/
theorem hasLaw_jointPosteriorMean {ι κ ν Ω₀ : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) {A : Matrix κ ι ℝ} {L : Matrix ν ι ℝ}
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    {bHat : Ω₀ → EuclideanSpace ℝ κ} {cHat : Ω₀ → EuclideanSpace ℝ ν}
    {b : EuclideanSpace ℝ κ} {c : EuclideanSpace ℝ ν}
    (hb : HasLaw bHat (multivariateGaussian b (lam⁻¹ • 1)) P)
    (hc : HasLaw cHat (multivariateGaussian c (δ⁻¹ • 1)) P)
    (hindep : IndepFun bHat cHat P) :
    HasLaw (fun ω ↦ jointPosteriorMean lam A (bHat ω) δ L (cHat ω))
      (multivariateGaussian (jointPosteriorMean lam A b δ L c)
        (jointPrecision lam A δ L)⁻¹) P := by
  let P_mat := jointPrecision lam A δ L
  have hP_pd : P_mat.PosDef := (posDef_jointPrecision_iff hlam hδ A L).mpr hker
  let M₁ : Matrix ι κ ℝ := lam • (P_mat⁻¹ * Aᵀ)
  let M₂ : Matrix ι ν ℝ := δ • (P_mat⁻¹ * Lᵀ)
  let T₁ : Ω₀ → EuclideanSpace ℝ ι := fun ω ↦ M₁.toEuclideanLin (bHat ω)
  let T₂ : Ω₀ → EuclideanSpace ℝ ι := fun ω ↦ M₂.toEuclideanLin (cHat ω)
  have hjoint_eq : (fun ω ↦ jointPosteriorMean lam A (bHat ω) δ L (cHat ω)) =ᵐ[P] T₁ + T₂ :=
    Eventually.of_forall fun ω ↦ by
      change jointPosteriorMean lam A (bHat ω) δ L (cHat ω) = T₁ ω + T₂ ω
      rw [jointPosteriorMean_eq_dec, map_add, map_smul, map_smul]
      simp only [T₁, T₂, M₁, M₂, P_mat, map_smul, LinearMap.smul_apply,
        Matrix.mul_toEuclideanLin_apply]
  have hT₁ := hasLaw_scaled_matrix_gaussian hP_pd hlam A hb
  have hT₂ := hasLaw_scaled_matrix_gaussian hP_pd hδ L hc
  have hindep_T : IndepFun T₁ T₂ P :=
    hindep.comp M₁.toEuclideanLin.toContinuousLinearMap.measurable
      M₂.toEuclideanLin.toContinuousLinearMap.measurable
  have hsum := hindep_T.hasLaw_add hT₁ hT₂
  have hcov₁ : (lam • (P_mat⁻¹ * (Aᵀ * A) * P_mat⁻¹)).PosSemidef := by
    have hA : (Aᵀ * A).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self A
    have hP_tr : (P_mat⁻¹)ᴴ = P_mat⁻¹ := hP_pd.inv.isHermitian.eq
    simpa only [hP_tr] using (hA.mul_mul_conjTranspose_same P_mat⁻¹).smul hlam.le
  have hcov₂ : (δ • (P_mat⁻¹ * (Lᵀ * L) * P_mat⁻¹)).PosSemidef := by
    have hL : (Lᵀ * L).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self L
    have hP_tr : (P_mat⁻¹)ᴴ = P_mat⁻¹ := hP_pd.inv.isHermitian.eq
    simpa only [hP_tr] using (hL.mul_mul_conjTranspose_same P_mat⁻¹).smul hδ.le
  rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _ hcov₁ hcov₂] at hsum
  have hmean_eq : M₁.toEuclideanLin b + M₂.toEuclideanLin c = jointPosteriorMean lam A b δ L c := by
    dsimp only [M₁, M₂]
    rw [jointPosteriorMean_eq_dec, map_add, map_smul, map_smul]
    simp only [P_mat, map_smul, LinearMap.smul_apply, Matrix.mul_toEuclideanLin_apply]
  have hcov_eq : lam • (P_mat⁻¹ * (Aᵀ * A) * P_mat⁻¹) + δ • (P_mat⁻¹ * (Lᵀ * L) * P_mat⁻¹) =
      P_mat⁻¹ := by
    calc lam • (P_mat⁻¹ * (Aᵀ * A) * P_mat⁻¹) + δ • (P_mat⁻¹ * (Lᵀ * L) * P_mat⁻¹)
        = P_mat⁻¹ * (lam • (Aᵀ * A) + δ • (Lᵀ * L)) * P_mat⁻¹ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = P_mat⁻¹ * P_mat * P_mat⁻¹ := rfl
      _ = P_mat⁻¹ := by rw [inv_mul_of_posDef' hP_pd, Matrix.one_mul]
  rw [hmean_eq, hcov_eq] at hsum
  exact hsum.congr hjoint_eq

/-- Under `0 < lam`, `0 < δ`, `ker A ⊓ ker L = ⊥`, `InGamma0 f`, and independent Gaussian
perturbations `bHat ~ N(b, lam⁻¹ • 1)` and `cHat ~ N(c, δ⁻¹ • 1)`, the randomized regularized
least-squares estimator `variableMetricProx (jointPrecision lam A δ L) f (jointPosteriorMean ...)`
has law `regularizedGaussian (jointPosteriorMean lam A b δ L c) (jointPrecision lam A δ L)⁻¹ f`. -/
theorem hasLaw_randomizedRegularizedLeastSquares {ι κ ν Ω₀ : Type*} [Fintype ι] [Fintype κ]
    [Fintype ν] [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) {A : Matrix κ ι ℝ}
    {L : Matrix ν ι ℝ} (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    {f : EuclideanSpace ℝ ι → EReal} (hf : TauCeti.InGamma0 f)
    {bHat : Ω₀ → EuclideanSpace ℝ κ} {cHat : Ω₀ → EuclideanSpace ℝ ν}
    {b : EuclideanSpace ℝ κ} {c : EuclideanSpace ℝ ν}
    (hb : HasLaw bHat (multivariateGaussian b (lam⁻¹ • 1)) P)
    (hc : HasLaw cHat (multivariateGaussian c (δ⁻¹ • 1)) P)
    (hindep : IndepFun bHat cHat P) :
    HasLaw (fun ω ↦ TauCeti.variableMetricProx (jointPrecision lam A δ L) f
        (jointPosteriorMean lam A (bHat ω) δ L (cHat ω)))
      (regularizedGaussian (jointPosteriorMean lam A b δ L c)
        (jointPrecision lam A δ L)⁻¹ f) P := by
  have hP_pd : (jointPrecision lam A δ L).PosDef :=
    (posDef_jointPrecision_iff hlam hδ A L).mpr hker
  have hP_inv_inv : ((jointPrecision lam A δ L)⁻¹)⁻¹ = jointPrecision lam A δ L :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP_pd.isUnit)
  have hlaw := hasLaw_variableMetricProx (S := (jointPrecision lam A δ L)⁻¹)
    hP_pd.inv hf (hasLaw_jointPosteriorMean hlam hδ hker hb hc hindep)
  rwa [hP_inv_inv] at hlaw

/-- **Face-conditional posterior density and conditional prior ratio** (Subsection 3.1).
For `0 < lam`, `0 < δ`, `ker A ⊓ ker L = ⊥`, `HasPolyhedralEpigraph f`, and any cell
`F ∈ polyhedralPartition f`, the conditional distribution of the overdetermined regularized
Gaussian on `F` has `affineVolume`-density `piF` on `F` proportional both to
`exp (-(lam / 2) * ‖A x - b‖² - (δ / 2) * ‖L x - c‖² - (f x).toReal)` and, upon dividing by the
Gaussian likelihood `multivariateGaussianPDFReal (A x) (lam⁻¹ • 1) b`, to
`exp (-(δ / 2) * ‖L x - c‖² - (f x).toReal)`. -/
theorem cond_overdetermined_eq_withDensity_and_likelihood_ratio
    {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι] [DecidableEq κ]
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) {A : Matrix κ ι ℝ} {L : Matrix ν ι ℝ}
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    (b : EuclideanSpace ℝ κ) (c : EuclideanSpace ℝ ν)
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f) :
    let P_mat := jointPrecision lam A δ L
    let μ_post := jointPosteriorMean lam A b δ L c
    ∃ c_post > 0, ∃ c_prior > 0, ∃ piF : EuclideanSpace ℝ ι → ℝ, Measurable piF ∧
      cond (regularizedGaussian μ_post P_mat⁻¹ f) F =
        ((affineVolume (affineSpan ℝ F)
          ((nonempty_of_mem_polyhedralPartition hF).mono
            (subset_affineSpan ℝ F))).restrict F).withDensity
          (fun x ↦ ENNReal.ofReal (piF x)) ∧
      (∀ x ∈ F, piF x = c_post * Real.exp
        (-(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 -
          (δ / 2) * ‖L.toEuclideanLin x - c‖ ^ 2 - (f x).toReal)) ∧
      (∀ x ∈ F,
        piF x / TauCeti.Probability.multivariateGaussianPDFReal
          (A.toEuclideanLin x) (lam⁻¹ • (1 : Matrix κ κ ℝ)) b =
          c_prior * Real.exp (-(δ / 2) * ‖L.toEuclideanLin x - c‖ ^ 2 - (f x).toReal)) := by
  classical
  dsimp only
  let P_mat := jointPrecision lam A δ L
  let μ_post := jointPosteriorMean lam A b δ L c
  have hP_pd : P_mat.PosDef := (posDef_jointPrecision_iff hlam hδ A L).mpr hker
  obtain ⟨_, _, _, _, c_pen, hc_pen_pos, piF, hπ_meas, hcond_eq, _, hπ_pen⟩ :=
    exists_cond_density_proportional_gaussian_and_penalized μ_post hP_pd.inv hf hF
  have hP_inv_inv : (P_mat⁻¹)⁻¹ = P_mat :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP_pd.isUnit)
  have hμ_apply : P_mat.toEuclideanLin μ_post =
      lam • Aᵀ.toEuclideanLin b + δ • Lᵀ.toEuclideanLin c := by
    dsimp only [μ_post]; rw [jointPosteriorMean_eq_dec]
    rw [← Matrix.mul_toEuclideanLin_apply, mul_inv_of_posDef' hP_pd, one_toEuclideanLin']
  have hμ_symm (x : EuclideanSpace ℝ ι) :
      ⟪μ_post, P_mat.toEuclideanLin x⟫_ℝ = ⟪x, P_mat.toEuclideanLin μ_post⟫_ℝ := by
    calc ⟪μ_post, P_mat.toEuclideanLin x⟫_ℝ = ⟪P_matᴴ.toEuclideanLin μ_post, x⟫_ℝ := by
          rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      _ = ⟪x, P_mat.toEuclideanLin μ_post⟫_ℝ := by
          rw [hP_pd.isHermitian.eq, real_inner_comm]
  let const_shift : ℝ :=
    (lam / 2) * ‖b‖ ^ 2 + (δ / 2) * ‖c‖ ^ 2 - (1 / 2) * Matrix.weightedNorm P_mat μ_post ^ 2
  have hquad (x : EuclideanSpace ℝ ι) :
      -(1 / 2 : ℝ) * Matrix.weightedNorm P_mat (x - μ_post) ^ 2 =
        -(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 - (δ / 2) * ‖L.toEuclideanLin x - c‖ ^ 2 +
          const_shift := by
    have hP_diff : Matrix.weightedNorm P_mat (x - μ_post) ^ 2 =
        Matrix.weightedNorm P_mat x ^ 2 - 2 * ⟪x, P_mat.toEuclideanLin μ_post⟫_ℝ +
          Matrix.weightedNorm P_mat μ_post ^ 2 := by
      rw [Matrix.weightedNorm_sq_of_posSemidef hP_pd.posSemidef,
        Matrix.weightedNorm_sq_of_posSemidef hP_pd.posSemidef,
        Matrix.weightedNorm_sq_of_posSemidef hP_pd.posSemidef,
        map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hμ_symm x]; ring
    have hcross : ⟪x, P_mat.toEuclideanLin μ_post⟫_ℝ =
        lam * ⟪A.toEuclideanLin x, b⟫_ℝ + δ * ⟪L.toEuclideanLin x, c⟫_ℝ := by
      rw [hμ_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        ← Matrix.conjTranspose_eq_transpose_of_trivial A,
        ← Matrix.conjTranspose_eq_transpose_of_trivial L,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]
    rw [hP_diff, Matrix.weightedNorm_sq_of_posSemidef hP_pd.posSemidef,
      jointPrecision_norm_sq lam δ A L x, hcross, norm_sub_sq_real (A.toEuclideanLin x) b,
      norm_sub_sq_real (L.toEuclideanLin x) c]
    dsimp only [const_shift]; ring
  let c_post : ℝ := c_pen * Real.exp const_shift
  have hc_post_pos : 0 < c_post := mul_pos hc_pen_pos (Real.exp_pos _)
  let Z_lik : ℝ := (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) *
    (lam⁻¹ • (1 : Matrix κ κ ℝ)).det ^ (-(1 : ℝ) / 2)
  have hlik_pd : (lam⁻¹ • (1 : Matrix κ κ ℝ)).PosDef := Matrix.PosDef.one.smul (inv_pos.mpr hlam)
  have hZlik_pos : 0 < Z_lik :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hlik_pd.det_pos _)
  let c_prior : ℝ := c_post / Z_lik
  have hc_prior_pos : 0 < c_prior := div_pos hc_post_pos hZlik_pos
  refine ⟨c_post, hc_post_pos, c_prior, hc_prior_pos, piF, hπ_meas, hcond_eq, fun x hxF ↦ ?_,
    fun x hxF ↦ ?_⟩
  · rw [hπ_pen x hxF, hP_inv_inv, hquad x]
    dsimp only [c_post]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · have hpi := hπ_pen x hxF
    rw [hP_inv_inv, hquad x] at hpi
    have hpi' : piF x = c_post * Real.exp
        (-(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 -
          (δ / 2) * ‖L.toEuclideanLin x - c‖ ^ 2 - (f x).toReal) := by
      rw [hpi]; dsimp only [c_post]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hpi', TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    have hinv_lik : (lam⁻¹ • (1 : Matrix κ κ ℝ))⁻¹ = lam • (1 : Matrix κ κ ℝ) :=
      Matrix.inv_eq_left_inv (by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          mul_inv_cancel₀ hlam.ne', one_smul])
    have hnorm_lik : ⟪b - A.toEuclideanLin x,
        (lam⁻¹ • (1 : Matrix κ κ ℝ))⁻¹.toEuclideanLin (b - A.toEuclideanLin x)⟫_ℝ =
        lam * ‖A.toEuclideanLin x - b‖ ^ 2 := by
      rw [hinv_lik, map_smul, LinearMap.smul_apply, one_toEuclideanLin', real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_sub_rev]
    rw [hnorm_lik]
    have hZ_eq : (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) *
        (lam⁻¹ • (1 : Matrix κ κ ℝ)).det ^ (-(1 : ℝ) / 2) = Z_lik := rfl
    rw [hZ_eq, show -(lam * ‖A.toEuclideanLin x - b‖ ^ 2) / 2 =
      -(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 by ring]
    have hsplit_exp : Real.exp
        (-(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 -
          (δ / 2) * ‖L.toEuclideanLin x - c‖ ^ 2 - (f x).toReal) =
        Real.exp (-(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2) *
          Real.exp (-(δ / 2) * ‖L.toEuclideanLin x - c‖ ^ 2 - (f x).toReal) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit_exp]
    dsimp only [c_prior]
    field_simp [hZlik_pos.ne', (Real.exp_pos (-(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2)).ne']

end OverdeterminedRandomization

/-! ### Underdetermined randomization and source-condition support (Lemma 3.1) -/

section UnderdeterminedRandomization

/-- **Quadratic-splitting equivalence** between an underdetermined least-squares objective with
regularizer `f` and an overdetermined objective with shifted regularizer
`g(x) = f x - (δ/2)‖L x - c‖²`. -/
theorem underdetermined_quadratic_splitting {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (lam δ : ℝ) (A : Matrix κ ι ℝ) (L : Matrix ν ι ℝ)
    (bHat : EuclideanSpace ℝ κ) (c : EuclideanSpace ℝ ν)
    (f : EuclideanSpace ℝ ι → EReal) (x : EuclideanSpace ℝ ι) :
    let g : EuclideanSpace ℝ ι → EReal :=
      fun z ↦ by classical exact f z - (((δ / 2 : ℝ) * ‖L.toEuclideanLin z - c‖ ^ 2 : ℝ) : EReal)
    by classical exact (((lam / 2 : ℝ) * ‖A.toEuclideanLin x - bHat‖ ^ 2 : ℝ) : EReal) + f x =
      (((lam / 2 : ℝ) * ‖A.toEuclideanLin x - bHat‖ ^ 2 +
        (δ / 2 : ℝ) * ‖L.toEuclideanLin x - c‖ ^ 2 : ℝ) : EReal) + g x := by
  classical
  dsimp only
  let rA : ℝ := (lam / 2) * ‖A.toEuclideanLin x - bHat‖ ^ 2
  let rL : ℝ := (δ / 2) * ‖L.toEuclideanLin x - c‖ ^ 2
  cases hfx : f x with
  | bot => simp
  | top =>
    rw [show (⊤ : EReal) - (rL : EReal) = ⊤ from EReal.top_sub_coe rL,
      EReal.coe_add_top, EReal.coe_add_top]
  | coe t =>
    rw [show (rA : EReal) + (t : EReal) = ((rA + t : ℝ) : EReal) from (EReal.coe_add rA t).symm]
    rw [show (t : EReal) - (rL : EReal) = ((t - rL : ℝ) : EReal) from (EReal.coe_sub t rL).symm]
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring

section UnderdeterminedDefs
variable {ι κ : Type*}

/-- Objective `x ↦ f x + (1 / 2) * ‖A x - q‖²` for underdetermined regularized least squares. -/
def underdeterminedObj [Fintype ι] [Fintype κ] (A : Matrix κ ι ℝ) (q : EuclideanSpace ℝ κ)
    (f : EuclideanSpace ℝ ι → EReal) (x : EuclideanSpace ℝ ι) : EReal :=
  by classical exact f x + (((1 / 2 : ℝ) * ‖A.toEuclideanLin x - q‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `Papers.arxiv_2302_07012.underdeterminedObj`. -/
theorem underdeterminedObj_def [Fintype ι] [Fintype κ] (A : Matrix κ ι ℝ) (q : EuclideanSpace ℝ κ)
    (f : EuclideanSpace ℝ ι → EReal) (x : EuclideanSpace ℝ ι) :
    underdeterminedObj A q f x = by
      classical exact f x + (((1 / 2 : ℝ) * ‖A.toEuclideanLin x - q‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Global minimizer set `{x | ∀ z, underdeterminedObj A q f x ≤ underdeterminedObj A q f z}`. -/
def underdeterminedMinSet [Fintype ι] [Fintype κ] (A : Matrix κ ι ℝ) (q : EuclideanSpace ℝ κ)
    (f : EuclideanSpace ℝ ι → EReal) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ z, underdeterminedObj A q f x ≤ underdeterminedObj A q f z}

/-- Definitional unfolding of `Papers.arxiv_2302_07012.underdeterminedMinSet`. -/
theorem underdeterminedMinSet_def [Fintype ι] [Fintype κ] (A : Matrix κ ι ℝ)
    (q : EuclideanSpace ℝ κ) (f : EuclideanSpace ℝ ι → EReal) :
    underdeterminedMinSet A q f =
      {x | ∀ z, underdeterminedObj A q f x ≤ underdeterminedObj A q f z} := by rfl

@[simp, grind =]
theorem mem_underdeterminedMinSet_iff [Fintype ι] [Fintype κ] {A : Matrix κ ι ℝ}
    {q : EuclideanSpace ℝ κ} {f : EuclideanSpace ℝ ι → EReal} {x : EuclideanSpace ℝ ι} :
    x ∈ underdeterminedMinSet A q f ↔
      ∀ z, underdeterminedObj A q f x ≤ underdeterminedObj A q f z := by rfl

/-- Chosen minimizer `argmin_x { (1/2) ‖A x - q‖² + f x }`, defaulting to `0` if empty. -/
def underdeterminedSol [Fintype ι] [Fintype κ] (A : Matrix κ ι ℝ) (f : EuclideanSpace ℝ ι → EReal)
    (q : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι := by
  classical exact if h : (underdeterminedMinSet A q f).Nonempty then h.choose else 0

/-- Definitional unfolding of `Papers.arxiv_2302_07012.underdeterminedSol`. -/
theorem underdeterminedSol_def [Fintype ι] [Fintype κ] (A : Matrix κ ι ℝ)
    (f : EuclideanSpace ℝ ι → EReal) (q : EuclideanSpace ℝ κ) :
    underdeterminedSol A f q =
      @dite (EuclideanSpace ℝ ι) (underdeterminedMinSet A q f).Nonempty
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- Hadamard well-posedness of the underdetermined variational problem: for every perturbation `q`,
there exists a unique minimizer `x ∈ underdeterminedMinSet A q f` and the solution map
`q ↦ underdeterminedSol A f q` is continuous. -/
def IsWellPosedUnderdetermined [Fintype ι] [Fintype κ] (A : Matrix κ ι ℝ)
    (f : EuclideanSpace ℝ ι → EReal) : Prop :=
  (∀ q : EuclideanSpace ℝ κ, ∃! x : EuclideanSpace ℝ ι, x ∈ underdeterminedMinSet A q f) ∧
    Continuous (underdeterminedSol A f)

/-- Definitional unfolding of `Papers.arxiv_2302_07012.IsWellPosedUnderdetermined`. -/
theorem isWellPosedUnderdetermined_def [Fintype ι] [Fintype κ] (A : Matrix κ ι ℝ)
    (f : EuclideanSpace ℝ ι → EReal) :
    IsWellPosedUnderdetermined A f ↔
      (∀ q : EuclideanSpace ℝ κ, ∃! x : EuclideanSpace ℝ ι, x ∈ underdeterminedMinSet A q f) ∧
        Continuous (underdeterminedSol A f) := by rfl

/-- Whenever `underdeterminedMinSet A q f` is nonempty, `underdeterminedSol A f q` lies in it. -/
theorem underdeterminedSol_mem_of_nonempty [Fintype ι] [Fintype κ] {A : Matrix κ ι ℝ}
    {f : EuclideanSpace ℝ ι → EReal} {q : EuclideanSpace ℝ κ}
    (h : (underdeterminedMinSet A q f).Nonempty) :
    underdeterminedSol A f q ∈ underdeterminedMinSet A q f := by
  rw [underdeterminedSol_def]; simp only [h, ↓reduceDIte]; exact h.choose_spec

/-- Under `IsWellPosedUnderdetermined A f`, `underdeterminedSol A f q` is the unique minimizer in
`underdeterminedMinSet A q f`. -/
theorem underdeterminedSol_mem [Fintype ι] [Fintype κ] {A : Matrix κ ι ℝ}
    {f : EuclideanSpace ℝ ι → EReal} (hwp : IsWellPosedUnderdetermined A f)
    (q : EuclideanSpace ℝ κ) :
    underdeterminedSol A f q ∈ underdeterminedMinSet A q f :=
  underdeterminedSol_mem_of_nonempty ⟨(hwp.1 q).choose, (hwp.1 q).choose_spec.1⟩

/-- Under `IsWellPosedUnderdetermined A f`, any minimizer equals `underdeterminedSol A f q`. -/
theorem eq_underdeterminedSol_of_mem [Fintype ι] [Fintype κ] {A : Matrix κ ι ℝ}
    {f : EuclideanSpace ℝ ι → EReal} (hwp : IsWellPosedUnderdetermined A f)
    {q : EuclideanSpace ℝ κ} {x : EuclideanSpace ℝ ι} (hx : x ∈ underdeterminedMinSet A q f) :
    x = underdeterminedSol A f q :=
  (hwp.1 q).unique hx (underdeterminedSol_mem hwp q)

/-- Under `IsWellPosedUnderdetermined A f`, `underdeterminedSol A f` is continuous. -/
theorem continuous_underdeterminedSol [Fintype ι] [Fintype κ] {A : Matrix κ ι ℝ}
    {f : EuclideanSpace ℝ ι → EReal} (hwp : IsWellPosedUnderdetermined A f) :
    Continuous (underdeterminedSol A f) :=
  hwp.2

end UnderdeterminedDefs

section UnderdeterminedTheory
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **First-order optimality for underdetermined regularized least squares.**
For proper `f` with convex real epigraph, `x₀ ∈ underdeterminedMinSet A q f` if and only if
`Aᵀ (q - A x₀) ∈ ∂f(x₀)`. -/
theorem mem_underdeterminedMinSet_iff_mem_subdifferential {A : Matrix κ ι ℝ}
    {q : EuclideanSpace ℝ κ} {f : EuclideanSpace ℝ ι → EReal} (hprop : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)})
    {x₀ : EuclideanSpace ℝ ι} :
    x₀ ∈ underdeterminedMinSet A q f ↔
      by classical exact Aᵀ.toEuclideanLin (q - A.toEuclideanLin x₀) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x₀ := by
  classical
  constructor
  · intro hx₀
    have hx₀_ne_top : f x₀ ≠ ⊤ := by
      obtain ⟨z, hz⟩ := hprop.exists_ne_top
      have hle := hx₀ z
      rw [underdeterminedObj_def, underdeterminedObj_def] at hle
      by_contra htop
      rw [htop, EReal.top_add_coe, top_le_iff, EReal.add_eq_top_iff] at hle
      exact hz (hle.elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (EReal.coe_ne_top _)))
    have hx₀_ne_bot : f x₀ ≠ ⊥ := hprop.ne_bot x₀
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
      (innerₗ (EuclideanSpace ℝ ι)) hprop.ne_bot hx₀_ne_top).mpr fun z hz ↦ ?_
    have hfx₀_coe : f x₀ = ((f x₀).toReal : EReal) := (EReal.coe_toReal hx₀_ne_top hx₀_ne_bot).symm
    have hline (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
        (f x₀).toReal + (1 / 2 : ℝ) * ‖A.toEuclideanLin x₀ - q‖ ^ 2 ≤
          (1 - t) * (f x₀).toReal + t * (f z).toReal +
            (1 / 2 : ℝ) * ‖A.toEuclideanLin (x₀ + t • (z - x₀)) - q‖ ^ 2 := by
      let y := (1 - t) • x₀ + t • z
      have hy_eq : x₀ + t • (z - x₀) = y := by dsimp only [y]; module
      rw [hy_eq]
      have hmin := hx₀ y
      rw [underdeterminedObj_def, underdeterminedObj_def, hfx₀_coe, ← EReal.coe_add] at hmin
      have hconv_f : f y ≤ (((1 - t) * (f x₀).toReal + t * (f z).toReal : ℝ) : EReal) :=
        hconv (show (x₀, (f x₀).toReal) ∈ _ from EReal.le_coe_toReal hx₀_ne_top)
          (show (z, (f z).toReal) ∈ _ from EReal.le_coe_toReal hz)
          (sub_nonneg.mpr ht1) ht0.le (by ring)
      have hle_y : f y + (((1 / 2 : ℝ) * ‖A.toEuclideanLin y - q‖ ^ 2 : ℝ) : EReal) ≤
          (((1 - t) * (f x₀).toReal + t * (f z).toReal +
            (1 / 2 : ℝ) * ‖A.toEuclideanLin y - q‖ ^ 2 : ℝ) : EReal) := by
        rw [EReal.coe_add]; exact add_le_add_left hconv_f _
      exact EReal.coe_le_coe_iff.mp (hmin.trans hle_y)
    have hquad_step (t : ℝ) :
        (1 / 2 : ℝ) * ‖A.toEuclideanLin (x₀ + t • (z - x₀)) - q‖ ^ 2 -
          (1 / 2 : ℝ) * ‖A.toEuclideanLin x₀ - q‖ ^ 2 =
          t * ⟪z - x₀, Aᵀ.toEuclideanLin (A.toEuclideanLin x₀ - q)⟫_ℝ +
            (t ^ 2 / 2) * ‖A.toEuclideanLin (z - x₀)‖ ^ 2 := by
      have hlin : A.toEuclideanLin (x₀ + t • (z - x₀)) - q =
          (A.toEuclideanLin x₀ - q) + t • A.toEuclideanLin (z - x₀) := by
        rw [map_add, map_smul]; abel
      have hadj : ⟪A.toEuclideanLin x₀ - q, t • A.toEuclideanLin (z - x₀)⟫_ℝ =
          t * ⟪z - x₀, Aᵀ.toEuclideanLin (A.toEuclideanLin x₀ - q)⟫_ℝ := by
        rw [real_inner_smul_right]; congr 1
        calc ⟪A.toEuclideanLin x₀ - q, A.toEuclideanLin (z - x₀)⟫_ℝ
            = ⟪A.toEuclideanLin (z - x₀), A.toEuclideanLin x₀ - q⟫_ℝ := real_inner_comm _ _
          _ = ⟪z - x₀, Aᵀ.toEuclideanLin (A.toEuclideanLin x₀ - q)⟫_ℝ := by
              rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
                Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      rw [hlin, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hadj]; ring
    have hlim_step (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
        (f x₀).toReal ≤ (f z).toReal +
          ⟪z - x₀, Aᵀ.toEuclideanLin (A.toEuclideanLin x₀ - q)⟫_ℝ +
          (t / 2) * ‖A.toEuclideanLin (z - x₀)‖ ^ 2 := by
      have h1 := hline t ht0 ht1
      have h2 := hquad_step t
      have hmul : 0 ≤ (f z).toReal - (f x₀).toReal +
          ⟪z - x₀, Aᵀ.toEuclideanLin (A.toEuclideanLin x₀ - q)⟫_ℝ +
          (t / 2) * ‖A.toEuclideanLin (z - x₀)‖ ^ 2 := by
        have hmul' : 0 ≤ t * ((f z).toReal - (f x₀).toReal +
            ⟪z - x₀, Aᵀ.toEuclideanLin (A.toEuclideanLin x₀ - q)⟫_ℝ +
            (t / 2) * ‖A.toEuclideanLin (z - x₀)‖ ^ 2) := by linarith
        exact nonneg_of_mul_nonneg_right hmul' ht0
      linarith
    have hno_t : (f x₀).toReal ≤ (f z).toReal +
        ⟪z - x₀, Aᵀ.toEuclideanLin (A.toEuclideanLin x₀ - q)⟫_ℝ := by
      by_contra! hgt
      let ε := (f x₀).toReal - (f z).toReal -
        ⟪z - x₀, Aᵀ.toEuclideanLin (A.toEuclideanLin x₀ - q)⟫_ℝ
      have hε : 0 < ε := by dsimp [ε]; linarith
      let t := min 1 (ε / (‖A.toEuclideanLin (z - x₀)‖ ^ 2 + 1))
      have ht0 : 0 < t := lt_min zero_lt_one (by positivity)
      have h3 := hlim_step t ht0 (min_le_left _ _)
      have htb : t * ‖A.toEuclideanLin (z - x₀)‖ ^ 2 < ε := by
        have hle : t ≤ ε / (‖A.toEuclideanLin (z - x₀)‖ ^ 2 + 1) := min_le_right _ _
        calc t * ‖A.toEuclideanLin (z - x₀)‖ ^ 2
            < t * (‖A.toEuclideanLin (z - x₀)‖ ^ 2 + 1) :=
              mul_lt_mul_of_pos_left (lt_add_one _) ht0
          _ ≤ (ε / (‖A.toEuclideanLin (z - x₀)‖ ^ 2 + 1)) *
                (‖A.toEuclideanLin (z - x₀)‖ ^ 2 + 1) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = ε := div_mul_cancel₀ _ (by positivity)
      linarith
    rw [innerₗ_apply_apply, ← neg_sub (A.toEuclideanLin x₀) q, map_neg, inner_neg_right]
    linarith
  · intro hsub z
    rw [underdeterminedObj_def, underdeterminedObj_def]
    rcases eq_or_ne (f z) ⊤ with hfz | hfz
    · rw [hfz, EReal.top_add_coe]; exact le_top
    · have hfx₀_bot : f x₀ ≠ ⊥ := hprop.ne_bot x₀
      have hfx₀_top : f x₀ ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hsub
      have hfx₀_coe : f x₀ = ((f x₀).toReal : EReal) := (EReal.coe_toReal hfx₀_top hfx₀_bot).symm
      have hfz_coe : f z = ((f z).toReal : EReal) := (EReal.coe_toReal hfz (hprop.ne_bot z)).symm
      rw [hfx₀_coe, hfz_coe, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hfg := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
        (innerₗ (EuclideanSpace ℝ ι)) hsub hfz
      rw [innerₗ_apply_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial A,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        map_sub] at hfg
      have hdiff : A.toEuclideanLin z - q =
          (A.toEuclideanLin x₀ - q) + (A.toEuclideanLin z - A.toEuclideanLin x₀) := by abel
      have hsq : ‖A.toEuclideanLin z - q‖ ^ 2 =
          ‖A.toEuclideanLin x₀ - q‖ ^ 2 +
            2 * ⟪A.toEuclideanLin z - A.toEuclideanLin x₀, A.toEuclideanLin x₀ - q⟫_ℝ +
            ‖A.toEuclideanLin z - A.toEuclideanLin x₀‖ ^ 2 := by
        rw [hdiff, norm_add_sq_real, real_inner_comm (A.toEuclideanLin x₀ - q)]
      have hinner_neg :
          ⟪A.toEuclideanLin z - A.toEuclideanLin x₀, q - A.toEuclideanLin x₀⟫_ℝ =
            -⟪A.toEuclideanLin z - A.toEuclideanLin x₀, A.toEuclideanLin x₀ - q⟫_ℝ := by
        rw [← neg_sub (A.toEuclideanLin x₀) q, inner_neg_right]
      rw [hsq]
      linarith [hinner_neg, sq_nonneg ‖A.toEuclideanLin z - A.toEuclideanLin x₀‖]

/-- Sufficient criterion for `IsWellPosedUnderdetermined A f`: when `f ∈ Γ₀` is coercive and
at most one minimizer exists for every `q`, global minimizers exist and depend continuously on `q`.
-/
theorem wellPosed_underdetermined_of_coercive_unique {A : Matrix κ ι ℝ}
    {f : EuclideanSpace ℝ ι → EReal} (hprop : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f)
    (hcoer : ∀ M : ℝ, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ ι, R ≤ ‖x‖ → (M : EReal) < f x)
    (huniq : ∀ q : EuclideanSpace ℝ κ, ∀ x y : EuclideanSpace ℝ ι,
      x ∈ underdeterminedMinSet A q f → y ∈ underdeterminedMinSet A q f → x = y) :
    IsWellPosedUnderdetermined A f := by
  classical
  obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top
  have hx₀_bot : f x₀ ≠ ⊥ := hprop.ne_bot x₀
  have hsol_ex : ∀ q : EuclideanSpace ℝ κ, ∃! x, x ∈ underdeterminedMinSet A q f := fun q ↦ by
    let M : ℝ := (f x₀).toReal + (1 / 2 : ℝ) * ‖A.toEuclideanLin x₀ - q‖ ^ 2
    obtain ⟨R₀, hR₀⟩ := hcoer M
    let R : ℝ := max R₀ (‖x₀‖ + 1)
    have hK_ne : (closedBall (0 : EuclideanSpace ℝ ι) R).Nonempty :=
      nonempty_closedBall.mpr (le_trans (by positivity) (le_max_right R₀ (‖x₀‖ + 1)))
    have hx₀_mem : x₀ ∈ closedBall (0 : EuclideanSpace ℝ ι) R := by
      rw [mem_closedBall_zero_iff]; linarith [le_max_right R₀ (‖x₀‖ + 1)]
    have hobj_lsc : LowerSemicontinuous (underdeterminedObj A q f) := by
      have hq_cont : Continuous (fun x : EuclideanSpace ℝ ι ↦
          (1 / 2 : ℝ) * ‖A.toEuclideanLin x - q‖ ^ 2) :=
        continuous_const.mul ((A.toEuclideanLin.toContinuousLinearMap.continuous.sub
          continuous_const).norm.pow 2)
      rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y
      induction y with
      | top =>
        rw [show underdeterminedObj A q f ⁻¹' Ioi (⊤ : EReal) = ∅ from
          eq_empty_of_forall_notMem fun _ h ↦ not_top_lt (mem_Ioi.mp (mem_preimage.mp h))]
        exact isOpen_empty
      | bot =>
        rw [show underdeterminedObj A q f ⁻¹' Ioi (⊥ : EReal) = univ from
          eq_univ_of_forall fun z ↦ mem_Ioi.mpr (bot_lt_iff_ne_bot.mpr fun h ↦ by
            have h' : f z + (((1 / 2 : ℝ) * ‖A.toEuclideanLin z - q‖ ^ 2 : ℝ) : EReal) = ⊥ := by
              rwa [← underdeterminedObj_def]
            exact (EReal.add_eq_bot_iff.mp h').elim (hprop.ne_bot z) (EReal.coe_ne_bot _))]
        exact isOpen_univ
      | coe r =>
        rw [isOpen_iff_eventually]; intro z hz
        simp only [mem_preimage, mem_Ioi] at hz
        rw [underdeterminedObj_def] at hz
        let ψz := (1 / 2 : ℝ) * ‖A.toEuclideanLin z - q‖ ^ 2
        have hlt_f : ((r - ψz : ℝ) : EReal) < f z := by
          rcases eq_or_ne (f z) ⊤ with hfz | hfz
          · exact hfz ▸ EReal.coe_lt_top _
          · rw [← EReal.coe_toReal hfz (hprop.ne_bot z), ← EReal.coe_add,
              EReal.coe_lt_coe_iff] at hz
            rw [← EReal.coe_toReal hfz (hprop.ne_bot z), EReal.coe_lt_coe_iff]
            dsimp only [ψz]; linarith
        obtain ⟨s, hs_lo, hs_hi⟩ := EReal.lt_iff_exists_real_btwn.mp hlt_f
        have hrs : r - s < ψz := by linarith [EReal.coe_lt_coe_iff.mp hs_lo]
        filter_upwards [(hlsc.isOpen_preimage (s : EReal)).mem_nhds hs_hi,
          hq_cont.continuousAt.eventually (lt_mem_nhds hrs)] with w hw₁ hw₂
        simp only [mem_preimage, mem_Ioi] at hw₁ ⊢
        rw [underdeterminedObj_def]
        rcases eq_or_ne (f w) ⊤ with hfw | hfw
        · rw [hfw, EReal.top_add_coe]; exact EReal.coe_lt_top r
        · rw [← EReal.coe_toReal hfw (hprop.ne_bot w), EReal.coe_lt_coe_iff] at hw₁
          rw [← EReal.coe_toReal hfw (hprop.ne_bot w), ← EReal.coe_add, EReal.coe_lt_coe_iff]
          have hw₂' : r - s < (1 / 2 : ℝ) * ‖A.toEuclideanLin w - q‖ ^ 2 := hw₂
          linarith
    obtain ⟨x_star, _, hx_min⟩ :=
      LowerSemicontinuousOn.exists_isMinOn (f := underdeterminedObj A q f) hK_ne
        (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R) (hobj_lsc.lowerSemicontinuousOn _)
    have hx_global : x_star ∈ underdeterminedMinSet A q f := fun z ↦ by
      by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ ι) R
      · exact isMinOn_iff.mp hx_min z hz
      · have hz_norm : R₀ ≤ ‖z‖ :=
          (le_max_left R₀ (‖x₀‖ + 1)).trans (not_le.mp (mt mem_closedBall_zero_iff.mpr hz)).le
        have hfz := hR₀ z hz_norm
        have hobj_x₀ : underdeterminedObj A q f x₀ = (M : EReal) := by
          rw [underdeterminedObj_def, ← EReal.coe_toReal hx₀ hx₀_bot, ← EReal.coe_add]
        have hobj_z : (M : EReal) ≤ underdeterminedObj A q f z := by
          rw [underdeterminedObj_def]
          exact le_add_of_le_of_nonneg hfz.le (EReal.coe_nonneg.mpr (by positivity))
        exact (isMinOn_iff.mp hx_min x₀ hx₀_mem).trans (hobj_x₀.symm ▸ hobj_z)
    exact ⟨x_star, hx_global, fun y hy ↦ huniq q y x_star hy hx_global⟩
  refine ⟨hsol_ex, continuous_iff_continuousAt.mpr fun q₀ ↦ ?_⟩
  refine tendsto_nhds_iff_seq_tendsto.mpr fun qseq hq_lim ↦ ?_
  let xseq : ℕ → EuclideanSpace ℝ ι := fun n ↦ underdeterminedSol A f (qseq n)
  let x_lim : EuclideanSpace ℝ ι := underdeterminedSol A f q₀
  have hmem_n (n : ℕ) : xseq n ∈ underdeterminedMinSet A (qseq n) f :=
    underdeterminedSol_mem_of_nonempty ⟨(hsol_ex (qseq n)).choose, (hsol_ex (qseq n)).choose_spec.1⟩
  have hmem_0 : x_lim ∈ underdeterminedMinSet A q₀ f :=
    underdeterminedSol_mem_of_nonempty ⟨(hsol_ex q₀).choose, (hsol_ex q₀).choose_spec.1⟩
  obtain ⟨C_q, hC_q⟩ := (hq_lim.cauchySeq.isBounded_range).subset_closedBall 0
  let M_bd : ℝ := (f x₀).toReal + (‖A.toEuclideanLin x₀‖ + C_q) ^ 2
  obtain ⟨R_bd, hR_bd⟩ := hcoer M_bd
  have hxseq_bdd : ∀ n : ℕ, xseq n ∈ closedBall (0 : EuclideanSpace ℝ ι) R_bd := fun n ↦ by
    rw [mem_closedBall_zero_iff]; by_contra! hgt
    have h1 := (hmem_n n) x₀
    have hqn_le : ‖qseq n‖ ≤ C_q := by simpa only [mem_closedBall_zero_iff] using hC_q ⟨n, rfl⟩
    have hnorm_q : (1 / 2 : ℝ) * ‖A.toEuclideanLin x₀ - qseq n‖ ^ 2 ≤
        (‖A.toEuclideanLin x₀‖ + C_q) ^ 2 := by
      have htri : ‖A.toEuclideanLin x₀ - qseq n‖ ≤ ‖A.toEuclideanLin x₀‖ + C_q :=
        (norm_sub_le _ _).trans (add_le_add_right hqn_le _)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖A.toEuclideanLin x₀‖ + C_q)]
    have hobj_x₀ : underdeterminedObj A (qseq n) f x₀ ≤ (M_bd : EReal) := by
      rw [underdeterminedObj_def, ← EReal.coe_toReal hx₀ hx₀_bot, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      dsimp only [M_bd]; linarith
    have hfx_gt : (M_bd : EReal) < f (xseq n) := hR_bd (xseq n) hgt.le
    have hobj_n : (M_bd : EReal) < underdeterminedObj A (qseq n) f (xseq n) := by
      rw [underdeterminedObj_def]
      exact lt_of_lt_of_le hfx_gt (le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by positivity)))
    exact (hobj_n.trans_le (h1.trans hobj_x₀)).false
  by_contra hnot_tendsto
  rw [Metric.tendsto_atTop] at hnot_tendsto; push Not at hnot_tendsto
  obtain ⟨ε, hε_pos, hbad⟩ := hnot_tendsto
  have hφ_ex : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, ε ≤ dist (xseq (φ n)) x_lim := by
    choose g hg_ge hg_dist using hbad
    let φ : ℕ → ℕ := fun n ↦ Nat.recOn n (g 0) fun _ prev ↦ g (prev + 1)
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (hg_ge (φ n + 1))
    refine ⟨φ, hφ_mono, fun n ↦ ?_⟩
    cases n with
    | zero => exact hg_dist 0
    | succ k => exact hg_dist (φ k + 1)
  obtain ⟨φ, hφ_mono, hφ_far⟩ := hφ_ex
  obtain ⟨x_sub, _, ψ, hψ_mono, hx_sub_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R_bd).tendsto_subseq
      (fun n ↦ hxseq_bdd (φ n))
  have hsub_mem : x_sub ∈ underdeterminedMinSet A q₀ f := by
    let vseq : ℕ → EuclideanSpace ℝ ι :=
      fun n ↦ Aᵀ.toEuclideanLin (qseq (φ (ψ n)) - A.toEuclideanLin (xseq (φ (ψ n))))
    have hv_sub (n : ℕ) :
        vseq n ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f (xseq (φ (ψ n))) :=
      (mem_underdeterminedMinSet_iff_mem_subdifferential hprop hconv).mp (hmem_n (φ (ψ n)))
    have hq_sub_lim : Tendsto (fun n ↦ qseq (φ (ψ n))) atTop (𝓝 q₀) :=
      hq_lim.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
    have hv_lim : Tendsto vseq atTop
        (𝓝 (Aᵀ.toEuclideanLin (q₀ - A.toEuclideanLin x_sub))) :=
      Aᵀ.toEuclideanLin.toContinuousLinearMap.continuous.tendsto _ |>.comp
        (hq_sub_lim.sub (A.toEuclideanLin.toContinuousLinearMap.continuous.tendsto _ |>.comp
          hx_sub_lim))
    have hx_sub_opt := TauCeti.mem_subdifferential_of_tendsto
      (TauCeti.inGamma0_iff.mpr ⟨hprop, hconv, hlsc⟩) hx_sub_lim hv_lim hv_sub
    exact (mem_underdeterminedMinSet_iff_mem_subdifferential hprop hconv).mpr hx_sub_opt
  have heq : x_sub = x_lim := huniq q₀ x_sub x_lim hsub_mem hmem_0
  rw [heq] at hx_sub_lim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hx_sub_lim) ε hε_pos
  exact (hN N le_rfl).not_ge (hφ_far (ψ N))

/-- **Source-condition characterization (minimizer-set form).**
For proper `f` with convex real epigraph, there exists `q` with `x₀ ∈ underdeterminedMinSet A q f`
if and only if `∂f(x₀) ∩ range Aᵀ` is nonempty. -/
theorem exists_perturbation_mem_underdeterminedMinSet_iff {A : Matrix κ ι ℝ}
    {f : EuclideanSpace ℝ ι → EReal} (hprop : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)})
    (x₀ : EuclideanSpace ℝ ι) :
    (∃ q : EuclideanSpace ℝ κ, x₀ ∈ underdeterminedMinSet A q f) ↔
      by classical exact (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x₀ ∩
        Set.range Aᵀ.toEuclideanLin).Nonempty := by
  classical
  constructor
  · rintro ⟨q, hq⟩
    rw [mem_underdeterminedMinSet_iff_mem_subdifferential hprop hconv] at hq
    exact ⟨_, hq, q - A.toEuclideanLin x₀, rfl⟩
  · rintro ⟨_, hsub, y, rfl⟩
    refine ⟨y + A.toEuclideanLin x₀,
      (mem_underdeterminedMinSet_iff_mem_subdifferential hprop hconv).mpr ?_⟩
    simpa only [add_sub_cancel_right] using hsub

/-- **Source-condition characterization (Lemma 3.1, Part 1).**
Under `IsWellPosedUnderdetermined A f`, `x₀ = underdeterminedSol A f q` for some `q` if and only
if `∂f(x₀) ∩ range Aᵀ` is nonempty. -/
theorem exists_perturbation_eq_underdeterminedSol_iff {A : Matrix κ ι ℝ}
    {f : EuclideanSpace ℝ ι → EReal} (hprop : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hwp : IsWellPosedUnderdetermined A f) (x₀ : EuclideanSpace ℝ ι) :
    (∃ q : EuclideanSpace ℝ κ, x₀ = underdeterminedSol A f q) ↔
      by classical exact (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x₀ ∩
        Set.range Aᵀ.toEuclideanLin).Nonempty := by
  rw [← exists_perturbation_mem_underdeterminedMinSet_iff hprop hconv x₀]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, hq ▸ underdeterminedSol_mem hwp q⟩,
    fun ⟨q, hq⟩ ↦ ⟨q, eq_underdeterminedSol_of_mem hwp hq⟩⟩

/-- **Support of underdetermined randomized regularized reconstruction (Lemma 3.1, Part 2).**
Under `IsWellPosedUnderdetermined A f`, for any Borel measure `μq` with full support `univ`,
the topological support of `μq.map (underdeterminedSol A f)` equals
`closure {x ∈ erealDom f | (∂f(x) ∩ range Aᵀ).Nonempty}`. -/
theorem support_underdeterminedSol_eq_closure {A : Matrix κ ι ℝ}
    {f : EuclideanSpace ℝ ι → EReal} (hprop : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hwp : IsWellPosedUnderdetermined A f) {μq : Measure (EuclideanSpace ℝ κ)}
    (hsupp : μq.support = Set.univ) :
    (μq.map (underdeterminedSol A f)).support =
      closure {x ∈ erealDom f |
        by classical exact (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x ∩
          Set.range Aᵀ.toEuclideanLin).Nonempty} := by
  classical
  rw [support_map_eq_closure_image μq (continuous_underdeterminedSol hwp), hsupp, Set.image_univ]
  congr 1; ext x; simp only [Set.mem_range, mem_ofPred_eq, mem_erealDom_iff]
  constructor
  · rintro ⟨q, rfl⟩
    have hmem : (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f
        (underdeterminedSol A f q) ∩ Set.range Aᵀ.toEuclideanLin).Nonempty :=
      (exists_perturbation_eq_underdeterminedSol_iff hprop hconv hwp
        (underdeterminedSol A f q)).mp ⟨q, rfl⟩
    rcases hmem with ⟨v, hv_sub, hv_rng⟩
    exact ⟨TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hv_sub, v, hv_sub, hv_rng⟩
  · rintro ⟨_, hmem⟩
    rcases (exists_perturbation_eq_underdeterminedSol_iff hprop hconv hwp x).mpr hmem with ⟨q, rfl⟩
    exact ⟨q, rfl⟩

/-- Random-variable `HasLaw` companion to `support_underdeterminedSol_eq_closure`. -/
theorem support_hasLaw_underdeterminedSol_eq_closure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {A : Matrix κ ι ℝ} {f : EuclideanSpace ℝ ι → EReal}
    (hprop : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hwp : IsWellPosedUnderdetermined A f) {qHat : Ω₀ → EuclideanSpace ℝ κ}
    {μq : Measure (EuclideanSpace ℝ κ)} (hq : HasLaw qHat μq P)
    (hsupp : μq.support = Set.univ) :
    (P.map (fun ω ↦ underdeterminedSol A f (qHat ω))).support =
      closure {x ∈ erealDom f |
        by classical exact (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x ∩
          Set.range Aᵀ.toEuclideanLin).Nonempty} := by
  have hcomp : P.map (fun ω ↦ underdeterminedSol A f (qHat ω)) =
      μq.map (underdeterminedSol A f) := by
    rw [← hq.map_eq, AEMeasurable.map_map_of_aemeasurable
      (continuous_underdeterminedSol hwp).measurable.aemeasurable hq.aemeasurable]
    rfl
  rw [hcomp, support_underdeterminedSol_eq_closure hprop hconv hwp hsupp]

end UnderdeterminedTheory
end UnderdeterminedRandomization

end Papers.arxiv_2302_07012

