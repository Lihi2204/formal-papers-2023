module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthias J. Ehrhardt and Lindon Roberts, "Analyzing Inexact Hypergradients for Bilevel Learning",
arXiv:2301.04764 (revised2), https://arxiv.org/abs/2301.04764. Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.HeavyBall
public import PaperLib.Optimization.FirstOrder.StronglyConvexFista
public import Papers.arxiv_2301_04764.ErrorBounds
public import Papers.arxiv_2301_04764.UnifiedAlgorithm

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Specialized Solver Convergence Rates and End-to-End Hypergradient Bounds

Formalization of Section 2.2 (`\label{thm_inexact_ad_orig}`) and Section 4.2
(`\label{sec_specialized_bounds}`), together with combined end-to-end a priori hypergradient error
bounds, from Matthias J. Ehrhardt and Lindon Roberts, *Analyzing Inexact Hypergradients for Bilevel
Learning* (`arXiv:2301.04764`, revised2).

## Main declarations

- **IAD+GD and IAD+HB fixed-point convergence (`Papers.«arxiv-2301.04764»`)**:
  - `iadGdEstimate_sub_iftMatrix_le`, `iadGdEstimate_sub_iftMatrix_le_of_le_inv_L`,
    `iadGdEstimate_sub_iftMatrix_le_optimal`,
  - `iadHbEstimate_sub_iftMatrix_le_rate`, `iadHbEstimate_sub_iftMatrix_le`,
    `iadHbEstimate_sub_iftMatrix_le_optimal`.
- **Specialized lower-level solver rates (`Papers.«arxiv-2301.04764»`)**:
  - `lowerGdIter_sub_lowerMin_le`, `lowerGdIter_sub_lowerMin_le_optimal`,
  - `lowerHbIter_quad_sub_lowerMin_le_optimal`, `lowerHbIter_quad_sub_lowerMin_le_optimal_same`,
  - `scFistaX_sub_lowerMin_sq_le`, `scFistaX_sub_lowerMin_le`.
- **Linear-system residual bounds on `quadSubproblem` (`Papers.«arxiv-2301.04764»`)**:
  - `quadGdIter_residual_le_optimal`, `quadHbIter_residual_le_optimal`, `cgIterate_residual_le`.
- **Combined end-to-end a priori hypergradient error bounds (`Papers.«arxiv-2301.04764»`)**:
  - `norm_gradient_le_norm_gradient_lowerMin_add`,
  - `ift_gd_gd_apriori_bound`, `iadGd_apriori_bound`, `ift_fista_cg_apriori_bound`,
    `ift_quadHb_cg_apriori_bound`, `ift_gd_cg_apriori_bound`, `iadHb_quadHb_apriori_bound`.

## Source correspondence

From `main_arxiv_revised2.tex`:
- Section 2.2 `\label{thm_inexact_ad_orig}`:
  `iadGdEstimate_sub_iftMatrix_le`, `iadGdEstimate_sub_iftMatrix_le_of_le_inv_L`,
  `iadGdEstimate_sub_iftMatrix_le_optimal`, `iadHbEstimate_sub_iftMatrix_le_rate`,
  `iadHbEstimate_sub_iftMatrix_le`, `iadHbEstimate_sub_iftMatrix_le_optimal`.
- Section 4.2 `\label{sec_specialized_bounds}`:
  - `\label{eq_gd_convergence_1}`: `lowerGdIter_sub_lowerMin_le_optimal`.
  - `\label{eq_hb_convergence_1}` (quadratic specialization):
    `lowerHbIter_quad_sub_lowerMin_le_optimal`, `lowerHbIter_quad_sub_lowerMin_le_optimal_same`.
  - `\label{eq_fista_convegence_1}`: `scFistaX_sub_lowerMin_sq_le`, `scFistaX_sub_lowerMin_le`.
  - Linear-system GD residual: `quadGdIter_residual_le_optimal`.
  - `\label{eq_hb_convergence_2}`: `quadHbIter_residual_le_optimal`.
  - CG residual bound: `cgIterate_residual_le`.
- Combined end-to-end hypergradient bounds (`\label{thm:apriori}` + Section 4.2):
  `norm_gradient_le_norm_gradient_lowerMin_add`, `ift_gd_gd_apriori_bound`,
  `iadGd_apriori_bound`, `ift_fista_cg_apriori_bound`, `ift_quadHb_cg_apriori_bound`,
  `ift_gd_cg_apriori_bound`, `iadHb_quadHb_apriori_bound`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2301_04764

section SharedHelpers

variable {d n : ℕ}

private lemma l2_opNorm_transpose {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial M, Matrix.l2_opNorm_conjTranspose]

private lemma norm_toEuclideanLin_le {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ :=
  M.l2_opNorm_mulVec x

private lemma l2_opNorm_pow_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    ∀ k : ℕ, ‖M ^ k‖ ≤ ‖M‖ ^ k
  | 0 => by simpa only [pow_zero] using Matrix.l2_opNorm_one_le
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_pow_le M k) (norm_nonneg M))

private lemma hessYY_mulVec_inv_cancel {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ (Fin d)) : A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.mul_nonsing_inv A hdet, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (v : EuclideanSpace ℝ (Fin m)) : 0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v.ofLp

private lemma inner_toEuclideanLin_comm_symm {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (u v : EuclideanSpace ℝ (Fin m)) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪M.toEuclideanLin u, v⟫_ℝ := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  conv_rhs => rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.isSymm.eq, dotProduct_comm]

private lemma eigenvalues_hessYY_mem_Icc
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (hg : LowerSmoothStrongConvex g θ μ L)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hg.isHermitian_hessYY y).eigenvalues i ∈ Set.Icc μ L := by
  let hA := hg.isHermitian_hessYY y
  let v := hA.eigenvectorBasis i
  have hv : ⟪v, v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hA.eigenvectorBasis.norm_eq_one i, one_pow]
  have hAv : (hessYY g θ y).toEuclideanLin v = hA.eigenvalues i • v := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.toEuclideanLin_eigenvectorBasis i
  have h1v : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hlo := inner_toEuclideanLin_nonneg_of_posSemidef (Matrix.le_iff.mp (hg.hess_lower y)) v
  have hhi := inner_toEuclideanLin_nonneg_of_posSemidef (Matrix.le_iff.mp (hg.hess_upper y)) v
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hAv, h1v,
    inner_sub_right, real_inner_smul_right, hv] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma heavyBall_optimal_params_valid {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    let lamOpt := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
    let α := 4 / (Real.sqrt L + Real.sqrt μ) ^ 2
    let β := lamOpt ^ 2
    lamOpt ∈ Set.Ico (0 : ℝ) 1 ∧ β ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < α ∧ α < 2 * (1 + β) / L := by
  intro lamOpt α β
  have hL : 0 < L := hμ.trans_le hμL
  have hsum : 0 < Real.sqrt L + Real.sqrt μ :=
    add_pos (Real.sqrt_pos.mpr hL) (Real.sqrt_pos.mpr hμ)
  have hlam0 : 0 ≤ lamOpt := div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hμL)) hsum.le
  have hlam1 : lamOpt < 1 := (div_lt_one hsum).mpr (by linarith [Real.sqrt_pos.mpr hμ])
  have h1β : 1 + β = 2 * (L + μ) / (Real.sqrt L + Real.sqrt μ) ^ 2 := by
    dsimp only [β, lamOpt]; field_simp [hsum.ne']
    nlinarith [Real.sq_sqrt hL.le, Real.sq_sqrt hμ.le]
  refine ⟨⟨hlam0, hlam1⟩, ⟨sq_nonneg _, (sq_lt_one_iff₀ hlam0).mpr hlam1⟩, by positivity, ?_⟩
  rw [h1β, lt_div_iff₀ hL]; dsimp only [α]
  have hdiv := div_lt_div_of_pos_right (by linarith : 4 * L < 4 * (L + μ)) (sq_pos_of_pos hsum)
  linarith [show 4 / (Real.sqrt L + Real.sqrt μ) ^ 2 * L =
      4 * L / (Real.sqrt L + Real.sqrt μ) ^ 2 by ring,
    show 2 * (2 * (L + μ) / (Real.sqrt L + Real.sqrt μ) ^ 2) =
      4 * (L + μ) / (Real.sqrt L + Real.sqrt μ) ^ 2 by ring]

private lemma norm_iftEstimate_sub_iftMatrix_le_of_dist
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ Bmax rate : ℝ}
    (hB : ∀ z, ‖jacYTheta g θ z‖ ≤ Bmax)
    (y q : EuclideanSpace ℝ (Fin d))
    (hq : ‖q - (hessYY g θ y)⁻¹.toEuclideanLin (gradient f y)‖ ≤ rate * (μ⁻¹ * ‖gradient f y‖)) :
    ‖iftEstimate g θ y q - (iftMatrix g θ y).toEuclideanLin (gradient f y)‖ ≤
      rate * (Bmax / μ) * ‖gradient f y‖ := by
  rw [← iftEstimate_hessYY_inv_eq_iftMatrix, iftEstimate_def, iftEstimate_def, neg_sub_neg,
    ← map_sub, ← neg_sub q, map_neg, norm_neg]
  have hop := norm_toEuclideanLin_le (jacYTheta g θ y)ᵀ
    (q - (hessYY g θ y)⁻¹.toEuclideanLin (gradient f y))
  rw [l2_opNorm_transpose] at hop
  have hBmax_nn : 0 ≤ Bmax := (norm_nonneg _).trans (hB y)
  refine (hop.trans (mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _))).trans
    ((mul_le_mul_of_nonneg_left hq hBmax_nn).trans_eq (by rw [div_eq_mul_inv]; ring))

private lemma norm_hessYY_sub_gradient_le_of_dist
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L factor : ℝ} (hg : LowerSmoothStrongConvex g θ μ L)
    (xtilde q : EuclideanSpace ℝ (Fin d))
    (hq : ‖q - (hessYY g θ xtilde)⁻¹.toEuclideanLin (gradient f xtilde)‖ ≤
      factor * (μ⁻¹ * ‖gradient f xtilde‖)) :
    ‖(hessYY g θ xtilde).toEuclideanLin q - gradient f xtilde‖ ≤
      factor * (L / μ) * ‖gradient f xtilde‖ := by
  have hgrad := norm_gradient_quadSubproblem_le_L_mul_norm_sub f hg xtilde q
  rw [gradient_quadSubproblem_of_isSymm f (hg.isSymm_hessYY xtilde)] at hgrad
  exact hgrad.trans ((mul_le_mul_of_nonneg_left hq hg.L_pos.le).trans_eq (by
    rw [div_eq_mul_inv]; ring))

end SharedHelpers

/-! ### Section 2.2: IAD+GD and IAD+HB Convergence (`\label{thm_inexact_ad_orig}`) -/

section InexactADConvergence

variable {d n : ℕ}

private lemma l2_opNorm_one_sub_smul_hessYY_le
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L α : ℝ} (hg : LowerSmoothStrongConvex g θ μ L)
    (hα0 : 0 < α) (y : EuclideanSpace ℝ (Fin d)) :
    ‖1 - α • hessYY g θ y‖ ≤ max |1 - α * μ| |1 - α * L| := by
  let hA := hg.isHermitian_hessYY y
  rw [hA.one_sub_smul_eq_conjStarAlgAut_diagonal α, Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr fun i ↦ ?_
  have heig := eigenvalues_hessYY_mem_Icc hg y i
  simp only [Real.norm_eq_abs, RCLike.ofReal_real_eq_id, id_eq]
  exact abs_le.mpr
    ⟨by linarith [mul_le_mul_of_nonneg_left heig.2 hα0.le, neg_abs_le (1 - α * L),
          le_max_right |1 - α * μ| |1 - α * L|],
     by linarith [mul_le_mul_of_nonneg_left heig.1 hα0.le, le_abs_self (1 - α * μ),
          le_max_left |1 - α * μ| |1 - α * L|]⟩

private lemma norm_quadGdIter_sub_inv_le
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L α : ℝ} (hg : LowerSmoothStrongConvex g θ μ L)
    (hα0 : 0 < α) (y : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    let lamGD := max |1 - α * μ| |1 - α * L|
    ‖quadGdIter f g θ y α K - (hessYY g θ y)⁻¹.toEuclideanLin (gradient f y)‖ ≤
      lamGD ^ K * (μ⁻¹ * ‖gradient f y‖) := by
  intro lamGD
  let A := hessYY g θ y; let qStar := A⁻¹.toEuclideanLin (gradient f y)
  have hAqStar : A.toEuclideanLin qStar = gradient f y :=
    hessYY_mulVec_inv_cancel (hg.isUnit_hessYY y) (gradient f y)
  have hstep : ∀ k, ‖quadGdIter f g θ y α k - qStar‖ ≤ lamGD ^ k * ‖0 - qStar‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hrec : quadGdIter f g θ y α (k + 1) - qStar =
          (1 - α • A).toEuclideanLin (quadGdIter f g θ y α k - qStar) := by
        rw [quadGdIter_succ, quadGdStep_def,
          gradient_quadSubproblem_of_isSymm f (hg.isSymm_hessYY y),
          show A.toEuclideanLin (quadGdIter f g θ y α k) - gradient f y =
            A.toEuclideanLin (quadGdIter f g θ y α k - qStar) by rw [map_sub, hAqStar],
          show (1 - α • A).toEuclideanLin (quadGdIter f g θ y α k - qStar) =
            (quadGdIter f g θ y α k - qStar) -
              α • A.toEuclideanLin (quadGdIter f g θ y α k - qStar) by
            apply WithLp.ofLp_injective 2; ext i
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]]
        abel
      have hmul := ((norm_toEuclideanLin_le (1 - α • A) _).trans
        (mul_le_mul_of_nonneg_right (l2_opNorm_one_sub_smul_hessYY_le hg hα0 y)
          (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left ih (le_max_of_le_left (abs_nonneg _)))
      rw [hrec]; simpa only [pow_succ', mul_assoc] using hmul
  have hq0 : ‖(0 : EuclideanSpace ℝ (Fin d)) - qStar‖ ≤ μ⁻¹ * ‖gradient f y‖ := by
    rw [zero_sub, norm_neg]
    exact (norm_toEuclideanLin_le A⁻¹ (gradient f y)).trans
      (mul_le_mul_of_nonneg_right (hg.l2_opNorm_hessYY_inv_le y) (norm_nonneg _))
  exact (hstep K).trans
    (mul_le_mul_of_nonneg_left hq0 (pow_nonneg (le_max_of_le_left (abs_nonneg _)) K))

/-- **IAD+GD linear convergence on the sharp step-size range**:
for `0 < α < 2 / L`, `lamGD := max |1 - α * μ| |1 - α * L| ∈ Set.Ico 0 1` and for every `y, K`,
`‖iadGdEstimate f g θ y α K - (iftMatrix g θ y).toEuclideanLin (gradient f y)‖ ≤
lamGD ^ K * (Bmax / μ) * ‖gradient f y‖`. Does not require `LowerJacobianLipschitz`. -/
theorem iadGdEstimate_sub_iftMatrix_le
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L Bmax α : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L) (hB : ∀ z, ‖jacYTheta g θ z‖ ≤ Bmax)
    (hα0 : 0 < α) (hαL : α < 2 / L) :
    let lamGD := max |1 - α * μ| |1 - α * L|
    lamGD ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ (y : EuclideanSpace ℝ (Fin d)) (K : ℕ),
        ‖iadGdEstimate f g θ y α K - (iftMatrix g θ y).toEuclideanLin (gradient f y)‖ ≤
          lamGD ^ K * (Bmax / μ) * ‖gradient f y‖ := by
  intro lamGD
  have hαL_mul : α * L < 2 := (lt_div_iff₀ hg.L_pos).mp hαL
  have hαμ_mul : α * μ < 2 := (mul_le_mul_of_nonneg_left hg.mu_le_L hα0.le).trans_lt hαL_mul
  refine ⟨⟨le_max_of_le_left (abs_nonneg _), max_lt
      (abs_lt.mpr ⟨by linarith, by linarith [mul_pos hα0 hg.mu_pos]⟩)
      (abs_lt.mpr ⟨by linarith, by linarith [mul_pos hα0 hg.L_pos]⟩)⟩, fun y K ↦ ?_⟩
  rw [iadGdEstimate_eq_iftEstimate_of_isSymm f (hg.isSymm_hessYY y) α K]
  exact norm_iftEstimate_sub_iftMatrix_le_of_dist f hB y _ (norm_quadGdIter_sub_inv_le f hg hα0 y K)

/-- **IAD+GD linear convergence under `0 < α ≤ 1 / L`**:
produces `lamGD ∈ Set.Ico 0 1` covering both arbitrary `y` and `lowerGdIter g θ α y₀ K`. -/
theorem iadGdEstimate_sub_iftMatrix_le_of_le_inv_L
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L Bmax α : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L) (hB : ∀ z, ‖jacYTheta g θ z‖ ≤ Bmax)
    (hα0 : 0 < α) (hαL : α ≤ 1 / L) :
    ∃ lamGD ∈ Set.Ico (0 : ℝ) 1,
      (∀ (y : EuclideanSpace ℝ (Fin d)) (K : ℕ),
        ‖iadGdEstimate f g θ y α K - (iftMatrix g θ y).toEuclideanLin (gradient f y)‖ ≤
          lamGD ^ K * (Bmax / μ) * ‖gradient f y‖) ∧
      (∀ (y₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ),
        let xK := lowerGdIter g θ α y₀ K
        ‖iadGdEstimate f g θ xK α K - (iftMatrix g θ xK).toEuclideanLin (gradient f xK)‖ ≤
          lamGD ^ K * (Bmax / μ) * ‖gradient f xK‖) := by
  obtain ⟨hmem, hbound⟩ := iadGdEstimate_sub_iftMatrix_le f hg hB hα0
    (hαL.trans_lt (div_lt_div_of_pos_right one_lt_two hg.L_pos))
  exact ⟨_, hmem, hbound, fun y₀ K ↦ hbound (lowerGdIter g θ α y₀ K) K⟩

/-- **Optimal-step IAD+GD linear convergence**: at `α = 2 / (L + μ)`, attains
`(L - μ) / (L + μ) ∈ Set.Ico 0 1` for arbitrary `y` and `lowerGdIter g θ (2 / (L + μ)) y₀ K`. -/
theorem iadGdEstimate_sub_iftMatrix_le_optimal
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L Bmax : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L) (hB : ∀ z, ‖jacYTheta g θ z‖ ≤ Bmax) :
    let α := 2 / (L + μ); let lamOpt := (L - μ) / (L + μ)
    lamOpt ∈ Set.Ico (0 : ℝ) 1 ∧
      (∀ (y : EuclideanSpace ℝ (Fin d)) (K : ℕ),
        ‖iadGdEstimate f g θ y α K - (iftMatrix g θ y).toEuclideanLin (gradient f y)‖ ≤
          lamOpt ^ K * (Bmax / μ) * ‖gradient f y‖) ∧
      (∀ (y₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ),
        let xK := lowerGdIter g θ α y₀ K
        ‖iadGdEstimate f g θ xK α K - (iftMatrix g θ xK).toEuclideanLin (gradient f xK)‖ ≤
          lamOpt ^ K * (Bmax / μ) * ‖gradient f xK‖) := by
  intro α lamOpt
  have hsum_pos : 0 < L + μ := add_pos hg.L_pos hg.mu_pos
  obtain ⟨_, hbound⟩ := iadGdEstimate_sub_iftMatrix_le f hg hB (div_pos two_pos hsum_pos)
    (div_lt_div_of_pos_left two_pos hg.L_pos (by linarith [hg.mu_pos]))
  have hμ_eq : 1 - α * μ = lamOpt := by dsimp only [α, lamOpt]; field_simp [hsum_pos.ne']; ring
  have hL_eq : 1 - α * L = -lamOpt := by dsimp only [α, lamOpt]; field_simp [hsum_pos.ne']; ring
  have hlam_nn : 0 ≤ lamOpt := div_nonneg (sub_nonneg.mpr hg.mu_le_L) hsum_pos.le
  rw [show max |1 - α * μ| |1 - α * L| = lamOpt by
    rw [hμ_eq, hL_eq, abs_neg, abs_of_nonneg hlam_nn, max_self]] at hbound
  exact ⟨⟨hlam_nn, (div_lt_one hsum_pos).mpr (by linarith [hg.mu_pos])⟩, hbound,
    fun y₀ K ↦ hbound (lowerGdIter g θ α y₀ K) K⟩

private lemma heavyBallCompanion_toEuclideanLin_apply (α β lam a b : ℝ) :
    ((Optimization.heavyBallCompanion α β lam).toEuclideanLin (WithLp.toLp 2 ![a, b])) 0 =
      (1 + β - α * lam) * a - β * b ∧
    ((Optimization.heavyBallCompanion α β lam).toEuclideanLin (WithLp.toLp 2 ![a, b])) 1 = a := by
  have h00 : Optimization.heavyBallCompanion α β lam 0 0 = 1 + β - α * lam :=
    (congrFun (congrFun (Optimization.heavyBallCompanion_def α β lam) 0) 0 : _)
  have h01 : Optimization.heavyBallCompanion α β lam 0 1 = -β :=
    (congrFun (congrFun (Optimization.heavyBallCompanion_def α β lam) 0) 1 : _)
  have h10 : Optimization.heavyBallCompanion α β lam 1 0 = 1 :=
    (congrFun (congrFun (Optimization.heavyBallCompanion_def α β lam) 1) 0 : _)
  have h11 : Optimization.heavyBallCompanion α β lam 1 1 = 0 :=
    (congrFun (congrFun (Optimization.heavyBallCompanion_def α β lam) 1) 1 : _)
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  constructor <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01, h10, h11] <;> ring

private lemma norm_fin2_le_abs_add (w : EuclideanSpace ℝ (Fin 2)) : ‖w‖ ≤ |w 0| + |w 1| := by
  refine (sq_le_sq₀ (norm_nonneg w) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, add_sq, sq_abs, sq_abs]
  simp only [Real.norm_eq_abs, sq_abs]
  change w 0 ^ 2 + w 1 ^ 2 ≤ w 0 ^ 2 + 2 * |w 0| * |w 1| + w 1 ^ 2
  linarith [mul_nonneg (abs_nonneg (w 0)) (abs_nonneg (w 1))]

private lemma fin1_statePair_eq_companion_pow (α β lam₀ a b : ℝ) (k : ℕ) :
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ lam₀)
    let g₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun q ↦ A₁.toEuclideanLin q - 0
    let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let p := Optimization.heavyBallPair g₁ α β (a • e₁) (b • e₁) k
    WithLp.toLp 2 ![p.1 0, p.2 0] =
      ((Optimization.heavyBallCompanion α β lam₀) ^ k).toEuclideanLin (WithLp.toLp 2 ![a, b]) := by
  intro A₁ g₁ e₁
  induction k with
  | zero => apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [e₁, EuclideanSpace.single]
  | succ k ih =>
    apply WithLp.ofLp_injective 2; ext i
    have hA1 : ∀ v : EuclideanSpace ℝ (Fin 1), (g₁ v) 0 = lam₀ * v 0 := fun v ↦ by
      simp [g₁, A₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hpow : ((Optimization.heavyBallCompanion α β lam₀) ^ (k + 1)).toEuclideanLin
        (WithLp.toLp 2 ![a, b]) = (Optimization.heavyBallCompanion α β lam₀).toEuclideanLin
          (WithLp.toLp 2 ![(Optimization.heavyBallPair g₁ α β (a • e₁) (b • e₁) k).1 0,
            (Optimization.heavyBallPair g₁ α β (a • e₁) (b • e₁) k).2 0]) := by
      rw [pow_succ', Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      exact congrArg (Optimization.heavyBallCompanion α β lam₀).toEuclideanLin ih.symm
    have hcomp := heavyBallCompanion_toEuclideanLin_apply α β lam₀
      ((Optimization.heavyBallPair g₁ α β (a • e₁) (b • e₁) k).1 0)
      ((Optimization.heavyBallPair g₁ α β (a • e₁) (b • e₁) k).2 0)
    change _ = (((Optimization.heavyBallCompanion α β lam₀) ^ (k + 1)).toEuclideanLin
      (WithLp.toLp 2 ![a, b])).ofLp i
    rw [hpow]; fin_cases i
    · change (Optimization.heavyBallPair g₁ α β (a • e₁) (b • e₁) (k + 1)).1 0 = _
      rw [Optimization.heavyBallPair_succ, Optimization.heavyBallStep_fst]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hA1]
      rw [show ((Optimization.heavyBallCompanion α β lam₀).toEuclideanLin _).ofLp ⟨0, _⟩ =
        ((Optimization.heavyBallCompanion α β lam₀).toEuclideanLin _) 0 from rfl, hcomp.1]; ring
    · change (Optimization.heavyBallPair g₁ α β (a • e₁) (b • e₁) (k + 1)).2 0 = _
      rw [Optimization.heavyBallPair_succ, Optimization.heavyBallStep_snd]; exact hcomp.2.symm

private lemma exists_pow_heavyBallCompanion_lt {α β μ L lam₀ γ : ℝ}
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα0 : 0 < α) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hαL : α < 2 * (1 + β) / L) (hlam : lam₀ ∈ Set.Icc μ L) (hγ : 0 < γ) :
    ∃ m : ℕ, 1 ≤ m ∧
      ‖(Optimization.heavyBallCompanion α β lam₀) ^ m‖ <
        (Optimization.heavyBallRate α β μ L + γ) ^ m := by
  let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ lam₀)
  let g₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun q ↦ A₁.toEuclideanLin q - 0
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hμA₁ : μ • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ A₁ := by
    rw [Matrix.le_iff, show A₁ - μ • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.diagonal (fun _ ↦ lam₀ - μ) by ext i j; fin_cases i; fin_cases j; simp [A₁]]
    exact Matrix.PosSemidef.diagonal fun _ ↦ sub_nonneg.mpr hlam.1
  have hA₁L : A₁ ≤ L • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Matrix.le_iff, show L • (1 : Matrix (Fin 1) (Fin 1) ℝ) - A₁ =
        Matrix.diagonal (fun _ ↦ L - lam₀) by ext i j; fin_cases i; fin_cases j; simp [A₁]]
    exact Matrix.PosSemidef.diagonal fun _ ↦ sub_nonneg.mpr hlam.2
  obtain ⟨c₀, hc₀, hbound, _⟩ := Optimization.heavyBallIter_linearSystem_sub_le_rate
    hμ hμL hμA₁ hA₁L 0 hβ hα0 hαL (γ / 2) (half_pos hγ)
  let r := Optimization.heavyBallRate α β μ L
  have hr_nn : 0 ≤ r := (Optimization.heavyBallRate_mem_Ico hβ hα0 hμ hμL hαL).1
  have hρ_pos : 0 < r + γ := add_pos_of_nonneg_of_pos hr_nn hγ
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.single, PiLp.norm_single]
  have hqStar0 : A₁⁻¹.toEuclideanLin (0 : EuclideanSpace ℝ (Fin 1)) = 0 := map_zero _
  have hpair_norm : ∀ (a b : ℝ) (j : ℕ), |a| ≤ 1 → |b| ≤ 1 →
      ‖((Optimization.heavyBallCompanion α β lam₀) ^ (j + 1)).toEuclideanLin
        (WithLp.toLp 2 ![a, b])‖ ≤ c₀ * ((r + γ / 2) ^ (j + 1) + (r + γ / 2) ^ j) :=
    fun a b j ha hb ↦ by
      have hmax1 : max ‖a • e₁ - 0‖ ‖b • e₁ - 0‖ ≤ 1 := by
        rw [sub_zero, sub_zero, norm_smul, norm_smul, he₁, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le ha hb
      have h1 := hbound (a • e₁) (b • e₁) (j + 1); have h2 := hbound (a • e₁) (b • e₁) j
      rw [hqStar0, sub_zero, Optimization.heavyBallIter_def] at h1 h2
      have h1' : |(Optimization.heavyBallPair g₁ α β (a • e₁) (b • e₁) (j + 1)).1 0| ≤
          c₀ * (r + γ / 2) ^ (j + 1) := (PiLp.norm_apply_le _ (0 : Fin 1)).trans (h1.trans
        (mul_le_of_le_one_right (mul_nonneg hc₀.le (pow_nonneg (by positivity) _)) hmax1))
      have h2' : |(Optimization.heavyBallPair g₁ α β (a • e₁) (b • e₁) (j + 1)).2 0| ≤
          c₀ * (r + γ / 2) ^ j := by
        rw [Optimization.heavyBallPair_snd, Optimization.heavyBallIter_def]
        exact (PiLp.norm_apply_le _ (0 : Fin 1)).trans (h2.trans (mul_le_of_le_one_right
          (mul_nonneg hc₀.le (pow_nonneg (by positivity) _)) hmax1))
      rw [← fin1_statePair_eq_companion_pow α β lam₀ a b (j + 1)]
      exact (norm_fin2_le_abs_add _).trans (by
        change |(Optimization.heavyBallPair g₁ α β (a • e₁) (b • e₁) (j + 1)).1 0| +
          |(Optimization.heavyBallPair g₁ α β (a • e₁) (b • e₁) (j + 1)).2 0| ≤ _
        linarith)
  have hnorm_op : ∀ j : ℕ, ‖(Optimization.heavyBallCompanion α β lam₀) ^ (j + 1)‖ ≤
      2 * c₀ * ((r + γ / 2) ^ (j + 1) + (r + γ / 2) ^ j) := fun j ↦ by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hv_eq : v = v 0 • WithLp.toLp 2 ![1, 0] + v 1 • WithLp.toLp 2 ![0, 1] := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
    have hTlin : ((Optimization.heavyBallCompanion α β lam₀) ^ (j + 1)).toEuclideanLin v =
        v 0 • ((Optimization.heavyBallCompanion α β lam₀) ^ (j + 1)).toEuclideanLin
          (WithLp.toLp 2 ![1, 0]) +
        v 1 • ((Optimization.heavyBallCompanion α β lam₀) ^ (j + 1)).toEuclideanLin
          (WithLp.toLp 2 ![0, 1]) := by conv_lhs => rw [hv_eq, map_add, map_smul, map_smul]
    rw [Matrix.toEuclideanCLM_apply, hTlin]
    calc ‖v 0 • _ + v 1 • _‖
        ≤ |v 0| * ‖_‖ + |v 1| * ‖_‖ := (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
      _ ≤ ‖v‖ * (c₀ * ((r + γ / 2) ^ (j + 1) + (r + γ / 2) ^ j)) +
          ‖v‖ * (c₀ * ((r + γ / 2) ^ (j + 1) + (r + γ / 2) ^ j)) :=
          add_le_add (mul_le_mul (PiLp.norm_apply_le v 0)
              (hpair_norm 1 0 j (by norm_num) (by norm_num)) (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul (PiLp.norm_apply_le v 1)
              (hpair_norm 0 1 j (by norm_num) (by norm_num)) (norm_nonneg _) (norm_nonneg _))
      _ = 2 * c₀ * ((r + γ / 2) ^ (j + 1) + (r + γ / 2) ^ j) * ‖v‖ := by ring
  let q := (r + γ / 2) / (r + γ)
  have hq0 : 0 ≤ q := div_nonneg (by positivity) hρ_pos.le
  have hq1 : q < 1 := (div_lt_one hρ_pos).mpr (by linarith)
  have hlim : Tendsto (fun j : ℕ ↦ 2 * c₀ * (q ^ (j + 1) + (r + γ)⁻¹ * q ^ j)) atTop (𝓝 0) := by
    have hq_lim := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    have hq_shift : Tendsto (fun j : ℕ ↦ q ^ (j + 1)) atTop (𝓝 0) :=
      (hq_lim.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl
    simpa only [add_zero, mul_zero] using
      (hq_shift.add (hq_lim.const_mul (r + γ)⁻¹)).const_mul (2 * c₀)
  obtain ⟨j, hj⟩ := (hlim.eventually (Iio_mem_nhds one_pos)).exists
  have hj_mul : 2 * c₀ * ((r + γ / 2) ^ (j + 1) + (r + γ / 2) ^ j) < (r + γ) ^ (j + 1) := by
    refine lt_of_eq_of_lt ?_ ((mul_lt_mul_of_pos_right hj (pow_pos hρ_pos (j + 1))).trans_eq
      (one_mul _))
    have hq_pow : ∀ k, (r + γ / 2) ^ k = q ^ k * (r + γ) ^ k := fun k ↦ by
      rw [← mul_pow, div_mul_cancel₀ _ hρ_pos.ne']
    rw [hq_pow (j + 1), hq_pow j, pow_succ (r + γ) j]; field_simp [hρ_pos.ne']
  exact ⟨j + 1, Nat.succ_pos j, (hnorm_op j).trans_lt hj_mul⟩

private lemma uniform_pow_heavyBallCompanion_le {α β μ L γ : ℝ}
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα0 : 0 < α) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hαL : α < 2 * (1 + β) / L) (hγ : 0 < γ) :
    ∃ C > 0, ∀ lam ∈ Set.Icc μ L, ∀ k : ℕ,
      ‖(Optimization.heavyBallCompanion α β lam) ^ k‖ ≤
        C * (Optimization.heavyBallRate α β μ L + γ) ^ k := by
  let r := Optimization.heavyBallRate α β μ L
  have hρ_pos : 0 < r + γ :=
    add_pos_of_nonneg_of_pos (Optimization.heavyBallRate_mem_Ico hβ hα0 hμ hμL hαL).1 hγ
  have hmat_cont : Continuous (fun lam : ℝ ↦ Optimization.heavyBallCompanion α β lam) := by
    rw [show (fun lam : ℝ ↦ Optimization.heavyBallCompanion α β lam) =
        fun lam i j ↦ match i, j with
          | 0, 0 => 1 + β - α * lam | 0, 1 => -β | 1, 0 => 1 | 1, 1 => 0 by
      ext lam i j; rw [Optimization.heavyBallCompanion_def]; rfl]
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ by fin_cases i <;> fin_cases j <;> fun_prop
  have hnorm_cont : ∀ m : ℕ,
      Continuous (fun lam : ℝ ↦ ‖(Optimization.heavyBallCompanion α β lam) ^ m‖) := fun m ↦ by
    have hclm := (Matrix.continuous_toEuclideanCLM (ι := Fin 2) (𝕜 := ℝ)).comp
      (Continuous.pow hmat_cont m)
    simpa only [Function.comp_apply, Pi.pow_apply, Matrix.l2_opNorm_toEuclideanCLM] using hclm.norm
  choose m hm_pos hm_lt using fun x : Set.Icc μ L ↦
    exists_pow_heavyBallCompanion_lt hβ hα0 hμ hμL hαL x.property hγ
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Set.Icc μ L ↦ {lam : ℝ | ‖(Optimization.heavyBallCompanion α β lam) ^ (m x)‖ <
      (r + γ) ^ (m x)})
    (fun x ↦ isOpen_lt (hnorm_cont (m x)) continuous_const)
    (fun lam hlam ↦ Set.mem_iUnion.mpr ⟨⟨lam, hlam⟩, hm_lt ⟨lam, hlam⟩⟩)
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := μ) (b := L)).bddAbove_image (hnorm_cont 1).continuousOn
  let B := max B₀ 1
  have hB_le : ∀ lam ∈ Set.Icc μ L, ‖Optimization.heavyBallCompanion α β lam‖ ≤ B :=
    fun lam hlam ↦ by
      have hb := hB₀ (Set.mem_image_of_mem _ hlam); rw [pow_one] at hb
      exact hb.trans (le_max_left _ _)
  let Mmax := s.sup m; let rhoMin := min 1 (r + γ)
  have hrhoMin_pos : 0 < rhoMin := lt_min one_pos hρ_pos
  let C := (B / rhoMin) ^ Mmax
  refine ⟨C, by positivity, fun lam hlam k ↦ ?_⟩
  obtain ⟨i, hi, hlam_i⟩ := Set.mem_iUnion₂.mp (hs hlam)
  let q := k / m i; let rem := k % m i
  have hrem_le : rem ≤ Mmax := (Nat.mod_lt k (hm_pos i)).le.trans (Finset.le_sup hi)
  have hk_eq : k = m i * q + rem := (Nat.div_add_mod k (m i)).symm
  have hB_rem : ‖Optimization.heavyBallCompanion α β lam‖ ^ rem ≤ B ^ Mmax :=
    (pow_le_pow_left₀ (norm_nonneg _) (hB_le lam hlam) rem).trans
      (pow_le_pow_right₀ (le_max_right _ _) hrem_le)
  have hBM : B ^ Mmax ≤ C * (r + γ) ^ rem := by
    rw [show B ^ Mmax = C * rhoMin ^ Mmax by
      dsimp only [C]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero Mmax hrhoMin_pos.ne')]]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hrhoMin_pos.le (min_le_left _ _)
      hrem_le).trans (pow_le_pow_left₀ hrhoMin_pos.le (min_le_right _ _) rem)) (by positivity)
  calc ‖(Optimization.heavyBallCompanion α β lam) ^ k‖
      = ‖((Optimization.heavyBallCompanion α β lam) ^ (m i)) ^ q *
          (Optimization.heavyBallCompanion α β lam) ^ rem‖ := by rw [hk_eq, pow_add, pow_mul]
    _ ≤ ‖(Optimization.heavyBallCompanion α β lam) ^ (m i)‖ ^ q *
          ‖Optimization.heavyBallCompanion α β lam‖ ^ rem :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (l2_opNorm_pow_le _ q)
          (l2_opNorm_pow_le _ rem) (norm_nonneg _) (pow_nonneg (norm_nonneg _) q))
    _ ≤ (r + γ) ^ (m i * q) * (C * (r + γ) ^ rem) := by
        rw [pow_mul]; exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hlam_i) q)
          (hB_rem.trans hBM) (pow_nonneg (norm_nonneg _) _) (pow_nonneg (pow_nonneg hρ_pos.le _) q)
    _ = C * (r + γ) ^ k := by rw [mul_left_comm, ← pow_add, ← hk_eq]

private lemma norm_quadHbIter_sub_inv_le_rate
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L α β γ : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα0 : 0 < α) (hαL : α < 2 * (1 + β) / L) (hγ : 0 < γ) :
    ∃ c > 0, ∀ (y : EuclideanSpace ℝ (Fin d)) (K : ℕ),
      ‖quadHbIter f g θ y α β K - (hessYY g θ y)⁻¹.toEuclideanLin (gradient f y)‖ ≤
        c * (Optimization.heavyBallRate α β μ L + γ) ^ K * (μ⁻¹ * ‖gradient f y‖) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    uniform_pow_heavyBallCompanion_le hβ hα0 hg.mu_pos hg.mu_le_L hαL hγ
  let r := Optimization.heavyBallRate α β μ L
  have hr_nn : 0 ≤ r := (Optimization.heavyBallRate_mem_Ico hβ hα0 hg.mu_pos hg.mu_le_L hαL).1
  refine ⟨Real.sqrt 2 * C, mul_pos (Real.sqrt_pos.mpr zero_lt_two) hC_pos, fun y K ↦ ?_⟩
  let A := hessYY g θ y; let b := gradient f y; let qStar := A⁻¹.toEuclideanLin b
  let hA := hg.isHermitian_hessYY y; let bas := hA.eigenvectorBasis
  have hAqStar : A.toEuclideanLin qStar = b := hessYY_mulVec_inv_cancel (hg.isUnit_hessYY y) b
  let gq : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun q ↦ A.toEuclideanLin q - b
  have hst : ∀ m, quadHbState f g θ y α β m = Optimization.heavyBallPair gq α β 0 0 m := fun m ↦ by
    induction m with
    | zero => rw [quadHbState_zero, Optimization.heavyBallPair_zero]
    | succ m ih =>
      rw [quadHbState_succ, Optimization.heavyBallPair_succ, ih, quadHbStep_def,
        Optimization.heavyBallStep_def, gradient_quadSubproblem_of_isSymm f (hg.isSymm_hessYY y)]
  let e : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun m ↦ (Optimization.heavyBallPair gq α β 0 0 m).1 - qStar
  let e' : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun m ↦ (Optimization.heavyBallPair gq α β 0 0 m).2 - qStar
  let w : ℕ → Fin d → EuclideanSpace ℝ (Fin 2) :=
    fun m i ↦ WithLp.toLp 2 ![bas.repr (e m) i, bas.repr (e' m) i]
  have hrec_vec : ∀ m : ℕ,
      e (m + 1) = (1 + β) • e m - α • A.toEuclideanLin (e m) - β • e' m ∧
      e' (m + 1) = e m := fun m ↦ by
    refine ⟨?_, by simp [e', e, Optimization.heavyBallPair_succ]⟩
    dsimp only [e, e']; rw [Optimization.heavyBallPair_succ, Optimization.heavyBallStep_fst,
      show gq (Optimization.heavyBallPair gq α β 0 0 m).1 =
        A.toEuclideanLin ((Optimization.heavyBallPair gq α β 0 0 m).1 - qStar) by
        simp only [gq, map_sub]; exact congrArg (A.toEuclideanLin _ - ·) hAqStar.symm,
      show (Optimization.heavyBallPair gq α β 0 0 m).1 -
        (Optimization.heavyBallPair gq α β 0 0 m).2 =
        ((Optimization.heavyBallPair gq α β 0 0 m).1 - qStar) -
        ((Optimization.heavyBallPair gq α β 0 0 m).2 - qStar) by abel,
      add_smul, one_smul, smul_sub]
    abel
  have hcomp_step : ∀ (m : ℕ) (i : Fin d), w (m + 1) i =
      (Optimization.heavyBallCompanion α β (hA.eigenvalues i)).toEuclideanLin (w m i) :=
    fun m i ↦ by
      apply WithLp.ofLp_injective 2; ext j
      have hrepr_A : bas.repr (A.toEuclideanLin (e m)) i =
          hA.eigenvalues i * bas.repr (e m) i := by
        rw [bas.repr_apply_apply, inner_toEuclideanLin_comm_symm hA, show A.toEuclideanLin (bas i) =
          hA.eigenvalues i • bas i by simpa only [RCLike.ofReal_real_eq_id, id_eq] using
            hA.toEuclideanLin_eigenvectorBasis i, real_inner_smul_left, ← bas.repr_apply_apply]
      have hcomp := heavyBallCompanion_toEuclideanLin_apply α β (hA.eigenvalues i)
        (bas.repr (e m) i) (bas.repr (e' m) i)
      rcases hrec_vec m with ⟨hm1, hm2⟩
      fin_cases j
      · change bas.repr (e (m + 1)) i = _
        rw [hm1, map_sub, map_sub, map_smul, map_smul, map_smul, PiLp.sub_apply, PiLp.sub_apply,
          PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          hrepr_A, show ((Optimization.heavyBallCompanion α β (hA.eigenvalues i)).toEuclideanLin
            (WithLp.toLp 2 ![bas.repr (e m) i, bas.repr (e' m) i])).ofLp ⟨0, _⟩ =
            ((Optimization.heavyBallCompanion α β (hA.eigenvalues i)).toEuclideanLin
            (WithLp.toLp 2 ![bas.repr (e m) i, bas.repr (e' m) i])) 0 from rfl, hcomp.1]
        ring
      · change bas.repr (e' (m + 1)) i = _; rw [hm2]
        exact hcomp.2.symm
  have hpow_w : ∀ (m : ℕ) (i : Fin d), w m i =
      ((Optimization.heavyBallCompanion α β (hA.eigenvalues i)) ^ m).toEuclideanLin (w 0 i) :=
    fun m i ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [hcomp_step m i, ih, pow_succ', Matrix.toEuclideanLin,
          ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have hnorm_eq : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 = ∑ i : Fin d, (bas.repr x i) ^ 2 :=
    fun x ↦ by
      rw [← bas.repr.norm_map x, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hw_sum0 : ∑ i : Fin d, ‖w 0 i‖ ^ 2 = 2 * ‖qStar‖ ^ 2 := by
    rw [show 2 * ‖qStar‖ ^ 2 = ‖e 0‖ ^ 2 + ‖e' 0‖ ^ 2 by simp [e, e', norm_neg]; ring,
      hnorm_eq (e 0), hnorm_eq (e' 0), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [w, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hsq_sum : ‖e K‖ ^ 2 ≤ (C * (r + γ) ^ K) ^ 2 * (2 * ‖qStar‖ ^ 2) := by
    rw [← hw_sum0, hnorm_eq (e K), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord_le : (bas.repr (e K) i) ^ 2 ≤ ‖w K i‖ ^ 2 := by
      have hwsq : ‖w K i‖ ^ 2 = (bas.repr (e K) i) ^ 2 + (bas.repr (e' K) i) ^ 2 := by
        simp [w, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      linarith [sq_nonneg (bas.repr (e' K) i)]
    have hCi := (norm_toEuclideanLin_le ((Optimization.heavyBallCompanion α β
      (hA.eigenvalues i)) ^ K) (w 0 i)).trans
      (mul_le_mul_of_nonneg_right (hC _ (eigenvalues_hessYY_mem_Icc hg y i) K) (norm_nonneg _))
    exact hcoord_le.trans (by
      rw [hpow_w K i]; simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hCi 2)
  have heK_le : ‖e K‖ ≤ (Real.sqrt 2 * C) * (r + γ) ^ K * ‖qStar‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq_sum.trans_eq (by
      simp only [mul_pow, Real.sq_sqrt zero_le_two]; ring))
  have hqStar_le : ‖qStar‖ ≤ μ⁻¹ * ‖b‖ := (norm_toEuclideanLin_le A⁻¹ b).trans
    (mul_le_mul_of_nonneg_right (hg.l2_opNorm_hessYY_inv_le y) (norm_nonneg b))
  rw [show quadHbIter f g θ y α β K - qStar = e K by rw [quadHbIter_def, hst K]]
  exact heK_le.trans (mul_le_mul_of_nonneg_left hqStar_le (by positivity))

/-- **IAD+HB linear convergence in explicit `Optimization.heavyBallRate` form**: for
`β ∈ [0, 1)` and `0 < α < 2 * (1 + β) / L`, `Optimization.heavyBallRate α β μ L ∈ Set.Ico 0 1`
and for every `γ > 0` there exists `c > 0` (independent of `y` and `K`) such that for all `y` and
`K`, `‖iadHbEstimate f g θ y α β K - (iftMatrix g θ y).toEuclideanLin (gradient f y)‖ ≤
c * (Optimization.heavyBallRate α β μ L + γ) ^ K * (Bmax / μ) * ‖gradient f y‖`. -/
theorem iadHbEstimate_sub_iftMatrix_le_rate
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L Bmax α β : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L) (hB : ∀ z, ‖jacYTheta g θ z‖ ≤ Bmax)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα0 : 0 < α) (hαL : α < 2 * (1 + β) / L) :
    Optimization.heavyBallRate α β μ L ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ γ > 0, ∃ c > 0, ∀ (y : EuclideanSpace ℝ (Fin d)) (K : ℕ),
        ‖iadHbEstimate f g θ y α β K - (iftMatrix g θ y).toEuclideanLin (gradient f y)‖ ≤
          c * (Optimization.heavyBallRate α β μ L + γ) ^ K * (Bmax / μ) * ‖gradient f y‖ := by
  refine ⟨Optimization.heavyBallRate_mem_Ico hβ hα0 hg.mu_pos hg.mu_le_L hαL, fun γ hγ ↦ ?_⟩
  obtain ⟨c, hc, hquad⟩ := norm_quadHbIter_sub_inv_le_rate f hg hβ hα0 hαL hγ
  exact ⟨c, hc, fun y K ↦ by
    rw [iadHbEstimate_eq_iftEstimate_of_isSymm f (hg.isSymm_hessYY y) α β K]
    exact norm_iftEstimate_sub_iftMatrix_le_of_dist f hB y _ (hquad y K)⟩

/-- **IAD+HB linear convergence (existential rate form)**:
produces `lamHB ∈ Set.Ico 0 1` covering both arbitrary `y` and `lowerHbIter g θ α β y₀ yNeg1 K`,
with `c > 0` independent of `y`, `y₀`, `yNeg1`, and `K`. -/
theorem iadHbEstimate_sub_iftMatrix_le
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L Bmax α β : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L) (hB : ∀ z, ‖jacYTheta g θ z‖ ≤ Bmax)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα0 : 0 < α) (hαL : α < 2 * (1 + β) / L) :
    ∃ lamHB ∈ Set.Ico (0 : ℝ) 1, ∀ γ > 0, ∃ c > 0,
      (∀ (y : EuclideanSpace ℝ (Fin d)) (K : ℕ),
        ‖iadHbEstimate f g θ y α β K - (iftMatrix g θ y).toEuclideanLin (gradient f y)‖ ≤
          c * (lamHB + γ) ^ K * (Bmax / μ) * ‖gradient f y‖) ∧
      (∀ (y₀ yNeg1 : EuclideanSpace ℝ (Fin d)) (K : ℕ),
        let xK := lowerHbIter g θ α β y₀ yNeg1 K
        ‖iadHbEstimate f g θ xK α β K - (iftMatrix g θ xK).toEuclideanLin (gradient f xK)‖ ≤
          c * (lamHB + γ) ^ K * (Bmax / μ) * ‖gradient f xK‖) := by
  obtain ⟨hmem, hbound⟩ := iadHbEstimate_sub_iftMatrix_le_rate f hg hB hβ hα0 hαL
  exact ⟨Optimization.heavyBallRate α β μ L, hmem, fun γ hγ ↦
    let ⟨c, hc, hy⟩ := hbound γ hγ
    ⟨c, hc, hy, fun y₀ yNeg1 K ↦ hy (lowerHbIter g θ α β y₀ yNeg1 K) K⟩⟩

/-- **Optimal-parameter IAD+HB linear convergence**: at
`α = 4 / (√L + √μ)^2` and `β = ((√L - √μ) / (√L + √μ))^2`, attains `(√L - √μ) / (√L + √μ)` up
to arbitrary `γ > 0`, uniformly in `y` and `K`. -/
theorem iadHbEstimate_sub_iftMatrix_le_optimal
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L Bmax : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L) (hB : ∀ z, ‖jacYTheta g θ z‖ ≤ Bmax) :
    let lamOpt := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
    let α := 4 / (Real.sqrt L + Real.sqrt μ) ^ 2; let β := lamOpt ^ 2
    lamOpt ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ γ > 0, ∃ c > 0,
      (∀ (y : EuclideanSpace ℝ (Fin d)) (K : ℕ),
        ‖iadHbEstimate f g θ y α β K - (iftMatrix g θ y).toEuclideanLin (gradient f y)‖ ≤
          c * (lamOpt + γ) ^ K * (Bmax / μ) * ‖gradient f y‖) ∧
      (∀ (y₀ yNeg1 : EuclideanSpace ℝ (Fin d)) (K : ℕ),
        let xK := lowerHbIter g θ α β y₀ yNeg1 K
        ‖iadHbEstimate f g θ xK α β K - (iftMatrix g θ xK).toEuclideanLin (gradient f xK)‖ ≤
          c * (lamOpt + γ) ^ K * (Bmax / μ) * ‖gradient f xK‖) := by
  intro lamOpt α β
  obtain ⟨hlam, hβ, hα0, hαL⟩ := heavyBall_optimal_params_valid hg.mu_pos hg.mu_le_L
  obtain ⟨_, hbound⟩ := iadHbEstimate_sub_iftMatrix_le_rate f hg hB hβ hα0 hαL
  refine ⟨hlam, fun γ hγ ↦ ?_⟩
  obtain ⟨c, hc, hy⟩ := hbound γ hγ
  rw [Optimization.heavyBallRate_optimal hg.mu_pos hg.mu_le_L] at hy
  exact ⟨c, hc, hy, fun y₀ yNeg1 K ↦ hy (lowerHbIter g θ α β y₀ yNeg1 K) K⟩

end InexactADConvergence

/-! ### Section 4.2: Lower-Level Solver Rates (`\label{sec_specialized_bounds}`) -/

section LowerLevelRates

variable {d n : ℕ}

/-- **Lower-level gradient descent contraction** for `0 ≤ α ≤ 2 / (L + μ)` with `μ * α ≤ 1`. -/
theorem lowerGdIter_sub_lowerMin_le
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L α : ℝ} (hg : LowerSmoothStrongConvex g θ μ L)
    (hα0 : 0 ≤ α) (hα : α ≤ 2 / (L + μ)) (hμα : μ * α ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖lowerGdIter g θ α x₀ k - lowerMin g θ‖ ≤ (1 - μ * α) ^ k * ‖x₀ - lowerMin g θ‖ := by
  have hfix : lowerMin g θ - α • gradY g θ (lowerMin g θ) = lowerMin g θ := by
    rw [hg.gradY_lowerMin_eq_zero, smul_zero, sub_zero]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lowerGdIter_succ, lowerGdStep_def]
    have hstep := TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad
      hg.mu_pos hg.L_pos hg.strongConvexOn hg.hasLipschitzGrad hα0 (by rwa [add_comm]) hμα
      (lowerGdIter g θ α x₀ k) (lowerMin g θ)
    rw [hfix] at hstep
    exact hstep.trans ((mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hμα)).trans_eq (by
      rw [pow_succ']; ring))

/-- **Optimal lower-level gradient descent rate** at `α = 2 / (L + μ)`. -/
theorem lowerGdIter_sub_lowerMin_le_optimal
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (hg : LowerSmoothStrongConvex g θ μ L)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖lowerGdIter g θ (2 / (L + μ)) x₀ k - lowerMin g θ‖ ≤
      ((L - μ) / (L + μ)) ^ k * ‖x₀ - lowerMin g θ‖ := by
  have hsum_pos : 0 < L + μ := add_pos hg.L_pos hg.mu_pos
  have hμα : μ * (2 / (L + μ)) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hsum_pos]; linarith [hg.mu_le_L]
  simpa only [show 1 - μ * (2 / (L + μ)) = (L - μ) / (L + μ) by
    field_simp [hsum_pos.ne']; ring] using
    lowerGdIter_sub_lowerMin_le hg (div_nonneg zero_le_two hsum_pos.le) le_rfl hμα x₀ k

private lemma quad_hess_and_lowerMin_eq
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (hg : LowerSmoothStrongConvex g θ μ L)
    {A : Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ y, gradY g θ y = A.toEuclideanLin y - b) :
    μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A ∧
      A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ) ∧ A⁻¹.toEuclideanLin b = lowerMin g θ := by
  have hA_eq : hessYY g θ 0 = A := by
    have hfd : HasFDerivAt (gradY g θ) (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) 0 := by
      rw [show gradY g θ = fun z ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A z - b from
        funext fun z ↦ by rw [hgrad z, Matrix.toEuclideanCLM_apply]]
      exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).hasFDerivAt.sub_const b
    rw [hessYY_def, hfd.fderiv, StarAlgEquiv.symm_apply_apply]
  exact ⟨hA_eq ▸ hg.hess_lower 0, hA_eq ▸ hg.hess_upper 0,
    hg.eq_lowerMin_of_gradY_eq_zero (by
      rw [hgrad, hessYY_mulVec_inv_cancel (hA_eq ▸ hg.isUnit_hessYY 0), sub_self])⟩

private lemma lowerHbIter_quad_eq_heavyBallIter
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ y, gradY g θ y = A.toEuclideanLin y - b)
    (α β : ℝ) (y₀ yNeg1 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    lowerHbIter g θ α β y₀ yNeg1 k =
      Optimization.heavyBallIter (fun q ↦ A.toEuclideanLin q - b) α β y₀ yNeg1 k := by
  have hst : ∀ m, lowerHbState g θ α β y₀ yNeg1 m =
      Optimization.heavyBallPair (fun q ↦ A.toEuclideanLin q - b) α β y₀ yNeg1 m := fun m ↦ by
    induction m with
    | zero => rw [lowerHbState_zero, Optimization.heavyBallPair_zero]
    | succ m ih => rw [lowerHbState_succ, Optimization.heavyBallPair_succ, ih, lowerHbStep_def,
        Optimization.heavyBallStep_def, hgrad]
  rw [lowerHbIter_def, Optimization.heavyBallIter_def, hst k]

/-- **Optimal lower-level Heavy Ball rate on quadratic objectives (general initialization)**:
when `gradY g θ y = A.toEuclideanLin y - b`, optimal Heavy Ball attains
`(√L - √μ) / (√L + √μ) + γ` with `c > 0` independent of `y₀`, `yNeg1`, and `k`. -/
theorem lowerHbIter_quad_sub_lowerMin_le_optimal
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (hg : LowerSmoothStrongConvex g θ μ L)
    {A : Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ y, gradY g θ y = A.toEuclideanLin y - b) :
    let lamOpt := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
    let α := 4 / (Real.sqrt L + Real.sqrt μ) ^ 2; let β := lamOpt ^ 2
    ∀ γ : ℝ, 0 < γ → ∃ c : ℝ, 0 < c ∧
      ∀ (y₀ yNeg1 : EuclideanSpace ℝ (Fin d)) (k : ℕ),
        ‖lowerHbIter g θ α β y₀ yNeg1 k - lowerMin g θ‖ ≤
          c * (lamOpt + γ) ^ k * max ‖y₀ - lowerMin g θ‖ ‖yNeg1 - lowerMin g θ‖ := by
  intro lamOpt α β γ hγ
  obtain ⟨hμA, hAL, hmin⟩ := quad_hess_and_lowerMin_eq hg hgrad
  obtain ⟨c, hc, hbound⟩ := Optimization.heavyBallIter_linearSystem_sub_le_optimal
    hg.mu_pos hg.mu_le_L hμA hAL b γ hγ
  exact ⟨c, hc, fun y₀ yNeg1 k ↦ by
    rw [lowerHbIter_quad_eq_heavyBallIter hgrad, ← hmin]; exact hbound y₀ yNeg1 k⟩

/-- **Optimal lower-level Heavy Ball rate on quadratic objectives (equal initialization
`yNeg1 = y₀`)**. -/
theorem lowerHbIter_quad_sub_lowerMin_le_optimal_same
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (hg : LowerSmoothStrongConvex g θ μ L)
    {A : Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ y, gradY g θ y = A.toEuclideanLin y - b) :
    let lamOpt := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
    let α := 4 / (Real.sqrt L + Real.sqrt μ) ^ 2; let β := lamOpt ^ 2
    ∀ γ : ℝ, 0 < γ → ∃ c : ℝ, 0 < c ∧
      ∀ (y₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ),
        ‖lowerHbIter g θ α β y₀ y₀ k - lowerMin g θ‖ ≤
          c * (lamOpt + γ) ^ k * ‖y₀ - lowerMin g θ‖ := by
  intro lamOpt α β γ hγ
  obtain ⟨c, hc, hbound⟩ := lowerHbIter_quad_sub_lowerMin_le_optimal hg hgrad γ hγ
  exact ⟨c, hc, fun y₀ k ↦ by simpa only [max_self] using hbound y₀ y₀ k⟩

/-- **Strongly convex FISTA squared-distance rate**:
`‖Optimization.scFistaX (gradY g θ) L μ x₀ k - lowerMin g θ‖ ^ 2 ≤
min ((1 + √(μ / L)) * (1 - √(μ / L)) ^ k) (4 / ((k : ℝ) + 1) ^ 2) * (L / μ) *
‖x₀ - lowerMin g θ‖ ^ 2`. -/
theorem scFistaX_sub_lowerMin_sq_le
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (hg : LowerSmoothStrongConvex g θ μ L)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖Optimization.scFistaX (gradY g θ) L μ x₀ k - lowerMin g θ‖ ^ 2 ≤
      min ((1 + Real.sqrt (μ / L)) * (1 - Real.sqrt (μ / L)) ^ k) (4 / ((k : ℝ) + 1) ^ 2) *
        (L / μ) * ‖x₀ - lowerMin g θ‖ ^ 2 :=
  Optimization.scFista_norm_sub_sq_le hg.mu_pos hg.mu_le_L hg.strongConvexOn
    hg.hasLipschitzGrad hg.isMinOn_lowerMin x₀ k

private lemma scFista_factor_nonneg {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (k : ℕ) :
    0 ≤ min ((1 + Real.sqrt (μ / L)) * (1 - Real.sqrt (μ / L)) ^ k)
      (4 / ((k : ℝ) + 1) ^ 2) * (L / μ) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hsq1 : Real.sqrt (μ / L) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hL).mpr hμL)
  exact mul_nonneg (le_min (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hsq1) k))
    (by positivity)) (div_nonneg hL.le hμ.le)

/-- **Strongly convex FISTA distance rate (norm form)**. -/
theorem scFistaX_sub_lowerMin_le
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (hg : LowerSmoothStrongConvex g θ μ L)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖Optimization.scFistaX (gradY g θ) L μ x₀ k - lowerMin g θ‖ ≤
      Real.sqrt (min ((1 + Real.sqrt (μ / L)) * (1 - Real.sqrt (μ / L)) ^ k)
        (4 / ((k : ℝ) + 1) ^ 2) * (L / μ)) * ‖x₀ - lowerMin g θ‖ := by
  have hle := Real.sqrt_le_sqrt (scFistaX_sub_lowerMin_sq_le hg x₀ k)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (scFista_factor_nonneg hg.mu_pos hg.mu_le_L k),
    Real.sqrt_sq (norm_nonneg _)] at hle

end LowerLevelRates

/-! ### Section 4.2: Linear-System Residual Bounds on `quadSubproblem` -/

section LinearSystemResiduals

variable {d n : ℕ}

/-- **Optimal gradient-descent linear-system residual bound**:
at `α = 2 / (L + μ)` starting from `q⁽⁰⁾ = 0`. -/
theorem quadGdIter_residual_le_optimal
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (hg : LowerSmoothStrongConvex g θ μ L)
    (xtilde : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖(hessYY g θ xtilde).toEuclideanLin (quadGdIter f g θ xtilde (2 / (L + μ)) k) -
        gradient f xtilde‖ ≤
      (L / μ) * ((L - μ) / (L + μ)) ^ k * ‖gradient f xtilde‖ := by
  have hsum_pos : 0 < L + μ := add_pos hg.L_pos hg.mu_pos
  have hμ_eq : 1 - (2 / (L + μ)) * μ = (L - μ) / (L + μ) := by field_simp [hsum_pos.ne']; ring
  have hL_eq : 1 - (2 / (L + μ)) * L = -((L - μ) / (L + μ)) := by field_simp [hsum_pos.ne']; ring
  have hlam_nn : 0 ≤ (L - μ) / (L + μ) := div_nonneg (sub_nonneg.mpr hg.mu_le_L) hsum_pos.le
  have hq := norm_quadGdIter_sub_inv_le f hg (div_pos two_pos hsum_pos) xtilde k
  dsimp only at hq
  rw [show max |1 - 2 / (L + μ) * μ| |1 - 2 / (L + μ) * L| = (L - μ) / (L + μ) by
    rw [hμ_eq, hL_eq, abs_neg, abs_of_nonneg hlam_nn, max_self]] at hq
  exact (norm_hessYY_sub_gradient_le_of_dist f hg xtilde _ hq).trans_eq (by ring)

/-- **Optimal Heavy Ball linear-system residual bound**:
at optimal `(α, β)` starting from `q⁽⁰⁾ = q⁽⁻¹⁾ = 0`, with `c > 0` independent of `xtilde`, `k`.
-/
theorem quadHbIter_residual_le_optimal
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (hg : LowerSmoothStrongConvex g θ μ L) :
    let lamOpt := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
    let α := 4 / (Real.sqrt L + Real.sqrt μ) ^ 2; let β := lamOpt ^ 2
    ∀ γ : ℝ, 0 < γ → ∃ c : ℝ, 0 < c ∧
      ∀ (xtilde : EuclideanSpace ℝ (Fin d)) (k : ℕ),
        ‖(hessYY g θ xtilde).toEuclideanLin (quadHbIter f g θ xtilde α β k) -
            gradient f xtilde‖ ≤
          c * (L / μ) * (lamOpt + γ) ^ k * ‖gradient f xtilde‖ := by
  intro lamOpt α β γ hγ
  obtain ⟨_, hβ, hα0, hαL⟩ := heavyBall_optimal_params_valid hg.mu_pos hg.mu_le_L
  obtain ⟨c, hc, hquad⟩ := norm_quadHbIter_sub_inv_le_rate f hg hβ hα0 hαL hγ
  refine ⟨c, hc, fun xtilde k ↦ ?_⟩
  have hq := hquad xtilde k
  rw [Optimization.heavyBallRate_optimal hg.mu_pos hg.mu_le_L] at hq
  exact (norm_hessYY_sub_gradient_le_of_dist f hg xtilde _ hq).trans_eq (by ring)

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-- **Conjugate Gradient linear-system residual bound**:
starting from `q₀ = 0`, for all `xtilde` and `k`,
`‖(hessYY g θ xtilde).toEuclideanLin ((hessYY g θ xtilde).cgIterate (gradient f xtilde) 0 k) -
gradient f xtilde‖ ≤ 2 * (L / μ) ^ ((3 : ℝ) / 2) * ((√L - √μ) / (√L + √μ)) ^ k *
‖gradient f xtilde‖`. -/
theorem cgIterate_residual_le
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (hg : LowerSmoothStrongConvex g θ μ L)
    (xtilde : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖(hessYY g θ xtilde).toEuclideanLin
        ((hessYY g θ xtilde).cgIterate (gradient f xtilde) 0 k) - gradient f xtilde‖ ≤
      2 * (L / μ) ^ ((3 : ℝ) / 2) *
        ((Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)) ^ k *
        ‖gradient f xtilde‖ := by
  let A := hessYY g θ xtilde; let b := gradient f xtilde
  let qStar := A⁻¹.toEuclideanLin b; let qk := A.cgIterate b 0 k
  have hray : ∀ v : EuclideanSpace ℝ (Fin d),
      Real.sqrt μ * ‖v‖ ≤ A.energyNorm v ∧ A.energyNorm v ≤ Real.sqrt L * ‖v‖ := fun v ↦ by
    have h1v : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hlo :=
      inner_toEuclideanLin_nonneg_of_posSemidef (Matrix.le_iff.mp (hg.hess_lower xtilde)) v
    have hhi :=
      inner_toEuclideanLin_nonneg_of_posSemidef (Matrix.le_iff.mp (hg.hess_upper xtilde)) v
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1v,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hlo hhi
    rw [Matrix.energyNorm_def, RCLike.re_to_real]
    exact ⟨by rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hg.mu_pos.le]
              exact Real.sqrt_le_sqrt (by linarith),
      by rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hg.L_pos.le]
         exact Real.sqrt_le_sqrt (by linarith)⟩
  have hcg := Matrix.energyNorm_cgIterate_sub_le_chebyshev (hg.posDef_hessYY xtilde) hg.mu_pos
    hg.mu_le_L (eigenvalues_hessYY_mem_Icc hg xtilde) b 0 k
  dsimp only at hcg
  have hsμ_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hg.mu_pos
  rw [show (Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1) =
      (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ) by
    rw [Real.sqrt_div hg.L_pos.le]; field_simp [hsμ_pos.ne'], zero_sub, Matrix.energyNorm_neg]
    at hcg
  have hqStar_en : A.energyNorm qStar ≤ Real.sqrt L * (μ⁻¹ * ‖b‖) :=
    (hray qStar).2.trans (mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_le A⁻¹ b).trans
      (mul_le_mul_of_nonneg_right (hg.l2_opNorm_hessYY_inv_le xtilde) (norm_nonneg b)))
      (Real.sqrt_nonneg L))
  have hlam_nn : 0 ≤ (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ) :=
    div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hg.mu_le_L)) (by positivity)
  have hnorm_chain : ‖qk - qStar‖ ≤
      (2 * Real.sqrt (L / μ) * ((Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)) ^ k) *
        (μ⁻¹ * ‖b‖) := by
    have h1 := ((le_div_iff₀' hsμ_pos).mpr (hray (qk - qStar)).1 |>.trans_eq
      (div_eq_inv_mul _ _)).trans (mul_le_mul_of_nonneg_left
      (hcg.trans (mul_le_mul_of_nonneg_left hqStar_en (by positivity)))
      (inv_nonneg.mpr hsμ_pos.le))
    refine h1.trans_eq ?_; rw [Real.sqrt_div hg.L_pos.le, div_eq_mul_inv]; ring
  refine (norm_hessYY_sub_gradient_le_of_dist f hg xtilde qk hnorm_chain).trans_eq ?_
  rw [rpow_three_halves_eq_mul_sqrt (div_pos hg.L_pos hg.mu_pos)]; ring

end LinearSystemResiduals

/-! ### Combined End-to-End A Priori Hypergradient Error Bounds -/

section CombinedBounds

variable {d n : ℕ}

/-- **Upper-level gradient bound at an approximate lower-level minimizer**: under
`UpperGradLipschitz f L_gradf`, `‖xtilde - lowerMin g θ‖ ≤ ε` implies
`‖gradient f xtilde‖ ≤ ‖gradient f (lowerMin g θ)‖ + L_gradf * ε`. -/
theorem norm_gradient_le_norm_gradient_lowerMin_add
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) {L_gradf ε : ℝ}
    (hf : UpperGradLipschitz f L_gradf) {xtilde : EuclideanSpace ℝ (Fin d)}
    (hx : ‖xtilde - lowerMin g θ‖ ≤ ε) :
    ‖gradient f xtilde‖ ≤ ‖gradient f (lowerMin g θ)‖ + L_gradf * ε :=
  ((le_of_eq (congrArg norm (add_sub_cancel _ _).symm)).trans (norm_add_le _ _)).trans
    (add_le_add le_rfl ((hf.lipschitz xtilde (lowerMin g θ)).trans
      (mul_le_mul_of_nonneg_left hx hf.nonneg)))

private lemma apriori_combine_residual_factor
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_A L_B L_gradf ε factor : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L) (hjac : LowerJacobianLipschitz g θ L_A L_B)
    (hf : UpperGradLipschitz f L_gradf) (hε : 0 ≤ ε) (hfactor : 0 ≤ factor)
    {xtilde qtilde : EuclideanSpace ℝ (Fin d)} (hx : ‖xtilde - lowerMin g θ‖ ≤ ε)
    (hq : ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ ≤
      factor * ‖gradient f xtilde‖) :
    let δ := factor * (‖gradient f (lowerMin g θ)‖ + L_gradf * ε)
    ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤
      errCoeff f g θ (L_A / μ ^ 2) L_B L_gradf μ (lowerMin g θ) * ε +
        (‖jacYTheta g θ (lowerMin g θ)‖ / μ) * δ + (L_B * L_gradf / μ) * ε ^ 2 +
        (L_B / μ) * δ * ε := by
  intro δ
  exact apriori_hypergrad_bound hg hjac hf hε
    (mul_nonneg hfactor (add_nonneg (norm_nonneg _) (mul_nonneg hf.nonneg hε))) hx
    (hq.trans (mul_le_mul_of_nonneg_left
      (norm_gradient_le_norm_gradient_lowerMin_add g θ hf hx) hfactor))

/-- **End-to-end a priori error bound for IFT with lower-level GD and linear-system GD** at
optimal step size `α = 2 / (L + μ)` and independent iteration counts `k_low`, `k_lin`. -/
theorem ift_gd_gd_apriori_bound
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_A L_B L_gradf : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L) (hjac : LowerJacobianLipschitz g θ L_A L_B)
    (hf : UpperGradLipschitz f L_gradf) (x₀ : EuclideanSpace ℝ (Fin d)) (k_low k_lin : ℕ) :
    let α := 2 / (L + μ); let lamOpt := (L - μ) / (L + μ)
    let xtilde := lowerGdIter g θ α x₀ k_low; let qtilde := quadGdIter f g θ xtilde α k_lin
    let ε := lamOpt ^ k_low * ‖x₀ - lowerMin g θ‖
    let δ := (L / μ) * lamOpt ^ k_lin * (‖gradient f (lowerMin g θ)‖ + L_gradf * ε)
    ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤
      errCoeff f g θ (L_A / μ ^ 2) L_B L_gradf μ (lowerMin g θ) * ε +
        (‖jacYTheta g θ (lowerMin g θ)‖ / μ) * δ + (L_B * L_gradf / μ) * ε ^ 2 +
        (L_B / μ) * δ * ε := by
  intro α lamOpt xtilde qtilde ε δ
  have hlam_nn : 0 ≤ lamOpt :=
    div_nonneg (sub_nonneg.mpr hg.mu_le_L) (add_pos hg.L_pos hg.mu_pos).le
  exact apriori_combine_residual_factor hg hjac hf
    (mul_nonneg (pow_nonneg hlam_nn k_low) (norm_nonneg _))
    (mul_nonneg (div_nonneg hg.L_pos.le hg.mu_pos.le) (pow_nonneg hlam_nn k_lin))
    (lowerGdIter_sub_lowerMin_le_optimal hg x₀ k_low)
    (quadGdIter_residual_le_optimal f hg xtilde k_lin)

/-- **End-to-end a priori error bound for IAD+GD (`K` steps at `α = 2 / (L + μ)`)**. -/
theorem iadGd_apriori_bound
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_A L_B L_gradf : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L) (hjac : LowerJacobianLipschitz g θ L_A L_B)
    (hf : UpperGradLipschitz f L_gradf) (x₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    let α := 2 / (L + μ); let lamOpt := (L - μ) / (L + μ)
    let xK := lowerGdIter g θ α x₀ K
    let ε := lamOpt ^ K * ‖x₀ - lowerMin g θ‖
    let δ := (L / μ) * lamOpt ^ K * (‖gradient f (lowerMin g θ)‖ + L_gradf * ε)
    ‖iadGdEstimate f g θ xK α K - exactHypergrad f g θ‖ ≤
      errCoeff f g θ (L_A / μ ^ 2) L_B L_gradf μ (lowerMin g θ) * ε +
        (‖jacYTheta g θ (lowerMin g θ)‖ / μ) * δ + (L_B * L_gradf / μ) * ε ^ 2 +
        (L_B / μ) * δ * ε := by
  intro α lamOpt xK ε δ
  rw [iadGdEstimate_eq_iftEstimate_lowerGdIter f hg α x₀ K]
  exact ift_gd_gd_apriori_bound hg hjac hf x₀ K K

/-- **End-to-end a priori error bound for IFT with lower-level SC-FISTA and linear CG**. -/
theorem ift_fista_cg_apriori_bound
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_A L_B L_gradf : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L) (hjac : LowerJacobianLipschitz g θ L_A L_B)
    (hf : UpperGradLipschitz f L_gradf) (x₀ : EuclideanSpace ℝ (Fin d)) (k_low k_lin : ℕ) :
    let xtilde := Optimization.scFistaX (gradY g θ) L μ x₀ k_low
    let qtilde := (hessYY g θ xtilde).cgIterate (gradient f xtilde) 0 k_lin
    let ε := Real.sqrt (min ((1 + Real.sqrt (μ / L)) * (1 - Real.sqrt (μ / L)) ^ k_low)
      (4 / ((k_low : ℝ) + 1) ^ 2) * (L / μ)) * ‖x₀ - lowerMin g θ‖
    let lamHB := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
    let δ := 2 * (L / μ) ^ ((3 : ℝ) / 2) *
      lamHB ^ k_lin * (‖gradient f (lowerMin g θ)‖ + L_gradf * ε)
    ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤
      errCoeff f g θ (L_A / μ ^ 2) L_B L_gradf μ (lowerMin g θ) * ε +
        (‖jacYTheta g θ (lowerMin g θ)‖ / μ) * δ + (L_B * L_gradf / μ) * ε ^ 2 +
        (L_B / μ) * δ * ε := by
  intro xtilde qtilde ε lamHB δ
  have hlam_nn : 0 ≤ lamHB :=
    div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hg.mu_le_L)) (by positivity)
  exact apriori_combine_residual_factor hg hjac hf
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (mul_nonneg (mul_nonneg zero_le_two
      (Real.rpow_nonneg (div_nonneg hg.L_pos.le hg.mu_pos.le) _)) (pow_nonneg hlam_nn k_lin))
    (scFistaX_sub_lowerMin_le hg x₀ k_low) (cgIterate_residual_le f hg xtilde k_lin)

/-- **End-to-end a priori error bound for IFT with lower-level GD and linear CG**. -/
theorem ift_gd_cg_apriori_bound
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_A L_B L_gradf : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L) (hjac : LowerJacobianLipschitz g θ L_A L_B)
    (hf : UpperGradLipschitz f L_gradf) (x₀ : EuclideanSpace ℝ (Fin d)) (k_low k_lin : ℕ) :
    let α := 2 / (L + μ); let lamGD := (L - μ) / (L + μ)
    let lamHB := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
    let xtilde := lowerGdIter g θ α x₀ k_low
    let qtilde := (hessYY g θ xtilde).cgIterate (gradient f xtilde) 0 k_lin
    let ε := lamGD ^ k_low * ‖x₀ - lowerMin g θ‖
    let δ := 2 * (L / μ) ^ ((3 : ℝ) / 2) *
      lamHB ^ k_lin * (‖gradient f (lowerMin g θ)‖ + L_gradf * ε)
    ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤
      errCoeff f g θ (L_A / μ ^ 2) L_B L_gradf μ (lowerMin g θ) * ε +
        (‖jacYTheta g θ (lowerMin g θ)‖ / μ) * δ + (L_B * L_gradf / μ) * ε ^ 2 +
        (L_B / μ) * δ * ε := by
  intro α lamGD lamHB xtilde qtilde ε δ
  have hgd_nn : 0 ≤ lamGD :=
    div_nonneg (sub_nonneg.mpr hg.mu_le_L) (add_pos hg.L_pos hg.mu_pos).le
  have hhb_nn : 0 ≤ lamHB :=
    div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hg.mu_le_L)) (by positivity)
  exact apriori_combine_residual_factor hg hjac hf
    (mul_nonneg (pow_nonneg hgd_nn k_low) (norm_nonneg _))
    (mul_nonneg (mul_nonneg zero_le_two
      (Real.rpow_nonneg (div_nonneg hg.L_pos.le hg.mu_pos.le) _)) (pow_nonneg hhb_nn k_lin))
    (lowerGdIter_sub_lowerMin_le_optimal hg x₀ k_low) (cgIterate_residual_le f hg xtilde k_lin)

/-- **End-to-end a priori error bound for IFT with quadratic lower-level HB and linear CG**,
with `c > 0` independent of `x₀`, `k_low`, and `k_lin`. -/
theorem ift_quadHb_cg_apriori_bound
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_A L_B L_gradf : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L) (hjac : LowerJacobianLipschitz g θ L_A L_B)
    (hf : UpperGradLipschitz f L_gradf)
    {A : Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ y, gradY g θ y = A.toEuclideanLin y - b) :
    let lamOpt := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
    let α := 4 / (Real.sqrt L + Real.sqrt μ) ^ 2; let β := lamOpt ^ 2
    ∀ γ > 0, ∃ c > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (k_low k_lin : ℕ),
      let xtilde := lowerHbIter g θ α β x₀ x₀ k_low
      let qtilde := (hessYY g θ xtilde).cgIterate (gradient f xtilde) 0 k_lin
      let ε := c * (lamOpt + γ) ^ k_low * ‖x₀ - lowerMin g θ‖
      let δ := 2 * (L / μ) ^ ((3 : ℝ) / 2) *
        lamOpt ^ k_lin * (‖gradient f (lowerMin g θ)‖ + L_gradf * ε)
      ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤
        errCoeff f g θ (L_A / μ ^ 2) L_B L_gradf μ (lowerMin g θ) * ε +
          (‖jacYTheta g θ (lowerMin g θ)‖ / μ) * δ + (L_B * L_gradf / μ) * ε ^ 2 +
          (L_B / μ) * δ * ε := by
  intro lamOpt α β γ hγ
  obtain ⟨c, hc, hlow⟩ := lowerHbIter_quad_sub_lowerMin_le_optimal_same hg hgrad γ hγ
  refine ⟨c, hc, fun x₀ k_low k_lin ↦ ?_⟩; dsimp only
  have hlam_nn : 0 ≤ lamOpt :=
    div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hg.mu_le_L)) (by positivity)
  exact apriori_combine_residual_factor hg hjac hf
    (mul_nonneg (mul_nonneg hc.le (pow_nonneg (add_nonneg hlam_nn hγ.le) k_low)) (norm_nonneg _))
    (mul_nonneg (mul_nonneg zero_le_two
      (Real.rpow_nonneg (div_nonneg hg.L_pos.le hg.mu_pos.le) _)) (pow_nonneg hlam_nn k_lin))
    (hlow x₀ k_low) (cgIterate_residual_le f hg _ k_lin)

/-- **End-to-end a priori error bound for IAD+HB on quadratic lower-level objectives**, with
`c > 0` independent of `x₀` and `K`. -/
theorem iadHb_quadHb_apriori_bound
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L L_A L_B L_gradf : ℝ}
    (hg : LowerSmoothStrongConvex g θ μ L) (hjac : LowerJacobianLipschitz g θ L_A L_B)
    (hf : UpperGradLipschitz f L_gradf)
    {A : Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ y, gradY g θ y = A.toEuclideanLin y - b) :
    let lamOpt := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
    let α := 4 / (Real.sqrt L + Real.sqrt μ) ^ 2; let β := lamOpt ^ 2
    ∀ γ > 0, ∃ c > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ),
      let xK := lowerHbIter g θ α β x₀ x₀ K
      let ε := c * (lamOpt + γ) ^ K * ‖x₀ - lowerMin g θ‖
      let δ := c * (L / μ) *
        (lamOpt + γ) ^ K * (‖gradient f (lowerMin g θ)‖ + L_gradf * ε)
      ‖iadHbEstimate f g θ xK α β K - exactHypergrad f g θ‖ ≤
        errCoeff f g θ (L_A / μ ^ 2) L_B L_gradf μ (lowerMin g θ) * ε +
          (‖jacYTheta g θ (lowerMin g θ)‖ / μ) * δ + (L_B * L_gradf / μ) * ε ^ 2 +
          (L_B / μ) * δ * ε := by
  intro lamOpt α β γ hγ
  obtain ⟨c₁, hc₁, hlow⟩ := lowerHbIter_quad_sub_lowerMin_le_optimal_same hg hgrad γ hγ
  obtain ⟨c₂, hc₂, hlin⟩ := quadHbIter_residual_le_optimal f hg γ hγ
  let c := max c₁ c₂
  refine ⟨c, lt_of_lt_of_le hc₁ (le_max_left c₁ c₂), fun x₀ K ↦ ?_⟩; dsimp only
  rw [iadHbEstimate_eq_iftEstimate_lowerHbIter f hg α β x₀ x₀ K]
  have hlam_nn : 0 ≤ lamOpt :=
    div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hg.mu_le_L)) (by positivity)
  have hpow_nn : 0 ≤ (lamOpt + γ) ^ K := pow_nonneg (add_nonneg hlam_nn hγ.le) K
  have hc_pos : 0 ≤ c := (lt_of_lt_of_le hc₁ (le_max_left c₁ c₂)).le
  exact apriori_combine_residual_factor hg hjac hf
    (mul_nonneg (mul_nonneg hc_pos hpow_nn) (norm_nonneg _))
    (mul_nonneg (mul_nonneg hc_pos (div_nonneg hg.L_pos.le hg.mu_pos.le)) hpow_nn)
    ((hlow x₀ K).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) hpow_nn) (norm_nonneg _)))
    ((hlin _ K).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂)
        (div_nonneg hg.L_pos.le hg.mu_pos.le)) hpow_nn) (norm_nonneg _)))

end CombinedBounds

end Papers.arxiv_2301_04764

end
