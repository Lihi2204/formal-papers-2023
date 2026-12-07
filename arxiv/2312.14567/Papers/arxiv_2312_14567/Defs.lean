module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Yuxing Liu, Xiaoyu Wang, Tong
   Zhang, "Accelerated Convergence of Stochastic Heavy Ball Method under Anisotropic Gradient
   Noise", arXiv:2312.14567 (v2), https://arxiv.org/abs/2312.14567. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.HeavyBall
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Problem Setup, Stochastic Algorithms, and Extended State Operators

Core definitions and basic APIs for `arXiv:2312.14567v2`, including quadratic optimization
objectives, the Hessian-norm excess risk identity, sorted positive-definite spectral quantities
(`μ`, `L`, `κ`, sorted eigenvalues and orthogonal eigenmatrix), stochastic gradient noise
assumptions, vanilla SGD and multistage Stochastic Heavy Ball, bridges to
`Optimization.quadObj`, `Optimization.heavyBallIter`, and `Optimization.heavyBallCompanion`,
and the `2d × 2d` extended state transition and permutation matrices.

## Main declarations

- `Papers.arxiv_2312_14567.sampleQuadObj`, `quadObj`, `quadGrad`, `quadOptimum`, `hessianNormSq`,
  `quadObj_eq_optimization_quadObj`, `quadOptimum_toLp`: sample and population quadratic objectives,
  gradient, minimizer, `H`-norm squared, and bridges to `Optimization.quadObj`.
- `Papers.arxiv_2312_14567.quadObj_sub_opt_eq_half_hessianNormSq`: excess risk identity
  `f(w) - f(w_*) = (1/2) ‖w - w_*‖_H^2`.
- `Papers.arxiv_2312_14567.sortedEigenvalues`, `sortedEigenmatrix`, `minEigenvalue`,
  `maxEigenvalue`, `condNum`: decreasing eigenvalues `L = λ_1 ≥ ... ≥ λ_d = μ > 0`, orthogonal
  eigenbasis matrix `U`, and condition number `κ = L / μ`.
- `Papers.arxiv_2312_14567.IsPairwiseIndepNoise`, `IsUnbiasedNoise`, `IsAnisotropicNoise`,
  `noiseCov`: stochastic gradient noise assumptions.
- `Papers.arxiv_2312_14567.sgdStep`, `sgdIter`, `shbStep`, `shbState`, `shbIter`,
  `minibatchSampleGrad`, `sampleSgdIter`, `sampleShbState`, `sampleShbIter`, `sampleGradNoise`,
  `sampleSgdIter_eq_sgdIter`, `sampleShbIter_eq_shbIter`,
  `shbIter_const_zeroNoise_eq_heavyBallIter`, `multistageLr`, `stepDecayStageLr`, `stepDecayLr`,
  `minibatchNoise`: vanilla SGD, multistage SHB, sample-oracle bridges, and deterministic Heavy
  Ball bridge.
- `Papers.arxiv_2312_14567.shbTransitionMatrix`, `shbTransitionProd`, `extHessian`,
  `extDiagHessian`, `blockDiagEigen`, `interleavePerm`, `modeBlockDiag`, `stackVec`, `pairSlice`,
  `subvector`, `pairSlice_eq_toLp_subvector`: `2d × 2d` block/permutation operators over
  `Optimization.heavyBallCompanion`.

## Source correspondence

Anchored to `main.tex` and
`new_proof.tex`:
- `\eqref{eq:problem_setup}`, `\eqref{eq:optima}`, `\eqref{eq:hess_eigenvalue_notation}`,
  `\eqref{eq:nt_def}` (`main.tex` lines 329–366).
- `\label{ass:independent_noise}`, `\label{ass:anisotropic_noise}`
  (`main.tex` lines 370–395).
- `\eqref{eq:sgd_update}`, `\eqref{eq:sgdm_update}`, `\eqref{eq:def_multistage}`,
  `\label{alg:multistage_sgdm}` (`main.tex` lines 434–521).
- `\label{lem:loss-is-H-norm}` (`main.tex` lines 934–1003):
  `quadObj_sub_eq_half_hessianNormSq`, `quadObj_sub_opt_eq_half_hessianNormSq`.
- `\eqref{eq:def_M_t}`, `\eqref{eq:bwp_bnp_bHp_def}`, `\eqref{eq:T_tj_def}`, `\eqref{eq:Pi_V_def}`,
  `\eqref{eq:notation_subvector}` (`main.tex` lines 1054–1089, 1445–1487, 2246–2262).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14567

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Quadratic Objective, Optimum, and Excess Risk -/

/-- Sample quadratic objective `(1 / 2) * wᵀ H(ξ) w - b(ξ)ᵀ w`. -/
noncomputable def sampleQuadObj {d : ℕ} {Ω : Type*} (H_xi : Ω → Matrix (Fin d) (Fin d) ℝ)
    (b_xi : Ω → Fin d → ℝ) (w : Fin d → ℝ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * (w ⬝ᵥ (H_xi ω *ᵥ w)) - b_xi ω ⬝ᵥ w

theorem sampleQuadObj_def {d : ℕ} {Ω : Type*} (H_xi : Ω → Matrix (Fin d) (Fin d) ℝ)
    (b_xi : Ω → Fin d → ℝ) (w : Fin d → ℝ) (ω : Ω) :
    sampleQuadObj H_xi b_xi w ω = (1 / 2 : ℝ) * (w ⬝ᵥ (H_xi ω *ᵥ w)) - b_xi ω ⬝ᵥ w := by rfl

@[simp, grind =]
theorem sampleQuadObj_apply {d : ℕ} {Ω : Type*} (H_xi : Ω → Matrix (Fin d) (Fin d) ℝ)
    (b_xi : Ω → Fin d → ℝ) (w : Fin d → ℝ) (ω : Ω) :
    sampleQuadObj H_xi b_xi w ω = (1 / 2 : ℝ) * (w ⬝ᵥ (H_xi ω *ᵥ w)) - b_xi ω ⬝ᵥ w := by rfl

/-- Sample gradient `H(ξ) w - b(ξ)` of `sampleQuadObj` when `H(ξ)` is symmetric. -/
def sampleQuadGrad {d : ℕ} {Ω : Type*} (H_xi : Ω → Matrix (Fin d) (Fin d) ℝ)
    (b_xi : Ω → Fin d → ℝ) (w : Fin d → ℝ) (ω : Ω) : Fin d → ℝ :=
  H_xi ω *ᵥ w - b_xi ω

theorem sampleQuadGrad_def {d : ℕ} {Ω : Type*} (H_xi : Ω → Matrix (Fin d) (Fin d) ℝ)
    (b_xi : Ω → Fin d → ℝ) (w : Fin d → ℝ) (ω : Ω) :
    sampleQuadGrad H_xi b_xi w ω = H_xi ω *ᵥ w - b_xi ω := by rfl

@[simp, grind =]
theorem sampleQuadGrad_apply {d : ℕ} {Ω : Type*} (H_xi : Ω → Matrix (Fin d) (Fin d) ℝ)
    (b_xi : Ω → Fin d → ℝ) (w : Fin d → ℝ) (ω : Ω) (i : Fin d) :
    sampleQuadGrad H_xi b_xi w ω i = (H_xi ω *ᵥ w) i - b_xi ω i := by rfl

/-- Population quadratic objective `f(w) = (1 / 2) * wᵀ H w - bᵀ w`. -/
noncomputable def quadObj {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (b w : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (w ⬝ᵥ (H *ᵥ w)) - b ⬝ᵥ w

theorem quadObj_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (b w : Fin d → ℝ) :
    quadObj H b w = (1 / 2 : ℝ) * (w ⬝ᵥ (H *ᵥ w)) - b ⬝ᵥ w := by rfl

/-- Gradient `∇f(w) = H w - b` of a symmetric quadratic objective `quadObj H b`. -/
def quadGrad {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (b w : Fin d → ℝ) : Fin d → ℝ :=
  H *ᵥ w - b

theorem quadGrad_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (b w : Fin d → ℝ) :
    quadGrad H b w = H *ᵥ w - b := by rfl

@[simp, grind =]
theorem quadGrad_apply {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (b w : Fin d → ℝ) (i : Fin d) :
    quadGrad H b w i = (H *ᵥ w) i - b i := by rfl

/-- Minimizer `w_* = H⁻¹ b` of `quadObj H b` for positive-definite `H`. -/
noncomputable def quadOptimum {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    Fin d → ℝ :=
  H⁻¹ *ᵥ b

theorem quadOptimum_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    quadOptimum H b = H⁻¹ *ᵥ b := by rfl

/-- Bridge from `quadObj` on `Fin d → ℝ` to `Optimization.quadObj` on `EuclideanSpace ℝ (Fin d)`. -/
theorem quadObj_eq_optimization_quadObj {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (b w : Fin d → ℝ) :
    quadObj H b w = Optimization.quadObj H (WithLp.toLp 2 b) (WithLp.toLp 2 w) := by
  rw [quadObj_def, Optimization.quadObj_def, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  have hlin : (H.toEuclideanLin (WithLp.toLp 2 w)).ofLp = H *ᵥ w := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp only [hlin, star_trivial]
  rw [dotProduct_comm (H *ᵥ w) w, dotProduct_comm w b]

/-- Bridge from `quadOptimum` on `Fin d → ℝ` to `H⁻¹.toEuclideanLin` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem quadOptimum_toLp {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    WithLp.toLp 2 (quadOptimum H b) = H⁻¹.toEuclideanLin (WithLp.toLp 2 b) := by
  ext i
  simp [quadOptimum_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Squared `H`-seminorm `‖u‖_H^2 = uᵀ H u`. -/
def hessianNormSq {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) : ℝ :=
  u ⬝ᵥ (H *ᵥ u)

theorem hessianNormSq_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    hessianNormSq H u = u ⬝ᵥ (H *ᵥ u) := by rfl

@[simp]
theorem hessianNormSq_zero {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    hessianNormSq H 0 = 0 := by
  simp [hessianNormSq_def]

theorem hessianNormSq_nonneg {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (u : Fin d → ℝ) : 0 ≤ hessianNormSq H u := by
  simpa [hessianNormSq_def] using hH.dotProduct_mulVec_nonneg u

/-- For positive-definite `H`, `H *ᵥ quadOptimum H b = b`. -/
theorem mulVec_quadOptimum {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (b : Fin d → ℝ) : H *ᵥ quadOptimum H b = b := by
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  rw [quadOptimum_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hdet, Matrix.one_mulVec]

/-- For positive-definite `H`, `quadGrad H b w = H *ᵥ (w - quadOptimum H b)`. -/
theorem quadGrad_eq_mulVec_sub_opt {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (b w : Fin d → ℝ) :
    quadGrad H b w = H *ᵥ (w - quadOptimum H b) := by
  rw [quadGrad_def, Matrix.mulVec_sub, mulVec_quadOptimum hH]

/-- Quadratic excess risk equals half the squared `H`-norm: for any symmetric `H` and `w_*`
satisfying `H *ᵥ w_* = b`,
`quadObj H b w - quadObj H b w_* = (1 / 2) * hessianNormSq H (w - w_*)`. -/
theorem quadObj_sub_eq_half_hessianNormSq {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : H.IsSymm) {b w w_star : Fin d → ℝ} (hopt : H *ᵥ w_star = b) :
    quadObj H b w - quadObj H b w_star = (1 / 2 : ℝ) * hessianNormSq H (w - w_star) := by
  rw [quadObj_def, quadObj_def, hessianNormSq_def, ← hopt]
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  have hcross : w_star ⬝ᵥ (H *ᵥ w) = w ⬝ᵥ (H *ᵥ w_star) := by
    calc w_star ⬝ᵥ (H *ᵥ w)
        = (w_star ᵥ* H) ⬝ᵥ w := Matrix.dotProduct_mulVec w_star H w
      _ = (Hᵀ *ᵥ w_star) ⬝ᵥ w := by rw [Matrix.mulVec_transpose]
      _ = (H *ᵥ w_star) ⬝ᵥ w := by rw [hSymm.eq]
      _ = w ⬝ᵥ (H *ᵥ w_star) := dotProduct_comm _ _
  have hcomm1 : (H *ᵥ w_star) ⬝ᵥ w = w ⬝ᵥ (H *ᵥ w_star) := dotProduct_comm _ _
  have hcomm2 : (H *ᵥ w_star) ⬝ᵥ w_star = w_star ⬝ᵥ (H *ᵥ w_star) := dotProduct_comm _ _
  linarith

/-- Quadratic excess risk identity at `w_* = quadOptimum H b` for positive-definite `H`. -/
theorem quadObj_sub_opt_eq_half_hessianNormSq {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (b w : Fin d → ℝ) :
    quadObj H b w - quadObj H b (quadOptimum H b) =
      (1 / 2 : ℝ) * hessianNormSq H (w - quadOptimum H b) :=
  quadObj_sub_eq_half_hessianNormSq hH.isHermitian.isSymm (mulVec_quadOptimum hH b)

/-- Population quadratic objective as expectation of `sampleQuadObj`. -/
theorem integral_sampleQuadObj_eq_quadObj {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {H_xi : Ω → Matrix (Fin d) (Fin d) ℝ} {b_xi : Ω → Fin d → ℝ}
    {H : Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ}
    (hH_int : ∀ i j, Integrable (fun ω ↦ H_xi ω i j) μ)
    (hb_int : ∀ i, Integrable (fun ω ↦ b_xi ω i) μ)
    (hH_exp : ∀ i j, (∫ ω, H_xi ω i j ∂μ) = H i j)
    (hb_exp : ∀ i, (∫ ω, b_xi ω i ∂μ) = b i) (w : Fin d → ℝ) :
    (∫ ω, sampleQuadObj H_xi b_xi w ω ∂μ) = quadObj H b w := by
  have hquad_int : Integrable (fun ω ↦ w ⬝ᵥ (H_xi ω *ᵥ w)) μ := by
    simp only [dotProduct, Matrix.mulVec]
    exact integrable_finsetSum _ fun i _ ↦ Integrable.const_mul
      (integrable_finsetSum _ fun j _ ↦ (hH_int i j).mul_const (w j)) (w i)
  have hlin_int : Integrable (fun ω ↦ b_xi ω ⬝ᵥ w) μ := by
    simp only [dotProduct]
    exact integrable_finsetSum _ fun i _ ↦ (hb_int i).mul_const (w i)
  have hquad_eq : (∫ ω, w ⬝ᵥ (H_xi ω *ᵥ w) ∂μ) = w ⬝ᵥ (H *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [integral_finsetSum _ fun i _ ↦ Integrable.const_mul
      (integrable_finsetSum _ fun j _ ↦ (hH_int i j).mul_const (w j)) (w i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul,
      integral_finsetSum _ fun j _ ↦ (hH_int i j).mul_const (w j)]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const, hH_exp i j]
  have hlin_eq : (∫ ω, b_xi ω ⬝ᵥ w ∂μ) = b ⬝ᵥ w := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ ↦ (hb_int i).mul_const (w i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_mul_const, hb_exp i]
  change (∫ ω, (1 / 2 : ℝ) * (w ⬝ᵥ (H_xi ω *ᵥ w)) - b_xi ω ⬝ᵥ w ∂μ) = quadObj H b w
  rw [integral_sub (hquad_int.const_mul _) hlin_int, integral_const_mul, hquad_eq, hlin_eq,
    quadObj_def]

/-! ### 2. Sorted Eigenvalues, Orthogonal Eigenmatrix, and Condition Number -/

private noncomputable def eigenIndexEquiv (d : ℕ) : Fin d ≃ Fin d :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))).symm.trans
    (finCongr (Fintype.card_fin d))

/-- Eigenvalues of a symmetric/Hermitian `d × d` real matrix sorted in non-increasing order
`λ_0 ≥ λ_1 ≥ ... ≥ λ_{d-1}`. -/
noncomputable def sortedEigenvalues {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : Fin d → ℝ :=
  fun j ↦ hH.eigenvalues₀ ((finCongr (Fintype.card_fin d)).symm j)

theorem sortedEigenvalues_def {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (j : Fin d) :
    sortedEigenvalues hH j = hH.eigenvalues₀ ((finCongr (Fintype.card_fin d)).symm j) := by rfl

theorem sortedEigenvalues_antitone {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : Antitone (sortedEigenvalues hH) := by
  intro i j hij
  exact hH.eigenvalues₀_antitone (by simpa using hij)

private lemma sortedEigenvalues_eq_eigenvalues_perm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (j : Fin d) :
    sortedEigenvalues hH j = hH.eigenvalues ((eigenIndexEquiv d).symm j) := by
  simp [sortedEigenvalues, eigenIndexEquiv, Matrix.IsHermitian.eigenvalues]

/-- Orthogonal matrix `U ∈ ℝ^{d × d}` of eigenvectors corresponding to `sortedEigenvalues hH`,
satisfying `Uᵀ * U = 1`, `U * Uᵀ = 1`, and `H = U * diagonal (sortedEigenvalues hH) * Uᵀ`. -/
noncomputable def sortedEigenmatrix {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : Matrix (Fin d) (Fin d) ℝ :=
  (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ).submatrix id (eigenIndexEquiv d).symm

theorem sortedEigenmatrix_transpose_mul_self {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    (sortedEigenmatrix hH)ᵀ * sortedEigenmatrix hH = 1 := by
  let U : Matrix (Fin d) (Fin d) ℝ := hH.eigenvectorUnitary
  have hU : Uᵀ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  calc (sortedEigenmatrix hH)ᵀ * sortedEigenmatrix hH
      = Uᵀ.submatrix (eigenIndexEquiv d).symm (Equiv.refl _) *
          U.submatrix (Equiv.refl _) (eigenIndexEquiv d).symm := by
          rfl
    _ = (Uᵀ * U).submatrix (eigenIndexEquiv d).symm (eigenIndexEquiv d).symm :=
        Matrix.submatrix_mul_equiv Uᵀ U _ (Equiv.refl _) _
    _ = 1 := by rw [hU]; simp

theorem sortedEigenmatrix_mul_transpose_self {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    sortedEigenmatrix hH * (sortedEigenmatrix hH)ᵀ = 1 := by
  let U : Matrix (Fin d) (Fin d) ℝ := hH.eigenvectorUnitary
  have hU : U * Uᵀ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  calc sortedEigenmatrix hH * (sortedEigenmatrix hH)ᵀ
      = U.submatrix (Equiv.refl _) (eigenIndexEquiv d).symm *
          Uᵀ.submatrix (eigenIndexEquiv d).symm (Equiv.refl _) := by
          rfl
    _ = (U * Uᵀ).submatrix (Equiv.refl _) (Equiv.refl _) :=
        Matrix.submatrix_mul_equiv U Uᵀ _ (eigenIndexEquiv d).symm _
    _ = 1 := by rw [hU]; simp

theorem spectral_decomp_sortedEigenmatrix {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    H = sortedEigenmatrix hH * Matrix.diagonal (sortedEigenvalues hH) *
      (sortedEigenmatrix hH)ᵀ := by
  let U : Matrix (Fin d) (Fin d) ℝ := hH.eigenvectorUnitary
  let e : Fin d ≃ Fin d := eigenIndexEquiv d
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hstar : star U = Uᵀ := rfl
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
      (Matrix.diagonal (sortedEigenvalues hH)).submatrix e e := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [e, sortedEigenvalues_eq_eigenvalues_perm]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (e.injective.ne hij)]
  have hUD : U * (Matrix.diagonal (sortedEigenvalues hH)).submatrix e e =
      (sortedEigenmatrix hH * Matrix.diagonal (sortedEigenvalues hH)).submatrix id e := by
    have hU_eq : U = (sortedEigenmatrix hH).submatrix id e := by
      ext i j; simp [sortedEigenmatrix, U, e]
    conv_lhs => rw [hU_eq]
    exact Matrix.submatrix_mul_equiv (sortedEigenmatrix hH)
      (Matrix.diagonal (sortedEigenvalues hH)) id e e
  calc H
      = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᵀ := by
          simpa [U, hstar] using hspec
    _ = (sortedEigenmatrix hH * Matrix.diagonal (sortedEigenvalues hH)).submatrix id e *
          (Uᵀ).submatrix (Equiv.refl _) id := by
          rw [hdiag, hUD]; rfl
    _ = sortedEigenmatrix hH * Matrix.diagonal (sortedEigenvalues hH) *
          (sortedEigenmatrix hH)ᵀ := by
          have hUT : Uᵀ = ((sortedEigenmatrix hH)ᵀ).submatrix e id := by
            ext i j; simp [sortedEigenmatrix, U, e]
          rw [show (Uᵀ).submatrix (Equiv.refl _) id = Uᵀ from rfl, hUT]
          exact Matrix.submatrix_mul_equiv
            (sortedEigenmatrix hH * Matrix.diagonal (sortedEigenvalues hH))
            (sortedEigenmatrix hH)ᵀ id e id

/-- Largest eigenvalue `L = λ_max(H)`. -/
noncomputable def maxEigenvalue {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : ℝ :=
  sortedEigenvalues hH ⟨0, Nat.pos_of_ne_zero NeZero.out⟩

/-- Smallest eigenvalue `μ = λ_min(H)`. -/
noncomputable def minEigenvalue {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : ℝ :=
  sortedEigenvalues hH ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero NeZero.out) zero_lt_one⟩

/-- Condition number `κ = L / μ` of `H`. -/
noncomputable def condNum {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : ℝ :=
  maxEigenvalue hH / minEigenvalue hH

theorem maxEigenvalue_def {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    maxEigenvalue hH = sortedEigenvalues hH ⟨0, Nat.pos_of_ne_zero NeZero.out⟩ := by rfl

theorem minEigenvalue_def {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    minEigenvalue hH =
      sortedEigenvalues hH ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero NeZero.out) zero_lt_one⟩ := by
  rfl

theorem condNum_def {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    condNum hH = maxEigenvalue hH / minEigenvalue hH := by rfl

theorem sortedEigenvalues_mem_Icc {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (j : Fin d) :
    minEigenvalue hH ≤ sortedEigenvalues hH j ∧ sortedEigenvalues hH j ≤ maxEigenvalue hH := by
  rw [minEigenvalue_def, maxEigenvalue_def]
  refine ⟨sortedEigenvalues_antitone hH ?_, sortedEigenvalues_antitone hH ?_⟩
  · exact Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt)
  · exact Fin.le_def.mpr (Nat.zero_le _)

theorem sortedEigenvalues_pos {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) (j : Fin d) :
    0 < sortedEigenvalues hH.isHermitian j := by
  rw [sortedEigenvalues_eq_eigenvalues_perm]
  exact hH.eigenvalues_pos _

theorem minEigenvalue_pos {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    0 < minEigenvalue hH.isHermitian := by
  rw [minEigenvalue_def]
  exact sortedEigenvalues_pos hH _

theorem minEigenvalue_le_maxEigenvalue {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : minEigenvalue hH ≤ maxEigenvalue hH :=
  (sortedEigenvalues_mem_Icc hH ⟨0, Nat.pos_of_ne_zero NeZero.out⟩).1

theorem maxEigenvalue_pos {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    0 < maxEigenvalue hH.isHermitian :=
  (minEigenvalue_pos hH).trans_le (minEigenvalue_le_maxEigenvalue hH.isHermitian)

theorem one_le_condNum {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    1 ≤ condNum hH.isHermitian := by
  rw [condNum_def, one_le_div (minEigenvalue_pos hH)]
  exact minEigenvalue_le_maxEigenvalue hH.isHermitian

theorem isGreatest_spectrum_maxEigenvalue {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : IsGreatest (spectrum ℝ H) (maxEigenvalue hH) := by
  rw [hH.spectrum_real_eq_range_eigenvalues]
  refine ⟨⟨(eigenIndexEquiv d).symm ⟨0, Nat.pos_of_ne_zero NeZero.out⟩, ?_⟩, ?_⟩
  · rw [maxEigenvalue_def, sortedEigenvalues_eq_eigenvalues_perm]
  · rintro _ ⟨i, rfl⟩
    have heq : hH.eigenvalues i = sortedEigenvalues hH (eigenIndexEquiv d i) := by
      rw [sortedEigenvalues_eq_eigenvalues_perm, Equiv.symm_apply_apply]
    rw [heq]
    exact (sortedEigenvalues_mem_Icc hH _).2

theorem isLeast_spectrum_minEigenvalue {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : IsLeast (spectrum ℝ H) (minEigenvalue hH) := by
  rw [hH.spectrum_real_eq_range_eigenvalues]
  refine ⟨⟨(eigenIndexEquiv d).symm
    ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero NeZero.out) zero_lt_one⟩, ?_⟩, ?_⟩
  · rw [minEigenvalue_def, sortedEigenvalues_eq_eigenvalues_perm]
  · rintro _ ⟨i, rfl⟩
    have heq : hH.eigenvalues i = sortedEigenvalues hH (eigenIndexEquiv d i) := by
      rw [sortedEigenvalues_eq_eigenvalues_perm, Equiv.symm_apply_apply]
    rw [heq]
    exact (sortedEigenvalues_mem_Icc hH _).1

/-- On a diagonal matrix `diagonal v` with `Antitone v`, `sortedEigenvalues` equals `v`. -/
theorem sortedEigenvalues_diagonal_of_antitone {d : ℕ} {v : Fin d → ℝ} (hv : Antitone v)
    (hH : (Matrix.diagonal v).IsHermitian) :
    sortedEigenvalues hH = v := by
  have hroots : ((Matrix.diagonal v).charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn v := by
    have hcp : (Matrix.diagonal v).charpoly.roots = Multiset.map v Finset.univ.val := by
      rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    simp_rw [hcp, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn]
    have hcomp : ((fun x : ℝ ↦ RCLike.re x) ∘ v) = v := rfl
    rw [hcomp, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hv.sortedGE_ofFn
  have hsort := hH.sort_roots_charpoly_eq_eigenvalues₀
  change ((Matrix.diagonal v).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
    List.ofFn hH.eigenvalues₀ at hsort
  have hlist : List.ofFn (sortedEigenvalues hH) = List.ofFn v := by
    rw [← hroots, hsort]
    ext i a
    simp [sortedEigenvalues_def, List.getElem?_ofFn]
  exact List.ofFn_injective hlist

/-! ### 3. Stochastic Gradient Noise Assumptions -/

/-- Pairwise independence of gradient noise vectors `{n_t}`. -/
def IsPairwiseIndepNoise {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (noise : ℕ → Ω → Fin d → ℝ) : Prop :=
  Pairwise fun t₁ t₂ ↦ IndepFun (noise t₁) (noise t₂) μ

@[simp, grind =]
theorem isPairwiseIndepNoise_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (noise : ℕ → Ω → Fin d → ℝ) :
    IsPairwiseIndepNoise μ noise ↔ Pairwise fun t₁ t₂ ↦ IndepFun (noise t₁) (noise t₂) μ := by
  rfl

/-- Unbiasedness of gradient noise vectors: `𝔼[n_t] = 0` with coordinatewise integrability. -/
def IsUnbiasedNoise {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (noise : ℕ → Ω → Fin d → ℝ) : Prop :=
  ∀ t (i : Fin d), Integrable (fun ω ↦ noise t ω i) μ ∧ (∫ ω, noise t ω i ∂μ) = 0

@[simp, grind =]
theorem isUnbiasedNoise_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (noise : ℕ → Ω → Fin d → ℝ) :
    IsUnbiasedNoise μ noise ↔
      ∀ t (i : Fin d), Integrable (fun ω ↦ noise t ω i) μ ∧ (∫ ω, noise t ω i ∂μ) = 0 := by
  rfl

/-- Second-moment matrix `𝔼[v vᵀ]` of a random vector `v : Ω → ℝ^d`. -/
noncomputable def noiseCov {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : Ω → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, v ω i * v ω j ∂μ

theorem noiseCov_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : Ω → Fin d → ℝ) :
    noiseCov μ v = Matrix.of fun i j ↦ ∫ ω, v ω i * v ω j ∂μ := by rfl

@[simp, grind =]
theorem noiseCov_apply {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : Ω → Fin d → ℝ) (i j : Fin d) :
    noiseCov μ v i j = ∫ ω, v ω i * v ω j ∂μ := by rfl

/-- Anisotropic gradient noise condition `𝔼[n_t n_tᵀ] ≼ σ^2 H` in Loewner order, paired with
entrywise integrability of `n_t n_tᵀ`. -/
def IsAnisotropicNoise {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (noise : ℕ → Ω → Fin d → ℝ) : Prop :=
  (∀ t (i j : Fin d), Integrable (fun ω ↦ noise t ω i * noise t ω j) μ) ∧
    ∀ t, (σ ^ 2 • H - noiseCov μ (noise t)).PosSemidef

@[simp, grind =]
theorem isAnisotropicNoise_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (noise : ℕ → Ω → Fin d → ℝ) :
    IsAnisotropicNoise μ H σ noise ↔
      (∀ t (i j : Fin d), Integrable (fun ω ↦ noise t ω i * noise t ω j) μ) ∧
        ∀ t, (σ ^ 2 • H - noiseCov μ (noise t)).PosSemidef := by
  rfl

/-- Minibatch-averaged gradient noise `n'_t = (1 / M) ∑_{i=0}^{M-1} n_{t * M + i}`. -/
noncomputable def minibatchNoise {d : ℕ} {Ω : Type*} (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ)
    (t : ℕ) (ω : Ω) : Fin d → ℝ :=
  fun j ↦ ((M : ℝ)⁻¹) * ∑ i ∈ Finset.range M, noise (t * M + i) ω j

theorem minibatchNoise_def {d : ℕ} {Ω : Type*} (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ)
    (t : ℕ) (ω : Ω) (j : Fin d) :
    minibatchNoise M noise t ω j = ((M : ℝ)⁻¹) * ∑ i ∈ Finset.range M, noise (t * M + i) ω j := by
  rfl

@[simp, grind =]
theorem minibatchNoise_apply {d : ℕ} {Ω : Type*} (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ)
    (t : ℕ) (ω : Ω) (j : Fin d) :
    minibatchNoise M noise t ω j = ((M : ℝ)⁻¹) * ∑ i ∈ Finset.range M, noise (t * M + i) ω j := by
  rfl

@[simp]
theorem minibatchNoise_one {d : ℕ} {Ω : Type*} (noise : ℕ → Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) :
    minibatchNoise 1 noise t ω = noise t ω := by
  ext j
  simp

/-! ### 4. Vanilla SGD and Multistage Stochastic Heavy Ball -/

/-- One step of vanilla SGD `w_{t+1} = w_t - η_t (∇f(w_t) - n'_t)`. -/
def sgdStep {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (η : ℝ)
    (w noiseVec : Fin d → ℝ) : Fin d → ℝ :=
  w - η • (quadGrad H b w - noiseVec)

theorem sgdStep_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (η : ℝ)
    (w noiseVec : Fin d → ℝ) :
    sgdStep H b η w noiseVec = w - η • (quadGrad H b w - noiseVec) := by rfl

/-- `t`-step trajectory of vanilla SGD starting at `w₀` with learning rate schedule `η` and
minibatch size `M`. -/
noncomputable def sgdIter {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (η : ℕ → ℝ) (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ) (w₀ : Ω → Fin d → ℝ) :
    ℕ → Ω → Fin d → ℝ
  | 0, ω => w₀ ω
  | t + 1, ω => sgdStep H b (η t) (sgdIter H b η M noise w₀ t ω) (minibatchNoise M noise t ω)

@[simp, grind =]
theorem sgdIter_zero {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (η : ℕ → ℝ) (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ) (w₀ : Ω → Fin d → ℝ) (ω : Ω) :
    sgdIter H b η M noise w₀ 0 ω = w₀ ω := by rfl

@[simp, grind =]
theorem sgdIter_succ {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (η : ℕ → ℝ) (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ) (w₀ : Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) :
    sgdIter H b η M noise w₀ (t + 1) ω =
      sgdStep H b (η t) (sgdIter H b η M noise w₀ t ω) (minibatchNoise M noise t ω) := by rfl

/-- One step of Stochastic Heavy Ball:
`v_{t+1} = β v_t + η_t g_t`, `w_{t+1} = w_t - v_{t+1}` where `g_t = ∇f(w_t) - n'_t`. -/
def shbStep {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (η β : ℝ)
    (wv : (Fin d → ℝ) × (Fin d → ℝ)) (noiseVec : Fin d → ℝ) : (Fin d → ℝ) × (Fin d → ℝ) :=
  let v' := β • wv.2 + η • (quadGrad H b wv.1 - noiseVec)
  (wv.1 - v', v')

theorem shbStep_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (η β : ℝ)
    (wv : (Fin d → ℝ) × (Fin d → ℝ)) (noiseVec : Fin d → ℝ) :
    shbStep H b η β wv noiseVec =
      (wv.1 - (β • wv.2 + η • (quadGrad H b wv.1 - noiseVec)),
        β • wv.2 + η • (quadGrad H b wv.1 - noiseVec)) := by rfl

/-- `t`-step state `(w_t, v_t)` of Stochastic Heavy Ball with initial iterate `w₀`, initial
velocity `v₀`, learning-rate schedule `η`, momentum `β`, and minibatch size `M`. -/
noncomputable def shbState {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ)
    (w₀ v₀ : Ω → Fin d → ℝ) : ℕ → Ω → (Fin d → ℝ) × (Fin d → ℝ)
  | 0, ω => (w₀ ω, v₀ ω)
  | t + 1, ω => shbStep H b (η t) β (shbState H b η β M noise w₀ v₀ t ω)
      (minibatchNoise M noise t ω)

@[simp, grind =]
theorem shbState_zero {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ) (w₀ v₀ : Ω → Fin d → ℝ) (ω : Ω) :
    shbState H b η β M noise w₀ v₀ 0 ω = (w₀ ω, v₀ ω) := by rfl

@[simp, grind =]
theorem shbState_succ {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ) (w₀ v₀ : Ω → Fin d → ℝ)
    (t : ℕ) (ω : Ω) :
    shbState H b η β M noise w₀ v₀ (t + 1) ω =
      shbStep H b (η t) β (shbState H b η β M noise w₀ v₀ t ω) (minibatchNoise M noise t ω) := by
  rfl

/-- Parameter iterate `w_t` of Stochastic Heavy Ball. -/
noncomputable def shbIter {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ) (w₀ v₀ : Ω → Fin d → ℝ)
    (t : ℕ) (ω : Ω) : Fin d → ℝ :=
  (shbState H b η β M noise w₀ v₀ t ω).1

theorem shbIter_def {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ) (w₀ v₀ : Ω → Fin d → ℝ)
    (t : ℕ) (ω : Ω) :
    shbIter H b η β M noise w₀ v₀ t ω = (shbState H b η β M noise w₀ v₀ t ω).1 := by rfl

@[simp]
theorem shbIter_zero {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ) (w₀ v₀ : Ω → Fin d → ℝ) (ω : Ω) :
    shbIter H b η β M noise w₀ v₀ 0 ω = w₀ ω := by rfl

private lemma shbState_const_zeroNoise_eq_heavyBallPair {d : ℕ} {Ω : Type*}
    (H : Matrix (Fin d) (Fin d) ℝ) (b w₀ : Fin d → ℝ) (η β : ℝ) (M t : ℕ) (ω : Ω) :
    let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun q ↦ H.toEuclideanLin q - WithLp.toLp 2 b
    let p := Optimization.heavyBallPair g η β (WithLp.toLp 2 w₀) (WithLp.toLp 2 w₀) t
    shbState H b (fun _ ↦ η) β M (fun _ _ _ ↦ 0) (fun _ ↦ w₀) (fun _ ↦ 0) t ω =
      (p.1.ofLp, p.2.ofLp - p.1.ofLp) := by
  intro g
  induction t with
  | zero =>
    simp [Optimization.heavyBallPair_zero]
  | succ t ih =>
    have hmb : minibatchNoise M (fun (_ : ℕ) (_ : Ω) (_ : Fin d) ↦ (0 : ℝ)) t ω = 0 := by
      ext j; simp [minibatchNoise_apply]
    have hgrad : ∀ (q : EuclideanSpace ℝ (Fin d)) (i : Fin d),
        quadGrad H b q.ofLp i = (g q).ofLp i := fun q i ↦ by
      simp [g, quadGrad_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [shbState_succ, ih, hmb, shbStep_def, sub_zero]
    simp only [Optimization.heavyBallPair_succ, Optimization.heavyBallStep_fst,
      Optimization.heavyBallStep_snd]
    ext i <;> simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, smul_eq_mul, hgrad] <;> ring

/-- Deterministic constant-stepsize zero-noise Stochastic Heavy Ball coincides with
`Optimization.heavyBallIter` on `EuclideanSpace ℝ (Fin d)`. -/
theorem shbIter_const_zeroNoise_eq_heavyBallIter {d : ℕ} {Ω : Type*}
    (H : Matrix (Fin d) (Fin d) ℝ) (b w₀ : Fin d → ℝ) (η β : ℝ) (M t : ℕ) (ω : Ω) :
    WithLp.toLp 2
      (shbIter H b (fun _ ↦ η) β M (fun _ _ _ ↦ 0) (fun _ ↦ w₀) (fun _ ↦ 0) t ω) =
      Optimization.heavyBallIter (fun q ↦ H.toEuclideanLin q - WithLp.toLp 2 b)
        η β (WithLp.toLp 2 w₀) (WithLp.toLp 2 w₀) t := by
  rw [shbIter_def, shbState_const_zeroNoise_eq_heavyBallPair, Optimization.heavyBallIter_def]

/-- Minibatch-averaged sample gradient `(1 / M) ∑_{i=0}^{M-1} ∇_w f(w, ξ_{t * M + i})` per
`\eqref{eq:sgd_update}` and `\eqref{eq:sgdm_update}`. -/
noncomputable def minibatchSampleGrad {d : ℕ} {Ω : Type*}
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (M : ℕ) (w : Fin d → ℝ) (t : ℕ) (ω : Ω) : Fin d → ℝ :=
  fun j ↦ ((M : ℝ)⁻¹) *
    ∑ i ∈ Finset.range M, sampleQuadGrad (H_xi (t * M + i)) (b_xi (t * M + i)) w ω j

theorem minibatchSampleGrad_def {d : ℕ} {Ω : Type*}
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (M : ℕ) (w : Fin d → ℝ) (t : ℕ) (ω : Ω) (j : Fin d) :
    minibatchSampleGrad H_xi b_xi M w t ω j =
      ((M : ℝ)⁻¹) *
        ∑ i ∈ Finset.range M, sampleQuadGrad (H_xi (t * M + i)) (b_xi (t * M + i)) w ω j := by
  rfl

@[simp, grind =]
theorem minibatchSampleGrad_apply {d : ℕ} {Ω : Type*}
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (M : ℕ) (w : Fin d → ℝ) (t : ℕ) (ω : Ω) (j : Fin d) :
    minibatchSampleGrad H_xi b_xi M w t ω j =
      ((M : ℝ)⁻¹) *
        ∑ i ∈ Finset.range M, sampleQuadGrad (H_xi (t * M + i)) (b_xi (t * M + i)) w ω j := by
  rfl

@[simp]
theorem minibatchSampleGrad_one {d : ℕ} {Ω : Type*}
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (w : Fin d → ℝ) (t : ℕ) (ω : Ω) :
    minibatchSampleGrad H_xi b_xi 1 w t ω = sampleQuadGrad (H_xi t) (b_xi t) w ω := by
  ext j
  simp [minibatchSampleGrad_apply]

/-- Sample-oracle trajectory of vanilla minibatch SGD `\eqref{eq:sgd_update}`. -/
noncomputable def sampleSgdIter {d : ℕ} {Ω : Type*}
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (η : ℕ → ℝ) (M : ℕ) (w₀ : Ω → Fin d → ℝ) : ℕ → Ω → Fin d → ℝ
  | 0, ω => w₀ ω
  | t + 1, ω =>
    let w := sampleSgdIter H_xi b_xi η M w₀ t ω
    w - η t • minibatchSampleGrad H_xi b_xi M w t ω

@[simp, grind =]
theorem sampleSgdIter_zero {d : ℕ} {Ω : Type*}
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (η : ℕ → ℝ) (M : ℕ) (w₀ : Ω → Fin d → ℝ) (ω : Ω) :
    sampleSgdIter H_xi b_xi η M w₀ 0 ω = w₀ ω := by rfl

@[simp, grind =]
theorem sampleSgdIter_succ {d : ℕ} {Ω : Type*}
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (η : ℕ → ℝ) (M : ℕ) (w₀ : Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) :
    sampleSgdIter H_xi b_xi η M w₀ (t + 1) ω =
      sampleSgdIter H_xi b_xi η M w₀ t ω -
        η t • minibatchSampleGrad H_xi b_xi M (sampleSgdIter H_xi b_xi η M w₀ t ω) t ω := by
  rfl

/-- Sample-oracle trajectory `(w_t, v_t)` of multistage SHB `\eqref{eq:sgdm_update}` and
Algorithm 1. -/
noncomputable def sampleShbState {d : ℕ} {Ω : Type*}
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (w₀ v₀ : Ω → Fin d → ℝ) :
    ℕ → Ω → (Fin d → ℝ) × (Fin d → ℝ)
  | 0, ω => (w₀ ω, v₀ ω)
  | t + 1, ω =>
    let wv := sampleShbState H_xi b_xi η β M w₀ v₀ t ω
    let v' := β • wv.2 + η t • minibatchSampleGrad H_xi b_xi M wv.1 t ω
    (wv.1 - v', v')

@[simp, grind =]
theorem sampleShbState_zero {d : ℕ} {Ω : Type*}
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (w₀ v₀ : Ω → Fin d → ℝ) (ω : Ω) :
    sampleShbState H_xi b_xi η β M w₀ v₀ 0 ω = (w₀ ω, v₀ ω) := by rfl

@[simp, grind =]
theorem sampleShbState_succ {d : ℕ} {Ω : Type*}
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (w₀ v₀ : Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) :
    sampleShbState H_xi b_xi η β M w₀ v₀ (t + 1) ω =
      let wv := sampleShbState H_xi b_xi η β M w₀ v₀ t ω
      let v' := β • wv.2 + η t • minibatchSampleGrad H_xi b_xi M wv.1 t ω
      (wv.1 - v', v') := by rfl

/-- Sample-oracle parameter iterate `w_t` of Stochastic Heavy Ball. -/
noncomputable def sampleShbIter {d : ℕ} {Ω : Type*}
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (w₀ v₀ : Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) : Fin d → ℝ :=
  (sampleShbState H_xi b_xi η β M w₀ v₀ t ω).1

theorem sampleShbIter_def {d : ℕ} {Ω : Type*}
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (w₀ v₀ : Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) :
    sampleShbIter H_xi b_xi η β M w₀ v₀ t ω =
      (sampleShbState H_xi b_xi η β M w₀ v₀ t ω).1 := by rfl

@[simp]
theorem sampleShbIter_zero {d : ℕ} {Ω : Type*}
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (w₀ v₀ : Ω → Fin d → ℝ) (ω : Ω) :
    sampleShbIter H_xi b_xi η β M w₀ v₀ 0 ω = w₀ ω := by rfl

/-- Per-sample gradient noise `n_s = ∇f(w_{⌊s/M⌋}) - ∇_w f(w_{⌊s/M⌋}, ξ_s)` along a trajectory
`w : ℕ → Ω → Fin d → ℝ` (`\eqref{eq:nt_def}`). -/
def sampleGradNoise {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (M : ℕ) (w : ℕ → Ω → Fin d → ℝ) (s : ℕ) (ω : Ω) : Fin d → ℝ :=
  quadGrad H b (w (s / M) ω) - sampleQuadGrad (H_xi s) (b_xi s) (w (s / M) ω) ω

theorem sampleGradNoise_def {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (M : ℕ) (w : ℕ → Ω → Fin d → ℝ) (s : ℕ) (ω : Ω) :
    sampleGradNoise H b H_xi b_xi M w s ω =
      quadGrad H b (w (s / M) ω) - sampleQuadGrad (H_xi s) (b_xi s) (w (s / M) ω) ω := by rfl

private lemma minibatchSampleGrad_eq_quadGrad_sub_minibatchNoise {d : ℕ} {Ω : Type*}
    (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    {M : ℕ} (hM : 1 ≤ M) (noise : ℕ → Ω → Fin d → ℝ) (w : Fin d → ℝ) (t : ℕ) (ω : Ω)
    (hnoise : ∀ i < M, noise (t * M + i) ω =
      quadGrad H b w - sampleQuadGrad (H_xi (t * M + i)) (b_xi (t * M + i)) w ω) :
    minibatchSampleGrad H_xi b_xi M w t ω = quadGrad H b w - minibatchNoise M noise t ω := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext j
  simp only [minibatchSampleGrad_apply, Pi.sub_apply, minibatchNoise_apply]
  have hsum : (∑ i ∈ Finset.range M, noise (t * M + i) ω j) =
      (M : ℝ) * quadGrad H b w j -
        ∑ i ∈ Finset.range M, sampleQuadGrad (H_xi (t * M + i)) (b_xi (t * M + i)) w ω j := by
    calc (∑ i ∈ Finset.range M, noise (t * M + i) ω j)
        = ∑ i ∈ Finset.range M,
            (quadGrad H b w j - sampleQuadGrad (H_xi (t * M + i)) (b_xi (t * M + i)) w ω j) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hnoise i (Finset.mem_range.mp hi), Pi.sub_apply]
      _ = (∑ _ ∈ Finset.range M, quadGrad H b w j) -
            ∑ i ∈ Finset.range M, sampleQuadGrad (H_xi (t * M + i)) (b_xi (t * M + i)) w ω j :=
          Finset.sum_sub_distrib _ _
      _ = (M : ℝ) * quadGrad H b w j -
            ∑ i ∈ Finset.range M, sampleQuadGrad (H_xi (t * M + i)) (b_xi (t * M + i)) w ω j := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum, mul_sub, inv_mul_cancel_left₀ hM_ne]; ring

/-- Trajectory equivalence between sample-oracle vanilla SGD (`sampleSgdIter`) and noise-form
vanilla SGD (`sgdIter`) when `M ≥ 1` and `noise (t * M + i) ω = ∇f(w_t) - ∇_w f(w_t, ξ_{t*M+i})`. -/
theorem sampleSgdIter_eq_sgdIter {d : ℕ} {Ω : Type*}
    (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (η : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) (noise : ℕ → Ω → Fin d → ℝ) (w₀ : Ω → Fin d → ℝ)
    (hnoise : ∀ t i ω, i < M → noise (t * M + i) ω =
      quadGrad H b (sampleSgdIter H_xi b_xi η M w₀ t ω) -
        sampleQuadGrad (H_xi (t * M + i)) (b_xi (t * M + i))
          (sampleSgdIter H_xi b_xi η M w₀ t ω) ω) (t : ℕ) (ω : Ω) :
    sampleSgdIter H_xi b_xi η M w₀ t ω = sgdIter H b η M noise w₀ t ω := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sampleSgdIter_succ, sgdIter_succ, sgdStep_def,
      minibatchSampleGrad_eq_quadGrad_sub_minibatchNoise H b H_xi b_xi hM noise _ t ω
        (fun i hi ↦ hnoise t i ω hi), ih]

/-- Specialization of `sampleSgdIter_eq_sgdIter` to `sampleGradNoise`. -/
theorem sampleSgdIter_eq_sgdIter_sampleGradNoise {d : ℕ} {Ω : Type*}
    (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (η : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) (w₀ : Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) :
    sampleSgdIter H_xi b_xi η M w₀ t ω =
      sgdIter H b η M (sampleGradNoise H b H_xi b_xi M (sampleSgdIter H_xi b_xi η M w₀)) w₀
        t ω := by
  refine sampleSgdIter_eq_sgdIter H b H_xi b_xi η hM _ w₀ (fun s i ω hi ↦ ?_) t ω
  have hdiv : (s * M + i) / M = s := by
    rw [Nat.mul_comm s M, Nat.mul_add_div hM, Nat.div_eq_of_lt hi, add_zero]
  simp [sampleGradNoise_def, hdiv]

/-- Additive Hessian-invariant specialization of `sampleSgdIter_eq_sgdIter` with `H_xi ≡ H` and
`b_xi s ω = b + noise s ω`. -/
theorem sampleSgdIter_additive_eq_sgdIter {d : ℕ} {Ω : Type*}
    (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (η : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) (noise : ℕ → Ω → Fin d → ℝ) (w₀ : Ω → Fin d → ℝ)
    (t : ℕ) (ω : Ω) :
    sampleSgdIter (fun _ _ ↦ H) (fun s ω' ↦ b + noise s ω') η M w₀ t ω =
      sgdIter H b η M noise w₀ t ω := by
  refine sampleSgdIter_eq_sgdIter H b _ _ η hM noise w₀ (fun s i ω hi ↦ ?_) t ω
  ext j; simp [quadGrad_apply, sampleQuadGrad_apply]

/-- Trajectory state equivalence between sample-oracle SHB (`sampleShbState`) and noise-form SHB
(`shbState`) when `M ≥ 1` and `noise (t * M + i) ω = ∇f(w_t) - ∇_w f(w_t, ξ_{t*M+i})`. -/
theorem sampleShbState_eq_shbState {d : ℕ} {Ω : Type*}
    (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) {M : ℕ} (hM : 1 ≤ M) (noise : ℕ → Ω → Fin d → ℝ)
    (w₀ v₀ : Ω → Fin d → ℝ)
    (hnoise : ∀ t i ω, i < M → noise (t * M + i) ω =
      quadGrad H b (sampleShbIter H_xi b_xi η β M w₀ v₀ t ω) -
        sampleQuadGrad (H_xi (t * M + i)) (b_xi (t * M + i))
          (sampleShbIter H_xi b_xi η β M w₀ v₀ t ω) ω) (t : ℕ) (ω : Ω) :
    sampleShbState H_xi b_xi η β M w₀ v₀ t ω = shbState H b η β M noise w₀ v₀ t ω := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sampleShbState_succ, shbState_succ, shbStep_def]
    have hgrad := minibatchSampleGrad_eq_quadGrad_sub_minibatchNoise H b H_xi b_xi hM noise
      (sampleShbIter H_xi b_xi η β M w₀ v₀ t ω) t ω (fun i hi ↦ hnoise t i ω hi)
    dsimp only
    rw [← sampleShbIter_def, hgrad, sampleShbIter_def, ih]

/-- Trajectory iterate equivalence between `sampleShbIter` and `shbIter`. -/
theorem sampleShbIter_eq_shbIter {d : ℕ} {Ω : Type*}
    (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) {M : ℕ} (hM : 1 ≤ M) (noise : ℕ → Ω → Fin d → ℝ)
    (w₀ v₀ : Ω → Fin d → ℝ)
    (hnoise : ∀ t i ω, i < M → noise (t * M + i) ω =
      quadGrad H b (sampleShbIter H_xi b_xi η β M w₀ v₀ t ω) -
        sampleQuadGrad (H_xi (t * M + i)) (b_xi (t * M + i))
          (sampleShbIter H_xi b_xi η β M w₀ v₀ t ω) ω) (t : ℕ) (ω : Ω) :
    sampleShbIter H_xi b_xi η β M w₀ v₀ t ω = shbIter H b η β M noise w₀ v₀ t ω := by
  rw [sampleShbIter_def, shbIter_def,
    sampleShbState_eq_shbState H b H_xi b_xi η β hM noise w₀ v₀ hnoise t ω]

/-- Specialization of `sampleShbIter_eq_shbIter` to `sampleGradNoise`. -/
theorem sampleShbIter_eq_shbIter_sampleGradNoise {d : ℕ} {Ω : Type*}
    (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (H_xi : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (b_xi : ℕ → Ω → Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) {M : ℕ} (hM : 1 ≤ M) (w₀ v₀ : Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) :
    sampleShbIter H_xi b_xi η β M w₀ v₀ t ω =
      shbIter H b η β M
        (sampleGradNoise H b H_xi b_xi M (sampleShbIter H_xi b_xi η β M w₀ v₀)) w₀ v₀ t ω := by
  refine sampleShbIter_eq_shbIter H b H_xi b_xi η β hM _ w₀ v₀ (fun s i ω hi ↦ ?_) t ω
  have hdiv : (s * M + i) / M = s := by
    rw [Nat.mul_comm s M, Nat.mul_add_div hM, Nat.div_eq_of_lt hi, add_zero]
  simp [sampleGradNoise_def, hdiv]

/-- Additive Hessian-invariant specialization of `sampleShbIter_eq_shbIter` with `H_xi ≡ H` and
`b_xi s ω = b + noise s ω`. -/
theorem sampleShbIter_additive_eq_shbIter {d : ℕ} {Ω : Type*}
    (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) {M : ℕ} (hM : 1 ≤ M) (noise : ℕ → Ω → Fin d → ℝ)
    (w₀ v₀ : Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) :
    sampleShbIter (fun _ _ ↦ H) (fun s ω' ↦ b + noise s ω') η β M w₀ v₀ t ω =
      shbIter H b η β M noise w₀ v₀ t ω := by
  refine sampleShbIter_eq_shbIter H b _ _ η β hM noise w₀ v₀ (fun s i ω hi ↦ ?_) t ω
  ext j; simp [quadGrad_apply, sampleQuadGrad_apply]

/-- Start iteration `K * (ℓ - 1)` of 1-indexed stage `ℓ`. -/
def stageStart (K ℓ : ℕ) : ℕ := K * (ℓ - 1)

theorem stageStart_def (K ℓ : ℕ) : stageStart K ℓ = K * (ℓ - 1) := by rfl

/-- End iteration `K * ℓ - 1` of 1-indexed stage `ℓ`. -/
def stageEnd (K ℓ : ℕ) : ℕ := K * ℓ - 1

theorem stageEnd_def (K ℓ : ℕ) : stageEnd K ℓ = K * ℓ - 1 := by rfl

/-- Multistage learning rate `η_t = η'_{⌊t / K⌋ + 1}`, where 1-indexed stage `ℓ ∈ {1, ..., n}` runs
on `t ∈ [K * (ℓ - 1), K * ℓ - 1]`. -/
def multistageLr (stageLr : ℕ → ℝ) (K t : ℕ) : ℝ :=
  stageLr (t / K + 1)

theorem multistageLr_def (stageLr : ℕ → ℝ) (K t : ℕ) :
    multistageLr stageLr K t = stageLr (t / K + 1) := by rfl

@[simp]
theorem multistageLr_stage {stageLr : ℕ → ℝ} {K ℓ i : ℕ} (hℓ : 1 ≤ ℓ) (hi : i < K) :
    multistageLr stageLr K (K * (ℓ - 1) + i) = stageLr ℓ := by
  have hK : 0 < K := Nat.zero_lt_of_lt hi
  have hdiv : (K * (ℓ - 1) + i) / K = ℓ - 1 := by
    rw [Nat.mul_add_div hK, Nat.div_eq_of_lt hi, add_zero]
  rw [multistageLr_def, hdiv, Nat.sub_add_cancel hℓ]

/-- Step-decay stage learning rate `η'_ℓ = (1 / L) * (1 / C ^ (ℓ - 1))` for 1-indexed stage `ℓ`. -/
noncomputable def stepDecayStageLr (L C : ℝ) (ℓ : ℕ) : ℝ :=
  (1 / L) * (1 / C ^ (ℓ - 1))

theorem stepDecayStageLr_def (L C : ℝ) (ℓ : ℕ) :
    stepDecayStageLr L C ℓ = (1 / L) * (1 / C ^ (ℓ - 1)) := by rfl

/-- Step-decay per-iteration learning rate schedule. -/
noncomputable def stepDecayLr (L C : ℝ) (K t : ℕ) : ℝ :=
  multistageLr (stepDecayStageLr L C) K t

theorem stepDecayLr_def (L C : ℝ) (K t : ℕ) :
    stepDecayLr L C K t = multistageLr (stepDecayStageLr L C) K t := by rfl

/-! ### 5. 2×2 Companion Matrix Entries and `2d × 2d` Extended State Operators -/

@[scoped simp]
theorem heavyBallCompanion_zero_zero (η β lam : ℝ) :
    Optimization.heavyBallCompanion η β lam 0 0 = 1 + β - η * lam := by
  simp [Optimization.heavyBallCompanion_def]

@[scoped simp]
theorem heavyBallCompanion_zero_one (η β lam : ℝ) :
    Optimization.heavyBallCompanion η β lam 0 1 = -β := by
  simp [Optimization.heavyBallCompanion_def]

@[scoped simp]
theorem heavyBallCompanion_one_zero (η β lam : ℝ) :
    Optimization.heavyBallCompanion η β lam 1 0 = 1 := by
  simp [Optimization.heavyBallCompanion_def]

@[scoped simp]
theorem heavyBallCompanion_one_one (η β lam : ℝ) :
    Optimization.heavyBallCompanion η β lam 1 1 = 0 := by
  simp [Optimization.heavyBallCompanion_def]

/-- Equivalence `Fin (2 * d) ≃ Fin d ⊕ Fin d` splitting `{0, ..., 2d - 1}` into its top `d` and
bottom `d` coordinates. -/
def finStackEquiv (d : ℕ) : Fin (2 * d) ≃ Fin d ⊕ Fin d where
  toFun k :=
    if h : k.val < d then Sum.inl ⟨k.val, h⟩
    else Sum.inr ⟨k.val - d, by omega⟩
  invFun s :=
    match s with
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr i => ⟨d + i.val, by omega⟩
  left_inv k := by
    ext
    by_cases h : k.val < d
    · simp [h]
    · simp [h]; omega
  right_inv s := by
    cases s with
    | inl i => simp [i.isLt]
    | inr i =>
      have hnot : ¬ (d + i.val < d) := by omega
      simp [hnot]

/-- Equivalence `Fin (2 * d) ≃ Fin 2 × Fin d` pairing `(2 * j, 2 * j + 1)` with mode `j : Fin d`. -/
def finInterleaveEquiv (d : ℕ) : Fin (2 * d) ≃ Fin 2 × Fin d where
  toFun k := (⟨k.val % 2, Nat.mod_lt _ (by omega)⟩, ⟨k.val / 2, by omega⟩)
  invFun p := ⟨2 * p.2.val + p.1.val, by omega⟩
  left_inv k := by
    ext
    dsimp
    omega
  right_inv p := by
    rcases p with ⟨⟨r, hr⟩, ⟨j, hj⟩⟩
    ext <;> dsimp <;> omega

/-- Stacked `2d`-vector `[u; v] ∈ ℝ^{2d}`. -/
def stackVec {d : ℕ} (u v : Fin d → ℝ) : Fin (2 * d) → ℝ :=
  Sum.elim u v ∘ finStackEquiv d

theorem stackVec_def {d : ℕ} (u v : Fin d → ℝ) :
    stackVec u v = Sum.elim u v ∘ finStackEquiv d := by rfl

/-- Subvector `z_{j_1 : j_2}` extracting a contiguous coordinate slice from `z : Fin n → ℝ`. -/
def subvector {n : ℕ} (z : Fin n → ℝ) (j₁ j₂ : ℕ) (h : j₂ ≤ n) :
    Fin (j₂ - j₁) → ℝ :=
  fun i ↦ z ⟨j₁ + i.val, by omega⟩

theorem subvector_def {n : ℕ} (z : Fin n → ℝ) (j₁ j₂ : ℕ) (h : j₂ ≤ n) (i : Fin (j₂ - j₁)) :
    subvector z j₁ j₂ h i = z ⟨j₁ + i.val, by omega⟩ := by rfl

/-- Mode `2`-subvector `[z_{2j}; z_{2j+1}] ∈ ℝ^2` (for 0-indexed `j : Fin d`) in Euclidean `ℓ²`
space. -/
noncomputable def pairSlice {d : ℕ} (z : Fin (2 * d) → ℝ) (j : Fin d) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun r : Fin 2 ↦ z ((finInterleaveEquiv d).symm (r, j))

theorem pairSlice_def {d : ℕ} (z : Fin (2 * d) → ℝ) (j : Fin d) :
    pairSlice z j = WithLp.toLp 2 fun r : Fin 2 ↦ z ((finInterleaveEquiv d).symm (r, j)) := by rfl

@[simp, grind =]
theorem pairSlice_ofLp_apply {d : ℕ} (z : Fin (2 * d) → ℝ) (j : Fin d) (r : Fin 2) :
    (pairSlice z j).ofLp r = z ⟨2 * j.val + r.val, by omega⟩ := by rfl

/-- `pairSlice z j` agrees coordinatewise with `subvector z (2j) (2j + 2)`. -/
theorem pairSlice_ofLp_eq_subvector {d : ℕ} (z : Fin (2 * d) → ℝ) (j : Fin d) (r : Fin 2) :
    (pairSlice z j).ofLp r =
      subvector z (2 * j.val) (2 * j.val + 2) (by omega) ⟨r.val, by omega⟩ := by rfl

/-- `pairSlice z j` expressed directly in `EuclideanSpace ℝ (Fin 2)` via `subvector`. -/
theorem pairSlice_eq_toLp_subvector {d : ℕ} (z : Fin (2 * d) → ℝ) (j : Fin d) :
    pairSlice z j =
      WithLp.toLp 2 fun r : Fin 2 ↦
        subvector z (2 * j.val) (2 * j.val + 2) (by omega) ⟨r.val, by omega⟩ := by
  ext r; rfl

/-- `2 × 2` block matrix on `Fin (2 * d)` built from four `d × d` blocks. -/
def block2x2 {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  (Matrix.fromBlocks A B C D).submatrix (finStackEquiv d) (finStackEquiv d)

theorem block2x2_def {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℝ) :
    block2x2 A B C D =
      (Matrix.fromBlocks A B C D).submatrix (finStackEquiv d) (finStackEquiv d) := by rfl

/-- Extended `2d × 2d` SHB transition matrix `M_t = [[(1 + β) I - η_t H, -β I], [I, O]]`. -/
def shbTransitionMatrix {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (η β : ℝ) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  block2x2 ((1 + β) • (1 : Matrix (Fin d) (Fin d) ℝ) - η • H) (-β • 1) 1 0

theorem shbTransitionMatrix_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (η β : ℝ) :
    shbTransitionMatrix H η β =
      block2x2 ((1 + β) • (1 : Matrix (Fin d) (Fin d) ℝ) - η • H) (-β • 1) 1 0 := by rfl

/-- Right-to-left product `M_{start+k-1} * ... * M_{start}` of `2d × 2d` SHB transition matrices. -/
def shbTransitionProd {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (η : ℕ → ℝ) (β : ℝ)
    (start : ℕ) : ℕ → Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ
  | 0 => 1
  | k + 1 => shbTransitionMatrix H (η (start + k)) β * shbTransitionProd H η β start k

@[simp, grind =]
theorem shbTransitionProd_zero {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (η : ℕ → ℝ) (β : ℝ)
    (start : ℕ) : shbTransitionProd H η β start 0 = 1 := by rfl

@[simp, grind =]
theorem shbTransitionProd_succ {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (η : ℕ → ℝ) (β : ℝ)
    (start k : ℕ) :
    shbTransitionProd H η β start (k + 1) =
      shbTransitionMatrix H (η (start + k)) β * shbTransitionProd H η β start k := by rfl

/-- Extended `2d × 2d` Hessian `H̃ = [[H, O], [O, O]]`. -/
def extHessian {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  block2x2 H 0 0 0

theorem extHessian_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    extHessian H = block2x2 H 0 0 0 := by rfl

/-- Double-block Hessian `[[H, O], [O, H]]`. -/
def extDiagHessian {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  block2x2 H 0 0 H

theorem extDiagHessian_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    extDiagHessian H = block2x2 H 0 0 H := by rfl

/-- Block-diagonal orthogonal matrix `V = [[U, O], [O, U]] ∈ ℝ^{2d × 2d}`. -/
def blockDiagEigen {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  block2x2 U 0 0 U

theorem blockDiagEigen_def {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) :
    blockDiagEigen U = block2x2 U 0 0 U := by rfl

/-- Equivalence `Fin 2 × Fin d ≃ Fin d ⊕ Fin d` sending `(0, j)` to `Sum.inl j` and `(1, j)` to
`Sum.inr j`. -/
def prodTwoEquivSum (d : ℕ) : Fin 2 × Fin d ≃ Fin d ⊕ Fin d where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun s :=
    match s with
    | Sum.inl j => (0, j)
    | Sum.inr j => (1, j)
  left_inv p := by
    rcases p with ⟨r, j⟩
    fin_cases r <;> simp
  right_inv s := by
    cases s <;> simp

@[simp, grind =]
theorem prodTwoEquivSum_zero (d : ℕ) (j : Fin d) :
    prodTwoEquivSum d (0, j) = Sum.inl j := by rfl

@[simp, grind =]
theorem prodTwoEquivSum_one (d : ℕ) (j : Fin d) :
    prodTwoEquivSum d (1, j) = Sum.inr j := by rfl

@[simp, grind =]
theorem prodTwoEquivSum_symm_inl (d : ℕ) (j : Fin d) :
    (prodTwoEquivSum d).symm (Sum.inl j) = (0, j) := by rfl

@[simp, grind =]
theorem prodTwoEquivSum_symm_inr (d : ℕ) (j : Fin d) :
    (prodTwoEquivSum d).symm (Sum.inr j) = (1, j) := by rfl

/-- Orthogonal interleave permutation matrix `Π ∈ ℝ^{2d × 2d}`:
column `2 * j` is `[e_j; 0]` and column `2 * j + 1` is `[0; e_j]`. -/
def interleavePerm (d : ℕ) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ).submatrix
    (finStackEquiv d) (prodTwoEquivSum d ∘ finInterleaveEquiv d)

theorem interleavePerm_def (d : ℕ) :
    interleavePerm d =
      (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ).submatrix
        (finStackEquiv d) (prodTwoEquivSum d ∘ finInterleaveEquiv d) := by rfl

/-- `2d × 2d` block-diagonal matrix `diag(B_0, B_1, ..., B_{d-1})` of `d` `2 × 2` blocks. -/
def diag2x2Blocks {d : ℕ} (B : Fin d → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  (Matrix.blockDiagonal B).submatrix (finInterleaveEquiv d) (finInterleaveEquiv d)

theorem diag2x2Blocks_def {d : ℕ} (B : Fin d → Matrix (Fin 2) (Fin 2) ℝ) :
    diag2x2Blocks B =
      (Matrix.blockDiagonal B).submatrix (finInterleaveEquiv d) (finInterleaveEquiv d) := by rfl

/-- `2d × 2d` mode-wise companion block-diagonal matrix `T̃_t = diag(T_{t,1}, ..., T_{t,d})`. -/
def modeBlockDiag {d : ℕ} (η β : ℝ) (lam : Fin d → ℝ) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  diag2x2Blocks fun j ↦ Optimization.heavyBallCompanion η β (lam j)

theorem modeBlockDiag_def {d : ℕ} (η β : ℝ) (lam : Fin d → ℝ) :
    modeBlockDiag η β lam = diag2x2Blocks fun j ↦ Optimization.heavyBallCompanion η β (lam j) := by
  rfl

end Papers.arxiv_2312_14567
