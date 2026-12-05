module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinbin Han, Meisam Razaviyayn, Renyuan Xu,
   "Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic
   Regulators", arXiv:2303.08431 (v1), https://arxiv.org/abs/2303.08431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08431.Convergence

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Joint Non-Vacuity Witness for Theorems 4.7 and 4.8

Constructs an explicit non-degenerate 1D nonlinear LQR system (`A = 0, B = 1, C = 10^{-50} I,
Q = R = I, φ(x) = 10^{-6}(1 - cos x₀) e₀, μ₀ = (δ_{e₀} + δ_{-e₀}) / 2`) together with explicit
hyperparameters `(ε, ν, η, r, M, T, J)` jointly satisfying all hypotheses of both
`thm_landscape_repaired` (Theorem 4.7) and `thm_conv_of_algo_zoSampleMeasure` (Theorem 4.8) of
`arXiv:2303.08431v1`, realizing the high-probability convergence guarantee under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2303_08431.non_vacuity_witness`: existential joint witness instantiating every
  hypothesis of `thm_landscape_repaired` and `thm_conv_of_algo_zoSampleMeasure`.

## Source correspondence

* `arxiv.tex`, Section 4.2 (`\label{thm: landscape}` and
  `\label{thm: conv of algo}`, lines 489--502 and 678--730), `arXiv:2303.08431v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_08431

/-! ### 1. Joint Non-Vacuity Witness (`non_vacuity_witness`) -/

private def nwE0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private lemma nwE0_norm : ‖nwE0‖ = 1 := by simp [nwE0]

private lemma nwE0_apply : nwE0 0 = 1 := by simp [nwE0]

private lemma norm_fin1_eq_abs_nw (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| :=
  (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg _)).mp (by simp [EuclideanSpace.norm_sq_eq])

private lemma nwOne_sub_cos_one_gt : (1 / 4 : ℝ) < 1 - Real.cos 1 := by
  have h1 := Real.cos_lt_one_div_sqrt_sq_add_one (x := 1) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_gt_three]) one_ne_zero
  have h2 : (1 : ℝ) / Real.sqrt ((1 : ℝ) ^ 2 + 1) < 3 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hsq : ((1 : ℝ) * 4) ^ 2 < (3 * Real.sqrt ((1 : ℝ) ^ 2 + 1)) ^ 2 := by
      simp_rw [mul_pow]; rw [Real.sq_sqrt (by positivity)]; norm_num
    exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp hsq
  linarith

private lemma nwSpectralNorm_smul_one (r : ℝ) :
    Matrix.spectralNorm (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ≤ |r| := by
  refine (Matrix.spectralNorm_le_iff (abs_nonneg r)).mpr fun x ↦ ?_
  rw [show (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin x = r • x by ext i; simp,
    norm_smul, Real.norm_eq_abs]

private def nwC : Matrix (Fin 1) (Fin 1) ℝ := ((10 : ℝ) ^ (-50 : ℤ)) • 1

private def nwPhi (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  ((10 : ℝ) ^ (-6 : ℤ) * (1 - Real.cos (x 0))) • nwE0

private def nwMu0 : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac nwE0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-nwE0)

private lemma nwFeatureAssump :
    FeatureAssump nwPhi ((10 : ℝ) ^ (-6 : ℤ)) ((10 : ℝ) ^ (-6 : ℤ)) := by
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let c : ℝ := (10 : ℝ) ^ (-6 : ℤ)
  have hfderiv (x : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt nwPhi (((c * Real.sin (x 0)) • proj₀).smulRight nwE0) x := by
    have htrig : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin (x 0)) (x 0) := by
      simpa using (Real.hasDerivAt_cos (x 0)).const_sub 1
    refine (((htrig.comp_hasFDerivAt x proj₀.hasFDerivAt).const_mul c).smul_const nwE0
      ).congr_fderiv ?_
    ext v i; rw [Fin.eq_zero i]; simp [proj₀, nwE0]; ring
  rw [featureAssump_iff]
  refine ⟨by norm_num, by norm_num, fun x ↦ (hfderiv x).differentiableAt,
    by ext i; simp [nwPhi], fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have hsub : nwPhi x - nwPhi y = (c * (Real.cos (y 0) - Real.cos (x 0))) • nwE0 := by
      rw [nwPhi, nwPhi, ← sub_smul]; congr 1; ring
    have hcos := (Real.abs_cos_sub_cos_le (y 0) (x 0)).trans_eq (abs_sub_comm _ _)
    rw [hsub, norm_smul, Real.norm_eq_abs, nwE0_norm, mul_one, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ c), norm_fin1_eq_abs_nw, PiLp.sub_apply]
    exact mul_le_mul_of_nonneg_left hcos (by positivity)
  · rw [(hfderiv x).fderiv, (hfderiv y).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [show (((c * Real.sin (x 0)) • proj₀).smulRight nwE0 -
        ((c * Real.sin (y 0)) • proj₀).smulRight nwE0) v =
        (c * (Real.sin (x 0) - Real.sin (y 0)) * v 0) • nwE0 by ext i; simp [proj₀]; ring]
    rw [norm_smul, Real.norm_eq_abs, nwE0_norm, mul_one, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ c), norm_fin1_eq_abs_nw (x - y),
      norm_fin1_eq_abs_nw v, PiLp.sub_apply]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le (x 0) (y 0)) (by positivity))
      (abs_nonneg _)

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private lemma continuous_vecMulVec_nw {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      Matrix.vecMulVec q.1.ofLp q.2.ofLp) :=
  continuous_matrix fun i j ↦
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) j).comp continuous_snd)

end

private lemma nwInitDistrAssump :
    InitDistrAssump nwMu0 nwPhi 1 (((10 : ℝ) ^ (-6 : ℤ) * (1 - Real.cos 1)) ^ 2) := by
  let k_cos : ℝ := 1 - Real.cos 1
  let σ_x : ℝ := ((10 : ℝ) ^ (-6 : ℤ) * k_cos) ^ 2
  have hk_cos_pos : 0 < k_cos := by linarith [nwOne_sub_cos_one_gt]
  have hk_cos_le : k_cos ≤ 2 := by linarith [Real.neg_one_le_cos 1]
  have hprob : IsProbabilityMeasure nwMu0 :=
    ⟨by rw [nwMu0, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul,
      mul_one, ← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  have hae_bd : ∀ᵐ x ∂nwMu0, ‖x‖ ≤ 1 := by
    have hms : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | ¬‖x‖ ≤ 1} :=
      (measurableSet_le continuous_norm.measurable measurable_const).compl
    rw [ae_iff, nwMu0, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hms,
      Measure.dirac_apply' _ hms, Set.indicator_of_notMem (by simp [nwE0_norm]),
      Set.indicator_of_notMem (by simp [norm_neg, nwE0_norm])]; simp
  let M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    fun x ↦ Matrix.vecMulVec (psi nwPhi x).ofLp (psi nwPhi x).ofLp
  have hM_sm : StronglyMeasurable M :=
    (continuous_vecMulVec_nw.comp
      ((continuous_psi nwFeatureAssump.continuous).prodMk
        (continuous_psi nwFeatureAssump.continuous))).stronglyMeasurable
  have hM_eq : popPsiSecondMoment nwMu0 nwPhi = (1 / 2 : ℝ) • (M nwE0 + M (-nwE0)) := by
    have hc_ne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
    rw [popPsiSecondMoment_def, nwMu0, integral_add_measure
        ((integrable_dirac (by simp)).smul_measure hc_ne)
        ((integrable_dirac (by simp)).smul_measure hc_ne),
      integral_smul_measure, integral_smul_measure, integral_dirac' M nwE0 hM_sm,
      integral_dirac' M (-nwE0) hM_sm, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_add]
    norm_num [one_div]
  have hpsd : (popPsiSecondMoment nwMu0 nwPhi -
      σ_x • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).PosSemidef := by
    have hHerm : (popPsiSecondMoment nwMu0 nwPhi - σ_x • 1).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext r s
      simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        hM_eq, M, Matrix.add_apply, Matrix.vecMulVec_apply, eq_comm]; ring
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun v ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, reduceCtorEq, ite_false,
      ite_true, mul_one, mul_zero, sub_zero, hM_eq, M, Matrix.add_apply, Matrix.vecMulVec_apply,
      psi_inl, psi_inr, nwPhi, PiLp.smul_apply, PiLp.neg_apply, nwE0_apply, Real.cos_neg]
    have hσ_le : σ_x ≤ 1 := by
      have h10 : (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 := by norm_num
      have h1 : (10 : ℝ) ^ (-6 : ℤ) * k_cos ≤ 1 := by rw [h10]; linarith
      dsimp [σ_x]; nlinarith [show 0 ≤ (10 : ℝ) ^ (-6 : ℤ) * k_cos by positivity]
    suffices h : 0 ≤ (1 - σ_x) * v (Sum.inl 0) ^ 2 from
      h.trans_eq (by dsimp [σ_x, k_cos]; ring)
    exact mul_nonneg (sub_nonneg.mpr hσ_le) (sq_nonneg _)
  exact initDistrAssump_iff.mpr ⟨hprob, zero_lt_one, sq_pos_of_pos (by positivity), hae_bd, hpsd⟩

private lemma nwInitAssump :
    InitAssump (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [initAssump_iff, Matrix.isControllable_iff_forall_exists_control_zero]
  exact fun x ↦ ⟨1, fun _ ↦ x,
    by simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero]⟩

private lemma nwCostAssump : CostAssump (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 := by
  have h1 : Matrix.spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ 1 := by
    simpa using nwSpectralNorm_smul_one 1
  rw [costAssump_iff]
  refine ⟨zero_lt_one, Matrix.PosDef.one, Matrix.PosDef.one, h1, h1, ?_⟩
  rw [show ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1ᵀ * 1 * 1) - (1 : ℝ) • 1 = 1 by simp [one_smul]]
  exact Matrix.PosSemidef.one

private lemma nwDareP_eq_one :
    dareP (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 = 1 := by
  let Z : Matrix (Fin 1) (Fin 1) ℝ := 0
  let I : Matrix (Fin 1) (Fin 1) ℝ := 1
  have h1 : Matrix.IsStabilizingDARE Z I I I I := by
    rw [Matrix.isStabilizingDARE_iff]
    refine ⟨Matrix.PosSemidef.one, by rw [Matrix.riccatiStep_def]; simp [Z, I], ?_⟩
    rw [Matrix.lqrGain_def, show Z - I * ((Matrix.lqrControlHessian I I I)⁻¹ *
      (Iᵀ * I * Z)) = 0 by simp [Z]]
    exact Matrix.isSchurStable_zero
  have hctrl : Matrix.IsControllable Z I := initAssump_iff.mp nwInitAssump
  exact (existsUnique_isStabilizingDARE_of_posDef Z I Matrix.PosDef.one Matrix.PosDef.one
    hctrl).unique (dareP_isStabilizingDARE Z I Matrix.PosDef.one Matrix.PosDef.one hctrl).1 h1

private lemma nwLinK_eq :
    linK (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) nwC 1 1 =
      Matrix.fromCols 0
        (((1 / 2 : ℝ) * (10 : ℝ) ^ (-50 : ℤ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have h1 : linK1 (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 = 0 := by
    rw [linK1_def, Matrix.lqrGain_def, nwDareP_eq_one]; simp
  have h2 : linK2 (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) nwC 1 1 =
      ((1 / 2 : ℝ) * (10 : ℝ) ^ (-50 : ℤ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [linK2_def, nwDareP_eq_one, Matrix.lqrControlHessian_def]
    have hhess : (1 : Matrix (Fin 1) (Fin 1) ℝ) + 1ᵀ * 1 * 1 =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [Matrix.transpose_one, Matrix.one_mul, Matrix.one_mul,
        ← two_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)]
    have hinv : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
      Matrix.inv_eq_left_inv (by ext i j; simp)
    rw [hhess, hinv]
    ext i j; simp [nwC]; ring
  rw [linK_def, h1, h2]

private lemma nwGamma_eq_one :
    Gamma (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) nwC 1 1 = 1 := by
  have hI : Matrix.spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ 1 := by
    simpa using nwSpectralNorm_smul_one 1
  have hC : Matrix.spectralNorm nwC ≤ 1 := by
    refine (nwSpectralNorm_smul_one _).trans ?_
    rw [abs_of_pos (by positivity)]; norm_num
  have hK : ‖linK (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) nwC 1 1‖ ≤ 1 := by
    have hsq : ‖linK (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) nwC 1 1‖ ^ 2 ≤
        1 ^ 2 := by
      rw [frobenius_norm_sq_eq_k1_add_k2, nwLinK_eq, k1_fromCols, k2_fromCols, norm_zero,
        zero_pow two_ne_zero, zero_add, ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [Fintype.sum_unique, Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul,
        mul_one]
      norm_num
    nlinarith [norm_nonneg
      (linK (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) nwC 1 1)]
  rw [gamma_def, Matrix.spectralNorm_zero]
  exact le_antisymm (max_le (max_le (max_le (max_le zero_le_one hI) hC) hK) le_rfl)
    (le_max_right _ _)

private lemma nwNlScale_le :
    nlScale (1 : Matrix (Fin 1) (Fin 1) ℝ) nwC
      (linK (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) nwC 1 1) ≤
      (1 / 2 : ℝ) * (10 : ℝ) ^ (-50 : ℤ) := by
  rw [nlScale_def, nwLinK_eq, k2_fromCols]
  have hsub : nwC - 1 * (((1 / 2 : ℝ) * (10 : ℝ) ^ (-50 : ℤ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      ((1 / 2 : ℝ) * (10 : ℝ) ^ (-50 : ℤ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; simp [nwC]; ring
  rw [hsub]
  have hbd := (nwSpectralNorm_smul_one ((1 / 2 : ℝ) * (10 : ℝ) ^ (-50 : ℤ))).trans_eq
    (abs_of_pos (by positivity))
  exact max_le hbd hbd

/-- **Joint Non-Vacuity Witness**: explicit 1D nonlinear LQR system (`A = 0, B = 1, C = 10^{-50} I,
Q = R = I, φ(x) = 10^{-6}(1 - cos x₀) e₀, μ₀ = (δ_{e₀} + δ_{-e₀})/2`) and algorithmic
hyperparameters (`ε = 1, ν = 1/2, η = 1/294912, M = 1, r = 10^{-46}, T = 3276, J = 10^{183}`)
jointly inhabiting all hypotheses of both `thm_landscape_repaired` and
`thm_conv_of_algo_zoSampleMeasure`, and realizing the high-probability convergence bound. -/
theorem non_vacuity_witness :
    ∃ (A B C Q R : Matrix (Fin 1) (Fin 1) ℝ)
      (φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (μ₀ : Measure (EuclideanSpace ℝ (Fin 1)))
      (σ ℓ ℓ' D₀ σ_x c₁Lin ρ₁Lin c₂Lin c₁ ρ₁ c₂ δ : ℝ)
      (Kstar : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (ε ν η r : ℝ) (M T J : ℕ),
      C ≠ 0 ∧ φ ≠ 0 ∧
      CostAssump B Q R σ ∧ FeatureAssump φ ℓ ℓ' ∧
      InitDistrAssump μ₀ φ D₀ σ_x ∧ InitAssump A B ∧
      1 ≤ c₁Lin ∧ ρ₁Lin ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 ≤ c₂Lin ∧
      linK A B C Q R ∈ Omega A B C c₁Lin ρ₁Lin c₂Lin ∧
      2 * c₁Lin ≤ c₁ ∧ (ρ₁Lin + 1) / 2 ≤ ρ₁ ∧ ρ₁ < 1 ∧ 2 * c₂Lin ≤ c₂ ∧
      c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4 ∧ 0 < δ ∧
      3 * δ ≤ min ((1 - ρ₁) / (2 * Gamma A B C Q R * c₁Lin)) (c₂Lin / Gamma A B C Q R) ∧
      3 * δ ≤ 1 / (c₁ * Gamma A B C Q R) ∧
      2 * C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ * C_E c₁ ρ₁ c₂ (Gamma A B C Q R) * (3 * δ) ≤
        (σ_x * σ) / 4 ∧
      Gamma A B C Q R ^ 2 * L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
        C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ * (3 * δ) ≤ (σ_x * σ) / 8 ∧
      Gamma A B C Q R * nlScale B C (linK A B C Q R) *
        L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
        C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ ≤ (σ_x * σ) / 8 ∧
      nlScale B C (linK A B C Q R) * L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
        Gamma A B C Q R ^ 2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) ≤ (σ_x * σ) / 2 ∧
      nlScale B C (linK A B C Q R) * L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
        Gamma A B C Q R * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) ≤ (σ_x * σ) * δ / 6 ∧
      Kstar ∈ Lambda (linK A B C Q R) (δ / 3) ∧
      IsMinOn (costFun μ₀ A B C Q R φ) (Omega A B C c₁ ρ₁ c₂) Kstar ∧
      0 < ε ∧ ν ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < η ∧
      η < 1 / smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀ ∧
      (2 / (η * (σ_x * σ))) *
        Real.log ((δ / 3) * Real.sqrt (2 * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀ / ε)) ≤
        (M : ℝ) ∧
      0 < r ∧
      r ≤ min (δ / 3) (min (δ * (σ_x * σ) / 6) (((σ_x * σ) / 2) *
        Real.sqrt (ε / (2 * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀))) /
        (3 * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀)) ∧
      (1 / (1 - ρ₁)) * Real.log (6 * (policyDim 1 1 1 : ℝ) *
        C_max c₁ ρ₁ (Gamma A B C Q R) D₀ / (min (δ * (σ_x * σ) / 6) (((σ_x * σ) / 2) *
        Real.sqrt (ε / (2 * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀))) * r)) ≤ (T : ℝ) ∧
      ((policyDim 1 1 1 : ℝ) ^ 2 / (min (δ * (σ_x * σ) / 6) (((σ_x * σ) / 2) *
        Real.sqrt (ε / (2 * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀))) ^ 2 * r ^ 2)) *
        Real.log (4 * (policyDim 1 1 1 : ℝ) * (M : ℝ) / ν) *
        max (36 * (costFun μ₀ A B C Q R φ Kstar +
          2 * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀ * δ ^ 2) ^ 2)
          (144 * (C_max c₁ ρ₁ (Gamma A B C Q R) D₀) ^ 2) ≤ (J : ℝ) ∧
      1 - ν ≤ (zoSampleMeasure μ₀ 1 1 J M r).real
        {ω | costFun μ₀ A B C Q R φ
          (zoPgIter A B C Q R φ η r T (linK A B C Q R)
            (fun m j ↦ zoSampleU ω m j) (fun m j ↦ zoSampleX0 ω m j) M) -
          costFun μ₀ A B C Q R φ Kstar < ε} := by
  let Z : Matrix (Fin 1) (Fin 1) ℝ := 0
  let I : Matrix (Fin 1) (Fin 1) ℝ := 1
  let c_φ : ℝ := (10 : ℝ) ^ (-6 : ℤ)
  let σ_x : ℝ := (c_φ * (1 - Real.cos 1)) ^ 2
  let δ : ℝ := (10 : ℝ) ^ (-25 : ℤ)
  let r : ℝ := (10 : ℝ) ^ (-46 : ℤ)
  let J : ℕ := 10 ^ 183
  have hc_val : c_φ = 1 / 1000000 := by dsimp [c_φ]; norm_num
  have hc_pos : 0 < c_φ := by rw [hc_val]; norm_num
  have hcos_nn : 0 ≤ 1 - Real.cos 1 := sub_nonneg.mpr (Real.cos_le_one 1)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hC_ne : nwC ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_fun h 0) 0; simp [nwC] at h0
  have hPhi_ne : nwPhi ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f ↦ f nwE0 0) h
    simp only [nwPhi, PiLp.smul_apply, nwE0_apply, smul_eq_mul, mul_one] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · norm_num at h1
    · linarith [nwOne_sub_cos_one_gt]
  have hlinK_om : linK Z I nwC I I ∈ Omega Z I nwC 1 (1 / 2) 1 := by
    rw [mem_omega_iff, nwLinK_eq, k1_fromCols, k2_fromCols]
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · simp [Z, I, zero_pow (by omega : t ≠ 0), Matrix.spectralNorm_zero]
    · have hsub : nwC - I *
          (((1 / 2 : ℝ) * (10 : ℝ) ^ (-50 : ℤ)) • I) =
          ((1 / 2 : ℝ) * (10 : ℝ) ^ (-50 : ℤ)) • I := by
        ext i j; simp [nwC, I]; ring
      rw [hsub]
      exact ((nwSpectralNorm_smul_one _).trans_eq (abs_of_pos (by positivity))).trans (by norm_num)
  have hσx_gt : (10 : ℝ) ^ (-14 : ℤ) < σ_x := by
    have h1 : (10 : ℝ) ^ (-7 : ℤ) < c_φ * (1 - Real.cos 1) :=
      (by rw [hc_val]; norm_num : (10 : ℝ) ^ (-7 : ℤ) < c_φ * (1 / 4)).trans
        (mul_lt_mul_of_pos_left nwOne_sub_cos_one_gt hc_pos)
    have hsq := pow_lt_pow_left₀ h1 (by norm_num) two_ne_zero
    exact (by norm_num : (10 : ℝ) ^ (-14 : ℤ) = ((10 : ℝ) ^ (-7 : ℤ)) ^ 2).trans_lt hsq
  have hσx_le : σ_x ≤ 1 := by
    have hk : 1 - Real.cos 1 ≤ 2 := by linarith [Real.neg_one_le_cos 1]
    have h1 : c_φ * (1 - Real.cos 1) ≤ 1 := by
      calc c_φ * (1 - Real.cos 1) ≤ c_φ * 2 := mul_le_mul_of_nonneg_left hk hc_pos.le
        _ ≤ 1 := by rw [hc_val]; norm_num
    have hnn : 0 ≤ c_φ * (1 - Real.cos 1) := mul_nonneg hc_pos.le hcos_nn
    dsimp [σ_x]; nlinarith
  have hμ_gt : (10 : ℝ) ^ (-14 : ℤ) < σ_x * 1 := by simpa only [mul_one] using hσx_gt
  have hnwG : Gamma Z I nwC I I = 1 := nwGamma_eq_one
  have hnwNL : nlScale I nwC (linK Z I nwC I I) ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ (-50 : ℤ) :=
    nwNlScale_le
  have hC1_eq : C_1 2 (3 / 4) 1 1 = 16384 := by rw [C_1_def]; norm_num
  have hCE_eq : C_E 2 (3 / 4) 2 1 = 49152 := by rw [C_E_def]; norm_num
  have hLG_eq : L_G_scaled 2 (3 / 4) 2 1 1 c_φ c_φ = 201654272 * c_φ := by
    rw [L_G_scaled_def, hc_val]; norm_num
  have hsm_eq : smoothConst 2 (3 / 4) 1 1 = 147456 := by rw [smoothConst_def]; norm_num
  have hCmax_eq : C_max 2 (3 / 4) 1 1 = 1536 := by rw [C_max_def]; norm_num
  have h_lin_step : 2 * C_1 2 (3 / 4) (Gamma Z I nwC I I) 1 *
      C_E 2 (3 / 4) 2 (Gamma Z I nwC I I) * (3 * δ) ≤ (σ_x * 1) / 4 := by
    rw [hnwG, hC1_eq, hCE_eq]
    have hnum : 2 * (16384 : ℝ) * 49152 * (3 * δ) ≤ (10 : ℝ) ^ (-14 : ℤ) / 4 := by
      dsimp [δ]; norm_num
    exact hnum.trans (by gcongr)
  have h_nl_step_delta : Gamma Z I nwC I I ^ 2 *
      L_G_scaled 2 (3 / 4) 2 (Gamma Z I nwC I I) 1 c_φ c_φ *
      C_1 2 (3 / 4) (Gamma Z I nwC I I) 1 * (3 * δ) ≤ (σ_x * 1) / 8 := by
    rw [hnwG, hLG_eq, hC1_eq]
    have hnum : (1 : ℝ) ^ 2 * (201654272 * c_φ) * 16384 * (3 * δ) ≤
        (10 : ℝ) ^ (-14 : ℤ) / 8 := by
      rw [hc_val]; dsimp [δ]; norm_num
    exact hnum.trans (by gcongr)
  have hnl_nn : 0 ≤ nlScale I nwC (linK Z I nwC I I) := nlScale_nonneg _ _ _
  have h_nl_step_eta0 : Gamma Z I nwC I I * nlScale I nwC (linK Z I nwC I I) *
      L_G_scaled 2 (3 / 4) 2 (Gamma Z I nwC I I) 1 c_φ c_φ *
      C_1 2 (3 / 4) (Gamma Z I nwC I I) 1 ≤ (σ_x * 1) / 8 := by
    rw [hnwG, hLG_eq, hC1_eq]
    calc 1 * nlScale I nwC (linK Z I nwC I I) * (201654272 * c_φ) * 16384
        ≤ 1 * ((1 / 2 : ℝ) * (10 : ℝ) ^ (-50 : ℤ)) * (201654272 * c_φ) * 16384 := by
          gcongr
      _ ≤ (10 : ℝ) ^ (-14 : ℤ) / 8 := by rw [hc_val]; norm_num
      _ ≤ (σ_x * 1) / 8 := by gcongr
  have h_glob_quad : nlScale I nwC (linK Z I nwC I I) *
      L_G_scaled 2 (3 / 4) 2 (Gamma Z I nwC I I) 1 c_φ c_φ *
      Gamma Z I nwC I I ^ 2 * (2 * 2) ^ 2 * 1 ^ 2 / (1 - (3 / 4 + 1) / 2) ≤ (σ_x * 1) / 2 := by
    rw [hnwG, hLG_eq]
    calc nlScale I nwC (linK Z I nwC I I) * (201654272 * c_φ) * 1 ^ 2 * (2 * 2) ^ 2 * 1 ^ 2 /
          (1 - (3 / 4 + 1) / 2)
        ≤ ((1 / 2 : ℝ) * (10 : ℝ) ^ (-50 : ℤ)) * (201654272 * c_φ) * 1 ^ 2 * (2 * 2) ^ 2 *
            1 ^ 2 / (1 - (3 / 4 + 1) / 2) := by gcongr
      _ ≤ (10 : ℝ) ^ (-14 : ℤ) / 2 := by rw [hc_val]; norm_num
      _ ≤ (σ_x * 1) / 2 := by gcongr
  have h_glob_lin : nlScale I nwC (linK Z I nwC I I) *
      L_G_scaled 2 (3 / 4) 2 (Gamma Z I nwC I I) 1 c_φ c_φ *
      Gamma Z I nwC I I * (2 * 2) ^ 2 * 1 ^ 2 / (1 - (3 / 4 + 1) / 2) ≤ (σ_x * 1) * δ / 6 := by
    rw [hnwG, hLG_eq]
    calc nlScale I nwC (linK Z I nwC I I) * (201654272 * c_φ) * 1 * (2 * 2) ^ 2 * 1 ^ 2 /
          (1 - (3 / 4 + 1) / 2)
        ≤ ((1 / 2 : ℝ) * (10 : ℝ) ^ (-50 : ℤ)) * (201654272 * c_φ) * 1 * (2 * 2) ^ 2 *
            1 ^ 2 / (1 - (3 / 4 + 1) / 2) := by gcongr
      _ ≤ (10 : ℝ) ^ (-14 : ℤ) * δ / 6 := by rw [hc_val]; dsimp [δ]; norm_num
      _ ≤ (σ_x * 1) * δ / 6 := by gcongr
  have hδ_omega : 3 * δ ≤ min ((1 - 3 / 4) / (2 * Gamma Z I nwC I I * 1))
      (1 / Gamma Z I nwC I I) := by
    rw [hnwG]; dsimp [δ]; norm_num
  have hδ_inv : 3 * δ ≤ 1 / (2 * Gamma Z I nwC I I) := by
    rw [hnwG]; dsimp [δ]; norm_num
  obtain ⟨_, _, _, ⟨Kstar, ⟨hKstar, hKstar_min, _⟩, _⟩⟩ :=
    thm_landscape_repaired le_rfl le_rfl nwCostAssump nwFeatureAssump nwInitDistrAssump
      nwInitAssump le_rfl ⟨by norm_num, by norm_num⟩ le_rfl hlinK_om (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hδ_pos hδ_omega hδ_inv
      h_lin_step h_nl_step_delta h_nl_step_eta0 h_glob_quad h_glob_lin
  have hlin_om2 : linK Z I nwC I I ∈ Omega Z I nwC 2 (3 / 4) 2 :=
    linK_mem_omega hlinK_om le_rfl ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hKstar_nn : 0 ≤ costFun nwMu0 Z I nwC I I nwPhi Kstar :=
    costFun_nonneg nwMu0 Z I nwC Matrix.PosDef.one.posSemidef Matrix.PosDef.one.posSemidef
      nwPhi Kstar
  have hKstar_le : costFun nwMu0 Z I nwC I I nwPhi Kstar ≤ 1536 := by
    have hle1 := hKstar_min hlin_om2
    have hle2 := (costFun_le_C_max Z I nwC I I nwCostAssump nwFeatureAssump
      (by norm_num) nwInitDistrAssump (by norm_num) ⟨by norm_num, by norm_num⟩
      (by rw [sub_self, norm_zero]; exact zero_le_one)
      (fun x₀ _ t ↦ traj_norm_le nwFeatureAssump (by norm_num) ⟨by norm_num, by norm_num⟩
        hlin_om2 (by norm_num) x₀ t)).2
    rw [hnwG, hCmax_eq] at hle2
    exact hle1.trans hle2
  let e_grad := min (δ * (σ_x * 1) / 6) (((σ_x * 1) / 2) *
    Real.sqrt (1 / (2 * smoothConst 2 (3 / 4) (Gamma Z I nwC I I) 1)))
  have he_ge : (10 : ℝ) ^ (-40 : ℤ) ≤ e_grad := by
    dsimp [e_grad]; rw [hnwG, hsm_eq]
    refine le_min ?_ ?_
    · have h1 : (10 : ℝ) ^ (-40 : ℤ) ≤ δ * (10 : ℝ) ^ (-14 : ℤ) / 6 := by dsimp [δ]; norm_num
      have h2 : δ * (10 : ℝ) ^ (-14 : ℤ) / 6 ≤ δ * (σ_x * 1) / 6 := by gcongr
      exact h1.trans h2
    · have hsqrt_ge : (1 / 1000 : ℝ) ≤ Real.sqrt (1 / (2 * 147456)) := by
        refine (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp ?_
        rw [Real.sq_sqrt (by positivity)]; norm_num
      have h1 : (10 : ℝ) ^ (-40 : ℤ) ≤ ((10 : ℝ) ^ (-14 : ℤ) / 2) * (1 / 1000) := by norm_num
      have h2 : ((10 : ℝ) ^ (-14 : ℤ) / 2) * (1 / 1000) ≤ ((σ_x * 1) / 2) * (1 / 1000) := by
        gcongr
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)))
  have he_le : e_grad ≤ 1 := by
    refine (min_le_left _ _).trans ?_
    nlinarith [show δ ≤ 1 by dsimp [δ]; norm_num]
  have hM : (2 / ((1 / 294912 : ℝ) * (σ_x * 1))) *
      Real.log ((δ / 3) * Real.sqrt (2 * smoothConst 2 (3 / 4) (Gamma Z I nwC I I) 1 / 1)) ≤
        ((1 : ℕ) : ℝ) := by
    rw [hnwG, hsm_eq, Nat.cast_one]
    have hsqrt_le : Real.sqrt (2 * 147456 / 1) ≤ 1000 := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp ?_
      rw [Real.sq_sqrt (by positivity)]; norm_num
    have harg_le1 : (δ / 3) * Real.sqrt (2 * 147456 / 1) ≤ 1 := by
      calc (δ / 3) * Real.sqrt (2 * 147456 / 1) ≤ (δ / 3) * 1000 :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ ≤ 1 := by dsimp [δ]; norm_num
    have hlog_np : Real.log ((δ / 3) * Real.sqrt (2 * 147456 / 1)) ≤ 0 :=
      Real.log_nonpos (by positivity) harg_le1
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_np).trans zero_le_one
  have hr_le : r ≤ min (δ / 3) (e_grad / (3 * smoothConst 2 (3 / 4) (Gamma Z I nwC I I) 1)) := by
    rw [hnwG, hsm_eq]
    refine le_min (by dsimp [r, δ]; norm_num) ?_
    calc r ≤ (10 : ℝ) ^ (-40 : ℤ) / (3 * 147456) := by dsimp [r]; norm_num
      _ ≤ e_grad / (3 * 147456) := by gcongr
  have hT : (1 / (1 - 3 / 4)) * Real.log (6 * (policyDim 1 1 1 : ℝ) *
      C_max 2 (3 / 4) (Gamma Z I nwC I I) 1 / (e_grad * r)) ≤ ((3276 : ℕ) : ℝ) := by
    rw [hnwG, hCmax_eq, policyDim_def]
    have her_ge : (10 : ℝ) ^ (-86 : ℤ) ≤ e_grad * r := by
      calc (10 : ℝ) ^ (-86 : ℤ) = (10 : ℝ) ^ (-40 : ℤ) * r := by dsimp [r]; norm_num
        _ ≤ e_grad * r := mul_le_mul_of_nonneg_right he_ge hr_pos.le
    have harg_le : 6 * ((1 * (1 + 1) : ℕ) : ℝ) * 1536 / (e_grad * r) ≤ (10 : ℝ) ^ (91 : ℕ) := by
      calc 6 * ((1 * (1 + 1) : ℕ) : ℝ) * 1536 / (e_grad * r)
          ≤ 6 * 2 * 1536 / (10 : ℝ) ^ (-86 : ℤ) := by
            gcongr; norm_num
        _ ≤ (10 : ℝ) ^ (91 : ℕ) := by norm_num
    have hlog_le : Real.log (6 * ((1 * (1 + 1) : ℕ) : ℝ) * 1536 / (e_grad * r)) ≤ 819 := by
      calc Real.log (6 * ((1 * (1 + 1) : ℕ) : ℝ) * 1536 / (e_grad * r))
          ≤ Real.log ((10 : ℝ) ^ (91 : ℕ)) := Real.log_le_log (by positivity) harg_le
        _ = 91 * Real.log 10 := by rw [Real.log_pow]; norm_num
        _ ≤ 91 * (10 - 1) := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
        _ = 819 := by norm_num
    push_cast
    linarith
  have hJ : ((policyDim 1 1 1 : ℝ) ^ 2 / (e_grad ^ 2 * r ^ 2)) *
      Real.log (4 * (policyDim 1 1 1 : ℝ) * ((1 : ℕ) : ℝ) / (1 / 2)) *
      max (36 * (costFun nwMu0 Z I nwC I I nwPhi Kstar +
        2 * smoothConst 2 (3 / 4) (Gamma Z I nwC I I) 1 * δ ^ 2) ^ 2)
        (144 * (C_max 2 (3 / 4) (Gamma Z I nwC I I) 1) ^ 2) ≤ (J : ℝ) := by
    rw [hnwG, hsm_eq, hCmax_eq, policyDim_def, Nat.cast_one]
    have her2_ge : (10 : ℝ) ^ (-172 : ℤ) ≤ e_grad ^ 2 * r ^ 2 := by
      have h1 : (10 : ℝ) ^ (-40 : ℤ) * r ≤ e_grad * r :=
        mul_le_mul_of_nonneg_right he_ge hr_pos.le
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      calc (10 : ℝ) ^ (-172 : ℤ) = ((10 : ℝ) ^ (-40 : ℤ) * r) ^ 2 := by dsimp [r]; norm_num
        _ ≤ (e_grad * r) ^ 2 := h2
        _ = e_grad ^ 2 * r ^ 2 := by ring
    have hfac1 : ((1 * (1 + 1) : ℕ) : ℝ) ^ 2 / (e_grad ^ 2 * r ^ 2) ≤ 4 * (10 : ℝ) ^ (172 : ℤ) := by
      calc ((1 * (1 + 1) : ℕ) : ℝ) ^ 2 / (e_grad ^ 2 * r ^ 2)
          ≤ 4 / (10 : ℝ) ^ (-172 : ℤ) := by gcongr; norm_num
        _ = 4 * (10 : ℝ) ^ (172 : ℤ) := by norm_num
    have hfac2 : Real.log (4 * ((1 * (1 + 1) : ℕ) : ℝ) * 1 / (1 / 2)) ≤ 15 := by
      have heq : 4 * ((1 * (1 + 1) : ℕ) : ℝ) * 1 / (1 / 2) = 16 := by norm_num
      rw [heq]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hfac3 : max (36 * (costFun nwMu0 Z I nwC I I nwPhi Kstar + 2 * 147456 * δ ^ 2) ^ 2)
        (144 * (1536 : ℝ) ^ 2) ≤ (10 : ℝ) ^ (9 : ℕ) := by
      refine max_le ?_ (by norm_num)
      have hsum : costFun nwMu0 Z I nwC I I nwPhi Kstar + 2 * 147456 * δ ^ 2 ≤ 2000 := by
        have : 2 * (147456 : ℝ) * δ ^ 2 ≤ 1 := by dsimp [δ]; norm_num
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) hsum 2
      linarith
    have hprod : ((4 * (10 : ℝ) ^ (172 : ℤ)) * 15) * (10 : ℝ) ^ (9 : ℕ) ≤ (J : ℝ) := by
      have h60 : (60 : ℝ) ≤ (10 : ℝ) ^ (2 : ℤ) := by norm_num
      have hpow : (60 : ℝ) * (10 : ℝ) ^ (181 : ℤ) ≤ (10 : ℝ) ^ (183 : ℤ) := by
        calc (60 : ℝ) * (10 : ℝ) ^ (181 : ℤ)
            ≤ (10 : ℝ) ^ (2 : ℤ) * (10 : ℝ) ^ (181 : ℤ) :=
              mul_le_mul_of_nonneg_right h60 (by positivity)
          _ = (10 : ℝ) ^ (2 + 181 : ℤ) := (zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0) 2 181).symm
          _ = (10 : ℝ) ^ (183 : ℤ) := by norm_num
      have hJ_cast : (10 : ℝ) ^ (183 : ℤ) = (J : ℝ) := by
        rw [show (183 : ℤ) = ((183 : ℕ) : ℤ) from rfl, zpow_natCast,
          show J = 10 ^ 183 from rfl, Nat.cast_pow, Nat.cast_ofNat]
      calc ((4 * (10 : ℝ) ^ (172 : ℤ)) * 15) * (10 : ℝ) ^ (9 : ℕ)
          = 60 * ((10 : ℝ) ^ (172 : ℤ) * (10 : ℝ) ^ ((9 : ℕ) : ℤ)) := by
              rw [zpow_natCast]; ring
        _ = 60 * (10 : ℝ) ^ (172 + ((9 : ℕ) : ℤ)) := by
            rw [← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]
        _ = 60 * (10 : ℝ) ^ (181 : ℤ) := by
            rw [show (172 : ℤ) + ((9 : ℕ) : ℤ) = (181 : ℤ) from by norm_num]
        _ ≤ (10 : ℝ) ^ (183 : ℤ) := hpow
        _ = (J : ℝ) := hJ_cast
    have hlog_nn : 0 ≤ Real.log (4 * ((1 * (1 + 1) : ℕ) : ℝ) * 1 / (1 / 2)) :=
      Real.log_nonneg (by norm_num)
    exact (mul_le_mul (mul_le_mul hfac1 hfac2 hlog_nn (by positivity)) hfac3
      (le_max_of_le_right (by positivity)) (by positivity)).trans hprod
  have hconv := thm_conv_of_algo_zoSampleMeasure le_rfl le_rfl nwCostAssump nwFeatureAssump
    nwInitDistrAssump nwInitAssump le_rfl ⟨by norm_num, by norm_num⟩ le_rfl hlinK_om
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hδ_pos hδ_omega hδ_inv h_lin_step h_nl_step_delta h_nl_step_eta0 h_glob_quad
    h_glob_lin hKstar hKstar_min zero_lt_one ⟨by norm_num, by norm_num⟩ (by norm_num)
    (by rw [hnwG, hsm_eq]; norm_num) hM hr_pos hr_le hT hJ
  exact ⟨Z, I, nwC, I, I, nwPhi, nwMu0, 1, c_φ, c_φ, 1, σ_x, 1, 1 / 2, 1, 2, 3 / 4, 2, δ,
    Kstar, 1, 1 / 2, 1 / 294912, r, 1, 3276, J, hC_ne, hPhi_ne,
    nwCostAssump, nwFeatureAssump, nwInitDistrAssump, nwInitAssump,
    le_rfl, ⟨by norm_num, by norm_num⟩, le_rfl, hlinK_om,
    by norm_num, by norm_num, by norm_num, by norm_num, by rw [hc_val]; norm_num,
    hδ_pos, hδ_omega, hδ_inv, h_lin_step, h_nl_step_delta, h_nl_step_eta0,
    h_glob_quad, h_glob_lin, hKstar, hKstar_min, zero_lt_one, ⟨by norm_num, by norm_num⟩,
    by norm_num, by rw [hnwG, hsm_eq]; norm_num, hM, hr_pos,
    hr_le, hT, hJ, hconv⟩

end Papers.arxiv_2303_08431

end
end
