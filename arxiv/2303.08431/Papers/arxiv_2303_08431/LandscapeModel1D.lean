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

public import Papers.arxiv_2303_08431.CostDifference
public import Papers.arxiv_2303_08431.LandscapeCounterexample

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# 1D Counterexample System and Stein Residual Scaling for Theorem 4.7(b)

Defines the explicit 1D system `(leA, leB, leC, leQ, leR)`, sinusoidal feature map `lePhi`,
symmetric initial distribution `leMu0`, improved policy `leKBetter`, stability-radius clamp
`le_delta_le_two_fifths`, and the symmetric Stein telescoping expansion `costFun_leMu0_eq` used to
refute Theorem 4.7(b) of `arXiv:2303.08431v5`.

## Main declarations

* `Papers.arxiv_2303_08431.leA`, `leB`, `leC`, `leQ`, `leR`, `leAlpha`, `lePhi`, `leMu0`,
  `leKBetter`: 1D counterexample system, feature map, symmetric two-point initial law, and
  comparator policy.
* `Papers.arxiv_2303_08431.leInitAssump`, `leCostAssump`, `leLinK_eq`, `leGamma_eq`,
  `leLinK_mem_omega`, `leFeatureAssump`, `leInitDistrAssump`, `le_delta_le_two_fifths`,
  `leKBetter_mem_omega`: standing assumptions, exact LQR initializer, and stability clamp.
* `Papers.arxiv_2303_08431.phi0`, `scTraj`, `scP₁`, `scP₁_def`, `scP₁_sub_one_eq`,
  `scF₁₂`, `scF₁₂_def`, `scF₁₂_three_tenths`, `scF₂₂`, `scF₂₂_def`, `scF₂₂_three_tenths`,
  `uTraj`, `sTraj`, `resTerm`, `summable_resTerm`, `costFun_leMu0_eq`: 1D trajectory
  recursion and symmetric Stein residual cost formula.

## Source correspondence

* `arxiv.tex`, Section 4.2 (`\label{thm: landscape}`, lines
  489--502), `arXiv:2303.08431v5`.

## Formalization Notes

* Supports the Theorem 4.7(b) counterexample in `LandscapeErrata.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_08431

/-! ### 1. Counterexample System and Stability Radius Clamp -/

private def leE0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
private lemma leE0_norm : ‖leE0‖ = 1 := by simp [leE0]
private lemma leE0_apply : leE0 0 = 1 := by simp [leE0]

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| :=
  (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg _)).mp (by simp [EuclideanSpace.norm_sq_eq])

/-- Counterexample state matrix `A = (3 / 4) I₁`. -/
def leA : Matrix (Fin 1) (Fin 1) ℝ := (3 / 4 : ℝ) • 1

/-- Counterexample input matrix `B = (1 / 2) I₁`. -/
def leB : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1

/-- Counterexample nonlinearity matrix `C = 20 I₁`. -/
def leC : Matrix (Fin 1) (Fin 1) ℝ := (20 : ℝ) • 1

/-- Counterexample state cost matrix `Q = (11 / 20) I₁`. -/
def leQ : Matrix (Fin 1) (Fin 1) ℝ := (11 / 20 : ℝ) • 1

/-- Counterexample control cost matrix `R = I₁`. -/
def leR : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Definitional expansion of `leA`. -/
theorem leA_def : leA = (3 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Definitional expansion of `leB`. -/
theorem leB_def : leB = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Definitional expansion of `leC`. -/
theorem leC_def : leC = (20 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Definitional expansion of `leQ`. -/
theorem leQ_def : leQ = (11 / 20 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Definitional expansion of `leR`. -/
theorem leR_def : leR = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

private lemma fin1_eq_smul {M : Matrix (Fin 1) (Fin 1) ℝ} {r : ℝ} (h : M 0 0 = r) :
    M = r • 1 := by
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simpa using h

private lemma smul_one_fin1_pow (r : ℝ) (k : ℕ) :
    (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ k = r ^ k • 1 := by
  induction k with
  | zero => simp
  | succ _ ih => rw [pow_succ, ih, smul_mul_smul_comm, mul_one, pow_succ]

private lemma spectralNorm_smul_one_fin1 (r : ℝ) :
    Matrix.spectralNorm (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = |r| := by
  refine le_antisymm ((Matrix.spectralNorm_le_iff (abs_nonneg r)).mpr fun x ↦ ?_) ?_
  · rw [show (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin x = r • x by ext i; simp,
      norm_smul, Real.norm_eq_abs]
  · have h := Matrix.norm_toEuclideanLin_le_spectralNorm (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)) leE0
    rw [show (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin leE0 = r • leE0 by ext i; simp,
      norm_smul, Real.norm_eq_abs, leE0_norm] at h; simpa using h

/-- Controllability of `(leA, leB)`. -/
theorem leInitAssump : InitAssump leA leB := by
  rw [initAssump_iff, Matrix.isControllable_iff_forall_exists_control_zero]
  refine fun x ↦ ⟨1, fun _ ↦ (2 : ℝ) • x, ?_⟩
  rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero]
  ext i; rw [Fin.eq_zero i]; simp [leB, Matrix.mulVec, dotProduct]

/-- Cost assumption for `(leB, leQ, leR)` with `σ = 1`. -/
theorem leCostAssump : CostAssump leB leQ leR 1 := by
  rw [costAssump_iff]
  have hpsd_eq : leR + leBᵀ * leQ * leB - (1 : ℝ) • 1 = (11 / 80 : ℝ) • 1 :=
    fin1_eq_smul (by simp [leR, leB, leQ]; norm_num)
  refine ⟨zero_lt_one, Matrix.PosDef.one.smul (by norm_num), Matrix.PosDef.one,
    by rw [leQ, spectralNorm_smul_one_fin1]; norm_num,
    by rw [leR, ← one_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ), spectralNorm_smul_one_fin1]
       norm_num,
    hpsd_eq ▸ (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 11 / 80)).posSemidef⟩

private lemma leHess_inv_eq : (Matrix.lqrControlHessian leB leR 1)⁻¹ = (4 / 5 : ℝ) • 1 :=
  Matrix.inv_eq_right_inv (by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [Matrix.lqrControlHessian_def, leB, leR]; norm_num)

private lemma leDareP_eq_one : dareP leA leB leQ leR = 1 := by
  have hQ : leQ.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hctrl := initAssump_iff.mp leInitAssump
  refine (existsUnique_isStabilizingDARE_of_posDef leA leB hQ Matrix.PosDef.one hctrl).unique
    (dareP_isStabilizingDARE leA leB hQ Matrix.PosDef.one hctrl).1 ?_
  rw [Matrix.isStabilizingDARE_iff]
  refine ⟨Matrix.PosSemidef.one, by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [leA, leB, leQ]; norm_num, ?_⟩
  rw [fin1_eq_smul (M := leA - leB * Matrix.lqrGain leA leB 1 1) (r := 3 / 5)
      (by simp [Matrix.lqrGain_def, leA, leB]; norm_num),
    Matrix.isSchurStable_iff_exists_mulVec_norm_bound]
  refine ⟨1, zero_lt_one, 3 / 5, ⟨by norm_num, by norm_num⟩, fun k x ↦ ?_⟩
  rw [smul_one_fin1_pow, Matrix.smul_mulVec, Matrix.one_mulVec, one_mul,
    show WithLp.toLp 2 ((3 / 5 : ℝ) ^ k • x) = (3 / 5 : ℝ) ^ k • WithLp.toLp 2 x from rfl,
    norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) k)]

/-- Exact linear initializer gain `K₁^{lin} = (3 / 10) I₁`. -/
theorem leLinK1_eq : linK1 leA leB leQ leR = (3 / 10 : ℝ) • 1 := by
  rw [linK1_def, leDareP_eq_one, Matrix.lqrGain_def, leHess_inv_eq]
  exact fin1_eq_smul (by simp [leA, leB]; norm_num)

/-- Exact nonlinear initializer gain `K₂^{lin} = 8 I₁`. -/
theorem leLinK2_eq : linK2 leA leB leC leQ leR = (8 : ℝ) • 1 := by
  rw [linK2_def, leDareP_eq_one, leHess_inv_eq]; exact fin1_eq_smul (by simp [leB, leC]; norm_num)

/-- Exact full initializer `linK = [(3 / 10) I₁, 8 I₁]`. -/
theorem leLinK_eq :
    linK leA leB leC leQ leR = Matrix.fromCols ((3 / 10 : ℝ) • 1) ((8 : ℝ) • 1) := by
  rw [linK_def, leLinK1_eq, leLinK2_eq]

/-- Exact norm bound `Gamma leA leB leC leQ leR = 20`. -/
theorem leGamma_eq : Gamma leA leB leC leQ leR = 20 := by
  have hK : ‖linK leA leB leC leQ leR‖ ≤ 20 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
    rw [frobenius_norm_sq_eq_k1_add_k2, k1_linK, k2_linK, leLinK1_eq, leLinK2_eq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
    simp; norm_num
  rw [gamma_def, leA, leB, leC, spectralNorm_smul_one_fin1, spectralNorm_smul_one_fin1,
    spectralNorm_smul_one_fin1]
  exact le_antisymm
    (max_le (max_le (max_le (max_le (by norm_num) (by norm_num)) (by norm_num)) hK)
      (by norm_num))
    ((by norm_num : (20 : ℝ) ≤ |(20 : ℝ)|).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))

/-- Initial stability membership `linK ∈ Omega 1 (3 / 5) 16`. -/
theorem leLinK_mem_omega : linK leA leB leC leQ leR ∈ Omega leA leB leC 1 (3 / 5) 16 := by
  rw [mem_omega_iff, k1_linK, k2_linK, leLinK1_eq, leLinK2_eq,
    fin1_eq_smul (M := leA - leB * ((3 / 10 : ℝ) • 1)) (r := 3 / 5)
      (by simp [leA, leB]; norm_num),
    fin1_eq_smul (M := leC - leB * ((8 : ℝ) • 1)) (r := 16) (by simp [leC, leB]; norm_num)]
  refine ⟨fun t _ ↦ ?_, by rw [spectralNorm_smul_one_fin1]; norm_num⟩
  rw [smul_one_fin1_pow, spectralNorm_smul_one_fin1, abs_of_nonneg (pow_nonneg (by norm_num) t),
    one_mul]

/-- Small nonlinearity amplitude `10⁻⁶`. -/
def leAlpha : ℝ := 1 / 1000000

/-- Exact numerical value of `leAlpha`. -/
theorem leAlpha_eq : leAlpha = 1 / 1000000 := by rfl

/-- Positivity of `leAlpha`. -/
theorem leAlpha_pos : 0 < leAlpha := by norm_num [leAlpha]

/-- Scaled cosine feature map `φ(x) = leAlpha * D₀ * (1 - cos(x₀ / D₀)) e₀`. -/
def lePhi (D₀ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (leAlpha * D₀ * (1 - Real.cos (x 0 / D₀))) • leE0

/-- Symmetric two-point initial distribution `(1 / 2) (δ_{D₀ e₀} + δ_{-D₀ e₀})`. -/
def leMu0 (D₀ : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (D₀ • leE0) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-(D₀ • leE0))

/-- Feature assumption for `lePhi D₀` with constants `(leAlpha, leAlpha / D₀)`. -/
theorem leFeatureAssump {D₀ : ℝ} (hD₀ : 0 < D₀) :
    FeatureAssump (lePhi D₀) leAlpha (leAlpha / D₀) := by
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfderiv (x : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt (lePhi D₀) (((leAlpha * Real.sin (x 0 / D₀)) • proj₀).smulRight leE0) x := by
    have hdiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 / D₀) (D₀⁻¹ • proj₀) x :=
      (show (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 / D₀) = ⇑(D₀⁻¹ • proj₀) by
        ext y; simp [proj₀, div_eq_inv_mul]) ▸ (D₀⁻¹ • proj₀).hasFDerivAt
    have htrig : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin (x 0 / D₀)) (x 0 / D₀) := by
      simpa using (Real.hasDerivAt_cos (x 0 / D₀)).const_sub 1
    refine (((htrig.comp_hasFDerivAt x hdiv).const_mul (leAlpha * D₀)).smul_const leE0
      ).congr_fderiv ?_
    ext v i; simp [proj₀, leE0]; field_simp [hD₀.ne']
  rw [featureAssump_iff]
  refine ⟨leAlpha_pos, div_pos leAlpha_pos hD₀, fun x ↦ (hfderiv x).differentiableAt,
    by ext i; simp [lePhi], fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [lePhi, lePhi, ← sub_smul, norm_smul, Real.norm_eq_abs, leE0_norm, mul_one,
      show leAlpha * D₀ * (1 - Real.cos (x 0 / D₀)) - leAlpha * D₀ * (1 - Real.cos (y 0 / D₀)) =
        leAlpha * D₀ * (Real.cos (y 0 / D₀) - Real.cos (x 0 / D₀)) by ring, abs_mul, abs_mul,
      abs_of_nonneg leAlpha_pos.le, abs_of_nonneg hD₀.le, norm_fin1_eq_abs, PiLp.sub_apply]
    exact (mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le (y 0 / D₀) (x 0 / D₀)).trans_eq
      (by rw [abs_sub_comm, ← sub_div, abs_div, abs_of_nonneg hD₀.le]))
      (mul_nonneg leAlpha_pos.le hD₀.le)).trans_eq (by field_simp [hD₀.ne'])
  · rw [(hfderiv x).fderiv, (hfderiv y).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (div_nonneg leAlpha_pos.le hD₀.le) (norm_nonneg _)) fun v ↦ ?_
    rw [show (((leAlpha * Real.sin (x 0 / D₀)) • proj₀).smulRight leE0 -
        ((leAlpha * Real.sin (y 0 / D₀)) • proj₀).smulRight leE0) v =
        (leAlpha * (Real.sin (x 0 / D₀) - Real.sin (y 0 / D₀)) * v 0) • leE0 by
          ext i; simp [proj₀]; ring,
      norm_smul, Real.norm_eq_abs, leE0_norm, mul_one, abs_mul, abs_mul,
      abs_of_nonneg leAlpha_pos.le, norm_fin1_eq_abs (x - y), norm_fin1_eq_abs v, PiLp.sub_apply]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((Real.abs_sin_sub_sin_le (x 0 / D₀) (y 0 / D₀)).trans_eq
        (by rw [← sub_div, abs_div, abs_of_nonneg hD₀.le])) leAlpha_pos.le)
      (abs_nonneg _)).trans_eq (by ring)

/-- Strict inequality `cos 1 < 1`. -/
theorem ceCos_one_lt : Real.cos 1 < 1 := by
  have h := Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  nlinarith [Real.sin_sq_add_cos_sq 1, sq_pos_of_pos h]

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private lemma le_continuous_vecMulVec {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      Matrix.vecMulVec p.1.ofLp p.2.ofLp) :=
  continuous_matrix fun i j ↦
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) j).comp continuous_snd)

end

/-- Initial distribution assumption for `leMu0 D₀` and `lePhi D₀`. -/
theorem leInitDistrAssump {D₀ : ℝ} (hD₀ : 0 < D₀) :
    InitDistrAssump (leMu0 D₀) (lePhi D₀) D₀ ((leAlpha * (1 - Real.cos 1) * D₀) ^ 2) := by
  let k_cos : ℝ := 1 - Real.cos 1; let σ_x : ℝ := (leAlpha * k_cos * D₀) ^ 2
  have hk_cos_pos : 0 < k_cos := sub_pos.mpr ceCos_one_lt
  have hk_cos_le : k_cos ≤ 2 := by linarith [Real.neg_one_le_cos 1]
  have hprob : IsProbabilityMeasure (leMu0 D₀) :=
    ⟨by rw [leMu0, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul,
      mul_one, ← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  have hae_bd : ∀ᵐ x ∂leMu0 D₀, ‖x‖ ≤ D₀ := by
    have hn1 : ‖D₀ • leE0‖ = D₀ := by
      rw [norm_smul, Real.norm_of_nonneg hD₀.le, leE0_norm, mul_one]
    have hms : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | ¬‖x‖ ≤ D₀} :=
      (measurableSet_le continuous_norm.measurable measurable_const).compl
    rw [ae_iff, leMu0, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hms,
      Measure.dirac_apply' _ hms, Set.indicator_of_notMem (by simp [hn1]),
      Set.indicator_of_notMem (by simp [norm_neg, hn1])]; simp
  let M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    fun x ↦ Matrix.vecMulVec (psi (lePhi D₀) x).ofLp (psi (lePhi D₀) x).ofLp
  have hM_sm : StronglyMeasurable M := (le_continuous_vecMulVec.comp
    ((continuous_psi (leFeatureAssump hD₀).continuous).prodMk
      (continuous_psi (leFeatureAssump hD₀).continuous))).stronglyMeasurable
  have hM_eq : popPsiSecondMoment (leMu0 D₀) (lePhi D₀) =
      (1 / 2 : ℝ) • (M (D₀ • leE0) + M (-(D₀ • leE0))) := by
    have hc_ne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
    rw [popPsiSecondMoment_def, leMu0, integral_add_measure
        ((integrable_dirac (by simp)).smul_measure hc_ne)
        ((integrable_dirac (by simp)).smul_measure hc_ne), integral_smul_measure,
      integral_smul_measure, integral_dirac' M (D₀ • leE0) hM_sm,
      integral_dirac' M (-(D₀ • leE0)) hM_sm, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_add]
    norm_num [one_div]
  have hHerm : (popPsiSecondMoment (leMu0 D₀) (lePhi D₀) -
      σ_x • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext r s
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      hM_eq, M, Matrix.add_apply, Matrix.vecMulVec_apply, eq_comm]; ring
  have hpsd : (popPsiSecondMoment (leMu0 D₀) (lePhi D₀) -
      σ_x • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨hHerm, fun v ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, reduceCtorEq, ite_false,
      ite_true, mul_one, mul_zero, sub_zero, hM_eq, M, Matrix.add_apply, Matrix.vecMulVec_apply,
      psi_inl, psi_inr, lePhi, PiLp.smul_apply, PiLp.neg_apply, leE0_apply, neg_div,
      div_self hD₀.ne', Real.cos_neg]
    have hσ_le : σ_x ≤ D₀ ^ 2 := by
      have hαk : leAlpha * k_cos ≤ 1 := by norm_num [leAlpha]; nlinarith
      have hsq : (leAlpha * k_cos) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg leAlpha_pos.le hk_cos_pos.le]
      dsimp [σ_x]; rw [mul_pow]; nlinarith [sq_nonneg D₀]
    exact (mul_nonneg (sub_nonneg.mpr hσ_le) (sq_nonneg (v (Sum.inl 0)))).trans_eq
      (by dsimp [σ_x, k_cos]; ring)
  exact initDistrAssump_iff.mpr ⟨hprob, hD₀,
    sq_pos_of_pos (mul_pos (mul_pos leAlpha_pos hk_cos_pos) hD₀), hae_bd, hpsd⟩

/-- Any radius `δ > 0` satisfying `Lambda (linK leA leB leC leQ leR) δ ⊆ Omega 2 (4 / 5) 32` is
clamped by `δ ≤ 2 / 5`. -/
theorem le_delta_le_two_fifths {δ : ℝ} (hδ : 0 < δ)
    (hsub : Lambda (linK leA leB leC leQ leR) δ ⊆ Omega leA leB leC 2 (4 / 5) 32) :
    δ ≤ 2 / 5 := by
  by_contra hgt; push Not at hgt
  let K : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromCols ((3 / 10 - δ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((8 : ℝ) • 1)
  have hK_lam : K ∈ Lambda (linK leA leB leC leQ leR) δ := by
    rw [mem_lambda_iff, leLinK_eq]
    have hsq : ‖K - Matrix.fromCols ((3 / 10 : ℝ) • 1) ((8 : ℝ) • 1)‖ ^ 2 = δ ^ 2 := by
      rw [show K - Matrix.fromCols ((3 / 10 : ℝ) • 1) ((8 : ℝ) • 1) =
          Matrix.fromCols ((-δ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 by
          ext i s; cases s <;> simp [K]; ring, frobenius_norm_sq_eq_k1_add_k2]
      simp only [k1_fromCols, k2_fromCols, norm_zero, zero_pow two_ne_zero, add_zero]
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp; ring
    exact (sq_le_sq₀ (norm_nonneg _) hδ.le).mp hsq.le
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt
    (by linarith : 1 < (5 / 4 : ℝ) * (3 / 5 + δ / 2))).eventually_gt_atTop 2)
  have hsn := (mem_omega_iff.mp (hsub hK_lam)).1 (max t 1) (le_max_right t 1)
  rw [fin1_eq_smul (M := leA - leB * k1 K) (r := 3 / 5 + δ / 2) (by simp [K, leA, leB]; ring),
    smul_one_fin1_pow, spectralNorm_smul_one_fin1,
    abs_of_nonneg (pow_nonneg (by linarith) _)] at hsn
  have hpow : 2 * (4 / 5 : ℝ) ^ max t 1 < (3 / 5 + δ / 2) ^ max t 1 :=
    (mul_lt_mul_of_pos_right (ht _ (le_max_left t 1)) (pow_pos (by norm_num) _)).trans_eq
      (by rw [← mul_pow]; congr 1; ring)
  linarith

/-- Comparator policy `K_better = [(3 / 10) I₁, 14 I₁]` strictly inside `Omega 2 (4 / 5) 32`. -/
def leKBetter : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromCols ((3 / 10 : ℝ) • 1) ((14 : ℝ) • 1)

/-- Definitional expansion of `leKBetter`. -/
theorem leKBetter_def :
    leKBetter = Matrix.fromCols ((3 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((14 : ℝ) • 1) := by
  rfl

/-- Stability membership `leKBetter ∈ Omega 2 (4 / 5) 32`. -/
theorem leKBetter_mem_omega : leKBetter ∈ Omega leA leB leC 2 (4 / 5) 32 := by
  rw [mem_omega_iff,
    fin1_eq_smul (M := leA - leB * k1 leKBetter) (r := 3 / 5)
      (by simp [leKBetter, leA, leB]; norm_num),
    fin1_eq_smul (M := leC - leB * k2 leKBetter) (r := 13)
      (by simp [leKBetter, leC, leB]; norm_num)]
  refine ⟨fun t _ ↦ ?_, by rw [spectralNorm_smul_one_fin1]; norm_num⟩
  rw [smul_one_fin1_pow, spectralNorm_smul_one_fin1, abs_of_nonneg (pow_nonneg (by norm_num) t)]
  linarith [pow_le_pow_left₀ (by norm_num) (by norm_num : (3 / 5 : ℝ) ≤ 4 / 5) t,
    pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) t]

/-! ### 2. 1D Trajectory Scaling, Stein Telescoping, and Symmetric Decomposition -/

private lemma pow_sq_eq (r : ℝ) (t : ℕ) : (r ^ t) ^ 2 = (r ^ 2) ^ t := by
  rw [← pow_mul, mul_comm t 2, pow_mul]

/-- Cosine residual `1 - cos z`. -/
def phi0 (z : ℝ) : ℝ := 1 - Real.cos z

/-- Definitional expansion of `phi0`. -/
theorem phi0_def (z : ℝ) : phi0 z = 1 - Real.cos z := by rfl

/-- Nonnegativity of `phi0`. -/
theorem phi0_nonneg (z : ℝ) : 0 ≤ phi0 z := by dsimp [phi0]; linarith [Real.cos_le_one z]

/-- Quadratic upper bound `phi0 z ≤ z^2 / 2`. -/
theorem phi0_le_sq_div_two (z : ℝ) : phi0 z ≤ z ^ 2 / 2 := by
  dsimp [phi0]; linarith [Real.one_sub_sq_div_two_le_cos (x := z)]

/-- Absolute quadratic upper bound `|phi0 z| ≤ z^2 / 2`. -/
theorem abs_phi0_le_sq_div_two (z : ℝ) : |phi0 z| ≤ z ^ 2 / 2 :=
  (abs_of_nonneg (phi0_nonneg z)).symm ▸ phi0_le_sq_div_two z

/-- Quartic lower bound `z^2 / 2 - z^4 / 24 ≤ phi0 z` for `0 ≤ z ≤ 2`. -/
theorem phi0_ge_sq_div_two_sub_fourth {z : ℝ} (hz0 : 0 ≤ z) (hz2 : z ≤ 2) :
    z ^ 2 / 2 - z ^ 4 / 24 ≤ phi0 z := by
  have hhalf : phi0 z = 2 * Real.sin (z / 2) ^ 2 := by
    have h := Real.sin_sq_eq_half_sub (z / 2); rw [show 2 * (z / 2) = z by ring] at h
    dsimp [phi0]; linarith
  have hsin := Real.sin_ge_sub_cube (by linarith : 0 ≤ z / 2)
  rw [show (z / 2) ^ 3 / 6 = z ^ 3 / 48 by ring] at hsin
  have h1 : z ^ 2 ≤ 4 := by nlinarith
  have h2 : 0 ≤ z / 2 - z ^ 3 / 48 := by nlinarith
  rw [hhalf]; nlinarith [sq_le_sq' (by linarith) hsin, sq_nonneg (z ^ 3)]

/-- Scalar 1D closed-loop trajectory `z_{t+1} = a_cl z_t + c_cl a (1 - cos z_t)`. -/
def scTraj (a_cl c_cl a z₀ : ℝ) : ℕ → ℝ
  | 0 => z₀
  | t + 1 => a_cl * scTraj a_cl c_cl a z₀ t + c_cl * a * phi0 (scTraj a_cl c_cl a z₀ t)

/-- Initial step of `scTraj`. -/
theorem scTraj_zero (a_cl c_cl a z₀ : ℝ) : scTraj a_cl c_cl a z₀ 0 = z₀ := by rfl

/-- Recursive step of `scTraj`. -/
theorem scTraj_succ (a_cl c_cl a z₀ : ℝ) (t : ℕ) :
    scTraj a_cl c_cl a z₀ (t + 1) =
      a_cl * scTraj a_cl c_cl a z₀ t + c_cl * a * phi0 (scTraj a_cl c_cl a z₀ t) := by rfl

private lemma scTraj_abs_le_geom {a_cl c_cl a z₀ ρ₀ ρ : ℝ}
    (ha_cl : |a_cl| ≤ ρ₀) (hc_cl : |c_cl| ≤ 17) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 1000)
    (hz₀ : |z₀| ≤ 1) (hρ : ρ₀ + 17 / 2000 ≤ ρ) (hρ1 : ρ ≤ 1) (t : ℕ) :
    |scTraj a_cl c_cl a z₀ t| ≤ ρ ^ t := by
  have hρ0 : 0 ≤ ρ := (add_nonneg ((abs_nonneg _).trans ha_cl) (by norm_num)).trans hρ
  induction t with
  | zero => simpa [scTraj_zero] using hz₀
  | succ t ih =>
    set z := scTraj a_cl c_cl a z₀ t
    have hzt1 : |z| ≤ 1 := ih.trans (pow_le_one₀ hρ0 hρ1)
    have hphi : |phi0 z| ≤ ρ ^ t / 2 :=
      (abs_phi0_le_sq_div_two _).trans (by rw [← sq_abs]; nlinarith [abs_nonneg z])
    rw [scTraj_succ]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha0, pow_succ']
    have h1 := mul_le_mul ha_cl ih (abs_nonneg _) ((abs_nonneg _).trans ha_cl)
    have h2 := mul_le_mul (mul_le_mul hc_cl ha1 ha0 (by norm_num)) hphi
      (abs_nonneg _) (by norm_num)
    nlinarith [pow_nonneg hρ0 t]

/-- Geometric bound `|scTraj a_cl c_cl leAlpha z₀ t| ≤ (7 / 10)^t`. -/
theorem scTraj_abs_le {a_cl c_cl z₀ : ℝ} (ha_cl : |a_cl| ≤ 2 / 3) (hc_cl : |c_cl| ≤ 17)
    (hz₀ : |z₀| ≤ 1) (t : ℕ) : |scTraj a_cl c_cl leAlpha z₀ t| ≤ (7 / 10 : ℝ) ^ t :=
  scTraj_abs_le_geom ha_cl hc_cl leAlpha_pos.le (by norm_num [leAlpha]) hz₀ (by norm_num)
    (by norm_num) t

/-- Sharper geometric bound `|scTraj (3 / 5) c_cl leAlpha z₀ t| ≤ (5 / 8)^t`. -/
theorem scTraj_abs_le_five_eighths {c_cl z₀ : ℝ} (hc_cl : |c_cl| ≤ 17) (hz₀ : |z₀| ≤ 1)
    (t : ℕ) : |scTraj (3 / 5) c_cl leAlpha z₀ t| ≤ (5 / 8 : ℝ) ^ t :=
  scTraj_abs_le_geom (ρ₀ := 3 / 5) (by norm_num) hc_cl leAlpha_pos.le (by norm_num [leAlpha]) hz₀
    (by norm_num) (by norm_num) t

private def scStage (k₁ k₂ a z : ℝ) : ℝ :=
  (11 / 20 + k₁ ^ 2) * z ^ 2 + 2 * k₁ * k₂ * a * z * phi0 z + k₂ ^ 2 * a ^ 2 * phi0 z ^ 2

private lemma lePhi_scale {D₀ : ℝ} (hD₀ : 0 < D₀) (z : ℝ) :
    lePhi D₀ ((D₀ * z) • leE0) = (leAlpha * D₀ * phi0 z) • leE0 := by
  rw [lePhi, show ((D₀ * z) • leE0) 0 / D₀ = z by simp [leE0_apply]; field_simp [hD₀.ne'], phi0]

private lemma traj_lePhi_eq_scTraj {D₀ : ℝ} (hD₀ : 0 < D₀)
    (K : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (z₀ : ℝ) (t : ℕ) :
    traj leA leB leC (lePhi D₀) K (z₀ • D₀ • leE0) t =
      (D₀ * scTraj (3 / 4 - K 0 (Sum.inl 0) / 2) (20 - K 0 (Sum.inr 0) / 2) leAlpha z₀ t) •
        leE0 := by
  induction t with
  | zero => simp [traj_zero, scTraj_zero, smul_smul, mul_comm]
  | succ t ih =>
    rw [traj_succ, ih, scTraj_succ, lePhi_scale hD₀]; ext i; rw [Fin.eq_zero i]
    simp only [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.sub_apply, Matrix.mul_apply, leA, leB, leC, k1_apply, k2_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.smul_apply, Matrix.one_apply, ite_true, leE0_apply, mul_one]; ring

private lemma valFun_lePhi_eq_scStage {D₀ : ℝ} (hD₀ : 0 < D₀)
    (K : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (z₀ : ℝ) :
    valFun leA leB leC leQ leR (lePhi D₀) K (z₀ • D₀ • leE0) =
      D₀ ^ 2 * ∑' t : ℕ, scStage (K 0 (Sum.inl 0)) (K 0 (Sum.inr 0)) leAlpha
        (scTraj (3 / 4 - K 0 (Sum.inl 0) / 2) (20 - K 0 (Sum.inr 0) / 2) leAlpha z₀ t) := by
  let k₁ := K 0 (Sum.inl 0); let k₂ := K 0 (Sum.inr 0)
  rw [valFun_def, ← tsum_mul_left]; refine tsum_congr fun t ↦ ?_
  rw [traj_lePhi_eq_scTraj hD₀ K z₀ t]
  let z := scTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) leAlpha z₀ t
  have hact : policyAct (lePhi D₀) K ((D₀ * z) • leE0) =
      (-(D₀ * (k₁ * z + k₂ * leAlpha * phi0 z))) • leE0 := by
    rw [policyAct_eq_neg_k1_sub_k2, lePhi_scale hD₀]; ext i; rw [Fin.eq_zero i]
    simp only [PiLp.neg_apply, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, k1_apply, k2_apply, PiLp.smul_apply, smul_eq_mul, leE0_apply, mul_one]
    dsimp [k₁, k₂, z]; ring
  rw [stageCost_def, hact, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial]
  simp only [dotProduct, Matrix.toLpLin_apply, Matrix.mulVec, Fin.sum_univ_one, Matrix.smul_apply,
    Matrix.one_apply, ite_true, leQ, leR, PiLp.smul_apply, smul_eq_mul, leE0_apply, mul_one]
  rw [scStage]; dsimp [k₁, k₂, z]; ring

/-- 1D Lyapunov coefficient `P_{k₁}`. -/
def scP₁ (k₁ : ℝ) : ℝ := (11 / 20 + k₁ ^ 2) / (1 - (3 / 4 - k₁ / 2) ^ 2)

/-- 1D residual coupling `F₁₂(k₁, k₂)`. -/
def scF₁₂ (k₁ k₂ : ℝ) : ℝ := k₁ * k₂ + scP₁ k₁ * (3 / 4 - k₁ / 2) * (20 - k₂ / 2)

/-- 1D residual quadratic weight `F₂₂(k₁, k₂)`. -/
def scF₂₂ (k₁ k₂ : ℝ) : ℝ := k₂ ^ 2 + scP₁ k₁ * (20 - k₂ / 2) ^ 2

/-- Definitional expansion of `scP₁`. -/
theorem scP₁_def (k₁ : ℝ) : scP₁ k₁ = (11 / 20 + k₁ ^ 2) / (1 - (3 / 4 - k₁ / 2) ^ 2) := by rfl

/-- Definitional expansion of `scF₁₂`. -/
theorem scF₁₂_def (k₁ k₂ : ℝ) :
    scF₁₂ k₁ k₂ = k₁ * k₂ + scP₁ k₁ * (3 / 4 - k₁ / 2) * (20 - k₂ / 2) := by rfl

/-- Definitional expansion of `scF₂₂`. -/
theorem scF₂₂_def (k₁ k₂ : ℝ) :
    scF₂₂ k₁ k₂ = k₂ ^ 2 + scP₁ k₁ * (20 - k₂ / 2) ^ 2 := by rfl

/-- Exact excess formula for `scP₁ k₁ - 1`. -/
theorem scP₁_sub_one_eq {k₁ : ℝ} (h : 1 - (3 / 4 - k₁ / 2) ^ 2 ≠ 0) :
    scP₁ k₁ - 1 = (5 / 4 : ℝ) * (k₁ - 3 / 10) ^ 2 / (1 - (3 / 4 - k₁ / 2) ^ 2) := by
  rw [scP₁, div_sub_one h]; congr 1; ring

/-- Quadratic lower bound `(5 / 4) (k₁ - 3 / 10)^2 ≤ scP₁ k₁ - 1`. -/
theorem scP₁_sub_one_ge {k₁ : ℝ} (ha : |3 / 4 - k₁ / 2| ≤ 2 / 3) :
    (5 / 4 : ℝ) * (k₁ - 3 / 10) ^ 2 ≤ scP₁ k₁ - 1 := by
  have ha2 : (3 / 4 - k₁ / 2) ^ 2 ≤ 4 / 9 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (3 / 4 - k₁ / 2)]
  have hden : 0 < 1 - (3 / 4 - k₁ / 2) ^ 2 := by linarith
  rw [scP₁_sub_one_eq hden.ne']
  exact (le_div_iff₀ hden).mpr (mul_le_of_le_one_right (by positivity)
    (by linarith [sq_nonneg (3 / 4 - k₁ / 2)]))

/-- Value `scP₁ (3 / 10) = 1`. -/
theorem scP₁_three_tenths : scP₁ (3 / 10) = 1 := by norm_num [scP₁]

/-- Exact value `scF₁₂ (3 / 10) k₂ = 12`, independent of `k₂`. -/
theorem scF₁₂_three_tenths (k₂ : ℝ) : scF₁₂ (3 / 10) k₂ = 12 := by
  rw [scF₁₂, scP₁_three_tenths]; ring

/-- Exact quadratic value `scF₂₂ (3 / 10) k₂ = 320 + (5 / 4) (k₂ - 8)^2`. -/
theorem scF₂₂_three_tenths (k₂ : ℝ) :
    scF₂₂ (3 / 10) k₂ = 320 + (5 / 4 : ℝ) * (k₂ - 8) ^ 2 := by
  rw [scF₂₂, scP₁_three_tenths]; ring

private def usTraj (a_cl c_cl a : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | t + 1 => let p := usTraj a_cl c_cl a t
    (a_cl * p.1 + c_cl * a * Real.sin p.1 * Real.sin (a * p.2),
     a_cl * p.2 + c_cl * (1 - Real.cos p.1 * Real.cos (a * p.2)))

/-- Antisymmetric mode `u_t` in the symmetric decomposition `z^{±}_t = ±u_t + a s_t`. -/
def uTraj (a_cl c_cl a : ℝ) (t : ℕ) : ℝ := (usTraj a_cl c_cl a t).1

/-- Symmetric drift mode `s_t` in the symmetric decomposition `z^{±}_t = ±u_t + a s_t`. -/
def sTraj (a_cl c_cl a : ℝ) (t : ℕ) : ℝ := (usTraj a_cl c_cl a t).2

/-- Initial value `u_0 = 1`. -/
theorem uTraj_zero (a_cl c_cl a : ℝ) : uTraj a_cl c_cl a 0 = 1 := by rfl

/-- Initial value `s_0 = 0`. -/
theorem sTraj_zero (a_cl c_cl a : ℝ) : sTraj a_cl c_cl a 0 = 0 := by rfl

/-- Recursive step for `uTraj`. -/
theorem uTraj_succ (a_cl c_cl a : ℝ) (t : ℕ) :
    uTraj a_cl c_cl a (t + 1) = a_cl * uTraj a_cl c_cl a t +
      c_cl * a * Real.sin (uTraj a_cl c_cl a t) * Real.sin (a * sTraj a_cl c_cl a t) := by rfl

/-- Recursive step for `sTraj`. -/
theorem sTraj_succ (a_cl c_cl a : ℝ) (t : ℕ) :
    sTraj a_cl c_cl a (t + 1) = a_cl * sTraj a_cl c_cl a t +
      c_cl * (1 - Real.cos (uTraj a_cl c_cl a t) * Real.cos (a * sTraj a_cl c_cl a t)) := by rfl

/-- Exact symmetric/antisymmetric decomposition `z^{±}_t = ±u_t + a s_t`. -/
theorem scTraj_pos_neg_eq_usTraj (a_cl c_cl a : ℝ) (t : ℕ) :
    scTraj a_cl c_cl a 1 t = uTraj a_cl c_cl a t + a * sTraj a_cl c_cl a t ∧
      scTraj a_cl c_cl a (-1) t = -uTraj a_cl c_cl a t + a * sTraj a_cl c_cl a t := by
  induction t with
  | zero => simp [scTraj_zero, uTraj_zero, sTraj_zero]
  | succ t ih =>
    rw [scTraj_succ, scTraj_succ, ih.1, ih.2, uTraj_succ, sTraj_succ]
    set u := uTraj a_cl c_cl a t; set s := sTraj a_cl c_cl a t
    exact ⟨by dsimp [phi0]; rw [Real.cos_add u (a * s)]; ring,
      by dsimp [phi0]; rw [show -u + a * s = a * s - u by ring, Real.cos_sub]; ring⟩

/-- Scaled `O(a^2)` residual summand `resTerm k₁ k₂ a t` after symmetric cancellation. -/
def resTerm (k₁ k₂ a : ℝ) (t : ℕ) : ℝ :=
  let a_cl := 3 / 4 - k₁ / 2; let c_cl := 20 - k₂ / 2
  let u := uTraj a_cl c_cl a t; let s := sTraj a_cl c_cl a t
  2 * scF₁₂ k₁ k₂ *
      (u * Real.sin u * (Real.sin (a * s) / a) + s * (1 - Real.cos u * Real.cos (a * s))) +
    (scF₂₂ k₁ k₂ / 2) * (phi0 (u + a * s) ^ 2 + phi0 (-u + a * s) ^ 2)

/-- Definitional expansion of `resTerm`. -/
theorem resTerm_def (k₁ k₂ a : ℝ) (t : ℕ) :
    resTerm k₁ k₂ a t =
      2 * scF₁₂ k₁ k₂ *
        (uTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a t *
            Real.sin (uTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a t) *
            (Real.sin (a * sTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a t) / a) +
          sTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a t *
            (1 - Real.cos (uTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a t) *
              Real.cos (a * sTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a t))) +
      (scF₂₂ k₁ k₂ / 2) *
        (phi0 (uTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a t +
            a * sTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a t) ^ 2 +
          phi0 (-uTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a t +
            a * sTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a t) ^ 2) := by rfl

private lemma abs_mul_phi0_le_of_le {z r : ℝ} (hz : |z| ≤ r) (hr1 : r ≤ 1) :
    |z * phi0 z| ≤ r ^ 2 / 2 := by
  rw [abs_mul]
  have h := mul_le_mul (hz.trans hr1) (abs_phi0_le_sq_div_two z) (abs_nonneg _) zero_le_one
  rw [one_mul, ← sq_abs] at h; exact h.trans (by nlinarith [pow_le_pow_left₀ (abs_nonneg z) hz 2])

private lemma phi0_sq_le_of_le {z r : ℝ} (hr : 0 ≤ r) (hz : |z| ≤ r) (hr1 : r ≤ 1) :
    phi0 z ^ 2 ≤ r ^ 2 / 4 := by
  have hz2 : z ^ 2 ≤ r ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hle : phi0 z ≤ r ^ 2 / 2 := (phi0_le_sq_div_two z).trans (by linarith)
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  nlinarith [pow_le_pow_left₀ (phi0_nonneg _) hle 2]

/-- Expresses `resTerm` in terms of `z^{±}_t = scTraj _ _ a (±1) t`. -/
theorem resTerm_eq_zPos_zNeg (k₁ k₂ : ℝ) {a : ℝ} (ha0 : a ≠ 0) (t : ℕ) :
    resTerm k₁ k₂ a t =
      (scF₁₂ k₁ k₂ / a) * (scTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a 1 t *
          phi0 (scTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a 1 t) +
        scTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a (-1) t *
          phi0 (scTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a (-1) t)) +
      (scF₂₂ k₁ k₂ / 2) * (phi0 (scTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a 1 t) ^ 2 +
        phi0 (scTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a (-1) t) ^ 2) := by
  have hus := scTraj_pos_neg_eq_usTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a t
  dsimp only [resTerm]; rw [hus.1, hus.2]
  set u := uTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a t
  set s := sTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) a t
  dsimp [phi0]; rw [Real.cos_add u (a * s), show -u + a * s = a * s - u by ring, Real.cos_sub]
  field_simp [ha0]; ring

/-- Summability of `resTerm k₁ k₂ leAlpha` on the contractive region. -/
theorem summable_resTerm {k₁ k₂ : ℝ} (ha_cl : |3 / 4 - k₁ / 2| ≤ 2 / 3)
    (hc_cl : |20 - k₂ / 2| ≤ 17) : Summable (resTerm k₁ k₂ leAlpha) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num)
    (by norm_num : (49 / 100 : ℝ) < 1)).mul_left (|scF₁₂ k₁ k₂| / leAlpha + |scF₂₂ k₁ k₂| / 4))
    fun t ↦ ?_
  have h7t1 : (7 / 10 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h49 : ((7 / 10 : ℝ) ^ t) ^ 2 = (49 / 100 : ℝ) ^ t := (pow_sq_eq _ t).trans (by norm_num)
  set zP := scTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) leAlpha 1 t
  set zN := scTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) leAlpha (-1) t
  have hzP := scTraj_abs_le (z₀ := 1) ha_cl hc_cl (by norm_num) t
  have hzN := scTraj_abs_le (z₀ := -1) ha_cl hc_cl (by norm_num) t
  have hb1 : |zP * phi0 zP + zN * phi0 zN| ≤ (49 / 100 : ℝ) ^ t := by
    linarith [abs_add_le (zP * phi0 zP) (zN * phi0 zN),
      abs_mul_phi0_le_of_le hzP h7t1, abs_mul_phi0_le_of_le hzN h7t1, h49]
  have hb2 : |phi0 zP ^ 2 + phi0 zN ^ 2| ≤ (49 / 100 : ℝ) ^ t / 2 := by
    rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    linarith [phi0_sq_le_of_le (by positivity) hzP h7t1,
      phi0_sq_le_of_le (by positivity) hzN h7t1, h49]
  rw [Real.norm_eq_abs, resTerm_eq_zPos_zNeg k₁ k₂ leAlpha_pos.ne' t]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_div, abs_of_pos leAlpha_pos, abs_div, abs_two]
  nlinarith [mul_le_mul_of_nonneg_left hb1 (div_nonneg (abs_nonneg (scF₁₂ k₁ k₂)) leAlpha_pos.le),
    mul_le_mul_of_nonneg_left hb2 (div_nonneg (abs_nonneg (scF₂₂ k₁ k₂)) zero_le_two)]

private lemma summable_scStage {k₁ k₂ z₀ : ℝ} (ha_cl : |3 / 4 - k₁ / 2| ≤ 2 / 3)
    (hc_cl : |20 - k₂ / 2| ≤ 17) (hz₀ : |z₀| ≤ 1) :
    Summable (fun t : ℕ ↦
      scStage k₁ k₂ leAlpha (scTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) leAlpha z₀ t)) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num)
    (by norm_num : (49 / 100 : ℝ) < 1)).mul_left
    (11 / 20 + k₁ ^ 2 + |k₁ * k₂| * leAlpha + k₂ ^ 2 * leAlpha ^ 2 / 4)) fun t ↦ ?_
  set z := scTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) leAlpha z₀ t
  have hzt := scTraj_abs_le ha_cl hc_cl hz₀ t
  have h7t1 : (7 / 10 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h49 : ((7 / 10 : ℝ) ^ t) ^ 2 = (49 / 100 : ℝ) ^ t := (pow_sq_eq _ t).trans (by norm_num)
  have hsq : z ^ 2 ≤ (49 / 100 : ℝ) ^ t := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hzt 2).trans_eq h49
  have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 11 / 20 + k₁ ^ 2)
  have h2 := mul_le_mul_of_nonneg_left (show |z * phi0 z| ≤ (49 / 100 : ℝ) ^ t / 2 by
    linarith [abs_mul_phi0_le_of_le hzt h7t1, h49])
    (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg (k₁ * k₂))) leAlpha_pos.le)
  have h3 := mul_le_mul_of_nonneg_left (show phi0 z ^ 2 ≤ (49 / 100 : ℝ) ^ t / 4 by
    linarith [phi0_sq_le_of_le (by positivity) hzt h7t1, h49])
    (mul_nonneg (sq_nonneg k₂) (sq_nonneg leAlpha))
  rw [Real.norm_eq_abs]; change |scStage k₁ k₂ leAlpha z| ≤ _
  rw [scStage, show 2 * k₁ * k₂ * leAlpha * z * phi0 z =
    2 * (k₁ * k₂) * leAlpha * (z * phi0 z) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 11 / 20 + k₁ ^ 2), abs_of_nonneg (sq_nonneg z),
    abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos leAlpha_pos,
    abs_of_nonneg (by positivity : 0 ≤ k₂ ^ 2 * leAlpha ^ 2 * phi0 z ^ 2)]
  linarith only [h1, h2, h3]

/-- Exact Stein-telescoping cost decomposition on `leMu0 D₀`:
`costFun = D₀^2 * (scP₁ k₁ + leAlpha^2 * ∑' t, resTerm k₁ k₂ leAlpha t)`. -/
theorem costFun_leMu0_eq {D₀ : ℝ} (hD₀ : 0 < D₀) (K : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (ha_cl : |3 / 4 - K 0 (Sum.inl 0) / 2| ≤ 2 / 3)
    (hc_cl : |20 - K 0 (Sum.inr 0) / 2| ≤ 17) :
    costFun (leMu0 D₀) leA leB leC leQ leR (lePhi D₀) K =
      D₀ ^ 2 * (scP₁ (K 0 (Sum.inl 0)) +
        leAlpha ^ 2 * ∑' t : ℕ, resTerm (K 0 (Sum.inl 0)) (K 0 (Sum.inr 0)) leAlpha t) := by
  let k₁ := K 0 (Sum.inl 0); let k₂ := K 0 (Sum.inr 0)
  let a_cl := 3 / 4 - k₁ / 2; let c_cl := 20 - k₂ / 2
  let zPos := scTraj a_cl c_cl leAlpha 1; let zNeg := scTraj a_cl c_cl leAlpha (-1)
  have hcost_avg : costFun (leMu0 D₀) leA leB leC leQ leR (lePhi D₀) K = (1 / 2 : ℝ) *
      (valFun leA leB leC leQ leR (lePhi D₀) K (D₀ • leE0) +
        valFun leA leB leC leQ leR (lePhi D₀) K (-(D₀ • leE0))) := by
    have hc_ne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
    rw [costFun_def, leMu0, integral_add_measure ((integrable_dirac (by simp)).smul_measure hc_ne)
        ((integrable_dirac (by simp)).smul_measure hc_ne), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul]; norm_num [one_div]; ring
  have hval_p : valFun leA leB leC leQ leR (lePhi D₀) K (D₀ • leE0) =
      D₀ ^ 2 * ∑' t : ℕ, scStage k₁ k₂ leAlpha (zPos t) :=
    one_smul ℝ (D₀ • leE0) ▸ valFun_lePhi_eq_scStage hD₀ K 1
  have hval_m : valFun leA leB leC leQ leR (lePhi D₀) K (-(D₀ • leE0)) =
      D₀ ^ 2 * ∑' t : ℕ, scStage k₁ k₂ leAlpha (zNeg t) :=
    neg_one_smul ℝ (D₀ • leE0) ▸ valFun_lePhi_eq_scStage hD₀ K (-1)
  have hsumP := summable_scStage ha_cl hc_cl (z₀ := 1) (by norm_num)
  have hsumN := summable_scStage ha_cl hc_cl (z₀ := -1) (by norm_num)
  let avg : ℕ → ℝ := fun t ↦ (scStage k₁ k₂ leAlpha (zPos t) + scStage k₁ k₂ leAlpha (zNeg t)) / 2
  let Vsq : ℕ → ℝ := fun t ↦ scP₁ k₁ * (zPos t ^ 2 + zNeg t ^ 2) / 2
  have hP1 : (1 - a_cl ^ 2) * scP₁ k₁ = 11 / 20 + k₁ ^ 2 := by
    have ha2 : a_cl ^ 2 ≤ 4 / 9 := by rw [← sq_abs]; nlinarith [abs_nonneg a_cl]
    exact mul_div_cancel₀ _ (by linarith)
  have hstein : ∀ z₀ t, scStage k₁ k₂ leAlpha (scTraj a_cl c_cl leAlpha z₀ t) =
      (scP₁ k₁ * scTraj a_cl c_cl leAlpha z₀ t ^ 2 -
        scP₁ k₁ * scTraj a_cl c_cl leAlpha z₀ (t + 1) ^ 2) +
      (2 * scF₁₂ k₁ k₂ * leAlpha * scTraj a_cl c_cl leAlpha z₀ t *
        phi0 (scTraj a_cl c_cl leAlpha z₀ t) +
        scF₂₂ k₁ k₂ * leAlpha ^ 2 * phi0 (scTraj a_cl c_cl leAlpha z₀ t) ^ 2) := fun z₀ t ↦ by
    rw [scTraj_succ]; dsimp [scStage, scF₁₂, scF₂₂]
    linear_combination -(scTraj a_cl c_cl leAlpha z₀ t ^ 2) * hP1
  have havg_step : ∀ t : ℕ, avg t =
      (Vsq t - Vsq (t + 1)) + leAlpha ^ 2 * resTerm k₁ k₂ leAlpha t := fun t ↦ by
    dsimp only [avg, Vsq, zPos, zNeg]; rw [hstein 1 t, hstein (-1) t]
    dsimp only [a_cl, c_cl]; rw [resTerm_eq_zPos_zNeg k₁ k₂ leAlpha_pos.ne' t]
    generalize scTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) leAlpha 1 t = zp
    generalize scTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) leAlpha (-1) t = zn
    generalize scTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) leAlpha 1 (t + 1) = zp1
    generalize scTraj (3 / 4 - k₁ / 2) (20 - k₂ / 2) leAlpha (-1) (t + 1) = zn1
    field_simp [leAlpha_pos.ne']; ring
  have htel : ∀ N : ℕ, ∑ t ∈ Finset.range N, avg t =
      scP₁ k₁ - Vsq N + leAlpha ^ 2 * ∑ t ∈ Finset.range N, resTerm k₁ k₂ leAlpha t := fun N ↦ by
    simp_rw [havg_step, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub' Vsq N]
    rw [show Vsq 0 = scP₁ k₁ by dsimp [Vsq, zPos, zNeg]; rw [scTraj_zero, scTraj_zero]; ring]
  have hlim_V : Tendsto Vsq atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) (by simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (49 / 100 : ℝ) < 1)).const_mul |scP₁ k₁|)
    have hsq : ∀ z₀, |z₀| ≤ 1 → scTraj a_cl c_cl leAlpha z₀ N ^ 2 ≤ (49 / 100 : ℝ) ^ N :=
      fun z₀ hz₀ ↦ by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _)
        (scTraj_abs_le ha_cl hc_cl hz₀ N) 2).trans_eq ((pow_sq_eq _ N).trans (by norm_num))
    rw [Real.norm_eq_abs]; dsimp [Vsq]
    rw [abs_div, abs_mul, abs_two, abs_of_nonneg (add_nonneg (sq_nonneg (zPos N)) (sq_nonneg _))]
    nlinarith [add_le_add (hsq 1 (by norm_num)) (hsq (-1) (by norm_num)), abs_nonneg (scP₁ k₁)]
  have havg_eq := tendsto_nhds_unique ((hsumP.add hsumN).div_const 2).hasSum.tendsto_sum_nat
    (show Tendsto (fun N ↦ ∑ t ∈ Finset.range N, avg t) atTop
        (𝓝 (scP₁ k₁ + leAlpha ^ 2 * ∑' t : ℕ, resTerm k₁ k₂ leAlpha t)) by
      rw [funext htel]; simpa only [sub_zero] using (tendsto_const_nhds.sub hlim_V).add
        (tendsto_const_nhds.mul (summable_resTerm ha_cl hc_cl).hasSum.tendsto_sum_nat))
  have htsum_avg :
      (∑' t, scStage k₁ k₂ leAlpha (zPos t) + ∑' t, scStage k₁ k₂ leAlpha (zNeg t)) / 2 =
        ∑' t, avg t := by rw [← hsumP.tsum_add hsumN, ← tsum_div_const]
  rw [hcost_avg, hval_p, hval_m]; linear_combination D₀ ^ 2 * htsum_avg + D₀ ^ 2 * havg_eq

end Papers.arxiv_2303_08431

end
end
