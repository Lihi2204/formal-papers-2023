module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Lee, Yun-Feng Lo, Jen-Ming Wu,
   Min-Hsiu Hsieh, "Characterizing First Arrival Position Channels: Noise Distribution and
   Capacity Analysis", arXiv:2306.08353 (v3), https://arxiv.org/abs/2306.08353. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2306_08353.CharacteristicFunction

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# VDFAP Moments, CF Derivatives, and Weak Stability (`arXiv:2306.08353v3`, Section IV-B & IV-C)

This module formalizes Sections IV-B and IV-C (`section4.tex`, lines 106–510) of Lee, Lo, Wu, and
Hsieh (`arXiv:2306.08353v3`) under standard Lean axioms:

- Finite `Lᵖ` moments of all finite orders (`memLp_id_vdfapMeasure`,
  `hasFiniteSecondMoment_vdfapPDF`), explicit gradient and Hessian of `vdfapCFReal`, characteristic
  function derivative formulas for mean and correlation matrix, closed-form first and second
  moments (`integral_id_vdfapMeasure`, `densityFirstMoment_vdfapPDF`, `corrMatrix_vdfapMeasure`,
  `integral_norm_sq_vdfapMeasure`, `densitySecondMoment_vdfapPDF`), and pairwise uncorrelatedness
  versus statistical non-independence of distinct coordinates,
- Positive scaling law, parameter identifiability, failure of classical affine stability, and
  additive weak stability under common normalized drift (`vdfapMeasure_conv`,
  `indepFun_add_vdfapMeasure`, weak-stability Lemma).

## Main declarations

- `Papers.arxiv_2306_08353.memLp_id_vdfapMeasure`,
  `Papers.arxiv_2306_08353.hasFiniteSecondMoment_vdfapPDF`
- `Papers.arxiv_2306_08353.gradient_vdfapCFReal`,
  `Papers.arxiv_2306_08353.euclideanHessianMatrix_vdfapCFReal`,
  `Papers.arxiv_2306_08353.inner_integral_eq_neg_I_mul_fderiv_charFun_zero`,
  `Papers.arxiv_2306_08353.coord_mul_integral_eq_neg_iteratedFDeriv_charFun_zero`
- `Papers.arxiv_2306_08353.integral_id_vdfapMeasure`,
  `Papers.arxiv_2306_08353.densityFirstMoment_vdfapPDF`,
  `Papers.arxiv_2306_08353.corrMatrix_vdfapMeasure`,
  `Papers.arxiv_2306_08353.integral_norm_sq_vdfapMeasure`,
  `Papers.arxiv_2306_08353.densitySecondMoment_vdfapPDF`,
  `Papers.arxiv_2306_08353.tendsto_densitySecondMoment_vdfapPDF_zero_drift`,
  `Papers.arxiv_2306_08353.covariance_coord_vdfapMeasure`,
  `Papers.arxiv_2306_08353.not_indepFun_coord_vdfapMeasure`
- `Papers.arxiv_2306_08353.map_smul_vdfapMeasure`,
  `Papers.arxiv_2306_08353.vdfapMeasure_eq_iff`,
  `Papers.arxiv_2306_08353.map_smul_vdfapMeasure_ne_same_drift`,
  `Papers.arxiv_2306_08353.not_affine_stable_vdfapMeasure`,
  `Papers.arxiv_2306_08353.vdfapMeasure_conv`,
  `Papers.arxiv_2306_08353.indepFun_add_vdfapMeasure`

## Source correspondence

- `section4.tex`, lines 106–297 (VDFAP mean, correlation matrix, CF gradient/Hessian, and second
  moment) and `section6.tex`, line 107.
- `section4.tex`, lines 375–510 (weak-stability Lemma).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_08353

open Filter InformationTheory InnerProductSpace Matrix MeasureTheory Real Set
  TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

local notation3 X:50 " ⟂ᵢ[" μ "] " Y:50 => ProbabilityTheory.IndepFun X Y μ

/-! ### Section IV-B: Finite Moments, CF Derivatives, Covariance, and Non-Independence -/

section MomentsAndDerivatives

private lemma besselK_two_mul_le (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    Real.besselK ν (2 * y) ≤ Real.exp (-y) * Real.besselK ν y := by
  rw [Real.besselK_def, Real.besselK_def, ← integral_const_mul]
  refine setIntegral_mono_on (Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν (by positivity))
    ((Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν hy).const_mul _) measurableSet_Ioi fun t _ ↦ ?_
  have hcosh : 1 ≤ cosh t := by
    rw [cosh_eq]
    have h1 : exp (t / 2) * exp (-(t / 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have h2 : exp (t / 2) ^ 2 = exp t := by rw [sq, ← exp_add, add_halves]
    have h3 : exp (-(t / 2)) ^ 2 = exp (-t) := by rw [sq, ← exp_add]; ring_nf
    nlinarith [sq_nonneg (exp (t / 2) - exp (-(t / 2)))]
  rw [← mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) (cosh_pos _).le

private lemma integrable_norm_pow_mul_vdfapPDF (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (m : ℕ) :
    Integrable (fun n : EuclideanSpace ℝ (Fin d) ↦ ‖n‖ ^ m * vdfapPDF d u lam n) volume := by
  have hau : 0 < |u| := abs_pos.mpr hu
  have hu2 : u / 2 ≠ 0 := div_ne_zero hu two_ne_zero
  set C : ℝ := ((Nat.factorial m : ℝ) / (|u| / 2) ^ m) * (2 ^ (d + 1) * Real.exp (lam * |u| / 2))
  refine ((integrable_vdfapPDF d hu2 hlam).const_mul C).mono'
    ((continuous_norm.pow m).mul (continuous_vdfapPDF d hu hlam)).aestronglyMeasurable
    (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg n) m) (vdfapPDF_nonneg d hu hlam n))]
  set r : ℝ := √(‖n‖ ^ 2 + lam ^ 2)
  have hr : 0 < r := sqrt_pos.mpr (by positivity)
  have hr_ge : ‖n‖ ≤ r := by
    rw [← sqrt_sq (norm_nonneg n)]
    exact sqrt_le_sqrt (by linarith [sq_pos_of_pos hlam])
  set y : ℝ := (|u| / 2) * r
  have hy : 0 < y := mul_pos (half_pos hau) hr
  have hbk : Real.besselK (((d : ℝ) + 1) / 2) (|u| * r) ≤
      Real.exp (-((|u| / 2) * ‖n‖)) * Real.besselK (((d : ℝ) + 1) / 2) y := by
    rw [show |u| * r = 2 * y by dsimp [y]; ring]
    exact (besselK_two_mul_le _ hy).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (by dsimp [y]; nlinarith)) (Real.besselK_pos _ hy).le)
  have hdiv : Real.besselK (((d : ℝ) + 1) / 2) (|u| * r) / (|u| * r) ^ (((d : ℝ) + 1) / 2) ≤
      Real.exp (-((|u| / 2) * ‖n‖)) *
        (Real.besselK (((d : ℝ) + 1) / 2) y / y ^ (((d : ℝ) + 1) / 2)) := by
    rw [← mul_div_assoc]
    exact div_le_div₀ (mul_nonneg (exp_pos _).le (Real.besselK_pos _ hy).le) hbk
      (rpow_pos_of_pos hy _)
      (rpow_le_rpow hy.le (by dsimp [y]; nlinarith [mul_pos hau hr]) (by positivity))
  have hpdf_le : vdfapPDF d u lam n ≤
      2 ^ (d + 1) * Real.exp (lam * |u| / 2) * Real.exp (-((|u| / 2) * ‖n‖)) *
        vdfapPDF d (u / 2) lam n := by
    rw [vdfapPDF_def, vdfapPDF_def, abs_div, abs_two,
      show (|u| / √(2 * π)) ^ (d + 1) = 2 ^ (d + 1) * ((|u| / 2) / √(2 * π)) ^ (d + 1) by
        rw [← mul_pow]; congr 1; field_simp,
      show Real.exp (lam * |u|) = Real.exp (lam * |u| / 2) * Real.exp (lam * (|u| / 2)) by
        rw [← exp_add]; congr 1; ring]
    change _ * (Real.besselK (((d : ℝ) + 1) / 2) (|u| * r) / (|u| * r) ^ (((d : ℝ) + 1) / 2)) ≤
      2 ^ (d + 1) * Real.exp (lam * |u| / 2) * Real.exp (-((|u| / 2) * ‖n‖)) *
        (2 * lam * ((|u| / 2) / √(2 * π)) ^ (d + 1) * Real.exp (lam * (|u| / 2)) *
          (Real.besselK (((d : ℝ) + 1) / 2) y / y ^ (((d : ℝ) + 1) / 2)))
    exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by ring)
  have hpoly : ‖n‖ ^ m * Real.exp (-((|u| / 2) * ‖n‖)) ≤ (Nat.factorial m : ℝ) / (|u| / 2) ^ m := by
    have hfac := Real.pow_div_factorial_le_exp ((|u| / 2) * ‖n‖)
      (mul_nonneg (half_pos hau).le (norm_nonneg n)) m
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hfac
    rw [Real.exp_neg, le_div_iff₀ (pow_pos (half_pos hau) m)]
    calc ‖n‖ ^ m * (Real.exp ((|u| / 2) * ‖n‖))⁻¹ * (|u| / 2) ^ m
        = ((|u| / 2) ^ m * ‖n‖ ^ m) * (Real.exp ((|u| / 2) * ‖n‖))⁻¹ := by ring
      _ ≤ (Real.exp ((|u| / 2) * ‖n‖) * (Nat.factorial m : ℝ)) *
            (Real.exp ((|u| / 2) * ‖n‖))⁻¹ :=
          mul_le_mul_of_nonneg_right hfac (inv_nonneg.mpr (exp_pos _).le)
      _ = (Nat.factorial m : ℝ) := by field_simp [(exp_pos _).ne']
  calc ‖n‖ ^ m * vdfapPDF d u lam n
      ≤ ‖n‖ ^ m * (2 ^ (d + 1) * Real.exp (lam * |u| / 2) * Real.exp (-((|u| / 2) * ‖n‖)) *
          vdfapPDF d (u / 2) lam n) :=
        mul_le_mul_of_nonneg_left hpdf_le (pow_nonneg (norm_nonneg n) m)
    _ = (‖n‖ ^ m * Real.exp (-((|u| / 2) * ‖n‖))) *
          (2 ^ (d + 1) * Real.exp (lam * |u| / 2) * vdfapPDF d (u / 2) lam n) := by ring
    _ ≤ ((Nat.factorial m : ℝ) / (|u| / 2) ^ m) *
          (2 ^ (d + 1) * Real.exp (lam * |u| / 2) * vdfapPDF d (u / 2) lam n) :=
        mul_le_mul_of_nonneg_right hpoly
          (mul_nonneg (by positivity) (vdfapPDF_nonneg d hu2 hlam n))
    _ = C * vdfapPDF d (u / 2) lam n := by dsimp [C]; ring

/-- Under `u ≠ 0` and `lam > 0`, `vdfapMeasure d u lam` has finite moments of every finite order
`p ≠ ⊤`. -/
theorem memLp_id_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp id p (vdfapMeasure d u lam) := by
  have _ : IsProbabilityMeasure (vdfapMeasure d u lam) :=
    isProbabilityMeasure_vdfapMeasure d hu hlam
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.mpr aestronglyMeasurable_id
  · obtain ⟨m, hm⟩ := exists_nat_ge p.toReal
    set k : ℕ := m + 1
    have hmem_k : MemLp id (k : ℝ≥0∞) (vdfapMeasure d u lam) := by
      rw [← integrable_norm_rpow_iff aestronglyMeasurable_id
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) (ENNReal.natCast_ne_top k),
        ENNReal.toReal_natCast]
      simp_rw [rpow_natCast, vdfapMeasure_def]
      rw [integrable_withDensity_ofReal_iff
        ((continuous_vdfapPDF d hu hlam).measurable.aemeasurable (μ := volume))
        (Eventually.of_forall (vdfapPDF_nonneg d hu hlam))]
      simpa [smul_eq_mul, mul_comm] using integrable_norm_pow_mul_vdfapPDF d hu hlam k
    refine hmem_k.mono_exponent ?_
    rw [← ENNReal.ofReal_toReal hp, ← ENNReal.ofReal_natCast k]
    exact ENNReal.ofReal_le_ofReal (hm.trans (by dsimp [k]; push_cast; linarith))

/-- `vdfapPDF d u lam` is a valid probability density with finite second moment whenever `u ≠ 0`
and `lam > 0`. -/
theorem hasFiniteSecondMoment_vdfapPDF (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    HasFiniteSecondMoment (vdfapPDF d u lam) :=
  hasFiniteSecondMoment_iff.mpr
    ⟨isProbabilityDensity_vdfapPDF d hu hlam, integrable_norm_pow_mul_vdfapPDF d hu hlam 2⟩

/-- First-moment directional formula via the Fréchet derivative of `charFun μ` at `0`:
`⟪∫ n, n ∂μ, v⟫ = -i (D (charFun μ)(0) v)`. -/
theorem inner_integral_eq_neg_I_mul_fderiv_charFun_zero {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (h1 : MemLp id 1 μ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ((⟪∫ n, n ∂μ, v⟫_ℝ : ℝ) : ℂ) = -Complex.I * fderiv ℝ (charFun μ) 0 v := by
  have hit := MeasureTheory.iteratedFDeriv_charFun (t := (0 : EuclideanSpace ℝ (Fin d)))
    (by simpa using h1 : MemLp id (1 : ℕ) μ) (fun _ : Fin 1 ↦ v)
  rw [iteratedFDeriv_one_apply] at hit
  simp only [pow_one, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
    inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hit
  rw [hit, ← mul_assoc, show -Complex.I * Complex.I = (1 : ℂ) by simp, one_mul,
    integral_complex_ofReal]
  congr 1
  have hint : Integrable (fun n ↦ n) μ := h1.integrable le_rfl
  rw [real_inner_comm, ← integral_inner hint v]
  exact integral_congr_ae (Eventually.of_forall fun n ↦ real_inner_comm n v)

/-- Second-moment correlation-matrix formula via the second Fréchet derivative of `charFun μ` at
`0`: `∫ n, n i * n j ∂μ = -(D² (charFun μ)(0) (eᵢ, eⱼ))`. -/
theorem coord_mul_integral_eq_neg_iteratedFDeriv_charFun_zero {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (h2 : MemLp id 2 μ)
    (i j : Fin d) :
    ((∫ n, n i * n j ∂μ : ℝ) : ℂ) =
      -iteratedFDeriv ℝ 2 (charFun μ) 0
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  have hit := MeasureTheory.iteratedFDeriv_charFun (t := (0 : EuclideanSpace ℝ (Fin d)))
    (by simpa using h2 : MemLp id (2 : ℕ) μ)
    ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
  simp only [Complex.I_sq, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, neg_one_mul] at hit
  rw [hit, neg_neg, integral_complex_ofReal]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun n ↦ ?_)
  simp [EuclideanSpace.inner_single_right]

private lemma contDiff_vdfapCFReal {d : ℕ} {u : ℝ} (hu : u ≠ 0) (lam : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (vdfapCFReal u lam : EuclideanSpace ℝ (Fin d) → ℝ) := by
  rw [funext (vdfapCFReal_def u lam)]
  have hne : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 + |u| ^ 2 ≠ 0 :=
    fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (abs_pos.mpr hu))).ne'
  exact (contDiff_const.mul ((((contDiff_norm_sq ℝ).add contDiff_const).sqrt hne).sub
    contDiff_const)).exp

private lemma hasFDerivAt_sqrt_norm_sq_add {d : ℕ} {u : ℝ} (hu : u ≠ 0)
    (ω : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ √(‖x‖ ^ 2 + |u| ^ 2))
      ((√(‖ω‖ ^ 2 + |u| ^ 2))⁻¹ • innerSL ℝ ω) ω := by
  have hpos : 0 < ‖ω‖ ^ 2 + |u| ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_pos (abs_pos.mpr hu))
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 + |u| ^ 2)
      ((2 : ℝ) • innerSL ℝ ω) ω := by
    have h2 : (2 : ℕ) • innerSL ℝ ω = (2 : ℝ) • innerSL ℝ ω := by
      rw [← Nat.cast_smul_eq_nsmul ℝ 2]; norm_num
    exact h2 ▸ (hasStrictFDerivAt_norm_sq ω).hasFDerivAt.add_const _
  refine ((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt ω hsq).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [(sqrt_pos.mpr hpos).ne']

private lemma hasFDerivAt_vdfapCFReal {d : ℕ} {u : ℝ} (hu : u ≠ 0) (lam : ℝ)
    (ω : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (vdfapCFReal u lam)
      (-(lam * vdfapCFReal u lam ω / √(‖ω‖ ^ 2 + |u| ^ 2)) • innerSL ℝ ω) ω := by
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ -lam * (√(‖x‖ ^ 2 + |u| ^ 2) - |u|))
      ((-lam * (√(‖ω‖ ^ 2 + |u| ^ 2))⁻¹) • innerSL ℝ ω) ω := by
    refine (((hasFDerivAt_sqrt_norm_sq_add hu ω).sub_const |u|).const_mul (-lam)).congr_fderiv ?_
    ext v; simp [mul_assoc]
  refine (((Real.hasDerivAt_exp _).comp_hasFDerivAt ω hlin).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (vdfapCFReal_def u lam x).symm)).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, vdfapCFReal_def]; ring

/-- Explicit Euclidean gradient of `vdfapCFReal u lam` for `u ≠ 0`:
`∇ Φ_N^{(d)}(ω) = -(λ Φ_N^{(d)}(ω) / √(‖ω‖² + |u|²)) • ω`. -/
theorem gradient_vdfapCFReal {d : ℕ} {u : ℝ} (hu : u ≠ 0) (lam : ℝ)
    (ω : EuclideanSpace ℝ (Fin d)) :
    gradient (vdfapCFReal u lam) ω =
      -(lam * vdfapCFReal u lam ω / √(‖ω‖ ^ 2 + |u| ^ 2)) • ω := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_vdfapCFReal hu lam ω).congr_fderiv ?_
  ext v; simp [InnerProductSpace.toDual_apply_apply]

@[simp]
theorem gradient_vdfapCFReal_zero {d : ℕ} {u : ℝ} (hu : u ≠ 0) (lam : ℝ) :
    gradient (vdfapCFReal u lam) (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  rw [gradient_vdfapCFReal hu lam 0, smul_zero]

/-- Explicit Euclidean Hessian matrix of `vdfapCFReal u lam` for `u ≠ 0`:
`Hess(Φ)(ω) = -(λ Φ(ω) / √(‖ω‖² + |u|²)) I_d`
`+ (λ Φ(ω) (1 + λ √(‖ω‖² + |u|²)) / (‖ω‖² + |u|²)^(3/2)) ω ωᵀ`. -/
theorem euclideanHessianMatrix_vdfapCFReal {d : ℕ} {u : ℝ} (hu : u ≠ 0) (lam : ℝ)
    (ω : EuclideanSpace ℝ (Fin d)) :
    euclideanHessianMatrix (vdfapCFReal u lam) ω =
      -(lam * vdfapCFReal u lam ω / √(‖ω‖ ^ 2 + |u| ^ 2)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (lam * vdfapCFReal u lam ω * (1 + lam * √(‖ω‖ ^ 2 + |u| ^ 2)) /
          (‖ω‖ ^ 2 + |u| ^ 2) ^ (3 / 2 : ℝ)) • Matrix.vecMulVec (fun i ↦ ω i) (fun j ↦ ω j) := by
  ext i j
  simp only [euclideanHessianMatrix_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  set eᵢ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  set eⱼ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (vdfapCFReal u lam)) ω :=
    (((contDiff_vdfapCFReal hu lam (k := 2)).fderiv_right (m := 1) le_rfl).differentiable
      one_ne_zero) ω
  have heval : fderiv ℝ (fderiv ℝ (vdfapCFReal u lam)) ω eᵢ eⱼ =
      fderiv ℝ (fun x ↦ fderiv ℝ (vdfapCFReal u lam) x eⱼ) ω eᵢ := by
    have hcomp :=
      ((ContinuousLinearMap.apply ℝ ℝ eⱼ).hasFDerivAt.comp ω hdiff_fd.hasFDerivAt).fderiv
    exact (DFunLike.congr_fun hcomp eᵢ).symm
  rw [heval]
  have hpos_ω : 0 < ‖ω‖ ^ 2 + |u| ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (abs_pos.mpr hu))
  set r : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ √(‖x‖ ^ 2 + |u| ^ 2)
  have hr_pos : 0 < r ω := sqrt_pos.mpr hpos_ω
  have hinv_r : HasFDerivAt (fun x ↦ (r x)⁻¹) (-(((r ω) ^ 2)⁻¹ * (r ω)⁻¹) • innerSL ℝ ω) ω := by
    refine ((hasDerivAt_inv hr_pos.ne').comp_hasFDerivAt ω
      (hasFDerivAt_sqrt_norm_sq_add hu ω)).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  set c : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -(lam * vdfapCFReal u lam x * (r x)⁻¹)
  have hr3 : (‖ω‖ ^ 2 + |u| ^ 2) ^ (3 / 2 : ℝ) = (r ω) ^ 3 := by
    dsimp [r]; rw [sqrt_eq_rpow, ← rpow_natCast _ 3, ← rpow_mul hpos_ω.le]; congr 1; norm_num
  have hc_fd : HasFDerivAt c
      ((lam * vdfapCFReal u lam ω * (1 + lam * r ω) / (‖ω‖ ^ 2 + |u| ^ 2) ^ (3 / 2 : ℝ)) •
        innerSL ℝ ω) ω := by
    refine (((HasFDerivAt.mul ((hasFDerivAt_vdfapCFReal hu lam ω).const_mul lam)
      hinv_r).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp [c])).congr_fderiv ?_
    ext v; simp only [neg_apply, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, hr3]
    dsimp [r]; field_simp [hr_pos.ne']; ring
  have hfun_eq : (fun x ↦ fderiv ℝ (vdfapCFReal u lam) x eⱼ) =
      c * ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) eⱼ) := by
    ext x; rw [(hasFDerivAt_vdfapCFReal hu lam x).fderiv]
    simp only [Pi.mul_apply, smul_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul, real_inner_comm eⱼ x]; dsimp [c, r]; ring
  rw [hfun_eq, (hc_fd.mul (InnerProductSpace.toDual ℝ _ eⱼ).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul]
  dsimp [c, r, eᵢ, eⱼ]
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    PiLp.single_apply, conj_trivial]
  by_cases hij : i = j
  · subst hij; simp [div_eq_mul_inv]; ring
  · simp [hij]; ring

/-- At `ω = 0`, the Hessian matrix of `vdfapCFReal u lam` (`u ≠ 0`) equals `-(lam / |u|) • 1`. -/
theorem euclideanHessianMatrix_vdfapCFReal_zero {d : ℕ} {u : ℝ} (hu : u ≠ 0) (lam : ℝ) :
    euclideanHessianMatrix (vdfapCFReal u lam) (0 : EuclideanSpace ℝ (Fin d)) =
      -(lam / |u|) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [euclideanHessianMatrix_vdfapCFReal hu lam 0]
  have hvec : Matrix.vecMulVec (fun i : Fin d ↦ (0 : EuclideanSpace ℝ (Fin d)) i)
      (fun j : Fin d ↦ (0 : EuclideanSpace ℝ (Fin d)) j) = 0 := by
    ext i j; simp [Matrix.vecMulVec_apply]
  rw [hvec, smul_zero, add_zero, vdfapCFReal_zero, mul_one, norm_zero, zero_pow two_ne_zero,
    zero_add, sqrt_sq (abs_nonneg u)]

/-- Zero mean vector of `vdfapMeasure d u lam` for `u ≠ 0` and `lam > 0`, deduced from the
characteristic-function gradient at `ω = 0`. -/
theorem integral_id_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    ∫ n, n ∂(vdfapMeasure d u lam) = 0 := by
  have _ : IsProbabilityMeasure (vdfapMeasure d u lam) :=
    isProbabilityMeasure_vdfapMeasure d hu hlam
  have h1 : MemLp id 1 (vdfapMeasure d u lam) := memLp_id_vdfapMeasure d hu hlam (by simp)
  have hcf_eq : charFun (vdfapMeasure d u lam) =
      Complex.ofRealCLM ∘ vdfapCFReal u lam := funext (charFun_vdfapMeasure d hu hlam)
  have hfd0 : fderiv ℝ (charFun (vdfapMeasure d u lam)) 0 = 0 := by
    rw [hcf_eq, (Complex.ofRealCLM.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin d))
      (hasFDerivAt_vdfapCFReal hu lam 0)).fderiv]; ext v; simp
  set m := ∫ n, n ∂(vdfapMeasure d u lam)
  have hm := inner_integral_eq_neg_I_mul_fderiv_charFun_zero h1 m
  rw [hfd0, zero_apply, mul_zero, Complex.ofReal_eq_zero] at hm
  exact inner_self_eq_zero.mp hm

/-- Zero Euclidean first moment of `vdfapPDF d u lam` (`u ≠ 0`, `lam > 0`). -/
theorem densityFirstMoment_vdfapPDF (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    densityFirstMoment (vdfapPDF d u lam) = 0 := by
  have htr := integral_withDensity_ofReal
    ((continuous_vdfapPDF d hu hlam).measurable.aemeasurable (μ := volume))
    (Eventually.of_forall (vdfapPDF_nonneg d hu hlam)) (id : EuclideanSpace ℝ (Fin d) → _)
  simp only [id_eq] at htr
  rw [← vdfapMeasure_def, integral_id_vdfapMeasure d hu hlam] at htr
  simpa [densityFirstMoment_def] using htr.symm

/-- Closed-form correlation matrix `(𝔼[Nᵢ Nⱼ])_{i, j} = (lam / |u|) I_d` of
`vdfapMeasure d u lam` (`u ≠ 0`, `lam > 0`), deduced from the characteristic-function Hessian at
`ω = 0`. -/
theorem corrMatrix_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (i j : Fin d) :
    (∫ n, n i * n j ∂(vdfapMeasure d u lam)) = if i = j then lam / |u| else 0 := by
  have _ : IsProbabilityMeasure (vdfapMeasure d u lam) :=
    isProbabilityMeasure_vdfapMeasure d hu hlam
  have h2 : MemLp id 2 (vdfapMeasure d u lam) := memLp_id_vdfapMeasure d hu hlam (by simp)
  have hcorr := coord_mul_integral_eq_neg_iteratedFDeriv_charFun_zero h2 i j
  have hcf_eq : charFun (vdfapMeasure d u lam) =
      Complex.ofRealCLM ∘ vdfapCFReal u lam := funext (charFun_vdfapMeasure d hu hlam)
  have hit_clm : iteratedFDeriv ℝ 2 (charFun (vdfapMeasure d u lam)) 0
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      (euclideanHessianMatrix (vdfapCFReal u lam) 0 i j : ℂ) := by
    rw [hcf_eq, Complex.ofRealCLM.iteratedFDeriv_comp_left
      (contDiff_vdfapCFReal hu lam (k := 2)).contDiffAt le_rfl]; rfl
  rw [hit_clm, euclideanHessianMatrix_vdfapCFReal_zero hu lam] at hcorr
  apply Complex.ofReal_injective
  rw [hcorr, ← Complex.ofReal_neg]; congr 1
  by_cases hij : i = j <;> simp [hij]

/-- Overall second moment `𝔼[‖N‖²] = λ d / |u|` of `vdfapMeasure d u lam` (`u ≠ 0`, `lam > 0`),
obtained by taking the trace of `corrMatrix_vdfapMeasure`. -/
theorem integral_norm_sq_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    (∫ n, ‖n‖ ^ 2 ∂(vdfapMeasure d u lam)) = lam * (d : ℝ) / |u| := by
  have _ : IsProbabilityMeasure (vdfapMeasure d u lam) :=
    isProbabilityMeasure_vdfapMeasure d hu hlam
  have h2 : MemLp id 2 (vdfapMeasure d u lam) := memLp_id_vdfapMeasure d hu hlam (by simp)
  have hnorm : (fun n : EuclideanSpace ℝ (Fin d) ↦ ‖n‖ ^ 2) =
      fun n ↦ ∑ i : Fin d, n i * n i := by
    ext n; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq]
  have hint_coord (i : Fin d) :
      Integrable (fun n : EuclideanSpace ℝ (Fin d) ↦ n i * n i) (vdfapMeasure d u lam) := by
    have hproj : MemLp (fun n : EuclideanSpace ℝ (Fin d) ↦ n i) 2 (vdfapMeasure d u lam) :=
      h2.norm.mono' (by fun_prop) (Eventually.of_forall fun n ↦ by
        simpa using PiLp.norm_apply_le n i)
    exact hproj.integrable_mul hproj
  rw [hnorm, integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
  simp only [corrMatrix_vdfapMeasure d hu hlam, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Closed-form Euclidean second moment `densitySecondMoment (vdfapPDF d u lam) = λ d / |u|`
for `u ≠ 0` and `lam > 0`. -/
theorem densitySecondMoment_vdfapPDF (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    densitySecondMoment (vdfapPDF d u lam) = lam * (d : ℝ) / |u| := by
  have htr := integral_withDensity_ofReal
    ((continuous_vdfapPDF d hu hlam).measurable.aemeasurable (μ := volume))
    (Eventually.of_forall (vdfapPDF_nonneg d hu hlam))
    (fun n : EuclideanSpace ℝ (Fin d) ↦ ‖n‖ ^ 2)
  rw [← vdfapMeasure_def, integral_norm_sq_vdfapMeasure d hu hlam] at htr
  simpa [densitySecondMoment_def, smul_eq_mul, mul_comm] using htr.symm

/-- Divergence of the VDFAP noise second moment in positive dimension as the normalized drift
vanishes (`u → 0`, `u ≠ 0`). -/
theorem tendsto_densitySecondMoment_vdfapPDF_zero_drift {d : ℕ} (hd : 0 < d) {lam : ℝ}
    (hlam : 0 < lam) :
    Tendsto (fun u : ℝ ↦ densitySecondMoment (vdfapPDF d u lam)) (𝓝[≠] 0) atTop := by
  have hc : 0 < lam * (d : ℝ) := mul_pos hlam (Nat.cast_pos.mpr hd)
  have hinv : Tendsto (fun u : ℝ ↦ |u|⁻¹) (𝓝[≠] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_abs.tendsto 0).mono_left nhdsWithin_le_nhds).trans (by simp),
       Filter.Eventually.mono self_mem_nhdsWithin fun _ hu ↦ abs_pos.mpr hu⟩)
  refine (Filter.Tendsto.const_mul_atTop hc hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [densitySecondMoment_vdfapPDF d hu hlam, div_eq_mul_inv]

/-- Pairwise covariance of distinct coordinates of `vdfapMeasure d u lam` (`u ≠ 0`, `lam > 0`):
components are pairwise uncorrelated (`covariance = 0` for `i ≠ j`, and `lam / |u|` for `i = j`). -/
theorem covariance_coord_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (i j : Fin d) :
    ProbabilityTheory.covariance (fun n : EuclideanSpace ℝ (Fin d) ↦ n i) (fun n ↦ n j)
        (vdfapMeasure d u lam) =
      if i = j then lam / |u| else 0 := by
  have _ : IsProbabilityMeasure (vdfapMeasure d u lam) :=
    isProbabilityMeasure_vdfapMeasure d hu hlam
  have h2 : MemLp id 2 (vdfapMeasure d u lam) := memLp_id_vdfapMeasure d hu hlam (by simp)
  have hpi (k : Fin d) :
      MemLp (fun n : EuclideanSpace ℝ (Fin d) ↦ n k) 2 (vdfapMeasure d u lam) :=
    h2.norm.mono' (by fun_prop) (Eventually.of_forall fun n ↦ by
      simpa using PiLp.norm_apply_le n k)
  have hmean (k : Fin d) : (∫ n, n k ∂(vdfapMeasure d u lam)) = 0 := by
    have h1 : Integrable id (vdfapMeasure d u lam) :=
      (memLp_id_vdfapMeasure d hu hlam (p := 1) (by simp)).integrable le_rfl
    have hproj := (EuclideanSpace.proj k).integral_comp_comm h1
    simpa [integral_id_vdfapMeasure d hu hlam] using hproj
  rw [ProbabilityTheory.covariance_eq_sub (hpi i) (hpi j), hmean i, hmean j, mul_zero, sub_zero]
  exact corrMatrix_vdfapMeasure d hu hlam i j

/-- Distinct coordinates `n ↦ n i` and `n ↦ n j` (`i ≠ j`) of `vdfapMeasure d u lam` (`u ≠ 0`,
`lam > 0`) are not statistically independent despite having zero covariance. -/
theorem not_indepFun_coord_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    {i j : Fin d} (hij : i ≠ j) :
    ¬ ProbabilityTheory.IndepFun (fun n : EuclideanSpace ℝ (Fin d) ↦ n i) (fun n ↦ n j)
        (vdfapMeasure d u lam) := by
  set μ := vdfapMeasure d u lam
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_vdfapMeasure d hu hlam
  intro hindep
  have hcf_add := congrFun (hindep.charFun_map_fun_add_eq_mul (by fun_prop) (by fun_prop)) (1 : ℝ)
  have heval (v : EuclideanSpace ℝ (Fin d)) :
      charFun (μ.map (fun n : EuclideanSpace ℝ (Fin d) ↦ ⟪n, v⟫_ℝ)) 1 =
        (vdfapCFReal u lam v : ℂ) := by
    have h := charFun_map_eq_charFun_map_inner_one (μ := μ) (Y := id) aemeasurable_id v
    rw [Measure.map_id] at h
    simpa using h.symm.trans (charFun_vdfapMeasure d hu hlam v)
  have hi : (fun n : EuclideanSpace ℝ (Fin d) ↦ n i) =
      fun n ↦ ⟪n, EuclideanSpace.single i 1⟫_ℝ := by ext n; simp [EuclideanSpace.inner_single_right]
  have hj : (fun n : EuclideanSpace ℝ (Fin d) ↦ n j) =
      fun n ↦ ⟪n, EuclideanSpace.single j 1⟫_ℝ := by ext n; simp [EuclideanSpace.inner_single_right]
  have hij_sum : (fun n : EuclideanSpace ℝ (Fin d) ↦ n i + n j) =
      fun n ↦ ⟪n, EuclideanSpace.single i 1 + EuclideanSpace.single j 1⟫_ℝ := by
    ext n; simp [inner_add_right, EuclideanSpace.inner_single_right]
  rw [hij_sum, hi, hj, Pi.mul_apply, heval, heval, heval, ← Complex.ofReal_mul,
    Complex.ofReal_inj] at hcf_add
  have hnorm_single (k : Fin d) : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 := by simp
  have hnorm_sum :
      ‖EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, hnorm_single i, hnorm_single j, EuclideanSpace.inner_single_right,
      PiLp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij]; norm_num
  rw [vdfapCFReal_def, vdfapCFReal_def, vdfapCFReal_def, ← Real.exp_add, hnorm_single i,
    hnorm_single j, hnorm_sum] at hcf_add
  have hexp := Real.exp_injective hcf_add
  have hlin : √(2 + |u| ^ 2) + |u| = 2 * √(1 + |u| ^ 2) := by
    have h1 : √(2 + |u| ^ 2) - |u| = 2 * (√(1 + |u| ^ 2) - |u|) :=
      mul_left_cancel₀ (neg_ne_zero.mpr hlam.ne') (by linarith)
    linarith
  have hsq1 : (√(2 + |u| ^ 2)) ^ 2 = 2 + |u| ^ 2 := sq_sqrt (by positivity)
  have hsq2 : (2 * √(1 + |u| ^ 2)) ^ 2 = 4 * (1 + |u| ^ 2) := by
    rw [mul_pow, sq_sqrt (by positivity)]; ring
  have hpara : (√(2 + |u| ^ 2) + |u|) ^ 2 + (√(2 + |u| ^ 2) - |u|) ^ 2 = 4 * (1 + |u| ^ 2) := by
    nlinarith [hsq1]
  have hdiff_eq : √(2 + |u| ^ 2) = |u| :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hlin, hsq2] at hpara; linarith))
  linarith [show 2 + |u| ^ 2 = |u| ^ 2 by rw [← hsq1, hdiff_eq]]

end MomentsAndDerivatives

/-! ### Section IV-C: Scaling, Non-Stability, and Weak Stability Lemma -/

section WeakStability

/-- Positive scalar multiplication `n ↦ a • n` (`a > 0`) maps `vdfapMeasure d u lam` (`u ≠ 0`,
`lam > 0`) to `vdfapMeasure d (u / a) (a * lam)`. -/
theorem map_smul_vdfapMeasure (d : ℕ) {u lam a : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) (ha : 0 < a) :
    (vdfapMeasure d u lam).map (fun n ↦ a • n) = vdfapMeasure d (u / a) (a * lam) := by
  have _ : IsProbabilityMeasure (vdfapMeasure d u lam) :=
    isProbabilityMeasure_vdfapMeasure d hu hlam
  have _ : IsProbabilityMeasure (vdfapMeasure d (u / a) (a * lam)) :=
    isProbabilityMeasure_vdfapMeasure d (div_ne_zero hu ha.ne') (mul_pos ha hlam)
  refine Measure.ext_of_charFun (funext fun ω ↦ ?_)
  change charFun ((vdfapMeasure d u lam).map (a • ·)) ω = _
  rw [charFun_map_smul, charFun_vdfapMeasure_eq_exp d hu hlam,
    charFun_vdfapMeasure_eq_exp d (div_ne_zero hu ha.ne') (mul_pos ha hlam)]
  congr 1; rw [neg_inj, Complex.ofReal_inj]
  rw [norm_smul, Real.norm_of_nonneg ha.le, mul_pow, abs_div, abs_of_pos ha,
    show a ^ 2 * ‖ω‖ ^ 2 + |u| ^ 2 = a ^ 2 * (‖ω‖ ^ 2 + (|u| / a) ^ 2) by field_simp [ha.ne'],
    sqrt_mul (sq_nonneg a), sqrt_sq ha.le]
  field_simp [ha.ne']

/-- Parameter identifiability of `vdfapMeasure` in positive dimension (`0 < d`): for `u₁, u₂ ≠ 0`
and `lam₁, lam₂ > 0`, `vdfapMeasure d u₁ lam₁ = vdfapMeasure d u₂ lam₂` iff `|u₁| = |u₂|` and
`lam₁ = lam₂`. -/
theorem vdfapMeasure_eq_iff {d : ℕ} (hd : 0 < d) {u₁ u₂ lam₁ lam₂ : ℝ}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    vdfapMeasure d u₁ lam₁ = vdfapMeasure d u₂ lam₂ ↔ |u₁| = |u₂| ∧ lam₁ = lam₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hu_eq, hlam_eq⟩ ↦ ?_⟩
  · have hau₁ : 0 < |u₁| := abs_pos.mpr hu₁
    have hau₂ : 0 < |u₂| := abs_pos.mpr hu₂
    have hm2 : lam₁ * (d : ℝ) / |u₁| = lam₂ * (d : ℝ) / |u₂| := by
      rw [← integral_norm_sq_vdfapMeasure d hu₁ hlam₁,
        ← integral_norm_sq_vdfapMeasure d hu₂ hlam₂, heq]
    have hratio : lam₁ / |u₁| = lam₂ / |u₂| := by
      apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr hd.ne' : (d : ℝ) ≠ 0)
      linarith [show lam₁ / |u₁| * (d : ℝ) = lam₁ * (d : ℝ) / |u₁| by ring,
        show lam₂ / |u₂| * (d : ℝ) = lam₂ * (d : ℝ) / |u₂| by ring]
    set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have hcf := congrArg (fun μ ↦ charFun μ e₀) heq
    rw [charFun_vdfapMeasure d hu₁ hlam₁ e₀, charFun_vdfapMeasure d hu₂ hlam₂ e₀,
      Complex.ofReal_inj, vdfapCFReal_def, vdfapCFReal_def,
      show ‖e₀‖ ^ 2 = 1 by simp [e₀]] at hcf
    have hexp := Real.exp_injective hcf
    have hc : 0 < lam₁ / |u₁| := div_pos hlam₁ hau₁
    have hlam₁_eq : lam₁ = (lam₁ / |u₁|) * |u₁| := by field_simp [hau₁.ne']
    have hlam₂_eq : lam₂ = (lam₁ / |u₁|) * |u₂| := by rw [hratio]; field_simp [hau₂.ne']
    rw [hlam₁_eq, hlam₂_eq] at hexp
    have hphi : |u₁| * (√(1 + |u₁| ^ 2) - |u₁|) = |u₂| * (√(1 + |u₂| ^ 2) - |u₂|) :=
      mul_left_cancel₀ hc.ne' (by linarith)
    have hinv_id (a : ℝ) (ha : 0 < a) : a * (√(1 + a ^ 2) - a) * (√(1 + a⁻¹ ^ 2) + 1) = 1 := by
      have ha_sqrt : a * √(1 + a⁻¹ ^ 2) = √(1 + a ^ 2) := by
        rw [← sqrt_sq ha.le, ← sqrt_mul (sq_nonneg a)]
        congr 1; rw [sqrt_sq ha.le]; field_simp [ha.ne']; ring
      calc a * (√(1 + a ^ 2) - a) * (√(1 + a⁻¹ ^ 2) + 1)
          = (√(1 + a ^ 2) - a) * (a * √(1 + a⁻¹ ^ 2) + a) := by ring
        _ = (√(1 + a ^ 2)) ^ 2 - a ^ 2 := by rw [ha_sqrt]; ring
        _ = 1 := by rw [sq_sqrt (by positivity)]; ring
    have hid₁ := hinv_id |u₁| hau₁; rw [hphi] at hid₁
    have hpos_term : 0 < |u₂| * (√(1 + |u₂| ^ 2) - |u₂|) :=
      mul_pos hau₂ (sub_pos.mpr (by
        conv_lhs => rw [← sqrt_sq hau₂.le]
        exact sqrt_lt_sqrt (sq_nonneg _) (by linarith)))
    have hsqrt_eq : √(1 + |u₁|⁻¹ ^ 2) + 1 = √(1 + |u₂|⁻¹ ^ 2) + 1 :=
      mul_left_cancel₀ hpos_term.ne' (hid₁.trans (hinv_id |u₂| hau₂).symm)
    have hsq_eq : 1 + |u₁|⁻¹ ^ 2 = 1 + |u₂|⁻¹ ^ 2 := by
      rw [← sq_sqrt (by positivity : 0 ≤ 1 + |u₁|⁻¹ ^ 2),
        ← sq_sqrt (by positivity : 0 ≤ 1 + |u₂|⁻¹ ^ 2),
        show √(1 + |u₁|⁻¹ ^ 2) = √(1 + |u₂|⁻¹ ^ 2) by linarith]
    have hinv_eq : |u₁|⁻¹ = |u₂|⁻¹ := by
      rw [← sqrt_sq (inv_nonneg.mpr hau₁.le), ← sqrt_sq (inv_nonneg.mpr hau₂.le),
        show |u₁|⁻¹ ^ 2 = |u₂|⁻¹ ^ 2 by linarith]
    exact ⟨inv_injective hinv_eq, by rw [hlam₁_eq, hlam₂_eq, inv_injective hinv_eq]⟩
  · rw [vdfapMeasure_def, vdfapMeasure_def]; congr 1; ext n
    simp only [vdfapPDF_def, hu_eq, hlam_eq]

/-- Non-closure of fixed-drift VDFAP under nontrivial positive scaling (`0 < d`, `a > 0`, `a ≠ 1`):
rescaling by `a` changes the normalized drift from `|u|` to `|u| / a` and cannot match
`vdfapMeasure d u lam'` for any `lam' > 0`. -/
theorem map_smul_vdfapMeasure_ne_same_drift {d : ℕ} (hd : 0 < d) {u lam lam' a : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hlam' : 0 < lam') (ha : 0 < a) (ha1 : a ≠ 1) :
    (vdfapMeasure d u lam).map (fun n ↦ a • n) ≠ vdfapMeasure d u lam' := by
  rw [map_smul_vdfapMeasure d hu hlam ha]; intro heq
  obtain ⟨habs, _⟩ := (vdfapMeasure_eq_iff hd (div_ne_zero hu ha.ne') hu
    (mul_pos ha hlam) hlam').mp heq
  rw [abs_div, abs_of_pos ha, div_eq_iff ha.ne'] at habs
  exact ha1 (mul_left_cancel₀ (abs_ne_zero.mpr hu) (by linarith : |u| * a = |u| * 1))

/-- Failure of classical two-sample stability for `vdfapMeasure d u lam` (`0 < d`, `u ≠ 0`,
`lam > 0`): the convolution `(vdfapMeasure d u lam).conv (vdfapMeasure d u lam)` is never an
affine rescaling `n ↦ a • n + b` (`a > 0`) of `vdfapMeasure d u lam`. -/
theorem not_affine_stable_vdfapMeasure {d : ℕ} (hd : 0 < d) {u lam a : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (ha : 0 < a) (b : EuclideanSpace ℝ (Fin d)) :
    (vdfapMeasure d u lam).conv (vdfapMeasure d u lam) ≠
      (vdfapMeasure d u lam).map (fun n ↦ a • n + b) := by
  have _ : IsProbabilityMeasure (vdfapMeasure d u lam) :=
    isProbabilityMeasure_vdfapMeasure d hu hlam
  have _ : IsProbabilityMeasure (vdfapMeasure d u (2 * lam)) :=
    isProbabilityMeasure_vdfapMeasure d hu (by positivity)
  have hconv_eq : (vdfapMeasure d u lam).conv (vdfapMeasure d u lam) =
      vdfapMeasure d u (2 * lam) := Measure.ext_of_charFun <| funext fun ω ↦ by
    rw [charFun_conv, charFun_vdfapMeasure_eq_exp d hu hlam,
      charFun_vdfapMeasure_eq_exp d hu (by positivity), ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hconv_eq]; intro heq
  by_cases hb : b = 0
  · subst hb
    rw [show (fun n : EuclideanSpace ℝ (Fin d) ↦ a • n + 0) = fun n ↦ a • n from
      funext fun _ ↦ add_zero _, map_smul_vdfapMeasure d hu hlam ha] at heq
    obtain ⟨habs, hlam_eq⟩ := (vdfapMeasure_eq_iff hd hu (div_ne_zero hu ha.ne')
      (by positivity) (mul_pos ha hlam)).mp heq
    rw [abs_div, abs_of_pos ha, eq_div_iff ha.ne'] at habs
    have ha1 : a = 1 := mul_left_cancel₀ (abs_ne_zero.mpr hu) (by linarith : |u| * a = |u| * 1)
    subst ha1; linarith
  · have h1 : Integrable (fun n ↦ n) (vdfapMeasure d u lam) :=
      (memLp_id_vdfapMeasure d hu hlam (p := 1) (by simp)).integrable le_rfl
    have hsmul : Integrable (fun n ↦ a • n) (vdfapMeasure d u lam) := h1.smul a
    have hm_lhs : ∫ n, id n ∂((vdfapMeasure d u lam).map (fun n ↦ a • n + b)) = 0 := by
      simpa [heq] using integral_id_vdfapMeasure d hu (show 0 < 2 * lam by positivity)
    rw [integral_map (by fun_prop) aestronglyMeasurable_id] at hm_lhs
    simp only [id_eq] at hm_lhs
    rw [integral_add hsmul (integrable_const b), integral_smul, integral_const,
      probReal_univ, one_smul, integral_id_vdfapMeasure d hu hlam, smul_zero, zero_add] at hm_lhs
    exact hb hm_lhs

/-- **Weak Stability Property for VDFAP** (measure convolution form): convolving
`vdfapMeasure d u lam₁` and `vdfapMeasure d u lam₂` with the same normalized drift `u` yields
`vdfapMeasure d u (lam₁ + lam₂)`. -/
theorem vdfapMeasure_conv (d : ℕ) {u lam₁ lam₂ : ℝ} (hu : u ≠ 0)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    (vdfapMeasure d u lam₁).conv (vdfapMeasure d u lam₂) =
      vdfapMeasure d u (lam₁ + lam₂) := by
  have _ : IsProbabilityMeasure (vdfapMeasure d u lam₁) :=
    isProbabilityMeasure_vdfapMeasure d hu hlam₁
  have _ : IsProbabilityMeasure (vdfapMeasure d u lam₂) :=
    isProbabilityMeasure_vdfapMeasure d hu hlam₂
  have _ : IsProbabilityMeasure (vdfapMeasure d u (lam₁ + lam₂)) :=
    isProbabilityMeasure_vdfapMeasure d hu (add_pos hlam₁ hlam₂)
  refine Measure.ext_of_charFun (funext fun ω ↦ ?_)
  rw [charFun_conv, charFun_vdfapMeasure_eq_exp d hu hlam₁,
    charFun_vdfapMeasure_eq_exp d hu hlam₂,
    charFun_vdfapMeasure_eq_exp d hu (add_pos hlam₁ hlam₂), ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **Weak Stability Property for VDFAP** (independent random vectors form): if
`N₁ ~ VDFAP^{(d)}(u, lam₁)` and `N₂ ~ VDFAP^{(d)}(u, lam₂)` are independent with the same
normalized drift `u`, then `N₁ + N₂ ~ VDFAP^{(d)}(u, lam₁ + lam₂)`. -/
theorem indepFun_add_vdfapMeasure {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] (d : ℕ) {u lam₁ lam₂ : ℝ} (hu : u ≠ 0)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {N₁ N₂ : Ω → EuclideanSpace ℝ (Fin d)}
    (hN₁ : AEMeasurable N₁ ℙ) (hN₂ : AEMeasurable N₂ ℙ)
    (hindep : N₁ ⟂ᵢ[ℙ] N₂)
    (hlaw₁ : Measure.map N₁ ℙ = vdfapMeasure d u lam₁)
    (hlaw₂ : Measure.map N₂ ℙ = vdfapMeasure d u lam₂) :
    Measure.map (fun ω ↦ N₁ ω + N₂ ω) ℙ = vdfapMeasure d u (lam₁ + lam₂) := by
  have _ : IsProbabilityMeasure (ℙ.map (fun ω ↦ N₁ ω + N₂ ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hN₁.add hN₂)).mpr inferInstance
  have _ : IsProbabilityMeasure (vdfapMeasure d u (lam₁ + lam₂)) :=
    isProbabilityMeasure_vdfapMeasure d hu (add_pos hlam₁ hlam₂)
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  have hmul := congrFun (hindep.charFun_map_fun_add_eq_mul hN₁ hN₂) ξ
  rw [hmul, Pi.mul_apply, hlaw₁, hlaw₂, charFun_vdfapMeasure_eq_exp d hu hlam₁,
    charFun_vdfapMeasure_eq_exp d hu hlam₂,
    charFun_vdfapMeasure_eq_exp d hu (add_pos hlam₁ hlam₂), ← Complex.exp_add]
  congr 1; push_cast; ring

end WeakStability

end Papers.arxiv_2306_08353
end
