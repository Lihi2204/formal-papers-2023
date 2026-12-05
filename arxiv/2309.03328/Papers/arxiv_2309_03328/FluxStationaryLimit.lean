module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Humberto C. F. Lemos, Emmanuel Pereira,
   "Heat Current Properties of a Rotor Chain Type Model with Next-Nearest-Neighbor
   Interactions", arXiv:2309.03328 (v1), https://arxiv.org/abs/2309.03328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03328.Model
public import Papers.arxiv_2309_03328.OrnsteinUhlenbeck
public import Papers.arxiv_2309_03328.OrnsteinUhlenbeckCovariance
import PaperLib.Probability.Distributions.GaussianTrigonometric
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Third-Order Stein–Wick Identities, Sylvester Integrals, and OU Stationary Limits

Supporting probabilistic and matrix-analytic machinery for Section 2 (Eqs. (27)–(35)) of
`arXiv:2309.03328v1`:

1. Third-order Gaussian Stein–Wick trigonometric identities for `U * V₁ * V₂ * sin Z` and
   `U * V₁ * V₂ * sin X * cos Y`.
2. Explicit `2 × 2` Sylvester matrix solutions `sylvesterSiteSol` solving
   `A_{(a)} Y + Y A_{(b)}ᵀ = C_{(a)} E_{c₁,c₂} C_{(b)}ᵀ` and the corresponding `0` to `∞`
   double Ornstein–Uhlenbeck covariance integrals.
3. Fubini covariance extraction, Carathéodory joint measurability of `ouDuhamelProcess`, and
   dominated-convergence extraction of `t → ∞` and low-temperature `τ → 0⁺` limits.
-/

namespace Papers.arxiv_2309_03328

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

public section

noncomputable section

/-! ### 1. Third-Order Gaussian Stein–Wick Trigonometric Identities -/

section ThirdOrderSteinWick

private lemma ae_eq_zero_of_var_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) (hZmean : ∫ ω, Z ω ∂P = 0)
    (hvar : Var[Z; P] = 0) : Z =ᵐ[P] fun _ ↦ (0 : ℝ) := by
  have := hZ.isProbabilityMeasure
  filter_upwards [ae_eq_integral_of_variance_eq_zero hZ.memLp_two hvar] with ω hω
  simpa [hZmean] using hω

private lemma cov_eq_zero_of_ae_zero_right {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U Z : Ω → ℝ} (hZmean : ∫ ω, Z ω ∂P = 0)
    (hZ0 : Z =ᵐ[P] fun _ ↦ (0 : ℝ)) : cov[U, Z; P] = 0 := by
  rw [covariance, hZmean]
  have h0 : (fun ω ↦ (U ω - ∫ ω', U ω' ∂P) * (Z ω - 0)) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hZ0] with ω hω; simp [hω]
  rw [integral_congr_ae h0, integral_zero]

private lemma cov_orth_proj_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U Z : Ω → ℝ} (hU : HasGaussianLaw U P) (hZ : HasGaussianLaw Z P) (hvar : Var[Z; P] ≠ 0) :
    cov[fun ω ↦ U ω - (cov[U, Z; P] / Var[Z; P]) * Z ω, Z; P] = 0 := by
  have := hZ.isProbabilityMeasure
  rw [show (fun ω ↦ U ω - (cov[U, Z; P] / Var[Z; P]) * Z ω) =
      U - fun ω ↦ (cov[U, Z; P] / Var[Z; P]) * Z ω from rfl,
    covariance_sub_left hU.memLp_two (hZ.memLp_two.const_mul _) hZ.memLp_two,
    covariance_const_mul_left, covariance_self hZ.aemeasurable, div_mul_cancel₀ _ hvar, sub_self]

private lemma integral_sub_mul_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U Z : Ω → ℝ} (hU : HasGaussianLaw U P) (hZ : HasGaussianLaw Z P)
    (hUmean : ∫ ω, U ω ∂P = 0) (hZmean : ∫ ω, Z ω ∂P = 0) (c : ℝ) :
    ∫ ω, (U ω - c * Z ω) ∂P = 0 := by
  rw [integral_sub hU.integrable (hZ.integrable.const_mul c), integral_const_mul,
    hUmean, hZmean, mul_zero, sub_zero]

private lemma integrable_pow_three_gaussianReal (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ |x| ^ 3) (gaussianReal 0 v) := by
  have h3 : MemLp (id : ℝ → ℝ) 3 (gaussianReal 0 v) :=
    (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 v)).memLp (by simp)
  simpa [Real.rpow_natCast] using h3.integrable_norm_rpow (by norm_num) (by simp)

private lemma integral_id_mul_sin_gaussianReal_id (v : ℝ≥0) :
    ∫ x : ℝ, x * Real.sin x ∂(gaussianReal 0 v) = (v : ℝ) * Real.exp (-(v : ℝ) / 2) := by
  let μ : Measure ℝ := gaussianReal 0 v
  let L : ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
  have hZZ : HasGaussianLaw (fun x : ℝ ↦ (x, x)) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun L
  have hm : ∫ x : ℝ, x ∂μ = 0 := by simp [μ]
  have hcov : cov[fun x : ℝ ↦ x, fun x : ℝ ↦ x; μ] = (v : ℝ) := by
    rw [covariance_self (by fun_prop)]; simp [μ]
  have h := integral_mul_sin_of_hasGaussianLaw hZZ hm hm
  rw [hcov] at h
  simpa [μ] using h

private lemma integral_sq_mul_cos_gaussianReal_id (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 * Real.cos x ∂(gaussianReal 0 v) =
      ((v : ℝ) - (v : ℝ) ^ 2) * Real.exp (-(v : ℝ) / 2) := by
  let μ : Measure ℝ := gaussianReal 0 v
  let idL := ContinuousLinearMap.id ℝ ℝ
  have hZZZ : HasGaussianLaw (fun x : ℝ ↦ (x, x, x)) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (idL.prod (idL.prod idL))
  have hm : ∫ x : ℝ, x ∂μ = 0 := by simp [μ]
  have hcov : cov[fun x : ℝ ↦ x, fun x : ℝ ↦ x; μ] = (v : ℝ) := by
    rw [covariance_self (by fun_prop)]; simp [μ]
  have hvar : Var[fun x : ℝ ↦ x; μ] = (v : ℝ) := by simp [μ]
  have h := integral_mul_mul_cos_of_hasGaussianLaw hZZZ hm hm hm
  rw [hcov, hvar] at h
  rw [show (v : ℝ) - (v : ℝ) ^ 2 = (v : ℝ) - (v : ℝ) * (v : ℝ) by ring, ← h]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

private lemma integral_cube_mul_sin_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 3 * Real.sin x ∂(gaussianReal 0 v) =
      (3 * (v : ℝ) ^ 2 - (v : ℝ) ^ 3) * Real.exp (-(v : ℝ) / 2) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 * Real.sin x
  have hderiv : deriv f = fun x ↦ 2 * x * Real.sin x + x ^ 2 * Real.cos x := by
    ext x
    have hd : HasDerivAt f ((2 * x) * Real.sin x + x ^ 2 * Real.cos x) x :=
      ((hasDerivAt_pow 2 x).congr_deriv (by ring)).mul (Real.hasDerivAt_sin x)
    exact hd.deriv
  have hxf : Integrable (fun x : ℝ ↦ (x - 0) * f x) (gaussianReal 0 v) := by
    refine (integrable_pow_three_gaussianReal v).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
    simp only [f, sub_zero, Real.norm_eq_abs, abs_mul, abs_pow]
    calc |x| * (|x| ^ 2 * |Real.sin x|) ≤ |x| * (|x| ^ 2 * 1) := by
          gcongr; exact Real.abs_sin_le_one x
      _ = |x| ^ 3 := by ring
  have hi_xsin : Integrable (fun x : ℝ ↦ x * Real.sin x) (gaussianReal 0 v) :=
    integrable_mul_sin_of_hasGaussianLaw (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 v))
      measurable_id.aemeasurable
  have hi_x2cos : Integrable (fun x : ℝ ↦ x ^ 2 * Real.cos x) (gaussianReal 0 v) := by
    have h := integrable_mul_mul_cos_of_hasGaussianLaw
      (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 v))
      (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 v)) measurable_id.aemeasurable
    exact h.congr (.of_forall fun x ↦ by dsimp; ring)
  have hdf : Integrable (deriv f) (gaussianReal 0 v) := by
    rw [hderiv]
    exact (hi_xsin.const_mul 2).congr (.of_forall fun x ↦ by ring) |>.add hi_x2cos
  have hibp := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
    0 v f (by fun_prop) hxf hdf
  have hlhs : (fun x : ℝ ↦ (x - 0) * f x) = fun x ↦ x ^ 3 * Real.sin x := by
    ext x; simp [f]; ring
  rw [hlhs, hderiv] at hibp
  have hi_2xsin : Integrable (fun x : ℝ ↦ 2 * x * Real.sin x) (gaussianReal 0 v) :=
    (hi_xsin.const_mul 2).congr (.of_forall fun x ↦ by ring)
  rw [integral_add hi_2xsin hi_x2cos] at hibp
  have h2xsin_eq : ∫ x : ℝ, 2 * x * Real.sin x ∂(gaussianReal 0 v) =
      2 * ∫ x : ℝ, x * Real.sin x ∂(gaussianReal 0 v) := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [h2xsin_eq, integral_id_mul_sin_gaussianReal_id v,
    integral_sq_mul_cos_gaussianReal_id v] at hibp
  rw [hibp]; ring

private lemma abs_mul_mul_le_sum_cube (a b c : ℝ) :
    |a * b * c| ≤ |a| ^ 3 + |b| ^ 3 + |c| ^ 3 := by
  let x := |a|
  let y := |b|
  let z := |c|
  have hx : 0 ≤ x := abs_nonneg a
  have hy : 0 ≤ y := abs_nonneg b
  have hz : 0 ≤ z := abs_nonneg c
  have h1 : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by positivity
  have h2 : 0 ≤ x * y * z := by positivity
  rw [abs_mul, abs_mul]
  change x * y * z ≤ x ^ 3 + y ^ 3 + z ^ 3
  nlinarith

/-- Integrability of `U ω * V₁ ω * V₂ ω * Real.sin (Z ω)` when `U, V₁, V₂` are Gaussian and
`Z` is a.e. measurable. -/
theorem integrable_mul_mul_mul_sin_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U V₁ V₂ Z : Ω → ℝ}
    (hU : HasGaussianLaw U P) (hV1 : HasGaussianLaw V₁ P) (hV2 : HasGaussianLaw V₂ P)
    (hZ : AEMeasurable Z P) :
    Integrable (fun ω ↦ U ω * V₁ ω * V₂ ω * Real.sin (Z ω)) P := by
  have := hU.isProbabilityMeasure
  have hU3 : Integrable (fun ω ↦ |U ω| ^ 3) P := by
    simpa [Real.rpow_natCast] using (hU.memLp (p := 3) (by simp)).integrable_norm_rpow
      (by norm_num) (by simp)
  have hV13 : Integrable (fun ω ↦ |V₁ ω| ^ 3) P := by
    simpa [Real.rpow_natCast] using (hV1.memLp (p := 3) (by simp)).integrable_norm_rpow
      (by norm_num) (by simp)
  have hV23 : Integrable (fun ω ↦ |V₂ ω| ^ 3) P := by
    simpa [Real.rpow_natCast] using (hV2.memLp (p := 3) (by simp)).integrable_norm_rpow
      (by norm_num) (by simp)
  refine ((hU3.add hV13).add hV23).mono'
    (((hU.aemeasurable.mul hV1.aemeasurable).mul
      hV2.aemeasurable).mul hZ.sin).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |U ω * V₁ ω * V₂ ω| * |Real.sin (Z ω)|
      ≤ |U ω * V₁ ω * V₂ ω| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
    _ = |U ω * V₁ ω * V₂ ω| := mul_one _
    _ ≤ |U ω| ^ 3 + |V₁ ω| ^ 3 + |V₂ ω| ^ 3 := abs_mul_mul_le_sum_cube _ _ _

private lemma integral_triple_prod_sin_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W₁ W₂ W₃ Z : Ω → ℝ} (hW1 : HasGaussianLaw W₁ P) (hW2 : HasGaussianLaw W₂ P)
    (hW3 : HasGaussianLaw W₃ P) (hZ : HasGaussianLaw Z P) (hZmean : ∫ ω, Z ω ∂P = 0)
    (hindep : IndepFun (fun ω ↦ (W₁ ω, W₂ ω, W₃ ω)) Z P) :
    ∫ ω, W₁ ω * W₂ ω * W₃ ω * Real.sin (Z ω) ∂P = 0 := by
  have := hZ.isProbabilityMeasure
  have hind := hindep.comp (φ := fun p : ℝ × ℝ × ℝ ↦ p.1 * p.2.1 * p.2.2)
    (ψ := Real.sin) (by fun_prop) Real.measurable_sin
  have hm : ∫ ω, W₁ ω * W₂ ω * W₃ ω * Real.sin (Z ω) ∂P =
      (∫ ω, W₁ ω * W₂ ω * W₃ ω ∂P) * ∫ ω, Real.sin (Z ω) ∂P := by
    simpa [Function.comp_def] using hind.integral_mul_eq_mul_integral
      (((hW1.aemeasurable.aestronglyMeasurable.mul hW2.aemeasurable.aestronglyMeasurable).mul
        hW3.aemeasurable.aestronglyMeasurable))
      hZ.aemeasurable.sin.aestronglyMeasurable
  rw [hm, integral_sin_of_hasGaussianLaw_centered hZ hZmean, mul_zero]

private lemma integral_prod_perp_mul_Z_sin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W₁ W₂ Z : Ω → ℝ} (hW1 : HasGaussianLaw W₁ P) (hW2 : HasGaussianLaw W₂ P)
    (hZ : HasGaussianLaw Z P) (hW1mean : ∫ ω, W₁ ω ∂P = 0) (hW2mean : ∫ ω, W₂ ω ∂P = 0)
    (hZmean : ∫ ω, Z ω ∂P = 0) (hindep : IndepFun (fun ω ↦ (W₁ ω, W₂ ω)) Z P) :
    ∫ ω, W₁ ω * W₂ ω * (Z ω * Real.sin (Z ω)) ∂P =
      cov[W₁, W₂; P] * Var[Z; P] * Real.exp (-Var[Z; P] / 2) := by
  have := hZ.isProbabilityMeasure
  have hind := hindep.comp (φ := fun p : ℝ × ℝ ↦ p.1 * p.2)
    (ψ := fun z : ℝ ↦ z * Real.sin z) (by fun_prop) (by fun_prop)
  have hm : ∫ ω, (W₁ ω * W₂ ω) * (Z ω * Real.sin (Z ω)) ∂P =
      (∫ ω, W₁ ω * W₂ ω ∂P) * ∫ ω, Z ω * Real.sin (Z ω) ∂P := by
    simpa [Function.comp_def] using hind.integral_mul_eq_mul_integral
      (hW1.aemeasurable.aestronglyMeasurable.mul hW2.aemeasurable.aestronglyMeasurable)
      (hZ.aemeasurable.mul hZ.aemeasurable.sin).aestronglyMeasurable
  have hcov : ∫ ω, W₁ ω * W₂ ω ∂P = cov[W₁, W₂; P] := by
    rw [covariance_eq_sub hW1.memLp_two hW2.memLp_two, hW1mean, hW2mean, mul_zero, sub_zero]; rfl
  have hZsin : ∫ ω, Z ω * Real.sin (Z ω) ∂P = Var[Z; P] * Real.exp (-Var[Z; P] / 2) := by
    have hmap : ∫ ω, Z ω * Real.sin (Z ω) ∂P = ∫ x, x * Real.sin x ∂(P.map Z) := by
      rw [integral_map hZ.aemeasurable (by fun_prop)]
    rw [hmap, hZ.map_eq_gaussianReal, hZmean, integral_id_mul_sin_gaussianReal_id,
      Real.coe_toNNReal _ (variance_nonneg Z P)]
  rw [hm, hcov, hZsin, mul_assoc]

private lemma integral_perp_mul_Z_sq_sin_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W Z : Ω → ℝ} (hW : HasGaussianLaw W P) (hZ : HasGaussianLaw Z P)
    (hWmean : ∫ ω, W ω ∂P = 0) (hindep : IndepFun W Z P) :
    ∫ ω, W ω * (Z ω ^ 2 * Real.sin (Z ω)) ∂P = 0 := by
  have hind := hindep.comp (φ := id) (ψ := fun z : ℝ ↦ z ^ 2 * Real.sin z)
    measurable_id (by fun_prop)
  have hm : ∫ ω, W ω * (Z ω ^ 2 * Real.sin (Z ω)) ∂P =
      (∫ ω, W ω ∂P) * ∫ ω, Z ω ^ 2 * Real.sin (Z ω) ∂P := by
    simpa [Function.comp_def] using hind.integral_mul_eq_mul_integral
      hW.aemeasurable.aestronglyMeasurable
      ((hZ.aemeasurable.pow_const 2).mul hZ.aemeasurable.sin).aestronglyMeasurable
  rw [hm, hWmean, zero_mul]

/-- Third-order Gaussian Stein–Wick identity: for centered jointly Gaussian `(U, V₁, V₂, Z)`,
`∫ ω, U ω * V₁ ω * V₂ ω * Real.sin (Z ω) ∂P =
(cov[U, Z; P] * cov[V₁, V₂; P] + cov[V₁, Z; P] * cov[U, V₂; P] +
  cov[V₂, Z; P] * cov[U, V₁; P] - cov[U, Z; P] * cov[V₁, Z; P] * cov[V₂, Z; P]) *
  Real.exp (-Var[Z; P] / 2)`. -/
theorem integral_mul_mul_mul_sin_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U V₁ V₂ Z : Ω → ℝ}
    (hUV12Z : HasGaussianLaw (fun ω ↦ ((U ω, V₁ ω), (V₂ ω, Z ω))) P)
    (hUmean : ∫ ω, U ω ∂P = 0) (hV1mean : ∫ ω, V₁ ω ∂P = 0)
    (hV2mean : ∫ ω, V₂ ω ∂P = 0) (hZmean : ∫ ω, Z ω ∂P = 0) :
    ∫ ω, U ω * V₁ ω * V₂ ω * Real.sin (Z ω) ∂P =
      (cov[U, Z; P] * cov[V₁, V₂; P] + cov[V₁, Z; P] * cov[U, V₂; P] +
        cov[V₂, Z; P] * cov[U, V₁; P] -
        cov[U, Z; P] * cov[V₁, Z; P] * cov[V₂, Z; P]) *
        Real.exp (-Var[Z; P] / 2) := by
  have := hUV12Z.isProbabilityMeasure
  have hU : HasGaussianLaw U P := hUV12Z.fst.fst
  have hV1 : HasGaussianLaw V₁ P := hUV12Z.fst.snd
  have hV2 : HasGaussianLaw V₂ P := hUV12Z.snd.fst
  have hZ : HasGaussianLaw Z P := hUV12Z.snd.snd
  by_cases hvar : Var[Z; P] = 0
  · have hZ0 : Z =ᵐ[P] fun _ ↦ (0 : ℝ) := ae_eq_zero_of_var_eq_zero hZ hZmean hvar
    have hcovU0 : cov[U, Z; P] = 0 := cov_eq_zero_of_ae_zero_right hZmean hZ0
    have hcovV10 : cov[V₁, Z; P] = 0 := cov_eq_zero_of_ae_zero_right hZmean hZ0
    have hcovV20 : cov[V₂, Z; P] = 0 := cov_eq_zero_of_ae_zero_right hZmean hZ0
    have hlhs : (fun ω ↦ U ω * V₁ ω * V₂ ω * Real.sin (Z ω)) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hZ0] with ω hω; simp [hω]
    rw [integral_congr_ae hlhs, integral_zero, hcovU0, hcovV10, hcovV20]
    ring
  · let a : ℝ := cov[U, Z; P] / Var[Z; P]
    let b : ℝ := cov[V₁, Z; P] / Var[Z; P]
    let c : ℝ := cov[V₂, Z; P] / Var[Z; P]
    let Uperp : Ω → ℝ := fun ω ↦ U ω - a * Z ω
    let V1perp : Ω → ℝ := fun ω ↦ V₁ ω - b * Z ω
    let V2perp : Ω → ℝ := fun ω ↦ V₂ ω - c * Z ω
    let pU := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
    let pV1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
    let pV2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
    let pZ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
    have hPerpZ : HasGaussianLaw (fun ω ↦ ((Uperp ω, V1perp ω, V2perp ω), Z ω)) P := by
      simpa [pU, pV1, pV2, pZ, Uperp, V1perp, V2perp] using
        hUV12Z.map_fun (((pU - a • pZ).prod ((pV1 - b • pZ).prod (pV2 - c • pZ))).prod pZ)
    have hUp : HasGaussianLaw Uperp P := hPerpZ.fst.fst
    have hV1p : HasGaussianLaw V1perp P := hPerpZ.fst.snd.fst
    have hV2p : HasGaussianLaw V2perp P := hPerpZ.fst.snd.snd
    have hcovUp : cov[Uperp, Z; P] = 0 := cov_orth_proj_zero hU hZ hvar
    have hcovV1p : cov[V1perp, Z; P] = 0 := cov_orth_proj_zero hV1 hZ hvar
    have hcovV2p : cov[V2perp, Z; P] = 0 := cov_orth_proj_zero hV2 hZ hvar
    have hindep : IndepFun (fun ω ↦ (Uperp ω, V1perp ω, V2perp ω)) Z P := by
      refine hPerpZ.indepFun_of_covariance_strongDual fun L₁ L₂ ↦ ?_
      have hL1 : L₁ ∘ (fun ω ↦ (Uperp ω, V1perp ω, V2perp ω)) =
          (fun ω ↦ L₁ (1, 0, 0) * Uperp ω) +
            ((fun ω ↦ L₁ (0, 1, 0) * V1perp ω) + (fun ω ↦ L₁ (0, 0, 1) * V2perp ω)) := by
        ext ω
        have hdecomp : ((Uperp ω, V1perp ω, V2perp ω) : ℝ × ℝ × ℝ) =
            Uperp ω • (1, 0, 0) + (V1perp ω • (0, 1, 0) + V2perp ω • (0, 0, 1)) := by
          ext <;> simp
        simp only [Function.comp_apply, Pi.add_apply]
        conv_lhs => rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_comm (Uperp ω), mul_comm (V1perp ω),
          mul_comm (V2perp ω)]
      have hL2 : L₂ ∘ Z = fun ω ↦ L₂ 1 * Z ω := by
        ext ω
        have hz : Z ω = Z ω • (1 : ℝ) := by simp
        simp only [Function.comp_apply]
        conv_lhs => rw [hz, map_smul, smul_eq_mul, mul_comm]
      rw [hL1, hL2,
        covariance_add_left (hUp.memLp_two.const_mul _)
          ((hV1p.memLp_two.const_mul _).add (hV2p.memLp_two.const_mul _))
          (hZ.memLp_two.const_mul _),
        covariance_add_left (hV1p.memLp_two.const_mul _) (hV2p.memLp_two.const_mul _)
          (hZ.memLp_two.const_mul _),
        covariance_const_mul_left, covariance_const_mul_left, covariance_const_mul_left,
        covariance_const_mul_right, covariance_const_mul_right, covariance_const_mul_right,
        hcovUp, hcovV1p, hcovV2p]
      ring
    have hUp_mean : ∫ ω, Uperp ω ∂P = 0 := integral_sub_mul_zero hU hZ hUmean hZmean a
    have hV1p_mean : ∫ ω, V1perp ω ∂P = 0 := integral_sub_mul_zero hV1 hZ hV1mean hZmean b
    have hV2p_mean : ∫ ω, V2perp ω ∂P = 0 := integral_sub_mul_zero hV2 hZ hV2mean hZmean c
    have hcov_proj {X Y : Ω → ℝ} (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P) :
        cov[fun ω ↦ X ω - (cov[X, Z; P] / Var[Z; P]) * Z ω,
            fun ω ↦ Y ω - (cov[Y, Z; P] / Var[Z; P]) * Z ω; P] =
          cov[X, Y; P] - cov[X, Z; P] * cov[Y, Z; P] / Var[Z; P] := by
      rw [show (fun ω ↦ X ω - (cov[X, Z; P] / Var[Z; P]) * Z ω) =
          X - fun ω ↦ (cov[X, Z; P] / Var[Z; P]) * Z ω from rfl,
        show (fun ω ↦ Y ω - (cov[Y, Z; P] / Var[Z; P]) * Z ω) =
          Y - fun ω ↦ (cov[Y, Z; P] / Var[Z; P]) * Z ω from rfl,
        covariance_sub_sub hX.memLp_two (hZ.memLp_two.const_mul _) hY.memLp_two
          (hZ.memLp_two.const_mul _),
        covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_left,
        covariance_const_mul_right, covariance_self hZ.aemeasurable, covariance_comm Z Y]
      field_simp [hvar]; ring
    have hcov_uv1 : cov[Uperp, V1perp; P] =
        cov[U, V₁; P] - cov[U, Z; P] * cov[V₁, Z; P] / Var[Z; P] := hcov_proj hU hV1
    have hcov_uv2 : cov[Uperp, V2perp; P] =
        cov[U, V₂; P] - cov[U, Z; P] * cov[V₂, Z; P] / Var[Z; P] := hcov_proj hU hV2
    have hcov_v1v2 : cov[V1perp, V2perp; P] =
        cov[V₁, V₂; P] - cov[V₁, Z; P] * cov[V₂, Z; P] / Var[Z; P] := hcov_proj hV1 hV2
    have h1 := integral_triple_prod_sin_eq_zero hUp hV1p hV2p hZ hZmean hindep
    have hind_12 : IndepFun (fun ω ↦ (Uperp ω, V1perp ω)) Z P :=
      hindep.comp (φ := fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1)) (ψ := id) (by fun_prop) measurable_id
    have hind_13 : IndepFun (fun ω ↦ (Uperp ω, V2perp ω)) Z P :=
      hindep.comp (φ := fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.2)) (ψ := id) (by fun_prop) measurable_id
    have hind_23 : IndepFun (fun ω ↦ (V1perp ω, V2perp ω)) Z P :=
      hindep.comp (φ := fun p : ℝ × ℝ × ℝ ↦ (p.2.1, p.2.2)) (ψ := id) (by fun_prop) measurable_id
    have h2 := integral_prod_perp_mul_Z_sin hUp hV1p hZ hUp_mean hV1p_mean hZmean hind_12
    have h3 := integral_prod_perp_mul_Z_sin hUp hV2p hZ hUp_mean hV2p_mean hZmean hind_13
    have h4 := integral_prod_perp_mul_Z_sin hV1p hV2p hZ hV1p_mean hV2p_mean hZmean hind_23
    have h5 := integral_perp_mul_Z_sq_sin_eq_zero hUp hZ hUp_mean
      (hindep.comp (φ := fun p : ℝ × ℝ × ℝ ↦ p.1) (ψ := id) measurable_fst measurable_id)
    have h6 := integral_perp_mul_Z_sq_sin_eq_zero hV1p hZ hV1p_mean
      (hindep.comp (φ := fun p : ℝ × ℝ × ℝ ↦ p.2.1) (ψ := id)
        (measurable_fst.comp measurable_snd) measurable_id)
    have h7 := integral_perp_mul_Z_sq_sin_eq_zero hV2p hZ hV2p_mean
      (hindep.comp (φ := fun p : ℝ × ℝ × ℝ ↦ p.2.2) (ψ := id)
        (measurable_snd.comp measurable_snd) measurable_id)
    have h8 : ∫ ω, Z ω ^ 3 * Real.sin (Z ω) ∂P =
        (3 * Var[Z; P] ^ 2 - Var[Z; P] ^ 3) * Real.exp (-Var[Z; P] / 2) := by
      have hmap : ∫ ω, Z ω ^ 3 * Real.sin (Z ω) ∂P = ∫ x, x ^ 3 * Real.sin x ∂(P.map Z) := by
        rw [integral_map hZ.aemeasurable (by fun_prop)]
      rw [hmap, hZ.map_eq_gaussianReal, hZmean, integral_cube_mul_sin_gaussianReal,
        Real.coe_toNNReal _ (variance_nonneg Z P)]
    let f1 : Ω → ℝ := fun ω ↦ Uperp ω * V1perp ω * V2perp ω * Real.sin (Z ω)
    let f2 : Ω → ℝ := fun ω ↦ c * (Uperp ω * V1perp ω * (Z ω * Real.sin (Z ω)))
    let f3 : Ω → ℝ := fun ω ↦ b * (Uperp ω * V2perp ω * (Z ω * Real.sin (Z ω)))
    let f4 : Ω → ℝ := fun ω ↦ a * (V1perp ω * V2perp ω * (Z ω * Real.sin (Z ω)))
    let f5 : Ω → ℝ := fun ω ↦ (b * c) * (Uperp ω * (Z ω ^ 2 * Real.sin (Z ω)))
    let f6 : Ω → ℝ := fun ω ↦ (a * c) * (V1perp ω * (Z ω ^ 2 * Real.sin (Z ω)))
    let f7 : Ω → ℝ := fun ω ↦ (a * b) * (V2perp ω * (Z ω ^ 2 * Real.sin (Z ω)))
    let f8 : Ω → ℝ := fun ω ↦ (a * b * c) * (Z ω ^ 3 * Real.sin (Z ω))
    have hi_mul {A B C : Ω → ℝ} (hA : HasGaussianLaw A P) (hB : HasGaussianLaw B P)
        (hC : HasGaussianLaw C P) (k : ℝ) :
        Integrable (fun ω ↦ k * (A ω * B ω * C ω * Real.sin (Z ω))) P :=
      (integrable_mul_mul_mul_sin_of_hasGaussianLaw hA hB hC hZ.aemeasurable).const_mul k
    have hi1 : Integrable f1 P :=
      integrable_mul_mul_mul_sin_of_hasGaussianLaw hUp hV1p hV2p hZ.aemeasurable
    have hi2 : Integrable f2 P :=
      (hi_mul hUp hV1p hZ c).congr (.of_forall fun ω ↦ by dsimp [f2]; ring)
    have hi3 : Integrable f3 P :=
      (hi_mul hUp hV2p hZ b).congr (.of_forall fun ω ↦ by dsimp [f3]; ring)
    have hi4 : Integrable f4 P :=
      (hi_mul hV1p hV2p hZ a).congr (.of_forall fun ω ↦ by dsimp [f4]; ring)
    have hi5 : Integrable f5 P :=
      (hi_mul hUp hZ hZ (b * c)).congr (.of_forall fun ω ↦ by dsimp [f5]; ring)
    have hi6 : Integrable f6 P :=
      (hi_mul hV1p hZ hZ (a * c)).congr (.of_forall fun ω ↦ by dsimp [f6]; ring)
    have hi7 : Integrable f7 P :=
      (hi_mul hV2p hZ hZ (a * b)).congr (.of_forall fun ω ↦ by dsimp [f7]; ring)
    have hi8 : Integrable f8 P :=
      (hi_mul hZ hZ hZ (a * b * c)).congr (.of_forall fun ω ↦ by dsimp [f8]; ring)
    have ha {u v : Ω → ℝ} (hu : Integrable u P) (hv : Integrable v P) :
        Integrable (fun ω ↦ u ω + v ω) P := hu.add hv
    have hsplit : (fun ω ↦ U ω * V₁ ω * V₂ ω * Real.sin (Z ω)) = fun ω ↦
        ((((((f1 ω + f2 ω) + f3 ω) + f4 ω) + f5 ω) + f6 ω) + f7 ω) + f8 ω := by
      ext ω; simp only [f1, f2, f3, f4, f5, f6, f7, f8, Uperp, V1perp, V2perp]; ring
    rw [hsplit, integral_add (ha (ha (ha (ha (ha (ha hi1 hi2) hi3) hi4) hi5) hi6) hi7) hi8,
      integral_add (ha (ha (ha (ha (ha hi1 hi2) hi3) hi4) hi5) hi6) hi7,
      integral_add (ha (ha (ha (ha hi1 hi2) hi3) hi4) hi5) hi6,
      integral_add (ha (ha (ha hi1 hi2) hi3) hi4) hi5,
      integral_add (ha (ha hi1 hi2) hi3) hi4, integral_add (ha hi1 hi2) hi3, integral_add hi1 hi2]
    dsimp only [f1, f2, f3, f4, f5, f6, f7, f8]
    rw [h1, integral_const_mul, h2, integral_const_mul, h3, integral_const_mul, h4,
      integral_const_mul, h5, integral_const_mul, h6, integral_const_mul, h7, integral_const_mul,
      h8, hcov_uv1, hcov_uv2, hcov_v1v2]
    simp only [mul_zero, add_zero, zero_add, a, b, c]
    field_simp [hvar]; ring

/-- Integrability of `U ω * V₁ ω * V₂ ω * Real.sin (X ω) * Real.cos (Y ω)` when `U, V₁, V₂` are
Gaussian and `X, Y` are a.e. measurable. -/
theorem integrable_mul_mul_mul_sin_mul_cos_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U V₁ V₂ X Y : Ω → ℝ}
    (hU : HasGaussianLaw U P) (hV1 : HasGaussianLaw V₁ P) (hV2 : HasGaussianLaw V₂ P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    Integrable (fun ω ↦ U ω * V₁ ω * V₂ ω * Real.sin (X ω) * Real.cos (Y ω)) P := by
  have hi := integrable_mul_mul_mul_sin_of_hasGaussianLaw hU hV1 hV2 hX
  refine hi.norm.mono' (((((hU.aemeasurable.mul hV1.aemeasurable).mul hV2.aemeasurable).mul
    hX.sin).mul hY.cos).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Third-order Gaussian Stein–Wick identity for `U * V₁ * V₂ * sin X * cos Y`. -/
theorem integral_mul_mul_mul_sin_mul_cos_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U V₁ V₂ X Y : Ω → ℝ}
    (hUV12XY : HasGaussianLaw (fun ω ↦ ((U ω, V₁ ω, V₂ ω), (X ω, Y ω))) P)
    (hUmean : ∫ ω, U ω ∂P = 0) (hV1mean : ∫ ω, V₁ ω ∂P = 0)
    (hV2mean : ∫ ω, V₂ ω ∂P = 0) (hXmean : ∫ ω, X ω ∂P = 0)
    (hYmean : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, U ω * V₁ ω * V₂ ω * Real.sin (X ω) * Real.cos (Y ω) ∂P =
      (1 / 2 : ℝ) *
        (((cov[U, X; P] + cov[U, Y; P]) * cov[V₁, V₂; P] +
            (cov[V₁, X; P] + cov[V₁, Y; P]) * cov[U, V₂; P] +
            (cov[V₂, X; P] + cov[V₂, Y; P]) * cov[U, V₁; P] -
            (cov[U, X; P] + cov[U, Y; P]) * (cov[V₁, X; P] + cov[V₁, Y; P]) *
              (cov[V₂, X; P] + cov[V₂, Y; P])) *
          Real.exp (-(Var[X; P] + 2 * cov[X, Y; P] + Var[Y; P]) / 2) +
        ((cov[U, X; P] - cov[U, Y; P]) * cov[V₁, V₂; P] +
            (cov[V₁, X; P] - cov[V₁, Y; P]) * cov[U, V₂; P] +
            (cov[V₂, X; P] - cov[V₂, Y; P]) * cov[U, V₁; P] -
            (cov[U, X; P] - cov[U, Y; P]) * (cov[V₁, X; P] - cov[V₁, Y; P]) *
              (cov[V₂, X; P] - cov[V₂, Y; P])) *
          Real.exp (-(Var[X; P] - 2 * cov[X, Y; P] + Var[Y; P]) / 2)) := by
  have := hUV12XY.isProbabilityMeasure
  let q1 := ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)
  let q2 := ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)
  let pU := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp q1
  let pV1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp q1
  let pV2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp q1
  let pX := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp q2
  let pY := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp q2
  have hU : HasGaussianLaw U P := by simpa [pU, q1] using hUV12XY.map_fun pU
  have hV1 : HasGaussianLaw V₁ P := by simpa [pV1, q1] using hUV12XY.map_fun pV1
  have hV2 : HasGaussianLaw V₂ P := by simpa [pV2, q1] using hUV12XY.map_fun pV2
  have hX : HasGaussianLaw X P := by simpa [pX, q2] using hUV12XY.map_fun pX
  have hY : HasGaussianLaw Y P := by simpa [pY, q2] using hUV12XY.map_fun pY
  have hadd : HasGaussianLaw (fun ω ↦ ((U ω, V₁ ω), (V₂ ω, X ω + Y ω))) P := by
    simpa [pU, pV1, pV2, pX, pY, q1, q2] using
      hUV12XY.map_fun ((pU.prod pV1).prod (pV2.prod (pX + pY)))
  have hsub : HasGaussianLaw (fun ω ↦ ((U ω, V₁ ω), (V₂ ω, X ω - Y ω))) P := by
    simpa [pU, pV1, pV2, pX, pY, q1, q2] using
      hUV12XY.map_fun ((pU.prod pV1).prod (pV2.prod (pX - pY)))
  have hadd_mean : ∫ ω, (X ω + Y ω) ∂P = 0 := by
    rw [integral_add hX.integrable hY.integrable, hXmean, hYmean, add_zero]
  have hsub_mean : ∫ ω, (X ω - Y ω) ∂P = 0 := by
    rw [integral_sub hX.integrable hY.integrable, hXmean, hYmean, sub_zero]
  let g1 : Ω → ℝ := fun ω ↦ U ω * V₁ ω * V₂ ω * Real.sin (X ω + Y ω)
  let g2 : Ω → ℝ := fun ω ↦ U ω * V₁ ω * V₂ ω * Real.sin (X ω - Y ω)
  have hg1 : Integrable g1 P :=
    integrable_mul_mul_mul_sin_of_hasGaussianLaw hU hV1 hV2 (hX.aemeasurable.add hY.aemeasurable)
  have hg2 : Integrable g2 P :=
    integrable_mul_mul_mul_sin_of_hasGaussianLaw hU hV1 hV2 (hX.aemeasurable.sub hY.aemeasurable)
  have hfun : (fun ω ↦ U ω * V₁ ω * V₂ ω * Real.sin (X ω) * Real.cos (Y ω)) =
      fun ω ↦ (1 / 2 : ℝ) * (g1 ω + g2 ω) := by
    ext ω
    have htrig : Real.sin (X ω) * Real.cos (Y ω) =
        (1 / 2 : ℝ) * (Real.sin (X ω + Y ω) + Real.sin (X ω - Y ω)) := by
      rw [Real.sin_add, Real.sin_sub]; ring
    calc U ω * V₁ ω * V₂ ω * Real.sin (X ω) * Real.cos (Y ω)
        = U ω * V₁ ω * V₂ ω * (Real.sin (X ω) * Real.cos (Y ω)) := by ring
      _ = (1 / 2 : ℝ) * (g1 ω + g2 ω) := by rw [htrig]; dsimp [g1, g2]; ring
  rw [hfun, integral_const_mul, integral_add hg1 hg2]
  have he1 : ∫ ω, g1 ω ∂P = _ :=
    integral_mul_mul_mul_sin_of_hasGaussianLaw hadd hUmean hV1mean hV2mean hadd_mean
  have he2 : ∫ ω, g2 ω ∂P = _ :=
    integral_mul_mul_mul_sin_of_hasGaussianLaw hsub hUmean hV1mean hV2mean hsub_mean
  rw [he1, he2, show (fun ω ↦ X ω + Y ω) = X + Y from rfl,
    show (fun ω ↦ X ω - Y ω) = X - Y from rfl,
    covariance_add_right hU.memLp_two hX.memLp_two hY.memLp_two,
    covariance_add_right hV1.memLp_two hX.memLp_two hY.memLp_two,
    covariance_add_right hV2.memLp_two hX.memLp_two hY.memLp_two,
    covariance_sub_right hU.memLp_two hX.memLp_two hY.memLp_two,
    covariance_sub_right hV1.memLp_two hX.memLp_two hY.memLp_two,
    covariance_sub_right hV2.memLp_two hX.memLp_two hY.memLp_two,
    variance_add hX.memLp_two hY.memLp_two,
    variance_sub hX.memLp_two hY.memLp_two]

end ThirdOrderSteinWick

/-! ### 2. `2 × 2` Sylvester Matrix Equations and Double-OU Stationary Integrals -/

section SylvesterDoubleOU

/-- Explicit solution `Y` to the unit `2 × 2` Sylvester equation
`siteBlockA m₁ M₁ ζ₁ * Y + Y * (siteBlockA m₂ M₂ ζ₂)ᵀ = E_{c₁, c₂}`. -/
def sylvesterUnitSol (m₁ M₁ ζ₁ m₂ M₂ ζ₂ : ℝ) (c₁ c₂ : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  let ω₁ := M₁ / m₁
  let ω₂ := M₂ / m₂
  let D := (ζ₁ + ζ₂) * (ζ₂ * ω₁ + ζ₁ * ω₂) + (ω₁ - ω₂) ^ 2
  if c₁ = 0 then
    if c₂ = 0 then
      Matrix.of ![![(ζ₁ * ω₁ + ζ₂ * ω₂ + ζ₁ * ζ₂ * (ζ₁ + ζ₂)) / D,
        M₂ * ((ω₁ - ω₂) - ζ₁ * (ζ₁ + ζ₂)) / D],
        ![M₁ * (-(ω₁ - ω₂) - ζ₂ * (ζ₁ + ζ₂)) / D, M₁ * M₂ * (ζ₁ + ζ₂) / D]]
    else
      Matrix.of ![![(ζ₁ * (ζ₁ + ζ₂) - (ω₁ - ω₂)) / (m₂ * D), (ζ₁ + ζ₂) * ω₁ / D],
        ![-(M₁ / m₂) * (ζ₁ + ζ₂) / D, -(ω₁ - ω₂) * M₁ / D]]
  else
    if c₂ = 0 then
      Matrix.of ![![(ζ₂ * (ζ₁ + ζ₂) + (ω₁ - ω₂)) / (m₁ * D), -(M₂ / m₁) * (ζ₁ + ζ₂) / D],
        ![(ζ₁ + ζ₂) * ω₂ / D, (ω₁ - ω₂) * M₂ / D]]
    else
      Matrix.of ![![(ζ₁ + ζ₂) / (m₁ * m₂ * D), (ω₁ - ω₂) / (m₁ * D)],
        ![-(ω₁ - ω₂) / (m₂ * D), (ζ₂ * ω₁ + ζ₁ * ω₂) / D]]

theorem sylvesterUnitSol_def :
    sylvesterUnitSol = fun (m₁ M₁ ζ₁ m₂ M₂ ζ₂ : ℝ) (c₁ c₂ : Fin 2) ↦
      let ω₁ := M₁ / m₁
      let ω₂ := M₂ / m₂
      let D := (ζ₁ + ζ₂) * (ζ₂ * ω₁ + ζ₁ * ω₂) + (ω₁ - ω₂) ^ 2
      if c₁ = 0 then
        if c₂ = 0 then
          Matrix.of ![![(ζ₁ * ω₁ + ζ₂ * ω₂ + ζ₁ * ζ₂ * (ζ₁ + ζ₂)) / D,
            M₂ * ((ω₁ - ω₂) - ζ₁ * (ζ₁ + ζ₂)) / D],
            ![M₁ * (-(ω₁ - ω₂) - ζ₂ * (ζ₁ + ζ₂)) / D, M₁ * M₂ * (ζ₁ + ζ₂) / D]]
        else
          Matrix.of ![![(ζ₁ * (ζ₁ + ζ₂) - (ω₁ - ω₂)) / (m₂ * D), (ζ₁ + ζ₂) * ω₁ / D],
            ![-(M₁ / m₂) * (ζ₁ + ζ₂) / D, -(ω₁ - ω₂) * M₁ / D]]
      else
        if c₂ = 0 then
          Matrix.of ![![(ζ₂ * (ζ₁ + ζ₂) + (ω₁ - ω₂)) / (m₁ * D), -(M₂ / m₁) * (ζ₁ + ζ₂) / D],
            ![(ζ₁ + ζ₂) * ω₂ / D, (ω₁ - ω₂) * M₂ / D]]
        else
          Matrix.of ![![(ζ₁ + ζ₂) / (m₁ * m₂ * D), (ω₁ - ω₂) / (m₁ * D)],
            ![-(ω₁ - ω₂) / (m₂ * D), (ζ₂ * ω₁ + ζ₁ * ω₂) / D]] := by rfl

@[simp]
theorem sylvesterUnitSol_apply (m₁ M₁ ζ₁ m₂ M₂ ζ₂ : ℝ) (c₁ c₂ : Fin 2) :
    sylvesterUnitSol m₁ M₁ ζ₁ m₂ M₂ ζ₂ c₁ c₂ =
      let ω₁ := M₁ / m₁
      let ω₂ := M₂ / m₂
      let D := (ζ₁ + ζ₂) * (ζ₂ * ω₁ + ζ₁ * ω₂) + (ω₁ - ω₂) ^ 2
      if c₁ = 0 then
        if c₂ = 0 then
          Matrix.of ![![(ζ₁ * ω₁ + ζ₂ * ω₂ + ζ₁ * ζ₂ * (ζ₁ + ζ₂)) / D,
            M₂ * ((ω₁ - ω₂) - ζ₁ * (ζ₁ + ζ₂)) / D],
            ![M₁ * (-(ω₁ - ω₂) - ζ₂ * (ζ₁ + ζ₂)) / D, M₁ * M₂ * (ζ₁ + ζ₂) / D]]
        else
          Matrix.of ![![(ζ₁ * (ζ₁ + ζ₂) - (ω₁ - ω₂)) / (m₂ * D), (ζ₁ + ζ₂) * ω₁ / D],
            ![-(M₁ / m₂) * (ζ₁ + ζ₂) / D, -(ω₁ - ω₂) * M₁ / D]]
      else
        if c₂ = 0 then
          Matrix.of ![![(ζ₂ * (ζ₁ + ζ₂) + (ω₁ - ω₂)) / (m₁ * D), -(M₂ / m₁) * (ζ₁ + ζ₂) / D],
            ![(ζ₁ + ζ₂) * ω₂ / D, (ω₁ - ω₂) * M₂ / D]]
        else
          Matrix.of ![![(ζ₁ + ζ₂) / (m₁ * m₂ * D), (ω₁ - ω₂) / (m₁ * D)],
            ![-(ω₁ - ω₂) / (m₂ * D), (ζ₂ * ω₁ + ζ₁ * ω₂) / D]] := by rfl

/-- Explicit solution to the weighted `2 × 2` Sylvester matrix equation
`A_{(a)} Y + Y A_{(b)}ᵀ = C_{(a)} E_{c₁,c₂} C_{(b)}ᵀ`. -/
def sylvesterSiteSol {N : ℕ} (m M ζ T : Fin N → ℝ) (a b : Fin N) (c₁ c₂ : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ((if c₁ = 0 then T a / M a else m a * T a) *
      (if c₂ = 0 then T b / M b else m b * T b)) •
    sylvesterUnitSol (m a) (M a) (ζ a) (m b) (M b) (ζ b) c₁ c₂

theorem sylvesterSiteSol_def {N : ℕ} :
    (@sylvesterSiteSol N) = fun m M ζ T a b c₁ c₂ ↦
      ((if c₁ = 0 then T a / M a else m a * T a) *
          (if c₂ = 0 then T b / M b else m b * T b)) •
        sylvesterUnitSol (m a) (M a) (ζ a) (m b) (M b) (ζ b) c₁ c₂ := by rfl

@[simp]
theorem sylvesterSiteSol_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (a b : Fin N) (c₁ c₂ : Fin 2) :
    sylvesterSiteSol m M ζ T a b c₁ c₂ =
      ((if c₁ = 0 then T a / M a else m a * T a) *
          (if c₂ = 0 then T b / M b else m b * T b)) •
        sylvesterUnitSol (m a) (M a) (ζ a) (m b) (M b) (ζ b) c₁ c₂ := by rfl

theorem sylvesterUnitSol_lyap {m₁ M₁ ζ₁ m₂ M₂ ζ₂ : ℝ}
    (hm₁ : 0 < m₁) (hM₁ : 0 < M₁) (hζ₁ : 0 < ζ₁)
    (hm₂ : 0 < m₂) (hM₂ : 0 < M₂) (hζ₂ : 0 < ζ₂) (c₁ c₂ : Fin 2) :
    siteBlockA m₁ M₁ ζ₁ * sylvesterUnitSol m₁ M₁ ζ₁ m₂ M₂ ζ₂ c₁ c₂ +
        sylvesterUnitSol m₁ M₁ ζ₁ m₂ M₂ ζ₂ c₁ c₂ * (siteBlockA m₂ M₂ ζ₂)ᵀ =
      Matrix.of fun i j : Fin 2 ↦ if i = c₁ ∧ j = c₂ then (1 : ℝ) else 0 := by
  have hD : ((ζ₁ + ζ₂) * (ζ₂ * (M₁ / m₁) + ζ₁ * (M₂ / m₂)) +
      (M₁ / m₁ - M₂ / m₂) ^ 2) ≠ 0 := by positivity
  generalize hD_eq : (ζ₁ + ζ₂) * (ζ₂ * (M₁ / m₁) + ζ₁ * (M₂ / m₂)) + (M₁ / m₁ - M₂ / m₂) ^ 2 = D
    at hD
  ext i j
  fin_cases c₁ <;> fin_cases c₂ <;> fin_cases i <;> fin_cases j <;>
    (simp only [sylvesterUnitSol_apply, siteBlockA_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue];
     repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]);
     simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one];
     rw [hD_eq];
     field_simp [hm₁.ne', hm₂.ne', hD];
     rw [← hD_eq];
     field_simp [hm₁.ne', hm₂.ne']; ring)

theorem sylvesterSiteSol_lyap {N : ℕ} {m M ζ : Fin N → ℝ} (T : Fin N → ℝ)
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j)
    (a b : Fin N) (c₁ c₂ : Fin 2) :
    siteBlockA (m a) (M a) (ζ a) * sylvesterSiteSol m M ζ T a b c₁ c₂ +
        sylvesterSiteSol m M ζ T a b c₁ c₂ * (siteBlockA (m b) (M b) (ζ b))ᵀ =
      siteStationaryCov (m a) (M a) (T a) *
        (Matrix.of fun i j : Fin 2 ↦ if i = c₁ ∧ j = c₂ then (1 : ℝ) else 0) *
        (siteStationaryCov (m b) (M b) (T b))ᵀ := by
  rw [sylvesterSiteSol_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    sylvesterUnitSol_lyap (hm a) (hM a) (hζ a) (hm b) (hM b) (hζ b) c₁ c₂]
  ext i j
  fin_cases c₁ <;> fin_cases c₂ <;> fin_cases i <;> fin_cases j <;>
    (simp only [siteStationaryCov_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue];
     repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]);
     ring)

theorem tendsto_integral_exp_neg_siteBlockA_prod {N : ℕ} {m M ζ : Fin N → ℝ} (T : Fin N → ℝ)
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j)
    (a b : Fin N) (r₁ c₁ r₂ c₂ : Fin 2) :
    Tendsto (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t,
        (NormedSpace.exp (-u • siteBlockA (m a) (M a) (ζ a)) *
            siteStationaryCov (m a) (M a) (T a)) r₁ c₁ *
          (NormedSpace.exp (-u • siteBlockA (m b) (M b) (ζ b)) *
            siteStationaryCov (m b) (M b) (T b)) r₂ c₂)
      atTop (𝓝 (sylvesterSiteSol m M ζ T a b c₁ c₂ r₁ r₂)) := by
  let E : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = c₁ ∧ j = c₂ then (1 : ℝ) else 0
  let X : Matrix (Fin 2) (Fin 2) ℝ :=
    siteStationaryCov (m a) (M a) (T a) * E * (siteStationaryCov (m b) (M b) (T b))ᵀ
  have hlyap : siteBlockA (m a) (M a) (ζ a) * sylvesterSiteSol m M ζ T a b c₁ c₂ +
      sylvesterSiteSol m M ζ T a b c₁ c₂ * (siteBlockA (m b) (M b) (ζ b))ᵀ = X :=
    sylvesterSiteSol_lyap T hm hM hζ a b c₁ c₂
  have htend := tendsto_integral_exp_neg_mul_exp_neg_transpose hlyap
    (tendsto_exp_neg_siteBlockA_atTop (hm a) (hM a) (hζ a))
    (tendsto_exp_neg_siteBlockA_atTop (hm b) (hM b) (hζ b))
  have hcomp : Tendsto (fun t : ℝ ↦
      (Matrix.matrixIntervalIntegral (fun u : ℝ ↦
        NormedSpace.exp (-u • siteBlockA (m a) (M a) (ζ a)) * X *
          NormedSpace.exp (-u • (siteBlockA (m b) (M b) (ζ b))ᵀ)) 0 t) r₁ r₂)
      atTop (𝓝 (sylvesterSiteSol m M ζ T a b c₁ c₂ r₁ r₂)) :=
    ((continuous_apply_apply r₁ r₂).continuousAt.tendsto.comp htend)
  refine hcomp.congr fun t ↦ ?_
  rw [Matrix.matrixIntervalIntegral_apply]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have htr : NormedSpace.exp (-u • (siteBlockA (m b) (M b) (ζ b))ᵀ) =
      (NormedSpace.exp (-u • siteBlockA (m b) (M b) (ζ b)))ᵀ := by
    rw [← Matrix.transpose_smul, Matrix.exp_transpose]
  have hCsym : (siteStationaryCov (m b) (M b) (T b))ᵀ =
      siteStationaryCov (m b) (M b) (T b) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [siteStationaryCov_apply]
  dsimp only [X, E]
  rw [htr, hCsym]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two]
  fin_cases c₁ <;> fin_cases c₂ <;> simp [Fin.isValue] <;> ring

theorem integrableOn_exp_neg_siteBlockA_prod {N : ℕ} {m M ζ : Fin N → ℝ} (T : Fin N → ℝ)
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j)
    (a b : Fin N) (r₁ c₁ r₂ c₂ : Fin 2) :
    IntegrableOn (fun u : ℝ ↦
        (NormedSpace.exp (-u • siteBlockA (m a) (M a) (ζ a)) *
            siteStationaryCov (m a) (M a) (T a)) r₁ c₁ *
          (NormedSpace.exp (-u • siteBlockA (m b) (M b) (ζ b)) *
            siteStationaryCov (m b) (M b) (T b)) r₂ c₂)
      (Set.Ioi 0) := by
  obtain ⟨Ka, δa, _, hδa_pos, hbda⟩ := exists_exp_neg_siteBlockA_decay (hm a) (hM a) (hζ a)
  obtain ⟨Kb, δb, _, hδb_pos, hbdb⟩ := exists_exp_neg_siteBlockA_decay (hm b) (hM b) (hζ b)
  let Sa := |siteStationaryCov (m a) (M a) (T a) c₁ c₁|
  let Sb := |siteStationaryCov (m b) (M b) (T b) c₂ c₂|
  have hbound_int : IntegrableOn
      (fun u : ℝ ↦ (Ka * Sa * (Kb * Sb)) * Real.exp (-(δa + δb) * u)) (Set.Ioi 0) := by
    have he := integrableOn_exp_mul_Ioi (a := -(δa + δb)) (by linarith) 0
    exact he.const_mul (Ka * Sa * (Kb * Sb))
  have hcont : Continuous (fun u : ℝ ↦
      (NormedSpace.exp (-u • siteBlockA (m a) (M a) (ζ a)) *
          siteStationaryCov (m a) (M a) (T a)) r₁ c₁ *
        (NormedSpace.exp (-u • siteBlockA (m b) (M b) (ζ b)) *
          siteStationaryCov (m b) (M b) (T b)) r₂ c₂) :=
    ((continuous_apply c₁).comp ((continuous_apply r₁).comp
      (((Matrix.continuous_exp_smul _).comp continuous_neg).matrix_mul continuous_const))).mul
    ((continuous_apply c₂).comp ((continuous_apply r₂).comp
      (((Matrix.continuous_exp_smul _).comp continuous_neg).matrix_mul continuous_const)))
  have hsite (s : Fin N) (Ks δs : ℝ)
      (hbd : ∀ u : ℝ, 0 ≤ u → ∀ r c,
        |NormedSpace.exp (-u • siteBlockA (m s) (M s) (ζ s)) r c| ≤ Ks * Real.exp (-δs * u))
      (r c : Fin 2) (u : ℝ) (hu : 0 ≤ u) :
      |(NormedSpace.exp (-u • siteBlockA (m s) (M s) (ζ s)) *
          siteStationaryCov (m s) (M s) (T s)) r c| ≤
        (Ks * Real.exp (-δs * u)) * |siteStationaryCov (m s) (M s) (T s) c c| := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases c <;>
      (simp only [siteStationaryCov_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add];
       rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hbd u hu r _) (abs_nonneg _))
  refine hbound_int.mono' hcont.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_eq_abs, abs_mul]
  calc _ ≤ ((Ka * Real.exp (-δa * u)) * Sa) * ((Kb * Real.exp (-δb * u)) * Sb) :=
        mul_le_mul (hsite a Ka δa hbda r₁ c₁ u hu.le) (hsite b Kb δb hbdb r₂ c₂ u hu.le)
          (abs_nonneg _) (by positivity)
    _ = (Ka * Sa * (Kb * Sb)) * Real.exp (-(δa + δb) * u) := by
        rw [show -(δa + δb) * u = -δa * u + -δb * u by ring, Real.exp_add]; ring

theorem setIntegral_Ioi_exp_neg_siteBlockA_prod {N : ℕ} {m M ζ : Fin N → ℝ} (T : Fin N → ℝ)
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j)
    (a b : Fin N) (r₁ c₁ r₂ c₂ : Fin 2) :
    ∫ u in Set.Ioi (0 : ℝ),
        (NormedSpace.exp (-u • siteBlockA (m a) (M a) (ζ a)) *
            siteStationaryCov (m a) (M a) (T a)) r₁ c₁ *
          (NormedSpace.exp (-u • siteBlockA (m b) (M b) (ζ b)) *
            siteStationaryCov (m b) (M b) (T b)) r₂ c₂ =
      sylvesterSiteSol m M ζ T a b c₁ c₂ r₁ r₂ := by
  have hint := integrableOn_exp_neg_siteBlockA_prod T hm hM hζ a b r₁ c₁ r₂ c₂
  have ht1 := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint tendsto_id
  exact tendsto_nhds_unique ht1
    (tendsto_integral_exp_neg_siteBlockA_prod T hm hM hζ a b r₁ c₁ r₂ c₂)

end SylvesterDoubleOU

/-! ### 3. Fubini Covariance Extraction, Uniform OU Bounds, and Dominated Limits -/

section StationaryDoubleOU

theorem denomD_symm {N : ℕ} (m M ζ : Fin N → ℝ) (a b : Fin N) :
    denomD m M ζ b a = denomD m M ζ a b := by
  simp only [denomD_apply]; ring

theorem sylvesterSiteSol_same_00_10 {N : ℕ} {m M ζ : Fin N → ℝ} (T : Fin N → ℝ)
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (a : Fin N) :
    sylvesterSiteSol m M ζ T a a 0 0 1 0 = -m a * T a ^ 2 / (2 * M a ^ 2) := by
  have hD : (ζ a + ζ a) * (ζ a * (M a / m a) + ζ a * (M a / m a)) +
      (M a / m a - M a / m a) ^ 2 ≠ 0 := by
    have := hm a; have := hM a; have := hζ a; positivity
  simp only [sylvesterSiteSol_apply, sylvesterUnitSol_apply, Matrix.smul_apply, smul_eq_mul]
  repeat rw [ite_eq_left (by decide)]
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp [(hm a).ne', (hM a).ne', (hζ a).ne', hD]; ring

theorem sylvesterSiteSol_cross_00_10 {N : ℕ} {m M ζ : Fin N → ℝ} (T : Fin N → ℝ)
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (a b : Fin N) :
    sylvesterSiteSol m M ζ T a b 0 0 1 0 =
      (T a * T b / (M b * denomD m M ζ a b)) *
        (-(M a / m a - M b / m b) - ζ b * (ζ a + ζ b)) := by
  have hD := (denomD_pos (hm a) (hm b) (hM a) (hM b) (hζ a) (hζ b)).ne'
  rw [denomD_apply] at hD ⊢
  simp only [sylvesterSiteSol_apply, sylvesterUnitSol_apply, Matrix.smul_apply, smul_eq_mul]
  repeat rw [ite_eq_left (by decide)]
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  generalize (ζ a + ζ b) * (ζ b * (M a / m a) + ζ a * (M b / m b)) +
      (M a / m a - M b / m b) ^ 2 = D at hD ⊢
  field_simp [(hm a).ne', (hm b).ne', (hM a).ne', (hM b).ne', hD]

theorem sylvesterSiteSol_same_10_01_sum {N : ℕ} {m M ζ : Fin N → ℝ} (T : Fin N → ℝ)
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (a : Fin N) :
    sylvesterSiteSol m M ζ T a a 1 0 1 0 + sylvesterSiteSol m M ζ T a a 0 1 1 0 = 0 := by
  have hD : (ζ a + ζ a) * (ζ a * (M a / m a) + ζ a * (M a / m a)) +
      (M a / m a - M a / m a) ^ 2 ≠ 0 := by
    have := hm a; have := hM a; have := hζ a; positivity
  simp only [sylvesterSiteSol_apply, sylvesterUnitSol_apply, Matrix.smul_apply, smul_eq_mul]
  repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp [(hm a).ne', (hM a).ne', (hζ a).ne', hD]; ring

theorem sylvesterSiteSol_cross_10_01_sub {N : ℕ} {m M ζ : Fin N → ℝ} (T : Fin N → ℝ)
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (a b : Fin N) :
    (1 / m a) * sylvesterSiteSol m M ζ T a b 1 0 1 0 -
        (1 / m b) * sylvesterSiteSol m M ζ T b a 0 1 1 0 =
      2 * T a * T b * (ζ a + ζ b) / (m b * denomD m M ζ a b) := by
  have hD := (denomD_pos (hm a) (hm b) (hM a) (hM b) (hζ a) (hζ b)).ne'
  rw [denomD_apply] at hD ⊢
  have hsym : (ζ b + ζ a) * (ζ a * (M b / m b) + ζ b * (M a / m a)) +
      (M b / m b - M a / m a) ^ 2 =
      (ζ a + ζ b) * (ζ b * (M a / m a) + ζ a * (M b / m b)) +
        (M a / m a - M b / m b) ^ 2 := by ring
  simp only [sylvesterSiteSol_apply, sylvesterUnitSol_apply, Matrix.smul_apply, smul_eq_mul]
  repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [hsym]
  generalize (ζ a + ζ b) * (ζ b * (M a / m a) + ζ a * (M b / m b)) +
      (M a / m a - M b / m b) ^ 2 = D at hD ⊢
  field_simp [(hm a).ne', (hm b).ne', (hM a).ne', (hM b).ne', hD]; ring

theorem sylvesterSiteSol_same_11_01 {N : ℕ} {m M ζ : Fin N → ℝ} (T : Fin N → ℝ)
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (a : Fin N) :
    sylvesterSiteSol m M ζ T a a 1 1 0 1 = 0 := by
  have hD : (ζ a + ζ a) * (ζ a * (M a / m a) + ζ a * (M a / m a)) +
      (M a / m a - M a / m a) ^ 2 ≠ 0 := by
    have := hm a; have := hM a; have := hζ a; positivity
  simp only [sylvesterSiteSol_apply, sylvesterUnitSol_apply, Matrix.smul_apply, smul_eq_mul]
  repeat rw [ite_eq_right (by decide)]
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp [(hm a).ne', hD]; ring

theorem sylvesterSiteSol_cross_11_01_sub {N : ℕ} {m M ζ : Fin N → ℝ} (T : Fin N → ℝ)
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (a b : Fin N) :
    -(1 / m b ^ 2) * sylvesterSiteSol m M ζ T a b 1 1 0 1 +
        (1 / (m a * m b)) * sylvesterSiteSol m M ζ T b a 1 1 0 1 =
      -2 * T a * T b * (M a / m a - M b / m b) / (m b * denomD m M ζ a b) := by
  have hD := (denomD_pos (hm a) (hm b) (hM a) (hM b) (hζ a) (hζ b)).ne'
  rw [denomD_apply] at hD ⊢
  have hsym : (ζ b + ζ a) * (ζ a * (M b / m b) + ζ b * (M a / m a)) +
      (M b / m b - M a / m a) ^ 2 =
      (ζ a + ζ b) * (ζ b * (M a / m a) + ζ a * (M b / m b)) +
        (M a / m a - M b / m b) ^ 2 := by ring
  simp only [sylvesterSiteSol_apply, sylvesterUnitSol_apply, Matrix.smul_apply, smul_eq_mul]
  repeat rw [ite_eq_right (by decide)]
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [hsym]
  generalize (ζ a + ζ b) * (ζ b * (M a / m a) + ζ a * (M b / m b)) +
      (M a / m a - M b / m b) ^ 2 = D at hD ⊢
  field_simp [(hm a).ne', (hm b).ne', hD]; ring

private def ouCoordProj {N : ℕ} (x : Fin N ⊕ Fin N) : PhaseSpace N →L[ℝ] ℝ :=
  ⟨⟨⟨fun v ↦ v.ofLp x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    (continuous_apply x).comp (PiLp.continuous_ofLp 2 fun _ : Fin N ⊕ Fin N ↦ ℝ)⟩

theorem hasGaussianLaw_ouDuhamelProcess_pair {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    (t s : ℝ≥0) :
    HasGaussianLaw (fun ω ↦
      (ouDuhamelProcess m M ζ T W 0 t ω, ouDuhamelProcess m M ζ T W 0 s ω)) P := by
  let I : Finset ℝ≥0 := {t, s}
  have hjoint := (isGaussianProcess_ouDuhamelProcess m M ζ T hW hind).hasGaussianLaw I
  let L : (I → PhaseSpace N) →L[ℝ] PhaseSpace N × PhaseSpace N :=
    { toFun := fun g ↦ (g ⟨t, by simp [I]⟩, g ⟨s, by simp [I]⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply _).prodMk (continuous_apply _) }
  exact hjoint.map L

theorem integral_ouDuhamelProcess_coord_eq_zero {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (t : ℝ≥0) (x : Fin N ⊕ Fin N) :
    ∫ ω, (ouDuhamelProcess m M ζ T W 0 t ω).ofLp x ∂P = 0 := by
  have h0 : (fun ω ↦ (ouDuhamelProcess m M ζ T W 0 t ω).ofLp x) =
      fun ω ↦ ouCoordProj x (ouDuhamelProcess m M ζ T W 0 t ω) := rfl
  rw [h0, (ouCoordProj x).integral_comp_comm
      ((memLp_ouDuhamelProcess m M ζ T hW MemLp.zero t).integrable one_le_two),
    integral_ouDuhamelProcess_zero_eq_zero m M ζ T hW t, map_zero]

private lemma aestronglyMeasurable_uncurry_Ioc_of_ae_continuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℝ≥0 → Ω → ℝ} (t : ℝ≥0)
    (hf_am : ∀ r : ℝ≥0, AEStronglyMeasurable (f r) P)
    (hf_cont : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ f r ω)) :
    AEStronglyMeasurable (fun q : ℝ × Ω ↦ f q.1.toNNReal q.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod P) := by
  let μt : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))
  rcases eq_or_ne t 0 with rfl | ht_ne
  · simp
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht_ne)
  let rgrid : ℕ → ℕ → ℝ≥0 := fun n k ↦ ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal
  let g : ℕ → ℕ → Ω → ℝ := fun n k ↦ (hf_am (rgrid n k)).mk (f (rgrid n k))
  let approx : ℕ → ℝ × Ω → ℝ := fun n q ↦
    g n (Nat.floor (q.1 * ((n : ℝ) + 1) / (t : ℝ))) q.2
  have happrox_sm (n : ℕ) : StronglyMeasurable (approx n) := by
    have hcomp : Measurable (fun q : ℝ × Ω ↦
        (Nat.floor (q.1 * ((n : ℝ) + 1) / (t : ℝ)), q.2)) :=
      ((Monotone.measurable Nat.floor_mono).comp
        (((measurable_fst.mul measurable_const).div_const _))).prodMk measurable_snd
    have hpair : Measurable (fun p : ℕ × Ω ↦ g n p.1 p.2) := by
      intro s hs
      have heq : (fun p : ℕ × Ω ↦ g n p.1 p.2) ⁻¹' s =
          ⋃ k : ℕ, ({k} : Set ℕ) ×ˢ (g n k ⁻¹' s) := by
        ext ⟨k, ω⟩; simp
      rw [heq]
      exact MeasurableSet.iUnion fun k ↦
        (measurableSet_singleton k).prod ((hf_am (rgrid n k)).stronglyMeasurable_mk.measurable hs)
    exact (hpair.comp hcomp).stronglyMeasurable
  have hae_mk : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ f r ω) ∧
      ∀ n k : ℕ, g n k ω = f (rgrid n k) ω :=
    hf_cont.and (ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ ((hf_am (rgrid n k)).ae_eq_mk).symm)
  have hae_prod : ∀ᵐ q ∂(μt.prod P),
      Tendsto (fun n ↦ approx n q) atTop (𝓝 (f q.1.toNNReal q.2)) := by
    have hmem_fst : ∀ᵐ q ∂(μt.prod P), q.1 ∈ Set.Ioc (0 : ℝ) (t : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hω_snd : ∀ᵐ q ∂(μt.prod P), Continuous (fun r : ℝ≥0 ↦ f r q.2) ∧
        ∀ n k : ℕ, g n k q.2 = f (rgrid n k) q.2 :=
      Measure.quasiMeasurePreserving_snd.ae hae_mk
    filter_upwards [hmem_fst, hω_snd] with ⟨s, ω⟩ hs ⟨hcont, hgk⟩
    have hs0 : 0 ≤ s := hs.1.le
    have hgrid : Tendsto (fun n : ℕ ↦ rgrid n (Nat.floor (s * ((n : ℝ) + 1) / (t : ℝ))))
        atTop (𝓝 s.toNNReal) := by
      refine continuous_real_toNNReal.continuousAt.tendsto.comp ?_
      have hsub : Tendsto (fun n : ℕ ↦ s - (t : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 s) := by
        have ht0 : Tendsto (fun n : ℕ ↦ (t : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_mono (fun n : ℕ ↦ show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
              tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.sub ht0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsub tendsto_const_nhds (fun n ↦ ?_)
        (fun n ↦ ?_)
      · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hlt : s * ((n : ℝ) + 1) / (t : ℝ) - 1 <
            (Nat.floor (s * ((n : ℝ) + 1) / (t : ℝ)) : ℝ) := by
          linarith [Nat.lt_floor_add_one (s * ((n : ℝ) + 1) / (t : ℝ))]
        have hmul := mul_lt_mul_of_pos_right hlt (div_pos ht_pos hn1)
        have hL : (s * ((n : ℝ) + 1) / (t : ℝ) - 1) * ((t : ℝ) / ((n : ℝ) + 1)) =
            s - (t : ℝ) / ((n : ℝ) + 1) := by field_simp [ht_pos.ne', hn1.ne']
        rw [hL, mul_div_assoc'] at hmul
        exact hmul.le
      · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle : (Nat.floor (s * ((n : ℝ) + 1) / (t : ℝ)) : ℝ) ≤
            s * ((n : ℝ) + 1) / (t : ℝ) :=
          Nat.floor_le (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hle (div_pos ht_pos hn1).le
        have hR : (s * ((n : ℝ) + 1) / (t : ℝ)) * ((t : ℝ) / ((n : ℝ) + 1)) = s := by
          field_simp [ht_pos.ne', hn1.ne']
        rw [hR, mul_div_assoc'] at hmul
        exact hmul
    exact ((hcont.continuousAt.tendsto).comp hgrid).congr fun n ↦ (hgk n _).symm
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (happrox_sm n).aestronglyMeasurable)
    hae_prod

theorem integrable_pow_four_ouDuhamelProcess_prod {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    (t : ℝ≥0) (x : Fin N ⊕ Fin N) :
    Integrable (fun q : ℝ × Ω ↦
        |(ouDuhamelProcess m M ζ T W 0 q.1.toNNReal q.2).ofLp x| ^ 4)
      ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod P) := by
  have := hind.isProbabilityMeasure
  let φ := ouDuhamelProcess m M ζ T W 0
  have hZ (r : ℝ≥0) : HasGaussianLaw (fun ω ↦ (φ r ω).ofLp x) P :=
    (hasGaussianLaw_ouDuhamelProcess m M ζ T hW hind r).map_fun (ouCoordProj x)
  have h_am_coord : AEStronglyMeasurable (fun q : ℝ × Ω ↦ (φ q.1.toNNReal q.2).ofLp x)
      ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod P) := by
    refine aestronglyMeasurable_uncurry_Ioc_of_ae_continuous t
      (fun r ↦ (hZ r).aemeasurable.aestronglyMeasurable) ?_
    filter_upwards [ae_all_iff.mpr fun j ↦ (hW j).cont] with ω hWc
    exact (ouCoordProj x).continuous.comp (continuous_ouDuhamelProcess m M ζ T 0 hWc)
  have h_am : AEStronglyMeasurable
      (fun q : ℝ × Ω ↦ |(φ q.1.toNNReal q.2).ofLp x| ^ 4)
      ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod P) :=
    ((continuous_abs.pow 4).comp_aestronglyMeasurable h_am_coord)
  rw [integrable_prod_iff h_am]
  refine ⟨.of_forall fun s ↦ ?_, ?_⟩
  · simpa only [Real.rpow_ofNat, Real.norm_eq_abs, ENNReal.toReal_ofNat] using
      ((hZ s.toNNReal).memLp (p := 4) (by simp)).integrable_norm_rpow (by norm_num) (by simp)
  · have hmom (r : ℝ≥0) :
        ∫ ω, |(φ r ω).ofLp x| ^ 4 ∂P = 3 * (ouSameTimeCov m M ζ T r x x) ^ 2 := by
      let Z : Ω → ℝ := fun ω ↦ (φ r ω).ofLp x
      have hZm : ∫ ω, Z ω ∂P = 0 := integral_ouDuhamelProcess_coord_eq_zero m M ζ T hW r x
      have hZv : Var[Z; P] = ouSameTimeCov m M ζ T r x x := by
        rw [← covariance_self (hZ r).aemeasurable]
        exact covariance_ouDuhamelProcess_same_time m M ζ T hW hind r x x
      have hpow : (fun ω ↦ |Z ω| ^ 4) = fun ω ↦ (Z ω - 0) ^ 4 := by
        ext ω; rw [sub_zero, show |Z ω| ^ 4 = (|Z ω| ^ 2) ^ 2 by ring, sq_abs]; ring
      have hmap : ∫ ω, (Z ω - 0) ^ 4 ∂P = ∫ y : ℝ, (y - 0) ^ 4 ∂(P.map Z) :=
        (integral_map (hZ r).aemeasurable
          ((continuous_id.sub continuous_const).pow 4).aestronglyMeasurable).symm
      rw [hpow, hmap, (hZ r).map_eq_gaussianReal, hZm,
        TauCeti.Probability.integral_sub_pow_four_gaussianReal,
        Real.coe_toNNReal _ (variance_nonneg Z P), hZv]
    have hrew : (fun s : ℝ ↦ ∫ ω, ‖|(φ s.toNNReal ω).ofLp x| ^ 4‖ ∂P) =
        fun s : ℝ ↦ 3 * (ouSameTimeCov m M ζ T s.toNNReal x x) ^ 2 := by
      ext s
      have hnn : ∀ ω : Ω, ‖|(φ s.toNNReal ω).ofLp x| ^ 4‖ = |(φ s.toNNReal ω).ofLp x| ^ 4 :=
        fun ω ↦ Real.norm_of_nonneg (by positivity)
      simp_rw [hnn]
      exact hmom s.toNNReal
    rw [hrew]
    have hcont_cov : Continuous fun s : ℝ ↦
        3 * (ouSameTimeCov m M ζ T s.toNNReal x x) ^ 2 := by
      refine continuous_const.mul (Continuous.pow ?_ 2)
      simp_rw [ouSameTimeCov_apply, Matrix.matrixIntervalIntegral_apply]
      have hf : Continuous fun u : ℝ ↦ (NormedSpace.exp (-u • driftMatrix m M ζ) *
          (diffusionMatrix m ζ T * (diffusionMatrix m ζ T)ᵀ) *
          NormedSpace.exp (-u • (driftMatrix m M ζ)ᵀ)) x x :=
        (continuous_apply x).comp ((continuous_apply x).comp
          (((Matrix.continuous_exp_smul _).comp continuous_neg |>.matrix_mul continuous_const)
            |>.matrix_mul ((Matrix.continuous_exp_smul _).comp continuous_neg)))
      exact (intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) 0).comp
        (NNReal.continuous_coe.comp continuous_real_toNNReal)
    exact hcont_cov.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem integrable_pow_four_ouDuhamelProcess_const_prod {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    (t₀ t : ℝ≥0) (x : Fin N ⊕ Fin N) :
    Integrable (fun q : ℝ × Ω ↦
        |(ouDuhamelProcess m M ζ T W 0 t₀ q.2).ofLp x| ^ 4)
      ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod P) := by
  have := hind.isProbabilityMeasure
  have h1 : Integrable (fun ω ↦ |(ouDuhamelProcess m M ζ T W 0 t₀ ω).ofLp x| ^ 4) P := by
    have hG := (hasGaussianLaw_ouDuhamelProcess m M ζ T hW hind t₀).map_fun (ouCoordProj x)
    change Integrable (fun ω ↦ |ouCoordProj x (ouDuhamelProcess m M ζ T W 0 t₀ ω)| ^ 4) P
    simpa only [Real.rpow_ofNat, Real.norm_eq_abs, ENNReal.toReal_ofNat] using
      (hG.memLp (p := 4) (by simp)).integrable_norm_rpow (by norm_num) (by simp)
  exact h1.comp_snd (μ := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))

theorem integrable_ouDuhamelProcess_prod_of_bound {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    (t : ℝ≥0) {F : PhaseSpace N → PhaseSpace N → ℝ}
    (hF_cont : Continuous fun p : PhaseSpace N × PhaseSpace N ↦ F p.1 p.2)
    (hF_bd : ∃ C : ℝ, ∀ u v : PhaseSpace N,
      |F u v| ≤ C * (1 + ∑ x, |u.ofLp x| ^ 4 + ∑ x, |v.ofLp x| ^ 4)) :
    Integrable (fun q : ℝ × Ω ↦
        F (ouDuhamelProcess m M ζ T W 0 t q.2) (ouDuhamelProcess m M ζ T W 0 q.1.toNNReal q.2))
      ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod P) := by
  have := hind.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hF_bd
  let μ := (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod P
  let φ := ouDuhamelProcess m M ζ T W 0
  have h_am1 (r : ℝ≥0) : AEStronglyMeasurable (fun ω ↦ F (φ t ω) (φ r ω)) P :=
    hF_cont.measurable.comp_aemeasurable
      (((hasGaussianLaw_ouDuhamelProcess m M ζ T hW hind t).aemeasurable).prodMk
        (hasGaussianLaw_ouDuhamelProcess m M ζ T hW hind r).aemeasurable) |>.aestronglyMeasurable
  have h_am : AEStronglyMeasurable (fun q : ℝ × Ω ↦ F (φ t q.2) (φ q.1.toNNReal q.2)) μ := by
    refine aestronglyMeasurable_uncurry_Ioc_of_ae_continuous t h_am1 ?_
    filter_upwards [ae_all_iff.mpr fun j ↦ (hW j).cont] with ω hWc
    exact hF_cont.comp (continuous_const.prodMk (continuous_ouDuhamelProcess m M ζ T 0 hWc))
  have h_dom : Integrable (fun q : ℝ × Ω ↦
      C * (1 + ∑ x, |(φ t q.2).ofLp x| ^ 4 + ∑ x, |(φ q.1.toNNReal q.2).ofLp x| ^ 4)) μ := by
    refine ((integrable_const (1 : ℝ)).add ?_ |>.add ?_).const_mul C
    · exact integrable_finsetSum _ fun x _ ↦
        integrable_pow_four_ouDuhamelProcess_const_prod m M ζ T hW hind t t x
    · exact integrable_finsetSum _ fun x _ ↦
        integrable_pow_four_ouDuhamelProcess_prod m M ζ T hW hind t x
  refine h_dom.mono' h_am (.of_forall fun ⟨s, ω⟩ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hC _ _

theorem cov_intervalIntegral_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hX : MemLp X 2 P)
    (hY_lp : ∀ r : ℝ≥0, MemLp (Y r) 2 P)
    (hY_cont : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ Y r ω))
    (hY_sq_int : Integrable (fun q : ℝ × Ω ↦ (Y q.1.toNNReal q.2) ^ 2)
      ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod P))
    (hXY_int : Integrable (fun q : ℝ × Ω ↦ X q.2 * Y q.1.toNNReal q.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod P)) :
    cov[X, fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), Y s.toNNReal ω; P] =
      ∫ s in (0 : ℝ)..(t : ℝ), cov[X, fun ω ↦ Y s.toNNReal ω; P] := by
  let μt : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))
  have hY_am : ∀ r : ℝ≥0, AEStronglyMeasurable (Y r) P := fun r ↦ (hY_lp r).aestronglyMeasurable
  have hY_am_prod : AEStronglyMeasurable (fun q : ℝ × Ω ↦ Y q.1.toNNReal q.2) (μt.prod P) :=
    aestronglyMeasurable_uncurry_Ioc_of_ae_continuous t hY_am hY_cont
  have hY_int : Integrable (fun q : ℝ × Ω ↦ Y q.1.toNNReal q.2) (μt.prod P) := by
    refine ((integrable_const (1 : ℝ)).add hY_sq_int).mono' hY_am_prod (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|Y q.1.toNNReal q.2| - 1), sq_abs (Y q.1.toNNReal q.2)]
  let Z : Ω → ℝ := fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), Y s.toNNReal ω
  have hZ_eq (ω : Ω) : Z ω = ∫ s, Y s.toNNReal ω ∂μt :=
    intervalIntegral.integral_of_le t.coe_nonneg
  have hZ_am : AEStronglyMeasurable Z P := by
    simpa only [← hZ_eq] using hY_int.integral_prod_right.aestronglyMeasurable
  have hZ_sq_bd : ∀ᵐ ω ∂P, ‖Z ω‖ ^ 2 ≤ (t : ℝ) * ∫ s, (Y s.toNNReal ω) ^ 2 ∂μt := by
    filter_upwards [hY_cont] with ω hω
    have hcont_r : Continuous fun s : ℝ ↦ Y s.toNNReal ω := hω.comp continuous_real_toNNReal
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (⟨0, le_rfl, t.coe_nonneg⟩)
      hcont_r.norm.continuousOn
    have hmem_f : MemLp (fun s : ℝ ↦ Y s.toNNReal ω) 2 μt := by
      refine MemLp.of_bound hcont_r.aestronglyMeasurable (max ‖Y s₀.toNNReal ω‖ 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hs₀ (Set.Ioc_subset_Icc_self hs)).trans (le_max_left _ _)
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem_f (memLp_const (1 : ℝ))
    have hμt_one : ∫ _ : ℝ, (1 : ℝ) ^ 2 ∂μt = (t : ℝ) := by
      simp [μt, Measure.real_def, Real.volume_Ioc]
    rw [hZ_eq ω, Real.norm_eq_abs, sq_abs]
    simp only [mul_one] at hcs
    rw [hμt_one, mul_comm] at hcs
    exact hcs
  have hZ_sq_int : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P := by
    refine ((hY_sq_int.integral_prod_right).const_mul (t : ℝ)).mono'
      (hZ_am.norm.pow 2) ?_
    filter_upwards [hZ_sq_bd] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hω
  have hZ_lp : MemLp Z 2 P := (memLp_two_iff_integrable_sq_norm hZ_am).mpr hZ_sq_int
  rw [covariance_eq_sub hX hZ_lp]
  have hswap1 : ∫ ω, Z ω ∂P = ∫ s in (0 : ℝ)..(t : ℝ), ∫ ω, Y s.toNNReal ω ∂P := by
    have hY_int' : Integrable (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ Y s.toNNReal ω)
        ((volume.restrict (Set.uIoc (0 : ℝ) (t : ℝ))).prod P) := by
      rwa [Set.uIoc_of_le t.coe_nonneg]
    exact (intervalIntegral_integral_swap hY_int').symm
  have hswap2 : ∫ ω, X ω * Z ω ∂P =
      ∫ s in (0 : ℝ)..(t : ℝ), ∫ ω, X ω * Y s.toNNReal ω ∂P := by
    have hrew : (fun ω ↦ X ω * Z ω) =
        fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), X ω * Y s.toNNReal ω := by
      ext ω; exact (intervalIntegral.integral_const_mul (X ω) _).symm
    have hXY_int' : Integrable (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ X ω * Y s.toNNReal ω)
        ((volume.restrict (Set.uIoc (0 : ℝ) (t : ℝ))).prod P) := by
      rwa [Set.uIoc_of_le t.coe_nonneg]
    rw [hrew, intervalIntegral_integral_swap hXY_int']
  have h_const_int : ∫ s in (0 : ℝ)..(t : ℝ), (∫ ω, X ω ∂P) * ∫ ω, Y s.toNNReal ω ∂P =
      (∫ ω, X ω ∂P) * ∫ s in (0 : ℝ)..(t : ℝ), ∫ ω, Y s.toNNReal ω ∂P :=
    intervalIntegral.integral_const_mul _ _
  have hi1 : IntervalIntegrable (fun s ↦ ∫ ω, X ω * Y s.toNNReal ω ∂P) volume 0 (t : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr hXY_int.integral_prod_left
  have hi2 : IntervalIntegrable
      (fun s ↦ (∫ ω, X ω ∂P) * ∫ ω, Y s.toNNReal ω ∂P) volume 0 (t : ℝ) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr
      hY_int.integral_prod_left).const_mul _
  simp only [Pi.mul_apply]
  rw [hswap1, hswap2, ← h_const_int, ← intervalIntegral.integral_sub hi1 hi2]
  exact intervalIntegral.integral_congr fun s _ ↦ (covariance_eq_sub hX (hY_lp s.toNNReal)).symm

theorem stationaryCov_smul_T {N : ℕ} (m M T : Fin N → ℝ) (τ : ℝ) :
    stationaryCov m M (τ • T) = τ • stationaryCov m M T := by
  ext x y
  cases x with
  | inl j =>
    cases y with
    | inl l =>
      by_cases hjl : j = l <;>
        simp [stationaryCov_apply, hjl, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    | inr l => simp [stationaryCov_apply]
  | inr j =>
    cases y with
    | inl l => simp [stationaryCov_apply]
    | inr l =>
      by_cases hjl : j = l <;>
        simp [stationaryCov_apply, hjl, Pi.smul_apply, smul_eq_mul]; ring

theorem ouSameTimeCov_smul_T {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, m j ≠ 0) (hM : ∀ j, M j ≠ 0) (h_nn : ∀ j, 0 ≤ 2 * m j * ζ j * T j)
    {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ≥0) :
    ouSameTimeCov m M ζ (τ • T) t = τ • ouSameTimeCov m M ζ T t := by
  have h_nn' : ∀ j, 0 ≤ 2 * m j * ζ j * (τ • T) j := fun j ↦ by
    simpa [Pi.smul_apply, smul_eq_mul, mul_left_comm] using mul_nonneg hτ (h_nn j)
  rw [ouSameTimeCov_eq_stationaryCov_sub hm hM h_nn',
    ouSameTimeCov_eq_stationaryCov_sub hm hM h_nn, stationaryCov_smul_T]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

theorem ouTwoTimeCov_smul_T {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, m j ≠ 0) (hM : ∀ j, M j ≠ 0) (h_nn : ∀ j, 0 ≤ 2 * m j * ζ j * T j)
    {τ : ℝ} (hτ : 0 ≤ τ) (t t' : ℝ≥0) :
    ouTwoTimeCov m M ζ (τ • T) t t' = τ • ouTwoTimeCov m M ζ T t t' := by
  rw [ouTwoTimeCov_apply, ouTwoTimeCov_apply]
  split_ifs
  · rw [ouSameTimeCov_smul_T hm hM h_nn hτ t', Matrix.mul_smul]
  · rw [ouSameTimeCov_smul_T hm hM h_nn hτ t, Matrix.smul_mul]

theorem exp_neg_driftMatrix_mul_stationaryCov_apply {N : ℕ} (m M ζ T : Fin N → ℝ)
    (u : ℝ) (x y : Fin N ⊕ Fin N) :
    (NormedSpace.exp (-u • driftMatrix m M ζ) * stationaryCov m M T) x y =
      if Sum.elim id id x = Sum.elim id id y then
        let j := Sum.elim id id x
        let rx : Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x
        let cy : Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) y
        (NormedSpace.exp (-u • siteBlockA (m j) (M j) (ζ j)) *
          siteStationaryCov (m j) (M j) (T j)) rx cy
      else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · by_cases hxy : Sum.elim id id x = Sum.elim id id y
    · rw [ite_eq_left hxy]
      let j := Sum.elim id id x
      let rx : Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x
      let cy : Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) y
      have hx_eq : x = if rx = 0 then Sum.inl j else Sum.inr j := by cases x <;> simp [rx, j]
      have hy_eq : y = if cy = 0 then Sum.inl j else Sum.inr j := by cases y <;> simp [cy, j, hxy]
      have hE := exp_neg_driftMatrix_eq_siteBlockA m M ζ u j rx cy
      rw [← hx_eq, ← hy_eq] at hE
      rw [hE, Matrix.mul_apply, Fin.sum_univ_two]
      cases y with
      | inl l =>
        have hlj : l = Sum.elim id id x := by simpa using hxy.symm
        subst hlj
        dsimp only [j, rx, cy]
        simp [stationaryCov_apply, siteStationaryCov_apply]
      | inr l =>
        have hlj : l = Sum.elim id id x := by simpa using hxy.symm
        subst hlj
        dsimp only [j, rx, cy]
        simp [stationaryCov_apply, siteStationaryCov_apply]
    · rw [ite_eq_right hxy, exp_neg_driftMatrix_diff_site_eq_zero m M ζ u hxy, zero_mul]
  · intro z _ hzy
    cases z with
    | inl a =>
      cases y with
      | inl l =>
        have hal : a ≠ l := fun h ↦ hzy (congrArg Sum.inl h)
        simp [stationaryCov_apply, hal]
      | inr l => simp [stationaryCov_apply]
    | inr a =>
      cases y with
      | inl l => simp [stationaryCov_apply]
      | inr l =>
        have hal : a ≠ l := fun h ↦ hzy (congrArg Sum.inr h)
        simp [stationaryCov_apply, hal]
  · intro hy; exact absurd (Finset.mem_univ y) hy

theorem exists_ouTwoTimeCov_uniform_bound {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      (∀ t s : ℝ≥0, s ≤ t → ∀ x y : Fin N ⊕ Fin N,
        |ouTwoTimeCov m M ζ T t s x y| ≤ K * Real.exp (-δ * ((t : ℝ) - (s : ℝ)))) ∧
      (∀ s : ℝ≥0, ∀ x y : Fin N ⊕ Fin N, |ouSameTimeCov m M ζ T s x y| ≤ K) ∧
      (∀ u : ℝ, 0 ≤ u → ∀ x y : Fin N ⊕ Fin N,
        |(NormedSpace.exp (-u • driftMatrix m M ζ) * stationaryCov m M T) x y| ≤
          K * Real.exp (-δ * u)) := by
  obtain ⟨K₁, δ, hK₁_pos, hδ_pos, hbd⟩ := exists_exp_neg_driftMatrix_decay hm hM hζ
  obtain ⟨K₂, δ₂, hK₂_pos, hδ₂_pos, hbd₂⟩ :=
    exists_ouTwoTimeCov_asymptotic_bound hm hM hζ hT
  let S_C : ℝ := ∑ a : Fin N ⊕ Fin N, ∑ b : Fin N ⊕ Fin N, |stationaryCov m M T a b|
  let K_stat : ℝ := K₁ * S_C + 1
  have hKs_pos : 0 < K_stat := by
    have : 0 ≤ S_C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  let K : ℝ := max K_stat (K_stat + K₂)
  let δ' : ℝ := min δ δ₂
  have hK_pos : 0 < K := lt_of_lt_of_le hKs_pos (le_max_left _ _)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos hδ₂_pos
  have h_stat_bd (u : ℝ) (hu : 0 ≤ u) (x y : Fin N ⊕ Fin N) :
      |(NormedSpace.exp (-u • driftMatrix m M ζ) * stationaryCov m M T) x y| ≤
        K_stat * Real.exp (-δ * u) := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ a : Fin N ⊕ Fin N,
        |NormedSpace.exp (-u • driftMatrix m M ζ) x a * stationaryCov m M T a y| ≤
          (K₁ * Real.exp (-δ * u)) * |stationaryCov m M T a y| := fun a ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hbd u hu x a) (abs_nonneg _)
    refine (Finset.sum_le_sum fun a _ ↦ h1 a).trans ?_
    rw [← Finset.mul_sum]
    have hrow : ∑ a : Fin N ⊕ Fin N, |stationaryCov m M T a y| ≤ S_C :=
      Finset.sum_le_sum fun a _ ↦
        Finset.single_le_sum (fun b _ ↦ abs_nonneg (stationaryCov m M T a b)) (Finset.mem_univ y)
    calc (K₁ * Real.exp (-δ * u)) * ∑ a, |stationaryCov m M T a y|
        ≤ (K₁ * Real.exp (-δ * u)) * S_C := mul_le_mul_of_nonneg_left hrow (by positivity)
      _ = (K₁ * S_C) * Real.exp (-δ * u) := by ring
      _ ≤ K_stat * Real.exp (-δ * u) :=
          mul_le_mul_of_nonneg_right (by dsimp [K_stat]; linarith) (Real.exp_pos _).le
  refine ⟨K, δ', hK_pos, hδ'_pos, fun t s hst x y ↦ ?_, fun s x y ↦ ?_, fun u hu x y ↦ ?_⟩
  · have hts_nn : (0 : ℝ) ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
    have h1 := (hbd₂ t s x y).1 hst
    have h2 := h_stat_bd ((t : ℝ) - (s : ℝ)) hts_nn x y
    have hexp_sub : Real.exp (-δ * ((t : ℝ) - (s : ℝ))) ≤
        Real.exp (-δ' * ((t : ℝ) - (s : ℝ))) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left δ δ₂, hts_nn])
    have hexp_sum : Real.exp (-δ₂ * ((t : ℝ) + (s : ℝ))) ≤
        Real.exp (-δ' * ((t : ℝ) - (s : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hmin : δ' ≤ δ₂ := min_le_right δ δ₂
      have ht_le : (t : ℝ) - (s : ℝ) ≤ (t : ℝ) + (s : ℝ) := by linarith [s.coe_nonneg]
      nlinarith [s.coe_nonneg, hδ'_pos, hts_nn]
    calc |ouTwoTimeCov m M ζ T t s x y|
        ≤ |ouTwoTimeCov m M ζ T t s x y -
            (NormedSpace.exp (-((t : ℝ) - (s : ℝ)) • driftMatrix m M ζ) *
              stationaryCov m M T) x y| +
            |(NormedSpace.exp (-((t : ℝ) - (s : ℝ)) • driftMatrix m M ζ) *
              stationaryCov m M T) x y| := by
          have := abs_add_le (ouTwoTimeCov m M ζ T t s x y -
            (NormedSpace.exp (-((t : ℝ) - (s : ℝ)) • driftMatrix m M ζ) *
              stationaryCov m M T) x y)
            ((NormedSpace.exp (-((t : ℝ) - (s : ℝ)) • driftMatrix m M ζ) *
              stationaryCov m M T) x y)
          rwa [sub_add_cancel] at this
      _ ≤ K₂ * Real.exp (-δ₂ * ((t : ℝ) + (s : ℝ))) +
            K_stat * Real.exp (-δ * ((t : ℝ) - (s : ℝ))) := add_le_add h1 h2
      _ ≤ K₂ * Real.exp (-δ' * ((t : ℝ) - (s : ℝ))) +
            K_stat * Real.exp (-δ' * ((t : ℝ) - (s : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left hexp_sum hK₂_pos.le)
            (mul_le_mul_of_nonneg_left hexp_sub hKs_pos.le)
      _ = (K_stat + K₂) * Real.exp (-δ' * ((t : ℝ) - (s : ℝ))) := by ring
      _ ≤ K * Real.exp (-δ' * ((t : ℝ) - (s : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · have h1 := (hbd₂ s s x y).1 le_rfl
    rw [ouTwoTimeCov_self, sub_self, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
      at h1
    have hstat_le : |stationaryCov m M T x y| ≤ K_stat := by
      simpa only [neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, mul_zero,
        Real.exp_zero, mul_one] using h_stat_bd 0 le_rfl x y
    have hexp_le : Real.exp (-δ₂ * ((s : ℝ) + (s : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hδ₂_pos, s.coe_nonneg])
    calc |ouSameTimeCov m M ζ T s x y|
        ≤ |ouSameTimeCov m M ζ T s x y - stationaryCov m M T x y| +
            |stationaryCov m M T x y| := by
          have := abs_add_le (ouSameTimeCov m M ζ T s x y - stationaryCov m M T x y)
            (stationaryCov m M T x y)
          rwa [sub_add_cancel] at this
      _ ≤ K₂ * Real.exp (-δ₂ * ((s : ℝ) + (s : ℝ))) + K_stat := add_le_add h1 hstat_le
      _ ≤ K₂ * 1 + K_stat := add_le_add (mul_le_mul_of_nonneg_left hexp_le hK₂_pos.le) le_rfl
      _ = K_stat + K₂ := by ring
      _ ≤ K := le_max_right _ _
  · have hexp : Real.exp (-δ * u) ≤ Real.exp (-δ' * u) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left δ δ₂, hu])
    exact (h_stat_bd u hu x y).trans
      (mul_le_mul (le_max_left _ _) hexp (Real.exp_pos _).le hK_pos.le)

theorem abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have h_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : Real.exp (-x) - Real.exp (-y) ≤ y - x := by
    have h1 : 1 - (y - x) ≤ Real.exp (-(y - x)) := by linarith [Real.add_one_le_exp (-(y - x))]
    have h2 : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have h3 : 1 - Real.exp (-(y - x)) ≤ y - x := by linarith
    have h4 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    rw [h2]
    exact (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left (sub_nonneg.mpr hxy) h4)
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact h_le ha hab
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hba))),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact h_le hb hba

theorem tendsto_inv_mul_exp_neg_sub_exp_neg (a b : ℝ) :
    Tendsto (fun τ : ℝ ↦ τ⁻¹ * (Real.exp (-τ * a) - Real.exp (-τ * b))) (𝓝[>] 0) (𝓝 (b - a)) := by
  have hd (c : ℝ) : Tendsto (fun τ : ℝ ↦ (Real.exp (-τ * c) - 1) / τ) (𝓝[>] 0) (𝓝 (-c)) := by
    have hder : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ * c)) (-c) 0 := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ -τ * c) (-c) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).neg.mul_const c)
      simpa using hlin.exp
    have hlim : Tendsto (fun τ : ℝ ↦ (τ - 0)⁻¹ • (Real.exp (-τ * c) - Real.exp (-(0 : ℝ) * c)))
        (𝓝[≠] 0) (𝓝 (-c)) := hder.tendsto_slope
    have hlim' : Tendsto (fun τ : ℝ ↦ (Real.exp (-τ * c) - 1) / τ) (𝓝[≠] 0) (𝓝 (-c)) :=
      hlim.congr fun τ ↦ by simp [smul_eq_mul, div_eq_inv_mul]
    exact hlim'.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)
  have hsub := (hd a).sub (hd b)
  rw [show -a - -b = b - a by ring] at hsub
  exact hsub.congr fun τ ↦ by ring

theorem tendsto_integral_Ioc_sub_left_of_dominated {g : ℝ → ℝ → ℝ} {g_lim bound : ℝ → ℝ}
    (hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)))
    (hg_meas : ∀ t : ℝ, 0 ≤ t → AEStronglyMeasurable (g t) (volume.restrict (Set.Ioc 0 t)))
    (hg_bound : ∀ t : ℝ, 0 ≤ t → ∀ u ∈ Set.Ioc (0 : ℝ) t, |g t u| ≤ bound u)
    (hg_lim : ∀ u : ℝ, 0 < u → Tendsto (fun t : ℝ ↦ g t u) atTop (𝓝 (g_lim u))) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), g (t : ℝ) ((t : ℝ) - s))
      atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), g_lim u)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ≥0 → ℝ → ℝ := fun t u ↦ (Set.Ioc (0 : ℝ) (t : ℝ)).indicator (g (t : ℝ)) u
  have hF_meas : ∀ᶠ t in (atTop : Filter ℝ≥0), AEStronglyMeasurable (F t) μ := by
    filter_upwards with t
    refine (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr ?_
    simpa [μ, Measure.restrict_restrict, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self] using
      hg_meas (t : ℝ) t.coe_nonneg
  have hF_bd : ∀ᶠ t in (atTop : Filter ℝ≥0), ∀ᵐ u ∂μ, ‖F t u‖ ≤ bound u := by
    filter_upwards with t
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Real.norm_eq_abs]
    dsimp only [F]
    by_cases hmem : u ∈ Set.Ioc (0 : ℝ) (t : ℝ)
    · rw [Set.indicator_of_mem hmem]
      exact hg_bound (t : ℝ) t.coe_nonneg u hmem
    · rw [Set.indicator_of_notMem hmem, abs_zero]
      exact (abs_nonneg (g u u)).trans (hg_bound u hu.le u ⟨hu, le_rfl⟩)
  have hF_lim : ∀ᵐ u ∂μ, Tendsto (fun t : ℝ≥0 ↦ F t u) atTop (𝓝 (g_lim u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hcomp := (hg_lim u hu).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop u.toNNReal] with t ht
    have hut : u ≤ (t : ℝ) := by
      have := NNReal.coe_le_coe.mpr ht
      rwa [Real.coe_toNNReal u hu.le] at this
    change g (t : ℝ) u = F t u
    exact (Set.indicator_of_mem (s := Set.Ioc (0 : ℝ) (t : ℝ)) ⟨hu, hut⟩ (g (t : ℝ))).symm
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bd hbound_int
    hF_lim
  refine hdct.congr fun t ↦ ?_
  dsimp only [F, μ]
  rw [intervalIntegral.integral_comp_sub_left (fun s ↦ g (t : ℝ) s) (t : ℝ), sub_self, sub_zero,
    intervalIntegral.integral_of_le t.coe_nonneg,
    setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]

theorem tendsto_setIntegral_Ioi_nhdsWithin_zero_of_dominated
    {f : ℝ → ℝ → ℝ} {f_lim bound : ℝ → ℝ}
    (hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)))
    (hf_meas : ∀ τ ∈ Set.Ioc (0 : ℝ) 1,
      AEStronglyMeasurable (f τ) (volume.restrict (Set.Ioi (0 : ℝ))))
    (hf_bound : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∀ u ∈ Set.Ioi (0 : ℝ), |f τ u| ≤ bound u)
    (hf_lim : ∀ u ∈ Set.Ioi (0 : ℝ),
      Tendsto (fun τ : ℝ ↦ f τ u) (𝓝[>] 0) (𝓝 (f_lim u))) :
    Tendsto (fun τ : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), f τ u)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in Set.Ioi (0 : ℝ), f_lim u)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hmem : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT one_pos
  have hf_m : ∀ᶠ τ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (f τ) μ :=
    eventually_of_mem hmem hf_meas
  have hf_b : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂μ, ‖f τ u‖ ≤ bound u := by
    filter_upwards [hmem] with τ hτ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]
    exact hf_bound τ hτ u hu
  have hf_l : ∀ᵐ u ∂μ, Tendsto (fun τ : ℝ ↦ f τ u) (𝓝[>] 0) (𝓝 (f_lim u)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall hf_lim)
  exact tendsto_integral_filter_of_dominated_convergence bound hf_m hf_b hbound_int hf_l

theorem tendsto_intervalIntegral_mul_const_of_exp_decay {a b : ℝ≥0 → ℝ} {C₁ C₂ δ : ℝ}
    (hδ : 0 < δ)
    (ha : ∀ t : ℝ≥0, |a t| ≤ C₁ * Real.exp (-δ * (t : ℝ)))
    (hb : ∀ s : ℝ≥0, |b s| ≤ C₂) :
    Tendsto (fun t : ℝ≥0 ↦ a t * ∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal) atTop (𝓝 0) := by
  have hC1 : 0 ≤ C₁ := by
    have h0 := (abs_nonneg (a 0)).trans (ha 0); simpa using h0
  have hC2 : 0 ≤ C₂ := (abs_nonneg (b 0)).trans (hb 0)
  have h_top : Tendsto (fun t : ℝ≥0 ↦ (C₁ * C₂ / δ) * ((δ * (t : ℝ)) ^ 1 *
      Real.exp (-(δ * (t : ℝ))))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ≥0 ↦ δ * (t : ℝ)) atTop atTop :=
      (Tendsto.const_mul_atTop hδ tendsto_id).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul).const_mul
      (C₁ * C₂ / δ)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_top
      (fun t ↦ norm_nonneg _) (fun t ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul]
  have hint_bd : |∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal| ≤ C₂ * (t : ℝ) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
      (f := fun s : ℝ ↦ b s.toNNReal) (C := C₂) fun s _ ↦ by
        rw [Real.norm_eq_abs]; exact hb s.toNNReal
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg] at h1
    linarith
  calc |a t| * |∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal|
      ≤ (C₁ * Real.exp (-δ * (t : ℝ))) * (C₂ * (t : ℝ)) :=
        mul_le_mul (ha t) hint_bd (abs_nonneg _) (by positivity)
    _ = (C₁ * C₂ / δ) * ((δ * (t : ℝ)) ^ 1 * Real.exp (-(δ * (t : ℝ)))) := by
        field_simp [hδ.ne']

end StationaryDoubleOU

end

end

end Papers.arxiv_2309_03328
