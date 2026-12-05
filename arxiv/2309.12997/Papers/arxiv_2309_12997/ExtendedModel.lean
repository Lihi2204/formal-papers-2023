module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Jiaxi Zhao, "Scaling Limits of
   the Wasserstein information matrix on Gaussian Mixture Models", arXiv:2309.12997 (v1),
   https://arxiv.org/abs/2309.12997. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2309_12997.DeltaOneGaussian
public import Papers.arxiv_2309_12997.SecondOrderMetric

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Extended 1D Gaussian Mixture Model, Wasserstein-Fisher Relation, and Multiscale Limit

Formalizes Section 3.3 (`\label{sec:ext-GMM}`, L714–841) of `arXiv:2309.12997v1`: extended
`(θ, μ)` tangent perturbations, scores, extended WIM, Theorem 6,
tangent subspace disjointness (L839–841), and Theorem 5 including the
rescaled block-diagonal limit (L745–761).

## Main declarations

- Mean perturbations and derivatives: `gmmMuTangentPDF`, `gmmMuTangentCDF`,
  `hasDerivAt_gmmPDF_mu`, `hasDerivAt_gmmCDF_mu`, `integral_Iic_gmmMuTangentPDF`,
  `integral_gmmMuTangentPDF_eq_zero`.
- Scores and extended WIM: `gmmThetaFisherScore`, `gmmThetaWassersteinScore`,
  `gmmMuWassersteinScore`, `gmmMuWassersteinMatrix`, `extGmmCrossWassersteinMatrix`,
  `extGmmWassersteinMatrix`, `isSymm_extGmmWassersteinMatrix`, `posSemidef_extGmmWassersteinMatrix`.
- Fisher–Wasserstein relation (`thm:WIG1`): `sigmaMatrix`,
  `sigmaMatrix_mulVec_muWassersteinScore`, `gmmFisherMatrix_eq_sigmaMatrix_mul`.
- Tangent subspaces: `thetaTangentSubspace`, `muTangentSubspace`,
  `linearIndependent_gmmThetaTangentPDF`, `linearIndependent_gmmMuTangentPDF`,
  `disjoint_thetaTangentSubspace_muTangentSubspace`.
- Multiscale and rescaled limits (`thm:extW-limit`): `tendsto_gmmMuWassersteinMatrix`,
  `tendsto_extGmmCrossWassersteinMatrix`, `tendsto_extGmmWassersteinMatrix_thetaTheta`,
  `extRescaleMatrix`, `extGmmRescaledWassersteinMatrix`, `tendsto_extGmmRescaledWassersteinMatrix`.

## Source correspondence

- `Scaling.tex` (`arXiv:2309.12997v1`, Section 3.3, L714–841).

## Formalization notes

- Theorem 6 (`\label{thm:WIG1}`, L771): the `(2, 3)` entry of `Σ` is printed in the source as
  `1 / p_2` instead of `1 / p_3` (`(p i.succ)⁻¹`). See `## Formalization Notes` in
  `Papers/arxiv_2309_12997/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_12997

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal Topology

/-! ### 1. Extended `(θ, μ)` Tangent Vectors, Scores, and Extended WIM -/

/-- Tangent density vector `∂_{μ_k} ρ_θ(x) = p_k ((x - μ_k) / σ_k²) ρ_k(x)`. -/
def gmmMuTangentPDF {m : ℕ} (p μ σ : Fin m → ℝ) (k : Fin m) (x : ℝ) : ℝ :=
  p k * ((x - μ k) / (σ k) ^ 2) * gaussianCompPDF (μ k) (σ k) x

/-- Definitional unfolding of `gmmMuTangentPDF`. -/
lemma gmmMuTangentPDF_def {m : ℕ} (p μ σ : Fin m → ℝ) (k : Fin m) :
    gmmMuTangentPDF p μ σ k =
      fun x ↦ p k * ((x - μ k) / (σ k) ^ 2) * gaussianCompPDF (μ k) (σ k) x := by rfl

/-- Pointwise evaluation of `gmmMuTangentPDF`. -/
@[simp, grind =]
theorem gmmMuTangentPDF_apply {m : ℕ} (p μ σ : Fin m → ℝ) (k : Fin m) (x : ℝ) :
    gmmMuTangentPDF p μ σ k x =
      p k * ((x - μ k) / (σ k) ^ 2) * gaussianCompPDF (μ k) (σ k) x := by rfl

/-- Tangent CDF perturbation `∂_{μ_k} F_θ(x) = -p_k ρ_k(x)`. -/
def gmmMuTangentCDF {m : ℕ} (p μ σ : Fin m → ℝ) (k : Fin m) (x : ℝ) : ℝ :=
  -p k * gaussianCompPDF (μ k) (σ k) x

/-- Definitional unfolding of `gmmMuTangentCDF`. -/
lemma gmmMuTangentCDF_def {m : ℕ} (p μ σ : Fin m → ℝ) (k : Fin m) :
    gmmMuTangentCDF p μ σ k = fun x ↦ -p k * gaussianCompPDF (μ k) (σ k) x := by rfl

/-- Pointwise evaluation of `gmmMuTangentCDF`. -/
@[simp, grind =]
theorem gmmMuTangentCDF_apply {m : ℕ} (p μ σ : Fin m → ℝ) (k : Fin m) (x : ℝ) :
    gmmMuTangentCDF p μ σ k x = -p k * gaussianCompPDF (μ k) (σ k) x := by rfl

/-- Derivative of `gaussianCompPDF` with respect to the component mean `μ₀`. -/
theorem hasDerivAt_gaussianCompPDF_mu (μ₀ σ₀ x : ℝ) :
    HasDerivAt (fun m ↦ gaussianCompPDF m σ₀ x)
      (((x - μ₀) / σ₀ ^ 2) * gaussianCompPDF μ₀ σ₀ x) μ₀ := by
  let v : ℝ≥0 := ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
  have h := TauCeti.Probability.hasDerivAt_gaussianPDFRealEReal v (x : EReal) μ₀
  simp only [TauCeti.Probability.gaussianPDFRealEReal_coe, EReal.toReal_coe] at h
  simp only [gaussianCompPDF_apply]
  refine h.congr_deriv ?_
  change (x - μ₀) * gaussianPDFReal μ₀ v x / σ₀ ^ 2 = ((x - μ₀) / σ₀ ^ 2) * gaussianPDFReal μ₀ v x
  ring

/-- Mean-parameter derivative `∂_{μ_k} ρ_θ(x) = gmmMuTangentPDF p μ σ k x`. -/
theorem hasDerivAt_gmmPDF_mu {m : ℕ} (p μ σ : Fin m → ℝ) (k : Fin m) (x : ℝ) :
    HasDerivAt (fun t ↦ gmmPDF p (Function.update μ k t) σ x)
      (gmmMuTangentPDF p μ σ k x) (μ k) := by
  simp_rw [gmmPDF_apply]
  have hterm : ∀ j : Fin m,
      HasDerivAt (fun t ↦ p j * gaussianCompPDF (Function.update μ k t j) (σ j) x)
        (if j = k then gmmMuTangentPDF p μ σ k x else 0) (μ k) := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, Function.update_self]
      convert (hasDerivAt_gaussianCompPDF_mu (μ j) (σ j) x).const_mul (p j) using 1
      rw [gmmMuTangentPDF_apply]; ring
    · simp only [hjk, ↓reduceIte, Function.update_of_ne hjk]
      exact hasDerivAt_const (μ k) _
  convert HasDerivAt.fun_sum fun j _ ↦ hterm j using 1
  simp

/-- Derivative of `gaussianCompCDF` with respect to the component mean `μ₀` when `σ₀ ≠ 0`. -/
theorem hasDerivAt_gaussianCompCDF_mu {μ₀ σ₀ : ℝ} (hσ : σ₀ ≠ 0) (x : ℝ) :
    HasDerivAt (fun m ↦ gaussianCompCDF m σ₀ x) (-gaussianCompPDF μ₀ σ₀ x) μ₀ := by
  let v : ℝ≥0 := ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ)
  have h := TauCeti.Probability.hasDerivAt_measureReal_gaussianReal_preimage_Iic hv (x : EReal) μ₀
  simp only [EReal.preimage_coe_Iic, ← cdf_eq_real,
    TauCeti.Probability.gaussianPDFRealEReal_coe] at h
  simpa only [gaussianCompCDF_apply, gaussianCompPDF_apply] using h

/-- Mean-parameter derivative `∂_{μ_k} F_θ(x) = gmmMuTangentCDF p μ σ k x` when `σ k ≠ 0`. -/
theorem hasDerivAt_gmmCDF_mu {m : ℕ} (p μ σ : Fin m → ℝ) {k : Fin m} (hσ : σ k ≠ 0) (x : ℝ) :
    HasDerivAt (fun t ↦ gmmCDF p (Function.update μ k t) σ x)
      (gmmMuTangentCDF p μ σ k x) (μ k) := by
  simp_rw [gmmCDF_apply]
  have hterm : ∀ j : Fin m,
      HasDerivAt (fun t ↦ p j * gaussianCompCDF (Function.update μ k t j) (σ j) x)
        (if j = k then gmmMuTangentCDF p μ σ k x else 0) (μ k) := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, Function.update_self]
      convert (hasDerivAt_gaussianCompCDF_mu hσ x).const_mul (p j) using 1
      rw [gmmMuTangentCDF_apply]; ring
    · simp only [hjk, ↓reduceIte, Function.update_of_ne hjk]
      exact hasDerivAt_const (μ k) _
  convert HasDerivAt.fun_sum fun j _ ↦ hterm j using 1
  simp

/-- Spatial derivative `∂_x (gmmMuTangentCDF p μ σ k)(x) = gmmMuTangentPDF p μ σ k x`. -/
theorem hasDerivAt_gmmMuTangentCDF_x {m : ℕ} (p μ σ : Fin m → ℝ) (k : Fin m) (x : ℝ) :
    HasDerivAt (gmmMuTangentCDF p μ σ k) (gmmMuTangentPDF p μ σ k x) x := by
  let v : ℝ≥0 := ⟨(σ k) ^ 2, sq_nonneg (σ k)⟩
  have hd := (TauCeti.Probability.hasDerivAt_gaussianPDFReal (μ k) v x).const_mul (-p k)
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv ?_
  · rw [gmmMuTangentCDF_apply, gaussianCompPDF_apply]
  · rw [gmmMuTangentPDF_apply, gaussianCompPDF_apply]
    change -p k * (-(x - μ k) / (σ k) ^ 2 * gaussianPDFReal (μ k) v x) = _
    ring

/-- Smoothness of the `μ_k`-tangent density perturbation `gmmMuTangentPDF p μ σ k`. -/
theorem contDiff_gmmMuTangentPDF {m : ℕ} (p μ σ : Fin m → ℝ) (k : Fin m)
    {r : WithTop ℕ∞} :
    ContDiff ℝ r (gmmMuTangentPDF p μ σ k) := by
  rw [gmmMuTangentPDF_def]
  simp_rw [gaussianCompPDF_def]
  exact ((contDiff_const.mul ((contDiff_id.sub contDiff_const).div_const _)).mul
    (TauCeti.Probability.contDiff_gaussianPDFReal _ _))

/-- Lebesgue integrability of the `μ_k`-tangent density perturbation `gmmMuTangentPDF p μ σ k`. -/
theorem integrable_gmmMuTangentPDF {m : ℕ} (p μ σ : Fin m → ℝ) (k : Fin m) :
    Integrable (gmmMuTangentPDF p μ σ k) := by
  by_cases hσ : σ k = 0
  · have hzero : gmmMuTangentPDF p μ σ k = 0 := by
      ext x
      simp only [gmmMuTangentPDF_apply, gaussianCompPDF_apply, hσ, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Pi.zero_apply]
      change p k * ((x - μ k) / 0) * gaussianPDFReal (μ k) (0 : ℝ≥0) x = 0; simp
    rw [hzero]; exact integrable_zero _ _ _
  · have hσ_pos : 0 < |σ k| := abs_pos.mpr hσ
    let a : ℝ := 1 / (4 * |σ k|)
    have ha : 0 < a := by positivity
    let C : ℝ := |p k| / ((σ k) ^ 2 * Real.sqrt (2 * Real.pi)) * (4 * Real.exp (1 / 8))
    have hdom_int : Integrable (fun x : ℝ ↦ C * Real.exp (-(a * |x - μ k|))) :=
      ((TauCeti.integrable_exp_neg_mul_abs ha).comp_sub_right (μ k)).const_mul C
    refine hdom_int.mono'
      (contDiff_gmmMuTangentPDF p μ σ k (r := (1 : ℕ∞))).continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hpdf : gaussianCompPDF (μ k) (σ k) x =
        (Real.sqrt (2 * Real.pi) * |σ k|)⁻¹ * Real.exp (-(x - μ k) ^ 2 / (2 * |σ k| ^ 2)) := by
      have heq : gaussianCompPDF (μ k) (σ k) x = gaussianCompPDF (μ k) |σ k| x := by
        simp only [gaussianCompPDF_apply, sq_abs]
      rw [heq, gaussianCompPDF_eq hσ_pos]
    set z : ℝ := |x - μ k| / |σ k|
    have hz_exp : z ≤ 4 * Real.exp (z / 4) := by linarith [Real.add_one_le_exp (z / 4)]
    have hquad : -(z ^ 2 / 2) + z / 4 ≤ 1 / 8 - z / 4 := by nlinarith [sq_nonneg (z - 1 / 2)]
    have hexp_eq : -(x - μ k) ^ 2 / (2 * |σ k| ^ 2) = -(z ^ 2 / 2) := by
      dsimp only [z]; rw [div_pow, sq_abs, sq_abs]; ring
    have haz : -(z / 4) = -(a * |x - μ k|) := by dsimp only [a, z]; ring
    rw [Real.norm_eq_abs, gmmMuTangentPDF_apply, abs_mul, abs_mul, abs_div, abs_sq,
      abs_of_nonneg (gaussianCompPDF_nonneg _ _ _), hpdf, hexp_eq]
    have hmul_eq : |p k| * (|x - μ k| / (σ k) ^ 2) *
        ((Real.sqrt (2 * Real.pi) * |σ k|)⁻¹ * Real.exp (-(z ^ 2 / 2))) =
        (|p k| / ((σ k) ^ 2 * Real.sqrt (2 * Real.pi))) * (z * Real.exp (-(z ^ 2 / 2))) := by
      dsimp only [z]; rw [← sq_abs (σ k)]; field_simp [hσ_pos.ne']
    rw [hmul_eq]
    have hcore : z * Real.exp (-(z ^ 2 / 2)) ≤ 4 * Real.exp (1 / 8) * Real.exp (-(z / 4)) :=
      (mul_le_mul_of_nonneg_right hz_exp (Real.exp_pos _).le).trans
        ((by rw [mul_assoc, ← Real.exp_add]; ring_nf : _ =
          4 * Real.exp (-(z ^ 2 / 2) + z / 4)).le.trans
          ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (by norm_num)).trans_eq
            (by rw [sub_eq_add_neg, Real.exp_add, mul_assoc])))
    rw [← haz]
    exact (mul_le_mul_of_nonneg_left hcore (by positivity)).trans_eq (by dsimp only [C]; ring)

private lemma tendsto_gaussianCompPDF_atTop (μ₀ : ℝ) {σ₀ : ℝ} (hσ : σ₀ ≠ 0) :
    Tendsto (gaussianCompPDF μ₀ σ₀) atTop (𝓝 0) := by
  have hσ_pos : 0 < |σ₀| := abs_pos.mpr hσ
  have hu : Tendsto (fun x : ℝ ↦ (x - μ₀) ^ 2 / (2 * |σ₀| ^ 2)) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_id.atTop_add tendsto_const_nhds)).atTop_div_const (by positivity)
  have hexp := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)).const_mul
    (Real.sqrt (2 * Real.pi) * |σ₀|)⁻¹
  rw [mul_zero] at hexp
  refine hexp.congr fun x ↦ ?_
  have heq : gaussianCompPDF μ₀ σ₀ x = gaussianCompPDF μ₀ |σ₀| x := by
    simp only [gaussianCompPDF_apply, sq_abs]
  rw [heq, gaussianCompPDF_eq hσ_pos]
  dsimp only [Function.comp_def]; rw [neg_div]

private lemma tendsto_gaussianCompPDF_atBot (μ₀ : ℝ) {σ₀ : ℝ} (hσ : σ₀ ≠ 0) :
    Tendsto (gaussianCompPDF μ₀ σ₀) atBot (𝓝 0) := by
  refine ((tendsto_gaussianCompPDF_atTop (-μ₀) hσ).comp tendsto_neg_atBot_atTop).congr fun x ↦ ?_
  change gaussianCompPDF (-μ₀) σ₀ (-x) = gaussianCompPDF μ₀ σ₀ x
  rw [gaussianCompPDF_apply, gaussianCompPDF_apply]
  simpa only [neg_neg] using
    TauCeti.Probability.gaussianPDFReal_neg (-μ₀) ⟨σ₀ ^ 2, sq_nonneg σ₀⟩ x

private lemma gmmMuTangent_zero_of_sigma_zero {m : ℕ} (p μ σ : Fin m → ℝ) {k : Fin m}
    (hσ : σ k = 0) (x : ℝ) :
    gmmMuTangentPDF p μ σ k x = 0 ∧ gmmMuTangentCDF p μ σ k x = 0 := by
  simp only [gmmMuTangentPDF_apply, gmmMuTangentCDF_apply, gaussianCompPDF_apply, hσ, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  change (p k * ((x - μ k) / 0) * gaussianPDFReal (μ k) (0 : ℝ≥0) x = 0) ∧
    (-p k * gaussianPDFReal (μ k) (0 : ℝ≥0) x = 0)
  simp

/-- Left-tail integral antiderivative `∫_{-∞}^x ∂_{μ_k} ρ_θ(s) ds = ∂_{μ_k} F_θ(x)`. -/
theorem integral_Iic_gmmMuTangentPDF {m : ℕ} (p μ σ : Fin m → ℝ) (k : Fin m) (x : ℝ) :
    ∫ s in Set.Iic x, gmmMuTangentPDF p μ σ k s = gmmMuTangentCDF p μ σ k x := by
  by_cases hσ : σ k = 0
  · simp_rw [(gmmMuTangent_zero_of_sigma_zero p μ σ hσ _).1,
      (gmmMuTangent_zero_of_sigma_zero p μ σ hσ x).2, integral_zero]
  · have hint := integrable_gmmMuTangentPDF p μ σ k
    have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Iic (μ := volume)
      (f := gmmMuTangentPDF p μ σ k) x hint.integrableOn (a := id) tendsto_id
    have hftc : ∀ a : ℝ, ∫ s in a..x, gmmMuTangentPDF p μ σ k s =
        gmmMuTangentCDF p μ σ k x - gmmMuTangentCDF p μ σ k a := fun a ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_gmmMuTangentCDF_x p μ σ k s) hint.intervalIntegrable
    have hbot : Tendsto (gmmMuTangentCDF p μ σ k) atBot (𝓝 0) := by
      have h0 := (tendsto_gaussianCompPDF_atBot (μ k) hσ).const_mul (-p k)
      rw [mul_zero] at h0; exact h0.congr fun y ↦ (gmmMuTangentCDF_apply p μ σ k y).symm
    have hsub : Tendsto (fun a : ℝ ↦ ∫ s in a..x, gmmMuTangentPDF p μ σ k s) atBot
        (𝓝 (gmmMuTangentCDF p μ σ k x)) := by
      simpa only [sub_zero] using (tendsto_const_nhds.sub hbot).congr fun a ↦ (hftc a).symm
    exact tendsto_nhds_unique hlim hsub

/-- Zero total integral of `gmmMuTangentPDF p μ σ k`, confirming `∂_{μ_k} ρ_θ ∈ C_0^∞`. -/
theorem integral_gmmMuTangentPDF_eq_zero {m : ℕ} (p μ σ : Fin m → ℝ) (k : Fin m) :
    ∫ x : ℝ, gmmMuTangentPDF p μ σ k x = 0 := by
  by_cases hσ : σ k = 0
  · simp_rw [(gmmMuTangent_zero_of_sigma_zero p μ σ hσ _).1, integral_zero]
  · have hint := integrable_gmmMuTangentPDF p μ σ k
    have htop_cdf : Tendsto (fun n : ℕ ↦ gmmMuTangentCDF p μ σ k (n : ℝ)) atTop (𝓝 0) := by
      have h0 := ((tendsto_gaussianCompPDF_atTop (μ k) hσ).comp
        tendsto_natCast_atTop_atTop).const_mul (-p k)
      rw [mul_zero] at h0; exact h0.congr fun n ↦ (gmmMuTangentCDF_apply p μ σ k (n : ℝ)).symm
    have htop_int :
        Tendsto (fun n : ℕ ↦ ∫ s : ℝ, (Set.Iic (n : ℝ)).indicator (gmmMuTangentPDF p μ σ k) s)
          atTop (𝓝 (∫ s : ℝ, gmmMuTangentPDF p μ σ k s)) := by
      refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖gmmMuTangentPDF p μ σ k s‖)
        (fun n ↦ hint.aestronglyMeasurable.indicator measurableSet_Iic)
        hint.norm (fun n ↦ ae_of_all _ fun s ↦ ?_) (ae_of_all _ fun s ↦ ?_)
      · by_cases hs : s ∈ Set.Iic (n : ℝ)
        · rw [Set.indicator_of_mem hs]
        · rw [Set.indicator_of_notMem hs, norm_zero]; exact norm_nonneg _
      · obtain ⟨N, hN⟩ := exists_nat_ge s
        refine tendsto_const_nhds.congr' (Eventually.mono (eventually_ge_atTop N) fun n hn ↦ ?_)
        dsimp only; rw [Set.indicator_of_mem (hN.trans (Nat.cast_le.mpr hn))]
    have heq : (fun n : ℕ ↦ ∫ s : ℝ, (Set.Iic (n : ℝ)).indicator (gmmMuTangentPDF p μ σ k) s) =
        fun n : ℕ ↦ gmmMuTangentCDF p μ σ k (n : ℝ) := by
      ext n
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Iic (n : ℝ))
        (fun _ hs ↦ Set.indicator_of_notMem hs _)]
      exact (setIntegral_congr_fun measurableSet_Iic fun _ hs ↦
        Set.indicator_of_mem hs _).trans (integral_Iic_gmmMuTangentPDF p μ σ k (n : ℝ))
    rw [heq] at htop_int; exact tendsto_nhds_unique htop_int htop_cdf

/-- Fisher score function `Φ_{F, i}(x) = (ρ_{i+1}(x) - ρ_i(x)) / ρ_θ(x)` for `θ_i`. -/
def gmmThetaFisherScore {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  gmmThetaTangentPDF μ σ i x / gmmPDF p μ σ x

/-- Definitional unfolding of `gmmThetaFisherScore`. -/
lemma gmmThetaFisherScore_def {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) (i : Fin n) :
    gmmThetaFisherScore p μ σ i = fun x ↦ gmmThetaTangentPDF μ σ i x / gmmPDF p μ σ x := by rfl

/-- Pointwise evaluation of `gmmThetaFisherScore`. -/
@[simp, grind =]
theorem gmmThetaFisherScore_apply {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) (i : Fin n) (x : ℝ) :
    gmmThetaFisherScore p μ σ i x = gmmThetaTangentPDF μ σ i x / gmmPDF p μ σ x := by rfl

/-- Wasserstein score `∇Φ_{θ_i}^W(x) = (F_i(x) - F_{i+1}(x)) / ρ_θ(x)` for `θ_i` (L783). -/
def gmmThetaWassersteinScore {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  -gmmThetaTangentCDF μ σ i x / gmmPDF p μ σ x

/-- Definitional unfolding of `gmmThetaWassersteinScore`. -/
lemma gmmThetaWassersteinScore_def {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) (i : Fin n) :
    gmmThetaWassersteinScore p μ σ i =
      fun x ↦ -gmmThetaTangentCDF μ σ i x / gmmPDF p μ σ x := by rfl

/-- Pointwise evaluation of `gmmThetaWassersteinScore`. -/
@[simp, grind =]
theorem gmmThetaWassersteinScore_apply {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) (i : Fin n) (x : ℝ) :
    gmmThetaWassersteinScore p μ σ i x = -gmmThetaTangentCDF μ σ i x / gmmPDF p μ σ x := by rfl

/-- Wasserstein score `∇Φ_{μ_k}^W(x) = p_k ρ_k(x) / ρ_θ(x)` for `μ_k` (L784, L827). -/
def gmmMuWassersteinScore {m : ℕ} (p μ σ : Fin m → ℝ) (k : Fin m) (x : ℝ) : ℝ :=
  -gmmMuTangentCDF p μ σ k x / gmmPDF p μ σ x

/-- Definitional unfolding of `gmmMuWassersteinScore`. -/
lemma gmmMuWassersteinScore_def {m : ℕ} (p μ σ : Fin m → ℝ) (k : Fin m) :
    gmmMuWassersteinScore p μ σ k =
      fun x ↦ -gmmMuTangentCDF p μ σ k x / gmmPDF p μ σ x := by rfl

/-- Pointwise evaluation of `gmmMuWassersteinScore`. -/
@[simp, grind =]
theorem gmmMuWassersteinScore_apply {m : ℕ} (p μ σ : Fin m → ℝ) (k : Fin m) (x : ℝ) :
    gmmMuWassersteinScore p μ σ k x = -gmmMuTangentCDF p μ σ k x / gmmPDF p μ σ x := by rfl

/-- `(μ, μ)` block of the extended 1D GMM Wasserstein information matrix. -/
def gmmMuWassersteinMatrix {m : ℕ} (p μ σ : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  pullbackWassersteinMatrix (gmmMuTangentCDF p μ σ) (gmmPDF p μ σ)

/-- Definitional unfolding of `gmmMuWassersteinMatrix`. -/
lemma gmmMuWassersteinMatrix_def {m : ℕ} (p μ σ : Fin m → ℝ) :
    gmmMuWassersteinMatrix p μ σ =
      pullbackWassersteinMatrix (gmmMuTangentCDF p μ σ) (gmmPDF p μ σ) := by rfl

/-- Entrywise formula for `gmmMuWassersteinMatrix`. -/
@[simp, grind =]
theorem gmmMuWassersteinMatrix_apply {m : ℕ} (p μ σ : Fin m → ℝ) (a b : Fin m) :
    gmmMuWassersteinMatrix p μ σ a b =
      ∫ x : ℝ, gmmMuTangentCDF p μ σ a x * gmmMuTangentCDF p μ σ b x / gmmPDF p μ σ x := by
  rw [gmmMuWassersteinMatrix, pullbackWassersteinMatrix_apply]

/-- `(θ, μ)` cross block of the extended 1D GMM Wasserstein information matrix. -/
def extGmmCrossWassersteinMatrix {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) :
    Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun i k ↦
    ∫ x : ℝ, gmmThetaTangentCDF μ σ i x * gmmMuTangentCDF p μ σ k x / gmmPDF p μ σ x

/-- Definitional unfolding of `extGmmCrossWassersteinMatrix`. -/
lemma extGmmCrossWassersteinMatrix_def {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) :
    extGmmCrossWassersteinMatrix p μ σ = Matrix.of fun i k ↦
      ∫ x : ℝ, gmmThetaTangentCDF μ σ i x * gmmMuTangentCDF p μ σ k x / gmmPDF p μ σ x := by rfl

/-- Entrywise formula for `extGmmCrossWassersteinMatrix`. -/
@[simp, grind =]
theorem extGmmCrossWassersteinMatrix_apply {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) (i : Fin n)
    (k : Fin (n + 1)) :
    extGmmCrossWassersteinMatrix p μ σ i k =
      ∫ x : ℝ, gmmThetaTangentCDF μ σ i x * gmmMuTangentCDF p μ σ k x / gmmPDF p μ σ x := by rfl

/-- Full extended `(θ, μ)` 1D GMM Wasserstein information matrix `G_W^{(ext)}(θ, μ; σ)`. -/
def extGmmWassersteinMatrix {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) :
    Matrix (Fin n ⊕ Fin (n + 1)) (Fin n ⊕ Fin (n + 1)) ℝ :=
  Matrix.fromBlocks (gmmWassersteinMatrix p μ σ) (extGmmCrossWassersteinMatrix p μ σ)
    (extGmmCrossWassersteinMatrix p μ σ)ᵀ (gmmMuWassersteinMatrix p μ σ)

/-- Definitional unfolding of `extGmmWassersteinMatrix`. -/
lemma extGmmWassersteinMatrix_def {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) :
    extGmmWassersteinMatrix p μ σ =
      Matrix.fromBlocks (gmmWassersteinMatrix p μ σ) (extGmmCrossWassersteinMatrix p μ σ)
        (extGmmCrossWassersteinMatrix p μ σ)ᵀ (gmmMuWassersteinMatrix p μ σ) := by rfl

/-- Upper-left `(θ, θ)` block evaluation of `extGmmWassersteinMatrix`. -/
@[simp, grind =]
theorem extGmmWassersteinMatrix_apply_inl_inl {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) (i j : Fin n) :
    extGmmWassersteinMatrix p μ σ (Sum.inl i) (Sum.inl j) = gmmWassersteinMatrix p μ σ i j := by
  rw [extGmmWassersteinMatrix_def, Matrix.fromBlocks_apply₁₁]

/-- Upper-right `(θ, μ)` block evaluation of `extGmmWassersteinMatrix`. -/
@[simp, grind =]
theorem extGmmWassersteinMatrix_apply_inl_inr {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) (i : Fin n)
    (k : Fin (n + 1)) :
    extGmmWassersteinMatrix p μ σ (Sum.inl i) (Sum.inr k) =
      extGmmCrossWassersteinMatrix p μ σ i k := by
  rw [extGmmWassersteinMatrix_def, Matrix.fromBlocks_apply₁₂]

/-- Lower-left `(μ, θ)` block evaluation of `extGmmWassersteinMatrix`. -/
@[simp, grind =]
theorem extGmmWassersteinMatrix_apply_inr_inl {n : ℕ} (p μ σ : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) (i : Fin n) :
    extGmmWassersteinMatrix p μ σ (Sum.inr k) (Sum.inl i) =
      extGmmCrossWassersteinMatrix p μ σ i k := by
  rw [extGmmWassersteinMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply]

/-- Lower-right `(μ, μ)` block evaluation of `extGmmWassersteinMatrix`. -/
@[simp, grind =]
theorem extGmmWassersteinMatrix_apply_inr_inr {n : ℕ} (p μ σ : Fin (n + 1) → ℝ)
    (a b : Fin (n + 1)) :
    extGmmWassersteinMatrix p μ σ (Sum.inr a) (Sum.inr b) = gmmMuWassersteinMatrix p μ σ a b := by
  rw [extGmmWassersteinMatrix_def, Matrix.fromBlocks_apply₂₂]

/-- Integrability of every entry of `gmmMuWassersteinMatrix p μ σ` for positive weights. -/
theorem integrable_gmmMuWassersteinMatrix_entry {m : ℕ} {p μ σ : Fin m → ℝ}
    (hp : ∀ k, 0 < p k) (a b : Fin m) :
    Integrable (fun x : ℝ ↦
      gmmMuTangentCDF p μ σ a x * gmmMuTangentCDF p μ σ b x / gmmPDF p μ σ x) := by
  have heq :
      (fun x : ℝ ↦ gmmMuTangentCDF p μ σ a x * gmmMuTangentCDF p μ σ b x / gmmPDF p μ σ x) =
        fun x ↦ (p a * p b) *
          (gaussianCompPDF (μ a) (σ a) x * gaussianCompPDF (μ b) (σ b) x / gmmPDF p μ σ x) := by
    ext x; simp only [gmmMuTangentCDF_apply]; ring
  rw [heq]
  exact (integrable_gaussianCompPDF_mul_div_gmmPDF hp a b).const_mul (p a * p b)

private lemma continuous_gaussianCompCDF_of_pos {μ₀ σ₀ : ℝ} (hσ : 0 < σ₀) :
    Continuous (gaussianCompCDF μ₀ σ₀) := by
  rw [gaussianCompCDF_def]
  have hv : (⟨σ₀ ^ 2, sq_nonneg σ₀⟩ : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
  exact continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal μ₀ hv x).continuousAt

/-- Integrability of every entry of `extGmmCrossWassersteinMatrix p μ σ`. -/
theorem integrable_extGmmCrossWassersteinMatrix_entry {n : ℕ} {p μ σ : Fin (n + 1) → ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, 0 < σ k) (i : Fin n) (k : Fin (n + 1)) :
    Integrable (fun x : ℝ ↦
      gmmThetaTangentCDF μ σ i x * gmmMuTangentCDF p μ σ k x / gmmPDF p μ σ x) := by
  have hθ := integrable_gmmWassersteinMatrix_entry (μ := μ) hp hσ i i
  have hμ := integrable_gmmMuWassersteinMatrix_entry (μ := μ) (σ := σ) hp k k
  have hcont : Continuous (fun x : ℝ ↦
      gmmThetaTangentCDF μ σ i x * gmmMuTangentCDF p μ σ k x / gmmPDF p μ σ x) := by
    have heq : (fun x : ℝ ↦
        gmmThetaTangentCDF μ σ i x * gmmMuTangentCDF p μ σ k x / gmmPDF p μ σ x) =
        fun x ↦ (gaussianCompCDF (μ i.succ) (σ i.succ) x -
          gaussianCompCDF (μ i.castSucc) (σ i.castSucc) x) *
          (-p k * gaussianCompPDF (μ k) (σ k) x) / gmmPDF p μ σ x := by
      ext x; simp only [gmmThetaTangentCDF_apply, gmmMuTangentCDF_apply]
    rw [heq]
    exact (((continuous_gaussianCompCDF_of_pos (hσ i.succ)).sub
        (continuous_gaussianCompCDF_of_pos (hσ i.castSucc))).mul
      (continuous_const.mul (continuous_gaussianCompPDF_of_pos (hσ k)))).div
      (continuous_gmmPDF p μ σ) fun x ↦ (gmmPDF_pos hp (fun m ↦ (hσ m).ne') x).ne'
  refine (hθ.add hμ).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hden_pos : 0 < gmmPDF p μ σ x := gmmPDF_pos hp (fun m ↦ (hσ m).ne') x
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hden_pos, Pi.add_apply, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  set u := |gmmThetaTangentCDF μ σ i x|
  set v := |gmmMuTangentCDF p μ σ k x|
  have huv : u * v ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (u - v), sq_nonneg u, sq_nonneg v]
  rw [← sq, ← sq]
  simpa only [u, v, sq_abs] using huv

/-- Symmetry of `gmmMuWassersteinMatrix`. -/
theorem isSymm_gmmMuWassersteinMatrix {m : ℕ} (p μ σ : Fin m → ℝ) :
    (gmmMuWassersteinMatrix p μ σ).IsSymm := isSymm_pullbackWassersteinMatrix _ _

/-- Positive semidefiniteness of `gmmMuWassersteinMatrix` for positive weights. -/
theorem posSemidef_gmmMuWassersteinMatrix {m : ℕ} {p μ σ : Fin m → ℝ} (hp : ∀ k, 0 < p k) :
    (gmmMuWassersteinMatrix p μ σ).PosSemidef :=
  posSemidef_pullbackWassersteinMatrix
    (fun x ↦ gmmPDF_nonneg μ σ (fun k ↦ (hp k).le) x) (integrable_gmmMuWassersteinMatrix_entry hp)

/-- Symmetry of `extGmmWassersteinMatrix`. -/
theorem isSymm_extGmmWassersteinMatrix {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) :
    (extGmmWassersteinMatrix p μ σ).IsSymm := by
  rw [extGmmWassersteinMatrix_def]
  exact Matrix.IsSymm.fromBlocks (isSymm_gmmWassersteinMatrix p μ σ) rfl
    (isSymm_gmmMuWassersteinMatrix p μ σ)

/-- Positive semidefiniteness of `extGmmWassersteinMatrix` for positive weights and scales. -/
theorem posSemidef_extGmmWassersteinMatrix {n : ℕ} {p μ σ : Fin (n + 1) → ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, 0 < σ k) :
    (extGmmWassersteinMatrix p μ σ).PosSemidef := by
  let v : Fin n ⊕ Fin (n + 1) → ℝ → ℝ :=
    Sum.elim (gmmThetaTangentCDF μ σ) (gmmMuTangentCDF p μ σ)
  have hentry : ∀ a b : Fin n ⊕ Fin (n + 1),
      extGmmWassersteinMatrix p μ σ a b = ∫ x : ℝ, v a x * v b x / gmmPDF p μ σ x := fun a b ↦ by
    rcases a with i | k <;> rcases b with j | l
    · exact gmmWassersteinMatrix_apply p μ σ i j
    · exact extGmmCrossWassersteinMatrix_apply p μ σ i l
    · rw [extGmmWassersteinMatrix_apply_inr_inl, extGmmCrossWassersteinMatrix_apply]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [v, mul_comm])
    · exact gmmMuWassersteinMatrix_apply p μ σ k l
  have hint : ∀ a b, Integrable (fun x : ℝ ↦ v a x * v b x / gmmPDF p μ σ x) := fun a b ↦ by
    rcases a with i | k <;> rcases b with j | l
    · exact integrable_gmmWassersteinMatrix_entry hp hσ i j
    · exact integrable_extGmmCrossWassersteinMatrix_entry hp hσ i l
    · simpa only [v, Sum.elim_inl, Sum.elim_inr, mul_comm] using
        integrable_extGmmCrossWassersteinMatrix_entry hp hσ j k
    · exact integrable_gmmMuWassersteinMatrix_entry hp k l
  refine ⟨by rw [Matrix.isHermitian_iff_isSymm]; exact isSymm_extGmmWassersteinMatrix p μ σ,
    fun c ↦ ?_⟩
  have hpt : ∀ x : ℝ,
      (∑ a ∈ c.support, ∑ b ∈ c.support, c a * (v a x * v b x / gmmPDF p μ σ x) * c b) =
        (∑ a ∈ c.support, c a * v a x) ^ 2 / gmmPDF p μ σ x := fun x ↦ by
    rw [sq, Finset.sum_mul, Finset.sum_div]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hint_ab : ∀ a b, Integrable (fun x ↦ c a * (v a x * v b x / gmmPDF p μ σ x) * c b) :=
    fun a b ↦ ((hint a b).const_mul (c a)).mul_const (c b)
  have hsum_int :
      (∑ a ∈ c.support, ∑ b ∈ c.support,
          c a * (∫ x : ℝ, v a x * v b x / gmmPDF p μ σ x) * c b) =
        ∫ x : ℝ, (∑ a ∈ c.support, c a * v a x) ^ 2 / gmmPDF p μ σ x := by
    have h1 :
        (∑ a ∈ c.support, ∑ b ∈ c.support,
            c a * (∫ x : ℝ, v a x * v b x / gmmPDF p μ σ x) * c b) =
          ∑ a ∈ c.support,
            ∫ x : ℝ, ∑ b ∈ c.support, c a * (v a x * v b x / gmmPDF p μ σ x) * c b :=
      Finset.sum_congr rfl fun a _ ↦ by
        simp_rw [← integral_const_mul, ← integral_mul_const]
        exact (integral_finsetSum c.support fun b _ ↦ hint_ab a b).symm
    rw [h1, ← integral_finsetSum c.support fun a _ ↦
      integrable_finsetSum c.support fun b _ ↦ hint_ab a b]
    exact integral_congr_ae (ae_of_all _ hpt)
  have hquad :
      (c.sum fun a ca ↦ c.sum fun b cb ↦ star ca * extGmmWassersteinMatrix p μ σ a b * cb) =
        ∫ x : ℝ, (∑ a ∈ c.support, c a * v a x) ^ 2 / gmmPDF p μ σ x := by
    simp_rw [Finsupp.sum, star_trivial, hentry]; exact hsum_int
  rw [hquad]
  exact integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (gmmPDF_nonneg μ σ (fun k ↦ (hp k).le) x)

/-! ### 2. Theorem 6: Fisher–Wasserstein Matrix Identity -/

/-- Repaired transformation matrix `Σ ∈ ℝ^{n × (n + 1)}` (`\label{thm:WIG1}`, L769–775) with
row `i` equal to `-1 / p_i` at `i.castSucc` and `1 / p_{i+1}` at `i.succ`. -/
def sigmaMatrix {n : ℕ} (p : Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun i k ↦
    if k = i.castSucc then -(p i.castSucc)⁻¹ else if k = i.succ then (p i.succ)⁻¹ else 0

/-- Definitional unfolding of `sigmaMatrix`. -/
lemma sigmaMatrix_def {n : ℕ} (p : Fin (n + 1) → ℝ) :
    sigmaMatrix p = Matrix.of fun i k ↦
      if k = i.castSucc then -(p i.castSucc)⁻¹ else if k = i.succ then (p i.succ)⁻¹ else 0 := by
  rfl

/-- Entrywise evaluation of `sigmaMatrix`. -/
@[simp, grind =]
theorem sigmaMatrix_apply {n : ℕ} (p : Fin (n + 1) → ℝ) (i : Fin n) (k : Fin (n + 1)) :
    sigmaMatrix p i k =
      if k = i.castSucc then -(p i.castSucc)⁻¹ else if k = i.succ then (p i.succ)⁻¹ else 0 := by
  rfl

/-- Action of `sigmaMatrix p` on any vector `v : Fin (n + 1) → ℝ`. -/
theorem sigmaMatrix_mulVec {n : ℕ} (p : Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ) (i : Fin n) :
    (sigmaMatrix p *ᵥ v) i = -(p i.castSucc)⁻¹ * v i.castSucc + (p i.succ)⁻¹ * v i.succ := by
  rw [Matrix.mulVec, dotProduct]
  have hne : i.castSucc ≠ i.succ := i.castSucc_lt_succ.ne
  have hterm : ∀ k : Fin (n + 1), sigmaMatrix p i k * v k =
      (if k = i.castSucc then -(p i.castSucc)⁻¹ * v k else 0) +
        (if k = i.succ then (p i.succ)⁻¹ * v k else 0) := fun k ↦ by
    rw [sigmaMatrix_apply]
    split_ifs with h1 h2 <;> [exact absurd (h1.symm.trans h2) hne; simp; simp; simp]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Vector score relation `Σ ∇Φ_W = Φ_F` (repaired L831). -/
theorem sigmaMatrix_mulVec_muWassersteinScore {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp : ∀ k, p k ≠ 0) (μ σ : Fin (n + 1) → ℝ) (i : Fin n) (x : ℝ) :
    (sigmaMatrix p *ᵥ (fun k ↦ gmmMuWassersteinScore p μ σ k x)) i =
      gmmThetaFisherScore p μ σ i x := by
  rw [sigmaMatrix_mulVec]
  simp only [gmmMuWassersteinScore_apply, gmmMuTangentCDF_apply, gmmThetaFisherScore_apply,
    gmmThetaTangentPDF_apply, neg_mul, neg_neg]
  have h1 : (p i.castSucc)⁻¹ * (p i.castSucc * gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x /
      gmmPDF p μ σ x) = gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x / gmmPDF p μ σ x := by
    rw [mul_div_assoc', ← mul_assoc, inv_mul_cancel₀ (hp i.castSucc), one_mul]
  have h2 : (p i.succ)⁻¹ * (p i.succ * gaussianCompPDF (μ i.succ) (σ i.succ) x /
      gmmPDF p μ σ x) = gaussianCompPDF (μ i.succ) (σ i.succ) x / gmmPDF p μ σ x := by
    rw [mul_div_assoc', ← mul_assoc, inv_mul_cancel₀ (hp i.succ), one_mul]
  rw [h1, h2]; ring

/-- Dual expectation identity for `gmmFisherMatrix` in terms of `gmmThetaFisherScore` (L835). -/
theorem gmmFisherMatrix_eq_integral_score {n : ℕ} {p μ σ : Fin (n + 1) → ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0) (i j : Fin n) :
    gmmFisherMatrix p μ σ i j =
      ∫ x : ℝ, gmmThetaFisherScore p μ σ i x * gmmThetaFisherScore p μ σ j x *
        gmmPDF p μ σ x := by
  rw [gmmFisherMatrix_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hden : gmmPDF p μ σ x ≠ 0 := (gmmPDF_pos hp hσ x).ne'
  simp only [gmmThetaFisherScore_apply]; field_simp [hden]

/-- Dual expectation identity for `gmmMuWassersteinMatrix` in terms of
`gmmMuWassersteinScore` (L835). -/
theorem gmmMuWassersteinMatrix_eq_integral_score {m : ℕ} {p μ σ : Fin m → ℝ}
    (hp : ∀ k, 0 < p k) (hσ : ∀ k, σ k ≠ 0) (a b : Fin m) :
    gmmMuWassersteinMatrix p μ σ a b =
      ∫ x : ℝ, gmmMuWassersteinScore p μ σ a x * gmmMuWassersteinScore p μ σ b x *
        gmmPDF p μ σ x := by
  cases m with
  | zero => exact a.elim0
  | succ _ =>
    rw [gmmMuWassersteinMatrix_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hden : gmmPDF p μ σ x ≠ 0 := (gmmPDF_pos hp hσ x).ne'
    simp only [gmmMuWassersteinScore_apply]; field_simp [hden]

/-- Theorem 6: `G_F = Σ G_W(μ) Σᵀ` relating the
`θ`-coordinate Fisher information matrix to the `μ`-coordinate Wasserstein information matrix. -/
theorem gmmFisherMatrix_eq_sigmaMatrix_mul {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp : ∀ k, 0 < p k) (μ σ : Fin (n + 1) → ℝ) :
    gmmFisherMatrix p μ σ = sigmaMatrix p * gmmMuWassersteinMatrix p μ σ * (sigmaMatrix p)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  have hmul : ∀ b : Fin (n + 1),
      (sigmaMatrix p * gmmMuWassersteinMatrix p μ σ) i b =
        -(p i.castSucc)⁻¹ * gmmMuWassersteinMatrix p μ σ i.castSucc b +
          (p i.succ)⁻¹ * gmmMuWassersteinMatrix p μ σ i.succ b := fun b ↦ by
    rw [Matrix.mul_apply]
    simpa only [Matrix.mulVec, dotProduct] using
      sigmaMatrix_mulVec p (fun a ↦ gmmMuWassersteinMatrix p μ σ a b) i
  have hcol :
      (∑ b : Fin (n + 1),
          (sigmaMatrix p * gmmMuWassersteinMatrix p μ σ) i b * (sigmaMatrix p)ᵀ b j) =
        -(p j.castSucc)⁻¹ * (sigmaMatrix p * gmmMuWassersteinMatrix p μ σ) i j.castSucc +
          (p j.succ)⁻¹ * (sigmaMatrix p * gmmMuWassersteinMatrix p μ σ) i j.succ := by
    simp_rw [Matrix.transpose_apply, mul_comm _ (sigmaMatrix p j _)]
    simpa only [Matrix.mulVec, dotProduct] using
      sigmaMatrix_mulVec p (fun b ↦ (sigmaMatrix p * gmmMuWassersteinMatrix p μ σ) i b) j
  rw [hcol, hmul j.castSucc, hmul j.succ]
  let f : Fin (n + 1) → Fin (n + 1) → ℝ → ℝ := fun a b x ↦
    gaussianCompPDF (μ a) (σ a) x * gaussianCompPDF (μ b) (σ b) x / gmmPDF p μ σ x
  have hpair : ∀ a b : Fin (n + 1),
      (p a)⁻¹ * (p b)⁻¹ * gmmMuWassersteinMatrix p μ σ a b = ∫ x : ℝ, f a b x := fun a b ↦ by
    rw [gmmMuWassersteinMatrix_apply, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [f, gmmMuTangentCDF_apply]; field_simp [(hp a).ne', (hp b).ne']
  have hf : ∀ a b, Integrable (f a b) := fun a b ↦
    integrable_gaussianCompPDF_mul_div_gmmPDF (μ := μ) (σ := σ) hp a b
  have h12 : Integrable (fun x ↦ f i.succ j.succ x - f i.succ j.castSucc x) :=
    (hf i.succ j.succ).sub (hf i.succ j.castSucc)
  have h123 : Integrable (fun x ↦
      f i.succ j.succ x - f i.succ j.castSucc x - f i.castSucc j.succ x) :=
    h12.sub (hf i.castSucc j.succ)
  have hpt :
      (fun x : ℝ ↦ gmmThetaTangentPDF μ σ i x * gmmThetaTangentPDF μ σ j x / gmmPDF p μ σ x) =
        fun x ↦ f i.succ j.succ x - f i.succ j.castSucc x -
          f i.castSucc j.succ x + f i.castSucc j.castSucc x := by
    ext x; simp only [f, gmmThetaTangentPDF_apply]; ring
  rw [gmmFisherMatrix_apply, hpt, integral_add h123 (hf i.castSucc j.castSucc),
    integral_sub h12 (hf i.castSucc j.succ), integral_sub (hf i.succ j.succ) (hf i.succ j.castSucc),
    ← hpair i.succ j.succ, ← hpair i.succ j.castSucc, ← hpair i.castSucc j.succ,
    ← hpair i.castSucc j.castSucc]
  ring

/-! ### 3. Disjointness of `θ`- and `μ`-Tangent Subspaces (L839–841) -/

/-- Tangent subspace `V_θ^F = span { ∂_{θ_i} ρ_θ : i ∈ Fin n }` (L840). -/
def thetaTangentSubspace {n : ℕ} (μ σ : Fin (n + 1) → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range (gmmThetaTangentPDF μ σ))

/-- Definitional unfolding of `thetaTangentSubspace`. -/
lemma thetaTangentSubspace_def {n : ℕ} (μ σ : Fin (n + 1) → ℝ) :
    thetaTangentSubspace μ σ = Submodule.span ℝ (Set.range (gmmThetaTangentPDF μ σ)) := by rfl

/-- Tangent subspace `V_θ^W = span { ∂_{μ_k} ρ_θ : k ∈ Fin (n + 1) }` (L840). -/
def muTangentSubspace {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range (gmmMuTangentPDF p μ σ))

/-- Definitional unfolding of `muTangentSubspace`. -/
lemma muTangentSubspace_def {n : ℕ} (p μ σ : Fin (n + 1) → ℝ) :
    muTangentSubspace p μ σ = Submodule.span ℝ (Set.range (gmmMuTangentPDF p μ σ)) := by rfl

private lemma tendsto_affine_mul_exp_quad_atTop {A B c₁ c₀ : ℝ}
    (hc : 0 < c₁ ∨ (c₁ = 0 ∧ c₀ < 0)) :
    Tendsto (fun x : ℝ ↦ (A + B * x) * Real.exp (-c₁ * x ^ 2 + c₀ * x)) atTop (𝓝 0) := by
  let r : ℝ := if 0 < c₁ then 1 else -c₀
  have hr : 0 < r := by rcases hc with h1 | ⟨rfl, h0⟩ <;> simp [r, *]
  have hev_lin : ∀ᶠ x in atTop, r ≤ c₁ * x - c₀ := by
    rcases hc with h1 | ⟨h1, h0⟩
    · simp only [r, h1, ↓reduceIte]
      exact ((tendsto_id.const_mul_atTop h1).atTop_add tendsto_const_nhds).eventually
        (eventually_ge_atTop 1)
    · subst h1; simp only [r, lt_irrefl, ↓reduceIte, zero_mul, zero_sub]
      exact Eventually.of_forall fun _ ↦ le_rfl
  have hrx : Tendsto (fun x : ℝ ↦ r * x) atTop atTop := tendsto_id.const_mul_atTop hr
  have h1 : Tendsto (fun x : ℝ ↦ |A| * Real.exp (-(r * x))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hrx)).const_mul |A|)
  have h2 : Tendsto (fun x : ℝ ↦ (|B| / r) * ((r * x) ^ 1 * Real.exp (-(r * x)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hrx).const_mul (|B| / r))
  have hlim := h1.add h2; rw [add_zero] at hlim
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hev_lin] with x hx0 hlin
  have hexp : -c₁ * x ^ 2 + c₀ * x ≤ -(r * x) := by nlinarith [mul_le_mul_of_nonneg_right hlin hx0]
  have hn : ‖(A + B * x) * Real.exp (-c₁ * x ^ 2 + c₀ * x)‖ ≤
      (|A| + |B| * x) * Real.exp (-(r * x)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul ((abs_add_le A (B * x)).trans (by rw [abs_mul, abs_of_nonneg hx0]))
      (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity)
  exact hn.trans_eq (by field_simp [hr.ne'])

private lemma gaussian_pdf_and_score_eq_zero {m : ℕ} {μ σ : Fin m → ℝ}
    (hμ : Function.Injective μ) (hσ : ∀ k, 0 < σ k) {a b : Fin m → ℝ}
    (h : ∀ x : ℝ, (∑ k : Fin m, (a k + b k * (x - μ k)) * gaussianCompPDF (μ k) (σ k) x) = 0) :
    ∀ k : Fin m, a k = 0 ∧ b k = 0 := by
  by_contra! hne
  let S : Finset (Fin m) := Finset.univ.filter fun k ↦ a k ≠ 0 ∨ b k ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := hne
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩⟩
    by_contra h0; rw [not_or, not_ne_iff, not_ne_iff] at h0; exact hk h0.1 h0.2
  obtain ⟨k₁, hk₁S, hk₁_max⟩ := Finset.exists_max_image S σ hS
  let T : Finset (Fin m) := S.filter fun k ↦ σ k = σ k₁
  obtain ⟨k₀, hk₀T, hk₀_max⟩ := Finset.exists_max_image T μ ⟨k₁, Finset.mem_filter.mpr ⟨hk₁S, rfl⟩⟩
  have hk₀S : k₀ ∈ S := (Finset.mem_filter.mp hk₀T).1
  have hσ₀_eq : σ k₀ = σ k₁ := (Finset.mem_filter.mp hk₀T).2
  have hs₀ : 0 < σ k₀ := hσ k₀
  have hsumS : ∀ x : ℝ, (∑ k ∈ S, (a k + b k * (x - μ k)) * gaussianCompPDF (μ k) (σ k) x) = 0 :=
    fun x ↦ by
      rw [← h x]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hkS ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_ne_iff] at hkS
      simp [hkS.1, hkS.2]
  have hratio_zero : ∀ k ∈ S, k ≠ k₀ →
      Tendsto (fun x : ℝ ↦ (a k + b k * (x - μ k)) *
        gaussianCompPDF (μ k) (σ k) x / gaussianCompPDF (μ k₀) (σ k₀) x) atTop (𝓝 0) := by
    intro k hkS hk_ne
    have hk_le_s : σ k ≤ σ k₀ := hσ₀_eq ▸ hk₁_max k hkS
    have hsk : 0 < σ k := hσ k
    let c₁ : ℝ := 1 / (2 * (σ k) ^ 2) - 1 / (2 * (σ k₀) ^ 2)
    let c₀ : ℝ := μ k / (σ k) ^ 2 - μ k₀ / (σ k₀) ^ 2
    let c₂ : ℝ := (μ k₀) ^ 2 / (2 * (σ k₀) ^ 2) - (μ k) ^ 2 / (2 * (σ k) ^ 2)
    let C : ℝ := (σ k₀ / σ k) * Real.exp c₂
    have hc : 0 < c₁ ∨ (c₁ = 0 ∧ c₀ < 0) := by
      rcases lt_or_eq_of_le hk_le_s with hlt | heq
      · left; dsimp only [c₁]
        rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
        nlinarith [hsk, hs₀]
      · right
        have hμ_lt : μ k < μ k₀ :=
          lt_of_le_of_ne (hk₀_max k (Finset.mem_filter.mpr ⟨hkS, heq.trans hσ₀_eq⟩))
            fun hm ↦ hk_ne (hμ hm)
        refine ⟨by simp [c₁, heq], ?_⟩
        dsimp only [c₀]; rw [heq, ← sub_div, div_neg_iff]
        exact Or.inr ⟨sub_neg.mpr hμ_lt, sq_pos_of_pos hs₀⟩
    have hrew : ∀ x : ℝ, (a k + b k * (x - μ k)) *
        gaussianCompPDF (μ k) (σ k) x / gaussianCompPDF (μ k₀) (σ k₀) x =
        (C * (a k - b k * μ k) + (C * b k) * x) * Real.exp (-c₁ * x ^ 2 + c₀ * x) := by
      intro x; rw [gaussianCompPDF_eq hsk, gaussianCompPDF_eq hs₀]
      have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have hexp : Real.exp (-(x - μ k) ^ 2 / (2 * (σ k) ^ 2)) /
          Real.exp (-(x - μ k₀) ^ 2 / (2 * (σ k₀) ^ 2)) =
          Real.exp c₂ * Real.exp (-c₁ * x ^ 2 + c₀ * x) := by
        rw [← Real.exp_sub, ← Real.exp_add]; congr 1
        dsimp only [c₁, c₀, c₂]; field_simp [hsk.ne', hs₀.ne']; ring
      have hfac : ((Real.sqrt (2 * Real.pi) * σ k)⁻¹ *
            Real.exp (-(x - μ k) ^ 2 / (2 * (σ k) ^ 2))) /
          ((Real.sqrt (2 * Real.pi) * σ k₀)⁻¹ *
            Real.exp (-(x - μ k₀) ^ 2 / (2 * (σ k₀) ^ 2))) =
          C * Real.exp (-c₁ * x ^ 2 + c₀ * x) := by
        calc _ = (σ k₀ / σ k) * (Real.exp (-(x - μ k) ^ 2 / (2 * (σ k) ^ 2)) /
                Real.exp (-(x - μ k₀) ^ 2 / (2 * (σ k₀) ^ 2))) := by
              field_simp [hsqrt_pos.ne', hsk.ne', hs₀.ne']
          _ = C * Real.exp (-c₁ * x ^ 2 + c₀ * x) := by dsimp only [C]; rw [hexp]; ring
      rw [mul_div_assoc, hfac]; ring
    simp_rw [hrew]; exact tendsto_affine_mul_exp_quad_atTop hc
  have hb₀ : b k₀ = 0 := by
    have hterm : ∀ k ∈ S.erase k₀, Tendsto (fun x : ℝ ↦
        (a k + b k * (x - μ k)) * gaussianCompPDF (μ k) (σ k) x /
          (x * gaussianCompPDF (μ k₀) (σ k₀) x)) atTop (𝓝 0) := fun k hk ↦ by
      have hk' := Finset.mem_erase.mp hk
      have h1 := tendsto_inv_atTop_zero.mul (hratio_zero k hk'.2 hk'.1)
      rw [zero_mul] at h1; exact h1.congr fun x ↦ by rw [inv_mul_eq_div, div_div, mul_comm _ x]
    have hrest : Tendsto (fun x : ℝ ↦ ∑ k ∈ S.erase k₀,
        ((a k + b k * (x - μ k)) * gaussianCompPDF (μ k) (σ k) x /
          (x * gaussianCompPDF (μ k₀) (σ k₀) x))) atTop (𝓝 0) := by
      have hsum := tendsto_finsetSum (S.erase k₀) hterm; rwa [Finset.sum_const_zero] at hsum
    have hlead : Tendsto (fun x : ℝ ↦ (a k₀ + b k₀ * (x - μ k₀)) / x) atTop (𝓝 (b k₀)) := by
      have h0 := (tendsto_inv_atTop_zero.const_mul (a k₀ - b k₀ * μ k₀)).add_const (b k₀)
      rw [mul_zero, zero_add] at h0
      refine h0.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun x hx ↦ ?_)
      field_simp [hx.ne']; ring
    have htot := hlead.add hrest; rw [add_zero] at htot
    have hzero_ev : ∀ᶠ x in atTop,
        (a k₀ + b k₀ * (x - μ k₀)) / x + ∑ k ∈ S.erase k₀,
          ((a k + b k * (x - μ k)) * gaussianCompPDF (μ k) (σ k) x /
            (x * gaussianCompPDF (μ k₀) (σ k₀) x)) = 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hlead_eq : (a k₀ + b k₀ * (x - μ k₀)) / x =
          (a k₀ + b k₀ * (x - μ k₀)) * gaussianCompPDF (μ k₀) (σ k₀) x /
            (x * gaussianCompPDF (μ k₀) (σ k₀) x) := by
        have hpdf_ne : gaussianCompPDF (μ k₀) (σ k₀) x ≠ 0 := (gaussianCompPDF_pos hs₀ x).ne'
        field_simp [hx.ne', hpdf_ne]
      rw [hlead_eq, ← Finset.sum_div, ← add_div, Finset.add_sum_erase S
        (fun k ↦ (a k + b k * (x - μ k)) * gaussianCompPDF (μ k) (σ k) x) hk₀S, hsumS x, zero_div]
    exact tendsto_nhds_unique htot (tendsto_const_nhds.congr' (hzero_ev.mono fun _ h ↦ h.symm))
  have ha₀ : a k₀ = 0 := by
    have hrest : Tendsto (fun x : ℝ ↦ ∑ k ∈ S.erase k₀,
        ((a k + b k * (x - μ k)) * gaussianCompPDF (μ k) (σ k) x /
          gaussianCompPDF (μ k₀) (σ k₀) x)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum (S.erase k₀) fun k hk ↦
        hratio_zero k (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1
    have htot := tendsto_const_nhds (x := a k₀) |>.add hrest; rw [add_zero] at htot
    have hzero_ev : ∀ x : ℝ, a k₀ + ∑ k ∈ S.erase k₀,
        ((a k + b k * (x - μ k)) * gaussianCompPDF (μ k) (σ k) x /
          gaussianCompPDF (μ k₀) (σ k₀) x) = 0 := fun x ↦ by
      have hlead_eq : a k₀ = (a k₀ + b k₀ * (x - μ k₀)) * gaussianCompPDF (μ k₀) (σ k₀) x /
          gaussianCompPDF (μ k₀) (σ k₀) x := by
        rw [hb₀, zero_mul, add_zero, mul_div_cancel_right₀ _ (gaussianCompPDF_pos hs₀ x).ne']
      rw [hlead_eq, ← Finset.sum_div, ← add_div, Finset.add_sum_erase S
        (fun k ↦ (a k + b k * (x - μ k)) * gaussianCompPDF (μ k) (σ k) x) hk₀S, hsumS x, zero_div]
    exact tendsto_nhds_unique (by simpa only [hzero_ev] using htot) tendsto_const_nhds
  rcases (Finset.mem_filter.mp hk₀S).2 with ha_ne | hb_ne
  · exact ha_ne ha₀
  · exact hb_ne hb₀

private lemma sum_thetaCoeff_mul_gaussianCompPDF {n : ℕ} (c : Fin n → ℝ)
    (μ σ : Fin (n + 1) → ℝ) (x : ℝ) :
    (∑ k : Fin (n + 1),
        ((if h0 : 0 < k.val then c ⟨k.val - 1, Nat.sub_lt_right_of_lt_add h0 k.isLt⟩ else 0) -
          (if hn : k.val < n then c ⟨k.val, hn⟩ else 0)) *
        gaussianCompPDF (μ k) (σ k) x) =
      ∑ i : Fin n, c i * gmmThetaTangentPDF μ σ i x := by
  have h1 : (∑ k : Fin (n + 1),
      (if h0 : 0 < k.val then c ⟨k.val - 1, Nat.sub_lt_right_of_lt_add h0 k.isLt⟩ else 0) *
        gaussianCompPDF (μ k) (σ k) x) =
      ∑ i : Fin n, c i * gaussianCompPDF (μ i.succ) (σ i.succ) x := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add,
      Fin.val_succ, Nat.zero_lt_succ, add_tsub_cancel_right]
  have h2 : (∑ k : Fin (n + 1),
      (if hn : k.val < n then c ⟨k.val, hn⟩ else 0) * gaussianCompPDF (μ k) (σ k) x) =
      ∑ i : Fin n, c i * gaussianCompPDF (μ i.castSucc) (σ i.castSucc) x := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
      zero_mul, add_zero]
  simp_rw [sub_mul, Finset.sum_sub_distrib, h1, h2, ← Finset.sum_sub_distrib,
    gmmThetaTangentPDF_apply, ← mul_sub]

/-- Linear independence of the combined Gaussian density and score family
`{ρ_k, (x - μ_k) ρ_k}` for injective means `μ` and positive scales `σ`. -/
theorem linearIndependent_gaussianPDF_and_score {m : ℕ} {μ σ : Fin m → ℝ}
    (hμ : Function.Injective μ) (hσ : ∀ k, 0 < σ k) :
    LinearIndependent ℝ (Sum.elim (fun k x ↦ gaussianCompPDF (μ k) (σ k) x)
      (fun k x ↦ (x - μ k) * gaussianCompPDF (μ k) (σ k) x)) := by
  rw [linearIndependent_iff']; intro s g hg
  let a : Fin m → ℝ := fun k ↦ if Sum.inl k ∈ s then g (Sum.inl k) else 0
  let b : Fin m → ℝ := fun k ↦ if Sum.inr k ∈ s then g (Sum.inr k) else 0
  have hsum : ∀ x : ℝ,
      (∑ k : Fin m, (a k + b k * (x - μ k)) * gaussianCompPDF (μ k) (σ k) x) = 0 := fun x ↦ by
    let g' : Fin m ⊕ Fin m → ℝ := fun u ↦ if u ∈ s then g u else 0
    have hsplit : (∑ k : Fin m, (a k + b k * (x - μ k)) * gaussianCompPDF (μ k) (σ k) x) =
        ∑ u : Fin m ⊕ Fin m, g' u * Sum.elim (fun k y ↦ gaussianCompPDF (μ k) (σ k) y)
          (fun k y ↦ (y - μ k) * gaussianCompPDF (μ k) (σ k) y) u x := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [a, b, g', Sum.elim_inl, Sum.elim_inr]; ring
    rw [hsplit, ← Finset.sum_subset (Finset.subset_univ s) fun u _ hus ↦ by simp [g', hus]]
    have hcx := congrFun hg x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcx
    rw [← hcx]; exact Finset.sum_congr rfl fun u hu ↦ by simp [g', hu]
  have hab := gaussian_pdf_and_score_eq_zero hμ hσ hsum
  intro u hu; rcases u with k | k <;> [simpa [a, hu] using (hab k).1; simpa [b, hu] using (hab k).2]

/-- Linear independence of the `θ`-tangent density vectors `{∂_{θ_i} ρ_θ}` for injective means
and positive scales. -/
theorem linearIndependent_gmmThetaTangentPDF {n : ℕ} {μ σ : Fin (n + 1) → ℝ}
    (hμ : Function.Injective μ) (hσ : ∀ k, 0 < σ k) :
    LinearIndependent ℝ (gmmThetaTangentPDF μ σ) := by
  rw [linearIndependent_iff']; intro s c hc
  let c' : Fin n → ℝ := fun i ↦ if i ∈ s then c i else 0
  let a : Fin (n + 1) → ℝ := fun k ↦
    (if h0 : 0 < k.val then c' ⟨k.val - 1, Nat.sub_lt_right_of_lt_add h0 k.isLt⟩ else 0) -
      (if hn : k.val < n then c' ⟨k.val, hn⟩ else 0)
  have hsum : ∀ x : ℝ,
      (∑ k : Fin (n + 1), (a k + 0 * (x - μ k)) * gaussianCompPDF (μ k) (σ k) x) = 0 := fun x ↦ by
    simp_rw [zero_mul, add_zero]
    rw [sum_thetaCoeff_mul_gaussianCompPDF c' μ σ x,
      ← Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ by simp [c', his]]
    have hcx := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcx
    rw [← hcx]; exact Finset.sum_congr rfl fun i hi ↦ by simp [c', hi]
  have ha := gaussian_pdf_and_score_eq_zero hμ hσ hsum
  have hc'0 : ∀ m : ℕ, ∀ hm : m < n, c' ⟨m, hm⟩ = 0 := by
    intro m; induction m with
    | zero =>
      intro hm; have h0 := (ha ⟨0, Nat.zero_lt_succ n⟩).1; dsimp only [a] at h0
      simp only [lt_self_iff_false, ↓reduceDIte, hm, zero_sub, neg_eq_zero] at h0; exact h0
    | succ m ih =>
      intro hm; have hstep := (ha ⟨m + 1, Nat.lt_succ_of_lt hm⟩).1; dsimp only [a] at hstep
      simp only [Nat.zero_lt_succ, ↓reduceDIte, add_tsub_cancel_right, hm] at hstep
      rw [ih (Nat.lt_of_succ_lt hm), zero_sub, neg_eq_zero] at hstep; exact hstep
  intro i hi; simpa [c', hi] using hc'0 i.val i.isLt

/-- Linear independence of the `μ`-tangent density vectors `{∂_{μ_k} ρ_θ}` for injective means,
nonzero weights, and positive scales. -/
theorem linearIndependent_gmmMuTangentPDF {n : ℕ} {p μ σ : Fin (n + 1) → ℝ}
    (hμ : Function.Injective μ) (hp : ∀ k, p k ≠ 0) (hσ : ∀ k, 0 < σ k) :
    LinearIndependent ℝ (gmmMuTangentPDF p μ σ) := by
  rw [linearIndependent_iff']; intro s d hd
  let d' : Fin (n + 1) → ℝ := fun k ↦ if k ∈ s then d k else 0
  let b : Fin (n + 1) → ℝ := fun k ↦ d' k * p k / (σ k) ^ 2
  have hsum : ∀ x : ℝ,
      (∑ k : Fin (n + 1), (0 + b k * (x - μ k)) * gaussianCompPDF (μ k) (σ k) x) = 0 := fun x ↦ by
    have heq : (∑ k : Fin (n + 1), (0 + b k * (x - μ k)) * gaussianCompPDF (μ k) (σ k) x) =
        ∑ k ∈ s, d k * gmmMuTangentPDF p μ σ k x := by
      rw [← Finset.sum_subset (Finset.subset_univ s) fun k _ hks ↦ by simp [b, d', hks]]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [b, d', hk, ↓reduceIte, gmmMuTangentPDF_apply]; ring
    rw [heq]; have hdx := congrFun hd x
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hdx
  have hb := gaussian_pdf_and_score_eq_zero hμ hσ hsum
  intro k hk; have hbk := (hb k).2; dsimp only [b, d'] at hbk
  simp only [hk, ↓reduceIte, div_eq_zero_iff, mul_eq_zero] at hbk
  rcases hbk with (hd0 | hp0) | hσ0
  · exact hd0
  · exact absurd hp0 (hp k)
  · exact absurd hσ0 (pow_ne_zero 2 (hσ k).ne')

/-- Disjointness of `thetaTangentSubspace` and `muTangentSubspace` (`V_θ^F ∩ V_θ^W = {0}`,
L839–841). -/
theorem disjoint_thetaTangentSubspace_muTangentSubspace {n : ℕ} {p μ σ : Fin (n + 1) → ℝ}
    (hμ : Function.Injective μ) (hp : ∀ k, p k ≠ 0) (hσ : ∀ k, 0 < σ k) :
    Disjoint (thetaTangentSubspace μ σ) (muTangentSubspace p μ σ) := by
  rw [Submodule.disjoint_def]; intro f hf1 hf2
  rw [thetaTangentSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hf1
  rw [muTangentSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hf2
  obtain ⟨c, hc⟩ := hf1; obtain ⟨d, hd⟩ := hf2
  let a : Fin (n + 1) → ℝ := fun k ↦
    (if h0 : 0 < k.val then c ⟨k.val - 1, Nat.sub_lt_right_of_lt_add h0 k.isLt⟩ else 0) -
      (if hn : k.val < n then c ⟨k.val, hn⟩ else 0)
  let b : Fin (n + 1) → ℝ := fun k ↦ -(d k * p k / (σ k) ^ 2)
  have hsum : ∀ x : ℝ,
      (∑ k : Fin (n + 1), (a k + b k * (x - μ k)) * gaussianCompPDF (μ k) (σ k) x) = 0 := fun x ↦ by
    have htheta : (∑ k : Fin (n + 1), a k * gaussianCompPDF (μ k) (σ k) x) = f x := by
      rw [sum_thetaCoeff_mul_gaussianCompPDF c μ σ x]
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc x
    have hmu : (∑ k : Fin (n + 1), b k * (x - μ k) * gaussianCompPDF (μ k) (σ k) x) = -f x := by
      have hfx := congrFun hd x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gmmMuTangentPDF_apply] at hfx
      rw [← hfx, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [b]; ring
    calc (∑ k : Fin (n + 1), (a k + b k * (x - μ k)) * gaussianCompPDF (μ k) (σ k) x)
        = (∑ k : Fin (n + 1), a k * gaussianCompPDF (μ k) (σ k) x) +
            (∑ k : Fin (n + 1), b k * (x - μ k) * gaussianCompPDF (μ k) (σ k) x) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = f x + (-f x) := by rw [htheta, hmu]
      _ = 0 := add_neg_cancel _
  have hab := gaussian_pdf_and_score_eq_zero hμ hσ hsum
  have hd0 : ∀ k, d k = 0 := fun k ↦ by
    have hbk := (hab k).2; dsimp only [b] at hbk
    simp only [neg_eq_zero, div_eq_zero_iff, mul_eq_zero] at hbk
    rcases hbk with (hd_eq | hp0) | hσ0
    · exact hd_eq
    · exact absurd hp0 (hp k)
    · exact absurd hσ0 (pow_ne_zero 2 (hσ k).ne')
  rw [← hd]; simp [hd0]

/-! ### 4. Theorem 5: Blockwise and Rescaled Scaling Limits -/

/-- Entrywise `σ → 0⁺` convergence of the `(μ, μ)` Wasserstein block to `diag(p)` (L790–796). -/
theorem tendsto_gmmMuWassersteinMatrix_apply {m : ℕ} {p μ s : Fin m → ℝ}
    (hμ : Function.Injective μ) (hp : ∀ k, 0 < p k) (hs : ∀ k, 0 < s k) (a b : Fin m) :
    Tendsto (fun σ : ℝ ↦ gmmMuWassersteinMatrix p μ (fun k ↦ s k * σ) a b)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Matrix.diagonal p a b)) := by
  have hlim := (tendsto_integral_gaussianPDFReal_mul_div_mixturePDF hμ hp hs a b).const_mul
    (p a * p b)
  have hval : (p a * p b) * (if a = b then (p a)⁻¹ else 0) = Matrix.diagonal p a b := by
    by_cases hab : a = b
    · subst hab; simp [mul_assoc, mul_inv_cancel₀ (hp a).ne']
    · simp [hab]
  rw [hval] at hlim
  refine hlim.congr fun σ ↦ ?_
  rw [gmmMuWassersteinMatrix_apply, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [gmmMuTangentCDF_apply, gaussianCompPDF_apply, gmmPDF_apply, mixturePDF_apply]
  ring

/-- Matrix-valued `σ → 0⁺` convergence of `gmmMuWassersteinMatrix p μ (fun k ↦ s k * σ)` to
`Matrix.diagonal p` (L729–734, L790–796). -/
theorem tendsto_gmmMuWassersteinMatrix {m : ℕ} {p μ s : Fin m → ℝ}
    (hμ : Function.Injective μ) (hp : ∀ k, 0 < p k) (hs : ∀ k, 0 < s k) :
    Tendsto (fun σ : ℝ ↦ gmmMuWassersteinMatrix p μ (fun k ↦ s k * σ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Matrix.diagonal p)) := by
  have hpi := tendsto_pi_nhds.mpr fun a : Fin m ↦
    tendsto_pi_nhds.mpr fun b : Fin m ↦ tendsto_gmmMuWassersteinMatrix_apply hμ hp hs a b
  exact (continuous_id.matrixOf.tendsto (fun a b : Fin m ↦ Matrix.diagonal p a b)).comp hpi

private lemma tendsto_gaussianCompPDF_ratio_zero {μ₁ μ₂ x : ℝ} (hdist : |x - μ₁| < |x - μ₂|) :
    Tendsto (fun σ : ℝ ↦ gaussianCompPDF μ₂ σ x / gaussianCompPDF μ₁ σ x)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hΔ : 0 < ((x - μ₂) ^ 2 - (x - μ₁) ^ 2) / 2 := by
    have hsq : (x - μ₁) ^ 2 < (x - μ₂) ^ 2 := by
      simpa only [sq_abs] using pow_lt_pow_left₀ hdist (abs_nonneg _) two_ne_zero
    linarith
  have hu : Tendsto (fun σ : ℝ ↦ (((x - μ₂) ^ 2 - (x - μ₁) ^ 2) / 2) / σ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [div_eq_mul_inv, inv_pow, Function.comp_def] using
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero).const_mul_atTop hΔ
  refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)).congr'
    (Eventually.mono self_mem_nhdsWithin fun σ (hσ : 0 < σ) ↦ ?_)
  dsimp only [Function.comp_def]
  rw [gaussianCompPDF_eq hσ, gaussianCompPDF_eq hσ,
    mul_div_mul_left _ _ (by positivity : (Real.sqrt (2 * Real.pi) * σ)⁻¹ ≠ 0), ← Real.exp_sub]
  congr 1; ring

private lemma tendsto_gaussianCompCDF_zero_of_lt {μ₀ x : ℝ} (hx : x < μ₀) :
    Tendsto (fun σ : ℝ ↦ gaussianCompCDF μ₀ σ x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hΔ : 0 < (x - μ₀) ^ 2 / 2 := div_pos (sq_pos_of_neg (sub_neg.mpr hx)) zero_lt_two
  have hu : Tendsto (fun σ : ℝ ↦ ((x - μ₀) ^ 2 / 2) / σ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [div_eq_mul_inv, inv_pow, Function.comp_def] using
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero).const_mul_atTop hΔ
  have hup := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)).const_mul
    (gaussianTailDensityConst * (Real.sqrt (2 * Real.pi))⁻¹)
  rw [mul_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun σ ↦ (gaussianCompCDF_mem_Icc μ₀ σ x).1) ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  have hc := cdf_gaussianReal_le_mul_pdf hσ hx.le
  rw [← gaussianCompCDF_apply, ← gaussianCompPDF_apply, gaussianCompPDF_eq hσ] at hc
  exact hc.trans_eq (by dsimp only [Function.comp_def]; field_simp [hσ.ne'])

private lemma tendsto_gaussianCompCDF_one_of_gt {μ₀ x : ℝ} (hx : μ₀ < x) :
    Tendsto (fun σ : ℝ ↦ gaussianCompCDF μ₀ σ x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have hΔ : 0 < (x - μ₀) ^ 2 / 2 := div_pos (sq_pos_of_pos (sub_pos.mpr hx)) zero_lt_two
  have hu : Tendsto (fun σ : ℝ ↦ ((x - μ₀) ^ 2 / 2) / σ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [div_eq_mul_inv, inv_pow, Function.comp_def] using
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero).const_mul_atTop hΔ
  have hlow := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
    ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)).const_mul
      (gaussianTailDensityConst * (Real.sqrt (2 * Real.pi))⁻¹))
  rw [mul_zero, sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun σ ↦ (gaussianCompCDF_mem_Icc μ₀ σ x).2)
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  have hc := one_sub_cdf_gaussianReal_le_mul_pdf hσ hx.le
  rw [← gaussianCompCDF_apply, ← gaussianCompPDF_apply, gaussianCompPDF_eq hσ] at hc
  have h1 : σ * gaussianTailDensityConst *
      ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(x - μ₀) ^ 2 / (2 * σ ^ 2))) =
      gaussianTailDensityConst * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-((x - μ₀) ^ 2 / 2 / σ ^ 2)) := by field_simp [hσ.ne']
  dsimp only [Function.comp_def]; linarith

private lemma tendsto_dom_gaussianPDF_ratio {n : ℕ} {p μ : Fin (n + 1) → ℝ}
    (hp : ∀ k, 0 < p k) (k m₀ : Fin (n + 1)) {x : ℝ}
    (hm₀ : ∀ m ≠ m₀, |x - μ m₀| < |x - μ m|) :
    Tendsto (fun σ : ℝ ↦ p k * gaussianCompPDF (μ k) σ x / gmmPDF p μ (fun _ ↦ σ) x)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (if k = m₀ then 1 else 0)) := by
  have hterm : ∀ j : Fin (n + 1),
      Tendsto (fun σ : ℝ ↦ p j * (gaussianCompPDF (μ j) σ x / gaussianCompPDF (μ m₀) σ x))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (if j = m₀ then p m₀ else 0)) := fun j ↦ by
    by_cases hjm : j = m₀
    · subst hjm; simp only [↓reduceIte]
      refine tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun σ (hσ : 0 < σ) ↦ ?_)
      dsimp only; rw [div_self (gaussianCompPDF_pos hσ x).ne', mul_one]
    · simp only [hjm, ↓reduceIte]
      simpa only [mul_zero] using (tendsto_gaussianCompPDF_ratio_zero (hm₀ j hjm)).const_mul (p j)
  have hden : Tendsto (fun σ : ℝ ↦ ∑ j : Fin (n + 1),
      p j * (gaussianCompPDF (μ j) σ x / gaussianCompPDF (μ m₀) σ x))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (p m₀)) := by
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
      tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
  have hdiv := (hterm k).div hden (hp m₀).ne'
  have hval : (if k = m₀ then p m₀ else 0) / p m₀ = if k = m₀ then 1 else 0 := by
    split_ifs <;> simp [(hp m₀).ne']
  rw [hval] at hdiv
  refine hdiv.congr' (Eventually.mono self_mem_nhdsWithin fun σ (hσ : 0 < σ) ↦ ?_)
  have hρ_ne : gaussianCompPDF (μ m₀) σ x ≠ 0 := (gaussianCompPDF_pos hσ x).ne'
  dsimp only [Pi.div_apply]; rw [gmmPDF_apply]
  simp only [← mul_div_assoc, ← Finset.sum_div, div_div_div_cancel_right₀ hρ_ne]

/-- Entrywise `σ → 0⁺` convergence of `extGmmCrossWassersteinMatrix` to `extThetaMuBlock μ`
(L801–816). -/
theorem tendsto_extGmmCrossWassersteinMatrix_apply {n : ℕ} {p μ : Fin (n + 1) → ℝ}
    (hμ : StrictMono μ) (hp : ∀ k, 0 < p k) (i : Fin n) (k : Fin (n + 1)) :
    Tendsto (fun σ : ℝ ↦ extGmmCrossWassersteinMatrix p μ (fun _ ↦ σ) i k)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (extThetaMuBlock μ i k)) := by
  let f : ℝ → ℝ → ℝ := fun σ x ↦
    gmmThetaTangentCDF μ (fun _ ↦ σ) i x * gmmMuTangentCDF p μ (fun _ ↦ σ) k x /
      gmmPDF p μ (fun _ ↦ σ) x
  have hμi : μ i.castSucc < μ i.succ := hμ i.castSucc_lt_succ
  let mid : ℝ := (μ i.castSucc + μ i.succ) / 2
  have hmid1 : μ i.castSucc < mid := by dsimp only [mid]; linarith
  have hmid2 : mid < μ i.succ := by dsimp only [mid]; linarith
  let limFun : ℝ → ℝ := fun x ↦
    if k = i.castSucc then Set.Ioo (μ i.castSucc) mid |>.indicator (fun _ ↦ (1 : ℝ)) x
    else if k = i.succ then Set.Ioo mid (μ i.succ) |>.indicator (fun _ ↦ (1 : ℝ)) x
    else 0
  let dom : ℝ → ℝ := fun x ↦
    gaussianTailDensityConst * gaussianCompPDF (μ i.castSucc) 1 x +
      (Set.Ioc (μ i.castSucc) (μ i.succ)).indicator (fun _ ↦ (1 : ℝ)) x +
      gaussianTailDensityConst * gaussianCompPDF (μ i.succ) 1 x
  have hdom_int : Integrable dom :=
    (((integrable_gaussianCompPDF (μ i.castSucc) 1).const_mul _).add
      ((integrableOn_const (by simp : volume (Set.Ioc (μ i.castSucc) (μ i.succ)) ≠ ⊤)
        ).integrable_indicator measurableSet_Ioc)).add
      ((integrable_gaussianCompPDF (μ i.succ) 1).const_mul _)
  have hmeas : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), AEStronglyMeasurable (f σ) volume := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hf_eq : f σ = fun x ↦
        (gaussianCompCDF (μ i.succ) σ x - gaussianCompCDF (μ i.castSucc) σ x) *
          (-p k * gaussianCompPDF (μ k) σ x) / gmmPDF p μ (fun _ ↦ σ) x := by
      ext x; simp only [f, gmmThetaTangentCDF_apply, gmmMuTangentCDF_apply]
    rw [hf_eq]
    exact ((((continuous_gaussianCompCDF_of_pos hσ).sub
        (continuous_gaussianCompCDF_of_pos hσ)).mul
      (continuous_const.mul (continuous_gaussianCompPDF_of_pos hσ))).div
      (continuous_gmmPDF p μ (fun _ ↦ σ))
      fun x ↦ (gmmPDF_pos hp (fun _ ↦ hσ.ne') x).ne').aestronglyMeasurable
  have hf_rew : ∀ σ x, f σ x =
      (gaussianCompCDF (μ i.castSucc) σ x - gaussianCompCDF (μ i.succ) σ x) *
        (p k * gaussianCompPDF (μ k) σ x / gmmPDF p μ (fun _ ↦ σ) x) := fun σ x ↦ by
    dsimp only [f]; rw [gmmThetaTangentCDF_apply, gmmMuTangentCDF_apply]; ring
  have hf_le_diff : ∀ {σ : ℝ} (_ : 0 < σ) (x : ℝ),
      0 ≤ f σ x ∧ f σ x ≤ gaussianCompCDF (μ i.castSucc) σ x - gaussianCompCDF (μ i.succ) σ x :=
    fun {σ} hσ x ↦ by
      have hdiff_nn : 0 ≤ gaussianCompCDF (μ i.castSucc) σ x - gaussianCompCDF (μ i.succ) σ x :=
        sub_nonneg.mpr (gaussianCompCDF_le_of_le hμi.le hσ x)
      have hden_pos : 0 < gmmPDF p μ (fun _ ↦ σ) x := gmmPDF_pos hp (fun _ ↦ hσ.ne') x
      have hratio_nn : 0 ≤ p k * gaussianCompPDF (μ k) σ x / gmmPDF p μ (fun _ ↦ σ) x :=
        div_nonneg (mul_nonneg (hp k).le (gaussianCompPDF_nonneg _ _ _)) hden_pos.le
      have hratio_le1 : p k * gaussianCompPDF (μ k) σ x / gmmPDF p μ (fun _ ↦ σ) x ≤ 1 :=
        (div_le_one hden_pos).mpr
          (mul_gaussianCompPDF_le_gmmPDF μ (fun _ ↦ σ) (fun m ↦ (hp m).le) k x)
      rw [hf_rew]
      exact ⟨mul_nonneg hdiff_nn hratio_nn, mul_le_of_le_one_right hdiff_nn hratio_le1⟩
  have hbound : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ᵐ x ∂volume, ‖f σ x‖ ≤ dom x := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with σ ⟨hσ0, hσ1⟩
    refine ae_of_all _ fun x ↦ ?_
    have ⟨hf_nn, hf_le⟩ := hf_le_diff hσ0 x
    rw [Real.norm_of_nonneg hf_nn]
    refine hf_le.trans ?_
    have hdom_a : 0 ≤ gaussianTailDensityConst * gaussianCompPDF (μ i.castSucc) 1 x :=
      mul_nonneg gaussianTailDensityConst_pos.le (gaussianCompPDF_nonneg _ _ _)
    have hdom_b : 0 ≤ (Set.Ioc (μ i.castSucc) (μ i.succ)).indicator (fun _ ↦ (1 : ℝ)) x :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hdom_c : 0 ≤ gaussianTailDensityConst * gaussianCompPDF (μ i.succ) 1 x :=
      mul_nonneg gaussianTailDensityConst_pos.le (gaussianCompPDF_nonneg _ _ _)
    by_cases hx1 : x ≤ μ i.castSucc
    · have hmono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
        (show (x - μ i.castSucc) / σ ≤ (x - μ i.castSucc) / 1 from
          (div_le_iff₀ hσ0).mpr (by rw [div_one]; nlinarith [sub_nonpos.mpr hx1, hσ1]))
      rw [← gaussianCompCDF_eq_zero_one hσ0, ← gaussianCompCDF_eq_zero_one zero_lt_one] at hmono
      have hc := cdf_gaussianReal_le_mul_pdf zero_lt_one hx1
      rw [← gaussianCompCDF_apply, ← gaussianCompPDF_apply, one_mul] at hc
      have h0 : 0 ≤ gaussianCompCDF (μ i.succ) σ x := (gaussianCompCDF_mem_Icc _ _ _).1
      dsimp only [dom]; linarith
    · by_cases hx2 : x ≤ μ i.succ
      · have h1 := (gaussianCompCDF_mem_Icc (μ i.castSucc) σ x).2
        have h2 := (gaussianCompCDF_mem_Icc (μ i.succ) σ x).1
        have hx_mem : x ∈ Set.Ioc (μ i.castSucc) (μ i.succ) := ⟨lt_of_not_ge hx1, hx2⟩
        have hind : (Set.Ioc (μ i.castSucc) (μ i.succ)).indicator (fun _ ↦ (1 : ℝ)) x = 1 :=
          Set.indicator_of_mem hx_mem _
        dsimp only [dom]; linarith
      · have hmono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
          (show (x - μ i.succ) / 1 ≤ (x - μ i.succ) / σ from by
            rw [div_one]; exact le_div_self (sub_nonneg.mpr (lt_of_not_ge hx2).le) hσ0 hσ1)
        rw [← gaussianCompCDF_eq_zero_one zero_lt_one, ← gaussianCompCDF_eq_zero_one hσ0] at hmono
        have hc := one_sub_cdf_gaussianReal_le_mul_pdf zero_lt_one (lt_of_not_ge hx2).le
        rw [← gaussianCompCDF_apply, ← gaussianCompPDF_apply, one_mul] at hc
        have h1 : gaussianCompCDF (μ i.castSucc) σ x ≤ 1 := (gaussianCompCDF_mem_Icc _ _ _).2
        dsimp only [dom]; linarith
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun σ : ℝ ↦ f σ x) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (limFun x)) := by
    have hne1 : ∀ᵐ x ∂volume, x ≠ μ i.castSucc := ae_iff.mpr (by simp)
    have hne2 : ∀ᵐ x ∂volume, x ≠ mid := ae_iff.mpr (by simp)
    have hne3 : ∀ᵐ x ∂volume, x ≠ μ i.succ := ae_iff.mpr (by simp)
    filter_upwards [hne1, hne2, hne3] with x hx1 hxmid hx2
    have hzero_squeeze :
        Tendsto (fun σ : ℝ ↦ gaussianCompCDF (μ i.castSucc) σ x - gaussianCompCDF (μ i.succ) σ x)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) →
        Tendsto (fun σ : ℝ ↦ f σ x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := fun hdiff ↦ by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [norm_zero] using hdiff.norm))
      filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
      have ⟨hf_nn, hf_le⟩ := hf_le_diff hσ x
      rw [Real.norm_of_nonneg hf_nn, Real.norm_of_nonneg (hf_nn.trans hf_le)]; exact hf_le
    rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1
    · have hzero_lim : limFun x = 0 := by
        dsimp only [limFun]
        split_ifs <;> simp [Set.indicator_of_notMem, hlt1.not_gt, (hlt1.trans hmid1).not_gt]
      rw [hzero_lim]
      have hdiff := (tendsto_gaussianCompCDF_zero_of_lt hlt1).sub
        (tendsto_gaussianCompCDF_zero_of_lt (hlt1.trans hμi))
      rw [sub_zero] at hdiff; exact hzero_squeeze hdiff
    · rcases lt_or_gt_of_ne hx2 with hlt2 | hgt2
      · have hF_lim : Tendsto
            (fun σ : ℝ ↦ gaussianCompCDF (μ i.castSucc) σ x - gaussianCompCDF (μ i.succ) σ x)
            (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
          simpa only [sub_zero] using
            (tendsto_gaussianCompCDF_one_of_gt hgt1).sub (tendsto_gaussianCompCDF_zero_of_lt hlt2)
        have hne : i.castSucc ≠ i.succ := i.castSucc_lt_succ.ne
        rcases lt_or_gt_of_ne hxmid with hltm | hgtm
        · have hclosest : ∀ m ≠ i.castSucc, |x - μ i.castSucc| < |x - μ m| := fun m hm ↦ by
            rcases lt_or_gt_of_ne hm with hlt | hgt
            · rw [abs_of_pos (sub_pos.mpr hgt1), abs_of_pos (sub_pos.mpr ((hμ hlt).trans hgt1))]
              linarith [hμ hlt]
            · have hle : i.succ ≤ m := by
                rw [Fin.le_iff_val_le_val, Fin.val_succ]; exact Fin.lt_def.mp hgt
              have hμ_le : μ i.succ ≤ μ m := hμ.monotone hle
              rw [abs_of_pos (sub_pos.mpr hgt1),
                abs_of_neg (sub_neg.mpr (hlt2.trans_le hμ_le)), neg_sub]
              dsimp only [mid] at hltm; linarith
          have hprod := hF_lim.mul (tendsto_dom_gaussianPDF_ratio hp k i.castSucc hclosest)
          rw [one_mul] at hprod
          have hlim_eq : limFun x = if k = i.castSucc then 1 else 0 := by
            dsimp only [limFun]
            by_cases hk0 : k = i.castSucc
            · simp [hk0, hgt1, hltm]
            · by_cases hk1 : k = i.succ <;> simp [hk0, hk1, hne.symm, not_lt_of_gt hltm]
          rw [hlim_eq]; exact hprod.congr fun σ ↦ (hf_rew σ x).symm
        · have hclosest : ∀ m ≠ i.succ, |x - μ i.succ| < |x - μ m| := fun m hm ↦ by
            rcases lt_or_gt_of_ne hm with hlt | hgt
            · have hle : m ≤ i.castSucc := by
                rw [Fin.le_iff_val_le_val, Fin.val_castSucc]
                have := Fin.lt_def.mp hlt; rw [Fin.val_succ] at this; omega
              have hμ_le : μ m ≤ μ i.castSucc := hμ.monotone hle
              rw [abs_of_neg (sub_neg.mpr hlt2), neg_sub,
                abs_of_pos (sub_pos.mpr (hμ_le.trans_lt hgt1))]
              dsimp only [mid] at hgtm; linarith
            · rw [abs_of_neg (sub_neg.mpr hlt2), neg_sub,
                abs_of_neg (sub_neg.mpr (hlt2.trans (hμ hgt))), neg_sub]
              linarith [hμ hgt]
          have hprod := hF_lim.mul (tendsto_dom_gaussianPDF_ratio hp k i.succ hclosest)
          rw [one_mul] at hprod
          have hlim_eq : limFun x = if k = i.succ then 1 else 0 := by
            dsimp only [limFun]
            by_cases hk0 : k = i.castSucc
            · simp [hk0, hne, not_lt_of_gt hgtm]
            · by_cases hk1 : k = i.succ <;> simp [hk0, hk1, hne.symm, hgtm, hlt2]
          rw [hlim_eq]; exact hprod.congr fun σ ↦ (hf_rew σ x).symm
      · have hzero_lim : limFun x = 0 := by
          dsimp only [limFun]
          split_ifs <;> simp [Set.indicator_of_notMem, hgt2.not_gt, (hmid2.trans hgt2).not_gt]
        rw [hzero_lim]
        have hdiff := (tendsto_gaussianCompCDF_one_of_gt (hμi.trans hgt2)).sub
          (tendsto_gaussianCompCDF_one_of_gt hgt2)
        rw [sub_self] at hdiff; exact hzero_squeeze hdiff
  have hdct := tendsto_integral_filter_of_dominated_convergence dom hmeas hbound hdom_int hlim
  have hint_lim : ∫ x : ℝ, limFun x = extThetaMuBlock μ i k := by
    rw [extThetaMuBlock_apply]
    by_cases hk0 : k = i.castSucc
    · subst hk0
      have heq : limFun = (Set.Ioo (μ i.castSucc) mid).indicator fun _ ↦ (1 : ℝ) := by
        ext x; simp [limFun]
      rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const,
        Real.volume_real_Ioo_of_le hmid1.le, smul_eq_mul, mul_one,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h]
      dsimp only [mid]; ring
    · by_cases hk1 : k = i.succ
      · subst hk1
        have heq : limFun = (Set.Ioo mid (μ i.succ)).indicator fun _ ↦ (1 : ℝ) := by
          ext x; simp [limFun, hk0]
        rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const,
          Real.volume_real_Ioo_of_le hmid2.le, smul_eq_mul, mul_one,
          ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h]
        dsimp only [mid]; ring
      · have heq : ∀ x, limFun x = 0 := fun x ↦ by simp [limFun, hk0, hk1]
        simp_rw [heq]
        rw [integral_zero, ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hk0, hk1⟩)]
  rw [hint_lim] at hdct
  exact hdct.congr fun σ ↦ (extGmmCrossWassersteinMatrix_apply p μ (fun _ ↦ σ) i k).symm

/-- Matrix-valued `σ → 0⁺` convergence of `extGmmCrossWassersteinMatrix p μ (fun _ ↦ σ)` to
`extThetaMuBlock μ`. -/
theorem tendsto_extGmmCrossWassersteinMatrix {n : ℕ} {p μ : Fin (n + 1) → ℝ}
    (hμ : StrictMono μ) (hp : ∀ k, 0 < p k) :
    Tendsto (fun σ : ℝ ↦ extGmmCrossWassersteinMatrix p μ (fun _ ↦ σ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (extThetaMuBlock μ)) := by
  have hpi := tendsto_pi_nhds.mpr fun i : Fin n ↦
    tendsto_pi_nhds.mpr fun k : Fin (n + 1) ↦ tendsto_extGmmCrossWassersteinMatrix_apply hμ hp i k
  exact (continuous_id.matrixOf.tendsto (fun i k ↦ extThetaMuBlock μ i k)).comp hpi

/-- `(μ, θ)` transpose block limit
`(extGmmCrossWassersteinMatrix p μ (fun _ ↦ σ))ᵀ → (extThetaMuBlock μ)ᵀ` as `σ → 0⁺`. -/
theorem tendsto_extGmmCrossWassersteinMatrix_transpose {n : ℕ} {p μ : Fin (n + 1) → ℝ}
    (hμ : StrictMono μ) (hp : ∀ k, 0 < p k) :
    Tendsto (fun σ : ℝ ↦ (extGmmCrossWassersteinMatrix p μ (fun _ ↦ σ))ᵀ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (extThetaMuBlock μ)ᵀ) := by
  simpa only [Function.comp_def, id_eq] using
    (continuous_id.matrix_transpose.tendsto (extThetaMuBlock μ)).comp
      (tendsto_extGmmCrossWassersteinMatrix hμ hp)

/-- `(θ, θ)` block scaling limit:
`((homogScalingFactor d σ)⁻¹ • gmmWassersteinMatrix p μ (fun _ ↦ σ)) → wassersteinLimitMatrix p`
as `σ → 0⁺` (`thm:extW-limit`, L724–728). -/
theorem tendsto_extGmmWassersteinMatrix_thetaTheta {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) :
    Tendsto (fun σ : ℝ ↦ (homogScalingFactor d σ)⁻¹ • gmmWassersteinMatrix p μ (fun _ ↦ σ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (wassersteinLimitMatrix p)) := by
  refine (isScalingLimit_iff_tendsto_matrix.mp ?_)
  rw [isScalingLimit_iff]
  intro i j
  by_cases hij : i = j
  · subst hij
    have hpow : Tendsto (fun σ : ℝ ↦ σ ^ 4) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa using ((continuous_pow 4).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hsub : Tendsto (fun σ : ℝ ↦ (gmmWassersteinMatrix p μ (fun _ ↦ σ) i i -
        gmmTwoCompIntegral p μ (fun _ ↦ σ) i) / homogScalingFactor d σ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      (isBigO_gmmWassersteinMatrix_homog_diag_sub hμ hd hp i).trans_tendsto hpow
    have hadd := hsub.add (tendsto_gmmTwoCompIntegral_div_homog hμ hd hp i)
    rw [zero_add, ← wassersteinLimitMatrix_apply_self p i] at hadd
    exact hadd.congr fun σ ↦ by ring
  · have hpow : Tendsto (fun σ : ℝ ↦ σ ^ 1) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa using ((continuous_pow 1).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hoff := (isBigO_gmmWassersteinMatrix_homog_offDiag_div hμ hd hp hij 1).trans_tendsto hpow
    simpa only [wassersteinLimitMatrix_apply_of_ne p hij] using hoff

/-- Block rescaling matrix `diag(K^{-1/2} I_n, I_{n+1})` for the extended `(θ, μ)` tangent
basis `(K(σ)^{-1/2} ∂_{θ_i}, ∂_{μ_k})` (Section 3.3, L745–761). -/
def extRescaleMatrix (n : ℕ) (K : ℝ) :
    Matrix (Fin n ⊕ Fin (n + 1)) (Fin n ⊕ Fin (n + 1)) ℝ :=
  Matrix.fromBlocks ((Real.sqrt K)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)

/-- Definitional unfolding of `extRescaleMatrix`. -/
lemma extRescaleMatrix_def (n : ℕ) (K : ℝ) :
    extRescaleMatrix n K =
      Matrix.fromBlocks ((Real.sqrt K)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by rfl

/-- Entrywise evaluation of `extRescaleMatrix`. -/
@[simp, grind =]
theorem extRescaleMatrix_apply (n : ℕ) (K : ℝ) (a b : Fin n ⊕ Fin (n + 1)) :
    extRescaleMatrix n K a b = match a, b with
      | Sum.inl i, Sum.inl j => if i = j then (Real.sqrt K)⁻¹ else 0
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr k, Sum.inr l => if k = l then 1 else 0 := by
  rw [extRescaleMatrix_def]
  rcases a with i | k <;> rcases b with j | l <;>
    simp [Matrix.one_apply]

/-- Rescaled extended GMM Wasserstein matrix under `(K(σ)^{-1/2} ∂_{θ_i}, ∂_{μ_k})`
(L745–761). -/
def extGmmRescaledWassersteinMatrix {n : ℕ} (p μ : Fin (n + 1) → ℝ) (d σ : ℝ) :
    Matrix (Fin n ⊕ Fin (n + 1)) (Fin n ⊕ Fin (n + 1)) ℝ :=
  extRescaleMatrix n (homogScalingFactor d σ) * extGmmWassersteinMatrix p μ (fun _ ↦ σ) *
    extRescaleMatrix n (homogScalingFactor d σ)

/-- Definitional unfolding of `extGmmRescaledWassersteinMatrix`. -/
lemma extGmmRescaledWassersteinMatrix_def {n : ℕ} (p μ : Fin (n + 1) → ℝ) (d σ : ℝ) :
    extGmmRescaledWassersteinMatrix p μ d σ =
      extRescaleMatrix n (homogScalingFactor d σ) * extGmmWassersteinMatrix p μ (fun _ ↦ σ) *
        extRescaleMatrix n (homogScalingFactor d σ) := by rfl

/-- Explicit block decomposition of `extGmmRescaledWassersteinMatrix` when `0 < d` and `0 < σ`. -/
theorem extGmmRescaledWassersteinMatrix_eq_blocks {n : ℕ} (p μ : Fin (n + 1) → ℝ) {d σ : ℝ}
    (hd : 0 < d) (hσ : 0 < σ) :
    extGmmRescaledWassersteinMatrix p μ d σ =
      Matrix.fromBlocks
        ((homogScalingFactor d σ)⁻¹ • gmmWassersteinMatrix p μ (fun _ ↦ σ))
        ((Real.sqrt (homogScalingFactor d σ))⁻¹ • extGmmCrossWassersteinMatrix p μ (fun _ ↦ σ))
        ((Real.sqrt (homogScalingFactor d σ))⁻¹ • (extGmmCrossWassersteinMatrix p μ (fun _ ↦ σ))ᵀ)
        (gmmMuWassersteinMatrix p μ (fun _ ↦ σ)) := by
  have hK : 0 < homogScalingFactor d σ := homogScalingFactor_pos hd hσ
  have hsq : (Real.sqrt (homogScalingFactor d σ))⁻¹ *
      (Real.sqrt (homogScalingFactor d σ))⁻¹ = (homogScalingFactor d σ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hK.le]
  rw [extGmmRescaledWassersteinMatrix_def, extRescaleMatrix_def, extGmmWassersteinMatrix_def,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, smul_smul, hsq]
  · simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add]
  · simp only [Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add]
  · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add]

/-- Entrywise pullback integral representation of `extGmmRescaledWassersteinMatrix` on the
rescaled tangent perturbations `(K(σ)^{-1/2} ∂_{θ_i} F_θ, ∂_{μ_k} F_θ)` (L745–761). -/
theorem extGmmRescaledWassersteinMatrix_apply {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d σ : ℝ}
    (hd : 0 < d) (hσ : 0 < σ) (a b : Fin n ⊕ Fin (n + 1)) :
    extGmmRescaledWassersteinMatrix p μ d σ a b =
      ∫ x : ℝ,
        Sum.elim (fun i y ↦ (Real.sqrt (homogScalingFactor d σ))⁻¹ *
            gmmThetaTangentCDF μ (fun _ ↦ σ) i y) (gmmMuTangentCDF p μ (fun _ ↦ σ)) a x *
          Sum.elim (fun i y ↦ (Real.sqrt (homogScalingFactor d σ))⁻¹ *
            gmmThetaTangentCDF μ (fun _ ↦ σ) i y) (gmmMuTangentCDF p μ (fun _ ↦ σ)) b x /
          gmmPDF p μ (fun _ ↦ σ) x := by
  have hK : 0 < homogScalingFactor d σ := homogScalingFactor_pos hd hσ
  have hsq : (Real.sqrt (homogScalingFactor d σ))⁻¹ *
      (Real.sqrt (homogScalingFactor d σ))⁻¹ = (homogScalingFactor d σ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hK.le]
  rw [extGmmRescaledWassersteinMatrix_eq_blocks p μ hd hσ]
  rcases a with i | k <;> rcases b with j | l
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul,
      gmmWassersteinMatrix_apply, Sum.elim_inl]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by rw [← hsq]; ring)
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul,
      extGmmCrossWassersteinMatrix_apply, Sum.elim_inl, Sum.elim_inr]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
      extGmmCrossWassersteinMatrix_apply, Sum.elim_inr, Sum.elim_inl]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  · simp [gmmMuWassersteinMatrix_apply]

/-- Divergence `homogScalingFactor d σ → +∞` as `σ → 0⁺` for `0 < d`. -/
theorem tendsto_homogScalingFactor_atTop {d : ℝ} (hd : 0 < d) :
    Tendsto (homogScalingFactor d) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  let c : ℝ := Real.sqrt (2 * Real.pi ^ 3) * d ^ 3 / 128
  have hc : 0 < c := by dsimp only [c]; positivity
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  have hexp := Real.pow_div_factorial_le_exp (d ^ 2 / (8 * σ ^ 2)) (by positivity) 2
  rw [homogScalingFactor_apply]
  have hbound : c * σ⁻¹ =
      Real.sqrt (2 * Real.pi ^ 3) * (σ ^ 3 / d) *
        ((d ^ 2 / (8 * σ ^ 2)) ^ 2 / (Nat.factorial 2 : ℝ)) := by
    dsimp only [c]; norm_num [Nat.factorial]; field_simp [hd.ne', hσ.ne']; norm_num
  rw [hbound]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Theorem 5 (`\label{thm:extW-limit}`, L745–761): convergence of the rescaled extended GMM
Wasserstein matrix to the nondegenerate block-diagonal limit
`extWassersteinRescaledLimitMatrix p = diag(G_{W̃}(θ), diag(p))` as `σ → 0⁺`. -/
theorem tendsto_extGmmRescaledWassersteinMatrix {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) :
    Tendsto (fun σ : ℝ ↦ extGmmRescaledWassersteinMatrix p μ d σ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (extWassersteinRescaledLimitMatrix p)) := by
  have hsqrt : Tendsto (fun σ : ℝ ↦ (Real.sqrt (homogScalingFactor d σ))⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_homogScalingFactor_atTop hd))
  have hθθ := tendsto_extGmmWassersteinMatrix_thetaTheta hμ hd hp
  have hθμ := tendsto_extGmmCrossWassersteinMatrix (hμ.strictMono hd) hp
  have hμμ : Tendsto (fun σ : ℝ ↦ gmmMuWassersteinMatrix p μ (fun _ ↦ σ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Matrix.diagonal p)) := by
    simpa only [one_mul] using
      tendsto_gmmMuWassersteinMatrix (hμ.strictMono hd).injective hp (fun _ ↦ zero_lt_one)
  have hcross : Tendsto (fun σ : ℝ ↦
      (Real.sqrt (homogScalingFactor d σ))⁻¹ • extGmmCrossWassersteinMatrix p μ (fun _ ↦ σ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by simpa only [zero_smul] using hsqrt.smul hθμ
  have hcrossT : Tendsto (fun σ : ℝ ↦
      (Real.sqrt (homogScalingFactor d σ))⁻¹ • (extGmmCrossWassersteinMatrix p μ (fun _ ↦ σ))ᵀ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa only [zero_smul] using
      hsqrt.smul (tendsto_extGmmCrossWassersteinMatrix_transpose (hμ.strictMono hd) hp)
  let B : ℝ → Matrix (Fin n ⊕ Fin (n + 1)) (Fin n ⊕ Fin (n + 1)) ℝ := fun σ ↦
    Matrix.fromBlocks
      ((homogScalingFactor d σ)⁻¹ • gmmWassersteinMatrix p μ (fun _ ↦ σ))
      ((Real.sqrt (homogScalingFactor d σ))⁻¹ • extGmmCrossWassersteinMatrix p μ (fun _ ↦ σ))
      ((Real.sqrt (homogScalingFactor d σ))⁻¹ • (extGmmCrossWassersteinMatrix p μ (fun _ ↦ σ))ᵀ)
      (gmmMuWassersteinMatrix p μ (fun _ ↦ σ))
  have hblocks : Tendsto B (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (extWassersteinRescaledLimitMatrix p)) := by
    rw [extWassersteinRescaledLimitMatrix_def]
    have hpi : Tendsto (fun σ : ℝ ↦ fun a b : Fin n ⊕ Fin (n + 1) ↦ B σ a b)
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (fun a b ↦ Matrix.fromBlocks (wassersteinLimitMatrix p) 0 0 (Matrix.diagonal p) a b)) :=
      tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ by
        rcases a with i | k <;> rcases b with j | l
        · simpa only [B, Matrix.fromBlocks_apply₁₁, Function.comp_def, id_eq] using
            ((continuous_id.matrix_elem i j).tendsto (wassersteinLimitMatrix p)).comp hθθ
        · simpa only [B, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Function.comp_def,
            id_eq] using ((continuous_id.matrix_elem i l).tendsto 0).comp hcross
        · simpa only [B, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Function.comp_def,
            id_eq] using ((continuous_id.matrix_elem k j).tendsto 0).comp hcrossT
        · simpa only [B, Matrix.fromBlocks_apply₂₂, Function.comp_def, id_eq] using
            ((continuous_id.matrix_elem k l).tendsto (Matrix.diagonal p)).comp hμμ
    exact (continuous_id.matrixOf.tendsto _).comp hpi
  refine hblocks.congr' (Eventually.mono self_mem_nhdsWithin fun σ (hσ : 0 < σ) ↦ ?_)
  exact (extGmmRescaledWassersteinMatrix_eq_blocks p μ hd hσ).symm

end Papers.arxiv_2309_12997

end
