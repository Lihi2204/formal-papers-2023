module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "HWI
   inequalities in discrete spaces via couplings", arXiv:2312.01368,
   https://arxiv.org/abs/2312.01368, DOI: https://doi.org/10.1214/24-ecp595. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01368.GaussianDeBruijn
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import PaperLib.InformationTheory.KullbackLeibler.Talagrand
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Mehler

/-!
# Yihong Wu's Coupling Proof of the Gaussian HWI Inequality

Formalization of Section 2 of Courtade–Fathi (`arXiv:2312.01368`, lines 115–189), covering Yihong
Wu's coupling and dissipation proof of the Gaussian HWI inequality (Equation (2)) and
the Section 2.2 roadmap for Markov flows. Unconditional Bakry–Émery Fisher decay along `ouFlow`
and the unconditional de Bruijn entropy production identity (`deBruijn_ouFlow`) are imported from
`Papers.arxiv_2312_01368.GaussianDeBruijn`, and Talagrand's quadratic transport inequality is
imported from `PaperLib.InformationTheory.KullbackLeibler.Talagrand`.

## Main declarations

* `Papers.arxiv_2312_01368.wassersteinEDist_stdGaussianMeasure_symm`: symmetry of `W_2` to `γ`.
* `Papers.arxiv_2312_01368.gaussianShiftMeasure`,
  `Papers.arxiv_2312_01368.klDiv_gaussianShiftMeasure`: shifted Gaussians (Equation (4)).
* `Papers.arxiv_2312_01368.klDiv_ouFlow_le_wassersteinEDist_sq`,
  `Papers.arxiv_2312_01368.erratum_rev_TE_OU_zero_time`: reverse transport-entropy inequality
  (Equation (5)) for `t > 0` and counterexample at `t = 0`.
* `Papers.arxiv_2312_01368.HasRegularGaussianFlow`,
  `Papers.arxiv_2312_01368.hasRegularGaussianFlow_of_gaussianRelFisherInfo_ne_top`,
  `Papers.arxiv_2312_01368.hasRegularGaussianFlow_gaussianShiftMeasure_one`,
  `Papers.arxiv_2312_01368.toReal_klDiv_le_ouFlow_add_fisherInfo`,
  `Papers.arxiv_2312_01368.gaussian_hwi_inf_bound`,
  `Papers.arxiv_2312_01368.gaussian_hwi_inequality_of_le_sqrt`,
  `Papers.arxiv_2312_01368.gaussian_hwi_inequality`,
  `Papers.arxiv_2312_01368.gaussian_log_sobolev_of_hwi`,
  `Papers.arxiv_2312_01368.gaussian_log_sobolev_ennreal`,
  `Papers.arxiv_2312_01368.gaussian_hwi_inequality_ennreal`,
  `Papers.arxiv_2312_01368.nonvacuity_gaussian_hwi`: unconditional Gaussian HWI (Equation (2)),
  Gaussian LSI (both real-valued and `ℝ≥0∞` forms), and joint non-vacuity witness on `d = 1`.
* `Papers.arxiv_2312_01368.hwi_of_dissipation_and_coupling`,
  `Papers.arxiv_2312_01368.hwi_le_ciInf_of_dissipation_and_coupling`,
  `Papers.arxiv_2312_01368.gaussian_hwi_from_roadmap`: Section 2.2 scheme.

## Formalization Notes

* In `main.tex` line 158 (Equation (5)), the inequality is
  stated for `t ≥ 0`, whereas at `t = 0` the denominator `2(1 - e^{-2t})` vanishes so the totalized
  right-hand side equals `0` while `H(ν | γ) > 0` for `ν ≠ γ` (`erratum_rev_TE_OU_zero_time`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2312_01368

/-! ### Part 1–3 Helpers: Wasserstein Symmetry -/

/-- Symmetry of the `2`-Wasserstein extended distance to `stdGaussianMeasure d`. -/
theorem wassersteinEDist_stdGaussianMeasure_symm (d : ℕ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d) =
      TauCeti.wassersteinEDist 2 (stdGaussianMeasure d) ν :=
  TauCeti.wassersteinEDist_comm measurable_edist 2 ν (stdGaussianMeasure d)

private lemma one_sub_exp_neg_two_mul_pos {t : ℝ} (ht : 0 < t) :
    0 < 1 - Real.exp (-2 * t) := by
  have := Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0); linarith

/-! ### Part 4: Shifted Gaussian Measures and KL Divergence (Equation (4)) -/

/-- Isotropic Gaussian measure `𝒩(m, v I_d)` on `EuclideanSpace ℝ (Fin d)`, defined as the
pushforward of `stdGaussianMeasure d` under `z ↦ m + √v • z`. -/
@[expose] def gaussianShiftMeasure (d : ℕ) (m : EuclideanSpace ℝ (Fin d)) (v : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (stdGaussianMeasure d).map fun z ↦ m + Real.sqrt v • z

/-- Definitional unfolding of `gaussianShiftMeasure`. -/
theorem gaussianShiftMeasure_def (d : ℕ) (m : EuclideanSpace ℝ (Fin d)) (v : ℝ) :
    gaussianShiftMeasure d m v = (stdGaussianMeasure d).map fun z ↦ m + Real.sqrt v • z := rfl

/-- `gaussianShiftMeasure d m v` is a probability measure. -/
instance instIsProbabilityMeasureGaussianShiftMeasure (d : ℕ)
    (m : EuclideanSpace ℝ (Fin d)) (v : ℝ) :
    IsProbabilityMeasure (gaussianShiftMeasure d m v) :=
  ⟨by rw [gaussianShiftMeasure_def, Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩

/-- `gaussianShiftMeasure d 0 1` coincides with `stdGaussianMeasure d`. -/
@[simp]
theorem gaussianShiftMeasure_zero_one (d : ℕ) :
    gaussianShiftMeasure d 0 1 = stdGaussianMeasure d := by
  rw [gaussianShiftMeasure_def]; simp

/-- Evolution of a point mass under the Ornstein–Uhlenbeck flow (Equation (3)):
`ouFlow d t (Measure.dirac x) = gaussianShiftMeasure d (e^{-t} • x) (1 - e^{-2t})`. -/
theorem ouFlow_dirac (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ouFlow d t (Measure.dirac x) =
      gaussianShiftMeasure d (Real.exp (-t) • x) (1 - Real.exp (-2 * t)) := by
  rw [ouFlow_def, gaussianShiftMeasure_def, Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Evolution of a unit-variance shifted Gaussian under the Ornstein–Uhlenbeck flow:
for `0 ≤ t`, `ouFlow d t (gaussianShiftMeasure d m 1) = gaussianShiftMeasure d (e^{-t} • m) 1`. -/
theorem ouFlow_gaussianShiftMeasure_one (d : ℕ) (m : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : 0 ≤ t) :
    ouFlow d t (gaussianShiftMeasure d m 1) = gaussianShiftMeasure d (Real.exp (-t) • m) 1 := by
  rw [ouFlow_def, gaussianShiftMeasure_def, gaussianShiftMeasure_def]
  have hprod : ((stdGaussianMeasure d).map fun z ↦ m + Real.sqrt 1 • z).prod
      (stdGaussianMeasure d) =
      ((stdGaussianMeasure d).prod (stdGaussianMeasure d)).map
        (Prod.map (fun z ↦ m + Real.sqrt 1 • z) id) := by
    rw [← Measure.map_id (μ := stdGaussianMeasure d),
      Measure.map_prod_map _ _ (by fun_prop) measurable_id]; simp
  rw [hprod, Measure.map_map (by fun_prop) (by fun_prop)]
  have hfun : ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2) ∘
      Prod.map (fun z : EuclideanSpace ℝ (Fin d) ↦ m + Real.sqrt 1 • z) id) =
      (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-t) • m + Real.sqrt 1 • w) ∘
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2) :=
    funext fun p ↦ by simp [smul_add, add_assoc]
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop), ← ouFlow_def,
    ouFlow_stdGaussianMeasure d ht]

private def gaussianShiftDensity (d : ℕ) (m : EuclideanSpace ℝ (Fin d)) (v : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - m‖ ^ 2 / (2 * v))

private lemma gaussianShiftDensity_pos {d : ℕ} (m : EuclideanSpace ℝ (Fin d)) {v : ℝ} (hv : 0 < v)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < gaussianShiftDensity d m v x := by
  unfold gaussianShiftDensity; positivity

private lemma withDensity_ofReal_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hf_nn : ∀ x, 0 ≤ f x) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (f x)).withDensity (fun x ↦ ENNReal.ofReal (g x)) =
      μ.withDensity fun x ↦ ENNReal.ofReal (f x * g x) := by
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_withDensity_eq_lintegral_mul μ hf.ennreal_ofReal (hg.ennreal_ofReal.indicator hs),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx, ENNReal.ofReal_mul (hf_nn x)]

private lemma gaussianShiftMeasure_eq_withDensity {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {v : ℝ} (hv : 0 < v) :
    gaussianShiftMeasure d m v =
      volume.withDensity fun x ↦ ENNReal.ofReal (gaussianShiftDensity d m v x) := by
  rw [gaussianShiftMeasure_def, stdGaussianMeasure_eq_withDensity]
  set c : ℝ := Real.sqrt v
  have hc : 0 < c := Real.sqrt_pos.mpr hv
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    ((Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv).trans
      ((Homeomorph.addLeft m).toMeasurableEquiv)
  have he_symm_apply (w : EuclideanSpace ℝ (Fin d)) : e.symm w = c⁻¹ • (w - m) :=
    e.symm_apply_eq.mpr (by
      symm; change m + c • (c⁻¹ • (w - m)) = w
      rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul, add_sub_cancel])
  have hmap_eq : (volume.withDensity fun z ↦ ENNReal.ofReal (stdGaussianDensity d z)).map
      (fun z ↦ m + Real.sqrt v • z) =
      (volume.withDensity fun z ↦ ENNReal.ofReal (stdGaussianDensity d z)).map e :=
    Measure.map_congr (.of_forall fun z ↦ by simp [e, c])
  rw [hmap_eq, MeasurableEquiv.map_withDensity]
  have hvol_smul : (volume : Measure (EuclideanSpace ℝ (Fin d))).map e =
      ENNReal.ofReal (c ^ (-(d : ℝ))) • volume := by
    have h1 : (volume : Measure (EuclideanSpace ℝ (Fin d))).map e =
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).map (fun z ↦ c • z)).map
          (fun y ↦ m + y) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      exact Measure.map_congr (.of_forall fun z ↦ by simp [e])
    have hscale : (volume : Measure (EuclideanSpace ℝ (Fin d))).map (fun z ↦ c • z) =
        ENNReal.ofReal (c ^ (-(d : ℝ))) • volume := by
      ext s hs
      have hpre : ((fun z : EuclideanSpace ℝ (Fin d) ↦ c • z) ⁻¹' s) = c⁻¹ • s := by
        ext z; simp only [Set.mem_preimage, Set.mem_smul_set]
        exact ⟨fun hz ↦ ⟨c • z, hz, inv_smul_smul₀ hc.ne' z⟩,
          fun ⟨y, hy, hyz⟩ ↦ by rw [← hyz, smul_inv_smul₀ hc.ne']; exact hy⟩
      rw [Measure.map_apply (by fun_prop) hs, hpre, Measure.addHaar_smul,
        finrank_euclideanSpace_fin, inv_pow, abs_of_pos (inv_pos.mpr (pow_pos hc d)),
        ← Real.rpow_natCast c d, ← Real.rpow_neg hc.le, smul_apply, smul_eq_mul]
    rw [h1, hscale, Measure.map_smul _ (by fun_prop), map_add_left_eq_self volume m]
  rw [hvol_smul, withDensity_smul_measure]
  ext s hs
  have hdens_meas : Measurable fun a : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (stdGaussianDensity d (e.symm a)) :=
    ((measurable_stdGaussianDensity d).comp e.symm.measurable).ennreal_ofReal
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul _ hdens_meas]
  refine setLIntegral_congr_fun hs fun w _ ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
  refine congrArg ENNReal.ofReal ?_
  rw [he_symm_apply, stdGaussianDensity_apply, gaussianShiftDensity, ← mul_assoc]
  have hpref : c ^ (-(d : ℝ)) * (2 * Real.pi) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi * v) ^ (-(d : ℝ) / 2) := by
    have hc_rpow : c ^ (-(d : ℝ)) = v ^ (-(d : ℝ) / 2) := by
      rw [show c = v ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow v, ← Real.rpow_mul hv.le]
      congr 1; ring
    rw [hc_rpow, mul_comm, ← Real.mul_rpow (by positivity) hv.le]
  rw [hpref, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc, mul_pow, inv_pow,
    Real.sq_sqrt hv.le, div_eq_inv_mul]
  congr 2; ring

/-- Relative entropy between two shifted isotropic Gaussians (Equation (4)):
for `0 < v`, `klDiv (𝒩(x, v I_d)) (𝒩(y, v I_d)) = ENNReal.ofReal (‖x - y‖² / (2v))`. -/
theorem klDiv_gaussianShiftMeasure (d : ℕ) (x y : EuclideanSpace ℝ (Fin d))
    {v : ℝ} (hv : 0 < v) :
    InformationTheory.klDiv (gaussianShiftMeasure d x v) (gaussianShiftMeasure d y v) =
      ENNReal.ofReal (‖x - y‖ ^ 2 / (2 * v)) := by
  set μ := gaussianShiftMeasure d x v
  set ν := gaussianShiftMeasure d y v
  let r : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun w ↦ gaussianShiftDensity d x v w / gaussianShiftDensity d y v w
  have hr_pos (w : EuclideanSpace ℝ (Fin d)) : 0 < r w :=
    div_pos (gaussianShiftDensity_pos x hv w) (gaussianShiftDensity_pos y hv w)
  have hr_meas : Measurable r := by unfold r gaussianShiftDensity; fun_prop
  have hμν_dens : μ = ν.withDensity (fun w ↦ ENNReal.ofReal (r w)) := by
    rw [show μ = gaussianShiftMeasure d x v from rfl, show ν = gaussianShiftMeasure d y v from rfl,
      gaussianShiftMeasure_eq_withDensity x hv, gaussianShiftMeasure_eq_withDensity y hv,
      withDensity_ofReal_mul volume (by unfold gaussianShiftDensity; fun_prop) hr_meas
        (fun w ↦ (gaussianShiftDensity_pos y hv w).le)]
    exact withDensity_congr_ae (.of_forall fun w ↦ by
      dsimp [r]; rw [mul_div_cancel₀ _ (gaussianShiftDensity_pos y hv w).ne'])
  have hac : μ ≪ ν := hμν_dens ▸ withDensity_absolutelyContinuous _ _
  have hrn_toReal : (fun w ↦ (μ.rnDeriv ν w).toReal) =ᵐ[ν] r :=
    (hμν_dens ▸ Measure.rnDeriv_withDensity ν hr_meas.ennreal_ofReal).mono fun w hw ↦ by
      dsimp only; rw [hw, ENNReal.toReal_ofReal (hr_pos w).le]
  have hlog_r (w : EuclideanSpace ℝ (Fin d)) :
      Real.log (r w) = (2 * inner ℝ (w - x) (x - y) + ‖x - y‖ ^ 2) / (2 * v) := by
    dsimp [r, gaussianShiftDensity]
    rw [mul_div_mul_left _ _ (by positivity),
      Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
      show w - y = (w - x) + (x - y) by abel, norm_add_sq_real]
    ring
  have hllr_eq : (fun w ↦ llr μ ν w) =ᵐ[μ]
      fun w ↦ (2 * inner ℝ (w - x) (x - y) + ‖x - y‖ ^ 2) / (2 * v) := by
    filter_upwards [hac hrn_toReal] with w hw
    simp only [llr, hw, hlog_r]
  have hγ_std : stdGaussianMeasure d = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    stdGaussianMeasure_eq_stdGaussian d
  have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ inner ℝ z (x - y))
      (stdGaussianMeasure d) := by
    rw [hγ_std]
    exact ((IsGaussian.memLp_dual (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))
      (innerSL ℝ (x - y)) 2 (by norm_num)).integrable one_le_two).congr
      (.of_forall fun z ↦ by rw [innerSL_apply_apply, real_inner_comm])
  have hint_w : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (2 * inner ℝ (w - x) (x - y) + ‖x - y‖ ^ 2) / (2 * v)) μ := by
    rw [show μ = (stdGaussianMeasure d).map fun z ↦ x + Real.sqrt v • z from rfl,
      integrable_map_measure (by fun_prop) (by fun_prop)]
    have hcongr : ((fun w : EuclideanSpace ℝ (Fin d) ↦
          (2 * inner ℝ (w - x) (x - y) + ‖x - y‖ ^ 2) / (2 * v)) ∘
        fun z ↦ x + Real.sqrt v • z) =
        fun z ↦ (2 * Real.sqrt v * inner ℝ z (x - y) + ‖x - y‖ ^ 2) / (2 * v) :=
      funext fun z ↦ by simp [add_sub_cancel_left, inner_smul_left, mul_assoc]
    rw [hcongr]; exact ((h1.const_mul (2 * Real.sqrt v)).add (integrable_const _)).div_const (2 * v)
  rw [InformationTheory.klDiv_of_ac_of_integrable hac (hint_w.congr hllr_eq.symm),
    integral_congr_ae hllr_eq]
  have hval : ∫ w : EuclideanSpace ℝ (Fin d),
      (2 * inner ℝ (w - x) (x - y) + ‖x - y‖ ^ 2) / (2 * v) ∂μ = ‖x - y‖ ^ 2 / (2 * v) := by
    rw [show μ = (stdGaussianMeasure d).map fun z ↦ x + Real.sqrt v • z from rfl,
      integral_map (by fun_prop) (by fun_prop)]
    have hlin_int : ∫ z : EuclideanSpace ℝ (Fin d), inner ℝ z (x - y) ∂(stdGaussianMeasure d) =
        0 := by
      rw [hγ_std]
      have hcongr0 : (fun z : EuclideanSpace ℝ (Fin d) ↦ inner ℝ z (x - y)) =
          fun z ↦ (innerSL ℝ (x - y)) z :=
        funext fun z ↦ by rw [innerSL_apply_apply, real_inner_comm]
      rw [hcongr0]; exact ProbabilityTheory.integral_strongDual_stdGaussian (innerSL ℝ (x - y))
    have hcongr : (fun z : EuclideanSpace ℝ (Fin d) ↦
        (2 * inner ℝ (x + Real.sqrt v • z - x) (x - y) + ‖x - y‖ ^ 2) / (2 * v)) =
        fun z ↦ (Real.sqrt v / v) * inner ℝ z (x - y) + ‖x - y‖ ^ 2 / (2 * v) := by
      funext z; simp only [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real]
      field_simp [hv.ne']
    change ∫ z : EuclideanSpace ℝ (Fin d),
        (2 * inner ℝ (x + Real.sqrt v • z - x) (x - y) + ‖x - y‖ ^ 2) / (2 * v)
        ∂(stdGaussianMeasure d) = _
    rw [hcongr, integral_add (h1.const_mul (Real.sqrt v / v)) (integrable_const _),
      integral_const_mul, hlin_int, integral_const]; simp
  simp [hval]

/-- KL divergence of `𝒩(m, I_d)` with respect to `γ = 𝒩(0, I_d)` equals `‖m‖² / 2`. -/
theorem klDiv_gaussianShiftMeasure_one_stdGaussian (d : ℕ) (m : EuclideanSpace ℝ (Fin d)) :
    InformationTheory.klDiv (gaussianShiftMeasure d m 1) (stdGaussianMeasure d) =
      ENNReal.ofReal (‖m‖ ^ 2 / 2) := by
  rw [← gaussianShiftMeasure_zero_one d, klDiv_gaussianShiftMeasure d m 0 zero_lt_one]; simp

/-- Relative Fisher information of `𝒩(m, I_d)` with respect to `γ` equals `‖m‖²`. -/
theorem gaussianRelFisherInfo_gaussianShiftMeasure_one (d : ℕ) (m : EuclideanSpace ℝ (Fin d)) :
    gaussianRelFisherInfo d (gaussianShiftMeasure d m 1) = ENNReal.ofReal (‖m‖ ^ 2) := by
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (inner ℝ m x - ‖m‖ ^ 2 / 2)
  have hρ_pos (x : EuclideanSpace ℝ (Fin d)) : 0 < ρ x := Real.exp_pos _
  have hρ_diff : Differentiable ℝ ρ :=
    (((innerSL ℝ m).differentiable).sub_const (‖m‖ ^ 2 / 2)).exp
  have hfderiv (x : EuclideanSpace ℝ (Fin d)) : fderiv ℝ ρ x = ρ x • innerSL ℝ m := by
    have hd : HasDerivAt Real.exp (Real.exp (inner ℝ m x - ‖m‖ ^ 2 / 2))
        (inner ℝ m x - ‖m‖ ^ 2 / 2) := Real.hasDerivAt_exp _
    have hf : HasFDerivAt (fun y ↦ inner ℝ m y - ‖m‖ ^ 2 / 2) (innerSL ℝ m) x :=
      ((innerSL ℝ m).hasFDerivAt).sub_const (‖m‖ ^ 2 / 2)
    change fderiv ℝ (Real.exp ∘ fun y ↦ inner ℝ m y - ‖m‖ ^ 2 / 2) x = _
    simpa [ρ, smul_eq_mul] using (hd.comp_hasFDerivAt x hf).fderiv
  have hinner_norm : ‖innerSL ℝ m‖ = ‖m‖ := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg m) fun x ↦ ?_) ?_
    · rw [innerSL_apply_apply, Real.norm_eq_abs]; exact abs_real_inner_le_norm m x
    · by_cases hm : m = 0
      · simp [hm]
      · have hle := (innerSL ℝ m).le_opNorm m
        rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _),
          sq] at hle
        exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hm)
  have hquot (x : EuclideanSpace ℝ (Fin d)) : ‖fderiv ℝ ρ x‖ ^ 2 / ρ x = ρ x * ‖m‖ ^ 2 := by
    rw [hfderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos x), hinner_norm, mul_pow, sq,
      mul_assoc, mul_div_cancel_left₀ _ (hρ_pos x).ne']
  have hdens : gaussianShiftMeasure d m 1 =
      (stdGaussianMeasure d).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
    rw [gaussianShiftMeasure_eq_withDensity m zero_lt_one, stdGaussianMeasure_eq_withDensity,
      withDensity_ofReal_mul volume (measurable_stdGaussianDensity d) hρ_diff.continuous.measurable
        (stdGaussianDensity_nonneg d)]
    refine withDensity_congr_ae (.of_forall fun x ↦ congrArg ENNReal.ofReal ?_)
    rw [stdGaussianDensity_def]
    dsimp [gaussianShiftDensity, ρ]
    rw [mul_one, mul_assoc ((2 * Real.pi) ^ (-(d : ℝ) / 2)), ← Real.exp_add,
      norm_sub_sq_real, real_inner_comm]
    congr 2; ring
  have hρ_lint : ∫⁻ x, ENNReal.ofReal (ρ x) ∂(stdGaussianMeasure d) = 1 := by
    have h1 : ((stdGaussianMeasure d).withDensity fun x ↦ ENNReal.ofReal (ρ x)) univ = 1 := by
      rw [← hdens]; simp
    rwa [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
  have hρ_int : Integrable ρ (stdGaussianMeasure d) := ⟨hρ_diff.continuous.aestronglyMeasurable, by
    have hcongr : (fun x ↦ ‖ρ x‖ₑ) = fun x ↦ ENNReal.ofReal (ρ x) :=
      funext fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (hρ_pos x)]
    rw [HasFiniteIntegral, hcongr, hρ_lint]; exact ENNReal.one_lt_top⟩
  have hρ_one : ∫ x, ρ x ∂(stdGaussianMeasure d) = 1 := by
    have h1 := congrArg ENNReal.toReal hρ_lint
    rw [← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ fun x ↦ (hρ_pos x).le),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ (hρ_pos x).le)] at h1
    simpa using h1
  rw [hdens, gaussianRelFisherInfo_withDensity (fun x ↦ (hρ_pos x).le) hρ_diff
    (by simp_rw [hquot]; exact hρ_int.mul_const _)]
  simp_rw [hquot]; rw [integral_mul_const, hρ_one, one_mul]

/-- The `2`-Wasserstein distance between `𝒩(m, I_d)` and `γ` equals `‖m‖`. -/
theorem wassersteinEDist_gaussianShiftMeasure_one_stdGaussian (d : ℕ)
    (m : EuclideanSpace ℝ (Fin d)) :
    TauCeti.wassersteinEDist 2 (gaussianShiftMeasure d m 1) (stdGaussianMeasure d) =
      ‖m‖ₑ := by
  have hmap : gaussianShiftMeasure d m 1 = (stdGaussianMeasure d).map (fun z ↦ m + z) := by
    simp [gaussianShiftMeasure_def]
  have hle : TauCeti.wassersteinEDist 2 (gaussianShiftMeasure d m 1) (stdGaussianMeasure d) ≤
      ‖m‖ₑ := by
    rw [wassersteinEDist_stdGaussianMeasure_symm, hmap]
    calc TauCeti.wassersteinEDist 2 (stdGaussianMeasure d)
            ((stdGaussianMeasure d).map fun z ↦ m + z)
        ≤ eLpNorm (fun z ↦ edist z (m + z)) 2 (stdGaussianMeasure d) :=
          TauCeti.wassersteinEDist_map_le measurable_edist (by fun_prop) 2
      _ = eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ ‖m‖ₑ) 2 (stdGaussianMeasure d) := by
          congr 1; funext z
          rw [eDist_eq_eNorm_sub, show z - (m + z) = -m by abel, eNorm_neg]
      _ = ‖m‖ₑ := by
          rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero (stdGaussianMeasure d)),
            eNorm_eq_self, measure_univ, ENNReal.one_rpow, mul_one]
  refine le_antisymm hle (TauCeti.le_wassersteinEDist fun P hP ↦ ?_)
  by_cases htop : eLpNorm (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      edist z.1 z.2) 2 P = ⊤
  · rw [htop]; exact le_top
  · have hP_prob : IsProbabilityMeasure P := ⟨by
      have h := congrArg (· univ) hP.snd_eq
      rwa [Measure.snd_apply MeasurableSet.univ, measure_univ] at h⟩
    have hγ_int : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (stdGaussianMeasure d) := by
      rw [stdGaussianMeasure_eq_stdGaussian]; exact IsGaussian.memLp_two_id.integrable one_le_two
    have hshift_int : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (gaussianShiftMeasure d m 1) := by
      rw [hmap, integrable_map_measure aestronglyMeasurable_id (by fun_prop)]
      exact (integrable_const m).add hγ_int
    have hf_int :
        Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.1) P :=
      (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).1
        (by rw [← Measure.fst, hP.fst_eq]; exact hshift_int)
    have hs_int :
        Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.2) P :=
      (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).1
        (by rw [← Measure.snd, hP.snd_eq]; exact hγ_int)
    have h1_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        z.1 - z.2) P := hf_int.sub hs_int
    have hint_diff : ∫ z, (z.1 - z.2) ∂P = m := by
      have hf1 : ∫ z, z.1 ∂P = ∫ x, x ∂(gaussianShiftMeasure d m 1) := by
        rw [← hP.fst_eq, Measure.fst]
        exact (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm
      have hs1 : ∫ z, z.2 ∂P = ∫ x, x ∂(stdGaussianMeasure d) := by
        rw [← hP.snd_eq, Measure.snd]
        exact (integral_map measurable_snd.aemeasurable aestronglyMeasurable_id).symm
      rw [integral_sub hf_int hs_int, hf1, hs1, stdGaussianMeasure_eq_stdGaussian,
        ProbabilityTheory.integral_id_stdGaussian, sub_zero, hmap,
        integral_map (by fun_prop) (by fun_prop),
        integral_add (integrable_const m) (stdGaussianMeasure_eq_stdGaussian d ▸ hγ_int),
        integral_const, stdGaussianMeasure_eq_stdGaussian,
        ProbabilityTheory.integral_id_stdGaussian]
      simp
    have hnorm_le : ‖m‖ ≤ (∫⁻ z, ‖z.1 - z.2‖ₑ ∂P).toReal := by
      rw [← hint_diff]
      have heq : ∫⁻ z, ‖z.1 - z.2‖ₑ ∂P = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal h1_int.norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
        exact lintegral_congr fun z ↦ by rw [ofReal_norm]
      rw [heq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact norm_integral_le_integral_norm _
    have hcongr_edist : eLpNorm (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        edist z.1 z.2) 2 P = eLpNorm (fun z ↦ z.1 - z.2) 2 P := by
      have h1 : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2) =
          fun z ↦ ‖z.1 - z.2‖ₑ := funext fun z ↦ eDist_eq_eNorm_sub z.1 z.2
      rw [h1, eLpNorm_eNorm]; exact h1_int.aestronglyMeasurable
    have hmono : eLpNorm (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        z.1 - z.2) 1 P ≤ eLpNorm (fun z ↦ z.1 - z.2) 2 P :=
      eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    have hone : eLpNorm (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        z.1 - z.2) 1 P = ∫⁻ z, ‖z.1 - z.2‖ₑ ∂P := by
      rw [eLpNorm_one_eq_lintegral_eNorm]; exact h1_int.aestronglyMeasurable
    rw [hone, ← hcongr_edist] at hmono
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖m‖
        ≤ ENNReal.ofReal ((∫⁻ z, ‖z.1 - z.2‖ₑ ∂P).toReal) := ENNReal.ofReal_le_ofReal hnorm_le
      _ ≤ ∫⁻ z, ‖z.1 - z.2‖ₑ ∂P := ENNReal.ofReal_toReal_le
      _ ≤ eLpNorm (fun z ↦ edist z.1 z.2) 2 P := hmono

/-! ### Part 5: Reverse Transport-Entropy Inequality along OU Flow (Equation (5)) -/

private def ouKernel (d : ℕ) (t : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  (ProbabilityTheory.Kernel.id ×ₖ
      ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin d)) (stdGaussianMeasure d)).map
    fun p ↦ Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2

private instance instIsMarkovKernelOuKernel (d : ℕ) (t : ℝ) :
    ProbabilityTheory.IsMarkovKernel (ouKernel d t) := by
  unfold ouKernel
  exact ProbabilityTheory.Kernel.IsMarkovKernel.map _ (by fun_prop)

private lemma ouKernel_apply (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ouKernel d t x = gaussianShiftMeasure d (Real.exp (-t) • x) (1 - Real.exp (-2 * t)) := by
  rw [ouKernel, ProbabilityTheory.Kernel.map_apply _ (by fun_prop),
    ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply,
    ProbabilityTheory.Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop), gaussianShiftMeasure_def]
  rfl

private lemma ouKernel_comp_measure (d : ℕ) (t : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    ouKernel d t ∘ₘ μ = ouFlow d t μ := by
  ext s hs
  rw [Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable _),
    ouFlow_def, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply (hs.preimage (by fun_prop))]
  refine lintegral_congr fun x ↦ ?_
  rw [ouKernel_apply, gaussianShiftMeasure_def, Measure.map_apply (by fun_prop) hs]
  rfl

/-- Coupling mixture KL bound along the Ornstein–Uhlenbeck flow: for `0 < t` and any coupling `P`
of `ν` and `γ`,
`klDiv (ouFlow d t ν) γ ≤ ENNReal.ofReal (e^{-2t} / (2(1 - e^{-2t}))) * ∫⁻ |x - y|² dP`. -/
theorem klDiv_ouFlow_le_coupling_lintegral (d : ℕ) {t : ℝ} (ht : 0 < t)
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {P : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hP : TauCeti.IsCoupling P ν (stdGaussianMeasure d)) :
    InformationTheory.klDiv (ouFlow d t ν) (stdGaussianMeasure d) ≤
      ENNReal.ofReal (Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t)))) *
        ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂P := by
  have hP_prob : IsProbabilityMeasure P := ⟨by
    have h := congrArg (· univ) hP.snd_eq
    rwa [Measure.snd_apply MeasurableSet.univ, measure_univ] at h⟩
  let κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) :=
    (ouKernel d t).comap Prod.fst measurable_fst
  let η : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) :=
    (ouKernel d t).comap Prod.snd measurable_snd
  have hκ_bind : κ ∘ₘ P = ouFlow d t ν := by
    have hcomp : κ ∘ₘ P = ouKernel d t ∘ₘ P.fst := by
      ext s hs
      rw [Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable _),
        Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable _),
        Measure.fst, lintegral_map (ProbabilityTheory.Kernel.measurable_coe _ hs) measurable_fst]
      rfl
    rw [hcomp, hP.fst_eq, ouKernel_comp_measure]
  have hη_bind : η ∘ₘ P = stdGaussianMeasure d := by
    have hcomp : η ∘ₘ P = ouKernel d t ∘ₘ P.snd := by
      ext s hs
      rw [Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable _),
        Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable _),
        Measure.snd, lintegral_map (ProbabilityTheory.Kernel.measurable_coe _ hs) measurable_snd]
      rfl
    rw [hcomp, hP.snd_eq, ouKernel_comp_measure, ouFlow_stdGaussianMeasure d ht.le]
  have hv : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_neg_two_mul_pos ht
  set c : ℝ := Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t)))
  have hc_nonneg : 0 ≤ c := by positivity
  calc InformationTheory.klDiv (ouFlow d t ν) (stdGaussianMeasure d)
      = InformationTheory.klDiv (κ ∘ₘ P) (η ∘ₘ P) := by rw [hκ_bind, hη_bind]
    _ = InformationTheory.klDiv (P ⊗ₘ κ).snd (P ⊗ₘ η).snd := by
        rw [Measure.snd_compProd, Measure.snd_compProd]
    _ ≤ InformationTheory.klDiv (P ⊗ₘ κ) (P ⊗ₘ η) :=
        InformationTheory.klDiv_map_le _ _ measurable_snd
    _ = ∫⁻ p, InformationTheory.klDiv (κ p) (η p) ∂P :=
        TauCeti.klDiv_compProd_right
    _ = ∫⁻ p, ENNReal.ofReal c * edist p.1 p.2 ^ (2 : ℝ) ∂P := by
        refine lintegral_congr fun p ↦ ?_
        change InformationTheory.klDiv (ouKernel d t p.1) (ouKernel d t p.2) = _
        rw [ouKernel_apply, ouKernel_apply, klDiv_gaussianShiftMeasure d _ _ hv]
        have hnorm_sq : ‖Real.exp (-t) • p.1 - Real.exp (-t) • p.2‖ ^ 2 /
            (2 * (1 - Real.exp (-2 * t))) = c * ‖p.1 - p.2‖ ^ 2 := by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
            ← Real.exp_nat_mul]
          dsimp [c]; ring
        rw [hnorm_sq, ENNReal.ofReal_mul hc_nonneg, edist_dist, dist_eq_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    _ = ENNReal.ofReal c * ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂P :=
        lintegral_const_mul _ (measurable_edist.pow_const _)

/-- Reverse transport-entropy inequality along the Ornstein–Uhlenbeck flow (Equation (5)):
for `0 < t`, `klDiv (ouFlow d t ν) γ ≤ ENNReal.ofReal (e^{-2t} / (2(1 - e^{-2t}))) * W_2(ν, γ)²`. -/
theorem klDiv_ouFlow_le_wassersteinEDist_sq (d : ℕ) {t : ℝ} (ht : 0 < t)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    InformationTheory.klDiv (ouFlow d t ν) (stdGaussianMeasure d) ≤
      ENNReal.ofReal (Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t)))) *
        TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d) ^ 2 := by
  have hv : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_neg_two_mul_pos ht
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t))))
  have hc0 : c ≠ 0 := by
    dsimp [c]; exact ENNReal.ofReal_ne_zero_iff.2 (by positivity)
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdiv : InformationTheory.klDiv (ouFlow d t ν) (stdGaussianMeasure d) / c ≤
      TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d) ^ 2 := by
    rw [← ENNReal.rpow_two (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d)),
      ← ENNReal.toReal_ofNat (n := 2),
      TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist (by norm_num) (by norm_num)]
    refine TauCeti.le_transportCost fun P hP ↦ ?_
    dsimp [c]
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop), mul_comm]
    simpa only [ENNReal.toReal_ofNat] using klDiv_ouFlow_le_coupling_lintegral d ht hP
  calc InformationTheory.klDiv (ouFlow d t ν) (stdGaussianMeasure d)
      = (InformationTheory.klDiv (ouFlow d t ν) (stdGaussianMeasure d) / c) * c :=
        (ENNReal.div_mul_cancel hc0 hctop).symm
    _ ≤ TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d) ^ 2 * c :=
        mul_le_mul_left hdiv c
    _ = c * TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d) ^ 2 := mul_comm _ _

/-- Real-valued version of Equation (5) when `W_2(ν, γ) < ⊤`. -/
theorem toReal_klDiv_ouFlow_le (d : ℕ) {t : ℝ} (ht : 0 < t)
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hW : TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d) ≠ ⊤) :
    (InformationTheory.klDiv (ouFlow d t ν) (stdGaussianMeasure d)).toReal ≤
      (Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t)))) *
        (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d)).toReal ^ 2 := by
  have hv : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_neg_two_mul_pos ht
  have hle := klDiv_ouFlow_le_wassersteinEDist_sq d ht ν
  have hrhs_ne_top : ENNReal.ofReal (Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t)))) *
      TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d) ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hW)
  have hreal := ENNReal.toReal_mono hrhs_ne_top hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow] at hreal
  exact hreal

/-- Erratum witness for `main.tex` line 158 (Equation (5)): at `t = 0`, the denominator
`2(1 - e^{-2t})` vanishes so the totalized right-hand side equals `0`, while for `d = 1` and
`ν = 𝒩(1, 1)` the left-hand side equals `ENNReal.ofReal (1 / 2) > 0`. -/
theorem erratum_rev_TE_OU_zero_time :
    let m : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1
    let ν := gaussianShiftMeasure 1 m 1
    ENNReal.ofReal (Real.exp (-2 * (0 : ℝ)) / (2 * (1 - Real.exp (-2 * (0 : ℝ))))) *
        TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure 1) ^ 2 = 0 ∧
      InformationTheory.klDiv (ouFlow 1 0 ν) (stdGaussianMeasure 1) = ENNReal.ofReal (1 / 2) := by
  intro m ν
  have hm_norm : ‖m‖ = 1 := by simp [m, EuclideanSpace.norm_eq]
  refine ⟨by simp, ?_⟩
  rw [ouFlow_zero, klDiv_gaussianShiftMeasure_one_stdGaussian, hm_norm]
  norm_num

/-! ### Part 6: Unconditional Gaussian HWI, Gaussian LSI, and Joint Non-Vacuity -/

/-- Regularity predicate along the Ornstein–Uhlenbeck semigroup capturing the de Bruijn entropy
production identity and Bakry–Émery exponential decay of relative Fisher information (`main.tex`
lines 162–167). Holds unconditionally whenever `IsProbabilityMeasure ν` and
`gaussianRelFisherInfo d ν ≠ ⊤` (`hasRegularGaussianFlow_of_gaussianRelFisherInfo_ne_top`). -/
@[expose] def HasRegularGaussianFlow (d : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure ν ∧
  InformationTheory.klDiv ν (stdGaussianMeasure d) ≠ ⊤ ∧
  gaussianRelFisherInfo d ν ≠ ⊤ ∧
  (∀ t : ℝ, 0 ≤ t →
    IntervalIntegrable (fun s ↦ (gaussianRelFisherInfo d (ouFlow d s ν)).toReal) volume 0 t) ∧
  (∀ t : ℝ, 0 ≤ t →
    (InformationTheory.klDiv ν (stdGaussianMeasure d)).toReal =
      (InformationTheory.klDiv (ouFlow d t ν) (stdGaussianMeasure d)).toReal +
        ∫ s in (0 : ℝ)..t, (gaussianRelFisherInfo d (ouFlow d s ν)).toReal) ∧
  (∀ t : ℝ, 0 ≤ t →
    (gaussianRelFisherInfo d (ouFlow d t ν)).toReal ≤
      Real.exp (-2 * t) * (gaussianRelFisherInfo d ν).toReal)

/-- Definitional unfolding of `HasRegularGaussianFlow`. -/
theorem hasRegularGaussianFlow_def (d : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    HasRegularGaussianFlow d ν =
      (IsProbabilityMeasure ν ∧
        InformationTheory.klDiv ν (stdGaussianMeasure d) ≠ ⊤ ∧
        gaussianRelFisherInfo d ν ≠ ⊤ ∧
        (∀ t : ℝ, 0 ≤ t →
          IntervalIntegrable
            (fun s ↦ (gaussianRelFisherInfo d (ouFlow d s ν)).toReal) volume 0 t) ∧
        (∀ t : ℝ, 0 ≤ t →
          (InformationTheory.klDiv ν (stdGaussianMeasure d)).toReal =
            (InformationTheory.klDiv (ouFlow d t ν) (stdGaussianMeasure d)).toReal +
              ∫ s in (0 : ℝ)..t, (gaussianRelFisherInfo d (ouFlow d s ν)).toReal) ∧
        (∀ t : ℝ, 0 ≤ t →
          (gaussianRelFisherInfo d (ouFlow d t ν)).toReal ≤
            Real.exp (-2 * t) * (gaussianRelFisherInfo d ν).toReal)) := rfl

/-- Logical characterization of `HasRegularGaussianFlow`. -/
@[grind =]
theorem hasRegularGaussianFlow_iff {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} :
    HasRegularGaussianFlow d ν ↔
      IsProbabilityMeasure ν ∧
      InformationTheory.klDiv ν (stdGaussianMeasure d) ≠ ⊤ ∧
      gaussianRelFisherInfo d ν ≠ ⊤ ∧
      (∀ t : ℝ, 0 ≤ t →
        IntervalIntegrable (fun s ↦ (gaussianRelFisherInfo d (ouFlow d s ν)).toReal) volume 0 t) ∧
      (∀ t : ℝ, 0 ≤ t →
        (InformationTheory.klDiv ν (stdGaussianMeasure d)).toReal =
          (InformationTheory.klDiv (ouFlow d t ν) (stdGaussianMeasure d)).toReal +
            ∫ s in (0 : ℝ)..t, (gaussianRelFisherInfo d (ouFlow d s ν)).toReal) ∧
      (∀ t : ℝ, 0 ≤ t →
        (gaussianRelFisherInfo d (ouFlow d t ν)).toReal ≤
          Real.exp (-2 * t) * (gaussianRelFisherInfo d ν).toReal) := Iff.rfl

/-- Every probability measure `ν` with finite relative Fisher information satisfies
`HasRegularGaussianFlow d ν` unconditionally. -/
theorem hasRegularGaussianFlow_of_gaussianRelFisherInfo_ne_top {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hI : gaussianRelFisherInfo d ν ≠ ⊤) :
    HasRegularGaussianFlow d ν :=
  ⟨inferInstance, klDiv_ne_top_of_gaussianRelFisherInfo_ne_top hI, hI,
    fun _ ht ↦ intervalIntegrable_gaussianRelFisherInfo_ouFlow ν hI le_rfl ht,
    fun _ ht ↦ deBruijn_ouFlow hI ht,
    fun _ ht ↦ gaussianRelFisherInfo_ouFlow_le hI ht⟩

/-- Every unit-variance shifted Gaussian `𝒩(m, I_d)` satisfies `HasRegularGaussianFlow d`. -/
theorem hasRegularGaussianFlow_gaussianShiftMeasure_one (d : ℕ)
    (m : EuclideanSpace ℝ (Fin d)) :
    HasRegularGaussianFlow d (gaussianShiftMeasure d m 1) :=
  hasRegularGaussianFlow_of_gaussianRelFisherInfo_ne_top <| by
    rw [gaussianRelFisherInfo_gaussianShiftMeasure_one]
    exact ENNReal.ofReal_ne_top

private lemma integral_exp_neg_two_mul (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-2 * s) = (1 - Real.exp (-2 * t)) / 2 := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ -(Real.exp (-2 * u) / 2)) (Real.exp (-2 * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) s := by
      simpa using (hasDerivAt_id' s).const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ -(Real.exp (-2 * u) / 2))
        (-((Real.exp (-2 * s) * -2) / 2)) s :=
      (((Real.hasDerivAt_exp (-2 * s)).comp s h1).div_const (2 : ℝ)).neg
    convert h2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp; ring

private lemma wassersteinEDist_ne_top_of_gaussianRelFisherInfo_ne_top {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hI : gaussianRelFisherInfo d ν ≠ ⊤) :
    TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d) ≠ ⊤ := by
  have hkl : InformationTheory.klDiv ν (stdGaussianMeasure d) ≠ ⊤ :=
    klDiv_ne_top_of_gaussianRelFisherInfo_ne_top hI
  have hT2 := _root_.InformationTheory.wassersteinEDist_two_sq_le_two_mul_klDiv_stdGaussian ν
  rw [← stdGaussianMeasure_eq_stdGaussian d] at hT2
  intro htop
  rw [htop] at hT2
  have hsq : (⊤ : ℝ≥0∞) ^ 2 = ⊤ := by simp
  rw [hsq, top_le_iff] at hT2
  exact ENNReal.mul_ne_top (by norm_num) hkl hT2

private lemma toReal_wassersteinEDist_sq_le_two_mul_klDiv {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hI : gaussianRelFisherInfo d ν ≠ ⊤) :
    (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d)).toReal ^ 2 ≤
      2 * (InformationTheory.klDiv ν (stdGaussianMeasure d)).toReal := by
  have hkl : InformationTheory.klDiv ν (stdGaussianMeasure d) ≠ ⊤ :=
    klDiv_ne_top_of_gaussianRelFisherInfo_ne_top hI
  have hT2 := _root_.InformationTheory.wassersteinEDist_two_sq_le_two_mul_klDiv_stdGaussian ν
  rw [← stdGaussianMeasure_eq_stdGaussian d] at hT2
  have hrhs_ne_top : 2 * InformationTheory.klDiv ν (stdGaussianMeasure d) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) hkl
  have hreal := ENNReal.toReal_mono hrhs_ne_top hT2
  rwa [ENNReal.toReal_pow, ENNReal.toReal_mul,
    show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hreal

/-- Integrated entropy-information bound along the Ornstein–Uhlenbeck flow (`main.tex` line 168):
combining de Bruijn's identity with exponential decay of Fisher information yields
`H(ν | γ) ≤ H(P_t^* ν | γ) + ((1 - e^{-2t}) / 2) I(ν | γ)` unconditionally for every probability
measure `ν` with finite Fisher information and `0 ≤ t`. -/
theorem toReal_klDiv_le_ouFlow_add_fisherInfo {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hI : gaussianRelFisherInfo d ν ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) :
    (InformationTheory.klDiv ν (stdGaussianMeasure d)).toReal ≤
      (InformationTheory.klDiv (ouFlow d t ν) (stdGaussianMeasure d)).toReal +
        ((1 - Real.exp (-2 * t)) / 2) * (gaussianRelFisherInfo d ν).toReal := by
  rw [deBruijn_ouFlow hI ht]
  gcongr
  have hcont : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (-2 * s) * (gaussianRelFisherInfo d ν).toReal) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hint := intervalIntegrable_gaussianRelFisherInfo_ouFlow ν hI le_rfl ht
  calc ∫ s in (0 : ℝ)..t, (gaussianRelFisherInfo d (ouFlow d s ν)).toReal
      ≤ ∫ s in (0 : ℝ)..t, Real.exp (-2 * s) * (gaussianRelFisherInfo d ν).toReal :=
        intervalIntegral.integral_mono_on ht hint hcont
          fun s hs ↦ gaussianRelFisherInfo_ouFlow_le hI hs.1
    _ = (∫ s in (0 : ℝ)..t, Real.exp (-2 * s)) * (gaussianRelFisherInfo d ν).toReal :=
        intervalIntegral.integral_mul_const _ _
    _ = ((1 - Real.exp (-2 * t)) / 2) * (gaussianRelFisherInfo d ν).toReal := by
        rw [integral_exp_neg_two_mul]

/-- Two-term upper bound on `H(ν | γ)` for every `t > 0` (`main.tex` line 168), unconditionally for
every probability measure `ν` with finite relative Fisher information. -/
theorem toReal_klDiv_le_ouFlow_family {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hI : gaussianRelFisherInfo d ν ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    (InformationTheory.klDiv ν (stdGaussianMeasure d)).toReal ≤
      (Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t)))) *
          (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d)).toReal ^ 2 +
        ((1 - Real.exp (-2 * t)) / 2) * (gaussianRelFisherInfo d ν).toReal := by
  have hW := wassersteinEDist_ne_top_of_gaussianRelFisherInfo_ne_top hI
  linarith [toReal_klDiv_le_ouFlow_add_fisherInfo hI ht.le, toReal_klDiv_ouFlow_le d ht hW]

/-- Gaussian logarithmic Sobolev inequality deduced from the Ornstein–Uhlenbeck semigroup bound
by sending `t → +∞` (`main.tex` lines 104 & 168): `H(ν | γ) ≤ (1 / 2) I(ν | γ)` unconditionally
whenever `gaussianRelFisherInfo d ν ≠ ⊤`. -/
theorem gaussian_log_sobolev_of_hwi {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hI : gaussianRelFisherInfo d ν ≠ ⊤) :
    (InformationTheory.klDiv ν (stdGaussianMeasure d)).toReal ≤
      (1 / 2) * (gaussianRelFisherInfo d ν).toReal := by
  set W := (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d)).toReal
  set I := (gaussianRelFisherInfo d ν).toReal
  have hexp_tend : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have htend : Tendsto (fun t : ℝ ↦
      (Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t)))) * W ^ 2 +
        ((1 - Real.exp (-2 * t)) / 2) * I) atTop (𝓝 ((1 / 2) * I)) := by
    have hlim : (0 / (2 * (1 - (0 : ℝ)))) * W ^ 2 + ((1 - 0) / 2) * I = (1 / 2) * I := by ring
    rw [← hlim]
    exact (((hexp_tend.div ((tendsto_const_nhds.sub hexp_tend).const_mul 2) (by norm_num)).mul_const
      (W ^ 2)).add (((tendsto_const_nhds.sub hexp_tend).div_const 2).mul_const I))
  refine ge_of_tendsto htend ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact toReal_klDiv_le_ouFlow_family hI ht

/-- Optimal two-regime upper bound from optimizing `main.tex` line 168 over `t > 0`:
`H(ν | γ) ≤ W_2 √I - (1 / 2) W_2²` whenever `W_2 ≤ √I`, and `H(ν | γ) ≤ (1 / 2) I` in general.
-/
theorem gaussian_hwi_inf_bound {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hI : gaussianRelFisherInfo d ν ≠ ⊤) :
    let H := (InformationTheory.klDiv ν (stdGaussianMeasure d)).toReal
    let W := (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d)).toReal
    let I := (gaussianRelFisherInfo d ν).toReal
    H ≤ if W ≤ Real.sqrt I then W * Real.sqrt I - (1 / 2) * W ^ 2 else (1 / 2) * I := by
  intro H W I
  have hW : TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d) ≠ ⊤ :=
    wassersteinEDist_ne_top_of_gaussianRelFisherInfo_ne_top hI
  have hLSI : H ≤ (1 / 2) * I := gaussian_log_sobolev_of_hwi hI
  split_ifs with hWI
  · have hW_nn : 0 ≤ W := ENNReal.toReal_nonneg
    have hI_nn : 0 ≤ I := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
    · have hW_edist0 : TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d) = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).1 hW0.symm).resolve_right hW
      have hν_eq : ν = stdGaussianMeasure d :=
        TauCeti.eq_of_wassersteinEDist_eq_zero (by norm_num) ν (stdGaussianMeasure d) hW_edist0
      simp [H, ← hW0, hν_eq, InformationTheory.klDiv_self]
    · rcases eq_or_lt_of_le hWI with hWI_eq | hWI_lt
      · have hI_eq : I = W ^ 2 := by rw [hWI_eq, Real.sq_sqrt hI_nn]
        have hLSI' : H ≤ (1 / 2) * W ^ 2 := by simpa [hI_eq] using hLSI
        have hrhs : W * Real.sqrt I - (1 / 2) * W ^ 2 = (1 / 2) * W ^ 2 := by
          rw [← hWI_eq]; ring
        linarith
      · have hsqrt_pos : 0 < Real.sqrt I := lt_trans hW_pos hWI_lt
        set r : ℝ := W / Real.sqrt I
        have hr_pos : 0 < r := div_pos hW_pos hsqrt_pos
        have hr_lt_one : r < 1 := (div_lt_one hsqrt_pos).mpr hWI_lt
        set t : ℝ := -Real.log (1 - r) / 2
        have ht_pos : 0 < t := by
          have hlog_neg : Real.log (1 - r) < 0 := Real.log_neg (by linarith) (by linarith)
          dsimp [t]; linarith
        have hexp : Real.exp (-2 * t) = 1 - r := by
          have h2t : -2 * t = Real.log (1 - r) := by dsimp [t]; ring
          rw [h2t, Real.exp_log (by linarith)]
        have hfam := toReal_klDiv_le_ouFlow_family hI ht_pos
        rw [hexp, sub_sub_cancel] at hfam
        have halg : ((1 - r) / (2 * r)) * W ^ 2 + (r / 2) * I =
            W * Real.sqrt I - (1 / 2) * W ^ 2 := by
          dsimp [r]
          field_simp [hsqrt_pos.ne']
          linarith [mul_self_sqrt hI_nn]
        linarith
  · exact hLSI

/-- Gaussian HWI inequality (Equation (2)) in the admissible regime
`W_2(ν, γ) ≤ √I(ν | γ)`: `H(ν | γ) ≤ W_2(ν, γ) √I(ν | γ) - (1 / 2) W_2(ν, γ)²`. -/
theorem gaussian_hwi_inequality_of_le_sqrt {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hI : gaussianRelFisherInfo d ν ≠ ⊤)
    (hWI : (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d)).toReal ≤
      Real.sqrt (gaussianRelFisherInfo d ν).toReal) :
    (InformationTheory.klDiv ν (stdGaussianMeasure d)).toReal ≤
      (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d)).toReal *
          Real.sqrt (gaussianRelFisherInfo d ν).toReal -
        (1 / 2) * (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d)).toReal ^ 2 := by
  have h := gaussian_hwi_inf_bound hI
  dsimp only at h
  split_ifs at h
  exact h

/-- **Gaussian HWI inequality** (Equation (2), `main.tex` line 131): unconditionally for every
probability measure `ν` on `EuclideanSpace ℝ (Fin d)` with finite relative Fisher information
`gaussianRelFisherInfo d ν ≠ ⊤`,
`H(ν | γ) ≤ W_2(ν, γ) √I(ν | γ) - (1 / 2) W_2(ν, γ)²`.
Proved by combining unconditional de Bruijn entropy production (`deBruijn_ouFlow`), Bakry–Émery
exponential decay of Fisher information (`gaussianRelFisherInfo_ouFlow_le`), the reverse
transport-entropy inequality along `ouFlow` (`toReal_klDiv_ouFlow_le`), and Talagrand's `T₂`
inequality (`InformationTheory.wassersteinEDist_two_sq_le_two_mul_klDiv_stdGaussian`). -/
theorem gaussian_hwi_inequality {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hI : gaussianRelFisherInfo d ν ≠ ⊤) :
    (InformationTheory.klDiv ν (stdGaussianMeasure d)).toReal ≤
      (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d)).toReal *
          Real.sqrt (gaussianRelFisherInfo d ν).toReal -
        (1 / 2) * (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d)).toReal ^ 2 := by
  have hLSI := gaussian_log_sobolev_of_hwi hI
  have hT2 := toReal_wassersteinEDist_sq_le_two_mul_klDiv hI
  have hWI : (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d)).toReal ≤
      Real.sqrt (gaussianRelFisherInfo d ν).toReal :=
    Real.le_sqrt_of_sq_le (by linarith)
  exact gaussian_hwi_inequality_of_le_sqrt hI hWI

/-- Gaussian logarithmic Sobolev inequality (`ℝ≥0∞` form, `main.tex` lines 104 & 168):
unconditionally for every probability measure `ν` on `EuclideanSpace ℝ (Fin d)` (without requiring
finite Fisher information), `H(ν | γ) ≤ (1 / 2) * I(ν | γ)`. -/
theorem gaussian_log_sobolev_ennreal {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] :
    InformationTheory.klDiv ν (stdGaussianMeasure d) ≤
      ENNReal.ofReal (1 / 2 : ℝ) * gaussianRelFisherInfo d ν := by
  by_cases hI : gaussianRelFisherInfo d ν = ⊤
  · rw [hI, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.2 (by positivity))]
    exact le_top
  · have hkl : InformationTheory.klDiv ν (stdGaussianMeasure d) ≠ ⊤ :=
      klDiv_ne_top_of_gaussianRelFisherInfo_ne_top hI
    rw [← ENNReal.ofReal_toReal hkl, ← ENNReal.ofReal_toReal hI,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (gaussian_log_sobolev_of_hwi hI)

/-- **Gaussian HWI inequality (`ℝ≥0∞` form, Equation (2), `main.tex` line 131)**:
unconditionally for every probability measure `ν` on `EuclideanSpace ℝ (Fin d)` (without requiring
finite Fisher information), `H(ν | γ) + (1 / 2) W_2(ν, γ)² ≤ W_2(ν, γ) * I(ν | γ)^(1/2)`. -/
theorem gaussian_hwi_inequality_ennreal {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] :
    InformationTheory.klDiv ν (stdGaussianMeasure d) +
        ENNReal.ofReal (1 / 2 : ℝ) * TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d) ^ 2 ≤
      TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d) *
        (gaussianRelFisherInfo d ν) ^ (1 / 2 : ℝ) := by
  by_cases hI : gaussianRelFisherInfo d ν = ⊤
  · have hW_ne_zero : TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d) ≠ 0 := by
      intro hW0
      have hν_eq : ν = stdGaussianMeasure d :=
        TauCeti.eq_of_wassersteinEDist_eq_zero (by norm_num) ν (stdGaussianMeasure d) hW0
      rw [hν_eq, gaussianRelFisherInfo_stdGaussianMeasure] at hI
      exact ENNReal.zero_ne_top hI
    rw [hI, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top hW_ne_zero]
    exact le_top
  · have hkl : InformationTheory.klDiv ν (stdGaussianMeasure d) ≠ ⊤ :=
      klDiv_ne_top_of_gaussianRelFisherInfo_ne_top hI
    have hW : TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d) ≠ ⊤ :=
      wassersteinEDist_ne_top_of_gaussianRelFisherInfo_ne_top hI
    have hreal := gaussian_hwi_inequality hI
    have hadd : (InformationTheory.klDiv ν (stdGaussianMeasure d)).toReal +
          (1 / 2 : ℝ) * (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d)).toReal ^ 2 ≤
        (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d)).toReal *
          Real.sqrt (gaussianRelFisherInfo d ν).toReal := by
      linarith
    have hrhs_eq : TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d) *
          (gaussianRelFisherInfo d ν) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal ((TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d)).toReal *
          Real.sqrt (gaussianRelFisherInfo d ν).toReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hW, ← ENNReal.ofReal_toReal hI]
      rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), ← Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    have hlhs_eq : InformationTheory.klDiv ν (stdGaussianMeasure d) +
          ENNReal.ofReal (1 / 2 : ℝ) * TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d) ^ 2 =
        ENNReal.ofReal ((InformationTheory.klDiv ν (stdGaussianMeasure d)).toReal +
          (1 / 2 : ℝ) * (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d)).toReal ^ 2) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hkl, ← ENNReal.ofReal_toReal hW]
      rw [← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
    rw [hlhs_eq, hrhs_eq]
    exact ENNReal.ofReal_le_ofReal hadd

/-- Joint non-vacuity and sharpness witness for `gaussian_hwi_inequality` on `d = 1`:
for `ν = 𝒩(1, 1)`, `gaussianRelFisherInfo 1 ν ≠ ⊤`, `H(ν | γ) = 1 / 2`, `I(ν | γ) = 1`,
`W_2(ν, γ) = 1`, and Equation (2) holds with equality `1 / 2 = 1 * √1 - (1 / 2) * 1²`. -/
theorem nonvacuity_gaussian_hwi :
    let m : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1
    let ν := gaussianShiftMeasure 1 m 1
    gaussianRelFisherInfo 1 ν ≠ ⊤ ∧
      (InformationTheory.klDiv ν (stdGaussianMeasure 1)).toReal = 1 / 2 ∧
      (gaussianRelFisherInfo 1 ν).toReal = 1 ∧
      (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure 1)).toReal = 1 ∧
      (InformationTheory.klDiv ν (stdGaussianMeasure 1)).toReal =
        (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure 1)).toReal *
            Real.sqrt (gaussianRelFisherInfo 1 ν).toReal -
          (1 / 2) * (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure 1)).toReal ^ 2 := by
  intro m ν
  have hm_norm : ‖m‖ = 1 := by simp [m, EuclideanSpace.norm_eq]
  have hI_ne : gaussianRelFisherInfo 1 ν ≠ ⊤ := by
    rw [gaussianRelFisherInfo_gaussianShiftMeasure_one]
    exact ENNReal.ofReal_ne_top
  have hH : (InformationTheory.klDiv ν (stdGaussianMeasure 1)).toReal = 1 / 2 := by
    rw [klDiv_gaussianShiftMeasure_one_stdGaussian, hm_norm]; norm_num
  have hI : (gaussianRelFisherInfo 1 ν).toReal = 1 := by
    rw [gaussianRelFisherInfo_gaussianShiftMeasure_one, hm_norm]; norm_num
  have hW : (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure 1)).toReal = 1 := by
    rw [wassersteinEDist_gaussianShiftMeasure_one_stdGaussian, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg _), hm_norm]
  refine ⟨hI_ne, hH, hI, hW, ?_⟩
  rw [hH, hI, hW]; norm_num

/-! ### Part 7: Section 2.2 Roadmap -/

/-- Abstract dissipation-plus-coupling scheme (`main.tex` Section 2.2):
if a Markov flow satisfies entropy dissipation `H ≤ H_t + ψ(t) I` and coupling transport control
`H_t ≤ φ(t) W` for every `t > 0`, then `H ≤ φ(t) W + ψ(t) I` for every `t > 0`. -/
theorem hwi_of_dissipation_and_coupling {H I W : ℝ} {H_t φ ψ : ℝ → ℝ}
    (hdiss : ∀ t > 0, H ≤ H_t t + ψ t * I)
    (hcoup : ∀ t > 0, H_t t ≤ φ t * W) :
    ∀ t > 0, H ≤ φ t * W + ψ t * I := by
  intro t ht
  linarith [hdiss t ht, hcoup t ht]

/-- Infimum form of the Section 2.2 roadmap: taking the infimum over `t > 0` yields
`H ≤ ⨅ t : Set.Ioi (0 : ℝ), (φ t * W + ψ t * I)`. -/
theorem hwi_le_ciInf_of_dissipation_and_coupling {H I W : ℝ} {H_t φ ψ : ℝ → ℝ}
    (hdiss : ∀ t > 0, H ≤ H_t t + ψ t * I)
    (hcoup : ∀ t > 0, H_t t ≤ φ t * W) :
    H ≤ ⨅ t : Set.Ioi (0 : ℝ), (φ t * W + ψ t * I) :=
  le_ciInf fun t ↦ hwi_of_dissipation_and_coupling hdiss hcoup t.1 t.2

/-- Instantiation of `hwi_of_dissipation_and_coupling` to the Ornstein–Uhlenbeck semigroup,
recovering `main.tex` line 168 unconditionally for every probability measure `ν` with
`gaussianRelFisherInfo d ν ≠ ⊤`. -/
theorem gaussian_hwi_from_roadmap {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hI : gaussianRelFisherInfo d ν ≠ ⊤) :
    ∀ t > 0,
      (InformationTheory.klDiv ν (stdGaussianMeasure d)).toReal ≤
        (Real.exp (-2 * t) / (2 * (1 - Real.exp (-2 * t)))) *
            (TauCeti.wassersteinEDist 2 ν (stdGaussianMeasure d)).toReal ^ 2 +
          ((1 - Real.exp (-2 * t)) / 2) * (gaussianRelFisherInfo d ν).toReal :=
  hwi_of_dissipation_and_coupling
    (fun _ ht ↦ toReal_klDiv_le_ouFlow_add_fisherInfo hI ht.le)
    (fun _ ht ↦ toReal_klDiv_ouFlow_le d ht
      (wassersteinEDist_ne_top_of_gaussianRelFisherInfo_ne_top hI))

end Papers.arxiv_2312_01368
