module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Miller, Alexander K. Y. Tam, Robert
   Marangell, Martin Wechselberger, Bronwyn H. Bradshaw-Hajek, "Analytic shock-fronted solutions
   to a reaction-diffusion equation with negative diffusivity", arXiv:2309.00204 (v1),
   https://arxiv.org/abs/2309.00204. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.WeylSpectrum
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2309_00204.AsymptoticODE
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sturm--Liouville Reality, Energy Integral, Remarks, and Non-Vacuity

Sturm--Liouville reality of eigenvalues in `Ω`, the split-domain energy integral identity and
negativity of real eigenvalues in `Ω`, Remarks 1 and 2 (`R'(1) < 0` and exclusion of the
translation mode `ū'` from `L²₀((-∞, 0))`), and the joint non-vacuity certificate at
`(a, b) = (1/5, 2/5)` from Section 2.4.2 (`th:stability`, Figure 8) of Miller, Tam, Marangell,
Wechselberger, and Bradshaw-Hajek (`arXiv:2309.00204v1`). All results use standard Lean axioms.

## Main declarations

* `sturm_liouville_eigenvalue_identity`, `eigenvalue_omegaRegion_im_eq_zero`.
* `shockEnergyRemainder`, `shockEnergyRemainder_def`, `shockEnergyRemainder_nonpos`,
  `energy_integral_identity`, `eigenvalue_omegaRegion_re_neg`.
* `quadRDeriv_one_neg_of_stability_cond`, `add_lt_one_of_stability_cond`,
  `shockRight_lt_one_of_stability_cond`, `twProfileDeriv_at_zero_ne_zero`,
  `twProfileDeriv_solves_lin_ode`.
* `shockLeft_oneFifth_twoFifths_pos`, `shockRight_oneFifth_twoFifths_lt_one`,
  `stability_cond_oneFifth_twoFifths`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2309_00204

/-! ### Private Measure-Theoretic and Analytic Helpers -/

private theorem aestronglyMeasurable_of_shock_split {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {z_s : ℝ} (hzs : z_s < 0)
    (h1 : ContinuousOn g (Iio z_s)) (h2 : ContinuousOn g (Ioc z_s 0)) :
    AEStronglyMeasurable g (volume.restrict (Iio (0 : ℝ))) := by
  have hae_set : (Iio z_s ∪ Ioc z_s 0 : Set ℝ) =ᵐ[volume] Iio (0 : ℝ) := by
    rw [ae_eq_set]
    have h1sub : (Iio z_s ∪ Ioc z_s 0) \ Iio (0 : ℝ) ⊆ {(0 : ℝ)} := by
      rintro z ⟨hz_u, hz_n⟩
      rw [mem_singleton_iff]
      rcases hz_u with hlt | ⟨_, hle⟩
      · exact (hz_n (hlt.trans hzs)).elim
      · exact le_antisymm hle (not_lt.mp hz_n)
    have h2sub : Iio (0 : ℝ) \ (Iio z_s ∪ Ioc z_s 0) ⊆ {z_s} := by
      rintro z ⟨hz0, hzn⟩
      rw [mem_singleton_iff]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hzn (Or.inl hlt)
      · exact hzn (Or.inr ⟨hgt, hz0.le⟩)
    exact ⟨measure_mono_null h1sub (measure_singleton 0),
      measure_mono_null h2sub (measure_singleton z_s)⟩
  rw [← Measure.restrict_congr_set hae_set]
  exact aestronglyMeasurable_union_iff.mpr
    ⟨h1.aestronglyMeasurable measurableSet_Iio, h2.aestronglyMeasurable measurableSet_Ioc⟩

private theorem setIntegral_pos_of_exists_pos_continuousAt {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Iio (0 : ℝ)) volume)
    (hg_nn : ∀ z < 0, 0 ≤ g z) {z₀ : ℝ} (hz₀ : z₀ < 0)
    (hcont : ContinuousAt g z₀) (hpos : 0 < g z₀) :
    0 < ∫ z in Iio (0 : ℝ), g z := by
  have hmem : Iio (0 : ℝ) ∩ {z | g z₀ / 2 < g z} ∈ 𝓝 z₀ :=
    inter_mem (Iio_mem_nhds hz₀) (hcont.preimage_mem_nhds (Ioi_mem_nhds (by linarith)))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  set s : Set ℝ := Ioo (z₀ - δ / 2) (z₀ + δ / 2)
  have hs_sub_ball : s ⊆ Metric.ball z₀ δ := fun z hz ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hs_sub : s ⊆ Iio (0 : ℝ) := fun z hz ↦ (hball (hs_sub_ball hz)).1
  have hs_low : ∀ z ∈ s, g z₀ / 2 ≤ g z := fun z hz ↦ (hball (hs_sub_ball hz)).2.le
  have hs_fin : volume s < ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ g z₀ / 2) s volume :=
    integrableOn_const hs_fin.ne
  have h1 : ∫ _ in s, (g z₀ / 2 : ℝ) ≤ ∫ z in s, g z :=
    setIntegral_mono_on hconst_int (hg_int.mono_set hs_sub) measurableSet_Ioo hs_low
  have h2 : ∫ z in s, g z ≤ ∫ z in Iio (0 : ℝ), g z :=
    setIntegral_mono_set hg_int
      (ae_restrict_of_forall_mem measurableSet_Iio fun z hz ↦ hg_nn z hz)
      (Eventually.of_forall hs_sub)
  have hconst_val : ∫ _ in s, (g z₀ / 2 : ℝ) = δ * (g z₀ / 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hpos_low : 0 < δ * (g z₀ / 2) := mul_pos hδ (by linarith)
  linarith

private theorem exists_ne_zero_of_lp_ne_zero {f : Lp ℂ 2 (volume.restrict (Iio (0 : ℝ)))}
    (hf0 : f ≠ 0) {p : ℝ → ℂ} (hae : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))] p) :
    ∃ z₀ < 0, p z₀ ≠ 0 := by
  by_contra h
  push Not at h
  apply hf0
  have hp0 : p =ᵐ[volume.restrict (Iio (0 : ℝ))] (0 : ℝ → ℂ) :=
    ae_restrict_of_forall_mem measurableSet_Iio fun z hz ↦ h z hz
  exact Lp.ext (hae.trans (hp0.trans (Lp.coeFn_zero ℂ 2 (volume.restrict (Iio (0 : ℝ)))).symm))

private theorem integrableOn_exp_Iio {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (c * z)) (Iio (0 : ℝ)) volume :=
  (integrableOn_exp_mul_Iic hc (0 : ℝ)).mono_set Iio_subset_Iic_self

private theorem intervalIntegrable_of_integrableOn_Iic {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : IntegrableOn g (Iic (0 : ℝ)) volume) {x y : ℝ}
    (hxy : x ≤ y) (hy : y ≤ 0) :
    IntervalIntegrable g volume x y :=
  ⟨hg.mono_set fun _ ht ↦ ht.2.trans hy,
    by rw [Ioc_eq_empty (not_lt.mpr hxy)]; exact integrableOn_empty⟩

private theorem bounded_twDiffSecondDeriv_Iic {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    ∃ C : ℝ, ∀ z ≤ 0, |twDiffSecondDeriv a b k (twProfile a b k z)| ≤ C := by
  have hcont : ContinuousOn (twDiffSecondDeriv a b k)
      (Icc (0 : ℝ) (shockLeft a b) ∪ Icc (shockRight a b) 1) := by
    intro u hu
    have hpos : (0 : ℝ) < (b - a) ^ 2 / 2 := by positivity
    have hDu : quadD a b u ≠ 0 := hu.elim
      (fun hl ↦ (hpos.trans_le (quadD_ge_on_shock_domain (Or.inl hl.2))).ne')
      (fun hr ↦ (hpos.trans_le (quadD_ge_on_shock_domain (Or.inr hr.1))).ne')
    have hfun : twDiffSecondDeriv a b k =
        fun v ↦ k ^ 2 * quadPhi a b v *
          (2 * quadD a b v * quadPhi a b v + (2 * v - (a + b)) * quadD a b v ^ 2 -
            (2 * v - (a + b)) ^ 2 * quadPhi a b v) /
          quadD a b v ^ 3 := by
      ext v; rw [twDiffSecondDeriv_def, quadDDeriv_def]
    have hD := continuous_quadD a b
    have hPhi := continuous_quadPhi a b
    rw [hfun]
    exact ((by fun_prop : Continuous _).continuousAt.div
      (hD.pow 3).continuousAt (pow_ne_zero 3 hDu)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.union isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨C, fun z hz ↦ ?_⟩
  simpa [Real.norm_eq_abs] using hC _ (twProfile_mem_shock_domain hab hul hur hk hz)

private theorem bounded_quadRDeriv_Iic {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    ∃ C : ℝ, ∀ z ≤ 0, |quadRDeriv a b k (twProfile a b k z)| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := bounded_twCoeffA0_Iic hab hul hur hk
  obtain ⟨C₂, hC₂⟩ := bounded_twDiffSecondDeriv_Iic hab hul hur hk
  refine ⟨C₀ + C₂, fun z hz ↦ ?_⟩
  have heq : quadRDeriv a b k (twProfile a b k z) =
      twCoeffA0 a b k z - twDiffSecondDeriv a b k (twProfile a b k z) := by
    rw [twCoeffA0_def]; ring
  rw [heq]
  linarith [abs_sub (twCoeffA0 a b k z) (twDiffSecondDeriv a b k (twProfile a b k z)),
    hC₀ z hz, hC₂ z hz]

private theorem bounded_twDiffFirstDeriv_Iic {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    ∃ C : ℝ, ∀ z ≤ 0, |twDiffFirstDeriv a b k (twProfile a b k z)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := bounded_twCoeffA1_Iic hab hul hur hk
  refine ⟨(C₁ + |twSpeed a b k|) / 2, fun z hz ↦ ?_⟩
  have heq : twDiffFirstDeriv a b k (twProfile a b k z) =
      (twCoeffA1 a b k z - twSpeed a b k) / 2 := by
    rw [twCoeffA1_def]; ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_sub (twCoeffA1 a b k z) (twSpeed a b k), hC₁ z hz]

/-! ### Part 1: Sturm--Liouville Reality of Eigenvalues in `Ω` -/

/-- Weighted Sturm--Liouville integral identity for any `L²` eigenfunction of `twLinOp` at
`λ ∈ Ω`: `λ ∫ S₃ |p|² = ∫ S₂ |p|² - ∫ S₁ |p'|²`, with all three weighted integrals converging. -/
theorem sturm_liouville_eigenvalue_identity {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    {lam : ℂ} (hlam : lam ∈ omegaRegion a b k)
    {f : Lp ℂ 2 (volume.restrict (Iio (0 : ℝ)))}
    (hf : f ∈ (twLinOp a b k hab hul hur hk).domain)
    {p p₁ p₂ : ℝ → ℂ} (hae : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))] p)
    (hrep : IsH2ZeroRep p p₁ p₂)
    (heig : twLinOp a b k hab hul hur hk ⟨f, hf⟩ = lam • f) :
    IntegrableOn (fun z ↦ slWeightS3 a b k z * ‖p z‖ ^ 2) (Iio (0 : ℝ)) volume ∧
    IntegrableOn (fun z ↦ slWeightS1 a b k z * ‖p₁ z‖ ^ 2) (Iio (0 : ℝ)) volume ∧
    IntegrableOn (fun z ↦ slWeightS2 a b k z * ‖p z‖ ^ 2) (Iio (0 : ℝ)) volume ∧
    lam * ((∫ z in Iio (0 : ℝ), slWeightS3 a b k z * ‖p z‖ ^ 2 : ℝ) : ℂ) =
      ((∫ z in Iio (0 : ℝ), slWeightS2 a b k z * ‖p z‖ ^ 2 : ℝ) : ℂ) -
        ((∫ z in Iio (0 : ℝ), slWeightS1 a b k z * ‖p₁ z‖ ^ 2 : ℝ) : ℂ) := by
  have ha0 : 0 < a := hul.trans (shockLeft_lt_left hab)
  have hb1 : b < 1 := (right_lt_shockRight hab).trans hur
  have hzs : twShockPos a b k < 0 := twShockPos_neg hab hul hur hk
  have hode := isPiecewiseOdeSol_of_eigenfunction hab hul hur hk hf hae hrep heig
  obtain ⟨_, _, hδ⟩ := charRoot_re_of_mem_omegaRegion ha0 hab hb1 hk hlam
  set r : ℝ := (charRootPlus a b k lam).re
  set α : ℝ := k * quadD a b 0 / quadD a b 1
  set δ : ℝ := 2 * r - α
  obtain ⟨Cp, hCp, hp_exp⟩ :=
    eigenfunction_omegaRegion_exp_decay hab hul hur hk hlam hf hae hrep heig
  obtain ⟨_, c₂, _, hc₂, hS1_asymp⟩ := slWeightS1_asymp hab hul hur hk
  obtain ⟨_, d₂, _, hd₂, hS3_asymp⟩ := slWeightS3_asymp hab hul hur hk
  obtain ⟨M₀, hM₀⟩ := bounded_twCoeffA0_Iic hab hul hur hk
  set M₀' : ℝ := max M₀ 0
  have hM₀'_nn : 0 ≤ M₀' := le_max_right M₀ 0
  have hexp_mul : ∀ z : ℝ, Real.exp (-α * z) * Real.exp (r * z) ^ 2 = Real.exp (δ * z) :=
    fun z ↦ by rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [δ]; ring
  have hS2_eq : ∀ z : ℝ, slWeightS2 a b k z = slWeightS3 a b k z * twCoeffA0 a b k z := fun z ↦ by
    rw [slWeightS2_def, slWeightS3_def, twCoeffA0_def]; ring
  have hI3 : IntegrableOn (fun z ↦ slWeightS3 a b k z * ‖p z‖ ^ 2) (Iio (0 : ℝ)) volume := by
    refine ((integrableOn_exp_Iio hδ).const_mul (d₂ * Cp ^ 2)).mono' ?_ ?_
    · exact ((continuousOn_slWeightS3_Iic hab hul hur hk).mul
        (hrep.continuousOn_val.norm.pow 2)).mono Iio_subset_Iic_self
        |>.aestronglyMeasurable measurableSet_Iio
    · refine ae_restrict_of_forall_mem measurableSet_Iio fun z hz ↦ ?_
      have hS3_pos := slWeightS3_pos hab k z
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hS3_pos.le (sq_nonneg _))]
      calc slWeightS3 a b k z * ‖p z‖ ^ 2
          ≤ (d₂ * Real.exp (-α * z)) * (Cp * Real.exp (r * z)) ^ 2 :=
            mul_le_mul (hS3_asymp z hz.le).2
              (pow_le_pow_left₀ (norm_nonneg _) (hp_exp z hz.le).1 2)
              (sq_nonneg _) (by positivity)
        _ = (d₂ * Cp ^ 2) * Real.exp (δ * z) := by
            rw [mul_pow, ← hexp_mul z]; ring
  have hI1 : IntegrableOn (fun z ↦ slWeightS1 a b k z * ‖p₁ z‖ ^ 2) (Iio (0 : ℝ)) volume := by
    refine ((integrableOn_exp_Iio hδ).const_mul (c₂ * Cp ^ 2)).mono' ?_ ?_
    · exact ((continuousOn_slWeightS1_Iic hab hul hur hk).mul
        (hrep.continuousOn_deriv.norm.pow 2)).mono Iio_subset_Iic_self
        |>.aestronglyMeasurable measurableSet_Iio
    · refine ae_restrict_of_forall_mem measurableSet_Iio fun z hz ↦ ?_
      have hS1_pos := slWeightS1_pos hab k z
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hS1_pos.le (sq_nonneg _))]
      calc slWeightS1 a b k z * ‖p₁ z‖ ^ 2
          ≤ (c₂ * Real.exp (-α * z)) * (Cp * Real.exp (r * z)) ^ 2 :=
            mul_le_mul (hS1_asymp z hz.le).2
              (pow_le_pow_left₀ (norm_nonneg _) (hp_exp z hz.le).2 2)
              (sq_nonneg _) (by positivity)
        _ = (c₂ * Cp ^ 2) * Real.exp (δ * z) := by
            rw [mul_pow, ← hexp_mul z]; ring
  have hI2 : IntegrableOn (fun z ↦ slWeightS2 a b k z * ‖p z‖ ^ 2) (Iio (0 : ℝ)) volume := by
    refine ((integrableOn_exp_Iio hδ).const_mul (d₂ * M₀' * Cp ^ 2)).mono' ?_ ?_
    · have ha0_Iio : ContinuousOn (twCoeffA0 a b k) (Iio (twShockPos a b k)) := by
        have hfun : twCoeffA0 a b k = fun z ↦
            twDiffSecondDeriv a b k (twProfile a b k z) +
              quadRDeriv a b k (twProfile a b k z) := by
          ext z; exact twCoeffA0_def a b k z
        rw [hfun]
        exact (continuousOn_twDiffSecondDeriv_comp_twProfile_Iio hab hul hur hk).add
          (continuousOn_quadRDeriv_comp_twProfile_Iio hab hul hur hk)
      have ha0_Ioc : ContinuousOn (twCoeffA0 a b k) (Ioc (twShockPos a b k) 0) := by
        have hfun : twCoeffA0 a b k = fun z ↦
            twDiffSecondDeriv a b k (twProfile a b k z) +
              quadRDeriv a b k (twProfile a b k z) := by
          ext z; exact twCoeffA0_def a b k z
        rw [hfun]
        exact (continuousOn_twDiffSecondDeriv_comp_twProfile_Ioc hab hul hur hk).add
          (continuousOn_quadRDeriv_comp_twProfile_Ioc hab hul hur hk)
      have hS2_fun : (fun z ↦ slWeightS2 a b k z * ‖p z‖ ^ 2) =
          fun z ↦ slWeightS3 a b k z * twCoeffA0 a b k z * ‖p z‖ ^ 2 := by
        ext z; rw [hS2_eq]
      rw [hS2_fun]
      refine aestronglyMeasurable_of_shock_split hzs ?_ ?_
      · exact (((continuousOn_slWeightS3_Iic hab hul hur hk).mono
            (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr hzs.le))).mul ha0_Iio).mul
          ((hrep.continuousOn_val.norm.pow 2).mono
            (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr hzs.le)))
      · exact (((continuousOn_slWeightS3_Iic hab hul hur hk).mono Ioc_subset_Iic_self).mul
            ha0_Ioc).mul ((hrep.continuousOn_val.norm.pow 2).mono Ioc_subset_Iic_self)
    · refine ae_restrict_of_forall_mem measurableSet_Iio fun z hz ↦ ?_
      have hS3_pos := slWeightS3_pos hab k z
      rw [hS2_eq, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hS3_pos,
        abs_of_nonneg (sq_nonneg ‖p z‖)]
      have ha0_le : |twCoeffA0 a b k z| ≤ M₀' := (hM₀ z hz.le).trans (le_max_left M₀ 0)
      calc slWeightS3 a b k z * |twCoeffA0 a b k z| * ‖p z‖ ^ 2
          ≤ (d₂ * Real.exp (-α * z)) * M₀' * (Cp * Real.exp (r * z)) ^ 2 := by
            refine mul_le_mul (mul_le_mul (hS3_asymp z hz.le).2 ha0_le (abs_nonneg _)
              (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) (hp_exp z hz.le).1 2)
              (sq_nonneg _) (by positivity)
        _ = (d₂ * M₀' * Cp ^ 2) * Real.exp (δ * z) := by
            rw [mul_pow, ← hexp_mul z]; ring
  refine ⟨hI3, hI1, hI2, ?_⟩
  have hrep' := (isH2ZeroRep_def p p₁ p₂).mp hrep
  have hode' := (isPiecewiseOdeSol_def a b k lam p p₁).mp hode
  let F : ℝ → ℂ := fun z ↦ (slWeightS1 a b k z : ℂ) * p₁ z * starRingEnd ℂ (p z)
  let g : ℝ → ℂ := fun z ↦
    lam * ((slWeightS3 a b k z * ‖p z‖ ^ 2 : ℝ) : ℂ) -
      ((slWeightS2 a b k z * ‖p z‖ ^ 2 : ℝ) : ℂ) +
      ((slWeightS1 a b k z * ‖p₁ z‖ ^ 2 : ℝ) : ℂ)
  have hF_cont : ContinuousOn F (Iic (0 : ℝ)) :=
    ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_slWeightS1_Iic hab hul hur hk)).mul
      hrep.continuousOn_deriv).mul
      (Complex.continuous_conj.comp_continuousOn hrep.continuousOn_val)
  have hF_zero : F 0 = 0 := by simp [F, hrep'.2.2.2.1]
  have hF_atBot : Tendsto F atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hexp_zero : Tendsto (fun z : ℝ ↦ (c₂ * Cp ^ 2) * Real.exp (δ * z)) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hδ tendsto_id)).const_mul
        (c₂ * Cp ^ 2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_zero
    filter_upwards [eventually_le_atBot (0 : ℝ)] with z hz
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (slWeightS1_pos hab k z), Complex.norm_conj]
    calc slWeightS1 a b k z * ‖p₁ z‖ * ‖p z‖
        ≤ (c₂ * Real.exp (-α * z)) * (Cp * Real.exp (r * z)) * (Cp * Real.exp (r * z)) :=
          mul_le_mul
            (mul_le_mul (hS1_asymp z hz).2 (hp_exp z hz).2 (norm_nonneg _) (by positivity))
            (hp_exp z hz).1 (norm_nonneg _) (by positivity)
      _ = (c₂ * Cp ^ 2) * Real.exp (δ * z) := by
          have hsq : Real.exp (r * z) * Real.exp (r * z) = Real.exp (r * z) ^ 2 := (sq _).symm
          calc (c₂ * Real.exp (-α * z)) * (Cp * Real.exp (r * z)) * (Cp * Real.exp (r * z))
              = (c₂ * Cp ^ 2) * (Real.exp (-α * z) * (Real.exp (r * z) * Real.exp (r * z))) := by
                ring
            _ = (c₂ * Cp ^ 2) * Real.exp (δ * z) := by rw [hsq, hexp_mul z]
  have hF_deriv : ∀ z < 0, z ≠ twShockPos a b k → HasDerivAt F (g z) z := by
    intro z hz0 hzne
    set rhs : ℝ → ℂ := fun s ↦
      (lam * p s - (twCoeffA1 a b k s : ℂ) * p₁ s - (twCoeffA0 a b k s : ℂ) * p s) /
        (twCoeffA2 a b k s : ℂ)
    have hp₁_der : HasDerivAt p₁ (rhs z) z := by
      rcases lt_or_gt_of_ne hzne with hlt | hgt
      · exact hode'.2.2.2.1 z hlt
      · exact hode'.2.2.2.2 z ⟨hgt, hz0⟩
    have hS1p₁ := sturm_liouville_identity (p := p) hab hul hur hk hzne hp₁_der
    have hlin : twLinExpr a b k p p₁ rhs z = lam * p z := by
      have hDz : (twCoeffA2 a b k z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (by rw [twCoeffA2_def]; exact (quadD_twProfile_pos hab k z).ne')
      rw [twLinExpr_def]; dsimp only [rhs]; field_simp [hDz]; ring
    have hconj : HasDerivAt (fun s ↦ starRingEnd ℂ (p s)) (starRingEnd ℂ (p₁ z)) z :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt z (hode'.2.2.1 z hz0)
    refine (hS1p₁.mul hconj).congr_deriv ?_
    rw [hlin]
    have hp_sq : p z * starRingEnd ℂ (p z) = ((‖p z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hp₁_sq : p₁ z * starRingEnd ℂ (p₁ z) = ((‖p₁ z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    dsimp only [g]
    push_cast at hp_sq hp₁_sq ⊢
    linear_combination ((slWeightS3 a b k z : ℂ) * lam - (slWeightS2 a b k z : ℂ)) * hp_sq +
      (slWeightS1 a b k z : ℂ) * hp₁_sq
  have hsub_int : IntegrableOn (fun z ↦ lam * ((slWeightS3 a b k z * ‖p z‖ ^ 2 : ℝ) : ℂ) -
      ((slWeightS2 a b k z * ‖p z‖ ^ 2 : ℝ) : ℂ)) (Iio (0 : ℝ)) volume :=
    (hI3.ofReal.const_mul lam).sub hI2.ofReal
  have hg_Iio : IntegrableOn g (Iio (0 : ℝ)) volume :=
    hsub_int.add hI1.ofReal
  have hg_Iic : IntegrableOn g (Iic (0 : ℝ)) volume :=
    hg_Iio.congr_set_ae Iio_ae_eq_Iic.symm
  have hftc_M : ∀ M < twShockPos a b k, ∫ z in M..(0 : ℝ), g z = -F M := by
    intro M hM
    have h1 : ∫ z in M..twShockPos a b k, g z = F (twShockPos a b k) - F M :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hM.le
        (hF_cont.mono fun _ ht ↦ ht.2.trans hzs.le)
        (fun z hz ↦ hF_deriv z (hz.2.trans hzs) hz.2.ne)
        (intervalIntegrable_of_integrableOn_Iic hg_Iic hM.le hzs.le)
    have h2 : ∫ z in twShockPos a b k..(0 : ℝ), g z = F 0 - F (twShockPos a b k) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hzs.le
        (hF_cont.mono fun _ ht ↦ ht.2)
        (fun z hz ↦ hF_deriv z hz.2 hz.1.ne')
        (intervalIntegrable_of_integrableOn_Iic hg_Iic hzs.le le_rfl)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_Iic hg_Iic hM.le hzs.le)
      (intervalIntegrable_of_integrableOn_Iic hg_Iic hzs.le le_rfl)
    rw [← hadd, h1, h2, hF_zero]; ring
  have htend_int : Tendsto (fun M ↦ ∫ z in M..(0 : ℝ), g z) atBot (𝓝 (∫ z in Iic (0 : ℝ), g z)) :=
    intervalIntegral_tendsto_integral_Iic (0 : ℝ) hg_Iic tendsto_id
  have htend_neg : Tendsto (fun M ↦ ∫ z in M..(0 : ℝ), g z) atBot (𝓝 0) := by
    refine (by simpa using hF_atBot.neg : Tendsto (fun M ↦ -F M) atBot (𝓝 0)).congr' ?_
    filter_upwards [eventually_lt_atBot (twShockPos a b k)] with M hM
    exact (hftc_M M hM).symm
  have hzero_Iio : ∫ z in Iio (0 : ℝ), g z = 0 := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic]
    exact tendsto_nhds_unique htend_int htend_neg
  have hsplit : ∫ z in Iio (0 : ℝ), g z =
      lam * ((∫ z in Iio (0 : ℝ), slWeightS3 a b k z * ‖p z‖ ^ 2 : ℝ) : ℂ) -
        ((∫ z in Iio (0 : ℝ), slWeightS2 a b k z * ‖p z‖ ^ 2 : ℝ) : ℂ) +
        ((∫ z in Iio (0 : ℝ), slWeightS1 a b k z * ‖p₁ z‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [g]
    have h1 := integral_add hsub_int hI1.ofReal
    have h2 := integral_sub (hI3.ofReal.const_mul lam) hI2.ofReal
    rw [integral_const_mul, integral_ofReal, integral_ofReal] at h2
    rw [integral_ofReal] at h1
    exact h1.trans (congrArg (· + _) h2)
  linear_combination hsplit.symm.trans hzero_Iio

/-- Every eigenvalue `λ ∈ Ω` of the linearised operator `twLinOp` is purely real (`Im(λ) = 0`). -/
theorem eigenvalue_omegaRegion_im_eq_zero {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    {lam : ℂ} (hlam : lam ∈ omegaRegion a b k)
    (heig : lam ∈ (twLinOp a b k hab hul hur hk).pointSpectrum) :
    lam.im = 0 := by
  obtain ⟨⟨f, hf⟩, hf0, heig_eq⟩ := LinearPMap.mem_pointSpectrum_iff.mp heig
  obtain ⟨p, p₁, p₂, hae, hrep⟩ := (mem_twLinOp_domain_iff hab hul hur hk f).mp hf
  obtain ⟨hI3, _, _, hid⟩ :=
    sturm_liouville_eigenvalue_identity hab hul hur hk hlam hf hae hrep heig_eq
  have him : lam.im * ∫ z in Iio (0 : ℝ), slWeightS3 a b k z * ‖p z‖ ^ 2 = 0 := by
    have h := congrArg Complex.im hid
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.sub_im, sub_self] at h
    exact h
  obtain ⟨z₀, hz₀, hpz₀⟩ := exists_ne_zero_of_lp_ne_zero hf0 hae
  have hI3_pos : 0 < ∫ z in Iio (0 : ℝ), slWeightS3 a b k z * ‖p z‖ ^ 2 := by
    refine setIntegral_pos_of_exists_pos_continuousAt hI3
      (fun z _ ↦ mul_nonneg (slWeightS3_pos hab k z).le (sq_nonneg _)) hz₀ ?_ ?_
    · exact (((continuousOn_slWeightS3_Iic hab hul hur hk).mul
        (hrep.continuousOn_val.norm.pow 2)).continuousAt (Iic_mem_nhds hz₀))
    · exact mul_pos (slWeightS3_pos hab k z₀) (sq_pos_of_pos (norm_pos_iff.mpr hpz₀))
  exact (mul_eq_zero.mp him).resolve_right hI3_pos.ne'

/-! ### Part 2: Energy Integral Identity and Negativity of Real Eigenvalues in `Ω` -/

/-- Shock-interface remainder `S` appearing after split-domain integration by parts in the energy
integral identity: `(1/2) (D(ū)_z(z_s⁻) - D(ū)_z(z_s⁺)) q(z_s)²`. -/
def shockEnergyRemainder (a b k : ℝ) (q : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (twDiffFirstDeriv a b k (shockRight a b) -
    twDiffFirstDeriv a b k (shockLeft a b)) * q (twShockPos a b k) ^ 2

theorem shockEnergyRemainder_def (a b k : ℝ) (q : ℝ → ℝ) :
    shockEnergyRemainder a b k q =
      (1 / 2 : ℝ) * (twDiffFirstDeriv a b k (shockRight a b) -
        twDiffFirstDeriv a b k (shockLeft a b)) * q (twShockPos a b k) ^ 2 := by
  rfl

/-- The shock-interface energy remainder is nonpositive since `D(ū)_z(u_r) < 0 < D(ū)_z(u_l)`. -/
theorem shockEnergyRemainder_nonpos {a b k : ℝ} (hab : a < b) (hur : shockRight a b < 1)
    (hk : 0 < k) (q : ℝ → ℝ) :
    shockEnergyRemainder a b k q ≤ 0 := by
  rw [shockEnergyRemainder_def]
  have hR := twDiffFirstDeriv_shockRight_neg hab hur hk
  have hL := twDiffFirstDeriv_shockLeft_pos hab hur hk
  nlinarith [sq_nonneg (q (twShockPos a b k))]

/-- Split-domain energy integral identity for a real `C¹` piecewise eigenfunction `(q, q₁)` on
`(-∞, 0]` with real eigenvalue `μ`:
`μ ∫ q² = ∫ ((1/2) D(ū)_{zz} + R'(ū)) q² - ∫ D(ū) q₁² + shockEnergyRemainder a b k q`. -/
theorem energy_integral_identity {a b k μ : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    {q q₁ : ℝ → ℝ}
    (hcont_q : ContinuousOn q (Iic (0 : ℝ)))
    (hcont_q₁ : ContinuousOn q₁ (Iic (0 : ℝ)))
    (hq0 : q 0 = 0)
    (htend_q : Tendsto q atBot (𝓝 0))
    (htend_q₁ : Tendsto q₁ atBot (𝓝 0))
    (hq_int : IntegrableOn (fun z ↦ q z ^ 2) (Iio (0 : ℝ)) volume)
    (hq₁_int : IntegrableOn (fun z ↦ q₁ z ^ 2) (Iio (0 : ℝ)) volume)
    (hder_q : ∀ z < 0, HasDerivAt q (q₁ z) z)
    (hder_q₁ : ∀ z < 0, z ≠ twShockPos a b k → HasDerivAt q₁
      ((μ * q z - twCoeffA1 a b k z * q₁ z - twCoeffA0 a b k z * q z) /
        twCoeffA2 a b k z) z) :
    IntegrableOn (fun z ↦ ((1 / 2 : ℝ) * twDiffSecondDeriv a b k (twProfile a b k z) +
        quadRDeriv a b k (twProfile a b k z)) * q z ^ 2) (Iio (0 : ℝ)) volume ∧
    IntegrableOn (fun z ↦ quadD a b (twProfile a b k z) * q₁ z ^ 2) (Iio (0 : ℝ)) volume ∧
    μ * ∫ z in Iio (0 : ℝ), q z ^ 2 =
      (∫ z in Iio (0 : ℝ), ((1 / 2 : ℝ) * twDiffSecondDeriv a b k (twProfile a b k z) +
        quadRDeriv a b k (twProfile a b k z)) * q z ^ 2) -
      (∫ z in Iio (0 : ℝ), quadD a b (twProfile a b k z) * q₁ z ^ 2) +
      shockEnergyRemainder a b k q := by
  have hzs : twShockPos a b k < 0 := twShockPos_neg hab hul hur hk
  obtain ⟨C_D, hC_D⟩ := bounded_twCoeffA2_Iic hab hul hur hk
  obtain ⟨C_D1, hC_D1⟩ := bounded_twDiffFirstDeriv_Iic hab hul hur hk
  obtain ⟨C_D2, hC_D2⟩ := bounded_twDiffSecondDeriv_Iic hab hul hur hk
  obtain ⟨C_R, hC_R⟩ := bounded_quadRDeriv_Iic hab hul hur hk
  set K_pot : ℝ := max ((1 / 2 : ℝ) * C_D2 + C_R) 0
  set K_D : ℝ := max C_D 0
  let pot : ℝ → ℝ := fun z ↦
    (1 / 2 : ℝ) * twDiffSecondDeriv a b k (twProfile a b k z) +
      quadRDeriv a b k (twProfile a b k z)
  have hpot_int : IntegrableOn (fun z ↦ pot z * q z ^ 2) (Iio (0 : ℝ)) volume := by
    refine (hq_int.const_mul K_pot).mono' ?_ ?_
    · refine aestronglyMeasurable_of_shock_split hzs ?_ ?_
      · exact ((continuousOn_const.mul
            (continuousOn_twDiffSecondDeriv_comp_twProfile_Iio hab hul hur hk)).add
          (continuousOn_quadRDeriv_comp_twProfile_Iio hab hul hur hk)).mul
          ((hcont_q.pow 2).mono (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr hzs.le)))
      · exact ((continuousOn_const.mul
            (continuousOn_twDiffSecondDeriv_comp_twProfile_Ioc hab hul hur hk)).add
          (continuousOn_quadRDeriv_comp_twProfile_Ioc hab hul hur hk)).mul
          ((hcont_q.pow 2).mono Ioc_subset_Iic_self)
    · refine ae_restrict_of_forall_mem measurableSet_Iio fun z hz ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (q z))]
      have hpot_le : |pot z| ≤ K_pot := by
        dsimp only [pot]
        have h1 := abs_add_le ((1 / 2 : ℝ) * twDiffSecondDeriv a b k (twProfile a b k z))
          (quadRDeriv a b k (twProfile a b k z))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
        exact le_trans (by linarith [hC_D2 z hz.le, hC_R z hz.le]) (le_max_left _ 0)
      exact mul_le_mul_of_nonneg_right hpot_le (sq_nonneg _)
  have hD_int : IntegrableOn (fun z ↦ quadD a b (twProfile a b k z) * q₁ z ^ 2)
      (Iio (0 : ℝ)) volume := by
    refine (hq₁_int.const_mul K_D).mono' ?_ ?_
    · exact (((continuous_quadD_comp_twProfile hab hul hur hk).continuousOn.mul
        (hcont_q₁.pow 2)).mono Iio_subset_Iic_self).aestronglyMeasurable measurableSet_Iio
    · refine ae_restrict_of_forall_mem measurableSet_Iio fun z hz ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (quadD_twProfile_pos hab k z).le (sq_nonneg _))]
      have hDz_le : quadD a b (twProfile a b k z) ≤ K_D := by
        have h := hC_D z hz.le
        rw [twCoeffA2_def, abs_of_pos (quadD_twProfile_pos hab k z)] at h
        exact h.trans (le_max_left C_D 0)
      exact mul_le_mul_of_nonneg_right hDz_le (sq_nonneg _)
  refine ⟨hpot_int, hD_int, ?_⟩
  let G : ℝ → ℝ := fun z ↦
    quadD a b (twProfile a b k z) * q z * q₁ z +
      (1 / 2 : ℝ) * twDiffFirstDeriv a b k (twProfile a b k z) * q z ^ 2 +
      (twSpeed a b k / 2) * q z ^ 2
  let G_R : ℝ → ℝ := fun z ↦
    if z = twShockPos a b k then
      quadD a b (twProfile a b k (twShockPos a b k)) *
          q (twShockPos a b k) * q₁ (twShockPos a b k) +
        (1 / 2 : ℝ) * twDiffFirstDeriv a b k (shockLeft a b) * q (twShockPos a b k) ^ 2 +
        (twSpeed a b k / 2) * q (twShockPos a b k) ^ 2
    else G z
  let g : ℝ → ℝ := fun z ↦
    μ * q z ^ 2 - pot z * q z ^ 2 + quadD a b (twProfile a b k z) * q₁ z ^ 2
  have hG_deriv : ∀ z < 0, z ≠ twShockPos a b k → HasDerivAt G (g z) z := by
    intro z hz0 hzne
    have hD_der := hasDerivAt_quadD_comp_twProfile hab hul hur hk hzne
    have hD1_der := hasDerivAt_twDiffFirstDeriv_comp_twProfile hab hul hur hk hzne
    have hq_der := hder_q z hz0
    have hq₁_der := hder_q₁ z hz0 hzne
    have hq2_der : HasDerivAt (fun s ↦ q s ^ 2) (2 * q z * q₁ z) z := by
      refine ((hq_der.mul hq_der).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ sq (q s))).congr_deriv ?_
      ring
    have ht1 := (hD_der.mul hq_der).mul hq₁_der
    have ht2 := (hD1_der.const_mul (1 / 2 : ℝ)).mul hq2_der
    have ht3 := hq2_der.const_mul (twSpeed a b k / 2)
    refine ((ht1.add ht2).add ht3).congr_deriv ?_
    have hDz : quadD a b (twProfile a b k z) ≠ 0 := (quadD_twProfile_pos hab k z).ne'
    dsimp only [Pi.mul_apply, g, pot]
    rw [twCoeffA2_def, twCoeffA1_def, twCoeffA0_def]
    field_simp [hDz]
    ring
  have hG_cont_Iic : ContinuousOn G (Iic (twShockPos a b k)) := by
    have hD_c := (continuous_quadD_comp_twProfile hab hul hur hk).continuousOn.mono
      (subset_univ (Iic (twShockPos a b k)))
    have hq_c := hcont_q.mono (Iic_subset_Iic.mpr hzs.le)
    have hq₁_c := hcont_q₁.mono (Iic_subset_Iic.mpr hzs.le)
    have hD1_c : ContinuousOn (fun z ↦ twDiffFirstDeriv a b k (twProfile a b k z))
        (Iic (twShockPos a b k)) := by
      intro z hz
      rcases eq_or_lt_of_le (mem_Iic.mp hz) with rfl | hlt
      · refine continuousWithinAt_Iio_iff_Iic.mp ?_
        rw [ContinuousWithinAt, twProfile_at_shockPos hab hul hur hk]
        exact tendsto_twDiffFirstDeriv_nhdsLT_shockPos hab hul hur hk
      · exact ((continuousOn_twDiffFirstDeriv_comp_twProfile_Iio hab hul hur hk z
            hlt).continuousAt (Iio_mem_nhds hlt)).continuousWithinAt
    exact (((hD_c.mul hq_c).mul hq₁_c).add
      ((continuousOn_const.mul hD1_c).mul (hq_c.pow 2))).add
      (continuousOn_const.mul (hq_c.pow 2))
  have hGR_cont_Icc : ContinuousOn G_R (Icc (twShockPos a b k) 0) := by
    have hG_Ioc : ContinuousOn G (Ioc (twShockPos a b k) 0) :=
      (((((continuous_quadD_comp_twProfile hab hul hur hk).continuousOn.mono
            (subset_univ _)).mul (hcont_q.mono Ioc_subset_Iic_self)).mul
          (hcont_q₁.mono Ioc_subset_Iic_self)).add
        ((continuousOn_const.mul
            (continuousOn_twDiffFirstDeriv_comp_twProfile_Ioc hab hul hur hk)).mul
          ((hcont_q.mono Ioc_subset_Iic_self).pow 2))).add
        (continuousOn_const.mul ((hcont_q.mono Ioc_subset_Iic_self).pow 2))
    intro z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hgt
    · have hlim_D : Tendsto (fun s ↦ quadD a b (twProfile a b k s))
          (𝓝[>] twShockPos a b k) (𝓝 (quadD a b (twProfile a b k (twShockPos a b k)))) :=
        (continuous_quadD_comp_twProfile hab hul hur hk).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      have hlim_q : Tendsto q (𝓝[>] twShockPos a b k) (𝓝 (q (twShockPos a b k))) :=
        (hcont_q (twShockPos a b k) hzs.le).continuousAt (Iic_mem_nhds hzs) |>.tendsto.mono_left
          nhdsWithin_le_nhds
      have hlim_q₁ : Tendsto q₁ (𝓝[>] twShockPos a b k) (𝓝 (q₁ (twShockPos a b k))) :=
        (hcont_q₁ (twShockPos a b k) hzs.le).continuousAt (Iic_mem_nhds hzs) |>.tendsto.mono_left
          nhdsWithin_le_nhds
      have hlim_D1 := tendsto_twDiffFirstDeriv_nhdsGT_shockPos hab hul hur hk
      have hlim_G : Tendsto G (𝓝[>] twShockPos a b k) (𝓝 (G_R (twShockPos a b k))) := by
        have h := (((hlim_D.mul hlim_q).mul hlim_q₁).add
          ((hlim_D1.const_mul (1 / 2 : ℝ)).mul (hlim_q.pow 2))).add
          ((hlim_q.pow 2).const_mul (twSpeed a b k / 2))
        simpa only [G_R, ↓reduceIte, G] using h
      have hlim_GR : Tendsto G_R (𝓝[>] twShockPos a b k) (𝓝 (G_R (twShockPos a b k))) :=
        hlim_G.congr' (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          simp [G_R, ne_of_gt hs])
      exact (continuousWithinAt_Ioi_iff_Ici.mp hlim_GR).mono Icc_subset_Ici_self
    · have hev : G_R =ᶠ[𝓝[Icc (twShockPos a b k) 0] z] G := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s hs
        simp [G_R, ne_of_gt hs]
      have hIoc_mem : Ioc (twShockPos a b k) 0 ∈ 𝓝[Icc (twShockPos a b k) 0] z :=
        Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hgt))
          fun _ ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.2⟩
      exact ((hG_Ioc z ⟨hgt, hz.2⟩).mono_of_mem_nhdsWithin hIoc_mem).congr_of_eventuallyEq hev
        (by simp [G_R, hgt.ne'])
  have hG_atBot : Tendsto G atBot (𝓝 0) := by
    have ht1 : Tendsto (fun z ↦ quadD a b (twProfile a b k z) * q z * q₁ z) atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using ((htend_q.norm.mul htend_q₁.norm).const_mul K_D))
      filter_upwards [eventually_le_atBot (0 : ℝ)] with z hz
      rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (quadD_twProfile_pos hab k z)]
      have hDz_le : quadD a b (twProfile a b k z) ≤ K_D := by
        have h := hC_D z hz
        rw [twCoeffA2_def, abs_of_pos (quadD_twProfile_pos hab k z)] at h
        exact h.trans (le_max_left C_D 0)
      calc quadD a b (twProfile a b k z) * ‖q z‖ * ‖q₁ z‖
          ≤ K_D * ‖q z‖ * ‖q₁ z‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDz_le (norm_nonneg _))
              (norm_nonneg _)
        _ = K_D * (‖q z‖ * ‖q₁ z‖) := by ring
    have ht2 : Tendsto
        (fun z ↦ (1 / 2 : ℝ) * twDiffFirstDeriv a b k (twProfile a b k z) * q z ^ 2)
        atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      set K₁ : ℝ := max ((1 / 2 : ℝ) * C_D1) 0
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using ((htend_q.pow 2).const_mul K₁))
      filter_upwards [eventually_le_atBot (0 : ℝ)] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (sq_nonneg (q z))]
      have hle : (1 / 2 : ℝ) * |twDiffFirstDeriv a b k (twProfile a b k z)| ≤ K₁ :=
        le_trans (by linarith [hC_D1 z hz]) (le_max_left _ 0)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have ht3 : Tendsto (fun z ↦ (twSpeed a b k / 2) * q z ^ 2) atBot (𝓝 0) := by
      simpa using (htend_q.pow 2).const_mul (twSpeed a b k / 2)
    simpa only [add_zero] using (ht1.add ht2).add ht3
  have hsub_int : IntegrableOn (fun z ↦ μ * q z ^ 2 - pot z * q z ^ 2) (Iio (0 : ℝ)) volume :=
    (hq_int.const_mul μ).sub hpot_int
  have hg_Iio : IntegrableOn g (Iio (0 : ℝ)) volume :=
    hsub_int.add hD_int
  have hg_Iic : IntegrableOn g (Iic (0 : ℝ)) volume :=
    hg_Iio.congr_set_ae Iio_ae_eq_Iic.symm
  have hGR0 : G_R 0 = 0 := by simp [G_R, G, hzs.ne', hq0]
  have hjump : G (twShockPos a b k) - G_R (twShockPos a b k) = shockEnergyRemainder a b k q := by
    simp only [G, G_R, ↓reduceIte, twProfile_at_shockPos hab hul hur hk, shockEnergyRemainder_def]
    ring
  have hftc_M : ∀ M < twShockPos a b k,
      ∫ z in M..(0 : ℝ), g z = shockEnergyRemainder a b k q - G M := by
    intro M hM
    have h1 : ∫ z in M..twShockPos a b k, g z = G (twShockPos a b k) - G M :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hM.le
        (hG_cont_Iic.mono fun _ ht ↦ ht.2)
        (fun z hz ↦ hG_deriv z (hz.2.trans hzs) hz.2.ne)
        (intervalIntegrable_of_integrableOn_Iic hg_Iic hM.le hzs.le)
    have h2 : ∫ z in twShockPos a b k..(0 : ℝ), g z = G_R 0 - G_R (twShockPos a b k) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hzs.le hGR_cont_Icc
        (fun z hz ↦ (hG_deriv z hz.2 hz.1.ne').congr_of_eventuallyEq <| by
          filter_upwards [Ioi_mem_nhds hz.1] with s hs
          simp [G_R, ne_of_gt hs])
        (intervalIntegrable_of_integrableOn_Iic hg_Iic hzs.le le_rfl)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_Iic hg_Iic hM.le hzs.le)
      (intervalIntegrable_of_integrableOn_Iic hg_Iic hzs.le le_rfl)
    rw [← hadd, h1, h2, hGR0]
    linear_combination hjump
  have htend_int : Tendsto (fun M ↦ ∫ z in M..(0 : ℝ), g z) atBot (𝓝 (∫ z in Iic (0 : ℝ), g z)) :=
    intervalIntegral_tendsto_integral_Iic (0 : ℝ) hg_Iic tendsto_id
  have htend_rem : Tendsto (fun M ↦ ∫ z in M..(0 : ℝ), g z) atBot
      (𝓝 (shockEnergyRemainder a b k q)) := by
    refine (by simpa using tendsto_const_nhds.sub hG_atBot :
        Tendsto (fun M ↦ shockEnergyRemainder a b k q - G M) atBot
          (𝓝 (shockEnergyRemainder a b k q))).congr' ?_
    filter_upwards [eventually_lt_atBot (twShockPos a b k)] with M hM
    exact (hftc_M M hM).symm
  have hid_Iio : ∫ z in Iio (0 : ℝ), g z = shockEnergyRemainder a b k q := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic]
    exact tendsto_nhds_unique htend_int htend_rem
  have hsplit : ∫ z in Iio (0 : ℝ), g z =
      μ * (∫ z in Iio (0 : ℝ), q z ^ 2) - (∫ z in Iio (0 : ℝ), pot z * q z ^ 2) +
        ∫ z in Iio (0 : ℝ), quadD a b (twProfile a b k z) * q₁ z ^ 2 := by
    dsimp only [g]
    rw [integral_add hsub_int hD_int,
      integral_sub (hq_int.const_mul μ) hpot_int, integral_const_mul]
  linear_combination hsplit.symm.trans hid_Iio

private theorem real_part_eigenvalue_neg {a b k μ : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hstab : ∀ u ∈ Icc (0 : ℝ) (shockLeft a b) ∪ Icc (shockRight a b) 1,
      (1 / 2 : ℝ) * twDiffSecondDeriv a b k u + quadRDeriv a b k u < 0)
    {p p₁ p₂ : ℝ → ℂ} (hrep : IsH2ZeroRep p p₁ p₂)
    (hode : IsPiecewiseOdeSol a b k (μ : ℂ) p p₁)
    (φ : ℂ →L[ℝ] ℝ) (hφ_norm : ∀ w : ℂ, |φ w| ≤ ‖w‖)
    {z₀ : ℝ} (hz₀ : z₀ < 0) (hne : φ (p z₀) ≠ 0) :
    μ < 0 := by
  have hzs : twShockPos a b k < 0 := twShockPos_neg hab hul hur hk
  have hrep' := (isH2ZeroRep_def p p₁ p₂).mp hrep
  have hode' := (isPiecewiseOdeSol_def a b k (μ : ℂ) p p₁).mp hode
  let q : ℝ → ℝ := fun z ↦ φ (p z)
  let q₁ : ℝ → ℝ := fun z ↦ φ (p₁ z)
  have hcont_q : ContinuousOn q (Iic (0 : ℝ)) :=
    φ.continuous.comp_continuousOn hrep.continuousOn_val
  have hcont_q₁ : ContinuousOn q₁ (Iic (0 : ℝ)) :=
    φ.continuous.comp_continuousOn hrep.continuousOn_deriv
  have hq0 : q 0 = 0 := by simp [q, hrep'.2.2.2.1]
  have htend_q : Tendsto q atBot (𝓝 0) := by
    simpa [q, Function.comp_def] using
      φ.continuous.continuousAt.tendsto.comp hrep.tendsto_val_atBot
  have htend_q₁ : Tendsto q₁ atBot (𝓝 0) := by
    simpa [q₁, Function.comp_def] using
      φ.continuous.continuousAt.tendsto.comp hrep.tendsto_deriv_atBot
  have hq_int : IntegrableOn (fun z ↦ q z ^ 2) (Iio (0 : ℝ)) volume := by
    have hp_sq : IntegrableOn (fun z ↦ ‖p z‖ ^ 2) (Iio (0 : ℝ)) volume :=
      hrep'.1.norm.integrable_sq
    refine hp_sq.mono'
      ((hcont_q.pow 2).mono Iio_subset_Iic_self |>.aestronglyMeasurable measurableSet_Iio)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hφ_norm (p z)) 2
  have hq₁_int : IntegrableOn (fun z ↦ q₁ z ^ 2) (Iio (0 : ℝ)) volume := by
    have hp₁_sq : IntegrableOn (fun z ↦ ‖p₁ z‖ ^ 2) (Iio (0 : ℝ)) volume :=
      hrep'.2.1.norm.integrable_sq
    refine hp₁_sq.mono'
      ((hcont_q₁.pow 2).mono Iio_subset_Iic_self |>.aestronglyMeasurable measurableSet_Iio)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hφ_norm (p₁ z)) 2
  have hder_q : ∀ z < 0, HasDerivAt q (q₁ z) z := fun z hz ↦
    φ.hasFDerivAt.comp_hasDerivAt z (hode'.2.2.1 z hz)
  have hφ_ofReal_mul : ∀ (c : ℝ) (w : ℂ), φ ((c : ℂ) * w) = c * φ w := fun c w ↦ by
    simpa [Complex.real_smul] using φ.map_smul c w
  have hder_q₁ : ∀ z < 0, z ≠ twShockPos a b k → HasDerivAt q₁
      ((μ * q z - twCoeffA1 a b k z * q₁ z - twCoeffA0 a b k z * q z) /
        twCoeffA2 a b k z) z := by
    intro z hz0 hzne
    have hp₁_der :=
      (lt_or_gt_of_ne hzne).elim (fun hlt ↦ hode'.2.2.2.1 z hlt)
        (fun hgt ↦ hode'.2.2.2.2 z ⟨hgt, hz0⟩)
    refine (φ.hasFDerivAt.comp_hasDerivAt z hp₁_der).congr_deriv ?_
    rw [div_eq_inv_mul, ← Complex.ofReal_inv, hφ_ofReal_mul, map_sub, map_sub,
      hφ_ofReal_mul, hφ_ofReal_mul, hφ_ofReal_mul]
    ring
  obtain ⟨hpot_int, hD_int, hid⟩ := energy_integral_identity hab hul hur hk hcont_q hcont_q₁ hq0
    htend_q htend_q₁ hq_int hq₁_int hder_q hder_q₁
  have hq_int_pos : 0 < ∫ z in Iio (0 : ℝ), q z ^ 2 :=
    setIntegral_pos_of_exists_pos_continuousAt hq_int (fun _ _ ↦ sq_nonneg _) hz₀
      ((hcont_q.pow 2).continuousAt (Iic_mem_nhds hz₀)) (sq_pos_of_ne_zero hne)
  have hex_off : ∃ z₁ < 0, z₁ ≠ twShockPos a b k ∧ q z₁ ≠ 0 := by
    by_cases h : z₀ = twShockPos a b k
    · subst h
      have hmem : Iio (0 : ℝ) ∩ {z | q z ≠ 0} ∈ 𝓝 (twShockPos a b k) :=
        inter_mem (Iio_mem_nhds hzs)
          (((hcont_q (twShockPos a b k) hzs.le).continuousAt (Iic_mem_nhds hzs)).preimage_mem_nhds
            (isOpen_ne.mem_nhds hne))
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
      have hmem_z₁ := hball (show twShockPos a b k - δ / 2 ∈ Metric.ball (twShockPos a b k) δ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact ⟨twShockPos a b k - δ / 2, hmem_z₁.1, by linarith, hmem_z₁.2⟩
    · exact ⟨z₀, hz₀, h, hne⟩
  obtain ⟨z₁, hz₁0, hz₁ne, hqz₁⟩ := hex_off
  let pot : ℝ → ℝ := fun z ↦
    (1 / 2 : ℝ) * twDiffSecondDeriv a b k (twProfile a b k z) +
      quadRDeriv a b k (twProfile a b k z)
  have hpot_neg_all : ∀ z < 0, pot z < 0 := fun z hz ↦
    hstab (twProfile a b k z) (twProfile_mem_shock_domain hab hul hur hk hz.le)
  have hpot_cont_z₁ : ContinuousAt (fun z ↦ -(pot z * q z ^ 2)) z₁ := by
    have hpot_at : ContinuousAt pot z₁ := by
      rcases lt_or_gt_of_ne hz₁ne with hlt | hgt
      · exact ((continuousOn_const.mul
            (continuousOn_twDiffSecondDeriv_comp_twProfile_Iio hab hul hur hk)).add
          (continuousOn_quadRDeriv_comp_twProfile_Iio hab hul hur hk)).continuousAt
          (Iio_mem_nhds hlt)
      · exact ((continuousOn_const.mul
            (continuousOn_twDiffSecondDeriv_comp_twProfile_Ioc hab hul hur hk)).add
          (continuousOn_quadRDeriv_comp_twProfile_Ioc hab hul hur hk)).continuousAt
          (Ioc_mem_nhds hgt hz₁0)
    exact (hpot_at.mul ((hcont_q.pow 2).continuousAt (Iic_mem_nhds hz₁0))).neg
  have hpot_int_neg : ∫ z in Iio (0 : ℝ), pot z * q z ^ 2 < 0 := by
    have hneg_int : IntegrableOn (fun z ↦ -(pot z * q z ^ 2)) (Iio (0 : ℝ)) volume :=
      hpot_int.neg
    have hpos := setIntegral_pos_of_exists_pos_continuousAt hneg_int
      (fun z hz ↦ by nlinarith [hpot_neg_all z hz, sq_nonneg (q z)])
      hz₁0 hpot_cont_z₁ (by nlinarith [hpot_neg_all z₁ hz₁0, sq_pos_of_ne_zero hqz₁])
    rw [integral_neg] at hpos
    linarith
  have hD_int_nonneg : 0 ≤ ∫ z in Iio (0 : ℝ), quadD a b (twProfile a b k z) * q₁ z ^ 2 :=
    setIntegral_nonneg measurableSet_Iio fun z _ ↦
      mul_nonneg (quadD_twProfile_pos hab k z).le (sq_nonneg _)
  have hrem_nonpos : shockEnergyRemainder a b k q ≤ 0 :=
    shockEnergyRemainder_nonpos hab hur hk q
  have hmul_neg : μ * ∫ z in Iio (0 : ℝ), q z ^ 2 < 0 := by linarith
  nlinarith

/-- Under the stability condition `(1/2) D(ū)_{zz} + R'(ū) < 0` on `[0, u_l] ∪ [u_r, 1]`, every
eigenvalue `λ ∈ Ω` of `twLinOp` has strictly negative real part (`Re(λ) < 0`). -/
theorem eigenvalue_omegaRegion_re_neg {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hstab : ∀ u ∈ Icc (0 : ℝ) (shockLeft a b) ∪ Icc (shockRight a b) 1,
      (1 / 2 : ℝ) * twDiffSecondDeriv a b k u + quadRDeriv a b k u < 0)
    {lam : ℂ} (hlam : lam ∈ omegaRegion a b k)
    (heig : lam ∈ (twLinOp a b k hab hul hur hk).pointSpectrum) :
    lam.re < 0 := by
  have him : lam.im = 0 := eigenvalue_omegaRegion_im_eq_zero hab hul hur hk hlam heig
  have hlam_eq : lam = (lam.re : ℂ) := Complex.ext rfl (by simp [him])
  obtain ⟨⟨f, hf⟩, hf0, heig_eq⟩ := LinearPMap.mem_pointSpectrum_iff.mp heig
  obtain ⟨p, p₁, p₂, hae, hrep⟩ := (mem_twLinOp_domain_iff hab hul hur hk f).mp hf
  have hode := isPiecewiseOdeSol_of_eigenfunction hab hul hur hk hf hae hrep heig_eq
  rw [hlam_eq] at hode
  obtain ⟨z₀, hz₀, hpz₀⟩ := exists_ne_zero_of_lp_ne_zero hf0 hae
  by_cases hre : (p z₀).re ≠ 0
  · exact real_part_eigenvalue_neg hab hul hur hk hstab hrep hode Complex.reCLM
      Complex.abs_re_le_norm hz₀ hre
  · push Not at hre
    have him_ne : (p z₀).im ≠ 0 := fun h ↦ hpz₀ (Complex.ext hre h)
    exact real_part_eigenvalue_neg hab hul hur hk hstab hrep hode Complex.imCLM
      Complex.abs_im_le_norm hz₀ him_ne

/-! ### Part 3: Remarks 1 and 2 (`R'(1) < 0` and Translation Mode) -/

/-- The stability condition evaluated at `u = 1` implies `R'(1) < 0`. -/
theorem quadRDeriv_one_neg_of_stability_cond {a b k : ℝ} (hur : shockRight a b < 1)
    (hstab : ∀ u ∈ Icc (0 : ℝ) (shockLeft a b) ∪ Icc (shockRight a b) 1,
      (1 / 2 : ℝ) * twDiffSecondDeriv a b k u + quadRDeriv a b k u < 0) :
    quadRDeriv a b k 1 < 0 := by
  have h1 := hstab 1 (Or.inr ⟨hur.le, le_rfl⟩)
  rw [twDiffSecondDeriv_one, mul_zero, zero_add] at h1
  exact h1

/-- The stability condition implies `a + b < 1`. -/
theorem add_lt_one_of_stability_cond {a b k : ℝ} (hab : a < b)
    (hur : shockRight a b < 1)
    (hstab : ∀ u ∈ Icc (0 : ℝ) (shockLeft a b) ∪ Icc (shockRight a b) 1,
      (1 / 2 : ℝ) * twDiffSecondDeriv a b k u + quadRDeriv a b k u < 0) :
    a + b < 1 := by
  have hb1 : b < 1 := (right_lt_shockRight hab).trans hur
  have hR1 := quadRDeriv_one_neg_of_stability_cond hur hstab
  rw [quadRDeriv_one_eq (hab.trans hb1).ne hb1.ne] at hR1
  nlinarith

/-- When `0 < u_l`, `b < 1`, and the stability condition holds at `u = 1`, we automatically obtain
`u_r < 1`. -/
theorem shockRight_lt_one_of_stability_cond {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hb : b < 1)
    (h1 : (1 / 2 : ℝ) * twDiffSecondDeriv a b k 1 + quadRDeriv a b k 1 < 0) :
    shockRight a b < 1 := by
  rw [twDiffSecondDeriv_one, mul_zero, zero_add, quadRDeriv_one_eq (hab.trans hb).ne hb.ne] at h1
  exact shockRight_lt_one_of_add_lt_one hul (by nlinarith)

/-- The translation mode `ū'` is nonzero at the front `z = 0`, so it does not satisfy the
homogeneous Dirichlet boundary condition `p(0) = 0` of `L²₀((-∞, 0))`. -/
theorem twProfileDeriv_at_zero_ne_zero {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    twProfileDerivVal a b k (twProfile a b k 0) ≠ 0 :=
  (twProfileDerivVal_neg hab hul hur hk 0).ne

/-- Away from the shock (`z ≠ z_s`), the translation mode `ū'` satisfies the homogeneous
linearised ODE `L(ū)(ū') = 0`. -/
theorem twProfileDeriv_solves_lin_ode {a b k z : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hz : z ≠ twShockPos a b k) :
    twLinExpr a b k
      (fun s ↦ ((deriv (twProfile a b k) s : ℝ) : ℂ))
      (fun s ↦ ((deriv (deriv (twProfile a b k)) s : ℝ) : ℂ))
      (fun s ↦ ((deriv (deriv (deriv (twProfile a b k))) s : ℝ) : ℂ)) z = 0 := by
  set u : ℝ → ℝ := twProfile a b k
  set u' : ℝ → ℝ := deriv u
  set p : ℝ → ℂ := fun s ↦ (u' s : ℂ)
  have hu_cd : ContDiffAt ℝ ∞ u z := contDiffAt_twProfile hab hul hur hk hz
  have hu'_cd : ContDiffAt ℝ ∞ u' z := by
    have hfd := (hu_cd.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))
    simpa only [u', fderiv_apply_one_eq_deriv] using hfd
  have hp_cd : ContDiffAt ℝ 2 p z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (hu'_cd.of_le (by simp))
  have hu'_diff_ev : ∀ᶠ s in 𝓝 z, DifferentiableAt ℝ u' s := by
    have hev := (hu'_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
    filter_upwards [hev] with s hs
    exact hs.differentiableAt one_ne_zero
  have hu''_diff : DifferentiableAt ℝ (deriv u') z := by
    have hcd : ContDiffAt ℝ 1 (deriv u') z := by
      have hfd := (hu'_cd.fderiv_right (m := (1 : WithTop ℕ∞)) (by simp)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))
      simpa only [fderiv_apply_one_eq_deriv] using hfd
    exact hcd.differentiableAt one_ne_zero
  have hp_d1_ev : deriv p =ᶠ[𝓝 z] fun s ↦ ((deriv u' s : ℝ) : ℂ) := by
    filter_upwards [hu'_diff_ev] with s hs
    exact hs.hasDerivAt.ofReal_comp.deriv
  have hp_d1 : deriv p z = ((deriv u' z : ℝ) : ℂ) := hp_d1_ev.self_of_nhds
  have hp_d2 : deriv (deriv p) z = ((deriv (deriv u') z : ℝ) : ℂ) :=
    (hu''_diff.hasDerivAt.ofReal_comp.congr_of_eventuallyEq hp_d1_ev).deriv
  have hdiv := twLinExpr_eq_divergence_form hab hul hur hk hz hp_cd
  have hlin_eq : twLinExpr a b k p (fun s ↦ ((deriv u' s : ℝ) : ℂ))
      (fun s ↦ ((deriv (deriv u') s : ℝ) : ℂ)) z =
      twLinExpr a b k p (deriv p) (deriv (deriv p)) z := by
    rw [twLinExpr_def, twLinExpr_def, hp_d1, hp_d2]
  rw [hlin_eq, ← hdiv, hp_d1]
  have hflux_ev : deriv (fun s ↦ (quadD a b (u s) : ℂ) * p s) =ᶠ[𝓝 z]
      fun s ↦ ((-(twSpeed a b k) * u' s - quadR a b k (u s) : ℝ) : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with s hs
    have hreal := twProfile_solves_ode hab hul hur hk hs
    have hmul : (fun t ↦ (quadD a b (u t) : ℂ) * p t) =
        fun t ↦ ((quadD a b (u t) * u' t : ℝ) : ℂ) := by
      ext t; simp [p]
    rw [hmul, hreal.ofReal_comp.deriv]
  have hR_der : HasDerivAt (fun s ↦ quadR a b k (u s))
      (quadRDeriv a b k (u z) * u' z) z := by
    have hu_der : HasDerivAt u (u' z) z :=
      (hasDerivAt_twProfile hab hul hur hk hz).congr_deriv
        (hasDerivAt_twProfile hab hul hur hk hz).deriv.symm
    exact (hasDerivAt_quadR (quadD_twProfile_pos hab k z).ne').comp z hu_der
  have hrhs_der : HasDerivAt (fun s ↦ -(twSpeed a b k) * u' s - quadR a b k (u s))
      (-(twSpeed a b k) * deriv u' z - quadRDeriv a b k (u z) * u' z) z :=
    (hu'_diff_ev.self_of_nhds.hasDerivAt.const_mul (-(twSpeed a b k))).sub hR_der
  rw [(hrhs_der.ofReal_comp.congr_of_eventuallyEq hflux_ev).deriv]
  dsimp only [p]
  push_cast
  ring

/-! ### Part 4: Joint Non-Vacuity Certificate at `(a, b) = (1/5, 2/5)` (Figure 8) -/

private theorem shockLeft_oneFifth_twoFifths_eq :
    shockLeft (1 / 5) (2 / 5) = (3 - Real.sqrt 3) / 10 := by
  rw [shockLeft_eq_of_lt (by norm_num : (1 / 5 : ℝ) < 2 / 5)]; ring

private theorem shockRight_oneFifth_twoFifths_eq :
    shockRight (1 / 5) (2 / 5) = (3 + Real.sqrt 3) / 10 := by
  rw [shockRight_eq_of_lt (by norm_num : (1 / 5 : ℝ) < 2 / 5)]; ring

/-- Positivity of the lower shock value `u_l > 0` at `(a, b) = (1/5, 2/5)`. -/
theorem shockLeft_oneFifth_twoFifths_pos : 0 < shockLeft (1 / 5) (2 / 5) := by
  rw [shockLeft_oneFifth_twoFifths_eq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

/-- Upper shock bound `u_r < 1` at `(a, b) = (1/5, 2/5)`. -/
theorem shockRight_oneFifth_twoFifths_lt_one : shockRight (1 / 5) (2 / 5) < 1 := by
  rw [shockRight_oneFifth_twoFifths_eq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

private theorem stability_poly_oneFifth_twoFifths_neg_lower {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 3 / 20) :
    let a : ℝ := 1 / 5
    let b : ℝ := 2 / 5
    quadPhi a b u *
      (2 * quadD a b u * quadPhi a b u + quadDDeriv a b u * quadD a b u ^ 2 -
        quadDDeriv a b u ^ 2 * quadPhi a b u) +
      2 * quadD a b u *
        (-(quadD a b 0 * quadDDeriv a b u * quadPhi a b u) +
          (quadD a b 0 - quadD a b u) * quadD a b u ^ 2) < 0 := by
  set t : ℝ := (20 / 3 : ℝ) * u
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  have hu_eq : u = (3 / 20 : ℝ) * t := by dsimp only [t]; ring
  rw [hu_eq]
  dsimp only
  have hbern : 115200000000 *
      (quadPhi (1 / 5) (2 / 5) ((3 / 20) * t) *
        (2 * quadD (1 / 5) (2 / 5) ((3 / 20) * t) * quadPhi (1 / 5) (2 / 5) ((3 / 20) * t) +
          quadDDeriv (1 / 5) (2 / 5) ((3 / 20) * t) * quadD (1 / 5) (2 / 5) ((3 / 20) * t) ^ 2 -
          quadDDeriv (1 / 5) (2 / 5) ((3 / 20) * t) ^ 2 *
            quadPhi (1 / 5) (2 / 5) ((3 / 20) * t)) +
        2 * quadD (1 / 5) (2 / 5) ((3 / 20) * t) *
          (-(quadD (1 / 5) (2 / 5) 0 * quadDDeriv (1 / 5) (2 / 5) ((3 / 20) * t) *
            quadPhi (1 / 5) (2 / 5) ((3 / 20) * t)) +
            (quadD (1 / 5) (2 / 5) 0 - quadD (1 / 5) (2 / 5) ((3 / 20) * t)) *
              quadD (1 / 5) (2 / 5) ((3 / 20) * t) ^ 2)) =
      -(346071040 * (1 - t) ^ 8 + 2398564352 * t * (1 - t) ^ 7 +
        7242191872 * t ^ 2 * (1 - t) ^ 6 + 12414811136 * t ^ 3 * (1 - t) ^ 5 +
        13202465440 * t ^ 4 * (1 - t) ^ 4 + 8917614032 * t ^ 5 * (1 - t) ^ 3 +
        3738143032 * t ^ 6 * (1 - t) ^ 2 + 890284304 * t ^ 7 * (1 - t) +
        92448367 * t ^ 8) := by
    simp only [quadPhi_def, quadD_def, quadDDeriv_def]; ring
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hend : 0 < 346071040 * (1 - t) ^ 8 + 92448367 * t ^ 8 := by
    rcases eq_or_lt_of_le ht0 with h0 | hpos
    · rw [← h0]; norm_num
    · have : 0 < 92448367 * t ^ 8 := by positivity
      have : 0 ≤ 346071040 * (1 - t) ^ 8 := by positivity
      linarith
  have hmid : 0 ≤ 2398564352 * t * (1 - t) ^ 7 + 7242191872 * t ^ 2 * (1 - t) ^ 6 +
      12414811136 * t ^ 3 * (1 - t) ^ 5 + 13202465440 * t ^ 4 * (1 - t) ^ 4 +
      8917614032 * t ^ 5 * (1 - t) ^ 3 + 3738143032 * t ^ 6 * (1 - t) ^ 2 +
      890284304 * t ^ 7 * (1 - t) := by positivity
  linarith

private theorem stability_poly_oneFifth_twoFifths_neg_upper {u : ℝ} (hu0 : 9 / 20 ≤ u)
    (hu1 : u ≤ 1) :
    let a : ℝ := 1 / 5
    let b : ℝ := 2 / 5
    quadPhi a b u *
      (2 * quadD a b u * quadPhi a b u + quadDDeriv a b u * quadD a b u ^ 2 -
        quadDDeriv a b u ^ 2 * quadPhi a b u) +
      2 * quadD a b u *
        (-(quadD a b 0 * quadDDeriv a b u * quadPhi a b u) +
          (quadD a b 0 - quadD a b u) * quadD a b u ^ 2) < 0 := by
  set t : ℝ := (20 / 11 : ℝ) * (u - 9 / 20)
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  have hu_eq : u = 9 / 20 + (11 / 20 : ℝ) * t := by dsimp only [t]; ring
  rw [hu_eq]
  dsimp only
  have hbern : 115200000000 *
      (quadPhi (1 / 5) (2 / 5) (9 / 20 + (11 / 20) * t) *
        (2 * quadD (1 / 5) (2 / 5) (9 / 20 + (11 / 20) * t) *
            quadPhi (1 / 5) (2 / 5) (9 / 20 + (11 / 20) * t) +
          quadDDeriv (1 / 5) (2 / 5) (9 / 20 + (11 / 20) * t) *
            quadD (1 / 5) (2 / 5) (9 / 20 + (11 / 20) * t) ^ 2 -
          quadDDeriv (1 / 5) (2 / 5) (9 / 20 + (11 / 20) * t) ^ 2 *
            quadPhi (1 / 5) (2 / 5) (9 / 20 + (11 / 20) * t)) +
        2 * quadD (1 / 5) (2 / 5) (9 / 20 + (11 / 20) * t) *
          (-(quadD (1 / 5) (2 / 5) 0 * quadDDeriv (1 / 5) (2 / 5) (9 / 20 + (11 / 20) * t) *
            quadPhi (1 / 5) (2 / 5) (9 / 20 + (11 / 20) * t)) +
            (quadD (1 / 5) (2 / 5) 0 - quadD (1 / 5) (2 / 5) (9 / 20 + (11 / 20) * t)) *
              quadD (1 / 5) (2 / 5) (9 / 20 + (11 / 20) * t) ^ 2)) =
      -(79975375 * (1 - t) ^ 8 + 960968240 * t * (1 - t) ^ 7 +
        4806962840 * t ^ 2 * (1 - t) ^ 6 + 12761283696 * t ^ 3 * (1 - t) ^ 5 +
        20503165920 * t ^ 4 * (1 - t) ^ 4 + 22923463680 * t ^ 5 * (1 - t) ^ 3 +
        21971533824 * t ^ 6 * (1 - t) ^ 2 + 19407568896 * t ^ 7 * (1 - t) +
        10192158720 * t ^ 8) := by
    simp only [quadPhi_def, quadD_def, quadDDeriv_def]; ring
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hend : 0 < 79975375 * (1 - t) ^ 8 + 10192158720 * t ^ 8 := by
    rcases eq_or_lt_of_le ht0 with h0 | hpos
    · rw [← h0]; norm_num
    · have : 0 < 10192158720 * t ^ 8 := by positivity
      have : 0 ≤ 79975375 * (1 - t) ^ 8 := by positivity
      linarith
  have hmid : 0 ≤ 960968240 * t * (1 - t) ^ 7 + 4806962840 * t ^ 2 * (1 - t) ^ 6 +
      12761283696 * t ^ 3 * (1 - t) ^ 5 + 20503165920 * t ^ 4 * (1 - t) ^ 4 +
      22923463680 * t ^ 5 * (1 - t) ^ 3 + 21971533824 * t ^ 6 * (1 - t) ^ 2 +
      19407568896 * t ^ 7 * (1 - t) := by positivity
  linarith

/-- Joint non-vacuity certificate: at `(a, b) = (1/5, 2/5)` and every `k > 0`, the spectral
stability condition `(1/2) D(ū)_{zz} + R'(ū) < 0` holds everywhere on `[0, u_l] ∪ [u_r, 1]`. -/
theorem stability_cond_oneFifth_twoFifths {k : ℝ} (hk : 0 < k) :
    ∀ u ∈ Icc (0 : ℝ) (shockLeft (1 / 5) (2 / 5)) ∪ Icc (shockRight (1 / 5) (2 / 5)) 1,
      (1 / 2 : ℝ) * twDiffSecondDeriv (1 / 5) (2 / 5) k u +
        quadRDeriv (1 / 5) (2 / 5) k u < 0 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hul_lt : shockLeft (1 / 5) (2 / 5) < 3 / 20 := by
    rw [shockLeft_oneFifth_twoFifths_eq]; linarith
  have hur_gt : (9 / 20 : ℝ) < shockRight (1 / 5) (2 / 5) := by
    rw [shockRight_oneFifth_twoFifths_eq]; linarith
  intro u hu
  have hDu_pos : 0 < quadD (1 / 5) (2 / 5) u := by
    have hge : ((2 / 5 : ℝ) - 1 / 5) ^ 2 / 2 ≤ quadD (1 / 5) (2 / 5) u :=
      hu.elim (fun hl ↦ quadD_ge_on_shock_domain (Or.inl hl.2))
        (fun hr ↦ quadD_ge_on_shock_domain (Or.inr hr.1))
    linarith [show (0 : ℝ) < ((2 / 5 : ℝ) - 1 / 5) ^ 2 / 2 by norm_num]
  have hfac : (1 / 2 : ℝ) * twDiffSecondDeriv (1 / 5) (2 / 5) k u +
      quadRDeriv (1 / 5) (2 / 5) k u =
      (k ^ 2 / (2 * quadD (1 / 5) (2 / 5) u ^ 3)) *
        (quadPhi (1 / 5) (2 / 5) u *
          (2 * quadD (1 / 5) (2 / 5) u * quadPhi (1 / 5) (2 / 5) u +
            quadDDeriv (1 / 5) (2 / 5) u * quadD (1 / 5) (2 / 5) u ^ 2 -
            quadDDeriv (1 / 5) (2 / 5) u ^ 2 * quadPhi (1 / 5) (2 / 5) u) +
          2 * quadD (1 / 5) (2 / 5) u *
            (-(quadD (1 / 5) (2 / 5) 0 * quadDDeriv (1 / 5) (2 / 5) u *
              quadPhi (1 / 5) (2 / 5) u) +
              (quadD (1 / 5) (2 / 5) 0 - quadD (1 / 5) (2 / 5) u) *
                quadD (1 / 5) (2 / 5) u ^ 2)) := by
    rw [twDiffSecondDeriv_def, quadRDeriv_def]
    field_simp [hDu_pos.ne']
  rw [hfac]
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  rcases hu with ⟨hu0, hul⟩ | ⟨hur, hu1⟩
  · exact stability_poly_oneFifth_twoFifths_neg_lower hu0 (hul.trans hul_lt.le)
  · exact stability_poly_oneFifth_twoFifths_neg_upper (hur_gt.le.trans hur) hu1

end Papers.arxiv_2309_00204
