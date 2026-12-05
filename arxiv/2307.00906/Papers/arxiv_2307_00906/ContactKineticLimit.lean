module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Elisa Calzola, Giacomo
   Dimarco, "A data-driven kinetic model for opinion dynamics with social network contacts",
   arXiv:2307.00906 (v1), https://arxiv.org/abs/2307.00906, DOI:
   https://doi.org/10.1017/S0956792524000068. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2307_00906.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Microscopic Contact Positivity and Kinetic-to-Fokker–Planck Grazing Limits

Positivity preservation, linear Boltzmann moments, 1D quasi-invariant grazing limits, and
degenerate ($\delta = 0$) contact dynamics in Section 2.1 of Giacomo Albi, Elisa Calzola, and
Giacomo Dimarco, *"A data-driven kinetic model for opinion dynamics with social network contacts"*,
`arXiv:2307.00906v1` (*Eur. J. Appl. Math.* 36 (2025), 264–290), proved under standard Lean
axioms.

## Main results

* `Papers.«arxiv-2307.00906».rescaledContactPost_pos`, `contactPost_pos`,
  `degenerateContactPost_pos`: strict contact positivity under uniform fluctuation bounds.
* `Papers.«arxiv-2307.00906».integral_id_uniformMeasure_symm`, `variance_id_uniformMeasure_symm`,
  `contactLinearBoltzmannRHS_const_one`, `contactLinearBoltzmannRHS_id`,
  `exists_contactLinearBoltzmannRHS_id_ne_zero`: symmetric uniform law and Boltzmann moment laws.
* `Papers.«arxiv-2307.00906».integral_rescaledContactPost_sub`,
  `integral_rescaledContactPost_sub_sq`, `tendsto_rescaledValueFun_div_eps`,
  `tendsto_contact_expected_increment_div_eps`: microscopic contact moments and 1D grazing limit.
* `Papers.«arxiv-2307.00906».degenerateValueFun_eq_posPow`, `degenerateValueFun_strict_bounds`,
  `tendsto_degenerateValueFun_div_eps`, `tendsto_asymptoticContactDrift_nhdsNE_zero`,
  `tendsto_degenerate_contact_expected_increment_div_eps`: degenerate $\delta = 0$ bounds and
  grazing limit.

## Source correspondence

* Section 2.1 (`\label{kinetic_model}`): `\label{eq:ble}`, `\label{eq:boundeta}`, `\label{eq:ck}`,
  `\label{freq}`, `\label{eq:ble1}`, `\label{rem}`, `\label{eq:fp}`, `\label{eq:vf0}`.
-/

public section

namespace Papers.arxiv_2307_00906

open Filter MeasureTheory ProbabilityTheory Set Topology

private noncomputable def psiMobius' (μ E : ℝ) : ℝ :=
  -μ * (E - 1) / ((1 - μ) * E + 1 + μ)

private lemma psiMobius'_denom_pos {μ E : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hE : 0 ≤ E) :
    0 < (1 - μ) * E + 1 + μ := by nlinarith

private lemma psiMobius'_strictAnti {μ E₁ E₂ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hE₁ : 0 ≤ E₁) (hlt : E₁ < E₂) : psiMobius' μ E₂ < psiMobius' μ E₁ := by
  have hd₁ : 0 < (1 - μ) * E₁ + 1 + μ := psiMobius'_denom_pos hμ0 hμ1 hE₁
  have hd₂ : 0 < (1 - μ) * E₂ + 1 + μ := psiMobius'_denom_pos hμ0 hμ1 (hE₁.trans hlt.le)
  have hsub : psiMobius' μ E₂ - psiMobius' μ E₁ =
      -2 * μ * (E₂ - E₁) / (((1 - μ) * E₂ + 1 + μ) * ((1 - μ) * E₁ + 1 + μ)) := by
    change -μ * (E₂ - 1) / ((1 - μ) * E₂ + 1 + μ) -
      -μ * (E₁ - 1) / ((1 - μ) * E₁ + 1 + μ) = _
    rw [div_sub_div _ _ hd₂.ne' hd₁.ne']; congr 1; ring
  have hneg : psiMobius' μ E₂ - psiMobius' μ E₁ < 0 := by
    rw [hsub]; exact div_neg_of_neg_of_pos (by nlinarith) (mul_pos hd₂ hd₁)
  linarith

private lemma hasDerivAt_psiMobius' {μ E : ℝ} (hd : (1 - μ) * E + 1 + μ ≠ 0) :
    HasDerivAt (psiMobius' μ) (-2 * μ / ((1 - μ) * E + 1 + μ) ^ 2) E := by
  have hnum : HasDerivAt (fun x ↦ -μ * (x - 1)) (-μ) E := by
    simpa using ((hasDerivAt_id E).sub_const 1).const_mul (-μ)
  have hden : HasDerivAt (fun x ↦ (1 - μ) * x + 1 + μ) (1 - μ) E := by
    simpa [add_assoc] using (((hasDerivAt_id E).const_mul (1 - μ)).add_const 1).add_const μ
  change HasDerivAt (fun x ↦ -μ * (x - 1) / ((1 - μ) * x + 1 + μ)) _ E
  refine (hnum.div hden hd).congr_deriv ?_
  rw [div_eq_div_iff (pow_ne_zero 2 hd) (pow_ne_zero 2 hd)]; ring

private lemma rescaledValueFun_eq_psiMobius' (ε μ δ s : ℝ) :
    rescaledValueFun ε μ δ s = psiMobius' μ (Real.exp (ε * (s ^ (-δ) - 1) / δ)) := by
  rw [rescaledValueFun_def]; rfl

/-- Under the uniform noise bound $|\eta| \le \mathrm{contactNoiseBound}\;\epsilon\;\mu\;\delta$,
every rescaled microscopic contact update preserves strict positivity $c' > 0$. -/
theorem rescaledContactPost_pos {ε μ δ cBar c η : ℝ} (hε : 0 < ε) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hδ : 0 < δ) (hcBar : 0 < cBar) (hc : 0 < c) (hη : |η| ≤ contactNoiseBound ε μ δ) :
    0 < rescaledContactPost ε μ δ cBar c η := by
  rw [rescaledContactPost_def]
  have hpow : 0 < (c / cBar) ^ (-δ) := Real.rpow_pos_of_pos (div_pos hc hcBar) _
  have harg : -ε / δ < ε * ((c / cBar) ^ (-δ) - 1) / δ := by
    have h1 : -ε < ε * ((c / cBar) ^ (-δ) - 1) := by nlinarith
    simpa [neg_div] using div_lt_div_of_pos_right h1 hδ
  have hval_lt : rescaledValueFun ε μ δ (c / cBar) < psiMobius' μ (Real.exp (-ε / δ)) := by
    rw [rescaledValueFun_eq_psiMobius']
    exact psiMobius'_strictAnti hμ0 hμ1 (Real.exp_pos _).le (Real.exp_lt_exp.mpr harg)
  let E₀ : ℝ := Real.exp (-ε / δ)
  have hd₀ : 0 < (1 - μ) * E₀ + 1 + μ := psiMobius'_denom_pos hμ0 hμ1 (Real.exp_pos _).le
  have hB_eq : contactNoiseBound ε μ δ = (E₀ + 1) / ((1 - μ) * E₀ + 1 + μ) := by
    rw [contactNoiseBound_def]; exact abs_of_pos (div_pos (by linarith [Real.exp_pos (-ε / δ)]) hd₀)
  have h1_sub : 1 - psiMobius' μ E₀ = (E₀ + 1) / ((1 - μ) * E₀ + 1 + μ) := by
    change 1 - -μ * (E₀ - 1) / ((1 - μ) * E₀ + 1 + μ) = _
    rw [one_sub_div hd₀.ne', div_eq_div_iff hd₀.ne' hd₀.ne']; ring
  have hη_ge : -contactNoiseBound ε μ δ ≤ η := (abs_le.mp hη).1
  rw [show c - rescaledValueFun ε μ δ (c / cBar) * c + η * c =
    (1 - rescaledValueFun ε μ δ (c / cBar) + η) * c by ring]
  exact mul_pos (by linarith) hc

/-- Unrescaled ($\epsilon = 1$) microscopic contact positivity under
$|\eta| \le \mathrm{contactNoiseBound}\;1\;\mu\;\delta$. -/
theorem contactPost_pos {μ δ cBar c η : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ)
    (hcBar : 0 < cBar) (hc : 0 < c) (hη : |η| ≤ contactNoiseBound 1 μ δ) :
    0 < contactPost μ δ cBar c η := by
  rw [← rescaledContactPost_one_left]
  exact rescaledContactPost_pos zero_lt_one hμ0 hμ1 hδ hcBar hc hη

/-- Centered uniform contact noise on $[-B, B]$ ($B > 0$) has mean zero. -/
theorem integral_id_uniformMeasure_symm {B : ℝ} (hB : 0 < B) :
    ∫ η, η ∂TauCeti.Probability.uniformMeasure (-B) B = 0 := by
  rw [TauCeti.Probability.integral_id_uniformMeasure (by linarith : -B < B)]; ring

/-- Centered uniform contact noise on $[-B, B]$ ($B > 0$) has variance $B^2 / 3$. -/
theorem variance_id_uniformMeasure_symm {B : ℝ} (hB : 0 < B) :
    variance id (TauCeti.Probability.uniformMeasure (-B) B) = B ^ 2 / 3 := by
  rw [TauCeti.Probability.variance_id_uniformMeasure (by linarith : -B < B)]; ring

/-- Conservation of total agent mass ($\varphi \equiv 1$) for the weak linear Boltzmann contact
operator. -/
theorem contactLinearBoltzmannRHS_const_one (χ : ℝ → ℝ) (cStar : ℝ → ℝ → ℝ)
    (Pη : Measure ℝ) (h : ℝ → ℝ) :
    contactLinearBoltzmannRHS χ cStar Pη h (fun _ ↦ 1) = 0 := by
  rw [contactLinearBoltzmannRHS_def]; simp

/-- Evolution rate of the first contact moment ($\varphi = \mathrm{id}$) under the weak linear
Boltzmann contact operator with centered fluctuations. -/
theorem contactLinearBoltzmannRHS_id {ε μ δ cBar : ℝ} {χ h : ℝ → ℝ} {Pη : Measure ℝ}
    [IsProbabilityMeasure Pη] (hInt_η : Integrable id Pη) (hMean_η : ∫ η, η ∂Pη = 0)
    (hInt_drift : IntegrableOn (fun c ↦ χ c * rescaledValueFun ε μ δ (c / cBar) * c * h c) (Ioi 0))
    (hInt_base : IntegrableOn (fun c ↦ χ c * c * h c) (Ioi 0)) :
    contactLinearBoltzmannRHS χ (rescaledContactPost ε μ δ cBar) Pη h id =
      -∫ c in Ioi (0 : ℝ), χ c * rescaledValueFun ε μ δ (c / cBar) * c * h c := by
  rw [contactLinearBoltzmannRHS_def]; simp only [id_eq]
  set C₀ : ℝ := ∫ c in Ioi (0 : ℝ), χ c * rescaledValueFun ε μ δ (c / cBar) * c * h c
  set M₀ : ℝ := ∫ c in Ioi (0 : ℝ), χ c * c * h c
  have hfn_eq : (fun η ↦ ∫ c in Ioi (0 : ℝ), χ c * (rescaledContactPost ε μ δ cBar c η - c) * h c) =
      fun η : ℝ ↦ -C₀ + η * M₀ := by
    ext η
    have hfun : (fun c ↦ χ c * (rescaledContactPost ε μ δ cBar c η - c) * h c) =
        fun c ↦ -(χ c * rescaledValueFun ε μ δ (c / cBar) * c * h c) + η * (χ c * c * h c) := by
      ext c; rw [rescaledContactPost_def]; ring
    have hadd : ∫ c in Ioi (0 : ℝ), (-(χ c * rescaledValueFun ε μ δ (c / cBar) * c * h c) +
        η * (χ c * c * h c)) =
        (∫ c in Ioi (0 : ℝ), -(χ c * rescaledValueFun ε μ δ (c / cBar) * c * h c)) +
          ∫ c in Ioi (0 : ℝ), η * (χ c * c * h c) :=
      integral_add hInt_drift.neg (hInt_base.const_mul η)
    rw [hfun, hadd, integral_neg, integral_const_mul]
  have hadd2 : ∫ η, (-C₀ + η * M₀) ∂Pη = (∫ _ : ℝ, -C₀ ∂Pη) + ∫ η, η * M₀ ∂Pη :=
    integral_add (integrable_const (-C₀)) (hInt_η.mul_const M₀)
  rw [hfn_eq, hadd2, integral_const, probReal_univ, one_smul, integral_mul_const]
  change -C₀ + (∫ η, η ∂Pη) * M₀ = -C₀
  rw [hMean_η, zero_mul, add_zero]

/-- Concrete witness of non-conservation of the mean contact count ($\varphi = \mathrm{id}$) for a
normalized probability density on $(0, \infty)$ under the linear Boltzmann contact operator. -/
theorem exists_contactLinearBoltzmannRHS_id_ne_zero {ε μ δ cBar α β B : ℝ}
    (hε : 0 < ε) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ) (hcBar : 0 < cBar)
    (hα : 0 < α) (hB : 0 < B) :
    ∃ h : ℝ → ℝ, (∀ c, 0 ≤ h c) ∧ (∫ c in Ioi (0 : ℝ), h c) = 1 ∧
      contactLinearBoltzmannRHS (contactCollisionKernel α β) (rescaledContactPost ε μ δ cBar)
        (TauCeti.Probability.uniformMeasure (-B) B) h id ≠ 0 := by
  let S : Set ℝ := Ioo (2 * cBar) (3 * cBar)
  let h : ℝ → ℝ := S.indicator fun _ ↦ cBar⁻¹
  refine ⟨h, fun c ↦ indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hcBar.le) c, ?_, ?_⟩
  · have hsub : S ⊆ Ioi (0 : ℝ) := fun c hc ↦ lt_trans (by positivity) hc.1
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
      setIntegral_const, Real.volume_real_Ioo, smul_eq_mul,
      show 3 * cBar - 2 * cBar = cBar by ring, max_eq_left hcBar.le]
    exact mul_inv_cancel₀ hcBar.ne'
  · have hsub : S ⊆ Ioi (0 : ℝ) := fun c hc ↦ lt_trans (by positivity) hc.1
    have hcont_drift : ContinuousOn (fun c ↦
        contactCollisionKernel α β c * rescaledValueFun ε μ δ (c / cBar) * c * cBar⁻¹)
        (Icc (2 * cBar) (3 * cBar)) := by
      intro c hc
      have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc.1
      have hd_ne : (1 - μ) * Real.exp (ε * ((c / cBar) ^ (-δ) - 1) / δ) + 1 + μ ≠ 0 := by
        nlinarith [Real.exp_pos (ε * ((c / cBar) ^ (-δ) - 1) / δ)]
      have hc_ker : ContinuousAt (contactCollisionKernel α β) c := by
        change ContinuousAt (fun x ↦ contactCollisionKernel α β x) c
        simp_rw [contactCollisionKernel_apply]
        exact (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hc_pos.ne')).mul
          continuousAt_const
      have hc_arg : ContinuousAt (fun x ↦ ε * ((x / cBar) ^ (-δ) - 1) / δ) c :=
        (((ContinuousAt.rpow (continuousAt_id.div_const cBar) continuousAt_const
          (Or.inl (div_pos hc_pos hcBar).ne')).sub continuousAt_const).const_mul ε).div_const δ
      have hc_exp := Real.continuous_exp.continuousAt.comp hc_arg
      have hc_val : ContinuousAt (fun x ↦ rescaledValueFun ε μ δ (x / cBar)) c := by
        simp_rw [rescaledValueFun_def]
        exact (continuousAt_const.mul (hc_exp.sub continuousAt_const)).div
          (((continuousAt_const.mul hc_exp).add continuousAt_const).add continuousAt_const) hd_ne
      exact (((hc_ker.mul hc_val).mul continuousAt_id).mul continuousAt_const).continuousWithinAt
    have hcont_base : ContinuousOn (fun c ↦ contactCollisionKernel α β c * c * cBar⁻¹)
        (Icc (2 * cBar) (3 * cBar)) := by
      intro c hc
      have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc.1
      have hc_ker : ContinuousAt (contactCollisionKernel α β) c := by
        change ContinuousAt (fun x ↦ contactCollisionKernel α β x) c
        simp_rw [contactCollisionKernel_apply]
        exact (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hc_pos.ne')).mul
          continuousAt_const
      exact ((hc_ker.mul continuousAt_id).mul continuousAt_const).continuousWithinAt
    have hint_drift : IntegrableOn (fun c ↦ contactCollisionKernel α β c *
        rescaledValueFun ε μ δ (c / cBar) * c * h c) (Ioi 0) := by
      have heq : (fun c ↦ contactCollisionKernel α β c *
          rescaledValueFun ε μ δ (c / cBar) * c * h c) =
          S.indicator (fun c ↦ contactCollisionKernel α β c *
            rescaledValueFun ε μ δ (c / cBar) * c * cBar⁻¹) := by
        ext c; by_cases hc : c ∈ S <;> simp [h, hc]
      rw [heq, IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left hsub]
      exact hcont_drift.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_base : IntegrableOn (fun c ↦ contactCollisionKernel α β c * c * h c) (Ioi 0) := by
      have heq : (fun c ↦ contactCollisionKernel α β c * c * h c) =
          S.indicator (fun c ↦ contactCollisionKernel α β c * c * cBar⁻¹) := by
        ext c; by_cases hc : c ∈ S <;> simp [h, hc]
      rw [heq, IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left hsub]
      exact hcont_base.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-B) B) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith : -B < B)
    have hInt_η : Integrable id (TauCeti.Probability.uniformMeasure (-B) B) :=
      TauCeti.Probability.integrable_uniformMeasure
        (continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    rw [contactLinearBoltzmannRHS_id hInt_η (integral_id_uniformMeasure_symm hB)
      hint_drift hint_base]
    have heq : (fun c ↦ contactCollisionKernel α β c *
        rescaledValueFun ε μ δ (c / cBar) * c * h c) =
        S.indicator (fun c ↦ contactCollisionKernel α β c *
          rescaledValueFun ε μ δ (c / cBar) * c * cBar⁻¹) := by
      ext c; by_cases hc : c ∈ S <;> simp [h, hc]
    rw [heq, setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub]
    have hval2_pos : 0 < rescaledValueFun ε μ δ 2 := by
      have h1 : rescaledValueFun ε μ δ 1 = 0 := by
        rw [rescaledValueFun_def]; simp
      rw [← h1, rescaledValueFun_eq_psiMobius', rescaledValueFun_eq_psiMobius']
      refine psiMobius'_strictAnti hμ0 hμ1 (Real.exp_pos _).le (Real.exp_lt_exp.mpr ?_)
      have hpow2 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos hδ)
      simp only [Real.one_rpow, sub_self, mul_zero, zero_div]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε (sub_neg.mpr hpow2)) hδ
    let m : ℝ := min ((2 * cBar) ^ β) ((3 * cBar) ^ β) * α * rescaledValueFun ε μ δ 2 * 2
    have hm_pos : 0 < m :=
      mul_pos (mul_pos (mul_pos (lt_min (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_pos_of_pos (by positivity) _)) hα) hval2_pos) (by norm_num)
    have hle_on : ∀ c ∈ S, m ≤ contactCollisionKernel α β c *
        rescaledValueFun ε μ δ (c / cBar) * c * cBar⁻¹ := fun c hc ↦ by
      have hc_pos : 0 < c := by linarith [hc.1]
      have hc_div : 2 < c / cBar := (lt_div_iff₀ hcBar).mpr hc.1
      have hval_ge : rescaledValueFun ε μ δ 2 ≤ rescaledValueFun ε μ δ (c / cBar) := by
        rw [rescaledValueFun_eq_psiMobius', rescaledValueFun_eq_psiMobius']
        refine (psiMobius'_strictAnti hμ0 hμ1 (Real.exp_pos _).le (Real.exp_lt_exp.mpr ?_)).le
        have hlt := Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 2) hc_div (neg_neg_of_pos hδ)
        exact div_lt_div_of_pos_right (by nlinarith) hδ
      have hpow_ge : min ((2 * cBar) ^ β) ((3 * cBar) ^ β) ≤ c ^ β := by
        rcases le_or_gt 0 β with hβ | hβ
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by positivity) hc.1.le hβ)
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le hβ.le)
      simp only [contactCollisionKernel_apply]; dsimp only [m]
      have h2 : min ((2 * cBar) ^ β) ((3 * cBar) ^ β) * α * rescaledValueFun ε μ δ 2 ≤
          c ^ β * α * rescaledValueFun ε μ δ (c / cBar) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hpow_ge hα.le) hval_ge hval2_pos.le
          (mul_nonneg (Real.rpow_nonneg hc_pos.le _) hα.le)
      have hcc : 2 ≤ c * cBar⁻¹ := by rw [← div_eq_mul_inv]; exact hc_div.le
      have hnn : 0 ≤ c ^ β * α * rescaledValueFun ε μ δ (c / cBar) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hc_pos.le _) hα.le) (hval2_pos.le.trans hval_ge)
      calc _ ≤ c ^ β * α * rescaledValueFun ε μ δ (c / cBar) * (c * cBar⁻¹) :=
            mul_le_mul h2 hcc (by norm_num) hnn
        _ = _ := by ring
    have hint_ge := setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
      (hcont_drift.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo hle_on
    rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul,
      show 3 * cBar - 2 * cBar = cBar by ring, max_eq_left hcBar.le] at hint_ge
    linarith [lt_of_lt_of_le (mul_pos hcBar hm_pos) hint_ge]

/-- Expected microscopic contact increment
$\langle c' - c \rangle = -\Psi_\delta^\epsilon(c/\bar c) c$ under centered noise. -/
theorem integral_rescaledContactPost_sub {ε μ δ cBar c : ℝ} {Pη : Measure ℝ}
    [IsProbabilityMeasure Pη] (hInt : Integrable id Pη) (hMean : ∫ η, η ∂Pη = 0) :
    ∫ η, (rescaledContactPost ε μ δ cBar c η - c) ∂Pη = -rescaledValueFun ε μ δ (c / cBar) * c := by
  have hfun : (fun η ↦ rescaledContactPost ε μ δ cBar c η - c) =
      fun η ↦ -rescaledValueFun ε μ δ (c / cBar) * c + c * η := by
    ext η; rw [rescaledContactPost_def]; ring
  have hadd : ∫ η, (-rescaledValueFun ε μ δ (c / cBar) * c + c * η) ∂Pη =
      (∫ _ : ℝ, -rescaledValueFun ε μ δ (c / cBar) * c ∂Pη) + ∫ η, c * η ∂Pη :=
    integral_add (integrable_const _) (hInt.const_mul c)
  rw [hfun, hadd, integral_const, probReal_univ, one_smul, integral_const_mul, hMean, mul_zero,
    add_zero]

/-- Second moment of the microscopic contact increment
$\langle (c' - c)^2 \rangle = (\Psi_\delta^\epsilon(c/\bar c))^2 c^2 + \epsilon \nu^2 c^2$ under
centered noise with variance $\epsilon \nu^2$. -/
theorem integral_rescaledContactPost_sub_sq {ε μ δ cBar c ν : ℝ} {Pη : Measure ℝ}
    [IsProbabilityMeasure Pη] (hInt : Integrable id Pη) (hInt2 : Integrable (fun η ↦ η ^ 2) Pη)
    (hMean : ∫ η, η ∂Pη = 0) (hVar : variance id Pη = ε * ν ^ 2) :
    ∫ η, (rescaledContactPost ε μ δ cBar c η - c) ^ 2 ∂Pη =
      rescaledValueFun ε μ δ (c / cBar) ^ 2 * c ^ 2 + ε * ν ^ 2 * c ^ 2 := by
  have hsq : ∫ η, η ^ 2 ∂Pη = ε * ν ^ 2 := by
    have hv := variance_eq_integral (μ := Pη) aemeasurable_id
    simp only [id_eq, hMean, sub_zero] at hv; linarith
  let A : ℝ := -rescaledValueFun ε μ δ (c / cBar) * c
  have hfun : (fun η ↦ (rescaledContactPost ε μ δ cBar c η - c) ^ 2) =
      fun η ↦ (A ^ 2 + (2 * A * c) * η) + c ^ 2 * η ^ 2 := by
    ext η; dsimp only [A]; rw [rescaledContactPost_def]; ring
  have hadd1 : ∫ η, ((A ^ 2 + (2 * A * c) * η) + c ^ 2 * η ^ 2) ∂Pη =
      (∫ η, (A ^ 2 + (2 * A * c) * η) ∂Pη) + ∫ η, c ^ 2 * η ^ 2 ∂Pη :=
    integral_add ((integrable_const _).add (hInt.const_mul _)) (hInt2.const_mul _)
  have hadd2 : ∫ η, (A ^ 2 + (2 * A * c) * η) ∂Pη =
      (∫ _ : ℝ, A ^ 2 ∂Pη) + ∫ η, (2 * A * c) * η ∂Pη :=
    integral_add (integrable_const _) (hInt.const_mul _)
  rw [hfun, hadd1, hadd2, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_const_mul, hMean, hsq]
  dsimp only [A]; ring

/-- Quasi-invariant grazing limit
$\lim_{\epsilon \to 0} \frac{1}{\epsilon} \Psi_\delta^\epsilon(c / \bar c) =
\frac{\mu}{2\delta}(1 - (\bar c / c)^\delta)$ for $\delta > 0$, $\bar c > 0$, $c > 0$. -/
theorem tendsto_rescaledValueFun_div_eps {μ δ cBar c : ℝ} (hμ : μ ≠ -1) (hδ : 0 < δ)
    (hcBar : 0 < cBar) (hc : 0 < c) :
    Tendsto (fun ε ↦ rescaledValueFun ε μ δ (c / cBar) / ε) (𝓝[≠] 0)
      (𝓝 ((μ / (2 * δ)) * (1 - (cBar / c) ^ δ))) := by
  let a : ℝ := ((c / cBar) ^ (-δ) - 1) / δ
  let g : ℝ → ℝ := fun ε ↦ rescaledValueFun ε μ δ (c / cBar)
  have hd0 : (1 - μ) * (1 : ℝ) + 1 + μ ≠ 0 := by intro h0; apply hμ; linarith
  have hexp : HasDerivAt (fun ε ↦ Real.exp (ε * ((c / cBar) ^ (-δ) - 1) / δ)) a 0 := by
    simpa [a] using (((hasDerivAt_id (0 : ℝ)).mul_const ((c / cBar) ^ (-δ) - 1)).div_const δ).exp
  have hg : HasDerivAt g ((μ / (2 * δ)) * (1 - (cBar / c) ^ δ)) 0 := by
    have heq : g = (psiMobius' μ ∘ fun ε ↦ Real.exp (ε * ((c / cBar) ^ (-δ) - 1) / δ)) := by
      ext ε; exact rescaledValueFun_eq_psiMobius' ε μ δ (c / cBar)
    rw [heq]
    have h0 : Real.exp ((0 : ℝ) * ((c / cBar) ^ (-δ) - 1) / δ) = 1 := by simp
    have hm : HasDerivAt (psiMobius' μ) (-2 * μ / ((1 - μ) * 1 + 1 + μ) ^ 2)
        (Real.exp ((0 : ℝ) * ((c / cBar) ^ (-δ) - 1) / δ)) := by
      rw [h0]; exact hasDerivAt_psiMobius' hd0
    refine (hm.comp (0 : ℝ) hexp).congr_deriv ?_
    have hrpow : (c / cBar) ^ (-δ) = (cBar / c) ^ δ := by
      rw [Real.rpow_neg (div_pos hc hcBar).le, ← Real.inv_rpow (div_pos hc hcBar).le, inv_div]
    rw [show (1 - μ) * 1 + 1 + μ = 2 by ring]
    dsimp only [a]; rw [hrpow]; field_simp [hδ.ne']; ring
  refine (hasDerivAt_iff_tendsto_slope_zero.mp hg).congr fun ε ↦ ?_
  simp only [g, zero_add, rescaledValueFun_zero_left, sub_zero, smul_eq_mul, inv_mul_eq_div]

private lemma taylor1d_pointwise_bound {φ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hφ : ContDiff ℝ 3 φ) (hB : ∀ x, ‖iteratedFDeriv ℝ 3 φ x‖ ≤ M) (c Δc : ℝ) :
    |φ (c + Δc) - φ c - (deriv φ c * Δc + (1 / 2) * iteratedDeriv 2 φ c * Δc ^ 2)| ≤
      (M / 2) * |Δc| ^ 3 := by
  let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Δc
  let g : ℝ → ℝ := fun t ↦ φ (c + t * Δc)
  have hL : g = (fun x ↦ φ (c + x)) ∘ L := by ext t; simp [g, L, smul_eq_mul]
  have hLnorm : ‖L‖ ≤ |Δc| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg Δc) fun t ↦ ?_
    simp only [L, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      smul_eq_mul, Real.norm_eq_abs, abs_mul, mul_comm]
    exact le_rfl
  have hgCd : ContDiff ℝ 3 g := by
    rw [hL]; exact (hφ.comp (contDiff_const.add contDiff_id)).comp L.contDiff
  have hg3 : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 3 g (Icc 0 1) t‖ ≤ M * |Δc| ^ 3 := by
    intro t ht
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hgCd.contDiffAt (x := t)) ht,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hL]
    have hcd_shift : ContDiff ℝ 3 (fun x ↦ φ (c + x)) :=
      hφ.comp (contDiff_const (c := c) |>.add contDiff_id)
    have hle := L.norm_iteratedFDeriv_comp_right_le hcd_shift t (i := 3) (by norm_num)
    rw [iteratedFDeriv_comp_add_left] at hle
    exact hle.trans (mul_le_mul (hB _) (pow_le_pow_left₀ (norm_nonneg _) hLnorm 3)
      (by positivity) hM)
  have hrem := taylor_mean_remainder_bound hgCd.contDiffOn
    (right_mem_Icc.mpr zero_le_one) hg3
  have hg0 : taylorWithinEval g 2 (Icc 0 1) 0 1 =
      φ c + (deriv φ c * Δc + (1 / 2) * iteratedDeriv 2 φ c * Δc ^ 2) := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    have hg1 : iteratedDeriv 1 g 0 = deriv φ c * Δc := by
      rw [iteratedDeriv_one]
      have hlin : HasDerivAt (fun t : ℝ ↦ c + t * Δc) Δc 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const Δc).const_add c
      have hd := (hφ.contDiffAt.differentiableAt (by norm_num)).hasDerivAt.comp 0 hlin
      simpa [g, Function.comp_def] using hd.deriv
    have hg2 : iteratedDeriv 2 g 0 = iteratedDeriv 2 φ c * Δc ^ 2 := by
      have heq_d1 : deriv g = fun t ↦ deriv φ (c + t * Δc) * Δc := by
        ext t
        have hlin : HasDerivAt (fun s : ℝ ↦ c + s * Δc) Δc t := by
          simpa using ((hasDerivAt_id t).mul_const Δc).const_add c
        exact ((hφ.contDiffAt.differentiableAt (by norm_num)).hasDerivAt.comp t hlin).deriv
      have hd_cont : DifferentiableAt ℝ (deriv φ) (c + 0 * Δc) := by
        have hbase : DifferentiableAt ℝ (deriv φ) c :=
          (((contDiff_succ_iff_deriv.mp (hφ.of_le (m := 2) (by norm_num))).2.2).contDiffAt
            (x := c)).differentiableAt one_ne_zero
        simpa using hbase
      have hlin0 : HasDerivAt (fun t : ℝ ↦ c + t * Δc) Δc 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const Δc).const_add c
      have h2 := (hd_cont.hasDerivAt.comp 0 hlin0).mul_const Δc
      rw [iteratedDeriv_succ, iteratedDeriv_one, heq_d1]
      have hval : deriv (fun t ↦ deriv φ (c + t * Δc) * Δc) 0 = deriv (deriv φ) c * Δc * Δc := by
        simpa using h2.deriv
      rw [hval, iteratedDeriv_succ, iteratedDeriv_one]; ring
    have hw1 := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hgCd.of_le (m := 1) (by norm_num)).contDiffAt (x := 0)) (left_mem_Icc.mpr zero_le_one)
    have hw2 := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hgCd.of_le (m := 2) (by norm_num)).contDiffAt (x := 0)) (left_mem_Icc.mpr zero_le_one)
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, Nat.factorial_one, one_pow, sub_zero, Nat.factorial_two,
      Nat.cast_ofNat, smul_eq_mul]
    rw [hw1, hw2, hg1, hg2]
    simp only [g, zero_mul, add_zero]; ring
  rw [hg0] at hrem
  rw [show g 1 = φ (c + Δc) by simp [g], Real.norm_eq_abs, sub_add_eq_sub_sub] at hrem
  refine hrem.trans_eq ?_; norm_num [Nat.factorial]; ring

private lemma tendsto_contact_grazing_core {Pη : ℝ → Measure ℝ}
    [∀ ε, IsProbabilityMeasure (Pη ε)] {c ν M Cη Vlim : ℝ} {V : ℝ → ℝ} {φ : ℝ → ℝ}
    (hM : 0 ≤ M) (hφ : ContDiff ℝ 3 φ)
    (hB : ∀ x, ‖iteratedFDeriv ℝ 3 φ x‖ ≤ M)
    (hV : Tendsto (fun ε ↦ V ε / ε) (𝓝[>] 0) (𝓝 Vlim))
    (hIntφ : ∀ ε ∈ Ioc (0 : ℝ) 1,
      Integrable (fun η ↦ φ (c - V ε * c + η * c) - φ c) (Pη ε))
    (hηLp : ∀ ε ∈ Ioc (0 : ℝ) 1, MemLp id 3 (Pη ε))
    (hη1 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ η, η ∂(Pη ε) = 0)
    (hη2 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ η, η ^ 2 ∂(Pη ε) = ε * ν ^ 2)
    (hη3 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ η, |η| ^ 3 ∂(Pη ε) ≤ Cη * ε ^ (3 / 2 : ℝ)) :
    Tendsto (fun ε ↦ (∫ η, (φ (c - V ε * c + η * c) - φ c) ∂(Pη ε)) / ε) (𝓝[>] 0)
      (𝓝 (-deriv φ c * (Vlim * c) + (ν ^ 2 / 2) * iteratedDeriv 2 φ c * c ^ 2)) := by
  let main : ℝ → ℝ := fun ε ↦
    -deriv φ c * (V ε / ε * c) +
      (1 / 2) * iteratedDeriv 2 φ c * (ε * (V ε / ε) ^ 2 * c ^ 2 + ν ^ 2 * c ^ 2)
  have hmain_lim : Tendsto main (𝓝[>] 0)
      (𝓝 (-deriv φ c * (Vlim * c) + (ν ^ 2 / 2) * iteratedDeriv 2 φ c * c ^ 2)) := by
    have hterm1 : Tendsto (fun ε ↦ -deriv φ c * (V ε / ε * c)) (𝓝[>] 0)
        (𝓝 (-deriv φ c * (Vlim * c))) := tendsto_const_nhds.mul (hV.mul tendsto_const_nhds)
    have h0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hterm2 : Tendsto (fun ε ↦ (1 / 2) * iteratedDeriv 2 φ c *
        (ε * (V ε / ε) ^ 2 * c ^ 2 + ν ^ 2 * c ^ 2))
        (𝓝[>] 0) (𝓝 ((ν ^ 2 / 2) * iteratedDeriv 2 φ c * c ^ 2)) := by
      have hsq : Tendsto (fun ε ↦ ε * (V ε / ε) ^ 2 * c ^ 2 + ν ^ 2 * c ^ 2) (𝓝[>] 0)
          (𝓝 (0 * Vlim ^ 2 * c ^ 2 + ν ^ 2 * c ^ 2)) :=
        ((h0.mul (hV.pow 2)).mul tendsto_const_nhds).add tendsto_const_nhds
      have heq : (1 / 2) * iteratedDeriv 2 φ c * (0 * Vlim ^ 2 * c ^ 2 + ν ^ 2 * c ^ 2) =
          (ν ^ 2 / 2) * iteratedDeriv 2 φ c * c ^ 2 := by ring
      rw [← heq]; exact tendsto_const_nhds.mul hsq
    exact hterm1.add hterm2
  let A1 : ℝ := |Vlim| + 1
  have hA1_nn : 0 ≤ A1 := by dsimp only [A1]; positivity
  let K1 : ℝ := 2 * M * ((A1 * |c|) ^ 3 + |c| ^ 3 * Cη)
  have hK1_lim : Tendsto (fun ε : ℝ ↦ K1 * ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).rpow_const_nhds_zero (by norm_num)
    simpa using tendsto_const_nhds.mul h0
  have hA1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |V ε / ε| ≤ A1 :=
    (hV.abs.eventually (Iio_mem_nhds (by dsimp only [A1]; linarith))).mono fun _ h ↦ h.le
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |(∫ η, (φ (c - V ε * c + η * c) - φ c) ∂(Pη ε)) / ε - main ε| ≤
        K1 * ε ^ (1 / 2 : ℝ) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hA1] with ε hε hA1ε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε ≤ 1 := hε.2
    have hL1 : Integrable (fun η : ℝ ↦ η) (Pη ε) :=
      (hηLp ε hε).mono_exponent (by norm_num) |>.integrable le_rfl
    have hL2 : Integrable (fun η : ℝ ↦ η ^ 2) (Pη ε) :=
      (hηLp ε hε).mono_exponent (by norm_num) |>.integrable_sq
    have hL3 : Integrable (fun η : ℝ ↦ |η| ^ 3) (Pη ε) :=
      ((hηLp ε hε).integrable_norm_rpow (by norm_num) (by norm_num)).congr
        (Filter.Eventually.of_forall fun η ↦ by simp [Real.norm_eq_abs])
    let dc : ℝ → ℝ := fun η ↦ (c - V ε * c + η * c) - c
    let T : ℝ → ℝ := fun η ↦ deriv φ c * dc η + (1 / 2) * iteratedDeriv 2 φ c * dc η ^ 2
    have hdc_int : Integrable dc (Pη ε) := by
      have hpt : dc = fun η ↦ -V ε * c + c * η := by ext η; dsimp only [dc]; ring
      rw [hpt]; exact (integrable_const _).add (hL1.const_mul c)
    have hdc2_int : Integrable (fun η ↦ dc η ^ 2) (Pη ε) := by
      let A := -V ε * c
      have hpt : (fun η ↦ dc η ^ 2) = fun η ↦ (A ^ 2 + 2 * A * c * η) + c ^ 2 * η ^ 2 := by
        ext η; dsimp only [dc, A]; ring
      rw [hpt]; exact ((integrable_const _).add (hL1.const_mul _)).add (hL2.const_mul _)
    have hT_int : Integrable T (Pη ε) := (hdc_int.const_mul _).add (hdc2_int.const_mul _)
    have h1 : ∫ η, dc η ∂(Pη ε) = -V ε * c := by
      have hpt : dc = fun η ↦ -V ε * c + c * η := by ext η; dsimp only [dc]; ring
      rw [hpt, integral_add (integrable_const _) (hL1.const_mul c), integral_const, probReal_univ,
        one_smul, integral_const_mul, hη1 ε hε, mul_zero, add_zero]
    have h2 : ∫ η, dc η ^ 2 ∂(Pη ε) = V ε ^ 2 * c ^ 2 + ε * ν ^ 2 * c ^ 2 := by
      let A := -V ε * c
      have hpt : (fun η ↦ dc η ^ 2) = fun η ↦ (A ^ 2 + (2 * A * c) * η) + c ^ 2 * η ^ 2 := by
        ext η; dsimp only [dc, A]; ring
      have hadd1 : ∫ η, ((A ^ 2 + (2 * A * c) * η) + c ^ 2 * η ^ 2) ∂(Pη ε) =
          (∫ η, (A ^ 2 + (2 * A * c) * η) ∂(Pη ε)) + ∫ η, c ^ 2 * η ^ 2 ∂(Pη ε) :=
        integral_add ((integrable_const _).add (hL1.const_mul _)) (hL2.const_mul _)
      have hadd2 : ∫ η, (A ^ 2 + (2 * A * c) * η) ∂(Pη ε) =
          (∫ _ : ℝ, A ^ 2 ∂(Pη ε)) + ∫ η, (2 * A * c) * η ∂(Pη ε) :=
        integral_add (integrable_const _) (hL1.const_mul _)
      rw [hpt, hadd1, hadd2, integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_const_mul, hη1 ε hε, hη2 ε hε]
      dsimp only [A]; ring
    have hT_eq : ∫ η, T η ∂(Pη ε) = ε * main ε := by
      dsimp only [T]
      rw [integral_add (hdc_int.const_mul _) (hdc2_int.const_mul _),
        integral_const_mul, integral_const_mul, h1, h2]
      dsimp only [main]; field_simp [hε0.ne']
    have hInt_eps : Integrable (fun η ↦ φ (c + dc η) - φ c) (Pη ε) :=
      (hIntφ ε hε).congr (Filter.Eventually.of_forall fun η ↦ by dsimp only [dc]; ring_nf)
    have hdiff_eq : (∫ η, (φ (c - V ε * c + η * c) - φ c) ∂(Pη ε)) / ε - main ε =
        (∫ η, ((φ (c + dc η) - φ c) - T η) ∂(Pη ε)) / ε := by
      have hF : (fun η ↦ φ (c - V ε * c + η * c) - φ c) = fun η ↦ φ (c + dc η) - φ c :=
        funext fun η ↦ by dsimp only [dc]; ring_nf
      rw [hF, integral_sub hInt_eps hT_int, hT_eq]
      field_simp [hε0.ne']
    have hdc3_pt : ∀ η, |dc η| ^ 3 ≤ 4 * ((A1 * |c|) ^ 3 * ε ^ 3 + |c| ^ 3 * |η| ^ 3) := by
      intro η
      have hdc_abs : |dc η| ≤ A1 * |c| * ε + |c| * |η| := by
        have heq : dc η = -(V ε / ε) * ε * c + η * c := by
          dsimp only [dc]; field_simp [hε0.ne']; ring
        rw [heq]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_neg, abs_of_pos hε0]
          calc |V ε / ε| * ε * |c| ≤ A1 * ε * |c| := by gcongr
            _ = A1 * |c| * ε := by ring
        · rw [abs_mul, mul_comm]
      have hsum : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) :=
        fun x y hx hy ↦ by nlinarith [sq_nonneg (x - y), mul_nonneg hx hy]
      calc |dc η| ^ 3 ≤ (A1 * |c| * ε + |c| * |η|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hdc_abs 3
        _ ≤ 4 * ((A1 * |c| * ε) ^ 3 + (|c| * |η|) ^ 3) :=
            hsum _ _ (by positivity) (by positivity)
        _ = 4 * ((A1 * |c|) ^ 3 * ε ^ 3 + |c| ^ 3 * |η| ^ 3) := by ring
    have hMaj_int : Integrable (fun η ↦ 2 * M * ((A1 * |c|) ^ 3 * ε ^ 3 + |c| ^ 3 * |η| ^ 3))
        (Pη ε) := ((integrable_const _).add (hL3.const_mul _)).const_mul _
    rw [hdiff_eq, abs_div, abs_of_pos hε0, div_le_iff₀ hε0]
    have hmono := (norm_integral_le_integral_norm _).trans
      (integral_mono (hInt_eps.sub hT_int).norm hMaj_int fun η ↦ by
        rw [Real.norm_eq_abs]
        exact ((taylor1d_pointwise_bound hM hφ hB c (dc η)).trans
          (mul_le_mul_of_nonneg_left (hdc3_pt η) (by positivity))).trans_eq (by ring))
    rw [Real.norm_eq_abs] at hmono
    refine hmono.trans ?_
    rw [integral_const_mul,
      integral_add (f := fun _ : ℝ ↦ (A1 * |c|) ^ 3 * ε ^ 3) (g := fun η ↦ |c| ^ 3 * |η| ^ 3)
        (integrable_const _) (hL3.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have hε3_le : ε ^ (3 : ℕ) ≤ ε ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ε 3]
      calc ε ^ ((3 : ℕ) : ℝ) = ε ^ (3 / 2 : ℝ) * ε ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add hε0]; norm_num
        _ ≤ ε ^ (3 / 2 : ℝ) * 1 := by gcongr; exact Real.rpow_le_one hε0.le hε1 (by norm_num)
        _ = ε ^ (3 / 2 : ℝ) := mul_one _
    have hη_le : ∫ η, |η| ^ 3 ∂(Pη ε) ≤ Cη * ε ^ (3 / 2 : ℝ) := hη3 ε hε
    calc 2 * M * ((A1 * |c|) ^ 3 * ε ^ 3 + |c| ^ 3 * ∫ η, |η| ^ 3 ∂(Pη ε))
        ≤ 2 * M * ((A1 * |c|) ^ 3 * ε ^ (3 / 2 : ℝ) + |c| ^ 3 * (Cη * ε ^ (3 / 2 : ℝ))) := by
          gcongr
      _ = (K1 * ε ^ (1 / 2 : ℝ)) * ε := by
          rw [mul_assoc K1 _ ε, ← Real.rpow_add_one hε0.ne',
            show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
          dsimp only [K1]; ring
  have hrem_bd : Tendsto (fun ε ↦
      ((∫ η, (φ (c - V ε * c + η * c) - φ c) ∂(Pη ε)) / ε) - main ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hK1_lim.neg : Tendsto (fun ε ↦ -(K1 * ε ^ (1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 0))
      hK1_lim
      (hbound.mono fun _ h ↦ (abs_le.mp h).1)
      (hbound.mono fun _ h ↦ (abs_le.mp h).2)
  have htot := hmain_lim.add hrem_bd
  rw [add_zero] at htot
  exact htot.congr fun ε ↦ by ring

/-- One-dimensional quasi-invariant grazing limit ($\delta > 0$):
$\lim_{\epsilon \to 0^+} \frac{1}{\epsilon} \mathbb{E}[\varphi(c') - \varphi(c)] =
-\varphi'(c) \frac{\mu}{2\delta}(1 - (\bar c / c)^\delta) c + \frac{\nu^2}{2}\varphi''(c) c^2$.
-/
theorem tendsto_contact_expected_increment_div_eps {Pη : ℝ → Measure ℝ}
    [∀ ε, IsProbabilityMeasure (Pη ε)] {μ δ cBar c ν M Cη : ℝ} {φ : ℝ → ℝ}
    (hμ : μ ≠ -1) (hδ : 0 < δ) (hcBar : 0 < cBar) (hc : 0 < c) (hM : 0 ≤ M)
    (hφ : ContDiff ℝ 3 φ) (hB : ∀ x, ‖iteratedFDeriv ℝ 3 φ x‖ ≤ M)
    (hIntφ : ∀ ε ∈ Ioc (0 : ℝ) 1,
      Integrable (fun η ↦ φ (rescaledContactPost ε μ δ cBar c η) - φ c) (Pη ε))
    (hηLp : ∀ ε ∈ Ioc (0 : ℝ) 1, MemLp id 3 (Pη ε))
    (hη1 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ η, η ∂(Pη ε) = 0)
    (hη2 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ η, η ^ 2 ∂(Pη ε) = ε * ν ^ 2)
    (hη3 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ η, |η| ^ 3 ∂(Pη ε) ≤ Cη * ε ^ (3 / 2 : ℝ)) :
    Tendsto (fun ε ↦ (∫ η, (φ (rescaledContactPost ε μ δ cBar c η) - φ c) ∂(Pη ε)) / ε)
      (𝓝[>] 0)
      (𝓝 (-deriv φ c * ((μ / (2 * δ)) * (1 - (cBar / c) ^ δ) * c) +
        (ν ^ 2 / 2) * iteratedDeriv 2 φ c * c ^ 2)) := by
  simp_rw [rescaledContactPost_def] at hIntφ ⊢
  exact tendsto_contact_grazing_core hM hφ hB
    ((tendsto_rescaledValueFun_div_eps hμ hδ hcBar hc).mono_left
      (nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ hx.ne'))
    hIntφ hηLp hη1 hη2 hη3

/-! ### Degenerate δ = 0 rescaled value function and grazing limit -/

/-- Rescaled microscopic contact update in the degenerate $\delta = 0$ case:
$c' = c - \Psi_0^\epsilon(c / \bar c) c + \eta_\epsilon c$. -/
noncomputable def degenerateContactPost (ε μ cBar c η : ℝ) : ℝ :=
  c - degenerateValueFun ε μ (c / cBar) * c + η * c

theorem degenerateContactPost_def (ε μ cBar c η : ℝ) :
    degenerateContactPost ε μ cBar c η =
      c - degenerateValueFun ε μ (c / cBar) * c + η * c := by rfl

/-- Algebraic equivalence between `degenerateValueFun` and the positive-exponent form:
$\Psi_0^\epsilon(s) = \frac{\mu}{1-\mu}\frac{s^\epsilon - 1}{\frac{1+\mu}{1-\mu} s^\epsilon + 1}$.
-/
theorem degenerateValueFun_eq_posPow {ε μ s : ℝ} (hμ : μ ≠ 1) (hs : 0 < s) :
    degenerateValueFun ε μ s =
      (μ / (1 - μ)) * (s ^ ε - 1) / (((1 + μ) / (1 - μ)) * s ^ ε + 1) := by
  rw [degenerateValueFun_def, Real.rpow_neg hs.le]
  have hsε : s ^ ε ≠ 0 := (Real.rpow_pos_of_pos hs ε).ne'
  have h1m : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  field_simp [hsε, h1m]; ring

/-- Strict two-sided bounds
$-\mu / (1 - \mu) < \Psi_0^\epsilon(s) < \mu / (1 + \mu)$ for all $\mu \in (0, 1)$, $s > 0$,
and $\epsilon \in \mathbb{R}$. -/
theorem degenerateValueFun_strict_bounds {ε μ s : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hs : 0 < s) :
    -μ / (1 - μ) < degenerateValueFun ε μ s ∧ degenerateValueFun ε μ s < μ / (1 + μ) := by
  rw [degenerateValueFun_def]
  have hpow : 0 < s ^ (-ε) := Real.rpow_pos_of_pos hs _
  have hd : 0 < (1 - μ) * s ^ (-ε) + 1 + μ := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ (by linarith) hd]; nlinarith
  · rw [div_lt_div_iff₀ hd (by linarith)]; nlinarith

/-- Strict positivity $c' > 0$ for the degenerate ($\delta = 0$) microscopic contact update under
the uniform fluctuation bound $|\eta| \le (1 + \mu)^{-1}$. -/
theorem degenerateContactPost_pos {ε μ cBar c η : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hcBar : 0 < cBar) (hc : 0 < c) (hη : |η| ≤ (1 + μ)⁻¹) :
    0 < degenerateContactPost ε μ cBar c η := by
  rw [degenerateContactPost_def]
  have hlt := (degenerateValueFun_strict_bounds (ε := ε) hμ0 hμ1 (div_pos hc hcBar)).2
  have hη_ge : -(1 + μ)⁻¹ ≤ η := (abs_le.mp hη).1
  have hsum : 0 < 1 - degenerateValueFun ε μ (c / cBar) + η := by
    have heq : 1 - μ / (1 + μ) = (1 + μ)⁻¹ := by field_simp [(by linarith : 1 + μ ≠ 0)]; ring
    linarith
  rw [show c - degenerateValueFun ε μ (c / cBar) * c + η * c =
    (1 - degenerateValueFun ε μ (c / cBar) + η) * c by ring]
  exact mul_pos hsum hc

private lemma hasDerivAt_const_rpow_neg_zero {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x : ℝ ↦ a ^ (-x)) (-Real.log a) 0 := by
  have heq : (fun x : ℝ ↦ a ^ (-x)) = fun x : ℝ ↦ Real.exp (-x * Real.log a) := by
    ext x; rw [Real.rpow_def_of_pos ha]; ring_nf
  rw [heq]
  exact (((hasDerivAt_neg (0 : ℝ)).mul_const (Real.log a)).exp).congr_deriv (by simp)

/-- Quasi-invariant grazing limit for the degenerate $\delta = 0$ value function:
$\lim_{\epsilon \to 0} \frac{1}{\epsilon} \Psi_0^\epsilon(c / \bar c) =
\frac{\mu}{2}\ln(c / \bar c)$. -/
theorem tendsto_degenerateValueFun_div_eps {μ cBar c : ℝ} (hμ : μ ≠ -1) (hcBar : 0 < cBar)
    (hc : 0 < c) :
    Tendsto (fun ε ↦ degenerateValueFun ε μ (c / cBar) / ε) (𝓝[≠] 0)
      (𝓝 ((μ / 2) * Real.log (c / cBar))) := by
  have hpow := hasDerivAt_const_rpow_neg_zero (div_pos hc hcBar)
  have hd0 : (1 - μ) * (1 : ℝ) + 1 + μ ≠ 0 := by intro h0; apply hμ; linarith
  have heq : (fun ε ↦ degenerateValueFun ε μ (c / cBar)) =
      psiMobius' μ ∘ fun ε : ℝ ↦ (c / cBar) ^ (-ε) := by
    ext ε; rw [degenerateValueFun_def]; rfl
  have hm : HasDerivAt (psiMobius' μ) (-2 * μ / ((1 - μ) * 1 + 1 + μ) ^ 2)
      ((c / cBar) ^ (-(0 : ℝ))) := by simpa using hasDerivAt_psiMobius' hd0
  have hg : HasDerivAt (fun ε ↦ degenerateValueFun ε μ (c / cBar))
      ((μ / 2) * Real.log (c / cBar)) 0 := by
    rw [heq]
    exact (hm.comp (0 : ℝ) hpow).congr_deriv (by
      rw [show (1 - μ) * 1 + 1 + μ = 2 by ring]; ring)
  have hg0 : degenerateValueFun 0 μ (c / cBar) = 0 := by simp [degenerateValueFun_def]
  refine (hasDerivAt_iff_tendsto_slope_zero.mp hg).congr fun ε ↦ ?_
  simp only [zero_add, hg0, sub_zero, smul_eq_mul, inv_mul_eq_div]

/-- Continuity of the asymptotic contact drift as $\delta \to 0$:
$\lim_{\delta \to 0} \Phi_\delta(c) = \Phi_0(c)$. -/
theorem tendsto_asymptoticContactDrift_nhdsNE_zero (μ cBar c : ℝ) (hcBar : 0 < cBar)
    (hc : 0 < c) :
    Tendsto (fun δ ↦ asymptoticContactDrift μ δ cBar c) (𝓝[≠] 0)
      (𝓝 (asymptoticContactDrift μ 0 cBar c)) := by
  have hpow : HasDerivAt (fun δ : ℝ ↦ 1 - (c / cBar) ^ (-δ)) (Real.log (c / cBar)) 0 := by
    simpa using (hasDerivAt_const_rpow_neg_zero (div_pos hc hcBar)).const_sub 1
  have hlim : Tendsto (fun δ : ℝ ↦ (1 - (c / cBar) ^ (-δ)) / δ) (𝓝[≠] 0)
      (𝓝 (Real.log (c / cBar))) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hpow).congr fun _ ↦ by
      simp [zero_add, smul_eq_mul, inv_mul_eq_div]
  rw [asymptoticContactDrift_zero]
  refine ((tendsto_const_nhds.mul hlim :
    Tendsto (fun δ : ℝ ↦ ((μ / 2) * c) * ((1 - (c / cBar) ^ (-δ)) / δ)) (𝓝[≠] 0)
      (𝓝 ((μ / 2) * c * Real.log (c / cBar)))).congr' ?_).trans_eq (by ring)
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : δ ≠ 0)
  rw [asymptoticContactDrift_of_ne_zero hδ]; ring

/-- Expected microscopic contact increment at $\delta = 0$ under centered noise. -/
theorem integral_degenerateContactPost_sub {ε μ cBar c : ℝ} {Pη : Measure ℝ}
    [IsProbabilityMeasure Pη] (hInt : Integrable id Pη) (hMean : ∫ η, η ∂Pη = 0) :
    ∫ η, (degenerateContactPost ε μ cBar c η - c) ∂Pη =
      -degenerateValueFun ε μ (c / cBar) * c := by
  have hInt' : Integrable (fun η : ℝ ↦ η) Pη := hInt
  have hfun : (fun η ↦ degenerateContactPost ε μ cBar c η - c) =
      fun η ↦ -degenerateValueFun ε μ (c / cBar) * c + c * η := by
    ext η; rw [degenerateContactPost_def]; ring
  rw [hfun, integral_add (integrable_const _) (hInt'.const_mul c),
    integral_const, probReal_univ, one_smul, integral_const_mul, hMean, mul_zero, add_zero]

/-- Second moment of the microscopic contact increment at $\delta = 0$ under variance
$\epsilon \nu^2$. -/
theorem integral_degenerateContactPost_sub_sq {ε μ cBar c ν : ℝ} {Pη : Measure ℝ}
    [IsProbabilityMeasure Pη] (hInt : Integrable id Pη) (hInt2 : Integrable (fun η ↦ η ^ 2) Pη)
    (hMean : ∫ η, η ∂Pη = 0) (hVar : variance id Pη = ε * ν ^ 2) :
    ∫ η, (degenerateContactPost ε μ cBar c η - c) ^ 2 ∂Pη =
      degenerateValueFun ε μ (c / cBar) ^ 2 * c ^ 2 + ε * ν ^ 2 * c ^ 2 := by
  have hInt' : Integrable (fun η : ℝ ↦ η) Pη := hInt
  have hsq : ∫ η, η ^ 2 ∂Pη = ε * ν ^ 2 := by
    have hv := variance_eq_integral (μ := Pη) aemeasurable_id
    simp only [id_eq, hMean, sub_zero] at hv; linarith
  let A : ℝ := -degenerateValueFun ε μ (c / cBar) * c
  have hfun : (fun η ↦ (degenerateContactPost ε μ cBar c η - c) ^ 2) =
      fun η ↦ (A ^ 2 + (2 * A * c) * η) + c ^ 2 * η ^ 2 := by
    ext η; dsimp only [A]; rw [degenerateContactPost_def]; ring
  have hadd1 : ∫ η, ((A ^ 2 + (2 * A * c) * η) + c ^ 2 * η ^ 2) ∂Pη =
      (∫ η, (A ^ 2 + (2 * A * c) * η) ∂Pη) + ∫ η, c ^ 2 * η ^ 2 ∂Pη :=
    integral_add ((integrable_const _).add (hInt'.const_mul _)) (hInt2.const_mul _)
  have hadd2 : ∫ η, (A ^ 2 + (2 * A * c) * η) ∂Pη =
      (∫ _ : ℝ, A ^ 2 ∂Pη) + ∫ η, (2 * A * c) * η ∂Pη :=
    integral_add (integrable_const _) (hInt'.const_mul _)
  rw [hfun, hadd1, hadd2, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_const_mul, hMean, hsq]
  dsimp only [A]; ring

/-- One-dimensional quasi-invariant grazing limit in the degenerate $\delta = 0$ case:
$\lim_{\epsilon \to 0^+} \frac{1}{\epsilon}\mathbb{E}[\varphi(c') - \varphi(c)] =
-\varphi'(c) \frac{\mu}{2}\ln(c / \bar c) c + \frac{\nu^2}{2}\varphi''(c) c^2$. -/
theorem tendsto_degenerate_contact_expected_increment_div_eps {Pη : ℝ → Measure ℝ}
    [∀ ε, IsProbabilityMeasure (Pη ε)] {μ cBar c ν M Cη : ℝ} {φ : ℝ → ℝ}
    (hμ : μ ≠ -1) (hcBar : 0 < cBar) (hc : 0 < c) (hM : 0 ≤ M)
    (hφ : ContDiff ℝ 3 φ) (hB : ∀ x, ‖iteratedFDeriv ℝ 3 φ x‖ ≤ M)
    (hIntφ : ∀ ε ∈ Ioc (0 : ℝ) 1,
      Integrable (fun η ↦ φ (degenerateContactPost ε μ cBar c η) - φ c) (Pη ε))
    (hηLp : ∀ ε ∈ Ioc (0 : ℝ) 1, MemLp id 3 (Pη ε))
    (hη1 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ η, η ∂(Pη ε) = 0)
    (hη2 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ η, η ^ 2 ∂(Pη ε) = ε * ν ^ 2)
    (hη3 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∫ η, |η| ^ 3 ∂(Pη ε) ≤ Cη * ε ^ (3 / 2 : ℝ)) :
    Tendsto (fun ε ↦ (∫ η, (φ (degenerateContactPost ε μ cBar c η) - φ c) ∂(Pη ε)) / ε)
      (𝓝[>] 0)
      (𝓝 (-deriv φ c * ((μ / 2) * Real.log (c / cBar) * c) +
        (ν ^ 2 / 2) * iteratedDeriv 2 φ c * c ^ 2)) := by
  simp_rw [degenerateContactPost_def] at hIntφ ⊢
  exact tendsto_contact_grazing_core hM hφ hB
    ((tendsto_degenerateValueFun_div_eps hμ hcBar hc).mono_left
      (nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ hx.ne'))
    hIntφ hηLp hη1 hη2 hη3

end Papers.arxiv_2307_00906
