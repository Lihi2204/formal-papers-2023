module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Dazhi He, Liang
   Qian, Yin Xu, Meixia Tao, Wenjun Zhang, "CDDM: Channel Denoising Diffusion Models for
   Wireless Communications", arXiv:2305.09161 (v1), https://arxiv.org/abs/2305.09161. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09161.MarkovPosterior
public import PaperLib.InformationTheory.KullbackLeibler.VariationalEntropy
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# CDDM Variational Upper Bound and KL Loss Reduction

This module formalizes the variational upper bound decomposition and Rao–Blackwellized Gaussian
KL objective reduction in Sections II.B and II.C of Tong Wu, Zhiyong Chen, Dazhi He, Liang Qian,
Yin Xu, Meixia Tao, and Wenjun Zhang, *CDDM: Channel Denoising Diffusion Models for Wireless
Communications*, building on the exact Markov Bayes reverse posterior in `MarkovPosterior.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_09161

open MeasureTheory ProbabilityTheory InformationTheory
open scoped MatrixOrder NNReal ENNReal BigOperators RealInnerProductSpace

section VariationalUpperBound

/-- Variational upper bound on negative log-evidence `-log p_\theta(\mathbf{x}_0 \mid \mathbf{h_r})`
defined as `-InformationTheory.variationalELBO m pJoint q` (`\label{var-bound}`). -/
def variationalNegLogUpperBound {α : Type*} [MeasurableSpace α]
    (m : Measure α) (pJoint q : α → ℝ) : ℝ :=
  -InformationTheory.variationalELBO m pJoint q

theorem variationalNegLogUpperBound_def {α : Type*} [MeasurableSpace α]
    (m : Measure α) (pJoint q : α → ℝ) :
    variationalNegLogUpperBound m pJoint q = -InformationTheory.variationalELBO m pJoint q := by
  dsimp [variationalNegLogUpperBound]

/-- Exact KL gap identity for the variational upper bound (`\label{var-bound}`). -/
theorem neg_log_marginal_add_klDiv_eq_variationalUpperBound {α : Type*} [MeasurableSpace α]
    (m : Measure α) [SigmaFinite m] (pJoint q : α → ℝ) (hp_nonneg : ∀ z, 0 ≤ pJoint z)
    (hp_int : Integrable pJoint m) (hZ_pos : 0 < ∫ z, pJoint z ∂m)
    (hq_nonneg : ∀ z, 0 ≤ q z) (hq_one : ∫ z, q z ∂m = 1)
    (hq_ac : ∀ᵐ z ∂m, q z ≠ 0 → pJoint z ≠ 0)
    (hq_log_q : Integrable (fun z ↦ q z * Real.log (q z)) m)
    (hq_log_p : Integrable (fun z ↦ q z * Real.log (pJoint z)) m) :
    variationalNegLogUpperBound m pJoint q =
      -Real.log (∫ z, pJoint z ∂m) +
        (klDiv (m.withDensity fun z ↦ ENNReal.ofReal (q z))
          (m.withDensity fun z ↦ ENNReal.ofReal (pJoint z / ∫ x, pJoint x ∂m))).toReal := by
  have hde := log_marginal_eq_klDiv_add_variationalELBO m pJoint q hp_nonneg hp_int hZ_pos
    hq_nonneg hq_one hq_ac hq_log_q hq_log_p
  rw [variationalNegLogUpperBound_def]; linarith

/-- Measure-theoretic variational upper bound (`\label{var-bound}`):
`-log (∫ z, pJoint z ∂m) ≤ variationalNegLogUpperBound m pJoint q`. -/
theorem neg_log_marginal_le_variationalUpperBound {α : Type*} [MeasurableSpace α]
    (m : Measure α) [SigmaFinite m] (pJoint q : α → ℝ) (hp_nonneg : ∀ z, 0 ≤ pJoint z)
    (hp_int : Integrable pJoint m) (hZ_pos : 0 < ∫ z, pJoint z ∂m)
    (hq_nonneg : ∀ z, 0 ≤ q z) (hq_one : ∫ z, q z ∂m = 1)
    (hq_ac : ∀ᵐ z ∂m, q z ≠ 0 → pJoint z ≠ 0)
    (hq_log_q : Integrable (fun z ↦ q z * Real.log (q z)) m)
    (hq_log_p : Integrable (fun z ↦ q z * Real.log (pJoint z)) m) :
    -Real.log (∫ z, pJoint z ∂m) ≤ variationalNegLogUpperBound m pJoint q := by
  rw [variationalNegLogUpperBound_def]
  exact neg_le_neg (variationalELBO_le_log_marginal m pJoint q hp_nonneg hp_int hZ_pos
    hq_nonneg hq_one hq_ac hq_log_q hq_log_p)

private lemma integrable_sum_of_mem {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_of_mem {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ ω, ∑ i ∈ s, f i ω ∂ν = ∑ i ∈ s, ∫ ω, f i ω ∂ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_of_mem s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Integral decomposition of the trajectory variational upper bound over latent path space `Ω`,
separating `L_y`, `L_0` (`t = 1`), `L_m`, and `t ∈ {2, ..., m}` (`\label{var-bound}`). -/
theorem variationalUpperBound_kl_decomposition {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (m : ℕ) (hm : 1 ≤ m) (q_joint p_joint q_yr p_yr q_xm p_xm : Ω → ℝ)
    (q_step p_step : ℕ → Ω → ℝ)
    (hq_joint : ∀ ω, q_joint ω = q_yr ω * q_xm ω * ∏ t ∈ Finset.Icc 2 m, q_step t ω)
    (hp_joint : ∀ ω, p_joint ω = p_yr ω * p_xm ω * ∏ t ∈ Finset.Icc 1 m, p_step t ω)
    (hq_yr : ∀ ω, 0 < q_yr ω) (hp_yr : ∀ ω, 0 < p_yr ω)
    (hq_xm : ∀ ω, 0 < q_xm ω) (hp_xm : ∀ ω, 0 < p_xm ω)
    (hq_step : ∀ t ∈ Finset.Icc 2 m, ∀ ω, 0 < q_step t ω)
    (hp_step : ∀ t ∈ Finset.Icc 1 m, ∀ ω, 0 < p_step t ω)
    (hint_yr : Integrable (fun ω ↦ q_joint ω * Real.log (q_yr ω / p_yr ω)) ν)
    (hint_p1 : Integrable (fun ω ↦ q_joint ω * (-Real.log (p_step 1 ω))) ν)
    (hint_xm : Integrable (fun ω ↦ q_joint ω * Real.log (q_xm ω / p_xm ω)) ν)
    (hint_step : ∀ t ∈ Finset.Icc 2 m,
      Integrable (fun ω ↦ q_joint ω * Real.log (q_step t ω / p_step t ω)) ν) :
    ∫ ω, q_joint ω * (-Real.log (p_joint ω / q_joint ω)) ∂ν =
      (∫ ω, q_joint ω * Real.log (q_yr ω / p_yr ω) ∂ν) +
      (∫ ω, q_joint ω * (-Real.log (p_step 1 ω)) ∂ν) +
      (∫ ω, q_joint ω * Real.log (q_xm ω / p_xm ω) ∂ν) +
      ∑ t ∈ Finset.Icc 2 m, ∫ ω, q_joint ω * Real.log (q_step t ω / p_step t ω) ∂ν := by
  have hpoint :
      (fun ω ↦ q_joint ω * (-Real.log (p_joint ω / q_joint ω))) = fun ω ↦
        (q_joint ω * Real.log (q_yr ω / p_yr ω) + q_joint ω * (-Real.log (p_step 1 ω)) +
          q_joint ω * Real.log (q_xm ω / p_xm ω)) +
        ∑ t ∈ Finset.Icc 2 m, q_joint ω * Real.log (q_step t ω / p_step t ω) := by
    funext ω
    have hid := elbo_pointwise_log_ratio_identity m hm (hq_yr ω) (hp_yr ω) (hq_xm ω) (hp_xm ω)
      (fun t ht ↦ hq_step t ht ω) (fun t ht ↦ hp_step t ht ω)
    dsimp only at hid
    rw [hq_joint ω, hp_joint ω, hid]
    simp only [mul_add, mul_sub, Finset.mul_sum]
    ring
  have hint12 : Integrable (fun ω ↦
      q_joint ω * Real.log (q_yr ω / p_yr ω) + q_joint ω * (-Real.log (p_step 1 ω))) ν :=
    hint_yr.add hint_p1
  have hint123 : Integrable (fun ω ↦
      (q_joint ω * Real.log (q_yr ω / p_yr ω) + q_joint ω * (-Real.log (p_step 1 ω))) +
        q_joint ω * Real.log (q_xm ω / p_xm ω)) ν :=
    hint12.add hint_xm
  rw [hpoint, integral_add hint123 (integrable_sum_of_mem (Finset.Icc 2 m) _ hint_step),
    integral_add hint12 hint_xm, integral_add hint_yr hint_p1,
    integral_sum_of_mem (Finset.Icc 2 m) _ hint_step]

private lemma integral_density_comp_eq_integral_marginal {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {ν : Measure Ω} {μ : Measure α}
    {q_joint : Ω → ℝ} (hq_nn : ∀ ω, 0 ≤ q_joint ω) (hq_int : Integrable q_joint ν)
    {π : Ω → α} (hπ : Measurable π)
    {q_marg : α → ℝ} (hqm_nn : ∀ x, 0 ≤ q_marg x) (hqm_int : Integrable q_marg μ)
    (hmarg : (ν.withDensity fun ω ↦ ENNReal.ofReal (q_joint ω)).map π =
      μ.withDensity fun x ↦ ENNReal.ofReal (q_marg x))
    {f : α → ℝ} (hf_meas : Measurable f) :
    ∫ ω, q_joint ω * f (π ω) ∂ν = ∫ x, q_marg x * f x ∂μ := by
  let Q : Measure Ω := ν.withDensity fun ω ↦ ENNReal.ofReal (q_joint ω)
  have hQ_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (q_joint ω)) ν :=
    hq_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hQ_top : ∀ᵐ ω ∂ν, ENNReal.ofReal (q_joint ω) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hμ_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (q_marg x)) μ :=
    hqm_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hμ_top : ∀ᵐ x ∂μ, ENNReal.ofReal (q_marg x) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have h1 : ∫ ω, f (π ω) ∂Q = ∫ ω, q_joint ω * f (π ω) ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hQ_meas hQ_top]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [ENNReal.toReal_ofReal (hq_nn ω)])
  have h2 : ∫ x, f x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (q_marg x)) =
      ∫ x, q_marg x * f x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hμ_meas hμ_top]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal (hqm_nn x)])
  rw [← h1, ← integral_map hπ.aemeasurable hf_meas.aestronglyMeasurable, hmarg, h2]

/-- Companion Radon–Nikodym corollary rewriting the variational upper bound into
`InformationTheory.densityRelEntropy` (`L_y + E_Q[L_0] + E_Q[L_m] + ∑_{t=2}^m E_Q[L_{t-1}]`). -/
theorem variationalUpperBound_densityRelEntropy_decomposition
    {Ω α_yr α_xm α_step : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α_yr] [MeasurableSpace α_xm] [MeasurableSpace α_step]
    (ν : Measure Ω) (ν_yr : Measure α_yr) (ν_xm : Measure α_xm) (ν_step : ℕ → Measure α_step)
    (m : ℕ) (hm : 1 ≤ m)
    (π_yr : Ω → α_yr) (π_xm : Ω → α_xm) (π_step : ℕ → Ω → α_step)
    (hπ_yr : Measurable π_yr) (hπ_xm : Measurable π_xm)
    (hπ_step : ∀ t ∈ Finset.Icc 2 m, Measurable (π_step t))
    (q_joint p_joint : Ω → ℝ) (p_step1 : Ω → ℝ)
    (q_bar_yr p_bar_yr : α_yr → ℝ) (q_bar_xm p_bar_xm : α_xm → ℝ)
    (q_bar_step p_bar_step : ℕ → α_step → ℝ)
    (hq_nn : ∀ ω, 0 ≤ q_joint ω) (hq_int : Integrable q_joint ν)
    (hq_joint : ∀ ω, q_joint ω =
      q_bar_yr (π_yr ω) * q_bar_xm (π_xm ω) *
        ∏ t ∈ Finset.Icc 2 m, q_bar_step t (π_step t ω))
    (hp_joint : ∀ ω, p_joint ω =
      p_bar_yr (π_yr ω) * p_bar_xm (π_xm ω) *
        (p_step1 ω * ∏ t ∈ Finset.Icc 2 m, p_bar_step t (π_step t ω)))
    (hq_bar_yr_pos : ∀ y, 0 < q_bar_yr y) (hp_bar_yr_pos : ∀ y, 0 < p_bar_yr y)
    (hq_bar_xm_pos : ∀ x, 0 < q_bar_xm x) (hp_bar_xm_pos : ∀ x, 0 < p_bar_xm x)
    (hp_step1_pos : ∀ ω, 0 < p_step1 ω)
    (hq_bar_step_pos : ∀ t ∈ Finset.Icc 2 m, ∀ x, 0 < q_bar_step t x)
    (hp_bar_step_pos : ∀ t ∈ Finset.Icc 2 m, ∀ x, 0 < p_bar_step t x)
    (hq_bar_yr_meas : Measurable q_bar_yr) (hp_bar_yr_meas : Measurable p_bar_yr)
    (hq_bar_xm_meas : Measurable q_bar_xm) (hp_bar_xm_meas : Measurable p_bar_xm)
    (hq_bar_step_meas : ∀ t ∈ Finset.Icc 2 m, Measurable (q_bar_step t))
    (hp_bar_step_meas : ∀ t ∈ Finset.Icc 2 m, Measurable (p_bar_step t))
    (hq_bar_yr_int : Integrable q_bar_yr ν_yr) (hq_bar_xm_int : Integrable q_bar_xm ν_xm)
    (hq_bar_step_int : ∀ t ∈ Finset.Icc 2 m, Integrable (q_bar_step t) (ν_step t))
    (hmarg_yr : (ν.withDensity fun ω ↦ ENNReal.ofReal (q_joint ω)).map π_yr =
      ν_yr.withDensity fun y ↦ ENNReal.ofReal (q_bar_yr y))
    (hmarg_xm : (ν.withDensity fun ω ↦ ENNReal.ofReal (q_joint ω)).map π_xm =
      ν_xm.withDensity fun x ↦ ENNReal.ofReal (q_bar_xm x))
    (hmarg_step : ∀ t ∈ Finset.Icc 2 m,
      (ν.withDensity fun ω ↦ ENNReal.ofReal (q_joint ω)).map (π_step t) =
        (ν_step t).withDensity fun x ↦ ENNReal.ofReal (q_bar_step t x))
    (hint_yr : Integrable (fun ω ↦
      q_joint ω * Real.log (q_bar_yr (π_yr ω) / p_bar_yr (π_yr ω))) ν)
    (hint_p1 : Integrable (fun ω ↦ q_joint ω * (-Real.log (p_step1 ω))) ν)
    (hint_xm : Integrable (fun ω ↦
      q_joint ω * Real.log (q_bar_xm (π_xm ω) / p_bar_xm (π_xm ω))) ν)
    (hint_step : ∀ t ∈ Finset.Icc 2 m,
      Integrable (fun ω ↦
        q_joint ω * Real.log (q_bar_step t (π_step t ω) / p_bar_step t (π_step t ω))) ν) :
    variationalNegLogUpperBound ν p_joint q_joint =
      InformationTheory.densityRelEntropy ν_yr q_bar_yr p_bar_yr +
      (∫ ω, (-Real.log (p_step1 ω)) ∂(ν.withDensity fun ω ↦ ENNReal.ofReal (q_joint ω))) +
      InformationTheory.densityRelEntropy ν_xm q_bar_xm p_bar_xm +
      ∑ t ∈ Finset.Icc 2 m,
        InformationTheory.densityRelEntropy (ν_step t) (q_bar_step t) (p_bar_step t) := by
  let p_step : ℕ → Ω → ℝ := fun t ω ↦ if t = 1 then p_step1 ω else p_bar_step t (π_step t ω)
  have hp1_eq : p_step 1 = p_step1 := by funext ω; simp [p_step]
  have hp_tail_eq : ∀ t ∈ Finset.Icc 2 m, ∀ ω, p_step t ω = p_bar_step t (π_step t ω) := by
    intro t ht ω; have ht1 : t ≠ 1 := by have := (Finset.mem_Icc.mp ht).1; omega
    simp [p_step, ht1]
  have hp_joint' : ∀ ω, p_joint ω =
      p_bar_yr (π_yr ω) * p_bar_xm (π_xm ω) * ∏ t ∈ Finset.Icc 1 m, p_step t ω := by
    intro ω
    have h1_mem : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
    have herase : (Finset.Icc 1 m).erase 1 = Finset.Icc 2 m := by
      ext t; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [hp_joint ω, ← Finset.mul_prod_erase _ _ h1_mem, herase, hp1_eq]
    congr 2; exact Finset.prod_congr rfl fun t ht ↦ (hp_tail_eq t ht ω).symm
  have hp_step_pos : ∀ t ∈ Finset.Icc 1 m, ∀ ω, 0 < p_step t ω := by
    intro t ht ω
    by_cases ht1 : t = 1
    · subst ht1; rw [hp1_eq]; exact hp_step1_pos ω
    · have ht2 : t ∈ Finset.Icc 2 m :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega, (Finset.mem_Icc.mp ht).2⟩
      rw [hp_tail_eq t ht2 ω]; exact hp_bar_step_pos t ht2 _
  have hdecomp := variationalUpperBound_kl_decomposition ν m hm
    q_joint p_joint (fun ω ↦ q_bar_yr (π_yr ω)) (fun ω ↦ p_bar_yr (π_yr ω))
    (fun ω ↦ q_bar_xm (π_xm ω)) (fun ω ↦ p_bar_xm (π_xm ω))
    (fun t ω ↦ q_bar_step t (π_step t ω)) p_step
    hq_joint hp_joint' (fun _ ↦ hq_bar_yr_pos _) (fun _ ↦ hp_bar_yr_pos _)
    (fun _ ↦ hq_bar_xm_pos _) (fun _ ↦ hp_bar_xm_pos _)
    (fun t ht _ ↦ hq_bar_step_pos t ht _) hp_step_pos
    hint_yr (by simpa only [hp1_eq] using hint_p1) hint_xm
    (fun t ht ↦ (hint_step t ht).congr (ae_of_all _ fun ω ↦ by dsimp only; rw [hp_tail_eq t ht ω]))
  have hub : variationalNegLogUpperBound ν p_joint q_joint =
      ∫ ω, q_joint ω * (-Real.log (p_joint ω / q_joint ω)) ∂ν := by
    rw [variationalNegLogUpperBound_def, variationalELBO_def, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; ring)
  have hyr_eq : ∫ ω, q_joint ω * Real.log (q_bar_yr (π_yr ω) / p_bar_yr (π_yr ω)) ∂ν =
      InformationTheory.densityRelEntropy ν_yr q_bar_yr p_bar_yr := by
    rw [InformationTheory.densityRelEntropy_def]
    exact integral_density_comp_eq_integral_marginal hq_nn hq_int hπ_yr
      (fun y ↦ (hq_bar_yr_pos y).le) hq_bar_yr_int hmarg_yr
      (Real.measurable_log.comp (hq_bar_yr_meas.div hp_bar_yr_meas))
  have hxm_eq : ∫ ω, q_joint ω * Real.log (q_bar_xm (π_xm ω) / p_bar_xm (π_xm ω)) ∂ν =
      InformationTheory.densityRelEntropy ν_xm q_bar_xm p_bar_xm := by
    rw [InformationTheory.densityRelEntropy_def]
    exact integral_density_comp_eq_integral_marginal hq_nn hq_int hπ_xm
      (fun x ↦ (hq_bar_xm_pos x).le) hq_bar_xm_int hmarg_xm
      (Real.measurable_log.comp (hq_bar_xm_meas.div hp_bar_xm_meas))
  have hp1_int_eq : ∫ ω, q_joint ω * (-Real.log (p_step 1 ω)) ∂ν =
      ∫ ω, (-Real.log (p_step1 ω)) ∂(ν.withDensity fun ω ↦ ENNReal.ofReal (q_joint ω)) := by
    have hQ_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (q_joint ω)) ν :=
      hq_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hQ_top : ∀ᵐ ω ∂ν, ENNReal.ofReal (q_joint ω) < ∞ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul₀ hQ_meas hQ_top]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [ENNReal.toReal_ofReal (hq_nn ω), hp1_eq])
  have hstep_eq : ∀ t ∈ Finset.Icc 2 m,
      ∫ ω, q_joint ω * Real.log (q_bar_step t (π_step t ω) / p_step t ω) ∂ν =
        InformationTheory.densityRelEntropy (ν_step t) (q_bar_step t) (p_bar_step t) := by
    intro t ht
    rw [InformationTheory.densityRelEntropy_def]
    have heq := integral_density_comp_eq_integral_marginal hq_nn hq_int (hπ_step t ht)
      (fun x ↦ (hq_bar_step_pos t ht x).le) (hq_bar_step_int t ht) (hmarg_step t ht)
      (Real.measurable_log.comp ((hq_bar_step_meas t ht).div (hp_bar_step_meas t ht)))
    have hlhs : ∫ ω, q_joint ω * Real.log (q_bar_step t (π_step t ω) / p_step t ω) ∂ν =
        ∫ ω, q_joint ω * (Real.log ∘ (q_bar_step t / p_bar_step t)) (π_step t ω) ∂ν :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by simp [hp_tail_eq t ht ω])
    rw [hlhs, heq]; rfl
  rw [hub, hdecomp, hyr_eq, hp1_int_eq, hxm_eq, Finset.sum_congr rfl hstep_eq]

end VariationalUpperBound

section RaoBlackwellizedKLReduction

/-- Parameterized reverse diffusion mean `\mathbf{\mu}_\theta(\mathbf{x}_t, \mathbf{h_r}, t)`. -/
def markovReverseMean {κ : Type*} [Fintype κ] [DecidableEq κ]
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r : EuclideanSpace ℝ κ) (t : ℕ) (x_t : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  (Real.sqrt (α t))⁻¹ •
    (x_t - ((1 - α t) / Real.sqrt (1 - alphaBar α t)) • W_n.toEuclideanLin (ε_θ x_t h_r t))

theorem markovReverseMean_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r : EuclideanSpace ℝ κ) (t : ℕ) (x_t : EuclideanSpace ℝ κ) :
    markovReverseMean α W_n ε_θ h_r t x_t =
      (Real.sqrt (α t))⁻¹ •
        (x_t - ((1 - α t) / Real.sqrt (1 - alphaBar α t)) •
          W_n.toEuclideanLin (ε_θ x_t h_r t)) := by
  dsimp [markovReverseMean]

/-- Parameterized reverse Gaussian transition kernel
`p_\theta(\mathbf{x}_{t-1} \mid \mathbf{x}_t, \mathbf{h_r}) =
\mathcal{N}(\mathbf{\mu}_\theta(\mathbf{x}_t, \mathbf{h_r}, t), \tilde{\beta}_t \mathbf{W_n}^2)`. -/
def markovReverseKernel {κ : Type*} [Fintype κ] [DecidableEq κ]
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r : EuclideanSpace ℝ κ) (t : ℕ) (x_t : EuclideanSpace ℝ κ) :
    Measure (EuclideanSpace ℝ κ) :=
  multivariateGaussian (markovReverseMean α W_n ε_θ h_r t x_t)
    (markovPosteriorVar α t • W_n ^ 2)

theorem markovReverseKernel_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (h_r : EuclideanSpace ℝ κ) (t : ℕ) (x_t : EuclideanSpace ℝ κ) :
    markovReverseKernel α W_n ε_θ h_r t x_t =
      multivariateGaussian (markovReverseMean α W_n ε_θ h_r t x_t)
        (markovPosteriorVar α t • W_n ^ 2) := by
  dsimp [markovReverseKernel]

/-- Exact mean difference along `x_t = forwardDirect α W_n t x_0 ε` (`1 ≤ t ≤ T`). -/
theorem markovPosteriorMean_forwardDirect_sub_markovReverseMean
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    {T t : ℕ} (hα : IsValidNoiseSchedule α T) (ht1 : 1 ≤ t) (htT : t ≤ T)
    (x_0 h_r ε : EuclideanSpace ℝ κ) :
    let x_t := forwardDirect α W_n t x_0 ε
    markovPosteriorMean α t x_t x_0 - markovReverseMean α W_n ε_θ h_r t x_t =
      ((1 - α t) / (Real.sqrt (α t) * Real.sqrt (1 - alphaBar α t))) •
        W_n.toEuclideanLin (ε_θ x_t h_r t - ε) := by
  intro x_t
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hα' := (isValidNoiseSchedule_def α T).mp hα
  have hα_pos : 0 < α (k + 1) := (hα' (k + 1) (Finset.mem_Icc.mpr ⟨by omega, htT⟩)).1
  have hbar_k_pos : 0 < alphaBar α k := alphaBar_pos hα (by omega)
  have hbar_k1_pos : 0 < alphaBar α (k + 1) := alphaBar_pos hα htT
  have h1_sub_bar_pos : 0 < 1 - alphaBar α (k + 1) :=
    sub_pos.mpr (alphaBar_lt_one hα (by omega) htT)
  have hsqrt_k_ne : Real.sqrt (alphaBar α k) ≠ 0 := (Real.sqrt_pos.mpr hbar_k_pos).ne'
  have hsqrt_k1_ne : Real.sqrt (alphaBar α (k + 1)) ≠ 0 := (Real.sqrt_pos.mpr hbar_k1_pos).ne'
  have h1sub_ne : 1 - alphaBar α (k + 1) ≠ 0 := h1_sub_bar_pos.ne'
  have hx0_eq : x_0 = (Real.sqrt (alphaBar α (k + 1)))⁻¹ • x_t -
      ((Real.sqrt (alphaBar α (k + 1)))⁻¹ * Real.sqrt (1 - alphaBar α (k + 1))) •
        W_n.toEuclideanLin ε := by
    have hxt : x_t = Real.sqrt (alphaBar α (k + 1)) • x_0 +
        Real.sqrt (1 - alphaBar α (k + 1)) • W_n.toEuclideanLin ε :=
      forwardDirect_def α W_n (k + 1) x_0 ε
    have hsub : x_t - Real.sqrt (1 - alphaBar α (k + 1)) • W_n.toEuclideanLin ε =
        Real.sqrt (alphaBar α (k + 1)) • x_0 := by rw [hxt, add_sub_cancel_right]
    rw [← smul_smul, ← smul_sub, hsub, smul_smul, inv_mul_cancel₀ hsqrt_k1_ne, one_smul]
  have hratio_sqrt : Real.sqrt (alphaBar α k) * (Real.sqrt (alphaBar α (k + 1)))⁻¹ =
      (Real.sqrt (α (k + 1)))⁻¹ := by
    rw [alphaBar_succ, Real.sqrt_mul hbar_k_pos.le, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hsqrt_k_ne, one_mul]
  have hpost_eq : markovPosteriorMean α (k + 1) x_t x_0 = (Real.sqrt (α (k + 1)))⁻¹ •
      (x_t - ((1 - α (k + 1)) / Real.sqrt (1 - alphaBar α (k + 1))) • W_n.toEuclideanLin ε) := by
    have hcoeff_xt :
        ((Real.sqrt (alphaBar α k) * (1 - α (k + 1))) / (1 - alphaBar α (k + 1))) *
            (Real.sqrt (alphaBar α (k + 1)))⁻¹ =
          ((Real.sqrt (α (k + 1)))⁻¹ * (1 - α (k + 1))) / (1 - alphaBar α (k + 1)) := by
      rw [div_mul_eq_mul_div, mul_right_comm, hratio_sqrt]
    have hcoeff_ε1 :
        ((Real.sqrt (alphaBar α k) * (1 - α (k + 1))) / (1 - alphaBar α (k + 1))) *
            ((Real.sqrt (alphaBar α (k + 1)))⁻¹ * Real.sqrt (1 - alphaBar α (k + 1))) =
          (Real.sqrt (α (k + 1)))⁻¹ * ((1 - α (k + 1)) / Real.sqrt (1 - alphaBar α (k + 1))) := by
      have hsq : Real.sqrt (1 - alphaBar α (k + 1)) * Real.sqrt (1 - alphaBar α (k + 1)) =
          1 - alphaBar α (k + 1) := Real.mul_self_sqrt h1_sub_bar_pos.le
      calc ((Real.sqrt (alphaBar α k) * (1 - α (k + 1))) / (1 - alphaBar α (k + 1))) *
              ((Real.sqrt (alphaBar α (k + 1)))⁻¹ * Real.sqrt (1 - alphaBar α (k + 1)))
          = (((Real.sqrt (alphaBar α k) * (Real.sqrt (alphaBar α (k + 1)))⁻¹) * (1 - α (k + 1))) /
              (Real.sqrt (1 - alphaBar α (k + 1)) * Real.sqrt (1 - alphaBar α (k + 1)))) *
              Real.sqrt (1 - alphaBar α (k + 1)) := by rw [hsq]; ring
        _ = (Real.sqrt (α (k + 1)))⁻¹ *
              ((1 - α (k + 1)) / Real.sqrt (1 - alphaBar α (k + 1))) := by
            rw [hratio_sqrt]; field_simp
    have hc_xt : (Real.sqrt (α (k + 1)) * (1 - alphaBar α k)) / (1 - alphaBar α (k + 1)) +
        ((Real.sqrt (α (k + 1)))⁻¹ * (1 - α (k + 1))) / (1 - alphaBar α (k + 1)) =
        (Real.sqrt (α (k + 1)))⁻¹ := by
      have hsq : Real.sqrt (α (k + 1)) * Real.sqrt (α (k + 1)) = α (k + 1) :=
        Real.mul_self_sqrt hα_pos.le
      calc (Real.sqrt (α (k + 1)) * (1 - alphaBar α k)) / (1 - alphaBar α (k + 1)) +
            ((Real.sqrt (α (k + 1)))⁻¹ * (1 - α (k + 1))) / (1 - alphaBar α (k + 1))
          = ((Real.sqrt (α (k + 1)) * Real.sqrt (α (k + 1))) * (1 - alphaBar α k) +
              (1 - α (k + 1))) / (Real.sqrt (α (k + 1)) * (1 - alphaBar α (k + 1))) := by
            field_simp
        _ = (1 - alphaBar α (k + 1)) / (Real.sqrt (α (k + 1)) * (1 - alphaBar α (k + 1))) := by
            rw [hsq, alphaBar_succ]; ring
        _ = (Real.sqrt (α (k + 1)))⁻¹ := by
            rw [mul_comm, ← div_div, div_self h1sub_ne, one_div]
    rw [markovPosteriorMean_def, Nat.succ_sub_one, hx0_eq, smul_sub, smul_smul, smul_smul,
      hcoeff_xt, hcoeff_ε1, ← add_sub_assoc, ← add_smul, hc_xt, smul_sub, smul_smul]
  rw [hpost_eq, markovReverseMean_def, ← smul_sub, sub_sub_sub_cancel_left, ← smul_sub,
    ← map_sub, smul_smul]
  congr 1; ring

/-- Squared Euclidean norm of the posterior-vs-reverse mean gap equals a positive scalar multiple
of `cddmWeightedSampleLoss` (`\label{simL}`). -/
theorem norm_sq_markovPosteriorMean_sub_markovReverseMean
    {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*}
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ)
    (ε_θ : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (θ : Θ) {T t : ℕ} (hα : IsValidNoiseSchedule α T) (ht1 : 1 ≤ t) (htT : t ≤ T)
    (x_0 h_r ε : EuclideanSpace ℝ κ) :
    let x_t := forwardDirect α W_n t x_0 ε
    ‖markovPosteriorMean α t x_t x_0 - markovReverseMean α W_n (ε_θ θ) h_r t x_t‖ ^ 2 =
      ((1 - α t) ^ 2 / (α t * (1 - alphaBar α t))) *
        cddmWeightedSampleLoss α W_n ε_θ θ x_0 h_r ε t := by
  intro x_t
  have hα' := (isValidNoiseSchedule_def α T).mp hα
  have hdiff := markovPosteriorMean_forwardDirect_sub_markovReverseMean α W_n (ε_θ θ) hα ht1 htT
    x_0 h_r ε
  dsimp only at hdiff
  have hα_pos : 0 ≤ α t := (hα' t (Finset.mem_Icc.mpr ⟨ht1, htT⟩)).1.le
  have h1sub_pos : 0 ≤ 1 - alphaBar α t := sub_nonneg.mpr (alphaBar_le_one hα htT)
  have hnorm_symm : ‖W_n.toEuclideanLin (ε_θ θ x_t h_r t - ε)‖ =
      ‖W_n.toEuclideanLin ε - W_n.toEuclideanLin (ε_θ θ x_t h_r t)‖ := by
    rw [map_sub, norm_sub_rev]
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_symm, cddmWeightedSampleLoss_def]
  congr 1; rw [div_pow, mul_pow, Real.sq_sqrt hα_pos, Real.sq_sqrt h1sub_pos]

private lemma inner_inv_smul_sq_toEuclideanLin
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W_n : Matrix κ κ ℝ} (hWn : W_n.IsSymm) (hWn2 : (W_n ^ 2).PosDef)
    {v : ℝ} (hv : v ≠ 0) (u : EuclideanSpace ℝ κ) :
    ⟪W_n.toEuclideanLin u, (v • W_n ^ 2)⁻¹.toEuclideanLin (W_n.toEuclideanLin u)⟫ =
      v⁻¹ * ‖u‖ ^ 2 := by
  have hcomm : W_n * W_n ^ 2 = W_n ^ 2 * W_n := by rw [sq, mul_assoc]
  have hdet2 : IsUnit (W_n ^ 2).det := isUnit_iff_ne_zero.mpr hWn2.det_pos.ne'
  let _ : Invertible v := invertibleOfNonzero hv
  have hcomm_inv : (W_n ^ 2)⁻¹ * W_n = W_n * (W_n ^ 2)⁻¹ := by
    calc (W_n ^ 2)⁻¹ * W_n
        = (W_n ^ 2)⁻¹ * (W_n * (W_n ^ 2 * (W_n ^ 2)⁻¹)) := by
          rw [Matrix.mul_nonsing_inv _ hdet2, Matrix.mul_one]
      _ = ((W_n ^ 2)⁻¹ * (W_n * W_n ^ 2)) * (W_n ^ 2)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = ((W_n ^ 2)⁻¹ * W_n ^ 2) * W_n * (W_n ^ 2)⁻¹ := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = W_n * (W_n ^ 2)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdet2, Matrix.one_mul]
  have hprod : W_n.transpose * (W_n ^ 2)⁻¹ * W_n = 1 := by
    rw [hWn.eq, Matrix.mul_assoc, hcomm_inv, ← Matrix.mul_assoc, ← sq,
      Matrix.mul_nonsing_inv _ hdet2]
  rw [Matrix.inv_smul (W_n ^ 2) v hdet2, invOf_eq_inv, map_smul, LinearMap.smul_apply,
    real_inner_smul_right, ← real_inner_self_eq_norm_sq]
  congr 1
  have hmv : W_n.transpose.mulVec ((W_n ^ 2)⁻¹.mulVec (W_n.mulVec u.ofLp)) = u.ofLp := by
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.one_mulVec] using
      congrFun (congrArg Matrix.mulVec hprod) u.ofLp
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.ofLp_toLpLin (p := 2) (q := 2), Matrix.ofLp_toLpLin (p := 2) (q := 2),
    Matrix.toLin'_apply, Matrix.toLin'_apply,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hmv,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- **Rao-Blackwellized closed-form Gaussian KL objective reduction** (`\label{simL}` and
`\label{L_last}`, eqs. (22)–(23)): for symmetric `W_n` with `(W_n ^ 2).PosDef` and `2 ≤ t ≤ T`,
`(klDiv (markovPosteriorKernel α W_n t x_0 x_t)
  (markovReverseKernel α W_n (ε_θ θ) h_r t x_t)).toReal`
reduces directly to `((1 - α t) ^ 2 / (2 * markovPosteriorVar α t * α t * (1 - alphaBar α t))) *
cddmSampleLoss α W_n ε_θ θ x_0 h_r ε t`. -/
theorem toReal_klDiv_markovPosterior_eq_cddmSampleLoss
    {κ : Type*} [Fintype κ] [DecidableEq κ] {Θ : Type*}
    (α : ℕ → ℝ) (W_n : Matrix κ κ ℝ) (hWn : W_n.IsSymm) (hWn2 : (W_n ^ 2).PosDef)
    (ε_θ : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ → ℕ → EuclideanSpace ℝ κ)
    (θ : Θ) {T t : ℕ} (hα : IsValidNoiseSchedule α T) (ht2 : 2 ≤ t) (htT : t ≤ T)
    (x_0 h_r ε : EuclideanSpace ℝ κ) :
    let x_t := forwardDirect α W_n t x_0 ε
    (klDiv (markovPosteriorKernel α W_n t x_0 x_t)
      (markovReverseKernel α W_n (ε_θ θ) h_r t x_t)).toReal =
      ((1 - α t) ^ 2 / (2 * markovPosteriorVar α t * α t * (1 - alphaBar α t))) *
        cddmSampleLoss α W_n ε_θ θ x_0 h_r ε t := by
  intro x_t
  have hα' := (isValidNoiseSchedule_def α T).mp hα
  have hv_pos : 0 < markovPosteriorVar α t := markovPosteriorVar_pos hα ht2 htT
  have hS : (markovPosteriorVar α t • W_n ^ 2).PosDef := hWn2.smul hv_pos
  have hα_pos : 0 ≤ α t := (hα' t (Finset.mem_Icc.mpr ⟨by omega, htT⟩)).1.le
  have h1sub_pos : 0 ≤ 1 - alphaBar α t := sub_nonneg.mpr (alphaBar_le_one hα htT)
  have hdiff := markovPosteriorMean_forwardDirect_sub_markovReverseMean α W_n (ε_θ θ) hα
    (by omega) htT x_0 h_r ε
  dsimp only at hdiff
  let c : ℝ := (1 - α t) / (Real.sqrt (α t) * Real.sqrt (1 - alphaBar α t))
  let u : EuclideanSpace ℝ κ := ε - ε_θ θ x_t h_r t
  have hm_sub :
      markovReverseMean α W_n (ε_θ θ) h_r t x_t - markovPosteriorMean α t x_t x_0 =
        c • W_n.toEuclideanLin u := by
    have hneg : markovReverseMean α W_n (ε_θ θ) h_r t x_t - markovPosteriorMean α t x_t x_0 =
        -(markovPosteriorMean α t x_t x_0 - markovReverseMean α W_n (ε_θ θ) h_r t x_t) := by abel
    rw [hneg, hdiff, ← smul_neg, ← map_neg]
    have hu : -(ε_θ θ x_t h_r t - ε) = u := by dsimp [u]; abel
    rw [hu]
  rw [markovPosteriorKernel_apply, markovReverseKernel_def,
    InformationTheory.toReal_klDiv_multivariateGaussian_same_cov _ _ hS,
    hm_sub, map_smul, real_inner_smul_left, real_inner_smul_right,
    inner_inv_smul_sq_toEuclideanLin hWn hWn2 hv_pos.ne' u]
  have hc_sq : c ^ 2 = (1 - α t) ^ 2 / (α t * (1 - alphaBar α t)) := by
    dsimp [c]; rw [div_pow, mul_pow, Real.sq_sqrt hα_pos, Real.sq_sqrt h1sub_pos]
  have hu_norm : ‖u‖ ^ 2 = cddmSampleLoss α W_n ε_θ θ x_0 h_r ε t := by rw [cddmSampleLoss_def]
  rw [hu_norm, ← mul_assoc c c, ← sq c, hc_sq]
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

end RaoBlackwellizedKLReduction

end Papers.arxiv_2305_09161
