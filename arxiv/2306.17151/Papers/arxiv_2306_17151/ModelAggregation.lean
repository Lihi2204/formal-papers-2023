module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaouad Mourtada, Tomas Vaškevičius, Nikita
   Zhivotovskiy, "Local Risk Bounds for Statistical Aggregation", arXiv:2306.17151v1,
   https://arxiv.org/abs/2306.17151. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2306_17151.RandomDesign

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Instance-Adaptive Random-Design Model Aggregation (Proposition 1)

This module formalizes finite-dictionary random-design model aggregation for
*"Local Risk Bounds for Statistical Aggregation"* (`arXiv:2306.17151v1`) under standard Lean axioms,
combining the exponential MGF envelopes `mgf_T1_le_one` and `mgf_T2_le_one` via AM–GM at a Dirac
reference measure $\gamma = \delta_{\theta^\star}$.

## Main declarations

- `Papers.arxiv_2306_17151.uniformFinPrior`,
  `Papers.arxiv_2306_17151.uniformFinPrior_def`,
  `Papers.arxiv_2306_17151.isProbabilityMeasure_uniformFinPrior`,
  `Papers.arxiv_2306_17151.instIsProbabilityMeasureUniformFinPrior`.
- `Papers.arxiv_2306_17151.model_aggregation_random_design`,
  `Papers.arxiv_2306_17151.model_aggregation_random_design_measureReal`,
  `Papers.arxiv_2306_17151.model_aggregation_random_design_le_log_card`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- Section 3.1 (`\label{sec:finite-aggregation}`, lines 733–784) — Proposition 1: `uniformFinPrior`,
  `isProbabilityMeasure_uniformFinPrior`, `model_aggregation_random_design`,
  `model_aggregation_random_design_measureReal`, `model_aggregation_random_design_le_log_card`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_17151

/-! ### Instance-Adaptive Finite Model Aggregation (Proposition 1) -/

section Proposition1

/-- Uniform probability measure $\pi = \frac{1}{M}\sum_{j=0}^{M-1} \delta_j$ on `Fin M`. -/
noncomputable def uniformFinPrior (M : ℕ) : Measure (Fin M) :=
  (M : ℝ≥0∞)⁻¹ • Measure.count

/-- Defining formula for `uniformFinPrior`. -/
theorem uniformFinPrior_def (M : ℕ) :
    uniformFinPrior M = (M : ℝ≥0∞)⁻¹ • Measure.count := by rfl

/-- `uniformFinPrior M` is a probability measure whenever $M > 0$. -/
theorem isProbabilityMeasure_uniformFinPrior {M : ℕ} (hM : 0 < M) :
    IsProbabilityMeasure (uniformFinPrior M) := ⟨by
  simp only [uniformFinPrior, smul_apply, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M)⟩

instance instIsProbabilityMeasureUniformFinPrior (M : ℕ) [NeZero M] :
    IsProbabilityMeasure (uniformFinPrior M) :=
  isProbabilityMeasure_uniformFinPrior (Nat.pos_of_ne_zero (NeZero.ne M))

private lemma integral_uniformFinPrior {M : ℕ} (g : Fin M → ℝ) :
    ∫ j : Fin M, g j ∂(uniformFinPrior M) = (M : ℝ)⁻¹ * ∑ j : Fin M, g j := by
  rw [uniformFinPrior_def, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]

private lemma dirac_absolutelyContinuous_uniformFinPrior {M : ℕ} (θStar : Fin M) :
    Measure.dirac θStar ≪ uniformFinPrior M := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  by_cases hmem : θStar ∈ s
  · have h_empty : s = ∅ := by simpa [uniformFinPrior_def] using hs
    rw [h_empty] at hmem; exact (Set.notMem_empty θStar hmem).elim
  · rw [Measure.dirac_apply, Set.indicator_of_notMem hmem]

private lemma toReal_klDiv_dirac_uniformFinPrior_tilted {𝒳 : Type*} [MeasurableSpace 𝒳]
    {M : ℕ} {β b : ℝ} (hβ : 0 < β) {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b) {f : Fin M → 𝒳 → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ j x, |f j x| ≤ b)
    (θStar : Fin M) :
    let π := uniformFinPrior M
    let ν := π.tilted (fun j ↦ -(β / 3) * populationRisk P (f j))
    klDiv (Measure.dirac θStar) ν ≠ ⊤ ∧
      (klDiv (Measure.dirac θStar) ν).toReal =
        Real.log (∑ j : Fin M, Real.exp (-(β / 3) *
          (populationRisk P (f j) - populationRisk P (f θStar)))) := by
  dsimp only
  have hM : 0 < M := θStar.pos; have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let π := uniformFinPrior M
  have : IsProbabilityMeasure π := isProbabilityMeasure_uniformFinPrior hM
  let ν := π.tilted (fun j ↦ -(β / 3) * populationRisk P (f j))
  have hac := dirac_absolutelyContinuous_uniformFinPrior θStar
  have h_llr_int : Integrable (llr (Measure.dirac θStar) π) (Measure.dirac θStar) :=
    integrable_dirac eNorm_lt_top
  have hkl_π_ne : klDiv (Measure.dirac θStar) π ≠ ⊤ := klDiv_ne_top hac h_llr_int
  have hkl_π_val : (klDiv (Measure.dirac θStar) π).toReal = Real.log (M : ℝ) := by
    rw [toReal_klDiv hac h_llr_int, integral_dirac, probReal_univ, probReal_univ,
      add_sub_cancel_right, Measure.llr_eq_log_real_div_real_singleton _ _ θStar
        (by simp [π, uniformFinPrior_def, ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top M)])
        (measure_ne_top π _)]
    have hd : (Measure.dirac θStar : Measure (Fin M)).real {θStar} = 1 := by simp [Measure.real]
    have hπs : π.real {θStar} = (M : ℝ)⁻¹ := by
      simp [π, uniformFinPrior_def, Measure.real, ENNReal.toReal_inv]
    rw [hd, hπs, one_div, inv_inv]
  obtain ⟨_, _, h_int_tilt, hkl_nu_fn⟩ := tilted_popRisk_props hβ hP_Y π hf_meas hf_bdd
  have h_tilt_eq : π.tilted (fun j ↦ -((β / 3) * populationRisk P (f j))) = ν :=
    congrArg π.tilted (funext fun j ↦ by ring)
  have hZ : Integrable (fun j ↦ Real.exp (-((β / 3) * populationRisk P (f j)))) π := by
    simpa only [neg_mul] using integrable_exp_neg_mul_of_nonneg (π := π) (β := β / 3)
      (by positivity) (measurable_populationRisk_of_bdd hP_Y hf_meas hf_bdd).aemeasurable
      (fun j ↦ populationRisk_nonneg P (f j))
  have h_loc := toReal_klDiv_tilted_neg (π := π) (γ := Measure.dirac θStar) hZ
    (h_int_tilt (Measure.dirac θStar)) hkl_π_ne
  rw [h_tilt_eq] at h_loc
  refine ⟨hkl_nu_fn (Measure.dirac θStar) hkl_π_ne, ?_⟩
  rw [h_loc, hkl_π_val, integral_dirac, integral_uniformFinPrior]
  set S : ℝ := ∑ j : Fin M, Real.exp (-((β / 3) * populationRisk P (f j)))
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨θStar, Finset.mem_univ θStar⟩
  have hlog_prod : Real.log ((M : ℝ)⁻¹ * S) = -Real.log (M : ℝ) + Real.log S := by
    rw [Real.log_mul (inv_pos.mpr hM_pos).ne' hS_pos.ne', Real.log_inv]
  have hlog_shift :
      (β / 3) * populationRisk P (f θStar) + Real.log S =
        Real.log (∑ j : Fin M, Real.exp (-(β / 3) *
          (populationRisk P (f j) - populationRisk P (f θStar)))) := by
    have hexp_mul : Real.exp ((β / 3) * populationRisk P (f θStar)) * S =
        ∑ j : Fin M, Real.exp (-(β / 3) *
          (populationRisk P (f j) - populationRisk P (f θStar))) := by
      dsimp only [S]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Real.exp_add]; congr 1; ring
    have hl := Real.log_mul (Real.exp_pos ((β / 3) * populationRisk P (f θStar))).ne' hS_pos.ne'
    rw [Real.log_exp, hexp_mul] at hl; exact hl.symm
  linarith

/-- **Proposition 1**: for finite model
aggregation on $\Theta = \mathrm{Fin}\,M$ with uniform prior $\pi = \mathrm{uniformFinPrior}\;M$,
$\beta = n / (576 b^2)$, any reference index $\theta^\star : \mathrm{Fin}\,M$, and any
$\delta \in (0, 1)$, with probability at least $1 - \delta$,
$R(\hat{f}_Q) - R(f_{\theta^\star}) \le \frac{864 b^2}{n}\Big[\log\sum_{j=0}^{M-1}
\exp\big(-\frac{n}{1728 b^2}(R(f_j) - R(f_{\theta^\star}))\big) + \log(1 / \delta)\Big]$. -/
theorem model_aggregation_random_design {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {n M : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {f : Fin M → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ j x, |f j x| ≤ b)
    (θStar : Fin M) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (1 - δ) ≤ μ {ω |
      populationRisk P (qAggEstimator ((n : ℝ) / (576 * b ^ 2)) (uniformFinPrior M)
          (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2) f) -
        populationRisk P (f θStar) ≤
        (864 * b ^ 2 / (n : ℝ)) *
          (Real.log (∑ j : Fin M, Real.exp (-((n : ℝ) / (1728 * b ^ 2)) *
            (populationRisk P (f j) - populationRisk P (f θStar)))) +
            Real.log (1 / δ))} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let π := uniformFinPrior M
  have : IsProbabilityMeasure π := isProbabilityMeasure_uniformFinPrior θStar.pos
  let γ : Measure (Fin M) := Measure.dirac θStar
  set β : ℝ := (n : ℝ) / (576 * b ^ 2)
  have hβ0 : 0 < β := by positivity
  have hβ2 : β ≤ (n : ℝ) / (50 * b ^ 2) :=
    div_le_div_of_nonneg_left hn_pos.le (by positivity) (by nlinarith [sq_nonneg b])
  obtain ⟨hW1_meas, hW1_bdd⟩ :=
    measurable_and_bounded_randomDesignEnvT1 n hn hβ0 hb hP_Y π γ hf_meas hf_bdd
  obtain ⟨hW2_meas, hW2_bdd⟩ :=
    measurable_and_bounded_randomDesignEnvT2 n hn hβ0 hb hP_Y π γ hf_meas hf_bdd
  have hZ_aem : AEMeasurable (fun ω i ↦ Z i ω) μ := (hZ_indep.hasLaw_pi hZ_law).aemeasurable
  let W1 : Ω → ℝ := fun ω ↦ randomDesignEnvT1 β b P π γ f (fun i ↦ Z i ω)
  let W2 : Ω → ℝ := fun ω ↦ randomDesignEnvT2 β P π γ f (fun i ↦ Z i ω)
  let W_avg : Ω → ℝ := fun ω ↦ (W1 ω + W2 ω) / 2
  have hW1_aem : AEMeasurable W1 μ := hW1_meas.comp_aemeasurable hZ_aem
  have hW2_aem : AEMeasurable W2 μ := hW2_meas.comp_aemeasurable hZ_aem
  have hWavg_aem : AEMeasurable W_avg μ := (hW1_aem.add hW2_aem).div_const 2
  have hW1_int := integrable_exp_of_abs_le hW1_aem (fun ω ↦ hW1_bdd _)
  have hW2_int := integrable_exp_of_abs_le hW2_aem (fun ω ↦ hW2_bdd _)
  have hWavg_int : Integrable (fun ω ↦ Real.exp (W_avg ω)) μ :=
    integrable_exp_of_abs_le hWavg_aem (C := (17 * β * b ^ 2 + 4 * β * b ^ 2) / 2) fun ω ↦ by
      dsimp only [W_avg, W1, W2]; rw [abs_le]; constructor <;>
        linarith [(abs_le.mp (hW1_bdd (fun i ↦ Z i ω))).1,
          (abs_le.mp (hW1_bdd (fun i ↦ Z i ω))).2,
          (abs_le.mp (hW2_bdd (fun i ↦ Z i ω))).1,
          (abs_le.mp (hW2_bdd (fun i ↦ Z i ω))).2]
  have hmgf1 := mgf_T1_le_one hn hβ0 le_rfl hP_Y hZ_indep hZ_law π γ hf_meas hf_bdd
  have hmgf2 := mgf_T2_le_one hn hβ0 hβ2 hP_Y hZ_indep hZ_law π γ hf_meas hf_bdd
  have hmgf_avg : ∫ ω, Real.exp (W_avg ω) ∂μ ≤ 1 := by
    have h_amgm (ω : Ω) :
        Real.exp (W_avg ω) ≤ (1 / 2 : ℝ) * Real.exp (W1 ω) + (1 / 2 : ℝ) * Real.exp (W2 ω) := by
      have hc := convexOn_exp.2 (Set.mem_univ (W1 ω)) (Set.mem_univ (W2 ω))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hc
      rwa [show (1 / 2 : ℝ) * W1 ω + (1 / 2 : ℝ) * W2 ω = W_avg ω by dsimp only [W_avg]; ring] at hc
    calc ∫ ω, Real.exp (W_avg ω) ∂μ
        ≤ ∫ ω, ((1 / 2 : ℝ) * Real.exp (W1 ω) + (1 / 2 : ℝ) * Real.exp (W2 ω)) ∂μ :=
          integral_mono hWavg_int ((hW1_int.const_mul _).add (hW2_int.const_mul _)) h_amgm
      _ = (1 / 2 : ℝ) * (∫ ω, Real.exp (W1 ω) ∂μ) +
            (1 / 2 : ℝ) * (∫ ω, Real.exp (W2 ω) ∂μ) := by
          rw [integral_add (hW1_int.const_mul _) (hW2_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ 1 := by linarith
  have hmarkov := prob_le_of_mgf_le_one hWavg_aem hWavg_int hmgf_avg hδ0
  have hbox_ae := ae_forall_abs_snd_le_Z hP_Y hZ_law
  obtain ⟨_, hkl_dirac_nu_val⟩ :=
    toReal_klDiv_dirac_uniformFinPrior_tilted hβ0 hP_Y hf_meas hf_bdd θStar
  have hkl_dirac_pi : klDiv γ π ≠ ⊤ :=
    klDiv_ne_top (dirac_absolutelyContinuous_uniformFinPrior θStar) (integrable_dirac eNorm_lt_top)
  let G : Set Ω := {ω |
    populationRisk P (qAggEstimator β π (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2) f) -
      populationRisk P (f θStar) ≤
      (864 * b ^ 2 / (n : ℝ)) *
        (Real.log (∑ j : Fin M, Real.exp (-((n : ℝ) / (1728 * b ^ 2)) *
          (populationRisk P (f j) - populationRisk P (f θStar)))) +
          Real.log (1 / δ))}
  have hGc_sub : Gᶜ ⊆ {ω | Real.log (1 / δ) < W_avg ω} ∪
      {ω | ¬ ∀ i : Fin n, |(Z i ω).2| ≤ b} := by
    intro ω hω; rw [Set.mem_compl_iff] at hω; dsimp only [G] at hω
    rw [Set.mem_ofPred, not_le] at hω
    by_cases hbox : ∀ i : Fin n, |(Z i ω).2| ≤ b
    · left; rw [Set.mem_ofPred]; by_contra! havg_le
      let X : Fin n → 𝒳 := fun i ↦ (Z i ω).1; let Y : Fin n → ℝ := fun i ↦ (Z i ω).2
      have hT1_le : 2 * β * randomDesignSupT1 β P π γ X Y f ≤ W1 ω :=
        two_mul_randomDesignSupT1_le_env hn hβ0 hb hP_Y π γ hf_meas hf_bdd hbox
      have hT2_le : 2 * β * randomDesignSupT2 β P π γ X f ≤ W2 ω :=
        two_mul_randomDesignSupT2_le_env hn hβ0 hb hP_Y π γ hf_meas hf_bdd (fun i ↦ Z i ω)
      have hT12_le : randomDesignSupT1 β P π γ X Y f + randomDesignSupT2 β P π γ X f ≤
          Real.log (1 / δ) / β := by
        rw [le_div_iff₀' hβ0]; dsimp only [W_avg] at havg_le; linarith
      have hT3_zero : randomDesignTermT3 P γ X f = 0 := by
        rw [randomDesignTermT3_def, empiricalVariance_dirac,
          show populationVariance P f γ = 0 by simp [γ, populationVariance_def]]; ring
      have hbound := excess_risk_le_of_sum_T12_and_T3 hβ0 hb.le hP_Y hkl_dirac_pi X Y
        hf_meas hf_bdd hT12_le hT3_zero.le
      dsimp only at hbound
      rw [show mixturePredictor f γ = f θStar by ext x; simp [γ],
        show populationVariance P f γ = 0 by simp [γ, populationVariance_def]] at hbound
      have hsum_eq :
          ∑ j : Fin M, Real.exp (-(β / 3) * (populationRisk P (f j) - populationRisk P (f θStar))) =
            ∑ j : Fin M, Real.exp (-((n : ℝ) / (1728 * b ^ 2)) *
              (populationRisk P (f j) - populationRisk P (f θStar))) :=
        Finset.sum_congr rfl fun j _ ↦ congrArg Real.exp (by dsimp only [β]; ring)
      have h_32_eq : (3 / (2 * β)) * (klDiv γ (π.tilted (fun j ↦ -(β / 3) *
          populationRisk P (f j)))).toReal = (864 * b ^ 2 / (n : ℝ)) *
            Real.log (∑ j : Fin M, Real.exp (-((n : ℝ) / (1728 * b ^ 2)) *
              (populationRisk P (f j) - populationRisk P (f θStar)))) := by
        rw [hkl_dirac_nu_val, hsum_eq]
        dsimp only [β]; field_simp [hn_pos.ne', hb.ne']; ring
      have h_32_log : (3 / 2 : ℝ) * (Real.log (1 / δ) / β) =
          (864 * b ^ 2 / (n : ℝ)) * Real.log (1 / δ) := by
        dsimp only [β]; field_simp [hn_pos.ne', hb.ne']; ring
      linarith
    · exact Or.inr hbox
  exact ofReal_one_sub_le_of_compl_le hδ0.le hδ1.le ((measure_mono hGc_sub).trans
    ((measure_union_le _ _).trans (by rw [ae_iff.mp hbox_ae, add_zero]; exact hmarkov)))

/-- Real-valued probability (`μ.real`) form of `model_aggregation_random_design`. -/
theorem model_aggregation_random_design_measureReal {𝒳 Ω : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n M : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {f : Fin M → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ j x, |f j x| ≤ b)
    (θStar : Fin M) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω |
      populationRisk P (qAggEstimator ((n : ℝ) / (576 * b ^ 2)) (uniformFinPrior M)
          (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2) f) -
        populationRisk P (f θStar) ≤
        (864 * b ^ 2 / (n : ℝ)) *
          (Real.log (∑ j : Fin M, Real.exp (-((n : ℝ) / (1728 * b ^ 2)) *
            (populationRisk P (f j) - populationRisk P (f θStar)))) +
            Real.log (1 / δ))} :=
  (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp
    (model_aggregation_random_design hn hb hP_Y hZ_indep hZ_law hf_meas hf_bdd θStar hδ0 hδ1)

/-- Worst-case $\log M$ specialization of `model_aggregation_random_design` when $\theta^\star$
minimizes population risk over `Fin M`. -/
theorem model_aggregation_random_design_le_log_card {𝒳 Ω : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {n M : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b)
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] (hP_Y : ∀ᵐ z ∂P, |z.2| ≤ b)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → 𝒳 × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, HasLaw (Z i) P μ)
    {f : Fin M → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_bdd : ∀ j x, |f j x| ≤ b)
    (θStar : Fin M) (hθStar : ∀ j : Fin M, populationRisk P (f θStar) ≤ populationRisk P (f j))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (1 - δ) ≤ μ {ω |
      populationRisk P (qAggEstimator ((n : ℝ) / (576 * b ^ 2)) (uniformFinPrior M)
          (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2) f) -
        populationRisk P (f θStar) ≤
        (864 * b ^ 2 / (n : ℝ)) * (Real.log (M : ℝ) + Real.log (1 / δ))} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr θStar.pos
  have hc : 0 ≤ (n : ℝ) / (1728 * b ^ 2) := by positivity
  refine (model_aggregation_random_design hn hb hP_Y hZ_indep hZ_law hf_meas hf_bdd
    θStar hδ0 hδ1).trans (measure_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred] at hω ⊢
  have hsum_pos : 0 < ∑ j : Fin M, Real.exp (-((n : ℝ) / (1728 * b ^ 2)) *
      (populationRisk P (f j) - populationRisk P (f θStar))) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨θStar, Finset.mem_univ θStar⟩
  have hsum_le : ∑ j : Fin M, Real.exp (-((n : ℝ) / (1728 * b ^ 2)) *
      (populationRisk P (f j) - populationRisk P (f θStar))) ≤ (M : ℝ) :=
    (Finset.sum_le_sum fun j _ ↦ Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (Left.neg_nonpos_iff.mpr hc)
        (sub_nonneg.mpr (hθStar j)))).trans_eq (by simp)
  exact hω.trans (mul_le_mul_of_nonneg_left
    (by linarith [Real.log_le_log hsum_pos hsum_le]) (by positivity))

end Proposition1

end Papers.arxiv_2306_17151
