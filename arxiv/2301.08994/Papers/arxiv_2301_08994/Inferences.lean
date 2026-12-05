module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luai Al-Labadi, Ayman Alzaatreh, Michael
   Evans, "How to Measure Evidence and Its Strength: Bayes Factors or Relative Belief Ratios?",
   arXiv:2301.08994, https://arxiv.org/abs/2301.08994v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2301_08994.Basic
public import Papers.arxiv_2301_08994.Continuous

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Tactic

/-!
# Relative Belief Inferences, Likelihood and Information Identities, and Calibration Inequalities

This module formalizes under standard Lean axioms Sections 2.3, 2.4, and 3.2 (Proposition 12)
of `arXiv:2301.08994`:
* Section 2.3: the plausible region $Pl_\Psi(x)$, the relative belief estimate, the posterior
  evidence strength $Str_{\Psi, \psi_0}(x)$, and invariance under smooth and measurable
  reparameterizations.
* Section 2.4: likelihood equivalence and normalization, $\gamma$-relative belief credible regions
  $C_\gamma(x)$ and their containment in $Pl_\Psi(x)$, score and Fisher information identities for
  $\log RB(\theta \mid x)$, non-proportionality of discrete Bayes factors to likelihood, and the
  Kullback-Leibler divergence and mutual information representations of expected log relative
  belief.
* Section 3.2 (Proposition 12): two-sided calibration bounds for evidence strength, an explicit
  finite-space counterexample to the unclipped $\log RB$ lower bound when $RB(\psi \mid x) < 1$
  has positive posterior mass, and the sharp positive-part and lower-bounded KL repairs.

## Main declarations

* `Papers.arxiv_2301_08994.plausibleRegion`,
  `Papers.arxiv_2301_08994.isRelativeBeliefEstimate`,
  `Papers.arxiv_2301_08994.hasEvidenceInFavor_plausibleRegion`,
  `Papers.arxiv_2301_08994.evidenceStrength`: plausible region, relative belief estimate, and
  evidence strength.
* `Papers.arxiv_2301_08994.densityRelativeBelief_reparam_invariant`,
  `Papers.arxiv_2301_08994.rnDeriv_map_measurableEquiv`,
  `Papers.arxiv_2301_08994.evidenceStrength_map_measurableEquiv`: reparameterization invariance.
* `Papers.arxiv_2301_08994.likelihoodEquivalent`,
  `Papers.arxiv_2301_08994.likelihoodEquivalent_uniq_evidence_norm`,
  `Papers.arxiv_2301_08994.rbCredibleThreshold`,
  `Papers.arxiv_2301_08994.rbCredibleRegion`,
  `Papers.arxiv_2301_08994.rbCredibleRegion_coverage`,
  `Papers.arxiv_2301_08994.rbCredibleRegion_subset_plausibleRegion`: likelihood equivalence and
  $\gamma$-relative belief credible regions.
* `Papers.arxiv_2301_08994.deriv_log_densityRelativeBelief_eq_score`,
  `Papers.arxiv_2301_08994.integral_score_log_rb_eq_zero`,
  `Papers.arxiv_2301_08994.integral_neg_second_deriv_log_rb_eq_fisherInfo`,
  `Papers.arxiv_2301_08994.exists_discretePointBayesFactor_not_likelihoodEquivalent`: score,
  Fisher information, and discrete Bayes factor non-proportionality.
* `Papers.arxiv_2301_08994.integral_log_pointRelativeBeliefRN_eq_klDiv`,
  `Papers.arxiv_2301_08994.integral_log_pointRelativeBeliefRN_eq_zero_iff`,
  `Papers.arxiv_2301_08994.joint_integral_log_rb_eq_mutualInfo`: Kullback-Leibler divergence
  and mutual information identities.
* `Papers.arxiv_2301_08994.evidenceStrength_le_relativeBelief`,
  `Papers.arxiv_2301_08994.one_sub_integral_rb_div_le_evidenceStrength`,
  `Papers.arxiv_2301_08994.evidenceStrength_kl_erratum_counterexample`,
  `Papers.arxiv_2301_08994.one_sub_integral_posPart_log_rb_div_le_evidenceStrength`,
  `Papers.arxiv_2301_08994.one_sub_klDiv_sub_log_div_le_evidenceStrength`,
  `Papers.arxiv_2301_08994.evidenceStrength_two_sided_bounds`: Proposition 12 calibration
  inequalities, counterexample, and sharp lower-bound repairs.

## Source correspondence

* Section 2.3 (`main.tex`, lines 451–512, equation `(6)` ): `plausibleRegion`,
  `isRelativeBeliefEstimate`, `evidenceStrength`, and reparameterization invariance.
* Section 2.4 (`main.tex`, lines 513–610, equation `(7)` ): `likelihoodEquivalent`,
  `rbCredibleThreshold`, `rbCredibleRegion`, score and Fisher information identities, discrete
  Bayes factor non-proportionality, and KL divergence / mutual information identities.
* Section 3.2 (`main.tex`, lines 1164–1220, Proposition 12 ):
  `evidenceStrength_le_relativeBelief`, `one_sub_integral_rb_div_le_evidenceStrength`,
  `evidenceStrength_kl_erratum_counterexample`,
  `one_sub_integral_posPart_log_rb_div_le_evidenceStrength`,
  `one_sub_klDiv_sub_log_div_le_evidenceStrength`, and `evidenceStrength_two_sided_bounds`.

## Formalization Notes

* Section 3.2, Proposition 12 (`main.tex`, lines 1170–1172 and 1191–1194): the second lower bound
  $1 - KL(\Pi_\Psi(\cdot \mid x), \Pi_\Psi) / \log RB_\Psi(\psi_0 \mid x) \le
  Str_{\Psi, \psi_0}(x)$ is derived by applying Markov's inequality to
  $\log RB_\Psi(\psi \mid x)$, which takes negative values when $RB_\Psi(\psi \mid x) < 1$. On a
  three-point space with prior $(1/2, 1/4, 1/4)$ and relative belief $(17/20, 11/10, 12/10)$, we
  have $RB(\psi_0 \mid x) = 11/10 > 1$ and $Str_{\Psi, \psi_0}(x) = 7/10 < 1 - KL / \log(11/10)$
  (`evidenceStrength_kl_erratum_counterexample`). Replacing $\log RB_\Psi$ by
  $\max(\log RB_\Psi, 0)$ or assuming $RB_\Psi(\psi \mid x) \ge c$ with $0 < c \le 1$ restores the
  inequality (`one_sub_integral_posPart_log_rb_div_le_evidenceStrength`,
  `one_sub_klDiv_sub_log_div_le_evidenceStrength`).
-/

public section

open MeasureTheory Measure Filter Set ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2301_08994

/-! ### 1. Relative Belief Inferences and Reparameterization Invariance -/

section RelativeBeliefInferences

/-- The plausible region $Pl_\Psi(x) = \{\psi : RB_\Psi(\psi \mid x) > 1\}$, consisting of all
parameter values for which there is statistical evidence in favor. -/
@[expose] def plausibleRegion {Ψ : Type*} (rb : Ψ → ℝ) : Set Ψ :=
  {ψ | 1 < rb ψ}

theorem plausibleRegion_def {Ψ : Type*} (rb : Ψ → ℝ) :
    plausibleRegion rb = {ψ | 1 < rb ψ} := rfl

@[simp, grind =]
theorem mem_plausibleRegion_iff {Ψ : Type*} {rb : Ψ → ℝ} {ψ : Ψ} :
    ψ ∈ plausibleRegion rb ↔ 1 < rb ψ := Iff.rfl

/-- Measurability of the plausible region for a measurable relative belief function. -/
theorem measurableSet_plausibleRegion {Ψ : Type*} [MeasurableSpace Ψ] {rb : Ψ → ℝ}
    (hrb : Measurable rb) : MeasurableSet (plausibleRegion rb) :=
  measurableSet_lt measurable_const hrb

/-- $\hat{\psi}$ is a relative belief estimate if it maximizes $RB_\Psi(\cdot \mid x)$ over all
parameter values. -/
def isRelativeBeliefEstimate {Ψ : Type*} (rb : Ψ → ℝ) (ψ_hat : Ψ) : Prop :=
  ∀ ψ, rb ψ ≤ rb ψ_hat

theorem isRelativeBeliefEstimate_def {Ψ : Type*} (rb : Ψ → ℝ) (ψ_hat : Ψ) :
    isRelativeBeliefEstimate rb ψ_hat ↔ ∀ ψ, rb ψ ≤ rb ψ_hat := Iff.rfl

@[simp, grind =]
theorem isRelativeBeliefEstimate_iff {Ψ : Type*} {rb : Ψ → ℝ} {ψ_hat : Ψ} :
    isRelativeBeliefEstimate rb ψ_hat ↔ ∀ ψ, rb ψ ≤ rb ψ_hat := Iff.rfl

/-- Any relative belief estimate with $RB_\Psi(\hat{\psi} \mid x) > 1$ lies in the plausible
region. -/
theorem isRelativeBeliefEstimate_mem_plausibleRegion {Ψ : Type*} {rb : Ψ → ℝ} {ψ_hat : Ψ}
    (_h_est : isRelativeBeliefEstimate rb ψ_hat) (h_gt : 1 < rb ψ_hat) :
    ψ_hat ∈ plausibleRegion rb :=
  h_gt

/-- Whenever the plausible region is nonempty, every relative belief estimate lies in it. -/
theorem isRelativeBeliefEstimate_mem_plausibleRegion_of_nonempty {Ψ : Type*} {rb : Ψ → ℝ}
    {ψ_hat : Ψ} (h_est : isRelativeBeliefEstimate rb ψ_hat)
    (hne : (plausibleRegion rb).Nonempty) :
    ψ_hat ∈ plausibleRegion rb := by
  obtain ⟨ψ, hψ⟩ := hne
  exact lt_of_lt_of_le hψ (h_est ψ)

/-- Whenever the plausible region has positive prior probability, there is statistical evidence
in favor of the plausible region: $\Pi_\Psi(Pl_\Psi(x)) < \Pi_\Psi(Pl_\Psi(x) \mid x)$. -/
theorem hasEvidenceInFavor_plausibleRegion {Ψ : Type*} [MeasurableSpace Ψ]
    (prior : Measure Ψ) [IsFiniteMeasure prior] {rb : Ψ → ℝ}
    (hrb_meas : Measurable rb) (_hrb_nonneg : ∀ ψ, 0 ≤ rb ψ)
    [IsFiniteMeasure (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ)))]
    (h_prior_pos : 0 < prior.real (plausibleRegion rb)) :
    hasEvidenceInFavor prior (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ)))
      (plausibleRegion rb) := by
  rw [hasEvidenceInFavor_iff]
  set Pl := plausibleRegion rb
  set post := prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))
  have hPl_meas : MeasurableSet Pl := measurableSet_plausibleRegion hrb_meas
  have hprior_Pl_pos : 0 < prior Pl :=
    pos_iff_ne_zero.mpr fun h0 ↦ by simp [measureReal_def, h0] at h_prior_pos
  let A : ℕ → Set Ψ := fun n ↦ {ψ | 1 + 1 / (n + 1 : ℝ) ≤ rb ψ}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦ measurableSet_le measurable_const hrb_meas
  have hA_mono : Monotone A := by
    intro m n hmn ψ hψ
    change 1 + 1 / (n + 1 : ℝ) ≤ rb ψ
    have hψ' : 1 + 1 / (m + 1 : ℝ) ≤ rb ψ := hψ
    have hstep : 1 / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) := by gcongr
    linarith
  have hA_union : (⋃ n : ℕ, A n) = Pl := by
    ext ψ
    simp only [Pl, mem_iUnion, mem_plausibleRegion_iff, A, mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hψ ↦ ?_⟩
    · have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hψ)
      exact ⟨n, by linarith⟩
  have h_tendsto : Tendsto (fun n ↦ prior (A n)) atTop (𝓝 (prior Pl)) := by
    rw [← hA_union]
    exact tendsto_measure_iUnion_atTop hA_mono
  have h_ev : ∀ᶠ n in atTop, 0 < prior (A n) :=
    (tendsto_order.mp h_tendsto).1 0 hprior_Pl_pos
  obtain ⟨N, hN_pos⟩ := h_ev.exists
  have hAN_sub : A N ⊆ Pl := by
    rw [← hA_union]
    exact subset_iUnion A N
  set ε : ℝ := 1 / (N + 1 : ℝ)
  have hε_pos : 0 < ε := by positivity
  have h_part : prior Pl = prior (A N) + prior (Pl \ A N) := by
    have h := measure_add_sdiff (μ := prior) (hA_meas N).nullMeasurableSet Pl
    rw [Set.union_eq_right.mpr hAN_sub] at h
    exact h.symm
  have h_post_part : post Pl = post (A N) + post (Pl \ A N) := by
    have h := measure_add_sdiff (μ := post) (hA_meas N).nullMeasurableSet Pl
    rw [Set.union_eq_right.mpr hAN_sub] at h
    exact h.symm
  have h_AN_bound : ENNReal.ofReal (1 + ε) * prior (A N) ≤ post (A N) := by
    rw [withDensity_apply _ (hA_meas N), ← setLIntegral_const]
    refine setLIntegral_mono' (hA_meas N) fun ψ hψ ↦ ENNReal.ofReal_le_ofReal ?_
    exact hψ
  have h_diff_bound : prior (Pl \ A N) ≤ post (Pl \ A N) := by
    rw [withDensity_apply _ (hPl_meas.diff (hA_meas N))]
    calc prior (Pl \ A N)
      _ = ∫⁻ _ in Pl \ A N, (1 : ℝ≥0∞) ∂prior := by rw [setLIntegral_const, one_mul]
      _ ≤ ∫⁻ ψ in Pl \ A N, ENNReal.ofReal (rb ψ) ∂prior := by
          refine setLIntegral_mono' (hPl_meas.diff (hA_meas N)) fun ψ hψ ↦ ?_
          exact ENNReal.one_le_ofReal.mpr (le_of_lt (show 1 < rb ψ from hψ.1))
  have h_strict_AN : prior (A N) < ENNReal.ofReal (1 + ε) * prior (A N) := by
    simpa using ENNReal.mul_lt_mul_left hN_pos.ne' (measure_ne_top prior (A N))
      (ENNReal.one_lt_ofReal.mpr (by linarith))
  have h_enn_lt : prior Pl < post Pl := by
    rw [h_part, h_post_part]
    exact ENNReal.add_lt_add_of_lt_of_le (measure_ne_top prior (Pl \ A N))
      (h_strict_AN.trans_le h_AN_bound) h_diff_bound
  exact ENNReal.toReal_strict_mono (measure_ne_top post Pl) h_enn_lt

/-- Posterior strength of evidence $Str_{\Psi, \psi_0}(x) =
\Pi_\Psi(RB_\Psi(\psi \mid x) \le RB_\Psi(\psi_0 \mid x) \mid x)$ for the hypothesis
$\Psi(\theta) = \psi_0$. -/
@[expose] noncomputable def evidenceStrength {Ψ : Type*} [MeasurableSpace Ψ]
    (post : Measure Ψ) (rb : Ψ → ℝ) (ψ₀ : Ψ) : ℝ :=
  post.real {ψ | rb ψ ≤ rb ψ₀}

theorem evidenceStrength_def {Ψ : Type*} [MeasurableSpace Ψ]
    (post : Measure Ψ) (rb : Ψ → ℝ) :
    evidenceStrength post rb = fun ψ₀ ↦ post.real {ψ | rb ψ ≤ rb ψ₀} := rfl

@[simp, grind =]
theorem evidenceStrength_apply {Ψ : Type*} [MeasurableSpace Ψ]
    (post : Measure Ψ) (rb : Ψ → ℝ) (ψ₀ : Ψ) :
    evidenceStrength post rb ψ₀ = post.real {ψ | rb ψ ≤ rb ψ₀} := rfl

/-- Evidence strength is always nonnegative. -/
theorem evidenceStrength_nonneg {Ψ : Type*} [MeasurableSpace Ψ]
    (post : Measure Ψ) (rb : Ψ → ℝ) (ψ₀ : Ψ) :
    0 ≤ evidenceStrength post rb ψ₀ :=
  measureReal_nonneg

/-- Under a probability posterior, evidence strength is at most $1$. -/
theorem evidenceStrength_le_one {Ψ : Type*} [MeasurableSpace Ψ]
    (post : Measure Ψ) [IsProbabilityMeasure post] (rb : Ψ → ℝ) (ψ₀ : Ψ) :
    evidenceStrength post rb ψ₀ ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Evidence strength is monotone in the relative belief value $RB_\Psi(\psi_0 \mid x)$. -/
theorem evidenceStrength_mono {Ψ : Type*} [MeasurableSpace Ψ]
    (post : Measure Ψ) [IsFiniteMeasure post] {rb : Ψ → ℝ} {ψ₁ ψ₂ : Ψ}
    (h : rb ψ₁ ≤ rb ψ₂) :
    evidenceStrength post rb ψ₁ ≤ evidenceStrength post rb ψ₂ :=
  measureReal_mono fun _ hψ ↦ le_trans hψ h

/-- At any relative belief estimate $\hat{\psi}$, the evidence strength equals $1$. -/
theorem evidenceStrength_eq_one_of_isRelativeBeliefEstimate {Ψ : Type*} [MeasurableSpace Ψ]
    (post : Measure Ψ) [IsProbabilityMeasure post] {rb : Ψ → ℝ} {ψ_hat : Ψ}
    (h_est : isRelativeBeliefEstimate rb ψ_hat) :
    evidenceStrength post rb ψ_hat = 1 := by
  have huniv : {ψ | rb ψ ≤ rb ψ_hat} = Set.univ := by
    ext ψ; simp [h_est ψ]
  rw [evidenceStrength_apply, huniv, probReal_univ]

/-- Complement identity for evidence strength under a probability posterior and measurable
relative belief function: $Str_{\Psi, \psi_0}(x) = 1 - \Pi_\Psi(RB_\Psi(\psi \mid x) >
RB_\Psi(\psi_0 \mid x) \mid x)$. -/
theorem evidenceStrength_eq_one_sub {Ψ : Type*} [MeasurableSpace Ψ]
    (post : Measure Ψ) [IsProbabilityMeasure post] {rb : Ψ → ℝ}
    (hrb : Measurable rb) (ψ₀ : Ψ) :
    evidenceStrength post rb ψ₀ = 1 - post.real {ψ | rb ψ₀ < rb ψ} := by
  have hmeas : MeasurableSet {ψ | rb ψ ≤ rb ψ₀} := measurableSet_le hrb measurable_const
  have hcompl : {ψ | rb ψ ≤ rb ψ₀}ᶜ = {ψ | rb ψ₀ < rb ψ} := by
    ext ψ; simp [not_le]
  have hprob := probReal_compl_eq_one_sub (μ := post) hmeas
  rw [hcompl] at hprob
  rw [evidenceStrength_apply]
  linarith

/-- Smooth density reparameterization invariance: multiplying both prior and posterior densities by
the same nonzero Jacobian factor $J(\psi)$ leaves the relative belief ratio unchanged. -/
theorem densityRelativeBelief_reparam_invariant {Ψ : Type*} (πPrior πPost J : Ψ → ℝ) {ψ : Ψ}
    (hJ : J ψ ≠ 0) :
    densityRelativeBelief (fun z ↦ πPrior z * J z) (fun z ↦ πPost z * J z) ψ =
      densityRelativeBelief πPrior πPost ψ := by
  simp [densityRelativeBelief_apply, mul_div_mul_right _ _ hJ]

/-- Radon-Nikodym derivative invariance under a measurable equivalence $g : \Psi_1 \simeq^m \Psi_2$.
-/
theorem rnDeriv_map_measurableEquiv {Ψ₁ Ψ₂ : Type*} [MeasurableSpace Ψ₁] [MeasurableSpace Ψ₂]
    (g : Ψ₁ ≃ᵐ Ψ₂) (prior post : Measure Ψ₁) [SigmaFinite prior] [SigmaFinite post]
    (hpost : post ≪ prior) :
    ∀ᵐ ψ ∂prior, (post.map g).rnDeriv (prior.map g) (g ψ) = post.rnDeriv prior ψ := by
  have : SigmaFinite (prior.map g) := g.measurableEmbedding.sigmaFinite_map
  have h_wd :
      (prior.map g).withDensity ((post.rnDeriv prior) ∘ g.symm) = post.map g := by
    ext S hS
    rw [g.map_apply, withDensity_apply _ hS,
      setLIntegral_map hS ((post.measurable_rnDeriv prior).comp g.symm.measurable) g.measurable]
    have h_ae : (fun ψ ↦ (post.rnDeriv prior ∘ g.symm) (g ψ)) = post.rnDeriv prior := by
      ext ψ; simp
    rw [h_ae, ← withDensity_apply _ (g.measurable hS),
      Measure.withDensity_rnDeriv_eq post prior hpost]
  have h_rn :
      (post.map g).rnDeriv (prior.map g) =ᵐ[prior.map g] (post.rnDeriv prior) ∘ g.symm := by
    rw [← h_wd]
    exact Measure.rnDeriv_withDensity (prior.map g)
      ((post.measurable_rnDeriv prior).comp g.symm.measurable)
  have h_meas_eq : MeasurableSet
      {y : Ψ₂ | (post.map g).rnDeriv (prior.map g) y = (post.rnDeriv prior ∘ g.symm) y} :=
    measurableSet_eq_fun ((post.map g).measurable_rnDeriv (prior.map g))
      ((post.measurable_rnDeriv prior).comp g.symm.measurable)
  have h_ae' : ∀ᵐ ψ ∂prior,
      (post.map g).rnDeriv (prior.map g) (g ψ) = (post.rnDeriv prior ∘ g.symm) (g ψ) :=
    (ae_map_iff g.measurable.aemeasurable h_meas_eq).mp h_rn
  filter_upwards [h_ae'] with ψ hψ
  simpa using hψ

/-- Pointwise Radon-Nikodym relative belief ratio invariance under a measurable equivalence. -/
theorem pointRelativeBeliefRN_map_measurableEquiv {Ψ₁ Ψ₂ : Type*}
    [MeasurableSpace Ψ₁] [MeasurableSpace Ψ₂]
    (g : Ψ₁ ≃ᵐ Ψ₂) (prior post : Measure Ψ₁) [SigmaFinite prior] [SigmaFinite post]
    (hpost : post ≪ prior) :
    ∀ᵐ ψ ∂prior,
      pointRelativeBeliefRN (prior.map g) (post.map g) (g ψ) =
        pointRelativeBeliefRN prior post ψ := by
  filter_upwards [rnDeriv_map_measurableEquiv g prior post hpost] with ψ hψ
  simp [pointRelativeBeliefRN_apply, hψ]

/-- Plausible region covariance under an equivalence $g : \Psi_1 \simeq \Psi_2$. -/
theorem plausibleRegion_comp_equiv {Ψ₁ Ψ₂ : Type*} (g : Ψ₁ ≃ Ψ₂) (rb : Ψ₁ → ℝ) :
    plausibleRegion (rb ∘ g.symm) = g '' plausibleRegion rb := by
  ext y
  simp only [mem_plausibleRegion_iff, Function.comp_apply, mem_image]
  refine ⟨fun hy ↦ ⟨g.symm y, hy, g.apply_symm_apply y⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  simpa using hx

/-- Relative belief estimate covariance under an equivalence $g : \Psi_1 \simeq \Psi_2$. -/
theorem isRelativeBeliefEstimate_comp_equiv {Ψ₁ Ψ₂ : Type*} (g : Ψ₁ ≃ Ψ₂) (rb : Ψ₁ → ℝ)
    (ψ_hat : Ψ₁) :
    isRelativeBeliefEstimate (rb ∘ g.symm) (g ψ_hat) ↔ isRelativeBeliefEstimate rb ψ_hat := by
  simp only [isRelativeBeliefEstimate_iff, Function.comp_apply, Equiv.symm_apply_apply]
  refine ⟨fun h ψ ↦ ?_, fun h y ↦ h (g.symm y)⟩
  simpa using h (g ψ)

/-- Evidence strength invariance under a measurable equivalence $g : \Psi_1 \simeq^m \Psi_2$. -/
theorem evidenceStrength_map_measurableEquiv {Ψ₁ Ψ₂ : Type*}
    [MeasurableSpace Ψ₁] [MeasurableSpace Ψ₂]
    (g : Ψ₁ ≃ᵐ Ψ₂) (post : Measure Ψ₁) (rb : Ψ₁ → ℝ) (ψ₀ : Ψ₁) :
    evidenceStrength (post.map g) (rb ∘ g.symm) (g ψ₀) = evidenceStrength post rb ψ₀ := by
  simp only [evidenceStrength_apply, measureReal_def, g.map_apply]
  congr 2
  ext ψ
  simp

end RelativeBeliefInferences

/-! ### 2. Likelihood Theory, Credible Regions, Score Identities, and KL Divergence -/

section LikelihoodAndCredibleRegions

/-- Two functions on $\Theta$ are likelihood-equivalent if one is a positive scalar multiple of the
other. -/
def likelihoodEquivalent {Θ : Type*} (L₁ L₂ : Θ → ℝ) : Prop :=
  ∃ c > 0, ∀ θ, L₁ θ = c * L₂ θ

theorem likelihoodEquivalent_def {Θ : Type*} (L₁ L₂ : Θ → ℝ) :
    likelihoodEquivalent L₁ L₂ ↔ ∃ c > 0, ∀ θ, L₁ θ = c * L₂ θ := Iff.rfl

@[simp, grind =]
theorem likelihoodEquivalent_iff {Θ : Type*} {L₁ L₂ : Θ → ℝ} :
    likelihoodEquivalent L₁ L₂ ↔ ∃ c > 0, ∀ θ, L₁ θ = c * L₂ θ := Iff.rfl

theorem likelihoodEquivalent_refl {Θ : Type*} (L : Θ → ℝ) :
    likelihoodEquivalent L L :=
  ⟨1, zero_lt_one, fun _ ↦ (one_mul _).symm⟩

theorem likelihoodEquivalent_symm {Θ : Type*} {L₁ L₂ : Θ → ℝ}
    (h : likelihoodEquivalent L₁ L₂) : likelihoodEquivalent L₂ L₁ := by
  obtain ⟨c, hc, hL⟩ := h
  refine ⟨c⁻¹, inv_pos.mpr hc, fun θ ↦ ?_⟩
  rw [hL θ, inv_mul_cancel_left₀ hc.ne']

theorem likelihoodEquivalent_trans {Θ : Type*} {L₁ L₂ L₃ : Θ → ℝ}
    (h₁₂ : likelihoodEquivalent L₁ L₂) (h₂₃ : likelihoodEquivalent L₂ L₃) :
    likelihoodEquivalent L₁ L₃ := by
  obtain ⟨c₁, hc₁, h₁⟩ := h₁₂
  obtain ⟨c₂, hc₂, h₂⟩ := h₂₃
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, fun θ ↦ ?_⟩
  rw [h₁ θ, h₂ θ, mul_assoc]

/-- Likelihood equivalence forms an equivalence relation on $\Theta \to \mathbb{R}$. -/
theorem likelihoodEquivalent_equivalence (Θ : Type*) :
    Equivalence (likelihoodEquivalent (Θ := Θ)) where
  refl := likelihoodEquivalent_refl
  symm := likelihoodEquivalent_symm
  trans := likelihoodEquivalent_trans

/-- For the full model parameter $\theta$, the relative belief ratio $RB(\theta \mid x) =
f_\theta(x) / m(x)$ is likelihood-equivalent to the likelihood $\theta \mapsto f_\theta(x)$
whenever $m(x) > 0$. -/
theorem likelihoodEquivalent_relativeBelief_ratio {Θ : Type*} (f : Θ → ℝ) {m : ℝ} (hm : 0 < m) :
    likelihoodEquivalent (fun θ ↦ f θ / m) f :=
  ⟨m⁻¹, inv_pos.mpr hm, fun θ ↦ div_eq_inv_mul (f θ) m⟩

/-- When the posterior density is $\pi(\theta \mid x) = \pi(\theta) f_\theta(x) / m(x)$ with
$\pi(\theta) > 0$ and $m(x) > 0$, `densityRelativeBelief` is likelihood-equivalent to
$f_\theta(x)$. -/
theorem likelihoodEquivalent_densityRelativeBelief {Θ : Type*} {πPrior f : Θ → ℝ} {m : ℝ}
    (hπ : ∀ θ, 0 < πPrior θ) (hm : 0 < m) :
    likelihoodEquivalent (densityRelativeBelief πPrior (fun θ ↦ πPrior θ * f θ / m)) f := by
  refine ⟨m⁻¹, inv_pos.mpr hm, fun θ ↦ ?_⟩
  simp only [densityRelativeBelief_apply]
  have hπ_ne : πPrior θ ≠ 0 := (hπ θ).ne'
  field_simp [hπ_ne, hm.ne']

/-- The posterior normalization $\int c f_\theta(x)\, d\Pi(\theta) = 1$ uniquely determines the
proportionality constant $c = 1 / m(x)$ where $m(x) = \int f_\theta(x)\, d\Pi(\theta) > 0$. -/
theorem likelihoodEquivalent_uniq_evidence_norm {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) {f : Θ → ℝ} {c : ℝ}
    (_hm_pos : 0 < ∫ θ, f θ ∂prior) (hc_norm : ∫ θ, (c * f θ) ∂prior = 1) :
    c = 1 / ∫ θ, f θ ∂prior := by
  rw [integral_const_mul] at hc_norm
  exact eq_one_div_of_mul_eq_one_left hc_norm

/-- Maximizing the relative belief ratio $f_\theta(x) / m(x)$ is equivalent to maximum likelihood
estimation whenever $m(x) > 0$. -/
theorem isRelativeBeliefEstimate_iff_isMLE {Θ : Type*} {f : Θ → ℝ} {m : ℝ} (hm : 0 < m)
    {θ_hat : Θ} :
    isRelativeBeliefEstimate (fun θ ↦ f θ / m) θ_hat ↔ ∀ θ, f θ ≤ f θ_hat := by
  simp only [isRelativeBeliefEstimate_iff]
  refine ⟨fun h θ ↦ (div_le_div_iff_of_pos_right hm).mp (h θ),
    fun h θ ↦ (div_le_div_iff_of_pos_right hm).mpr (h θ)⟩

/-- For $m(x) > 0$, the plausible region $Pl(x)$ is the superlevel likelihood region
$\{\theta : m(x) < f_\theta(x)\}$. -/
theorem plausibleRegion_eq_likelihoodRegion {Θ : Type*} (f : Θ → ℝ) {m : ℝ} (hm : 0 < m) :
    plausibleRegion (fun θ ↦ f θ / m) = {θ | m < f θ} := by
  ext θ
  simp only [mem_plausibleRegion_iff, mem_ofPred_eq, one_lt_div hm]

/-- Threshold $c_\gamma(x) = \inf \{c \in \mathbb{R} : \Pi(\{\theta : RB(\theta \mid x) \le c\}
\mid x) \ge 1 - \gamma\}$ for the $\gamma$-relative belief credible region. -/
@[expose] noncomputable def rbCredibleThreshold {Θ : Type*} [MeasurableSpace Θ]
    (post : Measure Θ) (rb : Θ → ℝ) (γ : ℝ) : ℝ :=
  sInf {c : ℝ | 1 - γ ≤ post.real {θ | rb θ ≤ c}}

theorem rbCredibleThreshold_def {Θ : Type*} [MeasurableSpace Θ]
    (post : Measure Θ) (rb : Θ → ℝ) (γ : ℝ) :
    rbCredibleThreshold post rb γ = sInf {c : ℝ | 1 - γ ≤ post.real {θ | rb θ ≤ c}} := rfl

/-- The $\gamma$-relative belief credible region
$C_\gamma(x) = \{\theta : RB(\theta \mid x) \ge c_\gamma(x)\}$. -/
@[expose] noncomputable def rbCredibleRegion {Θ : Type*} [MeasurableSpace Θ]
    (post : Measure Θ) (rb : Θ → ℝ) (γ : ℝ) : Set Θ :=
  {θ | rbCredibleThreshold post rb γ ≤ rb θ}

theorem rbCredibleRegion_def {Θ : Type*} [MeasurableSpace Θ]
    (post : Measure Θ) (rb : Θ → ℝ) (γ : ℝ) :
    rbCredibleRegion post rb γ = {θ | rbCredibleThreshold post rb γ ≤ rb θ} := rfl

@[simp, grind =]
theorem mem_rbCredibleRegion_iff {Θ : Type*} [MeasurableSpace Θ]
    {post : Measure Θ} {rb : Θ → ℝ} {γ : ℝ} {θ : Θ} :
    θ ∈ rbCredibleRegion post rb γ ↔ rbCredibleThreshold post rb γ ≤ rb θ := Iff.rfl

private lemma bddBelow_rbCredibleThreshold_set {Θ : Type*} [MeasurableSpace Θ]
    (post : Measure Θ) [IsProbabilityMeasure post] {rb : Θ → ℝ}
    (hrb : Measurable rb) {γ : ℝ} (hγ1 : γ < 1) :
    BddBelow {c : ℝ | 1 - γ ≤ post.real {θ | rb θ ≤ c}} := by
  let E : ℕ → Set Θ := fun n ↦ {θ | rb θ ≤ -(n + 1 : ℝ)}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ measurableSet_le hrb measurable_const
  have hE_anti : Antitone E := by
    intro m n hmn θ hθ
    have hle : -(n + 1 : ℝ) ≤ -(m + 1 : ℝ) := by
      have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
      linarith
    exact le_trans hθ hle
  have hE_inter : (⋂ n : ℕ, E n) = ∅ := by
    ext θ
    simp only [mem_iInter, E, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt (-rb θ)
    exact ⟨n, by linarith⟩
  have h_tendsto : Tendsto (fun n ↦ post (E n)) atTop (𝓝 0) := by
    rw [← measure_empty (μ := post), ← hE_inter]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top post (E 0)⟩
  have h_real_tendsto : Tendsto (fun n ↦ post.real (E n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_tendsto
  obtain ⟨N, hN⟩ := ((tendsto_order.mp h_real_tendsto).2 (1 - γ) (sub_pos.mpr hγ1)).exists
  refine ⟨-(N + 1 : ℝ), fun c hc ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hsub : {θ | rb θ ≤ c} ⊆ E N := fun θ hθ ↦ le_trans hθ hlt.le
  have hle : post.real {θ | rb θ ≤ c} ≤ post.real (E N) := measureReal_mono hsub
  linarith [show 1 - γ ≤ post.real {θ | rb θ ≤ c} from hc]

private lemma nonempty_rbCredibleThreshold_set {Θ : Type*} [MeasurableSpace Θ]
    (post : Measure Θ) [IsProbabilityMeasure post] {rb : Θ → ℝ}
    {γ : ℝ} (hγ0 : 0 < γ) :
    {c : ℝ | 1 - γ ≤ post.real {θ | rb θ ≤ c}}.Nonempty := by
  let U : ℕ → Set Θ := fun n ↦ {θ | rb θ ≤ (n : ℝ)}
  have hU_mono : Monotone U := by
    intro m n hmn θ hθ
    change rb θ ≤ (n : ℝ)
    exact le_trans (show rb θ ≤ (m : ℝ) from hθ) (Nat.cast_le.mpr hmn)
  have hU_union : (⋃ n : ℕ, U n) = Set.univ := by
    ext θ
    simp only [mem_iUnion, U, mem_ofPred_eq, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge (rb θ)
    exact ⟨n, hn⟩
  have h_tendsto : Tendsto (fun n ↦ post (U n)) atTop (𝓝 1) := by
    rw [← measure_univ (μ := post), ← hU_union]
    exact tendsto_measure_iUnion_atTop hU_mono
  have h_real_tendsto : Tendsto (fun n ↦ post.real (U n)) atTop (𝓝 1) :=
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h_tendsto
  obtain ⟨N, hN⟩ := ((tendsto_order.mp h_real_tendsto).1 (1 - γ) (by linarith)).exists
  exact ⟨(N : ℝ), hN.le⟩

/-- Posterior coverage of the $\gamma$-relative belief credible region: for any $0 < \gamma < 1$,
$\Pi(C_\gamma(x) \mid x) \ge \gamma$. -/
theorem rbCredibleRegion_coverage {Θ : Type*} [MeasurableSpace Θ]
    (post : Measure Θ) [IsProbabilityMeasure post] {rb : Θ → ℝ}
    (hrb : Measurable rb) {γ : ℝ} (hγ1 : γ < 1) :
    γ ≤ post.real (rbCredibleRegion post rb γ) := by
  set c₀ := rbCredibleThreshold post rb γ
  set S := {c : ℝ | 1 - γ ≤ post.real {θ | rb θ ≤ c}}
  have hS_bdd : BddBelow S := bddBelow_rbCredibleThreshold_set post hrb hγ1
  let A : ℕ → Set Θ := fun n ↦ {θ | rb θ ≤ c₀ - 1 / (n + 1 : ℝ)}
  have hA_mono : Monotone A := by
    intro m n hmn θ hθ
    change rb θ ≤ c₀ - 1 / (n + 1 : ℝ)
    have hθ' : rb θ ≤ c₀ - 1 / (m + 1 : ℝ) := hθ
    have hstep : 1 / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) := by gcongr
    linarith
  have hA_union : (⋃ n : ℕ, A n) = {θ | rb θ < c₀} := by
    ext θ
    simp only [mem_iUnion, A, mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hθ ↦ ?_⟩
    · have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hθ)
      exact ⟨n, by linarith⟩
  have h_tendsto : Tendsto (fun n ↦ post (A n)) atTop (𝓝 (post {θ | rb θ < c₀})) := by
    rw [← hA_union]
    exact tendsto_measure_iUnion_atTop hA_mono
  have h_real_tendsto :
      Tendsto (fun n ↦ post.real (A n)) atTop (𝓝 (post.real {θ | rb θ < c₀})) :=
    (ENNReal.tendsto_toReal (measure_ne_top post {θ | rb θ < c₀})).comp h_tendsto
  have h_bound : ∀ n : ℕ, post.real (A n) ≤ 1 - γ := by
    intro n
    have hc₀ : c₀ = sInf S := rfl
    have hlt : c₀ - 1 / (n + 1 : ℝ) < sInf S := by
      have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
    have hnot : c₀ - 1 / (n + 1 : ℝ) ∉ S := notMem_of_lt_csInf hlt hS_bdd
    simp only [S, mem_ofPred_eq, not_le] at hnot
    exact hnot.le
  have h_lt_le : post.real {θ | rb θ < c₀} ≤ 1 - γ :=
    le_of_tendsto' h_real_tendsto h_bound
  have hmeas : MeasurableSet (rbCredibleRegion post rb γ) :=
    measurableSet_le measurable_const hrb
  have hcompl : (rbCredibleRegion post rb γ)ᶜ = {θ | rb θ < c₀} := by
    ext θ; simp [c₀, not_le]
  have hprob := probReal_compl_eq_one_sub (μ := post) hmeas
  rw [hcompl] at hprob
  linarith

/-- Whenever $0 < \gamma < \Pi(Pl(x) \mid x)$, the credible threshold satisfies $c_\gamma(x) > 1$.
-/
theorem one_lt_rbCredibleThreshold_of_lt_plausible {Θ : Type*} [MeasurableSpace Θ]
    (post : Measure Θ) [IsProbabilityMeasure post] {rb : Θ → ℝ}
    (hrb : Measurable rb) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ_pl : γ < post.real (plausibleRegion rb)) :
    1 < rbCredibleThreshold post rb γ := by
  set S := {c : ℝ | 1 - γ ≤ post.real {θ | rb θ ≤ c}}
  have hS_ne : S.Nonempty := nonempty_rbCredibleThreshold_set post hγ0
  have hPl_meas : MeasurableSet (plausibleRegion rb) := measurableSet_plausibleRegion hrb
  have hcompl : (plausibleRegion rb)ᶜ = {θ | rb θ ≤ 1} := by
    ext θ; simp [not_lt]
  have h_le1 : post.real {θ | rb θ ≤ 1} = 1 - post.real (plausibleRegion rb) := by
    rw [← hcompl, probReal_compl_eq_one_sub hPl_meas]
  let F : ℕ → Set Θ := fun n ↦ {θ | rb θ ≤ 1 + 1 / (n + 1 : ℝ)}
  have hF_meas : ∀ n, MeasurableSet (F n) := fun n ↦ measurableSet_le hrb measurable_const
  have hF_anti : Antitone F := by
    intro m n hmn θ hθ
    change rb θ ≤ 1 + 1 / (m + 1 : ℝ)
    have hθ' : rb θ ≤ 1 + 1 / (n + 1 : ℝ) := hθ
    have hstep : 1 / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) := by gcongr
    linarith
  have hF_inter : (⋂ n : ℕ, F n) = {θ | rb θ ≤ 1} := by
    ext θ
    simp only [mem_iInter, F, mem_ofPred_eq]
    refine ⟨fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_, fun h n ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [h n]
    · have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
  have h_tendsto : Tendsto (fun n ↦ post (F n)) atTop (𝓝 (post {θ | rb θ ≤ 1})) := by
    rw [← hF_inter]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hF_meas n).nullMeasurableSet) hF_anti
      ⟨0, measure_ne_top post (F 0)⟩
  have h_real_tendsto :
      Tendsto (fun n ↦ post.real (F n)) atTop (𝓝 (post.real {θ | rb θ ≤ 1})) :=
    (ENNReal.tendsto_toReal (measure_ne_top post {θ | rb θ ≤ 1})).comp h_tendsto
  obtain ⟨N, hN⟩ := ((tendsto_order.mp h_real_tendsto).2 (1 - γ) (by linarith)).exists
  have h_lb : ∀ c ∈ S, 1 + 1 / (N + 1 : ℝ) ≤ c := by
    intro c hc
    by_contra hlt
    push Not at hlt
    have hsub : {θ | rb θ ≤ c} ⊆ F N := fun θ hθ ↦ le_trans hθ hlt.le
    have hle : post.real {θ | rb θ ≤ c} ≤ post.real (F N) := measureReal_mono hsub
    linarith [show 1 - γ ≤ post.real {θ | rb θ ≤ c} from hc]
  have h_inf : 1 + 1 / (N + 1 : ℝ) ≤ sInf S := le_csInf hS_ne h_lb
  have : (0 : ℝ) < 1 / (N + 1 : ℝ) := by positivity
  rw [rbCredibleThreshold_def]
  linarith

/-- Whenever $0 < \gamma < \Pi(Pl(x) \mid x)$, every point in the $\gamma$-relative belief
credible region $C_\gamma(x)$ has evidence in its favor: $C_\gamma(x) \subseteq Pl(x)$. -/
theorem rbCredibleRegion_subset_plausibleRegion {Θ : Type*} [MeasurableSpace Θ]
    (post : Measure Θ) [IsProbabilityMeasure post] {rb : Θ → ℝ}
    (hrb : Measurable rb) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ_pl : γ < post.real (plausibleRegion rb)) :
    rbCredibleRegion post rb γ ⊆ plausibleRegion rb := by
  have hc := one_lt_rbCredibleThreshold_of_lt_plausible post hrb hγ0 hγ_pl
  intro θ hθ
  exact lt_of_lt_of_le hc hθ

/-- Each $\gamma$-relative belief credible region is also a likelihood region
$\{\theta : c_\gamma(x) m(x) \le f_\theta(x)\}$ whenever $m(x) > 0$. -/
theorem rbCredibleRegion_eq_likelihoodRegion {Θ : Type*} [MeasurableSpace Θ]
    (post : Measure Θ) (f : Θ → ℝ) {m : ℝ} (hm : 0 < m) (γ : ℝ) :
    rbCredibleRegion post (fun θ ↦ f θ / m) γ =
      {θ | rbCredibleThreshold post (fun θ ↦ f θ / m) γ * m ≤ f θ} := by
  ext θ
  simp only [mem_rbCredibleRegion_iff, mem_ofPred_eq, le_div_iff₀ hm]

end LikelihoodAndCredibleRegions

/-! ### 3. Score Identities, Fisher Information, and Discrete Bayes Factors -/

section ScoreAndDiscreteBayesFactor

/-- All derivatives of $\log RB(\theta \mid x) = \log(f_\theta(x) / m(x))$ with respect to
$\theta$ coincide with those of the log-likelihood $\log f_\theta(x)$: first derivative identity.
-/
theorem deriv_log_densityRelativeBelief_eq_score {𝒳 : Type*} (f : ℝ → 𝒳 → ℝ) {m : ℝ}
    (hm : 0 < m) {θ : ℝ} {x : 𝒳} (hf_pos : 0 < f θ x)
    (hf_cont : ContinuousAt (fun θ' ↦ f θ' x) θ) :
    deriv (fun θ' ↦ Real.log (f θ' x / m)) θ = deriv (fun θ' ↦ Real.log (f θ' x)) θ := by
  have hev : (fun θ' ↦ Real.log (f θ' x / m)) =ᶠ[𝓝 θ]
      fun θ' ↦ Real.log (f θ' x) - Real.log m := by
    filter_upwards [(tendsto_order.mp hf_cont).1 0 hf_pos] with θ' hθ'
    exact Real.log_div hθ'.ne' hm.ne'
  rw [hev.deriv_eq, deriv_sub_const]

/-- Second derivative of $\log(f_\theta(x) / m(x))$ coincides with that of $\log f_\theta(x)$. -/
theorem iteratedDeriv_two_log_densityRelativeBelief_eq {𝒳 : Type*} (f : ℝ → 𝒳 → ℝ) {m : ℝ}
    (hm : 0 < m) {θ : ℝ} {x : 𝒳} (hf_pos : 0 < f θ x)
    (hf_cont : ContinuousAt (fun θ' ↦ f θ' x) θ) :
    iteratedDeriv 2 (fun θ' ↦ Real.log (f θ' x / m)) θ =
      iteratedDeriv 2 (fun θ' ↦ Real.log (f θ' x)) θ := by
  have hev : (fun θ' ↦ Real.log (f θ' x / m)) =ᶠ[𝓝 θ]
      fun θ' ↦ Real.log (f θ' x) - Real.log m := by
    filter_upwards [(tendsto_order.mp hf_cont).1 0 hf_pos] with θ' hθ'
    exact Real.log_div hθ'.ne' hm.ne'
  have hev1 : deriv (fun θ' ↦ Real.log (f θ' x / m)) =ᶠ[𝓝 θ]
      deriv (fun θ' ↦ Real.log (f θ' x)) := by
    filter_upwards [hev.eventuallyEq_nhds] with θ' hθ'
    rw [hθ'.deriv_eq, deriv_sub_const]
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  exact hev1.deriv_eq

private lemma deriv_eq_mul_deriv_log_div {f : ℝ → ℝ} {m θ : ℝ} (hm : 0 < m)
    (hf_pos : 0 < f θ) (hf_diff : DifferentiableAt ℝ f θ) :
    deriv f θ = f θ * deriv (fun θ' ↦ Real.log (f θ' / m)) θ := by
  have hdiv_ne : f θ / m ≠ 0 := div_ne_zero hf_pos.ne' hm.ne'
  have hlog : HasDerivAt (fun θ' ↦ Real.log (f θ' / m))
      ((deriv f θ / m) / (f θ / m)) θ :=
    (hf_diff.hasDerivAt.div_const m).log hdiv_ne
  rw [hlog.deriv]
  field_simp [hf_pos.ne', hm.ne']

private lemma aestronglyMeasurable_deriv_of_eventually {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {f : ℝ → 𝒳 → ℝ} {θ₀ : ℝ}
    (hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (f θ) μ)
    (hf_diff : ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun θ' ↦ f θ' x) θ₀) :
    AEStronglyMeasurable (fun x ↦ deriv (fun θ' ↦ f θ' x) θ₀) μ := by
  let seq : ℕ → 𝒳 → ℝ := fun n x ↦
    ((n + 1 : ℝ)) • (f (θ₀ + 1 / (n + 1 : ℝ)) x - f θ₀ x)
  have h_tendsto : Tendsto (fun n : ℕ ↦ θ₀ + 1 / (n + 1 : ℝ)) atTop (𝓝 θ₀) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
  have h_seq_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (seq n) μ := by
    filter_upwards [h_tendsto.eventually hF_meas] with n hn
    exact (hn.sub hF_meas.self_of_nhds).const_smul (n + 1 : ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h_seq_meas
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ hN (k + N) (Nat.le_add_left N k)) ?_
  filter_upwards [hf_diff] with x hx
  have hslope := (hx.hasDerivAt).tendsto_slope_zero
  have h_sub : Tendsto (fun k : ℕ ↦ 1 / ((k + N : ℕ) + 1 : ℝ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(tendsto_one_div_add_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat N),
      Eventually.of_forall fun k ↦
        (by positivity : (0 : ℝ) < 1 / ((k + N : ℕ) + 1 : ℝ)).ne'⟩
  have hcomp := hslope.comp h_sub
  refine hcomp.congr fun k ↦ ?_
  simp only [Function.comp_apply, seq, smul_eq_mul, Nat.cast_add, one_div, inv_inv]

/-- First Bartlett / score identity: differentiating $\int f_\theta(x)\, d\mu(x) = 1$ under the
integral sign yields $\mathbb{E}_\theta[\partial_\theta \log RB(\theta \mid x)] = 0$. -/
theorem integral_score_log_rb_eq_zero {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {f : ℝ → 𝒳 → ℝ} {m : ℝ} (hm : 0 < m) {θ₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 θ₀)
    {bound : 𝒳 → ℝ}
    (hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (f θ) μ)
    (hF_int : Integrable (f θ₀) μ)
    (hf_pos : ∀ᵐ x ∂μ, ∀ θ ∈ s, 0 < f θ x)
    (hf_diff : ∀ᵐ x ∂μ, ∀ θ ∈ s, DifferentiableAt ℝ (fun θ' ↦ f θ' x) θ)
    (h_bound : ∀ᵐ x ∂μ, ∀ θ ∈ s, ‖deriv (fun θ' ↦ f θ' x) θ‖ ≤ bound x)
    (hbound_int : Integrable bound μ)
    (h_norm : ∀ᶠ θ in 𝓝 θ₀, ∫ x, f θ x ∂μ = 1) :
    ∫ x, f θ₀ x * deriv (fun θ' ↦ Real.log (f θ' x / m)) θ₀ ∂μ = 0 := by
  have hθ₀_s : θ₀ ∈ s := mem_of_mem_nhds hs
  have hF'_meas : AEStronglyMeasurable (fun x ↦ deriv (fun θ' ↦ f θ' x) θ₀) μ :=
    aestronglyMeasurable_deriv_of_eventually hF_meas (hf_diff.mono fun _ h ↦ h θ₀ hθ₀_s)
  have h_dom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := f) (F' := fun θ x ↦ deriv (fun θ' ↦ f θ' x) θ)
    hs hF_meas hF_int hF'_meas h_bound hbound_int
    (hf_diff.mono fun x hx θ hθ ↦ (hx θ hθ).hasDerivAt)
  have h_const : HasDerivAt (fun θ ↦ ∫ x, f θ x ∂μ) 0 θ₀ :=
    (hasDerivAt_const θ₀ (1 : ℝ)).congr_of_eventuallyEq h_norm
  have h_int_zero : ∫ x, deriv (fun θ' ↦ f θ' x) θ₀ ∂μ = 0 :=
    h_dom.2.unique h_const
  have h_ae : (fun x ↦ f θ₀ x * deriv (fun θ' ↦ Real.log (f θ' x / m)) θ₀) =ᵐ[μ]
      fun x ↦ deriv (fun θ' ↦ f θ' x) θ₀ := by
    filter_upwards [hf_pos, hf_diff] with x hx_pos hx_diff
    exact (deriv_eq_mul_deriv_log_div hm (hx_pos θ₀ hθ₀_s) (hx_diff θ₀ hθ₀_s)).symm
  rw [integral_congr_ae h_ae, h_int_zero]

/-- Second Bartlett / Fisher information identity: differentiating twice under the integral sign
yields $\mathbb{E}_\theta[-\partial_\theta^2 \log RB(\theta \mid x)] =
\mathbb{E}_\theta[(\partial_\theta \log RB(\theta \mid x))^2]$. -/
theorem integral_neg_second_deriv_log_rb_eq_fisherInfo {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {f : ℝ → 𝒳 → ℝ} {m : ℝ} (hm : 0 < m) {θ₀ : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 θ₀) {bound : 𝒳 → ℝ}
    (hG_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun x ↦ deriv (fun θ' ↦ f θ' x) θ) μ)
    (hG_int : Integrable (fun x ↦ deriv (fun θ' ↦ f θ' x) θ₀) μ)
    (hf_pos : ∀ᵐ x ∂μ, ∀ θ ∈ s, 0 < f θ x)
    (hf_diff₁ : ∀ᵐ x ∂μ, ∀ θ ∈ s, DifferentiableAt ℝ (fun θ' ↦ f θ' x) θ)
    (hf_diff₂ : ∀ᵐ x ∂μ, ∀ θ ∈ s,
      DifferentiableAt ℝ (fun θ' ↦ deriv (fun u ↦ f u x) θ') θ)
    (h_bound : ∀ᵐ x ∂μ, ∀ θ ∈ s, ‖iteratedDeriv 2 (fun θ' ↦ f θ' x) θ‖ ≤ bound x)
    (hbound_int : Integrable bound μ)
    (h_score_zero : ∀ᶠ θ in 𝓝 θ₀, ∫ x, deriv (fun θ' ↦ f θ' x) θ ∂μ = 0)
    (h_fisher_int :
      Integrable (fun x ↦ f θ₀ x * (deriv (fun θ' ↦ Real.log (f θ' x / m)) θ₀) ^ 2) μ)
    (h_hess_int :
      Integrable (fun x ↦ f θ₀ x * iteratedDeriv 2 (fun θ' ↦ Real.log (f θ' x / m)) θ₀) μ) :
    ∫ x, f θ₀ x * (-iteratedDeriv 2 (fun θ' ↦ Real.log (f θ' x / m)) θ₀) ∂μ =
      ∫ x, f θ₀ x * (deriv (fun θ' ↦ Real.log (f θ' x / m)) θ₀) ^ 2 ∂μ := by
  have hθ₀_s : θ₀ ∈ s := mem_of_mem_nhds hs
  have hG'_meas :
      AEStronglyMeasurable (fun x ↦ iteratedDeriv 2 (fun θ' ↦ f θ' x) θ₀) μ := by
    have hm_d := aestronglyMeasurable_deriv_of_eventually hG_meas
      (hf_diff₂.mono fun _ h ↦ h θ₀ hθ₀_s)
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hm_d
  have h_dom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun θ x ↦ deriv (fun u ↦ f u x) θ)
    (F' := fun θ x ↦ iteratedDeriv 2 (fun u ↦ f u x) θ)
    hs hG_meas hG_int hG'_meas h_bound hbound_int
    (hf_diff₂.mono fun x hx θ hθ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hx θ hθ).hasDerivAt)
  have h_const : HasDerivAt (fun θ ↦ ∫ x, deriv (fun θ' ↦ f θ' x) θ ∂μ) 0 θ₀ :=
    (hasDerivAt_const θ₀ (0 : ℝ)).congr_of_eventuallyEq h_score_zero
  have h_int2_zero : ∫ x, iteratedDeriv 2 (fun θ' ↦ f θ' x) θ₀ ∂μ = 0 :=
    h_dom.2.unique h_const
  have h_pt :
      (fun x ↦ iteratedDeriv 2 (fun θ' ↦ f θ' x) θ₀) =ᵐ[μ]
        fun x ↦ f θ₀ x * (deriv (fun θ' ↦ Real.log (f θ' x / m)) θ₀) ^ 2 +
          f θ₀ x * iteratedDeriv 2 (fun θ' ↦ Real.log (f θ' x / m)) θ₀ := by
    filter_upwards [hf_pos, hf_diff₁, hf_diff₂] with x hx_pos hx_d₁ hx_d₂
    let ℓ : ℝ → ℝ := fun θ' ↦ Real.log (f θ' x / m)
    have h_eq_nhds : (fun θ' ↦ deriv (fun u ↦ f u x) θ') =ᶠ[𝓝 θ₀]
        fun θ' ↦ f θ' x * deriv ℓ θ' := by
      filter_upwards [hs] with θ' hθ'
      exact deriv_eq_mul_deriv_log_div hm (hx_pos θ' hθ') (hx_d₁ θ' hθ')
    have h_dℓ_diff : DifferentiableAt ℝ (deriv ℓ) θ₀ := by
      have h_quot : (fun θ' ↦ deriv (fun u ↦ f u x) θ' / f θ' x) =ᶠ[𝓝 θ₀] deriv ℓ := by
        filter_upwards [hs] with θ' hθ'
        rw [deriv_eq_mul_deriv_log_div hm (hx_pos θ' hθ') (hx_d₁ θ' hθ')]
        exact mul_div_cancel_left₀ _ (hx_pos θ' hθ').ne'
      exact ((hx_d₂ θ₀ hθ₀_s).div (hx_d₁ θ₀ hθ₀_s) (hx_pos θ₀ hθ₀_s).ne').congr_of_eventuallyEq
        h_quot.symm
    have h_prod : HasDerivAt (fun θ' ↦ f θ' x * deriv ℓ θ')
        (deriv (fun u ↦ f u x) θ₀ * deriv ℓ θ₀ + f θ₀ x * deriv (deriv ℓ) θ₀) θ₀ :=
      (hx_d₁ θ₀ hθ₀_s).hasDerivAt.mul h_dℓ_diff.hasDerivAt
    have h_deriv2 : iteratedDeriv 2 (fun θ' ↦ f θ' x) θ₀ =
        deriv (fun u ↦ f u x) θ₀ * deriv ℓ θ₀ + f θ₀ x * iteratedDeriv 2 ℓ θ₀ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
        h_eq_nhds.deriv_eq]
      exact h_prod.deriv
    rw [h_deriv2, deriv_eq_mul_deriv_log_div hm (hx_pos θ₀ hθ₀_s) (hx_d₁ θ₀ hθ₀_s)]
    ring
  rw [integral_congr_ae h_pt, integral_add h_fisher_int h_hess_int] at h_int2_zero
  have h_neg :
      ∫ x, f θ₀ x * (-iteratedDeriv 2 (fun θ' ↦ Real.log (f θ' x / m)) θ₀) ∂μ =
        -(∫ x, f θ₀ x * iteratedDeriv 2 (fun θ' ↦ Real.log (f θ' x / m)) θ₀ ∂μ) := by
    rw [← integral_neg]
    congr 1
    ext x
    ring
  rw [h_neg]
  linarith

/-- Discrete point Bayes factor
$BF(\theta \mid x) = \frac{f_\theta(x)\pi(\theta)}{m(x) - f_\theta(x)\pi(\theta)} \cdot
\frac{1 - \pi(\theta)}{\pi(\theta)}$ on a discrete parameter space. -/
@[expose] noncomputable def discretePointBayesFactor {Θ 𝒳 : Type*} (π : Θ → ℝ) (f : Θ → 𝒳 → ℝ)
    (θ : Θ) (x : 𝒳) : ℝ :=
  (f θ x * π θ / (discretePredictive π f x - f θ x * π θ)) * ((1 - π θ) / π θ)

theorem discretePointBayesFactor_def {Θ 𝒳 : Type*} (π : Θ → ℝ) (f : Θ → 𝒳 → ℝ)
    (θ : Θ) (x : 𝒳) :
    discretePointBayesFactor π f θ x =
      (f θ x * π θ / (discretePredictive π f x - f θ x * π θ)) * ((1 - π θ) / π θ) := rfl

@[simp, grind =]
theorem discretePointBayesFactor_apply {Θ 𝒳 : Type*} (π : Θ → ℝ) (f : Θ → 𝒳 → ℝ)
    (θ : Θ) (x : 𝒳) :
    discretePointBayesFactor π f θ x =
      (f θ x * π θ / (discretePredictive π f x - f θ x * π θ)) * ((1 - π θ) / π θ) := rfl

/-- On a discrete parameter space, the singleton Bayes factor for $\{\theta\}$ agrees with
`discretePointBayesFactor`. -/
theorem bayesFactor_discretePosterior_singleton_eq {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {π : Θ → ℝ} {f : Θ → 𝒳 → ℝ} (θ : Θ) (x : 𝒳)
    (hπ_nn : ∀ θ', 0 ≤ π θ') (hπ_sum : Summable π) (hπ1 : ∑' θ', π θ' = 1)
    (hf_nn : ∀ θ', 0 ≤ f θ' x) (hpf_sum : Summable (fun θ' ↦ π θ' * f θ' x))
    (hSAc : 0 < ∑' θ', ({θ}ᶜ : Set Θ).indicator (fun θ' ↦ π θ' * f θ' x) θ') :
    bayesFactor (discreteMeasure π) (discretePosterior π f x) {θ} =
      discretePointBayesFactor π f θ x := by
  rw [bayesFactor_discretePosterior_eq_weighted_sum (measurableSet_singleton θ)
    hπ_nn hπ_sum hπ1 hf_nn hpf_sum hSAc, discretePointBayesFactor_apply]
  have h_part :
      (∑' θ', ({θ} : Set Θ).indicator (fun θ' ↦ π θ' * f θ' x) θ') +
        (∑' θ', ({θ}ᶜ : Set Θ).indicator (fun θ' ↦ π θ' * f θ' x) θ') =
      discretePredictive π f x := by
    rw [← (hpf_sum.indicator {θ}).tsum_add (hpf_sum.indicator {θ}ᶜ), discretePredictive_apply]
    congr 1
    ext θ'
    by_cases hθ' : θ' = θ <;> simp [hθ']
  have h_ind_eq :
      (∑' θ', ({θ} : Set Θ).indicator (fun θ' ↦ π θ' * f θ' x) θ') = π θ * f θ x := by
    rw [tsum_eq_single θ]
    · simp
    · intro θ' hθ'; simp [hθ']
  have h_compl_eq :
      (∑' θ', ({θ}ᶜ : Set Θ).indicator (fun θ' ↦ π θ' * f θ' x) θ') =
        discretePredictive π f x - f θ x * π θ := by
    linarith [h_part, h_ind_eq, mul_comm (π θ) (f θ x)]
  have h_prior_sing : (discreteMeasure π).real {θ} = π θ := by
    rw [discreteMeasure_real_apply (measurableSet_singleton θ) hπ_nn hπ_sum, tsum_eq_single θ]
    · simp
    · intro θ' hθ'; simp [hθ']
  rw [h_ind_eq, h_compl_eq, h_prior_sing, mul_comm (π θ) (f θ x)]

/-- Unlike the relative belief ratio, the discrete point Bayes factor $\theta \mapsto
BF(\theta \mid x)$ is in general not likelihood-equivalent to $\theta \mapsto f_\theta(x)$. -/
theorem exists_discretePointBayesFactor_not_likelihoodEquivalent :
    ∃ (π : Fin 2 → ℝ) (f : Fin 2 → Unit → ℝ),
      (∀ θ, 0 < π θ) ∧ (∑ θ, π θ = 1) ∧
      (∀ θ, 0 < f θ ()) ∧ (∑ θ, f θ () = 1) ∧
      ¬ likelihoodEquivalent (fun θ ↦ discretePointBayesFactor π f θ ()) (fun θ ↦ f θ ()) := by
  refine ⟨![1 / 3, 2 / 3], ![fun _ ↦ 1 / 3, fun _ ↦ 2 / 3], ?_, ?_, ?_, ?_, ?_⟩
  · intro θ; fin_cases θ <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · intro θ; fin_cases θ <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · rintro ⟨c, hc_pos, hc_eq⟩
    have hm :
        discretePredictive (![1 / 3, 2 / 3]) (![fun _ ↦ 1 / 3, fun _ ↦ 2 / 3]) () = 5 / 9 := by
      rw [discretePredictive_fintype, Fin.sum_univ_two]
      norm_num
    have h0 := hc_eq 0
    have h1 := hc_eq 1
    simp only [discretePointBayesFactor_apply, hm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1
    norm_num at h0 h1
    linarith

end ScoreAndDiscreteBayesFactor

/-! ### 4. Kullback-Leibler Divergence and Mutual Information Identities -/

section KullbackLeiblerAndMutualInformation

/-- Posterior expectation of the log relative belief ratio equals the Kullback-Leibler divergence
between posterior and prior:
$\mathbb{E}_{\Pi_\Psi(\cdot \mid x)}[\log RB_\Psi(\psi \mid x)] =
KL(\Pi_\Psi(\cdot \mid x), \Pi_\Psi)$. -/
theorem integral_log_pointRelativeBeliefRN_eq_klDiv {Ψ : Type*} [MeasurableSpace Ψ]
    (prior post : Measure Ψ) [IsProbabilityMeasure prior] [IsProbabilityMeasure post]
    (hpost : post ≪ prior) (_hint : Integrable (llr post prior) post) :
    ∫ ψ, Real.log (pointRelativeBeliefRN prior post ψ) ∂post =
      (klDiv post prior).toReal := by
  have huniv : post Set.univ = prior Set.univ := by simp
  have h := toReal_klDiv_of_measure_eq hpost huniv
  simpa [llr_def, pointRelativeBeliefRN_def] using h.symm

/-- Nonnegativity of the posterior expected log relative belief ratio. -/
theorem integral_log_pointRelativeBeliefRN_nonneg {Ψ : Type*} [MeasurableSpace Ψ]
    (prior post : Measure Ψ) [IsProbabilityMeasure prior] [IsProbabilityMeasure post]
    (hpost : post ≪ prior) (hint : Integrable (llr post prior) post) :
    0 ≤ ∫ ψ, Real.log (pointRelativeBeliefRN prior post ψ) ∂post := by
  rw [integral_log_pointRelativeBeliefRN_eq_klDiv prior post hpost hint]
  exact ENNReal.toReal_nonneg

/-- The posterior expected log relative belief ratio vanishes if and only if the posterior equals
the prior (i.e., nothing has been learned from the observation). -/
theorem integral_log_pointRelativeBeliefRN_eq_zero_iff {Ψ : Type*} [MeasurableSpace Ψ]
    (prior post : Measure Ψ) [IsProbabilityMeasure prior] [IsProbabilityMeasure post]
    (hpost : post ≪ prior) (hint : Integrable (llr post prior) post) :
    ∫ ψ, Real.log (pointRelativeBeliefRN prior post ψ) ∂post = 0 ↔ post = prior := by
  rw [integral_log_pointRelativeBeliefRN_eq_klDiv prior post hpost hint,
    ENNReal.toReal_eq_zero_iff, klDiv_eq_zero_iff]
  exact or_iff_left (klDiv_ne_top hpost hint)

/-- Joint expectation of the log relative belief ratio under a joint probability measure
$\rho$ on $\Psi \times \mathcal{X}$ equals the mutual information between $\psi$ and $x$. -/
theorem joint_integral_log_rb_eq_mutualInfo {Ψ 𝒳 : Type*}
    [MeasurableSpace Ψ] [MeasurableSpace 𝒳]
    (ρ : Measure (Ψ × 𝒳)) [IsProbabilityMeasure ρ]
    (hρ : ρ ≪ ρ.fst.prod ρ.snd) (hint : Integrable (llr ρ (ρ.fst.prod ρ.snd)) ρ) :
    ∫ p, Real.log (pointRelativeBeliefRN (ρ.fst.prod ρ.snd) ρ p) ∂ρ =
      (mutualInfo ρ).toReal := by
  rw [mutualInfo_def]
  exact integral_log_pointRelativeBeliefRN_eq_klDiv (ρ.fst.prod ρ.snd) ρ hρ hint

end KullbackLeiblerAndMutualInformation

/-! ### 5. Calibration Inequalities (Proposition 12) and Sharp Lower-Bound Repairs -/

section CalibrationInequalities

/-- Upper calibration bound in Proposition 12:
$Str_{\Psi, \psi_0}(x) \le RB_\Psi(\psi_0 \mid x)$ whenever $RB_\Psi(\psi_0 \mid x) \ge 0$. -/
theorem evidenceStrength_le_relativeBelief {Ψ : Type*} [MeasurableSpace Ψ]
    (prior : Measure Ψ) [IsProbabilityMeasure prior] {rb : Ψ → ℝ}
    (hrb_meas : Measurable rb)
    {ψ₀ : Ψ} (hψ₀ : 0 ≤ rb ψ₀) :
    evidenceStrength (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))) rb ψ₀ ≤ rb ψ₀ := by
  set post := prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))
  set A := {ψ | rb ψ ≤ rb ψ₀}
  have hA_meas : MeasurableSet A := measurableSet_le hrb_meas measurable_const
  have h_le_enn : post A ≤ ENNReal.ofReal (rb ψ₀) := by
    rw [withDensity_apply _ hA_meas]
    calc ∫⁻ ψ in A, ENNReal.ofReal (rb ψ) ∂prior
      _ ≤ ∫⁻ _ in A, ENNReal.ofReal (rb ψ₀) ∂prior :=
          setLIntegral_mono' hA_meas fun _ hψ ↦ ENNReal.ofReal_le_ofReal hψ
      _ = ENNReal.ofReal (rb ψ₀) * prior A := setLIntegral_const A (ENNReal.ofReal (rb ψ₀))
      _ ≤ ENNReal.ofReal (rb ψ₀) * 1 := mul_le_mul_right prob_le_one _
      _ = ENNReal.ofReal (rb ψ₀) := mul_one _
  rw [evidenceStrength_apply, measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le_enn).trans_eq
    (ENNReal.toReal_ofReal hψ₀)

/-- First lower calibration bound in Proposition 12:
$1 - \mathbb{E}_{\Pi_\Psi(\cdot \mid x)}[RB_\Psi(\psi \mid x)] / RB_\Psi(\psi_0 \mid x) \le
Str_{\Psi, \psi_0}(x)$ for $RB_\Psi(\psi_0 \mid x) > 0$. -/
theorem one_sub_integral_rb_div_le_evidenceStrength {Ψ : Type*} [MeasurableSpace Ψ]
    (post : Measure Ψ) [IsProbabilityMeasure post] {rb : Ψ → ℝ}
    (hrb_meas : Measurable rb) (hrb_nn : 0 ≤ᵐ[post] rb) (hrb_int : Integrable rb post)
    {ψ₀ : Ψ} (hψ₀ : 0 < rb ψ₀) :
    1 - (∫ ψ, rb ψ ∂post) / rb ψ₀ ≤ evidenceStrength post rb ψ₀ := by
  have h_markov := mul_meas_ge_le_integral_of_nonneg hrb_nn hrb_int (rb ψ₀)
  have h_sub : {ψ | rb ψ₀ < rb ψ} ⊆ {ψ | rb ψ₀ ≤ rb ψ} :=
    fun _ hψ ↦ le_of_lt (show rb ψ₀ < rb _ from hψ)
  have h_meas_le : post.real {ψ | rb ψ₀ < rb ψ} ≤ post.real {ψ | rb ψ₀ ≤ rb ψ} :=
    measureReal_mono h_sub
  have h_div : post.real {ψ | rb ψ₀ < rb ψ} ≤ (∫ ψ, rb ψ ∂post) / rb ψ₀ := by
    rw [le_div_iff₀ hψ₀, mul_comm]
    exact (mul_le_mul_of_nonneg_left h_meas_le hψ₀.le).trans h_markov
  rw [evidenceStrength_eq_one_sub post hrb_meas ψ₀]
  linarith

private lemma log_seventeen_twentieths_le : Real.log (17 / 20) ≤ -16 / 100 := by
  have h1 : Real.log (17 / 20) ≤ Real.log ((99 / 100 : ℝ) ^ 16) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log ((99 / 100 : ℝ) ^ 16) = 16 * Real.log (99 / 100) := by
    rw [Real.log_pow]; norm_num
  have h3 : Real.log (99 / 100) ≤ (99 / 100 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  linarith

private lemma log_eleven_tenths_le : Real.log (11 / 10) ≤ 10 / 100 := by
  have h1 : Real.log (11 / 10) ≤ Real.log ((101 / 100 : ℝ) ^ 10) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log ((101 / 100 : ℝ) ^ 10) = 10 * Real.log (101 / 100) := by
    rw [Real.log_pow]; norm_num
  have h3 : Real.log (101 / 100) ≤ (101 / 100 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  linarith

private lemma log_twelve_tenths_le : Real.log (12 / 10) ≤ 19 / 100 := by
  have h1 : Real.log (12 / 10) ≤ Real.log ((101 / 100 : ℝ) ^ 19) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log ((101 / 100 : ℝ) ^ 19) = 19 * Real.log (101 / 100) := by
    rw [Real.log_pow]; norm_num
  have h3 : Real.log (101 / 100) ≤ (101 / 100 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  linarith

private lemma one_eleventh_le_log_eleven_tenths : (1 / 11 : ℝ) ≤ Real.log (11 / 10) := by
  have h := Real.one_sub_inv_le_log_of_pos (x := (11 / 10 : ℝ)) (by norm_num)
  linarith

/-- Explicit three-point counterexample to the second lower bound in Proposition 12 when
$RB_\Psi(\psi \mid x) < 1$ occurs with positive probability: with prior $(1/2, 1/4, 1/4)$ and
$RB = (17/20, 11/10, 12/10)$ at $\psi_0 = 1$, we have $RB(\psi_0) = 11/10 > 1$ and
$Str_{\Psi, 1} = 7/10 < 1 - KL(\mathrm{post}, \mathrm{prior}) / \log(11/10)$. -/
theorem evidenceStrength_kl_erratum_counterexample :
    ∃ (prior : Measure (Fin 3)) (rb : Fin 3 → ℝ) (ψ₀ : Fin 3),
      IsProbabilityMeasure prior ∧
      IsProbabilityMeasure (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))) ∧
      (∀ ψ, 0 < rb ψ) ∧
      1 < rb ψ₀ ∧
      evidenceStrength (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))) rb ψ₀ = 7 / 10 ∧
      evidenceStrength (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))) rb ψ₀ <
        1 - (klDiv (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))) prior).toReal /
          Real.log (rb ψ₀) := by
  let w : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let rb : Fin 3 → ℝ := ![17 / 20, 11 / 10, 12 / 10]
  let prior : Measure (Fin 3) := discreteMeasure w
  let post : Measure (Fin 3) := prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))
  have hw_nn : ∀ i : Fin 3, 0 ≤ w i := by intro i; fin_cases i <;> norm_num [w]
  have hw_pos : ∀ i : Fin 3, 0 < w i := by intro i; fin_cases i <;> norm_num [w]
  have hw_sum : Summable w := hasSum_fintype w |>.summable
  have hw1 : ∑' i : Fin 3, w i = 1 := by
    rw [tsum_fintype, Fin.sum_univ_three]; norm_num [w]
  have hprior_prob : IsProbabilityMeasure prior :=
    isProbabilityMeasure_discreteMeasure hw_nn hw_sum hw1
  have hrb_pos : ∀ i : Fin 3, 0 < rb i := by intro i; fin_cases i <;> norm_num [rb]
  have h_post_eq : post = discreteMeasure (fun i ↦ w i * rb i) := by
    dsimp only [post, prior]
    rw [discreteMeasure_def, discreteMeasure_def, ← withDensity_mul]
    · congr 1
      ext i
      simp [ENNReal.ofReal_mul (hw_nn i)]
    · exact ENNReal.measurable_ofReal.comp (measurable_of_finite w)
    · exact ENNReal.measurable_ofReal.comp (measurable_of_finite rb)
  have hwr_nn : ∀ i : Fin 3, 0 ≤ w i * rb i := fun i ↦ mul_nonneg (hw_nn i) (hrb_pos i).le
  have hwr_sum : Summable (fun i : Fin 3 ↦ w i * rb i) :=
    (hasSum_fintype fun i ↦ w i * rb i).summable
  have hwr1 : ∑' i : Fin 3, w i * rb i = 1 := by
    rw [tsum_fintype, Fin.sum_univ_three]; norm_num [w, rb]
  have hpost_prob : IsProbabilityMeasure post := by
    rw [h_post_eq]; exact isProbabilityMeasure_discreteMeasure hwr_nn hwr_sum hwr1
  have h_post_real_sing : ∀ i : Fin 3, post.real {i} = w i * rb i := by
    intro i
    rw [h_post_eq, discreteMeasure_real_apply (measurableSet_singleton i) hwr_nn hwr_sum,
      tsum_eq_single i]
    · simp
    · intro j hj; simp [hj]
  have h_prior_real_sing : ∀ i : Fin 3, prior.real {i} = w i := by
    intro i
    rw [discreteMeasure_real_apply (measurableSet_singleton i) hw_nn hw_sum, tsum_eq_single i]
    · simp
    · intro j hj; simp [hj]
  have h_str : evidenceStrength post rb 1 = 7 / 10 := by
    rw [evidenceStrength_apply, measureReal_def]
    have hset : {i : Fin 3 | rb i ≤ rb 1} = ({0, 1} : Finset (Fin 3)) := by
      ext i; fin_cases i <;> norm_num [rb]
    rw [hset, Finset.coe_insert, Finset.coe_singleton, Set.insert_eq,
      measure_union (by simp) (measurableSet_singleton 1)]
    have h0 := h_post_real_sing 0
    have h1 := h_post_real_sing 1
    simp only [measureReal_def] at h0 h1
    rw [ENNReal.toReal_add (measure_ne_top post {0}) (measure_ne_top post {1}), h0, h1]
    norm_num [w, rb]
  have hpost_ac : post ≪ prior := withDensity_absolutelyContinuous prior _
  have h_rn : ∀ i : Fin 3, pointRelativeBeliefRN prior post i = rb i := by
    intro i
    have hpr_i : 0 < prior.real {i} := by rw [h_prior_real_sing i]; exact hw_pos i
    rw [pointRelativeBeliefRN_eq_singleton_ratio prior post hpr_i,
      h_post_real_sing i, h_prior_real_sing i, mul_div_cancel_left₀ _ (hw_pos i).ne']
  have h_kl : (klDiv post prior).toReal =
      (17 / 40) * Real.log (17 / 20) + (11 / 40) * Real.log (11 / 10) +
        (12 / 40) * Real.log (12 / 10) := by
    rw [← integral_log_pointRelativeBeliefRN_eq_klDiv prior post hpost_ac
      (Integrable.of_finite), integral_fintype Integrable.of_finite]
    have h_sum_eq : ∑ i : Fin 3, post.real {i} * Real.log (pointRelativeBeliefRN prior post i) =
        (17 / 40) * Real.log (17 / 20) + (11 / 40) * Real.log (11 / 10) +
          (12 / 40) * Real.log (12 / 10) := by
      rw [Fin.sum_univ_three]
      simp only [h_post_real_sing, h_rn]
      norm_num [w, rb]
    simpa [smul_eq_mul] using h_sum_eq
  have h_kl_le : (klDiv post prior).toReal ≤ 33 / 2000 := by
    rw [h_kl]
    linarith [log_seventeen_twentieths_le, log_eleven_tenths_le, log_twelve_tenths_le]
  have h_log_pos : 0 < Real.log (rb 1) := by
    have : rb 1 = 11 / 10 := by norm_num [rb]
    rw [this]; linarith [one_eleventh_le_log_eleven_tenths]
  have h_log_ge : 1 / 11 ≤ Real.log (rb 1) := by
    have : rb 1 = 11 / 10 := by norm_num [rb]
    rw [this]; exact one_eleventh_le_log_eleven_tenths
  have h_div_le : (klDiv post prior).toReal / Real.log (rb 1) ≤ (33 / 2000) / (1 / 11) := by
    have h_kl_nn : 0 ≤ (klDiv post prior).toReal := ENNReal.toReal_nonneg
    exact div_le_div₀ (by norm_num) h_kl_le (by norm_num) h_log_ge
  refine ⟨prior, rb, 1, hprior_prob, hpost_prob, hrb_pos, by norm_num [rb], h_str, ?_⟩
  linarith

/-- First sharp repair of Proposition 12's second lower bound: replacing $\log RB_\Psi(\psi \mid x)$
by its nonnegative part $\max(\log RB_\Psi(\psi \mid x), 0)$ validates Markov's inequality for
every $RB_\Psi(\psi_0 \mid x) > 1$. -/
theorem one_sub_integral_posPart_log_rb_div_le_evidenceStrength {Ψ : Type*} [MeasurableSpace Ψ]
    (post : Measure Ψ) [IsProbabilityMeasure post] {rb : Ψ → ℝ}
    (hrb_meas : Measurable rb)
    (hint : Integrable (fun ψ ↦ max (Real.log (rb ψ)) 0) post)
    {ψ₀ : Ψ} (hψ₀ : 1 < rb ψ₀) :
    1 - (∫ ψ, max (Real.log (rb ψ)) 0 ∂post) / Real.log (rb ψ₀) ≤
      evidenceStrength post rb ψ₀ := by
  have hlog_pos : 0 < Real.log (rb ψ₀) := Real.log_pos hψ₀
  have h_nn : 0 ≤ᵐ[post] fun ψ ↦ max (Real.log (rb ψ)) 0 :=
    Eventually.of_forall fun _ ↦ le_max_right _ _
  have h_markov := mul_meas_ge_le_integral_of_nonneg h_nn hint (Real.log (rb ψ₀))
  have h_sub : {ψ | rb ψ₀ < rb ψ} ⊆ {ψ | Real.log (rb ψ₀) ≤ max (Real.log (rb ψ)) 0} := by
    intro ψ hψ
    exact le_trans (Real.log_lt_log (zero_lt_one.trans hψ₀) hψ).le (le_max_left _ _)
  have h_meas_le :
      post.real {ψ | rb ψ₀ < rb ψ} ≤ post.real {ψ | Real.log (rb ψ₀) ≤ max (Real.log (rb ψ)) 0} :=
    measureReal_mono h_sub
  have h_div :
      post.real {ψ | rb ψ₀ < rb ψ} ≤
        (∫ ψ, max (Real.log (rb ψ)) 0 ∂post) / Real.log (rb ψ₀) := by
    rw [le_div_iff₀ hlog_pos, mul_comm]
    exact (mul_le_mul_of_nonneg_left h_meas_le hlog_pos.le).trans h_markov
  rw [evidenceStrength_eq_one_sub post hrb_meas ψ₀]
  linarith

/-- Second sharp repair of Proposition 12's second lower bound: whenever $RB_\Psi(\psi \mid x)
\ge c$ $\Pi_\Psi(\cdot \mid x)$-a.e. for some $0 < c \le 1$, shifting $\log RB_\Psi$ by $-\log c$
yields a nonnegative integrand with expectation $KL(\Pi_\Psi(\cdot \mid x), \Pi_\Psi) - \log c$,
giving
$1 - \frac{KL(\Pi_\Psi(\cdot \mid x), \Pi_\Psi) - \log c}{\log RB_\Psi(\psi_0 \mid x) - \log c}
\le Str_{\Psi, \psi_0}(x)$. -/
theorem one_sub_klDiv_sub_log_div_le_evidenceStrength {Ψ : Type*} [MeasurableSpace Ψ]
    (prior post : Measure Ψ) [IsProbabilityMeasure prior] [IsProbabilityMeasure post]
    (hpost : post ≪ prior) {rb : Ψ → ℝ} (hrb_meas : Measurable rb)
    (hrb_ae : pointRelativeBeliefRN prior post =ᵐ[post] rb)
    (hint_llr : Integrable (llr post prior) post)
    {c : ℝ} (hc_pos : 0 < c) (hc_le_one : c ≤ 1) (hc_le : (fun _ ↦ c) ≤ᵐ[post] rb)
    {ψ₀ : Ψ} (hψ₀ : 1 < rb ψ₀) :
    1 - ((klDiv post prior).toReal - Real.log c) / (Real.log (rb ψ₀) - Real.log c) ≤
      evidenceStrength post rb ψ₀ := by
  let g : Ψ → ℝ := fun ψ ↦ Real.log (rb ψ) - Real.log c
  have hg_nn : 0 ≤ᵐ[post] g := by
    filter_upwards [hc_le] with ψ hψ
    exact sub_nonneg.mpr (Real.log_le_log hc_pos hψ)
  have hlog_ae : (fun ψ ↦ Real.log (rb ψ)) =ᵐ[post] llr post prior := by
    filter_upwards [hrb_ae] with ψ hψ
    rw [← hψ, pointRelativeBeliefRN_apply, llr_def]
  have hlog_int : Integrable (fun ψ ↦ Real.log (rb ψ)) post :=
    hint_llr.congr hlog_ae.symm
  have hg_int : Integrable g post := hlog_int.sub (integrable_const (Real.log c))
  have hg_integral : ∫ ψ, g ψ ∂post = (klDiv post prior).toReal - Real.log c := by
    rw [integral_sub hlog_int (integrable_const (Real.log c)),
      integral_congr_ae hlog_ae, integral_const, probReal_univ, one_smul]
    have hkl : ∫ ψ, llr post prior ψ ∂post = (klDiv post prior).toReal := by
      have h0 := integral_log_pointRelativeBeliefRN_eq_klDiv prior post hpost hint_llr
      simpa [llr_def, pointRelativeBeliefRN_apply] using h0
    rw [hkl]
  have hdenom_pos : 0 < Real.log (rb ψ₀) - Real.log c :=
    sub_pos.mpr (Real.log_lt_log hc_pos (hc_le_one.trans_lt hψ₀))
  have h_markov := mul_meas_ge_le_integral_of_nonneg hg_nn hg_int (Real.log (rb ψ₀) - Real.log c)
  have h_sub : {ψ | rb ψ₀ < rb ψ} ⊆ {ψ | Real.log (rb ψ₀) - Real.log c ≤ g ψ} := by
    intro ψ hψ
    have hlt := Real.log_lt_log (zero_lt_one.trans hψ₀) hψ
    simp only [g, mem_ofPred_eq]
    linarith
  have h_meas_le :
      post.real {ψ | rb ψ₀ < rb ψ} ≤ post.real {ψ | Real.log (rb ψ₀) - Real.log c ≤ g ψ} :=
    measureReal_mono h_sub
  have h_div :
      post.real {ψ | rb ψ₀ < rb ψ} ≤
        ((klDiv post prior).toReal - Real.log c) / (Real.log (rb ψ₀) - Real.log c) := by
    rw [le_div_iff₀ hdenom_pos, ← hg_integral, mul_comm]
    exact (mul_le_mul_of_nonneg_left h_meas_le hdenom_pos.le).trans h_markov
  rw [evidenceStrength_eq_one_sub post hrb_meas ψ₀]
  linarith

/-- Combined two-sided calibration bounds for evidence strength using the positive-part log
relative belief bound for $RB_\Psi(\psi_0 \mid x) > 1$. -/
theorem evidenceStrength_two_sided_bounds {Ψ : Type*} [MeasurableSpace Ψ]
    (prior : Measure Ψ) [IsProbabilityMeasure prior] {rb : Ψ → ℝ}
    (hrb_meas : Measurable rb)
    [IsProbabilityMeasure (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ)))]
    (hrb_nn : 0 ≤ᵐ[prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))] rb)
    (hrb_int : Integrable rb (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))))
    (hlog_int : Integrable (fun ψ ↦ max (Real.log (rb ψ)) 0)
      (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))))
    {ψ₀ : Ψ} (hψ₀ : 1 < rb ψ₀) :
    1 - min ((∫ ψ, rb ψ ∂(prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ)))) / rb ψ₀)
        ((∫ ψ, max (Real.log (rb ψ)) 0
          ∂(prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ)))) / Real.log (rb ψ₀)) ≤
      evidenceStrength (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))) rb ψ₀ ∧
    evidenceStrength (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))) rb ψ₀ ≤ rb ψ₀ := by
  set post := prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))
  have h1 := one_sub_integral_rb_div_le_evidenceStrength post hrb_meas hrb_nn hrb_int
    (zero_lt_one.trans hψ₀)
  have h2 := one_sub_integral_posPart_log_rb_div_le_evidenceStrength post hrb_meas hlog_int hψ₀
  have h3 := evidenceStrength_le_relativeBelief prior hrb_meas (zero_lt_one.trans hψ₀).le
  refine ⟨?_, h3⟩
  rcases le_total
      ((∫ ψ, rb ψ ∂post) / rb ψ₀)
      ((∫ ψ, max (Real.log (rb ψ)) 0 ∂post) / Real.log (rb ψ₀)) with hle | hle
  · rwa [min_eq_left hle]
  · rwa [min_eq_right hle]

/-- Exact Proposition 12 two-sided calibration bounds when $RB_\Psi(\psi \mid x) \ge 1$
$\Pi_\Psi(\cdot \mid x)$-a.e. ($c = 1$ in `one_sub_klDiv_sub_log_div_le_evidenceStrength`). -/
theorem evidenceStrength_two_sided_bounds_of_one_le {Ψ : Type*} [MeasurableSpace Ψ]
    (prior : Measure Ψ) [IsProbabilityMeasure prior] {rb : Ψ → ℝ}
    (hrb_meas : Measurable rb)
    [IsProbabilityMeasure (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ)))]
    (hrb_ae : pointRelativeBeliefRN prior
      (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))) =ᵐ[prior.withDensity
        (fun ψ ↦ ENNReal.ofReal (rb ψ))] rb)
    (hrb_int : Integrable rb (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))))
    (hint_llr : Integrable
      (llr (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))) prior)
      (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))))
    (hone_le : (1 : Ψ → ℝ) ≤ᵐ[prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))] rb)
    {ψ₀ : Ψ} (hψ₀ : 1 < rb ψ₀) :
    1 - min ((∫ ψ, rb ψ ∂(prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ)))) / rb ψ₀)
        ((klDiv (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))) prior).toReal /
          Real.log (rb ψ₀)) ≤
      evidenceStrength (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))) rb ψ₀ ∧
    evidenceStrength (prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))) rb ψ₀ ≤ rb ψ₀ := by
  set post := prior.withDensity (fun ψ ↦ ENNReal.ofReal (rb ψ))
  have hpost_ac : post ≪ prior := withDensity_absolutelyContinuous prior _
  have hrb_nn : 0 ≤ᵐ[post] rb := hone_le.mono fun _ h ↦ zero_le_one.trans h
  have h1 := one_sub_integral_rb_div_le_evidenceStrength post hrb_meas hrb_nn hrb_int
    (zero_lt_one.trans hψ₀)
  have h2 := one_sub_klDiv_sub_log_div_le_evidenceStrength prior post hpost_ac hrb_meas
    hrb_ae hint_llr zero_lt_one le_rfl hone_le hψ₀
  simp only [Real.log_one, sub_zero] at h2
  have h3 := evidenceStrength_le_relativeBelief prior hrb_meas (zero_lt_one.trans hψ₀).le
  refine ⟨?_, h3⟩
  rcases le_total
      ((∫ ψ, rb ψ ∂post) / rb ψ₀)
      ((klDiv post prior).toReal / Real.log (rb ψ₀)) with hle | hle
  · rwa [min_eq_left hle]
  · rwa [min_eq_right hle]

end CalibrationInequalities

end Papers.arxiv_2301_08994
