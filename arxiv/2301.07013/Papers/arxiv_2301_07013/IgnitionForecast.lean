module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Thul and Warren B. Powell,
   "An Information-Collecting Drone Management Problem for Wildfire Mitigation",
   arXiv:2301.07013 (v1), https://arxiv.org/abs/2301.07013v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Wildfire Ignition Forecast, Sensor Likelihood, and Belief Updates

Formalization of the probabilistic belief-state transition equations, sensor observation
likelihood-ratio test, latent Gaussian-process classification prior and MacKay posterior update,
and stationary wind laws from Lawrence Thul and Warren B. Powell, *An Information-Collecting Drone
Management Problem for Wildfire Mitigation* (`WF_Belief.tex`,
`arXiv:2301.07013v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2301_07013`.

- **Post-decision ignition belief and general ignition forecast**:
  - `postIgnitionBelief`, `postIgnitionBelief_mem_Icc`: post-decision ignition probabilities zeroed
    on extinguished zones.
  - `ignitionForecast`, `ignitionForecast_mem_Icc`, `le_ignitionForecast_self`: noisy-OR ignition
    forecast across zones.
  - `measureReal_iUnion_ignition_spread_eq_ignitionForecast`,
    `postIgnitionBelief_le_measureReal_iUnion_ignition_spread`: measure-theoretic derivation of the
    ignition forecast under independent zone-spread events and its non-extinction monotonicity
    specialization.
- **Directional exponential spread forecast**:
  - `directionalSpreadRate`, `directionalSpreadRate_nonneg`: wind-aligned directional exponential
    rate parameter.
  - `paramIgnitionForecast`, `ignitionForecast_eq_paramIgnitionForecast`,
    `measureReal_iUnion_ignition_spread_eq_paramIgnitionForecast`, `paramIgnitionForecast_mem_Icc`,
    `le_paramIgnitionForecast_self`: parameterized directional exponential forecast specialization
    and bounds.
- **Observation log-likelihood ratio test**:
  - `normalCdfPdfRatio`, `gaussianPDFReal_zero_one_pos`, `normalCdfPdfRatio_pos`: standard normal
    Mills-inverse ratio `\Phi(u)/\phi(u)`.
  - `llTestIndicator`, `llTestIndicator_eq_zero_or_one`, `llTestIndicator_mem_Icc`: binary
    threshold classifier for zone ignition.
- **Logit, RBF covariance kernel, and GPC MacKay posterior update**:
  - `logit`, `gpPriorMean`, `sigmoid_logit`, `logit_sigmoid`, `logit_strictMonoOn`: inverse
    logistic link and GP prior mean.
  - `rbfCovKernel`, `rbfCovMatrix`, `isSymm_rbfCovMatrix`, `posSemidef_rbfCovMatrix`,
    `posDef_rbfCovMatrix`: squared-exponential covariance kernel with diagonal nugget, symmetry,
    positive semidefiniteness, and strict positive definiteness via real Hilbert-space embeddings.
  - `gpLatentPrior`: multivariate Gaussian prior on `EuclideanSpace ℝ Z`.
  - `mackayKappa`, `gpcPosteriorBelief`, `gpcPosteriorBelief_mem_Icc`,
    `gpcPosteriorBelief_mem_Ioo_of_notMem`: MacKay probit-approximated posterior belief update.
- **Stationary wind laws**:
  - `windSpeedMeasure`, `ae_pos_windSpeedMeasure`: log-normal wind-speed distribution.
  - `windDirStepMeasure`, `integral_id_windDirStepMeasure`: Gaussian random-walk wind-direction
    step distribution.

## Source correspondence

Formalizes `WF_Belief.tex` (`arXiv:2301.07013v1`):
- Stationary wind laws (`lines 692–693`): `windSpeedMeasure`, `windDirStepMeasure` (with variance
  parameters `vU`, `vPhi` representing `(\sigma^U)^2` and `(\sigma^\phi)^2`).
- Ignition forecast lemma (, ,
  , `lines 727–740` and Appendix `lines 1641–1670`):
  `postIgnitionBelief`, `ignitionForecast`,
  `measureReal_iUnion_ignition_spread_eq_ignitionForecast`.
- Directional exponential spread corollary (,
  , `lines 744–759`): `directionalSpreadRate`,
  `paramIgnitionForecast`, `ignitionForecast_eq_paramIgnitionForecast`,
  `measureReal_iUnion_ignition_spread_eq_paramIgnitionForecast`. Note that line 753 writes
  `\lambda(\psi|\phi_t,\theta)` for `\gamma(\psi_{zz'}|\phi_t,\theta)` defined in line 750 (and
  lines 750 and 753 omit the subscript on `\psi_{zz'}`), and uniform nonnegativity of `\gamma` over
  all angles requires `\theta_0 \le \theta_1` when `0 \le \theta_0`.
- Observation log-likelihood ratio test (, `lines 762–771`):
  `normalCdfPdfRatio`, `llTestIndicator` (noting line 766 writes `\psi(u)` for the standard normal
  PDF `\phi(u)` named in line 770).
- Latent GP prior, RBF covariance kernel, and MacKay GPC prediction (,
  , `lines 772–791`): `logit`, `gpPriorMean`, `rbfCovKernel`, `rbfCovMatrix`,
  `posSemidef_rbfCovMatrix`, `posDef_rbfCovMatrix`, `gpLatentPrior`, `mackayKappa`,
  `gpcPosteriorBelief`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ComplexOrder

namespace Papers.arxiv_2301_07013

/-! ### 1. Post-decision ignition belief and general ignition forecast -/

/-- Post-decision ignition belief over zones, setting extinguished zones to `0` and preserving
prior beliefs elsewhere. -/
noncomputable def postIgnitionBelief {Z : Type*} (pBarK : Z → ℝ) (extSet : Finset Z)
    (z : Z) : ℝ :=
  @ite ℝ (z ∈ extSet) (Classical.propDecidable _) 0 (pBarK z)

/-- Definitional unfolding of `postIgnitionBelief`. -/
theorem postIgnitionBelief_def {Z : Type*} (pBarK : Z → ℝ) (extSet : Finset Z) (z : Z) :
    postIgnitionBelief pBarK extSet z =
      @ite ℝ (z ∈ extSet) (Classical.propDecidable _) 0 (pBarK z) :=
  rfl

/-- On an extinguished zone, `postIgnitionBelief` evaluates to `0`. -/
@[simp, grind =]
theorem postIgnitionBelief_of_mem {Z : Type*} (pBarK : Z → ℝ) (extSet : Finset Z) {z : Z}
    (hz : z ∈ extSet) : postIgnitionBelief pBarK extSet z = 0 := by
  rw [postIgnitionBelief_def]
  exact ite_eq_left hz

/-- Outside the extinguished set, `postIgnitionBelief` preserves the pre-decision belief. -/
@[simp, grind =]
theorem postIgnitionBelief_of_notMem {Z : Type*} (pBarK : Z → ℝ) (extSet : Finset Z) {z : Z}
    (hz : z ∉ extSet) : postIgnitionBelief pBarK extSet z = pBarK z := by
  rw [postIgnitionBelief_def]
  exact ite_eq_right hz

/-- If the prior belief at zone `z` lies in `[0, 1]`, then so does `postIgnitionBelief`. -/
theorem postIgnitionBelief_mem_Icc {Z : Type*} {pBarK : Z → ℝ} {extSet : Finset Z} {z : Z}
    (hp : pBarK z ∈ Set.Icc 0 1) : postIgnitionBelief pBarK extSet z ∈ Set.Icc 0 1 := by
  classical
  by_cases hz : z ∈ extSet
  · simp [hz]
  · simp [hz, hp]

/-- Prior forecast probability that zone `z` is ignited at the next step given post-decision
ignition probabilities `pBarKx` and conditional non-spread probabilities `nonSpreadCondProb`. -/
def ignitionForecast {Z : Type*} [Fintype Z] (pBarKx : Z → ℝ)
    (nonSpreadCondProb : Z → Z → ℝ) (z : Z) : ℝ :=
  1 - ∏ z' : Z, (1 - pBarKx z' + nonSpreadCondProb z z' * pBarKx z')

/-- Definitional unfolding of `ignitionForecast`. -/
theorem ignitionForecast_def {Z : Type*} [Fintype Z] (pBarKx : Z → ℝ)
    (nonSpreadCondProb : Z → Z → ℝ) (z : Z) :
    ignitionForecast pBarKx nonSpreadCondProb z =
      1 - ∏ z' : Z, (1 - pBarKx z' + nonSpreadCondProb z z' * pBarKx z') :=
  rfl

private lemma ignitionForecast_factor_mem_Icc {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) : 1 - p + q * p ∈ Set.Icc 0 1 := by
  rcases hp with ⟨hp0, hp1⟩
  rcases hq with ⟨hq0, hq1⟩
  refine ⟨?_, ?_⟩ <;> nlinarith

/-- When all post-decision ignition probabilities and conditional non-spread probabilities lie in
`[0, 1]`, `ignitionForecast` lies in `[0, 1]`. -/
theorem ignitionForecast_mem_Icc {Z : Type*} [Fintype Z] {pBarKx : Z → ℝ}
    {nonSpreadCondProb : Z → Z → ℝ} {z : Z} (hp : ∀ z', pBarKx z' ∈ Set.Icc 0 1)
    (hq : ∀ z', nonSpreadCondProb z z' ∈ Set.Icc 0 1) :
    ignitionForecast pBarKx nonSpreadCondProb z ∈ Set.Icc 0 1 := by
  have hfac : ∀ z' ∈ (Finset.univ : Finset Z),
      1 - pBarKx z' + nonSpreadCondProb z z' * pBarKx z' ∈ Set.Icc 0 1 := fun z' _ ↦
    ignitionForecast_factor_mem_Icc (hp z') (hq z')
  have hprod0 : 0 ≤ ∏ z' : Z, (1 - pBarKx z' + nonSpreadCondProb z z' * pBarKx z') :=
    Finset.prod_nonneg fun z' hz' ↦ (hfac z' hz').1
  have hprod1 : ∏ z' : Z, (1 - pBarKx z' + nonSpreadCondProb z z' * pBarKx z') ≤ 1 :=
    Finset.prod_le_one₀ (fun z' hz' ↦ (hfac z' hz').1) fun z' hz' ↦ (hfac z' hz').2
  rw [ignitionForecast_def]
  exact ⟨sub_nonneg.mpr hprod1, sub_le_self 1 hprod0⟩

/-- If zone `z` spreads to itself with conditional non-spread probability `0`, its forecasted
ignition probability is at least its post-decision ignition belief `pBarKx z`. -/
theorem le_ignitionForecast_self {Z : Type*} [Fintype Z] {pBarKx : Z → ℝ}
    {nonSpreadCondProb : Z → Z → ℝ} {z : Z} (hp : ∀ z', pBarKx z' ∈ Set.Icc 0 1)
    (hq : ∀ z', nonSpreadCondProb z z' ∈ Set.Icc 0 1) (hself : nonSpreadCondProb z z = 0) :
    pBarKx z ≤ ignitionForecast pBarKx nonSpreadCondProb z := by
  classical
  let f : Z → ℝ := fun z' ↦ 1 - pBarKx z' + nonSpreadCondProb z z' * pBarKx z'
  have hfac : ∀ z', f z' ∈ Set.Icc 0 1 := fun z' ↦
    ignitionForecast_factor_mem_Icc (hp z') (hq z')
  have herase : ∏ z' ∈ Finset.univ.erase z, f z' ≤ 1 :=
    Finset.prod_le_one₀ (fun z' _ ↦ (hfac z').1) fun z' _ ↦ (hfac z').2
  have hprod : ∏ z' : Z, f z' ≤ f z := by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ z)]
    exact mul_le_of_le_one_right (hfac z).1 herase
  have hfz : f z = 1 - pBarKx z := by simp [f, hself]
  rw [ignitionForecast_def]
  change pBarKx z ≤ 1 - ∏ z' : Z, f z'
  linarith

private lemma measureReal_inter_eq_cond_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {s t : Set Ω} (hs : MeasurableSet s) :
    P.real (s ∩ t) = (P[t | s]).toReal * P.real s := by
  by_cases h0 : P s = 0
  · have hst0 : P (s ∩ t) = 0 := measure_mono_null Set.inter_subset_left h0
    simp [Measure.real, h0, hst0]
  · have hne_top : P s ≠ ⊤ := measure_ne_top P s
    have hreal_ne : P.real s ≠ 0 := (measureReal_ne_zero_iff hne_top).mpr h0
    rw [ProbabilityTheory.cond_apply hs P t, ENNReal.toReal_mul, ENNReal.toReal_inv]
    simp only [Measure.real] at hreal_ne ⊢
    rw [mul_right_comm, inv_mul_cancel₀ hreal_ne, one_mul]

private lemma cond_toReal_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s t : Set Ω) : (P[t | s]).toReal ∈ Set.Icc 0 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hle : P[t | s] ≤ 1 := (measure_mono (Set.subset_univ t)).trans prob_le_one
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- Measure-theoretic ignition forecast formula: the probability that at least one post-decision
ignited zone spreads fire across the inter-zone distance to `z` equals `ignitionForecast` applied
to `postIgnitionBelief` and the conditional non-spread probabilities. -/
theorem measureReal_iUnion_ignition_spread_eq_ignitionForecast {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (pBarK : Z → ℝ) (extSet : Finset Z) (EIgn : Z → Set Ω)
    (hEIgn : ∀ z', MeasurableSet (EIgn z'))
    (hEIgnProb : ∀ z', P.real (EIgn z') = postIgnitionBelief pBarK extSet z')
    (L : Z → Z → Ω → ℝ) (z : Z)
    (hL : ∀ z', MeasurableSet {ω | dist z z' ≤ L z z' ω})
    (hIndep : ProbabilityTheory.iIndepSet (fun z' ↦ EIgn z' ∩ {ω | dist z z' ≤ L z z' ω}) P) :
    P.real (⋃ z' : Z, EIgn z' ∩ {ω | dist z z' ≤ L z z' ω}) =
      ignitionForecast (postIgnitionBelief pBarK extSet)
        (fun z₁ z₂ ↦ (P[{ω | L z₁ z₂ ω < dist z₁ z₂} | EIgn z₂]).toReal) z := by
  let A : Z → Set Ω := fun z' ↦ EIgn z' ∩ {ω | dist z z' ≤ L z z' ω}
  have hAm : ∀ z', MeasurableSet (A z') := fun z' ↦ (hEIgn z').inter (hL z')
  have hUm : MeasurableSet (⋃ z' : Z, A z') := MeasurableSet.iUnion hAm
  have hcompl_eq : (⋃ z' : Z, A z')ᶜ = ⋂ z' : Z, (A z')ᶜ := Set.compl_iUnion A
  have hIndep' := (ProbabilityTheory.iIndepSet_iff_iIndep A P).mp hIndep
  have hprod_meas : P (⋂ z' : Z, (A z')ᶜ) = ∏ z' : Z, P (A z')ᶜ :=
    hIndep'.meas_iInter fun z' ↦
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (A z'))).compl
  have hprod_real : P.real (⋂ z' : Z, (A z')ᶜ) = ∏ z' : Z, P.real (A z')ᶜ := by
    simp only [Measure.real, hprod_meas, ENNReal.toReal_prod]
  have hfactor : ∀ z' : Z,
      P.real (A z')ᶜ =
        1 - postIgnitionBelief pBarK extSet z' +
          (P[{ω | L z z' ω < dist z z'} | EIgn z']).toReal *
            postIgnitionBelief pBarK extSet z' := by
    intro z'
    have h1 : P.real (A z')ᶜ = 1 - P.real (A z') := probReal_compl_eq_one_sub (hAm z')
    have hsplit : P.real (A z') + P.real (EIgn z' \ {ω | dist z z' ≤ L z z' ω}) =
        P.real (EIgn z') :=
      measureReal_inter_add_sdiff₀ (hL z').nullMeasurableSet
    have hsdiff : EIgn z' \ {ω | dist z z' ≤ L z z' ω} =
        EIgn z' ∩ {ω | L z z' ω < dist z z'} := by
      ext ω
      simp [not_le]
    have hcond : P.real (EIgn z' ∩ {ω | L z z' ω < dist z z'}) =
        (P[{ω | L z z' ω < dist z z'} | EIgn z']).toReal * P.real (EIgn z') :=
      measureReal_inter_eq_cond_mul P (hEIgn z')
    rw [hsdiff, hcond] at hsplit
    rw [h1, ← hEIgnProb z']
    linarith
  have hcompl_prob : P.real (⋃ z' : Z, A z')ᶜ = 1 - P.real (⋃ z' : Z, A z') :=
    probReal_compl_eq_one_sub hUm
  rw [ignitionForecast_def]
  have hprod_eq : P.real (⋃ z' : Z, A z')ᶜ =
      ∏ z' : Z, (1 - postIgnitionBelief pBarK extSet z' +
        (P[{ω | L z z' ω < dist z z'} | EIgn z']).toReal *
          postIgnitionBelief pBarK extSet z') := by
    rw [hcompl_eq, hprod_real]
    exact Finset.prod_congr rfl fun z' _ ↦ hfactor z'
  linarith

/-- If a fire spreading out of zone `z` always travels a nonnegative distance on `EIgn z`, then the
probability that `z` is ignited at the next step is at least `postIgnitionBelief pBarK extSet z`. -/
theorem postIgnitionBelief_le_measureReal_iUnion_ignition_spread {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Type*} [PseudoMetricSpace Z] [Finite Z]
    (pBarK : Z → ℝ) (extSet : Finset Z) (EIgn : Z → Set Ω)
    (hEIgn : ∀ z', MeasurableSet (EIgn z'))
    (hEIgnProb : ∀ z', P.real (EIgn z') = postIgnitionBelief pBarK extSet z')
    (L : Z → Z → Ω → ℝ) (z : Z)
    (hL : ∀ z', MeasurableSet {ω | dist z z' ≤ L z z' ω})
    (hIndep : ProbabilityTheory.iIndepSet (fun z' ↦ EIgn z' ∩ {ω | dist z z' ≤ L z z' ω}) P)
    (hLself : ∀ ω ∈ EIgn z, 0 ≤ L z z ω) :
    postIgnitionBelief pBarK extSet z ≤
      P.real (⋃ z' : Z, EIgn z' ∩ {ω | dist z z' ≤ L z z' ω}) := by
  let := Fintype.ofFinite Z
  rw [measureReal_iUnion_ignition_spread_eq_ignitionForecast P pBarK extSet EIgn hEIgn hEIgnProb
    L z hL hIndep]
  refine le_ignitionForecast_self (fun z' ↦ ?_) (fun z' ↦ cond_toReal_mem_Icc P _ _) ?_
  · rw [← hEIgnProb z']
    exact ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  · have hinter : EIgn z ∩ {ω | L z z ω < dist z z} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dist_self, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]
      exact fun hω ↦ hLself ω hω
    rw [ProbabilityTheory.cond_apply (hEIgn z), hinter, measure_empty, mul_zero,
      ENNReal.toReal_zero]

/-! ### 2. Corollary: directional exponential spread forecast -/

/-- Directional exponential spread rate `θ₀ * cos (ψ - φ) + θ₁` for inter-zone angle `ψ`,
wind direction `φ`, and parameters `θ₀, θ₁`. -/
noncomputable def directionalSpreadRate (θ₀ θ₁ ψ φ : ℝ) : ℝ :=
  θ₀ * Real.cos (ψ - φ) + θ₁

/-- Definitional unfolding of `directionalSpreadRate`. -/
theorem directionalSpreadRate_def (θ₀ θ₁ ψ φ : ℝ) :
    directionalSpreadRate θ₀ θ₁ ψ φ = θ₀ * Real.cos (ψ - φ) + θ₁ :=
  rfl

/-- For `0 ≤ θ₀ ≤ θ₁`, the directional exponential spread rate is nonnegative for every angle `ψ`
and wind direction `φ`. -/
theorem directionalSpreadRate_nonneg {θ₀ θ₁ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ₁ : θ₀ ≤ θ₁) (ψ φ : ℝ) :
    0 ≤ directionalSpreadRate θ₀ θ₁ ψ φ := by
  rw [directionalSpreadRate_def]
  have hcos : -1 ≤ Real.cos (ψ - φ) := Real.neg_one_le_cos (ψ - φ)
  have hmul : -θ₀ ≤ θ₀ * Real.cos (ψ - φ) := by nlinarith
  linarith

/-- Parameterized ignition forecast under the directional exponential fire-spread distribution. -/
noncomputable def paramIgnitionForecast {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (pBarKx : Z → ℝ) (ψ : Z → Z → ℝ) (φ θ₀ θ₁ : ℝ) (z : Z) : ℝ :=
  1 - ∏ z' : Z, (1 - pBarKx z' * Real.exp (-directionalSpreadRate θ₀ θ₁ (ψ z z') φ * dist z z'))

/-- Definitional unfolding of `paramIgnitionForecast`. -/
theorem paramIgnitionForecast_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (pBarKx : Z → ℝ) (ψ : Z → Z → ℝ) (φ θ₀ θ₁ : ℝ) (z : Z) :
    paramIgnitionForecast pBarKx ψ φ θ₀ θ₁ z =
      1 - ∏ z' : Z,
        (1 - pBarKx z' * Real.exp (-directionalSpreadRate θ₀ θ₁ (ψ z z') φ * dist z z')) :=
  rfl

/-- Substituting the directional exponential spread CDF for the conditional non-spread probabilities
reduces `ignitionForecast` to `paramIgnitionForecast`. Only zones with `pBarKx z' ≠ 0` affect the
product. -/
theorem ignitionForecast_eq_paramIgnitionForecast {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (pBarKx : Z → ℝ) (nonSpreadCondProb : Z → Z → ℝ) (ψ : Z → Z → ℝ) (φ θ₀ θ₁ : ℝ) (z : Z)
    (hprob : ∀ z', pBarKx z' ≠ 0 →
      nonSpreadCondProb z z' =
        1 - Real.exp (-directionalSpreadRate θ₀ θ₁ (ψ z z') φ * dist z z')) :
    ignitionForecast pBarKx nonSpreadCondProb z =
      paramIgnitionForecast pBarKx ψ φ θ₀ θ₁ z := by
  rw [ignitionForecast_def, paramIgnitionForecast_def]
  congr 1
  refine Finset.prod_congr rfl fun z' _ ↦ ?_
  by_cases hp : pBarKx z' = 0
  · simp [hp]
  · rw [hprob z' hp]
    ring

/-- Measure-theoretic directional exponential spread forecast: combining the general forecast
decomposition with the directional exponential conditional CDF assumption yields
`paramIgnitionForecast`. -/
theorem measureReal_iUnion_ignition_spread_eq_paramIgnitionForecast {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (pBarK : Z → ℝ) (extSet : Finset Z) (EIgn : Z → Set Ω)
    (hEIgn : ∀ z', MeasurableSet (EIgn z'))
    (hEIgnProb : ∀ z', P.real (EIgn z') = postIgnitionBelief pBarK extSet z')
    (L : Z → Z → Ω → ℝ) (ψ : Z → Z → ℝ) (φ θ₀ θ₁ : ℝ) (z : Z)
    (hL : ∀ z', MeasurableSet {ω | dist z z' ≤ L z z' ω})
    (hIndep : ProbabilityTheory.iIndepSet (fun z' ↦ EIgn z' ∩ {ω | dist z z' ≤ L z z' ω}) P)
    (hcond : ∀ z', postIgnitionBelief pBarK extSet z' ≠ 0 →
      (P[{ω | L z z' ω < dist z z'} | EIgn z']).toReal =
        1 - Real.exp (-directionalSpreadRate θ₀ θ₁ (ψ z z') φ * dist z z')) :
    P.real (⋃ z' : Z, EIgn z' ∩ {ω | dist z z' ≤ L z z' ω}) =
      paramIgnitionForecast (postIgnitionBelief pBarK extSet) ψ φ θ₀ θ₁ z := by
  rw [measureReal_iUnion_ignition_spread_eq_ignitionForecast P pBarK extSet EIgn hEIgn hEIgnProb
    L z hL hIndep]
  exact ignitionForecast_eq_paramIgnitionForecast (postIgnitionBelief pBarK extSet) _ ψ φ θ₀ θ₁ z
    hcond

/-- When `0 ≤ θ₀ ≤ θ₁` and all post-decision ignition beliefs lie in `[0, 1]`,
`paramIgnitionForecast` lies in `[0, 1]`. -/
theorem paramIgnitionForecast_mem_Icc {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    {pBarKx : Z → ℝ} (ψ : Z → Z → ℝ) (φ : ℝ) {θ₀ θ₁ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ₁ : θ₀ ≤ θ₁)
    (z : Z) (hp : ∀ z', pBarKx z' ∈ Set.Icc 0 1) :
    paramIgnitionForecast pBarKx ψ φ θ₀ θ₁ z ∈ Set.Icc 0 1 := by
  let q : Z → Z → ℝ := fun z₁ z₂ ↦
    1 - Real.exp (-directionalSpreadRate θ₀ θ₁ (ψ z₁ z₂) φ * dist z₁ z₂)
  have hq : ∀ z', q z z' ∈ Set.Icc 0 1 := by
    intro z'
    have hrate : 0 ≤ directionalSpreadRate θ₀ θ₁ (ψ z z') φ :=
      directionalSpreadRate_nonneg hθ₀ hθ₁ (ψ z z') φ
    have harg : -directionalSpreadRate θ₀ θ₁ (ψ z z') φ * dist z z' ≤ 0 := by
      have hd : 0 ≤ dist z z' := dist_nonneg
      nlinarith
    have hexp0 : 0 < Real.exp (-directionalSpreadRate θ₀ θ₁ (ψ z z') φ * dist z z') :=
      Real.exp_pos _
    have hexp1 : Real.exp (-directionalSpreadRate θ₀ θ₁ (ψ z z') φ * dist z z') ≤ 1 :=
      Real.exp_le_one_iff.mpr harg
    exact ⟨sub_nonneg.mpr hexp1, sub_le_self 1 hexp0.le⟩
  rw [← ignitionForecast_eq_paramIgnitionForecast pBarKx q ψ φ θ₀ θ₁ z fun _ _ ↦ rfl]
  exact ignitionForecast_mem_Icc hp hq

/-- Under `0 ≤ θ₀ ≤ θ₁` and post-decision beliefs in `[0, 1]`, `paramIgnitionForecast` at zone `z`
is at least `pBarKx z`. -/
theorem le_paramIgnitionForecast_self {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    {pBarKx : Z → ℝ} (ψ : Z → Z → ℝ) (φ : ℝ) {θ₀ θ₁ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ₁ : θ₀ ≤ θ₁)
    (z : Z) (hp : ∀ z', pBarKx z' ∈ Set.Icc 0 1) :
    pBarKx z ≤ paramIgnitionForecast pBarKx ψ φ θ₀ θ₁ z := by
  let q : Z → Z → ℝ := fun z₁ z₂ ↦
    1 - Real.exp (-directionalSpreadRate θ₀ θ₁ (ψ z₁ z₂) φ * dist z₁ z₂)
  have hq : ∀ z', q z z' ∈ Set.Icc 0 1 := by
    intro z'
    have hrate : 0 ≤ directionalSpreadRate θ₀ θ₁ (ψ z z') φ :=
      directionalSpreadRate_nonneg hθ₀ hθ₁ (ψ z z') φ
    have harg : -directionalSpreadRate θ₀ θ₁ (ψ z z') φ * dist z z' ≤ 0 := by
      have hd : 0 ≤ dist z z' := dist_nonneg
      nlinarith
    exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr harg),
      sub_le_self 1 (Real.exp_pos _).le⟩
  have hself : q z z = 0 := by simp [q]
  rw [← ignitionForecast_eq_paramIgnitionForecast pBarKx q ψ φ θ₀ θ₁ z fun _ _ ↦ rfl]
  exact le_ignitionForecast_self hp hq hself

/-! ### 3. Observation log-likelihood ratio test -/

/-- Ratio `Φ(u) / φ(u)` of the standard normal cumulative distribution function to the standard
normal probability density function. -/
noncomputable def normalCdfPdfRatio (u : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) u /
    ProbabilityTheory.gaussianPDFReal 0 1 u

/-- Definitional unfolding of `normalCdfPdfRatio`. -/
theorem normalCdfPdfRatio_def (u : ℝ) :
    normalCdfPdfRatio u =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) u /
        ProbabilityTheory.gaussianPDFReal 0 1 u :=
  rfl

/-- The standard normal density `gaussianPDFReal 0 1 u` is strictly positive at every real `u`. -/
theorem gaussianPDFReal_zero_one_pos (u : ℝ) : 0 < ProbabilityTheory.gaussianPDFReal 0 1 u :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 u one_ne_zero

/-- The ratio `Φ(u) / φ(u)` is strictly positive at every real `u`. -/
theorem normalCdfPdfRatio_pos (u : ℝ) : 0 < normalCdfPdfRatio u :=
  div_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero u)
    (gaussianPDFReal_zero_one_pos u)

/-- Binary indicator produced by the sensor intensity log-likelihood ratio test with noise
standard deviation `σ`, classification threshold `threshold`, and observed intensity `yHat`. -/
noncomputable def llTestIndicator (σ threshold yHat : ℝ) : ℝ :=
  if threshold < normalCdfPdfRatio (yHat / σ) then 1 else 0

/-- Definitional unfolding of `llTestIndicator`. -/
theorem llTestIndicator_def (σ threshold yHat : ℝ) :
    llTestIndicator σ threshold yHat =
      if threshold < normalCdfPdfRatio (yHat / σ) then 1 else 0 :=
  rfl

/-- When the likelihood ratio exceeds the threshold, `llTestIndicator` equals `1`. -/
@[simp, grind =]
theorem llTestIndicator_of_lt {σ threshold yHat : ℝ}
    (h : threshold < normalCdfPdfRatio (yHat / σ)) : llTestIndicator σ threshold yHat = 1 :=
  ite_eq_left h

/-- When the likelihood ratio is at most the threshold, `llTestIndicator` equals `0`. -/
@[simp, grind =]
theorem llTestIndicator_of_le {σ threshold yHat : ℝ}
    (h : normalCdfPdfRatio (yHat / σ) ≤ threshold) : llTestIndicator σ threshold yHat = 0 :=
  ite_eq_right (not_lt.mpr h)

/-- `llTestIndicator` takes only the binary values `0` or `1`. -/
theorem llTestIndicator_eq_zero_or_one (σ threshold yHat : ℝ) :
    llTestIndicator σ threshold yHat = 0 ∨ llTestIndicator σ threshold yHat = 1 := by
  by_cases h : threshold < normalCdfPdfRatio (yHat / σ)
  · right; exact llTestIndicator_of_lt h
  · left; exact llTestIndicator_of_le (not_lt.mp h)

/-- `llTestIndicator` lies in `[0, 1]`. -/
theorem llTestIndicator_mem_Icc (σ threshold yHat : ℝ) :
    llTestIndicator σ threshold yHat ∈ Set.Icc 0 1 := by
  rcases llTestIndicator_eq_zero_or_one σ threshold yHat with h | h <;> simp [h]

/-! ### 4. Logit, RBF covariance kernel, and GPC MacKay posterior update -/

/-- Inverse logistic (logit) link function `p ↦ log (p / (1 - p))`. -/
noncomputable def logit (p : ℝ) : ℝ :=
  Real.log (p / (1 - p))

/-- Definitional unfolding of `logit`. -/
theorem logit_def (p : ℝ) : logit p = Real.log (p / (1 - p)) :=
  rfl

/-- Gaussian process prior mean on the latent function, obtained by applying `logit` to the
forecasted ignition probability `fK z`. -/
noncomputable def gpPriorMean {Z : Type*} (fK : Z → ℝ) (z : Z) : ℝ :=
  logit (fK z)

/-- Definitional unfolding of `gpPriorMean`. -/
theorem gpPriorMean_def {Z : Type*} (fK : Z → ℝ) (z : Z) : gpPriorMean fK z = logit (fK z) :=
  rfl

/-- `Real.sigmoid` is a left inverse of `logit` on the open unit interval `(0, 1)`. -/
@[simp, grind =]
theorem sigmoid_logit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : Real.sigmoid (logit p) = p := by
  rw [logit_def]
  exact Real.sigmoid_log_div_one_sub hp0 hp1

/-- `logit` is a left inverse of `Real.sigmoid` on all of `ℝ`. -/
@[simp, grind =]
theorem logit_sigmoid (x : ℝ) : logit (Real.sigmoid x) = x := by
  rw [logit_def]
  exact Real.log_sigmoid_div_one_sub x

/-- `logit` is strictly increasing on the open unit interval `(0, 1)`. -/
theorem logit_strictMonoOn : StrictMonoOn logit (Set.Ioo 0 1) := by
  intro a ha b hb hab
  rw [← Real.sigmoid_lt_iff, sigmoid_logit ha.1 ha.2, sigmoid_logit hb.1 hb.2]
  exact hab

/-- Radial-basis-function covariance kernel with diagonal white-noise nugget `θ₂`:
`θ₀ * exp (-θ₁ * dist z z' ^ 2) + θ₂ * 1_{[z = z']}`. -/
noncomputable def rbfCovKernel {Z : Type*} [PseudoMetricSpace Z] (θ₀ θ₁ θ₂ : ℝ)
    (z z' : Z) : ℝ :=
  θ₀ * Real.exp (-θ₁ * dist z z' ^ 2) + @ite ℝ (z = z') (Classical.propDecidable _) θ₂ 0

/-- Definitional unfolding of `rbfCovKernel`. -/
theorem rbfCovKernel_def {Z : Type*} [PseudoMetricSpace Z] (θ₀ θ₁ θ₂ : ℝ) (z z' : Z) :
    rbfCovKernel θ₀ θ₁ θ₂ z z' =
      θ₀ * Real.exp (-θ₁ * dist z z' ^ 2) + @ite ℝ (z = z') (Classical.propDecidable _) θ₂ 0 :=
  rfl

/-- On the diagonal `z = z`, `rbfCovKernel` evaluates to `θ₀ + θ₂`. -/
@[simp, grind =]
theorem rbfCovKernel_self {Z : Type*} [PseudoMetricSpace Z] (θ₀ θ₁ θ₂ : ℝ) (z : Z) :
    rbfCovKernel θ₀ θ₁ θ₂ z z = θ₀ + θ₂ := by
  classical
  simp [rbfCovKernel_def]

/-- Off the diagonal `z ≠ z'`, `rbfCovKernel` reduces to `θ₀ * exp (-θ₁ * dist z z' ^ 2)`. -/
@[simp, grind =]
theorem rbfCovKernel_of_ne {Z : Type*} [PseudoMetricSpace Z] (θ₀ θ₁ θ₂ : ℝ) {z z' : Z}
    (hz : z ≠ z') :
    rbfCovKernel θ₀ θ₁ θ₂ z z' = θ₀ * Real.exp (-θ₁ * dist z z' ^ 2) := by
  classical
  simp [rbfCovKernel_def, hz]

/-- `rbfCovKernel` is symmetric in its two zone arguments. -/
theorem rbfCovKernel_symm {Z : Type*} [PseudoMetricSpace Z] (θ₀ θ₁ θ₂ : ℝ) (z z' : Z) :
    rbfCovKernel θ₀ θ₁ θ₂ z z' = rbfCovKernel θ₀ θ₁ θ₂ z' z := by
  classical
  simp only [rbfCovKernel_def, dist_comm, eq_comm]

/-- Covariance matrix over `Z` induced by `rbfCovKernel`. -/
noncomputable def rbfCovMatrix {Z : Type*} [PseudoMetricSpace Z] (θ₀ θ₁ θ₂ : ℝ) :
    Matrix Z Z ℝ :=
  Matrix.of (rbfCovKernel θ₀ θ₁ θ₂)

/-- Definitional unfolding of `rbfCovMatrix`. -/
theorem rbfCovMatrix_def {Z : Type*} [PseudoMetricSpace Z] (θ₀ θ₁ θ₂ : ℝ) :
    rbfCovMatrix (Z := Z) θ₀ θ₁ θ₂ = Matrix.of (rbfCovKernel θ₀ θ₁ θ₂) :=
  rfl

/-- Entrywise evaluation of `rbfCovMatrix`. -/
@[simp, grind =]
theorem rbfCovMatrix_apply {Z : Type*} [PseudoMetricSpace Z] (θ₀ θ₁ θ₂ : ℝ) (z z' : Z) :
    rbfCovMatrix θ₀ θ₁ θ₂ z z' = rbfCovKernel θ₀ θ₁ θ₂ z z' :=
  rfl

/-- `rbfCovMatrix` is symmetric. -/
theorem isSymm_rbfCovMatrix {Z : Type*} [PseudoMetricSpace Z] (θ₀ θ₁ θ₂ : ℝ) :
    (rbfCovMatrix (Z := Z) θ₀ θ₁ θ₂).IsSymm :=
  Matrix.IsSymm.ext fun z z' ↦ rbfCovKernel_symm θ₀ θ₁ θ₂ z' z

/-- Diagonal entries of `rbfCovMatrix` equal `θ₀ + θ₂`. -/
theorem rbfCovMatrix_diag {Z : Type*} [PseudoMetricSpace Z] (θ₀ θ₁ θ₂ : ℝ) (z : Z) :
    rbfCovMatrix θ₀ θ₁ θ₂ z z = θ₀ + θ₂ := by
  simp

private lemma posSemidef_real_exp_neg_mul_sq_dist {Z V : Type*} [PseudoMetricSpace Z]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (coord : Z → V)
    (hdist : ∀ z z', dist z z' = ‖coord z - coord z'‖) {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁) :
    (Matrix.of fun z z' : Z ↦ Real.exp (-θ₁ * dist z z' ^ 2)).PosSemidef := by
  have hℂ := TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := V) hθ₁
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun z z' ↦ ?_, fun {ι : Type} _ v x ↦ ?_⟩
  · simp [dist_comm]
  · have hnonneg :=
      (TauCeti.posSemidef_iff_finite_sum.mp hℂ).2 (fun i ↦ coord (v i)) (fun i ↦ (x i : ℂ))
    have hsum_eq :
        ∑ i, ∑ j, star (x i : ℂ) * Complex.exp (-(θ₁ * ‖coord (v i) - coord (v j)‖ ^ 2 : ℝ)) *
            (x j : ℂ) =
          ((∑ i, ∑ j, x i * Real.exp (-θ₁ * dist (v i) (v j) ^ 2) * x j : ℝ) : ℂ) := by
      simp only [Complex.star_def, Complex.conj_ofReal, ← hdist, Complex.ofReal_sum,
        Complex.ofReal_mul, neg_mul, Complex.ofReal_exp, Complex.ofReal_neg]
    have hre :
        0 ≤ ((∑ i, ∑ j, x i * Real.exp (-θ₁ * dist (v i) (v j) ^ 2) * x j : ℝ) : ℂ).re :=
      (Complex.nonneg_iff.mp (hsum_eq ▸ hnonneg)).1
    rw [Complex.ofReal_re] at hre
    simpa only [star_trivial, neg_mul, Matrix.of_apply] using hre

/-- When `Z` embeds isometrically into a real inner-product space `V` and `θ₀, θ₁, θ₂ ≥ 0`,
`rbfCovMatrix θ₀ θ₁ θ₂` is positive semidefinite. -/
theorem posSemidef_rbfCovMatrix {Z V : Type*} [PseudoMetricSpace Z] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (coord : Z → V) (hdist : ∀ z z', dist z z' = ‖coord z - coord z'‖)
    {θ₀ θ₁ θ₂ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) :
    (rbfCovMatrix (Z := Z) θ₀ θ₁ θ₂).PosSemidef := by
  classical
  have hKexp : (Matrix.of fun z z' : Z ↦ Real.exp (-θ₁ * dist z z' ^ 2)).PosSemidef :=
    posSemidef_real_exp_neg_mul_sq_dist coord hdist hθ₁
  have hscaled := hKexp.smul hθ₀
  have hdiag : (Matrix.diagonal fun _ : Z ↦ θ₂).PosSemidef :=
    Matrix.PosSemidef.diagonal fun _ ↦ hθ₂
  have hmat : rbfCovMatrix (Z := Z) θ₀ θ₁ θ₂ =
      θ₀ • (Matrix.of fun z z' : Z ↦ Real.exp (-θ₁ * dist z z' ^ 2)) +
        Matrix.diagonal fun _ : Z ↦ θ₂ := by
    ext z z'
    by_cases h : z = z' <;> simp [h]
  rw [hmat]
  exact hscaled.add hdiag

/-- When `Z` embeds isometrically into a real inner-product space `V`, `θ₀, θ₁ ≥ 0`, and the
diagonal nugget `θ₂ > 0`, `rbfCovMatrix θ₀ θ₁ θ₂` is strictly positive definite. -/
theorem posDef_rbfCovMatrix {Z V : Type*} [PseudoMetricSpace Z]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (coord : Z → V)
    (hdist : ∀ z z', dist z z' = ‖coord z - coord z'‖)
    {θ₀ θ₁ θ₂ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 < θ₂) :
    (rbfCovMatrix (Z := Z) θ₀ θ₁ θ₂).PosDef := by
  classical
  have hKexp : (Matrix.of fun z z' : Z ↦ Real.exp (-θ₁ * dist z z' ^ 2)).PosSemidef :=
    posSemidef_real_exp_neg_mul_sq_dist coord hdist hθ₁
  have hscaled := hKexp.smul hθ₀
  have hdiag : (Matrix.diagonal fun _ : Z ↦ θ₂).PosDef :=
    Matrix.PosDef.diagonal fun _ ↦ hθ₂
  have hmat : rbfCovMatrix (Z := Z) θ₀ θ₁ θ₂ =
      θ₀ • (Matrix.of fun z z' : Z ↦ Real.exp (-θ₁ * dist z z' ^ 2)) +
        Matrix.diagonal fun _ : Z ↦ θ₂ := by
    ext z z'
    by_cases h : z = z' <;> simp [h]
  rw [hmat]
  exact hdiag.posSemidef_add hscaled

/-- Multivariate Gaussian prior on `EuclideanSpace ℝ Z` with mean `logit (fK z)` and RBF
covariance matrix `rbfCovMatrix θ₀ θ₁ θ₂`. -/
noncomputable def gpLatentPrior {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (fK : Z → ℝ) (θ₀ θ₁ θ₂ : ℝ) : Measure (EuclideanSpace ℝ Z) :=
  by
    classical
    exact ProbabilityTheory.multivariateGaussian
      ((EuclideanSpace.equiv Z ℝ).symm (gpPriorMean fK)) (rbfCovMatrix θ₀ θ₁ θ₂)

/-- Definitional unfolding of `gpLatentPrior`. -/
theorem gpLatentPrior_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] [DecidableEq Z]
    (fK : Z → ℝ) (θ₀ θ₁ θ₂ : ℝ) :
    gpLatentPrior fK θ₀ θ₁ θ₂ =
      ProbabilityTheory.multivariateGaussian
        ((EuclideanSpace.equiv Z ℝ).symm (gpPriorMean fK)) (rbfCovMatrix θ₀ θ₁ θ₂) := by
  rw [gpLatentPrior]
  congr 1

/-- `gpLatentPrior` is a Gaussian measure on `EuclideanSpace ℝ Z`. -/
instance instIsGaussianGpLatentPrior {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (fK : Z → ℝ) (θ₀ θ₁ θ₂ : ℝ) :
    ProbabilityTheory.IsGaussian (gpLatentPrior fK θ₀ θ₁ θ₂) := by
  classical
  rw [gpLatentPrior_def]
  infer_instance

/-- `gpLatentPrior` is a probability measure on `EuclideanSpace ℝ Z`. -/
instance instIsProbabilityMeasureGpLatentPrior {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (fK : Z → ℝ) (θ₀ θ₁ θ₂ : ℝ) :
    IsProbabilityMeasure (gpLatentPrior fK θ₀ θ₁ θ₂) :=
  inferInstance

/-- The mean vector of `gpLatentPrior` is `(EuclideanSpace.equiv Z ℝ).symm (gpPriorMean fK)`. -/
@[simp]
theorem integral_id_gpLatentPrior {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (fK : Z → ℝ) (θ₀ θ₁ θ₂ : ℝ) :
    ∫ x, x ∂gpLatentPrior fK θ₀ θ₁ θ₂ = (EuclideanSpace.equiv Z ℝ).symm (gpPriorMean fK) := by
  classical
  rw [gpLatentPrior_def, ProbabilityTheory.integral_id_multivariateGaussian]

/-- When `rbfCovMatrix θ₀ θ₁ θ₂` is positive semidefinite, the coordinate covariances under
`gpLatentPrior` agree with `rbfCovKernel θ₀ θ₁ θ₂`. -/
theorem covariance_eval_gpLatentPrior {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    {fK : Z → ℝ} {θ₀ θ₁ θ₂ : ℝ} (hS : (rbfCovMatrix (Z := Z) θ₀ θ₁ θ₂).PosSemidef)
    (z z' : Z) :
    cov[fun x ↦ x z, fun x ↦ x z'; gpLatentPrior fK θ₀ θ₁ θ₂] = rbfCovKernel θ₀ θ₁ θ₂ z z' := by
  classical
  rw [gpLatentPrior_def, ProbabilityTheory.covariance_eval_multivariateGaussian hS,
    rbfCovMatrix_apply]

/-- MacKay attenuation factor `v ↦ √((1 + (π / 8) * v)⁻¹)` used in probit-approximated
Gaussian-process classification. -/
noncomputable def mackayKappa (v : ℝ) : ℝ :=
  Real.sqrt ((1 + Real.pi / 8 * v)⁻¹)

/-- Definitional unfolding of `mackayKappa`. -/
theorem mackayKappa_def (v : ℝ) : mackayKappa v = Real.sqrt ((1 + Real.pi / 8 * v)⁻¹) :=
  rfl

/-- For `0 ≤ v`, the MacKay attenuation factor `mackayKappa v` is strictly positive. -/
theorem mackayKappa_pos {v : ℝ} (hv : 0 ≤ v) : 0 < mackayKappa v := by
  rw [mackayKappa_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- For `0 ≤ v`, the MacKay attenuation factor `mackayKappa v` is at most `1`. -/
theorem mackayKappa_le_one {v : ℝ} (hv : 0 ≤ v) : mackayKappa v ≤ 1 := by
  rw [mackayKappa_def, Real.sqrt_le_one]
  have hden : 1 ≤ 1 + Real.pi / 8 * v := by
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    nlinarith
  exact inv_le_one_of_one_le₀ hden

/-- At zero predictive variance, `mackayKappa 0 = 1`. -/
@[simp, grind =]
theorem mackayKappa_zero : mackayKappa 0 = 1 := by
  simp [mackayKappa_def]

/-- Gaussian-process classification posterior ignition belief, returning observed indicator
`kHat z` on `obsSet` and MacKay-attenuated logistic prediction `σ(κ(postVar z) * gBar z)` on
unobserved zones. -/
noncomputable def gpcPosteriorBelief {Z : Type*} (obsSet : Finset Z) (kHat : Z → ℝ)
    (gBar : Z → ℝ) (postVar : Z → ℝ) (z : Z) : ℝ :=
  @ite ℝ (z ∈ obsSet) (Classical.propDecidable _) (kHat z)
    (Real.sigmoid (mackayKappa (postVar z) * gBar z))

/-- Definitional unfolding of `gpcPosteriorBelief`. -/
theorem gpcPosteriorBelief_def {Z : Type*} (obsSet : Finset Z) (kHat : Z → ℝ)
    (gBar : Z → ℝ) (postVar : Z → ℝ) (z : Z) :
    gpcPosteriorBelief obsSet kHat gBar postVar z =
      @ite ℝ (z ∈ obsSet) (Classical.propDecidable _) (kHat z)
        (Real.sigmoid (mackayKappa (postVar z) * gBar z)) :=
  rfl

/-- On an observed zone `z ∈ obsSet`, `gpcPosteriorBelief` returns `kHat z`. -/
@[simp, grind =]
theorem gpcPosteriorBelief_of_mem {Z : Type*} (obsSet : Finset Z) (kHat : Z → ℝ)
    (gBar : Z → ℝ) (postVar : Z → ℝ) {z : Z} (hz : z ∈ obsSet) :
    gpcPosteriorBelief obsSet kHat gBar postVar z = kHat z := by
  rw [gpcPosteriorBelief_def]
  exact ite_eq_left hz

/-- On an unobserved zone `z ∉ obsSet`, `gpcPosteriorBelief` returns the MacKay logistic
prediction. -/
@[simp, grind =]
theorem gpcPosteriorBelief_of_notMem {Z : Type*} (obsSet : Finset Z) (kHat : Z → ℝ)
    (gBar : Z → ℝ) (postVar : Z → ℝ) {z : Z} (hz : z ∉ obsSet) :
    gpcPosteriorBelief obsSet kHat gBar postVar z =
      Real.sigmoid (mackayKappa (postVar z) * gBar z) := by
  rw [gpcPosteriorBelief_def]
  exact ite_eq_right hz

/-- If observed classifications lie in `[0, 1]`, then `gpcPosteriorBelief` lies in `[0, 1]` at
every zone. -/
theorem gpcPosteriorBelief_mem_Icc {Z : Type*} {obsSet : Finset Z} {kHat : Z → ℝ}
    (gBar : Z → ℝ) (postVar : Z → ℝ) (z : Z) (hk : ∀ z' ∈ obsSet, kHat z' ∈ Set.Icc 0 1) :
    gpcPosteriorBelief obsSet kHat gBar postVar z ∈ Set.Icc 0 1 := by
  classical
  by_cases hz : z ∈ obsSet
  · simp [hz, hk z hz]
  · simp only [gpcPosteriorBelief_of_notMem _ _ _ _ hz]
    exact ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩

/-- On any unobserved zone `z ∉ obsSet`, `gpcPosteriorBelief` lies in the open unit interval
`(0, 1)`. -/
theorem gpcPosteriorBelief_mem_Ioo_of_notMem {Z : Type*} {obsSet : Finset Z} (kHat : Z → ℝ)
    (gBar : Z → ℝ) (postVar : Z → ℝ) {z : Z} (hz : z ∉ obsSet) :
    gpcPosteriorBelief obsSet kHat gBar postVar z ∈ Set.Ioo 0 1 := by
  rw [gpcPosteriorBelief_of_notMem _ _ _ _ hz]
  exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-! ### 5. Stationary wind speed and direction laws -/

/-- Stationary log-normal probability law for wind speed with log-mean `μU` and log-variance
`vU`. -/
noncomputable def windSpeedMeasure (μU : ℝ) (vU : NNReal) : Measure ℝ :=
  TauCeti.Probability.logNormalMeasure μU vU

/-- Definitional unfolding of `windSpeedMeasure`. -/
theorem windSpeedMeasure_def (μU : ℝ) (vU : NNReal) :
    windSpeedMeasure μU vU = TauCeti.Probability.logNormalMeasure μU vU :=
  rfl

/-- `windSpeedMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureWindSpeedMeasure (μU : ℝ) (vU : NNReal) :
    IsProbabilityMeasure (windSpeedMeasure μU vU) := by
  rw [windSpeedMeasure_def]
  infer_instance

/-- Under `windSpeedMeasure`, wind speeds are almost surely strictly positive. -/
theorem ae_pos_windSpeedMeasure (μU : ℝ) (vU : NNReal) :
    ∀ᵐ u ∂windSpeedMeasure μU vU, 0 < u := by
  rw [windSpeedMeasure_def]
  exact TauCeti.Probability.ae_pos_logNormalMeasure μU vU

/-- Conditional Gaussian random-walk law for next-step wind direction given current direction
`φPrev` and step variance `vPhi`. -/
noncomputable def windDirStepMeasure (φPrev : ℝ) (vPhi : NNReal) : Measure ℝ :=
  ProbabilityTheory.gaussianReal φPrev vPhi

/-- Definitional unfolding of `windDirStepMeasure`. -/
theorem windDirStepMeasure_def (φPrev : ℝ) (vPhi : NNReal) :
    windDirStepMeasure φPrev vPhi = ProbabilityTheory.gaussianReal φPrev vPhi :=
  rfl

/-- `windDirStepMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureWindDirStepMeasure (φPrev : ℝ) (vPhi : NNReal) :
    IsProbabilityMeasure (windDirStepMeasure φPrev vPhi) := by
  rw [windDirStepMeasure_def]
  infer_instance

/-- The mean next-step wind direction under `windDirStepMeasure φPrev vPhi` equals `φPrev`. -/
theorem integral_id_windDirStepMeasure (φPrev : ℝ) (vPhi : NNReal) :
    ∫ φ, φ ∂windDirStepMeasure φPrev vPhi = φPrev := by
  rw [windDirStepMeasure_def, ProbabilityTheory.integral_id_gaussianReal]

end Papers.arxiv_2301_07013
