module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, Doron Zeilberger, "How many
   Dice Rolls Would It Take to Reach Your Favorite Kind of Number?", arXiv:2302.00143
   (arXiv:2302.00143v1), https://arxiv.org/abs/2302.00143v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Papers.arxiv_2302_00143.ConditionalPGFMoments
public import Papers.arxiv_2302_00143.TailDecayAndIntegrability

import PaperLib.Statistics.Sequential.WaldIdentity
import PaperLib.Statistics.Sequential.WaldMoment
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Truncation Asymptotics, Quantitative Tail Error Bounds, and Wald Identities (`arXiv:2302.00143v1`)

Asymptotic convergence of truncated dynamic-programming and generating-function quantities as the
roll horizon `R → ∞`, quantitative tail error bounds for truncated vs. unconditional expectations,
and Wald's first and second identities relating exit duration and exit location for dice-rolling
hitting games (`arXiv:2302.00143v1`), proved under standard Lean axioms.

## Main declarations

- **Asymptotic exit probability and dynamic-programming expectation**:
  - `tendsto_truncExitProb_one`, `tendsto_truncExitProb_one_of_infinite`:
    `a_R = truncExitProb n w init P R → 1` as `R → ∞` whenever hitting is almost-sure (in
    particular for every infinite target set on an aperiodic die).
  - `dpTruncExpectation_eq_integral_min`, `tendsto_dpTruncExpectation_exitMeanDuration`:
    `E_K = dpTruncExpectation → exitMeanDuration`.
  - `hasSum_roundSurviveProb_exitMeanDuration`, `exitMeanDuration_eq_tsum_roundSurviveProb`,
    `exitMeanDuration_sub_dpTruncExpectation_eq_tsum`: exact survival-series identity for `M_∞`
    and tail remainder `M_∞ - E_K = ∑' k, roundSurviveProb (K + k + 1)`.
- **Convergence of conditional truncated moments as `R → ∞`**:
  - `tendsto_setIntegral_hittingRound_le`, `tendsto_condDiceLaw_integral`.
  - `tendsto_truncCondDuration_exitMeanDuration`: `M_R → M_∞` (`exitMeanDuration`).
  - `tendsto_truncCondLocation_exitMeanLocation`: `L_R → L_∞` (`exitMeanLocation`).
  - `truncCondDuration_le_exitMeanDuration`, `exitMeanDuration_sub_truncCondDuration_le`,
    `abs_exitMeanLocation_sub_truncCondLocation_le`: monotonicity `M_R ≤ M_∞` and quantitative
    truncation-error bounds for `M_∞ - M_R` and `|L_∞ - L_R|`.
  - `tendsto_truncCondDurationMoment`, `tendsto_truncCondLocationMoment`,
    `tendsto_truncCondMixedMoment`: convergence of raw and mixed conditional moments.
  - `tendsto_truncCondDurationVar`, `tendsto_truncCondLocationVar`, `tendsto_truncCondCov`,
    `tendsto_truncCondDurationCentralThree`, `tendsto_truncCondDurationCentralFour`,
    `tendsto_truncCondLocationCentralThree`, `tendsto_truncCondLocationCentralFour`,
    `tendsto_truncCondDurationSkewness`, `tendsto_truncCondDurationKurtosis`,
    `tendsto_truncCondLocationSkewness`, `tendsto_truncCondLocationKurtosis`,
    `tendsto_truncCondCorr`: convergence of conditional variances, central moments, skewness,
    kurtosis, covariance, and correlation to their unconditional counterparts as `R → ∞`.
- **Wald's First and Second Identities**:
  - `dieMean`, `dieVariance`: mean and variance of a bounded-support die `PMF ℕ` (with
    `Var = (n^2 - 1)/12` for a fair `n`-sided die and `35/12` for the standard 6-sided die).
  - `exitMeanLocation_eq_add_dieMean_mul_exitMeanDuration`:
    `L_∞ = init + dieMean w * M_∞` (`WaldIdentity`).
  - `wald_second_identity_diceWalkLaw`:
    `∫ ((exitLocation P ω : ℝ) - init - dieMean w * (exitRoundVal P ω : ℝ)) ^ 2
      ∂diceWalkLaw w init = dieVariance w * exitMeanDuration w init P` (`WaldMoment`).

## Source correspondence

- `main.tex` (`arXiv:2302.00143v1`), lines 107–113
  (`hasSum_roundSurviveProb_exitMeanDuration`, `exitMeanDuration_sub_dpTruncExpectation_eq_tsum`,
  `tendsto_dpTruncExpectation_exitMeanDuration`), 158–160, 234–238, 321–325
  (`tendsto_truncCondCorr`), 364–381, and 425–438 (`tendsto_truncExitProb_one`,
  `tendsto_truncCondDuration_exitMeanDuration`, `tendsto_truncCondLocation_exitMeanLocation`):
  truncation approximation $E_K \to M_\infty$, $a_R \to 1$, $M_R \to M_\infty$, $L_R \to L_\infty$,
  higher conditional moments and correlation convergence, and the linear drift relation between
  $L_\infty$ and $M_\infty$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_00143

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

section TruncationConvergence

private lemma measurableSet_hittingRound_le' (P : ℕ → Prop) (r : ℕ) :
    MeasurableSet {ω : ℕ → ℕ | hittingRound P ω ≤ r} :=
  (MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ)).le r _ (isStoppingTime_hittingRound P r)

private lemma measurableSet_lt_hittingRound (P : ℕ → Prop) (r : ℕ) :
    MeasurableSet {ω : ℕ → ℕ | (r : WithTop ℕ) < hittingRound P ω} := by
  have hc : {ω : ℕ → ℕ | (r : WithTop ℕ) < hittingRound P ω} =
      {ω : ℕ → ℕ | hittingRound P ω ≤ r}ᶜ := by
    ext ω
    simp [not_le]
  rw [hc]
  exact (measurableSet_hittingRound_le' P r).compl

/-- Whenever `hittingRound P < ⊤` almost surely under `loadedDiePMF`, the truncated exit
probabilities `a_r = truncExitProb n w init P r` converge to `1` as `r → ∞`. -/
theorem tendsto_truncExitProb_one (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤) :
    Tendsto (truncExitProb n w init P) atTop (𝓝 1) := by
  have hsurv : Tendsto
      (fun r : ℕ ↦ roundSurviveProb (loadedDiePMF n w hw_nonneg hw_sum) init P (r + 1))
      atTop (𝓝 0) :=
    ((ae_hittingRound_ne_top_iff_tendsto_roundSurviveProb _ init P).mp hae).comp
      (tendsto_add_atTop_nat 1)
  have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hsurv
  rw [sub_zero] at hsub
  refine hsub.congr fun r ↦ ?_
  have hadd := truncExitProb_add_roundSurviveProb n w hw_nonneg hw_sum init P r
  linarith

/-- For any aperiodic loaded die supported in `{1, ..., n}` and any infinite target set
`{m | P m}`, `truncExitProb n w init P r → 1` as `r → ∞`. -/
theorem tendsto_truncExitProb_one_of_infinite (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (hgcd : Nat.setGcd (loadedDiePMF n w hw_nonneg hw_sum).support = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (hP : Set.Infinite {m | P m}) :
    Tendsto (truncExitProb n w init P) atTop (𝓝 1) := by
  refine tendsto_truncExitProb_one n w hw_nonneg hw_sum init P ?_
  refine ae_hittingRound_ne_top_of_infinite (n := n)
    (loadedDiePMF_zero n w hw_nonneg hw_sum) ?_ hgcd init hP
  intro i hi
  by_contra hgt
  rw [loadedDiePMF_apply, ite_eq_right (by omega)] at hi
  exact hi rfl

/-- Dominated-convergence bridge: if `f` is integrable under `diceWalkLaw w init` and
`hittingRound P < ⊤` almost surely, then `∫ ω in {hittingRound P ≤ r}, f ω` tends to `∫ ω, f ω`. -/
theorem tendsto_setIntegral_hittingRound_le {w : PMF ℕ} {init : ℕ} {P : ℕ → Prop}
    (hae : ∀ᵐ ω ∂diceWalkLaw w init, hittingRound P ω ≠ ⊤)
    {f : (ℕ → ℕ) → ℝ} (hf : Integrable f (diceWalkLaw w init)) :
    Tendsto (fun r : ℕ ↦ ∫ ω in {ω | hittingRound P ω ≤ r}, f ω ∂diceWalkLaw w init)
      atTop (𝓝 (∫ ω, f ω ∂diceWalkLaw w init)) := by
  have h_eq : ∀ r : ℕ,
      (∫ ω in {ω | hittingRound P ω ≤ r}, f ω ∂diceWalkLaw w init) =
        ∫ ω, ({ω' : ℕ → ℕ | hittingRound P ω' ≤ r}).indicator f ω ∂diceWalkLaw w init :=
    fun r ↦ (integral_indicator (measurableSet_hittingRound_le' P r)).symm
  simp_rw [h_eq]
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖f ω‖)
    (fun r ↦ hf.aestronglyMeasurable.indicator (measurableSet_hittingRound_le' P r))
    hf.norm (fun r ↦ Eventually.of_forall fun ω ↦ norm_indicator_le_norm_self f ω) ?_
  filter_upwards [hae] with ω hfin
  rcases WithTop.ne_top_iff_exists.mp hfin with ⟨k, hk⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with r hr
  have hmem : ω ∈ {ω' : ℕ → ℕ | hittingRound P ω' ≤ r} := by
    simp only [Set.mem_ofPred_eq, ← hk]
    exact WithTop.coe_le_coe.mpr hr
  exact (Set.indicator_of_mem hmem f).symm

/-- Conditional-expectation convergence: if `f` is integrable under `diceWalkLaw` and
`hittingRound P < ⊤` almost surely, then `∫ ω, f ω ∂condDiceLaw ... r → ∫ ω, f ω ∂diceWalkLaw`
as `r → ∞`. -/
theorem tendsto_condDiceLaw_integral (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop)
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    {f : (ℕ → ℕ) → ℝ}
    (hf : Integrable f (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) :
    Tendsto (fun r : ℕ ↦ ∫ ω, f ω ∂condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r)
      atTop (𝓝 (∫ ω, f ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) := by
  classical
  have ha_tend := tendsto_truncExitProb_one n w hw_nonneg hw_sum init P hae
  have hset_tend := tendsto_setIntegral_hittingRound_le hae hf
  have hdiv : Tendsto
      (fun r : ℕ ↦ (∫ ω in {ω | hittingRound P ω ≤ r}, f ω
          ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) /
        truncExitProb n w init P r)
      atTop (𝓝 ((∫ ω, f ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) / 1)) :=
    hset_tend.div ha_tend one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr fun r ↦ ?_
  rw [condDiceLaw_def, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ← measureReal_def,
    ← truncExitProb_eq_prob_hittingRound_le n w hw_nonneg hw_sum init P r, inv_mul_eq_div]

/-- Tail-sum identity for `dpTruncExpectation`: for every `K : ℕ`, `dpTruncExpectation w init P K`
equals the integral of `min (exitRoundVal P ω) K` whenever `hittingRound P < ⊤` almost surely. -/
theorem dpTruncExpectation_eq_integral_min {w : PMF ℕ} {init : ℕ} {P : ℕ → Prop}
    (hae : ∀ᵐ ω ∂diceWalkLaw w init, hittingRound P ω ≠ ⊤) (K : ℕ) :
    dpTruncExpectation w init P K =
      ∫ ω, ((min (exitRoundVal P ω) K : ℕ) : ℝ) ∂diceWalkLaw w init := by
  rw [dpTruncExpectation_eq_sum_lt]
  have hterm : ∀ k : ℕ,
      (diceWalkLaw w init).real {ω | (k : WithTop ℕ) < hittingRound P ω} =
        ∫ ω, ({ω' : ℕ → ℕ | (k : WithTop ℕ) < hittingRound P ω'}).indicator (fun _ ↦ (1 : ℝ)) ω
          ∂diceWalkLaw w init := by
    intro k
    rw [integral_indicator (measurableSet_lt_hittingRound P k), setIntegral_const, smul_eq_mul,
      mul_one]
  simp_rw [hterm]
  rw [← integral_finsetSum (Finset.range K) fun k _ ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_lt_hittingRound P k)]
  refine integral_congr_ae ?_
  filter_upwards [hae] with ω hfin
  rcases WithTop.ne_top_iff_exists.mp hfin with ⟨m, hm⟩
  have hexit : exitRoundVal P ω = m := exitRoundVal_eq_of_hittingRound_eq hm.symm
  rw [hexit]
  have hcongr : ∑ k ∈ Finset.range K,
      ({ω' : ℕ → ℕ | (k : WithTop ℕ) < hittingRound P ω'}).indicator (fun _ ↦ (1 : ℝ)) ω =
      ∑ k ∈ (Finset.range K).filter (fun k ↦ k < m), (1 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hiff : ω ∈ {ω' : ℕ → ℕ | (k : WithTop ℕ) < hittingRound P ω'} ↔ k < m := by
      simp only [Set.mem_ofPred_eq, ← hm]
      exact WithTop.coe_lt_coe
    by_cases hkm : k < m
    · rw [Set.indicator_of_mem (hiff.mpr hkm), ite_eq_left hkm]
    · rw [Set.indicator_of_notMem (mt hiff.mp hkm), ite_eq_right hkm]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : (Finset.range K).filter (fun k ↦ k < m) = Finset.range (min m K) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff, and_comm]
  rw [hfilt, Finset.card_range]

/-- **Convergence of Numerical Dynamic-Programming Truncated Expectations (`E_K → M_∞`).**
Whenever `hittingRound P < ⊤` almost surely and `exitRoundVal P` is integrable,
`dpTruncExpectation w init P K → exitMeanDuration w init P` as `K → ∞`. -/
theorem tendsto_dpTruncExpectation_exitMeanDuration {w : PMF ℕ} {init : ℕ} {P : ℕ → Prop}
    (hae : ∀ᵐ ω ∂diceWalkLaw w init, hittingRound P ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ (exitRoundVal P ω : ℝ)) (diceWalkLaw w init)) :
    Tendsto (dpTruncExpectation w init P) atTop (𝓝 (exitMeanDuration w init P)) := by
  have heq : dpTruncExpectation w init P =
      fun K ↦ ∫ ω, ((min (exitRoundVal P ω) K : ℕ) : ℝ) ∂diceWalkLaw w init :=
    funext (dpTruncExpectation_eq_integral_min hae)
  rw [heq, exitMeanDuration_def]
  have hmeas_min : ∀ K : ℕ,
      AEStronglyMeasurable (fun ω ↦ ((min (exitRoundVal P ω) K : ℕ) : ℝ)) (diceWalkLaw w init) :=
    fun K ↦ (measurable_from_top.comp ((measurable_exitRoundVal P).min measurable_const))
      |>.aestronglyMeasurable
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ (exitRoundVal P ω : ℝ))
    hmeas_min hint (fun K ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast min_le_left (exitRoundVal P ω) K
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (exitRoundVal P ω)] with K hK
    exact congrArg Nat.cast (min_eq_left hK).symm

/-- **Infinite survival-series representation of `M_∞`.**
When `hittingRound P < ⊤` almost surely and `exitRoundVal P` is integrable, `roundSurviveProb` is
summable and `exitMeanDuration w init P = ∑' k : ℕ, roundSurviveProb w init P (k + 1)`. -/
theorem hasSum_roundSurviveProb_exitMeanDuration {w : PMF ℕ} {init : ℕ} {P : ℕ → Prop}
    (hae : ∀ᵐ ω ∂diceWalkLaw w init, hittingRound P ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ (exitRoundVal P ω : ℝ)) (diceWalkLaw w init)) :
    HasSum (fun k : ℕ ↦ roundSurviveProb w init P (k + 1)) (exitMeanDuration w init P) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun k ↦ by rw [roundSurviveProb_def]; exact measureReal_nonneg)]
  refine (tendsto_dpTruncExpectation_exitMeanDuration hae hint).congr fun K ↦ ?_
  rw [dpTruncExpectation_eq_sum_lt]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (roundSurviveProb_succ_eq_real_lt w init P k).symm

/-- `exitMeanDuration` equals the `tsum` of `roundSurviveProb w init P (k + 1)`. -/
theorem exitMeanDuration_eq_tsum_roundSurviveProb {w : PMF ℕ} {init : ℕ} {P : ℕ → Prop}
    (hae : ∀ᵐ ω ∂diceWalkLaw w init, hittingRound P ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ (exitRoundVal P ω : ℝ)) (diceWalkLaw w init)) :
    exitMeanDuration w init P = ∑' k : ℕ, roundSurviveProb w init P (k + 1) :=
  (hasSum_roundSurviveProb_exitMeanDuration hae hint).tsum_eq.symm

/-- **Exact tail-remainder formula for `dpTruncExpectation`.**
`exitMeanDuration - dpTruncExpectation K = ∑' k : ℕ, roundSurviveProb (K + k + 1)`. -/
theorem exitMeanDuration_sub_dpTruncExpectation_eq_tsum {w : PMF ℕ} {init : ℕ} {P : ℕ → Prop}
    (hae : ∀ᵐ ω ∂diceWalkLaw w init, hittingRound P ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ (exitRoundVal P ω : ℝ)) (diceWalkLaw w init)) (K : ℕ) :
    exitMeanDuration w init P - dpTruncExpectation w init P K =
      ∑' k : ℕ, roundSurviveProb w init P (K + k + 1) := by
  have hhas := hasSum_roundSurviveProb_exitMeanDuration hae hint
  have hsum := hhas.summable
  have hsplit := hsum.sum_add_tsum_nat_add K
  have hdp : ∑ i ∈ Finset.range K, roundSurviveProb w init P (i + 1) =
      dpTruncExpectation w init P K := by
    rw [dpTruncExpectation_eq_sum_lt]
    exact Finset.sum_congr rfl fun k _ ↦ roundSurviveProb_succ_eq_real_lt w init P k
  rw [← hhas.tsum_eq, ← hsplit, hdp]
  have hshift : (∑' i : ℕ, roundSurviveProb w init P (i + K + 1)) =
      ∑' k : ℕ, roundSurviveProb w init P (K + k + 1) :=
    tsum_congr fun k ↦ by rw [add_comm k K]
  linarith

end TruncationConvergence

section ConditionalMomentsConvergence

/-- **Convergence of conditional expected duration (`M_R → M_∞`).** -/
theorem tendsto_truncCondDuration_exitMeanDuration (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ (exitRoundVal P ω : ℝ))
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) :
    Tendsto (truncCondDuration n w init P) atTop
      (𝓝 (exitMeanDuration (loadedDiePMF n w hw_nonneg hw_sum) init P)) := by
  have heq : truncCondDuration n w init P = fun r ↦
      ∫ ω, (exitRoundVal P ω : ℝ) ∂condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r :=
    funext (truncCondDuration_eq_cond_integral n w hw_nonneg hw_sum init P)
  rw [heq, exitMeanDuration_def]
  exact tendsto_condDiceLaw_integral n w hw_nonneg hw_sum init P hae hint

/-- **Convergence of conditional expected exit location (`L_R → L_∞`).** -/
theorem tendsto_truncCondLocation_exitMeanLocation (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ (exitLocation P ω : ℝ))
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) :
    Tendsto (truncCondLocation n w init P) atTop
      (𝓝 (exitMeanLocation (loadedDiePMF n w hw_nonneg hw_sum) init P)) := by
  have heq : truncCondLocation n w init P = fun r ↦
      ∫ ω, (exitLocation P ω : ℝ) ∂condDiceLaw (loadedDiePMF n w hw_nonneg hw_sum) init P r :=
    funext (truncCondLocation_eq_cond_integral n w hw_nonneg hw_sum init P)
  rw [heq, exitMeanLocation_def]
  exact tendsto_condDiceLaw_integral n w hw_nonneg hw_sum init P hae hint

/-- Conditional expected duration `M_r` never exceeds unconditional expected duration `M_∞`
whenever `hittingRound P < ⊤` a.s. and `exitRoundVal P` is integrable. -/
theorem truncCondDuration_le_exitMeanDuration (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ (exitRoundVal P ω : ℝ))
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) :
    truncCondDuration n w init P r ≤
      exitMeanDuration (loadedDiePMF n w hw_nonneg hw_sum) init P := by
  let μ := diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init
  let A : Set (ℕ → ℕ) := {ω | hittingRound P ω ≤ r}
  have hAm : MeasurableSet A := measurableSet_hittingRound_le' P r
  have ha_nn := truncExitProb_nonneg n w hw_nonneg init P r
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · have hzero : truncCondDuration n w init P r = 0 := by
      rw [truncCondDuration_eq_sum_div, ← ha0, div_zero]
    rw [hzero, exitMeanDuration_def]
    exact integral_nonneg fun ω ↦ Nat.cast_nonneg _
  · have hcond : truncCondDuration n w init P r =
        (∫ ω in A, (exitRoundVal P ω : ℝ) ∂μ) / truncExitProb n w init P r := by
      rw [truncCondDuration_eq_cond_integral n w hw_nonneg hw_sum, condDiceLaw_def,
        ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
        ← measureReal_def, ← truncExitProb_eq_prob_hittingRound_le n w hw_nonneg hw_sum init P r,
        inv_mul_eq_div]
    rw [hcond, exitMeanDuration_def, div_le_iff₀ ha_pos]
    change ∫ ω in A, (exitRoundVal P ω : ℝ) ∂μ ≤
      (∫ ω, (exitRoundVal P ω : ℝ) ∂μ) * truncExitProb n w init P r
    rw [← integral_add_compl hAm hint]
    have hIA_le : ∫ ω in A, (exitRoundVal P ω : ℝ) ∂μ ≤ (r : ℝ) * truncExitProb n w init P r := by
      have hbound : ∫ ω in A, (exitRoundVal P ω : ℝ) ∂μ ≤ ∫ _ in A, (r : ℝ) ∂μ := by
        refine setIntegral_mono_on hint.integrableOn integrableOn_const hAm fun ω hω ↦ ?_
        simp only [A, Set.mem_ofPred_eq] at hω
        have hne : hittingRound P ω ≠ ⊤ := fun ht ↦ by simp [ht] at hω
        rcases WithTop.ne_top_iff_exists.mp hne with ⟨k, hk⟩
        rw [exitRoundVal_eq_of_hittingRound_eq hk.symm]
        exact_mod_cast WithTop.coe_le_coe.mp (hk ▸ hω)
      rw [setIntegral_const, smul_eq_mul, mul_comm,
        ← truncExitProb_eq_prob_hittingRound_le n w hw_nonneg hw_sum init P r] at hbound
      exact hbound
    have hIAc_ge : (r : ℝ) * (1 - truncExitProb n w init P r) ≤
        ∫ ω in Aᶜ, (exitRoundVal P ω : ℝ) ∂μ := by
      have hae_Ac : ∀ᵐ ω ∂μ.restrict Aᶜ, (r : ℝ) ≤ (exitRoundVal P ω : ℝ) := by
        rw [ae_restrict_iff' hAm.compl]
        filter_upwards [hae] with ω hfin hω
        simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
        rcases WithTop.ne_top_iff_exists.mp hfin with ⟨k, hk⟩
        rw [exitRoundVal_eq_of_hittingRound_eq hk.symm]
        have hlt : r < k := WithTop.coe_lt_coe.mp (hk ▸ hω)
        exact_mod_cast hlt.le
      have hge := integral_mono_ae integrableOn_const hint.integrableOn hae_Ac
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hge
      have hAc_prob : μ.real Aᶜ = 1 - truncExitProb n w init P r := by
        have hAc_surv : μ.real Aᶜ =
            roundSurviveProb (loadedDiePMF n w hw_nonneg hw_sum) init P (r + 1) := by
          rw [roundSurviveProb_succ_eq_real_lt]
          congr 1; ext ω; simp [A, not_le]
        have htot := truncExitProb_add_roundSurviveProb n w hw_nonneg hw_sum init P r
        linarith
      rwa [hAc_prob] at hge
    have ha_le1 := truncExitProb_le_one n w hw_nonneg hw_sum init P r
    nlinarith

/-- Quantitative upper bound on the conditional duration truncation gap `M_∞ - M_r`:
`0 ≤ M_∞ - M_r ≤ ∫_{r < T} T ∂μ` whenever `0 < a_r` and `hittingRound P < ⊤` a.s. -/
theorem exitMeanDuration_sub_truncCondDuration_le (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ (exitRoundVal P ω : ℝ))
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) :
    0 ≤ exitMeanDuration (loadedDiePMF n w hw_nonneg hw_sum) init P -
        truncCondDuration n w init P r ∧
      exitMeanDuration (loadedDiePMF n w hw_nonneg hw_sum) init P -
          truncCondDuration n w init P r ≤
        ∫ ω in {ω | (r : WithTop ℕ) < hittingRound P ω}, (exitRoundVal P ω : ℝ)
          ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init := by
  refine ⟨sub_nonneg.mpr (truncCondDuration_le_exitMeanDuration n w hw_nonneg hw_sum init P r
    hae hint), ?_⟩
  let μ := diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init
  let A : Set (ℕ → ℕ) := {ω | hittingRound P ω ≤ r}
  have hAm : MeasurableSet A := measurableSet_hittingRound_le' P r
  have hAc_eq : Aᶜ = {ω | (r : WithTop ℕ) < hittingRound P ω} := by ext ω; simp [A, not_le]
  have hsplit : exitMeanDuration (loadedDiePMF n w hw_nonneg hw_sum) init P =
      (∫ ω in A, (exitRoundVal P ω : ℝ) ∂μ) + ∫ ω in Aᶜ, (exitRoundVal P ω : ℝ) ∂μ :=
    (integral_add_compl hAm hint).symm
  have ha_nn := truncExitProb_nonneg n w hw_nonneg init P r
  have ha_le1 := truncExitProb_le_one n w hw_nonneg hw_sum init P r
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · have hzero_cond : truncCondDuration n w init P r = 0 := by
      rw [truncCondDuration_eq_sum_div, ← ha0, div_zero]
    have hA_zero : μ A = 0 := by
      have hr : μ.real A = 0 := by
        rw [← truncExitProb_eq_prob_hittingRound_le n w hw_nonneg hw_sum init P r, ← ha0]
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hr
      exact hr.resolve_right (measure_ne_top _ _)
    have hIA0 : ∫ ω in A, (exitRoundVal P ω : ℝ) ∂μ = 0 := by
      simp [Measure.restrict_eq_zero.mpr hA_zero]
    rw [hsplit, hIA0, zero_add, hzero_cond, sub_zero, hAc_eq]
  · have hcond : truncCondDuration n w init P r =
        (∫ ω in A, (exitRoundVal P ω : ℝ) ∂μ) / truncExitProb n w init P r := by
      rw [truncCondDuration_eq_cond_integral n w hw_nonneg hw_sum, condDiceLaw_def,
        ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
        ← measureReal_def, ← truncExitProb_eq_prob_hittingRound_le n w hw_nonneg hw_sum init P r,
        inv_mul_eq_div]
    have hIA_nn : 0 ≤ ∫ ω in A, (exitRoundVal P ω : ℝ) ∂μ :=
      setIntegral_nonneg hAm fun ω _ ↦ Nat.cast_nonneg _
    have hIA_le : ∫ ω in A, (exitRoundVal P ω : ℝ) ∂μ ≤ truncCondDuration n w init P r := by
      rw [hcond, le_div_iff₀ ha_pos]
      calc
        ∫ ω in A, (exitRoundVal P ω : ℝ) ∂μ = (∫ ω in A, (exitRoundVal P ω : ℝ) ∂μ) * 1 :=
          (mul_one _).symm
        _ ≥ (∫ ω in A, (exitRoundVal P ω : ℝ) ∂μ) * truncExitProb n w init P r :=
          mul_le_mul_of_nonneg_left ha_le1 hIA_nn
    rw [hsplit, ← hAc_eq]
    linarith

/-- Quantitative truncation-error bound for conditional expected location `|L_∞ - L_r|`:
whenever `0 < a_r`, `|L_∞ - L_r| ≤ (1 - a_r) * L_r + ∫_{r < T} X_T ∂μ`. -/
theorem abs_exitMeanLocation_sub_truncCondLocation_le (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ)
    (ha : 0 < truncExitProb n w init P r)
    (hint : Integrable (fun ω ↦ (exitLocation P ω : ℝ))
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) :
    |exitMeanLocation (loadedDiePMF n w hw_nonneg hw_sum) init P -
        truncCondLocation n w init P r| ≤
      (1 - truncExitProb n w init P r) * truncCondLocation n w init P r +
        ∫ ω in {ω | (r : WithTop ℕ) < hittingRound P ω}, (exitLocation P ω : ℝ)
          ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init := by
  let μ := diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init
  let A : Set (ℕ → ℕ) := {ω | hittingRound P ω ≤ r}
  have hAm : MeasurableSet A := measurableSet_hittingRound_le' P r
  have hAc_eq : Aᶜ = {ω | (r : WithTop ℕ) < hittingRound P ω} := by ext ω; simp [A, not_le]
  have hsplit : exitMeanLocation (loadedDiePMF n w hw_nonneg hw_sum) init P =
      (∫ ω in A, (exitLocation P ω : ℝ) ∂μ) + ∫ ω in Aᶜ, (exitLocation P ω : ℝ) ∂μ :=
    (integral_add_compl hAm hint).symm
  have hIA : ∫ ω in A, (exitLocation P ω : ℝ) ∂μ =
      truncExitProb n w init P r * truncCondLocation n w init P r := by
    rw [truncCondLocation_eq_cond_integral n w hw_nonneg hw_sum, condDiceLaw_def,
      ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← truncExitProb_eq_prob_hittingRound_le n w hw_nonneg hw_sum init P r,
      ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have ha_le1 := truncExitProb_le_one n w hw_nonneg hw_sum init P r
  have hLr_nn : 0 ≤ truncCondLocation n w init P r := by
    rw [truncCondLocation_eq_cond_integral n w hw_nonneg hw_sum]
    exact integral_nonneg fun ω ↦ Nat.cast_nonneg _
  have hIAc_nn : 0 ≤ ∫ ω in Aᶜ, (exitLocation P ω : ℝ) ∂μ :=
    setIntegral_nonneg hAm.compl fun ω _ ↦ Nat.cast_nonneg _
  rw [hsplit, hIA, ← hAc_eq]
  have h1 : (truncExitProb n w init P r * truncCondLocation n w init P r +
      ∫ ω in Aᶜ, (exitLocation P ω : ℝ) ∂μ) - truncCondLocation n w init P r =
      (∫ ω in Aᶜ, (exitLocation P ω : ℝ) ∂μ) -
        (1 - truncExitProb n w init P r) * truncCondLocation n w init P r := by ring
  rw [h1]
  have hprod_nn : 0 ≤ (1 - truncExitProb n w init P r) * truncCondLocation n w init P r :=
    mul_nonneg (by linarith) hLr_nn
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Convergence of raw conditional duration moments `truncCondDurationMoment n w init P r k` to
`moment (exitRoundVal P) k` as `r → ∞`. -/
theorem tendsto_truncCondDurationMoment (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (k : ℕ)
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hk : MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) (max k 1 : ℕ)
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) :
    Tendsto (fun r : ℕ ↦ truncCondDurationMoment n w init P r k) atTop
      (𝓝 (moment (fun ω ↦ (exitRoundVal P ω : ℝ)) k
        (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init))) := by
  simp_rw [truncCondDurationMoment_eq_cond_moment n w hw_nonneg hw_sum, moment_def]
  have hint : Integrable (fun ω ↦ (exitRoundVal P ω : ℝ) ^ k)
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) :=
    (integrable_pow_of_memLp_max hk).2 k le_rfl
  exact tendsto_condDiceLaw_integral n w hw_nonneg hw_sum init P hae hint

/-- Convergence of raw conditional location moments `truncCondLocationMoment n w init P r k` to
`moment (exitLocation P) k` as `r → ∞`. -/
theorem tendsto_truncCondLocationMoment (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (k : ℕ)
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hk : MemLp (fun ω ↦ (exitLocation P ω : ℝ)) (max k 1 : ℕ)
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) :
    Tendsto (fun r : ℕ ↦ truncCondLocationMoment n w init P r k) atTop
      (𝓝 (moment (fun ω ↦ (exitLocation P ω : ℝ)) k
        (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init))) := by
  simp_rw [truncCondLocationMoment_eq_cond_moment n w hw_nonneg hw_sum, moment_def]
  have hint : Integrable (fun ω ↦ (exitLocation P ω : ℝ) ^ k)
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) :=
    (integrable_pow_of_memLp_max hk).2 k le_rfl
  exact tendsto_condDiceLaw_integral n w hw_nonneg hw_sum init P hae hint

/-- Convergence of the conditional mixed moment `truncCondMixedMoment n w init P r` to
`∫ T * X_T ∂diceWalkLaw` as `r → ∞`. -/
theorem tendsto_truncCondMixedMoment (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hT2 : MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) 2
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init))
    (hL2 : MemLp (fun ω ↦ (exitLocation P ω : ℝ)) 2
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) :
    Tendsto (truncCondMixedMoment n w init P) atTop
      (𝓝 (∫ ω, (exitRoundVal P ω : ℝ) * (exitLocation P ω : ℝ)
        ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) := by
  refine (tendsto_condDiceLaw_integral n w hw_nonneg hw_sum init P hae
    (hT2.integrable_mul hL2)).congr fun r ↦ ?_
  exact (truncCondMixedMoment_eq_cond_integral n w hw_nonneg hw_sum init P r).symm

/-- Convergence of conditional duration variance `truncCondDurationVar → exitDurationVar`. -/
theorem tendsto_truncCondDurationVar (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hT2 : MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) 2
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) :
    Tendsto (truncCondDurationVar n w init P) atTop
      (𝓝 (exitDurationVar (loadedDiePMF n w hw_nonneg hw_sum) init P)) := by
  have hm2 : Tendsto (fun r ↦ truncCondDurationMoment n w init P r 2) atTop
      (𝓝 (moment (fun ω ↦ (exitRoundVal P ω : ℝ)) 2
        (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init))) :=
    tendsto_truncCondDurationMoment n w hw_nonneg hw_sum init P 2 hae (by simpa using hT2)
  have hm1 := tendsto_truncCondDuration_exitMeanDuration n w hw_nonneg hw_sum init P hae
    (hT2.integrable one_le_two)
  have hlim : Tendsto
      (fun r ↦ truncCondDurationMoment n w init P r 2 - truncCondDuration n w init P r ^ 2) atTop
      (𝓝 (moment (fun ω ↦ (exitRoundVal P ω : ℝ)) 2
          (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) -
        exitMeanDuration (loadedDiePMF n w hw_nonneg hw_sum) init P ^ 2)) :=
    hm2.sub (hm1.pow 2)
  have heq : moment (fun ω ↦ (exitRoundVal P ω : ℝ)) 2
        (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) -
      exitMeanDuration (loadedDiePMF n w hw_nonneg hw_sum) init P ^ 2 =
      exitDurationVar (loadedDiePMF n w hw_nonneg hw_sum) init P := by
    rw [exitDurationVar_def, variance_eq_sub hT2, moment_def, exitMeanDuration_def]
  rw [heq] at hlim
  exact hlim.congr fun r ↦ (truncCondDurationVar_eq_moment_sub_sq n w init P r).symm

/-- Convergence of conditional location variance `truncCondLocationVar → exitLocationVar`. -/
theorem tendsto_truncCondLocationVar (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hL2 : MemLp (fun ω ↦ (exitLocation P ω : ℝ)) 2
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) :
    Tendsto (truncCondLocationVar n w init P) atTop
      (𝓝 (exitLocationVar (loadedDiePMF n w hw_nonneg hw_sum) init P)) := by
  have hm2 : Tendsto (fun r ↦ truncCondLocationMoment n w init P r 2) atTop
      (𝓝 (moment (fun ω ↦ (exitLocation P ω : ℝ)) 2
        (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init))) :=
    tendsto_truncCondLocationMoment n w hw_nonneg hw_sum init P 2 hae (by simpa using hL2)
  have hm1 := tendsto_truncCondLocation_exitMeanLocation n w hw_nonneg hw_sum init P hae
    (hL2.integrable one_le_two)
  have hlim : Tendsto
      (fun r ↦ truncCondLocationMoment n w init P r 2 - truncCondLocation n w init P r ^ 2) atTop
      (𝓝 (moment (fun ω ↦ (exitLocation P ω : ℝ)) 2
          (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) -
        exitMeanLocation (loadedDiePMF n w hw_nonneg hw_sum) init P ^ 2)) :=
    hm2.sub (hm1.pow 2)
  have heq : moment (fun ω ↦ (exitLocation P ω : ℝ)) 2
        (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) -
      exitMeanLocation (loadedDiePMF n w hw_nonneg hw_sum) init P ^ 2 =
      exitLocationVar (loadedDiePMF n w hw_nonneg hw_sum) init P := by
    rw [exitLocationVar_def, variance_eq_sub hL2, moment_def, exitMeanLocation_def]
  rw [heq] at hlim
  exact hlim.congr fun r ↦ (truncCondLocationVar_eq_moment_sub_sq n w init P r).symm

/-- Convergence of conditional covariance `truncCondCov → exitCov`. -/
theorem tendsto_truncCondCov (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hT2 : MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) 2
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init))
    (hL2 : MemLp (fun ω ↦ (exitLocation P ω : ℝ)) 2
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) :
    Tendsto (truncCondCov n w init P) atTop
      (𝓝 (exitCov (loadedDiePMF n w hw_nonneg hw_sum) init P)) := by
  have hmix := tendsto_truncCondMixedMoment n w hw_nonneg hw_sum init P hae hT2 hL2
  have hT := tendsto_truncCondDuration_exitMeanDuration n w hw_nonneg hw_sum init P hae
    (hT2.integrable one_le_two)
  have hL := tendsto_truncCondLocation_exitMeanLocation n w hw_nonneg hw_sum init P hae
    (hL2.integrable one_le_two)
  have hlim : Tendsto
      (fun r ↦ truncCondMixedMoment n w init P r -
        truncCondDuration n w init P r * truncCondLocation n w init P r) atTop
      (𝓝 ((∫ ω, (exitRoundVal P ω : ℝ) * (exitLocation P ω : ℝ)
          ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) -
        exitMeanDuration (loadedDiePMF n w hw_nonneg hw_sum) init P *
          exitMeanLocation (loadedDiePMF n w hw_nonneg hw_sum) init P)) :=
    hmix.sub (hT.mul hL)
  have heq : (∫ ω, (exitRoundVal P ω : ℝ) * (exitLocation P ω : ℝ)
        ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) -
      exitMeanDuration (loadedDiePMF n w hw_nonneg hw_sum) init P *
        exitMeanLocation (loadedDiePMF n w hw_nonneg hw_sum) init P =
      exitCov (loadedDiePMF n w hw_nonneg hw_sum) init P := by
    rw [exitCov_def, covariance_eq_sub hT2 hL2, exitMeanDuration_def, exitMeanLocation_def]
    rfl
  rw [heq] at hlim
  exact hlim.congr fun r ↦ (truncCondCov_def n w init P r).symm

/-- Convergence of conditional third central moment of duration to `centralMoment ... 3`. -/
theorem tendsto_truncCondDurationCentralThree (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hT3 : MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) 3
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) :
    Tendsto (truncCondDurationCentralThree n w init P) atTop
      (𝓝 (centralMoment (fun ω ↦ (exitRoundVal P ω : ℝ)) 3
        (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init))) := by
  have hT2 : MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) 2
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) :=
    hT3.mono_exponent (by norm_num)
  have hm3 := tendsto_truncCondDurationMoment n w hw_nonneg hw_sum init P 3 hae (by simpa using hT3)
  have hm2 := tendsto_truncCondDurationMoment n w hw_nonneg hw_sum init P 2 hae (by simpa using hT2)
  have hm1 := tendsto_truncCondDuration_exitMeanDuration n w hw_nonneg hw_sum init P hae
    (hT2.integrable one_le_two)
  have hlim : Tendsto
      (fun r ↦ truncCondDurationMoment n w init P r 3 -
        3 * truncCondDuration n w init P r * truncCondDurationMoment n w init P r 2 +
        2 * truncCondDuration n w init P r ^ 3) atTop
      (𝓝 (moment (fun ω ↦ (exitRoundVal P ω : ℝ)) 3
          (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) -
        3 * exitMeanDuration (loadedDiePMF n w hw_nonneg hw_sum) init P *
          moment (fun ω ↦ (exitRoundVal P ω : ℝ)) 2
            (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) +
        2 * exitMeanDuration (loadedDiePMF n w hw_nonneg hw_sum) init P ^ 3)) :=
    (hm3.sub ((hm1.const_mul 3).mul hm2)).add ((hm1.pow 3).const_mul 2)
  rw [centralMoment_three_eq hT3, moment_one, ← exitMeanDuration_def]
  exact hlim.congr fun r ↦ (truncCondDurationCentralThree_def n w init P r).symm

/-- Convergence of conditional fourth central moment of duration to `centralMoment ... 4`. -/
theorem tendsto_truncCondDurationCentralFour (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hT4 : MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) 4
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) :
    Tendsto (truncCondDurationCentralFour n w init P) atTop
      (𝓝 (centralMoment (fun ω ↦ (exitRoundVal P ω : ℝ)) 4
        (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init))) := by
  have hT3 : MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) 3
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) :=
    hT4.mono_exponent (by norm_num)
  have hT2 : MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) 2
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) :=
    hT4.mono_exponent (by norm_num)
  have hm4 := tendsto_truncCondDurationMoment n w hw_nonneg hw_sum init P 4 hae (by simpa using hT4)
  have hm3 := tendsto_truncCondDurationMoment n w hw_nonneg hw_sum init P 3 hae (by simpa using hT3)
  have hm2 := tendsto_truncCondDurationMoment n w hw_nonneg hw_sum init P 2 hae (by simpa using hT2)
  have hm1 := tendsto_truncCondDuration_exitMeanDuration n w hw_nonneg hw_sum init P hae
    (hT2.integrable one_le_two)
  have hlim : Tendsto
      (fun r ↦ truncCondDurationMoment n w init P r 4 -
        4 * truncCondDuration n w init P r * truncCondDurationMoment n w init P r 3 +
        6 * truncCondDuration n w init P r ^ 2 * truncCondDurationMoment n w init P r 2 -
        3 * truncCondDuration n w init P r ^ 4) atTop
      (𝓝 (moment (fun ω ↦ (exitRoundVal P ω : ℝ)) 4
          (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) -
        4 * exitMeanDuration (loadedDiePMF n w hw_nonneg hw_sum) init P *
          moment (fun ω ↦ (exitRoundVal P ω : ℝ)) 3
            (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) +
        6 * exitMeanDuration (loadedDiePMF n w hw_nonneg hw_sum) init P ^ 2 *
          moment (fun ω ↦ (exitRoundVal P ω : ℝ)) 2
            (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) -
        3 * exitMeanDuration (loadedDiePMF n w hw_nonneg hw_sum) init P ^ 4)) :=
    ((hm4.sub ((hm1.const_mul 4).mul hm3)).add
      (((hm1.pow 2).const_mul 6).mul hm2)).sub ((hm1.pow 4).const_mul 3)
  rw [centralMoment_four_eq hT4, moment_one, ← exitMeanDuration_def]
  exact hlim.congr fun r ↦ (truncCondDurationCentralFour_def n w init P r).symm

/-- Convergence of conditional third central moment of location to `centralMoment ... 3`. -/
theorem tendsto_truncCondLocationCentralThree (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hL3 : MemLp (fun ω ↦ (exitLocation P ω : ℝ)) 3
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) :
    Tendsto (truncCondLocationCentralThree n w init P) atTop
      (𝓝 (centralMoment (fun ω ↦ (exitLocation P ω : ℝ)) 3
        (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init))) := by
  have hL2 : MemLp (fun ω ↦ (exitLocation P ω : ℝ)) 2
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) :=
    hL3.mono_exponent (by norm_num)
  have hm3 := tendsto_truncCondLocationMoment n w hw_nonneg hw_sum init P 3 hae (by simpa using hL3)
  have hm2 := tendsto_truncCondLocationMoment n w hw_nonneg hw_sum init P 2 hae (by simpa using hL2)
  have hm1 := tendsto_truncCondLocation_exitMeanLocation n w hw_nonneg hw_sum init P hae
    (hL2.integrable one_le_two)
  have hlim : Tendsto
      (fun r ↦ truncCondLocationMoment n w init P r 3 -
        3 * truncCondLocation n w init P r * truncCondLocationMoment n w init P r 2 +
        2 * truncCondLocation n w init P r ^ 3) atTop
      (𝓝 (moment (fun ω ↦ (exitLocation P ω : ℝ)) 3
          (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) -
        3 * exitMeanLocation (loadedDiePMF n w hw_nonneg hw_sum) init P *
          moment (fun ω ↦ (exitLocation P ω : ℝ)) 2
            (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) +
        2 * exitMeanLocation (loadedDiePMF n w hw_nonneg hw_sum) init P ^ 3)) :=
    (hm3.sub ((hm1.const_mul 3).mul hm2)).add ((hm1.pow 3).const_mul 2)
  rw [centralMoment_three_eq hL3, moment_one, ← exitMeanLocation_def]
  exact hlim.congr fun r ↦ (truncCondLocationCentralThree_def n w init P r).symm

/-- Convergence of conditional fourth central moment of location to `centralMoment ... 4`. -/
theorem tendsto_truncCondLocationCentralFour (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hL4 : MemLp (fun ω ↦ (exitLocation P ω : ℝ)) 4
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) :
    Tendsto (truncCondLocationCentralFour n w init P) atTop
      (𝓝 (centralMoment (fun ω ↦ (exitLocation P ω : ℝ)) 4
        (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init))) := by
  have hL3 : MemLp (fun ω ↦ (exitLocation P ω : ℝ)) 3
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) :=
    hL4.mono_exponent (by norm_num)
  have hL2 : MemLp (fun ω ↦ (exitLocation P ω : ℝ)) 2
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) :=
    hL4.mono_exponent (by norm_num)
  have hm4 := tendsto_truncCondLocationMoment n w hw_nonneg hw_sum init P 4 hae (by simpa using hL4)
  have hm3 := tendsto_truncCondLocationMoment n w hw_nonneg hw_sum init P 3 hae (by simpa using hL3)
  have hm2 := tendsto_truncCondLocationMoment n w hw_nonneg hw_sum init P 2 hae (by simpa using hL2)
  have hm1 := tendsto_truncCondLocation_exitMeanLocation n w hw_nonneg hw_sum init P hae
    (hL2.integrable one_le_two)
  have hlim : Tendsto
      (fun r ↦ truncCondLocationMoment n w init P r 4 -
        4 * truncCondLocation n w init P r * truncCondLocationMoment n w init P r 3 +
        6 * truncCondLocation n w init P r ^ 2 * truncCondLocationMoment n w init P r 2 -
        3 * truncCondLocation n w init P r ^ 4) atTop
      (𝓝 (moment (fun ω ↦ (exitLocation P ω : ℝ)) 4
          (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) -
        4 * exitMeanLocation (loadedDiePMF n w hw_nonneg hw_sum) init P *
          moment (fun ω ↦ (exitLocation P ω : ℝ)) 3
            (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) +
        6 * exitMeanLocation (loadedDiePMF n w hw_nonneg hw_sum) init P ^ 2 *
          moment (fun ω ↦ (exitLocation P ω : ℝ)) 2
            (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) -
        3 * exitMeanLocation (loadedDiePMF n w hw_nonneg hw_sum) init P ^ 4)) :=
    ((hm4.sub ((hm1.const_mul 4).mul hm3)).add
      (((hm1.pow 2).const_mul 6).mul hm2)).sub ((hm1.pow 4).const_mul 3)
  rw [centralMoment_four_eq hL4, moment_one, ← exitMeanLocation_def]
  exact hlim.congr fun r ↦ (truncCondLocationCentralFour_def n w init P r).symm

/-- Convergence of conditional duration skewness `truncCondDurationSkewness → exitDurationSkewness`
whenever `0 < exitDurationVar`. -/
theorem tendsto_truncCondDurationSkewness (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hT3 : MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) 3
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init))
    (hv : 0 < exitDurationVar (loadedDiePMF n w hw_nonneg hw_sum) init P) :
    Tendsto (truncCondDurationSkewness n w init P) atTop
      (𝓝 (exitDurationSkewness (loadedDiePMF n w hw_nonneg hw_sum) init P)) := by
  rw [exitDurationSkewness_def, standardizedSkewness_def, ← exitDurationVar_def]
  have hT2 : MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) 2
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) :=
    hT3.mono_exponent (by norm_num)
  have hc3 := tendsto_truncCondDurationCentralThree n w hw_nonneg hw_sum init P hae hT3
  have hvar := tendsto_truncCondDurationVar n w hw_nonneg hw_sum init P hae hT2
  exact (hc3.div (hvar.sqrt.pow 3) (pow_ne_zero 3 (Real.sqrt_pos.mpr hv).ne')).congr
    fun r ↦ (truncCondDurationSkewness_def n w init P r).symm

/-- Convergence of conditional duration kurtosis `truncCondDurationKurtosis → exitDurationKurtosis`
whenever `0 < exitDurationVar`. -/
theorem tendsto_truncCondDurationKurtosis (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hT4 : MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) 4
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init))
    (hv : 0 < exitDurationVar (loadedDiePMF n w hw_nonneg hw_sum) init P) :
    Tendsto (truncCondDurationKurtosis n w init P) atTop
      (𝓝 (exitDurationKurtosis (loadedDiePMF n w hw_nonneg hw_sum) init P)) := by
  rw [exitDurationKurtosis_def, pearsonKurtosis_def, ← exitDurationVar_def]
  have hT2 : MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) 2
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) :=
    hT4.mono_exponent (by norm_num)
  have hc4 := tendsto_truncCondDurationCentralFour n w hw_nonneg hw_sum init P hae hT4
  have hvar := tendsto_truncCondDurationVar n w hw_nonneg hw_sum init P hae hT2
  exact (hc4.div (hvar.pow 2) (pow_ne_zero 2 hv.ne')).congr
    fun r ↦ (truncCondDurationKurtosis_def n w init P r).symm

/-- Convergence of conditional location skewness `truncCondLocationSkewness → exitLocationSkewness`
whenever `0 < exitLocationVar`. -/
theorem tendsto_truncCondLocationSkewness (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hL3 : MemLp (fun ω ↦ (exitLocation P ω : ℝ)) 3
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init))
    (hv : 0 < exitLocationVar (loadedDiePMF n w hw_nonneg hw_sum) init P) :
    Tendsto (truncCondLocationSkewness n w init P) atTop
      (𝓝 (exitLocationSkewness (loadedDiePMF n w hw_nonneg hw_sum) init P)) := by
  rw [exitLocationSkewness_def, standardizedSkewness_def, ← exitLocationVar_def]
  have hL2 : MemLp (fun ω ↦ (exitLocation P ω : ℝ)) 2
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) :=
    hL3.mono_exponent (by norm_num)
  have hc3 := tendsto_truncCondLocationCentralThree n w hw_nonneg hw_sum init P hae hL3
  have hvar := tendsto_truncCondLocationVar n w hw_nonneg hw_sum init P hae hL2
  exact (hc3.div (hvar.sqrt.pow 3) (pow_ne_zero 3 (Real.sqrt_pos.mpr hv).ne')).congr
    fun r ↦ (truncCondLocationSkewness_def n w init P r).symm

/-- Convergence of conditional location kurtosis `truncCondLocationKurtosis → exitLocationKurtosis`
whenever `0 < exitLocationVar`. -/
theorem tendsto_truncCondLocationKurtosis (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hL4 : MemLp (fun ω ↦ (exitLocation P ω : ℝ)) 4
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init))
    (hv : 0 < exitLocationVar (loadedDiePMF n w hw_nonneg hw_sum) init P) :
    Tendsto (truncCondLocationKurtosis n w init P) atTop
      (𝓝 (exitLocationKurtosis (loadedDiePMF n w hw_nonneg hw_sum) init P)) := by
  rw [exitLocationKurtosis_def, pearsonKurtosis_def, ← exitLocationVar_def]
  have hL2 : MemLp (fun ω ↦ (exitLocation P ω : ℝ)) 2
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init) :=
    hL4.mono_exponent (by norm_num)
  have hc4 := tendsto_truncCondLocationCentralFour n w hw_nonneg hw_sum init P hae hL4
  have hvar := tendsto_truncCondLocationVar n w hw_nonneg hw_sum init P hae hL2
  exact (hc4.div (hvar.pow 2) (pow_ne_zero 2 hv.ne')).congr
    fun r ↦ (truncCondLocationKurtosis_def n w init P r).symm

/-- **Convergence of conditional correlation (`truncCondCorr → exitCorr`).**
Whenever both `exitDurationVar` and `exitLocationVar` are strictly positive, `truncCondCorr`
converges to `exitCorr` as `r → ∞`. -/
theorem tendsto_truncCondCorr (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hT2 : MemLp (fun ω ↦ (exitRoundVal P ω : ℝ)) 2
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init))
    (hL2 : MemLp (fun ω ↦ (exitLocation P ω : ℝ)) 2
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init))
    (hvT : 0 < exitDurationVar (loadedDiePMF n w hw_nonneg hw_sum) init P)
    (hvL : 0 < exitLocationVar (loadedDiePMF n w hw_nonneg hw_sum) init P) :
    Tendsto (truncCondCorr n w init P) atTop
      (𝓝 (exitCorr (loadedDiePMF n w hw_nonneg hw_sum) init P)) := by
  rw [exitCorr_def, pearsonCorr_def, ← exitCov_def, ← exitDurationVar_def, ← exitLocationVar_def]
  have hcov := tendsto_truncCondCov n w hw_nonneg hw_sum init P hae hT2 hL2
  have hVT := tendsto_truncCondDurationVar n w hw_nonneg hw_sum init P hae hT2
  have hVL := tendsto_truncCondLocationVar n w hw_nonneg hw_sum init P hae hL2
  exact (hcov.div (hVT.sqrt.mul hVL.sqrt)
    (mul_ne_zero (Real.sqrt_pos.mpr hvT).ne' (Real.sqrt_pos.mpr hvL).ne')).congr
    fun r ↦ (truncCondCorr_def n w init P r).symm

end ConditionalMomentsConvergence

section WaldIdentities

/-- Single-roll expectation `∫ i, (i : ℝ) ∂w.toMeasure` of a die `w : PMF ℕ`. -/
def dieMean (w : PMF ℕ) : ℝ :=
  ∫ i : ℕ, (i : ℝ) ∂w.toMeasure

/-- Defining equation of `dieMean`. -/
theorem dieMean_def (w : PMF ℕ) : dieMean w = ∫ i : ℕ, (i : ℝ) ∂w.toMeasure := rfl

/-- Single-roll variance `Var[fun i : ℕ ↦ (i : ℝ); w.toMeasure]` of a die `w : PMF ℕ`. -/
def dieVariance (w : PMF ℕ) : ℝ :=
  Var[fun i : ℕ ↦ (i : ℝ); w.toMeasure]

/-- Defining equation of `dieVariance`. -/
theorem dieVariance_def (w : PMF ℕ) :
    dieVariance w = Var[fun i : ℕ ↦ (i : ℝ); w.toMeasure] := rfl

private lemma ae_le_toMeasure_of_le {w : PMF ℕ} {n : ℕ} (hw_le : ∀ i, w i ≠ 0 → i ≤ n) :
    ∀ᵐ i ∂w.toMeasure, i ≤ n := by
  rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff w (Set.to_countable _).measurableSet,
    Set.disjoint_left]
  intro i hi
  rw [PMF.mem_support_iff] at hi
  simp only [Set.mem_ofPred_eq, not_not]
  exact hw_le i hi

private lemma memLp_cast_toMeasure {w : PMF ℕ} {n : ℕ} (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (p : ℝ≥0∞) :
    MemLp (fun i : ℕ ↦ (i : ℝ)) p w.toMeasure := by
  refine memLp_of_bounded (a := 0) (b := n) ?_ (measurable_from_top.aestronglyMeasurable) p
  filter_upwards [ae_le_toMeasure_of_le hw_le] with i hi
  exact ⟨Nat.cast_nonneg i, by exact_mod_cast hi⟩

/-- For any bounded-support `w : PMF ℕ`, `dieMean w = ∑' i, (w i).toReal * (i : ℝ)`. -/
theorem dieMean_eq_tsum {w : PMF ℕ} {n : ℕ} (hw_le : ∀ i, w i ≠ 0 → i ≤ n) :
    dieMean w = ∑' i : ℕ, (w i).toReal * (i : ℝ) := by
  rw [dieMean_def, PMF.integral_eq_tsum _ _ (memLp_cast_toMeasure hw_le 1 |>.integrable le_rfl)]
  exact tsum_congr fun i ↦ by rw [smul_eq_mul]

/-- `dieMean` of `loadedDiePMF n w` equals `∑ i ∈ Finset.Icc 1 n, w i * i`. -/
theorem dieMean_loadedDiePMF (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1) :
    dieMean (loadedDiePMF n w hw_nonneg hw_sum) = ∑ i ∈ Finset.Icc 1 n, w i * (i : ℝ) := by
  have hle : ∀ i, loadedDiePMF n w hw_nonneg hw_sum i ≠ 0 → i ≤ n := by
    intro i hi; by_contra hgt
    rw [loadedDiePMF_apply, ite_eq_right (by omega)] at hi; exact hi rfl
  rw [dieMean_eq_tsum hle, loadedDiePMF_mean_eq]

/-- `dieMean` of `fairDiePMF n hn` equals `(n + 1) / 2`. -/
theorem dieMean_fairDiePMF (n : ℕ) (hn : 1 ≤ n) :
    dieMean (fairDiePMF n hn) = (n + 1 : ℝ) / 2 := by
  have hle : ∀ i, fairDiePMF n hn i ≠ 0 → i ≤ n := by
    intro i hi; by_contra hgt
    rw [fairDiePMF_apply, ite_eq_right (by omega)] at hi; exact hi rfl
  rw [dieMean_eq_tsum hle, fairDiePMF_mean_eq]

/-- `dieMean` of `standardDiePMF` equals `7 / 2`. -/
theorem dieMean_standardDiePMF : dieMean standardDiePMF = 7 / 2 := by
  rw [standardDiePMF_def, dieMean_fairDiePMF]
  norm_num

/-- `dieVariance` of a loaded die equals `(∑ i ∈ Icc 1 n, w i * i^2) - (dieMean ...)^2`. -/
theorem dieVariance_loadedDiePMF (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1) :
    dieVariance (loadedDiePMF n w hw_nonneg hw_sum) =
      (∑ i ∈ Finset.Icc 1 n, w i * (i : ℝ) ^ 2) -
        dieMean (loadedDiePMF n w hw_nonneg hw_sum) ^ 2 := by
  let μ := (loadedDiePMF n w hw_nonneg hw_sum).toMeasure
  have hle : ∀ i, loadedDiePMF n w hw_nonneg hw_sum i ≠ 0 → i ≤ n := by
    intro i hi; by_contra hgt
    rw [loadedDiePMF_apply, ite_eq_right (by omega)] at hi; exact hi rfl
  have hL2 := memLp_cast_toMeasure hle 2
  rw [dieVariance_def, variance_eq_sub hL2, ← dieMean_def]
  congr 1
  have hsq_int : Integrable (fun i : ℕ ↦ (i : ℝ) ^ 2) μ :=
    (integrable_pow_of_memLp_max (by simpa using hL2)).2 2 le_rfl
  change ∫ i : ℕ, (i : ℝ) ^ 2 ∂μ = _
  rw [PMF.integral_eq_tsum _ _ hsq_int, tsum_eq_sum (s := Finset.Icc 1 n)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [smul_eq_mul, loadedDiePMF_toReal_apply, ite_eq_left (Finset.mem_Icc.mp hi)]
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [smul_eq_mul, loadedDiePMF_toReal_apply, ite_eq_right hi, zero_mul]

/-- Exact single-roll variance of a fair `n`-sided die: `((n : ℝ) ^ 2 - 1) / 12`. -/
theorem dieVariance_fairDiePMF (n : ℕ) (hn : 1 ≤ n) :
    dieVariance (fairDiePMF n hn) = ((n : ℝ) ^ 2 - 1) / 12 := by
  have hsum_sq_nat : ∀ m : ℕ, 1 ≤ m → 6 * ∑ i ∈ Finset.Icc 1 m, i ^ 2 =
      m * (m + 1) * (2 * m + 1) := by
    intro m hm
    induction m with
    | zero => simp at hm
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k' =>
        rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih (by omega)]
        ring
  have hmean := dieMean_fairDiePMF n hn
  rw [fairDiePMF_def, dieVariance_loadedDiePMF, ← fairDiePMF_def n hn, hmean, ← Finset.mul_sum]
  have hsum_sq_real : (∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 2) =
      (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
    have hcast : ((6 * ∑ i ∈ Finset.Icc 1 n, i ^ 2 : ℕ) : ℝ) =
        ((n * (n + 1) * (2 * n + 1) : ℕ) : ℝ) := congrArg Nat.cast (hsum_sq_nat n hn)
    push_cast at hcast
    linarith
  rw [hsum_sq_real]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

/-- Exact single-roll variance of the standard fair six-sided die: `35 / 12`. -/
theorem dieVariance_standardDiePMF : dieVariance standardDiePMF = 35 / 12 := by
  rw [standardDiePMF_def, dieVariance_fairDiePMF 6 (by decide)]
  norm_num

private lemma isStoppingTime_hittingRound_partialSum {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (U : ℕ → Ω → ℕ)
    (hXU : ∀ k ω, X k ω = (U k ω : ℝ))
    (init : ℕ) (P : ℕ → Prop) :
    IsStoppingTime (prefixFiltration X hX)
      (fun ω ↦ hittingRound P (fun m ↦ init + ∑ j ∈ Finset.range m, U j ω)) := by
  intro m
  cases m with
  | zero =>
    change MeasurableSet[prefixFiltration X hX 0]
      {ω : Ω | hittingRound P (fun j ↦ init + ∑ i ∈ Finset.range j, U i ω) ≤
        ((0 : ℕ) : WithTop ℕ)}
    have hempty : {ω : Ω | hittingRound P (fun j ↦ init + ∑ i ∈ Finset.range j, U i ω) ≤
        ((0 : ℕ) : WithTop ℕ)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (by decide : ((0 : ℕ) : WithTop ℕ) < 1) (one_le_hittingRound P _)
    rw [hempty]
    exact @MeasurableSet.empty _ (prefixFiltration X hX 0)
  | succ m =>
    change MeasurableSet[prefixFiltration X hX (m + 1)]
      {ω : Ω | hittingRound P (fun j ↦ init + ∑ i ∈ Finset.range j, U i ω) ≤
        ((m + 1 : ℕ) : WithTop ℕ)}
    have hset : {ω : Ω |
        hittingRound P (fun j ↦ init + ∑ i ∈ Finset.range j, U i ω) ≤ ((m + 1 : ℕ) : WithTop ℕ)} =
        ⋃ j ∈ Finset.Icc 1 (m + 1),
          (fun ω ↦ init + ∑ i ∈ Finset.range j, U i ω) ⁻¹' {y | P y} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hittingRound_le_iff, Set.mem_Icc, Set.mem_iUnion,
        Finset.mem_Icc, Set.mem_preimage, exists_prop]
    rw [hset]
    refine MeasurableSet.biUnion (Finset.Icc 1 (m + 1)).countable_toSet fun j hj ↦ ?_
    have hj_le : j ≤ m + 1 := (Finset.mem_Icc.mp hj).2
    have hU_meas_lt : ∀ i < j, Measurable[prefixFiltration X hX (m + 1)] (U i) := by
      intro i hi
      have hXi : Measurable[prefixFiltration X hX (m + 1)] (X i) :=
        measurable_prefixFiltration_of_lt X hX (lt_of_lt_of_le hi hj_le)
      intro s _
      have hpre : U i ⁻¹' s = X i ⁻¹' ((Nat.cast '' s : Set ℝ)) := by
        ext ω
        simp [hXU i ω]
      rw [hpre]
      exact hXi ((s.to_countable.image Nat.cast).measurableSet)
    have hsum_meas : Measurable[prefixFiltration X hX (m + 1)]
        (fun ω ↦ init + ∑ i ∈ Finset.range j, U i ω) := by
      refine measurable_const.add ?_
      have hind : ∀ r ≤ j, Measurable[prefixFiltration X hX (m + 1)]
          (fun ω ↦ ∑ i ∈ Finset.range r, U i ω) := by
        intro r hr
        induction r with
        | zero => simp [measurable_const]
        | succ r ih =>
          simp_rw [Finset.sum_range_succ]
          exact (ih (Nat.le_of_succ_le hr)).add (hU_meas_lt r hr)
      exact hind j le_rfl
    exact hsum_meas (Set.to_countable {y | P y}).measurableSet

/-- **Wald's First Identity for Dice Hitting Games (`L_∞ = init + dieMean w * M_∞`).**
For any bounded-support die `w : PMF ℕ` and any target predicate `P` such that
`hittingRound P < ⊤` almost surely and `exitRoundVal P` is integrable, the unconditional expected
exiting location satisfies
`exitMeanLocation w init P = init + dieMean w * exitMeanDuration w init P`. -/
theorem exitMeanLocation_eq_add_dieMean_mul_exitMeanDuration {w : PMF ℕ} {n : ℕ}
    (hw_le : ∀ i, w i ≠ 0 → i ≤ n) (init : ℕ) (P : ℕ → Prop)
    (hae : ∀ᵐ ω ∂diceWalkLaw w init, hittingRound P ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ (exitRoundVal P ω : ℝ)) (diceWalkLaw w init)) :
    exitMeanLocation w init P = (init : ℝ) + dieMean w * exitMeanDuration w init P := by
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ w.toMeasure)
  let U : ℕ → (ℕ → ℕ) → ℕ := fun k ω ↦ ω k
  have hU : ∀ k, Measurable (U k) := measurable_pi_apply
  let X : ℕ → (ℕ → ℕ) → ℝ := fun k ω ↦ (U k ω : ℝ)
  have hX : ∀ k, Measurable (X k) := fun k ↦ measurable_from_top.comp (hU k)
  have hindep_U : iIndepFun U P₀ := iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hindep_X : iIndepFun X P₀ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ w.toMeasure)
      (X := fun _ (m : ℕ) ↦ (m : ℝ)) (fun _ ↦ measurable_from_top)
  have hlaw_U : ∀ k, HasLaw (U k) w.toMeasure P₀ := fun k ↦
    ⟨(hU k).aemeasurable, Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ w.toMeasure) k⟩
  have hident_X : ∀ k, IdentDistrib (X k) (X 0) P₀ P₀ := fun k ↦ by
    have hcomp_k : X k = Nat.cast ∘ U k := rfl
    have hcomp_0 : X 0 = Nat.cast ∘ U 0 := rfl
    refine ⟨(hX k).aemeasurable, (hX 0).aemeasurable, ?_⟩
    rw [hcomp_k, hcomp_0, ← Measure.map_map measurable_from_top (hU k),
      ← Measure.map_map measurable_from_top (hU 0), (hlaw_U k).map_eq, (hlaw_U 0).map_eq]
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) := fun ω m ↦ init + ∑ j ∈ Finset.range m, U j ω
  have hΦ_meas : Measurable Φ := by
    rw [measurable_pi_iff]
    intro m
    exact measurable_const.add (Finset.measurable_sum (Finset.range m) fun j _ ↦ hU j)
  have hΦ_law : HasLaw Φ (diceWalkLaw w init) P₀ :=
    hasLaw_partialSums_diceWalkLaw hU hindep_U hlaw_U init
  let τ : (ℕ → ℕ) → WithTop ℕ := fun ω ↦ hittingRound P (Φ ω)
  have hτ_stop : IsStoppingTime (prefixFiltration X hX) τ :=
    isStoppingTime_hittingRound_partialSum hX U (fun _ _ ↦ rfl) init P
  have hae_P₀ : ∀ᵐ ω ∂P₀, τ ω ≠ ⊤ := by
    have hm : MeasurableSet {ω : ℕ → ℕ | hittingRound P ω = ⊤} := by
      have hc : {ω : ℕ → ℕ | hittingRound P ω = ⊤} =
          ⋂ k : ℕ, {ω : ℕ → ℕ | (k : WithTop ℕ) < hittingRound P ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h k ↦ h ▸ WithTop.coe_lt_top k,
          fun h ↦ WithTop.eq_top_iff_forall_gt.mpr h⟩
      rw [hc]
      exact MeasurableSet.iInter (measurableSet_lt_hittingRound P)
    rw [ae_iff]
    have hcompl : {a : ℕ → ℕ | ¬ τ a ≠ ⊤} = Φ ⁻¹' {ω | hittingRound P ω = ⊤} := by
      ext ω; simp [τ]
    rw [hcompl, ← Measure.map_apply hΦ_meas hm, hΦ_law.map_eq]
    have hc := ae_iff.mp hae
    simpa only [Set.compl_def, Set.mem_ofPred_eq, not_not] using hc
  have hX0_L2 : MemLp (X 0) 2 P₀ := by
    have hm := memLp_cast_toMeasure hw_le 2
    rw [← (hlaw_U 0).map_eq] at hm
    exact (memLp_map_measure_iff hm.aestronglyMeasurable (hU 0).aemeasurable).mp hm
  have hX0_int : Integrable (X 0) P₀ := hX0_L2.integrable one_le_two
  have hX0_mean : ∫ ω, X 0 ω ∂P₀ = dieMean w := by
    rw [dieMean_def, ← (hlaw_U 0).map_eq,
      integral_map (hU 0).aemeasurable measurable_from_top.aestronglyMeasurable]
  have hτ_lint : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ =
      ENNReal.ofReal (exitMeanDuration w init P) := by
    have hae_eq : (fun ω ↦ ENat.toENNReal (τ ω)) =ᵐ[P₀]
        fun ω ↦ ENNReal.ofReal ((exitRoundVal P (Φ ω) : ℝ)) := by
      filter_upwards [hae_P₀] with ω hfin
      rcases WithTop.ne_top_iff_exists.mp hfin with ⟨k, hk⟩
      have hex : exitRoundVal P (Φ ω) = k := exitRoundVal_eq_of_hittingRound_eq hk.symm
      rw [hex, ENNReal.ofReal_natCast]
      change ENat.toENNReal (τ ω) = (k : ℝ≥0∞)
      rw [← hk]
      rfl
    rw [lintegral_congr_ae hae_eq]
    have hint_P₀ : Integrable (fun ω ↦ (exitRoundVal P (Φ ω) : ℝ)) P₀ := by
      rw [← hΦ_law.map_eq] at hint
      exact (integrable_map_measure hint.aestronglyMeasurable hΦ_meas.aemeasurable).mp hint
    rw [← ofReal_integral_eq_lintegral_ofReal hint_P₀
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    congr 1
    have hmap := integral_map (μ := P₀) (φ := Φ)
      (f := fun ω : ℕ → ℕ ↦ (exitRoundVal P ω : ℝ)) hΦ_meas.aemeasurable
      (measurable_from_top.comp (measurable_exitRoundVal P)).aestronglyMeasurable
    rw [exitMeanDuration_def, ← hΦ_law.map_eq, hmap]
  have hτ_ne_top : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ≠ ⊤ := by
    rw [hτ_lint]
    exact ENNReal.ofReal_ne_top
  have hwald1 := integral_stoppedValue_partialSumProcess_of_iIndepFun
    hX hindep_X hident_X hX0_int hτ_stop hτ_ne_top
  have hdur_nn : 0 ≤ exitMeanDuration w init P :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  rw [hX0_mean, hτ_lint, ENNReal.toReal_ofReal hdur_nn] at hwald1
  have hstop_ae : ∀ᵐ ω ∂P₀,
      (exitLocation P (Φ ω) : ℝ) = (init : ℝ) + stoppedValue (partialSumProcess X) τ ω := by
    filter_upwards [hae_P₀] with ω hfin
    rcases WithTop.ne_top_iff_exists.mp hfin with ⟨k, hk⟩
    have hex_loc : exitLocation P (Φ ω) = Φ ω k := exitLocation_eq_of_hittingRound_eq hk.symm
    have hstop_val : stoppedValue (partialSumProcess X) τ ω = partialSumProcess X k ω := by
      dsimp only [stoppedValue]
      have hut : (τ ω).untopA = k := by rw [← hk]; rfl
      rw [hut]
    rw [hex_loc, hstop_val, partialSumProcess_def]
    dsimp only [Φ, X]
    push_cast
    rfl
  have hS_int : Integrable (stoppedValue (partialSumProcess X) τ) P₀ :=
    integrable_stoppedValue_partialSumProcess_of_iIndepFun
      hX hindep_X hident_X hX0_int hτ_stop hτ_ne_top
  have hloc_P₀ : ∫ ω, (exitLocation P (Φ ω) : ℝ) ∂P₀ =
      (init : ℝ) + ∫ ω, stoppedValue (partialSumProcess X) τ ω ∂P₀ := by
    rw [integral_congr_ae hstop_ae, integral_add (integrable_const _) hS_int, integral_const,
      probReal_univ, one_smul]
  have hloc_map : exitMeanLocation w init P = ∫ ω, (exitLocation P (Φ ω) : ℝ) ∂P₀ := by
    have hmap := integral_map (μ := P₀) (φ := Φ)
      (f := fun ω : ℕ → ℕ ↦ (exitLocation P ω : ℝ)) hΦ_meas.aemeasurable
      (measurable_from_top.comp (measurable_exitLocation P)).aestronglyMeasurable
    rw [exitMeanLocation_def, ← hΦ_law.map_eq, hmap]
  rw [hloc_map, hloc_P₀, hwald1]

/-- Specialization of Wald's First Identity to `loadedDiePMF`. -/
theorem loadedDie_exitMeanLocation_eq (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i) (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop)
    (hae : ∀ᵐ ω ∂diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init, hittingRound P ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ (exitRoundVal P ω : ℝ))
      (diceWalkLaw (loadedDiePMF n w hw_nonneg hw_sum) init)) :
    exitMeanLocation (loadedDiePMF n w hw_nonneg hw_sum) init P =
      (init : ℝ) + (∑ i ∈ Finset.Icc 1 n, w i * (i : ℝ)) *
        exitMeanDuration (loadedDiePMF n w hw_nonneg hw_sum) init P := by
  have hle : ∀ i, loadedDiePMF n w hw_nonneg hw_sum i ≠ 0 → i ≤ n := by
    intro i hi; by_contra hgt
    rw [loadedDiePMF_apply, ite_eq_right (by omega)] at hi; exact hi rfl
  rw [exitMeanLocation_eq_add_dieMean_mul_exitMeanDuration hle init P hae hint,
    dieMean_loadedDiePMF]

/-- **Wald's Second Identity for Dice Hitting Games (`WaldMoment`).**
For any bounded-support die `w : PMF ℕ` and any target predicate `P` with `hittingRound P < ⊤` a.s.
and integrable `exitRoundVal P`, the centered stopped displacement satisfies
`∫ ((exitLocation P ω : ℝ) - init - dieMean w * exitRoundVal P ω) ^ 2 ∂diceWalkLaw w init =
  dieVariance w * exitMeanDuration w init P`. -/
theorem wald_second_identity_diceWalkLaw {w : PMF ℕ} {n : ℕ}
    (hw_le : ∀ i, w i ≠ 0 → i ≤ n) (init : ℕ) (P : ℕ → Prop)
    (hae : ∀ᵐ ω ∂diceWalkLaw w init, hittingRound P ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ (exitRoundVal P ω : ℝ)) (diceWalkLaw w init)) :
    ∫ ω, ((exitLocation P ω : ℝ) - (init : ℝ) - dieMean w * (exitRoundVal P ω : ℝ)) ^ 2
        ∂diceWalkLaw w init =
      dieVariance w * exitMeanDuration w init P := by
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ w.toMeasure)
  let U : ℕ → (ℕ → ℕ) → ℕ := fun k ω ↦ ω k
  have hU : ∀ k, Measurable (U k) := measurable_pi_apply
  let X : ℕ → (ℕ → ℕ) → ℝ := fun k ω ↦ (U k ω : ℝ)
  have hX : ∀ k, Measurable (X k) := fun k ↦ measurable_from_top.comp (hU k)
  have hindep_U : iIndepFun U P₀ := iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hindep_X : iIndepFun X P₀ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ w.toMeasure)
      (X := fun _ (m : ℕ) ↦ (m : ℝ)) (fun _ ↦ measurable_from_top)
  have hlaw_U : ∀ k, HasLaw (U k) w.toMeasure P₀ := fun k ↦
    ⟨(hU k).aemeasurable, Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ w.toMeasure) k⟩
  have hident_X : ∀ k, IdentDistrib (X k) (X 0) P₀ P₀ := fun k ↦ by
    have hcomp_k : X k = Nat.cast ∘ U k := rfl
    have hcomp_0 : X 0 = Nat.cast ∘ U 0 := rfl
    refine ⟨(hX k).aemeasurable, (hX 0).aemeasurable, ?_⟩
    rw [hcomp_k, hcomp_0, ← Measure.map_map measurable_from_top (hU k),
      ← Measure.map_map measurable_from_top (hU 0), (hlaw_U k).map_eq, (hlaw_U 0).map_eq]
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) := fun ω m ↦ init + ∑ j ∈ Finset.range m, U j ω
  have hΦ_meas : Measurable Φ := by
    rw [measurable_pi_iff]
    intro m
    exact measurable_const.add (Finset.measurable_sum (Finset.range m) fun j _ ↦ hU j)
  have hΦ_law : HasLaw Φ (diceWalkLaw w init) P₀ :=
    hasLaw_partialSums_diceWalkLaw hU hindep_U hlaw_U init
  let τ : (ℕ → ℕ) → WithTop ℕ := fun ω ↦ hittingRound P (Φ ω)
  have hτ_stop : IsStoppingTime (prefixFiltration X hX) τ :=
    isStoppingTime_hittingRound_partialSum hX U (fun _ _ ↦ rfl) init P
  have hae_P₀ : ∀ᵐ ω ∂P₀, τ ω ≠ ⊤ := by
    have hm : MeasurableSet {ω : ℕ → ℕ | hittingRound P ω = ⊤} := by
      have hc : {ω : ℕ → ℕ | hittingRound P ω = ⊤} =
          ⋂ k : ℕ, {ω : ℕ → ℕ | (k : WithTop ℕ) < hittingRound P ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h k ↦ h ▸ WithTop.coe_lt_top k,
          fun h ↦ WithTop.eq_top_iff_forall_gt.mpr h⟩
      rw [hc]
      exact MeasurableSet.iInter (measurableSet_lt_hittingRound P)
    rw [ae_iff]
    have hcompl : {a : ℕ → ℕ | ¬ τ a ≠ ⊤} = Φ ⁻¹' {ω | hittingRound P ω = ⊤} := by
      ext ω; simp [τ]
    rw [hcompl, ← Measure.map_apply hΦ_meas hm, hΦ_law.map_eq]
    have hc := ae_iff.mp hae
    simpa only [Set.compl_def, Set.mem_ofPred_eq, not_not] using hc
  have hX0_L2 : MemLp (X 0) 2 P₀ := by
    have hm := memLp_cast_toMeasure hw_le 2
    rw [← (hlaw_U 0).map_eq] at hm
    exact (memLp_map_measure_iff hm.aestronglyMeasurable (hU 0).aemeasurable).mp hm
  have hX0_mean : ∫ ω, X 0 ω ∂P₀ = dieMean w := by
    rw [dieMean_def, ← (hlaw_U 0).map_eq,
      integral_map (hU 0).aemeasurable measurable_from_top.aestronglyMeasurable]
  have hX0_var : variance (X 0) P₀ = dieVariance w := by
    rw [dieVariance_def, ← (hlaw_U 0).map_eq,
      variance_map measurable_from_top.aemeasurable (hU 0).aemeasurable]
    rfl
  have hτ_lint : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ =
      ENNReal.ofReal (exitMeanDuration w init P) := by
    have hae_eq : (fun ω ↦ ENat.toENNReal (τ ω)) =ᵐ[P₀]
        fun ω ↦ ENNReal.ofReal ((exitRoundVal P (Φ ω) : ℝ)) := by
      filter_upwards [hae_P₀] with ω hfin
      rcases WithTop.ne_top_iff_exists.mp hfin with ⟨k, hk⟩
      have hex : exitRoundVal P (Φ ω) = k := exitRoundVal_eq_of_hittingRound_eq hk.symm
      rw [hex, ENNReal.ofReal_natCast]
      change ENat.toENNReal (τ ω) = (k : ℝ≥0∞)
      rw [← hk]
      rfl
    rw [lintegral_congr_ae hae_eq]
    have hint_P₀ : Integrable (fun ω ↦ (exitRoundVal P (Φ ω) : ℝ)) P₀ := by
      rw [← hΦ_law.map_eq] at hint
      exact (integrable_map_measure hint.aestronglyMeasurable hΦ_meas.aemeasurable).mp hint
    rw [← ofReal_integral_eq_lintegral_ofReal hint_P₀
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    congr 1
    have hmap := integral_map (μ := P₀) (φ := Φ)
      (f := fun ω : ℕ → ℕ ↦ (exitRoundVal P ω : ℝ)) hΦ_meas.aemeasurable
      (measurable_from_top.comp (measurable_exitRoundVal P)).aestronglyMeasurable
    rw [exitMeanDuration_def, ← hΦ_law.map_eq, hmap]
  have hτ_ne_top : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ≠ ⊤ := by
    rw [hτ_lint]
    exact ENNReal.ofReal_ne_top
  have hwald2 := integral_stoppedValue_partialSumProcess_sub_mean_sq_of_iIndepFun
    hX hindep_X hident_X hX0_L2 hτ_stop hτ_ne_top
  have hdur_nn : 0 ≤ exitMeanDuration w init P :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  rw [hX0_mean, hX0_var, hτ_lint, ENNReal.toReal_ofReal hdur_nn] at hwald2
  let g : (ℕ → ℕ) → ℝ := fun ω ↦
    ((exitLocation P ω : ℝ) - (init : ℝ) - dieMean w * (exitRoundVal P ω : ℝ)) ^ 2
  have hg_meas : Measurable g := by
    dsimp only [g]
    have hmL : Measurable (fun ω ↦ (exitLocation P ω : ℝ)) :=
      measurable_from_top.comp (measurable_exitLocation P)
    have hmT : Measurable (fun ω ↦ (exitRoundVal P ω : ℝ)) :=
      measurable_from_top.comp (measurable_exitRoundVal P)
    exact ((hmL.sub measurable_const).sub (measurable_const.mul hmT)).pow_const 2
  change ∫ ω, g ω ∂diceWalkLaw w init = _
  have hmap_g := integral_map (μ := P₀) (φ := Φ) (f := g)
    hΦ_meas.aemeasurable hg_meas.aestronglyMeasurable
  rw [← hΦ_law.map_eq, hmap_g, ← hwald2]
  refine integral_congr_ae ?_
  filter_upwards [hae_P₀] with ω hfin
  rcases WithTop.ne_top_iff_exists.mp hfin with ⟨k, hk⟩
  have hex_loc : exitLocation P (Φ ω) = Φ ω k := exitLocation_eq_of_hittingRound_eq hk.symm
  have hex_dur : exitRoundVal P (Φ ω) = k := exitRoundVal_eq_of_hittingRound_eq hk.symm
  have hut : (τ ω).untopA = k := by rw [← hk]; rfl
  have hstop_val : stoppedValue (partialSumProcess X) τ ω = partialSumProcess X k ω := by
    dsimp only [stoppedValue]
    rw [hut]
  dsimp only [g, Φ, X] at hex_loc ⊢
  rw [hex_loc, hex_dur, hstop_val, hut, partialSumProcess_def]
  dsimp only [X]
  push_cast
  ring

end WaldIdentities

end

end Papers.arxiv_2302_00143
