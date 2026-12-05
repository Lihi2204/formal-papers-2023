module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hongjiang Lei, Jiacheng Jiang, Haosi Yang, Ki-Hong Park, Imran Shafique Ansari, Gaofeng Pan, and
Mohamed-Slim Alouini, "Trajectory and Power Design for Aerial CRNs with Colluding Eavesdroppers",
arXiv:2310.13931 (v1), https://arxiv.org/abs/2310.13931v1. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2310_13931.NetworkModel
public import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Papers.arxiv_2310_13931.ConvexityAndJensen

/-!
# Expectation and Worst-Case Interference Bounds

This module formalizes the stochastic expectation bounds and worst-case eavesdropping /
primary-interference inequalities from Section II of
`arXiv:2310.13931v1`.

## Main declarations

- `AerialCRN.trueCogSinr` and `AerialCRN.trueExpectedLegitRate`: legitimate CoMP MRC SINR and
  expected achievable rate for exact eavesdropper positions `wE`.
- `AerialCRN.cogSinr_le_trueCogSinr` and `AerialCRN.expectedLegitRate_le_true`: worst-case
  eavesdropper location ball bound for legitimate SINRs and expected rate.
- `AerialCRN.legitRateLower_le_expectedLegitRate` and
  `AerialCRN.legitRateLower_le_trueExpectedLegitRate`: Jensen lower bound `\label{rateS2}`
  `R_S^L(n) ≤ R_S(n)` for unit-mean exponential Rayleigh fading.
- `AerialCRN.eavesSinrWithInterference_le_eavesSinr` and
  `AerialCRN.eavesRateWithInterference_le_eavesRate`: worst-case inter-eavesdropper interference
  cancellation bound `\label{rateE}`.
- `AerialCRN.secrecyRate_eq_max_logb_div`: log-ratio representation `\label{RSEC1}` of the
  worst-case secrecy rate `[R_S^L(n) - R_E(n)]^+`.
- `AerialCRN.expectedPrimInterference_le_worstPrimInterference` and
  `AerialCRN.avg_expectedPrimInterference_le_threshold`: Jensen and location-uncertainty upper
  bound `\label{IR1}`–`\label{IRconstraint}` on expected primary-user interference.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace AerialCRN

/-- Instantaneous legitimate SINR at cognitive user `D_k` in slot `n` for exact eavesdropper
locations `wE` and Rayleigh fading realization `ξ`. -/
noncomputable def trueCogSinr {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (wE : Fin M → PlanarPoint) (ξ : Fin K → Fin M → ℝ) (k : Fin K) : ℝ :=
  (P.power n * losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k))) /
    (∑ m : Fin M,
      cfg.eavesPower * rayleighChannelGain cfg.refGain cfg.pathLossExp
        (dist (cfg.cogUserPos k) (wE m)) (ξ k m) + cfg.noisePower)

/-- Expected legitimate achievable rate under CoMP MRC for exact eavesdropper locations `wE`. -/
noncomputable def trueExpectedLegitRate {K M R N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (cfg : NetworkConfig K M R) (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (wE : Fin M → PlanarPoint) (μ : Measure Ω) (ξ : Fin K → Fin M → Ω → ℝ) : ℝ :=
  ∫ ω, Real.logb 2
    (1 + ∑ k : Fin K, trueCogSinr cfg P q n wE (fun k' m' ↦ ξ k' m' ω) k) ∂μ

theorem trueCogSinr_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (wE : Fin M → PlanarPoint) (ξ : Fin K → Fin M → ℝ) (k : Fin K) :
    trueCogSinr cfg P q n wE ξ k =
      (P.power n * losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k))) /
        (∑ m : Fin M,
          cfg.eavesPower * rayleighChannelGain cfg.refGain cfg.pathLossExp
            (dist (cfg.cogUserPos k) (wE m)) (ξ k m) + cfg.noisePower) := rfl

theorem trueExpectedLegitRate_def {K M R N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (cfg : NetworkConfig K M R) (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (wE : Fin M → PlanarPoint) (μ : Measure Ω) (ξ : Fin K → Fin M → Ω → ℝ) :
    trueExpectedLegitRate cfg P q n wE μ ξ =
      ∫ ω, Real.logb 2
        (1 + ∑ k : Fin K, trueCogSinr cfg P q n wE (fun k' m' ↦ ξ k' m' ω) k) ∂μ := rfl

private lemma cog_true_dist_pos {K M R : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (k : Fin K) (m : Fin M) {wE : PlanarPoint}
    (herr : dist (cfg.eavesEstPos m) wE ≤ cfg.eavesRadius m) :
    0 < dist (cfg.cogUserPos k) wE := by
  have hApos : 0 < worstCogEavesDist cfg k m := worstCogEavesDist_pos hcfg k m
  have hAle : worstCogEavesDist cfg k m ≤ dist (cfg.cogUserPos k) wE := by
    rw [worstCogEavesDist_eq_sub hcfg k m, cogEavesEstDist_def]
    exact dist_ge_sub_radius_of_le herr
  linarith

/-- Worst-case eavesdropper location uncertainty lower-bounds each cognitive user's
instantaneous SINR: `cogSinr cfg P q n ξ k ≤ trueCogSinr cfg P q n wE ξ k`. -/
theorem cogSinr_le_trueCogSinr {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    {wE : Fin M → PlanarPoint} (herr : ∀ m, dist (cfg.eavesEstPos m) (wE m) ≤ cfg.eavesRadius m)
    {ξ : Fin K → Fin M → ℝ} (hξ : ∀ k m, 0 ≤ ξ k m) (hP : 0 ≤ P.power n) (k : Fin K) :
    cogSinr cfg P q n ξ k ≤ trueCogSinr cfg P q n wE ξ k := by
  rw [cogSinr_def, trueCogSinr_def]
  have hnum : 0 ≤ P.power n *
      losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k)) :=
    mul_nonneg hP (losChannelGain_pos hcfg.refGain_pos hcfg.altitude_pos).le
  have htrue_sum : 0 ≤ ∑ m : Fin M,
      cfg.eavesPower * rayleighChannelGain cfg.refGain cfg.pathLossExp
        (dist (cfg.cogUserPos k) (wE m)) (ξ k m) := by
    refine sum_nonneg fun m _ ↦ ?_
    rw [rayleighChannelGain_def]
    have hdpos : 0 < dist (cfg.cogUserPos k) (wE m) := cog_true_dist_pos hcfg k m (herr m)
    exact mul_nonneg hcfg.eavesPower_nonneg
      (mul_nonneg (div_nonneg hcfg.refGain_pos.le (Real.rpow_nonneg hdpos.le _)) (hξ k m))
  have htrue_den : 0 < ∑ m : Fin M,
      cfg.eavesPower * rayleighChannelGain cfg.refGain cfg.pathLossExp
        (dist (cfg.cogUserPos k) (wE m)) (ξ k m) + cfg.noisePower := by
    linarith [hcfg.noisePower_pos]
  have hden_le : ∑ m : Fin M,
      cfg.eavesPower * rayleighChannelGain cfg.refGain cfg.pathLossExp
        (dist (cfg.cogUserPos k) (wE m)) (ξ k m) + cfg.noisePower ≤
      ∑ m : Fin M, cfg.eavesPower * worstCogEavesGain cfg k m (ξ k m) + cfg.noisePower := by
    refine add_le_add (sum_le_sum fun m _ ↦ ?_) le_rfl
    exact mul_le_mul_of_nonneg_left (cogEavesGain_le_worst hcfg k m (herr m) (hξ k m))
      hcfg.eavesPower_nonneg
  exact div_le_div_of_nonneg_left hnum htrue_den hden_le

private lemma ae_nonneg_matrix {K M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Fin K → Fin M → Ω → ℝ} (hξ : ∀ k m, HasLaw (ξ k m) (expMeasure 1) μ) :
    ∀ᵐ ω ∂μ, ∀ k m, 0 ≤ ξ k m ω := by
  have hpair : ∀ p : Fin K × Fin M, ∀ᵐ ω ∂μ, 0 ≤ ξ p.1 p.2 ω := fun p ↦
    (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hξ p.1 p.2)).mono fun ω hω ↦ hω.le
  rw [← ae_all_iff] at hpair
  exact hpair.mono fun ω hω k m ↦ hω (k, m)

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def logbLinearDivEval {K M : ℕ} (a : Fin K → ℝ) (b : Fin K → Fin M → ℝ)
    (σSq : ℝ) (v : Fin K × Fin M → ℝ) : ℝ :=
  Real.logb 2 (1 + ∑ k : Fin K, a k / (∑ m : Fin M, b k m * max (v (k, m)) 0 + σSq))

private lemma logbLinearDivEval_eq {K M : ℕ} (a : Fin K → ℝ) (b : Fin K → Fin M → ℝ)
    (σSq : ℝ) (v : Fin K × Fin M → ℝ) :
    logbLinearDivEval a b σSq v =
      Real.logb 2 (1 + ∑ k : Fin K, a k / (∑ m : Fin M, b k m * max (v (k, m)) 0 + σSq)) := rfl

private lemma continuous_and_integrable_logb_linear_div {K M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin K → Fin M → Ω → ℝ}
    (hξ : ∀ k m, HasLaw (ξ k m) (expMeasure 1) μ)
    {a : Fin K → ℝ} (ha : ∀ k, 0 ≤ a k)
    {b : Fin K → Fin M → ℝ} (hb : ∀ k m, 0 ≤ b k m)
    {σSq : ℝ} (hσ : 0 < σSq) :
    Continuous (logbLinearDivEval a b σSq) ∧
    Integrable (fun ω ↦ logbLinearDivEval a b σSq (fun p ↦ ξ p.1 p.2 ω)) μ := by
  have hden_pos : ∀ k (v : Fin K × Fin M → ℝ),
      0 < ∑ m : Fin M, b k m * max (v (k, m)) 0 + σSq := by
    intro k v
    have hs : 0 ≤ ∑ m : Fin M, b k m * max (v (k, m)) 0 :=
      sum_nonneg fun m _ ↦ mul_nonneg (hb k m) (le_max_right _ _)
    linarith
  have hterm_nonneg : ∀ k (v : Fin K × Fin M → ℝ),
      0 ≤ a k / (∑ m : Fin M, b k m * max (v (k, m)) 0 + σSq) :=
    fun k v ↦ div_nonneg (ha k) (hden_pos k v).le
  have hsum_ge_one : ∀ v : Fin K × Fin M → ℝ,
      1 ≤ 1 + ∑ k : Fin K, a k / (∑ m : Fin M, b k m * max (v (k, m)) 0 + σSq) := by
    intro v
    have hs : 0 ≤ ∑ k : Fin K, a k / (∑ m : Fin M, b k m * max (v (k, m)) 0 + σSq) :=
      sum_nonneg fun k _ ↦ hterm_nonneg k v
    linarith
  have hcont : Continuous (logbLinearDivEval a b σSq) := by
    rw [show logbLinearDivEval a b σSq = fun v : Fin K × Fin M → ℝ ↦
        Real.logb 2 (1 + ∑ k : Fin K, a k / (∑ m : Fin M, b k m * max (v (k, m)) 0 + σSq)) from rfl]
    have hterm : ∀ k, Continuous (fun v : Fin K × Fin M → ℝ ↦
        a k / (∑ m : Fin M, b k m * max (v (k, m)) 0 + σSq)) := by
      intro k
      have hden_cont : Continuous (fun v : Fin K × Fin M → ℝ ↦
          ∑ m : Fin M, b k m * max (v (k, m)) 0 + σSq) :=
        (continuous_finset_sum_real Finset.univ
          (fun m (v : Fin K × Fin M → ℝ) ↦ b k m * max (v (k, m)) 0)
          fun m _ ↦ continuous_const.mul ((continuous_apply (k, m)).max continuous_const)).add
          continuous_const
      exact continuous_const.div hden_cont fun v ↦ (hden_pos k v).ne'
    have harg : Continuous (fun v : Fin K × Fin M → ℝ ↦
        1 + ∑ k : Fin K, a k / (∑ m : Fin M, b k m * max (v (k, m)) 0 + σSq)) :=
      continuous_const.add (continuous_finset_sum_real Finset.univ _ fun k _ ↦ hterm k)
    exact (harg.log fun v ↦ (zero_lt_one.trans_le (hsum_ge_one v)).ne').div_const (Real.log 2)
  let f : Ω → Fin K × Fin M → ℝ := fun ω p ↦ ξ p.1 p.2 ω
  have haes : AEStronglyMeasurable (fun ω ↦ logbLinearDivEval a b σSq (f ω)) μ :=
    hcont.comp_aestronglyMeasurable
      (aemeasurable_pi_iff.mpr fun (p : Fin K × Fin M) ↦
        (hξ p.1 p.2).aemeasurable).aestronglyMeasurable
  let Mbound : ℝ := Real.logb 2 (1 + ∑ k : Fin K, a k / σSq)
  have hint : Integrable (fun ω ↦ logbLinearDivEval a b σSq (f ω)) μ := by
    refine Integrable.of_bound haes Mbound (Eventually.of_forall fun ω ↦ ?_)
    rw [logbLinearDivEval_eq]
    have hnonneg : 0 ≤ Real.logb 2
        (1 + ∑ k : Fin K, a k / (∑ m : Fin M, b k m * max (ξ k m ω) 0 + σSq)) :=
      Real.logb_nonneg (by norm_num) (hsum_ge_one (f ω))
    have hterm_le : ∀ k, a k / (∑ m : Fin M, b k m * max (ξ k m ω) 0 + σSq) ≤ a k / σSq := by
      intro k
      have hs : 0 ≤ ∑ m : Fin M, b k m * max (ξ k m ω) 0 :=
        sum_nonneg fun m _ ↦ mul_nonneg (hb k m) (le_max_right _ _)
      exact div_le_div_of_nonneg_left (ha k) hσ (by linarith)
    have hrhs : 0 < 1 + ∑ k : Fin K, a k / σSq := by
      have hs : 0 ≤ ∑ k : Fin K, a k / σSq := sum_nonneg fun k _ ↦ div_nonneg (ha k) hσ.le
      linarith
    have hle : Real.logb 2
        (1 + ∑ k : Fin K, a k / (∑ m : Fin M, b k m * max (ξ k m ω) 0 + σSq)) ≤ Mbound :=
      (Real.logb_le_logb (by norm_num) (zero_lt_one.trans_le (hsum_ge_one (f ω))) hrhs).mpr
        (add_le_add_right (sum_le_sum fun k _ ↦ hterm_le k) 1)
    rw [Real.norm_of_nonneg hnonneg]
    exact hle
  exact ⟨hcont, hint⟩

private lemma cogSinr_eq_div_max {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) (k : Fin K)
    {ξ : Fin K → Fin M → ℝ} (hξ : ∀ k' m, 0 ≤ ξ k' m) :
    cogSinr cfg P q n ξ k =
      (P.power n * losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k))) /
        (∑ m : Fin M,
          (cfg.eavesPower * (cfg.refGain / (worstCogEavesDist cfg k m) ^ cfg.pathLossExp)) *
            max (ξ k m) 0 + cfg.noisePower) := by
  rw [cogSinr_def]
  congr 1
  refine congrArg (· + cfg.noisePower) (sum_congr rfl fun m _ ↦ ?_)
  rw [worstCogEavesGain_def, rayleighChannelGain_def, max_eq_left (hξ k m)]
  ring

private lemma trueCogSinr_eq_div_max {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (wE : Fin M → PlanarPoint) (k : Fin K)
    {ξ : Fin K → Fin M → ℝ} (hξ : ∀ k' m, 0 ≤ ξ k' m) :
    trueCogSinr cfg P q n wE ξ k =
      (P.power n * losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k))) /
        (∑ m : Fin M,
          (cfg.eavesPower * (cfg.refGain / (dist (cfg.cogUserPos k) (wE m)) ^ cfg.pathLossExp)) *
            max (ξ k m) 0 + cfg.noisePower) := by
  rw [trueCogSinr_def]
  congr 1
  refine congrArg (· + cfg.noisePower) (sum_congr rfl fun m _ ↦ ?_)
  rw [rayleighChannelGain_def, max_eq_left (hξ k m)]
  ring

/-- Expected legitimate achievable rate under worst-case eavesdropper locations lower-bounds
the expected legitimate rate under any true eavesdropper positions inside the uncertainty
balls. -/
theorem expectedLegitRate_le_true {K M R N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {cfg : NetworkConfig K M R} (hcfg : NetworkAssumptions cfg)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    {wE : Fin M → PlanarPoint} (herr : ∀ m, dist (cfg.eavesEstPos m) (wE m) ≤ cfg.eavesRadius m)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin K → Fin M → Ω → ℝ}
    (hξ : ∀ k m, HasLaw (ξ k m) (expMeasure 1) μ) (hP : 0 ≤ P.power n) :
    expectedLegitRate cfg P q n μ ξ ≤ trueExpectedLegitRate cfg P q n wE μ ξ := by
  let a : Fin K → ℝ := fun k ↦
    P.power n * losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k))
  let bWorst : Fin K → Fin M → ℝ := fun k m ↦
    cfg.eavesPower * (cfg.refGain / (worstCogEavesDist cfg k m) ^ cfg.pathLossExp)
  let bTrue : Fin K → Fin M → ℝ := fun k m ↦
    cfg.eavesPower * (cfg.refGain / (dist (cfg.cogUserPos k) (wE m)) ^ cfg.pathLossExp)
  have ha : ∀ k, 0 ≤ a k := fun k ↦
    mul_nonneg hP (losChannelGain_pos hcfg.refGain_pos hcfg.altitude_pos).le
  have hbWorst : ∀ k m, 0 ≤ bWorst k m := fun k m ↦
    mul_nonneg hcfg.eavesPower_nonneg
      (div_nonneg hcfg.refGain_pos.le (Real.rpow_nonneg (worstCogEavesDist_pos hcfg k m).le _))
  have hbTrue : ∀ k m, 0 ≤ bTrue k m := fun k m ↦
    mul_nonneg hcfg.eavesPower_nonneg
      (div_nonneg hcfg.refGain_pos.le
        (Real.rpow_nonneg (cog_true_dist_pos hcfg k m (herr m)).le _))
  have hint1 := (continuous_and_integrable_logb_linear_div
    hξ ha hbWorst hcfg.noisePower_pos).2
  have hint2 := (continuous_and_integrable_logb_linear_div
    hξ ha hbTrue hcfg.noisePower_pos).2
  have hae : ∀ᵐ ω ∂μ, ∀ k m, 0 ≤ ξ k m ω := ae_nonneg_matrix hξ
  have hL : expectedLegitRate cfg P q n μ ξ =
      ∫ ω, logbLinearDivEval a bWorst cfg.noisePower (fun p ↦ ξ p.1 p.2 ω) ∂μ := by
    rw [expectedLegitRate_def]
    refine integral_congr_ae (hae.mono fun ω hω ↦ ?_)
    dsimp only
    rw [logbLinearDivEval_eq]
    simp_rw [cogSinr_eq_div_max cfg P q n _ hω]
    rfl
  have hR : trueExpectedLegitRate cfg P q n wE μ ξ =
      ∫ ω, logbLinearDivEval a bTrue cfg.noisePower (fun p ↦ ξ p.1 p.2 ω) ∂μ := by
    rw [trueExpectedLegitRate_def]
    refine integral_congr_ae (hae.mono fun ω hω ↦ ?_)
    dsimp only
    rw [logbLinearDivEval_eq]
    simp_rw [trueCogSinr_eq_div_max cfg P q n wE _ hω]
    rfl
  rw [hL, hR]
  refine integral_mono hint1 hint2 fun ω ↦ ?_
  rw [logbLinearDivEval_eq, logbLinearDivEval_eq]
  have hb_le : ∀ k m, bTrue k m ≤ bWorst k m := by
    intro k m
    have hgain := cogEavesGain_le_worst hcfg k m (herr m) zero_le_one
    rw [worstCogEavesGain_def, rayleighChannelGain_def, rayleighChannelGain_def,
      mul_one, mul_one] at hgain
    exact mul_le_mul_of_nonneg_left hgain hcfg.eavesPower_nonneg
  have hden_true_pos : ∀ k,
      0 < ∑ m : Fin M, bTrue k m * max (ξ k m ω) 0 + cfg.noisePower := by
    intro k
    have hs : 0 ≤ ∑ m : Fin M, bTrue k m * max (ξ k m ω) 0 :=
      sum_nonneg fun m _ ↦ mul_nonneg (hbTrue k m) (le_max_right _ _)
    linarith [hcfg.noisePower_pos]
  have hden_worst_pos : ∀ k,
      0 < ∑ m : Fin M, bWorst k m * max (ξ k m ω) 0 + cfg.noisePower := by
    intro k
    have hs : 0 ≤ ∑ m : Fin M, bWorst k m * max (ξ k m ω) 0 :=
      sum_nonneg fun m _ ↦ mul_nonneg (hbWorst k m) (le_max_right _ _)
    linarith [hcfg.noisePower_pos]
  have h1 : 0 < 1 + ∑ k : Fin K,
      a k / (∑ m : Fin M, bWorst k m * max (ξ k m ω) 0 + cfg.noisePower) := by
    have hs : 0 ≤ ∑ k : Fin K,
        a k / (∑ m : Fin M, bWorst k m * max (ξ k m ω) 0 + cfg.noisePower) :=
      sum_nonneg fun k _ ↦ div_nonneg (ha k) (hden_worst_pos k).le
    linarith
  have h2 : 0 < 1 + ∑ k : Fin K,
      a k / (∑ m : Fin M, bTrue k m * max (ξ k m ω) 0 + cfg.noisePower) := by
    have hs : 0 ≤ ∑ k : Fin K,
        a k / (∑ m : Fin M, bTrue k m * max (ξ k m ω) 0 + cfg.noisePower) :=
      sum_nonneg fun k _ ↦ div_nonneg (ha k) (hden_true_pos k).le
    linarith
  refine (Real.logb_le_logb (by norm_num) h1 h2).mpr (add_le_add_right (sum_le_sum fun k _ ↦ ?_) 1)
  exact div_le_div_of_nonneg_left (ha k) (hden_true_pos k)
    (add_le_add (sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hb_le k m) (le_max_right _ _))
      le_rfl)

/-- Jensen expectation lower bound `\label{rateS2}`: for unit-mean exponential Rayleigh fading
variables `ξ`, `legitRateLower cfg P q n ≤ expectedLegitRate cfg P q n μ ξ`. -/
theorem legitRateLower_le_expectedLegitRate {K M R N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {cfg : NetworkConfig K M R} (hcfg : NetworkAssumptions cfg)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin K → Fin M → Ω → ℝ}
    (hξ : ∀ k m, HasLaw (ξ k m) (expMeasure 1) μ) (hP : 0 ≤ P.power n) :
    legitRateLower cfg P q n ≤ expectedLegitRate cfg P q n μ ξ := by
  let a : Fin K → ℝ := fun k ↦
    P.power n * losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k))
  let b : Fin K → Fin M → ℝ := fun k m ↦
    cfg.eavesPower * (cfg.refGain / (worstCogEavesDist cfg k m) ^ cfg.pathLossExp)
  have ha : ∀ k, 0 ≤ a k := fun k ↦
    mul_nonneg hP (losChannelGain_pos hcfg.refGain_pos hcfg.altitude_pos).le
  have hb : ∀ k m, 0 ≤ b k m := fun k m ↦
    mul_nonneg hcfg.eavesPower_nonneg
      (div_nonneg hcfg.refGain_pos.le (Real.rpow_nonneg (worstCogEavesDist_pos hcfg k m).le _))
  let s : Set (Fin K × Fin M → ℝ) := {v | ∀ p, 0 ≤ v p}
  let g : (Fin K × Fin M → ℝ) → ℝ := logbLinearDivEval a b cfg.noisePower
  have hg : ConvexOn ℝ s g := by
    rw [show g = fun v : Fin K × Fin M → ℝ ↦ Real.logb 2
        (1 + ∑ k : Fin K, a k / (∑ m : Fin M, b k m * max (v (k, m)) 0 + cfg.noisePower))
        from rfl]
    exact convexOn_logb_one_add_sum_linear_div ha hb hcfg.noisePower_pos
  have hci := continuous_and_integrable_logb_linear_div hξ ha hb hcfg.noisePower_pos
  have hg_cont : Continuous g := hci.1
  have hsc : IsClosed s := by
    have hs_eq : s = ⋂ p : Fin K × Fin M, {v : Fin K × Fin M → ℝ | 0 ≤ v p} := by
      ext v
      simp [s]
    rw [hs_eq]
    exact isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p)
  let f : Ω → (Fin K × Fin M → ℝ) := fun ω p ↦ ξ p.1 p.2 ω
  have hid : Integrable (id : ℝ → ℝ) (expMeasure 1) :=
    (TauCeti.Probability.integrable_pow_expMeasure (by positivity : (0 : ℝ) < 1) 1).congr
      (Eventually.of_forall fun _ ↦ pow_one _)
  have hfi_comp : ∀ p : Fin K × Fin M, Integrable (fun ω ↦ f ω p) μ :=
    fun p ↦ (hξ p.1 p.2).integrable hid
  have hfs : ∀ᵐ ω ∂μ, f ω ∈ s :=
    (ae_nonneg_matrix hξ).mono fun ω hω p ↦ hω p.1 p.2
  have hfi : Integrable f μ := integrable_pi_iff.mpr hfi_comp
  have hgi : Integrable (g ∘ f) μ := hci.2
  have hjensen : g (∫ ω, f ω ∂μ) ≤ ∫ ω, (g ∘ f) ω ∂μ :=
    hg.map_integral_le hg_cont.continuousOn hsc hfs hfi hgi
  have hint_eval : ∀ p : Fin K × Fin M, (∫ ω, f ω ∂μ) p = 1 := by
    intro p
    rw [eval_integral hfi_comp p]
    exact (hξ p.1 p.2).integral_eq.trans
      (by rw [TauCeti.Probability.integral_id_expMeasure (by positivity), inv_one])
  have glhs : g (∫ ω, f ω ∂μ) = legitRateLower cfg P q n := by
    rw [legitRateLower_def]
    dsimp [g]
    rw [logbLinearDivEval_eq]
    congr 2
    refine sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hsum_eq : (∑ m : Fin M, b k m * max ((∫ ω, f ω ∂μ) (k, m)) 0) =
        cfg.refGain * cfg.eavesPower *
          ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) := by
      calc
        (∑ m : Fin M, b k m * max ((∫ ω, f ω ∂μ) (k, m)) 0)
          = ∑ m : Fin M, b k m * 1 := by
              refine sum_congr rfl fun m _ ↦ ?_
              rw [hint_eval (k, m), max_eq_left zero_le_one]
        _ = ∑ m : Fin M,
              (cfg.refGain * cfg.eavesPower) *
                (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) := by
              refine sum_congr rfl fun m _ ↦ ?_
              dsimp [b]
              rw [Real.rpow_neg (worstCogEavesDist_pos hcfg k m).le]
              ring
        _ = cfg.refGain * cfg.eavesPower *
              ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) := by
              rw [← mul_sum]
    rw [hsum_eq]
  have grhs : (∫ ω, (g ∘ f) ω ∂μ) = expectedLegitRate cfg P q n μ ξ := by
    rw [expectedLegitRate_def]
    refine integral_congr_ae ((ae_nonneg_matrix hξ).mono fun ω hω ↦ ?_)
    dsimp [Function.comp_def, g]
    rw [logbLinearDivEval_eq]
    simp_rw [cogSinr_eq_div_max cfg P q n _ hω]
    rfl
  rw [← glhs, ← grhs]
  exact hjensen

/-- Combined worst-case and Jensen expectation bound: for any true eavesdropper locations inside
the uncertainty balls and unit-mean exponential fading `ξ`, `R_S^L(n)` lower-bounds the true
expected legitimate rate. -/
theorem legitRateLower_le_trueExpectedLegitRate {K M R N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {cfg : NetworkConfig K M R} (hcfg : NetworkAssumptions cfg)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    {wE : Fin M → PlanarPoint} (herr : ∀ m, dist (cfg.eavesEstPos m) (wE m) ≤ cfg.eavesRadius m)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Fin K → Fin M → Ω → ℝ}
    (hξ : ∀ k m, HasLaw (ξ k m) (expMeasure 1) μ) (hP : 0 ≤ P.power n) :
    legitRateLower cfg P q n ≤ trueExpectedLegitRate cfg P q n wE μ ξ :=
  (legitRateLower_le_expectedLegitRate hcfg P q n hξ hP).trans
    (expectedLegitRate_le_true hcfg P q n herr hξ hP)

/-- Inter-eavesdropper interference cancellation upper-bounds each eavesdropper's SINR. -/
theorem eavesSinrWithInterference_le_eavesSinr {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    {hEE : Fin M → Fin M → ℝ} (hhEE : ∀ j m, 0 ≤ hEE j m) (hP : 0 ≤ P.power n) (m : Fin M) :
    eavesSinrWithInterference cfg P q n hEE m ≤ eavesSinr cfg P q n m := by
  rw [eavesSinrWithInterference_def, eavesSinr_def, worstUavEavesGain_def]
  have hnum : 0 ≤ P.power n *
      losChannelGain cfg.refGain cfg.altitude (uavEavesEstDist cfg q n m - cfg.eavesRadius m) :=
    mul_nonneg hP (losChannelGain_pos hcfg.refGain_pos hcfg.altitude_pos).le
  have hden : cfg.noisePower ≤
      cfg.eavesPower * (∑ j ∈ Finset.univ.erase m, hEE j m) + cfg.noisePower := by
    have hs : 0 ≤ cfg.eavesPower * (∑ j ∈ Finset.univ.erase m, hEE j m) :=
      mul_nonneg hcfg.eavesPower_nonneg (sum_nonneg fun j _ ↦ hhEE j m)
    linarith
  exact div_le_div_of_nonneg_left hnum hcfg.noisePower_pos hden

/-- Inter-eavesdropper interference cancellation upper-bounds the colluding eavesdropper rate
`\label{rateE}`. -/
theorem eavesRateWithInterference_le_eavesRate {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    {hEE : Fin M → Fin M → ℝ} (hhEE : ∀ j m, 0 ≤ hEE j m) (hP : 0 ≤ P.power n) :
    eavesRateWithInterference cfg P q n hEE ≤ eavesRate cfg P q n := by
  rw [eavesRateWithInterference_def, eavesRate_def]
  have h1 : 0 < 1 + ∑ m : Fin M, eavesSinrWithInterference cfg P q n hEE m := by
    have : 0 ≤ ∑ m : Fin M, eavesSinrWithInterference cfg P q n hEE m := by
      refine sum_nonneg fun m _ ↦ ?_
      rw [eavesSinrWithInterference_def, worstUavEavesGain_def]
      have hnum : 0 ≤ P.power n *
          losChannelGain cfg.refGain cfg.altitude
            (uavEavesEstDist cfg q n m - cfg.eavesRadius m) :=
        mul_nonneg hP (losChannelGain_pos hcfg.refGain_pos hcfg.altitude_pos).le
      have hden : 0 < cfg.eavesPower * (∑ j ∈ Finset.univ.erase m, hEE j m) + cfg.noisePower := by
        have hs : 0 ≤ cfg.eavesPower * (∑ j ∈ Finset.univ.erase m, hEE j m) :=
          mul_nonneg hcfg.eavesPower_nonneg (sum_nonneg fun j _ ↦ hhEE j m)
        linarith [hcfg.noisePower_pos]
      exact div_nonneg hnum hden.le
    linarith
  have h2 : 0 < 1 + ∑ m : Fin M, eavesSinr cfg P q n m := by
    have : 0 ≤ ∑ m : Fin M, eavesSinr cfg P q n m := by
      refine sum_nonneg fun m _ ↦ ?_
      rw [eavesSinr_def, worstUavEavesGain_def]
      exact div_nonneg
        (mul_nonneg hP (losChannelGain_pos hcfg.refGain_pos hcfg.altitude_pos).le)
        hcfg.noisePower_pos.le
    linarith
  exact (Real.logb_le_logb (by norm_num) h1 h2).mpr
    (add_le_add_right (sum_le_sum fun m _ ↦
      eavesSinrWithInterference_le_eavesSinr hcfg P q n hhEE hP m) 1)

/-- Log-ratio identity `\label{RSEC1}` (second line): `secrecyRate cfg P q n` equals the positive
part of the base-2 logarithm of the ratio of legitimate to eavesdropper effective SINR factors. -/
theorem secrecyRate_eq_max_logb_div {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (hP : 0 ≤ P.power n) :
    secrecyRate cfg P q n =
      max 0 (Real.logb 2
        ((1 + ∑ k : Fin K,
          (P.power n * losChannelGain cfg.refGain cfg.altitude
              (uavNodeDist q n (cfg.cogUserPos k))) /
            (cfg.refGain * cfg.eavesPower *
                ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) +
              cfg.noisePower)) /
         (1 + ∑ m : Fin M, eavesSinr cfg P q n m))) := by
  rw [secrecyRate_def, legitRateLower_def, eavesRate_def]
  have hnum : 0 < 1 + ∑ k : Fin K,
      (P.power n * losChannelGain cfg.refGain cfg.altitude
          (uavNodeDist q n (cfg.cogUserPos k))) /
        (cfg.refGain * cfg.eavesPower *
            ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) +
          cfg.noisePower) := by
    have : 0 ≤ ∑ k : Fin K,
        (P.power n * losChannelGain cfg.refGain cfg.altitude
            (uavNodeDist q n (cfg.cogUserPos k))) /
          (cfg.refGain * cfg.eavesPower *
              ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) +
            cfg.noisePower) := by
      refine sum_nonneg fun k _ ↦ ?_
      have hn : 0 ≤ P.power n *
          losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k)) :=
        mul_nonneg hP (losChannelGain_pos hcfg.refGain_pos hcfg.altitude_pos).le
      have hd : 0 < cfg.refGain * cfg.eavesPower *
          ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) + cfg.noisePower := by
        have hs : 0 ≤ cfg.refGain * cfg.eavesPower *
            ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) :=
          mul_nonneg (mul_nonneg hcfg.refGain_pos.le hcfg.eavesPower_nonneg)
            (sum_nonneg fun m _ ↦ Real.rpow_nonneg (worstCogEavesDist_pos hcfg k m).le _)
        linarith [hcfg.noisePower_pos]
      exact div_nonneg hn hd.le
    linarith
  have hden : 0 < 1 + ∑ m : Fin M, eavesSinr cfg P q n m := by
    have : 0 ≤ ∑ m : Fin M, eavesSinr cfg P q n m := by
      refine sum_nonneg fun m _ ↦ ?_
      rw [eavesSinr_def, worstUavEavesGain_def]
      exact div_nonneg
        (mul_nonneg hP (losChannelGain_pos hcfg.refGain_pos hcfg.altitude_pos).le)
        hcfg.noisePower_pos.le
    linarith
  rw [Real.logb_div hnum.ne' hden.ne']

/-- Expected primary-user interference upper bound `\label{IR1}`: for true eavesdropper locations
inside the uncertainty balls and unit-mean exponential fading `ξ`,
`expectedPrimInterference cfg P q n wE μ ξ r ≤ worstPrimInterference cfg P q n r`. -/
theorem expectedPrimInterference_le_worstPrimInterference {K M R N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {cfg : NetworkConfig K M R} (hcfg : NetworkAssumptions cfg)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    {wE : Fin M → PlanarPoint} (herr : ∀ m, dist (cfg.eavesEstPos m) (wE m) ≤ cfg.eavesRadius m)
    {μ : Measure Ω} {ξ : Fin M → Ω → ℝ}
    (hξ : ∀ m, HasLaw (ξ m) (expMeasure 1) μ) (r : Fin R) :
    expectedPrimInterference cfg P q n wE μ ξ r ≤ worstPrimInterference cfg P q n r := by
  rw [expectedPrimInterference_def, worstPrimInterference_def]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (sum_le_sum fun m _ ↦ ?_)
    hcfg.eavesPower_nonneg) _
  have hint_eq : (∫ ω, rayleighChannelGain cfg.refGain cfg.pathLossExp
      (dist (cfg.primUserPos r) (wE m)) (ξ m ω) ∂μ) =
      cfg.refGain / (dist (cfg.primUserPos r) (wE m)) ^ cfg.pathLossExp := by
    have hfun : (fun ω ↦ rayleighChannelGain cfg.refGain cfg.pathLossExp
        (dist (cfg.primUserPos r) (wE m)) (ξ m ω)) =
        (fun ω ↦ (cfg.refGain / (dist (cfg.primUserPos r) (wE m)) ^ cfg.pathLossExp) * ξ m ω) := by
      ext ω
      rw [rayleighChannelGain_def]
    rw [hfun, integral_const_mul, (hξ m).integral_eq,
      TauCeti.Probability.integral_id_expMeasure (by positivity), inv_one, mul_one]
  rw [hint_eq]
  have hdpos : 0 < worstPrimEavesDist cfg r m := worstPrimEavesDist_pos hcfg r m
  have hdle : worstPrimEavesDist cfg r m ≤ dist (cfg.primUserPos r) (wE m) := by
    rw [worstPrimEavesDist_eq_sub hcfg r m, primEavesEstDist_def]
    exact dist_ge_sub_radius_of_le (herr m)
  have hα : 0 ≤ cfg.pathLossExp := by linarith [hcfg.pathLossExp_gt_two]
  have hrpow : (worstPrimEavesDist cfg r m) ^ cfg.pathLossExp ≤
      (dist (cfg.primUserPos r) (wE m)) ^ cfg.pathLossExp :=
    Real.rpow_le_rpow hdpos.le hdle hα
  exact div_le_div_of_nonneg_left hcfg.refGain_pos.le (Real.rpow_pos_of_pos hdpos _) hrpow

/-- Time-averaged expected primary-user interference satisfies the IT constraint
`\label{IRconstraint}` whenever the worst-case time-averaged interference does. -/
theorem avg_expectedPrimInterference_le_threshold {K M R N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {cfg : NetworkConfig K M R} (hcfg : NetworkAssumptions cfg)
    (P : PowerAllocation N) (q : Trajectory N)
    {wE : Fin M → PlanarPoint} (herr : ∀ m, dist (cfg.eavesEstPos m) (wE m) ≤ cfg.eavesRadius m)
    {μ : Measure Ω} {ξ : Fin M → Ω → ℝ}
    (hξ : ∀ m, HasLaw (ξ m) (expMeasure 1) μ) (r : Fin R)
    (hit : (∑ n : Fin N, worstPrimInterference cfg P q n r) / (N : ℝ) ≤ cfg.itThreshold r) :
    (∑ n : Fin N, expectedPrimInterference cfg P q n wE μ ξ r) / (N : ℝ) ≤
      cfg.itThreshold r := by
  have hsum : (∑ n : Fin N, expectedPrimInterference cfg P q n wE μ ξ r) ≤
      ∑ n : Fin N, worstPrimInterference cfg P q n r :=
    sum_le_sum fun n _ ↦ expectedPrimInterference_le_worstPrimInterference hcfg P q n herr hξ r
  have hdiv : (∑ n : Fin N, expectedPrimInterference cfg P q n wE μ ξ r) / (N : ℝ) ≤
      (∑ n : Fin N, worstPrimInterference cfg P q n r) / (N : ℝ) :=
    div_le_div_of_nonneg_right hsum (Nat.cast_nonneg N)
  linarith

end AerialCRN
