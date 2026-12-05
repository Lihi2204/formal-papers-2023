module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander K. Hartmann, Alexandre
   Krajenbrink, Pierre Le Doussal, "Probing the large deviations for the Beta random walk in
   random medium", arXiv:2307.15041 (v1), https://arxiv.org/abs/2307.15041. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15041.BetaWalk
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Importance Sampling, Tilted Disorder Ensembles, and Multi-Histogram Reweighting

This module formalizes Section IV.B and Appendix B of `arXiv:2307.15041v1` under standard Lean
axioms, building on `Papers.«arxiv-2307.15041».BetaWalk` and
`PaperLib.Probability.MonteCarlo.MetropolisHastings`:

1. **Exponentially tilted environment measure and partition function `W(θ)` (Eq. (43))**:
   unnormalized Boltzmann weight `tiltWeight`, partition function `tiltPartitionFn` and
   `tiltPartitionReal`, positivity for all `θ : ℝ`, finiteness for `θ < α` when `0 < T` and
   `ξ < √(2 T)` via single-path dominance along the upper diagonal `x_s = s`, strict `W(θ) ≠ 1`
   bounds inside the open light-cone, and the tilted environment probability measure
   `tiltedEnvMeasure`.
2. **Exact unbiasing and histogram reweighting identities (Eq. (44))**: measure-level and
   expectation-level reweighting between `betaEnvMeasure` and `tiltedEnvMeasure`, together with
   exact sandwich bounds on histogram intervals `[h₀, h₀ + δ]`.
3. **Metropolis–Hastings MCMC kernel on disorder configurations (Eqs. (42)–(43))**: Metropolis
   acceptance probability `mhBetaAcceptProb`, general reversible-proposal Markov kernel
   `mhBetaKernel`, detailed balance and stationarity with respect to `tiltedEnvMeasure`, and
   explicit construction of the finite-subset site-resampling proposal kernel
   `siteResampleKernel`.
4. **Multi-histogram overlapping-window normalization recovery (Sec. IV.B & App. B)**: exact
   recovery of neighboring normalization ratios `W(θᵢ) / W(θᵢ₊₁)` from overlapping `H`-windows
   and telescoping recovery of `W(θₖ)` starting from `W(0) = 1`.

## Main declarations

* `Papers.«arxiv-2307.15041».tiltWeight`, `Papers.«arxiv-2307.15041».tiltPartitionFn`,
  `Papers.«arxiv-2307.15041».tiltPartitionReal`, `Papers.«arxiv-2307.15041».tiltedEnvMeasure`:
  Boltzmann tilt weight, partition function `W(θ)`, and tilted environment law `q_θ`.
* `Papers.«arxiv-2307.15041».tiltPartitionFn_pos`,
  `Papers.«arxiv-2307.15041».tiltPartitionFn_ne_top`,
  `Papers.«arxiv-2307.15041».tiltPartitionFn_lt_one_of_neg`,
  `Papers.«arxiv-2307.15041».one_lt_tiltPartitionFn_of_lt_alpha`,
  `Papers.«arxiv-2307.15041».isProbabilityMeasure_tiltedEnvMeasure`: positivity, finiteness,
  light-cone non-triviality, and normalization of the tilted measure.
* `Papers.«arxiv-2307.15041».betaEnvMeasure_real_preimage_quenchedH`,
  `Papers.«arxiv-2307.15041».integral_betaEnvMeasure_comp_quenchedH`,
  `Papers.«arxiv-2307.15041».betaEnvMeasure_real_Icc_sandwich_of_nonneg`: exact unbiasing and
  histogram-bin sandwich inequalities.
* `Papers.«arxiv-2307.15041».mhBetaAcceptProb`, `Papers.«arxiv-2307.15041».mhBetaKernel`,
  `Papers.«arxiv-2307.15041».siteResampleKernel`,
  `Papers.«arxiv-2307.15041».instIsMarkovKernelMhBeta`,
  `Papers.«arxiv-2307.15041».instIsMarkovKernelSiteResample`,
  `Papers.«arxiv-2307.15041».isReversible_mhBetaKernel_tiltedEnvMeasure`,
  `Papers.«arxiv-2307.15041».invariant_mhBetaKernel_tiltedEnvMeasure`: Metropolis–Hastings kernel,
  site-resampling proposal, detailed balance, and stationarity.
* `Papers.«arxiv-2307.15041».tiltPartitionReal_div_eq`,
  `Papers.«arxiv-2307.15041».tiltPartitionReal_ladder_ratio`,
  `Papers.«arxiv-2307.15041».tiltPartitionReal_ladder_eq_prod`: overlapping-window ratio and
  telescoping recovery along a temperature ladder.

## Source correspondence

* Section IV.B, L642–660 (`\eqref{eq:qT}`): `tiltWeight`, `tiltPartitionFn`,
  `tiltPartitionReal`, `tiltedEnvMeasure`, `mhBetaAcceptProb`, `mhBetaKernel`,
  `siteResampleKernel`, `isReversible_mhBetaKernel_tiltedEnvMeasure`,
  `invariant_mhBetaKernel_tiltedEnvMeasure`.
* Section IV.B, L661–670 (`\eqref{eq:rescaling}`): `betaEnvMeasure_real_preimage_quenchedH`,
  `integral_betaEnvMeasure_comp_quenchedH`, `betaEnvMeasure_real_Icc_sandwich_of_nonneg`.
* Section IV.B, L671–673 and Appendix B, L1388–1400: `tiltPartitionReal_div_eq`,
  `tiltPartitionReal_ladder_ratio`, `tiltPartitionReal_ladder_eq_prod`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2307_15041

/-! ### 1. Exponentially tilted environment measure and partition function `W(θ)` -/

/-- Unnormalized exponential Boltzmann weight `exp(-θ H_ξ(T)(ω))` at inverse fictive temperature
`θ`. -/
noncomputable def tiltWeight (ξ : ℝ) (T : ℕ) (θ : ℝ) (ω : Env) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-θ * quenchedH ξ T ω))

/-- Unfolding identity for `tiltWeight`. -/
theorem tiltWeight_def (ξ : ℝ) (T : ℕ) (θ : ℝ) :
    tiltWeight ξ T θ = fun ω ↦ ENNReal.ofReal (Real.exp (-θ * quenchedH ξ T ω)) := rfl

/-- Pointwise evaluation formula for `tiltWeight`. -/
@[simp]
theorem tiltWeight_apply (ξ : ℝ) (T : ℕ) (θ : ℝ) (ω : Env) :
    tiltWeight ξ T θ ω = ENNReal.ofReal (Real.exp (-θ * quenchedH ξ T ω)) := rfl

/-- For every `ξ`, `T`, and `θ`, `tiltWeight ξ T θ` is measurable on `Env`. -/
theorem measurable_tiltWeight (ξ : ℝ) (T : ℕ) (θ : ℝ) : Measurable (tiltWeight ξ T θ) :=
  ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_const.mul (measurable_quenchedH ξ T)))

/-- The unnormalized Boltzmann weight is finite everywhere on `Env`. -/
theorem tiltWeight_ne_top (ξ : ℝ) (T : ℕ) (θ : ℝ) (ω : Env) : tiltWeight ξ T θ ω ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- The unnormalized Boltzmann weight is strictly positive everywhere on `Env`. -/
theorem tiltWeight_pos (ξ : ℝ) (T : ℕ) (θ : ℝ) (ω : Env) : 0 < tiltWeight ξ T θ ω :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

/-- Real-valued conversion of `tiltWeight ξ T θ ω`. -/
theorem tiltWeight_toReal (ξ : ℝ) (T : ℕ) (θ : ℝ) (ω : Env) :
    (tiltWeight ξ T θ ω).toReal = Real.exp (-θ * quenchedH ξ T ω) :=
  ENNReal.toReal_ofReal (Real.exp_pos _).le

/-- At `θ = 0`, `tiltWeight ξ T 0` is identically `1`. -/
theorem tiltWeight_zero (ξ : ℝ) (T : ℕ) (ω : Env) : tiltWeight ξ T 0 ω = 1 := by
  simp [tiltWeight_apply]

/-- When `0 < quenchedZ ξ T ω`, `exp(-θ H_ξ(T)(ω)) = Z_ξ(T)(ω) ^ (-θ)`. -/
theorem exp_neg_mul_quenchedH_eq_rpow {ξ : ℝ} {T : ℕ} {θ : ℝ} {ω : Env}
    (hZ : 0 < quenchedZ ξ T ω) :
    Real.exp (-θ * quenchedH ξ T ω) = quenchedZ ξ T ω ^ (-θ) := by
  rw [quenchedH_apply, Real.rpow_def_of_pos hZ]
  ring_nf

/-- When `0 < quenchedZ ξ T ω`, `tiltWeight ξ T θ ω = ENNReal.ofReal (Z_ξ(T)(ω) ^ (-θ))`. -/
theorem tiltWeight_eq_ofReal_rpow {ξ : ℝ} {T : ℕ} {θ : ℝ} {ω : Env}
    (hZ : 0 < quenchedZ ξ T ω) :
    tiltWeight ξ T θ ω = ENNReal.ofReal (quenchedZ ξ T ω ^ (-θ)) := by
  rw [tiltWeight_apply, exp_neg_mul_quenchedH_eq_rpow hZ]

/-- Partition function `W(θ) = ∫ exp(-θ H_ξ(T)(ω)) dP_dis(ω)` in `ℝ≥0∞`. -/
noncomputable def tiltPartitionFn (α β ξ : ℝ) (T : ℕ) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, tiltWeight ξ T θ ω ∂(betaEnvMeasure α β)

/-- Unfolding identity for `tiltPartitionFn`. -/
theorem tiltPartitionFn_def (α β ξ : ℝ) (T : ℕ) (θ : ℝ) :
    tiltPartitionFn α β ξ T θ = ∫⁻ ω, tiltWeight ξ T θ ω ∂(betaEnvMeasure α β) := rfl

/-- Real-valued partition function `W(θ)`. -/
noncomputable def tiltPartitionReal (α β ξ : ℝ) (T : ℕ) (θ : ℝ) : ℝ :=
  (tiltPartitionFn α β ξ T θ).toReal

/-- Unfolding identity for `tiltPartitionReal`. -/
theorem tiltPartitionReal_def (α β ξ : ℝ) (T : ℕ) (θ : ℝ) :
    tiltPartitionReal α β ξ T θ = (tiltPartitionFn α β ξ T θ).toReal := rfl

/-- At `θ = 0`, `tiltPartitionFn α β ξ T 0 = 1`. -/
@[simp]
theorem tiltPartitionFn_zero {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β) (T : ℕ) :
    tiltPartitionFn α β ξ T 0 = 1 := by
  let _ : IsProbabilityMeasure (betaEnvMeasure α β) := isProbabilityMeasure_betaEnvMeasure hα hβ
  simp [tiltPartitionFn_def]

/-- At `θ = 0`, `tiltPartitionReal α β ξ T 0 = 1`. -/
@[simp]
theorem tiltPartitionReal_zero {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β) (T : ℕ) :
    tiltPartitionReal α β ξ T 0 = 1 := by
  simp [tiltPartitionReal_def, tiltPartitionFn_zero hα hβ T]

/-- For every `θ : ℝ` and positive Beta parameters `α, β > 0`, `0 < tiltPartitionFn α β ξ T θ`. -/
theorem tiltPartitionFn_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ξ : ℝ) (T : ℕ) (θ : ℝ) :
    0 < tiltPartitionFn α β ξ T θ := by
  let _ : IsProbabilityMeasure (betaEnvMeasure α β) := isProbabilityMeasure_betaEnvMeasure hα hβ
  rw [tiltPartitionFn_def, lintegral_pos_iff_support (measurable_tiltWeight ξ T θ)]
  have hsupp : Function.support (tiltWeight ξ T θ) = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ (tiltWeight_pos ξ T θ ω).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- For every environment `ω`, `quenchedH ξ T ω ≤ 0`. -/
theorem quenchedH_nonpos (ξ : ℝ) (T : ℕ) (ω : Env) : quenchedH ξ T ω ≤ 0 := by
  rw [quenchedH_apply]
  have ⟨h0, h1⟩ := quenchedZ_mem_Icc ξ T ω
  rcases eq_or_lt_of_le h0 with hz | hz
  · rw [← hz, Real.log_zero]
  · exact Real.log_nonpos hz.le h1

/-- For all `θ ≤ 0`, the Boltzmann weight satisfies `tiltWeight ξ T θ ω ≤ 1` everywhere. -/
theorem tiltWeight_le_one_of_nonpos {ξ : ℝ} {T : ℕ} {θ : ℝ} (hθ : θ ≤ 0) (ω : Env) :
    tiltWeight ξ T θ ω ≤ 1 := by
  rw [tiltWeight_apply, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_le_one_iff]
  have hH := quenchedH_nonpos ξ T ω
  nlinarith

private lemma tiltPartitionFn_ne_top_of_nonpos {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β) (T : ℕ)
    {θ : ℝ} (hθ : θ ≤ 0) : tiltPartitionFn α β ξ T θ ≠ ⊤ := by
  let _ : IsProbabilityMeasure (betaEnvMeasure α β) := isProbabilityMeasure_betaEnvMeasure hα hβ
  have hle : tiltPartitionFn α β ξ T θ ≤ 1 := by
    rw [tiltPartitionFn_def]
    calc ∫⁻ ω, tiltWeight ξ T θ ω ∂(betaEnvMeasure α β)
      _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(betaEnvMeasure α β) :=
        lintegral_mono (tiltWeight_le_one_of_nonpos hθ)
      _ = 1 := by simp
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle

private lemma mul_sqrt_half_lt_of_lt_sqrt_two_mul {ξ : ℝ} {T : ℕ} (hT : 0 < T)
    (hξ : ξ < Real.sqrt (2 * (T : ℝ))) :
    ξ * Real.sqrt ((T : ℝ) / 2) < (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hhalf : 0 < Real.sqrt ((T : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hprod : Real.sqrt (2 * (T : ℝ)) * Real.sqrt ((T : ℝ) / 2) = (T : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : 2 * (T : ℝ) * ((T : ℝ) / 2) = (T : ℝ) ^ 2 := by ring
    rw [heq, Real.sqrt_sq hTpos.le]
  calc ξ * Real.sqrt ((T : ℝ) / 2)
    _ < Real.sqrt (2 * (T : ℝ)) * Real.sqrt ((T : ℝ) / 2) :=
      mul_lt_mul_of_pos_right hξ hhalf
    _ = (T : ℝ) := hprod

private lemma diag_prod_le_quenchedZ {ξ : ℝ} {T : ℕ} {ω : Env} (hT : 0 < T)
    (hξ : ξ < Real.sqrt (2 * (T : ℝ))) (hω : ∀ p : ℤ × ℕ, ω p ∈ Set.Ioo 0 1) :
    (∏ s ∈ Finset.range T, ω ((s : ℤ), s)) ≤ quenchedZ ξ T ω := by
  have hupper := mul_sqrt_half_lt_of_lt_sqrt_two_mul hT hξ
  rw [quenchedZ_eq_quenchedRightTail hT, quenchedRightTail_apply]
  have hKT : ⌊ξ * Real.sqrt ((T : ℝ) / 2)⌋ < (T : ℤ) :=
    not_le.mp (mt Int.le_floor.mp (not_le.mpr hupper))
  have hmem : (T : ℤ) ∈ (Finset.Icc (-(T : ℤ)) T).filter
      (fun x' ↦ ⌊ξ * Real.sqrt ((T : ℝ) / 2)⌋ < x') := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, le_rfl⟩, hKT⟩
  have htop : quenchedProb ω T T = ∏ s ∈ Finset.range T, ω ((s : ℤ), s) := by
    rw [quenchedProb_top]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    exact jumpProb_of_mem_Icc (Set.Ioo_subset_Icc_self (hω ((s : ℤ), s)))
  rw [← htop]
  exact Finset.single_le_sum (fun x _ ↦ quenchedProb_nonneg ω T x) hmem

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_rpow_eval_betaEnvMeasure {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hθα : θ < α) (p : ℤ × ℕ) :
    Integrable (fun ω : Env ↦ (ω p) ^ (-θ)) (betaEnvMeasure α β) := by
  have h1 : Integrable (fun w : ℝ ↦ w ^ (-θ)) (ProbabilityTheory.betaMeasure α β) := by
    have hiff := TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff
      (q := -θ) (s := 0) hα hβ
    have hcond : 0 < α + (-θ) ∧ 0 < β + 0 := ⟨by linarith, by linarith⟩
    simpa using hiff.mpr hcond
  have hmeas_eval : AEMeasurable (fun ω : Env ↦ ω p) (betaEnvMeasure α β) :=
    (measurable_pi_apply p).aemeasurable
  have hmeas_pow : AEStronglyMeasurable (fun w : ℝ ↦ w ^ (-θ))
      ((betaEnvMeasure α β).map (fun ω ↦ ω p)) :=
    (measurable_id.pow_const (-θ)).aestronglyMeasurable
  rw [← betaEnvMeasure_map_eval hα hβ p] at h1
  exact (integrable_map_measure hmeas_pow hmeas_eval).mp h1

private lemma integrable_diag_prod_rpow {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hθα : θ < α) (T : ℕ) :
    Integrable (fun ω : Env ↦ ∏ s ∈ Finset.range T, (ω ((s : ℤ), s)) ^ (-θ))
      (betaEnvMeasure α β) := by
  let _ : IsProbabilityMeasure (betaEnvMeasure α β) := isProbabilityMeasure_betaEnvMeasure hα hβ
  have hiid : ProbabilityTheory.iIndepFun (fun (p : ℤ × ℕ) (ω : Env) ↦ ω p)
      (betaEnvMeasure α β) := by
    rw [betaEnvMeasure_def]
    let _ : IsProbabilityMeasure (ProbabilityTheory.betaMeasure α β) :=
      ProbabilityTheory.isProbabilityMeasureBeta hα hβ
    exact ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (w : ℝ) ↦ w) (fun _ ↦ measurable_id)
  have hdiag_ind : ProbabilityTheory.iIndepFun
      (fun (s : ℕ) (ω : Env) ↦ (ω ((s : ℤ), s)) ^ (-θ)) (betaEnvMeasure α β) := by
    have hinj : Function.Injective (fun s : ℕ ↦ ((s : ℤ), s)) := fun a b h ↦
      (Prod.mk.inj h).2
    exact (hiid.precomp hinj).comp (fun _ (w : ℝ) ↦ w ^ (-θ))
      (fun _ ↦ measurable_id.pow_const (-θ))
  induction T with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    exact integrable_const 1
  | succ T ih =>
    have hprod_eq : (fun ω : Env ↦ ∏ s ∈ Finset.range (T + 1), (ω ((s : ℤ), s)) ^ (-θ)) =
        fun ω ↦ (ω ((T : ℤ), T)) ^ (-θ) * ∏ s ∈ Finset.range T, (ω ((s : ℤ), s)) ^ (-θ) := by
      ext ω
      rw [Finset.prod_range_succ, mul_comm]
    rw [hprod_eq]
    have hdisj : Disjoint ({T} : Finset ℕ) (Finset.range T) := by
      rw [Finset.disjoint_singleton_left]
      exact Finset.notMem_range_self
    have hind_fin := hdiag_ind.indepFun_finset ({T} : Finset ℕ) (Finset.range T) hdisj
      (fun s ↦ (measurable_id.pow_const (-θ)).comp (measurable_pi_apply ((s : ℤ), s)))
    let sT : ({T} : Finset ℕ) := ⟨T, Finset.mem_singleton_self T⟩
    let φ : (({T} : Finset ℕ) → ℝ) → ℝ := fun u ↦ u sT
    let ψ : (Finset.range T → ℝ) → ℝ := fun u ↦ ∏ s : Finset.range T, u s
    have hφ : Measurable φ := measurable_pi_apply sT
    have hψ : Measurable ψ := Finset.measurable_prod _ fun s _ ↦ measurable_pi_apply s
    have hind_step := hind_fin.comp hφ hψ
    have heq1 : (φ ∘ fun (ω : Env) (i : ({T} : Finset ℕ)) ↦ (ω ((i.1 : ℤ), i.1)) ^ (-θ)) =
        fun ω ↦ (ω ((T : ℤ), T)) ^ (-θ) := rfl
    have heq2 : (ψ ∘ fun (ω : Env) (i : Finset.range T) ↦ (ω ((i.1 : ℤ), i.1)) ^ (-θ)) =
        fun ω ↦ ∏ s ∈ Finset.range T, (ω ((s : ℤ), s)) ^ (-θ) := by
      ext ω
      simp only [Function.comp_apply, ψ]
      exact Finset.prod_attach (Finset.range T) (fun s ↦ (ω ((s : ℤ), s)) ^ (-θ))
    rw [heq1, heq2] at hind_step
    exact hind_step.integrable_mul
      (integrable_rpow_eval_betaEnvMeasure hα hβ hθα ((T : ℤ), T)) ih

/-- For `0 < θ < α` and `ξ < √(2 T)`, the Boltzmann weight `exp(-θ H_ξ(T)(ω))` is Bochner
integrable under `betaEnvMeasure α β` by bounding `Z_ξ(T)(ω)` below along the upper-diagonal path
`x_s = s`. -/
theorem integrable_exp_neg_mul_quenchedH_of_lt_alpha {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ))) {θ : ℝ}
    (hθ0 : 0 < θ) (hθα : θ < α) :
    Integrable (fun ω : Env ↦ Real.exp (-θ * quenchedH ξ T ω)) (betaEnvMeasure α β) := by
  have hmeas_exp :
      Measurable (fun ω : Env ↦ Real.exp (-θ * quenchedH ξ T ω)) :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_quenchedH ξ T))
  refine (integrable_diag_prod_rpow hα hβ hθα T).mono' hmeas_exp.aestronglyMeasurable ?_
  filter_upwards [ae_forall_mem_Ioo_betaEnvMeasure hα hβ] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hprod_pos : 0 < ∏ s ∈ Finset.range T, ω ((s : ℤ), s) :=
    Finset.prod_pos fun s _ ↦ (hω ((s : ℤ), s)).1
  have hle_Z := diag_prod_le_quenchedZ hT hξ hω
  have hZ_pos : 0 < quenchedZ ξ T ω := lt_of_lt_of_le hprod_pos hle_Z
  rw [exp_neg_mul_quenchedH_eq_rpow hZ_pos]
  have hrpow_le : quenchedZ ξ T ω ^ (-θ) ≤ (∏ s ∈ Finset.range T, ω ((s : ℤ), s)) ^ (-θ) :=
    Real.rpow_le_rpow_of_nonpos hprod_pos hle_Z (by linarith)
  refine hrpow_le.trans_eq ?_
  exact finset_prod_rpow_of_nonneg (Finset.range T) (fun s ↦ ω ((s : ℤ), s))
    (fun s _ ↦ (hω ((s : ℤ), s)).1.le) (-θ)

/-- For `0 < θ < α` and `ξ < √(2 T)`, the tilted partition function satisfies
`tiltPartitionFn α β ξ T θ ≠ ⊤`. -/
theorem tiltPartitionFn_ne_top_of_lt_alpha {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ))) {θ : ℝ}
    (hθ0 : 0 < θ) (hθα : θ < α) :
    tiltPartitionFn α β ξ T θ ≠ ⊤ := by
  have hint := integrable_exp_neg_mul_quenchedH_of_lt_alpha hα hβ hT hξ hθ0 hθα
  have hpos : ∀ᵐ ω ∂(betaEnvMeasure α β), 0 ≤ Real.exp (-θ * quenchedH ξ T ω) :=
    Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
  have heq : ENNReal.ofReal (∫ ω, Real.exp (-θ * quenchedH ξ T ω) ∂(betaEnvMeasure α β)) =
      tiltPartitionFn α β ξ T θ := by
    rw [tiltPartitionFn_def]
    exact ofReal_integral_eq_lintegral_ofReal hint hpos
  rw [← heq]
  exact ENNReal.ofReal_ne_top

/-- Combined finiteness of `tiltPartitionFn α β ξ T θ` for all `θ < α` when `0 < T` and
`ξ < √(2 T)`. -/
theorem tiltPartitionFn_ne_top {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ))) {θ : ℝ} (hθα : θ < α) :
    tiltPartitionFn α β ξ T θ ≠ ⊤ := by
  rcases le_or_gt θ 0 with hθ | hθ
  · exact tiltPartitionFn_ne_top_of_nonpos hα hβ T hθ
  · exact tiltPartitionFn_ne_top_of_lt_alpha hα hβ hT hξ hθ hθα

/-- Inside the open light-cone, `tiltPartitionFn α β ξ T θ < 1` for every `θ < 0`. -/
theorem tiltPartitionFn_lt_one_of_neg {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ)))
    (hlower : -(T : ℝ) ≤ ξ * Real.sqrt ((T : ℝ) / 2)) {θ : ℝ} (hθ : θ < 0) :
    tiltPartitionFn α β ξ T θ < 1 := by
  have : IsProbabilityMeasure (betaEnvMeasure α β) := isProbabilityMeasure_betaEnvMeasure hα hβ
  have hupper := mul_sqrt_half_lt_of_lt_sqrt_two_mul hT hξ
  have hae := ae_quenchedZ_mem_Ioo_and_quenchedH_neg hα hβ hT hupper hlower
  have hle1 : ∀ ω : Env, Real.exp (-θ * quenchedH ξ T ω) ≤ 1 := fun ω ↦ by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hθ.le) (quenchedH_nonpos ξ T ω)
  have hmeas_exp : Measurable (fun ω : Env ↦ Real.exp (-θ * quenchedH ξ T ω)) :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_quenchedH ξ T))
  have hint_exp : Integrable (fun ω : Env ↦ Real.exp (-θ * quenchedH ξ T ω))
      (betaEnvMeasure α β) := by
    refine Integrable.of_bound hmeas_exp.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hle1 ω
  let g : Env → ℝ := fun ω ↦ 1 - Real.exp (-θ * quenchedH ξ T ω)
  have hmeas_g : Measurable g := measurable_const.sub hmeas_exp
  have hnonneg : 0 ≤ g := fun ω ↦ sub_nonneg.mpr (hle1 ω)
  have hint_g : Integrable g (betaEnvMeasure α β) := (integrable_const 1).sub hint_exp
  have hpos_ae : ∀ᵐ ω ∂(betaEnvMeasure α β), 0 < g ω := by
    filter_upwards [hae] with ω ⟨_, hH⟩
    have hneg : -θ * quenchedH ξ T ω < 0 := mul_neg_of_pos_of_neg (neg_pos.mpr hθ) hH
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr hneg)
  have hsupp_compl : (betaEnvMeasure α β) (Function.support g)ᶜ = 0 :=
    ae_iff.mp (hpos_ae.mono fun _ h ↦ h.ne')
  have hsupp_eq : (betaEnvMeasure α β) (Function.support g) = 1 := by
    have h := measure_compl (measurableSet_support hmeas_g).compl
      (measure_ne_top (betaEnvMeasure α β) (Function.support g)ᶜ)
    rwa [compl_compl, hsupp_compl, measure_univ, tsub_zero] at h
  have hdiff_pos : 0 < ∫ ω, g ω ∂(betaEnvMeasure α β) :=
    (integral_pos_iff_support_of_nonneg hnonneg hint_g).mpr (by rw [hsupp_eq]; exact zero_lt_one)
  have hg_int : ∫ ω, g ω ∂(betaEnvMeasure α β) =
      1 - ∫ ω, Real.exp (-θ * quenchedH ξ T ω) ∂(betaEnvMeasure α β) := by
    change ∫ ω, (1 - Real.exp (-θ * quenchedH ξ T ω)) ∂(betaEnvMeasure α β) = _
    rw [integral_sub (integrable_const 1) hint_exp, integral_const, smul_eq_mul, mul_one,
      Measure.real, measure_univ, ENNReal.toReal_one]
  have hlt1 : ∫ ω, Real.exp (-θ * quenchedH ξ T ω) ∂(betaEnvMeasure α β) < 1 := by linarith
  have heq : ENNReal.ofReal (∫ ω, Real.exp (-θ * quenchedH ξ T ω) ∂(betaEnvMeasure α β)) =
      tiltPartitionFn α β ξ T θ := by
    rw [tiltPartitionFn_def]
    exact ofReal_integral_eq_lintegral_ofReal hint_exp
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  rw [← heq, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt1

/-- Inside the open light-cone, `1 < tiltPartitionFn α β ξ T θ` for every `0 < θ < α`. -/
theorem one_lt_tiltPartitionFn_of_lt_alpha {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ)))
    (hlower : -(T : ℝ) ≤ ξ * Real.sqrt ((T : ℝ) / 2)) {θ : ℝ}
    (hθ : 0 < θ) (hθα : θ < α) :
    1 < tiltPartitionFn α β ξ T θ := by
  have : IsProbabilityMeasure (betaEnvMeasure α β) := isProbabilityMeasure_betaEnvMeasure hα hβ
  have hupper := mul_sqrt_half_lt_of_lt_sqrt_two_mul hT hξ
  have hae := ae_quenchedZ_mem_Ioo_and_quenchedH_neg hα hβ hT hupper hlower
  have hge1 : ∀ ω : Env, 1 ≤ Real.exp (-θ * quenchedH ξ T ω) := fun ω ↦ by
    rw [Real.one_le_exp_iff]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hθ.le) (quenchedH_nonpos ξ T ω)
  have hmeas_exp : Measurable (fun ω : Env ↦ Real.exp (-θ * quenchedH ξ T ω)) :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_quenchedH ξ T))
  have hint_exp := integrable_exp_neg_mul_quenchedH_of_lt_alpha hα hβ hT hξ hθ hθα
  let g : Env → ℝ := fun ω ↦ Real.exp (-θ * quenchedH ξ T ω) - 1
  have hmeas_g : Measurable g := hmeas_exp.sub measurable_const
  have hnonneg : 0 ≤ g := fun ω ↦ sub_nonneg.mpr (hge1 ω)
  have hint_g : Integrable g (betaEnvMeasure α β) := hint_exp.sub (integrable_const 1)
  have hpos_ae : ∀ᵐ ω ∂(betaEnvMeasure α β), 0 < g ω := by
    filter_upwards [hae] with ω ⟨_, hH⟩
    have hpos : 0 < -θ * quenchedH ξ T ω := mul_pos_of_neg_of_neg (neg_neg_of_pos hθ) hH
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
  have hsupp_compl : (betaEnvMeasure α β) (Function.support g)ᶜ = 0 :=
    ae_iff.mp (hpos_ae.mono fun _ h ↦ h.ne')
  have hsupp_eq : (betaEnvMeasure α β) (Function.support g) = 1 := by
    have h := measure_compl (measurableSet_support hmeas_g).compl
      (measure_ne_top (betaEnvMeasure α β) (Function.support g)ᶜ)
    rwa [compl_compl, hsupp_compl, measure_univ, tsub_zero] at h
  have hdiff_pos : 0 < ∫ ω, g ω ∂(betaEnvMeasure α β) :=
    (integral_pos_iff_support_of_nonneg hnonneg hint_g).mpr (by rw [hsupp_eq]; exact zero_lt_one)
  have hg_int : ∫ ω, g ω ∂(betaEnvMeasure α β) =
      (∫ ω, Real.exp (-θ * quenchedH ξ T ω) ∂(betaEnvMeasure α β)) - 1 := by
    change ∫ ω, (Real.exp (-θ * quenchedH ξ T ω) - 1) ∂(betaEnvMeasure α β) = _
    rw [integral_sub hint_exp (integrable_const 1), integral_const, smul_eq_mul, mul_one,
      Measure.real, measure_univ, ENNReal.toReal_one]
  have hgt1 : 1 < ∫ ω, Real.exp (-θ * quenchedH ξ T ω) ∂(betaEnvMeasure α β) := by linarith
  have heq : ENNReal.ofReal (∫ ω, Real.exp (-θ * quenchedH ξ T ω) ∂(betaEnvMeasure α β)) =
      tiltPartitionFn α β ξ T θ := by
    rw [tiltPartitionFn_def]
    exact ofReal_integral_eq_lintegral_ofReal hint_exp
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  rw [← heq, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hgt1

/-- For `α, β > 0`, `0 < T`, `ξ < √(2 T)`, and `θ < α`, `0 < tiltPartitionReal α β ξ T θ`. -/
theorem tiltPartitionReal_pos {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ))) {θ : ℝ} (hθα : θ < α) :
    0 < tiltPartitionReal α β ξ T θ :=
  ENNReal.toReal_pos (tiltPartitionFn_pos hα hβ ξ T θ).ne'
    (tiltPartitionFn_ne_top hα hβ hT hξ hθα)

/-- Exponentially tilted environment distribution
`q_θ(ω) = W(θ)⁻¹ exp(-θ H_ξ(T)(ω)) dP_dis`. -/
noncomputable def tiltedEnvMeasure (α β ξ : ℝ) (T : ℕ) (θ : ℝ) : Measure Env :=
  ProbabilityTheory.normalizedDensityMeasure (betaEnvMeasure α β) (tiltWeight ξ T θ)

/-- Unfolding identity for `tiltedEnvMeasure`. -/
theorem tiltedEnvMeasure_def (α β ξ : ℝ) (T : ℕ) (θ : ℝ) :
    tiltedEnvMeasure α β ξ T θ =
      ProbabilityTheory.normalizedDensityMeasure (betaEnvMeasure α β) (tiltWeight ξ T θ) := rfl

/-- At `θ = 0`, `tiltedEnvMeasure α β ξ T 0` coincides with the original disorder measure
`betaEnvMeasure α β`. -/
@[simp]
theorem tiltedEnvMeasure_zero {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β) (T : ℕ) :
    tiltedEnvMeasure α β ξ T 0 = betaEnvMeasure α β := by
  rw [tiltedEnvMeasure_def, ProbabilityTheory.normalizedDensityMeasure_def]
  have h1 : tiltWeight ξ T 0 = 1 := funext (tiltWeight_zero ξ T)
  have hZ : ∫⁻ ω, tiltWeight ξ T 0 ω ∂(betaEnvMeasure α β) = 1 :=
    tiltPartitionFn_zero hα hβ T
  rw [hZ, inv_one, one_smul, h1, withDensity_one]

/-- For all `θ < α` with `0 < T` and `ξ < √(2 T)`, `tiltedEnvMeasure α β ξ T θ` is a probability
measure on `Env`. -/
theorem isProbabilityMeasure_tiltedEnvMeasure {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ))) {θ : ℝ} (hθα : θ < α) :
    IsProbabilityMeasure (tiltedEnvMeasure α β ξ T θ) :=
  ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure
    (tiltPartitionFn_pos hα hβ ξ T θ) (tiltPartitionFn_ne_top hα hβ hT hξ hθα)

/-- Bochner expectation formula under `tiltedEnvMeasure α β ξ T θ` for `0 < T`, `ξ < √(2 T)`,
and `θ < α`. -/
theorem integral_tiltedEnvMeasure {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ)))
    {θ : ℝ} (hθα : θ < α) (f : Env → ℝ) :
    ∫ ω, f ω ∂(tiltedEnvMeasure α β ξ T θ) =
      (∫ ω, Real.exp (-θ * quenchedH ξ T ω) * f ω ∂(betaEnvMeasure α β)) /
        tiltPartitionReal α β ξ T θ := by
  rw [tiltedEnvMeasure_def,
    ProbabilityTheory.integral_normalizedDensityMeasure (betaEnvMeasure α β)
      (measurable_tiltWeight ξ T θ) (tiltPartitionFn_ne_top hα hβ hT hξ hθα) f,
    ← tiltPartitionFn_def, ← tiltPartitionReal_def]
  simp_rw [tiltWeight_toReal]

/-! ### 2. Exact unbiasing and histogram reweighting identities (Eq. (44)) -/

/-- Exact set-level unbiasing identity for any measurable event `E : Set Env`. -/
theorem betaEnvMeasure_real_eq_tiltPartitionReal_mul_setIntegral
    {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ)))
    {θ : ℝ} (hθα : θ < α) {E : Set Env} (hE : MeasurableSet E) :
    (betaEnvMeasure α β).real E =
      tiltPartitionReal α β ξ T θ *
        ∫ ω in E, Real.exp (θ * quenchedH ξ T ω) ∂(tiltedEnvMeasure α β ξ T θ) := by
  let _ : IsProbabilityMeasure (betaEnvMeasure α β) := isProbabilityMeasure_betaEnvMeasure hα hβ
  have hW : tiltPartitionReal α β ξ T θ ≠ 0 := (tiltPartitionReal_pos hα hβ hT hξ hθα).ne'
  rw [← integral_indicator hE,
    integral_tiltedEnvMeasure hα hβ hT hξ hθα
      (E.indicator fun ω ↦ Real.exp (θ * quenchedH ξ T ω))]
  have hpt :
      (fun ω : Env ↦
        Real.exp (-θ * quenchedH ξ T ω) *
          E.indicator (fun ω' ↦ Real.exp (θ * quenchedH ξ T ω')) ω) =
        E.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : ω ∈ E
    · simp only [Set.indicator_of_mem hω, ← Real.exp_add]
      have h0 : -θ * quenchedH ξ T ω + θ * quenchedH ξ T ω = 0 := by ring
      rw [h0, Real.exp_zero]
    · simp [Set.indicator_of_notMem hω]
  rw [hpt, integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one, mul_div_cancel₀ _ hW]

/-- Exact bin-level unbiasing identity for any measurable set `S : Set ℝ` of `H`-values. -/
theorem betaEnvMeasure_real_preimage_quenchedH
    {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ)))
    {θ : ℝ} (hθα : θ < α) {S : Set ℝ} (hS : MeasurableSet S) :
    (betaEnvMeasure α β).real (quenchedH ξ T ⁻¹' S) =
      tiltPartitionReal α β ξ T θ *
        ∫ ω in quenchedH ξ T ⁻¹' S, Real.exp (θ * quenchedH ξ T ω)
          ∂(tiltedEnvMeasure α β ξ T θ) :=
  betaEnvMeasure_real_eq_tiltPartitionReal_mul_setIntegral hα hβ hT hξ hθα
    (measurable_quenchedH ξ T hS)

/-- General observable expectation reweighting between `betaEnvMeasure α β` and
`tiltedEnvMeasure α β ξ T θ`. -/
theorem integral_betaEnvMeasure_comp_quenchedH
    {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ)))
    {θ : ℝ} (hθα : θ < α) (f : ℝ → ℝ) :
    ∫ ω, f (quenchedH ξ T ω) ∂(betaEnvMeasure α β) =
      tiltPartitionReal α β ξ T θ *
        ∫ ω, Real.exp (θ * quenchedH ξ T ω) * f (quenchedH ξ T ω)
          ∂(tiltedEnvMeasure α β ξ T θ) := by
  have hW : tiltPartitionReal α β ξ T θ ≠ 0 := (tiltPartitionReal_pos hα hβ hT hξ hθα).ne'
  rw [integral_tiltedEnvMeasure hα hβ hT hξ hθα]
  have hpt :
      (fun ω : Env ↦
        Real.exp (-θ * quenchedH ξ T ω) *
          (Real.exp (θ * quenchedH ξ T ω) * f (quenchedH ξ T ω))) =
        fun ω ↦ f (quenchedH ξ T ω) := by
    ext ω
    rw [← mul_assoc, ← Real.exp_add]
    have h0 : -θ * quenchedH ξ T ω + θ * quenchedH ξ T ω = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  rw [hpt, mul_div_cancel₀ _ hW]

/-- Exact histogram-bin sandwich bounds on `[h₀, h₀ + δ]` for `0 ≤ θ < α`. -/
theorem betaEnvMeasure_real_Icc_sandwich_of_nonneg
    {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ)))
    {θ h₀ δ : ℝ} (hθ : 0 ≤ θ) (hθα : θ < α) :
    Real.exp (θ * h₀) * tiltPartitionReal α β ξ T θ *
        (tiltedEnvMeasure α β ξ T θ).real (quenchedH ξ T ⁻¹' Set.Icc h₀ (h₀ + δ)) ≤
      (betaEnvMeasure α β).real (quenchedH ξ T ⁻¹' Set.Icc h₀ (h₀ + δ)) ∧
    (betaEnvMeasure α β).real (quenchedH ξ T ⁻¹' Set.Icc h₀ (h₀ + δ)) ≤
      Real.exp (θ * (h₀ + δ)) * tiltPartitionReal α β ξ T θ *
        (tiltedEnvMeasure α β ξ T θ).real (quenchedH ξ T ⁻¹' Set.Icc h₀ (h₀ + δ)) := by
  let _ : IsProbabilityMeasure (tiltedEnvMeasure α β ξ T θ) :=
    isProbabilityMeasure_tiltedEnvMeasure hα hβ hT hξ hθα
  let E : Set Env := quenchedH ξ T ⁻¹' Set.Icc h₀ (h₀ + δ)
  have hE : MeasurableSet E := measurable_quenchedH ξ T measurableSet_Icc
  have hmeas_exp :
      Measurable (fun ω : Env ↦ Real.exp (θ * quenchedH ξ T ω)) :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_quenchedH ξ T))
  have hint_exp : IntegrableOn (fun ω : Env ↦ Real.exp (θ * quenchedH ξ T ω)) E
      (tiltedEnvMeasure α β ξ T θ) := by
    refine Integrable.integrableOn (Integrable.of_bound hmeas_exp.aestronglyMeasurable
      (Real.exp (θ * 0)) ?_)
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (quenchedH_nonpos ξ T ω) hθ
  have hlow_int :
      Real.exp (θ * h₀) * (tiltedEnvMeasure α β ξ T θ).real E ≤
        ∫ ω in E, Real.exp (θ * quenchedH ξ T ω) ∂(tiltedEnvMeasure α β ξ T θ) := by
    have hconst : ∫ _ in E, Real.exp (θ * h₀) ∂(tiltedEnvMeasure α β ξ T θ) =
        Real.exp (θ * h₀) * (tiltedEnvMeasure α β ξ T θ).real E := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ E)) hint_exp hE ?_
    intro ω hω
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hω.1 hθ
  have hhigh_int :
      ∫ ω in E, Real.exp (θ * quenchedH ξ T ω) ∂(tiltedEnvMeasure α β ξ T θ) ≤
        Real.exp (θ * (h₀ + δ)) * (tiltedEnvMeasure α β ξ T θ).real E := by
    have hconst : ∫ _ in E, Real.exp (θ * (h₀ + δ)) ∂(tiltedEnvMeasure α β ξ T θ) =
        Real.exp (θ * (h₀ + δ)) * (tiltedEnvMeasure α β ξ T θ).real E := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on hint_exp (integrableOn_const (hs := measure_ne_top _ E)) hE ?_
    intro ω hω
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hω.2 hθ
  have hW_nonneg : 0 ≤ tiltPartitionReal α β ξ T θ := ENNReal.toReal_nonneg
  rw [betaEnvMeasure_real_preimage_quenchedH hα hβ hT hξ hθα measurableSet_Icc]
  refine ⟨?_, ?_⟩
  · calc Real.exp (θ * h₀) * tiltPartitionReal α β ξ T θ * (tiltedEnvMeasure α β ξ T θ).real E
      _ = tiltPartitionReal α β ξ T θ *
            (Real.exp (θ * h₀) * (tiltedEnvMeasure α β ξ T θ).real E) := by ring
      _ ≤ tiltPartitionReal α β ξ T θ *
            ∫ ω in E, Real.exp (θ * quenchedH ξ T ω) ∂(tiltedEnvMeasure α β ξ T θ) :=
        mul_le_mul_of_nonneg_left hlow_int hW_nonneg
  · calc tiltPartitionReal α β ξ T θ *
            ∫ ω in E, Real.exp (θ * quenchedH ξ T ω) ∂(tiltedEnvMeasure α β ξ T θ)
      _ ≤ tiltPartitionReal α β ξ T θ *
            (Real.exp (θ * (h₀ + δ)) * (tiltedEnvMeasure α β ξ T θ).real E) :=
        mul_le_mul_of_nonneg_left hhigh_int hW_nonneg
      _ = Real.exp (θ * (h₀ + δ)) * tiltPartitionReal α β ξ T θ *
            (tiltedEnvMeasure α β ξ T θ).real E := by ring

/-- Exact histogram-bin sandwich bounds on `[h₀, h₀ + δ]` for `θ ≤ 0`
(reversed endpoint order for negative fictive temperatures). -/
theorem betaEnvMeasure_real_Icc_sandwich_of_nonpos
    {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ)))
    {θ h₀ δ : ℝ} (hθ : θ ≤ 0) :
    Real.exp (θ * (h₀ + δ)) * tiltPartitionReal α β ξ T θ *
        (tiltedEnvMeasure α β ξ T θ).real (quenchedH ξ T ⁻¹' Set.Icc h₀ (h₀ + δ)) ≤
      (betaEnvMeasure α β).real (quenchedH ξ T ⁻¹' Set.Icc h₀ (h₀ + δ)) ∧
    (betaEnvMeasure α β).real (quenchedH ξ T ⁻¹' Set.Icc h₀ (h₀ + δ)) ≤
      Real.exp (θ * h₀) * tiltPartitionReal α β ξ T θ *
        (tiltedEnvMeasure α β ξ T θ).real (quenchedH ξ T ⁻¹' Set.Icc h₀ (h₀ + δ)) := by
  have hθα : θ < α := hθ.trans_lt hα
  let _ : IsProbabilityMeasure (tiltedEnvMeasure α β ξ T θ) :=
    isProbabilityMeasure_tiltedEnvMeasure hα hβ hT hξ hθα
  let E : Set Env := quenchedH ξ T ⁻¹' Set.Icc h₀ (h₀ + δ)
  have hE : MeasurableSet E := measurable_quenchedH ξ T measurableSet_Icc
  have hmeas_exp :
      Measurable (fun ω : Env ↦ Real.exp (θ * quenchedH ξ T ω)) :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_quenchedH ξ T))
  have hint_exp : IntegrableOn (fun ω : Env ↦ Real.exp (θ * quenchedH ξ T ω)) E
      (tiltedEnvMeasure α β ξ T θ) := by
    refine Integrable.of_bound hmeas_exp.aestronglyMeasurable (Real.exp (θ * h₀)) ?_
    filter_upwards [ae_restrict_mem hE] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left hω.1 hθ
  have hlow_int :
      Real.exp (θ * (h₀ + δ)) * (tiltedEnvMeasure α β ξ T θ).real E ≤
        ∫ ω in E, Real.exp (θ * quenchedH ξ T ω) ∂(tiltedEnvMeasure α β ξ T θ) := by
    have hconst : ∫ _ in E, Real.exp (θ * (h₀ + δ)) ∂(tiltedEnvMeasure α β ξ T θ) =
        Real.exp (θ * (h₀ + δ)) * (tiltedEnvMeasure α β ξ T θ).real E := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ E)) hint_exp hE ?_
    intro ω hω
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left hω.2 hθ
  have hhigh_int :
      ∫ ω in E, Real.exp (θ * quenchedH ξ T ω) ∂(tiltedEnvMeasure α β ξ T θ) ≤
        Real.exp (θ * h₀) * (tiltedEnvMeasure α β ξ T θ).real E := by
    have hconst : ∫ _ in E, Real.exp (θ * h₀) ∂(tiltedEnvMeasure α β ξ T θ) =
        Real.exp (θ * h₀) * (tiltedEnvMeasure α β ξ T θ).real E := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on hint_exp (integrableOn_const (hs := measure_ne_top _ E)) hE ?_
    intro ω hω
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left hω.1 hθ
  have hW_nonneg : 0 ≤ tiltPartitionReal α β ξ T θ := ENNReal.toReal_nonneg
  rw [betaEnvMeasure_real_preimage_quenchedH hα hβ hT hξ hθα measurableSet_Icc]
  refine ⟨?_, ?_⟩
  · calc Real.exp (θ * (h₀ + δ)) * tiltPartitionReal α β ξ T θ *
            (tiltedEnvMeasure α β ξ T θ).real E
      _ = tiltPartitionReal α β ξ T θ *
            (Real.exp (θ * (h₀ + δ)) * (tiltedEnvMeasure α β ξ T θ).real E) := by ring
      _ ≤ tiltPartitionReal α β ξ T θ *
            ∫ ω in E, Real.exp (θ * quenchedH ξ T ω) ∂(tiltedEnvMeasure α β ξ T θ) :=
        mul_le_mul_of_nonneg_left hlow_int hW_nonneg
  · calc tiltPartitionReal α β ξ T θ *
            ∫ ω in E, Real.exp (θ * quenchedH ξ T ω) ∂(tiltedEnvMeasure α β ξ T θ)
      _ ≤ tiltPartitionReal α β ξ T θ *
            (Real.exp (θ * h₀) * (tiltedEnvMeasure α β ξ T θ).real E) :=
        mul_le_mul_of_nonneg_left hhigh_int hW_nonneg
      _ = Real.exp (θ * h₀) * tiltPartitionReal α β ξ T θ *
            (tiltedEnvMeasure α β ξ T θ).real E := by ring

/-! ### 3. Metropolis–Hastings MCMC kernel on disorder configurations (Eqs. (42)–(43)) -/

/-- Metropolis acceptance probability `min(1, exp(-θ (H(ω') - H(ω))))` for transitions
`ω ↦ ω'` in disorder space. -/
noncomputable def mhBetaAcceptProb (ξ : ℝ) (T : ℕ) (θ : ℝ) (ω ω' : Env) : ℝ≥0∞ :=
  ProbabilityTheory.targetRatioAcceptProb (tiltWeight ξ T θ) ω ω'

/-- Unfolding identity for `mhBetaAcceptProb`. -/
theorem mhBetaAcceptProb_def (ξ : ℝ) (T : ℕ) (θ : ℝ) :
    mhBetaAcceptProb ξ T θ =
      ProbabilityTheory.targetRatioAcceptProb (tiltWeight ξ T θ) := rfl

/-- Pointwise evaluation of `mhBetaAcceptProb`. -/
@[simp]
theorem mhBetaAcceptProb_apply (ξ : ℝ) (T : ℕ) (θ : ℝ) (ω ω' : Env) :
    mhBetaAcceptProb ξ T θ ω ω' =
      ProbabilityTheory.targetRatioAcceptProb (tiltWeight ξ T θ) ω ω' := rfl

/-- The Metropolis acceptance probability is bounded above by `1`. -/
theorem mhBetaAcceptProb_le_one (ξ : ℝ) (T : ℕ) (θ : ℝ) (ω ω' : Env) :
    mhBetaAcceptProb ξ T θ ω ω' ≤ 1 :=
  ProbabilityTheory.targetRatioAcceptProb_le_one _ _ _

/-- Joint measurability of `mhBetaAcceptProb ξ T θ` on `Env × Env`. -/
theorem measurable_uncurry_mhBetaAcceptProb (ξ : ℝ) (T : ℕ) (θ : ℝ) :
    Measurable (Function.uncurry (mhBetaAcceptProb ξ T θ)) :=
  ProbabilityTheory.measurable_uncurry_targetRatioAcceptProb (measurable_tiltWeight ξ T θ)

private lemma mhBetaAcceptProb_eq_ofReal_min_exp_raw (ξ : ℝ) (T : ℕ) (θ : ℝ) (ω ω' : Env) :
    mhBetaAcceptProb ξ T θ ω ω' =
      ENNReal.ofReal (min 1 (Real.exp (-θ * (quenchedH ξ T ω' - quenchedH ξ T ω)))) := by
  rw [mhBetaAcceptProb_apply,
    ProbabilityTheory.targetRatioAcceptProb_of_ne_zero (tiltWeight_pos ξ T θ ω).ne',
    tiltWeight_apply, tiltWeight_apply,
    ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_min,
    show -θ * quenchedH ξ T ω' - -θ * quenchedH ξ T ω =
      -θ * (quenchedH ξ T ω' - quenchedH ξ T ω) by ring]

private lemma mhBetaAcceptProb_toReal_raw (ξ : ℝ) (T : ℕ) (θ : ℝ) (ω ω' : Env) :
    (mhBetaAcceptProb ξ T θ ω ω').toReal =
      min 1 (Real.exp (-θ * (quenchedH ξ T ω' - quenchedH ξ T ω))) := by
  rw [mhBetaAcceptProb_eq_ofReal_min_exp_raw,
    ENNReal.toReal_ofReal (le_min zero_le_one (Real.exp_pos _).le)]

/-- Exact exponential form of `mhBetaAcceptProb` in `ℝ≥0∞` for interior environments inside
the open light-cone (`0 < Z < 1`, `H < 0`). -/
theorem mhBetaAcceptProb_eq_ofReal_min_exp {ξ : ℝ} {T : ℕ} (hT : 0 < T)
    (hξ : ξ < Real.sqrt (2 * (T : ℝ))) (hlower : -(T : ℝ) ≤ ξ * Real.sqrt ((T : ℝ) / 2))
    (θ : ℝ) {ω ω' : Env} (hω : ∀ p : ℤ × ℕ, ω p ∈ Set.Ioo 0 1)
    (hω' : ∀ p : ℤ × ℕ, ω' p ∈ Set.Ioo 0 1) :
    ((0 < quenchedZ ξ T ω ∧ quenchedZ ξ T ω < 1) ∧ quenchedH ξ T ω < 0) ∧
      ((0 < quenchedZ ξ T ω' ∧ quenchedZ ξ T ω' < 1) ∧ quenchedH ξ T ω' < 0) ∧
      mhBetaAcceptProb ξ T θ ω ω' =
        ENNReal.ofReal (min 1 (Real.exp (-θ * (quenchedH ξ T ω' - quenchedH ξ T ω)))) := by
  have hupper := mul_sqrt_half_lt_of_lt_sqrt_two_mul hT hξ
  exact ⟨⟨quenchedZ_pos_and_lt_one hT hupper hlower hω, quenchedH_neg hT hupper hlower hω⟩,
    ⟨quenchedZ_pos_and_lt_one hT hupper hlower hω', quenchedH_neg hT hupper hlower hω'⟩,
    mhBetaAcceptProb_eq_ofReal_min_exp_raw ξ T θ ω ω'⟩

/-- Real-valued Metropolis acceptance probability `p_Met = min(1, exp(-θ (H(ω') - H(ω))))`
for interior environments inside the open light-cone (`0 < Z < 1`, `H < 0`). -/
theorem mhBetaAcceptProb_toReal {ξ : ℝ} {T : ℕ} (hT : 0 < T)
    (hξ : ξ < Real.sqrt (2 * (T : ℝ))) (hlower : -(T : ℝ) ≤ ξ * Real.sqrt ((T : ℝ) / 2))
    (θ : ℝ) {ω ω' : Env} (hω : ∀ p : ℤ × ℕ, ω p ∈ Set.Ioo 0 1)
    (hω' : ∀ p : ℤ × ℕ, ω' p ∈ Set.Ioo 0 1) :
    ((0 < quenchedZ ξ T ω ∧ quenchedZ ξ T ω < 1) ∧ quenchedH ξ T ω < 0) ∧
      ((0 < quenchedZ ξ T ω' ∧ quenchedZ ξ T ω' < 1) ∧ quenchedH ξ T ω' < 0) ∧
      (mhBetaAcceptProb ξ T θ ω ω').toReal =
        min 1 (Real.exp (-θ * (quenchedH ξ T ω' - quenchedH ξ T ω))) := by
  have hupper := mul_sqrt_half_lt_of_lt_sqrt_two_mul hT hξ
  exact ⟨⟨quenchedZ_pos_and_lt_one hT hupper hlower hω, quenchedH_neg hT hupper hlower hω⟩,
    ⟨quenchedZ_pos_and_lt_one hT hupper hlower hω', quenchedH_neg hT hupper hlower hω'⟩,
    mhBetaAcceptProb_toReal_raw ξ T θ ω ω'⟩

/-- Power-ratio form of the Metropolis acceptance probability when `0 < Z_ξ(T)(ω)` and
`0 < Z_ξ(T)(ω')`. -/
theorem mhBetaAcceptProb_toReal_of_quenchedZ_pos {ξ : ℝ} {T : ℕ} {θ : ℝ} {ω ω' : Env}
    (hZ : 0 < quenchedZ ξ T ω) (hZ' : 0 < quenchedZ ξ T ω') :
    (mhBetaAcceptProb ξ T θ ω ω').toReal =
      min 1 ((quenchedZ ξ T ω' / quenchedZ ξ T ω) ^ (-θ)) := by
  rw [mhBetaAcceptProb_toReal_raw, quenchedH_apply, quenchedH_apply,
    ← Real.log_div hZ'.ne' hZ.ne', Real.rpow_def_of_pos (div_pos hZ' hZ)]
  congr 2
  ring

/-- Metropolis–Hastings Markov transition kernel on disorder configurations `Env` driven by a
proposal kernel `P` and acceptance probability `mhBetaAcceptProb ξ T θ`. -/
noncomputable def mhBetaKernel (P : ProbabilityTheory.Kernel Env Env)
    (ξ : ℝ) (T : ℕ) (θ : ℝ) : ProbabilityTheory.Kernel Env Env :=
  ProbabilityTheory.acceptRejectKernel P (mhBetaAcceptProb ξ T θ)

/-- Unfolding identity for `mhBetaKernel`. -/
theorem mhBetaKernel_def (P : ProbabilityTheory.Kernel Env Env) (ξ : ℝ) (T : ℕ) (θ : ℝ) :
    mhBetaKernel P ξ T θ =
      ProbabilityTheory.acceptRejectKernel P (mhBetaAcceptProb ξ T θ) := rfl

/-- For every Markov proposal kernel `P`, `mhBetaKernel P ξ T θ` is a Markov kernel. -/
instance instIsMarkovKernelMhBeta (P : ProbabilityTheory.Kernel Env Env)
    [ProbabilityTheory.IsMarkovKernel P] (ξ : ℝ) (T : ℕ) (θ : ℝ) :
    ProbabilityTheory.IsMarkovKernel (mhBetaKernel P ξ T θ) :=
  ProbabilityTheory.isMarkovKernel_acceptRejectKernel P
    (measurable_uncurry_mhBetaAcceptProb ξ T θ) (mhBetaAcceptProb_le_one ξ T θ)

/-- Finiteness and detailed balance (reversibility) of `mhBetaKernel P ξ T θ` with respect to the
unnormalized tilted measure `(betaEnvMeasure α β).withDensity (tiltWeight ξ T θ)` whenever
`0 < T`, `ξ < √(2 T)`, `θ < α`, and `P` is a reversible Markov proposal kernel with respect to
`betaEnvMeasure α β`. -/
theorem isReversible_mhBetaKernel_withDensity
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (P : ProbabilityTheory.Kernel Env Env) [ProbabilityTheory.IsMarkovKernel P]
    (hP : P.IsReversible (betaEnvMeasure α β))
    {ξ : ℝ} {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ)))
    {θ : ℝ} (hθα : θ < α) :
    IsFiniteMeasure ((betaEnvMeasure α β).withDensity (tiltWeight ξ T θ)) ∧
      (mhBetaKernel P ξ T θ).IsReversible
        ((betaEnvMeasure α β).withDensity (tiltWeight ξ T θ)) := by
  let _ : IsProbabilityMeasure (betaEnvMeasure α β) := isProbabilityMeasure_betaEnvMeasure hα hβ
  have hfin : IsFiniteMeasure ((betaEnvMeasure α β).withDensity (tiltWeight ξ T θ)) :=
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      exact (tiltPartitionFn_ne_top hα hβ hT hξ hθα).lt_top⟩
  refine ⟨hfin, ?_⟩
  have hswap : ((betaEnvMeasure α β) ⊗ₘ P).map Prod.swap = (betaEnvMeasure α β) ⊗ₘ P :=
    (ProbabilityTheory.isReversible_iff_map_swap_compProd).mp hP
  have hα_meas := measurable_uncurry_mhBetaAcceptProb ξ T θ
  have hw_meas := measurable_tiltWeight ξ T θ
  have hmin_meas : Measurable (fun q : Env × Env ↦
      min (tiltWeight ξ T θ q.1) (tiltWeight ξ T θ q.2)) :=
    (hw_meas.comp measurable_fst).min (hw_meas.comp measurable_snd)
  rw [mhBetaKernel_def]
  refine ProbabilityTheory.isReversible_acceptRejectKernel_of_accepted hα_meas fun A B hA hB ↦ ?_
  have hrewrite : ∀ (X Y : Set Env), MeasurableSet X → MeasurableSet Y →
      (∫⁻ ω in X, ∫⁻ ω' in Y, mhBetaAcceptProb ξ T θ ω ω' ∂(P ω)
        ∂((betaEnvMeasure α β).withDensity (tiltWeight ξ T θ))) =
      ∫⁻ q in X ×ˢ Y,
        min (tiltWeight ξ T θ q.1) (tiltWeight ξ T θ q.2) ∂((betaEnvMeasure α β) ⊗ₘ P) := by
    intro X Y hX hY
    have hm_inner : Measurable (fun ω ↦ ∫⁻ ω' in Y, mhBetaAcceptProb ξ T θ ω ω' ∂(P ω)) :=
      hα_meas.setLIntegral_kernel_prod_right hY
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hw_meas hm_inner hX]
    simp only [Pi.mul_apply]
    have hpull :
        (∫⁻ ω in X, tiltWeight ξ T θ ω *
            ∫⁻ ω' in Y, mhBetaAcceptProb ξ T θ ω ω' ∂(P ω) ∂(betaEnvMeasure α β)) =
          ∫⁻ ω, ∫⁻ ω',
            (X ×ˢ Y).indicator
              (fun q : Env × Env ↦ min (tiltWeight ξ T θ q.1) (tiltWeight ξ T θ q.2))
              (ω, ω') ∂(P ω) ∂(betaEnvMeasure α β) := by
      rw [← lintegral_indicator hX]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ X
      · rw [Set.indicator_of_mem hω, ← lintegral_const_mul _ hα_meas.of_uncurry_left,
          ← lintegral_indicator hY]
        refine lintegral_congr fun ω' ↦ ?_
        by_cases hω' : ω' ∈ Y
        · have hmem : (ω, ω') ∈ X ×ˢ Y := ⟨hω, hω'⟩
          rw [Set.indicator_of_mem hω', Set.indicator_of_mem hmem]
          exact ProbabilityTheory.mul_targetRatioAcceptProb_eq_min (tiltWeight_ne_top ξ T θ ω)
        · have hnot : (ω, ω') ∉ X ×ˢ Y := fun h ↦ hω' h.2
          simp [Set.indicator_of_notMem hω', Set.indicator_of_notMem hnot]
      · rw [Set.indicator_of_notMem hω]
        have hzero : (fun ω' : Env ↦
            (X ×ˢ Y).indicator
              (fun q : Env × Env ↦ min (tiltWeight ξ T θ q.1) (tiltWeight ξ T θ q.2))
              (ω, ω')) = 0 := by
          ext ω'
          have hnot : (ω, ω') ∉ X ×ˢ Y := fun h ↦ hω h.1
          simp [Set.indicator_of_notMem hnot]
        rw [hzero]
        exact lintegral_zero.symm
    rw [hpull, ← Measure.lintegral_compProd (hmin_meas.indicator (hX.prod hY)),
      lintegral_indicator (hX.prod hY)]
  rw [hrewrite A B hA hB, hrewrite B A hB hA]
  calc ∫⁻ q in A ×ˢ B, min (tiltWeight ξ T θ q.1) (tiltWeight ξ T θ q.2)
        ∂((betaEnvMeasure α β) ⊗ₘ P)
    _ = ∫⁻ q in A ×ˢ B, min (tiltWeight ξ T θ q.1) (tiltWeight ξ T θ q.2)
          ∂(((betaEnvMeasure α β) ⊗ₘ P).map Prod.swap) := by rw [hswap]
    _ = ∫⁻ q in Prod.swap ⁻¹' (A ×ˢ B),
          min (tiltWeight ξ T θ q.2) (tiltWeight ξ T θ q.1) ∂((betaEnvMeasure α β) ⊗ₘ P) := by
        rw [setLIntegral_map (hA.prod hB) hmin_meas measurable_swap]
        rfl
    _ = ∫⁻ q in B ×ˢ A, min (tiltWeight ξ T θ q.1) (tiltWeight ξ T θ q.2)
          ∂((betaEnvMeasure α β) ⊗ₘ P) := by
        rw [preimage_swap_prod]
        exact setLIntegral_congr_fun (hB.prod hA) fun q _ ↦ min_comm _ _

/-- Normalization and detailed balance (reversibility) of `mhBetaKernel P ξ T θ` with respect to
`tiltedEnvMeasure α β ξ T θ` when `0 < T`, `ξ < √(2 T)`, and `θ < α`. -/
theorem isReversible_mhBetaKernel_tiltedEnvMeasure
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (P : ProbabilityTheory.Kernel Env Env) [ProbabilityTheory.IsMarkovKernel P]
    (hP : P.IsReversible (betaEnvMeasure α β))
    {ξ : ℝ} {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ)))
    {θ : ℝ} (hθα : θ < α) :
    IsProbabilityMeasure (tiltedEnvMeasure α β ξ T θ) ∧
      (mhBetaKernel P ξ T θ).IsReversible (tiltedEnvMeasure α β ξ T θ) := by
  refine ⟨isProbabilityMeasure_tiltedEnvMeasure hα hβ hT hξ hθα, ?_⟩
  rw [tiltedEnvMeasure_def, ProbabilityTheory.normalizedDensityMeasure_def]
  exact ProbabilityTheory.isReversible_smul_measure
    (isReversible_mhBetaKernel_withDensity hα hβ P hP hT hξ hθα).2 _

/-- Normalization and stationarity (`Kernel.Invariant`) of `tiltedEnvMeasure α β ξ T θ` under
the Metropolis–Hastings MCMC kernel `mhBetaKernel P ξ T θ` when `0 < T`, `ξ < √(2 T)`, and
`θ < α`. -/
theorem invariant_mhBetaKernel_tiltedEnvMeasure
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (P : ProbabilityTheory.Kernel Env Env) [ProbabilityTheory.IsMarkovKernel P]
    (hP : P.IsReversible (betaEnvMeasure α β))
    {ξ : ℝ} {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ)))
    {θ : ℝ} (hθα : θ < α) :
    IsProbabilityMeasure (tiltedEnvMeasure α β ξ T θ) ∧
      (mhBetaKernel P ξ T θ).Invariant (tiltedEnvMeasure α β ξ T θ) := by
  have ⟨hprob, hrev⟩ := isReversible_mhBetaKernel_tiltedEnvMeasure hα hβ P hP hT hξ hθα
  exact ⟨hprob, hrev.invariant⟩

/-- Patching operator replacing the disorder values on a finite site subset `S : Finset (ℤ × ℕ)`
with fresh values `η`, leaving coordinates outside `S` at `ω`. -/
def patchEnv (S : Finset (ℤ × ℕ)) (ω η : Env) : Env :=
  fun p ↦ if p ∈ S then η p else ω p

/-- Unfolding identity for `patchEnv`. -/
theorem patchEnv_def (S : Finset (ℤ × ℕ)) :
    patchEnv S = fun (ω η : Env) (p : ℤ × ℕ) ↦ if p ∈ S then η p else ω p := rfl

/-- Pointwise evaluation of `patchEnv`. -/
@[simp]
theorem patchEnv_apply (S : Finset (ℤ × ℕ)) (ω η : Env) (p : ℤ × ℕ) :
    patchEnv S ω η p = if p ∈ S then η p else ω p := rfl

private theorem measurable_uncurry_patchEnv (S : Finset (ℤ × ℕ)) :
    Measurable (fun q : Env × Env ↦ patchEnv S q.1 q.2) := by
  rw [measurable_pi_iff]
  intro p
  by_cases hp : p ∈ S
  · have heq : (fun q : Env × Env ↦ patchEnv S q.1 q.2 p) = fun q ↦ q.2 p := by
      ext q; simp [hp]
    rw [heq]
    exact (measurable_pi_apply p).comp measurable_snd
  · have heq : (fun q : Env × Env ↦ patchEnv S q.1 q.2 p) = fun q ↦ q.1 p := by
      ext q; simp [hp]
    rw [heq]
    exact (measurable_pi_apply p).comp measurable_fst

/-- Proposal transition kernel refreshing the subset `S : Finset (ℤ × ℕ)` of space-time disorder
sites with independent `Beta(α, β)` draws while keeping all sites outside `S` unchanged. -/
noncomputable def siteResampleKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (S : Finset (ℤ × ℕ)) : ProbabilityTheory.Kernel Env Env where
  toFun ω := (betaEnvMeasure α β).map (patchEnv S ω)
  measurable' := by
    let _ : IsProbabilityMeasure (betaEnvMeasure α β) := isProbabilityMeasure_betaEnvMeasure hα hβ
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have hm : Measurable (fun q : Env × Env ↦ patchEnv S q.1 q.2) :=
      measurable_uncurry_patchEnv S
    have hpre : ∀ ω : Env,
        ((betaEnvMeasure α β).map (patchEnv S ω)) A =
          ∫⁻ η, (Set.indicator A (fun _ ↦ (1 : ℝ≥0∞)) (patchEnv S ω η))
            ∂(betaEnvMeasure α β) := by
      intro ω
      have hmω : Measurable (patchEnv S ω) := hm.comp measurable_prodMk_left
      have hind :
          (patchEnv S ω ⁻¹' A).indicator (fun _ : Env ↦ (1 : ℝ≥0∞)) =
            fun η ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (patchEnv S ω η) := by
        ext η
        by_cases h : patchEnv S ω η ∈ A <;> simp [h]
      rw [Measure.map_apply hmω hA, ← hind, lintegral_indicator (hmω hA),
        setLIntegral_const, one_mul]
    simp_rw [hpre]
    exact ((measurable_const.indicator hA).comp hm).lintegral_prod_right'

/-- Pointwise evaluation of `siteResampleKernel`. -/
@[simp]
theorem siteResampleKernel_apply {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (S : Finset (ℤ × ℕ)) (ω : Env) :
    siteResampleKernel hα hβ S ω = (betaEnvMeasure α β).map (patchEnv S ω) := rfl

/-- `siteResampleKernel hα hβ S` is a Markov kernel for all positive `α, β > 0`. -/
instance instIsMarkovKernelSiteResample {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (S : Finset (ℤ × ℕ)) :
    ProbabilityTheory.IsMarkovKernel (siteResampleKernel hα hβ S) := by
  let _ : IsProbabilityMeasure (betaEnvMeasure α β) := isProbabilityMeasure_betaEnvMeasure hα hβ
  have hm := measurable_uncurry_patchEnv S
  refine ⟨fun ω ↦ ⟨?_⟩⟩
  have hmω : Measurable (patchEnv S ω) := hm.comp measurable_prodMk_left
  rw [siteResampleKernel_apply, Measure.map_apply hmω MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private def swapSubsetEquiv (S : Finset (ℤ × ℕ)) : (Bool × (ℤ × ℕ)) ≃ (Bool × (ℤ × ℕ)) where
  toFun bp := if bp.2 ∈ S then (!bp.1, bp.2) else bp
  invFun bp := if bp.2 ∈ S then (!bp.1, bp.2) else bp
  left_inv bp := by
    rcases bp with ⟨b, p⟩
    by_cases hp : p ∈ S <;> simp [hp]
  right_inv bp := by
    rcases bp with ⟨b, p⟩
    by_cases hp : p ∈ S <;> simp [hp]

private def pairToBool (q : Env × Env) (bp : Bool × (ℤ × ℕ)) : ℝ :=
  if bp.1 then q.2 bp.2 else q.1 bp.2

private def boolToPair (f : Bool × (ℤ × ℕ) → ℝ) : Env × Env :=
  (fun p ↦ f (false, p), fun p ↦ f (true, p))

private theorem measurable_pairToBool : Measurable pairToBool := by
  rw [measurable_pi_iff]
  rintro ⟨b, p⟩
  cases b
  · exact (measurable_pi_apply p).comp measurable_fst
  · exact (measurable_pi_apply p).comp measurable_snd

private theorem measurable_boolToPair : Measurable boolToPair :=
  (Measurable.of_eval fun p ↦ measurable_pi_apply (false, p)).prodMk
    (Measurable.of_eval fun p ↦ measurable_pi_apply (true, p))

private theorem boolToPair_pairToBool (q : Env × Env) : boolToPair (pairToBool q) = q := by
  ext <;> rfl

private theorem pairToBool_boolToPair (f : Bool × (ℤ × ℕ) → ℝ) : pairToBool (boolToPair f) = f := by
  ext ⟨b, p⟩
  cases b <;> rfl

private theorem prod_betaEnvMeasure_map_patchSwap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (S : Finset (ℤ × ℕ)) :
    ((betaEnvMeasure α β).prod (betaEnvMeasure α β)).map
        (fun q : Env × Env ↦ (patchEnv S q.1 q.2, patchEnv S q.2 q.1)) =
      (betaEnvMeasure α β).prod (betaEnvMeasure α β) := by
  let ν := ProbabilityTheory.betaMeasure α β
  let _ : IsProbabilityMeasure ν := ProbabilityTheory.isProbabilityMeasureBeta hα hβ
  let μ := betaEnvMeasure α β
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_betaEnvMeasure hα hβ
  have hprod_bool : (μ.prod μ).map pairToBool =
      Measure.infinitePi (fun _ : Bool × (ℤ × ℕ) ↦ ν) := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    classical
    rw [Measure.map_apply measurable_pairToBool (.pi s.countable_toSet fun _ _ ↦ ht _)]
    let s₀ : Finset (ℤ × ℕ) := (s.filter (fun bp ↦ bp.1 = false)).image Prod.snd
    let s₁ : Finset (ℤ × ℕ) := (s.filter (fun bp ↦ bp.1 = true)).image Prod.snd
    have hpre : pairToBool ⁻¹' ((s : Set (Bool × (ℤ × ℕ))).pi t) =
        ((s₀ : Set (ℤ × ℕ)).pi (fun p ↦ t (false, p))) ×ˢ
          ((s₁ : Set (ℤ × ℕ)).pi (fun p ↦ t (true, p))) := by
      ext ⟨ω, η⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
        pairToBool, s₀, s₁, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro h
        refine ⟨fun p ⟨⟨b, p'⟩, ⟨hmem, hb⟩, hp'⟩ ↦ ?_,
          fun p ⟨⟨b, p'⟩, ⟨hmem, hb⟩, hp'⟩ ↦ ?_⟩
        · subst hp'; simp only at hb; subst hb; simpa using h (false, p') hmem
        · subst hp'; simp only at hb; subst hb; simpa using h (true, p') hmem
      · rintro ⟨h0, h1⟩ ⟨b, p⟩ hbp
        cases b
        · simpa using h0 p ⟨(false, p), ⟨hbp, rfl⟩, rfl⟩
        · simpa using h1 p ⟨(true, p), ⟨hbp, rfl⟩, rfl⟩
    rw [hpre, Measure.prod_prod]
    change μ ((s₀ : Set (ℤ × ℕ)).pi (fun p ↦ t (false, p))) *
        μ ((s₁ : Set (ℤ × ℕ)).pi (fun p ↦ t (true, p))) = _
    dsimp only [μ]
    rw [betaEnvMeasure_def, Measure.infinitePi_pi _ (fun p _ ↦ ht (false, p)),
      Measure.infinitePi_pi _ (fun p _ ↦ ht (true, p))]
    have hpart : (∏ bp ∈ s, ν (t bp)) =
        (∏ bp ∈ s.filter (fun bp ↦ bp.1 = false), ν (t bp)) *
          (∏ bp ∈ s.filter (fun bp ↦ bp.1 = true), ν (t bp)) := by
      have hiff : ∀ bp : Bool × (ℤ × ℕ), ¬ (bp.1 = false) ↔ bp.1 = true := by
        intro ⟨b, p⟩; cases b <;> simp
      simpa only [hiff] using (Finset.prod_filter_mul_prod_filter_not s (fun bp ↦ bp.1 = false)
        (fun bp ↦ ν (t bp))).symm
    rw [hpart]
    congr 1
    · refine (Finset.prod_bij (fun bp _ ↦ bp.2) ?_ ?_ ?_ ?_).symm
      · intro bp hbp
        exact Finset.mem_image_of_mem _ hbp
      · rintro ⟨b₁, p₁⟩ h1 ⟨b₂, p₂⟩ h2 hp
        simp only [Finset.mem_filter] at h1 h2
        simp only at hp
        ext <;> simp [h1.2, h2.2, hp]
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨⟨b, p'⟩, hbp, rfl⟩
        exact ⟨(b, p'), hbp, rfl⟩
      · rintro ⟨b, p⟩ hbp
        simp only [Finset.mem_filter] at hbp
        rw [hbp.2]
    · refine (Finset.prod_bij (fun bp _ ↦ bp.2) ?_ ?_ ?_ ?_).symm
      · intro bp hbp
        exact Finset.mem_image_of_mem _ hbp
      · rintro ⟨b₁, p₁⟩ h1 ⟨b₂, p₂⟩ h2 hp
        simp only [Finset.mem_filter] at h1 h2
        simp only at hp
        ext <;> simp [h1.2, h2.2, hp]
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨⟨b, p'⟩, hbp, rfl⟩
        exact ⟨(b, p'), hbp, rfl⟩
      · rintro ⟨b, p⟩ hbp
        simp only [Finset.mem_filter] at hbp
        rw [hbp.2]
  have hinv : (Measure.infinitePi (fun _ : Bool × (ℤ × ℕ) ↦ ν)).map
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (swapSubsetEquiv S)) =
      Measure.infinitePi (fun _ : Bool × (ℤ × ℕ) ↦ ν) :=
    Measure.infinitePi_map_piCongrLeft (fun _ ↦ ν) (swapSubsetEquiv S)
  let σ : (Bool × (ℤ × ℕ) → ℝ) → (Bool × (ℤ × ℕ) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (swapSubsetEquiv S)
  have hσ_meas : Measurable σ :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (swapSubsetEquiv S)).measurable
  have hconj :
      (fun q : Env × Env ↦ (patchEnv S q.1 q.2, patchEnv S q.2 q.1)) =
        boolToPair ∘ σ ∘ pairToBool := by
    funext ⟨ω, η⟩
    refine Prod.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_)
    · by_cases hp : p ∈ S <;>
        simp [boolToPair, pairToBool, σ, swapSubsetEquiv, MeasurableEquiv.piCongrLeft,
          Equiv.piCongrLeft, hp]
    · by_cases hp : p ∈ S <;>
        simp [boolToPair, pairToBool, σ, swapSubsetEquiv, MeasurableEquiv.piCongrLeft,
          Equiv.piCongrLeft, hp]
  have hid_comp : boolToPair ∘ pairToBool = id := funext boolToPair_pairToBool
  rw [hconj, ← Measure.map_map measurable_boolToPair (hσ_meas.comp measurable_pairToBool),
    ← Measure.map_map hσ_meas measurable_pairToBool,
    hprod_bool, hinv, ← hprod_bool,
    Measure.map_map measurable_boolToPair measurable_pairToBool, hid_comp, Measure.map_id]

/-- The finite-subset site-resampling proposal kernel `siteResampleKernel hα hβ S` is reversible
with respect to the i.i.d. Beta disorder measure `betaEnvMeasure α β`. -/
theorem isReversible_siteResampleKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (S : Finset (ℤ × ℕ)) :
    (siteResampleKernel hα hβ S).IsReversible (betaEnvMeasure α β) := by
  let μ := betaEnvMeasure α β
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_betaEnvMeasure hα hβ
  let _ : ProbabilityTheory.IsMarkovKernel (siteResampleKernel hα hβ S) :=
    instIsMarkovKernelSiteResample hα hβ S
  let Φ : Env × Env → Env × Env := fun q ↦ (q.1, patchEnv S q.1 q.2)
  have hΦ : Measurable Φ := measurable_fst.prodMk (measurable_uncurry_patchEnv S)
  have hcompProd : μ ⊗ₘ (siteResampleKernel hα hβ S) = (μ.prod μ).map Φ := by
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.compProd_apply_prod hA hB, Measure.map_apply hΦ (hA.prod hB)]
    have hpre : Φ ⁻¹' (A ×ˢ B) = {q : Env × Env | q.1 ∈ A ∧ patchEnv S q.1 q.2 ∈ B} := rfl
    have hpre_meas : MeasurableSet {q : Env × Env | q.1 ∈ A ∧ patchEnv S q.1 q.2 ∈ B} :=
      hΦ (hA.prod hB)
    rw [hpre, Measure.prod_apply hpre_meas]
    have hsec : ∀ ω : Env,
        μ (Prod.mk ω ⁻¹' {q : Env × Env | q.1 ∈ A ∧ patchEnv S q.1 q.2 ∈ B}) =
          A.indicator (fun ω' ↦ siteResampleKernel hα hβ S ω' B) ω := by
      intro ω
      by_cases hω : ω ∈ A
      · have heq : Prod.mk ω ⁻¹' {q : Env × Env | q.1 ∈ A ∧ patchEnv S q.1 q.2 ∈ B} =
            patchEnv S ω ⁻¹' B := by
          ext η; simp [hω]
        have hmω : Measurable (patchEnv S ω) :=
          (measurable_uncurry_patchEnv S).comp measurable_prodMk_left
        rw [heq, Set.indicator_of_mem hω, siteResampleKernel_apply, Measure.map_apply hmω hB]
      · have heq : Prod.mk ω ⁻¹' {q : Env × Env | q.1 ∈ A ∧ patchEnv S q.1 q.2 ∈ B} = ∅ := by
          ext η; simp [hω]
        rw [heq, measure_empty, Set.indicator_of_notMem hω]
    simp_rw [hsec]
    rw [lintegral_indicator hA]
  refine ProbabilityTheory.isReversible_of_map_swap_compProd ?_
  rw [hcompProd, Measure.map_map measurable_swap hΦ]
  let τ : Env × Env → Env × Env := fun q ↦ (patchEnv S q.1 q.2, patchEnv S q.2 q.1)
  have hτ_meas : Measurable τ :=
    (measurable_uncurry_patchEnv S).prodMk
      ((measurable_uncurry_patchEnv S).comp measurable_swap)
  have hcomp : Prod.swap ∘ Φ = Φ ∘ τ := by
    funext ⟨ω, η⟩
    refine Prod.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_)
    · by_cases hp : p ∈ S <;> simp [Φ, τ, hp]
    · by_cases hp : p ∈ S <;> simp [Φ, τ, hp]
  rw [hcomp, ← Measure.map_map hΦ hτ_meas, prod_betaEnvMeasure_map_patchSwap hα hβ S]

/-! ### 4. Multi-histogram overlapping-window normalization ratio recovery (Sec. IV.B & App. B) -/

/-- Two-temperature overlap identity: for any measurable `H`-window `S : Set ℝ`, the rescaled
expectations `W(θ₁) ∫_{H⁻¹(S)} exp(θ₁ H) dq_{θ₁}` and `W(θ₂) ∫_{H⁻¹(S)} exp(θ₂ H) dq_{θ₂}`
both equal `(betaEnvMeasure α β).real (H⁻¹(S))`. -/
theorem tiltPartitionReal_mul_setIntegral_eq
    {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ)))
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ < α) (hθ₂ : θ₂ < α)
    {S : Set ℝ} (hS : MeasurableSet S) :
    tiltPartitionReal α β ξ T θ₁ *
        ∫ ω in quenchedH ξ T ⁻¹' S, Real.exp (θ₁ * quenchedH ξ T ω)
          ∂(tiltedEnvMeasure α β ξ T θ₁) =
      tiltPartitionReal α β ξ T θ₂ *
        ∫ ω in quenchedH ξ T ⁻¹' S, Real.exp (θ₂ * quenchedH ξ T ω)
          ∂(tiltedEnvMeasure α β ξ T θ₂) := by
  rw [← betaEnvMeasure_real_preimage_quenchedH hα hβ hT hξ hθ₁ hS,
    ← betaEnvMeasure_real_preimage_quenchedH hα hβ hT hξ hθ₂ hS]

private lemma betaEnvMeasure_real_pos_of_tiltedEnvMeasure_real_pos
    {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β) {T : ℕ} {θ : ℝ}
    {E : Set Env} (hE : MeasurableSet E)
    (hpos : 0 < (tiltedEnvMeasure α β ξ T θ).real E) :
    0 < (betaEnvMeasure α β).real E := by
  let _ : IsProbabilityMeasure (betaEnvMeasure α β) := isProbabilityMeasure_betaEnvMeasure hα hβ
  rw [tiltedEnvMeasure_def,
    ProbabilityTheory.normalizedDensityMeasure_real_apply _ _ hE] at hpos
  have hnum_pos : 0 < (∫⁻ ω in E, tiltWeight ξ T θ ω ∂(betaEnvMeasure α β)).toReal :=
    pos_of_mul_pos_left hpos (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have hlint_pos : 0 < ∫⁻ ω in E, tiltWeight ξ T θ ω ∂(betaEnvMeasure α β) :=
    (ENNReal.toReal_pos_iff.mp hnum_pos).1
  have hE_ne : betaEnvMeasure α β E ≠ 0 := by
    intro h0
    rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure] at hlint_pos
    exact lt_irrefl 0 hlint_pos
  exact ENNReal.toReal_pos hE_ne (measure_ne_top _ E)

/-- Exact partition-function ratio recovery on an overlapping observable window `S : Set ℝ`:
whenever `S` has positive probability under `q_{θ₂}`, `W(θ₁) / W(θ₂)` is recovered from the ratio
of overlapping expectations of `exp(θ₂ H)` and `exp(θ₁ H)`. -/
theorem tiltPartitionReal_div_eq
    {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ)))
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ < α) (hθ₂ : θ₂ < α)
    {S : Set ℝ} (hS : MeasurableSet S)
    (hpos₂ : 0 < (tiltedEnvMeasure α β ξ T θ₂).real (quenchedH ξ T ⁻¹' S)) :
    tiltPartitionReal α β ξ T θ₁ / tiltPartitionReal α β ξ T θ₂ =
      (∫ ω in quenchedH ξ T ⁻¹' S, Real.exp (θ₂ * quenchedH ξ T ω)
          ∂(tiltedEnvMeasure α β ξ T θ₂)) /
        (∫ ω in quenchedH ξ T ⁻¹' S, Real.exp (θ₁ * quenchedH ξ T ω)
          ∂(tiltedEnvMeasure α β ξ T θ₁)) := by
  have hE : MeasurableSet (quenchedH ξ T ⁻¹' S) := measurable_quenchedH ξ T hS
  have hP_pos : 0 < (betaEnvMeasure α β).real (quenchedH ξ T ⁻¹' S) :=
    betaEnvMeasure_real_pos_of_tiltedEnvMeasure_real_pos hα hβ hE hpos₂
  have hW₂_ne : tiltPartitionReal α β ξ T θ₂ ≠ 0 := (tiltPartitionReal_pos hα hβ hT hξ hθ₂).ne'
  have hprod_eq := tiltPartitionReal_mul_setIntegral_eq hα hβ hT hξ hθ₁ hθ₂ hS
  have hI₁_ne :
      (∫ ω in quenchedH ξ T ⁻¹' S, Real.exp (θ₁ * quenchedH ξ T ω)
        ∂(tiltedEnvMeasure α β ξ T θ₁)) ≠ 0 := by
    intro h0
    rw [betaEnvMeasure_real_preimage_quenchedH hα hβ hT hξ hθ₁ hS, h0, mul_zero] at hP_pos
    exact lt_irrefl 0 hP_pos
  rw [div_eq_div_iff hW₂_ne hI₁_ne]
  exact hprod_eq.trans (mul_comm _ _)

/-- Neighboring ratio recovery step along a temperature ladder `θ : Fin (N + 1) → ℝ` with
overlapping `H`-windows `S : Fin N → Set ℝ`. -/
theorem tiltPartitionReal_ladder_ratio
    {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ))) {N : ℕ}
    (θ : Fin (N + 1) → ℝ) (S : Fin N → Set ℝ)
    (hθα : ∀ j : Fin (N + 1), θ j < α)
    (hS : ∀ i : Fin N, MeasurableSet (S i))
    (hpos_next : ∀ i : Fin N,
      0 < (tiltedEnvMeasure α β ξ T (θ i.succ)).real (quenchedH ξ T ⁻¹' (S i)))
    (i : Fin N) :
    tiltPartitionReal α β ξ T (θ i.castSucc) / tiltPartitionReal α β ξ T (θ i.succ) =
      (∫ ω in quenchedH ξ T ⁻¹' (S i), Real.exp (θ i.succ * quenchedH ξ T ω)
          ∂(tiltedEnvMeasure α β ξ T (θ i.succ))) /
        (∫ ω in quenchedH ξ T ⁻¹' (S i), Real.exp (θ i.castSucc * quenchedH ξ T ω)
          ∂(tiltedEnvMeasure α β ξ T (θ i.castSucc))) :=
  tiltPartitionReal_div_eq hα hβ hT hξ (hθα i.castSucc) (hθα i.succ) (hS i) (hpos_next i)

/-- Telescoping recovery of the absolute normalization constants `W(θ_k)` along a temperature
ladder `θ : Fin (N + 1) → ℝ` anchored at `θ 0 = 0` (`W(0) = 1`) from overlapping-window
expectation ratios. -/
theorem tiltPartitionReal_ladder_eq_prod
    {α β ξ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {T : ℕ} (hT : 0 < T) (hξ : ξ < Real.sqrt (2 * (T : ℝ))) {N : ℕ}
    (θ : Fin (N + 1) → ℝ) (hθ0 : θ 0 = 0) (S : Fin N → Set ℝ)
    (hθα : ∀ j : Fin (N + 1), θ j < α)
    (hS : ∀ i : Fin N, MeasurableSet (S i))
    (hpos_next : ∀ i : Fin N,
      0 < (tiltedEnvMeasure α β ξ T (θ i.succ)).real (quenchedH ξ T ⁻¹' (S i)))
    (k : ℕ) (hk : k ≤ N) :
    tiltPartitionReal α β ξ T (θ ⟨k, Nat.lt_succ_of_le hk⟩) =
      ∏ j ∈ Finset.range k,
        if hj : j < N then
          (∫ ω in quenchedH ξ T ⁻¹' (S ⟨j, hj⟩),
              Real.exp (θ ⟨j, Nat.lt_succ_of_lt hj⟩ * quenchedH ξ T ω)
                ∂(tiltedEnvMeasure α β ξ T (θ ⟨j, Nat.lt_succ_of_lt hj⟩))) /
            (∫ ω in quenchedH ξ T ⁻¹' (S ⟨j, hj⟩),
              Real.exp (θ ⟨j + 1, Nat.succ_lt_succ hj⟩ * quenchedH ξ T ω)
                ∂(tiltedEnvMeasure α β ξ T (θ ⟨j + 1, Nat.succ_lt_succ hj⟩)))
        else 1 := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    have hzero : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) = 0 := rfl
    rw [hzero, hθ0, tiltPartitionReal_zero hα hβ T]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih (Nat.le_of_succ_le hk)]
    have hkN : k < N := hk
    rw [dite_eq_left hkN]
    let idx : Fin N := ⟨k, hkN⟩
    have hstep := tiltPartitionReal_ladder_ratio hα hβ hT hξ θ S hθα hS hpos_next idx
    have hW_curr_ne : tiltPartitionReal α β ξ T (θ idx.castSucc) ≠ 0 :=
      (tiltPartitionReal_pos hα hβ hT hξ (hθα idx.castSucc)).ne'
    have hstep_inv :
        tiltPartitionReal α β ξ T (θ idx.succ) / tiltPartitionReal α β ξ T (θ idx.castSucc) =
          (∫ ω in quenchedH ξ T ⁻¹' (S idx),
              Real.exp (θ idx.castSucc * quenchedH ξ T ω)
                ∂(tiltedEnvMeasure α β ξ T (θ idx.castSucc))) /
            (∫ ω in quenchedH ξ T ⁻¹' (S idx),
              Real.exp (θ idx.succ * quenchedH ξ T ω)
                ∂(tiltedEnvMeasure α β ξ T (θ idx.succ))) := by
      rw [← inv_div, hstep, inv_div]
    have hcast : (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (N + 1)) = idx.castSucc := by
      ext; rfl
    have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) = idx.succ := by
      ext; rfl
    rw [hcast, hsucc, ← hstep_inv, mul_div_cancel₀ _ hW_curr_ne]

end Papers.arxiv_2307_15041
