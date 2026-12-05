module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   Nikolai P. Pogorelov, "Optimal Risk Policies and Periodic Dividend Strategies for an Insurance
   Company" (arXiv: "An Optimal Periodic Dividend and Risk Control Problem for an Insurance
   Company"), arXiv:2312.17131v1, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.ArrivalTimeChange
public import Papers.arxiv_2312_17131.ProblemSetup
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.Probability.PointProcess.OccurrenceTime.Basic
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
public import TauCeti.Probability.Renewal.ArrivalMeasure

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime

/-!
# Poisson Compensator Identity and Renewal Arrival Representation

This module establishes the Poisson point-process machinery needed for the verification theorem of
Kelbert, Moreno-Franco, and Pogorelov (`arXiv:2312.17131v1`), under standard Lean axioms:

1. **Compensator expectation identity**: for any bounded, adapted, almost surely left-continuous
   integrand `H`, the stochastic integral `\int_{[0, t]} H_s dN^\gamma_s` is `P`-integrable with
   expectation `\gamma \mathbb{E}[\int_0^t H_s ds]`.
2. **Adapted dyadic left-Riemann integral**: an `ℋ`-adapted approximation
   `leftRiemannPoissonIntegral` to `dividendProcess Nγ ν` on arbitrary raw filtrations `ℋ`.
3. **Renewal arrival decomposition**: almost-sure strict monotonicity, divergence to `\infty`, and
   finite-sum evaluation of integrals against `N^\gamma` at its ordered arrival times.

## Main declarations

* `arrivalTime`, `arrivalTime_def`, `arrivalTime_zero`, `arrivalTime_succ`.
* `IsGoodPoissonPath`, `IsBrownianPoissonSetup.ae_isGoodPoissonPath`.
* `integral_poisson_eq_gamma_integral`: Poisson compensator expectation identity.
* `leftRiemannPoissonIntegral`, `adapted_leftRiemannPoissonIntegral`,
  `ae_eq_dividendProcess_leftRiemannPoissonIntegral`.

## Source correspondence

* `OPR_one_barrier_claims_12_12_23.tex`: Section `\ref{S2}`,
  verification identity `\eqref{ver2}` (lines 334–339).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2312_17131

/-! ### 1. Ordered Poisson Arrival Times and Pathwise Finite-Sum Decomposition -/

section RenewalRepresentation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Ordered jump epoch `S_k(\omega)` of `N_\gamma(\omega)`, with `S_0(\omega) = 0` and
`S_{k+1}(\omega)` given by the `k`-th occurrence time of `N_\gamma(\omega)`. -/
def arrivalTime (Nγ : Ω → Measure ℝ≥0) : ℕ → Ω → ℝ≥0
  | 0, _ => 0
  | k + 1, ω => ((Nγ ω).occurrenceTime k).toNNReal

/-- Definitional unfolding lemma for `arrivalTime`. -/
theorem arrivalTime_def (Nγ : Ω → Measure ℝ≥0) :
    arrivalTime Nγ = fun
      | 0, _ => 0
      | k + 1, ω => ((Nγ ω).occurrenceTime k).toNNReal := rfl

/-- Initial arrival epoch `S_0(\omega) = 0`. -/
@[simp, grind =]
theorem arrivalTime_zero (Nγ : Ω → Measure ℝ≥0) (ω : Ω) : arrivalTime Nγ 0 ω = 0 := rfl

/-- Positive arrival epoch `S_{k+1}(\omega)` as the `k`-th occurrence time in `ℝ≥0`. -/
@[simp, grind =]
theorem arrivalTime_succ (Nγ : Ω → Measure ℝ≥0) (k : ℕ) (ω : Ω) :
    arrivalTime Nγ (k + 1) ω = ((Nγ ω).occurrenceTime k).toNNReal := rfl

/-- Pathwise regularity bundle for a realization `N_\gamma(\omega)` of a homogeneous Poisson
process: local finiteness, integrality, no atom at `0`, strictly increasing arrival epochs tending
to `\infty`, and Dirac series representation. -/
structure IsGoodPoissonPath (Nγ : Ω → Measure ℝ≥0) (ω : Ω) : Prop where
  isLocallyFinite : ∀ t : ℝ≥0, (Nγ ω) (Set.Iic t) < ∞
  integerValued : (Nγ ω).IsIntegerValued
  singleton_zero : (Nγ ω) {0} = 0
  occurrenceTime_pos_lt_top : ∀ k : ℕ, 0 < (Nγ ω).occurrenceTime k ∧
    (Nγ ω).occurrenceTime k < ∞
  strictMono_arrival : StrictMono (fun k ↦ arrivalTime Nγ k ω)
  tendsto_arrival : Tendsto (fun k ↦ arrivalTime Nγ k ω) atTop atTop
  eq_renewalArrivalMeasure :
    Nγ ω = renewalArrivalMeasure (fun n ω' ↦ (Nγ ω').interarrivalTime n) ω

/-- Extract a `MeasureTheory.IsLocallyFiniteMeasure` instance from `IsGoodPoissonPath`. -/
theorem IsGoodPoissonPath.isLocallyFiniteMeasure {Nγ : Ω → Measure ℝ≥0} {ω : Ω}
    (h : IsGoodPoissonPath Nγ ω) : IsLocallyFiniteMeasure (Nγ ω) :=
  ⟨fun t ↦ ⟨Set.Iio (t + 1), Iio_mem_nhds (lt_add_one t),
    (measure_mono Set.Iio_subset_Iic_self).trans_lt (h.isLocallyFinite (t + 1))⟩⟩

private lemma arrivalTime_eq_renewalArrival {Nγ : Ω → Measure ℝ≥0} {ω : Ω}
    (hN : Nγ ω = renewalArrivalMeasure (fun n ω' ↦ (Nγ ω').interarrivalTime n) ω) (k : ℕ) :
    arrivalTime Nγ k ω = arrival (fun n ω' ↦ (Nγ ω').interarrivalTime n) k ω := by
  cases k with
  | zero => simp
  | succ k =>
    rw [arrivalTime_succ, hN, occurrenceTime_renewalArrivalMeasure, ENNReal.toNNReal_coe]

/-- Almost every realization of a homogeneous Poisson random measure with positive rate satisfies
`IsGoodPoissonPath`. -/
theorem IsBrownianPoissonSetup.ae_isGoodPoissonPath {ℋ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0} {γPos : ℝ≥0} (hγPos : 0 < γPos)
    {P : Measure Ω} (hSetup : IsBrownianPoissonSetup ℋ W Nγ γPos P) :
    ∀ᵐ ω ∂P, IsGoodPoissonPath Nγ ω := by
  let γR : ℝ := (γPos : ℝ)
  have hγR : 0 < γR := NNReal.coe_pos.mpr hγPos
  have hcoe : ENNReal.ofReal γR = (γPos : ℝ≥0∞) := by simp [γR]
  have hPois : IsPoissonRandomMeasure P Nγ (ENNReal.ofReal γR • nnvolume) :=
    hcoe.symm ▸ hSetup.isPoisson
  have : IsLocallyFiniteMeasure ((γPos : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  let T : ℕ → Ω → ℝ≥0 := fun n ω ↦ (Nγ ω).interarrivalTime n
  have hT_pos : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < T n ω := by
    rw [ae_all_iff]
    intro n
    have hlaw := hPois.hasLaw_coe_interarrivalTime hγR n
    have hae : ∀ᵐ ω ∂P, (0 : ℝ) < (T n ω : ℝ) :=
      (hlaw.ae_iff measurableSet_Ioi.mem).mpr (ae_pos_expMeasure γR)
    exact hae.mono fun ω hω ↦ NNReal.coe_pos.mp hω
  filter_upwards [hSetup.isPoisson.ae_isLocallyFiniteMeasure, hSetup.isPoisson.ae_isIntegerValued,
    hSetup.isPoisson.ae_forall_occurrenceTime_pos_lt_top hγPos,
    hPois.ae_eq_renewalArrivalMeasure_interarrivalTime hγR, hT_pos]
    with ω hlf hint hocc hren hpos
  have : IsLocallyFiniteMeasure (Nγ ω) := hlf
  have h0 : (Nγ ω) {0} = 0 := by
    rw [hren]
    exact renewalArrivalMeasure_singleton_zero T (hpos 0)
  have hsm_succ : StrictMono (fun k ↦ arrival T (k + 1) ω) :=
    strictMono_arrival_succ T (fun n ↦ hpos (n + 1))
  have hsm_arr : StrictMono (fun k ↦ arrival T k ω) := by
    intro a b hab
    cases a with
    | zero =>
      cases b with
      | zero => exact absurd hab (lt_irrefl 0)
      | succ b =>
        have h1 : arrival T 0 ω < arrival T 1 ω := by simpa [arrival_succ] using hpos 0
        rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb
        · exact h1
        · exact h1.trans (hsm_succ hb)
    | succ a =>
      cases b with
      | zero => exact absurd hab (Nat.not_lt_zero _)
      | succ b => exact hsm_succ (Nat.succ_lt_succ_iff.mp hab)
  have hsm : StrictMono (fun k ↦ arrivalTime Nγ k ω) := by
    intro a b hab
    dsimp only
    rw [arrivalTime_eq_renewalArrival hren a, arrivalTime_eq_renewalArrival hren b]
    exact hsm_arr hab
  have htend_arr : Tendsto (fun k ↦ arrival T k ω) atTop atTop :=
    (isLocallyFiniteMeasure_renewalArrivalMeasure_iff T ω).mp (hren ▸ hlf)
  have htend : Tendsto (fun k ↦ arrivalTime Nγ k ω) atTop atTop :=
    htend_arr.congr fun k ↦ (arrivalTime_eq_renewalArrival hren k).symm
  exact ⟨fun t ↦ measure_Iic_lt_top, hint, h0, hocc, hsm, htend, hren⟩

/-- For a good Poisson realization, every positive arrival epoch `S_{k+1}(\omega)` lies strictly
above `t` once `k > \lfloor N_\gamma(\omega)((0, t]) \rfloor_+`. -/
theorem IsGoodPoissonPath.lt_arrivalTime_succ {Nγ : Ω → Measure ℝ≥0} {ω : Ω}
    (h : IsGoodPoissonPath Nγ ω) (t : ℝ≥0) {k : ℕ}
    (hk : ⌊(Nγ ω).real (Set.Ioc 0 t)⌋₊ < k) :
    t < arrivalTime Nγ (k + 1) ω := by
  by_contra hle
  push Not at hle
  let T : ℕ → Ω → ℝ≥0 := fun n ω' ↦ (Nγ ω').interarrivalTime n
  have hren := h.eq_renewalArrivalMeasure
  have hle' : arrival T (k + 1) ω ≤ t := by
    rwa [← arrivalTime_eq_renewalArrival hren (k + 1)]
  have hcount : ((k + 1 : ℕ) : ℝ≥0∞) ≤ (Nγ ω) (Set.Ioc 0 t) := by
    rw [hren, renewalArrivalMeasure_Ioc T (by
      have h1 := h.strictMono_arrival zero_lt_one
      dsimp only at h1
      rw [arrivalTime_zero, arrivalTime_eq_renewalArrival hren 1, arrival_succ, arrival_zero,
        zero_add] at h1
      exact h1)]
    exact (natCast_le_renewalCount_iff (T := T) (n := k + 1)).2 hle'
  have : IsLocallyFiniteMeasure (Nγ ω) := h.isLocallyFiniteMeasure
  have hfin : (Nγ ω) (Set.Ioc 0 t) ≠ ∞ := measure_Ioc_lt_top.ne
  have hle_real : ((k + 1 : ℕ) : ℝ) ≤ (Nγ ω).real (Set.Ioc 0 t) := by
    rw [measureReal_def, ← ENNReal.toReal_natCast (k + 1)]
    exact ENNReal.toReal_mono hfin hcount
  have hk_le : k + 1 ≤ ⌊(Nγ ω).real (Set.Ioc 0 t)⌋₊ :=
    Nat.le_floor hle_real
  omega

/-- Finite-sum formula for `\int_{[0, t]} f(s) dN_\gamma(\omega)(s)` on any good Poisson path. -/
theorem IsGoodPoissonPath.integral_Iic_eq_sum {Nγ : Ω → Measure ℝ≥0} {ω : Ω}
    (h : IsGoodPoissonPath Nγ ω) (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    (∫ s in Set.Iic t, f s ∂(Nγ ω)) =
      ∑ k ∈ Finset.range (⌊(Nγ ω).real (Set.Ioc 0 t)⌋₊ + 1),
        if arrivalTime Nγ (k + 1) ω ≤ t then f (arrivalTime Nγ (k + 1) ω) else 0 := by
  have : IsLocallyFiniteMeasure (Nγ ω) := h.isLocallyFiniteMeasure
  let K : ℕ := ⌊(Nγ ω).real (Set.Ioc 0 t)⌋₊ + 1
  let g : ℝ≥0 → ℝ := (Set.Iic t).indicator f
  have hsupp : ∀ k : ℕ, k ∉ Finset.range K → g (arrivalTime Nγ (k + 1) ω) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    exact indicator_of_notMem (Set.notMem_Iic.mpr (h.lt_arrivalTime_succ t hk)) f
  have hdirac (k : ℕ) : Integrable g (Measure.dirac (arrivalTime Nγ (k + 1) ω)) :=
    integrable_dirac (by norm_num)
  have hsumm : Summable (fun k : ℕ ↦ ∫ s, ‖g s‖ ∂Measure.dirac (arrivalTime Nγ (k + 1) ω)) := by
    refine summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦ ?_
    rw [integral_dirac, norm_eq_zero, hsupp k hk]
  have hint_sum : Integrable g (Measure.sum fun k : ℕ ↦ Measure.dirac (arrivalTime Nγ (k + 1) ω)) :=
    integrable_sum_measure hdirac hsumm
  have hsum_eq : Nγ ω = Measure.sum (fun k : ℕ ↦ Measure.dirac (arrivalTime Nγ (k + 1) ω)) := by
    rw [h.eq_renewalArrivalMeasure, renewalArrivalMeasure_def]
    congr 1 with k
    rw [arrivalTime_eq_renewalArrival h.eq_renewalArrivalMeasure (k + 1)]
  rw [← integral_indicator measurableSet_Iic]
  change (∫ s, g s ∂(Nγ ω)) =
    ∑ k ∈ Finset.range K, if arrivalTime Nγ (k + 1) ω ≤ t then f (arrivalTime Nγ (k + 1) ω) else 0
  rw [hsum_eq, integral_sum_measure hint_sum]
  simp_rw [integral_dirac]
  rw [tsum_eq_sum hsupp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [g]
  by_cases hle : arrivalTime Nγ (k + 1) ω ≤ t
  · rw [indicator_of_mem hle, ite_eq_left hle]
  · rw [indicator_of_notMem hle, ite_eq_right hle]

/-- Finite-sum formula for `\int_{[0, t)} f(s) dN_\gamma(\omega)(s)` on any good Poisson path. -/
theorem IsGoodPoissonPath.integral_Iio_eq_sum {Nγ : Ω → Measure ℝ≥0} {ω : Ω}
    (h : IsGoodPoissonPath Nγ ω) (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    (∫ s in Set.Iio t, f s ∂(Nγ ω)) =
      ∑ k ∈ Finset.range (⌊(Nγ ω).real (Set.Ioc 0 t)⌋₊ + 1),
        if arrivalTime Nγ (k + 1) ω < t then f (arrivalTime Nγ (k + 1) ω) else 0 := by
  have hrewrite : (∫ s in Set.Iio t, f s ∂(Nγ ω)) =
      ∫ s in Set.Iic t, (Set.Iio t).indicator f s ∂(Nγ ω) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Iic,
      Set.indicator_indicator, Set.inter_eq_right.mpr Set.Iio_subset_Iic_self]
  rw [hrewrite, h.integral_Iic_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hlt : arrivalTime Nγ (k + 1) ω < t
  · rw [ite_eq_left hlt.le, ite_eq_left hlt, indicator_of_mem hlt]
  · rw [ite_eq_right hlt]
    split_ifs with hle
    · exact indicator_of_notMem hlt f
    · rfl

end RenewalRepresentation

/-! ### 2. Compensator Expectation Identity -/

section CompensatorIdentity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma integral_Ioc_eq_integral_Iic_of_singleton_zero {μ : Measure ℝ≥0} {t : ℝ≥0}
    (h0 : μ {0} = 0) (f : ℝ≥0 → ℝ) :
    (∫ s in Set.Ioc 0 t, f s ∂μ) = ∫ s in Set.Iic t, f s ∂μ := by
  have hae : (Set.Ioc 0 t : Set ℝ≥0) =ᵐ[μ] (Set.Iic t : Set ℝ≥0) := by
    rw [ae_eq_set]
    constructor
    · rw [Set.sdiff_eq_empty.mpr Set.Ioc_subset_Iic_self, measure_empty]
    · have hdiff : Set.Iic t \ Set.Ioc 0 t = {0} := by
        ext s
        by_cases hs : s = 0 <;> simp [hs, pos_iff_ne_zero]
      rw [hdiff, h0]
  rw [Measure.restrict_congr_set hae]

private lemma sum_indicator_Ioc_eq_on_Ioc {t : ℝ≥0} (m : ℕ) (grid : ℕ → ℝ≥0)
    (hmono : Monotone grid) (h0 : grid 0 = 0) (hlast : grid (2 ^ m) = t)
    (c : ℕ → ℝ) :
    (Set.Ioc 0 t).indicator (fun s ↦ ∑ k ∈ Finset.range (2 ^ m),
      (Set.Ioc (grid k) (grid (k + 1))).indicator (fun _ ↦ c k) s) =
    fun s ↦ ∑ k ∈ Finset.range (2 ^ m),
      (Set.Ioc (grid k) (grid (k + 1))).indicator (fun _ ↦ c k) s := by
  ext s
  by_cases hs : s ∈ Set.Ioc 0 t
  · rw [indicator_of_mem hs]
  · rw [indicator_of_notMem hs]
    refine (Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (fun hsk ↦ hs ?_) _).symm
    exact Set.Ioc_subset_Ioc (h0 ▸ hmono (Nat.zero_le k))
      (hlast ▸ hmono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) hsk

private lemma integral_poisson_step_interval {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γPos : ℝ≥0} {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γPos P)
    {a b : ℝ≥0} (hab : a ≤ b) {ξ : Ω → ℝ}
    (hξ_meas : Measurable[ℋ.ambientNullAugmentation P a] ξ)
    (hξ_bdd : ∃ C : ℝ, ∀ ω, |ξ ω| ≤ C) :
    Integrable (fun ω ↦ ξ ω * (Nγ ω).real (Set.Ioc a b)) P ∧
      ∫ ω, ξ ω * (Nγ ω).real (Set.Ioc a b) ∂P =
        (γPos : ℝ) * ∫ ω, ξ ω * ((b - a : ℝ≥0) : ℝ) ∂P := by
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  have : IsLocallyFiniteMeasure ((γPos : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  obtain ⟨C, hC⟩ := hξ_bdd
  let cnt : Ω → ℝ := fun ω ↦ (Nγ ω).real (Set.Ioc a b)
  have hcnt_law : HasLaw cnt ((poissonMeasure (γPos * (b - a))).map (Nat.cast : ℕ → ℝ)) P := by
    have hnat : HasLaw (fun ω ↦ ⌊(Nγ ω (Set.Ioc a b)).toNNReal⌋₊)
        (poissonMeasure (γPos * (b - a))) P := by
      simpa only [smul_nnvolume_Ioc, ENNReal.toNNReal_coe] using
        hSetup.isPoisson.hasLaw_nat_count_Ioc a b
    refine ((hasLaw_map (P := poissonMeasure (γPos * (b - a)))
      (X := (Nat.cast : ℕ → ℝ)) (measurable_of_countable _).aemeasurable).fun_comp
      hnat).congr ?_
    filter_upwards [hSetup.isPoisson.ae_exists_eq_natCast (A := Set.Ioc a b)
      measurableSet_Ioc measure_Ioc_lt_top] with ω ⟨k, hk⟩
    simp [cnt, measureReal_def, hk]
  have hcnt_int : Integrable cnt P :=
    memLp_one_iff_integrable.mp <|
      (IdentDistrib.mk measurable_id.aemeasurable hcnt_law.aemeasurable
        (by rw [Measure.map_id, hcnt_law.map_eq])).memLp_snd
        (memLp_id_map_cast_poissonMeasure (γPos * (b - a)) 1)
  have hcnt_exp : ∫ ω, cnt ω ∂P = (γPos : ℝ) * ((b - a : ℝ≥0) : ℝ) := by
    simpa [NNReal.coe_mul] using integral_of_hasLaw_map_cast_poissonMeasure hcnt_law
  have hξ_int : Integrable ξ P :=
    Integrable.of_bound
      (hξ_meas.mono ((ℋ.ambientNullAugmentation P).le a) le_rfl).aestronglyMeasurable
      C (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)
  have hindep_ms : Indep
      (MeasurableSpace.comap (fun ω ↦ (Nγ ω).restrict (Set.Ioc a b)) inferInstance)
      (ℋ.ambientNullAugmentation P a) P := by
    rw [Indep_iff]
    intro s t hs ht
    obtain ⟨_, t₀, ht₀, hst⟩ :=
      (ℋ.measurableSet_ambientNullAugmentation_iff P a t).mp ht
    obtain ⟨hst1, hst2⟩ := ae_eq_set.1 hst
    have hinter1 : P ((s ∩ t) \ (s ∩ t₀)) = 0 :=
      measure_mono_null (t := t \ t₀) (fun _ hω ↦ ⟨hω.1.2, fun h ↦ hω.2 ⟨hω.1.1, h⟩⟩) hst1
    have hinter2 : P ((s ∩ t₀) \ (s ∩ t)) = 0 :=
      measure_mono_null (t := t₀ \ t) (fun _ hω ↦ ⟨hω.1.2, fun h ↦ hω.2 ⟨hω.1.1, h⟩⟩) hst2
    have hinter_ae : (s ∩ t : Set Ω) =ᵐ[P] (s ∩ t₀ : Set Ω) := ae_eq_set.2 ⟨hinter1, hinter2⟩
    rw [measure_congr hinter_ae,
      (Indep_iff _ _ _).1 (hSetup.indep_N_Ioc hab) s t₀ hs ht₀, measure_congr hst]
  have hcnt_comap : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Nγ ω).restrict (Set.Ioc a b)) inferInstance] cnt := by
    have hrew : cnt = (fun μ : Measure ℝ≥0 ↦ μ.real (Set.Ioc a b)) ∘
        (fun ω ↦ (Nγ ω).restrict (Set.Ioc a b)) := by
      ext ω
      simp [cnt, measureReal_def, Measure.restrict_apply measurableSet_Ioc]
    rw [hrew]
    exact ((Measure.measurable_coe measurableSet_Ioc).ennreal_toReal).comp
      (measurable_iff_comap_le.mpr le_rfl)
  have hindep : IndepFun ξ cnt P :=
    indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t hs ht ↦ by
      rw [Set.inter_comm]
      exact ((Indep_iff _ _ _).1 hindep_ms (cnt ⁻¹' t) (ξ ⁻¹' s)
        (measurableSet_preimage hcnt_comap ht) (measurableSet_preimage hξ_meas hs)).trans
        (mul_comm _ _)
  refine ⟨hindep.integrable_mul hξ_int hcnt_int, ?_⟩
  rw [hindep.integral_fun_mul_eq_mul_integral hξ_int.aestronglyMeasurable
    hcnt_int.aestronglyMeasurable, hcnt_exp, integral_mul_const]
  ring

/-- **Poisson compensator expectation identity**: if `H` is adapted to the ambient null
augmentation of `ℋ`, almost surely left-continuous on `[0, \infty)`, and uniformly bounded, then
for every `t : \mathbb{R}_{\ge 0}`, `\int_{[0, t]} H_s dN^\gamma_s` is `P`-integrable and its
expectation equals `\gamma \mathbb{E}[\int_0^t H_s ds]`. -/
theorem integral_poisson_eq_gamma_integral {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γPos : ℝ≥0} (hγPos : 0 < γPos) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γPos P)
    {H : ℝ≥0 → Ω → ℝ}
    (hH_ad : Adapted (ℋ.ambientNullAugmentation P) H)
    (hH_lc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s ↦ H s ω) (Set.Iio t) t)
    (hH_bdd : ∃ C : ℝ, ∀ s ω, |H s ω| ≤ C) (t : ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Iic t, H s ω ∂(Nγ ω)) P ∧
    Integrable (fun ω ↦ ∫ s in Set.Iic t, H s ω ∂(Nγ ω)) P ∧
      ∫ ω, (∫ s in Set.Iic t, H s ω ∂(Nγ ω)) ∂P =
        (γPos : ℝ) * ∫ ω, (∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) ∂P := by
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  have : IsLocallyFiniteMeasure ((γPos : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  obtain ⟨C₀, hC₀⟩ := hH_bdd
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hC : ∀ s ω, |H s ω| ≤ C := fun s ω ↦ (hC₀ s ω).trans (le_max_left C₀ 0)
  let grid (m : ℕ) (k : ℕ) : ℝ≥0 := ((k : ℝ≥0) * t) / ((2 ^ m : ℕ) : ℝ≥0)
  have hgrid_mono (m : ℕ) : Monotone (grid m) := fun j k hjk ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) t.coe_nonneg)
      (by positivity)
  have hgrid_zero (m : ℕ) : grid m 0 = 0 := by simp [grid]
  have hgrid_last (m : ℕ) : grid m (2 ^ m) = t := by
    have h2 : (((2 ^ m : ℕ) : ℝ≥0)) ≠ 0 := by positivity
    dsimp [grid]; rw [mul_div_cancel_left₀ t h2]
  let Hm (m : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    ∑ k ∈ Finset.range (2 ^ m),
      (Set.Ioc (grid m k) (grid m (k + 1))).indicator (fun _ ↦ H (grid m k) ω) s
  have hHm_bdd (m : ℕ) (s : ℝ≥0) (ω : Ω) : |Hm m s ω| ≤ C := by
    by_cases hs : s ∈ Set.Ioc 0 t
    · have hex : ∃! k ∈ Finset.range (2 ^ m), s ∈ Set.Ioc (grid m k) (grid m (k + 1)) := by
        have hmem_top : s ∈ Set.Ioc (grid m 0) (grid m (2 ^ m)) := by
          rwa [hgrid_zero, hgrid_last]
        have hex0 : ∃ k < 2 ^ m, s ∈ Set.Ioc (grid m k) (grid m (k + 1)) := by
          by_contra hnone; push Not at hnone
          have hlt (k : ℕ) (hk : k ≤ 2 ^ m) : grid m k < s := by
            induction k with
            | zero => exact hmem_top.1
            | succ j ih => exact lt_of_not_ge fun hge ↦ hnone j hk ⟨ih (Nat.le_of_succ_le hk), hge⟩
          exact not_lt_of_ge hmem_top.2 (hlt (2 ^ m) le_rfl)
        obtain ⟨k₀, hk₀, hsk₀⟩ := hex0
        refine ⟨k₀, ⟨Finset.mem_range.mpr hk₀, hsk₀⟩, fun j ⟨_, hsj⟩ ↦ ?_⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact not_lt_of_ge (hsj.2.trans (hgrid_mono m (Nat.succ_le_of_lt hlt))) hsk₀.1
        · exact not_lt_of_ge (hsk₀.2.trans (hgrid_mono m (Nat.succ_le_of_lt hgt))) hsj.1
      obtain ⟨k₀, ⟨hk₀, hsk₀⟩, hunk⟩ := hex
      have hsum1 : Hm m s ω = H (grid m k₀) ω := by
        dsimp [Hm]
        rw [Finset.sum_eq_single k₀ (fun j hj hj_ne ↦ indicator_of_notMem
          (fun hsj ↦ hj_ne (hunk j ⟨hj, hsj⟩)) _) (fun hc ↦ absurd hk₀ hc),
          indicator_of_mem hsk₀]
      rw [hsum1]
      exact hC (grid m k₀) ω
    · have hzero : Hm m s ω = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (fun hsk ↦ hs ?_) _
        exact Set.Ioc_subset_Ioc (hgrid_zero m ▸ hgrid_mono m (Nat.zero_le k))
          (hgrid_last m ▸ hgrid_mono m (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) hsk
      rw [hzero, abs_zero]
      exact hC_nn
  have hHm_tendsto : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 t,
      Tendsto (fun m ↦ Hm m s ω) atTop (𝓝 (H s ω)) := by
    filter_upwards [hH_lc] with ω hlc s hs
    have hlc_s : ContinuousWithinAt (fun r ↦ H r ω) (Set.Iio s) s := hlc s
    rw [Metric.continuousWithinAt_iff] at hlc_s
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hlc_s ε hε
    have hpow : Tendsto (fun m : ℕ ↦ (t : ℝ) * ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (tendsto_const_nhds (x := (t : ℝ))).mul (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    obtain ⟨M₁, hM₁⟩ := (hpow.eventually (Iio_mem_nhds hδ_pos)).exists_forall_of_atTop
    filter_upwards [eventually_ge_atTop M₁] with m hm
    have hex : ∃! k ∈ Finset.range (2 ^ m), s ∈ Set.Ioc (grid m k) (grid m (k + 1)) := by
      have hmem_top : s ∈ Set.Ioc (grid m 0) (grid m (2 ^ m)) := by rwa [hgrid_zero, hgrid_last]
      have hex0 : ∃ k < 2 ^ m, s ∈ Set.Ioc (grid m k) (grid m (k + 1)) := by
        by_contra hnone; push Not at hnone
        have hlt (k : ℕ) (hk : k ≤ 2 ^ m) : grid m k < s := by
          induction k with
          | zero => exact hmem_top.1
          | succ j ih => exact lt_of_not_ge fun hge ↦ hnone j hk ⟨ih (Nat.le_of_succ_le hk), hge⟩
        exact not_lt_of_ge hmem_top.2 (hlt (2 ^ m) le_rfl)
      obtain ⟨k₀, hk₀, hsk₀⟩ := hex0
      refine ⟨k₀, ⟨Finset.mem_range.mpr hk₀, hsk₀⟩, fun j ⟨_, hsj⟩ ↦ ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_lt_of_ge (hsj.2.trans (hgrid_mono m (Nat.succ_le_of_lt hlt))) hsk₀.1
      · exact not_lt_of_ge (hsk₀.2.trans (hgrid_mono m (Nat.succ_le_of_lt hgt))) hsj.1
    obtain ⟨k₀, ⟨hk₀, hsk₀⟩, hunk⟩ := hex
    have hsum1 : Hm m s ω = H (grid m k₀) ω := by
      dsimp [Hm]
      rw [Finset.sum_eq_single k₀ (fun j hj hj_ne ↦ indicator_of_notMem
        (fun hsj ↦ hj_ne (hunk j ⟨hj, hsj⟩)) _) (fun hc ↦ absurd hk₀ hc),
        indicator_of_mem hsk₀]
    rw [hsum1]
    have hstep : ((grid m (k₀ + 1) : ℝ≥0) : ℝ) - ((grid m k₀ : ℝ≥0) : ℝ) =
        (t : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
      dsimp [grid]; push_cast; ring
    have hdist : dist (grid m k₀) s < δ := by
      rw [NNReal.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsk₀.1.le))]
      have h1 : (s : ℝ) - (grid m k₀ : ℝ) ≤ (grid m (k₀ + 1) : ℝ) - (grid m k₀ : ℝ) :=
        sub_le_sub_right (NNReal.coe_le_coe.mpr hsk₀.2) _
      rw [hstep] at h1
      exact h1.trans_lt (hM₁ m hm)
    exact hδ hsk₀.1 hdist
  let Im_N (m : ℕ) (ω : Ω) : ℝ :=
    ∑ k ∈ Finset.range (2 ^ m), H (grid m k) ω * (Nγ ω).real (Set.Ioc (grid m k) (grid m (k + 1)))
  let Im_L (m : ℕ) (ω : Ω) : ℝ :=
    ∑ k ∈ Finset.range (2 ^ m), H (grid m k) ω * ((grid m (k + 1) - grid m k : ℝ≥0) : ℝ)
  have hIm_eq (m : ℕ) :
      Integrable (Im_N m) P ∧ Integrable (Im_L m) P ∧
        ∫ ω, Im_N m ω ∂P = (γPos : ℝ) * ∫ ω, Im_L m ω ∂P := by
    have hterm (k : ℕ) :
        Integrable (fun ω ↦
          H (grid m k) ω * (Nγ ω).real (Set.Ioc (grid m k) (grid m (k + 1)))) P ∧
        Integrable (fun ω ↦
          H (grid m k) ω * ((grid m (k + 1) - grid m k : ℝ≥0) : ℝ)) P ∧
        ∫ ω, H (grid m k) ω * (Nγ ω).real (Set.Ioc (grid m k) (grid m (k + 1))) ∂P =
          (γPos : ℝ) * ∫ ω,
            H (grid m k) ω * ((grid m (k + 1) - grid m k : ℝ≥0) : ℝ) ∂P := by
      have h1 := integral_poisson_step_interval hSetup (hgrid_mono m (Nat.le_succ k))
        (hH_ad (grid m k)) ⟨C, hC (grid m k)⟩
      have h2 : Integrable (fun ω ↦
          H (grid m k) ω * ((grid m (k + 1) - grid m k : ℝ≥0) : ℝ)) P :=
        Integrable.of_bound
          (((hH_ad (grid m k)).mono
            ((ℋ.ambientNullAugmentation P).le _) le_rfl).aestronglyMeasurable.mul_const _)
          (C * ((grid m (k + 1) - grid m k : ℝ≥0) : ℝ))
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (grid m (k + 1) - grid m k).coe_nonneg]
            exact mul_le_mul_of_nonneg_right (hC (grid m k) ω)
              (grid m (k + 1) - grid m k).coe_nonneg)
      exact ⟨h1.1, h2, h1.2⟩
    refine ⟨integrable_finsetSum _ fun k _ ↦ (hterm k).1,
      integrable_finsetSum _ fun k _ ↦ (hterm k).2.1, ?_⟩
    rw [integral_finsetSum _ fun k _ ↦ (hterm k).1,
      integral_finsetSum _ fun k _ ↦ (hterm k).2.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (hterm k).2.2
  have hIm_N_ae (m : ℕ) :
      Im_N m =ᵐ[P] fun ω ↦ ∫ s in Set.Ioc 0 t, Hm m s ω ∂(Nγ ω) := by
    filter_upwards [hSetup.isPoisson.ae_isLocallyFiniteMeasure] with ω hlf
    have : IsLocallyFiniteMeasure (Nγ ω) := hlf
    dsimp only [Im_N, Hm]
    rw [← integral_indicator measurableSet_Ioc,
      sum_indicator_Ioc_eq_on_Ioc m (grid m) (hgrid_mono m) (hgrid_zero m) (hgrid_last m)
        (fun k ↦ H (grid m k) ω),
      integral_finsetSum _ fun k _ ↦ (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const measure_Ioc_lt_top.ne)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_comm]
  have hIm_L_eq (m : ℕ) (ω : Ω) :
      Im_L m ω = ∫ s in Set.Ioc 0 t, Hm m s ω ∂nnvolume := by
    dsimp only [Im_L, Hm]
    rw [← integral_indicator measurableSet_Ioc,
      sum_indicator_Ioc_eq_on_Ioc m (grid m) (hgrid_mono m) (hgrid_zero m) (hgrid_last m)
        (fun k ↦ H (grid m k) ω),
      integral_finsetSum _ fun k _ ↦ (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const measure_Ioc_lt_top.ne)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
      Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal, mul_comm]
  have hN_tendsto : ∀ᵐ ω ∂P, Tendsto (fun m ↦ Im_N m ω) atTop
      (𝓝 (∫ s in Set.Iic t, H s ω ∂(Nγ ω))) := by
    filter_upwards [hSetup.isPoisson.ae_isLocallyFiniteMeasure, hHm_tendsto,
      hSetup.ae_isGoodPoissonPath hγPos, ae_all_iff.mpr hIm_N_ae]
      with ω hlf hlim hgood him
    have : IsLocallyFiniteMeasure (Nγ ω) := hlf
    have : IsFiniteMeasure ((Nγ ω).restrict (Set.Ioc 0 t)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    rw [← integral_Ioc_eq_integral_Iic_of_singleton_zero hgood.singleton_zero]
    simp_rw [him]
    have haes (m : ℕ) : AEStronglyMeasurable (Hm m · ω) ((Nγ ω).restrict (Set.Ioc 0 t)) := by
      dsimp [Hm]
      exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        aestronglyMeasurable_const.indicator measurableSet_Ioc
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ C) haes (integrable_const C)
      (fun m ↦ .of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hHm_bdd m s ω)
      ((ae_restrict_mem measurableSet_Ioc).mono hlim)
  have hL_tendsto : ∀ᵐ ω ∂P, Tendsto (fun m ↦ Im_L m ω) atTop
      (𝓝 (∫ s in Set.Ioc 0 t, H s ω ∂nnvolume)) := by
    filter_upwards [hHm_tendsto] with ω hlim
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    simp_rw [hIm_L_eq]
    have haes (m : ℕ) : AEStronglyMeasurable (Hm m · ω) (nnvolume.restrict (Set.Ioc 0 t)) := by
      dsimp [Hm]
      exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        aestronglyMeasurable_const.indicator measurableSet_Ioc
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ C) haes (integrable_const C)
      (fun m ↦ .of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hHm_bdd m s ω)
      ((ae_restrict_mem measurableSet_Ioc).mono hlim)
  have hN_dom : Integrable (fun ω ↦ C * (Nγ ω).real (Set.Ioc 0 t)) P :=
    (integral_poisson_step_interval hSetup (bot_le : (0 : ℝ≥0) ≤ t) measurable_const
      ⟨C, fun _ ↦ by rw [abs_of_nonneg hC_nn]⟩).1
  have hN_bound (m : ℕ) : ∀ᵐ ω ∂P, ‖Im_N m ω‖ ≤ C * (Nγ ω).real (Set.Ioc 0 t) := by
    filter_upwards [hSetup.isPoisson.ae_isLocallyFiniteMeasure, hIm_N_ae m] with ω hlf him
    have : IsLocallyFiniteMeasure (Nγ ω) := hlf
    rw [him, Real.norm_eq_abs]
    have h1 : |∫ s in Set.Ioc 0 t, Hm m s ω ∂(Nγ ω)| ≤
        ∫ s in Set.Ioc 0 t, |Hm m s ω| ∂(Nγ ω) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (Hm m · ω)
    have hint_Hm : IntegrableOn (fun s ↦ |Hm m s ω|) (Set.Ioc 0 t) (Nγ ω) := by
      have : IsFiniteMeasure ((Nγ ω).restrict (Set.Ioc 0 t)) :=
        isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
      refine Integrable.of_bound ?_ C (.of_forall fun s ↦ by
        simpa [Real.norm_eq_abs] using hHm_bdd m s ω)
      dsimp [Hm]
      exact continuous_abs.comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
          aestronglyMeasurable_const.indicator measurableSet_Ioc)
    have h2 : (∫ s in Set.Ioc 0 t, |Hm m s ω| ∂(Nγ ω)) ≤
        ∫ _ in Set.Ioc 0 t, C ∂(Nγ ω) :=
      integral_mono hint_Hm (integrableOn_const measure_Ioc_lt_top.ne)
        (fun s ↦ hHm_bdd m s ω)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h2
    exact h1.trans h2
  have hL_bound (m : ℕ) (ω : Ω) : ‖Im_L m ω‖ ≤ C * (t : ℝ) := by
    rw [hIm_L_eq m ω, Real.norm_eq_abs]
    have h1 : |∫ s in Set.Ioc 0 t, Hm m s ω ∂nnvolume| ≤
        ∫ s in Set.Ioc 0 t, |Hm m s ω| ∂nnvolume := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (Hm m · ω)
    have hint_Hm : IntegrableOn (fun s ↦ |Hm m s ω|) (Set.Ioc 0 t) nnvolume := by
      have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
        isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
      refine Integrable.of_bound ?_ C (.of_forall fun s ↦ by
        simpa [Real.norm_eq_abs] using hHm_bdd m s ω)
      dsimp [Hm]
      exact continuous_abs.comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
          aestronglyMeasurable_const.indicator measurableSet_Ioc)
    have h2 : (∫ s in Set.Ioc 0 t, |Hm m s ω| ∂nnvolume) ≤
        ∫ _ in Set.Ioc 0 t, C ∂nnvolume :=
      integral_mono hint_Hm (integrableOn_const measure_Ioc_lt_top.ne) (fun s ↦ hHm_bdd m s ω)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal, mul_comm] at h2
    exact h1.trans h2
  have haes_N : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Iic t, H s ω ∂(Nγ ω)) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hIm_eq m).1.aestronglyMeasurable) hN_tendsto
  have hint_N : Integrable (fun ω ↦ ∫ s in Set.Iic t, H s ω ∂(Nγ ω)) P := by
    refine Integrable.mono' hN_dom haes_N ?_
    filter_upwards [hN_tendsto, ae_all_iff.mpr hN_bound] with ω hlim hbd
    exact le_of_tendsto' (continuous_norm.continuousAt.tendsto.comp hlim) hbd
  have hlim_int_N : Tendsto (fun m ↦ ∫ ω, Im_N m ω ∂P) atTop
      (𝓝 (∫ ω, (∫ s in Set.Iic t, H s ω ∂(Nγ ω)) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ C * (Nγ ω).real (Set.Ioc 0 t))
      (fun m ↦ (hIm_eq m).1.aestronglyMeasurable) hN_dom hN_bound hN_tendsto
  have hlim_int_L : Tendsto (fun m ↦ ∫ ω, Im_L m ω ∂P) atTop
      (𝓝 (∫ ω, (∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C * (t : ℝ))
      (fun m ↦ (hIm_eq m).2.1.aestronglyMeasurable) (integrable_const _)
      (fun m ↦ .of_forall (hL_bound m)) hL_tendsto
  refine ⟨haes_N, hint_N, tendsto_nhds_unique hlim_int_N ?_⟩
  exact (tendsto_const_nhds.mul hlim_int_L).congr fun m ↦ (hIm_eq m).2.2.symm

end CompensatorIdentity

/-! ### 3. Adapted Dyadic Left-Riemann Approximation of the Dividend Process -/

section LeftRiemannPoisson

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Dyadic left-Riemann sum for the periodic dividend integral up to `t` at resolution `2^{-n}`. -/
def dyadicPoissonSum (Nγ : Ω → Measure ℝ≥0) (ν : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n),
    ν (((k : ℝ≥0) * t) / ((2 ^ n : ℕ) : ℝ≥0)) ω *
      ((Nγ ω).real (Set.Ioc 0 ((((k + 1 : ℕ) : ℝ≥0) * t) / ((2 ^ n : ℕ) : ℝ≥0))) -
        (Nγ ω).real (Set.Ioc 0 (((k : ℝ≥0) * t) / ((2 ^ n : ℕ) : ℝ≥0))))

/-- `ℋ`-adapted dyadic left-Riemann approximation to `dividendProcess Nγ ν` on an arbitrary raw
filtration `ℋ`. -/
def leftRiemannPoissonIntegral (Nγ : Ω → Measure ℝ≥0) (ν : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  liminf (fun n ↦ dyadicPoissonSum Nγ ν t n ω) atTop

/-- Definitional unfolding lemma for `leftRiemannPoissonIntegral`. -/
theorem leftRiemannPoissonIntegral_def (Nγ : Ω → Measure ℝ≥0) (ν : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    leftRiemannPoissonIntegral Nγ ν t ω =
      liminf (fun n ↦ dyadicPoissonSum Nγ ν t n ω) atTop := rfl

/-- `leftRiemannPoissonIntegral Nγ ν` is `ℋ`-adapted on any raw filtration `ℋ` whenever `ν` is
`ℋ`-adapted and `N_\gamma` has `ℋ`-adapted increments. -/
theorem adapted_leftRiemannPoissonIntegral {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γPos : ℝ≥0} {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γPos P)
    {ν : ℝ≥0 → Ω → ℝ} (hν_ad : Adapted ℋ ν) :
    Adapted ℋ (leftRiemannPoissonIntegral Nγ ν) := by
  intro t
  have hmeas_sum (n : ℕ) : Measurable[ℋ t] (fun ω ↦ dyadicPoissonSum Nγ ν t n ω) := by
    refine Finset.measurable_sum _ fun k hk ↦ ?_
    have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
    have h2pos : (0 : ℝ≥0) < ((2 ^ n : ℕ) : ℝ≥0) := by positivity
    have hle1 : ((k : ℝ≥0) * t) / ((2 ^ n : ℕ) : ℝ≥0) ≤ t := by
      rw [div_le_iff₀ h2pos, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk_lt.le) t.coe_nonneg
    have hle2 : (((k + 1 : ℕ) : ℝ≥0) * t) / ((2 ^ n : ℕ) : ℝ≥0) ≤ t := by
      rw [div_le_iff₀ h2pos, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.succ_le_of_lt hk_lt)) t.coe_nonneg
    have hνm : Measurable[ℋ t] (fun ω ↦ ν (((k : ℝ≥0) * t) / ((2 ^ n : ℕ) : ℝ≥0)) ω) :=
      (hν_ad _).mono (ℋ.mono hle1) le_rfl
    have hN2 : Measurable[ℋ t] (fun ω ↦
        (Nγ ω).real (Set.Ioc 0 ((((k + 1 : ℕ) : ℝ≥0) * t) / ((2 ^ n : ℕ) : ℝ≥0)))) :=
      (hSetup.adapted_N _).mono (ℋ.mono hle2) le_rfl
    have hN1 : Measurable[ℋ t] (fun ω ↦
        (Nγ ω).real (Set.Ioc 0 (((k : ℝ≥0) * t) / ((2 ^ n : ℕ) : ℝ≥0)))) :=
      (hSetup.adapted_N _).mono (ℋ.mono hle1) le_rfl
    exact hνm.mul (hN2.sub hN1)
  exact Measurable.liminf hmeas_sum

/-- On a Brownian--Poisson setup, `leftRiemannPoissonIntegral Nγ ν` is `P`-indistinguishable from
`dividendProcess Nγ ν` whenever `ν` has left-continuous paths. -/
theorem ae_eq_dividendProcess_leftRiemannPoissonIntegral {ℋ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0} {γPos : ℝ≥0} (hγPos : 0 < γPos)
    {P : Measure Ω} (hSetup : IsBrownianPoissonSetup ℋ W Nγ γPos P)
    {ν : ℝ≥0 → Ω → ℝ} (hν_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, leftRiemannPoissonIntegral Nγ ν t ω = dividendProcess Nγ ν t ω := by
  filter_upwards [hSetup.ae_isGoodPoissonPath hγPos] with ω hgood t
  have : IsLocallyFiniteMeasure (Nγ ω) := hgood.isLocallyFiniteMeasure
  rw [leftRiemannPoissonIntegral_def, dividendProcess_def]
  let grid (n : ℕ) (k : ℕ) : ℝ≥0 := ((k : ℝ≥0) * t) / ((2 ^ n : ℕ) : ℝ≥0)
  have hgrid_mono (n : ℕ) : Monotone (grid n) := fun j k hjk ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) t.coe_nonneg)
      (by positivity)
  have hgrid_zero (n : ℕ) : grid n 0 = 0 := by simp [grid]
  have hgrid_last (n : ℕ) : grid n (2 ^ n) = t := by
    have h2 : (((2 ^ n : ℕ) : ℝ≥0)) ≠ 0 := by positivity
    dsimp [grid]; rw [mul_div_cancel_left₀ t h2]
  let fn (n : ℕ) (s : ℝ≥0) : ℝ :=
    ∑ k ∈ Finset.range (2 ^ n),
      (Set.Ioc (grid n k) (grid n (k + 1))).indicator (fun _ ↦ ν (grid n k) ω) s
  have hsum_eq (n : ℕ) :
      dyadicPoissonSum Nγ ν t n ω = ∫ s in Set.Ioc 0 t, fn n s ∂(Nγ ω) := by
    dsimp only [dyadicPoissonSum, fn]
    rw [← integral_indicator measurableSet_Ioc,
      sum_indicator_Ioc_eq_on_Ioc n (grid n) (hgrid_mono n) (hgrid_zero n) (hgrid_last n)
        (fun k ↦ ν (grid n k) ω),
      integral_finsetSum _ fun k _ ↦ (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const measure_Ioc_lt_top.ne)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    have hle12 : grid n k ≤ grid n (k + 1) := hgrid_mono n (Nat.le_succ k)
    have hfin : (Nγ ω) (Set.Ioc 0 (grid n (k + 1))) < ∞ := measure_Ioc_lt_top
    have hfin1 : (Nγ ω) (Set.Ioc 0 (grid n k)) ≠ ∞ :=
      (measure_mono (Set.Ioc_subset_Ioc_right hle12)).trans_lt hfin |>.ne
    have hfin2 : (Nγ ω) (Set.Ioc (grid n k) (grid n (k + 1))) ≠ ∞ :=
      (measure_mono (Set.Ioc_subset_Ioc_left zero_le)).trans_lt hfin |>.ne
    have hunion : (Nγ ω) (Set.Ioc 0 (grid n k) ∪ Set.Ioc (grid n k) (grid n (k + 1))) =
        (Nγ ω) (Set.Ioc 0 (grid n k)) + (Nγ ω) (Set.Ioc (grid n k) (grid n (k + 1))) :=
      measure_union (Set.Ioc_disjoint_Ioc_of_le (le_refl _)) measurableSet_Ioc
    rw [Set.Ioc_union_Ioc_eq_Ioc zero_le hle12] at hunion
    dsimp only [grid] at hunion hfin1 hfin2
    simp only [measureReal_def, hunion, ENNReal.toReal_add hfin1 hfin2, add_sub_cancel_left]
    rfl
  let K : ℕ := ⌊(Nγ ω).real (Set.Ioc 0 t)⌋₊ + 1
  have htend_s : ∀ s ∈ Set.Ioc 0 t, Tendsto (fun n ↦ fn n s) atTop (𝓝 (ν s ω)) := by
    intro s hs
    have hlc_s := hν_lc ω s
    rw [Metric.continuousWithinAt_iff] at hlc_s
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hlc_s ε hε
    have hpow : Tendsto (fun n : ℕ ↦ (t : ℝ) * ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (tendsto_const_nhds (x := (t : ℝ))).mul (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    obtain ⟨M₁, hM₁⟩ := (hpow.eventually (Iio_mem_nhds hδ_pos)).exists_forall_of_atTop
    filter_upwards [eventually_ge_atTop M₁] with n hn
    have hex : ∃! k ∈ Finset.range (2 ^ n), s ∈ Set.Ioc (grid n k) (grid n (k + 1)) := by
      have hmem_top : s ∈ Set.Ioc (grid n 0) (grid n (2 ^ n)) := by rwa [hgrid_zero, hgrid_last]
      have hex0 : ∃ k < 2 ^ n, s ∈ Set.Ioc (grid n k) (grid n (k + 1)) := by
        by_contra hnone; push Not at hnone
        have hlt (k : ℕ) (hk : k ≤ 2 ^ n) : grid n k < s := by
          induction k with
          | zero => exact hmem_top.1
          | succ j ih => exact lt_of_not_ge fun hge ↦ hnone j hk ⟨ih (Nat.le_of_succ_le hk), hge⟩
        exact not_lt_of_ge hmem_top.2 (hlt (2 ^ n) le_rfl)
      obtain ⟨k₀, hk₀, hsk₀⟩ := hex0
      refine ⟨k₀, ⟨Finset.mem_range.mpr hk₀, hsk₀⟩, fun j ⟨_, hsj⟩ ↦ ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_lt_of_ge (hsj.2.trans (hgrid_mono n (Nat.succ_le_of_lt hlt))) hsk₀.1
      · exact not_lt_of_ge (hsk₀.2.trans (hgrid_mono n (Nat.succ_le_of_lt hgt))) hsj.1
    obtain ⟨k₀, ⟨hk₀, hsk₀⟩, hunk⟩ := hex
    have hsum1 : fn n s = ν (grid n k₀) ω := by
      dsimp [fn]
      rw [Finset.sum_eq_single k₀ (fun j hj hj_ne ↦ indicator_of_notMem
        (fun hsj ↦ hj_ne (hunk j ⟨hj, hsj⟩)) _) (fun hc ↦ absurd hk₀ hc),
        indicator_of_mem hsk₀]
    rw [hsum1]
    have hstep : ((grid n (k₀ + 1) : ℝ≥0) : ℝ) - ((grid n k₀ : ℝ≥0) : ℝ) =
        (t : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
      dsimp [grid]; push_cast; ring
    have hdist : dist (grid n k₀) s < δ := by
      rw [NNReal.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsk₀.1.le))]
      have h1 : (s : ℝ) - (grid n k₀ : ℝ) ≤ (grid n (k₀ + 1) : ℝ) - (grid n k₀ : ℝ) :=
        sub_le_sub_right (NNReal.coe_le_coe.mpr hsk₀.2) _
      rw [hstep] at h1
      exact h1.trans_lt (hM₁ n hn)
    exact hδ hsk₀.1 hdist
  have hlim_sum : Tendsto (fun n ↦ dyadicPoissonSum Nγ ν t n ω) atTop
      (𝓝 (∫ s in Set.Iic t, ν s ω ∂(Nγ ω))) := by
    have hrewrite (n : ℕ) : dyadicPoissonSum Nγ ν t n ω =
        ∑ j ∈ Finset.range K,
          if arrivalTime Nγ (j + 1) ω ≤ t then fn n (arrivalTime Nγ (j + 1) ω) else 0 := by
      rw [hsum_eq n, integral_Ioc_eq_integral_Iic_of_singleton_zero hgood.singleton_zero,
        hgood.integral_Iic_eq_sum]
    simp_rw [hrewrite]
    rw [hgood.integral_Iic_eq_sum]
    induction Finset.range K using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine Tendsto.add ?_ ih
      by_cases hj : arrivalTime Nγ (a + 1) ω ≤ t
      · simp only [hj, ↓reduceIte]
        have hj_pos : 0 < arrivalTime Nγ (a + 1) ω := by
          simpa [arrivalTime_zero] using hgood.strictMono_arrival (Nat.succ_pos a)
        exact htend_s (arrivalTime Nγ (a + 1) ω) ⟨hj_pos, hj⟩
      · simp only [hj, ↓reduceIte, tendsto_const_nhds]
  exact hlim_sum.liminf_eq

end LeftRiemannPoisson

end Papers.arxiv_2312_17131

end

