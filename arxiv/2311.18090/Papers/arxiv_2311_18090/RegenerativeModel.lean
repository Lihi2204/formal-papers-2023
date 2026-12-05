module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Mastropietro, Georgios Korpas,
   Vyacheslav Kungurtsev, Jakub Marecek, "Parallel variational quantum algorithms with
   gradient-informed restart to speed up optimisation in the presence of barren plateaus",
   arXiv:2311.18090 (v3), https://arxiv.org/abs/2311.18090, DOI:
   https://doi.org/10.1109/TQE.2026.3663507. Original paper copyright (c) 2024 the author(s);
   Copyright HSBC Group 2023, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or HSBC
   is implied. See README.md.
-/

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regenerative Renewal Process and Absorbing Markov Chain Model

Formalization of the probabilistic renewal process and finite-state absorbing Markov chain
underlying Section 3 (Assumptions 1--2 and the proof of Theorem 1) of
Mastropietro, Korpas, Kungurtsev, and Marecek (`arXiv:2311.18090` v3), formalized in Lean under
standard Lean axioms:

1. **Stationary-region classification and single-epoch PMF**: the four-state classification
   `StationaryRegion`, multiplicity counts `regionCount`, and single-epoch hitting distribution
   `regionPMF`.
2. **Regenerative infinite-product process**: single-epoch outcome space `EpochSample`, canonical
   epoch law `canonicalEpochMeasure`, infinite-product trajectory law `regenMeasure`, first
   global-minimum epoch `firstGlobalEpoch`, geometric tail formula
   `regenMeasure_le_firstGlobalEpoch`, almost-sure finite termination `ae_firstGlobalEpoch_ne_top`,
   and the exact probabilistic renewal identities `lintegral_totalHittingTime_eq`,
   `integral_totalHittingTime_eq`, and `integral_totalHittingTime_eq_sub_one`.
3. **Finite-state absorbing Markov chain mean hitting time bridge**: the absorbing Markov kernel
   `stationaryStepKernel` on `Option StationaryRegion` with exact mean hitting times established via
   `ProbabilityTheory.Kernel.eq_meanSetHittingTime_of_finite`.

## Main declarations

* `Papers.«arxiv-2311.18090».StationaryRegion`, `Papers.«arxiv-2311.18090».regionCount`,
  `Papers.«arxiv-2311.18090».sum_regionCount`, `Papers.«arxiv-2311.18090».regionPMF`,
  `Papers.«arxiv-2311.18090».regionPMF_apply`.
* `Papers.«arxiv-2311.18090».EpochSample`, `Papers.«arxiv-2311.18090».canonicalEpochMeasure`,
  `Papers.«arxiv-2311.18090».regenMeasure`, `Papers.«arxiv-2311.18090».firstGlobalEpoch`,
  `Papers.«arxiv-2311.18090».totalHittingTime`, `Papers.«arxiv-2311.18090».le_firstGlobalEpoch_iff`,
  `Papers.«arxiv-2311.18090».regenMeasure_le_firstGlobalEpoch`,
  `Papers.«arxiv-2311.18090».lintegral_firstGlobalEpoch_eq`,
  `Papers.«arxiv-2311.18090».ae_firstGlobalEpoch_ne_top`,
  `Papers.«arxiv-2311.18090».lintegral_totalHittingTime_eq`,
  `Papers.«arxiv-2311.18090».integral_totalHittingTime_eq`,
  `Papers.«arxiv-2311.18090».integral_totalHittingTime_eq_sub_one`.
* `Papers.«arxiv-2311.18090».stationaryStepKernel`,
  `Papers.«arxiv-2311.18090».meanSetHittingTime_stationaryStepKernel`,
  `Papers.«arxiv-2311.18090».meanSetHittingTime_stationaryStepKernel_global`,
  `Papers.«arxiv-2311.18090».meanSetHittingTime_stationaryStepKernel_nonGlobal`.

## Source correspondence

Anchored to `IEEETQE.tex` (`arXiv:2311.18090` v3), Section 3 (Theoretical Analysis):
* Assumption 1: `StationaryRegion`, `regionCount`, `sum_regionCount`,
  `regionPMF`.
* Assumption 2 and Proof of Theorem 1: `EpochSample`, `canonicalEpochMeasure`,
  `regenMeasure`, `firstGlobalEpoch`, `totalHittingTime`, `regenMeasure_le_firstGlobalEpoch`,
  `lintegral_firstGlobalEpoch_eq`, `ae_firstGlobalEpoch_ne_top`, `lintegral_totalHittingTime_eq`,
  `integral_totalHittingTime_eq`, `integral_totalHittingTime_eq_sub_one`, `stationaryStepKernel`,
  `meanSetHittingTime_stationaryStepKernel`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_18090

open scoped ENNReal NNReal

/-! ### Part A: Stationary-Region Classification and Single-Epoch PMF -/

section StationaryRegionSection

/-- Classification of the four types of stationary points and flat regions reached at the end of a
simulated-annealing search epoch under Assumption 1: the unique global minimizer, saddle points,
suboptimal local minimizers, and `α`-barren plateaus. -/
inductive StationaryRegion : Type
  | globalMin
  | saddle
  | localMin
  | barren
  deriving DecidableEq, Repr

instance instFintypeStationaryRegion : Fintype StationaryRegion :=
  ⟨{.globalMin, .saddle, .localMin, .barren}, fun r ↦ by cases r <;> simp⟩

instance instMeasurableSpaceStationaryRegion : MeasurableSpace StationaryRegion := ⊤

instance instMeasurableSingletonClassStationaryRegion :
    MeasurableSingletonClass StationaryRegion :=
  ⟨fun _ ↦ trivial⟩

private def stationaryRegionEquivFin4 : StationaryRegion ≃ Fin 4 where
  toFun
    | .globalMin => 0
    | .saddle => 1
    | .localMin => 2
    | .barren => 3
  invFun
    | ⟨0, _⟩ => .globalMin
    | ⟨1, _⟩ => .saddle
    | ⟨2, _⟩ => .localMin
    | ⟨3, _⟩ => .barren
  left_inv r := by cases r <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem sum_stationaryRegion {M : Type*} [AddCommMonoid M]
    (f : StationaryRegion → M) :
    ∑ r : StationaryRegion, f r = f .globalMin + f .saddle + f .localMin + f .barren := by
  rw [Fintype.sum_equiv stationaryRegionEquivFin4 f
    (fun i ↦ f (stationaryRegionEquivFin4.symm i)) (fun r ↦ by cases r <;> rfl),
    Fin.sum_univ_four]
  rfl

/-- Multiplicity of each stationary-region class when there are `1` global minimizer, `a` saddle
points, `l - 1` suboptimal local minimizers (among `l ≥ 1` total local minimizers), and `b`
`α`-barren plateaus. -/
def regionCount (a l b : ℕ) : StationaryRegion → ℕ
  | .globalMin => 1
  | .saddle => a
  | .localMin => l - 1
  | .barren => b

/-- Unfolding lemma for `regionCount`. -/
theorem regionCount_def (a l b : ℕ) (r : StationaryRegion) :
    regionCount a l b r =
      match r with
      | .globalMin => 1
      | .saddle => a
      | .localMin => l - 1
      | .barren => b := by
  rfl

/-- Multiplicity of the global minimizer class is `1`. -/
@[simp, grind =]
theorem regionCount_globalMin (a l b : ℕ) : regionCount a l b .globalMin = 1 := by
  rfl

/-- Multiplicity of the saddle-point class is `a`. -/
@[simp, grind =]
theorem regionCount_saddle (a l b : ℕ) : regionCount a l b .saddle = a := by
  rfl

/-- Multiplicity of the suboptimal local-minimizer class is `l - 1`. -/
@[simp, grind =]
theorem regionCount_localMin (a l b : ℕ) : regionCount a l b .localMin = l - 1 := by
  rfl

/-- Multiplicity of the barren-plateau class is `b`. -/
@[simp, grind =]
theorem regionCount_barren (a l b : ℕ) : regionCount a l b .barren = b := by
  rfl

/-- Under `1 ≤ l`, the region multiplicities sum to `s = l + b + a`. -/
theorem sum_regionCount (a l b : ℕ) (hl : 1 ≤ l) :
    ∑ r : StationaryRegion, regionCount a l b r = l + b + a := by
  rw [sum_stationaryRegion]
  simp only [regionCount_globalMin, regionCount_saddle, regionCount_localMin, regionCount_barren]
  omega

/-- Single-epoch stationary-region probability mass function under Assumption 1, assigning
probabilities `1 / s`, `a / s`, `(l - 1) / s`, and `b / s` (`s = l + b + a`) to the global
minimizer, saddle points, suboptimal local minimizers, and `α`-barren plateaus. -/
def regionPMF (a l b : ℕ) (hl : 1 ≤ l) : PMF StationaryRegion :=
  PMF.ofFintype
    (fun r ↦ (regionCount a l b r : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞))
    (by
      have hs0 : ((l + b + a : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hstop : ((l + b + a : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_regionCount a l b hl]
      exact ENNReal.mul_inv_cancel hs0 hstop)

/-- Pointwise probability mass formula for `regionPMF`. -/
@[simp, grind =]
theorem regionPMF_apply (a l b : ℕ) (hl : 1 ≤ l) (r : StationaryRegion) :
    (regionPMF a l b hl r : ℝ≥0∞) =
      (regionCount a l b r : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞) := by
  rfl

/-- Probability of hitting a non-global stationary region in a single epoch is `1 - 1 / s`. -/
theorem regionPMF_toMeasure_compl_globalMin (a l b : ℕ) (hl : 1 ≤ l) :
    (regionPMF a l b hl).toMeasure {r : StationaryRegion | r ≠ .globalMin} =
      1 - (1 : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞) := by
  have hset : {r : StationaryRegion | r ≠ .globalMin} =
      ({StationaryRegion.globalMin} : Set StationaryRegion)ᶜ := rfl
  rw [hset, MeasureTheory.prob_compl_eq_one_sub (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    regionPMF_apply, regionCount_globalMin, Nat.cast_one]

end StationaryRegionSection

/-! ### Part B: Regenerative Infinite-Product Optimization Process -/

section RegenerativeProcess

/-- Outcome of a single optimization epoch: the stationary region `e.1` reached, the search
duration `e.2.1` to arrive at a stationary region, and the escape duration `e.2.2` from it. -/
abbrev EpochSample : Type := StationaryRegion × ℝ≥0∞ × ℝ≥0∞

/-- Canonical single-epoch probability measure with deterministic search duration `τ_search` and
region-dependent escape durations `0`, `τ_sad`, `τ_loc`, `τ_bar`. -/
def canonicalEpochMeasure (a l b : ℕ) (hl : 1 ≤ l)
    (τ_search τ_sad τ_loc τ_bar : ℝ≥0∞) : MeasureTheory.Measure EpochSample :=
  (regionPMF a l b hl).toMeasure.bind fun r ↦
    MeasureTheory.Measure.dirac
      (r, τ_search, match r with
        | .globalMin => 0
        | .saddle => τ_sad
        | .localMin => τ_loc
        | .barren => τ_bar)

/-- Unfolding lemma for `canonicalEpochMeasure`. -/
theorem canonicalEpochMeasure_def (a l b : ℕ) (hl : 1 ≤ l)
    (τ_search τ_sad τ_loc τ_bar : ℝ≥0∞) :
    canonicalEpochMeasure a l b hl τ_search τ_sad τ_loc τ_bar =
      (regionPMF a l b hl).toMeasure.bind fun r ↦
        MeasureTheory.Measure.dirac
          (r, τ_search, match r with
            | .globalMin => 0
            | .saddle => τ_sad
            | .localMin => τ_loc
            | .barren => τ_bar) := by
  rfl

/-- `canonicalEpochMeasure` is a probability measure. -/
instance isProbabilityMeasure_canonicalEpochMeasure (a l b : ℕ) (hl : 1 ≤ l)
    (τ_search τ_sad τ_loc τ_bar : ℝ≥0∞) :
    MeasureTheory.IsProbabilityMeasure
      (canonicalEpochMeasure a l b hl τ_search τ_sad τ_loc τ_bar) := by
  rw [canonicalEpochMeasure_def]
  exact MeasureTheory.isProbabilityMeasure_bind measurable_from_top.aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ MeasureTheory.Measure.dirac.isProbabilityMeasure)

/-- The first-coordinate marginal of `canonicalEpochMeasure` equals
`(regionPMF a l b hl).toMeasure`. -/
theorem canonicalEpochMeasure_fst (a l b : ℕ) (hl : 1 ≤ l)
    (τ_search τ_sad τ_loc τ_bar : ℝ≥0∞) :
    (canonicalEpochMeasure a l b hl τ_search τ_sad τ_loc τ_bar).map Prod.fst =
      (regionPMF a l b hl).toMeasure := by
  rw [canonicalEpochMeasure_def, MeasureTheory.Measure.map_bind measurable_from_top.aemeasurable
    measurable_fst.aemeasurable]
  simp_rw [MeasureTheory.Measure.map_dirac _]
  exact MeasureTheory.Measure.bind_dirac

/-- Expected single-epoch search duration under `canonicalEpochMeasure`. -/
theorem lintegral_search_canonicalEpochMeasure (a l b : ℕ) (hl : 1 ≤ l)
    (τ_search τ_sad τ_loc τ_bar : ℝ≥0∞) :
    ∫⁻ e, e.2.1 ∂canonicalEpochMeasure a l b hl τ_search τ_sad τ_loc τ_bar = τ_search := by
  have hm : Measurable (fun e : EpochSample ↦ e.2.1) := by fun_prop
  rw [canonicalEpochMeasure_def,
    MeasureTheory.Measure.lintegral_bind measurable_from_top.aemeasurable hm.aemeasurable]
  simp_rw [MeasureTheory.lintegral_dirac' _ hm]
  rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]

/-- Region-restricted expected escape duration under `canonicalEpochMeasure`. -/
theorem lintegral_escape_canonicalEpochMeasure_region (a l b : ℕ) (hl : 1 ≤ l)
    (τ_search τ_sad τ_loc τ_bar : ℝ≥0∞) (r₀ : StationaryRegion) :
    ∫⁻ e in {e : EpochSample | e.1 = r₀}, e.2.2
        ∂canonicalEpochMeasure a l b hl τ_search τ_sad τ_loc τ_bar =
      ((regionCount a l b r₀ : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) *
        (match r₀ with
          | .globalMin => 0
          | .saddle => τ_sad
          | .localMin => τ_loc
          | .barren => τ_bar) := by
  have hS : MeasurableSet {e : EpochSample | e.1 = r₀} :=
    (measurableSet_singleton r₀).preimage measurable_fst
  have hm : Measurable (fun e : EpochSample ↦ e.2.2) := by fun_prop
  have hf : Measurable ({e : EpochSample | e.1 = r₀}.indicator fun e : EpochSample ↦ e.2.2) :=
    hm.indicator hS
  rw [← MeasureTheory.lintegral_indicator hS, canonicalEpochMeasure_def,
    MeasureTheory.Measure.lintegral_bind measurable_from_top.aemeasurable hf.aemeasurable]
  simp_rw [MeasureTheory.lintegral_dirac' _ hf]
  rw [MeasureTheory.lintegral_fintype, sum_stationaryRegion]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), regionPMF_apply]
  cases r₀ <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, mul_comm]

/-- Expected single-epoch escape duration under `canonicalEpochMeasure`. -/
theorem lintegral_escape_canonicalEpochMeasure (a l b : ℕ) (hl : 1 ≤ l)
    (τ_search τ_sad τ_loc τ_bar : ℝ≥0∞) :
    ∫⁻ e, e.2.2 ∂canonicalEpochMeasure a l b hl τ_search τ_sad τ_loc τ_bar =
      ((a : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * τ_sad +
        (((l - 1 : ℕ) : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * τ_loc +
        ((b : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * τ_bar := by
  have hm : Measurable (fun e : EpochSample ↦ e.2.2) := by fun_prop
  rw [canonicalEpochMeasure_def,
    MeasureTheory.Measure.lintegral_bind measurable_from_top.aemeasurable hm.aemeasurable]
  simp_rw [MeasureTheory.lintegral_dirac' _ hm]
  rw [MeasureTheory.lintegral_fintype, sum_stationaryRegion]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), regionPMF_apply]
  simp [mul_comm, add_assoc]

/-- Infinite-product probability measure on `ℕ → EpochSample` modeling independent identically
distributed optimization epochs. -/
def regenMeasure (μEpoch : MeasureTheory.Measure EpochSample) :
    MeasureTheory.Measure (ℕ → EpochSample) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ μEpoch)

/-- Unfolding lemma for `regenMeasure`. -/
theorem regenMeasure_def (μEpoch : MeasureTheory.Measure EpochSample) :
    regenMeasure μEpoch = MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ μEpoch) := by
  rfl

/-- `regenMeasure μEpoch` is a probability measure whenever `μEpoch` is a probability measure. -/
instance isProbabilityMeasure_regenMeasure (μEpoch : MeasureTheory.Measure EpochSample)
    [MeasureTheory.IsProbabilityMeasure μEpoch] :
    MeasureTheory.IsProbabilityMeasure (regenMeasure μEpoch) := by
  rw [regenMeasure_def]
  infer_instance

/-- First epoch index `k : ℕ` at which the trajectory reaches `StationaryRegion.globalMin`, or
`⊤` if the global minimum is never hit. -/
def firstGlobalEpoch (ω : ℕ → EpochSample) : ℕ∞ :=
  MeasureTheory.hittingAfter (fun k (w : ℕ → EpochSample) ↦ (w k).1)
    {StationaryRegion.globalMin} 0 ω

/-- Unfolding lemma for `firstGlobalEpoch`. -/
theorem firstGlobalEpoch_def (ω : ℕ → EpochSample) :
    firstGlobalEpoch ω =
      MeasureTheory.hittingAfter (fun k (w : ℕ → EpochSample) ↦ (w k).1)
        {StationaryRegion.globalMin} 0 ω := by
  rfl

/-- Total elapsed hitting time along a trajectory `ω : ℕ → EpochSample`, summing the search and
escape durations `(ω k).2.1 + (ω k).2.2` over all epochs `k ≤ firstGlobalEpoch ω`. -/
def totalHittingTime (ω : ℕ → EpochSample) : ℝ≥0∞ :=
  ∑' k : ℕ, if (k : ℕ∞) ≤ firstGlobalEpoch ω then (ω k).2.1 + (ω k).2.2 else 0

/-- Unfolding lemma for `totalHittingTime`. -/
theorem totalHittingTime_def (ω : ℕ → EpochSample) :
    totalHittingTime ω =
      ∑' k : ℕ, if (k : ℕ∞) ≤ firstGlobalEpoch ω then (ω k).2.1 + (ω k).2.2 else 0 := by
  rfl

/-- Tail-event characterization for `firstGlobalEpoch`: `(k : ℕ∞) ≤ firstGlobalEpoch ω` holds iff
none of the preceding epochs `0, ..., k - 1` hit `StationaryRegion.globalMin`. -/
theorem le_firstGlobalEpoch_iff (ω : ℕ → EpochSample) (k : ℕ) :
    (k : ℕ∞) ≤ firstGlobalEpoch ω ↔ ∀ j < k, (ω j).1 ≠ StationaryRegion.globalMin := by
  have hlt : (firstGlobalEpoch ω < (k : ℕ∞)) ↔
      ∃ j ∈ Set.Ico 0 k, (ω j).1 ∈ ({StationaryRegion.globalMin} : Set StationaryRegion) := by
    rw [firstGlobalEpoch_def]
    exact MeasureTheory.hittingAfter_lt_iff
  rw [← not_lt, hlt]
  simp

private lemma measurableSet_le_firstGlobalEpoch (k : ℕ) :
    MeasurableSet {ω : ℕ → EpochSample | (k : ℕ∞) ≤ firstGlobalEpoch ω} := by
  have heq : {ω : ℕ → EpochSample | (k : ℕ∞) ≤ firstGlobalEpoch ω} =
      Set.pi (Finset.range k : Set ℕ)
        (fun _ ↦ {e : EpochSample | e.1 ≠ StationaryRegion.globalMin}) := by
    ext ω
    simp [le_firstGlobalEpoch_iff]
  rw [heq]
  exact MeasurableSet.pi (Finset.range k).countable_toSet fun _ _ ↦
    (measurableSet_singleton StationaryRegion.globalMin).compl.preimage measurable_fst

/-- Measurability of `firstGlobalEpoch` on `ℕ → EpochSample`. -/
@[fun_prop]
theorem measurable_firstGlobalEpoch : Measurable firstGlobalEpoch := by
  rw [ENat.measurable_iff]
  intro n
  have heq : firstGlobalEpoch ⁻¹' {(n : ℕ∞)} =
      {ω : ℕ → EpochSample | (n : ℕ∞) ≤ firstGlobalEpoch ω} \
        {ω : ℕ → EpochSample | ((n + 1 : ℕ) : ℕ∞) ≤ firstGlobalEpoch ω} := by
    ext ω
    change firstGlobalEpoch ω = (n : ℕ∞) ↔
      (n : ℕ∞) ≤ firstGlobalEpoch ω ∧ ¬ ((n + 1 : ℕ) : ℕ∞) ≤ firstGlobalEpoch ω
    cases hτ : firstGlobalEpoch ω using ENat.recTopCoe with
    | top => simp
    | coe m =>
      norm_cast
      omega
  rw [heq]
  exact (measurableSet_le_firstGlobalEpoch n).diff (measurableSet_le_firstGlobalEpoch (n + 1))

private lemma measurable_epochTerm (k : ℕ) :
    Measurable (fun ω : ℕ → EpochSample ↦
      if (k : ℕ∞) ≤ firstGlobalEpoch ω then (ω k).2.1 + (ω k).2.2 else 0) := by
  have heq : (fun ω : ℕ → EpochSample ↦
      if (k : ℕ∞) ≤ firstGlobalEpoch ω then (ω k).2.1 + (ω k).2.2 else 0) =
      {ω : ℕ → EpochSample | (k : ℕ∞) ≤ firstGlobalEpoch ω}.indicator
        (fun ω ↦ (ω k).2.1 + (ω k).2.2) := by
    ext ω
    by_cases h : (k : ℕ∞) ≤ firstGlobalEpoch ω <;> simp [h]
  rw [heq]
  have hm : Measurable (fun ω : ℕ → EpochSample ↦ (ω k).2.1 + (ω k).2.2) :=
    ((by fun_prop : Measurable fun e : EpochSample ↦ e.2.1 + e.2.2).comp
      (measurable_pi_apply k))
  exact hm.indicator (measurableSet_le_firstGlobalEpoch k)

/-- Measurability of `totalHittingTime` on `ℕ → EpochSample`. -/
@[fun_prop]
theorem measurable_totalHittingTime : Measurable totalHittingTime := by
  rw [funext totalHittingTime_def]
  exact Measurable.tsum measurable_epochTerm

/-- Geometric tail distribution of `firstGlobalEpoch`:
`regenMeasure μEpoch {ω | (k : ℕ∞) ≤ firstGlobalEpoch ω} = (1 - 1 / s) ^ k`. -/
theorem regenMeasure_le_firstGlobalEpoch (a l b : ℕ) (hl : 1 ≤ l)
    (μEpoch : MeasureTheory.Measure EpochSample)
    [MeasureTheory.IsProbabilityMeasure μEpoch]
    (h_fst : μEpoch.map Prod.fst = (regionPMF a l b hl).toMeasure) (k : ℕ) :
    regenMeasure μEpoch {ω | (k : ℕ∞) ≤ firstGlobalEpoch ω} =
      (1 - (1 : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) ^ k := by
  have heq : {ω : ℕ → EpochSample | (k : ℕ∞) ≤ firstGlobalEpoch ω} =
      Set.pi (Finset.range k : Set ℕ)
        (fun _ ↦ {e : EpochSample | e.1 ≠ StationaryRegion.globalMin}) := by
    ext ω
    simp [le_firstGlobalEpoch_iff]
  have hm : MeasurableSet {e : EpochSample | e.1 ≠ StationaryRegion.globalMin} :=
    (measurableSet_singleton StationaryRegion.globalMin).compl.preimage measurable_fst
  rw [regenMeasure_def, heq, MeasureTheory.Measure.infinitePi_pi _ fun _ _ ↦ hm,
    Finset.prod_const, Finset.card_range]
  congr 1
  have hpre : {e : EpochSample | e.1 ≠ StationaryRegion.globalMin} =
      Prod.fst ⁻¹' ({StationaryRegion.globalMin} : Set StationaryRegion)ᶜ := rfl
  rw [hpre, ← MeasureTheory.Measure.map_apply measurable_fst
    (measurableSet_singleton StationaryRegion.globalMin).compl, h_fst]
  exact regionPMF_toMeasure_compl_globalMin a l b hl

private lemma one_sub_one_sub_div_nat {s : ℕ} (hs : 1 ≤ s) :
    1 - (1 - (1 : ℝ≥0∞) / (s : ℝ≥0∞)) = ((s : ℝ≥0∞))⁻¹ := by
  have hle : (1 : ℝ≥0∞) / (s : ℝ≥0∞) ≤ 1 := by
    rw [one_div]
    exact ENNReal.inv_le_one.mpr (Nat.one_le_cast.mpr hs)
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hle, one_div]

private lemma one_sub_div_nat_eq {s : ℕ} (hs : 1 ≤ s) :
    1 - (1 : ℝ≥0∞) / (s : ℝ≥0∞) = ((s - 1 : ℕ) : ℝ≥0∞) / (s : ℝ≥0∞) := by
  have hs0 : (s : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstop : (s : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hnum : ((s - 1 : ℕ) : ℝ≥0∞) + 1 = (s : ℝ≥0∞) := by
    exact_mod_cast (by omega : (s - 1) + 1 = s)
  refine (ENNReal.eq_sub_of_add_eq (ENNReal.div_ne_top ENNReal.one_ne_top hs0) ?_).symm
  rw [← ENNReal.add_div, hnum, ENNReal.div_self hs0 hstop]

private lemma enat_toENNReal_eq_encard (t : ℕ∞) :
    ENat.toENNReal t = ({k : ℕ | (k : ℕ∞) < t}.encard : ℝ≥0∞) := by
  induction t using ENat.recTopCoe with
  | top =>
    have hset : {k : ℕ | (k : ℕ∞) < ⊤} = Set.univ :=
      Set.eq_univ_of_forall fun k ↦ WithTop.coe_lt_top k
    rw [hset, Set.encard_univ, ENat.card_eq_top_of_infinite]
  | coe n =>
    have hset : {k : ℕ | (k : ℕ∞) < (n : ℕ∞)} = (Finset.range n : Set ℕ) := by
      ext k
      simp
    rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- Expected number of failed (non-global) epochs traversed before hitting the global minimum
equals `s - 1 = l + b + a - 1`. -/
theorem lintegral_firstGlobalEpoch_eq (a l b : ℕ) (hl : 1 ≤ l)
    (μEpoch : MeasureTheory.Measure EpochSample)
    [MeasureTheory.IsProbabilityMeasure μEpoch]
    (h_fst : μEpoch.map Prod.fst = (regionPMF a l b hl).toMeasure) :
    ∫⁻ ω, ENat.toENNReal (firstGlobalEpoch ω) ∂regenMeasure μEpoch =
      ((l + b + a - 1 : ℕ) : ℝ≥0∞) := by
  have hlt_eq : ∀ k : ℕ, {ω : ℕ → EpochSample | (k : ℕ∞) < firstGlobalEpoch ω} =
      {ω : ℕ → EpochSample | ((k + 1 : ℕ) : ℕ∞) ≤ firstGlobalEpoch ω} := by
    intro k
    ext ω
    change (k : ℕ∞) < firstGlobalEpoch ω ↔ ((k + 1 : ℕ) : ℕ∞) ≤ firstGlobalEpoch ω
    cases firstGlobalEpoch ω using ENat.recTopCoe with
    | top => simp
    | coe m => norm_cast
  rw [MeasureTheory.lintegral_congr fun ω ↦ enat_toENNReal_eq_encard (firstGlobalEpoch ω)]
  rw [MeasureTheory.lintegral_encard_setOf_eq_tsum (regenMeasure μEpoch) fun k ↦
    hlt_eq k ▸ measurableSet_le_firstGlobalEpoch (k + 1)]
  simp_rw [hlt_eq, regenMeasure_le_firstGlobalEpoch a l b hl μEpoch h_fst]
  have hs : 1 ≤ l + b + a := by omega
  have hsub := one_sub_one_sub_div_nat hs
  rw [ENNReal.tsum_geometric_add_one, hsub, inv_inv, one_sub_div_nat_eq hs]
  exact ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)

/-- Almost sure finite termination: under `regenMeasure μEpoch`, `firstGlobalEpoch ω ≠ ⊤` holds
almost surely. -/
theorem ae_firstGlobalEpoch_ne_top (a l b : ℕ) (hl : 1 ≤ l)
    (μEpoch : MeasureTheory.Measure EpochSample)
    [MeasureTheory.IsProbabilityMeasure μEpoch]
    (h_fst : μEpoch.map Prod.fst = (regionPMF a l b hl).toMeasure) :
    ∀ᵐ ω ∂regenMeasure μEpoch, firstGlobalEpoch ω ≠ ⊤ := by
  have hm : Measurable (fun ω : ℕ → EpochSample ↦ ENat.toENNReal (firstGlobalEpoch ω)) :=
    (measurable_of_countable _).comp measurable_firstGlobalEpoch
  have hne : ∫⁻ ω, ENat.toENNReal (firstGlobalEpoch ω) ∂regenMeasure μEpoch ≠ ⊤ := by
    rw [lintegral_firstGlobalEpoch_eq a l b hl μEpoch h_fst]
    exact ENNReal.natCast_ne_top _
  filter_upwards [MeasureTheory.ae_lt_top hm hne] with ω hlt htop
  rw [htop, ENat.toENNReal_top] at hlt
  exact lt_irrefl ⊤ hlt

private lemma lintegral_epochTerm_eq (a l b : ℕ) (hl : 1 ≤ l)
    (μEpoch : MeasureTheory.Measure EpochSample)
    [MeasureTheory.IsProbabilityMeasure μEpoch]
    (h_fst : μEpoch.map Prod.fst = (regionPMF a l b hl).toMeasure) (k : ℕ) :
    ∫⁻ ω, (if (k : ℕ∞) ≤ firstGlobalEpoch ω then (ω k).2.1 + (ω k).2.2 else 0)
        ∂regenMeasure μEpoch =
      (1 - (1 : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) ^ k *
        ∫⁻ e, (e.2.1 + e.2.2) ∂μEpoch := by
  let f : (ℕ → EpochSample) → ℝ≥0∞ :=
    {ω : ℕ → EpochSample | (k : ℕ∞) ≤ firstGlobalEpoch ω}.indicator (fun _ ↦ 1)
  let g : (ℕ → EpochSample) → ℝ≥0∞ := fun ω ↦ (ω k).2.1 + (ω k).2.2
  have hfg : (fun ω : ℕ → EpochSample ↦
      if (k : ℕ∞) ≤ firstGlobalEpoch ω then (ω k).2.1 + (ω k).2.2 else 0) = f * g := by
    ext ω
    by_cases h : (k : ℕ∞) ≤ firstGlobalEpoch ω <;> simp [f, g, h]
  have hf_meas : Measurable f :=
    measurable_const.indicator (measurableSet_le_firstGlobalEpoch k)
  have hg_meas : Measurable g :=
    (by fun_prop : Measurable fun e : EpochSample ↦ e.2.1 + e.2.2).comp (measurable_pi_apply k)
  have hIndepAll : ProbabilityTheory.iIndepFun
      (fun (i : ℕ) (ω : ℕ → EpochSample) ↦ ω i) (regenMeasure μEpoch) := by
    rw [regenMeasure_def]
    exact ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ μEpoch) (X := fun _ (e : EpochSample) ↦ e) (fun _ ↦ measurable_id)
  have hIndepFin := hIndepAll.indepFun_finset (Finset.range k) {k}
    (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self)
    (fun i ↦ measurable_pi_apply i)
  let k₀ : ({k} : Finset ℕ) := ⟨k, Finset.mem_singleton_self k⟩
  let φ₁ : (Finset.range k → EpochSample) → ℝ≥0∞ :=
    fun u ↦ if ∀ i : Finset.range k, (u i).1 ≠ StationaryRegion.globalMin then 1 else 0
  let φ₂ : (({k} : Finset ℕ) → EpochSample) → ℝ≥0∞ :=
    fun v ↦ (v k₀).2.1 + (v k₀).2.2
  have hS₁ : MeasurableSet
      {u : Finset.range k → EpochSample |
        ∀ i : Finset.range k, (u i).1 ≠ StationaryRegion.globalMin} := by
    have hpi : {u : Finset.range k → EpochSample |
        ∀ i : Finset.range k, (u i).1 ≠ StationaryRegion.globalMin} =
        Set.univ.pi (fun _ ↦ {e : EpochSample | e.1 ≠ StationaryRegion.globalMin}) := by
      ext u
      simp
    rw [hpi]
    exact MeasurableSet.univ_pi fun _ ↦
      (measurableSet_singleton StationaryRegion.globalMin).compl.preimage measurable_fst
  have hφ₁ : Measurable φ₁ := Measurable.ite hS₁ measurable_const measurable_const
  have hφ₂ : Measurable φ₂ :=
    (by fun_prop : Measurable fun e : EpochSample ↦ e.2.1 + e.2.2).comp
      (measurable_pi_apply k₀)
  have hcomp₁ : φ₁ ∘ (fun ω (i : Finset.range k) ↦ ω i) = f := by
    ext ω
    simp only [Function.comp_apply, φ₁, f, Set.indicator_apply, Set.mem_ofPred_eq,
      le_firstGlobalEpoch_iff]
    congr 1
    exact propext ⟨fun hall j hj ↦ hall ⟨j, Finset.mem_range.mpr hj⟩,
      fun hall i ↦ hall i.1 (Finset.mem_range.mp i.2)⟩
  have hcomp₂ : φ₂ ∘ (fun ω (i : ({k} : Finset ℕ)) ↦ ω i) = g := rfl
  have hIndepFG : ProbabilityTheory.IndepFun f g (regenMeasure μEpoch) := by
    rw [← hcomp₁, ← hcomp₂]
    exact hIndepFin.comp hφ₁ hφ₂
  rw [hfg, ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    hf_meas hg_meas hIndepFG]
  have hf_int : ∫⁻ ω, f ω ∂regenMeasure μEpoch =
      (1 - (1 : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) ^ k := by
    change ∫⁻ ω, {ω : ℕ → EpochSample | (k : ℕ∞) ≤ firstGlobalEpoch ω}.indicator 1 ω
      ∂regenMeasure μEpoch = _
    rw [MeasureTheory.lintegral_indicator_one (measurableSet_le_firstGlobalEpoch k),
      regenMeasure_le_firstGlobalEpoch a l b hl μEpoch h_fst k]
  have hg_int : ∫⁻ ω, g ω ∂regenMeasure μEpoch = ∫⁻ e, (e.2.1 + e.2.2) ∂μEpoch := by
    have hm_sum : Measurable (fun e : EpochSample ↦ e.2.1 + e.2.2) := by fun_prop
    rw [← MeasureTheory.lintegral_map hm_sum (measurable_pi_apply k),
      regenMeasure_def, MeasureTheory.Measure.infinitePi_map_eval]
  rw [hf_int, hg_int]

/-- **Exact probabilistic renewal hitting-time theorem**: for any single-epoch probability law
`μEpoch` matching Assumption 1's stationary-region hitting distribution and expected search/escape
durations `τ_search, τ_sad, τ_loc, τ_bar`, the expected total hitting time under
`regenMeasure μEpoch` equals `s * τ_search + a * τ_sad + (l - 1) * τ_loc + b * τ_bar`
(`s = l + b + a`). -/
theorem lintegral_totalHittingTime_eq (a l b : ℕ) (hl : 1 ≤ l)
    (τ_search τ_sad τ_loc τ_bar : ℝ≥0∞)
    (μEpoch : MeasureTheory.Measure EpochSample)
    [MeasureTheory.IsProbabilityMeasure μEpoch]
    (h_fst : μEpoch.map Prod.fst = (regionPMF a l b hl).toMeasure)
    (h_search : ∫⁻ e, e.2.1 ∂μEpoch = τ_search)
    (h_global : ∫⁻ e in {e : EpochSample | e.1 = .globalMin}, e.2.2 ∂μEpoch = 0)
    (h_saddle : ∫⁻ e in {e : EpochSample | e.1 = .saddle}, e.2.2 ∂μEpoch =
      ((a : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * τ_sad)
    (h_local : ∫⁻ e in {e : EpochSample | e.1 = .localMin}, e.2.2 ∂μEpoch =
      (((l - 1 : ℕ) : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * τ_loc)
    (h_barren : ∫⁻ e in {e : EpochSample | e.1 = .barren}, e.2.2 ∂μEpoch =
      ((b : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * τ_bar) :
    ∫⁻ ω, totalHittingTime ω ∂regenMeasure μEpoch =
      ((l + b + a : ℕ) : ℝ≥0∞) * τ_search +
        (a : ℝ≥0∞) * τ_sad +
        ((l - 1 : ℕ) : ℝ≥0∞) * τ_loc +
        (b : ℝ≥0∞) * τ_bar := by
  simp_rw [totalHittingTime_def]
  rw [MeasureTheory.lintegral_tsum fun k ↦ (measurable_epochTerm k).aemeasurable]
  simp_rw [lintegral_epochTerm_eq a l b hl μEpoch h_fst]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, one_sub_one_sub_div_nat (by omega), inv_inv]
  have hesc : ∫⁻ e, e.2.2 ∂μEpoch =
      ((a : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * τ_sad +
        (((l - 1 : ℕ) : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * τ_loc +
        ((b : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * τ_bar := by
    let R : StationaryRegion → Set EpochSample := fun r ↦ {e : EpochSample | e.1 = r}
    have hU : (⋃ r : StationaryRegion, R r) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun e ↦ Set.mem_iUnion.mpr ⟨e.1, rfl⟩
    have hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (R r₁) (R r₂) := fun r₁ r₂ hne ↦
      Set.disjoint_left.mpr fun e h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have hmeas : ∀ r : StationaryRegion, MeasurableSet (R r) :=
      fun r ↦ (measurableSet_singleton r).preimage measurable_fst
    calc ∫⁻ e, e.2.2 ∂μEpoch
        = ∫⁻ e in ⋃ r : StationaryRegion, R r, e.2.2 ∂μEpoch := by
            rw [hU, MeasureTheory.Measure.restrict_univ]
      _ = ∑' r : StationaryRegion, ∫⁻ e in R r, e.2.2 ∂μEpoch :=
            MeasureTheory.lintegral_iUnion hmeas hdisj _
      _ = ∑ r : StationaryRegion, ∫⁻ e in R r, e.2.2 ∂μEpoch := tsum_fintype _
      _ = (∫⁻ e in R .globalMin, e.2.2 ∂μEpoch) +
            (∫⁻ e in R .saddle, e.2.2 ∂μEpoch) +
            (∫⁻ e in R .localMin, e.2.2 ∂μEpoch) +
            (∫⁻ e in R .barren, e.2.2 ∂μEpoch) := sum_stationaryRegion _
      _ = ((a : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * τ_sad +
            (((l - 1 : ℕ) : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * τ_loc +
            ((b : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * τ_bar := by
            rw [h_global, h_saddle, h_local, h_barren, zero_add]
  have hsum : ∫⁻ e, (e.2.1 + e.2.2) ∂μEpoch =
      τ_search +
        (((a : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * τ_sad +
          (((l - 1 : ℕ) : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * τ_loc +
          ((b : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * τ_bar) := by
    rw [MeasureTheory.lintegral_add_left (by fun_prop), h_search, hesc]
  rw [hsum]
  set s : ℝ≥0∞ := ((l + b + a : ℕ) : ℝ≥0∞)
  have hs0 : s ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstop : s ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcancel : ∀ (c : ℕ) (τ : ℝ≥0∞), s * (((c : ℝ≥0∞) / s) * τ) = (c : ℝ≥0∞) * τ := by
    intro c τ
    rw [div_eq_mul_inv, ← mul_assoc, ← mul_assoc, mul_comm s (c : ℝ≥0∞),
      mul_assoc (c : ℝ≥0∞) s s⁻¹, ENNReal.mul_inv_cancel hs0 hstop, mul_one]
  simp only [mul_add, hcancel, add_assoc]

/-- Real-valued Bochner expectation of `totalHittingTime` when the single-epoch search and escape
expectations are finite (`ENNReal.ofReal` of nonnegative reals). -/
theorem integral_totalHittingTime_eq (a l b : ℕ) (hl : 1 ≤ l)
    {τ_search τ_sad τ_loc τ_bar : ℝ}
    (hτ_search : 0 ≤ τ_search) (hτ_sad : 0 ≤ τ_sad) (hτ_loc : 0 ≤ τ_loc) (hτ_bar : 0 ≤ τ_bar)
    (μEpoch : MeasureTheory.Measure EpochSample)
    [MeasureTheory.IsProbabilityMeasure μEpoch]
    (h_fst : μEpoch.map Prod.fst = (regionPMF a l b hl).toMeasure)
    (h_search : ∫⁻ e, e.2.1 ∂μEpoch = ENNReal.ofReal τ_search)
    (h_global : ∫⁻ e in {e : EpochSample | e.1 = .globalMin}, e.2.2 ∂μEpoch = 0)
    (h_saddle : ∫⁻ e in {e : EpochSample | e.1 = .saddle}, e.2.2 ∂μEpoch =
      ((a : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * ENNReal.ofReal τ_sad)
    (h_local : ∫⁻ e in {e : EpochSample | e.1 = .localMin}, e.2.2 ∂μEpoch =
      (((l - 1 : ℕ) : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * ENNReal.ofReal τ_loc)
    (h_barren : ∫⁻ e in {e : EpochSample | e.1 = .barren}, e.2.2 ∂μEpoch =
      ((b : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * ENNReal.ofReal τ_bar) :
    ∫ ω, (totalHittingTime ω).toReal ∂regenMeasure μEpoch =
      ((l + b + a : ℕ) : ℝ) * τ_search +
        (a : ℝ) * τ_sad +
        ((l - 1 : ℕ) : ℝ) * τ_loc +
        (b : ℝ) * τ_bar := by
  have hlint := lintegral_totalHittingTime_eq a l b hl
    (ENNReal.ofReal τ_search) (ENNReal.ofReal τ_sad) (ENNReal.ofReal τ_loc)
    (ENNReal.ofReal τ_bar) μEpoch h_fst h_search h_global h_saddle h_local h_barren
  have hne : ∫⁻ ω, totalHittingTime ω ∂regenMeasure μEpoch ≠ ⊤ := by
    rw [hlint]
    refine ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_toReal measurable_totalHittingTime.aemeasurable
    (MeasureTheory.ae_lt_top measurable_totalHittingTime hne), hlint]
  simp only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hτ_search, ENNReal.toReal_ofReal hτ_sad,
    ENNReal.toReal_ofReal hτ_loc, ENNReal.toReal_ofReal hτ_bar,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top,
    ENNReal.add_ne_top, ne_eq, not_false_eq_true, and_self]

/-- Conditional `(s - 1)` reformulation of `integral_totalHittingTime_eq` for `1 < s = l + b + a`,
separating the final global-minimum epoch from the expected `s - 1` failed epochs (each
conditioned on the `(s - 1) / s`-probability non-global event). -/
theorem integral_totalHittingTime_eq_sub_one (a l b : ℕ) (hl : 1 ≤ l) (hs : 1 < l + b + a)
    {τ_search τ_sad τ_loc τ_bar : ℝ}
    (hτ_search : 0 ≤ τ_search) (hτ_sad : 0 ≤ τ_sad) (hτ_loc : 0 ≤ τ_loc) (hτ_bar : 0 ≤ τ_bar)
    (μEpoch : MeasureTheory.Measure EpochSample)
    [MeasureTheory.IsProbabilityMeasure μEpoch]
    (h_fst : μEpoch.map Prod.fst = (regionPMF a l b hl).toMeasure)
    (h_search : ∫⁻ e, e.2.1 ∂μEpoch = ENNReal.ofReal τ_search)
    (h_global : ∫⁻ e in {e : EpochSample | e.1 = .globalMin}, e.2.2 ∂μEpoch = 0)
    (h_saddle : ∫⁻ e in {e : EpochSample | e.1 = .saddle}, e.2.2 ∂μEpoch =
      ((a : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * ENNReal.ofReal τ_sad)
    (h_local : ∫⁻ e in {e : EpochSample | e.1 = .localMin}, e.2.2 ∂μEpoch =
      (((l - 1 : ℕ) : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * ENNReal.ofReal τ_loc)
    (h_barren : ∫⁻ e in {e : EpochSample | e.1 = .barren}, e.2.2 ∂μEpoch =
      ((b : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * ENNReal.ofReal τ_bar) :
    ∫ ω, (totalHittingTime ω).toReal ∂regenMeasure μEpoch =
      τ_search +
        ((l + b + a - 1 : ℕ) : ℝ) *
          (τ_search +
            (a : ℝ) * τ_sad / ((l + b + a - 1 : ℕ) : ℝ) +
            ((l - 1 : ℕ) : ℝ) * τ_loc / ((l + b + a - 1 : ℕ) : ℝ) +
            (b : ℝ) * τ_bar / ((l + b + a - 1 : ℕ) : ℝ)) := by
  rw [integral_totalHittingTime_eq a l b hl hτ_search hτ_sad hτ_loc hτ_bar μEpoch h_fst h_search
    h_global h_saddle h_local h_barren]
  have hs1 : ((l + b + a - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ((l + b + a : ℕ) : ℝ) = 1 + ((l + b + a - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : l + b + a = 1 + (l + b + a - 1))
  rw [hsum]
  field_simp [hs1]
  ring

end RegenerativeProcess

/-! ### Part C: Finite-State Absorbing Markov Chain Mean Hitting Time Bridge -/

section AbsorbingMarkovChain

instance instMeasurableSpaceOptionStationaryRegion :
    MeasurableSpace (Option StationaryRegion) := ⊤

instance instMeasurableSingletonClassOptionStationaryRegion :
    MeasurableSingletonClass (Option StationaryRegion) :=
  ⟨fun _ ↦ trivial⟩

/-- Absorbing Markov transition kernel on `Option StationaryRegion`:
- `none` is an absorbing state;
- `some .globalMin` transitions to `none` in `1` step;
- `some r` for `r ≠ .globalMin` samples a fresh stationary region from `regionPMF a l b hl`,
  absorbing into `none` upon hitting `.globalMin` and continuing at `some r'` otherwise. -/
def stationaryStepKernel (a l b : ℕ) (hl : 1 ≤ l) :
    ProbabilityTheory.Kernel (Option StationaryRegion) (Option StationaryRegion) where
  toFun
    | none => MeasureTheory.Measure.dirac none
    | some .globalMin => MeasureTheory.Measure.dirac none
    | some _ => (regionPMF a l b hl).toMeasure.map fun r : StationaryRegion ↦
        match r with
        | .globalMin => none
        | _ => some r
  measurable' := measurable_from_top

/-- `stationaryStepKernel a l b hl` is a Markov kernel. -/
instance isMarkovKernel_stationaryStepKernel (a l b : ℕ) (hl : 1 ≤ l) :
    ProbabilityTheory.IsMarkovKernel (stationaryStepKernel a l b hl) := by
  refine ⟨fun x ↦ ?_⟩
  rcases x with _ | r
  · change MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.dirac none)
    infer_instance
  · cases r
    · change MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.dirac none)
      infer_instance
    all_goals
      change MeasureTheory.IsProbabilityMeasure
        ((regionPMF a l b hl).toMeasure.map fun r' : StationaryRegion ↦
          match r' with
          | .globalMin => none
          | _ => some r')
      exact (MeasureTheory.Measure.isProbabilityMeasure_map_iff
        measurable_from_top.aemeasurable).2 inferInstance

/-- Exact mean hitting time into `{none}` for `stationaryStepKernel a l b hl`: `0` at `none`,
`1` at `some .globalMin`, and `s = l + b + a` at every non-global state `some r`. -/
theorem meanSetHittingTime_stationaryStepKernel (a l b : ℕ) (hl : 1 ≤ l) :
    (stationaryStepKernel a l b hl).meanSetHittingTime {none} none = 0 ∧
    (stationaryStepKernel a l b hl).meanSetHittingTime {none} (some .globalMin) = 1 ∧
    (∀ r : StationaryRegion, r ≠ .globalMin →
      (stationaryStepKernel a l b hl).meanSetHittingTime {none} (some r) =
        ((l + b + a : ℕ) : ℝ≥0∞)) := by
  let κ := stationaryStepKernel a l b hl
  let stepMap : StationaryRegion → Option StationaryRegion := fun r ↦
    match r with
    | .globalMin => none
    | _ => some r
  let g : Option StationaryRegion → ℝ≥0∞
    | none => 0
    | some .globalMin => 1
    | some _ => ((l + b + a : ℕ) : ℝ≥0∞)
  have hg_meas : Measurable g := measurable_from_top
  have hg_fin : ∀ x, g x ≠ ⊤ := fun x ↦ by
    rcases x with _ | r
    · exact ENNReal.zero_ne_top
    · cases r
      · exact ENNReal.one_ne_top
      all_goals exact ENNReal.natCast_ne_top _
  have hg_zero : ∀ x ∈ ({none} : Set (Option StationaryRegion)), g x = 0 := by
    rintro x rfl
    rfl
  have hnonGlob_step :
      1 + ∫⁻ y, g y ∂((regionPMF a l b hl).toMeasure.map stepMap) =
        ((l + b + a : ℕ) : ℝ≥0∞) := by
    rw [MeasureTheory.lintegral_map hg_meas measurable_from_top,
      MeasureTheory.lintegral_fintype, sum_stationaryRegion]
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), regionPMF_apply]
    simp only [g, stepMap]
    set s : ℝ≥0∞ := ((l + b + a : ℕ) : ℝ≥0∞)
    have hs0 : s ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstop : s ≠ ⊤ := ENNReal.natCast_ne_top _
    have hcancel : ∀ c : ℕ, s * ((c : ℝ≥0∞) / s) = (c : ℝ≥0∞) := fun c ↦ by
      rw [div_eq_mul_inv, ← mul_assoc, mul_comm s (c : ℝ≥0∞), mul_assoc,
        ENNReal.mul_inv_cancel hs0 hstop, mul_one]
    simp only [regionCount_globalMin, regionCount_saddle, regionCount_localMin,
      regionCount_barren, zero_mul, zero_add, hcancel]
    have h1 : 1 + (a + (l - 1) + b) = l + b + a := by omega
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, h1]
  have hg_eq : ∀ x ∉ ({none} : Set (Option StationaryRegion)),
      g x = 1 + ∫⁻ y, g y ∂(κ x) := by
    intro x hx
    rcases x with _ | r
    · exact absurd rfl hx
    · cases r
      · change (1 : ℝ≥0∞) = 1 + ∫⁻ y, g y ∂(MeasureTheory.Measure.dirac none)
        rw [MeasureTheory.lintegral_dirac' _ hg_meas]
        simp [g]
      all_goals
        change ((l + b + a : ℕ) : ℝ≥0∞) =
          1 + ∫⁻ y, g y ∂((regionPMF a l b hl).toMeasure.map stepMap)
        exact hnonGlob_step.symm
  have hreach : ∀ x : Option StationaryRegion,
      ∃ n, 0 < (κ ^ n) x ({none} : Set (Option StationaryRegion)) := by
    intro x
    rcases x with _ | r
    · refine ⟨0, ?_⟩
      rw [pow_zero, ProbabilityTheory.Kernel.one_def, ProbabilityTheory.Kernel.id_apply]
      simp
    · cases r
      · refine ⟨1, ?_⟩
        rw [pow_one]
        change 0 < (MeasureTheory.Measure.dirac (none : Option StationaryRegion)) {none}
        simp
      all_goals
        refine ⟨1, ?_⟩
        rw [pow_one]
        change 0 < ((regionPMF a l b hl).toMeasure.map stepMap) {none}
        rw [MeasureTheory.Measure.map_apply measurable_from_top (measurableSet_singleton none)]
        have hsub : ({StationaryRegion.globalMin} : Set StationaryRegion) ⊆
            stepMap ⁻¹' {none} := by
          rintro y rfl
          rfl
        refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hsub)
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          regionPMF_apply, regionCount_globalMin, Nat.cast_one]
        exact ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top _)
  have hmain := ProbabilityTheory.Kernel.eq_meanSetHittingTime_of_finite
    (κ := κ) (measurableSet_singleton none) hg_meas hg_fin hg_zero hg_eq hreach
  refine ⟨(hmain none).symm, (hmain (some .globalMin)).symm, fun r hr ↦ ?_⟩
  rw [← hmain (some r)]
  cases r
  · exact absurd rfl hr
  all_goals rfl

/-- From `some .globalMin`, `stationaryStepKernel a l b hl` hits `{none}` in expected time `1`. -/
theorem meanSetHittingTime_stationaryStepKernel_global (a l b : ℕ) (hl : 1 ≤ l) :
    (stationaryStepKernel a l b hl).meanSetHittingTime {none} (some .globalMin) = 1 := by
  exact (meanSetHittingTime_stationaryStepKernel a l b hl).2.1

/-- From any non-global state `some r` (`r ≠ .globalMin`), `stationaryStepKernel a l b hl` hits
`{none}` in expected time `s = l + b + a`. -/
theorem meanSetHittingTime_stationaryStepKernel_nonGlobal (a l b : ℕ) (hl : 1 ≤ l)
    {r : StationaryRegion} (hr : r ≠ .globalMin) :
    (stationaryStepKernel a l b hl).meanSetHittingTime {none} (some r) =
      ((l + b + a : ℕ) : ℝ≥0∞) := by
  exact (meanSetHittingTime_stationaryStepKernel a l b hl).2.2 r hr

end AbsorbingMarkovChain

end Papers.arxiv_2311_18090

end
