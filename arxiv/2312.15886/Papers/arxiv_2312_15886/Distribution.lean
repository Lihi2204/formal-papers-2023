module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Factorial Moments of the
   Geometric Distribution of Order k", arXiv:2312.15886, https://arxiv.org/abs/2312.15886.
   Original paper copyright (c) 2023 S. R. Mane, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.GeneratingFunction

import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# The Geometric Distribution of Order $k$

This module formalizes the geometric distribution of order $k$ from S. R. Mane,
*Factorial Moments of the Geometric Distribution of Order $k$* (`arXiv:2312.15886`):
the waiting time `firstSuccessRunTime` for the first run of $k$ consecutive successes in a
sequence of independent Bernoulli($p$) trials, the canonical infinite-product model
`bernoulliTrialsMeasure` and pushforward law `geomOrderMeasure`, universality across arbitrary
i.i.d. Bernoulli($p$) processes, almost-sure finiteness, initial values, the linear recurrence
for the probability mass function `geomOrderPMFReal`, exponential tail bounds and exponential
moments, $L^p$ and falling-factorial integrability, the $k = 1$ reduction to Mathlib's
`geometricMeasure`, and the complex and real probability generating functions.

## Main declarations

- **Success runs and first run waiting time**:
  - `ProbabilityTheory.IsSuccessRunAt`, `ProbabilityTheory.isSuccessRunAt_def`,
    `ProbabilityTheory.isSuccessRunAt_iff`, `ProbabilityTheory.measurableSet_isSuccessRunAt`.
  - `ProbabilityTheory.firstSuccessRunTime`, `ProbabilityTheory.firstSuccessRunTime_def`,
    `ProbabilityTheory.firstSuccessRunTime_eq_find`,
    `ProbabilityTheory.firstSuccessRunTime_eq_zero_of_not_exists`,
    `ProbabilityTheory.isSuccessRunAt_firstSuccessRunTime`,
    `ProbabilityTheory.firstSuccessRunTime_le`, `ProbabilityTheory.firstSuccessRunTime_eq_iff`,
    `ProbabilityTheory.firstSuccessRunTime_eq_iff_of_pos`,
    `ProbabilityTheory.measurable_firstSuccessRunTime`.
- **Canonical product space and geometric law of order $k$**:
  - `ProbabilityTheory.bernoulliTrialsMeasure`, `ProbabilityTheory.bernoulliTrialsMeasure_def`,
    `ProbabilityTheory.bernoulliTrialsMeasure_eq_of_mem_Icc`,
    `ProbabilityTheory.bernoulliTrialsMeasure_eq_zero_of_not_mem`,
    `ProbabilityTheory.isProbabilityMeasure_bernoulliTrialsMeasure`,
    `ProbabilityTheory.measurable_eval_bernoulliTrials`,
    `ProbabilityTheory.iIndepFun_eval_bernoulliTrialsMeasure`,
    `ProbabilityTheory.hasLaw_eval_bernoulliTrialsMeasure`.
  - `ProbabilityTheory.geomOrderMeasure`, `ProbabilityTheory.geomOrderMeasure_def`,
    `ProbabilityTheory.geomOrderMeasure_eq_zero_of_not_mem`,
    `ProbabilityTheory.isProbabilityMeasure_geomOrderMeasure`.
  - `ProbabilityTheory.geomOrderPMFReal`, `ProbabilityTheory.geomOrderPMFReal_def`,
    `ProbabilityTheory.geomOrderPMFReal_nonneg`, `ProbabilityTheory.geomOrderPMFReal_le_one`,
    `ProbabilityTheory.hasSum_geomOrderPMFReal`.
- **Process universality and almost-sure finiteness**:
  - `ProbabilityTheory.hasLaw_firstSuccessRunTime`,
    `ProbabilityTheory.measureReal_firstSuccessRunTime_eq`,
    `ProbabilityTheory.ae_exists_isSuccessRunAt`,
    `ProbabilityTheory.ae_le_firstSuccessRunTime`.
- **Initial values, recurrence, tails, moments, and `k = 1` equivalence**:
  - `ProbabilityTheory.geomOrderPMFReal_eq_zero_of_pos_of_lt`,
    `ProbabilityTheory.geomOrderPMFReal_zero`, `ProbabilityTheory.geomOrderPMFReal_eq_zero_of_lt`,
    `ProbabilityTheory.geomOrderPMFReal_self`, `ProbabilityTheory.geomOrderPMFReal_recurrence`,
    `ProbabilityTheory.geomOrderPMFReal_of_mem_Icc`, `ProbabilityTheory.geomOrderMeasure_tail_le`,
    `ProbabilityTheory.exists_pos_integrable_exp_mul_geomOrderMeasure`,
    `ProbabilityTheory.integrable_descFactorial_firstSuccessRunTime`,
    `ProbabilityTheory.memLp_firstSuccessRunTime`,
    `ProbabilityTheory.geomOrderMeasure_one_eq_map_succ`,
    `ProbabilityTheory.geomOrderPMFReal_one_succ`.
- **Probability generating function and erratum disproof**:
  - `ProbabilityTheory.geomOrderPMFReal_pgf_den_sum_ne_zero`,
    `ProbabilityTheory.geomOrderPMFReal_pgf_den_ne_zero`,
    `ProbabilityTheory.hasSum_geomOrderPMFReal_mul_pow_of_summable`,
    `ProbabilityTheory.hasSum_geomOrderPMFReal_mul_pow_of_abs_le_one`,
    `ProbabilityTheory.hasSum_geomOrderPMFReal_mul_pow_eq_div_of_summable`,
    `ProbabilityTheory.hasSum_geomOrderPMFReal_mul_pow_eq_div_of_abs_le_one`,
    `ProbabilityTheory.pgf_firstSuccessRunTime_eq_div_sum`,
    `ProbabilityTheory.pgf_firstSuccessRunTime_eq_div`,
    `ProbabilityTheory.pgf_geomOrderMeasure_eq_div_sum_of_integrable`,
    `ProbabilityTheory.pgf_geomOrderMeasure_eq_div_of_integrable`,
    `ProbabilityTheory.errata_pgf_second_equality_counterexample`,
    `ProbabilityTheory.pgf_geomOrderMeasure_ne_errata_second_form`.

## Source correspondence

- `main.tex`:
  - Definition of $N_k$ and $f_k(n)$ (lines 153–157, 169): `IsSuccessRunAt`,
    `firstSuccessRunTime`, `geomOrderMeasure`, `geomOrderPMFReal`, `hasLaw_firstSuccessRunTime`,
    `measureReal_firstSuccessRunTime_eq`, `ae_exists_isSuccessRunAt`,
    `geomOrderMeasure_one_eq_map_succ`.
  - `\label{eq:pgf}` (lines 159–163): `hasSum_geomOrderPMFReal_mul_pow_of_summable`,
    `hasSum_geomOrderPMFReal_mul_pow_of_abs_le_one`,
    `hasSum_geomOrderPMFReal_mul_pow_eq_div_of_summable`,
    `hasSum_geomOrderPMFReal_mul_pow_eq_div_of_abs_le_one`, `pgf_firstSuccessRunTime_eq_div_sum`,
    `pgf_firstSuccessRunTime_eq_div`, `pgf_geomOrderMeasure_eq_div_of_integrable`.
  - `\label{eq:recrel}` and initial conditions (lines 172–177, 273–274, 312):
    `geomOrderPMFReal_eq_zero_of_lt`, `geomOrderPMFReal_zero`, `geomOrderPMFReal_self`,
    `geomOrderPMFReal_recurrence`, `geomOrderPMFReal_of_mem_Icc`.

## Formalization Notes

- In `\eqref{eq:pgf}` (`main.tex` line 162), the right-hand denominator is printed with
  `1 + pk + \dots + k^{k-1}s^{k-1}` instead of `1 + ps + \dots + p^{k-1}s^{k-1}`.
  `ProbabilityTheory.errata_pgf_second_equality_counterexample` and
  `ProbabilityTheory.pgf_geomOrderMeasure_ne_errata_second_form` give a concrete disproof at
  `k = 3`, `p = 1 / 2`, `q = 1 - p`, `s = 1 / 4` (where the three explicit `j = 0, 1, 2` terms
  give positive denominator `79 / 128` and `1 / 439 ≠ 1 / 316`), and the repaired second form is
  proved in `ProbabilityTheory.hasSum_geomOrderPMFReal_mul_pow_of_summable`,
  `ProbabilityTheory.hasSum_geomOrderPMFReal_mul_pow_of_abs_le_one`, and
  `ProbabilityTheory.pgf_firstSuccessRunTime_eq_div_sum`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Success runs and first waiting time -/

section WaitingTime

variable {Ω : Type*}

/-- Predicate asserting that `k` consecutive trials ending at index `n` (that is, indices
`n - k, ..., n - 1`, requiring `k ≤ n`) are all successes (`true`). -/
def IsSuccessRunAt (X : ℕ → Ω → Bool) (k n : ℕ) (ω : Ω) : Prop :=
  k ≤ n ∧ ∀ i ∈ Finset.Ico (n - k) n, X i ω = true

/-- Defining equation for `ProbabilityTheory.IsSuccessRunAt`. -/
theorem isSuccessRunAt_def (X : ℕ → Ω → Bool) (k n : ℕ) (ω : Ω) :
    IsSuccessRunAt X k n ω = (k ≤ n ∧ ∀ i ∈ Finset.Ico (n - k) n, X i ω = true) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsSuccessRunAt`. -/
@[simp, grind =]
theorem isSuccessRunAt_iff (X : ℕ → Ω → Bool) (k n : ℕ) (ω : Ω) :
    IsSuccessRunAt X k n ω ↔ k ≤ n ∧ ∀ i ∈ Finset.Ico (n - k) n, X i ω = true :=
  Iff.rfl

/-- Measurability of the event `{ω | IsSuccessRunAt X k n ω}` when each trial `X i` is
measurable. -/
theorem measurableSet_isSuccessRunAt [MeasurableSpace Ω] {X : ℕ → Ω → Bool}
    (hX : ∀ i, Measurable (X i)) (k n : ℕ) :
    MeasurableSet {ω | IsSuccessRunAt X k n ω} := by
  have hset : {ω | IsSuccessRunAt X k n ω} =
      {ω : Ω | k ≤ n} ∩ ⋂ i ∈ Finset.Ico (n - k) n, X i ⁻¹' {true} := by
    ext ω
    simp [IsSuccessRunAt]
  rw [hset]
  refine (MeasurableSet.const (k ≤ n)).inter ?_
  exact Finset.measurableSet_biInter _ fun i _ ↦ (hX i) (measurableSet_singleton true)

/-- Waiting time for the first run of `k` consecutive successes in the sequence `X`, totalized
to `0` when no run of `k` consecutive successes occurs. -/
noncomputable def firstSuccessRunTime (X : ℕ → Ω → Bool) (k : ℕ) (ω : Ω) : ℕ := by
  classical exact if h : ∃ n, IsSuccessRunAt X k n ω then Nat.find h else 0

/-- Defining equation for `ProbabilityTheory.firstSuccessRunTime`. -/
theorem firstSuccessRunTime_def (X : ℕ → Ω → Bool) (k : ℕ) (ω : Ω) :
    firstSuccessRunTime X k ω =
      @dite ℕ (∃ n, IsSuccessRunAt X k n ω) (Classical.propDecidable _)
        (fun h ↦ @Nat.find (fun n ↦ IsSuccessRunAt X k n ω) (Classical.decPred _) h)
        (fun _ ↦ 0) :=
  rfl

/-- Evaluation of `firstSuccessRunTime` as `Nat.find` when a run of `k` consecutive successes
eventually occurs. -/
theorem firstSuccessRunTime_eq_find {X : ℕ → Ω → Bool} {k : ℕ} {ω : Ω}
    (h : ∃ n, IsSuccessRunAt X k n ω) :
    firstSuccessRunTime X k ω =
      @Nat.find (fun n ↦ IsSuccessRunAt X k n ω) (Classical.decPred _) h := by
  rw [firstSuccessRunTime_def]
  split_ifs
  rfl

/-- Evaluation of `firstSuccessRunTime` as `0` when no run of `k` consecutive successes occurs. -/
theorem firstSuccessRunTime_eq_zero_of_not_exists {X : ℕ → Ω → Bool} {k : ℕ} {ω : Ω}
    (h : ¬ ∃ n, IsSuccessRunAt X k n ω) :
    firstSuccessRunTime X k ω = 0 := by
  rw [firstSuccessRunTime_def]
  split_ifs
  rfl

/-- If some run of `k` consecutive successes occurs, then `firstSuccessRunTime` achieves a run
of `k` consecutive successes. -/
theorem isSuccessRunAt_firstSuccessRunTime {X : ℕ → Ω → Bool} {k : ℕ} {ω : Ω}
    (h : ∃ n, IsSuccessRunAt X k n ω) :
    IsSuccessRunAt X k (firstSuccessRunTime X k ω) ω := by
  classical
  rw [firstSuccessRunTime_eq_find h]
  exact Nat.find_spec h

/-- Any index `n` witnessing `IsSuccessRunAt X k n ω` bounds `firstSuccessRunTime X k ω` from
above. -/
theorem firstSuccessRunTime_le {X : ℕ → Ω → Bool} {k n : ℕ} {ω : Ω}
    (hn : IsSuccessRunAt X k n ω) :
    firstSuccessRunTime X k ω ≤ n := by
  classical
  have h : ∃ m, IsSuccessRunAt X k m ω := ⟨n, hn⟩
  rw [firstSuccessRunTime_eq_find h]
  exact Nat.find_min' h hn

/-- Exact characterization of `firstSuccessRunTime X k ω = n` for all `k` and `n`. -/
theorem firstSuccessRunTime_eq_iff {X : ℕ → Ω → Bool} {k n : ℕ} {ω : Ω} :
    firstSuccessRunTime X k ω = n ↔
      (IsSuccessRunAt X k n ω ∧ ∀ m < n, ¬ IsSuccessRunAt X k m ω) ∨
        (n = 0 ∧ ¬ ∃ m, IsSuccessRunAt X k m ω) := by
  classical
  by_cases h : ∃ m, IsSuccessRunAt X k m ω
  · rw [firstSuccessRunTime_eq_find h, Nat.find_eq_iff]
    simp only [h, not_true_eq_false, and_false, or_false]
  · rw [firstSuccessRunTime_eq_zero_of_not_exists h]
    constructor
    · intro hn
      exact Or.inr ⟨hn.symm, h⟩
    · rintro (⟨hn, _⟩ | ⟨rfl, _⟩)
      · exact (h ⟨n, hn⟩).elim
      · rfl

/-- Characterization of `firstSuccessRunTime X k ω = n` when `0 < n`. -/
theorem firstSuccessRunTime_eq_iff_of_pos {X : ℕ → Ω → Bool} {k n : ℕ} {ω : Ω} (hn : 0 < n) :
    firstSuccessRunTime X k ω = n ↔
      IsSuccessRunAt X k n ω ∧ ∀ m < n, ¬ IsSuccessRunAt X k m ω := by
  rw [firstSuccessRunTime_eq_iff]
  simp [hn.ne']

/-- Measurability of `firstSuccessRunTime X k` when every coordinate `X i` is measurable. -/
theorem measurable_firstSuccessRunTime [MeasurableSpace Ω] {X : ℕ → Ω → Bool}
    (hX : ∀ i, Measurable (X i)) (k : ℕ) :
    Measurable (firstSuccessRunTime X k) := by
  refine measurable_to_countable' fun n ↦ ?_
  have hset : firstSuccessRunTime X k ⁻¹' {n} =
      ({ω | IsSuccessRunAt X k n ω} ∩ ⋂ m < n, {ω | IsSuccessRunAt X k m ω}ᶜ) ∪
        ({ω : Ω | n = 0} ∩ (⋃ m : ℕ, {ω | IsSuccessRunAt X k m ω})ᶜ) := by
    ext ω
    simp [firstSuccessRunTime_eq_iff]
  rw [hset]
  refine MeasurableSet.union ?_ ?_
  · refine (measurableSet_isSuccessRunAt hX k n).inter ?_
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_isSuccessRunAt hX k m).compl
  · exact (MeasurableSet.const (n = 0)).inter
      (MeasurableSet.iUnion fun m ↦ measurableSet_isSuccessRunAt hX k m).compl

end WaitingTime

/-! ### 2. Canonical Bernoulli trials space and geometric distribution of order `k` -/

section CanonicalDistribution

/-- Canonical probability measure on infinite sequences of Boolean Bernoulli(`p`) trials for
`p ∈ [0, 1]`, totalized to `0` outside `[0, 1]`. -/
noncomputable def bernoulliTrialsMeasure (p : ℝ) : Measure (ℕ → Bool) :=
  @dite _ (0 ≤ p ∧ p ≤ 1) (Classical.propDecidable _)
    (fun h ↦ Measure.infinitePi (fun _ : ℕ ↦ Ber(true, false, ⟨p, h.1, h.2⟩)))
    (fun _ ↦ 0)

/-- Defining equation for `ProbabilityTheory.bernoulliTrialsMeasure`. -/
theorem bernoulliTrialsMeasure_def (p : ℝ) :
    bernoulliTrialsMeasure p =
      @dite _ (0 ≤ p ∧ p ≤ 1) (Classical.propDecidable _)
        (fun h ↦ Measure.infinitePi (fun _ : ℕ ↦ Ber(true, false, ⟨p, h.1, h.2⟩)))
        (fun _ ↦ 0) :=
  rfl

/-- For `p ∈ [0, 1]`, `bernoulliTrialsMeasure p` is the infinite product of
`Ber(true, false, p)`. -/
theorem bernoulliTrialsMeasure_eq_of_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliTrialsMeasure p =
      Measure.infinitePi (fun _ : ℕ ↦ Ber(true, false, ⟨p, hp0, hp1⟩)) := by
  rw [bernoulliTrialsMeasure_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hp0, hp1⟩)

/-- Outside `[0, 1]`, `bernoulliTrialsMeasure p` vanishes. -/
theorem bernoulliTrialsMeasure_eq_zero_of_not_mem {p : ℝ} (hp : ¬ (0 ≤ p ∧ p ≤ 1)) :
    bernoulliTrialsMeasure p = 0 := by
  rw [bernoulliTrialsMeasure_def]
  split_ifs
  rfl

/-- For `p ∈ [0, 1]`, `bernoulliTrialsMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliTrialsMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliTrialsMeasure p) := by
  rw [bernoulliTrialsMeasure_eq_of_mem_Icc hp0 hp1]
  infer_instance

/-- Each coordinate projection on the canonical sequence space `ℕ → Bool` is measurable. -/
theorem measurable_eval_bernoulliTrials (i : ℕ) :
    Measurable (fun ω : ℕ → Bool ↦ ω i) :=
  measurable_pi_apply i

/-- Under `bernoulliTrialsMeasure p` for `p ∈ [0, 1]`, the coordinate trials are mutually
independent. -/
theorem iIndepFun_eval_bernoulliTrialsMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    iIndepFun (fun i (ω : ℕ → Bool) ↦ ω i) (bernoulliTrialsMeasure p) := by
  rw [bernoulliTrialsMeasure_eq_of_mem_Icc hp0 hp1]
  exact iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Ber(true, false, ⟨p, hp0, hp1⟩))

/-- Under `bernoulliTrialsMeasure p` for `p ∈ [0, 1]`, every coordinate trial has law
`Ber(true, false, ⟨p, hp0, hp1⟩)`. -/
theorem hasLaw_eval_bernoulliTrialsMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : ℕ) :
    HasLaw (fun ω : ℕ → Bool ↦ ω i) Ber(true, false, ⟨p, hp0, hp1⟩)
      (bernoulliTrialsMeasure p) where
  aemeasurable := (measurable_eval_bernoulliTrials i).aemeasurable
  map_eq := by
    rw [bernoulliTrialsMeasure_eq_of_mem_Icc hp0 hp1, Measure.infinitePi_map_eval]

/-- The geometric distribution of order `k` with success probability `p` as a measure on `ℕ`,
defined as the pushforward of `bernoulliTrialsMeasure p` by `firstSuccessRunTime`. -/
noncomputable def geomOrderMeasure (k : ℕ) (p : ℝ) : Measure ℕ :=
  (bernoulliTrialsMeasure p).map (firstSuccessRunTime (fun i ω ↦ ω i) k)

/-- Defining equation for `ProbabilityTheory.geomOrderMeasure`. -/
theorem geomOrderMeasure_def (k : ℕ) (p : ℝ) :
    geomOrderMeasure k p =
      (bernoulliTrialsMeasure p).map (firstSuccessRunTime (fun i ω ↦ ω i) k) :=
  rfl

/-- Outside `[0, 1]`, `geomOrderMeasure k p` vanishes. -/
theorem geomOrderMeasure_eq_zero_of_not_mem (k : ℕ) {p : ℝ} (hp : ¬ (0 ≤ p ∧ p ≤ 1)) :
    geomOrderMeasure k p = 0 := by
  rw [geomOrderMeasure_def, bernoulliTrialsMeasure_eq_zero_of_not_mem hp, Measure.map_zero]

/-- For `p ∈ [0, 1]`, `geomOrderMeasure k p` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_geomOrderMeasure (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (geomOrderMeasure k p) := by
  let _ := isProbabilityMeasure_bernoulliTrialsMeasure hp0 hp1
  rw [geomOrderMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_firstSuccessRunTime measurable_eval_bernoulliTrials k).aemeasurable).mpr
    inferInstance

/-- The real-valued probability mass function `f_k(n) = (geomOrderMeasure k p).real {n}` of the
geometric distribution of order `k`. -/
noncomputable def geomOrderPMFReal (k : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  (geomOrderMeasure k p).real {n}

/-- Defining equation for `ProbabilityTheory.geomOrderPMFReal`. -/
theorem geomOrderPMFReal_def (k : ℕ) (p : ℝ) (n : ℕ) :
    geomOrderPMFReal k p n = (geomOrderMeasure k p).real {n} :=
  rfl

/-- Nonnegativity of `geomOrderPMFReal`. -/
theorem geomOrderPMFReal_nonneg (k : ℕ) (p : ℝ) (n : ℕ) :
    0 ≤ geomOrderPMFReal k p n :=
  measureReal_nonneg

/-- Upper bound `geomOrderPMFReal k p n ≤ 1` for all `k`, `p`, `n`. -/
theorem geomOrderPMFReal_le_one (k : ℕ) (p : ℝ) (n : ℕ) :
    geomOrderPMFReal k p n ≤ 1 := by
  by_cases hp : 0 ≤ p ∧ p ≤ 1
  · let _ := isProbabilityMeasure_geomOrderMeasure k hp.1 hp.2
    rw [geomOrderPMFReal_def]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · rw [geomOrderPMFReal_def, geomOrderMeasure_eq_zero_of_not_mem k hp]
    simp

/-- For `p ∈ [0, 1]`, the point masses `geomOrderPMFReal k p n` sum to `1`. -/
theorem hasSum_geomOrderPMFReal (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    HasSum (geomOrderPMFReal k p) 1 := by
  let _ := isProbabilityMeasure_geomOrderMeasure k hp0 hp1
  convert hasSum_pgf (geomOrderMeasure k p) (t := 1) (by simp) using 1
  · ext n
    simp [geomOrderPMFReal_def]
  · simp

end CanonicalDistribution

/-! ### 3. Universality across arbitrary i.i.d. Bernoulli(p) processes and a.s. finiteness -/

section ProcessUniversality

private def noRunBefore {Ω : Type*} (X : ℕ → Ω → Bool) (k m : ℕ) : Set Ω :=
  ⋂ j ∈ Finset.range m, {ω | ¬ IsSuccessRunAt X k ((j + 1) * k) ω}

private lemma measureReal_isSuccessRunAt_block {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → Bool} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0, hp1⟩) μ)
    (k j : ℕ) :
    μ.real {ω | IsSuccessRunAt X k ((j + 1) * k) ω} = p ^ k := by
  have hk_le : k ≤ (j + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos j)
  have hsub : (j + 1) * k - k = j * k := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
  have hset : {ω | IsSuccessRunAt X k ((j + 1) * k) ω} =
      ⋂ i ∈ Finset.Ico (j * k) ((j + 1) * k), X i ⁻¹' {true} := by
    ext ω
    simp [IsSuccessRunAt, hk_le, hsub]
  rw [hset, measureReal_def, hX_indep.measure_inter_preimage_eq_mul _
    (fun _ _ ↦ measurableSet_singleton true), ENNReal.toReal_prod]
  have hterm (i : ℕ) : (μ (X i ⁻¹' {true})).toReal = p := by
    rw [← measureReal_def, ← map_measureReal_apply (hX_meas i) (measurableSet_singleton true),
      (hX_law i).map_eq]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem ⟨p, hp0, hp1⟩
      (measurableSet_singleton true) rfl (by simp)
  have hcard : (j + 1) * k - j * k = k := by
    rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  simp_rw [hterm]
  rw [Finset.prod_const, Nat.card_Ico, hcard]

private lemma measureReal_noRunBefore_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0, hp1⟩) μ)
    (k m : ℕ) :
    μ.real (noRunBefore X k m) = (1 - p ^ k) ^ m := by
  induction m with
  | zero =>
    simp [noRunBefore]
  | succ m ih =>
    have hsplit : noRunBefore X k (m + 1) =
        noRunBefore X k m ∩ {ω | ¬ IsSuccessRunAt X k ((m + 1) * k) ω} := by
      ext ω
      simp only [noRunBefore, Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h m (Nat.lt_succ_self m)⟩,
        fun ⟨h1, h2⟩ j hj ↦ (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (h1 j) (fun heq ↦ heq ▸ h2)⟩
    let S : Finset ℕ := Finset.range (m * k)
    let T : Finset ℕ := Finset.Ico (m * k) ((m + 1) * k)
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro i hiS hiT
      rw [Finset.mem_range] at hiS
      rw [Finset.mem_Ico] at hiT
      omega
    have hind : IndepFun (fun ω (i : S) ↦ X i ω) (fun ω (i : T) ↦ X i ω) μ :=
      hX_indep.indepFun_finset S T hST hX_meas
    let A_set : Set (S → Bool) := {y : S → Bool | ∀ j (hj : j ∈ Finset.range m),
      ¬ (k ≤ (j + 1) * k ∧
        ∀ i (hi : i ∈ Finset.Ico ((j + 1) * k - k) ((j + 1) * k)),
          y ⟨i, Finset.mem_range.2 (by
            have hj' : j < m := Finset.mem_range.1 hj
            have hi_lt : i < (j + 1) * k := (Finset.mem_Ico.1 hi).2
            calc i < (j + 1) * k := hi_lt
              _ ≤ m * k := Nat.mul_le_mul_right k hj')⟩ = true)}
    have hA : noRunBefore X k m = (fun ω (i : S) ↦ X i ω) ⁻¹' A_set := by
      ext ω
      simp only [noRunBefore, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq,
        Set.mem_preimage, isSuccessRunAt_iff, A_set]
    have hk_le : k ≤ (m + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos m)
    have hsub : (m + 1) * k - k = m * k := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
    let B_set : Set (T → Bool) := {y : T → Bool | ¬ ∀ i : T, y i = true}
    have hB : {ω | ¬ IsSuccessRunAt X k ((m + 1) * k) ω} =
        (fun ω (i : T) ↦ X i ω) ⁻¹' B_set := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, isSuccessRunAt_iff, hk_le, true_and, hsub,
        B_set, Subtype.forall, T]
    have hinter : μ (noRunBefore X k m ∩ {ω | ¬ IsSuccessRunAt X k ((m + 1) * k) ω}) =
        μ (noRunBefore X k m) * μ {ω | ¬ IsSuccessRunAt X k ((m + 1) * k) ω} := by
      rw [hA, hB]
      exact hind.measure_inter_preimage_eq_mul A_set B_set .of_discrete .of_discrete
    have hreal : μ.real (noRunBefore X k (m + 1)) =
        μ.real (noRunBefore X k m) * μ.real {ω | ¬ IsSuccessRunAt X k ((m + 1) * k) ω} := by
      rw [hsplit, measureReal_def, hinter, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hcompl : μ.real {ω | ¬ IsSuccessRunAt X k ((m + 1) * k) ω} = 1 - p ^ k := by
      have hm_set : MeasurableSet {ω | IsSuccessRunAt X k ((m + 1) * k) ω} :=
        measurableSet_isSuccessRunAt hX_meas k ((m + 1) * k)
      change μ.real {ω | IsSuccessRunAt X k ((m + 1) * k) ω}ᶜ = 1 - p ^ k
      rw [probReal_compl_eq_one_sub hm_set,
        measureReal_isSuccessRunAt_block hX_meas hX_indep hp0 hp1 hX_law k m]
    rw [hreal, ih, hcompl, pow_succ]

private lemma firstSuccessRunTime_comp {Ω : Type*} (X : ℕ → Ω → Bool) (k : ℕ) (ω : Ω) :
    firstSuccessRunTime (fun i (y : ℕ → Bool) ↦ y i) k (fun i ↦ X i ω) =
      firstSuccessRunTime X k ω := by
  by_cases h : ∃ n, IsSuccessRunAt X k n ω
  · have h' : ∃ n, IsSuccessRunAt (fun i (y : ℕ → Bool) ↦ y i) k n (fun i ↦ X i ω) := h
    rw [firstSuccessRunTime_eq_find h', firstSuccessRunTime_eq_find h]
    classical
    refine (Nat.find_eq_iff _).2 ⟨Nat.find_spec h, fun m hm ↦ ?_⟩
    exact Nat.find_min h hm
  · have h' : ¬ ∃ n, IsSuccessRunAt (fun i (y : ℕ → Bool) ↦ y i) k n (fun i ↦ X i ω) := h
    rw [firstSuccessRunTime_eq_zero_of_not_exists h', firstSuccessRunTime_eq_zero_of_not_exists h]

/-- Any i.i.d. sequence of Bernoulli(`p`) trials has `firstSuccessRunTime X k` distributed as
`geomOrderMeasure k p`. -/
theorem hasLaw_firstSuccessRunTime {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0, hp1⟩) μ) (k : ℕ) :
    HasLaw (firstSuccessRunTime X k) (geomOrderMeasure k p) μ := by
  have hpi : HasLaw (fun ω i ↦ X i ω) (bernoulliTrialsMeasure p) μ := by
    rw [bernoulliTrialsMeasure_eq_of_mem_Icc hp0 hp1]
    exact (iIndepFun_iff_hasLaw_Pi_infinitePi hX_law
      (measurable_pi_iff.2 hX_meas).aemeasurable).1 hX_indep
  have hmap : HasLaw (firstSuccessRunTime (fun i ω ↦ ω i) k) (geomOrderMeasure k p)
      (bernoulliTrialsMeasure p) :=
    hasLaw_map (measurable_firstSuccessRunTime measurable_eval_bernoulliTrials k).aemeasurable
  have heq : (firstSuccessRunTime (fun i ω ↦ ω i) k) ∘ (fun ω i ↦ X i ω) =
      firstSuccessRunTime X k := by
    ext ω
    exact firstSuccessRunTime_comp X k ω
  simpa [heq] using hmap.comp hpi

/-- Point-mass probabilities of `firstSuccessRunTime X k` equal `geomOrderPMFReal k p n` for any
i.i.d. Bernoulli(`p`) process. -/
theorem measureReal_firstSuccessRunTime_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0, hp1⟩) μ) (k n : ℕ) :
    μ.real {ω | firstSuccessRunTime X k ω = n} = geomOrderPMFReal k p n := by
  rw [geomOrderPMFReal_def]
  exact (hasLaw_firstSuccessRunTime hX_meas hX_indep hp0 hp1 hX_law k).measureReal_eq
    (measurableSet_singleton n)

/-- When `0 < p ≤ 1`, a run of `k` consecutive successes occurs almost surely. -/
theorem ae_exists_isSuccessRunAt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0.le, hp1⟩) μ) (k : ℕ) :
    ∀ᵐ ω ∂μ, ∃ n, IsSuccessRunAt X k n ω := by
  let E : Set Ω := {ω | ¬ ∃ n, IsSuccessRunAt X k n ω}
  have hE_sub (m : ℕ) : E ⊆ noRunBefore X k m := by
    intro ω hω
    simp only [noRunBefore, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq]
    intro j _ hrun
    exact hω ⟨(j + 1) * k, hrun⟩
  have hE_le (m : ℕ) : μ.real E ≤ (1 - p ^ k) ^ m := by
    calc μ.real E ≤ μ.real (noRunBefore X k m) := measureReal_mono (hE_sub m)
      _ = (1 - p ^ k) ^ m :=
        measureReal_noRunBefore_eq hX_meas hX_indep hp0.le hp1 hX_law k m
  have hr0 : 0 ≤ 1 - p ^ k := sub_nonneg.2 (pow_le_one₀ hp0.le hp1)
  have hr1 : 1 - p ^ k < 1 := sub_lt_self 1 (pow_pos hp0 k)
  have htend : Tendsto (fun m : ℕ ↦ (1 - p ^ k) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hE_zero : μ.real E = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hE_le) measureReal_nonneg
  rw [ae_iff]
  exact (measureReal_eq_zero_iff (measure_ne_top μ E)).1 hE_zero

/-- When `0 < p ≤ 1`, `k ≤ firstSuccessRunTime X k ω` almost surely. -/
theorem ae_le_firstSuccessRunTime {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0.le, hp1⟩) μ) (k : ℕ) :
    ∀ᵐ ω ∂μ, k ≤ firstSuccessRunTime X k ω := by
  filter_upwards [ae_exists_isSuccessRunAt hX_meas hX_indep hp0 hp1 hX_law k] with ω hω
  exact (isSuccessRunAt_firstSuccessRunTime hω).1

end ProcessUniversality

/-! ### 4. Initial values, recurrence, tails, moments, and `k = 1` equivalence -/

section InitialValuesAndRecurrence

private lemma coord_measureReal_singleton {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : ℕ) (b : Bool) :
    (bernoulliTrialsMeasure p).real ((fun ω : ℕ → Bool ↦ ω i) ⁻¹' {b}) =
      if b then p else 1 - p := by
  rw [← map_measureReal_apply (measurable_eval_bernoulliTrials i) (measurableSet_singleton b),
    (hasLaw_eval_bernoulliTrialsMeasure hp0 hp1 i).map_eq]
  cases b
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem ⟨p, hp0, hp1⟩
      (measurableSet_singleton false) (by simp) rfl]
    simp
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem ⟨p, hp0, hp1⟩
      (measurableSet_singleton true) rfl (by simp)]
    simp

private lemma coord_measureReal_biInter {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ℕ) (sets : ℕ → Set Bool) :
    (bernoulliTrialsMeasure p).real (⋂ i ∈ S, (fun ω : ℕ → Bool ↦ ω i) ⁻¹' sets i) =
      ∏ i ∈ S, (bernoulliTrialsMeasure p).real ((fun ω : ℕ → Bool ↦ ω i) ⁻¹' sets i) := by
  rw [measureReal_def, (iIndepFun_eval_bernoulliTrialsMeasure hp0 hp1).measure_inter_preimage_eq_mul
    S (fun _ _ ↦ .of_discrete), ENNReal.toReal_prod]
  rfl

/-- For `1 ≤ n < k`, `geomOrderPMFReal k p n = 0` unconditionally in `p`. -/
theorem geomOrderPMFReal_eq_zero_of_pos_of_lt {k n : ℕ} (hn : 1 ≤ n) (hnk : n < k) (p : ℝ) :
    geomOrderPMFReal k p n = 0 := by
  by_cases hp : 0 ≤ p ∧ p ≤ 1
  · rw [geomOrderPMFReal_def, geomOrderMeasure_def,
      map_measureReal_apply (measurable_firstSuccessRunTime measurable_eval_bernoulliTrials k)
        (measurableSet_singleton n)]
    have hempty : firstSuccessRunTime (fun i (ω : ℕ → Bool) ↦ ω i) k ⁻¹' {n} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hrun
      have hspec := ((firstSuccessRunTime_eq_iff_of_pos hn).1 hrun).1
      rw [isSuccessRunAt_iff] at hspec
      omega
    rw [hempty, measureReal_empty]
  · rw [geomOrderPMFReal_def, geomOrderMeasure_eq_zero_of_not_mem k hp]
    simp

/-- When `1 ≤ k` and `0 < p`, the waiting time takes value `0` with probability `0`. -/
theorem geomOrderPMFReal_zero {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) :
    geomOrderPMFReal k p 0 = 0 := by
  by_cases hp1 : p ≤ 1
  · let _ := isProbabilityMeasure_bernoulliTrialsMeasure hp0.le hp1
    rw [← measureReal_firstSuccessRunTime_eq measurable_eval_bernoulliTrials
      (iIndepFun_eval_bernoulliTrialsMeasure hp0.le hp1) hp0.le hp1
      (hasLaw_eval_bernoulliTrialsMeasure hp0.le hp1) k 0]
    have hae := ae_le_firstSuccessRunTime measurable_eval_bernoulliTrials
      (iIndepFun_eval_bernoulliTrialsMeasure hp0.le hp1) hp0 hp1
      (hasLaw_eval_bernoulliTrialsMeasure hp0.le hp1) k
    have hnull : bernoulliTrialsMeasure p {ω | firstSuccessRunTime (fun i ω ↦ ω i) k ω = 0} = 0 :=
      measure_mono_null (fun ω (hω : firstSuccessRunTime _ k ω = 0) ↦ by
        intro (hle : k ≤ firstSuccessRunTime (fun i ω ↦ ω i) k ω)
        omega) (ae_iff.1 hae)
    simp [measureReal_def, hnull]
  · rw [geomOrderPMFReal_def, geomOrderMeasure_eq_zero_of_not_mem k fun h ↦ hp1 h.2]
    simp

/-- For `0 < p` and `n < k`, `geomOrderPMFReal k p n = 0`. -/
theorem geomOrderPMFReal_eq_zero_of_lt {k n : ℕ} {p : ℝ} (hp0 : 0 < p) (hnk : n < k) :
    geomOrderPMFReal k p n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact geomOrderPMFReal_zero hnk hp0
  · exact geomOrderPMFReal_eq_zero_of_pos_of_lt hn hnk p

/-- At `n = k ≥ 1`, `geomOrderPMFReal k p k = p ^ k` for `p ∈ [0, 1]`. -/
theorem geomOrderPMFReal_self {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    geomOrderPMFReal k p k = p ^ k := by
  let _ := isProbabilityMeasure_bernoulliTrialsMeasure hp0 hp1
  rw [← measureReal_firstSuccessRunTime_eq measurable_eval_bernoulliTrials
    (iIndepFun_eval_bernoulliTrialsMeasure hp0 hp1) hp0 hp1
    (hasLaw_eval_bernoulliTrialsMeasure hp0 hp1) k k]
  have hset : {ω : ℕ → Bool | firstSuccessRunTime (fun i ω ↦ ω i) k ω = k} =
      ⋂ i ∈ Finset.range k, (fun ω : ℕ → Bool ↦ ω i) ⁻¹' {true} := by
    ext ω
    rw [Set.mem_ofPred_eq, firstSuccessRunTime_eq_iff_of_pos hk]
    simp only [isSuccessRunAt_iff, le_rfl, Nat.sub_self, Nat.Ico_zero_eq_range, true_and,
      Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun m hm ⟨hkm, _⟩ ↦ by omega⟩⟩
  rw [hset, coord_measureReal_biInter hp0 hp1]
  simp_rw [coord_measureReal_singleton hp0 hp1 _ true]
  simp

private lemma firstSuccessRunTime_shift_iff {k n j : ℕ} (hn : k + 1 ≤ n) (hjk : j < k)
    {ω : ℕ → Bool} (hωj : ω j = false) :
    firstSuccessRunTime (fun i ω ↦ ω i) k ω = n ↔
      firstSuccessRunTime (fun i ω ↦ ω i) k (fun i ↦ ω (j + 1 + i)) = n - (j + 1) := by
  have hn_pos : 0 < n := by omega
  have hn'_pos : 0 < n - (j + 1) := by omega
  rw [firstSuccessRunTime_eq_iff_of_pos hn_pos, firstSuccessRunTime_eq_iff_of_pos hn'_pos]
  constructor
  · rintro ⟨⟨_, hrun⟩, hmin⟩
    have hj_le : j + 1 ≤ n - k := by
      by_contra hlt
      have hj_mem : j ∈ Finset.Ico (n - k) n := Finset.mem_Ico.2 ⟨by omega, by omega⟩
      exact absurd (hrun j hj_mem) (by simp [hωj])
    refine ⟨⟨by omega, fun i hi ↦ hrun (j + 1 + i) (Finset.mem_Ico.2 (by
      rw [Finset.mem_Ico] at hi; omega))⟩, fun m' hm' ⟨hkm', hrun'⟩ ↦ ?_⟩
    refine hmin (j + 1 + m') (by omega) ⟨by omega, fun i hi ↦ ?_⟩
    rw [Finset.mem_Ico] at hi
    have h' := hrun' (i - (j + 1)) (Finset.mem_Ico.2 (by omega))
    simpa [show j + 1 + (i - (j + 1)) = i by omega] using h'
  · rintro ⟨⟨_, hrun'⟩, hmin'⟩
    refine ⟨⟨by omega, fun i hi ↦ ?_⟩, fun m hm ⟨hkm, hrun⟩ ↦ ?_⟩
    · rw [Finset.mem_Ico] at hi
      have h' := hrun' (i - (j + 1)) (Finset.mem_Ico.2 (by omega))
      simpa [show j + 1 + (i - (j + 1)) = i by omega] using h'
    · by_cases hm_le : m ≤ j + k
      · have hj_mem : j ∈ Finset.Ico (m - k) m := Finset.mem_Ico.2 ⟨by omega, by omega⟩
        exact absurd (hrun j hj_mem) (by simp [hωj])
      · refine hmin' (m - (j + 1)) (by omega) ⟨by omega, fun i hi ↦ ?_⟩
        rw [Finset.mem_Ico] at hi
        exact hrun (j + 1 + i) (Finset.mem_Ico.2 (by omega))

private def prefixFailSet (j : ℕ) : Set (ℕ → Bool) :=
  (⋂ i ∈ Finset.range j, (fun ω : ℕ → Bool ↦ ω i) ⁻¹' {true}) ∩
    (fun ω : ℕ → Bool ↦ ω j) ⁻¹' {false}

private lemma measurableSet_prefixFailSet (j : ℕ) : MeasurableSet (prefixFailSet j) :=
  (Finset.measurableSet_biInter _ fun i _ ↦
    (measurable_eval_bernoulliTrials i) (measurableSet_singleton true)).inter
    ((measurable_eval_bernoulliTrials j) (measurableSet_singleton false))

private lemma measureReal_prefixFailSet {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    (bernoulliTrialsMeasure p).real (prefixFailSet j) = p ^ j * (1 - p) := by
  have hE_eq : prefixFailSet j = ⋂ i ∈ insert j (Finset.range j),
      (fun ω : ℕ → Bool ↦ ω i) ⁻¹' (if i = j then {false} else {true}) := by
    ext ω
    simp only [prefixFailSet, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
      Finset.mem_insert, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨htrue, hfalse⟩ i (rfl | hij)
      · simp [hfalse]
      · simp [Nat.ne_of_lt hij, htrue i hij]
    · intro h
      refine ⟨fun i hij ↦ ?_, ?_⟩
      · simpa [Nat.ne_of_lt hij] using h i (Or.inr hij)
      · simpa using h j (Or.inl rfl)
  rw [hE_eq, coord_measureReal_biInter hp0 hp1, Finset.prod_insert Finset.notMem_range_self]
  simp only [↓reduceIte, mul_comm]
  have hprod : ∏ i ∈ Finset.range j,
      (bernoulliTrialsMeasure p).real
        ((fun ω ↦ ω i) ⁻¹' (if i = j then {false} else {true})) =
      ∏ _i ∈ Finset.range j, p := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := Nat.ne_of_lt (Finset.mem_range.1 hi)
    simp [hij, coord_measureReal_singleton hp0 hp1 i true]
  rw [hprod, Finset.prod_const, Finset.card_range, coord_measureReal_singleton hp0 hp1 j false]
  simp

private lemma firstSuccessRunTime_eq_biUnion_prefixFail {k n : ℕ} (hn : k + 1 ≤ n) :
    {ω : ℕ → Bool | firstSuccessRunTime (fun i ω ↦ ω i) k ω = n} =
      ⋃ j ∈ Finset.range k, prefixFailSet j ∩
        {ω : ℕ → Bool |
          firstSuccessRunTime (fun i ω ↦ ω i) k (fun i ↦ ω (j + 1 + i)) = n - (j + 1)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range]
  constructor
  · intro hT
    have hfail : ∃ i ∈ Finset.range k, ω i = false := by
      by_contra hnone
      push Not at hnone
      have hrun_k : IsSuccessRunAt (fun i (ω : ℕ → Bool) ↦ ω i) k k ω := by
        refine ⟨le_rfl, fun i hi ↦ ?_⟩
        have hi' : i ∈ Finset.range k := Finset.mem_range.2 (Finset.mem_Ico.1 hi).2
        cases hval : ω i
        · exact absurd hval (hnone i hi')
        · exact hval
      have hle := firstSuccessRunTime_le hrun_k
      omega
    classical
    let j := Nat.find hfail
    have hj_spec := Nat.find_spec hfail
    have hjk : j < k := Finset.mem_range.1 hj_spec.1
    have hEj : ω ∈ prefixFailSet j := by
      refine ⟨Set.mem_iInter₂.2 fun i hi ↦ ?_, hj_spec.2⟩
      rw [Finset.mem_range] at hi
      cases hval : ω i
      · exfalso
        exact Nat.find_min hfail hi ⟨Finset.mem_range.2 (lt_trans hi hjk), hval⟩
      · exact hval
    exact ⟨j, hjk, hEj, (firstSuccessRunTime_shift_iff hn hjk hj_spec.2).1 hT⟩
  · rintro ⟨j, hjk, hEj, hTs⟩
    exact (firstSuccessRunTime_shift_iff hn hjk hEj.2).2 hTs

private lemma prefixFail_indep_shift {k n j : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliTrialsMeasure p).real (prefixFailSet j ∩
        {ω : ℕ → Bool |
          firstSuccessRunTime (fun i ω ↦ ω i) k (fun i ↦ ω (j + 1 + i)) = n - (j + 1)}) =
      (bernoulliTrialsMeasure p).real (prefixFailSet j) *
        (bernoulliTrialsMeasure p).real
          {ω : ℕ → Bool |
            firstSuccessRunTime (fun i ω ↦ ω i) k (fun i ↦ ω (j + 1 + i)) = n - (j + 1)} := by
  let T : (ℕ → Bool) → ℕ := firstSuccessRunTime (fun i ω ↦ ω i) k
  let shift (ω : ℕ → Bool) : ℕ → Bool := fun i ↦ ω (j + 1 + i)
  let S : Set ℕ := ↑(Finset.range (j + 1))
  let U : Set ℕ := Set.Ici (j + 1)
  have hSU : Disjoint S U := by
    rw [Set.disjoint_left]
    intro i hiS hiU
    simp only [Finset.mem_coe, Finset.mem_range, S] at hiS
    simp only [Set.mem_Ici, U] at hiU
    omega
  have hind := (iIndepFun_eval_bernoulliTrialsMeasure hp0 hp1).indepFun_set
    S U hSU measurable_eval_bernoulliTrials
  let A_set : Set (S → Bool) := {y : S → Bool |
    (∀ i (hi : i < j), y ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 (by omega))⟩ = true) ∧
      y ⟨j, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_self j))⟩ = false}
  have hEA : prefixFailSet j = (fun ω (i : S) ↦ ω i) ⁻¹' A_set := by
    ext ω
    simp [prefixFailSet, A_set]
  let B_set : Set (U → Bool) := {y : U → Bool |
    T (fun i ↦ y ⟨j + 1 + i, by simp [U]⟩) = n - (j + 1)}
  have hTB : {ω | T (shift ω) = n - (j + 1)} = (fun ω (i : U) ↦ ω i) ⁻¹' B_set := by
    ext ω
    simp [B_set, shift]
  have hmeas_T : Measurable T := measurable_firstSuccessRunTime measurable_eval_bernoulliTrials k
  have hB_meas : MeasurableSet B_set := by
    have hcoord : Measurable (fun (y : U → Bool) (i : ℕ) ↦ y ⟨j + 1 + i, by simp [U]⟩) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    exact (hmeas_T.comp hcoord) (measurableSet_singleton (n - (j + 1)))
  have hprod := hind.measure_inter_preimage_eq_mul A_set B_set .of_discrete hB_meas
  change (bernoulliTrialsMeasure p).real (prefixFailSet j ∩ {ω | T (shift ω) = n - (j + 1)}) =
    (bernoulliTrialsMeasure p).real (prefixFailSet j) *
      (bernoulliTrialsMeasure p).real {ω | T (shift ω) = n - (j + 1)}
  rw [← hEA, ← hTB] at hprod
  rw [measureReal_def, hprod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

/-- Linear recurrence for the probability mass function of the geometric distribution of order `k`
for `p ∈ [0, 1]` and `n ≥ k + 1`:
`f_k(n) = ∑ j ∈ Finset.range k, p ^ j * (1 - p) * f_k(n - (j + 1))`. -/
theorem geomOrderPMFReal_recurrence {k n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : k + 1 ≤ n) :
    geomOrderPMFReal k p n =
      ∑ j ∈ Finset.range k, p ^ j * (1 - p) * geomOrderPMFReal k p (n - (j + 1)) := by
  let μ := bernoulliTrialsMeasure p
  let _ := isProbabilityMeasure_bernoulliTrialsMeasure hp0 hp1
  let T : (ℕ → Bool) → ℕ := firstSuccessRunTime (fun i ω ↦ ω i) k
  let shift (j : ℕ) (ω : ℕ → Bool) : ℕ → Bool := fun i ↦ ω (j + 1 + i)
  have hdisj : Set.PairwiseDisjoint (Finset.range k : Set ℕ)
      fun j ↦ prefixFailSet j ∩ {ω | T (shift j ω) = n - (j + 1)} := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have htrue : ω j₁ = true := Set.mem_iInter₂.1 h2.1.1 j₁ (Finset.mem_range.2 hlt)
      have hfalse : ω j₁ = false := h1.1.2
      simp [htrue] at hfalse
    · have htrue : ω j₂ = true := Set.mem_iInter₂.1 h1.1.1 j₂ (Finset.mem_range.2 hlt)
      have hfalse : ω j₂ = false := h2.1.2
      simp [htrue] at hfalse
  have hmeas_shift (j : ℕ) : Measurable (shift j) :=
    Measurable.of_eval fun i ↦ measurable_eval_bernoulliTrials (j + 1 + i)
  have hmeas_T : Measurable T := measurable_firstSuccessRunTime measurable_eval_bernoulliTrials k
  have hmeas_rhs (j : ℕ) : MeasurableSet {ω | T (shift j ω) = n - (j + 1)} :=
    (hmeas_T.comp (hmeas_shift j)) (measurableSet_singleton (n - (j + 1)))
  have hμ_shift (j : ℕ) :
      μ.real {ω | T (shift j ω) = n - (j + 1)} = geomOrderPMFReal k p (n - (j + 1)) := by
    have hinj : Function.Injective (fun i : ℕ ↦ j + 1 + i) := by
      intro a b hab
      dsimp at hab
      omega
    have hmap : μ.map (shift j) = μ := by
      simp only [μ, bernoulliTrialsMeasure_eq_of_mem_Icc hp0 hp1]
      exact Measure.map_infinitePi_infinitePi_of_inj hinj
    have hpre : {ω | T (shift j ω) = n - (j + 1)} = shift j ⁻¹' (T ⁻¹' {n - (j + 1)}) := rfl
    rw [hpre, ← map_measureReal_apply (hmeas_shift j) (hmeas_T (measurableSet_singleton _)), hmap,
      geomOrderPMFReal_def, geomOrderMeasure_def,
      map_measureReal_apply hmeas_T (measurableSet_singleton (n - (j + 1)))]
  rw [← measureReal_firstSuccessRunTime_eq measurable_eval_bernoulliTrials
    (iIndepFun_eval_bernoulliTrialsMeasure hp0 hp1) hp0 hp1
    (hasLaw_eval_bernoulliTrialsMeasure hp0 hp1) k n]
  change μ.real {ω | T ω = n} = _
  rw [firstSuccessRunTime_eq_biUnion_prefixFail hn, measureReal_biUnion_finset hdisj
    (fun j _ ↦ (measurableSet_prefixFailSet j).inter (hmeas_rhs j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [prefixFail_indep_shift hp0 hp1, measureReal_prefixFailSet hp0 hp1 j, hμ_shift j]

/-- For `k + 1 ≤ n ≤ 2 * k` and `p ∈ [0, 1]`, `geomOrderPMFReal k p n = (1 - p) * p ^ k`. -/
theorem geomOrderPMFReal_of_mem_Icc {k n : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn1 : k + 1 ≤ n) (hn2 : n ≤ 2 * k) :
    geomOrderPMFReal k p n = (1 - p) * p ^ k := by
  let μ := bernoulliTrialsMeasure p
  let _ := isProbabilityMeasure_bernoulliTrialsMeasure hp0 hp1
  let X : ℕ → (ℕ → Bool) → Bool := fun i ω ↦ ω i
  have hn_pos : 0 < n := by omega
  have hset : {ω : ℕ → Bool | firstSuccessRunTime X k ω = n} =
      X (n - k - 1) ⁻¹' {false} ∩ ⋂ i ∈ Finset.Ico (n - k) n, X i ⁻¹' {true} := by
    ext ω
    rw [Set.mem_ofPred_eq, firstSuccessRunTime_eq_iff_of_pos hn_pos]
    simp only [isSuccessRunAt_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_iInter]
    constructor
    · rintro ⟨⟨_, hrun⟩, hmin⟩
      have hfail : ω (n - k - 1) = false := by
        cases hval : ω (n - k - 1)
        · rfl
        · exfalso
          refine hmin (n - 1) (by omega) ⟨by omega, fun i hi ↦ ?_⟩
          rw [Finset.mem_Ico] at hi
          by_cases hi_eq : i = n - k - 1
          · simpa [hi_eq, X] using hval
          · exact hrun i (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      exact ⟨hfail, fun i hi ↦ hrun i hi⟩
    · rintro ⟨hfail, hrun⟩
      refine ⟨⟨by omega, fun i hi ↦ hrun i hi⟩, ?_⟩
      intro m hm ⟨hkm, hrun_m⟩
      have hmem : n - k - 1 ∈ Finset.Ico (m - k) m := Finset.mem_Ico.2 ⟨by omega, by omega⟩
      exact absurd (hrun_m (n - k - 1) hmem) (by simp [X, hfail])
  have hbiInter :
      X (n - k - 1) ⁻¹' {false} ∩ ⋂ i ∈ Finset.Ico (n - k) n, X i ⁻¹' {true} =
        ⋂ i ∈ insert (n - k - 1) (Finset.Ico (n - k) n),
          X i ⁻¹' (if i = n - k - 1 then {false} else {true}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
      Finset.mem_insert, X]
    constructor
    · rintro ⟨hfail, hrun⟩ i (rfl | hi)
      · simp [hfail]
      · have hne : i ≠ n - k - 1 := by
          rw [Finset.mem_Ico] at hi
          omega
        simp [hne, hrun i hi]
    · intro h
      refine ⟨?_, fun i hi ↦ ?_⟩
      · simpa using h (n - k - 1) (Or.inl rfl)
      · have hne : i ≠ n - k - 1 := by
          rw [Finset.mem_Ico] at hi
          omega
        simpa [hne] using h i (Or.inr hi)
  rw [← measureReal_firstSuccessRunTime_eq measurable_eval_bernoulliTrials
    (iIndepFun_eval_bernoulliTrialsMeasure hp0 hp1) hp0 hp1
    (hasLaw_eval_bernoulliTrialsMeasure hp0 hp1) k n]
  change μ.real {ω | firstSuccessRunTime X k ω = n} = (1 - p) * p ^ k
  rw [hset, hbiInter, coord_measureReal_biInter hp0 hp1]
  have hnotmem : n - k - 1 ∉ Finset.Ico (n - k) n := by
    simp only [Finset.mem_Ico]
    omega
  rw [Finset.prod_insert hnotmem]
  simp only [↓reduceIte]
  rw [coord_measureReal_singleton hp0 hp1 (n - k - 1) false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hprod : ∏ i ∈ Finset.Ico (n - k) n,
      (bernoulliTrialsMeasure p).real
        ((fun ω ↦ ω i) ⁻¹' (if i = n - k - 1 then {false} else {true})) =
      ∏ _i ∈ Finset.Ico (n - k) n, p := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i ≠ n - k - 1 := by
      rw [Finset.mem_Ico] at hi
      omega
    simp [hne, coord_measureReal_singleton hp0 hp1 i true]
  rw [hprod, Finset.prod_const, Nat.card_Ico, show n - (n - k) = k by omega]

/-- Exponential upper-tail bound: `(geomOrderMeasure k p).real {n | m * k < n} ≤ (1 - p ^ k) ^ m`
for all `k`, `m`, and `p ∈ [0, 1]`. -/
theorem geomOrderMeasure_tail_le (k m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (geomOrderMeasure k p).real {n | m * k < n} ≤ (1 - p ^ k) ^ m := by
  let _ := isProbabilityMeasure_bernoulliTrialsMeasure hp0 hp1
  rw [geomOrderMeasure_def, map_measureReal_apply
    (measurable_firstSuccessRunTime measurable_eval_bernoulliTrials k) MeasurableSet.of_discrete]
  have hsub : firstSuccessRunTime (fun i (ω : ℕ → Bool) ↦ ω i) k ⁻¹' {n | m * k < n} ⊆
      noRunBefore (fun i (ω : ℕ → Bool) ↦ ω i) k m := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω
    simp only [noRunBefore, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq]
    intro j hj hrun
    have hle := firstSuccessRunTime_le hrun
    have hj_le : (j + 1) * k ≤ m * k := Nat.mul_le_mul_right k hj
    omega
  calc (bernoulliTrialsMeasure p).real
        (firstSuccessRunTime (fun i (ω : ℕ → Bool) ↦ ω i) k ⁻¹' {n | m * k < n})
      ≤ (bernoulliTrialsMeasure p).real (noRunBefore (fun i (ω : ℕ → Bool) ↦ ω i) k m) :=
        measureReal_mono hsub
    _ = (1 - p ^ k) ^ m :=
        measureReal_noRunBefore_eq measurable_eval_bernoulliTrials
          (iIndepFun_eval_bernoulliTrialsMeasure hp0 hp1) hp0 hp1
          (hasLaw_eval_bernoulliTrialsMeasure hp0 hp1) k m

private lemma sum_range_block_decomp (g : ℕ → ℝ) (k M : ℕ) :
    ∑ n ∈ Finset.range (M * k + 1), g n =
      g 0 + ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range k, g (m * k + j + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hMk : (M + 1) * k = M * k + k := Nat.succ_mul M k
    have hstep : Finset.range ((M + 1) * k + 1) =
        Finset.range (M * k + 1) ∪ Finset.Ico (M * k + 1) ((M + 1) * k + 1) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      rw [hMk]
      omega
    have hdisj : Disjoint (Finset.range (M * k + 1)) (Finset.Ico (M * k + 1) ((M + 1) * k + 1)) :=
      Finset.disjoint_left.2 fun i h1 h2 ↦ by
        rw [Finset.mem_range] at h1
        rw [Finset.mem_Ico] at h2
        omega
    rw [hstep, Finset.sum_union hdisj, ih, Finset.sum_range_succ, add_assoc]
    congr 1
    refine congrArg (_ + ·) ?_
    refine (Finset.sum_bij (fun j _ ↦ M * k + j + 1) ?_ ?_ ?_ ?_).symm
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Ico, hMk]
      omega
    · intro j₁ _ j₂ _ hj
      omega
    · intro i hi
      rw [Finset.mem_Ico, hMk] at hi
      exact ⟨i - (M * k + 1), Finset.mem_range.2 (by omega), by omega⟩
    · intro j _
      rfl

/-- For `1 ≤ k` and `0 < p < 1`, `geomOrderMeasure k p` admits a positive exponential moment. -/
theorem exists_pos_integrable_exp_mul_geomOrderMeasure {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ t > 0, Integrable (fun n : ℕ ↦ Real.exp (t * (n : ℝ))) (geomOrderMeasure k p) := by
  let r : ℝ := 1 - p ^ k
  have hr_pos : 0 < r := sub_pos.2 (pow_lt_one₀ hp0.le hp1 (by omega))
  have hr_lt : r < 1 := sub_lt_self 1 (pow_pos hp0 k)
  let t : ℝ := -(Real.log r) / (2 * (k : ℝ))
  have ht_pos : 0 < t := by
    have hlog : Real.log r < 0 := Real.log_neg hr_pos hr_lt
    have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    exact div_pos (neg_pos.2 hlog) hk_pos
  refine ⟨t, ht_pos, ?_⟩
  let ν := geomOrderMeasure k p
  let _ := isProbabilityMeasure_geomOrderMeasure k hp0.le hp1.le
  let a : ℝ := Real.exp (t * (k : ℝ)) * r
  have hexp_k : Real.exp (t * (k : ℝ)) = (√r)⁻¹ := by
    have htk : t * (k : ℝ) = -(Real.log r / 2) := by
      dsimp [t]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp
    rw [htk, Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr_pos, one_div,
      mul_comm (Real.log r), div_eq_inv_mul]
  have ha_nonneg : 0 ≤ a := mul_nonneg (Real.exp_pos _).le hr_pos.le
  have ha_lt : a < 1 := by
    have ha_eq : a = √r := by
      calc a = (√r)⁻¹ * r := by dsimp [a]; rw [hexp_k]
        _ = (√r)⁻¹ * (√r * √r) := by rw [Real.mul_self_sqrt hr_pos.le]
        _ = √r := by
          have hsq : √r ≠ 0 := (Real.sqrt_pos.2 hr_pos).ne'
          field_simp
    rw [ha_eq]
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num; exact hr_lt)
  let g : ℕ → ℝ := fun n ↦ ν.real {n} * Real.exp (t * (n : ℝ))
  have hg_nonneg (n : ℕ) : 0 ≤ g n := mul_nonneg measureReal_nonneg (Real.exp_pos _).le
  have hg_block (m j : ℕ) (hj : j < k) :
      g (m * k + j + 1) ≤ Real.exp (t * (k : ℝ)) * a ^ m := by
    have htail : ν.real {m * k + j + 1} ≤ r ^ m := by
      calc ν.real {m * k + j + 1}
          ≤ ν.real {n | m * k < n} :=
            measureReal_mono fun x hx ↦ by
              simp only [Set.mem_singleton_iff] at hx
              subst hx
              simp only [Set.mem_ofPred_eq]
              omega
        _ ≤ r ^ m := geomOrderMeasure_tail_le k m hp0.le hp1.le
    have hexp_le : Real.exp (t * ((m * k + j + 1 : ℕ) : ℝ)) ≤
        Real.exp (t * (k : ℝ)) ^ (m + 1) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have hcast : ((m * k + j + 1 : ℕ) : ℝ) ≤ ((m + 1) * k : ℝ) := by
        exact_mod_cast (show m * k + j + 1 ≤ (m + 1) * k by nlinarith)
      calc t * ((m * k + j + 1 : ℕ) : ℝ) ≤ t * ((m + 1) * k : ℝ) :=
            mul_le_mul_of_nonneg_left hcast ht_pos.le
        _ = (m + 1 : ℕ) * (t * (k : ℝ)) := by push_cast; ring
    calc g (m * k + j + 1)
        ≤ r ^ m * Real.exp (t * (k : ℝ)) ^ (m + 1) :=
          mul_le_mul htail hexp_le (Real.exp_pos _).le (pow_nonneg hr_pos.le m)
      _ = r ^ m * (Real.exp (t * (k : ℝ)) ^ m * Real.exp (t * (k : ℝ))) := by rw [pow_succ]
      _ = Real.exp (t * (k : ℝ)) * a ^ m := by
          dsimp [a]
          rw [mul_pow]
          ring
  have hsum_bound (N : ℕ) :
      ∑ n ∈ Finset.range N, g n ≤
        g 0 + (k : ℝ) * Real.exp (t * (k : ℝ)) / (1 - a) := by
    have hle_mul : ∑ n ∈ Finset.range N, g n ≤ ∑ n ∈ Finset.range (N * k + 1), g n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_) fun i _ _ ↦ hg_nonneg i
      nlinarith
    have hgeom : ∑ m ∈ Finset.range N, a ^ m ≤ (1 - a)⁻¹ := by
      have h1 : (∑ m ∈ Finset.range N, a ^ m) * (1 - a) = 1 - a ^ N := by
        calc (∑ m ∈ Finset.range N, a ^ m) * (1 - a)
            = -((∑ m ∈ Finset.range N, a ^ m) * (a - 1)) := by ring
          _ = -(a ^ N - 1) := by rw [geom_sum_mul]
          _ = 1 - a ^ N := by ring
      calc ∑ m ∈ Finset.range N, a ^ m
          = (1 - a ^ N) / (1 - a) := eq_div_of_mul_eq (sub_ne_zero.2 ha_lt.ne') h1
        _ ≤ 1 / (1 - a) := div_le_div_of_nonneg_right
            (sub_le_self 1 (pow_nonneg ha_nonneg N)) (sub_pos.2 ha_lt).le
        _ = (1 - a)⁻¹ := one_div _
    have hblocks : ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range k, g (m * k + j + 1) ≤
        (k : ℝ) * Real.exp (t * (k : ℝ)) / (1 - a) := by
      calc ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range k, g (m * k + j + 1)
          ≤ ∑ m ∈ Finset.range N, ∑ _j ∈ Finset.range k, Real.exp (t * (k : ℝ)) * a ^ m :=
            Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun j hj ↦
              hg_block m j (Finset.mem_range.1 hj)
        _ = (k : ℝ) * Real.exp (t * (k : ℝ)) * ∑ m ∈ Finset.range N, a ^ m := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rw [← Finset.mul_sum]
            rw [← Finset.mul_sum]
            ring
        _ ≤ (k : ℝ) * Real.exp (t * (k : ℝ)) * (1 - a)⁻¹ := by gcongr
        _ = (k : ℝ) * Real.exp (t * (k : ℝ)) / (1 - a) := (div_eq_mul_inv _ _).symm
    calc ∑ n ∈ Finset.range N, g n
        ≤ ∑ n ∈ Finset.range (N * k + 1), g n := hle_mul
      _ = g 0 + ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range k, g (m * k + j + 1) :=
          sum_range_block_decomp g k N
      _ ≤ g 0 + (k : ℝ) * Real.exp (t * (k : ℝ)) / (1 - a) := add_le_add_right hblocks _
  have hsumm : Summable g := summable_of_sum_range_le hg_nonneg hsum_bound
  have hν : ν = Measure.sum (fun n ↦ ν {n} • .dirac n) := (Measure.sum_smul_dirac ν).symm
  change Integrable (fun n : ℕ ↦ Real.exp (t * (n : ℝ))) ν
  rw [hν, integrable_sum_dirac_iff (fun _ ↦ measure_ne_top ν _)]
  refine hsumm.congr fun n ↦ ?_
  simp only [g, measureReal_def, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- For `1 ≤ k` and `0 < p < 1`, every falling factorial
`(firstSuccessRunTime X k ω).descFactorial r` is integrable. -/
theorem integrable_descFactorial_firstSuccessRunTime {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0.le, hp1.le⟩) μ)
    {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    Integrable (fun ω ↦ ((firstSuccessRunTime X k ω).descFactorial r : ℝ)) μ := by
  obtain ⟨t, ht, hexp⟩ := exists_pos_integrable_exp_mul_geomOrderMeasure hk hp0 hp1
  have hdesc := integrable_descFactorial_of_integrable_exp_mul_natCast ht hexp r
  exact (hasLaw_firstSuccessRunTime hX_meas hX_indep hp0.le hp1.le hX_law k).integrable_fun_comp
    hdesc

/-- For `1 ≤ k` and `0 < p < 1`, `(firstSuccessRunTime X k · : ℝ)` lies in `L^q` for every finite
`q : ℝ≥0`. -/
theorem memLp_firstSuccessRunTime {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0.le, hp1.le⟩) μ)
    {k : ℕ} (hk : 1 ≤ k) (q : ℝ≥0) :
    MemLp (fun ω ↦ (firstSuccessRunTime X k ω : ℝ)) q μ := by
  obtain ⟨t, ht, hexp⟩ := exists_pos_integrable_exp_mul_geomOrderMeasure hk hp0 hp1
  let _ := isProbabilityMeasure_geomOrderMeasure k hp0.le hp1.le
  have hsub : Set.Ioo (-t) t ⊆
      integrableExpSet (fun n : ℕ ↦ (n : ℝ)) (geomOrderMeasure k p) := by
    intro s hs
    by_cases hs0 : 0 ≤ s
    · exact integrable_exp_mul_of_nonneg_of_le hexp hs0 hs.2.le
    · refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun n ↦ ?_)
      have hle : s * (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hs0).le n.cast_nonneg
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_one] using
        Real.exp_le_one_iff.2 hle
  have h0_int : (0 : ℝ) ∈ interior (integrableExpSet (fun n : ℕ ↦ (n : ℝ))
      (geomOrderMeasure k p)) :=
    interior_mono hsub (by simp [ht])
  have hmem := memLp_of_mem_interior_integrableExpSet h0_int q
  exact (hasLaw_firstSuccessRunTime hX_meas hX_indep hp0.le hp1.le hX_law k).memLp_fun_comp hmem

/-- For `k = 1` and `p ∈ [0, 1]`, `geomOrderPMFReal 1 p (n + 1) = (1 - p) ^ n * p`. -/
theorem geomOrderPMFReal_one_succ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    geomOrderPMFReal 1 p (n + 1) = (1 - p) ^ n * p := by
  induction n with
  | zero =>
    simpa using geomOrderPMFReal_self le_rfl hp0 hp1
  | succ n ih =>
    rw [geomOrderPMFReal_recurrence hp0 hp1 (by omega)]
    simp [ih]
    ring

/-- For `k = 1` and `0 < p ≤ 1`, `geomOrderMeasure 1 p` is the pushforward of Mathlib's
`geometricMeasure` under `Nat.succ`. -/
theorem geomOrderMeasure_one_eq_map_succ {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    geomOrderMeasure 1 p = (geometricMeasure ⟨p, hp0.le, hp1⟩).map Nat.succ := by
  let _ := isProbabilityMeasure_geomOrderMeasure 1 hp0.le hp1
  let q : unitInterval := ⟨p, hp0.le, hp1⟩
  have hq0 : q ≠ 0 := by
    intro h
    have : p = 0 := congrArg Subtype.val h
    exact hp0.ne' this
  refine Measure.ext_of_measureReal_singleton fun m ↦ ?_
  cases m with
  | zero =>
    rw [← geomOrderPMFReal_def, geomOrderPMFReal_zero le_rfl hp0,
      map_measureReal_apply Measurable.of_discrete (measurableSet_singleton 0)]
    have hpre : Nat.succ ⁻¹' {0} = (∅ : Set ℕ) := by
      ext n
      simp
    rw [hpre, measureReal_empty]
  | succ n =>
    rw [← geomOrderPMFReal_def, geomOrderPMFReal_one_succ hp0.le hp1 n,
      map_measureReal_apply Measurable.of_discrete (measurableSet_singleton (n + 1))]
    have hpre : Nat.succ ⁻¹' {n + 1} = ({n} : Set ℕ) := by
      ext j
      simp
    rw [hpre, geometricMeasure_real_singleton hq0]

end InitialValuesAndRecurrence

/-! ### 5. Probability generating function and `\eqref{eq:pgf}` erratum disproof -/

section PGF

private noncomputable def pgfDenSum (k : ℕ) (p s : ℂ) : ℂ :=
  1 - (1 - p) * s * ∑ j ∈ Finset.range k, (p * s) ^ j

private noncomputable def pgfDen (k : ℕ) (p s : ℂ) : ℂ :=
  1 - s + (1 - p) * p ^ k * s ^ (k + 1)

private lemma mul_pgfDenSum_eq_pgfDen (k : ℕ) (p s : ℂ) :
    (1 - p * s) * pgfDenSum k p s = pgfDen k p s := by
  have hgeom : (1 - p * s) * ∑ j ∈ Finset.range k, (p * s) ^ j = 1 - (p * s) ^ k := by
    calc (1 - p * s) * ∑ j ∈ Finset.range k, (p * s) ^ j
        = -((∑ j ∈ Finset.range k, (p * s) ^ j) * (p * s - 1)) := by ring
      _ = -((p * s) ^ k - 1) := by rw [geom_sum_mul]
      _ = 1 - (p * s) ^ k := by ring
  calc (1 - p * s) * pgfDenSum k p s
      = (1 - p * s) - (1 - p) * s * ((1 - p * s) * ∑ j ∈ Finset.range k, (p * s) ^ j) := by
        dsimp [pgfDenSum]; ring
    _ = (1 - p * s) - (1 - p) * s * (1 - (p * s) ^ k) := by rw [hgeom]
    _ = pgfDen k p s := by dsimp [pgfDen]; rw [mul_pow, pow_succ s k]; ring

private lemma pgfDenSum_mul_tsum_eq {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {s : ℂ} (hsum : Summable (fun n : ℕ ↦ (geomOrderPMFReal k p n : ℂ) * s ^ n)) :
    pgfDenSum k (p : ℂ) s * (∑' n : ℕ, (geomOrderPMFReal k p n : ℂ) * s ^ n) =
      (p : ℂ) ^ k * s ^ k := by
  let f : ℕ → ℂ := fun n ↦ (geomOrderPMFReal k p n : ℂ) * s ^ n
  let S : ℂ := ∑' n : ℕ, f n
  let g : ℕ → ℕ → ℂ := fun j m ↦
    if m < j + 1 then 0 else (p : ℂ) ^ j * (1 - (p : ℂ)) * s ^ (j + 1) * f (m - (j + 1))
  have hg_hasSum (j : ℕ) :
      HasSum (g j) ((1 - (p : ℂ)) * s * ((p : ℂ) * s) ^ j * S) := by
    rw [← hasSum_nat_add_iff' (j + 1)]
    have hrem : ∑ i ∈ Finset.range (j + 1), g j i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ ite_eq_left (Finset.mem_range.1 hi)
    rw [hrem, sub_zero]
    have hshift : (fun n ↦ g j (n + (j + 1))) =
        fun n ↦ ((1 - (p : ℂ)) * s * ((p : ℂ) * s) ^ j) * f n := by
      ext n
      have hnot : ¬ n + (j + 1) < j + 1 := by omega
      simp only [g, hnot, ↓reduceIte, Nat.add_sub_cancel, mul_pow, pow_succ s j]
      ring
    rw [hshift]
    exact hsum.hasSum.mul_left _
  have hsum_g :
      HasSum (fun m ↦ ∑ j ∈ Finset.range k, g j m)
        (((1 - (p : ℂ)) * s * ∑ j ∈ Finset.range k, ((p : ℂ) * s) ^ j) * S) := by
    have h := hasSum_sum (f := g) (s := Finset.range k) fun j _ ↦ hg_hasSum j
    convert h using 1
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hdiff : HasSum (fun m ↦ f m - ∑ j ∈ Finset.range k, g j m) (pgfDenSum k (p : ℂ) s * S) := by
    simpa [pgfDenSum, sub_mul] using hsum.hasSum.sub hsum_g
  have hsingle : (fun m ↦ f m - ∑ j ∈ Finset.range k, g j m) =
      fun m ↦ if m = k then (p : ℂ) ^ k * s ^ k else 0 := by
    ext m
    rcases lt_trichotomy m k with hmk | hmk | hkm
    · have hf0 : f m = 0 := by simp [f, geomOrderPMFReal_eq_zero_of_lt hp0 hmk]
      have hg0 : ∑ j ∈ Finset.range k, g j m = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        dsimp [g]
        split_ifs with hlt
        · rfl
        · simp [f, geomOrderPMFReal_eq_zero_of_lt hp0 (by omega : m - (j + 1) < k)]
      simp [hf0, hg0, hmk.ne]
    · subst hmk
      have hfk : f m = (p : ℂ) ^ m * s ^ m := by
        simp [f, geomOrderPMFReal_self hk hp0.le hp1]
      have hg0 : ∑ j ∈ Finset.range m, g j m = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        dsimp [g]
        split_ifs with hlt
        · rfl
        · simp [f, geomOrderPMFReal_eq_zero_of_lt hp0 (by omega : m - (j + 1) < m)]
      simp [hfk, hg0]
    · have hrec_c : (geomOrderPMFReal k p m : ℂ) =
          ∑ j ∈ Finset.range k, (p : ℂ) ^ j * (1 - (p : ℂ)) *
            (geomOrderPMFReal k p (m - (j + 1)) : ℂ) := by
        exact_mod_cast geomOrderPMFReal_recurrence hp0.le hp1 hkm
      have hg_m : ∑ j ∈ Finset.range k, g j m = f m := by
        calc ∑ j ∈ Finset.range k, g j m
            = ∑ j ∈ Finset.range k, ((p : ℂ) ^ j * (1 - (p : ℂ)) *
                (geomOrderPMFReal k p (m - (j + 1)) : ℂ)) * s ^ m := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj_lt : j < k := Finset.mem_range.1 hj
              have hnot : ¬ m < j + 1 := by omega
              have hexp : j + 1 + (m - (j + 1)) = m := by omega
              simp only [g, hnot, ↓reduceIte, f]
              calc (p : ℂ) ^ j * (1 - (p : ℂ)) * s ^ (j + 1) *
                    ((geomOrderPMFReal k p (m - (j + 1)) : ℂ) * s ^ (m - (j + 1)))
                  = ((p : ℂ) ^ j * (1 - (p : ℂ)) * (geomOrderPMFReal k p (m - (j + 1)) : ℂ)) *
                      (s ^ (j + 1) * s ^ (m - (j + 1))) := by ring
                _ = ((p : ℂ) ^ j * (1 - (p : ℂ)) * (geomOrderPMFReal k p (m - (j + 1)) : ℂ)) *
                      s ^ m := by rw [← pow_add, hexp]
          _ = f m := by rw [← Finset.sum_mul, ← hrec_c]
      simp [hg_m, hkm.ne']
  rw [hsingle] at hdiff
  exact hdiff.unique (hasSum_ite_eq k ((p : ℂ) ^ k * s ^ k))

/-- Whenever the complex generating series of `geomOrderPMFReal k p` is summable at `s`, the
repaired denominator `1 - (1 - p) * s * ∑ j ∈ Finset.range k, (p * s) ^ j` is nonzero. -/
theorem geomOrderPMFReal_pgf_den_sum_ne_zero {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {s : ℂ} (hsum : Summable (fun n : ℕ ↦ (geomOrderPMFReal k p n : ℂ) * s ^ n)) :
    1 - (1 - (p : ℂ)) * s * ∑ j ∈ Finset.range k, ((p : ℂ) * s) ^ j ≠ 0 := by
  by_cases hs0 : s = 0
  · simp [hs0]
  · intro hzero
    have hmul := pgfDenSum_mul_tsum_eq hk hp0 hp1 hsum
    change pgfDenSum k (p : ℂ) s = 0 at hzero
    rw [hzero, zero_mul] at hmul
    have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
    exact absurd hmul.symm (mul_ne_zero (pow_ne_zero k hp_ne) (pow_ne_zero k hs0))

/-- Whenever the complex generating series of `geomOrderPMFReal k p` is summable at `s` and
`1 - p * s ≠ 0`, the denominator `1 - s + (1 - p) * p ^ k * s ^ (k + 1)` is nonzero. -/
theorem geomOrderPMFReal_pgf_den_ne_zero {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {s : ℂ} (hsum : Summable (fun n : ℕ ↦ (geomOrderPMFReal k p n : ℂ) * s ^ n))
    (hs1 : 1 - (p : ℂ) * s ≠ 0) :
    1 - s + (1 - (p : ℂ)) * (p : ℂ) ^ k * s ^ (k + 1) ≠ 0 := by
  change pgfDen k (p : ℂ) s ≠ 0
  rw [← mul_pgfDenSum_eq_pgfDen]
  exact mul_ne_zero hs1 (geomOrderPMFReal_pgf_den_sum_ne_zero hk hp0 hp1 hsum)

/-- Complex probability generating function (repaired second form of `\eqref{eq:pgf}`) whenever the
power series is summable. -/
theorem hasSum_geomOrderPMFReal_mul_pow_of_summable {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {s : ℂ} (hsum : Summable (fun n : ℕ ↦ (geomOrderPMFReal k p n : ℂ) * s ^ n)) :
    HasSum (fun n : ℕ ↦ (geomOrderPMFReal k p n : ℂ) * s ^ n)
      ((p : ℂ) ^ k * s ^ k /
        (1 - (1 - (p : ℂ)) * s * ∑ j ∈ Finset.range k, ((p : ℂ) * s) ^ j)) := by
  have hden : pgfDenSum k (p : ℂ) s ≠ 0 := geomOrderPMFReal_pgf_den_sum_ne_zero hk hp0 hp1 hsum
  have hmul := pgfDenSum_mul_tsum_eq hk hp0 hp1 hsum
  have htsum : ∑' n : ℕ, (geomOrderPMFReal k p n : ℂ) * s ^ n =
      (p : ℂ) ^ k * s ^ k / pgfDenSum k (p : ℂ) s := by
    rw [eq_div_iff hden, mul_comm]
    exact hmul
  simpa only [pgfDenSum, htsum] using hsum.hasSum

/-- Complex probability generating function (repaired second form of `\eqref{eq:pgf}`) on the
closed unit disk `‖s‖ ≤ 1`. -/
theorem hasSum_geomOrderPMFReal_mul_pow_of_abs_le_one {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ (geomOrderPMFReal k p n : ℂ) * s ^ n)
      ((p : ℂ) ^ k * s ^ k /
        (1 - (1 - (p : ℂ)) * s * ∑ j ∈ Finset.range k, ((p : ℂ) * s) ^ j)) := by
  have hsum : Summable (fun n : ℕ ↦ (geomOrderPMFReal k p n : ℂ) * s ^ n) := by
    refine (hasSum_geomOrderPMFReal k hp0.le hp1).summable.of_norm_bounded fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (geomOrderPMFReal_nonneg k p n), norm_pow]
    exact mul_le_of_le_one_right (geomOrderPMFReal_nonneg k p n) (pow_le_one₀ (norm_nonneg s) hs)
  exact hasSum_geomOrderPMFReal_mul_pow_of_summable hk hp0 hp1 hsum

/-- Complex probability generating function (first form of `\eqref{eq:pgf}`) whenever the power
series is summable and `1 - p * s ≠ 0`. -/
theorem hasSum_geomOrderPMFReal_mul_pow_eq_div_of_summable {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) {s : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (geomOrderPMFReal k p n : ℂ) * s ^ n))
    (hs1 : 1 - (p : ℂ) * s ≠ 0) :
    HasSum (fun n : ℕ ↦ (geomOrderPMFReal k p n : ℂ) * s ^ n)
      ((p : ℂ) ^ k * s ^ k * (1 - (p : ℂ) * s) /
        (1 - s + (1 - (p : ℂ)) * (p : ℂ) ^ k * s ^ (k + 1))) := by
  have h2 := hasSum_geomOrderPMFReal_mul_pow_of_summable hk hp0 hp1 hsum
  have hden2 : pgfDenSum k (p : ℂ) s ≠ 0 := geomOrderPMFReal_pgf_den_sum_ne_zero hk hp0 hp1 hsum
  have heq : (p : ℂ) ^ k * s ^ k / pgfDenSum k (p : ℂ) s =
      (p : ℂ) ^ k * s ^ k * (1 - (p : ℂ) * s) / pgfDen k (p : ℂ) s := by
    rw [← mul_pgfDenSum_eq_pgfDen]
    field_simp
  dsimp [pgfDenSum, pgfDen] at heq
  rwa [← heq]

/-- Complex probability generating function (first form of `\eqref{eq:pgf}`) on the closed unit
disk `‖s‖ ≤ 1` for `0 < p < 1`. -/
theorem hasSum_geomOrderPMFReal_mul_pow_eq_div_of_abs_le_one {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ (geomOrderPMFReal k p n : ℂ) * s ^ n)
      ((p : ℂ) ^ k * s ^ k * (1 - (p : ℂ) * s) /
        (1 - s + (1 - (p : ℂ)) * (p : ℂ) ^ k * s ^ (k + 1))) := by
  have hsum : Summable (fun n : ℕ ↦ (geomOrderPMFReal k p n : ℂ) * s ^ n) := by
    refine (hasSum_geomOrderPMFReal k hp0.le hp1.le).summable.of_norm_bounded fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (geomOrderPMFReal_nonneg k p n), norm_pow]
    exact mul_le_of_le_one_right (geomOrderPMFReal_nonneg k p n) (pow_le_one₀ (norm_nonneg s) hs)
  have hs1 : 1 - (p : ℂ) * s ≠ 0 := by
    intro h
    have heq : (p : ℂ) * s = 1 := (sub_eq_zero.1 h).symm
    have hnorm : ‖(p : ℂ) * s‖ = 1 := by rw [heq, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0.le] at hnorm
    nlinarith [norm_nonneg s]
  exact hasSum_geomOrderPMFReal_mul_pow_eq_div_of_summable hk hp0 hp1.le hsum hs1

/-- Real probability generating function `TauCeti.Probability.pgf` of `geomOrderMeasure k p`
(repaired second form of `\eqref{eq:pgf}`) whenever `s ^ n` is integrable. -/
theorem pgf_geomOrderMeasure_eq_div_sum_of_integrable {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {s : ℝ} (hint : Integrable (fun n : ℕ ↦ s ^ n) (geomOrderMeasure k p)) :
    pgf id (geomOrderMeasure k p) s =
      p ^ k * s ^ k / (1 - (1 - p) * s * ∑ j ∈ Finset.range k, (p * s) ^ j) := by
  have hreal : HasSum (fun n : ℕ ↦ geomOrderPMFReal k p n * s ^ n)
      (pgf id (geomOrderMeasure k p) s) := by
    simpa only [geomOrderPMFReal_def] using hasSum_pgf_of_integrable (geomOrderMeasure k p) hint
  have hc : HasSum (fun n : ℕ ↦ (geomOrderPMFReal k p n : ℂ) * (s : ℂ) ^ n)
      ((pgf id (geomOrderMeasure k p) s : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow] using
      Complex.ofRealCLM.hasSum hreal
  have hc2 := hasSum_geomOrderPMFReal_mul_pow_of_summable hk hp0 hp1 hc.summable
  have heq : ((pgf id (geomOrderMeasure k p) s : ℝ) : ℂ) =
      (((p ^ k * s ^ k / (1 - (1 - p) * s * ∑ j ∈ Finset.range k, (p * s) ^ j) : ℝ) : ℂ)) := by
    push_cast
    exact hc.unique hc2
  exact Complex.ofReal_injective heq

/-- Real probability generating function `TauCeti.Probability.pgf` of `geomOrderMeasure k p`
(first form of `\eqref{eq:pgf}`) whenever `s ^ n` is integrable and `1 - p * s ≠ 0`. -/
theorem pgf_geomOrderMeasure_eq_div_of_integrable {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {s : ℝ} (hint : Integrable (fun n : ℕ ↦ s ^ n) (geomOrderMeasure k p))
    (hs1 : 1 - p * s ≠ 0) :
    pgf id (geomOrderMeasure k p) s =
      p ^ k * s ^ k * (1 - p * s) / (1 - s + (1 - p) * p ^ k * s ^ (k + 1)) := by
  have hreal : HasSum (fun n : ℕ ↦ geomOrderPMFReal k p n * s ^ n)
      (pgf id (geomOrderMeasure k p) s) := by
    simpa only [geomOrderPMFReal_def] using hasSum_pgf_of_integrable (geomOrderMeasure k p) hint
  have hc : HasSum (fun n : ℕ ↦ (geomOrderPMFReal k p n : ℂ) * (s : ℂ) ^ n)
      ((pgf id (geomOrderMeasure k p) s : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow] using
      Complex.ofRealCLM.hasSum hreal
  have hs1_c : 1 - (p : ℂ) * (s : ℂ) ≠ 0 := by exact_mod_cast hs1
  have hc2 := hasSum_geomOrderPMFReal_mul_pow_eq_div_of_summable hk hp0 hp1 hc.summable hs1_c
  have heq : ((pgf id (geomOrderMeasure k p) s : ℝ) : ℂ) =
      (((p ^ k * s ^ k * (1 - p * s) /
        (1 - s + (1 - p) * p ^ k * s ^ (k + 1)) : ℝ) : ℂ)) := by
    push_cast
    exact hc.unique hc2
  exact Complex.ofReal_injective heq

/-- Probability generating function of `firstSuccessRunTime X k` on `[-1, 1]` (repaired second form
of `\eqref{eq:pgf}`) for any i.i.d. Bernoulli(`p`) process with `0 < p ≤ 1`. -/
theorem pgf_firstSuccessRunTime_eq_div_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0.le, hp1⟩) μ)
    {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : |s| ≤ 1) :
    pgf (firstSuccessRunTime X k) μ s =
      p ^ k * s ^ k / (1 - (1 - p) * s * ∑ j ∈ Finset.range k, (p * s) ^ j) := by
  let _ := isProbabilityMeasure_geomOrderMeasure k hp0.le hp1
  rw [HasLaw.pgf_eq (hasLaw_firstSuccessRunTime hX_meas hX_indep hp0.le hp1 hX_law k) s]
  exact pgf_geomOrderMeasure_eq_div_sum_of_integrable hk hp0 hp1
    (integrable_pow_of_abs_le_one aemeasurable_id hs)

/-- Probability generating function of `firstSuccessRunTime X k` on `[-1, 1]` (first form of
`\eqref{eq:pgf}`) for any i.i.d. Bernoulli(`p`) process with `0 < p < 1`. -/
theorem pgf_firstSuccessRunTime_eq_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hX_law : ∀ i, HasLaw (X i) Ber(true, false, ⟨p, hp0.le, hp1.le⟩) μ)
    {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : |s| ≤ 1) :
    pgf (firstSuccessRunTime X k) μ s =
      p ^ k * s ^ k * (1 - p * s) / (1 - s + (1 - p) * p ^ k * s ^ (k + 1)) := by
  let _ := isProbabilityMeasure_geomOrderMeasure k hp0.le hp1.le
  rw [HasLaw.pgf_eq (hasLaw_firstSuccessRunTime hX_meas hX_indep hp0.le hp1.le hX_law k) s]
  have hs1 : 1 - p * s ≠ 0 := by
    have hps : p * s < 1 := by
      calc p * s ≤ p * |s| := mul_le_mul_of_nonneg_left (le_abs_self s) hp0.le
        _ ≤ p * 1 := mul_le_mul_of_nonneg_left hs hp0.le
        _ = p := mul_one p
        _ < 1 := hp1
    linarith
  exact pgf_geomOrderMeasure_eq_div_of_integrable hk hp0 hp1.le
    (integrable_pow_of_abs_le_one aemeasurable_id hs) hs1

/-- Counterexample refuting the literal second equality in `\eqref{eq:pgf}` (`main.tex` line 162),
which writes `1 + pk + \dots + k^{k-1} s^{k-1}` instead of `1 + ps + \dots + p^{k-1} s^{k-1}`.
At `k = 3`, `p = 1 / 2`, `q = 1 - p`, `s = 1 / 4`, the three explicit terms (`j = 0, 1, 2`, with no
omitted ellipsis terms or index overlap) yield positive denominator `79 / 128`, and the true value
`1 / 439` differs from `1 / 316`. -/
theorem errata_pgf_second_equality_counterexample :
    let k : ℕ := 3
    let p : ℝ := 1 / 2
    let q : ℝ := 1 - p
    let s : ℝ := 1 / 4
    0 < p ∧ p < 1 ∧
      p ^ k * s ^ k * (1 - p * s) / (1 - s + q * p ^ k * s ^ (k + 1)) ≠
        p ^ k * s ^ k /
          (1 - q * s * (1 + p * (k : ℝ) + (k : ℝ) ^ (k - 1) * s ^ (k - 1))) := by
  norm_num

/-- Verification on the genuine distribution `geomOrderMeasure 3 (1 / 2)` that `pgf` at `1 / 4`
does not equal the printed second expression in `\eqref{eq:pgf}` (`main.tex` line 162). -/
theorem pgf_geomOrderMeasure_ne_errata_second_form :
    let k : ℕ := 3
    let p : ℝ := 1 / 2
    let q : ℝ := 1 - p
    let s : ℝ := 1 / 4
    pgf id (geomOrderMeasure k p) s ≠
      p ^ k * s ^ k /
        (1 - q * s * (1 + p * (k : ℝ) + (k : ℝ) ^ (k - 1) * s ^ (k - 1))) := by
  intro k p q s
  let _ := isProbabilityMeasure_geomOrderMeasure k (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rw [pgf_geomOrderMeasure_eq_div_of_integrable (k := k) (p := p) (s := s)
    (by norm_num) (by norm_num) (by norm_num)
    (integrable_pow_of_abs_le_one aemeasurable_id (by norm_num)) (by norm_num)]
  exact errata_pgf_second_equality_counterexample.2.2

end PGF

end ProbabilityTheory
