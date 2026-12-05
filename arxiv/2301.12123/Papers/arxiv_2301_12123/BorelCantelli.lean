module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Stepanov, "Note on the First Part of
   Borel-Cantelli Lemma", arXiv:2301.12123, https://arxiv.org/abs/2301.12123. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BorelCantelli.WindowDiff
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.BorelCantelli.AdjacentDiff
import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.Independence.IIDSample
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Note on the First Part of the Borel–Cantelli Lemma (`arXiv:2301.12123`)

Formalization under standard Lean axioms of Alexei Stepanov's note
*"Note on the First Part of Borel-Cantelli Lemma"* (`arXiv:2301.12123`).

The paper reviews the classical Borel–Cantelli lemmas, the Barndorff-Nielsen adjacent-difference
refinement, and the Balakrishnan–Stepanov `m`-order forward window-difference refinement, and proves
a new `m`-order backward window-difference refinement of the first Borel–Cantelli lemma via a
finite-horizon last-occurrence partition and limit passage, together with comparison remarks and
strict separation witnesses on `[0, 1]` and on an infinite Rademacher product space.

## Main declarations

- Section 1 (`lemma_1_1_part1`, `lemma_1_1_part2`, `lemma_1_2`, `lemma_1_3`, `*_from_one`,
  `*_real`, `condition_1_2_of_condition_1_1*`): classical first and second Borel–Cantelli lemmas,
  the Barndorff-Nielsen adjacent-difference refinement and its comparison with the classical
  summability condition, and the Balakrishnan–Stepanov `m`-order forward window refinement.
- Section 2 (`finiteUnion_measure_eq_sum_lastOccur`,
  `finiteUnion_measure_le_sum_backwardWindow_add`, `tailUnion_measure_le_tsum_backwardWindow`,
  `lemma_2_1`, `lemma_2_1_from_one`, `lemma_2_1_real`, `condition_2_1_of_condition_1_2`,
  `condition_2_1_mono`): finite-horizon last-occurrence partition equality, `m`-order backward
  window finite-union and tail-union bounds, Stepanov's `m`-order backward Borel–Cantelli
  refinement, implication from the first-order condition, and upward monotonicity in the window
  order `m`.
- Concrete witnesses (`unitIntervalProbMeasure`, `isProbabilityMeasure_unitIntervalProbMeasure`,
  `lemma_1_2_strictly_generalizes_lemma_1_1`, `lemma_2_1_strictly_generalizes_lemma_1_2`,
  `lemma_1_1_part2_rademacher_witness`): strict separation witnesses on `[0, 1]` under normalized
  Lebesgue measure and an independent-events divergence witness on the infinite Rademacher product
  space.

## Source correspondence

- `main.tex`, Section 1 (*Introduction*):
  -  (1) and : `lemma_1_1_part1`, `lemma_1_1_part1_from_one`,
    `lemma_1_1_part1_real`.
  -  (2): `lemma_1_1_part2`, `lemma_1_1_part2_from_one`, `lemma_1_1_part2_real`,
    and the concrete witness `lemma_1_1_part2_rademacher_witness`.
  -  and : `lemma_1_2`, `lemma_1_2_from_one`, `lemma_1_2_real`.
  - Remark following  comparing  to :
    `condition_1_2_of_condition_1_1`, `condition_1_2_of_condition_1_1_from_one`, and strict
    separation `lemma_1_2_strictly_generalizes_lemma_1_1`.
  - : `lemma_1_3`, `lemma_1_3_from_one`, `lemma_1_3_real`.
- `main.tex`, Section 2 (*New Result*):
  - Proof step 1 (exact finite-horizon last-occurrence decomposition):
    `finiteUnion_measure_eq_sum_lastOccur`.
  - Proof step 2 (finite-horizon `m`-order backward window upper bound):
    `finiteUnion_measure_le_sum_backwardWindow_add`.
  - Proof step 3 (infinite tail-union upper bound as `k → ∞`):
    `tailUnion_measure_le_tsum_backwardWindow`.
  - : `lemma_2_1`, `lemma_2_1_from_one`, `lemma_2_1_real`.
  - Concluding remark observing that  generalizes :
    `condition_2_1_of_condition_1_2`, `condition_2_1_mono`, and strict separation
    `lemma_2_1_strictly_generalizes_lemma_1_2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12123

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

private lemma limsup_add_one_eq {Ω : Type*} (A : ℕ → Set Ω) :
    limsup (fun n : ℕ ↦ A (n + 1)) atTop = limsup A atTop := by
  ext ω
  simp only [mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
  constructor
  · intro h N
    obtain ⟨n, _, hmem⟩ := h N
    exact ⟨n + 1, by omega, hmem⟩
  · intro h N
    obtain ⟨n, hn, hmem⟩ := h (N + 1)
    refine ⟨n - 1, by omega, ?_⟩
    rwa [show n - 1 + 1 = n by omega]

private lemma tendsto_zero_of_tsum_ne_top {f : ℕ → ℝ≥0∞} (hf : (∑' n : ℕ, f n) ≠ ∞) :
    Tendsto f atTop (𝓝 0) := by
  have h1 := (ENNReal.tendsto_tsum_compl_atTop_zero hf).comp tendsto_finset_range
  have htail : Tendsto (fun n : ℕ ↦ ∑' k : {k // k ∉ Finset.range n}, f k.1) atTop (𝓝 0) := h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail (fun _ ↦ zero_le)
    fun n ↦ ?_
  have hn : n ∉ Finset.range n := Finset.notMem_range_self
  exact le_tsum (fun k : {k // k ∉ Finset.range n} ↦ f k.1) ⟨n, hn⟩

private lemma tendsto_measure_zero_of_tendsto_measureReal_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : ℕ → Set Ω}
    (htend : Tendsto (fun n : ℕ ↦ μ.real (f n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ μ (f n)) atTop (𝓝 0) := by
  have hcomp : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (μ.real (f n))) atTop (𝓝 (ENNReal.ofReal 0)) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp htend
  simpa only [ofReal_measureReal (h := measure_ne_top μ _), ENNReal.ofReal_zero] using hcomp

private lemma measureReal_eq_zero_of_measure_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s : Set Ω} (h : μ s = 0) : μ.real s = 0 := by
  rw [measureReal_def, h, ENNReal.toReal_zero]

private lemma forwardWindow_shift_one {Ω : Type*} (A : ℕ → Set Ω) (m n : ℕ) :
    Set.forwardWindow (fun k ↦ A (k + 1)) m n = Set.forwardWindow A m (n + 1) := by
  ext ω
  simp only [Set.mem_forwardWindow_iff, Nat.add_right_comm]

private lemma backwardWindow_shift_one {Ω : Type*} (A : ℕ → Set Ω) (m n : ℕ) :
    Set.backwardWindow (fun k ↦ A (k + 1)) m n = Set.backwardWindow A m (n + 1) := by
  ext ω
  simp only [Set.mem_backwardWindow_iff, Nat.add_right_comm]

private lemma tsum_shift_one_eq_top {f : ℕ → ℝ≥0∞} (hf : (∑' n : ℕ, f n) = ∞) (hf0 : f 0 ≠ ∞) :
    (∑' n : ℕ, f (n + 1)) = ∞ :=
  ENNReal.tsum_add_one_eq_top hf hf0

/-! ### Section 1: Classical Borel–Cantelli Lemmas and Earlier Refinements -/

section Section1

/-- First Borel–Cantelli lemma: if the extended-real measure series `∑' n, μ (A n)` is finite,
then `μ (limsup A atTop) = 0`. -/
theorem lemma_1_1_part1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : ℕ → Set Ω}
    (hsum : (∑' n : ℕ, μ (A n)) ≠ ∞) :
    μ (limsup A atTop) = 0 :=
  measure_limsup_atTop_eq_zero hsum

/-- Shifted-index form (`n ≥ 1`) of the first Borel–Cantelli lemma: if
`∑' n, μ (A (n + 1)) ≠ ∞`, then `μ (limsup A atTop) = 0`. -/
theorem lemma_1_1_part1_from_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : ℕ → Set Ω}
    (hsum : (∑' n : ℕ, μ (A (n + 1))) ≠ ∞) :
    μ (limsup A atTop) = 0 := by
  rw [← limsup_add_one_eq A]
  exact lemma_1_1_part1 hsum

/-- Real-measure form (`n ≥ 1`) of the first Borel–Cantelli lemma on a probability space: if
`fun n ↦ μ.real (A (n + 1))` is summable, then `μ.real (limsup A atTop) = 0`. -/
theorem lemma_1_1_part1_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : ℕ → Set Ω}
    (hsum : Summable (fun n : ℕ ↦ μ.real (A (n + 1)))) :
    μ.real (limsup A atTop) = 0 :=
  measureReal_eq_zero_of_measure_eq_zero
    (lemma_1_1_part1_from_one ((tsum_measure_ne_top_iff_summable_measureReal _).mpr hsum))

/-- Second Borel–Cantelli lemma: if `A : ℕ → Set Ω` is a sequence of mutually independent
measurable events on a measure space with `∑' n, μ (A n) = ∞`, then `μ (limsup A atTop) = 1`. -/
theorem lemma_1_1_part2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : ℕ → Set Ω}
    (hA : ∀ n : ℕ, MeasurableSet (A n)) (h_indep : iIndepSet A μ)
    (hdiv : (∑' n : ℕ, μ (A n)) = ∞) :
    μ (limsup A atTop) = 1 :=
  ProbabilityTheory.measure_limsup_eq_one hA h_indep hdiv

/-- Shifted-index form (`n ≥ 1`) of the second Borel–Cantelli lemma: if
`(A (n + 1))_{n : ℕ}` are mutually independent measurable events with
`∑' n, μ (A (n + 1)) = ∞`, then `μ (limsup A atTop) = 1`. -/
theorem lemma_1_1_part2_from_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : ℕ → Set Ω}
    (hA : ∀ n : ℕ, MeasurableSet (A (n + 1)))
    (h_indep : iIndepSet (fun n : ℕ ↦ A (n + 1)) μ)
    (hdiv : (∑' n : ℕ, μ (A (n + 1))) = ∞) :
    μ (limsup A atTop) = 1 := by
  rw [← limsup_add_one_eq A]
  exact lemma_1_1_part2 hA h_indep hdiv

/-- Real-measure form (`n ≥ 1`) of the second Borel–Cantelli lemma: if `(A (n + 1))_{n : ℕ}` are
mutually independent measurable events and `fun n ↦ μ.real (A (n + 1))` is not summable, then
`μ.real (limsup A atTop) = 1`. -/
theorem lemma_1_1_part2_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : ℕ → Set Ω}
    (hA : ∀ n : ℕ, MeasurableSet (A (n + 1)))
    (h_indep : iIndepSet (fun n : ℕ ↦ A (n + 1)) μ)
    (hdiv : ¬ Summable (fun n : ℕ ↦ μ.real (A (n + 1)))) :
    μ.real (limsup A atTop) = 1 := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have htop : (∑' n : ℕ, μ (A (n + 1))) = ∞ :=
    (tsum_measure_eq_top_iff_not_summable_measureReal (fun n ↦ A (n + 1))).mpr hdiv
  rw [measureReal_def, lemma_1_1_part2_from_one hA h_indep htop, ENNReal.toReal_one]

/-- Barndorff-Nielsen adjacent-difference refinement of the first Borel–Cantelli lemma: if
`μ (A n) → 0` and `∑' n, μ (A n \ A (n + 1)) ≠ ∞`, then `μ (limsup A atTop) = 0`. -/
theorem lemma_1_2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : ℕ → Set Ω}
    (htend : Tendsto (fun n : ℕ ↦ μ (A n)) atTop (𝓝 0))
    (hsum : (∑' n : ℕ, μ (A n \ A (n + 1))) ≠ ∞) :
    μ (limsup A atTop) = 0 :=
  measure_limsup_eq_zero_of_tendsto_zero_of_tsum_diff_pred_ne_top htend hsum

/-- Shifted-index form (`n ≥ 1`) of the Barndorff-Nielsen adjacent-difference refinement: if
`μ (A (n + 1)) → 0` and `∑' n, μ (A (n + 1) \ A (n + 2)) ≠ ∞`, then
`μ (limsup A atTop) = 0`. -/
theorem lemma_1_2_from_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : ℕ → Set Ω}
    (htend : Tendsto (fun n : ℕ ↦ μ (A (n + 1))) atTop (𝓝 0))
    (hsum : (∑' n : ℕ, μ (A (n + 1) \ A (n + 2))) ≠ ∞) :
    μ (limsup A atTop) = 0 := by
  rw [← limsup_add_one_eq A]
  exact lemma_1_2 htend hsum

/-- Real-measure form (`n ≥ 1`) of the Barndorff-Nielsen adjacent-difference refinement on a
probability space: if `μ.real (A (n + 1)) → 0` and `fun n ↦ μ.real (A (n + 1) \ A (n + 2))` is
summable, then `μ.real (limsup A atTop) = 0`. -/
theorem lemma_1_2_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℕ → Set Ω} (htend : Tendsto (fun n : ℕ ↦ μ.real (A (n + 1))) atTop (𝓝 0))
    (hsum : Summable (fun n : ℕ ↦ μ.real (A (n + 1) \ A (n + 2)))) :
    μ.real (limsup A atTop) = 0 :=
  measureReal_eq_zero_of_measure_eq_zero
    (lemma_1_2_from_one (tendsto_measure_zero_of_tendsto_measureReal_zero htend)
      ((tsum_measure_ne_top_iff_summable_measureReal _).mpr hsum))

/-- The classical first Borel–Cantelli summability hypothesis `∑' n, μ (A n) ≠ ∞` implies both
`μ (A n) → 0` and the adjacent-difference convergence hypothesis
`∑' n, μ (A n \ A (n + 1)) ≠ ∞`. -/
theorem condition_1_2_of_condition_1_1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : ℕ → Set Ω} (hsum : (∑' n : ℕ, μ (A n)) ≠ ∞) :
    Tendsto (fun n : ℕ ↦ μ (A n)) atTop (𝓝 0) ∧ (∑' n : ℕ, μ (A n \ A (n + 1))) ≠ ∞ :=
  ⟨tendsto_zero_of_tsum_ne_top hsum,
    ne_top_of_le_ne_top hsum (tsum_le_tsum fun _ ↦ measure_mono Set.sdiff_subset)⟩

/-- Shifted-index form (`n ≥ 1`) showing that `∑' n, μ (A (n + 1)) ≠ ∞` implies both
`μ (A (n + 1)) → 0` and `∑' n, μ (A (n + 1) \ A (n + 2)) ≠ ∞`. -/
theorem condition_1_2_of_condition_1_1_from_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : ℕ → Set Ω} (hsum : (∑' n : ℕ, μ (A (n + 1))) ≠ ∞) :
    Tendsto (fun n : ℕ ↦ μ (A (n + 1))) atTop (𝓝 0) ∧
      (∑' n : ℕ, μ (A (n + 1) \ A (n + 2))) ≠ ∞ :=
  condition_1_2_of_condition_1_1 (A := fun n ↦ A (n + 1)) hsum

/-- Balakrishnan–Stepanov `m`-order forward window-difference refinement of the first
Borel–Cantelli lemma: if `μ (A n) → 0` and there exists `m : ℕ` with
`∑' n, μ (Set.forwardWindow A m n) ≠ ∞`, then `μ (limsup A atTop) = 0`. -/
theorem lemma_1_3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : ℕ → Set Ω}
    (htend : Tendsto (fun n : ℕ ↦ μ (A n)) atTop (𝓝 0))
    (hsum : ∃ m : ℕ, (∑' n : ℕ, μ (Set.forwardWindow A m n)) ≠ ∞) :
    μ (limsup A atTop) = 0 := by
  obtain ⟨m, hm⟩ := hsum
  exact measure_limsup_eq_zero_of_tendsto_zero_of_tsum_forwardWindow_ne_top htend hm

/-- Shifted-index form (`n ≥ 1`) of the Balakrishnan–Stepanov `m`-order forward window-difference
refinement: if `μ (A (n + 1)) → 0` and there exists `m : ℕ` with
`∑' n, μ (Set.forwardWindow A m (n + 1)) ≠ ∞`, then `μ (limsup A atTop) = 0`. -/
theorem lemma_1_3_from_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : ℕ → Set Ω}
    (htend : Tendsto (fun n : ℕ ↦ μ (A (n + 1))) atTop (𝓝 0))
    (hsum : ∃ m : ℕ, (∑' n : ℕ, μ (Set.forwardWindow A m (n + 1))) ≠ ∞) :
    μ (limsup A atTop) = 0 := by
  rw [← limsup_add_one_eq A]
  refine lemma_1_3 htend ?_
  obtain ⟨m, hm⟩ := hsum
  refine ⟨m, ?_⟩
  simpa only [forwardWindow_shift_one] using hm

/-- Real-measure form (`n ≥ 1`) of the Balakrishnan–Stepanov `m`-order forward window-difference
refinement on a probability space: if `μ.real (A (n + 1)) → 0` and for some `m : ℕ` the series
`fun n ↦ μ.real (Set.forwardWindow A m (n + 1))` is summable, then
`μ.real (limsup A atTop) = 0`. -/
theorem lemma_1_3_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℕ → Set Ω} (htend : Tendsto (fun n : ℕ ↦ μ.real (A (n + 1))) atTop (𝓝 0))
    (hsum : ∃ m : ℕ, Summable (fun n : ℕ ↦ μ.real (Set.forwardWindow A m (n + 1)))) :
    μ.real (limsup A atTop) = 0 := by
  obtain ⟨m, hm⟩ := hsum
  exact measureReal_eq_zero_of_measure_eq_zero
    (lemma_1_3_from_one (tendsto_measure_zero_of_tendsto_measureReal_zero htend)
      ⟨m, (tsum_measure_ne_top_iff_summable_measureReal _).mpr hm⟩)

end Section1

/-! ### Section 2: m-Order Backward Window-Difference Refinement -/

section Section2

/-- Exact finite-horizon last-occurrence partition identity for measurable events on `[n, n + k]`:
`μ (⋃ i ∈ Finset.Icc n (n + k), A i) = ∑ i ∈ Finset.Icc n (n + k), μ (Set.lastOccur A (n + k) i)`.
-/
theorem finiteUnion_measure_eq_sum_lastOccur {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A : ℕ → Set Ω} {n k : ℕ} (hA : ∀ i ∈ Finset.Icc n (n + k), MeasurableSet (A i)) :
    μ (⋃ i ∈ Finset.Icc n (n + k), A i) =
      ∑ i ∈ Finset.Icc n (n + k), μ (Set.lastOccur A (n + k) i) :=
  measure_biUnion_Icc_eq_sum_lastOccur μ hA

/-- Finite-horizon `m`-order backward window upper bound (for `m ≤ k`):
`μ (⋃ i ∈ Finset.Icc n (n + k), A i) ≤ (∑ i ∈ Finset.Icc n (n + k - m),`
`μ (Set.backwardWindow A m i)) + ∑ r ∈ Finset.range m, μ (A (n + k - m + 1 + r))`. -/
theorem finiteUnion_measure_le_sum_backwardWindow_add {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℕ → Set Ω) {n k m : ℕ} (hm : m ≤ k) :
    μ (⋃ i ∈ Finset.Icc n (n + k), A i) ≤
      (∑ i ∈ Finset.Icc n (n + k - m), μ (Set.backwardWindow A m i)) +
        ∑ r ∈ Finset.range m, μ (A (n + k - m + 1 + r)) := by
  have hk1 : n + m + (k - m) = n + k := by omega
  have hk2 : n + (k - m) = n + k - m := by omega
  simpa only [hk1, hk2] using measure_biUnion_Icc_le_sum_backwardWindow_add μ A m n (k - m)

/-- Infinite tail-union upper bound by `m`-order backward window differences whenever
`μ (A i) → 0`: `μ (⋃ i ≥ n, A i) ≤ ∑' i : ℕ, μ (Set.backwardWindow A m (n + i))`. -/
theorem tailUnion_measure_le_tsum_backwardWindow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A : ℕ → Set Ω} (htend : Tendsto (fun i : ℕ ↦ μ (A i)) atTop (𝓝 0)) (m n : ℕ) :
    μ (⋃ i ≥ n, A i) ≤ ∑' i : ℕ, μ (Set.backwardWindow A m (n + i)) := by
  have hbound := measure_biUnion_Ici_le_liminf_sum_range_add_tsum_backwardWindow μ A m n
  have hsum_zero : Tendsto (fun k : ℕ ↦ ∑ r ∈ Finset.range m, μ (A (k + r))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range m) fun r _ ↦
      htend.comp (tendsto_add_atTop_nat r)
  have hlim_zero : liminf (fun k : ℕ ↦ ∑ r ∈ Finset.range m, μ (A (k + r))) atTop = 0 :=
    hsum_zero.liminf_eq
  let e : ℕ ≃ {i // n ≤ i} :=
    { toFun := fun i ↦ ⟨n + i, Nat.le_add_right n i⟩
      invFun := fun i ↦ i.1 - n
      left_inv := fun i ↦ Nat.add_sub_cancel_left n i
      right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Nat.add_sub_of_le hi) }
  have htsum_eq :
      (∑' i : {i // n ≤ i}, μ (Set.backwardWindow A m i.1)) =
        ∑' i : ℕ, μ (Set.backwardWindow A m (n + i)) :=
    (Equiv.tsum_eq e (fun i : {i // n ≤ i} ↦ μ (Set.backwardWindow A m i.1))).symm
  rwa [hlim_zero, zero_add, htsum_eq] at hbound

/-- Stepanov's `m`-order backward window-difference refinement of the first Borel–Cantelli lemma:
if `μ (A n) → 0` and there exists `m : ℕ` such that `∑' n, μ (Set.backwardWindow A m n) ≠ ∞`,
then `μ (limsup A atTop) = 0`. -/
theorem lemma_2_1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : ℕ → Set Ω}
    (htend : Tendsto (fun n : ℕ ↦ μ (A n)) atTop (𝓝 0))
    (hsum : ∃ m : ℕ, (∑' n : ℕ, μ (Set.backwardWindow A m n)) ≠ ∞) :
    μ (limsup A atTop) = 0 := by
  obtain ⟨m, hm⟩ := hsum
  exact measure_limsup_eq_zero_of_tendsto_zero_of_tsum_backwardWindow_ne_top htend hm

/-- Shifted-index form (`n ≥ 1`) of the `m`-order backward window-difference refinement: if
`μ (A (n + 1)) → 0` and there exists `m : ℕ` such that
`∑' n, μ (Set.backwardWindow A m (n + 1)) ≠ ∞`, then `μ (limsup A atTop) = 0`. -/
theorem lemma_2_1_from_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : ℕ → Set Ω}
    (htend : Tendsto (fun n : ℕ ↦ μ (A (n + 1))) atTop (𝓝 0))
    (hsum : ∃ m : ℕ, (∑' n : ℕ, μ (Set.backwardWindow A m (n + 1))) ≠ ∞) :
    μ (limsup A atTop) = 0 := by
  rw [← limsup_add_one_eq A]
  refine lemma_2_1 htend ?_
  obtain ⟨m, hm⟩ := hsum
  refine ⟨m, ?_⟩
  simpa only [backwardWindow_shift_one] using hm

/-- Real-measure form (`n ≥ 1`) of the `m`-order backward window-difference refinement on a
probability space: if `μ.real (A (n + 1)) → 0` and for some `m : ℕ` the series
`fun n ↦ μ.real (Set.backwardWindow A m (n + 1))` is summable, then
`μ.real (limsup A atTop) = 0`. -/
theorem lemma_2_1_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℕ → Set Ω} (htend : Tendsto (fun n : ℕ ↦ μ.real (A (n + 1))) atTop (𝓝 0))
    (hsum : ∃ m : ℕ, Summable (fun n : ℕ ↦ μ.real (Set.backwardWindow A m (n + 1)))) :
    μ.real (limsup A atTop) = 0 := by
  obtain ⟨m, hm⟩ := hsum
  exact measureReal_eq_zero_of_measure_eq_zero
    (lemma_2_1_from_one (tendsto_measure_zero_of_tendsto_measureReal_zero htend)
      ⟨m, (tsum_measure_ne_top_iff_summable_measureReal _).mpr hm⟩)

/-- The Barndorff-Nielsen adjacent-difference convergence hypothesis
`∑' n, μ (A n \ A (n + 1)) ≠ ∞` implies the `m`-order backward window convergence hypothesis
with `m = 1`. -/
theorem condition_2_1_of_condition_1_2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : ℕ → Set Ω} (hsum : (∑' n : ℕ, μ (A n \ A (n + 1))) ≠ ∞) :
    ∃ m : ℕ, (∑' n : ℕ, μ (Set.backwardWindow A m n)) ≠ ∞ :=
  ⟨1, by simpa only [Set.backwardWindow_one] using hsum⟩

/-- Upward monotonicity of the `m`-order backward window convergence condition: if `m₁ ≤ m₂` and
`∑' n, μ (Set.backwardWindow A m₁ n) ≠ ∞`, then `∑' n, μ (Set.backwardWindow A m₂ n) ≠ ∞`. -/
theorem condition_2_1_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : ℕ → Set Ω}
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (hsum : (∑' n : ℕ, μ (Set.backwardWindow A m₁ n)) ≠ ∞) :
    (∑' n : ℕ, μ (Set.backwardWindow A m₂ n)) ≠ ∞ :=
  ne_top_of_le_ne_top hsum (tsum_backwardWindow_le_of_le μ A hm)

end Section2

/-! ### Concrete Non-Vacuity and Strict Separation Witnesses -/

section SeparationWitnesses

/-- Normalized Lebesgue probability measure on the unit interval `[0, 1] ⊆ ℝ`. -/
noncomputable def unitIntervalProbMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- The restricted Lebesgue measure on `[0, 1]` is a probability measure. -/
theorem isProbabilityMeasure_unitIntervalProbMeasure :
    IsProbabilityMeasure unitIntervalProbMeasure := by
  refine ⟨?_⟩
  rw [unitIntervalProbMeasure, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]

/-- Strict separation witness showing that the Barndorff-Nielsen adjacent-difference hypothesis is
strictly weaker than the classical first Borel–Cantelli summability hypothesis: on `[0, 1]` with
`unitIntervalProbMeasure` and `E n = (0, 1 / (n + 1)]`, each `E n` is measurable,
`μ (E (n + 1)) → 0`, the classical series `∑' n, μ (E (n + 1))` diverges to `∞`, the
adjacent-difference series `∑' n, μ (E (n + 1) \ E (n + 2))` converges, and
`μ (limsup E atTop) = 0`. -/
theorem lemma_1_2_strictly_generalizes_lemma_1_1 :
    let E : ℕ → Set ℝ := fun n ↦ Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 1))
    (∀ n : ℕ, MeasurableSet (E n)) ∧
      Tendsto (fun n : ℕ ↦ unitIntervalProbMeasure (E (n + 1))) atTop (𝓝 0) ∧
      (∑' n : ℕ, unitIntervalProbMeasure (E (n + 1))) = ∞ ∧
      (∑' n : ℕ, unitIntervalProbMeasure (E (n + 1) \ E (n + 2))) ≠ ∞ ∧
      unitIntervalProbMeasure (limsup E atTop) = 0 := by
  intro E
  have hprob : IsProbabilityMeasure unitIntervalProbMeasure :=
    isProbabilityMeasure_unitIntervalProbMeasure
  have hmeas : ∀ n : ℕ, MeasurableSet (E n) := fun _ ↦ measurableSet_Ioc
  have htend : Tendsto (fun n : ℕ ↦ unitIntervalProbMeasure (E (n + 1))) atTop (𝓝 0) :=
    tendsto_restrict_unitIcc_Ioc_inv_succ_zero.comp (tendsto_add_atTop_nat 1)
  have hdiv : (∑' n : ℕ, unitIntervalProbMeasure (E (n + 1))) = ∞ :=
    tsum_shift_one_eq_top tsum_restrict_unitIcc_Ioc_inv_succ_eq_top
      (measure_ne_top unitIntervalProbMeasure (E 0))
  have hdiff_le :
      (∑' n : ℕ, unitIntervalProbMeasure (E (n + 1) \ E (n + 2))) ≤
        ∑' n : ℕ, unitIntervalProbMeasure (E n \ E (n + 1)) :=
    tsum_comp_le_tsum_of_injective Nat.succ_injective
      fun n ↦ unitIntervalProbMeasure (E n \ E (n + 1))
  have hdiff_ne_top : (∑' n : ℕ, unitIntervalProbMeasure (E (n + 1) \ E (n + 2))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ hdiff_le
    rw [unitIntervalProbMeasure, tsum_restrict_unitIcc_Ioc_inv_succ_diff_pred_eq_one]
    exact ENNReal.one_ne_top
  exact ⟨hmeas, htend, hdiv, hdiff_ne_top, lemma_1_2_from_one htend hdiff_ne_top⟩

/-- Strict separation witness showing that the `m`-order backward window-difference refinement is
strictly stronger than the Barndorff-Nielsen first-order refinement: on `[0, 1]` with
`unitIntervalProbMeasure` and `E = MeasureTheory.periodicHarmonicInterval 2`, each `E n` is
measurable, `μ (E (n + 1)) → 0`, both the classical series `∑' n, μ (E (n + 1))` and the
first-order adjacent-difference series `∑' n, μ (E (n + 1) \ E (n + 2))` diverge to `∞`, yet the
second-order backward window series `∑' n, μ (Set.backwardWindow E 2 (n + 1))` is finite and
`μ (limsup E atTop) = 0`. -/
theorem lemma_2_1_strictly_generalizes_lemma_1_2 :
    let E : ℕ → Set ℝ := MeasureTheory.periodicHarmonicInterval 2
    (∀ n : ℕ, MeasurableSet (E n)) ∧
      Tendsto (fun n : ℕ ↦ unitIntervalProbMeasure (E (n + 1))) atTop (𝓝 0) ∧
      (∑' n : ℕ, unitIntervalProbMeasure (E (n + 1))) = ∞ ∧
      (∑' n : ℕ, unitIntervalProbMeasure (E (n + 1) \ E (n + 2))) = ∞ ∧
      (∑' n : ℕ, unitIntervalProbMeasure (Set.backwardWindow E 2 (n + 1))) ≠ ∞ ∧
      unitIntervalProbMeasure (limsup E atTop) = 0 := by
  intro E
  have hprob : IsProbabilityMeasure unitIntervalProbMeasure :=
    isProbabilityMeasure_unitIntervalProbMeasure
  have hmeas : ∀ n : ℕ, MeasurableSet (E n) :=
    fun n ↦ measurableSet_periodicHarmonicInterval 2 n
  have htend : Tendsto (fun n : ℕ ↦ unitIntervalProbMeasure (E (n + 1))) atTop (𝓝 0) :=
    (tendsto_restrict_unitIcc_periodicHarmonicInterval_zero (m := 2) (by decide)).comp
      (tendsto_add_atTop_nat 1)
  have hsum0 : (∑' n : ℕ, unitIntervalProbMeasure (E n)) = ∞ := by
    rw [unitIntervalProbMeasure]
    have h0 := tsum_backwardWindow_periodicHarmonicInterval_eq_top_of_lt
      (m := 2) (m' := 0) (by decide) (by decide)
    simpa only [Set.backwardWindow_zero, E] using h0
  have hdiv : (∑' n : ℕ, unitIntervalProbMeasure (E (n + 1))) = ∞ :=
    tsum_shift_one_eq_top hsum0 (measure_ne_top unitIntervalProbMeasure (E 0))
  have hdiff0 : (∑' n : ℕ, unitIntervalProbMeasure (E n \ E (n + 1))) = ∞ := by
    rw [unitIntervalProbMeasure]
    have h1 := tsum_backwardWindow_periodicHarmonicInterval_eq_top_of_lt
      (m := 2) (m' := 1) (by decide) (by decide)
    simpa only [Set.backwardWindow_one, E] using h1
  have hdiff_div : (∑' n : ℕ, unitIntervalProbMeasure (E (n + 1) \ E (n + 2))) = ∞ :=
    tsum_shift_one_eq_top hdiff0 (measure_ne_top unitIntervalProbMeasure (E 0 \ E 1))
  have hwin2_le :
      (∑' n : ℕ, unitIntervalProbMeasure (Set.backwardWindow E 2 (n + 1))) ≤
        ∑' n : ℕ, unitIntervalProbMeasure (Set.backwardWindow E 2 n) :=
    tsum_comp_le_tsum_of_injective Nat.succ_injective
      fun n ↦ unitIntervalProbMeasure (Set.backwardWindow E 2 n)
  have hwin2_ne_top :
      (∑' n : ℕ, unitIntervalProbMeasure (Set.backwardWindow E 2 (n + 1))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ hwin2_le
    rw [unitIntervalProbMeasure,
      tsum_backwardWindow_periodicHarmonicInterval_eq_one (m := 2) (by decide)]
    exact ENNReal.one_ne_top
  exact ⟨hmeas, htend, hdiv, hdiff_div, hwin2_ne_top,
    lemma_2_1_from_one htend ⟨2, hwin2_ne_top⟩⟩

/-- Concrete probability-space witness for the second Borel–Cantelli lemma, realized on the
infinite Rademacher product space `(ℕ → ℝ, ⊗ₙ rademacherMeasure)` with coordinate events
`E n = {ω | ω n = 1}` of measure `1 / 2`. -/
theorem lemma_1_1_part2_rademacher_witness :
    ∃ (μ : Measure (ℕ → ℝ)) (E : ℕ → Set (ℕ → ℝ)),
      IsProbabilityMeasure μ ∧
        (∀ n : ℕ, MeasurableSet (E n)) ∧
        iIndepSet (fun n : ℕ ↦ E (n + 1)) μ ∧
        (∑' n : ℕ, μ (E (n + 1))) = ∞ ∧
        μ (limsup E atTop) = 1 := by
  let μ : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  let E : ℕ → Set (ℕ → ℝ) := fun n ↦ {ω : ℕ → ℝ | ω n = 1}
  have hiid :
      IsIIDSample (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) TauCeti.Probability.rademacherMeasure μ :=
    isIIDSample_eval_rademacherMeasure
  have hprob : IsProbabilityMeasure μ := hiid.isProbabilityMeasure_left
  have hmeas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦ by
    have hpre : E n = (fun ω : ℕ → ℝ ↦ ω n) ⁻¹' {(1 : ℝ)} := rfl
    rw [hpre]
    exact (measurable_pi_apply n) (measurableSet_singleton (1 : ℝ))
  have hiid_shift :
      IsIIDSample (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω (n + 1))
        TauCeti.Probability.rademacherMeasure μ :=
    hiid.comp_injective Nat.succ_injective
  have hindep : iIndepSet (fun n : ℕ ↦ E (n + 1)) μ := by
    have hsets := hiid_shift.iIndepFun.iIndep.iIndepSets'
    refine iIndepSets.iIndepSet_of_mem ?_ (fun n ↦ hmeas (n + 1)) hsets
    intro n
    exact (measurableSet_singleton (1 : ℝ)).preimage
      (comap_measurable (fun ω : ℕ → ℝ ↦ ω (n + 1)))
  have hval : ∀ n : ℕ, μ (E (n + 1)) = 1 / 2 := fun n ↦ by
    have hpre : E (n + 1) = (fun ω : ℕ → ℝ ↦ ω (n + 1)) ⁻¹' {(1 : ℝ)} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply (n + 1)) (measurableSet_singleton (1 : ℝ)),
      hiid.map_eq (n + 1), rademacherMeasure_singleton_one]
  have hdiv : (∑' n : ℕ, μ (E (n + 1))) = ∞ := by
    simp_rw [hval]
    by_contra hne
    have hsum : Summable (fun _ : ℕ ↦ ((1 / 2 : ℝ≥0∞)).toReal) := ENNReal.summable_toReal hne
    have h0 := hsum.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at h0
    have heq := tendsto_nhds_unique h0 tendsto_const_nhds
    norm_num at heq
  exact ⟨μ, E, hprob, hmeas, hindep, hdiv,
    lemma_1_1_part2_from_one (fun n ↦ hmeas (n + 1)) hindep hdiv⟩

end SeparationWitnesses

end Papers.arxiv_2301_12123
