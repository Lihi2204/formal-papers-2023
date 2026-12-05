module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Wesley Pegden, "The Bright
   Side of Simple Heuristics for the TSP", arXiv:2310.03222, https://arxiv.org/abs/2310.03222v2,
   DOI: https://doi.org/10.37236/12651. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03222.Defs
public import Papers.arxiv_2310_03222.Warnke
public import Mathlib.Data.Set.Card

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# Almost-Sure Optimal TSP Lower Bound on `d`-Ahlfors Regular Spaces

This module formalizes the optimal Traveling Salesperson tour lower bound for i.i.d. points drawn
from a `d`-Ahlfors regular probability measure on a metric space in `arXiv:2310.03222v2` (*"The
Bright Side of Simple Heuristics for the TSP"* by Alan Frieze and Wesley Pegden):

1. **Isolated-point indicators and deterministic tour lower bound**:
   `isolatedIndicator` and `isolatedCount` count the sample indices at distance at least `r` from
   all other sample points, yielding `r * isolatedCount r pts ≤ euclideanTourLength pts` for
   `2 ≤ n` (`cycleTourLength_ge_mul_isolatedCount`, `euclideanTourLength_ge_mul_isolatedCount`).
2. **First-moment lower bound**:
   At scale `r = (1 / (D * n)) ^ (1 / d)`, peeling coordinate `i` via
   `MeasurableEquiv.piFinSuccAbove` shows `exp (-1) * n ≤ ∫ pts, isolatedCount r pts`
   (`expectation_isolatedCount_ge`).
3. **High-multiplicity ball cluster event and typical bounded differences**:
   `badBallClusterSet` captures configurations where some open `r`-ball around a sample point
   contains more than `(log n) ^ 2` other sample points (`measureReal_badBallClusterSet_le`),
   while disjoint half-radius ball packing bounds single-coordinate sensitivity of
   `isolatedCount r` (`hasTypicalBoundedDifferences_isolatedCount`).
4. **Warnke concentration and Borel–Cantelli almost-sure tour lower bound**:
   Applying `warnke_typical_bounded_differences_lower` with `t = n ^ (2 / 3)` and
   `ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal` yields the almost-sure
   `C * n ^ (1 - 1 / d)` lower bound on `ProbabilityTheory.euclideanTourLength`
   (`theorem1_optimal_tour_lower_bound`, `theorem1_optimal_tour_lower_bound_ahlfors`).

## Main declarations

* `Papers.arxiv_2310_03222.isolatedIndicator`,
  `Papers.arxiv_2310_03222.isolatedCount`,
  `Papers.arxiv_2310_03222.cycleTourLength_ge_mul_isolatedCount`,
  `Papers.arxiv_2310_03222.euclideanTourLength_ge_mul_isolatedCount`
* `Papers.arxiv_2310_03222.measurable_isolatedIndicator`,
  `Papers.arxiv_2310_03222.measurable_isolatedCount`,
  `Papers.arxiv_2310_03222.expectation_isolatedCount_ge`
* `Papers.arxiv_2310_03222.badBallClusterSet`,
  `Papers.arxiv_2310_03222.measurableSet_badBallClusterSet`,
  `Papers.arxiv_2310_03222.measureReal_badBallClusterSet_le`,
  `Papers.arxiv_2310_03222.hasTypicalBoundedDifferences_isolatedCount`
* `Papers.arxiv_2310_03222.theorem1_optimal_tour_lower_bound`,
  `Papers.arxiv_2310_03222.theorem1_optimal_tour_lower_bound_ahlfors`

## Source correspondence

* `\label{t.lb}` (`main.tex:167-169, 184-211`,
  `arXiv:2310.03222v2`):
  - `main.tex:185, 210`: `isolatedIndicator`, `isolatedCount`,
    `cycleTourLength_ge_mul_isolatedCount`, `euclideanTourLength_ge_mul_isolatedCount`.
  - `main.tex:186-189`: `expectation_isolatedCount_ge`.
  - `main.tex:189-193`: `badBallClusterSet`, `measurableSet_badBallClusterSet`,
    `measureReal_badBallClusterSet_le`, `hasTypicalBoundedDifferences_isolatedCount`.
  - `main.tex:167-169, 206-211`: `theorem1_optimal_tour_lower_bound`,
    `theorem1_optimal_tour_lower_bound_ahlfors`.

## Formalization Notes

None for this theorem; all results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_03222

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Isolated-Point Indicators and Deterministic TSP Lower Bound -/

section IsolatedDeterministic

/-- Event `𝓔_i` (`main.tex:185`) of configurations `pts : Fin n → M` in which `pts i` is the unique
sample point in `Metric.ball (pts i) r` (`∀ j ≠ i, r ≤ dist (pts i) (pts j)`). -/
def isolatedEvent {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (r : ℝ) (i : Fin n) : Set (Fin n → M) :=
  {pts | ∀ j : Fin n, j ≠ i → r ≤ dist (pts i) (pts j)}

/-- Definitional unfolding of `isolatedEvent`. -/
theorem isolatedEvent_def {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (r : ℝ) (i : Fin n) :
    isolatedEvent (M := M) r i = {pts | ∀ j : Fin n, j ≠ i → r ≤ dist (pts i) (pts j)} := by
  rfl

/-- Membership characterization for `isolatedEvent`. -/
@[simp, grind =]
theorem mem_isolatedEvent_iff {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    {r : ℝ} {i : Fin n} {pts : Fin n → M} :
    pts ∈ isolatedEvent r i ↔ ∀ j : Fin n, j ≠ i → r ≤ dist (pts i) (pts j) := by
  rfl

/-- Indicator `Z_i` (`main.tex:185`) of `isolatedEvent r i` on `Fin n → M`, valued in
`{0, 1} ⊆ ℝ`. -/
noncomputable def isolatedIndicator {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (r : ℝ) (i : Fin n) (pts : Fin n → M) : ℝ :=
  (isolatedEvent r i).indicator 1 pts

/-- Definitional unfolding of `isolatedIndicator`. -/
theorem isolatedIndicator_def {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (r : ℝ) (i : Fin n) (pts : Fin n → M) :
    isolatedIndicator r i pts = (isolatedEvent r i).indicator 1 pts := by
  rfl

/-- Total number `Z = Z_1 + ⋯ + Z_n` of `r`-isolated indices in `pts : Fin n → M`, valued in `ℝ`. -/
noncomputable def isolatedCount {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (r : ℝ) (pts : Fin n → M) : ℝ :=
  ∑ i : Fin n, isolatedIndicator r i pts

/-- Definitional unfolding of `isolatedCount`. -/
theorem isolatedCount_def {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (r : ℝ) (pts : Fin n → M) :
    isolatedCount r pts = ∑ i : Fin n, isolatedIndicator r i pts := by
  rfl

section Helpers
variable {M : Type*} [PseudoMetricSpace M] {n : ℕ}

private lemma isolatedIndicator_eq_one_or_zero (r : ℝ) (i : Fin n) (pts : Fin n → M) :
    isolatedIndicator r i pts = 1 ∨ isolatedIndicator r i pts = 0 := by
  by_cases h : pts ∈ isolatedEvent r i <;> simp [isolatedIndicator, Set.indicator, h]

private lemma isolatedIndicator_bounds (r : ℝ) (i : Fin n) (pts : Fin n → M) :
    0 ≤ isolatedIndicator r i pts ∧ isolatedIndicator r i pts ≤ 1 := by
  rcases isolatedIndicator_eq_one_or_zero r i pts with h | h <;> simp [h]

private lemma dist_ge_of_isolatedIndicator_eq_one {r : ℝ} {i j : Fin n} {pts : Fin n → M}
    (h1 : isolatedIndicator r i pts = 1) (hij : j ≠ i) : r ≤ dist (pts i) (pts j) := by
  by_cases hall : pts ∈ isolatedEvent r i
  · exact hall j hij
  · simp [isolatedIndicator, Set.indicator, hall] at h1

private lemma isolatedIndicator_eq_zero_iff {r : ℝ} {i : Fin n} {pts : Fin n → M} :
    isolatedIndicator r i pts = 0 ↔ ∃ j : Fin n, j ≠ i ∧ dist (pts i) (pts j) < r := by
  by_cases hall : pts ∈ isolatedEvent r i
  · simp only [isolatedIndicator, Set.indicator_of_mem hall, Pi.one_apply, one_ne_zero, false_iff]
    exact fun ⟨j, hj, hlt⟩ ↦ absurd (hall j hj) (not_le.mpr hlt)
  · simp only [isolatedIndicator, Set.indicator_of_notMem hall, true_iff]
    rw [mem_isolatedEvent_iff] at hall
    push Not at hall
    exact hall

private lemma isolatedCount_bounds (r : ℝ) (pts : Fin n → M) :
    0 ≤ isolatedCount r pts ∧ isolatedCount r pts ≤ (n : ℝ) := by
  refine ⟨Finset.sum_nonneg fun i _ ↦ (isolatedIndicator_bounds r i pts).1, ?_⟩
  rw [isolatedCount_def]
  exact (Finset.sum_le_sum fun i _ ↦ (isolatedIndicator_bounds r i pts).2).trans_eq (by simp)

end Helpers

private lemma cyclicSucc_ne_self {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : cyclicSucc k ≠ k := by
  intro heq
  have hval := congrArg Fin.val heq
  rw [cyclicSucc_val] at hval
  by_cases hlt : k.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · rw [show k.1 + 1 = n by omega, Nat.mod_self] at hval; omega

/-- Deterministic isolated-point tour lower bound: for `2 ≤ n` and `0 ≤ r`, every cyclic tour `σ`
through `pts : Fin n → M` has length at least `r * isolatedCount r pts`. -/
theorem cycleTourLength_ge_mul_isolatedCount {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) (pts : Fin n → M) (σ : Equiv.Perm (Fin n)) :
    r * isolatedCount r pts ≤ ProbabilityTheory.cycleTourLength pts σ := by
  classical
  let longEdges : Finset (Fin n) :=
    Finset.univ.filter fun k : Fin n ↦ r ≤ dist (pts (σ k)) (pts (σ (cyclicSucc k)))
  have hcount_le : isolatedCount r pts ≤ (longEdges.card : ℝ) := by
    rw [isolatedCount_def, ← Equiv.sum_comp σ fun i ↦ isolatedIndicator r i pts]
    refine (Finset.sum_le_sum (g := fun k ↦ if k ∈ longEdges then (1 : ℝ) else 0)
      fun k _ ↦ ?_).trans_eq (by simp)
    rcases isolatedIndicator_eq_one_or_zero r (σ k) pts with h1 | h0
    · have hne : σ (cyclicSucc k) ≠ σ k := σ.injective.ne (cyclicSucc_ne_self hn k)
      have hmem : k ∈ longEdges := Finset.mem_filter.mpr
        ⟨Finset.mem_univ k, dist_ge_of_isolatedIndicator_eq_one h1 hne⟩
      simp [h1, hmem]
    · split_ifs <;> simp [h0]
  calc
    r * isolatedCount r pts ≤ r * (longEdges.card : ℝ) :=
      mul_le_mul_of_nonneg_left hcount_le hr
    _ = ∑ _k ∈ longEdges, r := by simp [mul_comm]
    _ ≤ ∑ k ∈ longEdges, dist (pts (σ k)) (pts (σ (cyclicSucc k))) :=
      Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.mp hk).2
    _ ≤ ∑ k : Fin n, dist (pts (σ k)) (pts (σ (cyclicSucc k))) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ dist_nonneg
    _ = ProbabilityTheory.cycleTourLength pts σ :=
      (cycleTourLength_eq_sum_cyclicSucc pts σ).symm

/-- Deterministic isolated-point lower bound for `ProbabilityTheory.euclideanTourLength`: when
`2 ≤ n` and `0 ≤ r`, `r * isolatedCount r pts ≤ ProbabilityTheory.euclideanTourLength pts`. -/
theorem euclideanTourLength_ge_mul_isolatedCount {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) (pts : Fin n → M) :
    r * isolatedCount r pts ≤ ProbabilityTheory.euclideanTourLength pts :=
  ProbabilityTheory.le_euclideanTourLength_iff.mpr fun σ ↦
    cycleTourLength_ge_mul_isolatedCount hn hr pts σ

end IsolatedDeterministic

/-! ### 2. Measurability and First-Moment Lower Bound -/

section ExpectationLowerBound

private lemma measurable_dist_eval {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [SecondCountableTopology M] {n : ℕ} (i j : Fin n) :
    Measurable (fun pts : Fin n → M ↦ dist (pts i) (pts j)) :=
  continuous_dist.measurable.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

private lemma isolatedIndicator_eq_indicator {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (r : ℝ) (i : Fin n) :
    isolatedIndicator (M := M) r i =
      (isolatedEvent (M := M) r i).indicator (1 : (Fin n → M) → ℝ) :=
  rfl

private lemma measurableSet_isolatedEvent {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [SecondCountableTopology M] {n : ℕ} (r : ℝ) (i : Fin n) :
    MeasurableSet (isolatedEvent (M := M) r i) := by
  rw [show isolatedEvent (M := M) r i =
      ⋂ (j : Fin n) (_ : j ≠ i), {pts : Fin n → M | r ≤ dist (pts i) (pts j)} by
    ext pts; simp [isolatedEvent]]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le measurable_const (measurable_dist_eval i j)

/-- Borel measurability of `isolatedIndicator r i` on a second-countable pseudometric space. -/
theorem measurable_isolatedIndicator {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [SecondCountableTopology M] {n : ℕ} (r : ℝ) (i : Fin n) :
    Measurable (isolatedIndicator (M := M) r i) := by
  rw [isolatedIndicator_eq_indicator]
  exact measurable_const.indicator (measurableSet_isolatedEvent r i)

/-- Borel measurability of `isolatedCount r` on a second-countable pseudometric space. -/
theorem measurable_isolatedCount {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [SecondCountableTopology M] {n : ℕ} (r : ℝ) :
    Measurable (isolatedCount (M := M) (n := n) r) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_isolatedIndicator r i

private lemma mul_scale_rpow_eq {d D : ℝ} (hd : 0 < d) (hD : 0 < D) {n : ℕ} (hn : 0 < n) :
    D * ((1 / (D * (n : ℝ))) ^ (1 / d)) ^ d = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd.ne', Real.rpow_one]
  field_simp [hD.ne', hn_pos.ne']

private lemma exp_neg_one_le_one_sub_inv_pow {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-1) ≤ (1 - 1 / (n : ℝ)) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hbase_pos : 0 < 1 + 1 / (m : ℝ) := by positivity
  have hpow : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 :=
    (pow_le_pow_left₀ hbase_pos.le (by linarith [Real.add_one_le_exp (1 / (m : ℝ))]) m).trans_eq
      ((Real.exp_nat_mul (1 / (m : ℝ)) m).symm.trans (by rw [mul_one_div_cancel hm_pos.ne']))
  have hident : ((1 + 1 / (m : ℝ)) ^ m)⁻¹ = (1 - 1 / ((m + 1 : ℕ) : ℝ)) ^ m := by
    rw [← inv_pow]; congr 1; push_cast; field_simp [hm_pos.ne', hm1_pos.ne']; ring
  simpa only [Nat.add_sub_cancel, Real.exp_neg, hident] using inv_anti₀ (pow_pos hbase_pos m) hpow

/-- First-moment lower bound for `isolatedCount`: if `μ` is an open-ball `d`-Ahlfors regular
probability measure with upper constant `D` (`0 < d`) and `r = (1 / (D * n)) ^ (1 / d)` satisfies
`ENNReal.ofReal r ≤ Metric.ediam (Set.univ : Set M)` for `2 ≤ n`, then the expected number of
`r`-isolated points under the `n`-fold product measure is at least `exp (-1) * n`. -/
theorem expectation_isolatedCount_ge {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] [Nontrivial M] {μ : Measure M} [IsProbabilityMeasure μ]
    {d C₀ D : ℝ} (hd : 0 < d) (hreg : IsDiamAhlforsRegularWith μ d C₀ D) {n : ℕ} (hn : 2 ≤ n)
    (hrd : ENNReal.ofReal ((1 / (D * (n : ℝ))) ^ (1 / d)) ≤ Metric.ediam (Set.univ : Set M)) :
    Real.exp (-1) * (n : ℝ) ≤
      ∫ pts, isolatedCount ((1 / (D * (n : ℝ))) ^ (1 / d)) pts
        ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  have : SecondCountableTopology M :=
    hreg.secondCountableTopology (hreg.isBounded_of_isProbabilityMeasure hd)
  set r : ℝ := (1 / (D * (n : ℝ))) ^ (1 / d)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos
    (div_pos one_pos (mul_pos hreg.D_pos (Nat.cast_pos.mpr (by omega)))) (1 / d)
  have hball_compl_ge : ∀ p : M, ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤ μ (Metric.ball p r)ᶜ := by
    intro p
    have hup := (hreg.measureReal_ball_le p hr_pos hrd).trans_eq
      (mul_scale_rpow_eq hd hreg.D_pos (by omega))
    have hcompl : 1 - 1 / (n : ℝ) ≤ μ.real (Metric.ball p r)ᶜ := by
      rw [probReal_compl_eq_one_sub Metric.isOpen_ball.measurableSet]; linarith
    exact (ENNReal.ofReal_le_ofReal hcompl).trans_eq
      (ofReal_measureReal (h := measure_ne_top μ _))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1_nn : 0 ≤ 1 - 1 / ((m + 1 : ℕ) : ℝ) := sub_nonneg.mpr <|
    div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ m + 1 by omega)) (by positivity)
  let π : Measure (Fin (m + 1) → M) := Measure.pi fun _ ↦ μ
  have hcoord : ∀ i : Fin (m + 1),
      (1 - 1 / ((m + 1 : ℕ) : ℝ)) ^ m ≤ ∫ pts, isolatedIndicator r i pts ∂π := by
    intro i
    rw [isolatedIndicator_eq_indicator, integral_indicator_one (measurableSet_isolatedEvent r i)]
    let f := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ M) i
    let S : Set (M × (Fin m → M)) := {q | ∀ j : Fin m, r ≤ dist q.1 (q.2 j)}
    have hS_meas : MeasurableSet S := by
      rw [show S = ⋂ j : Fin m, {q : M × (Fin m → M) | r ≤ dist q.1 (q.2 j)} by ext q; simp [S]]
      exact MeasurableSet.iInter fun _ ↦
        (isClosed_le continuous_const (by fun_prop)).measurableSet
    have hpre : f ⁻¹' S = isolatedEvent r i := by
      ext pts
      simp only [Set.mem_preimage, S, isolatedEvent, Set.mem_ofPred_eq, f,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
      exact ⟨fun h j hj ↦ let ⟨k, hk⟩ := Fin.exists_succAbove_eq hj; hk ▸ h k,
        fun h j ↦ h (i.succAbove j) (Fin.succAbove_ne i j)⟩
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) i
    have henn : ENNReal.ofReal ((1 - 1 / ((m + 1 : ℕ) : ℝ)) ^ m) ≤ π (isolatedEvent r i) := by
      rw [← hpre, hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.prod_apply hS_meas,
        show ENNReal.ofReal ((1 - 1 / ((m + 1 : ℕ) : ℝ)) ^ m) =
          ∫⁻ _p : M, (ENNReal.ofReal (1 - 1 / ((m + 1 : ℕ) : ℝ))) ^ m ∂μ by
          rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_pow hm1_nn]]
      refine lintegral_mono fun p ↦ ?_
      rw [show Prod.mk p ⁻¹' S = Set.univ.pi (fun _ : Fin m ↦ (Metric.ball p r)ᶜ) by
        ext rest; simp [S, Metric.mem_ball, dist_comm], Measure.pi_pi]
      simpa using pow_le_pow_left' (hball_compl_ge p) m
    exact (ENNReal.toReal_ofReal (pow_nonneg hm1_nn m)).symm.trans_le
      (ENNReal.toReal_mono (measure_ne_top π _) henn)
  have hint : ∀ i : Fin (m + 1), Integrable (isolatedIndicator r i) π := fun i ↦ by
    rw [isolatedIndicator_eq_indicator]
    exact (integrable_const 1).indicator (measurableSet_isolatedEvent r i)
  have hexp_le : Real.exp (-1) ≤ (1 - 1 / ((m + 1 : ℕ) : ℝ)) ^ m := by
    simpa using exp_neg_one_le_one_sub_inv_pow hn
  calc
    Real.exp (-1) * ((m + 1 : ℕ) : ℝ) = ∑ _i : Fin (m + 1), Real.exp (-1) := by simp [mul_comm]
    _ ≤ ∑ i : Fin (m + 1), ∫ pts, isolatedIndicator r i pts ∂π :=
        Finset.sum_le_sum fun i _ ↦ hexp_le.trans (hcoord i)
    _ = ∫ pts, isolatedCount r pts ∂π := (integral_finsetSum Finset.univ fun i _ ↦ hint i).symm

end ExpectationLowerBound

/-! ### 3. Bad Ball-Cluster Event and Typical Bounded Differences -/

section BadClusterAndTypicalLipschitz

/-- Bad cluster event consisting of configurations `pts : Fin n → M` for which some sample point
`pts i` has strictly more than `(log n) ^ 2` other sample points in its open `r`-ball. -/
def badBallClusterSet {M : Type*} [PseudoMetricSpace M] (n : ℕ) (r : ℝ) : Set (Fin n → M) :=
  {pts | ∃ i : Fin n, (Real.log (n : ℝ)) ^ 2 <
    {j : Fin n | j ≠ i ∧ dist (pts i) (pts j) < r}.ncard}

/-- Definitional unfolding of `badBallClusterSet`. -/
theorem badBallClusterSet_def {M : Type*} [PseudoMetricSpace M] (n : ℕ) (r : ℝ) :
    badBallClusterSet (M := M) n r =
      {pts | ∃ i : Fin n, (Real.log (n : ℝ)) ^ 2 <
        {j : Fin n | j ≠ i ∧ dist (pts i) (pts j) < r}.ncard} := by
  rfl

/-- Membership characterization for `badBallClusterSet`. -/
@[simp, grind =]
theorem mem_badBallClusterSet_iff {M : Type*} [PseudoMetricSpace M] {n : ℕ} {r : ℝ}
    {pts : Fin n → M} :
    pts ∈ badBallClusterSet n r ↔
      ∃ i : Fin n, (Real.log (n : ℝ)) ^ 2 <
        {j : Fin n | j ≠ i ∧ dist (pts i) (pts j) < r}.ncard := by
  rfl

private lemma ncard_close_eq_card_filter {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (pts : Fin n → M) (i : Fin n) (r : ℝ) :
    {j : Fin n | j ≠ i ∧ dist (pts i) (pts j) < r}.ncard =
      by classical exact ((Finset.univ.erase i).filter fun j ↦ dist (pts i) (pts j) < r).card := by
  classical
  have hset : {j : Fin n | j ≠ i ∧ dist (pts i) (pts j) < r} =
      ↑((Finset.univ.erase i).filter fun j ↦ dist (pts i) (pts j) < r) := by
    ext j; simp [Finset.mem_erase]
  rw [hset, Set.ncard_coe_finset]

/-- Borel measurability of `badBallClusterSet n r` on a second-countable pseudometric space. -/
theorem measurableSet_badBallClusterSet {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [SecondCountableTopology M] (n : ℕ) (r : ℝ) :
    MeasurableSet (badBallClusterSet (M := M) n r) := by
  classical
  rw [show badBallClusterSet (M := M) n r =
      ⋃ i : Fin n, {pts : Fin n → M | (Real.log (n : ℝ)) ^ 2 <
        ∑ j ∈ Finset.univ.erase i, if dist (pts i) (pts j) < r then (1 : ℝ) else 0} by
    ext pts
    simp only [badBallClusterSet, ncard_close_eq_card_filter, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const <|
    Finset.measurable_sum _ fun j _ ↦
      Measurable.ite (measurableSet_lt (measurable_dist_eval i j) measurable_const)
        measurable_const measurable_const

/-- Factorial tail bound on the probability of `badBallClusterSet n r` at scale
`r = (1 / (D * n)) ^ (1 / d)`: under `ENNReal.ofReal r ≤ Metric.ediam (Set.univ : Set M)`,
`(Measure.pi fun _ : Fin n ↦ μ).real (badBallClusterSet n r) ≤
  (n : ℝ) / ((Nat.floor ((Real.log (n : ℝ)) ^ 2) + 1).factorial : ℝ)`. -/
theorem measureReal_badBallClusterSet_le {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] [Nontrivial M] {μ : Measure M} [IsProbabilityMeasure μ]
    {d C₀ D : ℝ} (hd : 0 < d) (hreg : IsDiamAhlforsRegularWith μ d C₀ D) (n : ℕ)
    (hrd : ENNReal.ofReal ((1 / (D * (n : ℝ))) ^ (1 / d)) ≤ Metric.ediam (Set.univ : Set M)) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        (badBallClusterSet n ((1 / (D * (n : ℝ))) ^ (1 / d))) ≤
      (n : ℝ) / ((Nat.floor ((Real.log (n : ℝ)) ^ 2) + 1).factorial : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos_nat
  · have hemp : ∀ t : ℝ, badBallClusterSet (M := M) 0 t = ∅ := fun t ↦ by
      ext pts; simp [badBallClusterSet]
    simp [hemp]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : SecondCountableTopology M :=
    hreg.secondCountableTopology (hreg.isBounded_of_isProbabilityMeasure hd)
  set r : ℝ := (1 / (D * ((m + 1 : ℕ) : ℝ))) ^ (1 / d)
  set k : ℕ := Nat.floor ((Real.log ((m + 1 : ℕ) : ℝ)) ^ 2) + 1
  have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < r :=
    Real.rpow_pos_of_pos (div_pos one_pos (mul_pos hreg.D_pos hn_pos)) (1 / d)
  have hball_le : ∀ p : M,
      μ (Metric.ball p r) ≤ ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) := fun p ↦
    (hreg.measure_ball_le p hr_pos hrd).trans_eq
      (congrArg ENNReal.ofReal (mul_scale_rpow_eq hd hreg.D_pos (by omega)))
  let π : Measure (Fin (m + 1) → M) := Measure.pi fun _ ↦ μ
  let B : Fin (m + 1) → Set (Fin (m + 1) → M) := fun i ↦
    {pts | (Real.log ((m + 1 : ℕ) : ℝ)) ^ 2 <
      ((Finset.univ.erase i).filter fun j ↦ dist (pts i) (pts j) < r).card}
  have hB_le : ∀ i : Fin (m + 1), π.real (B i) ≤ 1 / (k.factorial : ℝ) := by
    intro i
    let f := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ M) i
    let U : Finset (Fin m) → Set (M × (Fin m → M)) := fun S ↦
      {q | ∀ j ∈ S, q.2 j ∈ Metric.ball q.1 r}
    have hU_meas : ∀ S : Finset (Fin m), MeasurableSet (U S) := fun S ↦ by
      rw [show U S = ⋂ j ∈ S, {q : M × (Fin m → M) | dist (q.2 j) q.1 < r} by
        ext q; simp [U, Metric.mem_ball]]
      exact MeasurableSet.biInter S.countable_toSet fun _ _ ↦
        (isOpen_lt (by fun_prop) continuous_const).measurableSet
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) i
    have hU_prob : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        π.real (f ⁻¹' U S) ≤ (1 / ((m + 1 : ℕ) : ℝ)) ^ k := by
      intro S hS
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hslice : ∀ p : M, Prod.mk p ⁻¹' U S =
          Set.univ.pi (fun j : Fin m ↦ if j ∈ S then Metric.ball p r else Set.univ) := by
        intro p; ext rest
        simp only [Set.mem_preimage, U, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
        exact ⟨fun h j ↦ by split_ifs with hj; exacts [h j hj, trivial],
          fun h j hj ↦ by simpa [hj] using h j⟩
      have henn : π (f ⁻¹' U S) ≤ ENNReal.ofReal ((1 / ((m + 1 : ℕ) : ℝ)) ^ k) := by
        rw [hmp.measure_preimage (hU_meas S).nullMeasurableSet, Measure.prod_apply (hU_meas S),
          show ENNReal.ofReal ((1 / ((m + 1 : ℕ) : ℝ)) ^ k) =
            ∫⁻ _p : M, (ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ))) ^ k ∂μ by
            rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_pow (by positivity)]]
        refine lintegral_mono fun p ↦ ?_
        rw [hslice p, Measure.pi_pi, show
          (∏ j : Fin m, μ (if j ∈ S then Metric.ball p r else Set.univ)) =
            (μ (Metric.ball p r)) ^ k by
          calc
            (∏ j : Fin m, μ (if j ∈ S then Metric.ball p r else Set.univ))
                = ∏ j : Fin m, if j ∈ S then μ (Metric.ball p r) else 1 :=
                  Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp
            _ = (μ (Metric.ball p r)) ^ k := by
                  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hScard]]
        exact pow_le_pow_left' (hball_le p) k
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hB_sub : B i ⊆ ⋃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, f ⁻¹' U S := by
      intro pts hpts
      simp only [B, Set.mem_ofPred_eq] at hpts
      let T : Finset (Fin m) :=
        Finset.univ.filter fun j : Fin m ↦ dist (pts i) (pts (i.succAbove j)) < r
      have hcard_eq :
          ((Finset.univ.erase i).filter fun j ↦ dist (pts i) (pts j) < r).card = T.card := by
        symm
        refine Finset.card_bij (fun j _ ↦ i.succAbove j)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Fin.succAbove_ne i j,
            Finset.mem_univ _⟩, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ heq ↦ Fin.succAbove_right_injective heq) fun j' hj' ↦ ?_
        rcases Finset.mem_filter.mp hj' with ⟨hj'_er, hj'_lt⟩
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj'_er)
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj'_lt⟩, rfl⟩
      rw [hcard_eq] at hpts
      obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq
        (Nat.succ_le_of_lt ((Nat.floor_lt (sq_nonneg _)).mpr hpts))
      refine Set.mem_iUnion₂.mpr
        ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
      simp only [Set.mem_preimage, U, Set.mem_ofPred_eq, f, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Metric.mem_ball, dist_comm]
      exact fun j hj ↦ (Finset.mem_filter.mp (hST hj)).2
    have hchoose_real :
        (m.choose k : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) ^ k ≤ 1 / (k.factorial : ℝ) := by
      have hchoose_nat : m.choose k * k.factorial ≤ (m + 1) ^ k :=
        (Nat.mul_comm _ _).trans_le <|
          (Nat.descFactorial_eq_factorial_mul_choose m k).symm.trans_le
            ((Nat.descFactorial_le_pow m k).trans (Nat.pow_le_pow_left (Nat.le_succ m) k))
      have hcast : (m.choose k : ℝ) * (k.factorial : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ k := by
        exact_mod_cast hchoose_nat
      rw [one_div_pow, mul_one_div,
        div_le_div_iff₀ (pow_pos hn_pos k) (Nat.cast_pos.mpr (Nat.factorial_pos k))]
      linarith
    exact (measureReal_mono hB_sub (measure_ne_top π _)).trans <|
      (measureReal_biUnion_finset_le _ _).trans <| (Finset.sum_le_sum hU_prob).trans <|
        (by simp [Finset.card_powersetCard] : _ =
          (m.choose k : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) ^ k).trans_le hchoose_real
  rw [show badBallClusterSet (M := M) (m + 1) r = ⋃ i : Fin (m + 1), B i by
    ext pts; simp [badBallClusterSet, ncard_close_eq_card_filter, B]]
  exact (measureReal_iUnion_fintype_le B).trans <|
    (Finset.sum_le_sum fun i _ ↦ hB_le i).trans_eq (by simp [div_eq_mul_inv])

private lemma isolatedCount_sub_le_one_add_kissing {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {d C₀ D : ℝ}
    (hreg : IsDiamAhlforsRegularWith μ d C₀ D) {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hrd : ENNReal.ofReal (3 / 2 * r) ≤ Metric.ediam (Set.univ : Set M))
    (k : Fin n) (x y : Fin n → M) (hxy : ∀ j : Fin n, j ≠ k → x j = y j) :
    isolatedCount r x - isolatedCount r y ≤ 1 + (D / C₀) * 3 ^ d := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n), S = (Finset.univ.erase k).filter
      fun i ↦ isolatedIndicator r i x = 1 ∧ isolatedIndicator r i y = 0 := ⟨_, rfl⟩
  have hS_sub : S ⊆ Finset.univ.erase k := hS ▸ Finset.filter_subset _ _
  have hmem_S : ∀ {i : Fin n},
      i ∈ S ↔ i ∈ Finset.univ.erase k ∧ isolatedIndicator r i x = 1 ∧
        isolatedIndicator r i y = 0 := fun {i} ↦ by rw [hS, Finset.mem_filter]
  have hterm_k : isolatedIndicator r k x - isolatedIndicator r k y ≤ 1 := by
    linarith [(isolatedIndicator_bounds r k x).2, (isolatedIndicator_bounds r k y).1]
  have hsum_le : ∑ i ∈ Finset.univ.erase k,
      (isolatedIndicator r i x - isolatedIndicator r i y) ≤ (S.card : ℝ) := by
    refine (Finset.sum_le_sum (g := fun i ↦ if i ∈ S then (1 : ℝ) else 0)
      fun i hi ↦ ?_).trans_eq ?_
    · rcases isolatedIndicator_eq_one_or_zero r i x with hx1 | hx0 <;>
        rcases isolatedIndicator_eq_one_or_zero r i y with hy1 | hy0
      · rw [hx1, hy1, sub_self]; split_ifs <;> norm_num
      · rw [hx1, hy0, ite_eq_left_iff.mpr fun hnot ↦ absurd (hmem_S.mpr ⟨hi, hx1, hy0⟩) hnot]
        norm_num
      · rw [hx0, hy1]; split_ifs <;> norm_num
      · rw [hx0, hy0, sub_self]; split_ifs <;> norm_num
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS_sub]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hS_close : ∀ i ∈ S, dist (x i) (y k) < r := by
    intro i hiS
    rcases hmem_S.mp hiS with ⟨hi_er, hx1, hy0⟩
    obtain ⟨j, hji, hj_lt⟩ := isolatedIndicator_eq_zero_iff.mp hy0
    have hyi : y i = x i := (hxy i (Finset.ne_of_mem_erase hi_er)).symm
    by_cases hjk : j = k
    · rwa [hjk, hyi] at hj_lt
    · rw [hyi, (hxy j hjk).symm] at hj_lt
      exact absurd (dist_ge_of_isolatedIndicator_eq_one hx1 hji) (not_le.mpr hj_lt)
  have hdisj : (S : Set (Fin n)).PairwiseDisjoint (fun i ↦ Metric.ball (x i) (r / 2)) :=
    fun i hi _ _ hij ↦ Metric.ball_disjoint_ball <| by
      have hsep := dist_ge_of_isolatedIndicator_eq_one (hmem_S.mp hi).2.1 hij.symm
      linarith
  have hsub : ∀ i ∈ S, Metric.ball (x i) (r / 2) ⊆ Metric.ball (y k) (3 / 2 * r) := by
    intro i hi z hz
    rw [Metric.mem_ball] at hz ⊢
    linarith [hS_close i hi, dist_triangle z (x i) (y k)]
  have hcard := hreg.card_le_of_pairwiseDisjoint_ball_subset_ball S x (half_pos hr)
    (by positivity) ((ENNReal.ofReal_le_ofReal (by linarith)).trans hrd) hrd hdisj hsub
  rw [show (3 / 2 * r) / (r / 2) = 3 by field_simp [hr.ne']] at hcard
  have hsplit : isolatedCount r x - isolatedCount r y =
      (isolatedIndicator r k x - isolatedIndicator r k y) +
        ∑ i ∈ Finset.univ.erase k, (isolatedIndicator r i x - isolatedIndicator r i y) := by
    rw [isolatedCount_def, isolatedCount_def, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  exact hsplit.trans_le (add_le_add hterm_k (hsum_le.trans hcard))

/-- Typical bounded differences for `isolatedCount r`: under `IsDiamAhlforsRegularWith μ d C₀ D`,
`0 < r`, `ENNReal.ofReal (3 / 2 * r) ≤ Metric.ediam (Set.univ : Set M)`, and
`1 + (D / C₀) * 3 ^ d ≤ (Real.log (n : ℝ)) ^ 2`, `isolatedCount r` satisfies
`HasTypicalBoundedDifferences` on `(badBallClusterSet n r)ᶜ` with typical step bound
`(log n) ^ 2` and worst-case step bound `n`. -/
theorem hasTypicalBoundedDifferences_isolatedCount {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {d C₀ D : ℝ}
    (hreg : IsDiamAhlforsRegularWith μ d C₀ D) {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hrd : ENNReal.ofReal (3 / 2 * r) ≤ Metric.ediam (Set.univ : Set M))
    (hlog : 1 + (D / C₀) * 3 ^ d ≤ (Real.log (n : ℝ)) ^ 2) :
    HasTypicalBoundedDifferences (isolatedCount (M := M) (n := n) r)
      (badBallClusterSet n r)ᶜ (fun _ ↦ (Real.log (n : ℝ)) ^ 2) (fun _ ↦ (n : ℝ)) := by
  rw [hasTypicalBoundedDifferences_iff]
  intro k x y hxy
  refine ⟨fun _ ↦ (abs_sub_le_iff.mpr
    ⟨isolatedCount_sub_le_one_add_kissing hreg hr hrd k x y hxy,
     isolatedCount_sub_le_one_add_kissing hreg hr hrd k y x fun j hj ↦ (hxy j hj).symm⟩).trans
    hlog,
    fun _ ↦ abs_sub_le_iff.mpr
      ⟨by linarith [(isolatedCount_bounds r x).2, (isolatedCount_bounds r y).1],
       by linarith [(isolatedCount_bounds r y).2, (isolatedCount_bounds r x).1]⟩⟩

end BadClusterAndTypicalLipschitz

/-! ### 4. Warnke Concentration, Borel–Cantelli, and Optimal Tour Lower Bound -/

section ConcentrationAndMainTheorem

private lemma three_pow_le_factorial : ∀ m k : ℕ, m + 2 ≤ k → 3 ^ m ≤ k.factorial
  | 0, k, _ => Nat.factorial_pos k
  | m + 1, k, hmk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact Nat.pow_succ'.trans_le <| (Nat.mul_le_mul (by omega)
        (three_pow_le_factorial m k' (by omega))).trans_eq (Nat.factorial_succ k').symm

private lemma pow_six_le_log_sq_factorial {n : ℕ} (hn_pos : 0 < n)
    (hlog7 : 7 ≤ Real.log (n : ℝ)) :
    (n : ℝ) ^ 6 ≤ ((Nat.floor ((Real.log (n : ℝ)) ^ 2) + 1).factorial : ℝ) := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set L : ℝ := Real.log (n : ℝ)
  set m : ℕ := Nat.ceil (6 * L)
  set k : ℕ := Nat.floor (L ^ 2) + 1
  have hm_lt : (m : ℝ) < 6 * L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk_gt : L ^ 2 < (k : ℝ) := by dsimp [k]; push_cast; exact Nat.lt_floor_add_one (L ^ 2)
  have hm2_le_k : m + 2 ≤ k := (Nat.cast_lt.mp (by push_cast; nlinarith :
    ((m + 2 : ℕ) : ℝ) < (k : ℝ))).le
  have hexpL : Real.exp L = (n : ℝ) := Real.exp_log hn_real
  calc
    (n : ℝ) ^ 6 = (Real.exp L) ^ 6 := by rw [hexpL]
    _ = Real.exp (6 * L) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp (m : ℝ) := Real.exp_le_exp.mpr (Nat.le_ceil (6 * L))
    _ = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (3 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_nonneg 1) (by linarith [Real.exp_one_lt_d9]) m
    _ ≤ (k.factorial : ℝ) := by exact_mod_cast three_pow_le_factorial m k hm2_le_k

private lemma log_sq_le_self_of_log_ge_six {n : ℕ} (hn_pos : 0 < n)
    (hlog6 : 6 ≤ Real.log (n : ℝ)) : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
  have hpow3 := Real.pow_div_factorial_le_exp (Real.log (n : ℝ)) (by linarith) 3
  rw [Real.exp_log (Nat.cast_pos.mpr hn_pos), show (Nat.factorial 3 : ℝ) = 6 by norm_num] at hpow3
  exact (by nlinarith : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 / 6).trans hpow3

private lemma warnke_exp_term_le_two_div_sq {n : ℕ} (hn : 2 ≤ n)
    (hcd : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ)) (hlog : 9000000 ≤ Real.log (n : ℝ)) :
    2 * Real.exp (-((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 /
      (2 * ∑ _k : Fin n, ((Real.log (n : ℝ)) ^ 2 +
        (1 / (n : ℝ) ^ 2) * ((n : ℝ) - (Real.log (n : ℝ)) ^ 2)) ^ 2)) ≤
      2 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  set L : ℝ := Real.log (n : ℝ)
  set b : ℝ := L ^ 2 + (1 / (n : ℝ) ^ 2) * ((n : ℝ) - L ^ 2)
  have hb_pos : 0 < b := by
    have : 0 ≤ (n : ℝ) - L ^ 2 := sub_nonneg.mpr hcd
    positivity
  have hb_le : b ≤ 2 * L ^ 2 := by
    have h1n : (1 / (n : ℝ) ^ 2) * ((n : ℝ) - L ^ 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg L]) (by positivity)).trans
        ((by field_simp [hn_pos.ne'] : (1 / (n : ℝ) ^ 2) * (n : ℝ) = 1 / (n : ℝ)).trans_le
          (div_le_one_of_le₀ hn1 hn_pos.le))
    nlinarith
  have hb2_le : b ^ 2 ≤ 4 * L ^ 4 :=
    (pow_le_pow_left₀ hb_pos.le hb_le 2).trans_eq (by ring)
  set D_sum : ℝ := 2 * ∑ _k : Fin n, b ^ 2
  have hD_pos : 0 < D_sum := by
    have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb_pos
    dsimp [D_sum]; rw [show ∑ _k : Fin n, b ^ 2 = (n : ℝ) * b ^ 2 by simp]; positivity
  have hD_le : D_sum ≤ 8 * (n : ℝ) * L ^ 4 := by
    calc
      D_sum = 2 * ((n : ℝ) * b ^ 2) := by dsimp [D_sum]; simp
      _ ≤ 2 * ((n : ℝ) * (4 * L ^ 4)) := by gcongr
      _ = 8 * (n : ℝ) * L ^ 4 := by ring
  have ht2 : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (2 : ℕ) = (n : ℝ) * Real.exp (L / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
      show (2 / 3 : ℝ) * (2 : ℕ) = 4 / 3 by norm_num, Real.rpow_def_of_pos hn_pos,
      show L * (4 / 3 : ℝ) = L + L / 3 by ring, Real.exp_add, Real.exp_log hn_pos]
  have hexp_L3 : 16 * L ^ 5 ≤ Real.exp (L / 3) := by
    have h6 := Real.pow_div_factorial_le_exp (L / 3) (by linarith) 6
    rw [show (Nat.factorial 6 : ℝ) = 720 by norm_num,
      show (L / 3) ^ 6 / 720 = L ^ 6 / 524880 by ring] at h6
    have hL5_nn : 0 ≤ L ^ 5 := by positivity
    exact (by nlinarith : 16 * L ^ 5 ≤ L ^ 6 / 524880).trans h6
  have hu_ge : 2 * L ≤ ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 / D_sum := by
    rw [ht2, le_div_iff₀ hD_pos]
    calc
      2 * L * D_sum ≤ 2 * L * (8 * (n : ℝ) * L ^ 4) := by gcongr
      _ = (n : ℝ) * (16 * L ^ 5) := by ring
      _ ≤ (n : ℝ) * Real.exp (L / 3) := mul_le_mul_of_nonneg_left hexp_L3 hn_pos.le
  have hexp_le : Real.exp (-((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 / D_sum) ≤ 1 / (n : ℝ) ^ 2 := by
    rw [neg_div]
    refine (Real.exp_le_exp.mpr (neg_le_neg hu_ge)).trans_eq ?_
    rw [Real.exp_neg, show (2 : ℝ) * L = (2 : ℕ) * L by norm_num, Real.exp_nat_mul,
      Real.exp_log hn_pos, one_div]
  exact (mul_le_mul_of_nonneg_left hexp_le zero_le_two).trans_eq (by ring)

private lemma isolatedCount_lower_tail_le {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] [Nontrivial M]
    {μ : Measure M} [IsProbabilityMeasure μ] {d C₀ D : ℝ} (hd : 0 < d)
    (hreg : IsDiamAhlforsRegularWith μ d C₀ D)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : ℕ → Ω → M} (hx_meas : ∀ k, Measurable (x k))
    (hx_indep : ProbabilityTheory.iIndepFun x P) (hx_law : ∀ k, Measure.map (x k) P = μ)
    {n : ℕ} (hn_33 : 33 ^ 3 ≤ n) (hlog_big : 9000000 ≤ Real.log (n : ℝ))
    (hkiss : 1 + (D / C₀) * 3 ^ d ≤ (Real.log (n : ℝ)) ^ 2)
    (h3r2_ediam : ENNReal.ofReal (3 / 2 * ((1 / (D * (n : ℝ))) ^ (1 / d))) ≤
      Metric.ediam (Set.univ : Set M)) :
    P.real {ω : Ω | isolatedCount ((1 / (D * (n : ℝ))) ^ (1 / d))
        (fun i : Fin n ↦ x i.1 ω) < (n : ℝ) / 3} ≤ 3 * ((n : ℝ) ^ 2)⁻¹ := by
  have : SecondCountableTopology M :=
    hreg.secondCountableTopology (hreg.isBounded_of_isProbabilityMeasure hd)
  have hn2 : 2 ≤ n := by omega
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  set r : ℝ := (1 / (D * (n : ℝ))) ^ (1 / d)
  have hr_pos : 0 < r :=
    Real.rpow_pos_of_pos (div_pos one_pos (mul_pos hreg.D_pos hn_pos)) (1 / d)
  have hr_ediam : ENNReal.ofReal r ≤ Metric.ediam (Set.univ : Set M) :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans h3r2_ediam
  have hcd : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) :=
    log_sq_le_self_of_log_ge_six hn_pos_nat (by linarith)
  let Xn : ∀ _ : Fin n, Ω → M := fun i ↦ x i.1
  have hXn_meas : ∀ i : Fin n, Measurable (Xn i) := fun i ↦ hx_meas i.1
  have hXn_indep : ProbabilityTheory.iIndepFun Xn P := hx_indep.precomp Fin.val_injective
  let Φ : Ω → (Fin n → M) := fun ω i ↦ Xn i ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr hXn_meas
  have hΦ_map : Measure.map Φ P = Measure.pi (fun _ : Fin n ↦ μ) := by
    simpa [show (fun i : Fin n ↦ Measure.map (Xn i) P) = fun _ ↦ μ from
      funext fun i ↦ hx_law i.1] using
      hXn_indep.map_fun_eq_pi_map fun i ↦ (hXn_meas i).aemeasurable
  have hf_meas : Measurable (isolatedCount (M := M) (n := n) r) := measurable_isolatedCount r
  have hInt_ge : Real.exp (-1) * (n : ℝ) ≤ ∫ ω', isolatedCount r (Φ ω') ∂P := by
    rw [show ∫ ω', isolatedCount r (Φ ω') ∂P =
        ∫ pts, isolatedCount r pts ∂(Measure.pi fun _ : Fin n ↦ μ) by
      rw [← hΦ_map, integral_map hΦ_meas.aemeasurable hf_meas.aestronglyMeasurable]]
    exact expectation_isolatedCount_ge hd hreg hn2 hr_ediam
  have hexp_gap : 4 / 11 < Real.exp (-1) := by
    rw [Real.exp_neg]
    have hinv := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 11 / 4) (Real.exp_pos 1)).mpr
      (by linarith [Real.exp_one_lt_d9])
    norm_num at hinv; exact hinv
  have hn23_le : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (Real.exp (-1) - 1 / 3) * (n : ℝ) := by
    have h33_le_n13 : (33 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num :
        (33 : ℝ) = ((33 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ)).trans_le
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn_33) (by positivity))
    have hprod : 33 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_right h33_le_n13 (by positivity)).trans_eq
        (by rw [← Real.rpow_add hn_pos]; norm_num)
    exact (by linarith : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (1 / 33) * (n : ℝ)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le)
  have hA_sub : {ω | isolatedCount r (Φ ω) < (n : ℝ) / 3} ⊆
      {ω | isolatedCount r (Φ ω) ≤
        (∫ ω', isolatedCount r (Φ ω') ∂P) - (n : ℝ) ^ (2 / 3 : ℝ)} := by
    intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢; linarith
  have hγ_mem : ∀ _ : Fin n, (1 / (n : ℝ) ^ 2) ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ by
    have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by nlinarith)⟩
  have hwarnke := warnke_typical_bounded_differences_lower hXn_meas hXn_indep
    (measurableSet_badBallClusterSet n r).compl hf_meas (fun _ : Fin n ↦ hcd)
    (hasTypicalBoundedDifferences_isolatedCount hreg hr_pos h3r2_ediam hkiss) hγ_mem
    (Real.rpow_nonneg hn_pos.le (2 / 3 : ℝ))
  have hbad_term : P.real {ω | Φ ω ∉ (badBallClusterSet n r)ᶜ} *
      ∑ _k : Fin n, (1 / (n : ℝ) ^ 2)⁻¹ ≤ 1 / (n : ℝ) ^ 2 := by
    rw [show {ω | Φ ω ∉ (badBallClusterSet n r)ᶜ} = Φ ⁻¹' badBallClusterSet n r by ext ω; simp,
      ← map_measureReal_apply hΦ_meas (measurableSet_badBallClusterSet n r), hΦ_map,
      show ∑ _k : Fin n, (1 / (n : ℝ) ^ 2)⁻¹ = (n : ℝ) ^ 3 by
        simp only [one_div, inv_inv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring]
    set kn : ℕ := Nat.floor ((Real.log (n : ℝ)) ^ 2) + 1
    have hfac_ge := pow_six_le_log_sq_factorial hn_pos_nat (by linarith)
    have hfac_pos : (0 : ℝ) < (kn.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos kn)
    refine (mul_le_mul_of_nonneg_right (measureReal_badBallClusterSet_le hd hreg n hr_ediam)
      (by positivity)).trans ?_
    rw [show ((n : ℝ) / (kn.factorial : ℝ)) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 / (kn.factorial : ℝ) by
      ring, div_le_div_iff₀ hfac_pos (by positivity)]
    linarith [show (n : ℝ) ^ 4 * (n : ℝ) ^ 2 = (n : ℝ) ^ 6 by ring]
  exact (measureReal_mono hA_sub).trans <|
    (hwarnke.trans (add_le_add (warnke_exp_term_le_two_div_sq hn2 hcd hlog_big)
      hbad_term)).trans_eq (by ring)

private lemma ae_eventually_isolatedCount_ge_div_three {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] [Nontrivial M]
    {μ : Measure M} [IsProbabilityMeasure μ] {d C₀ D : ℝ} (hd : 0 < d)
    (hreg : IsDiamAhlforsRegularWith μ d C₀ D)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : ℕ → Ω → M} (hx_meas : ∀ k, Measurable (x k))
    (hx_indep : ProbabilityTheory.iIndepFun x P) (hx_law : ∀ k, Measure.map (x k) P = μ) :
    ∀ᵐ ω ∂P, ∀ᶠ (n : ℕ) in Filter.atTop,
      (n : ℝ) / 3 ≤
        isolatedCount ((1 / (D * (n : ℝ))) ^ (1 / d)) (fun i : Fin n ↦ x i.1 ω) := by
  have hbd := hreg.isBounded_of_isProbabilityMeasure hd
  have hD_pos : 0 < D := hreg.D_pos
  have hC₀_pos : 0 < C₀ := hreg.C_pos
  let Δ : ℝ := Metric.diam (Set.univ : Set M)
  have hΔ_pos : 0 < Δ := diam_pos_of_nontrivial_of_isBounded hbd
  have hed_eq : ENNReal.ofReal Δ = Metric.ediam (Set.univ : Set M) := by
    dsimp [Δ]; rw [Metric.diam, ENNReal.ofReal_toReal (Metric.isBounded_iff_ediam_ne_top.mp hbd)]
  let A : ℕ → Set Ω := fun n ↦
    {ω : Ω | isolatedCount ((1 / (D * (n : ℝ))) ^ (1 / d))
      (fun i : Fin n ↦ x i.1 ω) < (n : ℝ) / 3}
  let L₀ : ℝ := max 9000000 (Real.sqrt (1 + (D / C₀) * 3 ^ d))
  let B_diam : ℝ := 1 / (D * (2 / 3 * Δ) ^ d)
  let N₀ : ℕ := max (33 ^ 3) (max (Nat.ceil (Real.exp L₀)) (Nat.ceil B_diam))
  have htail : ∀ n : ℕ, N₀ ≤ n → P.real (A n) ≤ 3 * ((n : ℝ) ^ 2)⁻¹ := by
    intro n hnN₀
    have hn_33 : 33 ^ 3 ≤ n := (le_max_left _ _).trans hnN₀
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_exp : Real.exp L₀ ≤ (n : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (((le_max_left _ _).trans (le_max_right _ _)).trans hnN₀))
    have hn_bdiam : B_diam ≤ (n : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (((le_max_right _ _).trans (le_max_right _ _)).trans hnN₀))
    have hL₀_le_log : L₀ ≤ Real.log (n : ℝ) :=
      (Real.log_exp L₀).symm.trans_le (Real.log_le_log (Real.exp_pos L₀) hn_exp)
    have hkiss : 1 + (D / C₀) * 3 ^ d ≤ (Real.log (n : ℝ)) ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hL₀_le_log) 2)
    have h3r2_le_Δ : 3 / 2 * ((1 / (D * (n : ℝ))) ^ (1 / d)) ≤ Δ := by
      have hδ_pos : 0 < 2 / 3 * Δ := by positivity
      have hδd_pos : 0 < (2 / 3 * Δ) ^ d := Real.rpow_pos_of_pos hδ_pos d
      have hinv_le : 1 / (D * (n : ℝ)) ≤ (2 / 3 * Δ) ^ d := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hn_bdiam (mul_pos hD_pos hδd_pos).le
        have h1 : D * (2 / 3 * Δ) ^ d * B_diam = 1 := by
          dsimp [B_diam]; field_simp [hD_pos.ne', hδd_pos.ne']
        linarith
      have hr_le := (Real.rpow_le_rpow (by positivity) hinv_le (by positivity)).trans_eq
        (by rw [← Real.rpow_mul hδ_pos.le, mul_one_div_cancel hd.ne', Real.rpow_one] :
          ((2 / 3 * Δ) ^ d) ^ (1 / d) = 2 / 3 * Δ)
      linarith
    exact isolatedCount_lower_tail_le hd hreg hx_meas hx_indep hx_law hn_33
      ((le_max_left _ _).trans hL₀_le_log) hkiss (hed_eq ▸ ENNReal.ofReal_le_ofReal h3r2_le_Δ)
  have hsum_A : Summable (fun n : ℕ ↦ P.real (A n)) := by
    rw [← summable_nat_add_iff N₀]
    exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ htail (k + N₀) (Nat.le_add_left N₀ k))
      (((summable_nat_add_iff N₀).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left 3)
  have hae : ∀ᵐ ω ∂P, ω ∉ Filter.limsup A Filter.atTop := by
    rw [ae_iff]
    simpa using ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hsum_A
  filter_upwards [hae] with ω hω
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
  simp only [iInf_eq_iInter, iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, not_forall,
    not_exists] at hω
  obtain ⟨N, hN⟩ := hω
  exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ not_lt.mp (hN n hn)⟩

/-- **Almost-sure optimal TSP tour lower bound on `d`-Ahlfors regular metric spaces.**
If `(x k)` is an i.i.d. sequence drawn from an open-ball `d`-Ahlfors regular Borel probability
measure `μ` (`0 < d`) on a nontrivial metric space `M`, then there exists `C > 0` such that almost
surely, for all sufficiently large `n`, the optimal tour length
`ProbabilityTheory.euclideanTourLength` through `x 0 ω, ..., x (n - 1) ω` is at least
`C * n ^ (1 - 1 / d)`. -/
theorem theorem1_optimal_tour_lower_bound {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] [Nontrivial M]
    {μ : Measure M} [IsProbabilityMeasure μ] {d : ℝ} (hd : 0 < d)
    (hμ : IsDiamAhlforsRegular μ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : ℕ → Ω → M} (hx_meas : ∀ k, Measurable (x k))
    (hx_indep : ProbabilityTheory.iIndepFun x P)
    (hx_law : ∀ k, Measure.map (x k) P = μ) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ (n : ℕ) in Filter.atTop,
      C * (n : ℝ) ^ (1 - 1 / d) ≤
        ProbabilityTheory.euclideanTourLength (fun i : Fin n ↦ x i.1 ω) := by
  rw [isDiamAhlforsRegular_iff] at hμ
  obtain ⟨C₀, D, hreg⟩ := hμ
  have hD_pos : 0 < D := hreg.D_pos
  let C : ℝ := (1 / 3) * (1 / D) ^ (1 / d)
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [ae_eventually_isolatedCount_ge_div_three hd hreg hx_meas hx_indep hx_law]
    with ω hω
  filter_upwards [hω, Filter.eventually_ge_atTop (2 : ℕ)] with n hn_iso hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set r : ℝ := (1 / (D * (n : ℝ))) ^ (1 / d)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) (1 / d)
  have hscale : C * (n : ℝ) ^ (1 - 1 / d) = r * ((n : ℝ) / 3) := by
    have hr_split : r = (1 / D) ^ (1 / d) * (n : ℝ) ^ (-(1 / d)) := by
      dsimp [r]
      rw [show 1 / (D * (n : ℝ)) = (1 / D) * (n : ℝ)⁻¹ by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
    have hn_pow : (n : ℝ) ^ (-(1 / d)) * (n : ℝ) = (n : ℝ) ^ (1 - 1 / d) := by
      calc
        (n : ℝ) ^ (-(1 / d)) * (n : ℝ) = (n : ℝ) ^ (-(1 / d)) * (n : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 - 1 / d) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc
      C * (n : ℝ) ^ (1 - 1 / d)
          = (1 / 3) * (1 / D) ^ (1 / d) * ((n : ℝ) ^ (-(1 / d)) * (n : ℝ)) := by
            dsimp [C]; rw [hn_pow]
      _ = r * ((n : ℝ) / 3) := by rw [hr_split]; ring
  exact hscale.trans_le <| (mul_le_mul_of_nonneg_left hn_iso hr_pos.le).trans
    (euclideanTourLength_ge_mul_isolatedCount hn2 hr_pos.le _)

/-- **Canonical `MeasureTheory.IsAhlforsRegular` form of the almost-sure optimal TSP tour lower
bound.** Under `[MeasureTheory.IsAhlforsRegular d μ]` (`0 < d`) and `[IsProbabilityMeasure μ]`,
nontriviality of `M` holds automatically and the optimal tour length through `n` i.i.d.
`μ`-samples is almost surely eventually at least `C * n ^ (1 - 1 / d)`. -/
theorem theorem1_optimal_tour_lower_bound_ahlfors {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {d : ℝ} (hd : 0 < d)
    [MeasureTheory.IsAhlforsRegular d μ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : ℕ → Ω → M} (hx_meas : ∀ k, Measurable (x k))
    (hx_indep : ProbabilityTheory.iIndepFun x P)
    (hx_law : ∀ k, Measure.map (x k) P = μ) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ (n : ℕ) in Filter.atTop,
      C * (n : ℝ) ^ (1 - 1 / d) ≤
        ProbabilityTheory.euclideanTourLength (fun i : Fin n ↦ x i.1 ω) := by
  have : Nontrivial M := by
    by_contra hnot
    have : Subsingleton M := not_nontrivial_iff_subsingleton.mp hnot
    obtain ⟨p⟩ := nonempty_of_isProbabilityMeasure μ
    let C₂ := MeasureTheory.upperAhlforsRegularConstant d μ
    let K : ℝ := (C₂ : ℝ)
    have hK_pos : 0 < K := NNReal.coe_pos.mpr (MeasureTheory.upperAhlforsRegularConstant_pos d μ)
    let r₀ : ℝ := (1 / (2 * K)) ^ (1 / d)
    have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos (div_pos one_pos (mul_pos two_pos hK_pos)) (1 / d)
    have hball_univ : Metric.closedBall p r₀ = Set.univ := by
      ext q; simp [Subsingleton.elim q p, hr₀.le]
    have hup := MeasureTheory.isUpperAhlforsRegularWith_upperAhlforsRegularConstant d μ
    have hle := hup.measure_closedBall_le p hr₀
    rw [hball_univ, measure_univ] at hle
    have hrpow : r₀ ^ d = 1 / (2 * K) := by
      dsimp [r₀]
      rw [← Real.rpow_mul (div_pos one_pos (mul_pos two_pos hK_pos)).le,
        one_div_mul_cancel hd.ne', Real.rpow_one]
    have hprod : ((C₂ : ℝ≥0∞) * ENNReal.ofReal r₀ ^ d) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hr₀,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      congr 1; change K * r₀ ^ d = 1 / 2; rw [hrpow]; field_simp [hK_pos.ne']
    rw [hprod] at hle
    have h12 : (1 : ℝ) ≤ 1 / 2 := by
      simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    norm_num at h12
  exact theorem1_optimal_tour_lower_bound hd isDiamAhlforsRegular_of_measureTheory
    hx_meas hx_indep hx_law

end ConcentrationAndMainTheorem

end Papers.arxiv_2310_03222

end
