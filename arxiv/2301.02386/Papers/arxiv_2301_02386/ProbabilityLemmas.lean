/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Bui, Zichao Di, "A Stochastic ADMM
   Algorithm for Large-Scale Ptychography with Weighted Difference of Anisotropic and Isotropic
   Total Variation", arXiv:2301.02386 (v1), https://arxiv.org/abs/2301.02386, DOI:
   https://doi.org/10.1088/1361-6420/ad2cfa. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.Convergence
import TauCeti.Probability.Independence.CondExp

/-!
# Mini-Batch Sampling, Martingale L²-Tails, and Last-Visit Delay Estimates

Probability infrastructure supporting the convergence analysis of the stochastic ADMM algorithm for
AITV-regularized blind ptychography (`arXiv:2301.02386v1`,
`main.tex`, Section 2 and Appendix B):

1. **Uniform without-replacement mini-batch laws (`uniformBatchMeasure`)**:
   probability normalization for `b ≤ N`, exact fixed-cardinality support, inclusion probability
   `b / N`, disjoint-subset avoidance probabilities, exact expectation of mini-batch sums, and
   infinite-product realization `isIIDSample_eval_infinitePi_uniformBatchMeasure`.
2. **Sampling recurrence & summability (`Lemma \ref{lemma:sampling}`,
   `Lemma \ref{lemma:sum_converge}`)**:
   almost-sure infinite visitation of every scan index `j : Fin N` when `0 < b ≤ N` (together with
   sharpness at `b = 0`), and almost-sure summability / vanishing from finite expected `L¹` / `L²`
   series (`ae_summable_of_summable_integral_norm`, `ae_tendsto_norm_zero_of_summable_integral_sq`).
3. **Natural mini-batch filtration (`batchFiltration`)**:
   adaptedness, future-independence, and conditional-expectation integration against the marginal
   law.
4. **Square-summable martingale difference tails**:
   almost-sure series convergence in `ℝ` and `EuclideanSpace ℂ (Fin dim)` for `L²`-summable
   martingale differences (`ae_exists_tendsto_sum_range_of_condExp_zero`,
   `ae_exists_tendsto_sum_range_euclidean_of_condExp_zero`).
5. **Last-visit indices and delayed-step tails (`lastVisitSucc`)**:
   monotonic divergence of the most recent batch hit `lastVisitSucc j B t → ∞` a.s. and almost-sure
   vanishing of cumulative delayed-step sums
   `∑ k ∈ Ico (lastVisitSucc j (fun k ↦ batch k ω) t) t, a k ω → 0` under finite expected `L²` sum.

## Main declarations

- `uniformBatchMeasure`, `uniformBatchMeasure_def`, `isProbabilityMeasure_uniformBatchMeasure`,
  `uniformBatchMeasure_mem_eq`, `uniformBatchMeasure_real_mem_eq`,
  `uniformBatchMeasure_real_notMem_eq`, `uniformBatchMeasure_disjoint_eq`,
  `uniformBatchMeasure_disjoint_ne_zero`, `integral_uniformBatchMeasure_sum`,
  `isIIDSample_eval_infinitePi_uniformBatchMeasure`.
- `ae_frequently_mem_miniBatch_of_isIIDSample`,
  `ae_forall_frequently_mem_miniBatch_of_isIIDSample`, `ae_forall_card_eq_of_isIIDSample`,
  `not_frequently_mem_miniBatch_zero`, `ae_summable_of_summable_integral_norm`,
  `ae_tendsto_norm_zero_of_summable_integral_sq`.
- `batchFiltration`, `batchFiltration_apply`, `indep_comap_batch_batchFiltration`,
  `indepFun_batchFiltration_of_ge`, `condExp_batchFiltration_comp_ae_eq_integral`.
- `ae_exists_tendsto_sum_range_of_condExp_zero`,
  `ae_exists_tendsto_sum_range_euclidean_of_condExp_zero`.
- `lastVisitSucc`, `ae_tendsto_lastVisitSucc_atTop`, `ae_tendsto_sum_Ico_lastVisit_zero`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.02386v1`):
- Uniform mini-batch `n^t ⊂ {1, ..., N}` of size `b` (`line 484`):
  `uniformBatchMeasure`, `ae_forall_card_eq_of_isIIDSample`.
- `Lemma \ref{lemma:sum_converge}` (`lines 964–966`): `ae_summable_of_summable_integral_norm`.
- `Lemma \ref{lemma:sampling}` (`lines 967–972`): `ae_frequently_mem_miniBatch_of_isIIDSample`,
  `ae_forall_frequently_mem_miniBatch_of_isIIDSample`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2301_02386

/-! ### Uniform Mini-Batch Laws -/

section UniformMiniBatch

/-- Uniform probability measure on all `b`-element subsets of `Fin N`. Equals `0` when `N < b`. -/
noncomputable def uniformBatchMeasure (N b : ℕ) : Measure (Finset (Fin N)) :=
  Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard b)

/-- Definitional unfolding of `uniformBatchMeasure`. -/
theorem uniformBatchMeasure_def (N b : ℕ) :
    uniformBatchMeasure N b =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard b) :=
  rfl

/-- Singleton mass under `uniformBatchMeasure`. -/
@[simp, grind =]
theorem uniformBatchMeasure_apply_singleton (N b : ℕ) (B : Finset (Fin N)) :
    uniformBatchMeasure N b {B} =
      if B.card = b then ((Nat.choose N b : ℝ≥0∞))⁻¹ else 0 := by
  classical
  simp only [uniformBatchMeasure_def, Measure.uniformOfFinset_apply_singleton,
    Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Measurable-set evaluation of `uniformBatchMeasure` via cardinality filtering. -/
theorem uniformBatchMeasure_apply (N b : ℕ) (s : Set (Finset (Fin N))) :
    uniformBatchMeasure N b s =
      (({B : Finset (Fin N) | B.card = b ∧ B ∈ s}).ncard : ℝ≥0∞) /
        ((Nat.choose N b : ℕ) : ℝ≥0∞) := by
  classical
  rw [uniformBatchMeasure_def, Measure.uniformOfFinset_apply, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  have hset : {B : Finset (Fin N) | B.card = b ∧ B ∈ s} =
      ↑(Finset.filter (fun B ↦ B ∈ s)
        ((Finset.univ : Finset (Fin N)).powersetCard b)) := by
    ext B
    simp [Finset.mem_powersetCard]
  rw [hset, Set.ncard_coe_finset]

/-- For `b ≤ N`, `uniformBatchMeasure N b` has total mass `1`. -/
theorem uniformBatchMeasure_univ_of_le {N b : ℕ} (hb : b ≤ N) :
    uniformBatchMeasure N b Set.univ = 1 := by
  rw [uniformBatchMeasure_apply]
  have hset :
      {B : Finset (Fin N) | B.card = b ∧ B ∈ (Set.univ : Set (Finset (Fin N)))} =
        ↑((Finset.univ : Finset (Fin N)).powersetCard b) := by
    ext B
    simp [Finset.mem_powersetCard]
  have hpos : 0 < Nat.choose N b := Nat.choose_pos hb
  rw [hset, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    ENNReal.div_self (Nat.cast_ne_zero.2 hpos.ne') (ENNReal.natCast_ne_top _)]

/-- For `N < b`, `uniformBatchMeasure N b` vanishes identically. -/
theorem uniformBatchMeasure_of_lt {N b : ℕ} (hb : N < b) :
    uniformBatchMeasure N b = 0 := by
  have hempty : (Finset.univ : Finset (Fin N)).powersetCard b = ∅ := by
    rw [Finset.powersetCard_eq_empty, Finset.card_univ, Fintype.card_fin]
    exact hb
  rw [uniformBatchMeasure_def, hempty, Measure.uniformOfFinset]
  simp

instance isFiniteMeasure_uniformBatchMeasure (N b : ℕ) :
    IsFiniteMeasure (uniformBatchMeasure N b) := by
  refine ⟨?_⟩
  by_cases hb : b ≤ N
  · rw [uniformBatchMeasure_univ_of_le hb]
    exact ENNReal.one_lt_top
  · rw [uniformBatchMeasure_of_lt (Nat.lt_of_not_ge hb)]
    simp

/-- When `b ≤ N`, `uniformBatchMeasure N b` is a probability measure. -/
theorem isProbabilityMeasure_uniformBatchMeasure {N b : ℕ} (hb : b ≤ N) :
    IsProbabilityMeasure (uniformBatchMeasure N b) :=
  ⟨uniformBatchMeasure_univ_of_le hb⟩

/-- Subsets whose cardinality differs from `b` have measure zero under
`uniformBatchMeasure N b`. -/
theorem uniformBatchMeasure_compl_card_eq (N b : ℕ) :
    uniformBatchMeasure N b {B : Finset (Fin N) | B.card = b}ᶜ = 0 := by
  rw [uniformBatchMeasure_apply]
  have hempty :
      {B : Finset (Fin N) |
          B.card = b ∧ B ∈ ({B : Finset (Fin N) | B.card = b}ᶜ : Set _)} = ∅ := by
    ext B
    simp
  rw [hempty, Set.ncard_empty]
  simp

/-- Almost every batch drawn from `uniformBatchMeasure N b` has cardinality `b`. -/
theorem ae_card_eq_uniformBatchMeasure (N b : ℕ) :
    ∀ᵐ B ∂uniformBatchMeasure N b, B.card = b := by
  rw [ae_iff]
  exact uniformBatchMeasure_compl_card_eq N b

/-- Exact extended-real inclusion probability `ℙ(j ∈ B) = b / N` when `b ≤ N`. -/
theorem uniformBatchMeasure_mem_eq {N b : ℕ} (hb : b ≤ N) (j : Fin N) :
    uniformBatchMeasure N b {B : Finset (Fin N) | j ∈ B} = (b : ℝ≥0∞) / (N : ℝ≥0∞) := by
  classical
  have hNpos : 0 < N := Fin.pos j
  cases b with
  | zero =>
      rw [uniformBatchMeasure_apply]
      have hempty :
          {B : Finset (Fin N) |
              B.card = 0 ∧ B ∈ ({B : Finset (Fin N) | j ∈ B} : Set _)} = ∅ := by
        ext B
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hcard
        rw [Finset.card_eq_zero.mp hcard]
        simp
      rw [hempty, Set.ncard_empty]
      simp
  | succ b' =>
      cases N with
      | zero => exact (Nat.not_lt_zero _ hNpos).elim
      | succ N' =>
          have hset :
              {B : Finset (Fin (N' + 1)) |
                  B.card = b' + 1 ∧ B ∈ ({B : Finset (Fin (N' + 1)) | j ∈ B} : Set _)} =
                ↑(((Finset.univ : Finset (Fin (N' + 1))).powersetCard (b' + 1)).filter
                  ({j} ⊆ ·)) := by
            ext B
            simp [Finset.mem_powersetCard]
          have hcard :
              (((Finset.univ : Finset (Fin (N' + 1))).powersetCard (b' + 1)).filter
                ({j} ⊆ ·)).card = Nat.choose N' b' := by
            rw [Finset.card_filter_powersetCard_subset {j} Finset.univ (b' + 1)
              (Finset.subset_univ _) (by simp)]
            simp [Finset.card_univ, Fintype.card_fin]
          rw [uniformBatchMeasure_apply, hset, Set.ncard_coe_finset, hcard]
          have hpos_ch : 0 < Nat.choose (N' + 1) (b' + 1) := Nat.choose_pos hb
          rw [ENNReal.div_eq_div_iff (by simp) (ENNReal.natCast_ne_top _)
            (Nat.cast_ne_zero.2 hpos_ch.ne') (ENNReal.natCast_ne_top _)]
          norm_cast
          nlinarith [Nat.add_one_mul_choose_eq N' b']

/-- For `0 < b ≤ N` and `j : Fin N`, the inclusion event `{B | j ∈ B}` has nonzero measure. -/
theorem uniformBatchMeasure_mem_ne_zero {N b : ℕ} (hb0 : 0 < b) (hbN : b ≤ N) (j : Fin N) :
    uniformBatchMeasure N b {B : Finset (Fin N) | j ∈ B} ≠ 0 := by
  rw [uniformBatchMeasure_mem_eq hbN j]
  exact ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.2 hb0.ne', ENNReal.natCast_ne_top N⟩

/-- Exact real inclusion probability `ℙ.real(j ∈ B) = (b : ℝ) / N` when `b ≤ N`. -/
theorem uniformBatchMeasure_real_mem_eq {N b : ℕ} (hb : b ≤ N) (j : Fin N) :
    (uniformBatchMeasure N b).real {B : Finset (Fin N) | j ∈ B} = (b : ℝ) / (N : ℝ) := by
  rw [measureReal_def, uniformBatchMeasure_mem_eq hb j, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Exact real avoidance probability `ℙ.real(j ∉ B) = 1 - (b : ℝ) / N` when `b ≤ N`. -/
theorem uniformBatchMeasure_real_notMem_eq {N b : ℕ} (hb : b ≤ N) (j : Fin N) :
    (uniformBatchMeasure N b).real {B : Finset (Fin N) | j ∉ B} = 1 - (b : ℝ) / (N : ℝ) := by
  have : IsProbabilityMeasure (uniformBatchMeasure N b) :=
    isProbabilityMeasure_uniformBatchMeasure hb
  have hcompl : {B : Finset (Fin N) | j ∉ B} = {B : Finset (Fin N) | j ∈ B}ᶜ := rfl
  rw [hcompl, measureReal_compl (measurableSet_mem_finset j), probReal_univ,
    uniformBatchMeasure_real_mem_eq hb j]

/-- Exact extended-real disjointness probability `ℙ(Disjoint A B)` under
`uniformBatchMeasure N b`. -/
theorem uniformBatchMeasure_disjoint_eq {N b : ℕ} (A : Finset (Fin N)) :
    uniformBatchMeasure N b {B : Finset (Fin N) | Disjoint A B} =
      ((Nat.choose (N - A.card) b : ℕ) : ℝ≥0∞) / ((Nat.choose N b : ℕ) : ℝ≥0∞) := by
  classical
  have hset :
      {B : Finset (Fin N) | B.card = b ∧ B ∈ ({B : Finset (Fin N) | Disjoint A B} : Set _)} =
        ↑((Finset.univ \ A).powersetCard b) := by
    ext B
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_sdiff,
      Finset.subset_univ, true_and, disjoint_comm]
    exact and_comm
  rw [uniformBatchMeasure_apply, hset, Set.ncard_coe_finset, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]

/-- Whenever `A.card ≤ N - b` and `b ≤ N`, a uniform `b`-batch is disjoint from `A` with
nonzero probability. -/
theorem uniformBatchMeasure_disjoint_ne_zero {N b : ℕ} (hbN : b ≤ N) {A : Finset (Fin N)}
    (hA : A.card ≤ N - b) :
    uniformBatchMeasure N b {B : Finset (Fin N) | Disjoint A B} ≠ 0 := by
  rw [uniformBatchMeasure_disjoint_eq]
  have hbNA : b ≤ N - A.card := by omega
  exact ENNReal.div_ne_zero.mpr
    ⟨Nat.cast_ne_zero.2 (Nat.choose_pos hbNA).ne', ENNReal.natCast_ne_top _⟩

/-- Expectation of `∑ j ∈ B, v j` over a uniform `b`-batch equals `(b / N) • ∑ j, v j`. -/
theorem integral_uniformBatchMeasure_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N b : ℕ} (hb : b ≤ N) (v : Fin N → E) :
    ∫ B, (∑ j ∈ B, v j) ∂uniformBatchMeasure N b = ((b : ℝ) / (N : ℝ)) • ∑ j : Fin N, v j := by
  have hind_eq : ∀ B : Finset (Fin N),
      (∑ j ∈ B, v j) = ∑ j : Fin N, ({B' : Finset (Fin N) | j ∈ B'}.indicator (fun _ ↦ v j) B) :=
    fun B ↦ by
      classical
      have hfilt : (∑ j ∈ Finset.filter (· ∈ B) Finset.univ, v j) = ∑ j ∈ B, v j :=
        Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ B <;> simp [Set.indicator, hj]
  have hfn : (fun B : Finset (Fin N) ↦ ∑ j ∈ B, v j) =
      fun B ↦ ∑ j : Fin N, ({B' : Finset (Fin N) | j ∈ B'}.indicator (fun _ ↦ v j) B) :=
    funext hind_eq
  rw [hfn]
  rw [integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
  have hterm : ∀ j : Fin N,
      ∫ B, ({B' : Finset (Fin N) | j ∈ B'}.indicator (fun _ ↦ v j) B)
          ∂uniformBatchMeasure N b = ((b : ℝ) / (N : ℝ)) • v j := fun j ↦ by
    rw [integral_indicator_const (v j) (measurableSet_mem_finset j),
      uniformBatchMeasure_real_mem_eq hb j]
  simp_rw [hterm, ← Finset.smul_sum]

/-- Canonical infinite-product realization of an i.i.d. sequence of uniform `b`-batches on
`ℕ → Finset (Fin N)` whenever `b ≤ N`. -/
theorem isIIDSample_eval_infinitePi_uniformBatchMeasure {N b : ℕ} (hb : b ≤ N) :
    IsIIDSample (fun (t : ℕ) (ω : ℕ → Finset (Fin N)) ↦ ω t) (uniformBatchMeasure N b)
      (Measure.infinitePi (Function.const ℕ (uniformBatchMeasure N b))) :=
  have := isProbabilityMeasure_uniformBatchMeasure hb
  isIIDSample_eval_infinitePi (uniformBatchMeasure N b)

end UniformMiniBatch

/-! ### Sampling Recurrence and Tonelli Summability -/

section SamplingAndSummability

/-- If `batch` is i.i.d. uniform over `b`-element subsets of `Fin N` with `0 < b ≤ N`, every
`j : Fin N` is sampled infinitely often almost surely. -/
theorem ae_frequently_mem_miniBatch_of_isIIDSample {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N b : ℕ} (hb0 : 0 < b) (hbN : b ≤ N)
    {batch : ℕ → Ω → Finset (Fin N)} (h : IsIIDSample batch (uniformBatchMeasure N b) μ)
    (j : Fin N) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, j ∈ batch t ω :=
  h.ae_frequently_mem_of_measure_ne_zero (measurableSet_mem_finset j)
    (uniformBatchMeasure_mem_ne_zero hb0 hbN j)

/-- Almost surely, every `j : Fin N` is sampled infinitely often simultaneously. -/
theorem ae_forall_frequently_mem_miniBatch_of_isIIDSample {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N b : ℕ} (hb0 : 0 < b) (hbN : b ≤ N)
    {batch : ℕ → Ω → Finset (Fin N)} (h : IsIIDSample batch (uniformBatchMeasure N b) μ) :
    ∀ᵐ ω ∂μ, ∀ j : Fin N, ∃ᶠ t in atTop, j ∈ batch t ω :=
  ae_all_iff.mpr (ae_frequently_mem_miniBatch_of_isIIDSample hb0 hbN h)

/-- Almost surely, every mini-batch `batch t ω` in an i.i.d. `uniformBatchMeasure N b` sequence has
cardinality `b`. -/
theorem ae_forall_card_eq_of_isIIDSample {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N b : ℕ} {batch : ℕ → Ω → Finset (Fin N)}
    (h : IsIIDSample batch (uniformBatchMeasure N b) μ) :
    ∀ᵐ ω ∂μ, ∀ t : ℕ, (batch t ω).card = b := by
  refine ae_all_iff.mpr fun t ↦ ?_
  rw [ae_iff]
  have hmeas : MeasurableSet {B : Finset (Fin N) | B.card = b}ᶜ :=
    (Set.toFinite _).measurableSet
  have hset : {ω : Ω | ¬ (batch t ω).card = b} =
      batch t ⁻¹' {B : Finset (Fin N) | B.card = b}ᶜ := rfl
  rw [hset, ← Measure.map_apply (h.measurable t) hmeas, h.map_eq t,
    uniformBatchMeasure_compl_card_eq]

/-- Sharpness at `b = 0`: an i.i.d. sequence with law `uniformBatchMeasure N 0` visits `j : Fin N`
never almost surely. -/
theorem not_frequently_mem_miniBatch_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} {batch : ℕ → Ω → Finset (Fin N)} (h : IsIIDSample batch (uniformBatchMeasure N 0) μ)
    (j : Fin N) :
    ∀ᵐ ω ∂μ, ∀ t : ℕ, j ∉ batch t ω := by
  filter_upwards [ae_forall_card_eq_of_isIIDSample h] with ω hcard t hj
  have hempty : batch t ω = ∅ := Finset.card_eq_zero.mp (hcard t)
  simp [hempty] at hj

/-- If `X j` are integrable and `∑ j, ∫ ω, ‖X j ω‖ ∂μ < ∞`, then `∑ j, X j ω` converges
absolutely almost surely. -/
theorem ae_summable_of_summable_integral_norm {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [CompleteSpace E] {μ : Measure Ω} {X : ℕ → Ω → E}
    (hX_int : ∀ j : ℕ, Integrable (X j) μ)
    (hsum : Summable (fun j : ℕ ↦ ∫ ω, ‖X j ω‖ ∂μ)) :
    ∀ᵐ ω ∂μ, Summable (fun j : ℕ ↦ X j ω) := by
  have hnorm : ∀ᵐ ω ∂μ, Summable (fun j : ℕ ↦ ‖X j ω‖) :=
    ae_summable_of_nonneg_of_summable_integral (fun j ↦ (hX_int j).norm)
      (fun _ ↦ ae_of_all _ fun _ ↦ norm_nonneg _) hsum
  filter_upwards [hnorm] with ω hω
  exact hω.of_norm

/-- Square-summable expected norms imply `X j ω → 0` almost surely. -/
theorem ae_tendsto_norm_zero_of_summable_integral_sq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {X : ℕ → Ω → E}
    (hX_int : ∀ j : ℕ, Integrable (fun ω ↦ ‖X j ω‖ ^ 2) μ)
    (hsum : Summable (fun j : ℕ ↦ ∫ ω, ‖X j ω‖ ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun j : ℕ ↦ X j ω) atTop (𝓝 (0 : E)) := by
  have hsq : ∀ᵐ ω ∂μ, Summable (fun j : ℕ ↦ ‖X j ω‖ ^ 2) :=
    ae_summable_of_nonneg_of_summable_integral hX_int
      (fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _) hsum
  filter_upwards [hsq] with ω hω
  have hsq0 : Tendsto (fun j : ℕ ↦ ‖X j ω‖ ^ 2) atTop (𝓝 0) := hω.tendsto_atTop_zero
  have hnorm0 : Tendsto (fun j : ℕ ↦ ‖X j ω‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun j : ℕ ↦ Real.sqrt (‖X j ω‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0

end SamplingAndSummability

/-! ### Natural Mini-Batch Filtration -/

section BatchFiltration

/-- Natural filtration `ℱ_t = σ(batch 0, ..., batch (t - 1))` generated by past mini-batches. -/
def batchFiltration {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (batch : ℕ → Ω → E) (hbatch : ∀ t, Measurable (batch t)) :
    Filtration ℕ ‹MeasurableSpace Ω› where
  seq t := TauCeti.Probability.blockSigma batch (Set.Iio t)
  mono' _ _ hij := TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio hij)
  le' t := TauCeti.Probability.blockSigma_le (Set.Iio t) fun _ _ ↦ hbatch _

/-- Evaluating `batchFiltration` at step `t` yields `blockSigma batch (Set.Iio t)`. -/
@[simp, grind =]
theorem batchFiltration_apply {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (batch : ℕ → Ω → E) (hbatch : ∀ t, Measurable (batch t)) (t : ℕ) :
    batchFiltration batch hbatch t = TauCeti.Probability.blockSigma batch (Set.Iio t) :=
  rfl

/-- At `t = 0`, `batchFiltration` is the trivial bottom σ-algebra `⊥`. -/
theorem batchFiltration_zero {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (batch : ℕ → Ω → E) (hbatch : ∀ t, Measurable (batch t)) :
    batchFiltration batch hbatch 0 = ⊥ := by
  simp [batchFiltration]

/-- `batch t` is measurable with respect to `batchFiltration batch hbatch (t + 1)`. -/
theorem measurable_batch_batchFiltration_succ {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (batch : ℕ → Ω → E) (hbatch : ∀ t, Measurable (batch t)) (t : ℕ) :
    Measurable[batchFiltration batch hbatch (t + 1)] (batch t) :=
  TauCeti.Probability.measurable_blockSigma_of_mem (Nat.lt_succ_self t)

/-- `batch s` is measurable with respect to `batchFiltration batch hbatch t` for all `s < t`. -/
theorem measurable_batch_batchFiltration_of_lt {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (batch : ℕ → Ω → E) (hbatch : ∀ t, Measurable (batch t))
    {s t : ℕ} (hst : s < t) :
    Measurable[batchFiltration batch hbatch t] (batch s) :=
  TauCeti.Probability.measurable_blockSigma_of_mem hst

/-- For an independent sequence `batch`, `batch t` is independent of `batchFiltration` at `t`. -/
theorem indep_comap_batch_batchFiltration {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} (batch : ℕ → Ω → E) (hbatch : ∀ t, Measurable (batch t))
    (hind : iIndepFun batch μ) (t : ℕ) :
    Indep (MeasurableSpace.comap (batch t) inferInstance) (batchFiltration batch hbatch t) μ := by
  have hdisj : Disjoint ({t} : Set ℕ) (Set.Iio t) :=
    Set.disjoint_singleton_left.mpr Set.self_notMem_Iio
  have hblock := TauCeti.Probability.indep_blockSigma_of_disjoint hind hbatch hdisj
  have hle : MeasurableSpace.comap (batch t) inferInstance ≤
      TauCeti.Probability.blockSigma batch {t} := by
    rw [TauCeti.Probability.blockSigma_def]
    exact le_iSup₂ (f := fun i (_ : i ∈ ({t} : Set ℕ)) ↦
      MeasurableSpace.comap (batch i) inferInstance) t rfl
  exact ProbabilityTheory.indep_of_indep_of_le_left hblock hle

/-- Past `(batchFiltration batch hbatch t)`-measurable random variables are independent of any
future `blockSigma batch (Set.Ici t)`-measurable random variable. -/
theorem indepFun_batchFiltration_of_ge {Ω E α γ : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace α] [MeasurableSpace γ] {μ : Measure Ω} (batch : ℕ → Ω → E)
    (hbatch : ∀ t, Measurable (batch t)) (hind : iIndepFun batch μ) (t : ℕ)
    {X : Ω → α} {Y : Ω → γ} (hX : Measurable[batchFiltration batch hbatch t] X)
    (hY : Measurable[TauCeti.Probability.blockSigma batch (Set.Ici t)] Y) :
    IndepFun X Y μ := by
  have hsub : iIndepFun (fun i : ↥(Set.Iio t ∪ Set.Ici t) ↦ batch i) μ :=
    hind.precomp Subtype.coe_injective
  have hdisj : Disjoint (Set.Iio t) (Set.Ici t) := Set.Iio_disjoint_Ici le_rfl
  exact TauCeti.Probability.indepFun_of_measurable_blockSigma hsub (fun i _ ↦ hbatch i) hdisj hX hY

/-- Conditioning a measurable function of an `ℱ_t`-measurable state `X` and `batch t` given
`batchFiltration batch hbatch t` integrates out `batch t` against `μ.map (batch t)`. -/
theorem condExp_batchFiltration_comp_ae_eq_integral {Ω E α F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {μ : Measure Ω} [IsFiniteMeasure μ] (batch : ℕ → Ω → E)
    (hbatch : ∀ t, Measurable (batch t)) (hind : iIndepFun batch μ) (t : ℕ)
    {X : Ω → α} (hX : Measurable[batchFiltration batch hbatch t] X) {f : α × E → F}
    (hf : StronglyMeasurable f) (hint : Integrable (fun ω ↦ f (X ω, batch t ω)) μ) :
    μ[fun ω ↦ f (X ω, batch t ω) | batchFiltration batch hbatch t] =ᵐ[μ]
      fun ω ↦ ∫ b, f (X ω, b) ∂(μ.map (batch t)) :=
  TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    ((batchFiltration batch hbatch).le t) hX (hbatch t)
    (indep_comap_batch_batchFiltration batch hbatch hind t) hf hint

end BatchFiltration

/-! ### Square-Summable Martingale Difference Tails -/

section MartingaleL2Tail

private lemma abs_le_one_add_sq (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
  nlinarith [sq_nonneg (|x| - 1 / 2), sq_abs x]

private lemma abs_mul_le_half_sq_add_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

private lemma abs_le_half_add_half_sq (x : ℝ) : |x| ≤ 1 / 2 + 1 / 2 * x ^ 2 := by
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

/-- Almost-sure convergence of partial sums for `L²`-summable real martingale differences. -/
theorem ae_exists_tendsto_sum_range_of_condExp_zero {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (ℱ : Filtration ℕ m₀) (d : ℕ → Ω → ℝ)
    (hd_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (d k))
    (hd_sq_int : ∀ k : ℕ, Integrable (fun ω ↦ d k ω ^ 2) μ)
    (hd_ce : ∀ k : ℕ, μ[d k | ℱ k] =ᵐ[μ] 0)
    (hd_sum : Summable (fun k : ℕ ↦ ∫ ω, d k ω ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, d k ω) atTop (𝓝 L) := by
  have hd_int : ∀ k : ℕ, Integrable (d k) μ := fun k ↦ by
    refine ((integrable_const (1 : ℝ)).add (hd_sq_int k)).mono
      ((hd_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    change |d k ω| ≤ ‖(1 : ℝ) + d k ω ^ 2‖
    rw [Real.norm_of_nonneg (add_nonneg zero_le_one (sq_nonneg _))]
    exact abs_le_one_add_sq (d k ω)
  have hmul_int : ∀ i j : ℕ, Integrable (fun ω ↦ d i ω * d j ω) μ := fun i j ↦ by
    refine (((hd_sq_int i).add (hd_sq_int j)).div_const 2).mono
      (((hd_meas i).mono (ℱ.le _)).mul ((hd_meas j).mono (ℱ.le _))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    change |d i ω * d j ω| ≤ ‖(d i ω ^ 2 + d j ω ^ 2) / 2‖
    rw [Real.norm_of_nonneg (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_two)]
    exact abs_mul_le_half_sq_add_sq (d i ω) (d j ω)
  let M : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, d k ω
  have hM_adp : StronglyAdapted ℱ M := fun n ↦
    Finset.stronglyMeasurable_fun_sum (Finset.range n) fun k hk ↦
      (hd_meas k).mono (ℱ.mono (Finset.mem_range.mp hk))
  have hM_int : ∀ n : ℕ, Integrable (M n) μ := fun n ↦
    integrable_finsetSum (Finset.range n) fun k _ ↦ hd_int k
  have hMd_int : ∀ n : ℕ, Integrable (fun ω ↦ M n ω * d n ω) μ := fun n ↦ by
    have hsum_eq : (fun ω ↦ M n ω * d n ω) = fun ω ↦ ∑ k ∈ Finset.range n, d k ω * d n ω :=
      funext fun ω ↦ Finset.sum_mul (Finset.range n) (fun k ↦ d k ω) (d n ω)
    rw [hsum_eq]
    exact integrable_finsetSum _ fun k _ ↦ hmul_int k n
  have hM_sq_int : ∀ n : ℕ, Integrable (fun ω ↦ M n ω ^ 2) μ := fun n ↦ by
    have hsq_eq : (fun ω ↦ M n ω ^ 2) =
        fun ω ↦ ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, d k ω * d l ω :=
      funext fun ω ↦ by rw [sq, Finset.sum_mul_sum]
    rw [hsq_eq]
    exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hmul_int k l
  have hM_mart : Martingale M ℱ μ := by
    refine martingale_of_condExp_sub_eq_zero_nat hM_adp hM_int fun n ↦ ?_
    have hdiff : M (n + 1) - M n = d n := by
      ext ω
      simp [M, Finset.sum_range_succ]
    rw [hdiff]
    exact hd_ce n
  have hcross : ∀ n : ℕ, ∫ ω, M n ω * d n ω ∂μ = 0 := fun n ↦ by
    have hce0 : μ[fun ω ↦ M n ω * d n ω | ℱ n] =ᵐ[μ] 0 := by
      have hmul_eq : (fun ω ↦ M n ω * d n ω) = M n * d n := rfl
      rw [hmul_eq]
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (hM_adp n) (hMd_int n) (hd_int n),
        hd_ce n] with ω hω1 hω2
      simp only [Pi.mul_apply, Pi.zero_apply] at hω1 hω2 ⊢
      rw [hω1, hω2, mul_zero]
    rw [← integral_condExp (ℱ.le n), integral_congr_ae hce0]
    simp only [Pi.zero_apply, integral_zero]
  have hsq_sum : ∀ n : ℕ, ∫ ω, M n ω ^ 2 ∂μ = ∑ k ∈ Finset.range n, ∫ ω, d k ω ^ 2 ∂μ := by
    intro n
    induction n with
    | zero => simp [M]
    | succ n ih =>
        have hstep : (fun ω ↦ M (n + 1) ω ^ 2) =
            (fun ω ↦ M n ω ^ 2 + 2 * (M n ω * d n ω) + d n ω ^ 2) := funext fun ω ↦ by
          have : M (n + 1) ω = M n ω + d n ω := by simp [M, Finset.sum_range_succ]
          rw [this]
          ring
        have hint1 : Integrable (fun ω ↦ M n ω ^ 2 + 2 * (M n ω * d n ω)) μ :=
          (hM_sq_int n).fun_add ((hMd_int n).const_mul 2)
        have hint2 : Integrable (fun ω ↦ 2 * (M n ω * d n ω)) μ := (hMd_int n).const_mul 2
        rw [hstep, integral_add hint1 (hd_sq_int n), integral_add (hM_sq_int n) hint2,
          integral_const_mul, hcross n, mul_zero, add_zero, ih, Finset.sum_range_succ]
  let B : ℝ := 1 / 2 * μ.real Set.univ + 1 / 2 * ∑' k : ℕ, ∫ ω, d k ω ^ 2 ∂μ
  have hB_nonneg : 0 ≤ B := by
    have h1 : 0 ≤ μ.real Set.univ := measureReal_nonneg
    have h2 : 0 ≤ ∑' k : ℕ, ∫ ω, d k ω ^ 2 ∂μ :=
      tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    positivity
  let R : ℝ≥0 := ⟨B, hB_nonneg⟩
  have hbdd : ∀ n : ℕ, eLpNorm (M n) 1 μ ≤ (R : ℝ≥0∞) := fun n ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm (hM_int n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hM_int n)]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [ENNReal.coe_toReal]
    have hle_dom : ∫ ω, ‖M n ω‖ ∂μ ≤ ∫ ω, (1 / 2 + 1 / 2 * M n ω ^ 2) ∂μ := by
      refine integral_mono (hM_int n).norm ?_ fun ω ↦ ?_
      · exact (integrable_const _).fun_add ((hM_sq_int n).const_mul _)
      · rw [Real.norm_eq_abs]
        exact abs_le_half_add_half_sq (M n ω)
    have hdom_eval : ∫ ω, (1 / 2 + 1 / 2 * M n ω ^ 2) ∂μ =
        1 / 2 * μ.real Set.univ + 1 / 2 * ∫ ω, M n ω ^ 2 ∂μ := by
      have hint_half : Integrable (fun _ : Ω ↦ (1 / 2 : ℝ)) μ := integrable_const _
      have hint_sq : Integrable (fun ω ↦ (1 / 2 : ℝ) * M n ω ^ 2) μ := (hM_sq_int n).const_mul _
      rw [integral_add hint_half hint_sq, integral_const, smul_eq_mul,
        mul_comm (μ.real Set.univ) (1 / 2), integral_const_mul]
    have htail : ∫ ω, M n ω ^ 2 ∂μ ≤ ∑' k : ℕ, ∫ ω, d k ω ^ 2 ∂μ := by
      rw [hsq_sum n]
      exact hd_sum.sum_le_tsum (Finset.range n) fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hRB : (R : ℝ) = B := rfl
    dsimp only [B] at hRB
    linarith
  exact hM_mart.submartingale.exists_ae_tendsto_of_bdd ((iSup_le hbdd).trans_lt ENNReal.coe_lt_top)

private noncomputable def euclideanReCLM (dim : ℕ) (k : Fin dim) :
    EuclideanSpace ℂ (Fin dim) →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun x ↦ (x k).re
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp }
  cont := Complex.continuous_re.comp (PiLp.continuous_apply 2 (fun _ ↦ ℂ) k)

private noncomputable def euclideanImCLM (dim : ℕ) (k : Fin dim) :
    EuclideanSpace ℂ (Fin dim) →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun x ↦ (x k).im
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp }
  cont := Complex.continuous_im.comp (PiLp.continuous_apply 2 (fun _ ↦ ℂ) k)

/-- Almost-sure convergence of partial sums for `L²`-summable martingale differences in
`EuclideanSpace ℂ (Fin dim)`. -/
theorem ae_exists_tendsto_sum_range_euclidean_of_condExp_zero {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {dim : ℕ}
    (ℱ : Filtration ℕ m₀) (d : ℕ → Ω → EuclideanSpace ℂ (Fin dim))
    (hd_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (d k))
    (hd_sq_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖d k ω‖ ^ 2) μ)
    (hd_ce : ∀ k : ℕ, μ[d k | ℱ k] =ᵐ[μ] 0)
    (hd_sum : Summable (fun k : ℕ ↦ ∫ ω, ‖d k ω‖ ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ, ∃ L : EuclideanSpace ℂ (Fin dim),
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, d k ω) atTop (𝓝 L) := by
  have hd_int : ∀ k : ℕ, Integrable (d k) μ := fun k ↦ by
    refine ((integrable_const (1 : ℝ)).add (hd_sq_int k)).mono
      ((hd_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    change ‖d k ω‖ ≤ ‖(1 : ℝ) + ‖d k ω‖ ^ 2‖
    rw [Real.norm_of_nonneg (add_nonneg zero_le_one (sq_nonneg _))]
    nlinarith [sq_nonneg (‖d k ω‖ - 1 / 2)]
  have hcoord : ∀ T : EuclideanSpace ℂ (Fin dim) →L[ℝ] ℝ,
      (∀ x, |T x| ≤ ‖x‖) →
      ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, T (d k ω)) atTop (𝓝 L) := by
    intro T hT
    refine ae_exists_tendsto_sum_range_of_condExp_zero ℱ (fun k ω ↦ T (d k ω))
      (fun k ↦ T.continuous.comp_stronglyMeasurable (hd_meas k)) ?_ ?_ ?_
    · intro k
      refine (hd_sq_int k).mono ?_ (ae_of_all _ fun ω ↦ ?_)
      · exact ((T.continuous.comp_stronglyMeasurable
          ((hd_meas k).mono (ℱ.le _))).pow 2).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hT (d k ω)) 2
    · intro k
      filter_upwards [(T.comp_condExp_comm (hd_int k)).symm, hd_ce k] with ω hω1 hω2
      simp only [Function.comp_def, Pi.zero_apply] at hω1 hω2 ⊢
      rw [hω1, hω2, map_zero]
    · exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (fun k ↦ integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (hd_sq_int k)
          (ae_of_all _ fun ω ↦ by
            calc T (d k ω) ^ 2 = |T (d k ω)| ^ 2 := (sq_abs _).symm
              _ ≤ ‖d k ω‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hT (d k ω)) 2))
        hd_sum
  have hre : ∀ᵐ ω ∂μ, ∀ j : Fin dim,
      ∃ Lr : ℝ, Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (d k ω j).re) atTop (𝓝 Lr) :=
    ae_all_iff.mpr fun j ↦ hcoord (euclideanReCLM dim j) fun x ↦
      (Complex.abs_re_le_norm (x j)).trans (PiLp.norm_apply_le x j)
  have him : ∀ᵐ ω ∂μ, ∀ j : Fin dim,
      ∃ Li : ℝ, Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (d k ω j).im) atTop (𝓝 Li) :=
    ae_all_iff.mpr fun j ↦ hcoord (euclideanImCLM dim j) fun x ↦
      (Complex.abs_im_le_norm (x j)).trans (PiLp.norm_apply_le x j)
  filter_upwards [hre, him] with ω hω_re hω_im
  choose Lr hLr using hω_re
  choose Li hLi using hω_im
  refine ⟨WithLp.toLp 2 (fun j ↦ (Lr j : ℂ) + (Li j : ℂ) * Complex.I), ?_⟩
  have hsum_eq : (fun n : ℕ ↦ ∑ k ∈ Finset.range n, d k ω) =
      fun n : ℕ ↦ WithLp.toLp 2 (fun j ↦
        ((∑ k ∈ Finset.range n, (d k ω j).re : ℝ) : ℂ) +
          ((∑ k ∈ Finset.range n, (d k ω j).im : ℝ) : ℂ) * Complex.I) := by
    ext n j
    change (∑ k ∈ Finset.range n, d k ω).ofLp j =
      ((∑ k ∈ Finset.range n, (d k ω j).re : ℝ) : ℂ) +
        ((∑ k ∈ Finset.range n, (d k ω j).im : ℝ) : ℂ) * Complex.I
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    have hre_sum : (∑ k ∈ Finset.range n, ((d k ω).ofLp j).re) =
        (∑ k ∈ Finset.range n, (d k ω).ofLp j).re := (Complex.re_sum _ _).symm
    have him_sum : (∑ k ∈ Finset.range n, ((d k ω).ofLp j).im) =
        (∑ k ∈ Finset.range n, (d k ω).ofLp j).im := (Complex.im_sum _ _).symm
    rw [hre_sum, him_sum, Complex.re_add_im]
  rw [hsum_eq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin dim ↦ ℂ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun j ↦ ?_)
  exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hLr j)).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hLi j)).mul tendsto_const_nhds))

end MartingaleL2Tail

/-! ### Last-Visit Indices and Delayed-Step Tails -/

section LastVisit

/-- Successor of the most recent step `< t` at which scan `j` belonged to `B`, or `0` if `j` has
not been sampled strictly before `t`. -/
def lastVisitSucc {N : ℕ} (j : Fin N) (B : ℕ → Finset (Fin N)) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if j ∈ B t then t + 1 else lastVisitSucc j B t

/-- Base case `lastVisitSucc j B 0 = 0`. -/
@[simp]
theorem lastVisitSucc_zero {N : ℕ} (j : Fin N) (B : ℕ → Finset (Fin N)) :
    lastVisitSucc j B 0 = 0 :=
  rfl

/-- Recurrence `lastVisitSucc j B (t + 1)`. -/
@[simp]
theorem lastVisitSucc_succ {N : ℕ} (j : Fin N) (B : ℕ → Finset (Fin N)) (t : ℕ) :
    lastVisitSucc j B (t + 1) = if j ∈ B t then t + 1 else lastVisitSucc j B t :=
  rfl

/-- `lastVisitSucc j B t ≤ t` for every `t`. -/
theorem lastVisitSucc_le {N : ℕ} (j : Fin N) (B : ℕ → Finset (Fin N)) (t : ℕ) :
    lastVisitSucc j B t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
      simp only [lastVisitSucc_succ]
      split_ifs
      · exact le_rfl
      · exact ih.trans (Nat.le_succ t)

/-- For every `k ∈ Finset.Ico (lastVisitSucc j B t) t`, `j ∉ B k`. -/
theorem notMem_of_mem_Ico_lastVisitSucc {N : ℕ} {j : Fin N} {B : ℕ → Finset (Fin N)}
    {k t : ℕ} (hk : k ∈ Finset.Ico (lastVisitSucc j B t) t) :
    j ∉ B k := by
  induction t with
  | zero => simp at hk
  | succ t ih =>
      simp only [Finset.mem_Ico, lastVisitSucc_succ] at hk
      split_ifs at hk with hj
      · omega
      · obtain ⟨hlo, hhi⟩ := hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hhi with hlt | rfl
        · exact ih (Finset.mem_Ico.mpr ⟨hlo, hlt⟩)
        · exact hj

/-- Whenever `0 < lastVisitSucc j B t`, `j` belonged to the batch at index
`lastVisitSucc j B t - 1`. -/
theorem mem_pred_of_lastVisitSucc_pos {N : ℕ} {j : Fin N} {B : ℕ → Finset (Fin N)} {t : ℕ}
    (hpos : 0 < lastVisitSucc j B t) :
    j ∈ B (lastVisitSucc j B t - 1) := by
  induction t with
  | zero => simp at hpos
  | succ t ih =>
      dsimp only [lastVisitSucc] at hpos ⊢
      by_cases hj : j ∈ B t
      · simp [hj]
      · simp only [hj, ↓reduceIte] at hpos ⊢
        exact ih hpos

/-- Any visit `k < t` with `j ∈ B k` ensures `k + 1 ≤ lastVisitSucc j B t`. -/
theorem add_one_le_lastVisitSucc_of_mem {N : ℕ} {j : Fin N} {B : ℕ → Finset (Fin N)}
    {k t : ℕ} (hkt : k < t) (hk : j ∈ B k) :
    k + 1 ≤ lastVisitSucc j B t := by
  induction t with
  | zero => omega
  | succ t ih =>
      simp only [lastVisitSucc_succ]
      split_ifs with hj
      · exact hkt
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hkt with hlt | rfl
        · exact ih hlt
        · exact (hj hk).elim

/-- If `j ∈ B k` infinitely often, then `lastVisitSucc j B t → ∞` as `t → ∞`. -/
theorem tendsto_lastVisitSucc_atTop {N : ℕ} {j : Fin N} {B : ℕ → Finset (Fin N)}
    (hfreq : ∃ᶠ k in atTop, j ∈ B k) :
    Tendsto (lastVisitSucc j B) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun M ↦ ?_
  obtain ⟨k, hkM, hjk⟩ := (frequently_atTop.mp hfreq) M
  refine ⟨k + 1, fun t ht ↦ ?_⟩
  exact le_trans (by omega) (add_one_le_lastVisitSucc_of_mem (Nat.lt_of_succ_le ht) hjk)

/-- Almost surely, `lastVisitSucc j (fun k ↦ batch k ω) t → ∞` for every scan `j : Fin N`
whenever `0 < b ≤ N`. -/
theorem ae_tendsto_lastVisitSucc_atTop {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N b : ℕ} (hb0 : 0 < b) (hbN : b ≤ N) {batch : ℕ → Ω → Finset (Fin N)}
    (h : IsIIDSample batch (uniformBatchMeasure N b) μ) :
    ∀ᵐ ω ∂μ, ∀ j : Fin N, Tendsto (lastVisitSucc j (fun k ↦ batch k ω)) atTop atTop := by
  filter_upwards [ae_forall_frequently_mem_miniBatch_of_isIIDSample hb0 hbN h] with ω hω j
  exact tendsto_lastVisitSucc_atTop (hω j)

private lemma integral_miss_indicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N b : ℕ} (hbN : b ≤ N) {batch : ℕ → Ω → Finset (Fin N)}
    (h : IsIIDSample batch (uniformBatchMeasure N b) μ) (j : Fin N) (l : ℕ) :
    ∫ ω, (if j ∈ batch l ω then (0 : ℝ) else 1) ∂μ = 1 - (b : ℝ) / (N : ℝ) := by
  have hind : (fun ω ↦ if j ∈ batch l ω then (0 : ℝ) else 1) =
      ({ω : Ω | j ∉ batch l ω}.indicator (fun _ ↦ (1 : ℝ))) := by
    ext ω
    by_cases hmem : j ∈ batch l ω <;> simp [hmem]
  have hm : MeasurableSet {ω : Ω | j ∉ batch l ω} :=
    (h.measurable l) (measurableSet_notMem_finset j)
  have hpre : {ω : Ω | j ∉ batch l ω} = batch l ⁻¹' {B : Finset (Fin N) | j ∉ B} := rfl
  rw [hind, integral_indicator_const (1 : ℝ) hm, smul_eq_mul, mul_one, hpre,
    measureReal_def, ← Measure.map_apply (h.measurable l) (measurableSet_notMem_finset j),
    h.map_eq l, ← measureReal_def, uniformBatchMeasure_real_notMem_eq hbN j]

private theorem ae_tendsto_sum_Ico_lastVisit_zero_of_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N b : ℕ} (hb0 : 0 < b) (hbN : b < N) {batch : ℕ → Ω → Finset (Fin N)}
    (h : IsIIDSample batch (uniformBatchMeasure N b) μ) (j : Fin N) (a : ℕ → Ω → ℝ)
    (ha_nonneg : ∀ t ω, 0 ≤ a t ω)
    (ha_meas : ∀ t, StronglyMeasurable[batchFiltration batch h.measurable (t + 1)] (a t))
    (ha_sq_int : ∀ t, Integrable (fun ω ↦ a t ω ^ 2) μ)
    (ha_sum : Summable (fun t ↦ ∫ ω, a t ω ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun t : ℕ ↦ ∑ k ∈ Finset.Ico (lastVisitSucc j (fun k ↦ batch k ω) t) t, a k ω)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure_left
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (hb0.trans hbN)
  let p : ℝ := 1 - (b : ℝ) / (N : ℝ)
  have hp_pos : 0 < p := by
    dsimp [p]
    rw [sub_pos, div_lt_one hNpos]
    exact Nat.cast_lt.mpr hbN
  have hp_lt_one : p < 1 := by
    dsimp [p]
    have : (0 : ℝ) < (b : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr hb0) hNpos
    linarith
  let r : ℝ := Real.sqrt p
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hp_pos
  have hr_lt_one : r < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hp_lt_one)
  let q : ℝ := Real.sqrt r
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hr_pos
  have hq_sq : q ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hp_div_r : p / r = r := by
    rw [div_eq_iff hr_pos.ne']
    exact (Real.mul_self_sqrt hp_pos.le).symm
  let missInd : ℕ → Ω → ℝ := fun l ω ↦ if j ∈ batch l ω then 0 else 1
  let missSucc : ℕ → ℕ → Ω → ℝ := fun k T ω ↦ ∏ l ∈ Finset.Ico (k + 1) T, missInd l ω
  have hmissInd_meas_B : Measurable (fun B : Finset (Fin N) ↦ if j ∈ B then (0 : ℝ) else 1) :=
    Measurable.ite (measurableSet_mem_finset j) measurable_const measurable_const
  have hmissInd_01 : ∀ l ω, 0 ≤ missInd l ω ∧ missInd l ω ≤ 1 := fun l ω ↦ by
    dsimp [missInd]
    split_ifs <;> norm_num
  have hmissSucc_01 : ∀ k T ω, 0 ≤ missSucc k T ω ∧ missSucc k T ω ≤ 1 := fun k T ω ↦
    ⟨Finset.prod_nonneg fun l _ ↦ (hmissInd_01 l ω).1,
      Finset.prod_le_one₀ (fun l _ ↦ (hmissInd_01 l ω).1) fun l _ ↦ (hmissInd_01 l ω).2⟩
  have hmissSucc_sq : ∀ k T ω, missSucc k T ω ^ 2 = missSucc k T ω := fun k T ω ↦ by
    dsimp [missSucc]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    dsimp [missInd]
    split_ifs <;> norm_num
  have hmissSucc_block : ∀ k T,
      Measurable[TauCeti.Probability.blockSigma batch (Set.Ici (k + 1))] (missSucc k T) :=
    fun k T ↦ Finset.measurable_prod (Finset.Ico (k + 1) T) fun l hl ↦
      hmissInd_meas_B.comp (TauCeti.Probability.measurable_blockSigma_of_mem
        (Set.mem_Ici.mpr (Finset.mem_Ico.mp hl).1))
  have hmissSucc_meas : ∀ k T, Measurable (missSucc k T) := fun k T ↦
    (hmissSucc_block k T).mono (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ h.measurable _)
      le_rfl
  have hint_prod : ∀ k T, k < T →
      ∫ ω, a k ω ^ 2 * missSucc k T ω ∂μ = (∫ ω, a k ω ^ 2 ∂μ) * p ^ (T - 1 - k) := by
    intro k T hkT
    have hmeas_a2 : Measurable[batchFiltration batch h.measurable (k + 1)] (fun ω ↦ a k ω ^ 2) :=
      (ha_meas k).measurable.pow_const 2
    have hindep := indepFun_batchFiltration_of_ge batch h.measurable h.iIndepFun (k + 1)
      hmeas_a2 (hmissSucc_block k T)
    have hsplit := IndepFun.integral_fun_mul_eq_mul_integral hindep
      (ha_sq_int k).aestronglyMeasurable (hmissSucc_meas k T).aestronglyMeasurable
    have hmiss_eval : ∫ ω, missSucc k T ω ∂μ = p ^ (T - 1 - k) := by
      have hcoe : (fun ω ↦ missSucc k T ω) =
          fun ω ↦ ∏ l : Finset.Ico (k + 1) T,
            (fun B : Finset (Fin N) ↦ if j ∈ B then (0 : ℝ) else 1) (batch l.1 ω) :=
        funext fun ω ↦ (Finset.prod_coe_sort (Finset.Ico (k + 1) T) fun l ↦ missInd l ω).symm
      rw [hcoe]
      have hind_sub : iIndepFun (fun l : Finset.Ico (k + 1) T ↦ batch l.1) μ :=
        h.iIndepFun.precomp Subtype.coe_injective
      rw [hind_sub.integral_fun_prod_comp
        (fun l ↦ (h.measurable l.1).aemeasurable)
        (fun _ ↦ hmissInd_meas_B.aestronglyMeasurable)]
      have hfac : ∀ l : Finset.Ico (k + 1) T,
          ∫ ω, (if j ∈ batch l.1 ω then (0 : ℝ) else 1) ∂μ = p :=
        fun l ↦ integral_miss_indicator hbN.le h j l.1
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Nat.card_Ico,
        show T - (k + 1) = T - 1 - k by omega]
    rw [hsplit, hmiss_eval]
  let R : ℕ → Ω → ℝ := fun T ω ↦
    ∑ k ∈ Finset.range T, a k ω ^ 2 * missSucc k T ω / r ^ (T - 1 - k)
  have hR_nonneg : ∀ T ω, 0 ≤ R T ω := fun T ω ↦
    Finset.sum_nonneg fun k _ ↦ div_nonneg
      (mul_nonneg (sq_nonneg _) (hmissSucc_01 k T ω).1) (pow_nonneg hr_pos.le _)
  have hterm_int : ∀ k T, Integrable (fun ω ↦ a k ω ^ 2 * missSucc k T ω / r ^ (T - 1 - k)) μ :=
    fun k T ↦ ((ha_sq_int k).mul_bdd (hmissSucc_meas k T).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hmissSucc_01 k T ω).1]
        exact (hmissSucc_01 k T ω).2)).div_const _
  have hR_int : ∀ T, Integrable (R T) μ := fun T ↦
    integrable_finsetSum _ fun k _ ↦ hterm_int k T
  have hR_sum_bdd : ∀ M : ℕ, ∑ T ∈ Finset.range M, ∫ ω, R T ω ∂μ ≤
      (1 - r)⁻¹ * ∑' k : ℕ, ∫ ω, a k ω ^ 2 ∂μ := by
    intro M
    have hR_eval : ∀ T : ℕ, ∫ ω, R T ω ∂μ =
        ∑ k ∈ Finset.range T, (∫ ω, a k ω ^ 2 ∂μ) * r ^ (T - 1 - k) := fun T ↦ by
      rw [integral_finsetSum _ fun k _ ↦ hterm_int k T]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [integral_div, hint_prod k T (Finset.mem_range.mp hk), mul_div_assoc,
        ← div_pow, hp_div_r]
    simp_rw [hR_eval]
    have hswap : (∑ T ∈ Finset.range M,
          ∑ k ∈ Finset.range T, (∫ ω, a k ω ^ 2 ∂μ) * r ^ (T - 1 - k)) =
        ∑ k ∈ Finset.range M, (∫ ω, a k ω ^ 2 ∂μ) *
          ∑ T ∈ Finset.Ico (k + 1) M, r ^ (T - 1 - k) := by
      have hrewrite : (∑ T ∈ Finset.range M,
            ∑ k ∈ Finset.range T, (∫ ω, a k ω ^ 2 ∂μ) * r ^ (T - 1 - k)) =
          ∑ T ∈ Finset.range M, ∑ k ∈ Finset.range M,
            if k < T then (∫ ω, a k ω ^ 2 ∂μ) * r ^ (T - 1 - k) else 0 := by
        refine Finset.sum_congr rfl fun T hTM ↦ ?_
        have hTM' : T ≤ M := (Finset.mem_range.mp hTM).le
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega)
          fun _ _ ↦ rfl
      rw [hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hfilt : Finset.filter (fun T ↦ k < T) (Finset.range M) = Finset.Ico (k + 1) M := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hfilt]
    rw [hswap]
    have hgeom : ∀ k ∈ Finset.range M,
        ∑ T ∈ Finset.Ico (k + 1) M, r ^ (T - 1 - k) ≤ (1 - r)⁻¹ := fun k hk ↦ by
      rw [Finset.sum_Ico_eq_sum_range]
      have hre : (∑ m ∈ Finset.range (M - (k + 1)), r ^ (k + 1 + m - 1 - k)) =
          ∑ m ∈ Finset.range (M - (k + 1)), r ^ m :=
        Finset.sum_congr rfl fun m _ ↦ by congr 1; omega
      rw [hre, ← Nat.Ico_zero_eq_range]
      simpa only [pow_zero, one_div] using
        geom_sum_Ico_le_of_lt_one (m := 0) (n := M - (k + 1)) hr_pos.le hr_lt_one
    calc ∑ k ∈ Finset.range M,
            (∫ ω, a k ω ^ 2 ∂μ) * ∑ T ∈ Finset.Ico (k + 1) M, r ^ (T - 1 - k)
        ≤ ∑ k ∈ Finset.range M, (∫ ω, a k ω ^ 2 ∂μ) * (1 - r)⁻¹ := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hgeom k hk)
            (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = (1 - r)⁻¹ * ∑ k ∈ Finset.range M, ∫ ω, a k ω ^ 2 ∂μ := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (1 - r)⁻¹ * ∑' k : ℕ, ∫ ω, a k ω ^ 2 ∂μ := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sub_pos.mpr hr_lt_one).le)
          exact ha_sum.sum_le_tsum (Finset.range M) fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hR_sum : Summable (fun T ↦ ∫ ω, R T ω ∂μ) :=
    summable_of_sum_range_le (fun T ↦ integral_nonneg (hR_nonneg T)) hR_sum_bdd
  have hR_ae : ∀ᵐ ω ∂μ, Summable (fun T ↦ R T ω) :=
    ae_summable_of_nonneg_of_summable_integral hR_int
      (fun T ↦ ae_of_all _ (hR_nonneg T)) hR_sum
  filter_upwards [hR_ae] with ω hω
  have hR0 : Tendsto (fun T ↦ R T ω) atTop (𝓝 0) := hω.tendsto_atTop_zero
  have hbound : ∀ T : ℕ,
      (∑ k ∈ Finset.Ico (lastVisitSucc j (fun k ↦ batch k ω) T) T, a k ω) ^ 2 ≤
        (1 - r)⁻¹ * R T ω := fun T ↦ by
    let f : ℕ → ℝ := fun k ↦ (a k ω * missSucc k T ω) / q ^ (T - 1 - k)
    let g : ℕ → ℝ := fun k ↦ q ^ (T - 1 - k)
    have hmiss_eq_one : ∀ k ∈ Finset.Ico (lastVisitSucc j (fun k ↦ batch k ω) T) T,
        missSucc k T ω = 1 := fun k hk ↦ by
      refine Finset.prod_eq_one fun l hl ↦ ?_
      have hkl := Finset.mem_Ico.mp hk
      have hll := Finset.mem_Ico.mp hl
      have hl_mem : l ∈ Finset.Ico (lastVisitSucc j (fun k ↦ batch k ω) T) T :=
        Finset.mem_Ico.mpr ⟨by omega, hll.2⟩
      have hnot := notMem_of_mem_Ico_lastVisitSucc hl_mem
      dsimp [missInd]
      simp [hnot]
    have hsum_le : ∑ k ∈ Finset.Ico (lastVisitSucc j (fun k ↦ batch k ω) T) T, a k ω ≤
        ∑ k ∈ Finset.range T, f k * g k := by
      have hfg_eq : ∀ k, f k * g k = a k ω * missSucc k T ω := fun k ↦ by
        dsimp [f, g]
        rw [div_mul_cancel₀ _ (pow_ne_zero _ hq_pos.ne')]
      have hsub : Finset.Ico (lastVisitSucc j (fun k ↦ batch k ω) T) T ⊆ Finset.range T :=
        fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      calc ∑ k ∈ Finset.Ico (lastVisitSucc j (fun k ↦ batch k ω) T) T, a k ω
          = ∑ k ∈ Finset.Ico (lastVisitSucc j (fun k ↦ batch k ω) T) T, f k * g k :=
            Finset.sum_congr rfl fun k hk ↦ by rw [hfg_eq, hmiss_eq_one k hk, mul_one]
        _ ≤ ∑ k ∈ Finset.range T, f k * g k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by
              rw [hfg_eq]
              exact mul_nonneg (ha_nonneg k ω) (hmissSucc_01 k T ω).1
    have hsq_le :
        (∑ k ∈ Finset.Ico (lastVisitSucc j (fun k ↦ batch k ω) T) T, a k ω) ^ 2 ≤
          (∑ k ∈ Finset.range T, f k * g k) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ ha_nonneg k ω) hsum_le 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) f g
    have hf_sum : ∑ k ∈ Finset.range T, f k ^ 2 = R T ω := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [f]
      rw [div_pow, mul_pow, hmissSucc_sq, ← pow_mul, mul_comm (T - 1 - k) 2, pow_mul, hq_sq]
    have hg_sum : ∑ k ∈ Finset.range T, g k ^ 2 ≤ (1 - r)⁻¹ := by
      have hpow : ∑ k ∈ Finset.range T, g k ^ 2 = ∑ k ∈ Finset.range T, r ^ (T - 1 - k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [g]
        rw [← pow_mul, mul_comm (T - 1 - k) 2, pow_mul, hq_sq]
      rw [hpow, Finset.sum_range_reflect (fun k ↦ r ^ k) T, ← Nat.Ico_zero_eq_range]
      simpa only [pow_zero, one_div] using
        geom_sum_Ico_le_of_lt_one (m := 0) (n := T) hr_pos.le hr_lt_one
    calc (∑ k ∈ Finset.Ico (lastVisitSucc j (fun k ↦ batch k ω) T) T, a k ω) ^ 2
        ≤ (∑ k ∈ Finset.range T, f k * g k) ^ 2 := hsq_le
      _ ≤ (∑ k ∈ Finset.range T, f k ^ 2) * ∑ k ∈ Finset.range T, g k ^ 2 := hcs
      _ ≤ R T ω * (1 - r)⁻¹ := by
          rw [hf_sum]
          exact mul_le_mul_of_nonneg_left hg_sum (hR_nonneg T ω)
      _ = (1 - r)⁻¹ * R T ω := mul_comm _ _
  have hsq0 : Tendsto
      (fun T : ℕ ↦ (∑ k ∈ Finset.Ico (lastVisitSucc j (fun k ↦ batch k ω) T) T, a k ω) ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hbound (by simpa using hR0.const_mul (1 - r)⁻¹)
  have hsqrt : Tendsto
      (fun T : ℕ ↦ Real.sqrt
        ((∑ k ∈ Finset.Ico (lastVisitSucc j (fun k ↦ batch k ω) T) T, a k ω) ^ 2))
      atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
  simpa [Real.sqrt_sq (Finset.sum_nonneg fun k _ ↦ ha_nonneg k ω), Real.sqrt_zero] using hsqrt

/-- Almost-sure vanishing of cumulative delayed-step sums `∑ k ∈ Ico (lastVisitSucc j batch t) t,
a k ω → 0` for any `batchFiltration`-adapted nonnegative sequence `a` with `∑ t, E[(a t)²] < ∞`. -/
theorem ae_tendsto_sum_Ico_lastVisit_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N b : ℕ} (hb0 : 0 < b) (hbN : b ≤ N) {batch : ℕ → Ω → Finset (Fin N)}
    (h : IsIIDSample batch (uniformBatchMeasure N b) μ) (a : ℕ → Ω → ℝ)
    (ha_nonneg : ∀ t ω, 0 ≤ a t ω)
    (ha_meas : ∀ t, StronglyMeasurable[batchFiltration batch h.measurable (t + 1)] (a t))
    (ha_sq_int : ∀ t, Integrable (fun ω ↦ a t ω ^ 2) μ)
    (ha_sum : Summable (fun t ↦ ∫ ω, a t ω ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ, ∀ j : Fin N, Tendsto
      (fun t : ℕ ↦ ∑ k ∈ Finset.Ico (lastVisitSucc j (fun k ↦ batch k ω) t) t, a k ω)
      atTop (𝓝 0) := by
  refine ae_all_iff.mpr fun j ↦ ?_
  rcases eq_or_lt_of_le hbN with rfl | hlt
  · filter_upwards [ae_forall_card_eq_of_isIIDSample h] with ω hcard
    have hzero : ∀ t : ℕ,
        ∑ k ∈ Finset.Ico (lastVisitSucc j (fun k ↦ batch k ω) t) t, a k ω = 0 := by
      intro t
      cases t with
      | zero => simp
      | succ t =>
          have huniv : batch t ω = Finset.univ := Finset.eq_univ_of_card _ (by
            simpa [Fintype.card_fin] using hcard t)
          have hj : j ∈ batch t ω := by rw [huniv]; exact Finset.mem_univ j
          simp [lastVisitSucc_succ, hj]
    simp only [hzero]
    exact tendsto_const_nhds
  · exact ae_tendsto_sum_Ico_lastVisit_zero_of_lt hb0 hlt h j a ha_nonneg ha_meas ha_sq_int ha_sum

end LastVisit

end Papers.arxiv_2301_02386
