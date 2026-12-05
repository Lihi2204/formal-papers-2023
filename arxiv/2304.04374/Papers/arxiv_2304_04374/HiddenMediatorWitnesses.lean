module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AmirEmad Ghassami, Yunshu Zhang, Ilya
   Shpitser, Eric Tchetgen Tchetgen, "Partial Identification of Causal Effects Using Proxy
   Variables", arXiv:2304.04374 (v1), https://arxiv.org/abs/2304.04374v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04374.FrontDoorProxy

/-!
# Hidden-Mediator Errata Counterexamples and Non-Degenerate Witnesses (`arXiv:2304.04374v1`)

This module provides Section 4 errata counterexamples and genuinely non-degenerate 16-state
intended-domain joint non-vacuity witnesses for the hidden-mediator mediation and front-door
partial-identification theorems (, , and verbatim
Assumptions  and ) of *Partial Identification
of Causal Effects Using Proxy Variables* (`arXiv:2304.04374v1`) by AmirEmad Ghassami, Yunshu
Zhang, Ilya Shpitser, and Eric Tchetgen Tchetgen under standard Lean axioms.

## Main declarations

- Errata counterexamples:
  - `errata_mediation_pairwise_counterexample`: shows that under verbatim
    `IsMediationPairwiseUnconfounded` (without `IsMediationSequentialIgnorability`),
    `mediationProxyLowerBound` can strictly exceed $\mathbb{E}[Y^{(1, M^{(0)})}]$.
  - `errata_frontDoor_pairwise_counterexample`: shows that under verbatim
    `IsFrontDoorPairwiseUnconfounded` (without `IsFrontDoorUnconfounded`),
    `frontDoorProxyUpperBound` can be strictly smaller than $\mathbb{E}[Y^{(A=1)}]$.
- Intended-domain joint non-vacuity witnesses (16-state noisy-proxy models):
  - `exists_nondegenerate_mediation_model`: witnesses a 16-state mediation model with a genuinely
    noisy proxy ($p(W \ne M) = 1/4 > 0$), non-zero $\mathrm{NDE} = 1$ and $\mathrm{NIE} = 2/5$,
    and strictly informative mediation proxy bounds $2 < 144/55 \le 14/5 \le 176/45 < 4$.
  - `exists_nondegenerate_frontDoor_model`: witnesses a 16-state genuinely confounded front-door
    model ($\mathbb{E}[Y \mid A = 1] = 19/5 \ne 37/10 = \mathbb{E}[Y^{(A=1)}]$) with a noisy proxy
    ($p(W \ne M) = 1/4 > 0$), non-zero $\mathrm{ATE} = 2/5$, and strictly informative front-door
    proxy bounds improving on the no-proxy bounds $29/10 < 353/110 \le 37/10 \le 347/90 < 44/10$.

## Formalization Notes

- Verbatim Assumption  (`IsMediationPairwiseUnconfounded`) is
  insufficient for Theorem ; see `errata_mediation_pairwise_counterexample`.
- Verbatim Assumption  (`IsFrontDoorPairwiseUnconfounded`) is insufficient
  for Theorem ; see `errata_frontDoor_pairwise_counterexample`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2304_04374

public section

section FiniteWeightedMeasureHelpers

private theorem finset_sum_measure_apply {Ω α : Type*} [MeasurableSpace Ω]
    (u : Finset α) (m : α → Measure Ω) (s : Set Ω) :
    (∑ i ∈ u, m i) s = ∑ i ∈ u, m i s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private noncomputable def weightedMeasure {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω]
    (w : Ω → ℕ) (N : ℕ) : Measure Ω :=
  (N : ℝ≥0∞)⁻¹ • ∑ ω : Ω, (w ω : ℝ≥0∞) • Measure.dirac ω

private theorem weightedMeasure_apply {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype Ω] (w : Ω → ℕ) (N : ℕ) (s : Set Ω)
    [DecidablePred (· ∈ s)] :
    weightedMeasure w N s =
      (N : ℝ≥0∞)⁻¹ * ∑ ω : Ω, if ω ∈ s then (w ω : ℝ≥0∞) else 0 := by
  rw [weightedMeasure, smul_apply, smul_eq_mul, finset_sum_measure_apply]
  congr 1
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_apply, Pi.one_apply]
  by_cases hω : ω ∈ s <;> simp [hω]

private theorem isFiniteMeasure_weightedMeasure {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype Ω] (w : Ω → ℕ) {N : ℕ} (hN : N ≠ 0) :
    IsFiniteMeasure (weightedMeasure w N) := by
  refine ⟨?_⟩
  rw [weightedMeasure_apply w N Set.univ]
  exact ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hN)))
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp)

private theorem isProbabilityMeasure_weightedMeasure {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype Ω] (w : Ω → ℕ) {N : ℕ} (hN : N ≠ 0)
    (hsum : (∑ ω : Ω, w ω) = N) : IsProbabilityMeasure (weightedMeasure w N) := by
  refine ⟨?_⟩
  rw [weightedMeasure_apply w N Set.univ]
  have hcast : (∑ ω : Ω, if ω ∈ (Set.univ : Set Ω) then (w ω : ℝ≥0∞) else 0) = (N : ℝ≥0∞) := by
    simp only [Set.mem_univ, ↓reduceIte, ← Nat.cast_sum, hsum]
  rw [hcast]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN) (ENNReal.natCast_ne_top N)

private theorem weightedMeasure_real {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype Ω] (w : Ω → ℕ) (N : ℕ) (s : Set Ω)
    [DecidablePred (· ∈ s)] :
    (weightedMeasure w N).real s =
      ((∑ ω : Ω, if ω ∈ s then w ω else 0 : ℕ) : ℝ) / (N : ℝ) := by
  rw [measureReal_def, weightedMeasure_apply w N s, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_inv_mul,
    ENNReal.toReal_sum (fun ω _ ↦ by split_ifs <;> simp)]
  congr 1; rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp

private theorem weightedMeasure_real_eq {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype Ω] (w : Ω → ℕ) (N : ℕ) (s : Set Ω)
    [DecidablePred (· ∈ s)] (a : ℕ) (ha : (∑ ω : Ω, if ω ∈ s then w ω else 0) = a) :
    (weightedMeasure w N).real s = (a : ℝ) / (N : ℝ) := by
  rw [weightedMeasure_real, ha]

private theorem weightedMeasure_real_singleton {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype Ω] (w : Ω → ℕ) (N : ℕ) (ω : Ω) :
    (weightedMeasure w N).real {ω' | ω' = ω} = (w ω : ℝ) / (N : ℝ) := by
  classical rw [weightedMeasure_real]; simp

private theorem integral_weightedMeasure {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype Ω] (w : Ω → ℕ) {N : ℕ} (hN : N ≠ 0) (f : Ω → ℝ) :
    ∫ ω, f ω ∂(weightedMeasure w N) = (∑ ω : Ω, f ω * (w ω : ℝ)) / (N : ℝ) := by
  have : IsFiniteMeasure (weightedMeasure w N) := isFiniteMeasure_weightedMeasure w hN
  have h := integral_comp_eq_sum (μ := weightedMeasure w N) (id : Ω → Ω)
    (fun _ ↦ MeasurableSet.of_discrete) f
  simp only [id_eq, weightedMeasure_real_singleton, mul_div_assoc', ← Finset.sum_div] at h
  exact h

private theorem condProbEvent_weightedMeasure {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype Ω] (w : Ω → ℕ) {N : ℕ} (hN : N ≠ 0)
    (t s : Set Ω) [DecidablePred (· ∈ t)] [DecidablePred (· ∈ s)] :
    condProbEvent (weightedMeasure w N) t s =
      ((∑ ω : Ω, if ω ∈ s ∧ ω ∈ t then w ω else 0 : ℕ) : ℝ) /
      ((∑ ω : Ω, if ω ∈ s then w ω else 0 : ℕ) : ℝ) := by
  rw [condProbEvent_eq_div _ MeasurableSet.of_discrete, weightedMeasure_real,
    weightedMeasure_real, div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hN)]
  rfl

private theorem condProbEvent_weightedMeasure_eq {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype Ω] (w : Ω → ℕ) {N : ℕ} (hN : N ≠ 0)
    (t s : Set Ω) [DecidablePred (· ∈ t)] [DecidablePred (· ∈ s)] (a b : ℕ)
    (ha : (∑ ω : Ω, if ω ∈ s ∧ ω ∈ t then w ω else 0) = a)
    (hb : (∑ ω : Ω, if ω ∈ s then w ω else 0) = b) :
    condProbEvent (weightedMeasure w N) t s = (a : ℝ) / (b : ℝ) := by
  rw [condProbEvent_weightedMeasure w hN, ha, hb]

private theorem condProbEvent_weightedMeasure_pos {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype Ω] (w : Ω → ℕ) {N : ℕ} (hN : N ≠ 0)
    (t s : Set Ω) [DecidablePred (· ∈ t)] [DecidablePred (· ∈ s)]
    (hnum : 0 < ∑ ω : Ω, if ω ∈ s ∧ ω ∈ t then w ω else 0)
    (hden : 0 < ∑ ω : Ω, if ω ∈ s then w ω else 0) :
    0 < condProbEvent (weightedMeasure w N) t s := by
  rw [condProbEvent_weightedMeasure w hN]
  exact div_pos (Nat.cast_pos.mpr hnum) (Nat.cast_pos.mpr hden)

private theorem condExpEvent_weightedMeasure_den {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype Ω] (w : Ω → ℕ) {N : ℕ} (hN : N ≠ 0)
    (f : Ω → ℝ) (s : Set Ω) [DecidablePred (· ∈ s)] (d : ℕ)
    (hd : (∑ ω : Ω, if ω ∈ s then w ω else 0) = d) :
    condExpEvent (weightedMeasure w N) f s =
      (∑ ω : Ω, if ω ∈ s then f ω * (w ω : ℝ) else 0) / (d : ℝ) := by
  rw [condExpEvent_eq_div, ← integral_indicator MeasurableSet.of_discrete,
    integral_weightedMeasure w hN, weightedMeasure_real,
    div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hN), hd]
  congr 1
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ s <;> simp [hω]

private theorem set_bool_cases (u : Set Bool) :
    u = ∅ ∨ u = {true} ∨ u = {false} ∨ u = Set.univ := by
  by_cases ht : true ∈ u <;> by_cases hf : false ∈ u
  · right; right; right; ext b; cases b <;> simp [ht, hf]
  · right; left; ext b; cases b <;> simp [ht, hf]
  · right; right; left; ext b; cases b <;> simp [ht, hf]
  · left; ext b; cases b <;> simp [ht, hf]

private theorem indepFun_bool_of_condProbEvent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {B₁ B₂ : Ω → Bool} {s : Set Ω}
    (h : ∀ b₁ b₂ : Bool, condProbEvent μ {ω | B₁ ω = b₁ ∧ B₂ ω = b₂} s =
      condProbEvent μ {ω | B₁ ω = b₁} s * condProbEvent μ {ω | B₂ ω = b₂} s) :
    ProbabilityTheory.IndepFun B₁ B₂ (μ[|s]) := by
  by_cases hμs : μ s = 0
  · rw [cond_eq_zero_of_meas_eq_zero hμs]
    exact indepFun_iff_measure_inter_preimage_eq_mul.mpr fun _ _ _ _ ↦ by simp
  · have : IsProbabilityMeasure (μ[|s]) := cond_isProbabilityMeasure hμs
    have h_meas : ∀ b₁ b₂ : Bool, (μ[|s]) (B₁ ⁻¹' {b₁} ∩ B₂ ⁻¹' {b₂}) =
        (μ[|s]) (B₁ ⁻¹' {b₁}) * (μ[|s]) (B₂ ⁻¹' {b₂}) := fun b₁ b₂ ↦ by
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
      have hb := h b₁ b₂
      rw [condProbEvent_def, condProbEvent_def, condProbEvent_def, measureReal_def,
        measureReal_def, measureReal_def] at hb
      exact hb
    refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun u v _ _ ↦ ?_
    rcases set_bool_cases u with rfl | rfl | rfl | rfl <;>
      rcases set_bool_cases v with rfl | rfl | rfl | rfl <;>
      simp only [Set.preimage_empty, Set.preimage_univ, Set.empty_inter, Set.inter_empty,
        Set.univ_inter, Set.inter_univ, measure_empty, measure_univ, zero_mul, mul_zero,
        one_mul, mul_one, h_meas]

private theorem indepFun_bool_of_weightedMeasure {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype Ω] (w : Ω → ℕ) {N : ℕ} (hN : N ≠ 0)
    (B₁ B₂ : Ω → Bool) (s : Set Ω) [DecidablePred (· ∈ s)]
    (h : ∀ b₁ b₂ : Bool,
      (∑ ω : Ω, if ω ∈ s ∧ B₁ ω = b₁ ∧ B₂ ω = b₂ then w ω else 0) *
        (∑ ω : Ω, if ω ∈ s then w ω else 0) =
      (∑ ω : Ω, if ω ∈ s ∧ B₁ ω = b₁ then w ω else 0) *
        (∑ ω : Ω, if ω ∈ s ∧ B₂ ω = b₂ then w ω else 0)) :
    ProbabilityTheory.IndepFun B₁ B₂ ((weightedMeasure w N)[|s]) := by
  have : IsFiniteMeasure (weightedMeasure w N) := isFiniteMeasure_weightedMeasure w hN
  refine indepFun_bool_of_condProbEvent fun b₁ b₂ ↦ ?_
  rw [condProbEvent_weightedMeasure w hN, condProbEvent_weightedMeasure w hN,
    condProbEvent_weightedMeasure w hN]
  simp only [Set.mem_ofPred_eq]
  set d := ∑ ω : Ω, if ω ∈ s then w ω else 0
  by_cases hd : d = 0
  · simp [hd]
  · have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    rw [div_mul_div_comm, div_eq_div_iff hd' (mul_ne_zero hd' hd')]
    have hcast : ((∑ ω : Ω, if ω ∈ s ∧ B₁ ω = b₁ ∧ B₂ ω = b₂ then w ω else 0 : ℕ) : ℝ) *
        (d : ℝ) = ((∑ ω : Ω, if ω ∈ s ∧ B₁ ω = b₁ then w ω else 0 : ℕ) : ℝ) *
        ((∑ ω : Ω, if ω ∈ s ∧ B₂ ω = b₂ then w ω else 0 : ℕ) : ℝ) := by
      exact_mod_cast h b₁ b₂
    calc _ = ((∑ ω : Ω, if ω ∈ s ∧ B₁ ω = b₁ ∧ B₂ ω = b₂ then w ω else 0 : ℕ) : ℝ) *
            (d : ℝ) * (d : ℝ) := by ring
      _ = ((∑ ω : Ω, if ω ∈ s ∧ B₁ ω = b₁ then w ω else 0 : ℕ) : ℝ) *
            ((∑ ω : Ω, if ω ∈ s ∧ B₂ ω = b₂ then w ω else 0 : ℕ) : ℝ) * (d : ℝ) := by
          rw [hcast]

private theorem indepFun_real_bool_of_weightedMeasure {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype Ω] (w : Ω → ℕ) {N : ℕ} (hN : N ≠ 0)
    (φ : Bool → ℝ) (B₁ B₂ : Ω → Bool) (s : Set Ω) [DecidablePred (· ∈ s)]
    (h : ∀ b₁ b₂ : Bool,
      (∑ ω : Ω, if ω ∈ s ∧ B₁ ω = b₁ ∧ B₂ ω = b₂ then w ω else 0) *
        (∑ ω : Ω, if ω ∈ s then w ω else 0) =
      (∑ ω : Ω, if ω ∈ s ∧ B₁ ω = b₁ then w ω else 0) *
        (∑ ω : Ω, if ω ∈ s ∧ B₂ ω = b₂ then w ω else 0)) :
    ProbabilityTheory.IndepFun (fun ω ↦ φ (B₁ ω)) B₂ ((weightedMeasure w N)[|s]) :=
  (indepFun_bool_of_weightedMeasure w hN B₁ B₂ s h).comp Measurable.of_discrete measurable_id

private theorem indepFun_of_const_left_on {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} [IsFiniteMeasure μ]
    {V₁ : Ω → α} {V₂ : Ω → β} {s : Set Ω} (hs : MeasurableSet s)
    (a₀ : α) (hconst : ∀ ω ∈ s, V₁ ω = a₀) : ProbabilityTheory.IndepFun V₁ V₂ (μ[|s]) := by
  have : IsZeroOrProbabilityMeasure (μ[|s]) := by
    by_cases hμs : μ s = 0
    · rw [cond_eq_zero_of_meas_eq_zero hμs]; infer_instance
    · have : IsProbabilityMeasure (μ[|s]) := cond_isProbabilityMeasure hμs; infer_instance
  exact (indepFun_const_left a₀ V₂).congr
    (ae_cond_of_forall_mem hs fun ω hω ↦ (hconst ω hω).symm) Filter.EventuallyEq.rfl

private theorem outcomeProxyMinRatio_bool {Ω 𝒳 : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → Bool) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (x : 𝒳) :
    outcomeProxyMinRatio μ W A X a x =
      min (condProbEvent μ {ω | W ω = false} {ω | A ω = !a ∧ X ω = x} /
            condProbEvent μ {ω | W ω = false} {ω | A ω = a ∧ X ω = x})
          (condProbEvent μ {ω | W ω = true} {ω | A ω = !a ∧ X ω = x} /
            condProbEvent μ {ω | W ω = true} {ω | A ω = a ∧ X ω = x}) := by
  rw [outcomeProxyMinRatio_def]
  have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
  simp [hu]

private theorem outcomeProxyMaxRatio_bool {Ω 𝒳 : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → Bool) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (x : 𝒳) :
    outcomeProxyMaxRatio μ W A X a x =
      max (condProbEvent μ {ω | W ω = false} {ω | A ω = !a ∧ X ω = x} /
            condProbEvent μ {ω | W ω = false} {ω | A ω = a ∧ X ω = x})
          (condProbEvent μ {ω | W ω = true} {ω | A ω = !a ∧ X ω = x} /
            condProbEvent μ {ω | W ω = true} {ω | A ω = a ∧ X ω = x}) := by
  rw [outcomeProxyMaxRatio_def]
  have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
  simp [hu]

private theorem sum_bool₂ (f : Bool × Bool → ℝ) : (∑ ω : Bool × Bool, f ω) =
    f (true, true) + f (true, false) + f (false, true) + f (false, false) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]; ring

private theorem sum_bool₃ (f : Bool × Bool × Bool → ℝ) : (∑ ω : Bool × Bool × Bool, f ω) =
    f (true, true, true) + f (true, true, false) + f (true, false, true) +
    f (true, false, false) + f (false, true, true) + f (false, true, false) +
    f (false, false, true) + f (false, false, false) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]; ring

private theorem sum_bool₄ (f : Bool × Bool × Bool × Bool → ℝ) :
    (∑ ω : Bool × Bool × Bool × Bool, f ω) =
      f (true, true, true, true) + f (true, true, true, false) +
      f (true, true, false, true) + f (true, true, false, false) +
      f (true, false, true, true) + f (true, false, true, false) +
      f (true, false, false, true) + f (true, false, false, false) +
      f (false, true, true, true) + f (false, true, true, false) +
      f (false, true, false, true) + f (false, true, false, false) +
      f (false, false, true, true) + f (false, false, true, false) +
      f (false, false, false, true) + f (false, false, false, false) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]; ring

end FiniteWeightedMeasureHelpers

section ErrataCounterexamples

/-- Counterexample showing that under `IsMediationPairwiseUnconfounded` together with
`IsHiddenMediatorModel`, `IsMediatorOutcomeProxy`, and `HasMediatorBridgeFunction`,
`mediationProxyLowerBound` can strictly exceed $\mathbb{E}[Y^{(1, M^{(0)})}]$ when sequential
ignorability `IsMediationSequentialIgnorability` is omitted: on
$\Omega = \mathrm{Bool} \times \mathrm{Bool}$ with uniform probability measure and
$Y^{(a, m)}(\omega) = \mathbf{1}_{\{(\omega_1 == \omega_2) == m\}}$, we have
$\mathbb{E}[Y^{(1, M^{(0)})}] = 1/2$ whereas `mediationProxyLowerBound` equals $1$. -/
theorem errata_mediation_pairwise_counterexample :
    let X : Bool × Bool → Unit := fun _ ↦ ()
    let A : Bool × Bool → Bool := fun ω ↦ ω.1
    let Mpot : Bool → Bool × Bool → Bool := fun _ ω ↦ ω.2
    let M : Bool × Bool → Bool := fun ω ↦ ω.2
    let W : Bool × Bool → Bool := fun ω ↦ ω.2
    let Ymed : Bool → Bool → Bool × Bool → ℝ :=
      fun _ m ω ↦ if ((ω.1 == ω.2) == m) then 1 else 0
    let Y : Bool × Bool → ℝ := fun ω ↦ Ymed (A ω) (M ω) ω
    ∃ μ : Measure (Bool × Bool),
      IsProbabilityMeasure μ ∧ (∀ a m ω, Ymed a m ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) ∧ IsHiddenMediatorModel μ Ymed Y Mpot M A X ∧
      IsMediationPairwiseUnconfounded μ Ymed Mpot A X ∧ IsMediatorOutcomeProxy μ W A X M ∧
      HasMediatorBridgeFunction μ Y W A X M ∧
      (∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = true ∧ X ω = x}) ∧
      crossPotentialOutcomeMean μ Ymed Mpot true false = 1 / 2 ∧
      mediationProxyLowerBound μ Y W A X 0 = 1 ∧
      ¬(mediationProxyLowerBound μ Y W A X 0 ≤
        crossPotentialOutcomeMean μ Ymed Mpot true false) := by
  classical
  intro X A Mpot M W Ymed Y
  let w : Bool × Bool → ℕ := fun _ ↦ 1
  have hProb : IsProbabilityMeasure (weightedMeasure w 4) :=
    isProbabilityMeasure_weightedMeasure w (by decide) (by decide)
  refine ⟨weightedMeasure w 4, hProb,
    fun a m ω ↦ by dsimp only [Ymed]; split_ifs <;> simp,
    fun ω ↦ by dsimp only [Y, Ymed]; split_ifs <;> simp, ?_⟩
  have hCross : crossPotentialOutcomeMean (weightedMeasure w 4) Ymed Mpot true false = 1 / 2 := by
    rw [crossPotentialOutcomeMean_def, integral_weightedMeasure w (by decide), sum_bool₂]
    simp only [Ymed, Mpot, w, Nat.cast_one, mul_one]; norm_num
  have hLow : mediationProxyLowerBound (weightedMeasure w 4) Y W A X 0 = 1 := by
    rw [mediationProxyLowerBound_def]
    dsimp only [X]
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul,
      outcomeProxyMinRatio_bool,
      condProbEvent_weightedMeasure_eq w (by decide) _ _ 1 2 (by decide) (by decide),
      condProbEvent_weightedMeasure_eq w (by decide) _ _ 1 2 (by decide) (by decide),
      condProbEvent_weightedMeasure_eq w (by decide) _ _ 1 2 (by decide) (by decide),
      condProbEvent_weightedMeasure_eq w (by decide) _ _ 1 2 (by decide) (by decide),
      condExpEvent_weightedMeasure_den w (by decide) _ _ 2 (by decide), sum_bool₂]
    simp only [Y, Ymed, A, M, w, Set.mem_ofPred_eq, Nat.cast_one, mul_one]; norm_num
  refine ⟨⟨fun m a x _ ↦ by
      cases m <;> cases a <;> cases x <;>
        exact condProbEvent_weightedMeasure_pos w (by decide) _ _ (by decide) (by decide),
    fun a x _ ↦ by
      cases a <;> cases x <;>
        exact condProbEvent_weightedMeasure_pos w (by decide) _ _ (by decide) (by decide),
    fun _ _ _ ↦ rfl, fun _ _ _ ha hm ↦ by dsimp only [Y]; rw [ha, hm]⟩, ?_,
    isMediatorOutcomeProxy_iff.mpr (condIndepGiven_iff.mpr fun ⟨_, m⟩ ↦
      indepFun_of_const_left_on MeasurableSet.of_discrete m fun _ hω ↦ (Prod.mk.inj hω).2),
    hasMediatorBridgeFunction_iff.mpr ⟨fun _ _ ↦ 1, isMediatorBridgeFunction_iff.mpr
      ⟨fun _ _ ↦ by norm_num, fun x m ↦ by
        cases x; cases m <;>
          (rw [condExpEvent_weightedMeasure_den w (by decide) _ _ 1 (by decide),
            condExpEvent_weightedMeasure_den w (by decide) _ _ 2 (by decide),
            sum_bool₂, sum_bool₂]
           simp only [Y, Ymed, A, M, X, w, Set.mem_ofPred_eq, Nat.cast_one, mul_one]; norm_num)⟩⟩,
    fun w' x ↦ by
      cases w' <;> cases x <;>
        exact condProbEvent_weightedMeasure_pos w (by decide) _ _ (by decide) (by decide),
    hCross, hLow, by rw [hLow, hCross]; norm_num⟩
  refine ⟨fun a m ↦ condIndepGiven_iff.mpr fun x ↦ ?_,
    fun a ↦ condIndepGiven_iff.mpr fun x ↦ ?_,
    fun a a' m ↦ condIndepGiven_iff.mpr fun x ↦ ?_⟩
  · cases x
    refine indepFun_real_bool_of_weightedMeasure w (by decide) (fun b ↦ if b then 1 else 0)
      (fun ω : Bool × Bool ↦ (ω.1 == ω.2) == m) A _ ?_
    cases m <;> decide
  · cases x
    exact indepFun_bool_of_weightedMeasure w (by decide) (Mpot a) A _ (by decide)
  · cases x
    refine indepFun_real_bool_of_weightedMeasure w (by decide) (fun b ↦ if b then 1 else 0)
      (fun ω : Bool × Bool ↦ (ω.1 == ω.2) == m) (Mpot a') _ ?_
    cases m <;> decide

/-- Counterexample showing that under `IsFrontDoorPairwiseUnconfounded` together with
`IsHiddenMediatorModel`, `IsMediatorOutcomeProxy`, and `HasFrontDoorBridgeFunction`,
`frontDoorProxyUpperBound` can be strictly smaller than $\mathbb{E}[Y^{(A=1)}]$ when cross-world
mediator independence `IsFrontDoorUnconfounded` is omitted: on
$\Omega = \mathrm{Bool} \times \mathrm{Bool} \times \mathrm{Bool}$ with uniform probability
measure, $A(\omega) = \omega_1$, $M^{(0)}(\omega) = \omega_{21}$, $M^{(1)}(\omega) = \omega_{22}$,
$W = M$, and $Y^{(a, m)}(\omega) = \mathbf{1}_{\{\neg \omega_1 \land (\omega_{22} == m)\}}$, we
have $\mathbb{E}[Y^{(A=1)}] = 1/2$ whereas `frontDoorProxyUpperBound` equals $1/4$. -/
theorem errata_frontDoor_pairwise_counterexample :
    let X : Bool × Bool × Bool → Unit := fun _ ↦ ()
    let A : Bool × Bool × Bool → Bool := fun ω ↦ ω.1
    let Mpot : Bool → Bool × Bool × Bool → Bool := fun a ω ↦ if a then ω.2.2 else ω.2.1
    let M : Bool × Bool × Bool → Bool := fun ω ↦ if ω.1 then ω.2.2 else ω.2.1
    let W : Bool × Bool × Bool → Bool := M
    let Ymed : Bool → Bool → Bool × Bool × Bool → ℝ :=
      fun _ m ω ↦ if (!ω.1 && (ω.2.2 == m)) then 1 else 0
    let Y : Bool × Bool × Bool → ℝ := fun ω ↦ Ymed (A ω) (M ω) ω
    ∃ μ : Measure (Bool × Bool × Bool),
      IsProbabilityMeasure μ ∧ (∀ a m ω, Ymed a m ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) ∧ IsHiddenMediatorModel μ Ymed Y Mpot M A X ∧
      IsMediatorOutcomeProxy μ W A X M ∧ IsFrontDoorPairwiseUnconfounded μ Ymed Mpot M A X ∧
      HasFrontDoorBridgeFunction μ Y W A X M ∧
      (∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = false ∧ X ω = x}) ∧
      marginalPotentialOutcomeMean μ (composedPotentialOutcome Ymed Mpot) true = 1 / 2 ∧
      frontDoorProxyUpperBound μ Y W A X true 1 = 1 / 4 ∧
      ¬(marginalPotentialOutcomeMean μ (composedPotentialOutcome Ymed Mpot) true ≤
        frontDoorProxyUpperBound μ Y W A X true 1) := by
  classical
  intro X A Mpot M W Ymed Y
  let w : Bool × Bool × Bool → ℕ := fun _ ↦ 1
  have hProb : IsProbabilityMeasure (weightedMeasure w 8) :=
    isProbabilityMeasure_weightedMeasure w (by decide) (by decide)
  refine ⟨weightedMeasure w 8, hProb,
    fun a m ω ↦ by dsimp only [Ymed]; split_ifs <;> simp,
    fun ω ↦ by dsimp only [Y, Ymed]; split_ifs <;> simp, ?_⟩
  have hMarg : marginalPotentialOutcomeMean (weightedMeasure w 8)
      (composedPotentialOutcome Ymed Mpot) true = 1 / 2 := by
    rw [marginalPotentialOutcomeMean_def, integral_weightedMeasure w (by decide), sum_bool₃]
    simp only [composedPotentialOutcome_apply, Ymed, Mpot, w, Nat.cast_one, mul_one]; norm_num
  have hMaxR : outcomeProxyMaxRatio (weightedMeasure w 8) W A X false () = 1 := by
    rw [outcomeProxyMaxRatio_bool,
      condProbEvent_weightedMeasure_eq w (by decide) _ _ 2 4 (by decide) (by decide),
      condProbEvent_weightedMeasure_eq w (by decide) _ _ 2 4 (by decide) (by decide),
      condProbEvent_weightedMeasure_eq w (by decide) _ _ 2 4 (by decide) (by decide),
      condProbEvent_weightedMeasure_eq w (by decide) _ _ 2 4 (by decide) (by decide)]
    norm_num
  have hUp : frontDoorProxyUpperBound (weightedMeasure w 8) Y W A X true 1 = 1 / 4 := by
    rw [frontDoorProxyUpperBound_def, Bool.not_true]
    dsimp only [X]
    rw [hMaxR,
      integral_weightedMeasure w (by decide), integral_weightedMeasure w (by decide),
      weightedMeasure_real_eq w 8 _ 4 (by decide), sum_bool₃, sum_bool₃]
    simp only [Y, Ymed, A, M, w, Set.indicator_apply, Set.mem_ofPred_eq, Nat.cast_one,
      mul_one, one_mul]
    norm_num
  refine ⟨⟨fun m a x _ ↦ by
      cases m <;> cases a <;> cases x <;>
        exact condProbEvent_weightedMeasure_pos w (by decide) _ _ (by decide) (by decide),
    fun a x _ ↦ by
      cases a <;> cases x <;>
        exact condProbEvent_weightedMeasure_pos w (by decide) _ _ (by decide) (by decide),
    fun _ _ ha ↦ by dsimp only [Mpot, M]; dsimp only [A] at ha; rw [ha],
    fun _ _ _ ha hm ↦ by dsimp only [Y]; rw [ha, hm]⟩,
    isMediatorOutcomeProxy_iff.mpr (condIndepGiven_iff.mpr fun ⟨_, m⟩ ↦
      indepFun_of_const_left_on MeasurableSet.of_discrete m fun _ hω ↦ (Prod.mk.inj hω).2),
    ?_,
    hasFrontDoorBridgeFunction_iff.mpr ⟨fun _ a _ ↦ if a then 0 else 1 / 2,
      isFrontDoorBridgeFunction_iff.mpr ⟨fun _ a _ ↦ by cases a <;> norm_num, fun a x m ↦ by
        cases a <;> cases x <;> cases m <;>
          (rw [condExpEvent_weightedMeasure_den w (by decide) _ _ 2 (by decide),
            condExpEvent_weightedMeasure_den w (by decide) _ _ 2 (by decide),
            sum_bool₃, sum_bool₃]
           simp only [Y, Ymed, A, M, X, w, Set.mem_ofPred_eq, Nat.cast_one, mul_one]; norm_num)⟩⟩,
    fun w' x ↦ by
      cases w' <;> cases x <;>
        exact condProbEvent_weightedMeasure_pos w (by decide) _ _ (by decide) (by decide),
    hMarg, hUp, by rw [hMarg, hUp]; norm_num⟩
  refine ⟨fun a ↦ condIndepGiven_iff.mpr fun x ↦ ?_,
    fun m ↦ condIndepGiven_iff.mpr fun ⟨a, x⟩ ↦ ?_,
    fun _ _ _ ↦ by simp only [mediatorOnlyPotentialOutcome_apply, Ymed]⟩
  · cases x
    refine indepFun_bool_of_weightedMeasure w (by decide) (Mpot a) A _ ?_
    cases a <;> decide
  · cases x
    have hEq : mediatorOnlyPotentialOutcome Ymed A m =
        fun ω ↦ (fun b ↦ if b then (1 : ℝ) else 0) (!ω.1 && (ω.2.2 == m)) := by
      ext ω; exact mediatorOnlyPotentialOutcome_apply _ _ _ _
    rw [hEq]
    refine indepFun_real_bool_of_weightedMeasure w (by decide) (fun b ↦ if b then 1 else 0)
      (fun ω : Bool × Bool × Bool ↦ !ω.1 && (ω.2.2 == m)) M _ ?_
    cases m <;> cases a <;> decide

end ErrataCounterexamples

section NonDegenerateWitnesses

private def medWeightNum (ω : Bool × Bool × Bool × Bool) : ℕ :=
  (if ω.2.1 then 2 else 3) * (if ω.2.2.1 then 3 else 2) *
    (if ω.2.2.2 == (if ω.1 then ω.2.2.1 else ω.2.1) then 3 else 1)

private noncomputable def medMeasure : Measure (Bool × Bool × Bool × Bool) :=
  weightedMeasure medWeightNum 200

/-- Non-degenerate 16-state intended-domain mediation witness on
$\Omega = \mathrm{Bool}^4$ with genuinely noisy proxy ($p(W \ne M) = 1/4 > 0$), non-zero
$\mathrm{NDE} = 1$ and $\mathrm{NIE} = 2/5$, jointly satisfying all hypotheses of
`mediationProxy_crossPotentialOutcomeMean_bounds` and witnessing strictly informative bounds
$2 < 144/55 \le \mathbb{E}[Y^{(1, M^{(0)})}] = 14/5 \le 176/45 < 4$. -/
theorem exists_nondegenerate_mediation_model :
    let X : Bool × Bool × Bool × Bool → Unit := fun _ ↦ ()
    let A : Bool × Bool × Bool × Bool → Bool := fun ω ↦ ω.1
    let Mpot : Bool → Bool × Bool × Bool × Bool → Bool := fun a ω ↦ if a then ω.2.2.1 else ω.2.1
    let M : Bool × Bool × Bool × Bool → Bool := fun ω ↦ Mpot (A ω) ω
    let W : Bool × Bool × Bool × Bool → Bool := fun ω ↦ ω.2.2.2
    let Ymed : Bool → Bool → Bool × Bool × Bool × Bool → ℝ :=
      fun a m _ ↦ if a then (if m then (4 : ℝ) else 2) else (if m then 3 else 1)
    let Y : Bool × Bool × Bool × Bool → ℝ := fun ω ↦ Ymed (A ω) (M ω) ω
    ∃ μ : Measure (Bool × Bool × Bool × Bool),
      IsProbabilityMeasure μ ∧
      IsHiddenMediatorModel μ Ymed Y Mpot M A X ∧
      IsMediationSequentialIgnorability μ Ymed Mpot A X ∧
      IsMediatorOutcomeProxy μ W A X M ∧
      HasMediatorBridgeFunction μ Y W A X M ∧
      (∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = true ∧ X ω = x}) ∧
      0 < condProbEvent μ {ω | W ω ≠ M ω} Set.univ ∧
      Papers.arxiv_2304_04374.naturalDirectEffect μ Ymed Mpot = 1 ∧
      Papers.arxiv_2304_04374.naturalIndirectEffect μ Ymed Mpot = 2 / 5 ∧
      crossPotentialOutcomeMean μ Ymed Mpot true false = 14 / 5 ∧
      2 < mediationProxyLowerBound μ Y W A X 2 ∧
      mediationProxyLowerBound μ Y W A X 2 ≤
        crossPotentialOutcomeMean μ Ymed Mpot true false ∧
      crossPotentialOutcomeMean μ Ymed Mpot true false ≤
        mediationProxyUpperBound μ Y W A X 4 ∧
      mediationProxyUpperBound μ Y W A X 4 < 4 := by
  classical
  intro X A Mpot M W Ymed Y
  have hProb : IsProbabilityMeasure medMeasure :=
    isProbabilityMeasure_weightedMeasure medWeightNum (by decide) (by decide)
  have hModel : IsHiddenMediatorModel medMeasure Ymed Y Mpot M A X :=
    ⟨fun m a x _ ↦ by
      cases m <;> cases a <;> cases x <;>
        exact condProbEvent_weightedMeasure_pos medWeightNum (by decide) _ _
          (by decide) (by decide),
    fun a x _ ↦ by
      cases a <;> cases x <;>
        exact condProbEvent_weightedMeasure_pos medWeightNum (by decide) _ _
          (by decide) (by decide),
    fun _ _ ha ↦ by dsimp only [M]; rw [ha],
    fun _ _ _ ha hm ↦ by dsimp only [Y]; rw [ha, hm]⟩
  have hSeq : IsMediationSequentialIgnorability medMeasure Ymed Mpot A X :=
    ⟨⟨fun a m ↦ condIndepGiven_iff.mpr fun _ ↦ indepFun_of_const_left_on MeasurableSet.of_discrete
        (if a then (if m then (4 : ℝ) else 2) else (if m then 3 else 1)) fun _ _ ↦ rfl,
      fun a ↦ condIndepGiven_iff.mpr fun x ↦ by
        cases x
        refine indepFun_bool_of_weightedMeasure medWeightNum (by decide) (Mpot a) A _ ?_
        cases a <;> decide,
      fun a _ m ↦ condIndepGiven_iff.mpr fun _ ↦ indepFun_of_const_left_on
        MeasurableSet.of_discrete
        (if a then (if m then (4 : ℝ) else 2) else (if m then 3 else 1)) fun _ _ ↦ rfl⟩,
      fun a m ↦ condIndepGiven_iff.mpr fun _ ↦ indepFun_of_const_left_on MeasurableSet.of_discrete
        (if a then (if m then (4 : ℝ) else 2) else (if m then 3 else 1)) fun _ _ ↦ rfl⟩
  have hProxy : IsMediatorOutcomeProxy medMeasure W A X M := by
    refine isMediatorOutcomeProxy_iff.mpr (condIndepGiven_iff.mpr fun ⟨x, m⟩ ↦ ?_)
    cases x
    refine indepFun_bool_of_weightedMeasure medWeightNum (by decide) W A _ ?_
    cases m <;> decide
  have hBridge : HasMediatorBridgeFunction medMeasure Y W A X M := by
    refine hasMediatorBridgeFunction_iff.mpr ⟨fun w _ ↦ if w then (5 : ℝ) else 1,
      isMediatorBridgeFunction_iff.mpr ⟨fun w _ ↦ by cases w <;> norm_num, fun x m ↦ ?_⟩⟩
    cases x; cases m
    · rw [medMeasure,
        condExpEvent_weightedMeasure_den medWeightNum (by decide) _ _ 40 (by decide),
        condExpEvent_weightedMeasure_den medWeightNum (by decide) _ _ 100 (by decide),
        sum_bool₄, sum_bool₄]
      simp only [Y, Ymed, M, Mpot, A, W, X, Set.mem_ofPred_eq, medWeightNum]; norm_num
    · rw [medMeasure,
        condExpEvent_weightedMeasure_den medWeightNum (by decide) _ _ 60 (by decide),
        condExpEvent_weightedMeasure_den medWeightNum (by decide) _ _ 100 (by decide),
        sum_bool₄, sum_bool₄]
      simp only [Y, Ymed, M, Mpot, A, W, X, Set.mem_ofPred_eq, medWeightNum]; norm_num
  have hposW : ∀ w x, 0 < condProbEvent medMeasure {ω | W ω = w} {ω | A ω = true ∧ X ω = x} :=
    fun w x ↦ by
      cases w <;> cases x <;>
        exact condProbEvent_weightedMeasure_pos medWeightNum (by decide) _ _ (by decide) (by decide)
  have hNoisy : 0 < condProbEvent medMeasure {ω | W ω ≠ M ω} Set.univ :=
    condProbEvent_weightedMeasure_pos medWeightNum (by decide) _ _ (by decide) (by decide)
  have h11 : crossPotentialOutcomeMean medMeasure Ymed Mpot true true = 16 / 5 := by
    rw [crossPotentialOutcomeMean_def, medMeasure,
      integral_weightedMeasure medWeightNum (by decide), sum_bool₄]
    simp only [Ymed, Mpot, medWeightNum]; norm_num
  have h10 : crossPotentialOutcomeMean medMeasure Ymed Mpot true false = 14 / 5 := by
    rw [crossPotentialOutcomeMean_def, medMeasure,
      integral_weightedMeasure medWeightNum (by decide), sum_bool₄]
    simp only [Ymed, Mpot, medWeightNum]; norm_num
  have h00 : crossPotentialOutcomeMean medMeasure Ymed Mpot false false = 9 / 5 := by
    rw [crossPotentialOutcomeMean_def, medMeasure,
      integral_weightedMeasure medWeightNum (by decide), sum_bool₄]
    simp only [Ymed, Mpot, medWeightNum]; norm_num
  have hNDE : Papers.arxiv_2304_04374.naturalDirectEffect medMeasure Ymed Mpot = 1 := by
    rw [Papers.arxiv_2304_04374.naturalDirectEffect_def, h10, h00]; norm_num
  have hNIE : Papers.arxiv_2304_04374.naturalIndirectEffect medMeasure Ymed Mpot = 2 / 5 := by
    rw [Papers.arxiv_2304_04374.naturalIndirectEffect_def, h11, h10]; norm_num
  have hBounds := mediationProxy_crossPotentialOutcomeMean_bounds (yMin := 2) (yMax := 4)
    hModel hSeq hProxy hBridge Measurable.of_discrete (fun _ ↦ Measurable.of_discrete)
    (fun _ ↦ Measurable.of_discrete) (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete)
    (fun _ ↦ MeasurableSet.of_discrete)
    (fun m _ ↦ by cases m <;> dsimp only [Ymed] <;> norm_num)
    (fun m _ ↦ by cases m <;> dsimp only [Ymed] <;> norm_num) hposW
  have hMinR : outcomeProxyMinRatio medMeasure W A X true () = 9 / 11 := by
    rw [outcomeProxyMinRatio_bool, medMeasure,
      condProbEvent_weightedMeasure_eq medWeightNum (by decide) _ _ 55 100 (by decide) (by decide),
      condProbEvent_weightedMeasure_eq medWeightNum (by decide) _ _ 45 100 (by decide) (by decide),
      condProbEvent_weightedMeasure_eq medWeightNum (by decide) _ _ 45 100 (by decide) (by decide),
      condProbEvent_weightedMeasure_eq medWeightNum (by decide) _ _ 55 100 (by decide) (by decide)]
    norm_num
  have hMaxR : outcomeProxyMaxRatio medMeasure W A X true () = 11 / 9 := by
    rw [outcomeProxyMaxRatio_bool, medMeasure,
      condProbEvent_weightedMeasure_eq medWeightNum (by decide) _ _ 55 100 (by decide) (by decide),
      condProbEvent_weightedMeasure_eq medWeightNum (by decide) _ _ 45 100 (by decide) (by decide),
      condProbEvent_weightedMeasure_eq medWeightNum (by decide) _ _ 45 100 (by decide) (by decide),
      condProbEvent_weightedMeasure_eq medWeightNum (by decide) _ _ 55 100 (by decide) (by decide)]
    norm_num
  have hEY1 : condExpEvent medMeasure Y {ω | A ω = true} = 16 / 5 := by
    rw [medMeasure,
      condExpEvent_weightedMeasure_den medWeightNum (by decide) _ _ 100 (by decide), sum_bool₄]
    simp only [Y, Ymed, M, Mpot, A, Set.mem_ofPred_eq, medWeightNum]; norm_num
  have hLow : 2 < mediationProxyLowerBound medMeasure Y W A X 2 := by
    rw [mediationProxyLowerBound_def]
    have hset : {ω' | A ω' = true ∧ () = ()} = {ω' | A ω' = true} := by ext; simp
    dsimp only [X]
    rw [hMinR, hset, hEY1, integral_const, smul_eq_mul, probReal_univ, one_mul]
    norm_num
  have hUp : mediationProxyUpperBound medMeasure Y W A X 4 < 4 := by
    rw [mediationProxyUpperBound_def]
    have hset : {ω' | A ω' = true ∧ () = ()} = {ω' | A ω' = true} := by ext; simp
    dsimp only [X]
    rw [hMaxR, hset, hEY1, integral_const, smul_eq_mul, probReal_univ, one_mul]
    norm_num
  exact ⟨medMeasure, hProb, hModel, hSeq, hProxy, hBridge, hposW, hNoisy, hNDE, hNIE, h10,
    hLow, hBounds.1, hBounds.2, hUp⟩

private def fdWeightNum (ω : Bool × Bool × Bool × Bool) : ℕ :=
  (if ω.2.1 == ω.1 then 3 else 2) * (if ω.2.2.1 then 3 else 2) *
    (if ω.2.2.2 == (if ω.2.1 then ω.2.2.1 else !ω.2.2.1) then 3 else 1)

private noncomputable def fdMeasure : Measure (Bool × Bool × Bool × Bool) :=
  weightedMeasure fdWeightNum 200

/-- Non-degenerate 16-state genuinely confounded front-door witness on
$\Omega = \mathrm{Bool}^4$ with latent confounder $U = \omega_1$ causing
$\mathbb{E}[Y \mid A = 1] = 19/5 \ne 37/10 = \mathbb{E}[Y^{(A=1)}]$, noisy proxy
($p(W \ne M) = 1/4 > 0$), non-zero $\mathrm{ATE} = 2/5$, jointly satisfying all hypotheses of
`frontDoorProxy_marginalPotentialOutcomeMean_bounds` and witnessing strictly informative bounds
$29/10 < 353/110 \le \mathbb{E}[Y^{(A=1)}] = 37/10 \le 347/90 < 44/10$ improving on the no-proxy
bounds. -/
theorem exists_nondegenerate_frontDoor_model :
    let X : Bool × Bool × Bool × Bool → Unit := fun _ ↦ ()
    let A : Bool × Bool × Bool × Bool → Bool := fun ω ↦ ω.2.1
    let Mpot : Bool → Bool × Bool × Bool × Bool → Bool :=
      fun a ω ↦ if a then ω.2.2.1 else !ω.2.2.1
    let M : Bool × Bool × Bool × Bool → Bool := fun ω ↦ Mpot (A ω) ω
    let W : Bool × Bool × Bool × Bool → Bool := fun ω ↦ ω.2.2.2
    let Ymed : Bool → Bool → Bool × Bool × Bool × Bool → ℝ :=
      fun _ m ω ↦ (2 : ℝ) + (if m then 2 else 0) + (if ω.1 then 1 else 0)
    let Y : Bool × Bool × Bool × Bool → ℝ := fun ω ↦ Ymed (A ω) (M ω) ω
    ∃ μ : Measure (Bool × Bool × Bool × Bool),
      IsProbabilityMeasure μ ∧
      IsHiddenMediatorModel μ Ymed Y Mpot M A X ∧
      IsMediatorOutcomeProxy μ W A X M ∧
      IsFrontDoorUnconfounded μ Ymed Mpot M A X ∧
      HasFrontDoorBridgeFunction μ Y W A X M ∧
      (∀ a w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = !a ∧ X ω = x}) ∧
      condExpEvent μ Y {ω | A ω = true} = 19 / 5 ∧
      marginalPotentialOutcomeMean μ (composedPotentialOutcome Ymed Mpot) true = 37 / 10 ∧
      condExpEvent μ Y {ω | A ω = true} ≠
        marginalPotentialOutcomeMean μ (composedPotentialOutcome Ymed Mpot) true ∧
      0 < condProbEvent μ {ω | W ω ≠ M ω} Set.univ ∧
      averageTreatmentEffect μ (composedPotentialOutcome Ymed Mpot) = 2 / 5 ∧
      (∀ a : Bool,
        frontDoorProxyLowerBound μ Y W A X a 2 ≤
          marginalPotentialOutcomeMean μ (composedPotentialOutcome Ymed Mpot) a ∧
        marginalPotentialOutcomeMean μ (composedPotentialOutcome Ymed Mpot) a ≤
          frontDoorProxyUpperBound μ Y W A X a 5) ∧
      29 / 10 < frontDoorProxyLowerBound μ Y W A X true 2 ∧
      frontDoorProxyUpperBound μ Y W A X true 5 < 44 / 10 := by
  classical
  intro X A Mpot M W Ymed Y
  have hProb : IsProbabilityMeasure fdMeasure :=
    isProbabilityMeasure_weightedMeasure fdWeightNum (by decide) (by decide)
  have hModel : IsHiddenMediatorModel fdMeasure Ymed Y Mpot M A X :=
    ⟨fun m a x _ ↦ by
      cases m <;> cases a <;> cases x <;>
        exact condProbEvent_weightedMeasure_pos fdWeightNum (by decide) _ _ (by decide) (by decide),
    fun a x _ ↦ by
      cases a <;> cases x <;>
        exact condProbEvent_weightedMeasure_pos fdWeightNum (by decide) _ _ (by decide) (by decide),
    fun _ _ ha ↦ by dsimp only [M]; rw [ha],
    fun _ _ _ ha hm ↦ by dsimp only [Y]; rw [ha, hm]⟩
  have hProxy : IsMediatorOutcomeProxy fdMeasure W A X M := by
    refine isMediatorOutcomeProxy_iff.mpr (condIndepGiven_iff.mpr fun ⟨x, m⟩ ↦ ?_)
    cases x
    refine indepFun_bool_of_weightedMeasure fdWeightNum (by decide) W A _ ?_
    cases m <;> decide
  have hFD : IsFrontDoorUnconfounded fdMeasure Ymed Mpot M A X := by
    have hMedOnly : ∀ m : Bool, mediatorOnlyPotentialOutcome Ymed A m =
        fun ω : Bool × Bool × Bool × Bool ↦
          (fun u ↦ (2 : ℝ) + (if m then 2 else 0) + (if u then 1 else 0)) ω.1 := fun m ↦ by
      ext ω; exact mediatorOnlyPotentialOutcome_apply _ _ _ _
    refine ⟨⟨fun a ↦ condIndepGiven_iff.mpr fun x ↦ ?_,
      fun m ↦ condIndepGiven_iff.mpr fun ⟨a, x⟩ ↦ ?_,
      fun _ _ _ ↦ by simp only [mediatorOnlyPotentialOutcome_apply, Ymed]⟩,
      fun a m ↦ condIndepGiven_iff.mpr fun ⟨a', x⟩ ↦ ?_⟩
    · cases x
      refine indepFun_bool_of_weightedMeasure fdWeightNum (by decide) (Mpot a) A _ ?_
      cases a <;> decide
    · cases x; rw [hMedOnly m]
      refine indepFun_real_bool_of_weightedMeasure fdWeightNum (by decide)
        (fun u ↦ (2 : ℝ) + (if m then 2 else 0) + (if u then 1 else 0)) (fun ω ↦ ω.1) M _ ?_
      cases a <;> decide
    · cases x; rw [hMedOnly m]
      refine indepFun_real_bool_of_weightedMeasure fdWeightNum (by decide)
        (fun u ↦ (2 : ℝ) + (if m then 2 else 0) + (if u then 1 else 0))
        (fun ω ↦ ω.1) (Mpot a) _ ?_
      cases a <;> cases a' <;> decide
  have hBridge : HasFrontDoorBridgeFunction fdMeasure Y W A X M := by
    refine hasFrontDoorBridgeFunction_iff.mpr
      ⟨fun w a _ ↦ if a then (if w then (28 : ℝ) / 5 else 8 / 5) else
          (if w then 27 / 5 else 7 / 5),
        isFrontDoorBridgeFunction_iff.mpr
          ⟨fun w a _ ↦ by cases a <;> cases w <;> norm_num, fun a x m ↦ ?_⟩⟩
    cases x; cases a <;> cases m
    · rw [fdMeasure,
        condExpEvent_weightedMeasure_den fdWeightNum (by decide) _ _ 60 (by decide),
        condExpEvent_weightedMeasure_den fdWeightNum (by decide) _ _ 60 (by decide),
        sum_bool₄, sum_bool₄]
      simp only [Y, Ymed, M, Mpot, A, W, X, Set.mem_ofPred_eq, fdWeightNum]; norm_num
    · rw [fdMeasure,
        condExpEvent_weightedMeasure_den fdWeightNum (by decide) _ _ 40 (by decide),
        condExpEvent_weightedMeasure_den fdWeightNum (by decide) _ _ 40 (by decide),
        sum_bool₄, sum_bool₄]
      simp only [Y, Ymed, M, Mpot, A, W, X, Set.mem_ofPred_eq, fdWeightNum]; norm_num
    · rw [fdMeasure,
        condExpEvent_weightedMeasure_den fdWeightNum (by decide) _ _ 40 (by decide),
        condExpEvent_weightedMeasure_den fdWeightNum (by decide) _ _ 40 (by decide),
        sum_bool₄, sum_bool₄]
      simp only [Y, Ymed, M, Mpot, A, W, X, Set.mem_ofPred_eq, fdWeightNum]; norm_num
    · rw [fdMeasure,
        condExpEvent_weightedMeasure_den fdWeightNum (by decide) _ _ 60 (by decide),
        condExpEvent_weightedMeasure_den fdWeightNum (by decide) _ _ 60 (by decide),
        sum_bool₄, sum_bool₄]
      simp only [Y, Ymed, M, Mpot, A, W, X, Set.mem_ofPred_eq, fdWeightNum]; norm_num
  have hposW : ∀ a w x, 0 < condProbEvent fdMeasure {ω | W ω = w} {ω | A ω = !a ∧ X ω = x} :=
    fun a w x ↦ by
      cases a <;> cases w <;> cases x <;>
        exact condProbEvent_weightedMeasure_pos fdWeightNum (by decide) _ _ (by decide) (by decide)
  have hCondY1 : condExpEvent fdMeasure Y {ω | A ω = true} = 19 / 5 := by
    rw [fdMeasure,
      condExpEvent_weightedMeasure_den fdWeightNum (by decide) _ _ 100 (by decide), sum_bool₄]
    simp only [Y, Ymed, M, Mpot, A, Set.mem_ofPred_eq, fdWeightNum]; norm_num
  have hMarg1 : marginalPotentialOutcomeMean fdMeasure
      (composedPotentialOutcome Ymed Mpot) true = 37 / 10 := by
    rw [marginalPotentialOutcomeMean_def, fdMeasure,
      integral_weightedMeasure fdWeightNum (by decide), sum_bool₄]
    simp only [composedPotentialOutcome_apply, Ymed, Mpot, fdWeightNum]; norm_num
  have hMarg0 : marginalPotentialOutcomeMean fdMeasure
      (composedPotentialOutcome Ymed Mpot) false = 33 / 10 := by
    rw [marginalPotentialOutcomeMean_def, fdMeasure,
      integral_weightedMeasure fdWeightNum (by decide), sum_bool₄]
    simp only [composedPotentialOutcome_apply, Ymed, Mpot, fdWeightNum]; norm_num
  have hATE : averageTreatmentEffect fdMeasure (composedPotentialOutcome Ymed Mpot) = 2 / 5 := by
    rw [averageTreatmentEffect_def, hMarg1, hMarg0]; norm_num
  have hNoisy : 0 < condProbEvent fdMeasure {ω | W ω ≠ M ω} Set.univ :=
    condProbEvent_weightedMeasure_pos fdWeightNum (by decide) _ _ (by decide) (by decide)
  have hBounds : ∀ a : Bool,
      frontDoorProxyLowerBound fdMeasure Y W A X a 2 ≤
        marginalPotentialOutcomeMean fdMeasure (composedPotentialOutcome Ymed Mpot) a ∧
      marginalPotentialOutcomeMean fdMeasure (composedPotentialOutcome Ymed Mpot) a ≤
        frontDoorProxyUpperBound fdMeasure Y W A X a 5 := fun a ↦
    frontDoorProxy_marginalPotentialOutcomeMean_bounds (yMin := 2) (yMax := 5)
      hModel hProxy hFD hBridge a Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete (fun _ ↦ Measurable.of_discrete) Integrable.of_finite
      Integrable.of_finite (fun _ ↦ MeasurableSet.of_discrete) (fun _ ↦ MeasurableSet.of_discrete)
      (fun ω ↦ by simp only [composedPotentialOutcome_apply, Ymed]; split_ifs <;> norm_num)
      (fun ω ↦ by simp only [composedPotentialOutcome_apply, Ymed]; split_ifs <;> norm_num)
      (hposW a)
  have hMinR : outcomeProxyMinRatio fdMeasure W A X false () = 9 / 11 := by
    rw [outcomeProxyMinRatio_bool, fdMeasure,
      condProbEvent_weightedMeasure_eq fdWeightNum (by decide) _ _ 45 100 (by decide) (by decide),
      condProbEvent_weightedMeasure_eq fdWeightNum (by decide) _ _ 55 100 (by decide) (by decide),
      condProbEvent_weightedMeasure_eq fdWeightNum (by decide) _ _ 55 100 (by decide) (by decide),
      condProbEvent_weightedMeasure_eq fdWeightNum (by decide) _ _ 45 100 (by decide) (by decide)]
    norm_num
  have hMaxR : outcomeProxyMaxRatio fdMeasure W A X false () = 11 / 9 := by
    rw [outcomeProxyMaxRatio_bool, fdMeasure,
      condProbEvent_weightedMeasure_eq fdWeightNum (by decide) _ _ 45 100 (by decide) (by decide),
      condProbEvent_weightedMeasure_eq fdWeightNum (by decide) _ _ 55 100 (by decide) (by decide),
      condProbEvent_weightedMeasure_eq fdWeightNum (by decide) _ _ 55 100 (by decide) (by decide),
      condProbEvent_weightedMeasure_eq fdWeightNum (by decide) _ _ 45 100 (by decide) (by decide)]
    norm_num
  have hInt1 : (∫ ω, {ω' | A ω' = true}.indicator Y ω ∂fdMeasure) = 19 / 10 := by
    rw [fdMeasure, integral_weightedMeasure fdWeightNum (by decide), sum_bool₄]
    simp only [Y, Ymed, M, Mpot, A, Set.indicator_apply, Set.mem_ofPred_eq, fdWeightNum]; norm_num
  have hInt0 : (∫ ω, {ω' | A ω' = false}.indicator Y ω ∂fdMeasure) = 8 / 5 := by
    rw [fdMeasure, integral_weightedMeasure fdWeightNum (by decide), sum_bool₄]
    simp only [Y, Ymed, M, Mpot, A, Set.indicator_apply, Set.mem_ofPred_eq, fdWeightNum]; norm_num
  have hP0 : fdMeasure.real {ω | A ω = false} = 1 / 2 := by
    rw [fdMeasure, weightedMeasure_real_eq fdWeightNum 200 _ 100 (by decide)]; norm_num
  have hLow : 29 / 10 < frontDoorProxyLowerBound fdMeasure Y W A X true 2 := by
    rw [frontDoorProxyLowerBound_def, Bool.not_true]
    simp only [X, hMinR, hInt1, hP0]
    have hmul : (∫ ω, {ω' | A ω' = false}.indicator (fun ω' ↦ (9 / 11 : ℝ) * Y ω') ω ∂fdMeasure) =
        9 / 11 * (8 / 5) := by
      simp_rw [Set.indicator_const_mul, integral_const_mul, hInt0]
    rw [hmul]; norm_num
  have hUp : frontDoorProxyUpperBound fdMeasure Y W A X true 5 < 44 / 10 := by
    rw [frontDoorProxyUpperBound_def, Bool.not_true]
    simp only [X, hMaxR, hInt1, hP0]
    have hmul : (∫ ω, {ω' | A ω' = false}.indicator (fun ω' ↦ (11 / 9 : ℝ) * Y ω') ω ∂fdMeasure) =
        11 / 9 * (8 / 5) := by
      simp_rw [Set.indicator_const_mul, integral_const_mul, hInt0]
    rw [hmul]; norm_num
  exact ⟨fdMeasure, hProb, hModel, hProxy, hFD, hBridge, hposW, hCondY1, hMarg1,
    by rw [hCondY1, hMarg1]; norm_num, hNoisy, hATE, hBounds, hLow, hUp⟩

end NonDegenerateWitnesses

end
end Papers.arxiv_2304_04374
