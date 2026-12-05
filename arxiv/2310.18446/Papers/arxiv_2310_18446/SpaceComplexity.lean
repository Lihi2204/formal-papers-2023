module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Xu, Hu Ding, "A Novel Skip
   Orthogonal List for Dynamic Optimal Transport Problem", arXiv:2310.18446 (v1),
   https://arxiv.org/abs/2310.18446, DOI: https://doi.org/10.1609/aaai.v38i18.30073. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18446.BigLevelSpace

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Small-Level Tail Bound and Total Space Complexity of the 2D Skip Orthogonal List

Formalization of Lemma 2, Theorem 2, and
expected space bounds in Appendix A of `arXiv:2310.18446v1` under
standard Lean axioms:

1. **Small-Level Tail Bound (`\label{thm:smallbound}`, Lemma 2) and Discrepancy Witnesses**:
   geometric run-length tail bound `Pr[k_j ≥ r] ≤ p ^ (j * (r - 1))` across level-persistence
   blocks, sharp `O(log^3 n)` tail bound on `smallLevelNodes`, algebraic identity witness
   `∑_{j=1}^M j = M(M + 1)/2 > M^2 / 2` (`smallbound_constant_counterexample`), and concrete
   counterexample (`S = Fin 2`, `p = 1/100`) refuting the literal constant in
   `\label{thm:smallbound}` (`smallbound_statement_counterexample`).
2. **Quadratic Space with High Probability (`\label{thm:space}`, Theorem 2) & Expected Space**:
   union bound combining big-level and small-level concentration to establish `O(n^2)` total space
   with probability `1 - O(1/n)`, together with the exact expected node count identity
   `𝔼[skipTotalNodes] = (n^2 + p * n) / (1 - p^2) ≤ 2 * n^2 / (1 - p^2)`.

## Main declarations

- `Papers.arxiv_2310_18446.smallLevelRunLength`,
  `Papers.arxiv_2310_18446.smallLevelRunLength_tail_bound`,
  `Papers.arxiv_2310_18446.smallLevelNodes_tail_bound`,
  `Papers.arxiv_2310_18446.smallbound_constant_counterexample`,
  `Papers.arxiv_2310_18446.smallbound_statement_counterexample`
- `Papers.arxiv_2310_18446.skipTotalNodes_quadratic_whp`,
  `Papers.arxiv_2310_18446.expected_skipLayerSize_sq`,
  `Papers.arxiv_2310_18446.expected_skipTotalNodes_eq`,
  `Papers.arxiv_2310_18446.expected_skipTotalNodes_le`

## Source correspondence

- `appendix.tex` (`arXiv:2310.18446v1`):
  - `\label{thm:smallbound}` (Lemma 2): `smallLevelRunLength`,
    `smallLevelRunLength_tail_bound`, `smallLevelNodes_tail_bound`,
    `smallbound_constant_counterexample`, `smallbound_statement_counterexample`.
  - `\label{thm:space}` (Theorem 2): `skipTotalNodes_quadratic_whp`,
    `expected_skipLayerSize_sq`, `expected_skipTotalNodes_eq`, `expected_skipTotalNodes_le`.

## Formalization Notes

See `README.md#formalization-notes`, `smallbound_constant_counterexample`, and
`smallbound_statement_counterexample` for the constant factor in `\label{thm:smallbound}` (where
`∑_{j=1}^M j = M(M+1)/2` with `M = ⌊4/(1-p)^2 ln n⌋` yields `(1 - p)^4` in the denominator rather
than `(1 - p)^2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_18446

open Finset Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Small-Level Tail Bound & Discrepancy Witnesses -/

section SmallLevelBound

/-- Number `k_j = #{ℓ ≤ skipTopLevel h | skipLayerSize h ℓ = j}` of distinct levels having
size `j`. -/
def smallLevelRunLength {S : Type*} [Fintype S] [Nonempty S] (h : S → ℕ) (j : ℕ) : ℕ := by
  classical
  exact #((Finset.range (skipTopLevel h + 1)).filter fun ℓ ↦ skipLayerSize h ℓ = j)

/-- Definitional equation for `smallLevelRunLength`. -/
lemma smallLevelRunLength_def {S : Type*} [Fintype S] [Nonempty S] (h : S → ℕ) (j : ℕ) :
    smallLevelRunLength h j = by
      classical
      exact #((Finset.range (skipTopLevel h + 1)).filter fun ℓ ↦ skipLayerSize h ℓ = j) := by rfl

private def persistenceAnchor {S : Type*} (A : Finset S) (ℓ : ℕ) : Set (S → ℕ) :=
  {ω : S → ℕ | (∀ s ∈ A, ℓ ≤ ω s) ∧ (∀ s ∉ A, ω s < ℓ) ∧ (ℓ = 0 ∨ ∃ s₀ ∉ A, ω s₀ = ℓ - 1)}

private lemma persistenceAnchor_pairwiseDisjoint (S : Type*) (j : ℕ) :
    ({q : Finset S × ℕ | #q.1 = j}).PairwiseDisjoint
      fun q ↦ persistenceAnchor q.1 q.2 := by
  classical
  intro ⟨A₁, ℓ₁⟩ hA₁ ⟨A₂, ℓ₂⟩ hA₂ hne
  change Disjoint (persistenceAnchor A₁ ℓ₁) (persistenceAnchor A₂ ℓ₂)
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  simp only [Set.mem_ofPred_eq] at hA₁ hA₂
  rcases h₁ with ⟨h1_in, h1_out, h1_anc⟩
  rcases h₂ with ⟨h2_in, h2_out, h2_anc⟩
  rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
  · have hℓ₂_pos : ℓ₂ ≠ 0 := by omega
    rcases h2_anc with rfl | ⟨s₀, hs₀_notA₂, hs₀_eq⟩
    · exact hℓ₂_pos rfl
    · have hs₀_A₁ : s₀ ∈ A₁ := by
        by_contra hs₀_notA₁
        have := h1_out s₀ hs₀_notA₁
        omega
      have hsub : A₂ ⊆ A₁ := by
        intro s hs
        by_contra hs_notA₁
        have := h1_out s hs_notA₁
        have := h2_in s hs
        omega
      have hcard : #(insert s₀ A₂) ≤ #A₁ := Finset.card_le_card (Finset.insert_subset hs₀_A₁ hsub)
      rw [Finset.card_insert_of_notMem hs₀_notA₂, hA₁, hA₂] at hcard
      omega
  · apply hne
    congr 1
    ext s
    exact ⟨fun hs ↦ by by_contra hns; exact not_lt.mpr (h1_in s hs) (h2_out s hns),
      fun hs ↦ by by_contra hns; exact not_lt.mpr (h2_in s hs) (h1_out s hns)⟩
  · have hℓ₁_pos : ℓ₁ ≠ 0 := by omega
    rcases h1_anc with rfl | ⟨s₀, hs₀_notA₁, hs₀_eq⟩
    · exact hℓ₁_pos rfl
    · have hs₀_A₂ : s₀ ∈ A₂ := by
        by_contra hs₀_notA₂
        have := h2_out s₀ hs₀_notA₂
        omega
      have hsub : A₁ ⊆ A₂ := by
        intro s hs
        by_contra hs_notA₂
        have := h2_out s hs_notA₂
        have := h1_in s hs
        omega
      have hcard : #(insert s₀ A₁) ≤ #A₂ := Finset.card_le_card (Finset.insert_subset hs₀_A₂ hsub)
      rw [Finset.card_insert_of_notMem hs₀_notA₁, hA₁, hA₂] at hcard
      omega

/-- Level-persistence tail bound: for every `1 ≤ j` and `1 ≤ r`, the probability that `j` keys
persist together through at least `r` consecutive levels is at most `p ^ (j * (r - 1))`. -/
theorem smallLevelRunLength_tail_bound {S : Type*} [Fintype S] [Nonempty S] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) {j r : ℕ} (hr : 1 ≤ r) :
    (canonicalSkipMeasure S p).real {ω : S → ℕ | r ≤ smallLevelRunLength ω j} ≤
      p ^ (j * (r - 1)) := by
  classical
  let idxSet : Set (Finset S × ℕ) := {q : Finset S × ℕ | #q.1 = j}
  let eventQ : Finset S × ℕ → Set (S → ℕ) :=
    fun q ↦ persistenceAnchor q.1 q.2 ∩ {ω | ∀ s ∈ q.1, q.2 + (r - 1) ≤ ω s}
  have hsub : {ω : S → ℕ | r ≤ smallLevelRunLength ω j} ⊆ ⋃ q ∈ idxSet, eventQ q := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, smallLevelRunLength_def] at hω
    let L_j := (Finset.range (skipTopLevel ω + 1)).filter fun ℓ ↦ skipLayerSize ω ℓ = j
    have hL_ne : L_j.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hω)
    let ℓ₁ := L_j.min' hL_ne
    let ℓ₂ := L_j.max' hL_ne
    have hℓ₁_mem : ℓ₁ ∈ L_j := Finset.min'_mem L_j hL_ne
    have hℓ₂_mem : ℓ₂ ∈ L_j := Finset.max'_mem L_j hL_ne
    have hℓ₁_le_ℓ₂ : ℓ₁ ≤ ℓ₂ := Finset.min'_le L_j ℓ₂ hℓ₂_mem
    have hL_sub : L_j ⊆ Finset.Icc ℓ₁ ℓ₂ := fun ℓ hℓ ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le L_j ℓ hℓ, Finset.le_max' L_j ℓ hℓ⟩
    have hspan : r ≤ ℓ₂ - ℓ₁ + 1 := by
      calc r ≤ #L_j := hω
        _ ≤ #(Finset.Icc ℓ₁ ℓ₂) := Finset.card_le_card hL_sub
        _ = ℓ₂ + 1 - ℓ₁ := Nat.card_Icc ℓ₁ ℓ₂
        _ = ℓ₂ - ℓ₁ + 1 := by omega
    let A := Finset.univ.filter fun s : S ↦ ℓ₁ ≤ ω s
    have hA_card : #A = j := by
      have := (Finset.mem_filter.mp hℓ₁_mem).2
      rwa [skipLayerSize_def] at this
    have hA_ℓ₂ : Finset.univ.filter (fun s : S ↦ ℓ₂ ≤ ω s) = A := by
      refine Finset.eq_of_subset_of_card_le (fun s hs ↦ ?_) ?_
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact hℓ₁_le_ℓ₂.trans hs
      · have h2 := (Finset.mem_filter.mp hℓ₂_mem).2
        rw [skipLayerSize_def] at h2
        rw [h2, hA_card]
    have hanc : ℓ₁ = 0 ∨ ∃ s₀ ∉ A, ω s₀ = ℓ₁ - 1 := by
      by_cases h0 : ℓ₁ = 0
      · exact Or.inl h0
      · right
        have hprev_notL : ℓ₁ - 1 ∉ L_j := fun hmem ↦ by
          have := Finset.min'_le L_j (ℓ₁ - 1) hmem
          omega
        have hprev_lt_top : ℓ₁ - 1 < skipTopLevel ω + 1 := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hℓ₁_mem).1
          omega
        have hprev_ne : skipLayerSize ω (ℓ₁ - 1) ≠ j := fun heq ↦
          hprev_notL (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hprev_lt_top, heq⟩)
        have hprev_ge : j ≤ skipLayerSize ω (ℓ₁ - 1) := by
          calc j = skipLayerSize ω ℓ₁ := ((Finset.mem_filter.mp hℓ₁_mem).2).symm
            _ ≤ skipLayerSize ω (ℓ₁ - 1) := skipLayerSize_antitone ω (Nat.sub_le ℓ₁ 1)
        have hprev_gt : #A < #(Finset.univ.filter fun s : S ↦ ℓ₁ - 1 ≤ ω s) := by
          rw [hA_card, ← skipLayerSize_def]
          omega
        obtain ⟨s₀, hs₀_prev, hs₀_notA⟩ := Finset.exists_mem_notMem_of_card_lt_card hprev_gt
        refine ⟨s₀, hs₀_notA, ?_⟩
        dsimp only [A] at hs₀_notA
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hs₀_prev hs₀_notA
        omega
    refine Set.mem_iUnion.mpr ⟨(A, ℓ₁), Set.mem_iUnion.mpr ⟨hA_card, ?_⟩⟩
    refine ⟨⟨fun s hs ↦ (Finset.mem_filter.mp hs).2,
      fun s hs ↦ by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hs
        exact hs,
      hanc⟩, fun s hs ↦ ?_⟩
    rw [← hA_ℓ₂, Finset.mem_filter] at hs
    have hℓ₂_le_ω : ℓ₂ ≤ ω s := hs.2
    omega
  have hevent_bound : ∀ q ∈ idxSet,
      (canonicalSkipMeasure S p).real (eventQ q) ≤
        (canonicalSkipMeasure S p).real (persistenceAnchor q.1 q.2) * p ^ (j * (r - 1)) := by
    rintro ⟨A, ℓ⟩ hA
    simp only [idxSet, Set.mem_ofPred_eq] at hA
    have hprob : IsProbabilityMeasure (condGeomMeasure p ℓ) :=
      isProbabilityMeasure_condGeom hp₀ hp₁ ℓ
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S ↦ ℕ) (fun s ↦ s ∈ A)
    let U_full : Set ({s : S // s ∈ A} → ℕ) := {y | ∀ a, ℓ ≤ y a}
    let V : Set ({s : S // s ∉ A} → ℕ) :=
      {z | (∀ b, z b < ℓ) ∧ (ℓ = 0 ∨ ∃ b, z b = ℓ - 1)}
    let U : Set ({s : S // s ∈ A} → ℕ) := {y | ∀ a, ℓ + (r - 1) ≤ y a}
    have hpre_full : persistenceAnchor A ℓ = e ⁻¹' (U_full ×ˢ V) := by
      ext ω
      simp only [persistenceAnchor, U_full, V, e, Set.mem_preimage, Set.mem_prod,
        Set.mem_ofPred_eq, MeasurableEquiv.piEquivPiSubtypeProd_apply, Subtype.forall,
        Subtype.exists]
      tauto
    have hpre_ev : eventQ (A, ℓ) = e ⁻¹' (U ×ˢ V) := by
      ext ω
      simp only [eventQ, Set.mem_inter_iff, hpre_full, e, U, U_full, V, Set.mem_preimage,
        Set.mem_prod, Set.mem_ofPred_eq, MeasurableEquiv.piEquivPiSubtypeProd_apply,
        Subtype.forall, Subtype.exists]
      refine ⟨fun ⟨⟨_, hz⟩, hrun⟩ ↦ ⟨hrun, hz⟩, fun ⟨hrun, hz⟩ ↦ ⟨⟨fun s hs ↦ ?_, hz⟩, hrun⟩⟩
      exact (Nat.le_add_right ℓ (r - 1)).trans (hrun s hs)
    have hU_sub : U ⊆ U_full := fun y hy a ↦ (Nat.le_add_right ℓ (r - 1)).trans (hy a)
    have hνU : (Measure.pi fun _ : {s : S // s ∈ A} ↦ condGeomMeasure p ℓ).real U =
        p ^ (j * (r - 1)) := by
      have hset : U = Set.univ.pi fun _ : {s : S // s ∈ A} ↦ Set.Ici (ℓ + (r - 1)) := by
        ext y
        simp only [U, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Ici, forall_true_left]
      rw [hset, Measure.real, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const,
        Finset.card_univ, Fintype.card_coe, hA]
      have h1 : ((condGeomMeasure p ℓ) (Set.Ici (ℓ + (r - 1)))).toReal = p ^ (r - 1) :=
        condGeomMeasure_real_Ici_add hp₀ hp₁ ℓ (r - 1)
      rw [h1, ← pow_mul, mul_comm]
    rw [hpre_ev, hpre_full, canonicalSkipMeasure_subset_cond_factor hp₀ hp₁ A ℓ hU_sub V, hνU]
  have hdisj_ev : Pairwise (Disjoint on fun q : idxSet ↦ eventQ q.1) :=
    fun q₁ q₂ hne ↦ ((persistenceAnchor_pairwiseDisjoint S j) q₁.2 q₂.2
      (Subtype.coe_ne_coe.mpr hne)).mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  have hdisj_anc : Pairwise (Disjoint on fun q : idxSet ↦ persistenceAnchor q.1.1 q.1.2) :=
    fun q₁ q₂ hne ↦ persistenceAnchor_pairwiseDisjoint S j q₁.2 q₂.2 (Subtype.coe_ne_coe.mpr hne)
  have hsumm_anc : Summable fun q : idxSet ↦
      (canonicalSkipMeasure S p).real (persistenceAnchor q.1.1 q.1.2) := by
    refine ENNReal.summable_toReal ?_
    rw [← measure_iUnion hdisj_anc (fun _ ↦ MeasurableSet.of_discrete)]
    exact measure_ne_top _ _
  have hsumm_ev : Summable fun q : idxSet ↦ (canonicalSkipMeasure S p).real (eventQ q.1) := by
    refine ENNReal.summable_toReal ?_
    rw [← measure_iUnion hdisj_ev (fun _ ↦ MeasurableSet.of_discrete)]
    exact measure_ne_top _ _
  have hsum_anc :
      ∑' q : idxSet, (canonicalSkipMeasure S p).real (persistenceAnchor q.1.1 q.1.2) ≤ 1 := by
    simp only [Measure.real]
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _),
      ← measure_iUnion hdisj_anc (fun _ ↦ MeasurableSet.of_discrete)]
    exact measureReal_le_one
  have hmeas_union : (canonicalSkipMeasure S p).real (⋃ q ∈ idxSet, eventQ q) =
      ∑' q : idxSet, (canonicalSkipMeasure S p).real (eventQ q.1) := by
    rw [Set.biUnion_eq_iUnion]
    change ((canonicalSkipMeasure S p) (⋃ q : idxSet, eventQ q.1)).toReal = _
    rw [measure_iUnion hdisj_ev (fun _ ↦ MeasurableSet.of_discrete)]
    exact ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)
  calc (canonicalSkipMeasure S p).real {ω : S → ℕ | r ≤ smallLevelRunLength ω j}
    _ ≤ (canonicalSkipMeasure S p).real (⋃ q ∈ idxSet, eventQ q) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ = ∑' q : idxSet, (canonicalSkipMeasure S p).real (eventQ q.1) := hmeas_union
    _ ≤ ∑' q : idxSet,
        (canonicalSkipMeasure S p).real (persistenceAnchor q.1.1 q.1.2) * p ^ (j * (r - 1)) :=
      Summable.tsum_le_tsum (fun q ↦ hevent_bound q.1 q.2) hsumm_ev (hsumm_anc.mul_right _)
    _ = (∑' q : idxSet, (canonicalSkipMeasure S p).real (persistenceAnchor q.1.1 q.1.2)) *
        p ^ (j * (r - 1)) := tsum_mul_right
    _ ≤ 1 * p ^ (j * (r - 1)) := mul_le_mul_of_nonneg_right hsum_anc (by positivity)
    _ = p ^ (j * (r - 1)) := one_mul _

private lemma smallLevelNodes_le_sum_runLength {S : Type*} [Fintype S] [Nonempty S]
    (h : S → ℕ) {p : ℝ} :
    let M : ℕ := ⌊4 / (1 - p) ^ 2 * Real.log (Fintype.card S)⌋₊
    smallLevelNodes h p ≤ ∑ j ∈ Finset.Icc (1 : ℕ) M, j ^ 2 * smallLevelRunLength h j := by
  classical
  intro M
  let B : ℝ := 4 / (1 - p) ^ 2 * Real.log (Fintype.card S)
  let L_small := (Finset.range (skipTopLevel h + 1)).filter fun ℓ ↦ (skipLayerSize h ℓ : ℝ) < B
  let fiber : ℕ → Finset ℕ :=
    fun j ↦ (Finset.range (skipTopLevel h + 1)).filter fun ℓ ↦ skipLayerSize h ℓ = j
  have hsub : L_small ⊆ (Finset.Icc (1 : ℕ) M).biUnion fiber := by
    intro ℓ hℓ
    simp only [L_small, fiber, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_range] at hℓ ⊢
    refine ⟨skipLayerSize h ℓ, ⟨?_, Nat.le_floor hℓ.2.le⟩, hℓ.1, rfl⟩
    obtain ⟨s₀, hs₀⟩ := exists_eq_skipTopLevel h
    rw [skipLayerSize_def]
    exact Finset.card_pos.mpr ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, by omega⟩⟩
  rw [smallLevelNodes_def]
  calc ∑ ℓ ∈ L_small, (skipLayerSize h ℓ) ^ 2
    _ ≤ ∑ ℓ ∈ (Finset.Icc (1 : ℕ) M).biUnion fiber, (skipLayerSize h ℓ) ^ 2 :=
      Finset.sum_le_sum_of_subset hsub
    _ = ∑ j ∈ Finset.Icc (1 : ℕ) M, ∑ ℓ ∈ fiber j, (skipLayerSize h ℓ) ^ 2 := by
      refine Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ ?_
      change Disjoint (fiber j₁) (fiber j₂)
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      exact hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
    _ = ∑ j ∈ Finset.Icc (1 : ℕ) M, j ^ 2 * smallLevelRunLength h j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcongr : ∑ ℓ ∈ fiber j, (skipLayerSize h ℓ) ^ 2 = ∑ _ℓ ∈ fiber j, j ^ 2 :=
        Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [(Finset.mem_filter.mp hℓ).2]
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm, smallLevelRunLength_def]

/-- **Sharp Small-Level Tail Bound** (repairing `\label{thm:smallbound}`): for `n = |S| ≥ 2` and
`0 < p < 1`,
`Pr[N_s > (32 / (ln(1/p) * (1 - p)^4) + 64 / (1 - p)^6) * ln^3 n] ≤ 4 ln n / ((1 - p)^2 * n^2)`. -/
theorem smallLevelNodes_tail_bound (S : Type*) [Fintype S] [Nonempty S] (hn : 2 ≤ Fintype.card S)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    (canonicalSkipMeasure S p).real
      {ω : S → ℕ | (32 / (Real.log (1 / p) * (1 - p) ^ 4) + 64 / (1 - p) ^ 6) *
        (Real.log (Fintype.card S)) ^ 3 < (smallLevelNodes ω p : ℝ)} ≤
      4 * Real.log (Fintype.card S) / ((1 - p) ^ 2 * (Fintype.card S : ℝ) ^ 2) := by
  let M : ℕ := ⌊4 / (1 - p) ^ 2 * Real.log (Fintype.card S)⌋₊
  let C_s : ℝ := (32 / (Real.log (1 / p) * (1 - p) ^ 4) + 64 / (1 - p) ^ 6) *
    (Real.log (Fintype.card S)) ^ 3
  let thresh : ℕ → ℝ := fun j ↦ 2 * Real.log (Fintype.card S) / ((j : ℝ) * Real.log (1 / p)) + 1
  let bad : ℕ → Set (S → ℕ) := fun j ↦ {ω : S → ℕ | thresh j < (smallLevelRunLength ω j : ℝ)}
  have hnR : (2 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.cast_le.mpr hn
  have hlog_pos : 0 < Real.log (Fintype.card S) := Real.log_pos (by linarith)
  have hlogp_pos : 0 < Real.log (1 / p) := Real.log_pos (one_lt_one_div hp₀ hp₁)
  have h1p_pos : 0 < 1 - p := by linarith
  have hM_le : (M : ℝ) ≤ 4 / (1 - p) ^ 2 * Real.log (Fintype.card S) :=
    Nat.floor_le (by positivity)
  have hsub : {ω : S → ℕ | C_s < (smallLevelNodes ω p : ℝ)} ⊆
      ⋃ j ∈ Finset.Icc (1 : ℕ) M, bad j := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop, not_exists, not_and, bad,
      Set.mem_ofPred_eq, not_lt] at hnot
    have hNs_le : (smallLevelNodes ω p : ℝ) ≤
        ∑ j ∈ Finset.Icc (1 : ℕ) M, (j : ℝ) ^ 2 * (smallLevelRunLength ω j : ℝ) := by
      have h1 := Nat.cast_le (α := ℝ).mpr (smallLevelNodes_le_sum_runLength ω (p := p))
      simpa [Nat.cast_sum] using h1
    have hterm_le : ∀ j ∈ Finset.Icc (1 : ℕ) M,
        (j : ℝ) ^ 2 * (smallLevelRunLength ω j : ℝ) ≤
          2 * Real.log (Fintype.card S) / Real.log (1 / p) * (j : ℝ) + (j : ℝ) ^ 2 := by
      intro j hj
      obtain ⟨hj1, hjM⟩ := Finset.mem_Icc.mp hj
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      have hkj := hnot j ⟨hj1, hjM⟩
      calc (j : ℝ) ^ 2 * (smallLevelRunLength ω j : ℝ)
        _ ≤ (j : ℝ) ^ 2 * thresh j := mul_le_mul_of_nonneg_left hkj (sq_nonneg _)
        _ = 2 * Real.log (Fintype.card S) / Real.log (1 / p) * (j : ℝ) + (j : ℝ) ^ 2 := by
          simp only [thresh]
          field_simp
    have hsum_j : ∑ j ∈ Finset.Icc (1 : ℕ) M, (j : ℝ) ≤ (M : ℝ) ^ 2 := by
      calc ∑ j ∈ Finset.Icc (1 : ℕ) M, (j : ℝ)
        _ ≤ ∑ _j ∈ Finset.Icc (1 : ℕ) M, (M : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2
        _ = (M : ℝ) * (M : ℝ) := by simp [Nat.card_Icc]
        _ = (M : ℝ) ^ 2 := (sq _).symm
    have hsum_j2 : ∑ j ∈ Finset.Icc (1 : ℕ) M, (j : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by
      calc ∑ j ∈ Finset.Icc (1 : ℕ) M, (j : ℝ) ^ 2
        _ ≤ ∑ _j ∈ Finset.Icc (1 : ℕ) M, (M : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀ (Nat.cast_nonneg j)
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2) 2
        _ = (M : ℝ) * (M : ℝ) ^ 2 := by simp [Nat.card_Icc]
        _ = (M : ℝ) ^ 3 := by ring
    have hM2_le : (M : ℝ) ^ 2 ≤ 16 / (1 - p) ^ 4 * (Real.log (Fintype.card S)) ^ 2 := by
      calc (M : ℝ) ^ 2 ≤ (4 / (1 - p) ^ 2 * Real.log (Fintype.card S)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2
        _ = 16 / (1 - p) ^ 4 * (Real.log (Fintype.card S)) ^ 2 := by
          field_simp
          ring
    have hM3_le : (M : ℝ) ^ 3 ≤ 64 / (1 - p) ^ 6 * (Real.log (Fintype.card S)) ^ 3 := by
      calc (M : ℝ) ^ 3 ≤ (4 / (1 - p) ^ 2 * Real.log (Fintype.card S)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 3
        _ = 64 / (1 - p) ^ 6 * (Real.log (Fintype.card S)) ^ 3 := by
          field_simp
          ring
    have hbound : (smallLevelNodes ω p : ℝ) ≤ C_s := by
      calc (smallLevelNodes ω p : ℝ)
        _ ≤ ∑ j ∈ Finset.Icc (1 : ℕ) M, (j : ℝ) ^ 2 * (smallLevelRunLength ω j : ℝ) := hNs_le
        _ ≤ ∑ j ∈ Finset.Icc (1 : ℕ) M,
            (2 * Real.log (Fintype.card S) / Real.log (1 / p) * (j : ℝ) + (j : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm_le
        _ = 2 * Real.log (Fintype.card S) / Real.log (1 / p) *
              (∑ j ∈ Finset.Icc (1 : ℕ) M, (j : ℝ)) +
            ∑ j ∈ Finset.Icc (1 : ℕ) M, (j : ℝ) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ 2 * Real.log (Fintype.card S) / Real.log (1 / p) *
              (16 / (1 - p) ^ 4 * (Real.log (Fintype.card S)) ^ 2) +
            64 / (1 - p) ^ 6 * (Real.log (Fintype.card S)) ^ 3 := by
          gcongr
          · exact hsum_j.trans hM2_le
          · exact hsum_j2.trans hM3_le
        _ = C_s := by
          simp only [C_s]
          field_simp
          ring
    exact not_lt.mpr hbound hω
  have hbad_prob : ∀ j ∈ Finset.Icc (1 : ℕ) M,
      (canonicalSkipMeasure S p).real (bad j) ≤ 1 / (Fintype.card S : ℝ) ^ 2 := by
    intro j hj
    obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    let B_j : ℝ := 2 * Real.log (Fintype.card S) / ((j : ℝ) * Real.log (1 / p))
    let r : ℕ := ⌊B_j⌋₊ + 2
    have hbad_sub : bad j ⊆ {ω : S → ℕ | r ≤ smallLevelRunLength ω j} := by
      intro ω hω
      simp only [bad, Set.mem_ofPred_eq, thresh] at hω ⊢
      have hfloor_le : (⌊B_j⌋₊ : ℝ) ≤ B_j := Nat.floor_le (by positivity)
      have hlt_cast : ((⌊B_j⌋₊ + 1 : ℕ) : ℝ) < (smallLevelRunLength ω j : ℝ) := by
        push_cast
        linarith
      exact Nat.cast_lt.mp hlt_cast
    have hr_ge : B_j ≤ (r - 1 : ℕ) := by
      have hlt : B_j < (⌊B_j⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one B_j
      have hr1 : r - 1 = ⌊B_j⌋₊ + 1 := rfl
      rw [hr1, Nat.cast_add, Nat.cast_one]
      linarith
    have hpow_le : p ^ (j * (r - 1)) ≤ 1 / (Fintype.card S : ℝ) ^ 2 := by
      have hrpow_eq : p ^ (j * (r - 1)) = p ^ ((j : ℝ) * ((r - 1 : ℕ) : ℝ)) := by
        rw [← Nat.cast_mul, Real.rpow_natCast]
      have hmono : p ^ ((j : ℝ) * ((r - 1 : ℕ) : ℝ)) ≤ p ^ ((j : ℝ) * B_j) :=
        Real.rpow_le_rpow_of_exponent_ge hp₀ hp₁.le
          (mul_le_mul_of_nonneg_left hr_ge hj_pos.le)
      have hjBj : (j : ℝ) * B_j = 2 * Real.log (Fintype.card S) / Real.log (1 / p) := by
        simp only [B_j]
        field_simp
      have hexp_eval : p ^ ((j : ℝ) * B_j) = 1 / (Fintype.card S : ℝ) ^ 2 := by
        rw [hjBj, Real.rpow_def_of_pos hp₀, Real.log_div one_ne_zero hp₀.ne', Real.log_one,
          zero_sub]
        have harg : Real.log p * (2 * Real.log (Fintype.card S) / -Real.log p) =
            Real.log ((Fintype.card S : ℝ) ^ (-2 : ℝ)) := by
          have hlogp_ne : Real.log p ≠ 0 := (Real.log_neg hp₀ hp₁).ne
          rw [Real.log_rpow (by linarith)]
          field_simp
        rw [harg, Real.exp_log (Real.rpow_pos_of_pos (by linarith) _),
          show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
          Real.rpow_natCast, one_div]
      rw [hrpow_eq]
      exact hmono.trans_eq hexp_eval
    exact (measureReal_mono hbad_sub).trans
      ((smallLevelRunLength_tail_bound hp₀ hp₁ (by omega)).trans hpow_le)
  calc (canonicalSkipMeasure S p).real {ω : S → ℕ | C_s < (smallLevelNodes ω p : ℝ)}
    _ ≤ (canonicalSkipMeasure S p).real (⋃ j ∈ Finset.Icc (1 : ℕ) M, bad j) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ j ∈ Finset.Icc (1 : ℕ) M, (canonicalSkipMeasure S p).real (bad j) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Finset.Icc (1 : ℕ) M, (1 / (Fintype.card S : ℝ) ^ 2) :=
      Finset.sum_le_sum hbad_prob
    _ = (M : ℝ) * (1 / (Fintype.card S : ℝ) ^ 2) := by simp [Nat.card_Icc]
    _ ≤ (4 / (1 - p) ^ 2 * Real.log (Fintype.card S)) * (1 / (Fintype.card S : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hM_le (by positivity)
    _ = 4 * Real.log (Fintype.card S) / ((1 - p) ^ 2 * (Fintype.card S : ℝ) ^ 2) := by
      field_simp

/-- Concrete algebraic and numerical witness for the small-level sum identity:
`∑ j ∈ Finset.Icc 1 M, j = M * (M + 1) / 2 > M^2 / 2` for every `M ≥ 1` (e.g. `M = 1`). -/
theorem smallbound_constant_counterexample :
    (∀ M : ℕ, ∑ j ∈ Finset.Icc (1 : ℕ) M, j = M * (M + 1) / 2) ∧
    (∀ M : ℕ, 1 ≤ M → ((M : ℝ) ^ 2) / 2 < ∑ j ∈ Finset.Icc (1 : ℕ) M, (j : ℝ)) ∧
    ((1 : ℝ) ^ 2 / 2 < ∑ j ∈ Finset.Icc (1 : ℕ) 1, (j : ℝ)) := by
  have h2sum : ∀ M : ℕ, 2 * ∑ j ∈ Finset.Icc (1 : ℕ) M, j = M * (M + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      ring
  have hsum : ∀ M : ℕ, ∑ j ∈ Finset.Icc (1 : ℕ) M, j = M * (M + 1) / 2 := by
    intro M
    exact (Nat.div_eq_of_eq_mul_left (by decide : 0 < 2) (by linarith [h2sum M])).symm
  refine ⟨hsum, fun M hM ↦ ?_, by norm_num⟩
  have h2R : (2 : ℝ) * (∑ j ∈ Finset.Icc (1 : ℕ) M, (j : ℝ)) = (M : ℝ) * ((M : ℝ) + 1) := by
    have hcast := congrArg (Nat.cast (R := ℝ)) (h2sum M)
    push_cast at hcast
    exact hcast
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  nlinarith

/-- Concrete counterexample (`S = Fin 2`, `p = 1 / 100`) showing that the literal inequality stated
in `\label{thm:smallbound}` (`appendix.tex:75-78`) fails without the missing `(1 - p)^2` factor
in the threshold denominator. -/
theorem smallbound_statement_counterexample :
    4 * Real.log (Fintype.card (Fin 2)) /
        ((1 - (1 : ℝ) / 100) ^ 2 * (Fintype.card (Fin 2) : ℝ) ^ 2) <
      (canonicalSkipMeasure (Fin 2) ((1 : ℝ) / 100)).real
        {ω : Fin 2 → ℕ | 8 / (Real.log (1 / ((1 : ℝ) / 100)) * (1 - (1 : ℝ) / 100) ^ 2) *
          (Real.log (Fintype.card (Fin 2))) ^ 3 < (smallLevelNodes ω ((1 : ℝ) / 100) : ℝ)} := by
  have hp₀ : (0 : ℝ) < (1 : ℝ) / 100 := by norm_num
  have hp₁ : (1 : ℝ) / 100 < 1 := by norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hexp4_lt : Real.exp 4 < 100 := by
    calc Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by
          rw [← Real.exp_nat_mul]; norm_num
      _ < (2.7182818286 : ℝ) ^ (4 : ℕ) :=
          pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by decide)
      _ < 100 := by norm_num
  have hlog100_gt : 4 < Real.log (1 / ((1 : ℝ) / 100)) := by
    rw [one_div_one_div]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp4_lt
  have hthresh_lt :
      8 / (Real.log (1 / ((1 : ℝ) / 100)) * (1 - (1 : ℝ) / 100) ^ 2) *
          (Real.log (Fintype.card (Fin 2))) ^ 3 < 4 := by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    have hden_gt : 4 * (99 / 100 : ℝ) ^ 2 <
        Real.log (1 / ((1 : ℝ) / 100)) * (1 - (1 : ℝ) / 100) ^ 2 := by
      have hsq : (1 - (1 : ℝ) / 100) ^ 2 = (99 / 100 : ℝ) ^ 2 := by norm_num
      rw [hsq]
      exact mul_lt_mul_of_pos_right hlog100_gt (by positivity)
    have hdiv_lt : 8 / (Real.log (1 / ((1 : ℝ) / 100)) * (1 - (1 : ℝ) / 100) ^ 2) <
        8 / (4 * (99 / 100 : ℝ) ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) hden_gt
    have hcube_lt : (Real.log 2) ^ 3 < 1 := by
      have h1 : Real.log 2 < 1 := by linarith
      exact pow_lt_one₀ hlog2_pos.le h1 (by decide)
    have hleft_pos : 0 ≤ 8 / (Real.log (1 / ((1 : ℝ) / 100)) * (1 - (1 : ℝ) / 100) ^ 2) := by
      have : 0 < Real.log (1 / ((1 : ℝ) / 100)) := by linarith
      positivity
    calc 8 / (Real.log (1 / ((1 : ℝ) / 100)) * (1 - (1 : ℝ) / 100) ^ 2) * (Real.log 2) ^ 3
      _ ≤ 8 / (Real.log (1 / ((1 : ℝ) / 100)) * (1 - (1 : ℝ) / 100) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hcube_lt.le hleft_pos
      _ = 8 / (Real.log (1 / ((1 : ℝ) / 100)) * (1 - (1 : ℝ) / 100) ^ 2) := mul_one _
      _ < 8 / (4 * (99 / 100 : ℝ) ^ 2) := hdiv_lt
      _ < 4 := by norm_num
  have hB_gt : (2 : ℝ) < 4 / (1 - (1 : ℝ) / 100) ^ 2 * Real.log (Fintype.card (Fin 2)) := by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    exact bigThreshold_gt_two (le_refl (2 : ℝ)) hp₀ hp₁
  have hbig_zero : ∀ ω : Fin 2 → ℕ, bigLevelNodes ω ((1 : ℝ) / 100) = 0 := fun ω ↦ by
    classical
    rw [bigLevelNodes_def]
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    exfalso
    have hle : (skipLayerSize ω ℓ : ℝ) ≤ 2 := by
      exact_mod_cast (skipLayerSize_le_card ω ℓ).trans_eq (Fintype.card_fin 2)
    have hge := (Finset.mem_filter.mp hℓ).2
    linarith
  have hsmall_ge : ∀ ω : Fin 2 → ℕ, (4 : ℝ) ≤ (smallLevelNodes ω ((1 : ℝ) / 100) : ℝ) := fun ω ↦ by
    have hsplit := skipTotalNodes_eq_bigLevelNodes_add_smallLevelNodes ω ((1 : ℝ) / 100)
    rw [hbig_zero ω, zero_add] at hsplit
    have h0_mem : 0 ∈ Finset.range (skipTopLevel ω + 1) :=
      Finset.mem_range.mpr (Nat.succ_pos _)
    have htot_ge : 4 ≤ skipTotalNodes ω := by
      rw [skipTotalNodes_def]
      calc 4 = (skipLayerSize ω 0) ^ 2 := by simp [skipLayerSize_zero]
        _ ≤ ∑ ℓ ∈ Finset.range (skipTopLevel ω + 1), (skipLayerSize ω ℓ) ^ 2 :=
            Finset.single_le_sum (f := fun ℓ ↦ (skipLayerSize ω ℓ) ^ 2)
              (fun _ _ ↦ Nat.zero_le _) h0_mem
    exact_mod_cast hsplit ▸ htot_ge
  have huniv :
      {ω : Fin 2 → ℕ | 8 / (Real.log (1 / ((1 : ℝ) / 100)) * (1 - (1 : ℝ) / 100) ^ 2) *
        (Real.log (Fintype.card (Fin 2))) ^ 3 < (smallLevelNodes ω ((1 : ℝ) / 100) : ℝ)} =
        Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hthresh_lt.trans_le (hsmall_ge ω)
  rw [huniv, probReal_univ, Fintype.card_fin, Nat.cast_ofNat]
  rw [div_lt_one (by norm_num)]
  linarith

end SmallLevelBound

/-! ### 2. Quadratic High-Probability Bound & Expected Space -/

section TotalSpaceBounds

private lemma log_cube_le_twentySeven_sq {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 3 ≤ 27 * x ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hlog : Real.log x ≤ 3 * x ^ ((1 : ℝ) / 3) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 3))
    rw [Real.log_rpow hx_pos] at h1
    linarith
  have hcube : (Real.log x) ^ 3 ≤ (3 * x ^ ((1 : ℝ) / 3)) ^ 3 :=
    pow_le_pow_left₀ (Real.log_nonneg hx) hlog 3
  have hr_cube : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    norm_num
  have hx_le_sq : x ≤ x ^ 2 := by nlinarith
  calc (Real.log x) ^ 3
    _ ≤ (3 * x ^ ((1 : ℝ) / 3)) ^ 3 := hcube
    _ = 27 * (x ^ ((1 : ℝ) / 3)) ^ 3 := by ring
    _ = 27 * x := by rw [hr_cube]
    _ ≤ 27 * x ^ 2 := by linarith

/-- **Quadratic Space with High Probability** (`\label{thm:space}`, Theorem 2): for every
promotion parameter `p ∈ (0, 1)`, there exist explicit constants `c₁ > 0` and `c₂ > 0` depending
only on `p` such that for all finite nonempty `S` with `2 ≤ |S|`,
`Pr[skipTotalNodes > c₁ * |S|^2] ≤ c₂ / |S|`. -/
theorem skipTotalNodes_quadratic_whp {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ (S : Type*) [Fintype S] [Nonempty S], 2 ≤ Fintype.card S →
      (canonicalSkipMeasure S p).real
        {ω : S → ℕ | c₁ * (Fintype.card S : ℝ) ^ 2 < (skipTotalNodes ω : ℝ)} ≤
        c₂ / (Fintype.card S : ℝ) := by
  let C_big : ℝ := 4 / (3 - 2 * p - p ^ 2)
  let C_small : ℝ := 32 / (Real.log (1 / p) * (1 - p) ^ 4) + 64 / (1 - p) ^ 6
  let c₁ : ℝ := C_big + 27 * C_small
  let c₂ : ℝ := 1 / Real.log (2 / (1 + p)) + 4 / (1 - p) ^ 2
  have h1p_pos : 0 < 1 - p := by linarith
  have hdenom_pos : 0 < 3 - 2 * p - p ^ 2 := by nlinarith
  have hlogp_pos : 0 < Real.log (1 / p) := Real.log_pos (one_lt_one_div hp₀ hp₁)
  have hbase_gt1 : 1 < 2 / (1 + p) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hlogb_pos : 0 < Real.log (2 / (1 + p)) := Real.log_pos hbase_gt1
  have hc₁_pos : 0 < c₁ := by
    have : 0 < C_big := div_pos (by norm_num) hdenom_pos
    have : 0 < C_small := by positivity
    linarith
  have hc₂_pos : 0 < c₂ := by positivity
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun S _ _ hn ↦ ?_⟩
  let n : ℝ := Fintype.card S
  have hnR : 2 ≤ n := Nat.cast_le.mpr hn
  have hsub : {ω : S → ℕ | c₁ * n ^ 2 < (skipTotalNodes ω : ℝ)} ⊆
      {ω : S → ℕ | C_big * n ^ 2 < (bigLevelNodes ω p : ℝ)} ∪
        {ω : S → ℕ | C_small * (Real.log n) ^ 3 < (smallLevelNodes ω p : ℝ)} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot hω
    have hsplit : (skipTotalNodes ω : ℝ) = (bigLevelNodes ω p : ℝ) + (smallLevelNodes ω p : ℝ) := by
      exact_mod_cast skipTotalNodes_eq_bigLevelNodes_add_smallLevelNodes ω p
    have hlog3 : (Real.log n) ^ 3 ≤ 27 * n ^ 2 := log_cube_le_twentySeven_sq (by linarith)
    have hC_small_pos : 0 < C_small := by positivity
    have htot : (skipTotalNodes ω : ℝ) ≤ c₁ * n ^ 2 := by
      calc (skipTotalNodes ω : ℝ)
        _ = (bigLevelNodes ω p : ℝ) + (smallLevelNodes ω p : ℝ) := hsplit
        _ ≤ C_big * n ^ 2 + C_small * (Real.log n) ^ 3 := add_le_add hnot.1 hnot.2
        _ ≤ C_big * n ^ 2 + C_small * (27 * n ^ 2) := by
          gcongr
        _ = c₁ * n ^ 2 := by simp only [c₁]; ring
    exact not_le.mpr hω htot
  have hlog_le_n : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < n)
    linarith
  have hlogb_eq : Real.logb (2 / (1 + p)) n = Real.log n / Real.log (2 / (1 + p)) := rfl
  have hnum_le : Real.logb (2 / (1 + p)) n + 4 / (1 - p) ^ 2 * Real.log n ≤ c₂ * n := by
    rw [hlogb_eq]
    have h1 : Real.log n / Real.log (2 / (1 + p)) ≤ n / Real.log (2 / (1 + p)) :=
      div_le_div_of_nonneg_right hlog_le_n hlogb_pos.le
    have h3 : 4 / (1 - p) ^ 2 * Real.log n ≤ 4 / (1 - p) ^ 2 * n :=
      mul_le_mul_of_nonneg_left hlog_le_n (by positivity)
    calc Real.log n / Real.log (2 / (1 + p)) + 4 / (1 - p) ^ 2 * Real.log n
      _ ≤ n / Real.log (2 / (1 + p)) + 4 / (1 - p) ^ 2 * n := by linarith
      _ = c₂ * n := by simp only [c₂]; ring
  calc (canonicalSkipMeasure S p).real {ω : S → ℕ | c₁ * n ^ 2 < (skipTotalNodes ω : ℝ)}
    ≤ (canonicalSkipMeasure S p).real
        ({ω : S → ℕ | C_big * n ^ 2 < (bigLevelNodes ω p : ℝ)} ∪
          {ω : S → ℕ | C_small * (Real.log n) ^ 3 < (smallLevelNodes ω p : ℝ)}) :=
      measureReal_mono hsub
    _ ≤ (canonicalSkipMeasure S p).real {ω : S → ℕ | C_big * n ^ 2 < (bigLevelNodes ω p : ℝ)} +
        (canonicalSkipMeasure S p).real
          {ω : S → ℕ | C_small * (Real.log n) ^ 3 < (smallLevelNodes ω p : ℝ)} :=
      measureReal_union_le _ _
    _ ≤ Real.logb (2 / (1 + p)) n / n ^ 2 + 4 * Real.log n / ((1 - p) ^ 2 * n ^ 2) :=
      add_le_add (bigLevelNodes_tail_bound S hn hp₀ hp₁) (smallLevelNodes_tail_bound S hn hp₀ hp₁)
    _ = (Real.logb (2 / (1 + p)) n + 4 / (1 - p) ^ 2 * Real.log n) / n ^ 2 := by
      have hn_ne : n ≠ 0 := by linarith
      field_simp
    _ ≤ (c₂ * n) / n ^ 2 := div_le_div_of_nonneg_right hnum_le (sq_nonneg n)
    _ = c₂ / n := by
      have hn_ne : n ≠ 0 := by linarith
      field_simp

private lemma integrable_finset_sum_real {ι : Type*} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Expected squared layer size at level `ℓ`:
`𝔼[(skipLayerSize ω ℓ)^2] = |S| * p^ℓ + |S| * (|S| - 1) * (p^2)^ℓ`. -/
theorem expected_skipLayerSize_sq (S : Type*) [Fintype S] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (ℓ : ℕ) :
    ∫ ω, (skipLayerSize ω ℓ : ℝ) ^ 2 ∂canonicalSkipMeasure S p =
      (Fintype.card S : ℝ) * p ^ ℓ +
        (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) - 1) * (p ^ 2) ^ ℓ := by
  classical
  let ind : S → (S → ℕ) → ℝ := fun s ω ↦ if ℓ ≤ ω s then 1 else 0
  have hsq : ∀ ω : S → ℕ, (skipLayerSize ω ℓ : ℝ) ^ 2 =
      ∑ s₁ : S, ∑ s₂ : S, ind s₁ ω * ind s₂ ω := by
    intro ω
    have h1 : (skipLayerSize ω ℓ : ℝ) = ∑ s : S, ind s ω := by
      rw [skipLayerSize_def, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [ind]
      split_ifs <;> simp
    rw [h1, sq, Finset.sum_mul_sum]
  have hint_pair : ∀ s₁ s₂ : S, Integrable (fun ω : S → ℕ ↦ ind s₁ ω * ind s₂ ω)
      (canonicalSkipMeasure S p) := by
    intro s₁ s₂
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    simp only [ind, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hpair_eval : ∀ s₁ s₂ : S,
      (∫ ω, ind s₁ ω * ind s₂ ω ∂canonicalSkipMeasure S p) =
        if s₁ = s₂ then p ^ ℓ else (p ^ 2) ^ ℓ := by
    intro s₁ s₂
    have hind_set : (fun ω : S → ℕ ↦ ind s₁ ω * ind s₂ ω) =
        ({ω : S → ℕ | ℓ ≤ ω s₁ ∧ ℓ ≤ ω s₂}).indicator (1 : (S → ℕ) → ℝ) := by
      ext ω
      simp only [ind, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      by_cases h1 : ℓ ≤ ω s₁ <;> by_cases h2 : ℓ ≤ ω s₂ <;> simp [h1, h2]
    rw [hind_set, integral_indicator_one MeasurableSet.of_discrete]
    by_cases heq : s₁ = s₂
    · subst heq
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
      have hset : {ω : S → ℕ | ℓ ≤ ω s₁ ∧ ℓ ≤ ω s₁} =
          (fun ω : S → ℕ ↦ ω s₁) ⁻¹' Set.Ici ℓ := by
        ext ω; simp
      have hmp := measurePreserving_eval (fun _ : S ↦ skipGeomMeasure p) s₁
      rw [hset, canonicalSkipMeasure_def, Measure.real,
        hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
      exact skipGeomMeasure_real_Ici hp₀ hp₁ ℓ
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
      have hset : {ω : S → ℕ | ℓ ≤ ω s₁ ∧ ℓ ≤ ω s₂} =
          Set.univ.pi fun s : S ↦ if s = s₁ ∨ s = s₂ then Set.Ici ℓ else Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · rintro ⟨h1, h2⟩ s
          split_ifs with hs
          · rcases hs with rfl | rfl <;> exact ‹_›
          · trivial
        · intro hall
          exact ⟨by simpa using hall s₁, by simpa [heq] using hall s₂⟩
      rw [hset, canonicalSkipMeasure_def, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
      have hprod : ∏ s : S, ((skipGeomMeasure p)
            (if s = s₁ ∨ s = s₂ then Set.Ici ℓ else Set.univ)).toReal =
          ∏ _s ∈ ({s₁, s₂} : Finset S), p ^ ℓ := by
        rw [← Finset.prod_subset (Finset.subset_univ ({s₁, s₂} : Finset S))]
        · refine Finset.prod_congr rfl fun s hs ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot]
          exact skipGeomMeasure_real_Ici hp₀ hp₁ ℓ
        · intro s _ hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hs]
          exact probReal_univ
      rw [hprod, Finset.prod_pair heq, ← sq, ← pow_mul, mul_comm ℓ 2, pow_mul]
  simp_rw [hsq]
  rw [integral_finset_sum_real _ fun s₁ _ ↦ integrable_finset_sum_real _ fun s₂ _ ↦ hint_pair s₁ s₂]
  simp_rw [integral_finset_sum_real _ fun s₂ _ ↦ hint_pair _ s₂, hpair_eval]
  have hinner : ∀ s₁ : S,
      (∑ s₂ : S, if s₁ = s₂ then p ^ ℓ else (p ^ 2) ^ ℓ) =
        p ^ ℓ + ((Fintype.card S : ℝ) - 1) * (p ^ 2) ^ ℓ := by
    intro s₁
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₁),
      ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
    have herase : ∑ s₂ ∈ Finset.univ.erase s₁, (if s₁ = s₂ then p ^ ℓ else (p ^ 2) ^ ℓ) =
        ∑ _s₂ ∈ Finset.univ.erase s₁, (p ^ 2) ^ ℓ :=
      Finset.sum_congr rfl fun s₂ hs₂ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hs₂)
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s₁),
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨s₁⟩), Nat.cast_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Exact expected total node count across all layers `ℓ ≥ 0`:
`𝔼[skipTotalNodes] = |S|^2 / (1 - p^2) + p * |S| / (1 - p^2)`. -/
theorem expected_skipTotalNodes_eq (S : Type*) [Fintype S] [Nonempty S] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∫ ω, (skipTotalNodes ω : ℝ) ∂canonicalSkipMeasure S p =
      (Fintype.card S : ℝ) ^ 2 / (1 - p ^ 2) +
        p * (Fintype.card S : ℝ) / (1 - p ^ 2) := by
  let F : ℕ → (S → ℕ) → ℝ := fun ℓ ω ↦ (skipLayerSize ω ℓ : ℝ) ^ 2
  have hF_meas : ∀ ℓ : ℕ, Measurable (F ℓ) := fun _ ↦ Measurable.of_discrete
  have hF_int : ∀ ℓ : ℕ, Integrable (F ℓ) (canonicalSkipMeasure S p) := by
    intro ℓ
    refine Integrable.of_bound (hF_meas ℓ).aestronglyMeasurable
      ((Fintype.card S : ℝ) ^ 2) (ae_of_all _ fun ω ↦ ?_)
    have hnn : (0 : ℝ) ≤ (skipLayerSize ω ℓ : ℝ) ^ 2 := sq_nonneg _
    simp only [F, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact pow_le_pow_left₀ (Nat.cast_nonneg (skipLayerSize ω ℓ))
      (Nat.cast_le.mpr (skipLayerSize_le_card ω ℓ)) 2
  have hF_exp : ∀ ℓ : ℕ, ∫ ω, ‖F ℓ ω‖ ∂canonicalSkipMeasure S p =
      (Fintype.card S : ℝ) * p ^ ℓ +
        (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) - 1) * (p ^ 2) ^ ℓ := by
    intro ℓ
    have hnorm : (fun ω ↦ ‖F ℓ ω‖) = F ℓ := by
      ext ω
      simp [F]
    rw [hnorm]
    exact expected_skipLayerSize_sq S hp₀ hp₁ ℓ
  have hgeom1 : HasSum (fun ℓ : ℕ ↦ (Fintype.card S : ℝ) * p ^ ℓ)
      ((Fintype.card S : ℝ) * (1 - p)⁻¹) :=
    (hasSum_geometric_of_lt_one hp₀.le hp₁).mul_left _
  have hp2_lt1 : p ^ 2 < 1 := by nlinarith
  have hgeom2 : HasSum (fun ℓ : ℕ ↦
      (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) - 1) * (p ^ 2) ^ ℓ)
      ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) - 1) * (1 - p ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (sq_nonneg p) hp2_lt1).mul_left _
  have hsum_all : HasSum (fun ℓ : ℕ ↦ ∫ ω, ‖F ℓ ω‖ ∂canonicalSkipMeasure S p)
      ((Fintype.card S : ℝ) * (1 - p)⁻¹ +
        (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) - 1) * (1 - p ^ 2)⁻¹) := by
    simp_rw [hF_exp]
    exact hgeom1.add hgeom2
  have htsum_eq : (fun ω : S → ℕ ↦ (skipTotalNodes ω : ℝ)) = fun ω ↦ ∑' ℓ : ℕ, F ℓ ω := by
    ext ω
    exact skipTotalNodes_cast_eq_tsum ω
  rw [htsum_eq, ← integral_tsum_of_summable_integral_norm hF_int hsum_all.summable]
  have hterm_eq : (fun ℓ : ℕ ↦ ∫ ω, F ℓ ω ∂canonicalSkipMeasure S p) =
      fun ℓ : ℕ ↦ ∫ ω, ‖F ℓ ω‖ ∂canonicalSkipMeasure S p := by
    ext ℓ
    congr 1
    ext ω
    simp [F]
  rw [hterm_eq, hsum_all.tsum_eq]
  have h1p : 1 - p ≠ 0 := by linarith
  have h1p2 : 1 - p ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- Quadratic upper bound on expected total nodes:
`𝔼[skipTotalNodes] ≤ 2 * |S|^2 / (1 - p^2)`. -/
theorem expected_skipTotalNodes_le (S : Type*) [Fintype S] [Nonempty S] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∫ ω, (skipTotalNodes ω : ℝ) ∂canonicalSkipMeasure S p ≤
      2 * (Fintype.card S : ℝ) ^ 2 / (1 - p ^ 2) := by
  rw [expected_skipTotalNodes_eq S hp₀ hp₁]
  have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
  have hn1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty S›
  have hpn : p * (Fintype.card S : ℝ) ≤ (Fintype.card S : ℝ) ^ 2 := by nlinarith
  rw [← add_div, div_le_div_iff_of_pos_right h1p2]
  linarith

end TotalSpaceBounds

end Papers.arxiv_2310_18446
