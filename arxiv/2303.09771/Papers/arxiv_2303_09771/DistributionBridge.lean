module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "The spread of an epidemic: a game-theoretic approach",
   arXiv:2303.09771 (v1), https://arxiv.org/abs/2303.09771v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09771.LimitingAction
public import Papers.arxiv_2303_09771.StirlingLaw

import Mathlib.Tactic.Linarith

/-!
# Section 3 Distribution Bridges and Scaling Invariance

Common Section 3 distribution bridges: off-diagonal weight scaling invariance `g_{ij} = c` for
`c ≠ 0` (`diseasepaper.tex:391-393`), permutation-symmetry reduction of limiting infected-set laws
to cardinality laws, and event-level reduction of limiting action-profile laws to infected-set
laws.

## Main declarations

- `Papers.arxiv_2303_09771.dvspLimInfected_const_offDiag_eq`,
  `dvspLimAction_const_offDiag_eq`, `infiniteSchedulesMeasure_real_limInfected_const_offDiag_eq`,
  `infiniteSchedulesMeasure_real_limAction_const_offDiag_eq`: Section 3 Remark (`g_{ij} = c ≠ 0`).
- `Papers.arxiv_2303_09771.zero_mem_dvspLimInfected_initial`,
  `infiniteSchedulesMeasure_real_limInfected_eq_zero_of_notMem`,
  `infiniteSchedulesMeasure_real_limInfected_eq_of_card`,
  `infiniteSchedulesMeasure_real_limInfected_eq_div_choose`: symmetry bridges for `I(S_∞)`.
- `Papers.arxiv_2303_09771.infiniteSchedulesMeasure_real_card_priorAgents_mem`,
  `infiniteSchedulesMeasure_real_limAction_eq_one`,
  `infiniteSchedulesMeasure_real_limAction_eq_of_mem_actionProfileClass`,
  `infiniteSchedulesMeasure_real_limAction_eq_zero_of_not_mem`,
  `dvspLimInfected_eq_erase_of_action_tau_and_pos`: probability bridges for `a_N(S_∞)` and
  persistence of single-survivor absorbing states at action `τ`.

## Source correspondence

Source: `diseasepaper.tex` (`arXiv:2303.09771v1`):
- `diseasepaper.tex:385-393`: Section 3 homogeneous setup and `g_{ij} = c` scaling remark.
- `diseasepaper.tex:395-401`, `1993-2068`: action-profile bridges to `I(S_∞)`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

namespace Papers.arxiv_2303_09771

section DistributionBridges

/-- Scaling off-diagonal interaction weights by any `c ≠ 0` leaves `dvspLimInfected` invariant. -/
theorem dvspLimInfected_const_offDiag_eq {n : ℕ} {c : ℝ} (hc : c ≠ 0) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) :
    dvspLimInfected (fun i j ↦ if i = j then 0 else c) τ S₀ v =
      dvspLimInfected (completeGraph n) τ S₀ v := by
  ext i
  simp only [mem_dvspLimInfected_iff, dvsp_const_offDiag_eq hc]

/-- Scaling off-diagonal interaction weights by any `c ≠ 0` leaves `dvspLimAction` invariant. -/
theorem dvspLimAction_const_offDiag_eq {n : ℕ} {c : ℝ} (hc : c ≠ 0) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) :
    dvspLimAction (fun i j ↦ if i = j then 0 else c) τ S₀ v =
      dvspLimAction (completeGraph n) τ S₀ v := by
  ext i
  simp only [dvspLimAction_def, dvsp_const_offDiag_eq hc]

/-- For any `c ≠ 0`, the limiting infected-set distribution under off-diagonal weights `c` agrees
with that on `completeGraph n`. -/
theorem infiniteSchedulesMeasure_real_limInfected_const_offDiag_eq {n : ℕ} {c : ℝ}
    (hc : c ≠ 0) (τ : Fin n → ℝ) (S₀ : EpidemicState n) (J : Finset (Fin n)) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimInfected (fun i j ↦ if i = j then 0 else c) τ S₀ v.1 = J} =
      (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n | dvspLimInfected (completeGraph n) τ S₀ v.1 = J} := by
  simp only [dvspLimInfected_const_offDiag_eq hc]

/-- For any `c ≠ 0`, the limiting action-profile distribution under off-diagonal weights `c` agrees
with that on `completeGraph n`. -/
theorem infiniteSchedulesMeasure_real_limAction_const_offDiag_eq {n : ℕ} {c : ℝ}
    (hc : c ≠ 0) (τ : Fin n → ℝ) (S₀ : EpidemicState n) (x : Fin n → unitInterval) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimAction (fun i j ↦ if i = j then 0 else c) τ S₀ v.1 = x} =
      (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n | dvspLimAction (completeGraph n) τ S₀ v.1 = x} := by
  simp only [dvspLimAction_const_offDiag_eq hc]

/-- Initial infected agent `0` always belongs to `dvspLimInfected` from `initialState n a`. -/
theorem zero_mem_dvspLimInfected_initial {n : ℕ} [NeZero n] (g : Fin n → Fin n → ℝ) (τ : ℝ)
    (a : unitInterval) (v : ℕ → Fin n) :
    (0 : Fin n) ∈ dvspLimInfected g (constImmunity n τ) (initialState n a) v :=
  infected_subset_dvspLimInfected g (constImmunity n τ) (initialState n a) v 0
    (by simp [infected_initialState])

/-- Any subset `J` omitting `0` has limiting-infected probability `0`. -/
theorem infiniteSchedulesMeasure_real_limInfected_eq_zero_of_notMem {n : ℕ} [NeZero n]
    (τ : ℝ) (a : unitInterval) {J : Finset (Fin n)} (h0 : (0 : Fin n) ∉ J) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = J} =
      0 := by
  have hemp :
      {v : infiniteSchedules n |
        dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = J} =
        ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    exact h0 (h ▸ zero_mem_dvspLimInfected_initial (completeGraph n) τ a v.1)
  rw [hemp, measureReal_empty]

/-- Permutation invariance of limiting infected-set probabilities under permutations fixing `0`. -/
theorem infiniteSchedulesMeasure_real_limInfected_perm {n : ℕ} [NeZero n] (τ : ℝ)
    (a : unitInterval) (σ : Equiv.Perm (Fin n)) (hσ0 : σ 0 = 0) (J : Finset (Fin n)) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
            J.map σ.toEmbedding} =
      (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = J} := by
  have hmeasJ : MeasurableSet
      {v : ℕ → Fin n |
        dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v = J} :=
    measurableSet_dvspLimInfected_eq _ _ _ _
  have hmeasMap : MeasurableSet
      {v : ℕ → Fin n |
        dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v =
          J.map σ.toEmbedding} :=
    measurableSet_dvspLimInfected_eq _ _ _ _
  have hpre :
      ((fun v (t : ℕ) ↦ σ (v t)) ⁻¹'
        {v : ℕ → Fin n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v =
            J.map σ.toEmbedding}) =
        {v : ℕ → Fin n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v = J} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, dvspLimInfected_perm τ a σ hσ0 v]
    exact (Finset.map_injective σ.toEmbedding).eq_iff
  rw [show {v : infiniteSchedules n |
        dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
          J.map σ.toEmbedding} =
      Subtype.val ⁻¹' {v : ℕ → Fin n |
        dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v =
          J.map σ.toEmbedding} from rfl,
    show {v : infiniteSchedules n |
        dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = J} =
      Subtype.val ⁻¹' {v : ℕ → Fin n |
        dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v = J} from rfl,
    infiniteSchedulesMeasure_real_preimage hmeasMap, infiniteSchedulesMeasure_real_preimage hmeasJ,
    ← hpre, agentSeqMeasure_real_preimage_perm σ hmeasMap]

/-- Any two subsets `J₁, J₂` of the same cardinality containing `0` have equal limiting infected
probabilities. -/
theorem infiniteSchedulesMeasure_real_limInfected_eq_of_card {n : ℕ} [NeZero n] (τ : ℝ)
    (a : unitInterval) {J₁ J₂ : Finset (Fin n)} (h0₁ : (0 : Fin n) ∈ J₁)
    (h0₂ : (0 : Fin n) ∈ J₂) (hcard : #J₁ = #J₂) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = J₁} =
      (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = J₂} := by
  obtain ⟨σ, hσ0, hmap⟩ := exists_perm_fix_zero_map_finset h0₁ h0₂ hcard
  rw [← hmap, infiniteSchedulesMeasure_real_limInfected_perm τ a σ hσ0 J₁]

/-- By permutation symmetry, `P(I_∞ = J) = P(#I_∞ = #J) / (n - 1).choose (#J - 1)` whenever
`0 ∈ J`. -/
theorem infiniteSchedulesMeasure_real_limInfected_eq_div_choose {n : ℕ} [NeZero n] (τ : ℝ)
    (a : unitInterval) {J : Finset (Fin n)} (h0 : (0 : Fin n) ∈ J) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = J} =
      (infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
              #J} /
        ((n - 1).choose (#J - 1) : ℝ) := by
  let P : Finset (Finset (Fin n)) := (Finset.univ.erase (0 : Fin n)).powersetCard (#J - 1)
  have h1J : 1 ≤ #J := Finset.card_pos.mpr ⟨0, h0⟩
  have hJn : #J ≤ n := by simpa using Finset.card_le_univ J
  have hunion :
      {v : infiniteSchedules n |
          #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) = #J} =
        ⋃ K ∈ P, {v : infiniteSchedules n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
            insert 0 K} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, P, Finset.mem_powersetCard]
    refine ⟨fun hcard ↦ ?_, fun ⟨K, ⟨hsub, hKc⟩, hv⟩ ↦ ?_⟩
    · let I := dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1
      have h0I : (0 : Fin n) ∈ I := zero_mem_dvspLimInfected_initial (completeGraph n) τ a v.1
      refine ⟨I.erase 0, ⟨Finset.erase_subset_erase 0 (Finset.subset_univ _), ?_⟩, ?_⟩
      · rw [Finset.card_erase_of_mem h0I, hcard]
      · exact (Finset.insert_erase h0I).symm
    · have h0K : (0 : Fin n) ∉ K := fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
      rw [hv, Finset.card_insert_of_notMem h0K, hKc]
      omega
  have hdisj : Set.PairwiseDisjoint (P : Set (Finset (Fin n)))
      (fun K ↦ {v : infiniteSchedules n |
        dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
          insert 0 K}) := by
    intro K₁ hK₁ K₂ hK₂ hne
    exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      have h0₁ : (0 : Fin n) ∉ K₁ := fun h ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hK₁).1 h)).1 rfl
      have h0₂ : (0 : Fin n) ∉ K₂ := fun h ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hK₂).1 h)).1 rfl
      have hins : insert (0 : Fin n) K₁ = insert (0 : Fin n) K₂ := hv₁.symm.trans hv₂
      have heq := congrArg (fun S : Finset (Fin n) ↦ S.erase 0) hins
      simp only [Finset.erase_insert h0₁, Finset.erase_insert h0₂] at heq
      exact hne heq
  have hmeas : ∀ K ∈ P, MeasurableSet {v : infiniteSchedules n |
      dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
        insert 0 K} := fun K _ ↦
    (measurableSet_dvspLimInfected_eq _ _ _ _).preimage measurable_subtype_coe
  have hterm : ∀ K ∈ P,
      (infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
              insert 0 K} =
        (infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = J} := by
    intro K hK
    have hsub := (Finset.mem_powersetCard.mp hK).1
    have hKc := (Finset.mem_powersetCard.mp hK).2
    have h0K : (0 : Fin n) ∉ K := fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
    exact infiniteSchedulesMeasure_real_limInfected_eq_of_card τ a
      (Finset.mem_insert_self 0 K) h0 (by rw [Finset.card_insert_of_notMem h0K, hKc]; omega)
  have hsum :
      (infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
              #J} =
        ((n - 1).choose (#J - 1) : ℝ) *
          (infiniteSchedulesMeasure n).real
            {v : infiniteSchedules n |
              dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
                J} := by
    rw [hunion, measureReal_biUnion_finset hdisj hmeas, Finset.sum_congr rfl hterm,
      Finset.sum_const, nsmul_eq_mul]
    simp [P, Finset.card_powersetCard, Finset.card_erase_of_mem]
  have hpos : ((n - 1).choose (#J - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  exact (eq_div_iff hpos).mpr (by rw [mul_comm, ← hsum])

/-- For any set `S` of sizes `l < n`, the event `#(priorAgents v.1) ∈ S` has probability
`#S / n` under `infiniteSchedulesMeasure n`. -/
theorem infiniteSchedulesMeasure_real_card_priorAgents_mem {n : ℕ} [NeZero n]
    (S : Finset ℕ) (hS : ∀ l ∈ S, l < n) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n | #(priorAgents v.1) ∈ S} = (#S : ℝ) / (n : ℝ) := by
  have hunion :
      {v : infiniteSchedules n | #(priorAgents v.1) ∈ S} =
        ⋃ l ∈ S, {v : infiniteSchedules n | #(priorAgents v.1) = l} := by
    ext v
    simp
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ)
      (fun l ↦ {v : infiniteSchedules n | #(priorAgents v.1) = l}) := by
    intro l₁ _ l₂ _ hne
    exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne (hv₁.symm.trans hv₂)
  have hmeas : ∀ l ∈ S,
      MeasurableSet {v : infiniteSchedules n | #(priorAgents v.1) = l} := by
    intro l _
    have hm_set : MeasurableSet {v : ℕ → Fin n | #(priorAgents v) = l} := by
      have heq : {v : ℕ → Fin n | #(priorAgents v) = l} =
          ⋃ W ∈ (Finset.univ.erase (0 : Fin n)).powersetCard l,
            {v : ℕ → Fin n | priorAgents v = W} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard]
        refine ⟨fun hc ↦ ⟨priorAgents v, ⟨fun i hi ↦ Finset.mem_erase.mpr
          ⟨fun h0 ↦ zero_notMem_priorAgents v (h0 ▸ hi), Finset.mem_univ i⟩, hc⟩, rfl⟩,
          fun ⟨W, ⟨_, hc⟩, hW⟩ ↦ hW ▸ hc⟩
      rw [heq]
      exact MeasurableSet.biUnion
        (Finset.countable_toSet ((Finset.univ.erase (0 : Fin n)).powersetCard l))
        fun W _ ↦ measurableSet_priorAgents_eq W
    exact hm_set.preimage measurable_subtype_coe
  rw [hunion, measureReal_biUnion_finset hdisj hmeas]
  have hterm : ∀ l ∈ S,
      (infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n | #(priorAgents v.1) = l} =
        1 / (n : ℝ) :=
    fun l hl ↦ infiniteSchedulesMeasure_real_card_priorAgents_eq (hS l hl)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Under `infiniteSchedulesMeasure n` with `0 < τ`, `dvspLimAction = 1` holds on a schedule `v`
if and only if `(#I_∞ : ℝ) ≤ ((n : ℝ) - 1) * τ` or `#I_∞ = n`. -/
theorem infiniteSchedulesMeasure_real_limAction_eq_one {n : ℕ} [NeZero n] {τ : ℝ} (hτ : 0 < τ)
    (a : unitInterval) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = 1} =
      (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          (#(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) : ℝ) ≤
              ((n : ℝ) - 1) * τ ∨
            #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
              n} := by
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h1 ↦ ?_, fun hor ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have hle_n :
        #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) ≤ n := by
      simpa using Finset.card_le_univ
        (dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1)
    have hlt_n :
        #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) < n :=
      lt_of_le_of_ne hle_n hnot.2
    have hsub : dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 ⊂
        Finset.univ :=
      Finset.ssubset_univ_iff.mpr fun hU ↦ by
        have hc := congrArg Finset.card hU
        rw [Finset.card_univ, Fintype.card_fin] at hc
        omega
    obtain ⟨i, _, hi⟩ := Finset.exists_of_ssubset hsub
    have hlt1 := (coe_dvspLimAction_of_lt_card_limInfected hτ v.2 hnot.1 hi).2
    have hi1 : (dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 i :
        ℝ) = 1 := by
      simp [h1]
    exact hlt1.ne hi1
  · rcases hor with hle | hn
    · exact dvspLimAction_eq_one_of_card_limInfected_le hτ v.2 hle
    · have huniv :
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
            Finset.univ :=
        Finset.eq_univ_of_card
          (dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1)
          (by simpa using hn)
      funext i
      exact dvspLimAction_eq_one_of_mem_limInfected v.2 (by rw [huniv]; exact Finset.mem_univ i)

/-- Under `infiniteSchedulesMeasure n` with `0 < τ`, for any `x ∈ actionProfileClass n τ m` with
`1 ≤ m < n` and `((n : ℝ) - 1) * τ < m`, `P(a_N(S_∞) = x) = P(#I(S_∞) = m) / (n-1).choose (m-1)`.
-/
theorem infiniteSchedulesMeasure_real_limAction_eq_of_mem_actionProfileClass {n : ℕ} [NeZero n]
    {τ : ℝ} (hτ : 0 < τ) (a : unitInterval) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (hm_gt : ((n : ℝ) - 1) * τ < (m : ℝ)) {x : Fin n → unitInterval}
    (hx : x ∈ actionProfileClass n τ m) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
      (infiniteSchedulesMeasure n).real
          {v : infiniteSchedules n |
            #(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) =
              m} /
        ((n - 1).choose (m - 1) : ℝ) := by
  obtain ⟨J, h0J, hJcard, rfl⟩ := (mem_actionProfileClass_iff_exists_finset hτ hm_gt hm1).mp hx
  have hx_ne1 : profileOfInfected τ J ≠ 1 :=
    ne_one_of_mem_actionProfileClass_of_lt hτ hm_gt hm1 hmn
      ((mem_actionProfileClass_iff_exists_finset hτ hm_gt hm1).mpr ⟨J, h0J, hJcard, rfl⟩)
  have hev :
      {v : infiniteSchedules n |
        dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
          profileOfInfected τ J} =
        {v : infiniteSchedules n |
          dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = J} := by
    ext v
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hact ↦ ?_, fun hinf ↦ ?_⟩
    · have hgt : ((n : ℝ) - 1) * τ <
          (#(dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1) :
            ℝ) := by
        by_contra hle
        push Not at hle
        exact hx_ne1 (hact.symm.trans (dvspLimAction_eq_one_of_card_limInfected_le hτ v.2 hle))
      have hprof := (dvspLimAction_eq_profileOfInfected_of_lt hτ v.2 hgt).symm.trans hact
      exact profileOfInfected_injective hτ hgt (hJcard.symm ▸ hm_gt) hprof
    · rw [← hinf]
      exact dvspLimAction_eq_profileOfInfected_of_lt hτ v.2 (hinf ▸ hJcard.symm ▸ hm_gt)
  rw [hev, infiniteSchedulesMeasure_real_limInfected_eq_div_choose τ a h0J, hJcard]

/-- If `x ≠ 1` and `x` belongs to no `actionProfileClass n τ m` with `1 ≤ m < n` and
`((n : ℝ) - 1) * τ < m`, then `P(a_N(S_∞) = x) = 0`. -/
theorem infiniteSchedulesMeasure_real_limAction_eq_zero_of_not_mem {n : ℕ} [NeZero n]
    {τ : ℝ} (hτ : 0 < τ) (a : unitInterval) {x : Fin n → unitInterval} (hx1 : x ≠ 1)
    (hxA : ∀ m : ℕ, 1 ≤ m → m < n → ((n : ℝ) - 1) * τ < (m : ℝ) →
      x ∉ actionProfileClass n τ m) :
    (infiniteSchedulesMeasure n).real
        {v : infiniteSchedules n |
          dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
      0 := by
  have hemp :
      {v : infiniteSchedules n |
        dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 = x} =
        ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hact
    let I := dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v.1
    by_cases hle : (#I : ℝ) ≤ ((n : ℝ) - 1) * τ
    · exact hx1 (hact.symm.trans (dvspLimAction_eq_one_of_card_limInfected_le hτ v.2 hle))
    · push Not at hle
      have hIn : #I ≤ n := by simpa using Finset.card_le_univ I
      rcases eq_or_lt_of_le hIn with hIeq | hIlt
      · have huniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hIeq)
        have h1 : dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v.1 =
            1 := by
          funext i
          exact dvspLimAction_eq_one_of_mem_limInfected v.2
            (by rw [show dvspLimInfected (completeGraph n) (constImmunity n τ)
              (initialState n a) v.1 = Finset.univ from huniv]; exact Finset.mem_univ i)
        exact hx1 (hact.symm.trans h1)
      · have h0I : (0 : Fin n) ∈ I := zero_mem_dvspLimInfected_initial (completeGraph n) τ a v.1
        have hm1 : 1 ≤ #I := Finset.card_pos.mpr ⟨0, h0I⟩
        have hmem := dvspLimAction_mem_actionProfileClass_of_lt hτ v.2 h0I hle
        exact hxA #I hm1 hIlt hle (hact ▸ hmem)
  rw [hemp, measureReal_empty]

/-- If at epoch `t₀` on `completeGraph n` (`2 ≤ n`, `0 < τ ≤ 1`), `I(S_{t₀}) = Finset.univ.erase i`,
`a_i(S_{t₀}) = τ`, and `a_k(S_{t₀}) > 0` for all `k ≠ i`, then `I(S_t) = Finset.univ.erase i` for
all `t ≥ t₀` and hence `dvspLimInfected (completeGraph n) (constImmunity n τ) S₀ v =
Finset.univ.erase i`. -/
theorem dvspLimInfected_eq_erase_of_action_tau_and_pos {n : ℕ} (hn : 2 ≤ n) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {S₀ : EpidemicState n} {v : ℕ → Fin n} {i : Fin n} {t₀ : ℕ}
    (hI : (dvsp (completeGraph n) (constImmunity n τ) S₀ v t₀).infected = Finset.univ.erase i)
    (hai : ((dvsp (completeGraph n) (constImmunity n τ) S₀ v t₀).action i : ℝ) = τ)
    (hapos : ∀ k ≠ i,
      0 < ((dvsp (completeGraph n) (constImmunity n τ) S₀ v t₀).action k : ℝ)) :
    (∀ t ≥ t₀,
        (dvsp (completeGraph n) (constImmunity n τ) S₀ v t).infected = Finset.univ.erase i) ∧
      dvspLimInfected (completeGraph n) (constImmunity n τ) S₀ v = Finset.univ.erase i := by
  have hexp_one : ∀ T : EpidemicState n, T.infected = Finset.univ.erase i →
      (∀ k ≠ i, 0 < (T.action k : ℝ)) → viralExposure (completeGraph n) T i = 1 := by
    intro T hTI hTpos
    rw [viralExposure_completeGraph, hTI, Finset.erase_eq_of_notMem (Finset.notMem_erase i _)]
    have hden_pos : 0 < ∑ k ∈ Finset.univ.erase i, (T.action k : ℝ) := by
      obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega : 0 < #(Finset.univ.erase i))
      exact Finset.sum_pos' (fun k _ ↦ (T.action k).2.1)
        ⟨k₀, hk₀, hTpos k₀ (Finset.mem_erase.mp hk₀).1⟩
    exact div_self hden_pos.ne'
  have hinv : ∀ t ≥ t₀,
      (dvsp (completeGraph n) (constImmunity n τ) S₀ v t).infected = Finset.univ.erase i ∧
        ((dvsp (completeGraph n) (constImmunity n τ) S₀ v t).action i : ℝ) = τ ∧
        ∀ k ≠ i, 0 < ((dvsp (completeGraph n) (constImmunity n τ) S₀ v t).action k : ℝ) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨hI, hai, hapos⟩
    | succ s _ ih =>
      let S := dvsp (completeGraph n) (constImmunity n τ) S₀ v s
      let Smid := dvspMidAt (completeGraph n) (constImmunity n τ) S₀ v s
      have hSmid_pos : ∀ k ≠ i, 0 < (Smid.action k : ℝ) := by
        intro k hk
        dsimp only [Smid]
        rw [action_dvspMidAt]
        by_cases hvk : v s = k
        · rw [hvk, Function.update_self, bestResponse_of_mem_infected
            (by rw [ih.1]; exact Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩), Set.Icc.coe_one]
          exact zero_lt_one
        · rw [Function.update_of_ne (Ne.symm hvk)]
          exact ih.2.2 k hk
      have hSmid_i : (Smid.action i : ℝ) = τ := by
        dsimp only [Smid]
        rw [action_dvspMidAt]
        by_cases hvi : v s = i
        · have hrS : viralExposure (completeGraph n) S i = 1 := hexp_one S ih.1 ih.2.2
          rw [hvi, Function.update_self, coe_bestResponse_of_notMem_of_pos
            (by rw [ih.1]; exact Finset.notMem_erase i _) (by rw [hrS]; exact zero_lt_one)
            hτ0.le, hrS, constImmunity_apply, div_one, min_eq_right hτ1]
        · rw [Function.update_of_ne (Ne.symm hvi)]
          exact ih.2.1
      have hrSmid : viralExposure (completeGraph n) Smid i = 1 :=
        hexp_one Smid (by simp only [Smid, infected_dvspMidAt, ih.1]) hSmid_pos
      have hI_next : (dvsp (completeGraph n) (constImmunity n τ) S₀ v (s + 1)).infected =
          Finset.univ.erase i := by
        ext j
        rw [infected_dvsp_succ, ih.1, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun hj ↦ hj.elim id fun ⟨_, hlt⟩ ↦ ⟨fun hji ↦ ?_, Finset.mem_univ j⟩,
          fun ⟨hji, _⟩ ↦ Or.inl ⟨hji, Finset.mem_univ j⟩⟩
        subst hji
        change (Smid.action j : ℝ) * viralExposure (completeGraph n) Smid j >
          constImmunity n τ j at hlt
        rw [hSmid_i, hrSmid, mul_one, constImmunity_apply] at hlt
        exact hlt.not_ge le_rfl
      refine ⟨hI_next, ?_, ?_⟩
      · simpa only [dvsp_succ, action_dvspStep, dvspMidAt_def, S, Smid] using hSmid_i
      · intro k hk
        simpa only [dvsp_succ, action_dvspStep, dvspMidAt_def, S, Smid] using hSmid_pos k hk
  refine ⟨fun t ht ↦ (hinv t ht).1, Finset.Subset.antisymm (fun k hk ↦ ?_)
    (hI ▸ infected_subset_dvspLimInfected (completeGraph n) (constImmunity n τ) S₀ v t₀)⟩
  obtain ⟨t, ht⟩ := mem_dvspLimInfected_iff.mp hk
  exact (le_total t t₀).elim (fun h ↦ hI ▸ infected_dvsp_mono _ _ _ _ h ht)
    fun h ↦ (hinv t h).1 ▸ ht

end DistributionBridges

end Papers.arxiv_2303_09771
