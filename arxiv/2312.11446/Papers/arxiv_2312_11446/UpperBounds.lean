module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wallace Peaslee, Attila Sali, Jun Yan, "An
   intermediate case of exponential multivalued forbidden matrix configuration",
   arXiv:2312.11446, https://arxiv.org/abs/2312.11446. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11446.BadChoiceReduction
public import Papers.arxiv_2312_11446.ExtremalClosedSets
public import Papers.arxiv_2312_11446.LowerRecurrence
public import Papers.arxiv_2312_11446.UpperBoundInequalities

import Mathlib.Tactic

/-!
# Upper Bounds on `H(m, α)` and `forb(m, r, M)`

This module completes Section 4.3 (`\subsection{Proofs of Theorem \ref{thm:upperbds} and Theorem
\ref{thm:generalupperbds}}`) and proves Theorem 6.1 of Section 6 from
Wallace Peaslee, Attila Sali, and Jun Yan, *An intermediate case of exponential multivalued
forbidden matrix configuration* (`arXiv:2312.11446v1`), under standard Lean axioms.

## Main declarations

- `normTCMWeight`, `normTCMWeight_def`: normalized extremal TCM weight
  `h(m, α) = 2 H(m, α) / (m α^m)`.
- `maxTCMWeight_four`, `maxTCMWeight_five`, `maxTCMWeight_six`, `maxTCMWeight_six_two`,
  `maxTCMWeight_two_eq_one` through `maxTCMWeight_two_eq_six`,
  `normTCMWeight_two_eq_one` through `normTCMWeight_two_eq_six`: exact formulas for `H(4, α)`,
  `H(5, α)`, `H(6, α)` (`2 ≤ α`), and exact table values of `H(m, 2)` and `h(m, 2)` for `m = 1..6`.
- `epsUpper`, `epsUpper_def`, `normTCMWeight_add_le_epsUpper`, `epsUpper_lt`: inductive upper
  bound `h(m, α) + 2 / ((α^2 - 1) α^m) ≤ (α^2 + 1) / (α^2 (α^2 - 1)) + ε(m, α)` for `2 ≤ m` and
  `2 ≤ α`.
- `maxTCMWeight_lt_general`, `maxTCMWeight_le_general`, `maxTCMWeight_le_general_all`,
  `maxTCMWeight_two_le`: general upper bound on `H(m, α)` (`2 ≤ α`) and specialization
  `H(m, 2) ≤ (83 / 192) m 2^{m - 1}` for all `m ≥ 0`.
- `forb_targetM_three_le`, `forb_targetM_le_sum_choose`, `forb_targetM_le`: 3-support column
  partition and general upper bound
  `forb(m, r, M) ≤ (1 + 83 / 192) m (r - 1)^{m - 1} + (r - 1)^m` for all `m ≥ 0` and `r ≥ 3`.

## Source correspondence

From `mainr_3.tex` (`arXiv:2312.11446v1`):

- Small-`m` table of `h(m)` for `m = 1..6` (`mainr_3.tex:879-890`): `normTCMWeight`,
  `maxTCMWeight_four`, `maxTCMWeight_five`, `maxTCMWeight_six`, `maxTCMWeight_six_two`,
  `maxTCMWeight_two_eq_one`..`maxTCMWeight_two_eq_six`,
  `normTCMWeight_two_eq_one`..`normTCMWeight_two_eq_six`.
- Theorem 6.1 (`\label{generalupper}`, `mainr_3.tex:1242`): `normTCMWeight_add_le_epsUpper`,
  `maxTCMWeight_le_general`, `maxTCMWeight_le_general_all`.
- Theorem 1.6 (`\label{thm:upperbds}`, `mainr_3.tex:116`, proof `mainr_3.tex:824-900`):
  `maxTCMWeight_two_le`.
- Theorem 1.7 (`\label{thm:generalupperbds}`, `mainr_3.tex:119`, proof `mainr_3.tex:903-913`):
  `forb_targetM_three_le`, `forb_targetM_le_sum_choose`, `forb_targetM_le`.

## Formalization Notes

None in this module (see `UpperBoundInequalities.lean` for the note on Lemma 4.8).
-/

public section

open Finset Function

namespace Papers.arxiv_2312_11446

/-! ### Normalized extremal weight `normTCMWeight` and partition decomposition -/

section SmallValuesAndPartition

/-- The normalized extremal TCM weight `h(m, α) = 2 H(m, α) / (m α^m)`. -/
noncomputable def normTCMWeight (m : ℕ) (α : ℝ) : ℝ :=
  2 * maxTCMWeight m α / ((m : ℝ) * α ^ m)

theorem normTCMWeight_def (m : ℕ) (α : ℝ) :
    normTCMWeight m α = 2 * maxTCMWeight m α / ((m : ℝ) * α ^ m) := by rfl

@[simp]
theorem normTCMWeight_zero (α : ℝ) : normTCMWeight 0 α = 0 := by
  simp [normTCMWeight]

@[simp]
theorem normTCMWeight_one (α : ℝ) : normTCMWeight 1 α = 0 := by
  simp [normTCMWeight]

theorem normTCMWeight_two {α : ℝ} (hα : α ≠ 0) :
    normTCMWeight 2 α = 1 / α ^ 2 := by
  rw [normTCMWeight_def, maxTCMWeight_two]
  norm_num
  field_simp [hα]

theorem normTCMWeight_three (α : ℝ) :
    normTCMWeight 3 α = 2 * (α + 2) / (3 * α ^ 3) := by
  rw [normTCMWeight_def, maxTCMWeight_three]; norm_num

theorem normTCMWeight_nonneg (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ normTCMWeight m α := by
  rw [normTCMWeight_def]
  exact div_nonneg (mul_nonneg (by positivity) (maxTCMWeight_nonneg m hα))
    (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hα m))

/-- Every finite family of subsets `S : Finset (Finset V)` admits a cardinality-nondecreasing
enumeration `Fin S.card ≃ S`. -/
private lemma exists_monotone_equiv_parts {V : Type*} (S : Finset (Finset V)) :
    ∃ A : Fin S.card ≃ S, Monotone fun j : Fin S.card ↦ (A j).1.card := by
  let e₀ : Fin S.card ≃ S := S.equivFin.symm
  let f : Fin S.card → ℕ := fun j ↦ (e₀ j).1.card
  exact ⟨(Tuple.sort f).trans e₀, Tuple.monotone_sort f⟩

/-- Decomposition of `2 * G.tcmWeight α` into internal closed-set weights and ordered cross-set
contributions along an enumeration of `G.maximalClosedSetPartition hV`. -/
private lemma two_mul_tcmWeight_eq_internal_add_cross {V : Type*} [Fintype V] [DecidableEq V]
    (G : TCM V) (hV : 2 ≤ Fintype.card V) {k : ℕ}
    (A : Fin k ≃ (G.maximalClosedSetPartition hV).parts) (α : ℝ) :
    2 * G.tcmWeight α =
      (∑ i : Fin k,
        2 * (G.restrict ((A i).1 : Set V)).tcmWeight α * α ^ (Fintype.card V - (A i).1.card)) +
      ∑ i : Fin k, ∑ x ∈ (A i).1, ∑ y ∈ Finset.univ \ (A i).1, α ^ G.edgeMult y x := by
  let P := G.maximalClosedSetPartition hV
  have hdisj :
      ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (fun i ↦ (A i).1) := by
    intro i₁ _ i₂ _ hne
    have hne_set : ((A i₁).1 : Set V) ≠ ((A i₂).1 : Set V) := fun h ↦
      hne (A.injective (Subtype.ext (Finset.coe_inj.mp h)))
    exact Finset.disjoint_coe.mp
      (((G.mem_maximalClosedSetPartition_iff hV).mp (A i₁).2).disjoint_of_ne
        ((G.mem_maximalClosedSetPartition_iff hV).mp (A i₂).2) hne_set)
  have huniv : (Finset.univ : Finset (Fin k)).biUnion (fun i ↦ (A i).1) = Finset.univ := by
    have hbi : P.parts.biUnion id = Finset.univ := by
      rw [← Finset.sup_eq_biUnion]; exact P.sup_parts
    ext w
    have hw_iff : w ∈ P.parts.biUnion id ↔ w ∈ (Finset.univ : Finset V) := by rw [hbi]
    rw [← hw_iff]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq]
    exact ⟨fun ⟨i, hw⟩ ↦ ⟨(A i).1, (A i).2, hw⟩,
      fun ⟨C, hC, hw⟩ ↦ ⟨A.symm ⟨C, hC⟩, by simpa using hw⟩⟩
  rw [G.tcmWeight_eq_half_sum_ne α]
  conv_lhs => rw [← huniv, Finset.sum_biUnion hdisj]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hAi_cl : G.IsClosedSet ((A i).1 : Set V) :=
    ((G.mem_maximalClosedSetPartition_iff hV).mp (A i).2).1
  have hint := TCM.sum_pow_edgeMult_of_isClosedSet hAi_cl α
  simp only [Set.ncard_coe_finset] at hint
  have htofin : ((A i).1 : Set V).toFinset = (A i).1 := by ext z; simp
  rw [htofin] at hint
  have hpart_y : ∀ x ∈ (A i).1,
      (∑ y ∈ Finset.univ, if x ≠ y then α ^ G.edgeMult x y else 0) =
        (∑ y ∈ (A i).1, if x ≠ y then α ^ G.edgeMult x y else 0) +
          ∑ y ∈ Finset.univ \ (A i).1, α ^ G.edgeMult y x := by
    intro x hx
    have hsplit : (Finset.univ : Finset V) = (A i).1 ∪ (Finset.univ \ (A i).1) :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
    have hd_y : Disjoint (A i).1 (Finset.univ \ (A i).1) := disjoint_sdiff_self_right
    conv_lhs => rw [hsplit, Finset.sum_union hd_y]
    congr 1
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hxy : x ≠ y := fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ hx)
    simp [hxy, G.edgeMult_comm x y]
  have hsum_ai : (∑ x ∈ (A i).1, ∑ y ∈ Finset.univ,
      if x ≠ y then α ^ G.edgeMult x y else 0) =
      (∑ x ∈ (A i).1, ∑ y ∈ (A i).1, if x ≠ y then α ^ G.edgeMult x y else 0) +
        ∑ x ∈ (A i).1, ∑ y ∈ Finset.univ \ (A i).1, α ^ G.edgeMult y x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx ↦ hpart_y x hx
  rw [Finset.sum_congr rfl (fun x _ ↦ by rw [huniv]), hsum_ai, hint]

/-- Every part of `G.maximalClosedSetPartition hV` has strictly fewer than `|V|` vertices. -/
private lemma card_lt_of_mem_maximalClosedSetPartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : TCM V) (hV : 2 ≤ Fintype.card V)
    {C : Finset V} (hC : C ∈ (G.maximalClosedSetPartition hV).parts) :
    C.card < Fintype.card V := by
  have hmax := (G.mem_maximalClosedSetPartition_iff hV).mp hC
  have hne : C ≠ Finset.univ := fun hu ↦ hmax.2.1 (by simpa [Finset.coe_eq_univ] using hu)
  exact lt_of_le_of_ne (by simpa using Finset.card_le_univ C) fun hcard ↦
    hne (Finset.eq_of_subset_of_card_le (Finset.subset_univ C) (by simpa using hcard.ge))

/-- Sum of cardinalities along `A : Fin k ≃ (G.maximalClosedSetPartition hV).parts`. -/
private lemma sum_card_equiv_parts {V : Type*} [Fintype V] [DecidableEq V]
    (G : TCM V) (hV : 2 ≤ Fintype.card V) {k : ℕ}
    (A : Fin k ≃ (G.maximalClosedSetPartition hV).parts) :
    ∑ i : Fin k, (A i).1.card = Fintype.card V := by
  have h1 : ∑ i : Fin k, (A i).1.card =
      ∑ C ∈ (G.maximalClosedSetPartition hV).parts.attach, C.1.card :=
    Equiv.sum_comp A (fun C ↦ C.1.card)
  rw [h1, Finset.sum_attach _ Finset.card]
  exact G.sum_card_maximalClosedSetPartition hV

/-- When `2 ≤ |V|` and all parts have size `≥ 2`, the partition has at least `2` parts and
`2 * #parts ≤ |V|`. -/
private lemma two_le_parts_card_and_two_mul_le {m : ℕ} (hm : 2 ≤ m) (G : TCM (Fin m))
    (hparts2 : ∀ A ∈ (G.maximalClosedSetPartition (by simpa using hm)).parts, 2 ≤ A.card) :
    2 ≤ (G.maximalClosedSetPartition (by simpa using hm)).parts.card ∧
      2 * (G.maximalClosedSetPartition (by simpa using hm)).parts.card ≤ m := by
  have hV : 2 ≤ Fintype.card (Fin m) := by simpa using hm
  obtain ⟨A₀, _⟩ := exists_monotone_equiv_parts (G.maximalClosedSetPartition hV).parts
  have hsum_c : ∑ i, (A₀ i).1.card = m := by
    have h := sum_card_equiv_parts G hV A₀
    rwa [Fintype.card_fin] at h
  have hge2 : ∀ i, 2 ≤ (A₀ i).1.card := fun i ↦ hparts2 (A₀ i).1 (A₀ i).2
  have hltm : ∀ i, (A₀ i).1.card < m := fun i ↦ by
    have h := card_lt_of_mem_maximalClosedSetPartition G hV (A₀ i).2
    rwa [Fintype.card_fin] at h
  have hk_le : 2 * (G.maximalClosedSetPartition hV).parts.card ≤ m := by
    have hle := Finset.card_nsmul_le_sum Finset.univ (fun i ↦ (A₀ i).1.card) 2 (fun i _ ↦ hge2 i)
    simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum_c] at hle
    omega
  refine ⟨?_, hk_le⟩
  by_contra hlt2
  have h01 : (G.maximalClosedSetPartition hV).parts.card = 0 ∨
      (G.maximalClosedSetPartition hV).parts.card = 1 := by omega
  rcases h01 with hk0 | hk1
  · have h0 : ∑ i : Fin 0, (A₀ (finCongr hk0.symm i)).1.card = m :=
      (Equiv.sum_comp (finCongr hk0.symm) fun j ↦ (A₀ j).1.card).trans hsum_c
    simp at h0; omega
  · have h1 : ∑ i : Fin 1, (A₀ (finCongr hk1.symm i)).1.card = m :=
      (Equiv.sum_comp (finCongr hk1.symm) fun j ↦ (A₀ j).1.card).trans hsum_c
    have := hltm (finCongr hk1.symm 0)
    simp only [Fin.sum_univ_one] at h1
    omega

/-- When `|A_i| + |A_j| = |V|` across two disjoint closed sets, every cross edge has multiplicity
`0`. -/
private lemma two_part_tcmWeight_le {m : ℕ} (hm : 2 ≤ m) (G : TCM (Fin m))
    (A : Fin 2 ≃ (G.maximalClosedSetPartition (by simpa using hm)).parts)
    {α : ℝ} (hα : 0 ≤ α) :
    G.tcmWeight α ≤
      maxTCMWeight (A 0).1.card α * α ^ (m - (A 0).1.card) +
        maxTCMWeight (A 1).1.card α * α ^ (m - (A 1).1.card) +
        ((A 0).1.card : ℝ) * ((A 1).1.card : ℝ) := by
  have hV : 2 ≤ Fintype.card (Fin m) := by simpa using hm
  have hdecomp := two_mul_tcmWeight_eq_internal_add_cross G hV A α
  rw [Fintype.card_fin] at hdecomp
  have hsum_ab : (A 0).1.card + (A 1).1.card = m := by
    have h := sum_card_equiv_parts G hV A
    rw [Fintype.card_fin] at h
    simpa [Fin.sum_univ_two] using h
  have hcl0 : G.IsClosedSet ((A 0).1 : Set (Fin m)) :=
    ((G.mem_maximalClosedSetPartition_iff hV).mp (A 0).2).1
  have hcl1 : G.IsClosedSet ((A 1).1 : Set (Fin m)) :=
    ((G.mem_maximalClosedSetPartition_iff hV).mp (A 1).2).1
  have hdisj01 : Disjoint ((A 0).1 : Set (Fin m)) ((A 1).1 : Set (Fin m)) := by
    have hne : ((A 0).1 : Set (Fin m)) ≠ ((A 1).1 : Set (Fin m)) := fun h ↦
      absurd (A.injective (Subtype.ext (Finset.coe_inj.mp h))) (by decide)
    exact ((G.mem_maximalClosedSetPartition_iff hV).mp (A 0).2).disjoint_of_ne
      ((G.mem_maximalClosedSetPartition_iff hV).mp (A 1).2) hne
  have huniv01 : (A 0).1 ∪ (A 1).1 = Finset.univ := by
    have hdisj_fin : Disjoint (A 0).1 (A 1).1 := Finset.disjoint_coe.mp hdisj01
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_union_of_disjoint hdisj_fin, hsum_ab, Finset.card_univ, Fintype.card_fin])
  have hcompl0 : Finset.univ \ (A 0).1 = (A 1).1 := by
    have heq := Finset.union_sdiff_cancel_left (Finset.disjoint_coe.mp hdisj01)
    rwa [huniv01] at heq
  have hcompl1 : Finset.univ \ (A 1).1 = (A 0).1 := by
    have heq := Finset.union_sdiff_cancel_left (Finset.disjoint_coe.mp hdisj01.symm)
    rwa [Finset.union_comm, huniv01] at heq
  have hmult0 : ∀ x ∈ (A 0).1, ∀ y ∈ (A 1).1, G.edgeMult y x = 0 := by
    intro x hx y hy
    have hle : G.edgeMult y x ≤ m - (A 1).1.card - (A 0).1.card := by
      simpa [Fintype.card_fin, Set.ncard_coe_finset] using
        TCM.edgeMult_cross_le_of_disjoint_isClosedSet hcl1 hcl0 hdisj01.symm hy hx
    omega
  have hmult1 : ∀ x ∈ (A 1).1, ∀ y ∈ (A 0).1, G.edgeMult y x = 0 := by
    intro x hx y hy
    have hle : G.edgeMult y x ≤ m - (A 0).1.card - (A 1).1.card := by
      simpa [Fintype.card_fin, Set.ncard_coe_finset] using
        TCM.edgeMult_cross_le_of_disjoint_isClosedSet hcl0 hcl1 hdisj01 hy hx
    omega
  have hcross0 : ∑ x ∈ (A 0).1, ∑ y ∈ Finset.univ \ (A 0).1, α ^ G.edgeMult y x =
      ((A 0).1.card : ℝ) * ((A 1).1.card : ℝ) := by
    rw [hcompl0, Finset.sum_congr rfl fun x hx ↦
      Finset.sum_congr rfl fun y hy ↦ by rw [hmult0 x hx y hy, pow_zero]]
    simp
  have hcross1 : ∑ x ∈ (A 1).1, ∑ y ∈ Finset.univ \ (A 1).1, α ^ G.edgeMult y x =
      ((A 1).1.card : ℝ) * ((A 0).1.card : ℝ) := by
    rw [hcompl1, Finset.sum_congr rfl fun x hx ↦
      Finset.sum_congr rfl fun y hy ↦ by rw [hmult1 x hx y hy, pow_zero]]
    simp
  have hint_le : ∀ i : Fin 2,
      (G.restrict ((A i).1 : Set (Fin m))).tcmWeight α ≤ maxTCMWeight (A i).1.card α := fun i ↦ by
    have hc : Fintype.card ((A i).1 : Set (Fin m)) = (A i).1.card := Fintype.card_coe (A i).1
    rw [← hc]; exact tcmWeight_le_maxTCMWeight_of_card _ α
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hcross0, hcross1] at hdecomp
  have h0 := mul_le_mul_of_nonneg_right (hint_le 0) (pow_nonneg hα (m - (A 0).1.card))
  have h1 := mul_le_mul_of_nonneg_right (hint_le 1) (pow_nonneg hα (m - (A 1).1.card))
  linarith

/-- Exact value `H(4, α) = 2 α^2 + 4` for every `2 ≤ α`. -/
theorem maxTCMWeight_four {α : ℝ} (hα : 2 ≤ α) :
    maxTCMWeight 4 α = 2 * α ^ 2 + 4 := by
  refine le_antisymm ?_ (maxTwoRecWeight_four α ▸ maxTwoRecWeight_le_maxTCMWeight 4 α)
  obtain ⟨G, hGw, hparts2⟩ := TCM.exists_extremal_maximalClosedSets_two_le (m := 4) (by decide) hα
  rw [← hGw]
  have hV : 2 ≤ Fintype.card (Fin 4) := by decide
  obtain ⟨hk_ge, hk_le⟩ := two_le_parts_card_and_two_mul_le (by decide) G hparts2
  have hk2 : (G.maximalClosedSetPartition hV).parts.card = 2 := by omega
  obtain ⟨A₀, _⟩ := exists_monotone_equiv_parts (G.maximalClosedSetPartition hV).parts
  let A : Fin 2 ≃ (G.maximalClosedSetPartition hV).parts := (finCongr hk2.symm).trans A₀
  have hsum_2 : ∑ i : Fin 2, (A i).1.card = 4 := by
    have h := sum_card_equiv_parts G hV A; rwa [Fintype.card_fin] at h
  have hc01 : (A 0).1.card = 2 ∧ (A 1).1.card = 2 := by
    simp only [Fin.sum_univ_two] at hsum_2
    have h0 := hparts2 (A 0).1 (A 0).2; have h1 := hparts2 (A 1).1 (A 1).2
    omega
  have hle := two_part_tcmWeight_le (by decide) G A (α := α) (by linarith)
  rw [hc01.1, hc01.2, maxTCMWeight_two] at hle
  norm_num at hle; linarith

/-- Exact value `H(5, α) = 2 α^3 + 2 α^2 + 6` for every `2 ≤ α`. -/
theorem maxTCMWeight_five {α : ℝ} (hα : 2 ≤ α) :
    maxTCMWeight 5 α = 2 * α ^ 3 + 2 * α ^ 2 + 6 := by
  refine le_antisymm ?_
    (TCM.exampleTCM5_tcmWeight α ▸ tcmWeight_le_maxTCMWeight TCM.exampleTCM5 α)
  obtain ⟨G, hGw, hparts2⟩ := TCM.exists_extremal_maximalClosedSets_two_le (m := 5) (by decide) hα
  rw [← hGw]
  have hV : 2 ≤ Fintype.card (Fin 5) := by decide
  obtain ⟨hk_ge, hk_le⟩ := two_le_parts_card_and_two_mul_le (by decide) G hparts2
  have hk2 : (G.maximalClosedSetPartition hV).parts.card = 2 := by omega
  obtain ⟨A₀, hA_mono₀⟩ := exists_monotone_equiv_parts (G.maximalClosedSetPartition hV).parts
  let A : Fin 2 ≃ (G.maximalClosedSetPartition hV).parts := (finCongr hk2.symm).trans A₀
  have hsum_2 : ∑ i : Fin 2, (A i).1.card = 5 := by
    have h := sum_card_equiv_parts G hV A; rwa [Fintype.card_fin] at h
  have hc01 : (A 0).1.card = 2 ∧ (A 1).1.card = 3 := by
    simp only [Fin.sum_univ_two] at hsum_2
    have h01 : (A 0).1.card ≤ (A 1).1.card := hA_mono₀ (by simp [Fin.le_def])
    have h0 := hparts2 (A 0).1 (A 0).2
    omega
  have hle := two_part_tcmWeight_le (by decide) G A (α := α) (by linarith)
  rw [hc01.1, hc01.2, maxTCMWeight_two, maxTCMWeight_three] at hle
  norm_num at hle; linarith

/-- Secant bound `α ^ d ≤ 1 + ((α ^ 2 - 1) / 2) * d` for `d ∈ {0, 1, 2}` and arbitrary `α : ℝ`. -/
private lemma pow_le_secant_of_le_two (α : ℝ) {d : ℕ} (hd : d ≤ 2) :
    α ^ d ≤ 1 + (α ^ 2 - 1) / 2 * (d : ℝ) := by
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · simp
  · norm_num; nlinarith [sq_nonneg (α - 1)]
  · norm_num

/-- Weight bound `w(G, α) ≤ 3 α^4 + 4 α^2 + 8` when `G : TCM (Fin 6)` has maximal closed set
partition of sizes `(2, 2, 2)`. -/
private lemma tcmWeight_six_three_pairs_le (G : TCM (Fin 6))
    (A : Fin 3 ≃ (G.maximalClosedSetPartition (by decide)).parts)
    (hc : ∀ i : Fin 3, (A i).1.card = 2) (α : ℝ) :
    G.tcmWeight α ≤ 3 * α ^ 4 + 4 * α ^ 2 + 8 := by
  have hV : 2 ≤ Fintype.card (Fin 6) := by decide
  have hcl : ∀ i : Fin 3, G.IsClosedSet ((A i).1 : Set (Fin 6)) := fun i ↦
    ((G.mem_maximalClosedSetPartition_iff hV).mp (A i).2).1
  have hdisj :
      ∀ i j : Fin 3, i ≠ j → Disjoint ((A i).1 : Set (Fin 6)) ((A j).1 : Set (Fin 6)) := by
    intro i j hne
    have hne_set : ((A i).1 : Set (Fin 6)) ≠ ((A j).1 : Set (Fin 6)) := fun h ↦
      hne (A.injective (Subtype.ext (Finset.coe_inj.mp h)))
    exact ((G.mem_maximalClosedSetPartition_iff hV).mp (A i).2).disjoint_of_ne
      ((G.mem_maximalClosedSetPartition_iff hV).mp (A j).2) hne_set
  have huniv : (Finset.univ : Finset (Fin 3)).biUnion (fun i ↦ (A i).1) = Finset.univ := by
    let P := G.maximalClosedSetPartition hV
    have hbi : P.parts.biUnion id = Finset.univ := by
      rw [← Finset.sup_eq_biUnion]; exact P.sup_parts
    ext w
    have hw_iff : w ∈ P.parts.biUnion id ↔ w ∈ (Finset.univ : Finset (Fin 6)) := by rw [hbi]
    rw [← hw_iff]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq]
    exact ⟨fun ⟨i, hw⟩ ↦ ⟨(A i).1, (A i).2, hw⟩,
      fun ⟨C, hC, hw⟩ ↦ ⟨A.symm ⟨C, hC⟩, by simpa using hw⟩⟩
  have hpair_ex : ∀ i : Fin 3, ∃ x y : Fin 6, x ≠ y ∧ (A i).1 = {x, y} :=
    fun i ↦ Finset.card_eq_two.mp (hc i)
  let xOf : Fin 3 → Fin 6 := fun i ↦ (hpair_ex i).choose
  let yOf : Fin 3 → Fin 6 := fun i ↦ (hpair_ex i).choose_spec.choose
  have hxy_ne : ∀ i : Fin 3, xOf i ≠ yOf i := fun i ↦ (hpair_ex i).choose_spec.choose_spec.1
  have hAi_eq : ∀ i : Fin 3, (A i).1 = {xOf i, yOf i} :=
    fun i ↦ (hpair_ex i).choose_spec.choose_spec.2
  let eOf : Fin 3 → Sym2 (Fin 6) := fun i ↦ s(xOf i, yOf i)
  let D : Finset (Sym2 (Fin 6)) := (Finset.univ : Finset (Sym2 (Fin 6))).filter (¬ ·.IsDiag)
  have hD_card : D.card = 15 := by decide
  have he_memD : ∀ i : Fin 3, eOf i ∈ D := fun i ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mk_isDiag_iff.not.mpr (hxy_ne i)⟩
  have he_inj : Function.Injective eOf := by
    intro i j hij
    by_contra hne
    have hx_i : xOf i ∈ (A i).1 := by rw [hAi_eq i]; simp
    have hx_j : xOf i ∈ (A j).1 := by
      rw [hAi_eq j]
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
    exact Set.disjoint_left.mp (hdisj i j hne) hx_i hx_j
  have he_mult : ∀ i : Fin 3, G.sym2Mult (eOf i) = 4 := fun i ↦ by
    rw [← G.edgeMult_def]
    have hset : ((A i).1 : Set (Fin 6)) = {xOf i, yOf i} := by simp [hAi_eq i]
    have hm := (G.isClosedSet_pair_iff (hxy_ne i)).mp (hset ▸ hcl i)
    rwa [Fintype.card_fin] at hm
  let IntE : Finset (Sym2 (Fin 6)) := Finset.univ.image eOf
  have hIntE_sub : IntE ⊆ D := fun e he ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact he_memD i
  have hIntE_card : IntE.card = 3 :=
    (Finset.card_image_of_injective Finset.univ he_inj).trans (Finset.card_fin 3)
  let Cross : Finset (Sym2 (Fin 6)) := D \ IntE
  have hCross_card : Cross.card = 12 := by
    rw [Finset.card_sdiff_of_subset hIntE_sub, hD_card, hIntE_card]
  have htot_mult : ∑ e ∈ D, G.sym2Mult e = 20 := by
    have h := G.sum_sym2Mult_eq_choose_three; rw [Fintype.card_fin] at h; exact h.trans (by decide)
  have hint_mult : ∑ e ∈ IntE, G.sym2Mult e = 12 := by
    rw [Finset.sum_image (fun i _ j _ h ↦ he_inj h)]; simp [he_mult]
  have hCross_mult : ∑ e ∈ Cross, G.sym2Mult e = 8 := by
    have hsplit := Finset.sum_sdiff hIntE_sub (f := G.sym2Mult)
    change ∑ e ∈ Cross, G.sym2Mult e + ∑ e ∈ IntE, G.sym2Mult e = ∑ e ∈ D, G.sym2Mult e at hsplit
    omega
  have hCross_le_two : ∀ e ∈ Cross, G.sym2Mult e ≤ 2 := by
    intro e he
    obtain ⟨heD, he_notInt⟩ := Finset.mem_sdiff.mp he
    have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp heD).2
    induction e using Sym2.ind with | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
      obtain ⟨i, _, hu_i⟩ := Finset.mem_biUnion.mp (huniv.symm ▸ Finset.mem_univ u)
      obtain ⟨j, _, hv_j⟩ := Finset.mem_biUnion.mp (huniv.symm ▸ Finset.mem_univ v)
      have hij : i ≠ j := by
        intro heq; subst heq; rw [hAi_eq i] at hu_i hv_j
        have hs : s(u, v) = eOf i := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_i hv_j
          rcases hu_i with rfl | rfl <;> rcases hv_j with rfl | rfl
          · exact absurd rfl huv
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl huv
        exact he_notInt (Finset.mem_image_of_mem eOf (Finset.mem_univ i) |> fun h ↦ hs ▸ h)
      rw [← G.edgeMult_def]
      have hle : G.edgeMult u v ≤ 6 - 2 - 2 := by
        simpa [Fintype.card_fin, Set.ncard_coe_finset, hc i, hc j] using
          TCM.edgeMult_cross_le_of_disjoint_isClosedSet (hcl i) (hcl j) (hdisj i j hij) hu_i hv_j
      omega
  have hint_w : ∑ e ∈ IntE, α ^ G.sym2Mult e = 3 * α ^ 4 := by
    rw [Finset.sum_image (fun i _ j _ h ↦ he_inj h)]
    simp only [Fin.sum_univ_three, he_mult]; ring
  have hCross_w : ∑ e ∈ Cross, α ^ G.sym2Mult e ≤ 4 * α ^ 2 + 8 := by
    calc ∑ e ∈ Cross, α ^ G.sym2Mult e
        ≤ ∑ e ∈ Cross, (1 + (α ^ 2 - 1) / 2 * (G.sym2Mult e : ℝ)) :=
          Finset.sum_le_sum fun e he ↦ pow_le_secant_of_le_two α (hCross_le_two e he)
      _ = (Cross.card : ℝ) + (α ^ 2 - 1) / 2 * ((∑ e ∈ Cross, G.sym2Mult e : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
            ← Finset.mul_sum, Nat.cast_sum]
      _ = 4 * α ^ 2 + 8 := by rw [hCross_card, hCross_mult]; push_cast; ring
  rw [G.tcmWeight_def]
  have hsplit_w := Finset.sum_sdiff hIntE_sub (f := fun e ↦ α ^ G.sym2Mult e)
  change (∑ e ∈ Cross, α ^ G.sym2Mult e) + (∑ e ∈ IntE, α ^ G.sym2Mult e) =
    ∑ e ∈ D, α ^ G.sym2Mult e at hsplit_w
  linarith

/-- Exact formula `H(6, α) = max (2 α^4 + 4 α^3 + 9) (3 α^4 + 4 α^2 + 8)` for every `2 ≤ α`. -/
theorem maxTCMWeight_six {α : ℝ} (hα : 2 ≤ α) :
    maxTCMWeight 6 α = max (2 * α ^ 4 + 4 * α ^ 3 + 9) (3 * α ^ 4 + 4 * α ^ 2 + 8) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨G, hGw, hparts2⟩ :=
      TCM.exists_extremal_maximalClosedSets_two_le (m := 6) (by decide) hα
    rw [← hGw]
    have hV : 2 ≤ Fintype.card (Fin 6) := by decide
    obtain ⟨hk_ge, hk_le⟩ := two_le_parts_card_and_two_mul_le (by decide) G hparts2
    obtain ⟨A₀, hA_mono₀⟩ := exists_monotone_equiv_parts (G.maximalClosedSetPartition hV).parts
    have hk_cases : (G.maximalClosedSetPartition hV).parts.card = 2 ∨
        (G.maximalClosedSetPartition hV).parts.card = 3 := by omega
    rcases hk_cases with hk2 | hk3
    · let A : Fin 2 ≃ (G.maximalClosedSetPartition hV).parts := (finCongr hk2.symm).trans A₀
      have hsum_2 : ∑ i : Fin 2, (A i).1.card = 6 := by
        have h := sum_card_equiv_parts G hV A; rwa [Fintype.card_fin] at h
      simp only [Fin.sum_univ_two] at hsum_2
      have h01 : (A 0).1.card ≤ (A 1).1.card := hA_mono₀ (by simp [Fin.le_def])
      have h_ab : ((A 0).1.card = 2 ∧ (A 1).1.card = 4) ∨
          ((A 0).1.card = 3 ∧ (A 1).1.card = 3) := by
        have h0 := hparts2 (A 0).1 (A 0).2; omega
      have hle := two_part_tcmWeight_le (by decide) G A (α := α) (by linarith)
      rcases h_ab with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
      · rw [hc0, hc1, maxTCMWeight_two, maxTCMWeight_four hα] at hle
        refine (hle.trans_eq (by ring)).trans (le_max_right _ _)
      · rw [hc0, hc1, maxTCMWeight_three] at hle
        refine (hle.trans_eq (by ring)).trans (le_max_left _ _)
    · let A : Fin 3 ≃ (G.maximalClosedSetPartition hV).parts := (finCongr hk3.symm).trans A₀
      have hsum_3 : ∑ i : Fin 3, (A i).1.card = 6 := by
        have h := sum_card_equiv_parts G hV A; rwa [Fintype.card_fin] at h
      have hc : ∀ i : Fin 3, (A i).1.card = 2 := by
        simp only [Fin.sum_univ_three] at hsum_3
        have h0 := hparts2 (A 0).1 (A 0).2
        have h1 := hparts2 (A 1).1 (A 1).2
        have h2 := hparts2 (A 2).1 (A 2).2
        intro i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · change (A 0).1.card = 2; omega
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
          · change (A 1).1.card = 2; omega
          · have hk0 : k = 0 := Subsingleton.elim k 0
            subst hk0; change (A 2).1.card = 2; omega
      exact (tcmWeight_six_three_pairs_le G A hc α).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · have h33 := maxTwoRecWeight_ge_split (m := 6) (a := 3) (b := 3) (by decide) (by decide) rfl α
      rw [maxTwoRecWeight_three] at h33
      have hrw : (α + 2) * α ^ 3 + (α + 2) * α ^ 3 + ((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) =
          2 * α ^ 4 + 4 * α ^ 3 + 9 := by push_cast; ring
      rw [hrw] at h33
      exact h33.trans (maxTwoRecWeight_le_maxTCMWeight 6 α)
    · have h42 := maxTwoRecWeight_ge_split (m := 6) (a := 4) (b := 2) (by decide) (by decide) rfl α
      rw [maxTwoRecWeight_four, maxTwoRecWeight_two] at h42
      have hrw : (2 * α ^ 2 + 4) * α ^ 2 + 1 * α ^ 4 + ((4 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) =
          3 * α ^ 4 + 4 * α ^ 2 + 8 := by push_cast; ring
      rw [hrw] at h42
      exact h42.trans (maxTwoRecWeight_le_maxTCMWeight 6 α)

/-- Exact value `H(6, 2) = 73`. -/
theorem maxTCMWeight_six_two : maxTCMWeight 6 2 = 73 := by
  rw [maxTCMWeight_six (by norm_num)]; norm_num

/-- Table value `H(1, 2) = 0`. -/
theorem maxTCMWeight_two_eq_one : maxTCMWeight 1 2 = 0 := maxTCMWeight_one 2

/-- Table value `H(2, 2) = 1`. -/
theorem maxTCMWeight_two_eq_two : maxTCMWeight 2 2 = 1 := maxTCMWeight_two 2

/-- Table value `H(3, 2) = 4`. -/
theorem maxTCMWeight_two_eq_three : maxTCMWeight 3 2 = 4 := by
  rw [maxTCMWeight_three]; norm_num

/-- Table value `H(4, 2) = 12`. -/
theorem maxTCMWeight_two_eq_four : maxTCMWeight 4 2 = 12 := by
  rw [maxTCMWeight_four (by norm_num)]; norm_num

/-- Table value `H(5, 2) = 30`. -/
theorem maxTCMWeight_two_eq_five : maxTCMWeight 5 2 = 30 := by
  rw [maxTCMWeight_five (by norm_num)]; norm_num

/-- Table value `H(6, 2) = 73`. -/
theorem maxTCMWeight_two_eq_six : maxTCMWeight 6 2 = 73 := maxTCMWeight_six_two

/-- Normalized table value `h(1, 2) = 0`. -/
theorem normTCMWeight_two_eq_one : normTCMWeight 1 2 = 0 := normTCMWeight_one 2

/-- Normalized table value `h(2, 2) = 1 / 4`. -/
theorem normTCMWeight_two_eq_two : normTCMWeight 2 2 = 1 / 4 := by
  rw [normTCMWeight_def, maxTCMWeight_two_eq_two]; norm_num

/-- Normalized table value `h(3, 2) = 1 / 3`. -/
theorem normTCMWeight_two_eq_three : normTCMWeight 3 2 = 1 / 3 := by
  rw [normTCMWeight_def, maxTCMWeight_two_eq_three]; norm_num

/-- Normalized table value `h(4, 2) = 3 / 8`. -/
theorem normTCMWeight_two_eq_four : normTCMWeight 4 2 = 3 / 8 := by
  rw [normTCMWeight_def, maxTCMWeight_two_eq_four]; norm_num

/-- Normalized table value `h(5, 2) = 3 / 8`. -/
theorem normTCMWeight_two_eq_five : normTCMWeight 5 2 = 3 / 8 := by
  rw [normTCMWeight_def, maxTCMWeight_two_eq_five]; norm_num

/-- Normalized table value `h(6, 2) = 73 / 192`. -/
theorem normTCMWeight_two_eq_six : normTCMWeight 6 2 = 73 / 192 := by
  rw [normTCMWeight_def, maxTCMWeight_two_eq_six]; norm_num

end SmallValuesAndPartition

/-! ### General-`α` cross-edge bound, inductive `epsUpper` bound, Theorems 6.1 & 1.6 -/

section GeneralUpperBound

/-- Antitonicity of `n ↦ (n : ℝ) / α ^ n` for natural numbers `1 ≤ n` when `2 ≤ α`. -/
private lemma nat_div_pow_antitone {α : ℝ} (hα : 2 ≤ α) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (b : ℝ) / α ^ b ≤ (a : ℝ) / α ^ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    refine le_trans ?_ (ih (Nat.le_add_right a d))
    set c := a + d
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 1 ≤ c)
    have hα0 : 0 < α := by linarith
    have hnum : ((c + 1 : ℕ) : ℝ) ≤ α * (c : ℝ) := by push_cast; nlinarith
    have hpow_c : α ^ (a + (d + 1)) = α ^ c * α := by
      rw [show a + (d + 1) = c + 1 by omega, pow_succ]
    rw [hpow_c, div_le_div_iff₀ (mul_pos (pow_pos hα0 c) hα0) (pow_pos hα0 c)]
    have hmul : ((a + (d + 1) : ℕ) : ℝ) ≤ (c : ℝ) * α := by
      rw [show a + (d + 1) = c + 1 by omega]; linarith
    calc ((a + (d + 1) : ℕ) : ℝ) * α ^ c ≤ ((c : ℝ) * α) * α ^ c :=
          mul_le_mul_of_nonneg_right hmul (pow_nonneg hα0.le c)
      _ = (c : ℝ) * (α ^ c * α) := by ring

/-- Geometric partial-sum bound `(α ^ 2 - 1) * ∑_{t=0}^M 1 / α ^ (2 * (t + 1)) ≤ 1` (`1 ≤ α`). -/
private lemma geom_even_sum_le {α : ℝ} (hα : 1 ≤ α) (M : ℕ) :
    (α ^ 2 - 1) * (∑ t ∈ Finset.range (M + 1), (1 : ℝ) / α ^ (2 * (t + 1))) ≤ 1 := by
  have hα_pos : 0 < α := by linarith
  have htel : ∀ N : ℕ, (α ^ 2 - 1) * (∑ t ∈ Finset.range N, (1 : ℝ) / α ^ (2 * (t + 1))) =
      1 - 1 / α ^ (2 * N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hp : α ^ (2 * (N + 1)) = α ^ (2 * N) * α ^ 2 := by ring
      have hne1 : α ^ (2 * N) ≠ 0 := pow_ne_zero _ hα_pos.ne'
      have hne2 : α ^ 2 ≠ 0 := pow_ne_zero _ hα_pos.ne'
      rw [hp]
      field_simp [hne1, hne2]
      ring
  rw [htel (M + 1)]
  have hnn : 0 ≤ (1 : ℝ) / α ^ (2 * (M + 1)) := by positivity
  linarith

/-- Cross-edge algebraic inequality for `2 ≤ α`: given a nondecreasing tuple `a : Fin k → ℕ` with
`2 ≤ a i` and `∑ i, a i = m`, the doubled vertex-contribution bound is at most
`α ^ m * ∑ j, (2 / (α ^ 2 - 1)) * (a j / α ^ a j)`. -/
private lemma cross_sum_le_of_monotone_two_le {k m : ℕ} {a : Fin k → ℕ}
    (ha_mono : Monotone a) (ha_two : ∀ i, 2 ≤ a i) (ha_sum : ∑ i, a i = m)
    {α : ℝ} (hα : 2 ≤ α) :
    (∑ i : Fin k, (a i : ℝ) *
      ∑ j ∈ Finset.univ.erase i, (a j : ℝ) *
        α ^ (m - a i - ∑ j' ∈ (Finset.univ.erase i).filter (· ≤ j), a j')) ≤
      α ^ m * ∑ j : Fin k, (2 / (α ^ 2 - 1)) * ((a j : ℝ) / α ^ (a j)) := by
  have hα0 : 0 < α := by linarith
  have hα2_pos : 0 < α ^ 2 - 1 := by nlinarith
  let S : Fin k → ℕ := fun i ↦ ∑ ℓ ∈ Finset.Iic i, a ℓ
  let P : Fin k → ℕ := fun i ↦ ∑ ℓ ∈ Finset.Iio i, a ℓ
  have hSP : ∀ i : Fin k, S i = P i + a i := fun i ↦ by
    have heq : Finset.Iic i = insert i (Finset.Iio i) := by
      ext ℓ; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
      exact ⟨fun h ↦ h.eq_or_lt, fun h ↦ h.elim (·.le) (·.le)⟩
    dsimp only [S, P]
    rw [heq, Finset.sum_insert (by simp), add_comm]
  have hS_le_m : ∀ i : Fin k, S i ≤ m := fun i ↦ by
    rw [← ha_sum]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hSi_le_Pj : ∀ {i j : Fin k}, i < j → S i ≤ P j := fun hij ↦
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun ℓ hℓ ↦ Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hℓ) hij))
      (fun _ _ _ ↦ Nat.zero_le _)
  -- Step 1: rewrite LHS into `α ^ m * ∑ j, ((a j : ℝ) / α ^ a j) * lam j`
  have herase_split : ∀ i : Fin k,
      (∑ j ∈ Finset.univ.erase i, (a j : ℝ) *
        α ^ (m - a i - ∑ j' ∈ (Finset.univ.erase i).filter (· ≤ j), a j')) =
      (∑ j ∈ Finset.Iio i, (a j : ℝ) * α ^ (m - a i - S j)) +
        ∑ j ∈ Finset.Ioi i, (a j : ℝ) * α ^ (m - S j) := by
    intro i
    have hunion : Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦
        lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
    have hrw1 : ∀ j ∈ Finset.Iio i,
        (a j : ℝ) * α ^ (m - a i - ∑ j' ∈ (Finset.Iio i ∪ Finset.Ioi i).filter (· ≤ j), a j') =
        (a j : ℝ) * α ^ (m - a i - S j) := by
      intro j hj
      have hij : j < i := Finset.mem_Iio.mp hj
      have hfilt : (Finset.Iio i ∪ Finset.Ioi i).filter (· ≤ j) = Finset.Iic j := by
        ext j'; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi,
          Finset.mem_Iic]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl (lt_of_le_of_lt h hij), h⟩⟩
      rw [hfilt]
    have hrw2 : ∀ j ∈ Finset.Ioi i,
        (a j : ℝ) * α ^ (m - a i - ∑ j' ∈ (Finset.Iio i ∪ Finset.Ioi i).filter (· ≤ j), a j') =
        (a j : ℝ) * α ^ (m - S j) := by
      intro j hj
      have hij : i < j := Finset.mem_Ioi.mp hj
      have hadd_i : a i + ∑ j' ∈ (Finset.Iio i ∪ Finset.Ioi i).filter (· ≤ j), a j' = S j := by
        have hins : insert i ((Finset.Iio i ∪ Finset.Ioi i).filter (· ≤ j)) = Finset.Iic j := by
          ext j'; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_union,
            Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_Iic]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ hij.le) (·.2), fun h ↦ by
            rcases lt_trichotomy j' i with hlt | heq | hgt
            · exact Or.inr ⟨Or.inl hlt, h⟩
            · exact Or.inl heq
            · exact Or.inr ⟨Or.inr hgt, h⟩⟩
        rw [← Finset.sum_insert (by simp), hins]
      have hSj : S j ≤ m := hS_le_m j
      have hexp :
          m - a i - ∑ j' ∈ (Finset.Iio i ∪ Finset.Ioi i).filter (· ≤ j), a j' = m - S j := by
        omega
      rw [hexp]
    rw [hunion, Finset.sum_union hdisj]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl hrw1) (Finset.sum_congr rfl hrw2)
  let lam_full : Fin k → ℝ := fun j ↦
    ∑ i ∈ Finset.Iio j, ((a i : ℝ) / α ^ (S i) + (a i : ℝ) / α ^ (P j))
  have hLHS_eq : (∑ i : Fin k, (a i : ℝ) *
      ∑ j ∈ Finset.univ.erase i, (a j : ℝ) *
        α ^ (m - a i - ∑ j' ∈ (Finset.univ.erase i).filter (· ≤ j), a j')) =
      α ^ m * ∑ j : Fin k, lam_full j * ((a j : ℝ) / α ^ (a j)) := by
    simp_rw [herase_split, mul_add, Finset.sum_add_distrib]
    have hswap : (∑ j : Fin k, (a j : ℝ) * ∑ i ∈ Finset.Ioi j, (a i : ℝ) * α ^ (m - S i)) =
        ∑ j : Fin k, ∑ i ∈ Finset.Iio j, (a i : ℝ) * (a j : ℝ) * α ^ (m - S j) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma' (Finset.univ : Finset (Fin k)) (fun j ↦ Finset.Ioi j),
        Finset.sum_sigma' (Finset.univ : Finset (Fin k)) (fun j ↦ Finset.Iio j)]
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ by
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio,
            true_and] at hp ⊢
          exact hp)
        (fun p₁ _ p₂ _ h ↦ by rcases p₁; rcases p₂; cases h; rfl)
        (fun q hq ↦ ⟨⟨q.2, q.1⟩, by
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio,
            true_and] at hq ⊢
          exact hq, rfl⟩)
        (fun p _ ↦ by dsimp only; ring)
    have h1_pull : (∑ j : Fin k, (a j : ℝ) *
        ∑ i ∈ Finset.Iio j, (a i : ℝ) * α ^ (m - a j - S i)) =
        ∑ j : Fin k, ∑ i ∈ Finset.Iio j, (a i : ℝ) * (a j : ℝ) * α ^ (m - a j - S i) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1_pull, hswap, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    dsimp only [lam_full]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i < j := Finset.mem_Iio.mp hi
    have h1_le : a j + S i ≤ m := by
      have := hSi_le_Pj hij; have := hSP j; have := hS_le_m j; omega
    have h2_le : S j ≤ m := hS_le_m j
    have hp1 : α ^ m = α ^ (m - a j - S i) * α ^ (a j) * α ^ (S i) := by
      rw [← pow_add, ← pow_add, show m - a j - S i + a j + S i = m by omega]
    have hp2 : α ^ m = α ^ (m - S j) * α ^ (a j) * α ^ (P j) := by
      rw [← pow_add, ← pow_add, show m - S j + a j + P j = m by have := hSP j; omega]
    have hne_aj : α ^ (a j) ≠ 0 := pow_ne_zero _ hα0.ne'
    have hne_Si : α ^ (S i) ≠ 0 := pow_ne_zero _ hα0.ne'
    have hne_Pj : α ^ (P j) ≠ 0 := pow_ne_zero _ hα0.ne'
    field_simp [hne_aj, hne_Si, hne_Pj]
    have hp_m1 : α ^ (m - a j - S i) * α ^ (S i) * α ^ (P j) * α ^ (a j) =
        α ^ m * α ^ (P j) := by
      calc α ^ (m - a j - S i) * α ^ (S i) * α ^ (P j) * α ^ (a j)
          = (α ^ (m - a j - S i) * α ^ (a j) * α ^ (S i)) * α ^ (P j) := by ring
        _ = α ^ m * α ^ (P j) := by rw [← hp1]
    have hp_m2 : α ^ (m - S j) * α ^ (S i) * α ^ (P j) * α ^ (a j) =
        α ^ m * α ^ (S i) := by
      calc α ^ (m - S j) * α ^ (S i) * α ^ (P j) * α ^ (a j)
          = (α ^ (m - S j) * α ^ (a j) * α ^ (P j)) * α ^ (S i) := by ring
        _ = α ^ m * α ^ (S i) := by rw [← hp2]
    linear_combination (a i : ℝ) * (a j : ℝ) * hp_m1 + (a i : ℝ) * (a j : ℝ) * hp_m2
  rw [hLHS_eq]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα0.le m)
  rcases k with _ | k₀
  · simp
  · rcases k₀ with _ | r
    · refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj0 : lam_full j = 0 := by
        dsimp [lam_full]
        have hemp : Finset.Iio j = ∅ := by
          ext x
          have h1 := x.isLt; have h2 := j.isLt
          simp only [Finset.mem_Iio, Fin.lt_def, Finset.notMem_empty, iff_false]
          omega
        rw [hemp, Finset.sum_empty]
      rw [hj0, zero_mul]
      exact mul_nonneg (div_nonneg (by norm_num) hα2_pos.le)
        (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hα0.le _))
    · let R := r + 1
      have hR_pos : 0 < R := Nat.succ_pos r
      have hlam0 : lam_full 0 = 0 := by
        dsimp [lam_full]
        have hemp : (Finset.Iio (0 : Fin (R + 1))) = ∅ := by ext x; simp
        rw [hemp, Finset.sum_empty]
      let w : Fin R → ℝ := fun j ↦ (a j.succ : ℝ) / α ^ (a j.succ)
      let lam' : Fin R → ℝ := fun j ↦ lam_full j.succ
      let mu' : Fin R → ℝ := fun j ↦
        if j.1 = 0 then 4 / (α ^ 2 - 1) else 2 / (α ^ 2 - 1)
      have hw_anti : Antitone w := fun j₁ j₂ hle ↦
        nat_div_pow_antitone hα (by have := ha_two j₁.succ; omega)
          (ha_mono (Fin.succ_le_succ_iff.mpr hle))
      have hw_nonneg : ∀ j : Fin R, 0 ≤ w j := fun j ↦
        div_nonneg (Nat.cast_nonneg _) (pow_nonneg hα0.le _)
      have hpart : ∀ m' : Fin R, ∑ j ∈ Finset.Iic m', lam' j ≤ ∑ j ∈ Finset.Iic m', mu' j := by
        intro m'
        have hmu_sum : ∑ j ∈ Finset.Iic m', mu' j =
            (2 * ((m'.1 + 2 : ℕ) : ℝ)) / (α ^ 2 - 1) := by
          have h0_mem : (⟨0, hR_pos⟩ : Fin R) ∈ Finset.Iic m' :=
            Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.zero_le _))
          rw [← Finset.add_sum_erase _ _ h0_mem]
          have her_card : ((Finset.Iic m').erase ⟨0, hR_pos⟩).card = m'.1 := by
            rw [Finset.card_erase_of_mem h0_mem]
            have hc : (Finset.Iic m').card = (Finset.range (m'.1 + 1)).card :=
              Finset.card_bij (fun j _ ↦ j.1)
                (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
                  (Fin.le_def.mp (Finset.mem_Iic.mp hj))))
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun idx hidx ↦ ⟨⟨idx, lt_of_lt_of_le (Finset.mem_range.mp hidx) m'.isLt⟩,
                  Finset.mem_Iic.mpr (Fin.le_def.mpr
                    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx))), rfl⟩)
            rw [hc, Finset.card_range]; omega
          have hconst : ∑ j ∈ (Finset.Iic m').erase ⟨0, hR_pos⟩, mu' j =
              ∑ _j ∈ (Finset.Iic m').erase ⟨0, hR_pos⟩, (2 / (α ^ 2 - 1)) :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hne0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
              exact ite_eq_right_iff.mpr fun h ↦ absurd h hne0
          have hmu0 : mu' ⟨0, hR_pos⟩ = 4 / (α ^ 2 - 1) := by simp [mu']
          rw [hmu0, hconst, Finset.sum_const, her_card, nsmul_eq_mul]
          push_cast; ring
        rw [hmu_sum]
        have hterm1 : ∀ i : Fin (R + 1),
            (a i : ℝ) / α ^ (S i) ≤ 2 / α ^ (2 * (i.1 + 1)) := by
          intro i
          have hai : (a i : ℝ) / α ^ (a i) ≤ 2 / α ^ 2 := by
            simpa using nat_div_pow_antitone hα (by decide : 1 ≤ 2) (ha_two i)
          have hPi_ge : 2 * i.1 ≤ P i := by
            have hcard_Iio : (Finset.Iio i).card = i.1 := by
              have hc : (Finset.Iio i).card = (Finset.range i.1).card :=
                Finset.card_bij (fun ℓ _ ↦ ℓ.1)
                  (fun ℓ hℓ ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hℓ)))
                  (fun _ _ _ _ h ↦ Fin.ext h)
                  (fun idx hidx ↦ ⟨⟨idx, lt_trans (Finset.mem_range.mp hidx) i.isLt⟩,
                    Finset.mem_Iio.mpr (Fin.lt_def.mpr (Finset.mem_range.mp hidx)), rfl⟩)
              rw [hc, Finset.card_range]
            have hle := Finset.card_nsmul_le_sum (Finset.Iio i) a 2 (fun ℓ _ ↦ ha_two ℓ)
            simpa [P, hcard_Iio, mul_comm] using hle
          have hpow_Pi : (1 : ℝ) / α ^ (P i) ≤ 1 / α ^ (2 * i.1) :=
            one_div_le_one_div_of_le (pow_pos hα0 _)
              (pow_le_pow_right₀ (by linarith) hPi_ge)
          have hsplit_Si : (a i : ℝ) / α ^ (S i) =
              ((a i : ℝ) / α ^ (a i)) * (1 / α ^ (P i)) := by
            rw [hSP i, pow_add]; ring
          have hexp2 : (2 / α ^ 2) * (1 / α ^ (2 * i.1)) = 2 / α ^ (2 * (i.1 + 1)) := by
            rw [show 2 * (i.1 + 1) = 2 + 2 * i.1 by ring, pow_add]; ring
          rw [hsplit_Si, ← hexp2]
          exact mul_le_mul hai hpow_Pi (by positivity) (by positivity)
        have hterm2 : ∀ j : Fin R,
            (S j.castSucc : ℝ) / α ^ (S j.castSucc) ≤
              ((2 * (j.1 + 1) : ℕ) : ℝ) / α ^ (2 * (j.1 + 1)) := by
          intro j
          have hSj_ge : 2 * (j.1 + 1) ≤ S j.castSucc := by
            have hcard_Iic : (Finset.Iic j.castSucc).card = j.1 + 1 := by
              have hc : (Finset.Iic j.castSucc).card = (Finset.range (j.1 + 1)).card :=
                Finset.card_bij (fun ℓ _ ↦ ℓ.1)
                  (fun ℓ hℓ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
                    (Fin.le_def.mp (Finset.mem_Iic.mp hℓ))))
                  (fun _ _ _ _ h ↦ Fin.ext h)
                  (fun idx hidx ↦ ⟨⟨idx, lt_of_lt_of_le (Finset.mem_range.mp hidx)
                    (Nat.lt_succ_of_lt j.isLt)⟩,
                    Finset.mem_Iic.mpr (Fin.le_def.mpr
                      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx))), rfl⟩)
              rw [hc, Finset.card_range]
            have hle := Finset.card_nsmul_le_sum (Finset.Iic j.castSucc) a 2 (fun ℓ _ ↦ ha_two ℓ)
            simpa [S, hcard_Iic, mul_comm] using hle
          exact nat_div_pow_antitone hα (by omega) hSj_ge
        have hlam'_le : ∀ j : Fin R,
            lam' j ≤ (∑ t ∈ Finset.range (j.1 + 1), (2 : ℝ) / α ^ (2 * (t + 1))) +
              ((2 * (j.1 + 1) : ℕ) : ℝ) / α ^ (2 * (j.1 + 1)) := by
          intro j
          dsimp only [lam', lam_full]
          rw [Finset.sum_add_distrib]
          have hPj : P j.succ = S j.castSucc := by
            refine Finset.sum_congr (by ext ℓ; simp only [Finset.mem_Iio, Finset.mem_Iic,
              Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega) fun _ _ ↦ rfl
          have hsum_P : ∑ i ∈ Finset.Iio j.succ, (a i : ℝ) / α ^ (P j.succ) =
              (S j.castSucc : ℝ) / α ^ (S j.castSucc) := by
            rw [← Finset.sum_div, ← Nat.cast_sum]
            change (P j.succ : ℝ) / α ^ (P j.succ) = _
            rw [hPj]
          rw [hsum_P]
          refine add_le_add ?_ (hterm2 j)
          calc ∑ i ∈ Finset.Iio j.succ, (a i : ℝ) / α ^ (S i)
              ≤ ∑ i ∈ Finset.Iio j.succ, (2 : ℝ) / α ^ (2 * (i.1 + 1)) :=
                Finset.sum_le_sum fun i _ ↦ hterm1 i
            _ = ∑ t ∈ Finset.range (j.1 + 1), (2 : ℝ) / α ^ (2 * (t + 1)) :=
                Finset.sum_bij (fun i _ ↦ i.1)
                  (fun i hi ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hi)))
                  (fun _ _ _ _ h ↦ Fin.ext h)
                  (fun t ht ↦ ⟨⟨t, lt_trans (Finset.mem_range.mp ht) (Nat.succ_lt_succ j.isLt)⟩,
                    Finset.mem_Iio.mpr (Fin.lt_def.mpr (Finset.mem_range.mp ht)), rfl⟩)
                  (fun _ _ ↦ rfl)
        calc ∑ j ∈ Finset.Iic m', lam' j
            ≤ ∑ j ∈ Finset.Iic m',
                ((∑ t ∈ Finset.range (j.1 + 1), (2 : ℝ) / α ^ (2 * (t + 1))) +
                  ((2 * (j.1 + 1) : ℕ) : ℝ) / α ^ (2 * (j.1 + 1))) :=
              Finset.sum_le_sum fun j _ ↦ hlam'_le j
          _ = ∑ j ∈ Finset.range (m'.1 + 1),
                ((∑ t ∈ Finset.range (j + 1), (2 : ℝ) / α ^ (2 * (t + 1))) +
                  ((2 * (j + 1) : ℕ) : ℝ) / α ^ (2 * (j + 1))) :=
              Finset.sum_bij (fun j _ ↦ j.1)
                (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
                  (Fin.le_def.mp (Finset.mem_Iic.mp hj))))
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun idx hidx ↦ ⟨⟨idx, lt_of_lt_of_le (Finset.mem_range.mp hidx) m'.isLt⟩,
                  Finset.mem_Iic.mpr (Fin.le_def.mpr
                    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx))), rfl⟩)
                (fun _ _ ↦ rfl)
          _ = ∑ t ∈ Finset.range (m'.1 + 1),
                (2 * ((m'.1 + 2 : ℕ) : ℝ)) / α ^ (2 * (t + 1)) := by
              rw [Finset.sum_add_distrib]
              have htri : (∑ j ∈ Finset.range (m'.1 + 1),
                  ∑ t ∈ Finset.range (j + 1), (2 : ℝ) / α ^ (2 * (t + 1))) =
                  ∑ t ∈ Finset.range (m'.1 + 1),
                    (((m'.1 + 1 - t : ℕ) : ℝ) * 2) / α ^ (2 * (t + 1)) := by
                rw [Finset.sum_sigma']
                have hfib : ∑ p ∈ (Finset.range (m'.1 + 1)).sigma (fun j ↦ Finset.range (j + 1)),
                    (2 : ℝ) / α ^ (2 * (p.2 + 1)) =
                    ∑ t ∈ Finset.range (m'.1 + 1),
                      ∑ _j ∈ Finset.Ico t (m'.1 + 1), (2 : ℝ) / α ^ (2 * (t + 1)) := by
                  rw [Finset.sum_sigma']
                  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
                    (fun p hp ↦ by
                      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
                      omega)
                    (fun p₁ _ p₂ _ h ↦ by rcases p₁; rcases p₂; cases h; rfl)
                    (fun q hq ↦ ⟨⟨q.2, q.1⟩, by
                      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq ⊢
                      omega, rfl⟩)
                    (fun _ _ ↦ rfl)
                rw [hfib]
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
              rw [htri, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              have ht_le : t ≤ m'.1 + 1 := Nat.le_of_lt (Finset.mem_range.mp ht)
              rw [← add_div, Nat.cast_sub ht_le]; push_cast; ring
          _ = (2 * ((m'.1 + 2 : ℕ) : ℝ)) *
                (∑ t ∈ Finset.range (m'.1 + 1), (1 : ℝ) / α ^ (2 * (t + 1))) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
          _ ≤ (2 * ((m'.1 + 2 : ℕ) : ℝ)) / (α ^ 2 - 1) := by
              rw [le_div_iff₀ hα2_pos, mul_comm]
              have hg := geom_even_sum_le (α := α) (by linarith : 1 ≤ α) m'.1
              have hmul := mul_le_mul_of_nonneg_left hg
                (by positivity : 0 ≤ 2 * ((m'.1 + 2 : ℕ) : ℝ))
              linarith
      have habel := weighted_sum_le_of_partial_sums_le hw_anti hw_nonneg hpart
      rw [Fin.sum_univ_succ]
      have hlam0_mul : lam_full 0 * ((a 0 : ℝ) / α ^ a 0) = 0 := by rw [hlam0, zero_mul]
      rw [hlam0_mul, zero_add]
      refine habel.trans ?_
      have hmu_split : ∑ j : Fin R, mu' j * w j =
          (2 / (α ^ 2 - 1)) * w ⟨0, hR_pos⟩ +
            ∑ j : Fin R, (2 / (α ^ 2 - 1)) * w j := by
        have h0_mem : (⟨0, hR_pos⟩ : Fin R) ∈ (Finset.univ : Finset (Fin R)) := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ h0_mem]
        conv_rhs => rw [← Finset.add_sum_erase _ _ h0_mem]
        have hmu0 : mu' ⟨0, hR_pos⟩ = 4 / (α ^ 2 - 1) := by simp [mu']
        have her_eq : ∑ j ∈ Finset.univ.erase ⟨0, hR_pos⟩, mu' j * w j =
            ∑ j ∈ Finset.univ.erase ⟨0, hR_pos⟩, (2 / (α ^ 2 - 1)) * w j :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hne0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
            have hj_eq : mu' j = 2 / (α ^ 2 - 1) := ite_eq_right_iff.mpr fun h ↦ absurd h hne0
            rw [hj_eq]
        rw [hmu0, her_eq]; ring
      rw [hmu_split]
      have hw0_le : w ⟨0, hR_pos⟩ ≤ (a 0 : ℝ) / α ^ (a 0) :=
        nat_div_pow_antitone hα (by have := ha_two 0; omega) (ha_mono (Fin.zero_le _))
      have hmul0 := mul_le_mul_of_nonneg_left hw0_le
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hα2_pos.le)
      have hsum_w_eq : (∑ j : Fin R, (2 / (α ^ 2 - 1)) * w j) =
          ∑ i : Fin R, 2 / (α ^ 2 - 1) * ((a i.succ : ℝ) / α ^ a i.succ) := rfl
      rw [Fin.sum_univ_succ (f := fun j : Fin (R + 1) ↦ 2 / (α ^ 2 - 1) * ((a j : ℝ) / α ^ a j)),
        hsum_w_eq]
      linarith

/-- Partition recurrence inequality on `normTCMWeight m α` (`4 ≤ m`, `2 ≤ α`). -/
private lemma exists_partition_normTCMWeight_le {m : ℕ} (hm : 4 ≤ m) {α : ℝ} (hα : 2 ≤ α) :
    ∃ (k : ℕ) (a : Fin k → ℕ),
      (∀ i, 2 ≤ a i) ∧ (∀ i, a i < m) ∧ ∑ i, a i = m ∧
      normTCMWeight m α ≤
        ∑ i : Fin k, ((a i : ℝ) / (m : ℝ)) *
          (normTCMWeight (a i) α + 2 / ((α ^ 2 - 1) * α ^ (a i))) := by
  obtain ⟨G, hGw, hparts2⟩ := TCM.exists_extremal_maximalClosedSets_two_le hm hα
  have hV : 2 ≤ Fintype.card (Fin m) := by simpa using (by omega : 2 ≤ m)
  obtain ⟨A, hA_mono⟩ := exists_monotone_equiv_parts (G.maximalClosedSetPartition hV).parts
  let k := (G.maximalClosedSetPartition hV).parts.card
  let a : Fin k → ℕ := fun i ↦ (A i).1.card
  have ha2 : ∀ i, 2 ≤ a i := fun i ↦ hparts2 (A i).1 (A i).2
  have ham : ∀ i, a i < m := fun i ↦ by
    have h := card_lt_of_mem_maximalClosedSetPartition G hV (A i).2
    rwa [Fintype.card_fin] at h
  have ha_sum : ∑ i, a i = m := by
    have h := sum_card_equiv_parts G hV A; rwa [Fintype.card_fin] at h
  refine ⟨k, a, ha2, ham, ha_sum, ?_⟩
  have hdecomp := two_mul_tcmWeight_eq_internal_add_cross G hV A α
  rw [Fintype.card_fin] at hdecomp
  have hα0 : 0 < α := by linarith
  have hint_le : ∑ i : Fin k,
        2 * (G.restrict ((A i).1 : Set (Fin m))).tcmWeight α * α ^ (m - a i) ≤
      ∑ i : Fin k, 2 * maxTCMWeight (a i) α * α ^ (m - a i) :=
    Finset.sum_le_sum fun i _ ↦ by
      have hc : Fintype.card ((A i).1 : Set (Fin m)) = a i := Fintype.card_coe (A i).1
      have hw : (G.restrict ((A i).1 : Set (Fin m))).tcmWeight α ≤ maxTCMWeight (a i) α := by
        rw [← hc]; exact tcmWeight_le_maxTCMWeight_of_card _ α
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hα0.le _)
  have hcross_le : (∑ i : Fin k, ∑ x ∈ (A i).1,
        ∑ y ∈ Finset.univ \ (A i).1, α ^ G.edgeMult y x) ≤
      α ^ m * ∑ i : Fin k, (2 / (α ^ 2 - 1)) * ((a i : ℝ) / α ^ (a i)) := by
    calc (∑ i : Fin k, ∑ x ∈ (A i).1, ∑ y ∈ Finset.univ \ (A i).1, α ^ G.edgeMult y x)
        ≤ ∑ i : Fin k, ∑ _x ∈ (A i).1,
            ∑ j ∈ Finset.univ.erase i, (a j : ℝ) *
              α ^ (m - a i - ∑ j' ∈ (Finset.univ.erase i).filter (· ≤ j), a j') :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x hx ↦ by
            simpa [a] using G.sum_pow_edgeMult_compl_le hV A hA_mono i hx (by linarith)
      _ = ∑ i : Fin k, (a i : ℝ) *
            ∑ j ∈ Finset.univ.erase i, (a j : ℝ) *
              α ^ (m - a i - ∑ j' ∈ (Finset.univ.erase i).filter (· ≤ j), a j') :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ α ^ m * ∑ i : Fin k, (2 / (α ^ 2 - 1)) * ((a i : ℝ) / α ^ (a i)) :=
          cross_sum_le_of_monotone_two_le hA_mono ha2 ha_sum hα
  have h2H_le : 2 * maxTCMWeight m α ≤
      (∑ i : Fin k, 2 * maxTCMWeight (a i) α * α ^ (m - a i)) +
        α ^ m * ∑ i : Fin k, (2 / (α ^ 2 - 1)) * ((a i : ℝ) / α ^ (a i)) := by
    rw [← hGw, hdecomp]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hden_pos : 0 < (m : ℝ) * α ^ m := mul_pos hm_pos (pow_pos hα0 m)
  rw [normTCMWeight_def, div_le_iff₀ hden_pos]
  refine h2H_le.trans_eq ?_
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hai_ne : (a i : ℝ) ≠ 0 := by exact_mod_cast (by have := ha2 i; omega : a i ≠ 0)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hpow_ai_ne : α ^ (a i) ≠ 0 := pow_ne_zero _ hα0.ne'
  have hα2_ne : α ^ 2 - 1 ≠ 0 := by nlinarith
  have hpow_split : α ^ m = α ^ (m - a i) * α ^ (a i) := by
    rw [← pow_add, show m - a i + a i = m by have := ham i; omega]
  rw [normTCMWeight_def, hpow_split]
  field_simp [hai_ne, hm_ne, hpow_ai_ne, hα2_ne]

/-- Tail error sum `ε(m, α) = ∑_{j = 7}^m 1 / α^j` (equal to `0` for `m ≤ 6`). -/
noncomputable def epsUpper (m : ℕ) (α : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 7 m, 1 / α ^ j

theorem epsUpper_def (m : ℕ) (α : ℝ) :
    epsUpper m α = ∑ j ∈ Finset.Icc 7 m, 1 / α ^ j := by rfl

theorem epsUpper_of_le_six {m : ℕ} (hm : m ≤ 6) (α : ℝ) : epsUpper m α = 0 := by
  have hemp : Finset.Icc 7 m = ∅ := Finset.Icc_eq_empty (by omega)
  rw [epsUpper_def, hemp, Finset.sum_empty]

/-- Base-case verification (`2 ≤ m ≤ 6`, `2 ≤ α`) of
`normTCMWeight m α + 2 / ((α ^ 2 - 1) * α ^ m) ≤ (α ^ 2 + 1) / (α ^ 2 * (α ^ 2 - 1))`. -/
private lemma normTCMWeight_base_le {m : ℕ} (hm2 : 2 ≤ m) (hm6 : m ≤ 6) {α : ℝ} (hα : 2 ≤ α) :
    normTCMWeight m α + 2 / ((α ^ 2 - 1) * α ^ m) ≤
      (α ^ 2 + 1) / (α ^ 2 * (α ^ 2 - 1)) := by
  have hα0 : 0 < α := by linarith
  have hα2_pos : 0 < α ^ 2 - 1 := by nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  suffices hpoly : 2 * maxTCMWeight m α * (α ^ 2 - 1) + 2 * (m : ℝ) ≤
      (m : ℝ) * α ^ (m - 2) * (α ^ 2 + 1) by
    rw [normTCMWeight_def]
    have hpow : α ^ m = α ^ 2 * α ^ (m - 2) := by
      rw [← pow_add, show 2 + (m - 2) = m by omega]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hα2_ne : α ^ 2 - 1 ≠ 0 := hα2_pos.ne'
    have hp_ne : α ^ m ≠ 0 := pow_ne_zero _ hα0.ne'
    have hden_l : 0 < (m : ℝ) * α ^ m * ((α ^ 2 - 1) * α ^ m) :=
      mul_pos (mul_pos hm_pos (pow_pos hα0 m)) (mul_pos hα2_pos (pow_pos hα0 m))
    rw [div_add_div _ _ (mul_ne_zero hm_ne hp_ne) (mul_ne_zero hα2_ne hp_ne),
      div_le_div_iff₀ hden_l (mul_pos (pow_pos hα0 2) hα2_pos)]
    have hm2_mul := mul_le_mul_of_nonneg_right hpoly
      (by positivity : 0 ≤ α ^ m * α ^ 2 * (α ^ 2 - 1))
    calc (2 * maxTCMWeight m α * ((α ^ 2 - 1) * α ^ m) + (m : ℝ) * α ^ m * 2) *
            (α ^ 2 * (α ^ 2 - 1))
        = (2 * maxTCMWeight m α * (α ^ 2 - 1) + 2 * (m : ℝ)) *
            (α ^ m * α ^ 2 * (α ^ 2 - 1)) := by ring
      _ ≤ ((m : ℝ) * α ^ (m - 2) * (α ^ 2 + 1)) * (α ^ m * α ^ 2 * (α ^ 2 - 1)) := hm2_mul
      _ = (α ^ 2 + 1) * ((m : ℝ) * (α ^ 2 * α ^ (m - 2)) * ((α ^ 2 - 1) * α ^ m)) := by ring
      _ = (α ^ 2 + 1) * ((m : ℝ) * α ^ m * ((α ^ 2 - 1) * α ^ m)) := by rw [← hpow]
  have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rw [maxTCMWeight_two]; norm_num; linarith
  · rw [maxTCMWeight_three]; norm_num
    have hgap : 0 ≤ (α - 1) ^ 2 * (α - 2) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith [show (3 : ℝ) * α * (α ^ 2 + 1) - (2 * (α + 2) * (α ^ 2 - 1) + 6) =
      (α - 1) ^ 2 * (α - 2) by ring]
  · rw [maxTCMWeight_four hα]; norm_num; linarith
  · rw [maxTCMWeight_five hα]; norm_num
    have ht : 0 ≤ α - 2 := by linarith
    have hgap : 0 ≤ (α - 2) ^ 5 + 6 * (α - 2) ^ 4 + 17 * (α - 2) ^ 3 +
        30 * (α - 2) ^ 2 + 28 * (α - 2) + 10 := by positivity
    linarith [show (5 : ℝ) * α ^ 3 * (α ^ 2 + 1) -
        (2 * (2 * α ^ 3 + 2 * α ^ 2 + 6) * (α ^ 2 - 1) + 10) =
      (α - 2) ^ 5 + 6 * (α - 2) ^ 4 + 17 * (α - 2) ^ 3 +
        30 * (α - 2) ^ 2 + 28 * (α - 2) + 10 by ring]
  · rw [maxTCMWeight_six hα]; norm_num
    rcases max_cases (2 * α ^ 4 + 4 * α ^ 3 + 9) (3 * α ^ 4 + 4 * α ^ 2 + 8) with
      ⟨hmax, _⟩ | ⟨hmax, _⟩
    · rw [hmax]
      have ht : 0 ≤ α - 2 := by linarith
      have hgap : 0 ≤ 2 * (α - 2) ^ 6 + 16 * (α - 2) ^ 5 + 50 * (α - 2) ^ 4 +
          88 * (α - 2) ^ 3 + 110 * (α - 2) ^ 2 + 88 * (α - 2) + 30 := by positivity
      linarith [show (6 : ℝ) * α ^ 4 * (α ^ 2 + 1) -
          (2 * (2 * α ^ 4 + 4 * α ^ 3 + 9) * (α ^ 2 - 1) + 12) =
        2 * (α - 2) ^ 6 + 16 * (α - 2) ^ 5 + 50 * (α - 2) ^ 4 +
          88 * (α - 2) ^ 3 + 110 * (α - 2) ^ 2 + 88 * (α - 2) + 30 by ring]
    · rw [hmax]
      have hgap : 0 ≤ 4 * (α ^ 2 - 1) ^ 2 := by positivity
      linarith [show (6 : ℝ) * α ^ 4 * (α ^ 2 + 1) -
          (2 * (3 * α ^ 4 + 4 * α ^ 2 + 8) * (α ^ 2 - 1) + 12) =
        4 * (α ^ 2 - 1) ^ 2 by ring]

/-- Inductive upper bound on `normTCMWeight m α` (`2 ≤ m`, `2 ≤ α`):
`normTCMWeight m α + 2 / ((α ^ 2 - 1) * α ^ m) ≤
  (α ^ 2 + 1) / (α ^ 2 * (α ^ 2 - 1)) + epsUpper m α`. -/
theorem normTCMWeight_add_le_epsUpper {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 2 ≤ α) :
    normTCMWeight m α + 2 / ((α ^ 2 - 1) * α ^ m) ≤
      (α ^ 2 + 1) / (α ^ 2 * (α ^ 2 - 1)) + epsUpper m α := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm6 : m ≤ 6
    · rw [epsUpper_of_le_six hm6 α, add_zero]
      exact normTCMWeight_base_le hm hm6 hα
    · obtain ⟨k, a, ha2, ham, ha_sum, hrec⟩ :=
        exists_partition_normTCMWeight_le (by omega : 4 ≤ m) hα
      set B := (α ^ 2 + 1) / (α ^ 2 * (α ^ 2 - 1))
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hα0 : 0 < α := by linarith
      have hstep1 : normTCMWeight m α ≤
          ∑ i : Fin k, ((a i : ℝ) / (m : ℝ)) * (B + epsUpper (a i) α) :=
        hrec.trans (Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (ih (a i) (ham i) (ha2 i)) (by positivity))
      have hsum_weights : ∑ i : Fin k, (a i : ℝ) / (m : ℝ) = 1 := by
        rw [← Finset.sum_div, ← Nat.cast_sum, ha_sum, div_self hm_pos.ne']
      have hsum_eps : (∑ i : Fin k, ((a i : ℝ) / (m : ℝ)) * epsUpper (a i) α) ≤
          ∑ j ∈ Finset.Icc 7 (m - 1), 1 / α ^ j := by
        have hrew : ∀ i : Fin k, epsUpper (a i) α =
            ∑ j ∈ Finset.Icc 7 (m - 1), if j ≤ a i then 1 / α ^ j else 0 := by
          intro i
          rw [epsUpper_def, ← Finset.sum_filter]
          congr 1; ext j
          simp only [Finset.mem_Icc, Finset.mem_filter]
          have := ham i
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by omega⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
        simp_rw [hrew, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hfactor : ∑ i : Fin k, ((a i : ℝ) / (m : ℝ)) * (if j ≤ a i then 1 / α ^ j else 0) =
            (1 / α ^ j) * ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ j ≤ a i),
              (a i : ℝ) / (m : ℝ) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        rw [hfactor]
        have hsub_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ j ≤ a i),
            (a i : ℝ) / (m : ℝ) ≤ 1 := by
          calc ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ j ≤ a i), (a i : ℝ) / (m : ℝ)
              ≤ ∑ i : Fin k, (a i : ℝ) / (m : ℝ) :=
                Finset.sum_le_univ_sum_of_nonneg fun i ↦ by positivity
            _ = 1 := hsum_weights
        exact (mul_le_mul_of_nonneg_left hsub_sum (by positivity)).trans_eq (mul_one _)
      have hlast_term : 2 / ((α ^ 2 - 1) * α ^ m) ≤ 1 / α ^ m := by
        have hα2_ge2 : (2 : ℝ) ≤ α ^ 2 - 1 := by nlinarith
        rw [div_le_div_iff₀ (mul_pos (by linarith) (pow_pos hα0 m)) (pow_pos hα0 m)]
        nlinarith [pow_pos hα0 m]
      have heps_split : (∑ j ∈ Finset.Icc 7 (m - 1), 1 / α ^ j) + 1 / α ^ m = epsUpper m α := by
        rw [epsUpper_def]
        have hins : Finset.Icc 7 m = insert m (Finset.Icc 7 (m - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp; omega), add_comm]
      have hB_part : ∑ i : Fin k, ((a i : ℝ) / (m : ℝ)) * (B + epsUpper (a i) α) =
          B + ∑ i : Fin k, ((a i : ℝ) / (m : ℝ)) * epsUpper (a i) α := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_weights, one_mul]
      linarith

/-- Strict geometric tail bound `epsUpper m α < (α + 1) / (α ^ 6 * (α ^ 2 - 1))` for all `m : ℕ`
and `2 ≤ α`. -/
theorem epsUpper_lt (m : ℕ) {α : ℝ} (hα : 2 ≤ α) :
    epsUpper m α < (α + 1) / (α ^ 6 * (α ^ 2 - 1)) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hRHS_eq : (α + 1) / (α ^ 6 * (α ^ 2 - 1)) = 1 / (α ^ 6 * (α - 1)) := by
    have hfac : α ^ 2 - 1 = (α - 1) * (α + 1) := by ring
    have hne6 : α ^ 6 ≠ 0 := pow_ne_zero _ hα0.ne'
    have hne_m : α - 1 ≠ 0 := hα1.ne'
    have hne_p : α + 1 ≠ 0 := by linarith
    rw [hfac]; field_simp [hne6, hne_m, hne_p]
  rw [hRHS_eq]
  by_cases hm6 : m ≤ 6
  · rw [epsUpper_of_le_six hm6 α]; positivity
  · obtain ⟨d, rfl⟩ : ∃ d, m = 7 + d := ⟨m - 7, by omega⟩
    have htel : ∀ d : ℕ, (α - 1) * epsUpper (7 + d) α = 1 / α ^ 6 - 1 / α ^ (7 + d) := by
      intro d
      induction d with
      | zero =>
        simp only [Nat.add_zero, epsUpper_def, Finset.Icc_self, Finset.sum_singleton]
        have h7 : α ^ 7 = α ^ 6 * α := by ring
        have hne6 : α ^ 6 ≠ 0 := pow_ne_zero _ hα0.ne'
        rw [h7]; field_simp [hne6, hα0.ne']
      | succ d ih =>
        have hins : Finset.Icc 7 (7 + (d + 1)) = insert (7 + d + 1) (Finset.Icc 7 (7 + d)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [epsUpper_def, hins, Finset.sum_insert (by simp), mul_add, ← epsUpper_def, ih]
        have hp : α ^ (7 + d + 1) = α ^ (7 + d) * α := by ring
        have hne : α ^ (7 + d) ≠ 0 := pow_ne_zero _ hα0.ne'
        rw [hp]; field_simp [hne, hα0.ne']; ring
    rw [lt_div_iff₀ (mul_pos (pow_pos hα0 6) hα1)]
    have hprod : epsUpper (7 + d) α * (α ^ 6 * (α - 1)) =
        α ^ 6 * ((α - 1) * epsUpper (7 + d) α) := by ring
    rw [hprod, htel d, mul_sub, mul_one_div_cancel (pow_ne_zero _ hα0.ne')]
    have hpos_rem : 0 < α ^ 6 * (1 / α ^ (7 + d)) := by positivity
    linarith

/-- Strict upper bound on `maxTCMWeight m α` for every `2 ≤ m` and `2 ≤ α`. -/
theorem maxTCMWeight_lt_general {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 2 ≤ α) :
    maxTCMWeight m α <
      (α ^ 6 + α ^ 4 + α + 1) / (α ^ 6 * (α ^ 2 - 1)) * ((m : ℝ) * α ^ m / 2) := by
  have hα0 : 0 < α := by linarith
  have hα2_pos : 0 < α ^ 2 - 1 := by nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1 := normTCMWeight_add_le_epsUpper hm hα
  have h2 := epsUpper_lt m hα
  have hdrop : 0 < 2 / ((α ^ 2 - 1) * α ^ m) := by positivity
  have hcombine : (α ^ 2 + 1) / (α ^ 2 * (α ^ 2 - 1)) + (α + 1) / (α ^ 6 * (α ^ 2 - 1)) =
      (α ^ 6 + α ^ 4 + α + 1) / (α ^ 6 * (α ^ 2 - 1)) := by
    have hne2 : α ^ 2 ≠ 0 := pow_ne_zero _ hα0.ne'
    have hne6 : α ^ 6 ≠ 0 := pow_ne_zero _ hα0.ne'
    have hne_d : α ^ 2 - 1 ≠ 0 := hα2_pos.ne'
    field_simp [hne2, hne6, hne_d]; ring
  have hnorm_lt : normTCMWeight m α < (α ^ 6 + α ^ 4 + α + 1) / (α ^ 6 * (α ^ 2 - 1)) := by
    linarith
  rw [normTCMWeight_def, div_lt_iff₀ (mul_pos hm_pos (pow_pos hα0 m))] at hnorm_lt
  linarith

/-- General upper bound on `maxTCMWeight m α` for all `m : ℕ` and `2 ≤ α`:
`H(m, α) ≤ ((α^6 + α^4 + α + 1) / (α^6 (α^2 - 1))) * (m α^m / 2)`. -/
theorem maxTCMWeight_le_general_all (m : ℕ) {α : ℝ} (hα : 2 ≤ α) :
    maxTCMWeight m α ≤
      (α ^ 6 + α ^ 4 + α + 1) / (α ^ 6 * (α ^ 2 - 1)) * ((m : ℝ) * α ^ m / 2) := by
  by_cases hm2 : 2 ≤ m
  · exact (maxTCMWeight_lt_general hm2 hα).le
  · have hcases : m = 0 ∨ m = 1 := by omega
    have hα0 : 0 < α := by linarith
    have hα2 : 0 < α ^ 2 - 1 := by nlinarith
    rcases hcases with rfl | rfl
    · simp
    · rw [maxTCMWeight_one]; positivity

/-- General upper bound on `maxTCMWeight m α` for `3 ≤ m` and `2 ≤ α`:
`H(m, α) ≤ ((α^6 + α^4 + α + 1) / (α^6 (α^2 - 1))) * (m α^m / 2)`. -/
theorem maxTCMWeight_le_general {m : ℕ} (hm : 3 ≤ m) {α : ℝ} (hα : 2 ≤ α) :
    maxTCMWeight m α ≤
      (α ^ 6 + α ^ 4 + α + 1) / (α ^ 6 * (α ^ 2 - 1)) * ((m : ℝ) * α ^ m / 2) :=
  (maxTCMWeight_lt_general (by omega : 2 ≤ m) hα).le

/-- Upper bound `H(m, 2) ≤ (83 / 192) * m * 2 ^ (m - 1)` for every `m : ℕ`. -/
theorem maxTCMWeight_two_le (m : ℕ) :
    maxTCMWeight m 2 ≤ (83 / 192 : ℝ) * (m : ℝ) * (2 : ℝ) ^ (m - 1) := by
  rcases m with _ | n
  · simp
  · have h := maxTCMWeight_le_general_all (n + 1) (α := 2) (by norm_num)
    have hpow : (2 : ℝ) ^ (n + 1) / 2 = (2 : ℝ) ^ n := by rw [pow_succ]; ring
    have hc : ((2 : ℝ) ^ 6 + 2 ^ 4 + 2 + 1) / (2 ^ 6 * (2 ^ 2 - 1)) = 83 / 192 := by norm_num
    rw [hc] at h
    simpa [Nat.add_sub_cancel, mul_div_assoc, hpow, mul_assoc] using h

end GeneralUpperBound

/-! ### 3-support column decomposition and upper bound on `forb(m, r, M)` -/

section ForbUpperBound

/-- For `r = 3` and every `m : ℕ`,
`forb(m, 3, M) ≤ (1 + 83 / 192) * m * 2 ^ (m - 1) + 2 ^ m`. -/
theorem forb_targetM_three_le (m : ℕ) :
    (forb m 3 (targetMR 3 (by decide)) : ℝ) ≤
      (1 + 83 / 192 : ℝ) * (m : ℝ) * (2 : ℝ) ^ (m - 1) + (2 : ℝ) ^ m := by
  have hred := forb_targetM_sub_le_maxTCMWeight (m := m) (r := 3) (by decide)
  have halpha : (((3 : ℕ) : ℝ) - 1) / (((3 : ℕ) : ℝ) - 2) = 2 := by norm_num
  have h1 : (((3 : ℕ) : ℝ) - 1) = 2 := by norm_num
  have h2 : (((3 : ℕ) : ℝ) - 2) = 1 := by norm_num
  rw [halpha, h1, h2, one_pow, mul_one] at hred
  linarith [maxTCMWeight_two_le m]

/-- 3-support reduction for `forb(m, r, M)` (`3 ≤ r`): partitioning the distinct columns of an
`M`-avoiding `r`-matrix by `X = {i : Fin m | c i < 3}` bounds `forb(m, r, M)` by
`∑_{k = 0}^m m.choose k * forb(k, 3, M) * (r - 3) ^ (m - k)`. -/
theorem forb_targetM_le_sum_choose (m : ℕ) {r : ℕ} (hr : 3 ≤ r) :
    forb m r (targetMR r (by omega)) ≤
      ∑ k ∈ Finset.range (m + 1),
        m.choose k * forb k 3 (targetMR 3 (by decide)) * (r - 3) ^ (m - k) := by
  refine forb_le_of_forall fun n ⟨A, hA⟩ ↦ ?_
  obtain ⟨hsimple, havoid⟩ := mem_avoidSet.mp hA
  let S : Finset (Fin m → Fin r) := Finset.univ.image fun j i ↦ A i j
  have hS_card : S.card = n :=
    (Finset.card_image_of_injective _ hsimple).trans (Finset.card_fin n)
  have hS_avoid : ¬ ContainsConfig (targetMR r (by omega)) (colMatrix S) :=
    fun hc ↦ havoid ((containsConfig_iff_colMatrix hsimple).mpr hc)
  let supp3 : (Fin m → Fin r) → Finset (Fin m) := fun c ↦
    Finset.univ.filter fun i ↦ (c i).1 < 3
  have hfiber_sum : n = ∑ X : Finset (Fin m), (S.filter fun c ↦ supp3 c = X).card := by
    rw [← hS_card]
    exact Finset.card_eq_sum_card_fiberwise fun c _ ↦ Finset.mem_univ (supp3 c)
  have hX_bound : ∀ X : Finset (Fin m),
      (S.filter fun c ↦ supp3 c = X).card ≤
        forb X.card 3 (targetMR 3 (by decide)) * (r - 3) ^ (m - X.card) := by
    intro X
    let k := X.card
    let eX : Fin k ≃ ↥X := X.equivFin.symm
    let CStar : Finset (Fin m → Fin r) := S.filter fun c ↦ supp3 c = X
    let projX : ↥CStar → (Fin k → Fin 3) := fun c i ↦
      ⟨(c.1 (eX i).1).1, by
        have hmem_X : (eX i).1 ∈ X := (eX i).2
        have hsupp : supp3 c.1 = X := (Finset.mem_filter.mp c.2).2
        have hmem_s : (eX i).1 ∈ supp3 c.1 := by rw [hsupp]; exact hmem_X
        exact (Finset.mem_filter.mp hmem_s).2⟩
    let projCompl : ↥CStar → (↥(Finset.univ \ X) → Fin (r - 3)) := fun c y ↦
      ⟨(c.1 y.1).1 - 3, by
        have hy_notX : y.1 ∉ X := (Finset.mem_sdiff.mp y.2).2
        have hsupp : supp3 c.1 = X := (Finset.mem_filter.mp c.2).2
        have hnot : y.1 ∉ supp3 c.1 := by rw [hsupp]; exact hy_notX
        have hge3 : 3 ≤ (c.1 y.1).1 := by simpa [supp3] using hnot
        have hlt_r : (c.1 y.1).1 < r := (c.1 y.1).2
        omega⟩
    let C3 : Finset (Fin k → Fin 3) := CStar.attach.image projX
    have hinj : Function.Injective (fun c : ↥CStar ↦
        ((⟨projX c, Finset.mem_image_of_mem projX (Finset.mem_attach _ c)⟩ : ↥C3),
          projCompl c)) := by
      intro c₁ c₂ heq
      exact Subtype.ext (funext fun idx ↦ by
        have h1 : projX c₁ = projX c₂ := congrArg (fun p ↦ p.1.1) heq
        have h2 : projCompl c₁ = projCompl c₂ := congrArg Prod.snd heq
        by_cases hidx : idx ∈ X
        · have hv := congrFun h1 (eX.symm ⟨idx, hidx⟩)
          have heX : (eX (eX.symm ⟨idx, hidx⟩)).1 = idx := by simp
          exact Fin.ext (by simpa [projX, heX] using congrArg Fin.val hv)
        · have hy : idx ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hidx⟩
          have hv := congrArg Fin.val (congrFun h2 ⟨idx, hy⟩)
          dsimp only [projCompl] at hv
          have hs1 : supp3 c₁.1 = X := (Finset.mem_filter.mp c₁.2).2
          have hs2 : supp3 c₂.1 = X := (Finset.mem_filter.mp c₂.2).2
          have hge1 : 3 ≤ (c₁.1 idx).1 := by
            have : idx ∉ supp3 c₁.1 := hs1 ▸ hidx; simpa [supp3] using this
          have hge2 : 3 ≤ (c₂.1 idx).1 := by
            have : idx ∉ supp3 c₂.1 := hs2 ▸ hidx; simpa [supp3] using this
          exact Fin.ext (by omega))
    have hcard_prod : CStar.card ≤ C3.card * (r - 3) ^ (m - k) := by
      have hc1 : CStar.card = Fintype.card ↥CStar := (Fintype.card_coe CStar).symm
      have hcompl_card : Fintype.card ↥(Finset.univ \ X) = m - k := by
        rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ X),
          Finset.card_univ, Fintype.card_fin]
      rw [hc1]
      calc Fintype.card ↥CStar
          ≤ Fintype.card (↥C3 × (↥(Finset.univ \ X) → Fin (r - 3))) :=
            Fintype.card_le_of_injective
              (fun c : ↥CStar ↦ (⟨projX c, Finset.mem_image_of_mem projX (Finset.mem_attach _ c)⟩,
                projCompl c)) hinj
        _ = C3.card * (r - 3) ^ (m - k) := by
            rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
              hcompl_card]
    have hC3_avoid : AvoidsConfig (targetMR 3 (by decide)) (colMatrix C3) := by
      rw [avoidsConfig_def, containsConfig_colMatrix_iff]
      rintro ⟨ρ, col, hcol⟩
      obtain ⟨c₀, _, hc₀_eq⟩ := Finset.mem_image.mp (col 0).2
      obtain ⟨c₁, _, hc₁_eq⟩ := Finset.mem_image.mp (col 1).2
      have hc01_ne : c₀.1 ≠ c₁.1 := fun heq ↦ by
        have hsub : c₀ = c₁ := Subtype.ext heq
        have hcol_eq : col 0 = col 1 := Subtype.ext (hc₀_eq.symm.trans (hsub ▸ hc₁_eq))
        exact absurd (col.injective hcol_eq) (by decide)
      let ρ' : Fin 3 ↪ Fin m :=
        ρ.trans (eX.toEmbedding.trans (Function.Embedding.subtype _))
      let col' : Fin 2 ↪ ↥S :=
        { toFun := fun b ↦ if b = 0 then ⟨c₀.1, (Finset.mem_filter.mp c₀.2).1⟩
            else ⟨c₁.1, (Finset.mem_filter.mp c₁.2).1⟩
          inj' := fun b₁ b₂ hb ↦ by
            fin_cases b₁ <;> fin_cases b₂
            · rfl
            · exact absurd (congrArg Subtype.val hb) hc01_ne
            · exact absurd (congrArg Subtype.val hb) hc01_ne.symm
            · rfl }
      refine hS_avoid (containsConfig_colMatrix_iff.mpr ⟨ρ', col', fun a b ↦ Fin.ext ?_⟩)
      have hval := congrArg Fin.val (hcol a b).symm
      simp only [targetMR_apply, Fin.val_castLE] at hval ⊢
      fin_cases b
      · have hc0_app : (col 0).1 (ρ a) = projX c₀ (ρ a) := congrFun hc₀_eq.symm (ρ a)
        have hproj0 : (projX c₀ (ρ a)).1 = ((col' 0).1 (ρ' a)).1 := rfl
        have heq0 : ((col' 0).1 (ρ' a)).1 = (targetMR 3 (by decide) a 0).1 := by
          rw [← hproj0, ← congrArg Fin.val hc0_app]; exact hval
        simpa [targetMR_apply, Fin.val_castLE] using heq0.symm
      · have hc1_app : (col 1).1 (ρ a) = projX c₁ (ρ a) := congrFun hc₁_eq.symm (ρ a)
        have hproj1 : (projX c₁ (ρ a)).1 = ((col' 1).1 (ρ' a)).1 := rfl
        have heq1 : ((col' 1).1 (ρ' a)).1 = (targetMR 3 (by decide) a 1).1 := by
          rw [← hproj1, ← congrArg Fin.val hc1_app]; exact hval
        simpa [targetMR_apply, Fin.val_castLE] using heq1.symm
    have hC3_le : C3.card ≤ forb k 3 (targetMR 3 (by decide)) :=
      le_forb_of_mem (mem_avoidSet.mpr ⟨isSimpleMatrix_colMatrix C3, hC3_avoid⟩)
    exact hcard_prod.trans (Nat.mul_le_mul_right _ hC3_le)
  have hgroup : (∑ X : Finset (Fin m),
      forb X.card 3 (targetMR 3 (by decide)) * (r - 3) ^ (m - X.card)) =
      ∑ k ∈ Finset.range (m + 1),
        m.choose k * forb k 3 (targetMR 3 (by decide)) * (r - 3) ^ (m - k) := by
    have hpart : (Finset.univ : Finset (Finset (Fin m))) =
        (Finset.range (m + 1)).biUnion fun k ↦ Finset.powersetCard k Finset.univ := by
      ext X
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        true_iff]
      exact ⟨X.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ X),
        Finset.subset_univ X, rfl⟩
    have hdisj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint
        fun k ↦ Finset.powersetCard k (Finset.univ : Finset (Fin m)) :=
      fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hi hj ↦
        hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)
    rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : ∑ X ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
        forb X.card 3 (targetMR 3 (by decide)) * (r - 3) ^ (m - X.card) =
        ∑ _X ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
          forb k 3 (targetMR 3 (by decide)) * (r - 3) ^ (m - k) :=
      Finset.sum_congr rfl fun X hX ↦ by rw [(Finset.mem_powersetCard.mp hX).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_assoc]
  rw [hfiber_sum, ← hgroup]
  exact Finset.sum_le_sum fun X _ ↦ hX_bound X

/-- Binomial sum `∑_{k = 0}^m m.choose k * 2 ^ k * t ^ (m - k) = (2 + t) ^ m`. -/
private lemma sum_choose_two_pow_mul (m : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (2 : ℝ) ^ k * t ^ (m - k) =
      (2 + t) ^ m := by
  rw [add_pow 2 t m]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Weighted binomial sum
`∑_{k = 0}^m m.choose k * k * 2 ^ (k - 1) * t ^ (m - k) = m * (2 + t) ^ (m - 1)`. -/
private lemma sum_choose_mul_two_pow_pred (m : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * (k : ℝ) * (2 : ℝ) ^ (k - 1) * t ^ (m - k) =
      (m : ℝ) * (2 + t) ^ (m - 1) := by
  rcases m with _ | m'
  · simp
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    have hcongr : ∑ j ∈ Finset.range (m' + 1),
        (((m' + 1).choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j *
          t ^ (m' + 1 - (j + 1)) =
        (m' + 1 : ℝ) * ∑ j ∈ Finset.range (m' + 1),
          (m'.choose j : ℝ) * (2 : ℝ) ^ j * t ^ (m' - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hch : ((m' + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((m' + 1 : ℕ) : ℝ) * (m'.choose j : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m' j).symm
      rw [Nat.succ_sub_succ_eq_sub, hch]; push_cast; ring
    rw [hcongr, sum_choose_two_pow_mul m' t]; push_cast; rfl

/-- General upper bound on `forb(m, r, M)` for all `m : ℕ` and `3 ≤ r`:
`forb(m, r, M) ≤ (1 + 83 / 192) * m * (r - 1) ^ (m - 1) + (r - 1) ^ m`. -/
theorem forb_targetM_le (m : ℕ) {r : ℕ} (hr : 3 ≤ r) :
    (forb m r (targetMR r (by omega)) : ℝ) ≤
      (1 + 83 / 192 : ℝ) * (m : ℝ) * ((r : ℝ) - 1) ^ (m - 1) + ((r : ℝ) - 1) ^ m := by
  have hnat := forb_targetM_le_sum_choose m hr
  have hreal : (forb m r (targetMR r (by omega)) : ℝ) ≤
      ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * (forb k 3 (targetMR 3 (by decide)) : ℝ) *
          (((r - 3 : ℕ) : ℝ)) ^ (m - k) := by
    exact_mod_cast hnat
  set t : ℝ := (r : ℝ) - 3
  have ht_cast : ((r - 3 : ℕ) : ℝ) = t := by
    rw [Nat.cast_sub hr]; dsimp [t]
  have ht_nonneg : 0 ≤ t := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp [t]; linarith
  have h2t : 2 + t = (r : ℝ) - 1 := by dsimp [t]; ring
  rw [ht_cast] at hreal
  calc (forb m r (targetMR r (by omega)) : ℝ)
      ≤ ∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℝ) *
            ((1 + 83 / 192 : ℝ) * (k : ℝ) * (2 : ℝ) ^ (k - 1) + (2 : ℝ) ^ k) *
            t ^ (m - k) :=
        hreal.trans (Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (forb_targetM_three_le k) (Nat.cast_nonneg _))
            (pow_nonneg ht_nonneg _))
    _ = (1 + 83 / 192 : ℝ) *
          (∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℝ) * (k : ℝ) * (2 : ℝ) ^ (k - 1) * t ^ (m - k)) +
        ∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℝ) * (2 : ℝ) ^ k * t ^ (m - k) := by
        have hlin : ∀ k, (m.choose k : ℝ) *
            ((1 + 83 / 192 : ℝ) * (k : ℝ) * (2 : ℝ) ^ (k - 1) + (2 : ℝ) ^ k) * t ^ (m - k) =
            (1 + 83 / 192 : ℝ) * ((m.choose k : ℝ) * (k : ℝ) * (2 : ℝ) ^ (k - 1) * t ^ (m - k)) +
              (m.choose k : ℝ) * (2 : ℝ) ^ k * t ^ (m - k) := fun _ ↦ by ring
        simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (1 + 83 / 192 : ℝ) * (m : ℝ) * ((r : ℝ) - 1) ^ (m - 1) + ((r : ℝ) - 1) ^ m := by
        rw [sum_choose_mul_two_pow_pred m t, sum_choose_two_pow_mul m t, h2t, mul_assoc]

end ForbUpperBound

end Papers.arxiv_2312_11446
