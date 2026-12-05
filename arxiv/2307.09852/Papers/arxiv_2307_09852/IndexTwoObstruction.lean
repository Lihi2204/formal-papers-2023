module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamari Nakic, "A few more Hadamard
   Partitioned Difference Families", arXiv:2307.09852, https://arxiv.org/abs/2307.09852.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Holomorph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2307_09852.DefsAndTwoBlocks
public import Papers.arxiv_2307_09852.NecessaryConditions

import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FinCases

/-!
# Index-2 Subgroup Obstruction for Hadamard Partitioned Difference Families

Formalization of Section 5 of Anamari Nakić, *A few more Hadamard Partitioned Difference Families*
(`arXiv:2307.09852v1`) under standard Lean axioms, in full finite-group generality (`[Group G]`
and `[AddGroup G]`).

## Main declarations

- **Index-2 block-intersection identities & Diophantine obstruction**:
  `IsMulHPDF.index_two_block_counts`, `IsHPDF.index_two_block_counts`,
  `IsMulHPDF.exists_index_two_diophantine_solution`, `IsHPDF.exists_index_two_diophantine_solution`.
- **Excluded parameter table & conditional/abelian/Sylow consequences**:
  `excludedIndexTwoTable`, `excludedIndexTwoTable_def`, `excludedIndexTwoTable_admissible`,
  `excludedIndexTwoTable_no_solution`, `excludedIndexTwoTable_not_isMulHPDF_of_exists_index_two`,
  `excludedIndexTwoTable_not_isHPDF_of_exists_index_two`,
  `excludedIndexTwoTable_not_isMulHPDFOfSizes_of_exists_index_two`,
  `excludedIndexTwoTable_not_isHPDFOfSizes_of_exists_index_two`,
  `exists_subgroup_index_two_of_card_eq_four_mul_prime`,
  `exists_addSubgroup_index_two_of_card_eq_four_mul_prime`,
  `exists_subgroup_index_two_of_even_commGroup`,
  `exists_addSubgroup_index_two_of_even_addCommGroup`,
  `excludedIndexTwoTable_not_isMulHPDF_of_commGroup`,
  `excludedIndexTwoTable_not_isHPDF_of_addCommGroup`, and unconditional nonexistence for
  `v ∈ {76, 116}` (`not_isMulHPDF_seventySix_or_hundredSixteen`, etc.).
- **Index-2-free finite groups of orders `80`, `120`, and `156`**:
  `GroupOrder80` (`fintypeCard_groupOrder80`, `groupOrder80_not_exists_index_two`),
  `Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)` (`fintypeCard_sl25`, `sl25_not_exists_index_two`),
  and `GroupOrder156` (`fintypeCard_groupOrder156`, `groupOrder156_not_exists_index_two`).

## Source correspondence

- `main.tex` Section 5 (`main.tex:417-460`, `\label{index2}`,
  `\label{Diophantus}`).
-/

@[expose] public section

namespace Papers.arxiv_2307_09852

open Finset

section IndexTwoSubgroupObstruction

private lemma list_ofFn_eq_map_univ_aux {t : ℕ} {α : Type*} (f : Fin t → α) :
    (List.ofFn f : Multiset α) = (Finset.univ : Finset (Fin t)).val.map f := by
  rw [List.ofFn_eq_map, ← Multiset.map_coe]
  rfl

/-- Block-intersection identities for a multiplicative `(G, k, l)`-HPDF with respect to an
index-2 subgroup `H ≤ G`: setting `s i = #((B i).filter (· ∈ H))`, we have `s i ≤ k i`,
`∑ i, s i = l`, and `∑ i, 2 * s i * (k i - s i) = l ^ 2`. -/
theorem IsMulHPDF.index_two_block_counts {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulHPDF k l B)
    (H : Subgroup G) [DecidablePred (· ∈ H)] (hH : H.index = 2) :
    let s : Fin t → ℕ := fun i ↦ #((B i).filter (· ∈ H))
    (∀ i, s i ≤ k i) ∧ (∑ i, s i) = l ∧ (∑ i, 2 * s i * (k i - s i)) = l ^ 2 := by
  intro s
  have hle : ∀ i, s i ≤ k i := fun i ↦ by
    rw [← hB.1.1.1 i]
    exact Finset.card_filter_le (B i) (· ∈ H)
  have hcardH : #(Finset.univ.filter (· ∈ H)) = l := by
    have hmul := H.card_mul_index
    rw [hH, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hB.2, Fintype.card_subtype] at hmul
    omega
  have hsum_s : (∑ i, s i) = l := by
    have hdisj : Pairwise fun i j ↦ Disjoint ((B i).filter (· ∈ H)) ((B j).filter (· ∈ H)) :=
      fun i j hij ↦ (hB.1.2.2.1 hij).mono (filter_subset _ _) (filter_subset _ _)
    have hunion : Finset.univ.biUnion (fun i ↦ (B i).filter (· ∈ H)) =
        Finset.univ.filter (· ∈ H) := by
      ext x
      simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨i, -, hxH⟩; exact hxH
      · intro hxH
        have hx : x ∈ Finset.univ.biUnion B := by rw [hB.1.2.2.2]; exact mem_univ x
        rcases mem_biUnion.mp hx with ⟨i, -, hxi⟩
        exact ⟨i, hxi, hxH⟩
    rw [← hcardH, ← hunion, Finset.card_biUnion fun i _ j _ hij ↦ hdisj hij]
  have hcard_notH : #(Finset.univ.filter (· ∉ H)) = l := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G)) (· ∈ H)
    rw [card_univ, hB.2, hcardH] at hsplit
    omega
  have hsum_quad : (∑ i, 2 * s i * (k i - s i)) = l ^ 2 := by
    let U : Finset G := Finset.univ.filter (· ∉ H)
    have hU_sum : ∑ g ∈ U, ∑ i, Finset.mulDiffCount (B i) (B i) g = l ^ 2 := by
      have hconst : ∀ g ∈ U, (∑ i, Finset.mulDiffCount (B i) (B i) g) = l := fun g hg ↦ by
        have hg1 : g ≠ 1 := fun h1 ↦ (mem_filter.mp hg).2 (h1 ▸ H.one_mem)
        exact hB.1.1.2 g hg1
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_notH, smul_eq_mul, sq]
    rw [Finset.sum_comm] at hU_sum
    have hterm : ∀ i, (∑ g ∈ U, Finset.mulDiffCount (B i) (B i) g) = 2 * s i * (k i - s i) := by
      intro i
      let B1 : Finset G := (B i).filter (· ∈ H)
      let B2 : Finset G := (B i).filter (· ∉ H)
      have hB2_card : #B2 = k i - s i := by
        have hsplit := Finset.card_filter_add_card_filter_not (s := B i) (· ∈ H)
        rw [hB.1.1.1 i] at hsplit
        change s i + #B2 = k i at hsplit
        omega
      let P : Finset (G × G) := (B i ×ˢ B i).filter fun p ↦ p.1 * p.2⁻¹ ∉ H
      have hP_fib : #P = ∑ g ∈ U, Finset.mulDiffCount (B i) (B i) g := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun p : G × G ↦ p.1 * p.2⁻¹) (t := U)
          (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩)]
        refine Finset.sum_congr rfl fun g hg ↦ ?_
        rw [Finset.mulDiffCount_def]
        congr 1
        ext ⟨a, b⟩
        simp only [mem_filter, mem_product]
        exact ⟨fun ⟨⟨hab, _⟩, heq⟩ ↦ ⟨hab, heq⟩,
          fun ⟨hab, heq⟩ ↦ ⟨⟨hab, heq ▸ (mem_filter.mp hg).2⟩, heq⟩⟩
      have hP_eq : P = B1 ×ˢ B2 ∪ B2 ×ˢ B1 := by
        ext ⟨a, b⟩
        simp only [P, B1, B2, mem_filter, mem_product, mem_union]
        have hiff : a * b⁻¹ ∉ H ↔ (a ∈ H ∧ b ∉ H) ∨ (a ∉ H ∧ b ∈ H) := by
          rw [Subgroup.mul_mem_iff_of_index_two hH, Subgroup.inv_mem_iff]
          tauto
        tauto
      have hP_disj : Disjoint (B1 ×ˢ B2) (B2 ×ˢ B1) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        rw [mem_product] at h1 h2
        exact (mem_filter.mp h2.1).2 (mem_filter.mp h1.1).2
      rw [← hP_fib, hP_eq, card_union_of_disjoint hP_disj, card_product, card_product, hB2_card]
      change s i * (k i - s i) + (k i - s i) * s i = 2 * s i * (k i - s i)
      ring
    rw [← Finset.sum_congr rfl fun i _ ↦ hterm i]
    exact hU_sum
  exact ⟨hle, hsum_s, hsum_quad⟩

/-- Additive version of the index-2 subgroup block-intersection identities. -/
theorem IsHPDF.index_two_block_counts {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsHPDF k l B)
    (H : AddSubgroup G) [DecidablePred (· ∈ H)] (hH : H.index = 2) :
    let s : Fin t → ℕ := fun i ↦ #((B i).filter (· ∈ H))
    (∀ i, s i ≤ k i) ∧ (∑ i, s i) = l ∧ (∑ i, 2 * s i * (k i - s i)) = l ^ 2 := by
  classical
  have hM := (isMulHPDF_map_ofAdd_iff.mpr hB).index_two_block_counts H.toSubgroup
    (H.index_toSubgroup.trans hH)
  have heq : ∀ i, #(((B i).map Multiplicative.ofAdd.toEmbedding).filter
      (· ∈ H.toSubgroup)) = #((B i).filter (· ∈ H)) := fun i ↦ by
    refine Finset.card_bij (fun x _ ↦ Multiplicative.toAdd x)
      (fun x hx ↦ ?_) (fun x _ y _ h ↦ Multiplicative.toAdd.injective h) (fun a ha ↦ ?_)
    · rw [mem_filter, mem_map] at hx
      rcases hx with ⟨⟨a, ha, rfl⟩, haH⟩
      exact mem_filter.mpr ⟨ha, haH⟩
    · rw [mem_filter] at ha
      exact ⟨Multiplicative.ofAdd a, mem_filter.mpr ⟨mem_map_of_mem _ ha.1, ha.2⟩, rfl⟩
  dsimp only at hM ⊢
  simp_rw [heq] at hM
  exact hM

/-- If a finite group `G` has a subgroup of index `2`, then any multiplicative `(G, k, l)`-HPDF
yields an integer solution `s` with `0 ≤ s i ≤ k i`, `∑ i, s i = l`, and
`∑ i, 2 * s i * (k i - s i) = l ^ 2`. -/
theorem IsMulHPDF.exists_index_two_diophantine_solution {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {t : ℕ} {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G}
    (hB : IsMulHPDF k l B) (hH : ∃ H : Subgroup G, H.index = 2) :
    ∃ s : Fin t → ℕ, (∀ i, s i ≤ k i) ∧ (∑ i, s i) = l ∧ (∑ i, 2 * s i * (k i - s i)) = l ^ 2 := by
  classical
  obtain ⟨H, hHi⟩ := hH
  exact ⟨fun i ↦ #((B i).filter (· ∈ H)), hB.index_two_block_counts H hHi⟩

/-- If a finite additive group `G` has a subgroup of index `2`, then any additive `(G, k, l)`-HPDF
yields an integer solution `s` with `0 ≤ s i ≤ k i`, `∑ i, s i = l`, and
`∑ i, 2 * s i * (k i - s i) = l ^ 2`. -/
theorem IsHPDF.exists_index_two_diophantine_solution {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {t : ℕ} {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G}
    (hB : IsHPDF k l B) (hH : ∃ H : AddSubgroup G, H.index = 2) :
    ∃ s : Fin t → ℕ, (∀ i, s i ≤ k i) ∧ (∑ i, s i) = l ∧ (∑ i, 2 * s i * (k i - s i)) = l ^ 2 := by
  classical
  obtain ⟨H, hHi⟩ := hH
  exact ⟨fun i ↦ #((B i).filter (· ∈ H)), hB.index_two_block_counts H hHi⟩

private lemma exists_perm_pairs_of_perm_fst {α β : Type*} :
    ∀ {L₁ L₂ : List α}, List.Perm L₁ L₂ → ∀ P : List (α × β), P.map Prod.fst = L₁ →
      ∃ Q : List (α × β), List.Perm P Q ∧ Q.map Prod.fst = L₂ := by
  intro L₁ L₂ hperm
  induction hperm with
  | nil =>
    intro P hP
    cases P with
    | nil => exact ⟨[], List.Perm.refl _, rfl⟩
    | cons _ _ => simp at hP
  | @cons x l₁ l₂ _ ih =>
    intro P hP
    cases P with
    | nil => simp at hP
    | cons p P' =>
      simp only [List.map_cons, List.cons.injEq] at hP
      obtain ⟨Q', hPQ', hQ'⟩ := ih P' hP.2
      exact ⟨p :: Q', hPQ'.cons p, by simp [hP.1, hQ']⟩
  | @swap y x l =>
    intro P hP
    rcases P with _ | ⟨p₁, _ | ⟨p₂, P'⟩⟩
    · simp at hP
    · simp at hP
    · simp only [List.map_cons, List.cons.injEq] at hP
      exact ⟨p₂ :: p₁ :: P', List.Perm.swap p₂ p₁ P', by simp [hP.1, hP.2.1, hP.2.2]⟩
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
    intro P hP
    obtain ⟨Q, hPQ, hQ⟩ := ih₁ P hP
    obtain ⟨R, hQR, hR⟩ := ih₂ Q hQ
    exact ⟨R, hPQ.trans hQR, hR⟩

private lemma list_sum_fin_eq {t : ℕ} (f : Fin t → ℕ) : (List.ofFn f).sum = ∑ i, f i := by
  rw [← Multiset.sum_coe, list_ofFn_eq_map_univ_aux]
  rfl

private def checkNoDiophantine (remSum remSq : ℤ) : List ℕ → Bool
  | [] => remSum == 0 && remSq == 0
  | k :: ks =>
    (List.range' ((k - 8) / 2) (min k ((k + 8) / 2) + 1 - (k - 8) / 2)).any fun s ↦
      let d : ℤ := 2 * (s : ℤ) - (k : ℤ)
      decide (d * d ≤ remSq) && checkNoDiophantine (remSum - d) (remSq - d * d) ks

private lemma mem_range'_one {m a n : ℕ} : m ∈ List.range' a n ↔ a ≤ m ∧ m < a + n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [List.range'_succ, List.mem_cons, ih]
    omega

private lemma checkNoDiophantine_false_of_sol :
    ∀ (Q : List (ℕ × ℕ)) (remSum remSq : ℤ),
      remSq ≤ 80 →
      (∀ p ∈ Q, p.2 ≤ p.1) →
      (Q.map fun p : ℕ × ℕ ↦ 2 * (p.2 : ℤ) - p.1).sum = remSum →
      (Q.map fun p : ℕ × ℕ ↦ (2 * (p.2 : ℤ) - p.1) ^ 2).sum = remSq →
      checkNoDiophantine remSum remSq (Q.map Prod.fst) = true := by
  intro Q
  induction Q with
  | nil =>
    intro remSum remSq _ _ hsum hsq
    simp only [List.map_nil, List.sum_nil] at hsum hsq
    simp [checkNoDiophantine, ← hsum, ← hsq]
  | cons p Q ih =>
    intro remSum remSq hrem hle hsum hsq
    simp only [List.map_cons, List.sum_cons] at hsum hsq
    have hnonneg_tail : (0 : ℤ) ≤ (Q.map fun q : ℕ × ℕ ↦ (2 * (q.2 : ℤ) - q.1) ^ 2).sum :=
      List.sum_nonneg fun z hz ↦ by
        rw [List.mem_map] at hz
        rcases hz with ⟨q, _, rfl⟩
        exact sq_nonneg _
    let d : ℤ := 2 * (p.2 : ℤ) - p.1
    have hdd_le : d * d ≤ remSq := by
      have : d ^ 2 ≤ remSq := by linarith
      simpa [sq] using this
    have hdd_80 : d * d ≤ 80 := hdd_le.trans hrem
    have hd_abs : -8 ≤ d ∧ d ≤ 8 := by
      rcases le_or_gt (-8) d with hlo | hlo
      · rcases le_or_gt d 8 with hhi | hhi
        · exact ⟨hlo, hhi⟩
        · have : 9 ≤ d := by omega
          nlinarith
      · have : d ≤ -9 := by omega
        nlinarith
    have hp_le : p.2 ≤ p.1 := hle p (List.mem_cons_self)
    have hlow : (p.1 - 8) / 2 ≤ p.2 := by
      have h1 : p.1 - 8 ≤ 2 * p.2 := by omega
      calc (p.1 - 8) / 2 ≤ (2 * p.2) / 2 := Nat.div_le_div_right h1
        _ = p.2 := by omega
    have hhigh : p.2 ≤ min p.1 ((p.1 + 8) / 2) := by
      refine le_min hp_le ?_
      have h2 : 2 * p.2 ≤ p.1 + 8 := by omega
      calc p.2 = (2 * p.2) / 2 := by omega
        _ ≤ (p.1 + 8) / 2 := Nat.div_le_div_right h2
    have hmem_range : p.2 ∈ List.range' ((p.1 - 8) / 2)
        (min p.1 ((p.1 + 8) / 2) + 1 - (p.1 - 8) / 2) := by
      rw [mem_range'_one]
      have hle' : (p.1 - 8) / 2 ≤ min p.1 ((p.1 + 8) / 2) := hlow.trans hhigh
      omega
    have htail_rem : remSq - d * d ≤ 80 := by
      have : 0 ≤ d * d := mul_self_nonneg d
      linarith
    have htail := ih (remSum - d) (remSq - d * d) htail_rem
      (fun q hq ↦ hle q (List.mem_cons_of_mem p hq))
      (by dsimp [d]; linarith)
      (by dsimp [d]; linarith [show d * d = d ^ 2 from (sq d).symm])
    simp only [List.map_cons, checkNoDiophantine, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨p.2, hmem_range, hdd_le, htail⟩

private lemma no_diophantine_of_checkNoDiophantine {K : List ℕ} {l : ℕ}
    (hl80 : l ≤ 80) (hKsum : K.sum = 2 * l) (hKsq : (K.map (· ^ 2)).sum = l * (2 * l + 1))
    (hchk : checkNoDiophantine 0 l K.reverse = false) :
    ∀ {t : ℕ} {k : Fin t → ℕ}, (List.ofFn k : Multiset ℕ) = (K : Multiset ℕ) →
      ¬ ∃ s : Fin t → ℕ, (∀ i, s i ≤ k i) ∧ (∑ i, s i) = l ∧
        (∑ i, 2 * s i * (k i - s i)) = l ^ 2 := by
  intro t k hk ⟨s, hs_le, hs_sum, hs_quad⟩
  have hperm : List.Perm (List.ofFn k) K.reverse :=
    (Multiset.coe_eq_coe.mp hk).trans K.reverse_perm.symm
  let P : List (ℕ × ℕ) := List.ofFn fun i ↦ (k i, s i)
  have hPfst : P.map Prod.fst = List.ofFn k := by simp [P, List.map_ofFn, Function.comp_def]
  obtain ⟨Q, hPQ, hQfst⟩ := exists_perm_pairs_of_perm_fst hperm P hPfst
  have hQle : ∀ p ∈ Q, p.2 ≤ p.1 := by
    intro p hp
    have hpP : p ∈ P := hPQ.symm.subset hp
    simp only [P, List.mem_ofFn] at hpP
    rcases hpP with ⟨i, rfl⟩
    exact hs_le i
  have hQ_dsum : (Q.map fun p : ℕ × ℕ ↦ 2 * (p.2 : ℤ) - p.1).sum = 0 := by
    rw [(hPQ.map _).symm.sum_eq]
    simp only [P, List.map_ofFn, Function.comp_def]
    have hsum_k : (∑ i, (k i : ℤ)) = 2 * (l : ℤ) := by
      have hk_sum : (List.ofFn k).sum = K.sum := (Multiset.coe_eq_coe.mp hk).sum_eq
      rw [list_sum_fin_eq, hKsum] at hk_sum
      exact_mod_cast hk_sum
    have hsum_s : (∑ i, (s i : ℤ)) = l := by exact_mod_cast hs_sum
    have hsum_d : ((List.ofFn fun i ↦ 2 * (s i : ℤ) - k i).sum) =
        ∑ i, (2 * (s i : ℤ) - k i) := by
      rw [← Multiset.sum_coe, list_ofFn_eq_map_univ_aux]; rfl
    rw [hsum_d, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_s, hsum_k, sub_self]
  have hQ_dsq : (Q.map fun p : ℕ × ℕ ↦ (2 * (p.2 : ℤ) - p.1) ^ 2).sum = (l : ℤ) := by
    rw [(hPQ.map _).symm.sum_eq]
    simp only [P, List.map_ofFn, Function.comp_def]
    have hsum_dsq : (List.ofFn fun i ↦ (2 * (s i : ℤ) - k i) ^ 2).sum =
        ∑ i, (2 * (s i : ℤ) - k i) ^ 2 := by
      rw [← Multiset.sum_coe, list_ofFn_eq_map_univ_aux]; rfl
    have hsq_k : (∑ i, (k i : ℤ) ^ 2) = (l : ℤ) * (2 * l + 1) := by
      have hk_sq : ((List.ofFn k).map (· ^ 2)).sum = (K.map (· ^ 2)).sum :=
        ((Multiset.coe_eq_coe.mp hk).map (· ^ 2)).sum_eq
      rw [List.map_ofFn, Function.comp_def] at hk_sq
      have hfin : (List.ofFn fun i ↦ k i ^ 2).sum = ∑ i, k i ^ 2 := list_sum_fin_eq _
      rw [hfin, hKsq] at hk_sq
      exact_mod_cast hk_sq
    have hquad_Z : (∑ i, (2 * (s i : ℤ) * ((k i : ℤ) - s i))) = (l : ℤ) ^ 2 := by
      have hcast := congrArg (Nat.cast (R := ℤ)) hs_quad
      push_cast at hcast
      rw [← hcast]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_sub (hs_le i)]
    have hid : ∑ i, (2 * (s i : ℤ) - k i) ^ 2 =
        (∑ i, (k i : ℤ) ^ 2) - 2 * ∑ i, 2 * (s i : ℤ) * ((k i : ℤ) - s i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum_dsq, hid, hsq_k, hquad_Z]
    ring
  have htrue := checkNoDiophantine_false_of_sol Q 0 (l : ℤ) (by exact_mod_cast hl80)
    hQle hQ_dsum hQ_dsq
  rw [hQfst, hchk] at htrue
  cases htrue

/-- The seven admissible parameter pairs `(K, l)` ruled out by the index-2 subgroup
obstruction. -/
def excludedIndexTwoTable : List (List ℕ × ℕ) :=
  [ ([50, 20, 5, 1], 38),
    ([52, 23, 2, 1, 1, 1], 40),
    ([73, 38, 3, 2], 58),
    ([77, 28, 8, 3], 58),
    ([79, 31, 7, 3], 60),
    ([81, 21, 16, 1, 1], 60),
    ([104, 35, 14, 3], 78) ]

/-- Definitional unfolding of `excludedIndexTwoTable`. -/
lemma excludedIndexTwoTable_def : excludedIndexTwoTable =
    [ ([50, 20, 5, 1], 38),
      ([52, 23, 2, 1, 1, 1], 40),
      ([73, 38, 3, 2], 58),
      ([77, 28, 8, 3], 58),
      ([79, 31, 7, 3], 60),
      ([81, 21, 16, 1, 1], 60),
      ([104, 35, 14, 3], 78) ] := rfl

/-- All seven entries of `excludedIndexTwoTable` satisfy `IsAdmissibleHPDFParams`. -/
theorem excludedIndexTwoTable_admissible :
    ∀ row ∈ excludedIndexTwoTable,
      IsAdmissibleHPDFParams (2 * row.2) (row.1 : Multiset ℕ) row.2 := by
  intro row hrow
  have hdec : ∀ r ∈ excludedIndexTwoTable, r.1.sum = 2 * r.2 ∧
      (r.1.map (· ^ 2)).sum = r.2 * (2 * r.2 + 1) ∧ r.2 % 2 = 0 ∧ ∀ k ∈ r.1, 0 < k := by decide
  obtain ⟨hs, hsq, he, hpos⟩ := hdec row hrow
  exact ⟨rfl, hs, hsq, Nat.even_iff.mpr he, fun k hk ↦ hpos k hk⟩

/-- None of the seven entries of `excludedIndexTwoTable` admits a solution to the index-2
Diophantine system. -/
theorem excludedIndexTwoTable_no_solution :
    ∀ row ∈ excludedIndexTwoTable,
      ∀ {t : ℕ} {k : Fin t → ℕ}, (List.ofFn k : Multiset ℕ) = (row.1 : Multiset ℕ) →
        ¬ ∃ s : Fin t → ℕ, (∀ i, s i ≤ k i) ∧ (∑ i, s i) = row.2 ∧
          (∑ i, 2 * s i * (k i - s i)) = row.2 ^ 2 := by
  intro row hrow
  have hdec : ∀ r ∈ excludedIndexTwoTable, r.2 ≤ 80 ∧ r.1.sum = 2 * r.2 ∧
      (r.1.map (· ^ 2)).sum = r.2 * (2 * r.2 + 1) ∧
      checkNoDiophantine 0 r.2 r.1.reverse = false := by decide
  obtain ⟨hl80, hsum, hsq, hchk⟩ := hdec row hrow
  intro t k hk
  exact no_diophantine_of_checkNoDiophantine hl80 hsum hsq hchk hk

/-- None of the seven multisets in `excludedIndexTwoTable` can be the block-size multiset of a
multiplicative HPDF in a finite group possessing a subgroup of index `2`. -/
theorem excludedIndexTwoTable_not_isMulHPDF_of_exists_index_two
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] (hH : ∃ H : Subgroup G, H.index = 2)
    {row : List ℕ × ℕ} (hrow : row ∈ excludedIndexTwoTable)
    {t : ℕ} {k : Fin t → ℕ} {B : Fin t → Finset G} (hk : (List.ofFn k : Multiset ℕ) = row.1) :
    ¬ IsMulHPDF k row.2 B := fun hB ↦
  excludedIndexTwoTable_no_solution row hrow hk (hB.exists_index_two_diophantine_solution hH)

/-- None of the seven multisets in `excludedIndexTwoTable` can be the block-size multiset of an
additive HPDF in a finite additive group possessing a subgroup of index `2`. -/
theorem excludedIndexTwoTable_not_isHPDF_of_exists_index_two
    {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (hH : ∃ H : AddSubgroup G, H.index = 2)
    {row : List ℕ × ℕ} (hrow : row ∈ excludedIndexTwoTable)
    {t : ℕ} {k : Fin t → ℕ} {B : Fin t → Finset G} (hk : (List.ofFn k : Multiset ℕ) = row.1) :
    ¬ IsHPDF k row.2 B := fun hB ↦
  excludedIndexTwoTable_no_solution row hrow hk (hB.exists_index_two_diophantine_solution hH)

/-- Partition form: none of the seven multisets in `excludedIndexTwoTable` can arise as an
`IsMulHPDFOfSizes` in a group possessing an index-2 subgroup. -/
theorem excludedIndexTwoTable_not_isMulHPDFOfSizes_of_exists_index_two
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] (hH : ∃ H : Subgroup G, H.index = 2)
    {row : List ℕ × ℕ} (hrow : row ∈ excludedIndexTwoTable)
    {P : Finpartition (Finset.univ : Finset G)} :
    ¬ IsMulHPDFOfSizes (row.1 : Multiset ℕ) row.2 P := fun hP ↦ by
  obtain ⟨t, k, B, hk, hB⟩ := hP.exists_isMulHPDF
  exact excludedIndexTwoTable_not_isMulHPDF_of_exists_index_two hH hrow hk hB

/-- Partition form: none of the seven multisets in `excludedIndexTwoTable` can arise as an
`IsHPDFOfSizes` in an additive group possessing an index-2 subgroup. -/
theorem excludedIndexTwoTable_not_isHPDFOfSizes_of_exists_index_two
    {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (hH : ∃ H : AddSubgroup G, H.index = 2)
    {row : List ℕ × ℕ} (hrow : row ∈ excludedIndexTwoTable)
    {P : Finpartition (Finset.univ : Finset G)} :
    ¬ IsHPDFOfSizes (row.1 : Multiset ℕ) row.2 P := fun hP ↦ by
  obtain ⟨t, k, B, hk, hB⟩ := hP.exists_isHPDF
  exact excludedIndexTwoTable_not_isHPDF_of_exists_index_two hH hrow hk hB

/-- Every finite group of order `4 * p` with `p` prime and `5 ≤ p` possesses a subgroup of
index `2`. -/
theorem exists_subgroup_index_two_of_card_eq_four_mul_prime {G : Type*} [Group G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hcard : Fintype.card G = 4 * p) :
    ∃ H : Subgroup G, H.index = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  have hP_card : Nat.card P = p := by
    have hndvd : ¬ p ∣ 4 := fun h ↦ by
      have := Nat.le_of_dvd (by decide) h
      omega
    have hG : Nat.card G = 4 * p := by rw [Nat.card_eq_fintype_card, hcard]
    rw [P.card_eq_multiplicity, hG, Nat.factorization_mul (by decide) hp.ne_zero,
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hndvd,
      hp.factorization_self, zero_add, pow_one]
  have hP_idx : P.index = 4 := by
    have hmul := Subgroup.card_mul_index P.toSubgroup
    rw [hP_card, Nat.card_eq_fintype_card, hcard] at hmul
    have hp_pos : 0 < p := hp.pos
    nlinarith
  have hSyl_dvd : Nat.card (Sylow p G) ∣ 4 := hP_idx ▸ P.card_dvd_index
  have hSyl_mod : Nat.card (Sylow p G) ≡ 1 [MOD p] := card_sylow_modEq_one p G
  have hSyl_card : Nat.card (Sylow p G) = 1 := by
    have hle : Nat.card (Sylow p G) ≤ 4 := Nat.le_of_dvd (by decide) hSyl_dvd
    have hlt : Nat.card (Sylow p G) < p := lt_of_le_of_lt hle (by omega)
    have hmod : Nat.card (Sylow p G) % p = 1 % p := hSyl_mod
    rwa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at hmod
  have hsub : Subsingleton (Sylow p G) := Nat.card_eq_one_iff_unique.mp hSyl_card |>.1
  have hnorm : P.Normal := Sylow.normal_of_subsingleton P
  let Q := G ⧸ (P : Subgroup G)
  have hQ_card : Nat.card Q = 4 := by rw [← Subgroup.index_eq_card, hP_idx]
  have hQ_fin : Finite Q := Nat.finite_of_card_ne_zero (by rw [hQ_card]; decide)
  have hQ_ft : Fintype Q := Fintype.ofFinite Q
  have hQ_ftcard : Fintype.card Q = 4 := by rw [← Nat.card_eq_fintype_card, hQ_card]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := Q) 2 (by rw [hQ_ftcard]; decide)
  let K : Subgroup Q := Subgroup.zpowers x
  have hK_idx : K.index = 2 := by
    have hmul := Subgroup.card_mul_index K
    rw [Nat.card_zpowers, hx, hQ_card] at hmul
    omega
  refine ⟨K.comap (QuotientGroup.mk' (P : Subgroup G)), ?_⟩
  rw [Subgroup.index_comap_of_surjective K (QuotientGroup.mk'_surjective _), hK_idx]

/-- Additive version: every finite additive group of order `4 * p` with `p` prime and `5 ≤ p`
possesses an additive subgroup of index `2`. -/
theorem exists_addSubgroup_index_two_of_card_eq_four_mul_prime {G : Type*} [AddGroup G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hcard : Fintype.card G = 4 * p) :
    ∃ H : AddSubgroup G, H.index = 2 := by
  have hMcard : Fintype.card (Multiplicative G) = 4 * p :=
    (Fintype.card_congr Multiplicative.ofAdd).symm.trans hcard
  obtain ⟨H, hH⟩ := exists_subgroup_index_two_of_card_eq_four_mul_prime hp hp5 hMcard
  exact ⟨Subgroup.toAddSubgroup' H, by
    rw [← AddSubgroup.index_toSubgroup (Subgroup.toAddSubgroup' H)]
    exact hH⟩

private lemma not_isMulHPDF_of_card_four_mul_prime {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {row : List ℕ × ℕ} (hrow : row ∈ excludedIndexTwoTable) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hord : 2 * row.2 = 4 * p) {t : ℕ} {k : Fin t → ℕ} {B : Fin t → Finset G}
    (hk : (List.ofFn k : Multiset ℕ) = row.1) : ¬ IsMulHPDF k row.2 B := fun hB ↦ by
  have hcard : Fintype.card G = 4 * p := hB.2.trans hord
  exact excludedIndexTwoTable_not_isMulHPDF_of_exists_index_two
    (exists_subgroup_index_two_of_card_eq_four_mul_prime hp hp5 hcard) hrow hk hB

/-- None of `[50, 20, 5, 1]`, `[73, 38, 3, 2]`, or `[77, 28, 8, 3]` can occur as the block-size
multiset of a multiplicative HPDF in any finite group. -/
theorem not_isMulHPDF_seventySix_or_hundredSixteen {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {t : ℕ} {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G}
    (hmem : ((List.ofFn k : Multiset ℕ), l) ∈
      [((({50, 20, 5, 1} : Multiset ℕ), 38) : Multiset ℕ × ℕ),
        (({73, 38, 3, 2} : Multiset ℕ), 58),
        (({77, 28, 8, 3} : Multiset ℕ), 58)]) :
    ¬ IsMulHPDF k l B := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩
  · exact not_isMulHPDF_of_card_four_mul_prime (row := ([50, 20, 5, 1], 38))
      (by simp [excludedIndexTwoTable]) (by decide : Nat.Prime 19) (by decide) rfl hk
  · exact not_isMulHPDF_of_card_four_mul_prime (row := ([73, 38, 3, 2], 58))
      (by simp [excludedIndexTwoTable]) (by decide : Nat.Prime 29) (by decide) rfl hk
  · exact not_isMulHPDF_of_card_four_mul_prime (row := ([77, 28, 8, 3], 58))
      (by simp [excludedIndexTwoTable]) (by decide : Nat.Prime 29) (by decide) rfl hk

/-- None of `[50, 20, 5, 1]`, `[73, 38, 3, 2]`, or `[77, 28, 8, 3]` can occur as the block-size
multiset of an additive HPDF in any finite additive group. -/
theorem not_isHPDF_seventySix_or_hundredSixteen {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {t : ℕ} {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G}
    (hmem : ((List.ofFn k : Multiset ℕ), l) ∈
      [((({50, 20, 5, 1} : Multiset ℕ), 38) : Multiset ℕ × ℕ),
        (({73, 38, 3, 2} : Multiset ℕ), 58),
        (({77, 28, 8, 3} : Multiset ℕ), 58)]) :
    ¬ IsHPDF k l B := fun hB ↦
  not_isMulHPDF_seventySix_or_hundredSixteen hmem (isMulHPDF_map_ofAdd_iff.mpr hB)

/-- Partition form: none of `[50, 20, 5, 1]`, `[73, 38, 3, 2]`, or `[77, 28, 8, 3]` can occur as
an `IsMulHPDFOfSizes` in any finite group. -/
theorem not_isMulHPDFOfSizes_seventySix_or_hundredSixteen {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hmem : (K, l) ∈
      [((({50, 20, 5, 1} : Multiset ℕ), 38) : Multiset ℕ × ℕ),
        (({73, 38, 3, 2} : Multiset ℕ), 58),
        (({77, 28, 8, 3} : Multiset ℕ), 58)]) :
    ¬ IsMulHPDFOfSizes K l P := fun hP ↦ by
  obtain ⟨t, k, B, hk, hB⟩ := hP.exists_isMulHPDF
  exact not_isMulHPDF_seventySix_or_hundredSixteen (hk.symm ▸ hmem) hB

/-- Partition form: none of `[50, 20, 5, 1]`, `[73, 38, 3, 2]`, or `[77, 28, 8, 3]` can occur as
an `IsHPDFOfSizes` in any finite additive group. -/
theorem not_isHPDFOfSizes_seventySix_or_hundredSixteen {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hmem : (K, l) ∈
      [((({50, 20, 5, 1} : Multiset ℕ), 38) : Multiset ℕ × ℕ),
        (({73, 38, 3, 2} : Multiset ℕ), 58),
        (({77, 28, 8, 3} : Multiset ℕ), 58)]) :
    ¬ IsHPDFOfSizes K l P := fun hP ↦ by
  obtain ⟨t, k, B, hk, hB⟩ := hP.exists_isHPDF
  exact not_isHPDF_seventySix_or_hundredSixteen (hk.symm ▸ hmem) hB

/-- Every finite commutative group of even order possesses a subgroup of index `2`. -/
theorem exists_subgroup_index_two_of_even_commGroup {G : Type*} [CommGroup G] [Fintype G]
    (heven : Even (Fintype.card G)) : ∃ H : Subgroup G, H.index = 2 := by
  suffices h : ∀ (n : ℕ) {G : Type _} [CommGroup G] [Fintype G],
      Fintype.card G = n → 2 ∣ n → ∃ H : Subgroup G, H.index = 2 from
    h (Fintype.card G) rfl (even_iff_two_dvd.mp heven)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hcard h2
    rcases eq_or_ne n 2 with rfl | hn2
    · exact ⟨⊥, by rw [Subgroup.index_bot, Nat.card_eq_fintype_card, hcard]⟩
    · have hpos : 0 < n := hcard ▸ Fintype.card_pos
      obtain ⟨m, rfl⟩ := h2
      have hm2 : 2 ≤ m := by omega
      let p := if 2 ∣ m then 2 else m.minFac
      have hp_prime : p.Prime := by
        dsimp [p]; split_ifs with h
        · exact Nat.prime_two
        · exact Nat.minFac_prime (by omega)
      have hp_dvd_m : p ∣ m := by
        dsimp [p]; split_ifs with h
        · exact h
        · exact Nat.minFac_dvd m
      have : Fact p.Prime := ⟨hp_prime⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p (hcard ▸ dvd_mul_of_dvd_right hp_dvd_m 2)
      let K : Subgroup G := Subgroup.zpowers x
      have hK_card : Fintype.card K = p := by rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hx]
      let Q := G ⧸ K
      have : Fintype Q := Fintype.ofFinite Q
      have hmul : Fintype.card K * Fintype.card Q = 2 * m := by
        have hkm := Subgroup.card_mul_index K
        rw [Subgroup.index_eq_card] at hkm
        simp_rw [Nat.card_eq_fintype_card] at hkm
        rwa [hcard] at hkm
      obtain ⟨r, hr⟩ := hp_dvd_m
      have hp_pos : 0 < p := hp_prime.pos
      have hQ_card : Fintype.card Q = 2 * r := by rw [hK_card, hr] at hmul; nlinarith
      have hQ_lt : Fintype.card Q < 2 * m := by
        have hp1 : 1 < p := hp_prime.one_lt
        have hposQ : 0 < Fintype.card Q := Fintype.card_pos
        rw [hK_card] at hmul; nlinarith
      obtain ⟨H', hH'⟩ := ih (Fintype.card Q) hQ_lt rfl ⟨r, hQ_card⟩
      exact ⟨H'.comap (QuotientGroup.mk' K), by
        rw [Subgroup.index_comap_of_surjective H' (QuotientGroup.mk'_surjective K), hH']⟩

/-- Additive version: every finite additive commutative group of even order possesses an additive
subgroup of index `2`. -/
theorem exists_addSubgroup_index_two_of_even_addCommGroup {G : Type*} [AddCommGroup G] [Fintype G]
    (heven : Even (Fintype.card G)) : ∃ H : AddSubgroup G, H.index = 2 := by
  have hM : Even (Fintype.card (Multiplicative G)) := by
    rwa [Fintype.card_congr Multiplicative.toAdd]
  obtain ⟨H, hH⟩ := exists_subgroup_index_two_of_even_commGroup hM
  exact ⟨Subgroup.toAddSubgroup' H, by
    rw [← AddSubgroup.index_toSubgroup (Subgroup.toAddSubgroup' H)]
    exact hH⟩

/-- None of the seven multisets in `excludedIndexTwoTable` can occur as the block-size multiset
of a multiplicative HPDF in any finite commutative group. -/
theorem excludedIndexTwoTable_not_isMulHPDF_of_commGroup {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {row : List ℕ × ℕ} (hrow : row ∈ excludedIndexTwoTable)
    {t : ℕ} {k : Fin t → ℕ} {B : Fin t → Finset G} (hk : (List.ofFn k : Multiset ℕ) = row.1) :
    ¬ IsMulHPDF k row.2 B := fun hB ↦
  excludedIndexTwoTable_not_isMulHPDF_of_exists_index_two
    (exists_subgroup_index_two_of_even_commGroup ⟨row.2, by rw [hB.2, two_mul]⟩) hrow hk hB

/-- None of the seven multisets in `excludedIndexTwoTable` can occur as the block-size multiset
of an additive HPDF in any finite additive commutative group. -/
theorem excludedIndexTwoTable_not_isHPDF_of_addCommGroup {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {row : List ℕ × ℕ} (hrow : row ∈ excludedIndexTwoTable)
    {t : ℕ} {k : Fin t → ℕ} {B : Fin t → Finset G} (hk : (List.ofFn k : Multiset ℕ) = row.1) :
    ¬ IsHPDF k row.2 B := fun hB ↦
  excludedIndexTwoTable_not_isHPDF_of_exists_index_two
    (exists_addSubgroup_index_two_of_even_addCommGroup ⟨row.2, by rw [hB.2, two_mul]⟩) hrow hk hB

private lemma mul_mem_of_pow_odd_eq_one {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.index = 2) {g : G} {m : ℕ} (hg : g ^ (2 * m + 1) = 1) : g ∈ H := by
  have hsq : ∀ x : G, x ^ 2 ∈ H := fun x ↦ by rw [sq, Subgroup.mul_mem_iff_of_index_two hH]
  have hpow : g = (g ^ (m + 1)) ^ 2 := by
    rw [← pow_mul, show (m + 1) * 2 = 1 + (2 * m + 1) by omega, pow_add, pow_one, hg, mul_one]
  exact hpow ▸ hsq _

private lemma conj_mem_of_index_two {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.index = 2) {x n : G} (hn : n ∈ H) : x * n * x⁻¹ ∈ H := by
  have hxinv : x⁻¹ ∈ H ↔ x ∈ H := Subgroup.inv_mem_iff H
  have h1 : x * n ∈ H ↔ (x ∈ H ↔ n ∈ H) := Subgroup.mul_mem_iff_of_index_two hH
  have h2 : (x * n) * x⁻¹ ∈ H ↔ (x * n ∈ H ↔ x⁻¹ ∈ H) := Subgroup.mul_mem_iff_of_index_two hH
  tauto

private def shift80Fun (v : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  ![v 3, v 0 + v 3, v 1 + v 3, v 2 + v 3]

private lemma shift80Fun_add (v w : Fin 4 → ZMod 2) :
    shift80Fun (v + w) = shift80Fun v + shift80Fun w := by
  ext i; fin_cases i <;> simp [shift80Fun, add_comm, add_left_comm, add_assoc]

private lemma shift80Fun_pow5 (v : Fin 4 → ZMod 2) : (shift80Fun^[5]) v = v := by
  revert v; decide

/-- Order-5 automorphism of `Multiplicative (Fin 4 → ZMod 2)` induced by the companion matrix of
$x^4 + x^3 + x^2 + x + 1$ over $\mathbb{F}_2$. -/
def shift80MulAut : MulAut (Multiplicative (Fin 4 → ZMod 2)) where
  toFun x :=
    let v := Multiplicative.toAdd x
    Multiplicative.ofAdd ![v 3, v 0 + v 3, v 1 + v 3, v 2 + v 3]
  invFun x :=
    Multiplicative.ofAdd
      ((fun v : Fin 4 → ZMod 2 ↦ ![v 3, v 0 + v 3, v 1 + v 3, v 2 + v 3])^[4]
        (Multiplicative.toAdd x))
  left_inv x := Multiplicative.toAdd.injective (by
    change (shift80Fun^[4] (shift80Fun (Multiplicative.toAdd x))) = Multiplicative.toAdd x
    simpa [Function.iterate_succ_apply'] using shift80Fun_pow5 (Multiplicative.toAdd x))
  right_inv x := Multiplicative.toAdd.injective (by
    change shift80Fun ((shift80Fun^[4]) (Multiplicative.toAdd x)) = Multiplicative.toAdd x
    simpa [Function.iterate_succ_apply] using shift80Fun_pow5 (Multiplicative.toAdd x))
  map_mul' x y := by
    change Multiplicative.ofAdd (shift80Fun (Multiplicative.toAdd (x * y))) =
      Multiplicative.ofAdd (shift80Fun (Multiplicative.toAdd x)) *
        Multiplicative.ofAdd (shift80Fun (Multiplicative.toAdd y))
    simp only [toAdd_mul, shift80Fun_add, ofAdd_add]

/-- Coordinate evaluation of `shift80MulAut`. -/
@[simp] theorem shift80MulAut_apply (x : Multiplicative (Fin 4 → ZMod 2)) :
    Multiplicative.toAdd (shift80MulAut x) =
      ![Multiplicative.toAdd x 3,
        Multiplicative.toAdd x 0 + Multiplicative.toAdd x 3,
        Multiplicative.toAdd x 1 + Multiplicative.toAdd x 3,
        Multiplicative.toAdd x 2 + Multiplicative.toAdd x 3] := rfl

private lemma shift80MulAut_eq_ofAdd (x : Multiplicative (Fin 4 → ZMod 2)) :
    shift80MulAut x = Multiplicative.ofAdd (shift80Fun (Multiplicative.toAdd x)) := rfl

private lemma shift80MulAut_pow5 : shift80MulAut ^ 5 = 1 := by
  ext x i
  change ((shift80Fun^[5]) (Multiplicative.toAdd x)) i = (Multiplicative.toAdd x) i
  rw [shift80Fun_pow5]

/-- Action of `Multiplicative (ZMod 5)` on `Multiplicative (Fin 4 → ZMod 2)` via powers of
`shift80MulAut`. -/
def act80 : Multiplicative (ZMod 5) →* MulAut (Multiplicative (Fin 4 → ZMod 2)) where
  toFun k := shift80MulAut ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' k₁ k₂ := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    have hdiv := Nat.div_add_mod ((Multiplicative.toAdd k₁).val + (Multiplicative.toAdd k₂).val) 5
    calc shift80MulAut ^ (((Multiplicative.toAdd k₁).val + (Multiplicative.toAdd k₂).val) % 5)
        = (shift80MulAut ^ 5) ^
            (((Multiplicative.toAdd k₁).val + (Multiplicative.toAdd k₂).val) / 5) *
            shift80MulAut ^
              (((Multiplicative.toAdd k₁).val + (Multiplicative.toAdd k₂).val) % 5) := by
          rw [shift80MulAut_pow5, one_pow, one_mul]
      _ = shift80MulAut ^ ((Multiplicative.toAdd k₁).val + (Multiplicative.toAdd k₂).val) := by
          rw [← pow_mul, ← pow_add, hdiv]

/-- Definitional unfolding of `act80`. -/
lemma act80_def (k : Multiplicative (ZMod 5)) :
    act80 k = shift80MulAut ^ (Multiplicative.toAdd k).val := rfl

/-- Explicit group of order `80`, realized as $\mathbb{F}_2^4 \rtimes \mathbb{Z}_5$. -/
abbrev GroupOrder80 : Type :=
  Multiplicative (Fin 4 → ZMod 2) ⋊[act80] Multiplicative (ZMod 5)

/-- `GroupOrder80` has cardinality `80`. -/
theorem fintypeCard_groupOrder80 : Fintype.card GroupOrder80 = 80 := by
  rw [SemidirectProduct.card_fintype, Fintype.card_congr Multiplicative.toAdd, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  norm_num

private lemma semidirect_comm_inl {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    (n : N) (k : G) :
    SemidirectProduct.inl (φ := φ) n * SemidirectProduct.inr k *
      (SemidirectProduct.inl n)⁻¹ * (SemidirectProduct.inr k)⁻¹ =
      SemidirectProduct.inl (n * (φ k n)⁻¹) := by
  ext <;> simp

/-- `GroupOrder80` has no subgroup of index `2`. -/
theorem groupOrder80_not_exists_index_two : ¬ ∃ H : Subgroup GroupOrder80, H.index = 2 := by
  rintro ⟨H, hH⟩
  have hinr : ∀ k : Multiplicative (ZMod 5), SemidirectProduct.inr k ∈ H := fun k ↦ by
    apply mul_mem_of_pow_odd_eq_one hH (m := 2)
    have hk5 : k ^ 5 = 1 := by
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd (k ^ 5) = 0
      rw [toAdd_pow, nsmul_eq_mul, show ((5 : ℕ) : ZMod 5) = 0 by decide, zero_mul]
    rw [← map_pow, hk5, map_one]
  have hsurj : ∀ y : Fin 4 → ZMod 2, ∃ x : Fin 4 → ZMod 2, x - shift80Fun x = y :=
    fun y ↦ ⟨![y 1 + y 2 + y 3, y 0 + y 1, y 3, y 0 + y 1 + y 2 + y 3], by revert y; decide⟩
  have hinl : ∀ n : Multiplicative (Fin 4 → ZMod 2), SemidirectProduct.inl n ∈ H := fun n ↦ by
    obtain ⟨x, hx⟩ := hsurj (Multiplicative.toAdd n)
    let k1 : Multiplicative (ZMod 5) := Multiplicative.ofAdd 1
    let nx : Multiplicative (Fin 4 → ZMod 2) := Multiplicative.ofAdd x
    have hcomm : SemidirectProduct.inl nx * SemidirectProduct.inr k1 *
        (SemidirectProduct.inl nx)⁻¹ * (SemidirectProduct.inr k1)⁻¹ ∈ H :=
      H.mul_mem (conj_mem_of_index_two hH (hinr k1)) (H.inv_mem (hinr k1))
    rw [semidirect_comm_inl] at hcomm
    have hact : act80 k1 nx = Multiplicative.ofAdd (shift80Fun x) := by
      have h1 : (1 : ZMod 5).val = 1 := by decide
      rw [act80_def, toAdd_ofAdd, h1, pow_one, shift80MulAut_eq_ofAdd]; rfl
    have hnx : nx * (act80 k1 nx)⁻¹ = n := by
      rw [hact]; apply Multiplicative.toAdd.injective
      simp [nx, ← sub_eq_add_neg, hx]
    rwa [hnx] at hcomm
  have htop : H = ⊤ := eq_top_iff.mpr fun g _ ↦ by
    rw [← SemidirectProduct.inl_left_mul_inr_right g]
    exact H.mul_mem (hinl g.left) (hinr g.right)
  have hidx : H.index = 1 := Subgroup.index_eq_one.mpr htop
  omega

private lemma zmod5_mul_cube_of_ne_zero (x : ZMod 5) (hx : x ≠ 0) : x * x ^ 3 = 1 := by
  revert x hx; decide

private def sl25Equiv :
    ({a : ZMod 5 // a ≠ 0} × ZMod 5) ⊕ ({c : ZMod 5 // c ≠ 0} × ZMod 5 × ZMod 5) ≃
      Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) where
  toFun
    | Sum.inl (a, b) =>
      ⟨Matrix.of fun i j ↦ match i, j with
          | 0, 0 => a.1 | 0, 1 => b | 1, 0 => 0 | 1, 1 => a.1 ^ 3,
        by rw [Matrix.det_fin_two]; simp [zmod5_mul_cube_of_ne_zero a.1 a.2]⟩
    | Sum.inr (c, a, d) =>
      ⟨Matrix.of fun i j ↦ match i, j with
          | 0, 0 => a | 0, 1 => (a * d - 1) * c.1 ^ 3 | 1, 0 => c.1 | 1, 1 => d,
        by
          rw [Matrix.det_fin_two]; simp only [Matrix.of_apply]
          calc a * d - (a * d - 1) * c.1 ^ 3 * c.1
              = a * d - (a * d - 1) * (c.1 * c.1 ^ 3) := by ring
            _ = 1 := by rw [zmod5_mul_cube_of_ne_zero c.1 c.2]; ring⟩
  invFun A :=
    if hc : A 1 0 = 0 then
      have ha : A 0 0 ≠ 0 := fun h0 ↦ by
        have hdet := A.2
        rw [Matrix.det_fin_two, hc, h0] at hdet
        simp only [zero_mul, mul_zero, sub_self] at hdet
        exact (by decide : (0 : ZMod 5) ≠ 1) hdet
      Sum.inl (⟨A 0 0, ha⟩, A 0 1)
    else Sum.inr (⟨A 1 0, hc⟩, A 0 0, A 1 1)
  left_inv x := by
    rcases x with ⟨a, b⟩ | ⟨c, a, d⟩
    · simp [Matrix.of_apply]
    · simp [Matrix.of_apply, c.2]
  right_inv A := by
    have hdet := A.2
    rw [Matrix.det_fin_two] at hdet
    by_cases hc : A 1 0 = 0
    · simp only [hc, ↓reduceDIte]
      have ha : A 0 0 ≠ 0 := fun h0 ↦ by
        rw [hc, h0] at hdet; simp only [zero_mul, mul_zero, sub_self] at hdet
        exact (by decide : (0 : ZMod 5) ≠ 1) hdet
      have had : A 0 0 * A 1 1 = 1 := by simpa [hc] using hdet
      have hd : (A 0 0) ^ 3 = A 1 1 := by
        calc (A 0 0) ^ 3 = (A 0 0 * A 1 1) * (A 0 0) ^ 3 := by rw [had, one_mul]
          _ = A 1 1 * (A 0 0 * (A 0 0) ^ 3) := by ring
          _ = A 1 1 := by rw [zmod5_mul_cube_of_ne_zero (A 0 0) ha, mul_one]
      ext i j; fin_cases i <;> fin_cases j
      · rfl
      · rfl
      · exact hc.symm
      · exact hd
    · simp only [hc, ↓reduceDIte]
      ext i j; fin_cases i <;> fin_cases j
      · rfl
      · change (A 0 0 * A 1 1 - 1) * (A 1 0) ^ 3 = A 0 1
        have hbc : A 0 1 * A 1 0 = A 0 0 * A 1 1 - 1 := by
          calc A 0 1 * A 1 0 = A 0 0 * A 1 1 - (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by ring
            _ = A 0 0 * A 1 1 - 1 := by rw [hdet]
        calc (A 0 0 * A 1 1 - 1) * (A 1 0) ^ 3
            = A 0 1 * (A 1 0 * (A 1 0) ^ 3) := by rw [← hbc]; ring
          _ = A 0 1 := by rw [zmod5_mul_cube_of_ne_zero (A 1 0) hc, mul_one]
      · rfl
      · rfl

/-- $SL(2, 5)$ has cardinality `120`. -/
theorem fintypeCard_sl25 :
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 := by
  rw [← Fintype.card_congr sl25Equiv]; decide

private def shearUpper (t : ZMod 5) : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) :=
  ⟨Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => t | 1, 0 => 0 | 1, 1 => 1,
    by rw [Matrix.det_fin_two]; simp⟩

private def shearLower (t : ZMod 5) : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) :=
  ⟨Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => t | 1, 1 => 1,
    by rw [Matrix.det_fin_two]; simp⟩

private lemma sl25_mul_entry (X Y : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) (i j : Fin 2) :
    (X * Y).1 i j = X.1 i 0 * Y.1 0 j + X.1 i 1 * Y.1 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma shearUpper_entry (t : ZMod 5) :
    (shearUpper t).1 0 0 = 1 ∧ (shearUpper t).1 0 1 = t ∧
    (shearUpper t).1 1 0 = 0 ∧ (shearUpper t).1 1 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩

private lemma shearLower_entry (t : ZMod 5) :
    (shearLower t).1 0 0 = 1 ∧ (shearLower t).1 0 1 = 0 ∧
    (shearLower t).1 1 0 = t ∧ (shearLower t).1 1 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩

private lemma sl25_shear_triple (u c v : ZMod 5) :
    (shearUpper u * shearLower c * shearUpper v).1 0 0 = 1 + u * c ∧
    (shearUpper u * shearLower c * shearUpper v).1 0 1 = v + u * (c * v + 1) ∧
    (shearUpper u * shearLower c * shearUpper v).1 1 0 = c ∧
    (shearUpper u * shearLower c * shearUpper v).1 1 1 = c * v + 1 := by
  simp only [sl25_mul_entry, shearUpper_entry, shearLower_entry]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma sl25_shear_diag (a b : ZMod 5) :
    (shearUpper a * shearLower (-(a ^ 3)) * shearUpper a *
        shearUpper (-1) * shearLower 1 * shearUpper (-1) * shearUpper b).1 0 0 =
      2 * a - a * (a * a ^ 3) ∧
    (shearUpper a * shearLower (-(a ^ 3)) * shearUpper a *
        shearUpper (-1) * shearLower 1 * shearUpper (-1) * shearUpper b).1 0 1 =
      (2 * a - a * (a * a ^ 3)) * b + (a * a ^ 3 - 1) ∧
    (shearUpper a * shearLower (-(a ^ 3)) * shearUpper a *
        shearUpper (-1) * shearLower 1 * shearUpper (-1) * shearUpper b).1 1 0 =
      1 - a * a ^ 3 ∧
    (shearUpper a * shearLower (-(a ^ 3)) * shearUpper a *
        shearUpper (-1) * shearLower 1 * shearUpper (-1) * shearUpper b).1 1 1 =
      (1 - a * a ^ 3) * b + a ^ 3 := by
  simp only [sl25_mul_entry, shearUpper_entry, shearLower_entry]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma sl25_eq_of_entries {X Y : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)}
    (h00 : X.1 0 0 = Y.1 0 0) (h01 : X.1 0 1 = Y.1 0 1)
    (h10 : X.1 1 0 = Y.1 1 0) (h11 : X.1 1 1 = Y.1 1 1) : X = Y := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- $SL(2, 5)$ has no subgroup of index `2`. -/
theorem sl25_not_exists_index_two :
    ¬ ∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)), H.index = 2 := by
  rintro ⟨H, hH⟩
  have hU : ∀ t : ZMod 5, shearUpper t ∈ H := fun t ↦
    mul_mem_of_pow_odd_eq_one hH (m := 2) (by revert t; decide)
  have hL : ∀ t : ZMod 5, shearLower t ∈ H := fun t ↦
    mul_mem_of_pow_odd_eq_one hH (m := 2) (by revert t; decide)
  have htop : H = ⊤ := eq_top_iff.mpr fun A _ ↦ by
    let a := A.1 0 0; let b := A.1 0 1; let c := A.1 1 0; let d := A.1 1 1
    have hdet : a * d - b * c = 1 := by
      rw [← Matrix.det_fin_two A.1]
      exact A.2
    by_cases hc : c = 0
    · have had : a * d = 1 := by simpa [hc] using hdet
      have ha : a ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at had; exact (by decide : (0 : ZMod 5) ≠ 1) had
      have ha4 : a * a ^ 3 = 1 := zmod5_mul_cube_of_ne_zero a ha
      have hd : d = a ^ 3 := by
        calc d = (a * a ^ 3) * d := by rw [ha4, one_mul]
          _ = (a * d) * a ^ 3 := by ring
          _ = a ^ 3 := by rw [had, one_mul]
      have hfac : A = shearUpper a * shearLower (-(a ^ 3)) * shearUpper a *
          shearUpper (-1) * shearLower 1 * shearUpper (-1) * shearUpper (a ^ 3 * b) := by
        obtain ⟨h00, h01, h10, h11⟩ := sl25_shear_diag a (a ^ 3 * b)
        refine sl25_eq_of_entries ?_ ?_ ?_ ?_
        · change a = _; rw [h00, ha4]; ring
        · change b = _; rw [h01, ha4]; calc b = (a * a ^ 3) * b := by rw [ha4, one_mul]
            _ = (2 * a - a * 1) * (a ^ 3 * b) + (1 - 1) := by ring
        · change c = _; rw [h10, hc, ha4]; ring
        · change d = _; rw [h11, ha4, hd]; ring
      rw [hfac]
      exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem
        (H.mul_mem (hU a) (hL (-(a ^ 3)))) (hU a)) (hU (-1))) (hL 1)) (hU (-1))) (hU (a ^ 3 * b))
    · have hc4 : c * c ^ 3 = 1 := zmod5_mul_cube_of_ne_zero c hc
      have hbc : b * c = a * d - 1 := by
        calc b * c = a * d - (a * d - b * c) := by ring
          _ = a * d - 1 := by rw [hdet]
      have hfac : A = shearUpper ((a - 1) * c ^ 3) * shearLower c *
          shearUpper (c ^ 3 * (d - 1)) := by
        obtain ⟨h00, h01, h10, h11⟩ := sl25_shear_triple ((a - 1) * c ^ 3) c (c ^ 3 * (d - 1))
        refine sl25_eq_of_entries ?_ ?_ ?_ ?_
        · change a = _; rw [h00]
          calc a = 1 + (a - 1) * (c * c ^ 3) := by rw [hc4, mul_one]; ring
            _ = 1 + (a - 1) * c ^ 3 * c := by ring
        · change b = _; rw [h01]
          calc b = b * (c * c ^ 3) := by rw [hc4, mul_one]
            _ = (b * c) * c ^ 3 := by ring
            _ = c ^ 3 * (d - 1) + (a - 1) * c ^ 3 * ((c * c ^ 3) * (d - 1) + 1) := by
              rw [hbc, hc4]; ring
            _ = c ^ 3 * (d - 1) + (a - 1) * c ^ 3 * (c * (c ^ 3 * (d - 1)) + 1) := by ring
        · change c = _; rw [h10]
        · change d = _; rw [h11]
          calc d = (c * c ^ 3) * (d - 1) + 1 := by rw [hc4]; ring
            _ = c * (c ^ 3 * (d - 1)) + 1 := by ring
      rw [hfac]
      exact H.mul_mem (H.mul_mem (hU ((a - 1) * c ^ 3)) (hL c)) (hU (c ^ 3 * (d - 1)))
  have hidx : H.index = 1 := Subgroup.index_eq_one.mpr htop
  omega

/-- Explicit group of order `156`, realized as $C_{13} \times A_4$. -/
abbrev GroupOrder156 : Type := Multiplicative (ZMod 13) × alternatingGroup (Fin 4)

/-- `GroupOrder156` has cardinality `156`. -/
theorem fintypeCard_groupOrder156 : Fintype.card GroupOrder156 = 156 := by
  rw [Fintype.card_prod, Fintype.card_congr Multiplicative.toAdd, ZMod.card,
    card_alternatingGroup, Fintype.card_fin]
  decide

private lemma perm4_sign_cube_cases (p : Equiv.Perm (Fin 4)) :
    Equiv.Perm.sign p = 1 →
      let c0 := Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2
      let c1 := Equiv.swap (0 : Fin 4) 2 * Equiv.swap 2 1
      let c2 := Equiv.swap (0 : Fin 4) 3 * Equiv.swap 3 1
      p ^ 3 = 1 ∨ (c0⁻¹ * p) ^ 3 = 1 ∨ (c1⁻¹ * p) ^ 3 = 1 ∨ (c2⁻¹ * p) ^ 3 = 1 := by
  revert p; decide

/-- `GroupOrder156` has no subgroup of index `2`. -/
theorem groupOrder156_not_exists_index_two : ¬ ∃ H : Subgroup GroupOrder156, H.index = 2 := by
  rintro ⟨H, hH⟩
  have hz13 : ∀ u : Multiplicative (ZMod 13), (u, (1 : alternatingGroup (Fin 4))) ∈ H := fun u ↦ by
    apply mul_mem_of_pow_odd_eq_one hH (m := 6)
    ext
    · apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd (u ^ 13) = 0
      rw [toAdd_pow, nsmul_eq_mul, show ((13 : ℕ) : ZMod 13) = 0 by decide, zero_mul]
    · simp
  have halt3 : ∀ σ : alternatingGroup (Fin 4), σ ^ 3 = 1 →
      ((1 : Multiplicative (ZMod 13)), σ) ∈ H := fun σ hσ ↦ by
    apply mul_mem_of_pow_odd_eq_one hH (m := 1); ext <;> simp [hσ]
  let mkAlt (x y z : Fin 4) (hxy : x ≠ y) (hyz : y ≠ z) : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap x y * Equiv.swap y z, Equiv.Perm.mem_alternatingGroup.mpr (by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap hyz]; decide)⟩
  let c0 := mkAlt 0 1 2 (by decide) (by decide)
  let c1 := mkAlt 0 2 1 (by decide) (by decide)
  let c2 := mkAlt 0 3 1 (by decide) (by decide)
  have hc0 : ((1 : Multiplicative (ZMod 13)), c0) ∈ H := halt3 c0 (Subtype.ext (by decide))
  have hc1 : ((1 : Multiplicative (ZMod 13)), c1) ∈ H := halt3 c1 (Subtype.ext (by decide))
  have hc2 : ((1 : Multiplicative (ZMod 13)), c2) ∈ H := halt3 c2 (Subtype.ext (by decide))
  have halt : ∀ σ : alternatingGroup (Fin 4), ((1 : Multiplicative (ZMod 13)), σ) ∈ H := fun σ ↦ by
    rcases perm4_sign_cube_cases σ.1 (Equiv.Perm.mem_alternatingGroup.mp σ.2) with h | h | h | h
    · exact halt3 σ (Subtype.ext h)
    · simpa using H.mul_mem hc0 (halt3 (c0⁻¹ * σ) (Subtype.ext h))
    · simpa using H.mul_mem hc1 (halt3 (c1⁻¹ * σ) (Subtype.ext h))
    · simpa using H.mul_mem hc2 (halt3 (c2⁻¹ * σ) (Subtype.ext h))
  have htop : H = ⊤ := eq_top_iff.mpr fun ⟨u, σ⟩ _ ↦ by
    simpa using H.mul_mem (hz13 u) (halt σ)
  have hidx : H.index = 1 := Subgroup.index_eq_one.mpr htop
  omega

end IndexTwoSubgroupObstruction

end Papers.arxiv_2307_09852
