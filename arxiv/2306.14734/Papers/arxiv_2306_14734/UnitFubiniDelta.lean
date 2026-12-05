module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Jan
   Kretschmann, J. Carlos Mart\'inez Mori, "Parking functions, Fubini rankings, and Boolean
   intervals in the weak order of $\mathfrak{S}_n$", arXiv:2306.14734 (v2),
   https://arxiv.org/abs/2306.14734v2 (DOI: https://doi.org/10.4310/JOC.241216213152). Original
   paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14734.BooleanInterval
public import Papers.arxiv_2306_14734.UnitFubiniRanking

import Mathlib.Tactic.FinCases

/-!
# Tie-Forming Operators `δ_i` and `δ_I` on Unit Fubini Rankings

Formalizes properties of the single-index tie-forming operator `ufrDelta` ($\delta_i$) and its
nonconsecutive subset composition `ufrDeltaSet` ($\delta_I$) (defined in
`Papers.arxiv_2306_14734.Defs`) on unit Fubini rankings from Elder, Harris, Kretschmann, and
Martínez Mori (*Parking functions, Fubini rankings, and Boolean intervals in the weak order of
$\mathfrak{S}_n$*, `arxiv_v2.tex`, Section 3).

## Main declarations

* **Single-index tie operator `δ_i`**: `ufrDelta_comp_perm`, `isUnitFubiniRanking_ufrDelta`,
  `ufrDelta_mem_unitFubiniRankings`, `ufrDelta_comm_of_nonconsecutive`, `ufrDelta_comm_perm`,
  `ufrDelta_add_one_ne`, `ufrDelta_example7`.
* **Subset-indexed tie operator `δ_I`**: `ufrDeltaSet_empty`, `ufrDeltaSet_singleton`,
  `ufrDeltaSet_eq_foldr_of_perm`, `ufrDeltaSet_insert_of_isNonconsecutive`,
  `isUnitFubiniRanking_ufrDeltaSet`, `ufrDeltaSet_mem_unitFubiniRankings`,
  `prefCount_ufrDeltaSet_perm`, `filter_prefCount_eq_two_ufrDeltaSet_perm`,
  `ufrDeltaSet_perm_apply_of_mem_strand`, `ufrDeltaSet_perm_apply_of_mem_strandSucc`,
  `ufrDeltaSet_perm_apply_of_not_adj`, `image_ufrDeltaSet_perm`,
  `card_image_ufrDeltaSet_perm_add`, `exists_ufr_not_bijective_of_two_le`.

## Source correspondence

* `arxiv_v2.tex`:
  - `\label{def: delta}`, Lemma lines 546–548, `\label{lem:composition}` (lines 526–636):
    `isUnitFubiniRanking_ufrDelta`, `ufrDelta_comm_perm`, `ufrDelta_add_one_ne`,
    `ufrDeltaSet_eq_foldr_of_perm`, `isUnitFubiniRanking_ufrDeltaSet`,
    `ufrDeltaSet_mem_unitFubiniRankings`.
-/

public section

namespace Papers.arxiv_2306_14734

open Combinatorics TauCeti.BraidGroup
open scoped List

/-! ### Single-index tie-forming operator `δ_i` -/

section DeltaOperators

/-- Permuting competitors commutes with `ufrDelta i`. -/
@[simp]
theorem ufrDelta_comp_perm {n : ℕ} (i : Fin (n - 1)) (α : Fin n → Fin n)
    (σ : Equiv.Perm (Fin n)) :
    ufrDelta i (α ∘ σ) = ufrDelta i α ∘ σ := by
  rw [ufrDelta_def, ufrDelta_def]
  simp only [prefCount_comp_perm]
  split_ifs <;> rfl

private theorem ufrDelta_cond_false_prefCount {n : ℕ} {i : Fin (n - 1)} {α : Fin n → Fin n}
    (hα : IsUnitFubiniRanking α)
    (hnot : ¬ ((∃ p : Fin n, p.1 + 1 = i.1 ∧ prefCount α p = 2) ∨
      prefCount α (strand i) = 2 ∨ prefCount α (strandSucc i) = 2)) :
    prefCount α (strand i) = 1 ∧ prefCount α (strandSucc i) = 1 := by
  have hi_nz : prefCount α (strand i) ≠ 0 := by
    intro h0
    obtain ⟨p, hp1, hp2⟩ := (hα.prefCount_eq_zero_iff (strand i)).mp h0
    exact hnot (Or.inl ⟨p, by simpa using hp1, hp2⟩)
  have hsi_nz : prefCount α (strandSucc i) ≠ 0 := by
    intro h0
    obtain ⟨p, hp1, hp2⟩ := (hα.prefCount_eq_zero_iff (strandSucc i)).mp h0
    have hpeq : p = strand i := Fin.ext (by
      have hp1' := hp1; simp only [val_strandSucc, val_strand] at hp1' ⊢; omega)
    exact hnot (Or.inr (Or.inl (hpeq ▸ hp2)))
  have h1 := hα.prefCount_le_two (strand i)
  have h2 := hα.prefCount_le_two (strandSucc i)
  have hne1 : prefCount α (strand i) ≠ 2 := fun h ↦ hnot (Or.inr (Or.inl h))
  have hne2 : prefCount α (strandSucc i) ≠ 2 := fun h ↦ hnot (Or.inr (Or.inr h))
  exact ⟨by omega, by omega⟩

private theorem prefCount_ufrDelta_of_not_cond {n : ℕ} {i : Fin (n - 1)} {α : Fin n → Fin n}
    (hα : IsUnitFubiniRanking α)
    (hnot : ¬ ((∃ p : Fin n, p.1 + 1 = i.1 ∧ prefCount α p = 2) ∨
      prefCount α (strand i) = 2 ∨ prefCount α (strandSucc i) = 2)) :
    prefCount (ufrDelta i α) (strand i) = 2 ∧
      prefCount (ufrDelta i α) (strandSucc i) = 0 ∧
      ∀ v : Fin n, v ≠ strand i → v ≠ strandSucc i →
        prefCount (ufrDelta i α) v = prefCount α v := by
  have hcnt := ufrDelta_cond_false_prefCount hα hnot
  have hval : ufrDelta i α = fun k ↦ if α k = strandSucc i then strand i else α k := by
    rw [ufrDelta_def]; split_ifs; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hval, prefCount_def]
    have hunion : (Finset.univ.filter fun k : Fin n ↦
        (if α k = strandSucc i then strand i else α k) = strand i) =
        (Finset.univ.filter fun k : Fin n ↦ α k = strand i) ∪
          (Finset.univ.filter fun k : Fin n ↦ α k = strandSucc i) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      split_ifs with hk <;> simp [hk]
    have hdisj : Disjoint (Finset.univ.filter fun k : Fin n ↦ α k = strand i)
        (Finset.univ.filter fun k : Fin n ↦ α k = strandSucc i) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦
        strand_ne_strandSucc i ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hunion, Finset.card_union_of_disjoint hdisj, ← prefCount_def, ← prefCount_def,
      hcnt.1, hcnt.2]
  · rw [hval, prefCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro k hk
    have heq := (Finset.mem_filter.mp hk).2
    split_ifs at heq with h
    · exact strand_ne_strandSucc i heq
    · exact h heq
  · intro v hvi hvsi
    rw [hval, prefCount_def, prefCount_def]
    congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hk
    · simp [hvi.symm, hk, hvsi.symm]
    · rfl

/-- Applying `ufrDelta i` preserves `IsUnitFubiniRanking`. -/
theorem isUnitFubiniRanking_ufrDelta {n : ℕ} (i : Fin (n - 1)) {α : Fin n → Fin n}
    (hα : IsUnitFubiniRanking α) : IsUnitFubiniRanking (ufrDelta i α) := by
  by_cases hcond : (∃ p : Fin n, p.1 + 1 = i.1 ∧ prefCount α p = 2) ∨
      prefCount α (strand i) = 2 ∨ prefCount α (strandSucc i) = 2
  · rw [ufrDelta_def]; split_ifs; exact hα
  · have hpc := prefCount_ufrDelta_of_not_cond hα hcond
    have hval : ufrDelta i α = fun k ↦ if α k = strandSucc i then strand i else α k := by
      rw [ufrDelta_def]; split_ifs; rfl
    have hle : ∀ k : Fin n, ufrDelta i α k ≤ α k := fun k ↦ by
      rw [hval]; dsimp only; split_ifs with hk
      · rw [hk, Fin.le_def, val_strand, val_strandSucc]; omega
      · exact le_rfl
    have hpf_α : IsParkingFunction α := hα.isUnitIntervalParkingFunction.isParkingFunction
    have hpf : IsParkingFunction (ufrDelta i α) := isParkingFunction_of_le hpf_α hle
    have hle2 : ∀ v : Fin n, prefCount (ufrDelta i α) v ≤ 2 := fun v ↦ by
      by_cases h1 : v = strand i
      · rw [h1, hpc.1]
      · by_cases h2 : v = strandSucc i
        · rw [h2, hpc.2.1]; exact Nat.zero_le _
        · rw [hpc.2.2 v h1 h2]; exact hα.prefCount_le_two v
    rw [isUnitFubiniRanking_iff_isFubiniRanking_and_prefCount_le_two]
    refine ⟨(isFubiniRanking_iff_parking_and_disallowed _).mpr ⟨hpf, ?_⟩, hle2⟩
    intro v w hvw hlt
    have hv_le := hle2 v
    have hvw_nat : (v : ℕ) < w.1 := hvw
    have hw_val : w.1 = v.1 + 1 := by omega
    have hv2 : prefCount (ufrDelta i α) v = 2 := by omega
    by_cases h1 : v = strand i
    · have hw_eq : w = strandSucc i := Fin.ext (by rw [hw_val, h1, val_strand, val_strandSucc])
      rw [hw_eq, hpc.2.1]
    · have hv_ne2 : v ≠ strandSucc i := fun h ↦ by rw [h, hpc.2.1] at hv2; omega
      have hv_α2 : prefCount α v = 2 := by rwa [← hpc.2.2 v h1 hv_ne2]
      have hw_ne1 : w ≠ strand i := fun hw_eq ↦
        hcond (Or.inl ⟨v, by rw [← hw_val, hw_eq, val_strand], hv_α2⟩)
      have hw_ne2 : w ≠ strandSucc i := fun hw_eq ↦ by
        have hv' : v.1 ≠ i.1 := fun h ↦ h1 (Fin.ext (by rw [val_strand]; exact h))
        have hw' := congrArg Fin.val hw_eq
        rw [val_strandSucc] at hw'
        omega
      rw [hpc.2.2 w hw_ne1 hw_ne2]
      have hdis := ((isFubiniRanking_iff_parking_and_disallowed α).mp hα.isFubiniRanking).2
      exact hdis v w hvw_nat (by rw [hv_α2]; omega)

/-- Applying `ufrDelta i` keeps elements inside `unitFubiniRankings n`. -/
theorem ufrDelta_mem_unitFubiniRankings {n : ℕ} (i : Fin (n - 1)) {α : Fin n → Fin n}
    (hα : α ∈ unitFubiniRankings n) : ufrDelta i α ∈ unitFubiniRankings n :=
  mem_unitFubiniRankings.mpr (isUnitFubiniRanking_ufrDelta i (mem_unitFubiniRankings.mp hα))

private theorem ufrDelta_cond_iff_of_nonconsecutive {n : ℕ} {i j : Fin (n - 1)}
    (hij_ne : i ≠ j) (hij : (i : ℕ) + 1 ≠ (j : ℕ)) (hji : (j : ℕ) + 1 ≠ (i : ℕ))
    {α : Fin n → Fin n} (hα : IsUnitFubiniRanking α)
    (hnot : ¬ ((∃ p : Fin n, p.1 + 1 = j.1 ∧ prefCount α p = 2) ∨
      prefCount α (strand j) = 2 ∨ prefCount α (strandSucc j) = 2)) :
    ((∃ p : Fin n, p.1 + 1 = i.1 ∧ prefCount (ufrDelta j α) p = 2) ∨
        prefCount (ufrDelta j α) (strand i) = 2 ∨
        prefCount (ufrDelta j α) (strandSucc i) = 2) ↔
      ((∃ p : Fin n, p.1 + 1 = i.1 ∧ prefCount α p = 2) ∨
        prefCount α (strand i) = 2 ∨ prefCount α (strandSucc i) = 2) := by
  have hpc := prefCount_ufrDelta_of_not_cond hα hnot
  have hne_st := hpc.2.2
  have hne2_sj : ∀ c, prefCount (ufrDelta j α) c = 2 → c ≠ strandSucc j := fun c hc heq ↦ by
    rw [heq, hpc.2.1] at hc; omega
  have hne2_α_j : ∀ c, prefCount α c = 2 → c ≠ strand j ∧ c ≠ strandSucc j := fun c hc ↦
    ⟨fun h ↦ hnot (Or.inr (Or.inl (h ▸ hc))), fun h ↦ hnot (Or.inr (Or.inr (h ▸ hc)))⟩
  have hsi_ne_j : strandSucc i ≠ strand j := by
    simp only [ne_eq, Fin.ext_iff, val_strandSucc, val_strand]; exact hij
  have hpi_ne_j : ∀ p : Fin n, p.1 + 1 = i.1 → p ≠ strand j := fun p hp heq ↦ by
    have := congrArg Fin.val heq; simp only [val_strand] at this; omega
  have hi_ne_j : strand i ≠ strand j := by
    simp only [ne_eq, Fin.ext_iff, val_strand]; exact Fin.val_ne_of_ne hij_ne
  constructor <;> intro h
  · rcases h with ⟨p, hp1, hp2⟩ | h1 | h2
    · refine Or.inl ⟨p, hp1, ?_⟩
      rwa [← hne_st p (hpi_ne_j p hp1) (hne2_sj p hp2)]
    · by_cases h1' : strand i = strandSucc j
      · rw [h1', hpc.2.1] at h1; omega
      · exact Or.inr (Or.inl (by rwa [← hne_st (strand i) hi_ne_j h1']))
    · by_cases h2' : strandSucc i = strandSucc j
      · rw [h2', hpc.2.1] at h2; omega
      · exact Or.inr (Or.inr (by rwa [← hne_st (strandSucc i) hsi_ne_j h2']))
  · rcases h with ⟨p, hp1, hp2⟩ | h1 | h2
    · obtain ⟨h_ne1, h_ne2⟩ := hne2_α_j p hp2
      exact Or.inl ⟨p, hp1, by rwa [hne_st p h_ne1 h_ne2]⟩
    · obtain ⟨h_ne1, h_ne2⟩ := hne2_α_j (strand i) h1
      exact Or.inr (Or.inl (by rwa [hne_st (strand i) h_ne1 h_ne2]))
    · obtain ⟨h_ne1, h_ne2⟩ := hne2_α_j (strandSucc i) h2
      exact Or.inr (Or.inr (by rwa [hne_st (strandSucc i) h_ne1 h_ne2]))

/-- Nonconsecutive operators `ufrDelta i` and `ufrDelta j` commute on any unit Fubini ranking. -/
theorem ufrDelta_comm_of_nonconsecutive {n : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 ≠ (j : ℕ)) (hji : (j : ℕ) + 1 ≠ (i : ℕ))
    {α : Fin n → Fin n} (hα : IsUnitFubiniRanking α) :
    ufrDelta i (ufrDelta j α) = ufrDelta j (ufrDelta i α) := by
  by_cases heq : i = j
  · subst heq; rfl
  · by_cases hi : (∃ p : Fin n, p.1 + 1 = i.1 ∧ prefCount α p = 2) ∨
        prefCount α (strand i) = 2 ∨ prefCount α (strandSucc i) = 2
    · by_cases hj : (∃ p : Fin n, p.1 + 1 = j.1 ∧ prefCount α p = 2) ∨
          prefCount α (strand j) = 2 ∨ prefCount α (strandSucc j) = 2
      · have hia : ufrDelta i α = α := by rw [ufrDelta_def]; split_ifs; rfl
        have hja : ufrDelta j α = α := by rw [ufrDelta_def]; split_ifs; rfl
        rw [hja, hia, hja]
      · have hia : ufrDelta i α = α := by rw [ufrDelta_def]; split_ifs; rfl
        have hi' : (∃ p : Fin n, p.1 + 1 = i.1 ∧ prefCount (ufrDelta j α) p = 2) ∨
            prefCount (ufrDelta j α) (strand i) = 2 ∨
            prefCount (ufrDelta j α) (strandSucc i) = 2 :=
          (ufrDelta_cond_iff_of_nonconsecutive heq hij hji hα hj).mpr hi
        have hija : ufrDelta i (ufrDelta j α) = ufrDelta j α := by
          rw [ufrDelta_def]; split_ifs; rfl
        rw [hia, hija]
    · by_cases hj : (∃ p : Fin n, p.1 + 1 = j.1 ∧ prefCount α p = 2) ∨
          prefCount α (strand j) = 2 ∨ prefCount α (strandSucc j) = 2
      · have hja : ufrDelta j α = α := by rw [ufrDelta_def]; split_ifs; rfl
        have hj' : (∃ p : Fin n, p.1 + 1 = j.1 ∧ prefCount (ufrDelta i α) p = 2) ∨
            prefCount (ufrDelta i α) (strand j) = 2 ∨
            prefCount (ufrDelta i α) (strandSucc j) = 2 :=
          (ufrDelta_cond_iff_of_nonconsecutive (Ne.symm heq) hji hij hα hi).mpr hj
        have hjia : ufrDelta j (ufrDelta i α) = ufrDelta i α := by
          rw [ufrDelta_def]; split_ifs; rfl
        rw [hja, hjia]
      · have hi' : ¬ ((∃ p : Fin n, p.1 + 1 = i.1 ∧ prefCount (ufrDelta j α) p = 2) ∨
            prefCount (ufrDelta j α) (strand i) = 2 ∨
            prefCount (ufrDelta j α) (strandSucc i) = 2) :=
          mt (ufrDelta_cond_iff_of_nonconsecutive heq hij hji hα hj).mp hi
        have hj' : ¬ ((∃ p : Fin n, p.1 + 1 = j.1 ∧ prefCount (ufrDelta i α) p = 2) ∨
            prefCount (ufrDelta i α) (strand j) = 2 ∨
            prefCount (ufrDelta i α) (strandSucc j) = 2) :=
          mt (ufrDelta_cond_iff_of_nonconsecutive (Ne.symm heq) hji hij hα hi).mp hj
        have hia : ufrDelta i α = fun k ↦ if α k = strandSucc i then strand i else α k := by
          rw [ufrDelta_def]; split_ifs; rfl
        have hja : ufrDelta j α = fun k ↦ if α k = strandSucc j then strand j else α k := by
          rw [ufrDelta_def]; split_ifs; rfl
        have hija : ufrDelta i (ufrDelta j α) =
            fun k ↦ if ufrDelta j α k = strandSucc i then strand i else ufrDelta j α k := by
          rw [ufrDelta_def]; split_ifs; rfl
        have hjia : ufrDelta j (ufrDelta i α) =
            fun k ↦ if ufrDelta i α k = strandSucc j then strand j else ufrDelta i α k := by
          rw [ufrDelta_def]; split_ifs; rfl
        rw [hija, hja, hjia, hia]
        funext k; dsimp only
        have hsi_ne_sj : strandSucc i ≠ strandSucc j := strandSucc_ne_strandSucc heq
        have hj_ne_si : strand j ≠ strandSucc i := by
          simp only [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]; exact hij.symm
        have hi_ne_sj : strand i ≠ strandSucc j := by
          simp only [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]; exact hji.symm
        by_cases hki : α k = strandSucc i <;> by_cases hkj : α k = strandSucc j <;>
          simp [hki, hkj, hsi_ne_sj, hsi_ne_sj.symm, hj_ne_si, hi_ne_sj]

/-- On permutations `π : Equiv.Perm (Fin n)`, nonconsecutive operators `ufrDelta i` and
`ufrDelta j` commute. -/
theorem ufrDelta_comm_perm {n : ℕ} {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 ≠ (j : ℕ)) (hji : (j : ℕ) + 1 ≠ (i : ℕ))
    (π : Equiv.Perm (Fin n)) :
    ufrDelta i (ufrDelta j ⇑π) = ufrDelta j (ufrDelta i ⇑π) :=
  ufrDelta_comm_of_nonconsecutive hij hji (isUnitFubiniRanking_perm π)

/-- Adjacent operators `ufrDelta i` and `ufrDelta j` (`i + 1 = j`) do not commute on any
permutation `π : Equiv.Perm (Fin n)`: `δ_i(δ_{i+1}(π))` repeats `i + 1` whereas
`δ_{i+1}(δ_i(π))` repeats `i`. -/
theorem ufrDelta_add_one_ne {n : ℕ} {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = (j : ℕ))
    (π : Equiv.Perm (Fin n)) :
    prefCount (ufrDelta i (ufrDelta j ⇑π)) (strandSucc i) = 2 ∧
      prefCount (ufrDelta j (ufrDelta i ⇑π)) (strand i) = 2 ∧
      ufrDelta i (ufrDelta j ⇑π) ≠ ufrDelta j (ufrDelta i ⇑π) := by
  have hi_not : ¬ ((∃ p : Fin n, p.1 + 1 = i.1 ∧ prefCount (⇑π) p = 2) ∨
      prefCount (⇑π) (strand i) = 2 ∨ prefCount (⇑π) (strandSucc i) = 2) := by
    simp [prefCount_coe_perm]
  have hj_not : ¬ ((∃ p : Fin n, p.1 + 1 = j.1 ∧ prefCount (⇑π) p = 2) ∨
      prefCount (⇑π) (strand j) = 2 ∨ prefCount (⇑π) (strandSucc j) = 2) := by
    simp [prefCount_coe_perm]
  have hpci := prefCount_ufrDelta_of_not_cond (isUnitFubiniRanking_perm π) hi_not
  have hpcj := prefCount_ufrDelta_of_not_cond (isUnitFubiniRanking_perm π) hj_not
  have hsj_eq : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have hij_cond : (∃ p : Fin n, p.1 + 1 = i.1 ∧ prefCount (ufrDelta j ⇑π) p = 2) ∨
      prefCount (ufrDelta j ⇑π) (strand i) = 2 ∨
      prefCount (ufrDelta j ⇑π) (strandSucc i) = 2 :=
    Or.inr (Or.inr (by rw [← hsj_eq]; exact hpcj.1))
  have hji_cond : (∃ p : Fin n, p.1 + 1 = j.1 ∧ prefCount (ufrDelta i ⇑π) p = 2) ∨
      prefCount (ufrDelta i ⇑π) (strand j) = 2 ∨
      prefCount (ufrDelta i ⇑π) (strandSucc j) = 2 :=
    Or.inl ⟨strand i, by simpa using hij, hpci.1⟩
  have hleft : ufrDelta i (ufrDelta j ⇑π) = ufrDelta j ⇑π := by
    rw [ufrDelta_def]; split_ifs; rfl
  have hright : ufrDelta j (ufrDelta i ⇑π) = ufrDelta i ⇑π := by
    rw [ufrDelta_def]; split_ifs; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hleft, ← hsj_eq]; exact hpcj.1
  · rw [hright]; exact hpci.1
  · intro heq
    have hcnt := congrArg (fun f : Fin n → Fin n ↦ prefCount f (strand i)) heq
    have hsi_ne_j : strand i ≠ strand j := by rw [hsj_eq]; exact strand_ne_strandSucc i
    have hsi_ne_sj : strand i ≠ strandSucc j := by
      simp only [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]; omega
    rw [hleft, hright, hpcj.2.2 (strand i) hsi_ne_j hsi_ne_sj, prefCount_coe_perm, hpci.1] at hcnt
    omega

/-- Concrete example of `ufrDelta` on `(1, 3, 5, 3, 6, 1, 7)` (0-indexed `![0, 2, 4, 2, 5, 0, 6]`)
in `UFR_7`: fixed for `i ≤ 3` and decreasing `5 → 4` at `i = 4` and `6 → 5` at `i = 5`. -/
theorem ufrDelta_example7 :
    let α : Fin 7 → Fin 7 := ![0, 2, 4, 2, 5, 0, 6]
    IsUnitFubiniRanking α ∧
      (∀ i : Fin 6, i.1 ≤ 3 → ufrDelta i α = α) ∧
      ufrDelta (4 : Fin 6) α = ![0, 2, 4, 2, 4, 0, 6] ∧
      ufrDelta (5 : Fin 6) α = ![0, 2, 4, 2, 5, 0, 5] := by
  dsimp only
  have hs : ∀ j : Fin 6, (strand j : Fin 7) = ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩ :=
    fun j ↦ Fin.ext (by simp [val_strand])
  have hss : ∀ j : Fin 6, (strandSucc j : Fin 7) = ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩ :=
    fun j ↦ Fin.ext (by simp [val_strandSucc])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isUnitFubiniRanking_iff_isFubiniRanking_and_prefCount_le_two, isFubiniRanking_iff]
    simp only [prefCount_def]; decide
  · intro i hi
    have hcase : (∃ p : Fin 7, p.1 + 1 = i.1 ∧ prefCount ![0, 2, 4, 2, 5, 0, 6] p = 2) ∨
        prefCount ![0, 2, 4, 2, 5, 0, 6] (strand i) = 2 ∨
        prefCount ![0, 2, 4, 2, 5, 0, 6] (strandSucc i) = 2 := by
      fin_cases i
      · exact Or.inr (Or.inl (by dsimp only; rw [hs, prefCount_def]; decide))
      · exact Or.inl ⟨0, rfl, by rw [prefCount_def]; decide⟩
      · exact Or.inr (Or.inl (by dsimp only; rw [hs, prefCount_def]; decide))
      · exact Or.inl ⟨2, rfl, by rw [prefCount_def]; decide⟩
      · simp at hi
      · simp at hi
    rw [ufrDelta_def]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hcase hnot
  · have hnot4 : ¬ ((∃ p : Fin 7, p.1 + 1 = (4 : Fin 6).1 ∧
          prefCount ![0, 2, 4, 2, 5, 0, 6] p = 2) ∨
        prefCount ![0, 2, 4, 2, 5, 0, 6] (strand (4 : Fin 6)) = 2 ∨
        prefCount ![0, 2, 4, 2, 5, 0, 6] (strandSucc (4 : Fin 6)) = 2) := by
      rw [hs 4, hss 4]
      rintro (⟨p, hp1, hp2⟩ | h1 | h2)
      · have hp : p = 3 := Fin.ext (by simpa using hp1)
        subst hp; rw [prefCount_def] at hp2; revert hp2; decide
      · rw [prefCount_def] at h1; revert h1; decide
      · rw [prefCount_def] at h2; revert h2; decide
    rw [ufrDelta_def]; split_ifs with h
    · exact absurd h hnot4
    · rw [hs 4, hss 4, funext_iff]; decide
  · have hnot5 : ¬ ((∃ p : Fin 7, p.1 + 1 = (5 : Fin 6).1 ∧
          prefCount ![0, 2, 4, 2, 5, 0, 6] p = 2) ∨
        prefCount ![0, 2, 4, 2, 5, 0, 6] (strand (5 : Fin 6)) = 2 ∨
        prefCount ![0, 2, 4, 2, 5, 0, 6] (strandSucc (5 : Fin 6)) = 2) := by
      rw [hs 5, hss 5]
      rintro (⟨p, hp1, hp2⟩ | h1 | h2)
      · have hp : p = 4 := Fin.ext (by simpa using hp1)
        subst hp; rw [prefCount_def] at hp2; revert hp2; decide
      · rw [prefCount_def] at h1; revert h1; decide
      · rw [prefCount_def] at h2; revert h2; decide
    rw [ufrDelta_def]; split_ifs with h
    · exact absurd h hnot5
    · rw [hs 5, hss 5, funext_iff]; decide

end DeltaOperators

/-! ### Subset-indexed tie-forming operator `δ_I` -/

section DeltaSetOperators

/-- Applying `ufrDeltaSet ∅` is the identity. -/
@[simp]
theorem ufrDeltaSet_empty {n : ℕ} (α : Fin n → Fin n) :
    ufrDeltaSet (∅ : Finset (Fin (n - 1))) α = α := by
  simp [ufrDeltaSet_def]

/-- Applying `ufrDeltaSet {i}` equals `ufrDelta i`. -/
@[simp]
theorem ufrDeltaSet_singleton {n : ℕ} (i : Fin (n - 1)) (α : Fin n → Fin n) :
    ufrDeltaSet ({i} : Finset (Fin (n - 1))) α = ufrDelta i α := by
  simp [ufrDeltaSet_def]

private theorem foldr_ufrDelta_mem_ufr {n : ℕ} (L : List (Fin (n - 1))) {α : Fin n → Fin n}
    (hα : IsUnitFubiniRanking α) : IsUnitFubiniRanking (L.foldr ufrDelta α) := by
  induction L with
  | nil => exact hα
  | cons a rest ih => exact isUnitFubiniRanking_ufrDelta a ih

private theorem foldr_ufrDelta_eq_of_perm {n : ℕ} {I : Finset (Fin (n - 1))}
    (hI : IsNonconsecutive I) {L₁ L₂ : List (Fin (n - 1))} (hperm : L₁ ~ L₂)
    (hmem : ∀ x ∈ L₁, x ∈ I) {α : Fin n → Fin n} (hα : IsUnitFubiniRanking α) :
    L₁.foldr ufrDelta α = L₂.foldr ufrDelta α := by
  induction hperm with
  | nil => rfl
  | @cons x l₁ l₂ hp ih =>
    simp only [List.foldr_cons]
    congr 1
    exact ih (fun y hy ↦ hmem y (List.mem_cons_of_mem x hy))
  | @swap x y l =>
    simp only [List.foldr_cons]
    by_cases hxy : x = y
    · subst hxy; rfl
    · have hxI : x ∈ I := hmem x (by simp)
      have hyI : y ∈ I := hmem y (by simp)
      obtain ⟨h1, h2⟩ := isNonconsecutive_iff.mp hI hxI hyI hxy
      exact ufrDelta_comm_of_nonconsecutive h2 h1 (foldr_ufrDelta_mem_ufr l hα)
  | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁ ih₂ =>
    exact (ih₁ hmem).trans (ih₂ fun x hx ↦ hmem x (h₁₂.symm.mem_iff.mp hx))

/-- For a nonconsecutive subset `I`, folding `ufrDelta` over any permutation of `I.sort (· ≤ ·)`
yields `ufrDeltaSet I α`. -/
theorem ufrDeltaSet_eq_foldr_of_perm {n : ℕ} {I : Finset (Fin (n - 1))}
    (hI : IsNonconsecutive I) {L : List (Fin (n - 1))} (hperm : I.sort (· ≤ ·) ~ L)
    {α : Fin n → Fin n} (hα : IsUnitFubiniRanking α) :
    ufrDeltaSet I α = L.foldr ufrDelta α := by
  rw [ufrDeltaSet_def]
  exact foldr_ufrDelta_eq_of_perm hI hperm (fun x hx ↦ (Finset.mem_sort _).mp hx) hα

/-- Inserting an element `i ∉ I` into a nonconsecutive finset `I` satisfies
`ufrDeltaSet (insert i I) α = ufrDelta i (ufrDeltaSet I α)` for any `α ∈ UFR_n`. -/
theorem ufrDeltaSet_insert_of_isNonconsecutive {n : ℕ} {i : Fin (n - 1)}
    {I : Finset (Fin (n - 1))} (hi : i ∉ I) (hI : IsNonconsecutive (insert i I))
    {α : Fin n → Fin n} (hα : IsUnitFubiniRanking α) :
    ufrDeltaSet (insert i I) α = ufrDelta i (ufrDeltaSet I α) := by
  rw [ufrDeltaSet_def, ufrDeltaSet_def]
  have hperm : (insert i I).sort (· ≤ ·) ~ i :: I.sort (· ≤ ·) := by
    rw [← Multiset.coe_eq_coe]
    change ↑((insert i I).sort (· ≤ ·)) = i ::ₘ ↑(I.sort (· ≤ ·))
    rw [Finset.sort_eq, Finset.sort_eq, Finset.insert_val_of_notMem hi]
  simpa only [List.foldr_cons] using
    foldr_ufrDelta_eq_of_perm hI hperm (fun j hj ↦ (Finset.mem_sort _).mp hj) hα

/-- For any `I : Finset (Fin (n - 1))` and unit Fubini ranking `α`, `ufrDeltaSet I α` is a
unit Fubini ranking. -/
theorem isUnitFubiniRanking_ufrDeltaSet {n : ℕ} (I : Finset (Fin (n - 1)))
    {α : Fin n → Fin n} (hα : IsUnitFubiniRanking α) :
    IsUnitFubiniRanking (ufrDeltaSet I α) := by
  rw [ufrDeltaSet_def]
  exact foldr_ufrDelta_mem_ufr _ hα

/-- For any `I : Finset (Fin (n - 1))` (in particular, any nonconsecutive subset) and
permutation `π : Equiv.Perm (Fin n)`, `ufrDeltaSet I ⇑π ∈ unitFubiniRankings n`. -/
theorem ufrDeltaSet_mem_unitFubiniRankings {n : ℕ} (I : Finset (Fin (n - 1)))
    (π : Equiv.Perm (Fin n)) :
    ufrDeltaSet I ⇑π ∈ unitFubiniRankings n :=
  mem_unitFubiniRankings.mpr (isUnitFubiniRanking_ufrDeltaSet I (isUnitFubiniRanking_perm π))

private lemma eq_of_strandSucc_eq {n : ℕ} {a b : Fin (n - 1)}
    (h : strandSucc a = strandSucc b) : a = b :=
  Fin.ext (Nat.succ.inj (by simpa [val_strandSucc] using congrArg Fin.val h))

/-- Pointwise evaluation and preference multiplicities of `ufrDeltaSet I ⇑π` when `I` is
nonconsecutive. -/
theorem prefCount_ufrDeltaSet_perm {n : ℕ} {I : Finset (Fin (n - 1))} (hI : IsNonconsecutive I)
    (π : Equiv.Perm (Fin n)) :
    (∀ k : Fin n,
      ufrDeltaSet I ⇑π k =
        if h : ∃ i ∈ I, π k = strandSucc i then
          strand (Classical.choose h)
        else π k) ∧
      (∀ i ∈ I, prefCount (ufrDeltaSet I ⇑π) (strand i) = 2 ∧
        prefCount (ufrDeltaSet I ⇑π) (strandSucc i) = 0) ∧
      (∀ v : Fin n, (∀ i ∈ I, v ≠ strand i ∧ v ≠ strandSucc i) →
        prefCount (ufrDeltaSet I ⇑π) v = 1) := by
  induction I using Finset.induction with
  | empty =>
    refine ⟨fun k ↦ by simp, fun i hi ↦ by simp at hi, fun v _ ↦ by
      rw [ufrDeltaSet_empty]; exact prefCount_coe_perm π v⟩
  | insert i₀ I hi₀ ih =>
    have hI_sub : IsNonconsecutive I := hI.subset (Finset.subset_insert i₀ I)
    obtain ⟨ih_eval, ih_mem, ih_not⟩ := ih hI_sub
    have hins := ufrDeltaSet_insert_of_isNonconsecutive hi₀ hI (isUnitFubiniRanking_perm π)
    have hnot_cond : ¬ ((∃ p : Fin n, p.1 + 1 = i₀.1 ∧ prefCount (ufrDeltaSet I ⇑π) p = 2) ∨
        prefCount (ufrDeltaSet I ⇑π) (strand i₀) = 2 ∨
        prefCount (ufrDeltaSet I ⇑π) (strandSucc i₀) = 2) := by
      have hadj : ∀ j ∈ I, (i₀ : ℕ) + 1 ≠ (j : ℕ) ∧ (j : ℕ) + 1 ≠ (i₀ : ℕ) := fun j hj ↦
        isNonconsecutive_iff.mp hI (Finset.mem_insert_self i₀ I)
          (Finset.mem_insert_of_mem hj) (fun h ↦ hi₀ (h ▸ hj))
      have hcnt1 : prefCount (ufrDeltaSet I ⇑π) (strand i₀) = 1 :=
        ih_not (strand i₀) fun j hj ↦ by
          obtain ⟨h1, h2⟩ := hadj j hj
          have hij : i₀ ≠ j := fun h ↦ hi₀ (h ▸ hj)
          simp only [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]
          exact ⟨Fin.val_ne_of_ne hij, h2.symm⟩
      have hcnt2 : prefCount (ufrDeltaSet I ⇑π) (strandSucc i₀) = 1 :=
        ih_not (strandSucc i₀) fun j hj ↦ by
          obtain ⟨h1, h2⟩ := hadj j hj
          have hij : i₀ ≠ j := fun h ↦ hi₀ (h ▸ hj)
          simp only [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]
          exact ⟨h1, fun h ↦ hij (Fin.ext (Nat.succ.inj h))⟩
      rintro (⟨p, hp1, hp2⟩ | h1 | h2)
      · by_cases hp_in : ∃ j ∈ I, p = strand j
        · obtain ⟨j, hj, rfl⟩ := hp_in
          exact ((hadj j hj).2 (by simpa using hp1)).elim
        · have hp_one : prefCount (ufrDeltaSet I ⇑π) p = 1 := by
            by_cases hp_s : ∃ j ∈ I, p = strandSucc j
            · obtain ⟨j, hj, rfl⟩ := hp_s; have := (ih_mem j hj).2; omega
            · exact ih_not p fun j hj ↦ ⟨fun h ↦ hp_in ⟨j, hj, h⟩, fun h ↦ hp_s ⟨j, hj, h⟩⟩
          omega
      · omega
      · omega
    have hpc := prefCount_ufrDelta_of_not_cond
      (isUnitFubiniRanking_ufrDeltaSet I (isUnitFubiniRanking_perm π)) hnot_cond
    have hdelta_val : ufrDelta i₀ (ufrDeltaSet I ⇑π) =
        fun k ↦ if ufrDeltaSet I ⇑π k = strandSucc i₀ then strand i₀ else ufrDeltaSet I ⇑π k := by
      rw [ufrDelta_def]; split_ifs; rfl
    refine ⟨fun k ↦ ?_, fun i hi ↦ ?_, fun v hv ↦ ?_⟩
    · rw [hins, hdelta_val]; dsimp only
      by_cases hk₀ : π k = strandSucc i₀
      · have hcond_ins : ∃ i ∈ insert i₀ I, π k = strandSucc i :=
          ⟨i₀, Finset.mem_insert_self i₀ I, hk₀⟩
        have hch : Classical.choose hcond_ins = i₀ :=
          eq_of_strandSucc_eq ((Classical.choose_spec hcond_ins).2.symm.trans hk₀)
        have hk_not_I : ¬ ∃ i ∈ I, π k = strandSucc i := by
          rintro ⟨j, hj, hkj⟩
          exact hi₀ (eq_of_strandSucc_eq (hkj.symm.trans hk₀) ▸ hj)
        have heval_k : ufrDeltaSet I ⇑π k = strandSucc i₀ := by
          rw [ih_eval k, dite_eq_right_iff.mpr fun h ↦ absurd h hk_not_I, hk₀]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd heval_k h,
          dite_eq_left_of_eq_true (eq_true hcond_ins), hch]
      · by_cases hkI : ∃ i ∈ I, π k = strandSucc i
        · have hcond_ins : ∃ i ∈ insert i₀ I, π k = strandSucc i :=
            let ⟨j, hj, hkj⟩ := hkI; ⟨j, Finset.mem_insert_of_mem hj, hkj⟩
          have hch_ins : Classical.choose hcond_ins = Classical.choose hkI :=
            eq_of_strandSucc_eq
              ((Classical.choose_spec hcond_ins).2.symm.trans (Classical.choose_spec hkI).2)
          have heval_k : ufrDeltaSet I ⇑π k = strand (Classical.choose hkI) := by
            rw [ih_eval k, dite_eq_left_of_eq_true (eq_true hkI)]
          have hne_s0 : strand (Classical.choose hkI) ≠ strandSucc i₀ := by
            set c := Classical.choose hkI
            have hc_mem : c ∈ I := (Classical.choose_spec hkI).1
            have h2 := (isNonconsecutive_iff.mp hI (Finset.mem_insert_self i₀ I)
              (Finset.mem_insert_of_mem hc_mem) (fun h ↦ hi₀ (h ▸ hc_mem))).1
            simp only [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]
            exact fun heq ↦ h2 heq.symm
          rw [heval_k, ite_eq_right_iff.mpr fun h ↦ absurd h hne_s0,
            dite_eq_left_of_eq_true (eq_true hcond_ins), hch_ins]
        · have hk_not_ins : ¬ ∃ i ∈ insert i₀ I, π k = strandSucc i := by
            rintro ⟨j, hj, hkj⟩
            rcases Finset.mem_insert.mp hj with rfl | hjI
            · exact hk₀ hkj
            · exact hkI ⟨j, hjI, hkj⟩
          rw [ih_eval k, dite_eq_right_iff.mpr fun h ↦ absurd h hkI,
            ite_eq_right_iff.mpr fun h ↦ absurd h hk₀,
            dite_eq_right_iff.mpr fun h ↦ absurd h hk_not_ins]
    · rw [hins]
      rcases Finset.mem_insert.mp hi with rfl | hiI
      · exact ⟨hpc.1, hpc.2.1⟩
      · have hne_ii : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hiI)
        have h12 := isNonconsecutive_iff.mp hI (Finset.mem_insert_of_mem hiI)
          (Finset.mem_insert_self i₀ I) hne_ii
        have hsi_1 : strand i ≠ strand i₀ := fun h ↦ hne_ii (Fin.ext (by
          have hv := congrArg Fin.val h; simp only [val_strand] at hv; exact hv))
        have hsi_2 : strand i ≠ strandSucc i₀ := fun h ↦ h12.2 (by
          have hv := congrArg Fin.val h
          simp only [val_strand, val_strandSucc] at hv
          exact hv.symm)
        have hssi_1 : strandSucc i ≠ strand i₀ := fun h ↦ h12.1 (by
          have hv := congrArg Fin.val h; simp only [val_strand, val_strandSucc] at hv; exact hv)
        have hssi_2 : strandSucc i ≠ strandSucc i₀ := strandSucc_ne_strandSucc hne_ii
        rw [hpc.2.2 _ hsi_1 hsi_2, hpc.2.2 _ hssi_1 hssi_2]
        exact ih_mem i hiI
    · rw [hins]
      have hv₀ := hv i₀ (Finset.mem_insert_self i₀ I)
      rw [hpc.2.2 v hv₀.1 hv₀.2]
      exact ih_not v fun j hj ↦ hv j (Finset.mem_insert_of_mem hj)

/-- For nonconsecutive `I`, the indices `i : Fin (n - 1)` where `strand i` appears twice in
`ufrDeltaSet I ⇑π` are precisely `I`. -/
@[simp]
theorem filter_prefCount_eq_two_ufrDeltaSet_perm {n : ℕ} {I : Finset (Fin (n - 1))}
    (hI : IsNonconsecutive I) (π : Equiv.Perm (Fin n)) :
    Finset.univ.filter (fun i : Fin (n - 1) ↦
      prefCount (ufrDeltaSet I ⇑π) (strand i) = 2) = I := by
  have hpc := prefCount_ufrDeltaSet_perm hI π
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h2 ↦ ?_, fun hi ↦ (hpc.2.1 i hi).1⟩
  by_contra hi_not
  by_cases hadj : ∃ j ∈ I, strand i = strandSucc j
  · obtain ⟨j, hj, heq⟩ := hadj
    have := (hpc.2.1 j hj).2
    rw [← heq] at this; omega
  · have hne : ∀ j ∈ I, strand i ≠ strand j ∧ strand i ≠ strandSucc j := fun j hj ↦
      ⟨fun h ↦ hi_not (Fin.ext (by simpa [val_strand] using congrArg Fin.val h) ▸ hj),
       fun h ↦ hadj ⟨j, hj, h⟩⟩
    have := hpc.2.2 (strand i) hne
    omega

/-- For nonconsecutive `I` and `i ∈ I`, `ufrDeltaSet I ⇑π` evaluates to `strand i` at
`π⁻¹ (strand i)`. -/
theorem ufrDeltaSet_perm_apply_of_mem_strand {n : ℕ} {I : Finset (Fin (n - 1))}
    (hI : IsNonconsecutive I) (π : Equiv.Perm (Fin n)) {i : Fin (n - 1)} (hi : i ∈ I)
    {k : Fin n} (hk : π k = strand i) :
    ufrDeltaSet I ⇑π k = strand i := by
  have hno : ¬ ∃ j ∈ I, π k = strandSucc j := by
    rintro ⟨j, hj, hkj⟩
    rw [hk] at hkj
    have hij : i ≠ j := fun h ↦ by subst h; exact strand_ne_strandSucc i hkj
    have h1 := (isNonconsecutive_iff.mp hI hi hj hij).2
    have hv := congrArg Fin.val hkj
    simp only [val_strand, val_strandSucc] at hv
    exact h1 hv.symm
  rw [(prefCount_ufrDeltaSet_perm hI π).1 k, dite_eq_right_iff.mpr fun h ↦ absurd h hno, hk]

/-- For nonconsecutive `I` and `i ∈ I`, `ufrDeltaSet I ⇑π` evaluates to `strand i` at
`π⁻¹ (strandSucc i)`. -/
theorem ufrDeltaSet_perm_apply_of_mem_strandSucc {n : ℕ} {I : Finset (Fin (n - 1))}
    (hI : IsNonconsecutive I) (π : Equiv.Perm (Fin n)) {i : Fin (n - 1)} (hi : i ∈ I)
    {k : Fin n} (hk : π k = strandSucc i) :
    ufrDeltaSet I ⇑π k = strand i := by
  have hex : ∃ j ∈ I, π k = strandSucc j := ⟨i, hi, hk⟩
  rw [(prefCount_ufrDeltaSet_perm hI π).1 k, dite_eq_left_of_eq_true (eq_true hex)]
  congr 1
  exact eq_of_strandSucc_eq ((Classical.choose_spec hex).2.symm.trans hk)

/-- For nonconsecutive `I` and `k` whose image `π k` is not `strandSucc i` for any `i ∈ I`,
`ufrDeltaSet I ⇑π k = π k`. -/
theorem ufrDeltaSet_perm_apply_of_not_adj {n : ℕ} {I : Finset (Fin (n - 1))}
    (hI : IsNonconsecutive I) (π : Equiv.Perm (Fin n)) {k : Fin n}
    (hk : ∀ i ∈ I, π k ≠ strandSucc i) :
    ufrDeltaSet I ⇑π k = π k := by
  have hno : ¬ ∃ i ∈ I, π k = strandSucc i := by rintro ⟨i, hi, hki⟩; exact hk i hi hki
  rw [(prefCount_ufrDeltaSet_perm hI π).1 k, dite_eq_right_iff.mpr fun h ↦ absurd h hno]

/-- The distinct ranks attained by `ufrDeltaSet I ⇑π` for nonconsecutive `I` are precisely
`Finset.univ \ I.image strandSucc`. -/
theorem image_ufrDeltaSet_perm {n : ℕ} {I : Finset (Fin (n - 1))} (hI : IsNonconsecutive I)
    (π : Equiv.Perm (Fin n)) :
    Finset.univ.image (ufrDeltaSet I ⇑π) = Finset.univ \ I.image strandSucc := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff]
  have hpc := prefCount_ufrDeltaSet_perm hI π
  constructor
  · rintro ⟨k, rfl⟩ ⟨i, hi, heq⟩
    have hcnt0 := (hpc.2.1 i hi).2
    rw [prefCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hcnt0
    exact hcnt0 k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq.symm⟩)
  · intro hv
    have hpos : 0 < prefCount (ufrDeltaSet I ⇑π) v := by
      by_cases h1 : ∃ i ∈ I, v = strand i
      · obtain ⟨i, hi, rfl⟩ := h1; rw [(hpc.2.1 i hi).1]; decide
      · have hv_ne : ∀ i ∈ I, v ≠ strand i ∧ v ≠ strandSucc i := fun i hi ↦
          ⟨fun h ↦ h1 ⟨i, hi, h⟩, fun h ↦ hv ⟨i, hi, h.symm⟩⟩
        rw [hpc.2.2 v hv_ne]; exact Nat.one_pos
    rw [prefCount_def, Finset.card_pos] at hpos
    obtain ⟨k, hk⟩ := hpos
    exact ⟨k, (Finset.mem_filter.mp hk).2⟩

/-- For nonconsecutive `I` and any permutation `π : Equiv.Perm (Fin n)`, the number of
distinct ranks of `ufrDeltaSet I ⇑π` plus `I.card` equals `n`. -/
theorem card_image_ufrDeltaSet_perm_add {n : ℕ} {I : Finset (Fin (n - 1))}
    (hI : IsNonconsecutive I) (π : Equiv.Perm (Fin n)) :
    (Finset.univ.image (ufrDeltaSet I ⇑π)).card + I.card = n := by
  rw [image_ufrDeltaSet_perm hI π]
  have hsub : I.image strandSucc ⊆ Finset.univ := Finset.subset_univ _
  have hcard_img : (I.image strandSucc).card = I.card :=
    Finset.card_image_of_injective I fun _ _ h ↦ eq_of_strandSucc_eq h
  have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_univ, Fintype.card_fin, hcard_img] at hcard_sdiff
  exact hcard_sdiff

/-- For every `n ≥ 2`, there exists a non-bijective unit Fubini ranking in `UFR_n` (with
a repeated rank). -/
theorem exists_ufr_not_bijective_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ α ∈ unitFubiniRankings n, ∃ v : Fin n, prefCount α v = 2 := by
  let i0 : Fin (n - 1) := ⟨0, by omega⟩
  refine ⟨ufrDeltaSet {i0} ⇑(1 : Equiv.Perm (Fin n)),
    ufrDeltaSet_mem_unitFubiniRankings _ 1, strand i0, ?_⟩
  exact ((prefCount_ufrDeltaSet_perm (isNonconsecutive_singleton i0) 1).2.1 i0
    (Finset.mem_singleton_self i0)).1

end DeltaSetOperators

end Papers.arxiv_2306_14734
