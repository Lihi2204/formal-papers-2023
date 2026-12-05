module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "Dual of the Hopf Algebra
   Consisting of the Adjacency Matrices", arXiv:2309.05009 (v1),
   https://arxiv.org/abs/2309.05009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05009/README.md.
-/

public import Papers.arxiv_2309_05009.ErrataHopfLit

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Source Discrepancy in Equation (2.14) (`arXiv:2309.05009v1`, Non-Coassociativity on `P₄`)

Formalizes the standard-Lean-axioms-only counterexample for Equation (2.14) of Zhou Mai
(`arXiv:2309.05009v1`, `main.tex`:1669–1673):

5. **Equation (2.14)** (`main.tex`:1669–1673): summing `Δ_lit` over proper subsets `I ⊂ [m],
   I ≠ [m]` omits the spanning two-block partition `{{0, 1}, {2, 3}}` on `P_4`, violating
   coassociativity (`(1 ⊗ Δ_lit) Δ_lit {P_4} ≠ (Δ_lit ⊗ 1) Δ_lit {P_4}`, yielding `6 ≠ 4` at
   `f_{K_2} ⊗ f_{K_2} ⊗ f_{K_2}` in `erratum_eq_2_14_coassoc_fails_P4`).
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators TensorProduct

/-! ### 5. Equation (2.14) (`main.tex`:1669–1673): `I = [m]` omission breaks coassoc on `P₄` -/

private lemma adjP4_noIsolated_mem {B : Finset (Fin 4)} (hBne : B.Nonempty)
    (hB : (adjP4.submat B).NoIsolated) :
    B ∈ ({({0, 1} : Finset (Fin 4)), {1, 2}, {2, 3}, {0, 1, 2}, {1, 2, 3}, Finset.univ} :
      Finset (Finset (Fin 4))) := by
  have hno := (SymMat.noIsolated_iff (adjP4.submat B)).mp hB
  have h01 : (0 : Fin 4) ∈ B → (1 : Fin 4) ∈ B := fun h ↦ by
    obtain ⟨⟨v, hvB⟩, hv⟩ := hno ⟨0, h⟩
    have hv0 : 0 < adjP4.mat 0 v := hv
    rw [adjP4_mat] at hv0
    fin_cases v <;> first | exact hvB | (exfalso; revert hv0; decide)
  have h32 : (3 : Fin 4) ∈ B → (2 : Fin 4) ∈ B := fun h ↦ by
    obtain ⟨⟨v, hvB⟩, hv⟩ := hno ⟨3, h⟩
    have hv3 : 0 < adjP4.mat 3 v := hv
    rw [adjP4_mat] at hv3
    fin_cases v <;> first | exact hvB | (exfalso; revert hv3; decide)
  have h102 : (1 : Fin 4) ∈ B → (0 : Fin 4) ∈ B ∨ (2 : Fin 4) ∈ B := fun h ↦ by
    obtain ⟨⟨v, hvB⟩, hv⟩ := hno ⟨1, h⟩
    have hv1 : 0 < adjP4.mat 1 v := hv
    rw [adjP4_mat] at hv1
    fin_cases v <;>
      first | exact Or.inl hvB | exact Or.inr hvB | (exfalso; revert hv1; decide)
  have h213 : (2 : Fin 4) ∈ B → (1 : Fin 4) ∈ B ∨ (3 : Fin 4) ∈ B := fun h ↦ by
    obtain ⟨⟨v, hvB⟩, hv⟩ := hno ⟨2, h⟩
    have hv2 : 0 < adjP4.mat 2 v := hv
    rw [adjP4_mat] at hv2
    fin_cases v <;>
      first | exact Or.inl hvB | exact Or.inr hvB | (exfalso; revert hv2; decide)
  by_cases h0 : (0 : Fin 4) ∈ B <;> by_cases h1 : (1 : Fin 4) ∈ B <;>
    by_cases h2 : (2 : Fin 4) ∈ B <;> by_cases h3 : (3 : Fin 4) ∈ B
  · simp [show B = Finset.univ by ext x; fin_cases x <;> simp [h0, h1, h2, h3]]
  · simp [show B = {0, 1, 2} by ext x; fin_cases x <;> simp [h0, h1, h2, h3]]
  · exact absurd (h32 h3) h2
  · simp [show B = {0, 1} by ext x; fin_cases x <;> simp [h0, h1, h2, h3]]
  · exact absurd (h01 h0) h1
  · exact absurd (h01 h0) h1
  · exact absurd (h01 h0) h1
  · exact absurd (h01 h0) h1
  · simp [show B = {1, 2, 3} by ext x; fin_cases x <;> simp [h0, h1, h2, h3]]
  · simp [show B = {1, 2} by ext x; fin_cases x <;> simp [h0, h1, h2, h3]]
  · exact absurd (h32 h3) h2
  · rcases h102 h1 with h | h <;> contradiction
  · simp [show B = {2, 3} by ext x; fin_cases x <;> simp [h0, h1, h2, h3]]
  · rcases h213 h2 with h | h <;> contradiction
  · exact absurd (h32 h3) h2
  · obtain ⟨x, hx⟩ := hBne; fin_cases x <;> contradiction

private def p4P01 : PartialPartition (Finset.univ : Finset (Fin 4)) :=
  SymMat.singletonPartialPartition {0, 1} (by simp)
private def p4P12 : PartialPartition (Finset.univ : Finset (Fin 4)) :=
  SymMat.singletonPartialPartition {1, 2} (by simp)
private def p4P23 : PartialPartition (Finset.univ : Finset (Fin 4)) :=
  SymMat.singletonPartialPartition {2, 3} (by simp)
private def p4P012 : PartialPartition (Finset.univ : Finset (Fin 4)) :=
  SymMat.singletonPartialPartition {0, 1, 2} (by simp)
private def p4P123 : PartialPartition (Finset.univ : Finset (Fin 4)) :=
  SymMat.singletonPartialPartition {1, 2, 3} (by simp)
private def p4P01_23 : PartialPartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0, 1}, {2, 3}}
  subset_base _ _ := Finset.subset_univ _
  nonempty_of_mem _ hB := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB; rcases hB with rfl | rfl <;> simp
  pairwiseDisjoint B₁ h₁ B₂ h₂ hne := by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      first | exact (hne rfl).elim | exact by decide

private def p4_pair_iso (a b : Fin 4) (hab : a ≠ b) (h1 : adjP4.mat a b = 1) :
    MatrixIso (adjP4.submat {a, b}) adjK2 :=
  isoAdjK2_of_two ⟨a, by simp⟩ ⟨b, by simp⟩ (fun h ↦ hab (congrArg Subtype.val h))
    (fun x ↦ by
      rcases x with ⟨x, hx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp)
    (by simpa [SymMat.submat_mat] using h1)

private def p4_triple_iso (a b c : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : adjP4.mat a b = 1) (h2 : adjP4.mat b c = 1) (h0 : adjP4.mat a c = 0) :
    MatrixIso (adjP4.submat {a, b, c}) adjP3 :=
  isoAdjP3_of_three ⟨a, by simp⟩ ⟨b, by simp⟩ ⟨c, by simp⟩
    (fun h ↦ hab (congrArg Subtype.val h)) (fun h ↦ hbc (congrArg Subtype.val h))
    (fun h ↦ hac (congrArg Subtype.val h))
    (fun x ↦ by
      rcases x with ⟨x, hx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp)
    (by simpa [SymMat.submat_mat] using h1)
    (by simpa [SymMat.submat_mat] using h2)
    (by simpa [SymMat.submat_mat] using h0)

private lemma adjP4_admFinset_nontrivial_mem {P : adjP4.admFinset}
    (hne : P.1.parts.Nonempty) (hnu : P.1.parts ≠ {Finset.univ}) :
    P.1 = p4P01 ∨ P.1 = p4P12 ∨ P.1 = p4P23 ∨ P.1 = p4P012 ∨ P.1 = p4P123 ∨
      P.1 = p4P01_23 := by
  have hAdm := (SymMat.isAdm_iff adjP4 P.1).mp (SymMat.mem_admFinset_iff.mp P.2)
  have hmem : ∀ B ∈ P.1.parts,
      B = {0, 1} ∨ B = {1, 2} ∨ B = {2, 3} ∨ B = {0, 1, 2} ∨ B = {1, 2, 3} ∨
        B = Finset.univ := fun B hB ↦ by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      adjP4_noIsolated_mem (P.1.nonempty_of_mem B hB) (hAdm B hB).noIsolated
  have hnoU : Finset.univ ∉ P.1.parts := fun hu ↦ hnu (by
    ext C; rw [Finset.mem_singleton]
    refine ⟨fun hC ↦ ?_, fun hC ↦ hC ▸ hu⟩
    obtain ⟨x, hx⟩ := P.1.nonempty_of_mem C hC
    exact P.1.eq_of_subset_parts (Finset.singleton_nonempty x) hC hu
      (Finset.singleton_subset_iff.mpr hx) (Finset.subset_univ _))
  have hsing_hit : ∀ B ∈ P.1.parts, (1 : Fin 4) ∈ B → (2 : Fin 4) ∈ B → P.1.parts = {B} :=
    fun B hB h1 h2 ↦ by
      ext C; rw [Finset.mem_singleton]
      refine ⟨fun hC ↦ ?_, fun hC ↦ hC ▸ hB⟩
      rcases hmem C hC with rfl | rfl | rfl | rfl | rfl | rfl
      · exact P.1.eq_of_subset_parts (Finset.singleton_nonempty (1 : Fin 4)) hC hB
          (Finset.singleton_subset_iff.mpr (by decide)) (Finset.singleton_subset_iff.mpr h1)
      · exact P.1.eq_of_subset_parts (Finset.singleton_nonempty (1 : Fin 4)) hC hB
          (Finset.singleton_subset_iff.mpr (by decide)) (Finset.singleton_subset_iff.mpr h1)
      · exact P.1.eq_of_subset_parts (Finset.singleton_nonempty (2 : Fin 4)) hC hB
          (Finset.singleton_subset_iff.mpr (by decide)) (Finset.singleton_subset_iff.mpr h2)
      · exact P.1.eq_of_subset_parts (Finset.singleton_nonempty (1 : Fin 4)) hC hB
          (Finset.singleton_subset_iff.mpr (by decide)) (Finset.singleton_subset_iff.mpr h1)
      · exact P.1.eq_of_subset_parts (Finset.singleton_nonempty (1 : Fin 4)) hC hB
          (Finset.singleton_subset_iff.mpr (by decide)) (Finset.singleton_subset_iff.mpr h1)
      · exact absurd hC hnoU
  by_cases h12 : ({1, 2} : Finset (Fin 4)) ∈ P.1.parts
  · right; left
    exact PartialPartition.ext
      ((hsing_hit _ h12 (by simp) (by simp)).trans
        (SymMat.singletonPartialPartition_parts _ _).symm)
  · by_cases h012 : ({0, 1, 2} : Finset (Fin 4)) ∈ P.1.parts
    · right; right; right; left
      exact PartialPartition.ext ((hsing_hit _ h012 (by simp) (by simp)).trans
        (SymMat.singletonPartialPartition_parts _ _).symm)
    · by_cases h123 : ({1, 2, 3} : Finset (Fin 4)) ∈ P.1.parts
      · right; right; right; right; left
        exact PartialPartition.ext ((hsing_hit _ h123 (by simp) (by simp)).trans
          (SymMat.singletonPartialPartition_parts _ _).symm)
      · have hsub : P.1.parts ⊆ {{0, 1}, {2, 3}} := fun B hB ↦ by
          rcases hmem B hB with rfl | rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd hB h12
          · simp
          · exact absurd hB h012
          · exact absurd hB h123
          · exact absurd hB hnoU
        by_cases h01 : ({0, 1} : Finset (Fin 4)) ∈ P.1.parts <;>
          by_cases h23 : ({2, 3} : Finset (Fin 4)) ∈ P.1.parts
        · right; right; right; right; right; ext B
          simp only [p4P01_23, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hB ↦ by simpa using hsub hB, by rintro (rfl | rfl) <;> assumption⟩
        · left; ext B; simp only [p4P01, SymMat.singletonPartialPartition_parts,
            Finset.mem_singleton]
          refine ⟨fun hB ↦ ?_, fun hB ↦ hB ▸ h01⟩
          rcases Finset.mem_insert.mp (hsub hB) with rfl | hB'
          · rfl
          · exact absurd (Finset.mem_singleton.mp hB' ▸ hB) h23
        · right; right; left; ext B; simp only [p4P23, SymMat.singletonPartialPartition_parts,
            Finset.mem_singleton]
          refine ⟨fun hB ↦ ?_, fun hB ↦ hB ▸ h23⟩
          rcases Finset.mem_insert.mp (hsub hB) with rfl | hB'
          · exact absurd hB h01
          · exact Finset.mem_singleton.mp hB'
        · obtain ⟨B, hB⟩ := hne
          have hm := hsub hB; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> contradiction

private lemma adjP4_sing_quot_pair (I : Finset (Fin 4)) (hI : I.Nonempty)
    (hAdm : adjP4.IsAdm (SymMat.singletonPartialPartition I hI)) (hI2 : I.card = 2)
    (u v : Fin 4) (hu : u ∉ I) (hv : v ∉ I) (huv : u ≠ v) (hBu : ∑ x ∈ I, adjP4.mat x u = 1)
    (hcases : (∑ x ∈ I, adjP4.mat x v = 1 ∧ adjP4.mat u v = 0) ∨
      (∑ x ∈ I, adjP4.mat x v = 0 ∧ adjP4.mat u v = 1)) :
    adjP4.admQuotClass (SymMat.singletonPartialPartition I hI) = classP3 := by
  let P := SymMat.singletonPartialPartition I hI
  have hne : P.parts ≠ {Finset.univ} := fun h ↦ by
    rw [SymMat.singletonPartialPartition_parts] at h
    have hc := congrArg Finset.card (Finset.singleton_injective h); simp [hI2] at hc
  have hact := SymMat.activeVerts_eq_univ_of_isConn adjP4_isConn P hAdm hne
  have hsup : ∀ x : Fin 4, x ∈ P.support ↔ x ∈ I := fun x ↦ by
    simp [P, PartialPartition.mem_support_iff]
  let B₀ : P.parts := ⟨I, by simp [P]⟩
  let zB : adjP4.activeVerts P := ⟨Sum.inl B₀, hact.symm ▸ Finset.mem_univ _⟩
  let zu : adjP4.activeVerts P := ⟨Sum.inr ⟨u, (hsup u).not.mpr hu⟩, hact.symm ▸ Finset.mem_univ _⟩
  let zv : adjP4.activeVerts P := ⟨Sum.inr ⟨v, (hsup v).not.mpr hv⟩, hact.symm ▸ Finset.mem_univ _⟩
  have hBu' : zB ≠ zu := fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h)
  have hBv' : zB ≠ zv := fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h)
  have huv' : zu ≠ zv := fun h ↦ huv (congrArg Subtype.val (Sum.inr.inj (congrArg Subtype.val h)))
  have hcard : ∀ x : adjP4.activeVerts P, x = zB ∨ x = zu ∨ x = zv := fun ⟨z, _⟩ ↦ by
    cases z with
    | inl B =>
      left; apply Subtype.ext; apply congrArg Sum.inl; apply Subtype.ext
      exact Finset.mem_singleton.mp
        (by simpa only [P, SymMat.singletonPartialPartition_parts] using B.2)
    | inr w =>
      have hwI : w.1 ∉ I := (hsup w.1).not.mp w.2
      have hw : w.1 = u ∨ w.1 = v := by
        by_contra hnot; push Not at hnot
        have hsub : {u, v, w.1} ⊆ Iᶜ := fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simpa [Finset.mem_compl]
        have hc3 : ({u, v, w.1} : Finset (Fin 4)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair]
          · exact fun h ↦ hnot.2 h.symm
          · simp [huv, hnot.1.symm]
        have hle := Finset.card_le_card hsub
        rw [hc3, Finset.card_compl, Fintype.card_fin, hI2] at hle; omega
      rcases hw with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hmBu : (adjP4.contractAdm P).mat zB zu = 1 := by
    rw [SymMat.contractAdm_mat]; dsimp only [zB, zu]
    rw [SymMat.contractBlocks_mat_ne _ _ Sum.inl_ne_inr, blockFiber_inl, blockFiber_inr]
    dsimp only [B₀]; simp only [Finset.sum_singleton]; exact hBu
  rw [SymMat.admQuotClass_def, classP3_def, AdjClass.ofSymMat_eq_iff]
  rcases hcases with ⟨hBv, huv0⟩ | ⟨hBv, huv1⟩
  · have hmBv : (adjP4.contractAdm P).mat zB zv = 1 := by
      rw [SymMat.contractAdm_mat]; dsimp only [zB, zv]
      rw [SymMat.contractBlocks_mat_ne _ _ Sum.inl_ne_inr, blockFiber_inl, blockFiber_inr]
      dsimp only [B₀]; simp only [Finset.sum_singleton]; exact hBv
    have hmuv : (adjP4.contractAdm P).mat zu zv = 0 := by
      rw [SymMat.contractAdm_mat]; dsimp only [zu, zv]
      rw [SymMat.contractBlocks_mat_inr_inr]; exact huv0
    exact ⟨isoAdjP3_of_three zu zB zv hBu'.symm hBv' huv'
      (fun x ↦ by rcases hcard x with h | h | h <;> tauto)
      ((adjP4.contractAdm P).mat_symm _ _ ▸ hmBu) hmBv hmuv⟩
  · have hmBv : (adjP4.contractAdm P).mat zB zv = 0 := by
      rw [SymMat.contractAdm_mat]; dsimp only [zB, zv]
      rw [SymMat.contractBlocks_mat_ne _ _ Sum.inl_ne_inr, blockFiber_inl, blockFiber_inr]
      dsimp only [B₀]; simp only [Finset.sum_singleton]; exact hBv
    have hmuv : (adjP4.contractAdm P).mat zu zv = 1 := by
      rw [SymMat.contractAdm_mat]; dsimp only [zu, zv]
      rw [SymMat.contractBlocks_mat_inr_inr]; exact huv1
    exact ⟨isoAdjP3_of_three zB zu zv hBu' huv' hBv' hcard hmBu hmuv hmBv⟩

private lemma adjP4_sing_quot_triple (I : Finset (Fin 4)) (hI : I.Nonempty)
    (hAdm : adjP4.IsAdm (SymMat.singletonPartialPartition I hI)) (hI3 : I.card = 3)
    (u : Fin 4) (hu : u ∉ I) (hBu : ∑ x ∈ I, adjP4.mat x u = 1) :
    adjP4.admQuotClass (SymMat.singletonPartialPartition I hI) = classK2 := by
  let P := SymMat.singletonPartialPartition I hI
  have hne : P.parts ≠ {Finset.univ} := fun h ↦ by
    rw [SymMat.singletonPartialPartition_parts] at h
    have hc := congrArg Finset.card (Finset.singleton_injective h); simp [hI3] at hc
  have hact := SymMat.activeVerts_eq_univ_of_isConn adjP4_isConn P hAdm hne
  have hsup : ∀ x : Fin 4, x ∈ P.support ↔ x ∈ I := fun x ↦ by
    simp [P, PartialPartition.mem_support_iff]
  let B₀ : P.parts := ⟨I, by simp [P]⟩
  let a : adjP4.activeVerts P := ⟨Sum.inl B₀, hact.symm ▸ Finset.mem_univ _⟩
  let b : adjP4.activeVerts P := ⟨Sum.inr ⟨u, (hsup u).not.mpr hu⟩, hact.symm ▸ Finset.mem_univ _⟩
  have hab : a ≠ b := fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h)
  have hcard : ∀ x : adjP4.activeVerts P, x = a ∨ x = b := fun ⟨z, _⟩ ↦ by
    cases z with
    | inl B =>
      left; apply Subtype.ext; apply congrArg Sum.inl; apply Subtype.ext
      exact Finset.mem_singleton.mp
        (by simpa only [P, SymMat.singletonPartialPartition_parts] using B.2)
    | inr w =>
      right; apply Subtype.ext; apply congrArg Sum.inr; apply Subtype.ext
      have hwI : w.1 ∉ I := (hsup w.1).not.mp w.2
      by_contra hwu
      have hsub : {u, w.1} ⊆ Iᶜ := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simpa [Finset.mem_compl]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hwu), Finset.card_compl, Fintype.card_fin, hI3] at hle; omega
  have hab1 : (adjP4.contractAdm P).mat a b = 1 := by
    rw [SymMat.contractAdm_mat]; dsimp only [a, b]
    rw [SymMat.contractBlocks_mat_ne _ _ Sum.inl_ne_inr, blockFiber_inl, blockFiber_inr]
    dsimp only [B₀]; simp only [Finset.sum_singleton]; exact hBu
  rw [SymMat.admQuotClass_def, classK2_def, AdjClass.ofSymMat_eq_iff]
  exact ⟨isoAdjK2_of_two a b hab hcard hab1⟩

private lemma adjP4_contractSingle_isConn {I : Finset (Fin 4)} (hIne : I.Nonempty)
    (hInu : I ≠ Finset.univ) : (adjP4.contractSingle I).IsConn := by
  let P := SymMat.singletonPartialPartition I hIne
  obtain ⟨x, hx⟩ : ∃ x : Fin 4, x ∉ I := by
    by_contra h; push Not at h; exact hInu (Finset.eq_univ_iff_forall.mpr h)
  have hsup : x ∉ P.support := by simp [P, PartialPartition.mem_support_iff, hx]
  let B₀ : P.parts := ⟨I, by simp [P]⟩
  have hnt : Nontrivial (BlockQuotVert P) := ⟨⟨Sum.inl B₀, Sum.inr ⟨x, hsup⟩, Sum.inl_ne_inr⟩⟩
  have hPB : (adjP4.contractBlocks P).IsConn := by
    rw [SymMat.isConn_iff]
    refine ⟨hnt, ⟨fun z₁ z₂ ↦ ?_⟩⟩
    obtain ⟨u, hu⟩ := blockFiber_nonempty P z₁
    obtain ⟨v, hv⟩ := blockFiber_nonempty P z₂
    have h1 := (mem_blockFiber_iff P u z₁).mp hu
    have h2 := (mem_blockFiber_iff P v z₂).mp hv
    rw [← h1, ← h2]
    exact reachable_contractBlocks_of_reachable adjP4 P
      (((SymMat.isConn_iff adjP4).mp adjP4_isConn).2.preconnected u v)
  exact (adjP4.contractSingleIsoBlocks I hIne).isConn_iff.mpr hPB

/-- Literal Equation (2.14) proper-subset coproduct expansion (`main.tex`:1669–1673) explicitly
for `P₄`, summing `{M_I} ⊗ {M / M_I}` over all proper nonempty `I ⊂ Fin 4` with
`(adjP4.submat I).NoIsolated`. -/
noncomputable def p4LitSubsetComul : HAdj ⊗[ℂ] HAdj := by
  classical
  exact
    let eP4 := HAdj.single classP4 1
    eP4 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] eP4 +
      ∑ I ∈ ((Finset.univ : Finset (Finset (Fin 4))).filter
          (fun I ↦ I.Nonempty ∧ I ≠ Finset.univ ∧ (adjP4.submat I).NoIsolated)).attach,
        HAdj.single (AdjClass.ofSymMat (adjP4.submat I.1)
            (Finset.mem_filter.mp I.2).2.2.2) 1 ⊗ₜ[ℂ]
          HAdj.single (AdjClass.ofSymMat (adjP4.contractSingle I.1)
            (adjP4_contractSingle_isConn (Finset.mem_filter.mp I.2).2.1
              (Finset.mem_filter.mp I.2).2.2.1).noIsolated) 1

private lemma comul_classP4 :
    let eP4 := HAdj.single classP4 1
    let eP3 := HAdj.single classP3 1
    let eK2 := HAdj.single classK2 1
    comulLitAlgHom eP4 = eP4 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] eP4 +
        (3 : ℂ) • (eK2 ⊗ₜ[ℂ] eP3) + (2 : ℂ) • (eP3 ⊗ₜ[ℂ] eK2) ∧
      comulAdjAlgHom eP4 = comulLitAlgHom eP4 +
        HAdj.single (classK2 * classK2) 1 ⊗ₜ[ℂ] eK2 ∧
      p4LitSubsetComul = comulLitAlgHom eP4 := by
  classical
  intro eP4 eP3 eK2
  have i01 := p4_pair_iso 0 1 (by decide) (by rw [adjP4_mat]; decide)
  have i12 := p4_pair_iso 1 2 (by decide) (by rw [adjP4_mat]; decide)
  have i23 := p4_pair_iso 2 3 (by decide) (by rw [adjP4_mat]; decide)
  have i012 := p4_triple_iso 0 1 2 (by decide) (by decide) (by decide)
    (by rw [adjP4_mat]; decide) (by rw [adjP4_mat]; decide) (by rw [adjP4_mat]; decide)
  have i123 := p4_triple_iso 1 2 3 (by decide) (by decide) (by decide)
    (by rw [adjP4_mat]; decide) (by rw [adjP4_mat]; decide) (by rw [adjP4_mat]; decide)
  have hAdm01 : adjP4.IsAdm p4P01 := (SymMat.isAdm_iff _ _).mpr fun B hB ↦ by
    rw [p4P01, SymMat.singletonPartialPartition_parts, Finset.mem_singleton] at hB
    exact hB ▸ i01.isConn_iff.mpr adjK2_isConn
  have hAdm12 : adjP4.IsAdm p4P12 := (SymMat.isAdm_iff _ _).mpr fun B hB ↦ by
    rw [p4P12, SymMat.singletonPartialPartition_parts, Finset.mem_singleton] at hB
    exact hB ▸ i12.isConn_iff.mpr adjK2_isConn
  have hAdm23 : adjP4.IsAdm p4P23 := (SymMat.isAdm_iff _ _).mpr fun B hB ↦ by
    rw [p4P23, SymMat.singletonPartialPartition_parts, Finset.mem_singleton] at hB
    exact hB ▸ i23.isConn_iff.mpr adjK2_isConn
  have hAdm012 : adjP4.IsAdm p4P012 := (SymMat.isAdm_iff _ _).mpr fun B hB ↦ by
    rw [p4P012, SymMat.singletonPartialPartition_parts, Finset.mem_singleton] at hB
    exact hB ▸ i012.isConn_iff.mpr adjP3_isConn
  have hAdm123 : adjP4.IsAdm p4P123 := (SymMat.isAdm_iff _ _).mpr fun B hB ↦ by
    rw [p4P123, SymMat.singletonPartialPartition_parts, Finset.mem_singleton] at hB
    exact hB ▸ i123.isConn_iff.mpr adjP3_isConn
  have hAdm0123 : adjP4.IsAdm p4P01_23 := (SymMat.isAdm_iff _ _).mpr fun B hB ↦ by
    simp only [p4P01_23, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · exact i01.isConn_iff.mpr adjK2_isConn
    · exact i23.isConn_iff.mpr adjK2_isConn
  let P01 : adjP4.admFinset := ⟨p4P01, SymMat.mem_admFinset_iff.mpr hAdm01⟩
  let P12 : adjP4.admFinset := ⟨p4P12, SymMat.mem_admFinset_iff.mpr hAdm12⟩
  let P23 : adjP4.admFinset := ⟨p4P23, SymMat.mem_admFinset_iff.mpr hAdm23⟩
  let P012 : adjP4.admFinset := ⟨p4P012, SymMat.mem_admFinset_iff.mpr hAdm012⟩
  let P123 : adjP4.admFinset := ⟨p4P123, SymMat.mem_admFinset_iff.mpr hAdm123⟩
  let P01_23 : adjP4.admFinset := ⟨p4P01_23, SymMat.mem_admFinset_iff.mpr hAdm0123⟩
  have hns : ∀ Q ∈ ({p4P01, p4P12, p4P23, p4P012, p4P123} : Finset _), Q.support ≠ Finset.univ := by
    intro Q hQ hEq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl | rfl | rfl
    · have : (3 : Fin 4) ∈ p4P01.support := hEq.symm ▸ Finset.mem_univ _
      simp [p4P01, PartialPartition.mem_support_iff] at this
    · have : (0 : Fin 4) ∈ p4P12.support := hEq.symm ▸ Finset.mem_univ _
      simp [p4P12, PartialPartition.mem_support_iff] at this
    · have : (0 : Fin 4) ∈ p4P23.support := hEq.symm ▸ Finset.mem_univ _
      simp [p4P23, PartialPartition.mem_support_iff] at this
    · have : (3 : Fin 4) ∈ p4P012.support := hEq.symm ▸ Finset.mem_univ _
      simp [p4P012, PartialPartition.mem_support_iff] at this
    · have : (0 : Fin 4) ∈ p4P123.support := hEq.symm ▸ Finset.mem_univ _
      simp [p4P123, PartialPartition.mem_support_iff] at this
  have hsup0123 : p4P01_23.support = Finset.univ := by
    ext x; simp only [PartialPartition.mem_support_iff, p4P01_23, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_univ, iff_true]
    fin_cases x <;> [exact ⟨{0, 1}, Or.inl rfl, by simp⟩;
      exact ⟨{0, 1}, Or.inl rfl, by simp⟩;
      exact ⟨{2, 3}, Or.inr rfl, by simp⟩;
      exact ⟨{2, 3}, Or.inr rfl, by simp⟩]
  have hnu0123 : p4P01_23.parts ≠ {Finset.univ} := fun h ↦ by
    have hm : ({0, 1} : Finset (Fin 4)) ∈ ({Finset.univ} : Finset (Finset (Fin 4))) := by
      rw [← h]; simp [p4P01_23]
    rw [Finset.mem_singleton] at hm
    have h2 : (2 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := hm ▸ Finset.mem_univ 2
    simp at h2
  have hfLit : adjP4.admFinset.attach.filter
      (fun P ↦ P.1.parts.Nonempty ∧ P.1.support ≠ Finset.univ) =
      {P01, P12, P23, P012, P123} := by
    ext P; simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff]
    constructor
    · rintro ⟨hn, hns⟩
      have hnu : P.1.parts ≠ {Finset.univ} := fun h ↦ hns (by
        ext x; simp [PartialPartition.mem_support_iff, h])
      rcases adjP4_admFinset_nontrivial_mem hn hnu with h | h | h | h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
        Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inr h))),
        (hns (h ▸ hsup0123)).elim]
    · rintro (h | h | h | h | h) <;> rw [h]
      · exact ⟨by simp [P01, p4P01], hns p4P01 (by simp)⟩
      · exact ⟨by simp [P12, p4P12], hns p4P12 (by simp)⟩
      · exact ⟨by simp [P23, p4P23], hns p4P23 (by simp)⟩
      · exact ⟨by simp [P012, p4P012], hns p4P012 (by simp)⟩
      · exact ⟨by simp [P123, p4P123], hns p4P123 (by simp)⟩
  have hfAdj : adjP4.admFinset.attach.filter
      (fun P ↦ P.1.parts.Nonempty ∧ P.1.parts ≠ {Finset.univ}) =
      insert P01_23 {P01, P12, P23, P012, P123} := by
    ext P; simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff]
    constructor
    · rintro ⟨hn, hnu⟩
      rcases adjP4_admFinset_nontrivial_mem hn hnu with h | h | h | h | h | h
      exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))),
        Or.inl h]
    · rintro (h | h | h | h | h | h) <;> rw [h]
      · exact ⟨by simp [P01_23, p4P01_23], hnu0123⟩
      · exact ⟨by simp [P01, p4P01], fun hu ↦ hns p4P01 (by simp) (by
          dsimp only [P01] at hu; ext x; simp [PartialPartition.mem_support_iff, hu])⟩
      · exact ⟨by simp [P12, p4P12], fun hu ↦ hns p4P12 (by simp) (by
          dsimp only [P12] at hu; ext x; simp [PartialPartition.mem_support_iff, hu])⟩
      · exact ⟨by simp [P23, p4P23], fun hu ↦ hns p4P23 (by simp) (by
          dsimp only [P23] at hu; ext x; simp [PartialPartition.mem_support_iff, hu])⟩
      · exact ⟨by simp [P012, p4P012], fun hu ↦ hns p4P012 (by simp) (by
          dsimp only [P012] at hu; ext x; simp [PartialPartition.mem_support_iff, hu])⟩
      · exact ⟨by simp [P123, p4P123], fun hu ↦ hns p4P123 (by simp) (by
          dsimp only [P123] at hu; ext x; simp [PartialPartition.mem_support_iff, hu])⟩
  have hPair_disj : ∀ (X Y : adjP4.admFinset) (I J : Finset (Fin 4)),
      X.1.parts = {I} → Y.1.parts = {J} → I ≠ J → X ≠ Y := fun X Y I J hX hY hIJ hEq ↦ by
    have hparts := congrArg (fun Z : adjP4.admFinset ↦ Z.1.parts) hEq
    rw [hX, hY, Finset.singleton_injective.eq_iff] at hparts; exact hIJ hparts
  have h0123_ne : P01_23 ∉ ({P01, P12, P23, P012, P123} : Finset adjP4.admFinset) := fun hm ↦ by
    have h2c : ∀ Q : adjP4.admFinset, Q ∈ ({P01, P12, P23, P012, P123} : Finset _) →
        Q.1.parts.card = 1 := fun Q hQ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl | rfl | rfl | rfl <;>
        simp [P01, P12, P23, p4P01, p4P12, p4P23, P012, P123, p4P012, p4P123]
    have h2 : P01_23.1.parts.card = 2 := by
      change ({({0, 1} : Finset (Fin 4)), {2, 3}} : Finset (Finset (Fin 4))).card = 2
      exact Finset.card_pair (by decide)
    have h1 := h2c P01_23 hm; omega
  have ht01' : ∀ (hI : ({0, 1} : Finset (Fin 4)).Nonempty)
      (hAdm : adjP4.IsAdm (SymMat.singletonPartialPartition {0, 1} hI)),
      HAdj.single (adjP4.admBlocksClass _ hAdm) 1 ⊗ₜ[ℂ]
        HAdj.single (adjP4.admQuotClass _) 1 = eK2 ⊗ₜ[ℂ] eP3 := fun hI hAdm ↦ by
    dsimp only [eK2, eP3]
    rw [admBlocksClass_singleton_iso adjP4 {0, 1} hI hAdm i01, ← classK2_def,
      adjP4_sing_quot_pair {0, 1} hI hAdm (by decide) 2 3 (by simp) (by simp) (by decide)
        (by simp only [adjP4_mat]; decide)
        (Or.inr ⟨by simp only [adjP4_mat]; decide, by rw [adjP4_mat]; decide⟩)]
  have ht12' : ∀ (hI : ({1, 2} : Finset (Fin 4)).Nonempty)
      (hAdm : adjP4.IsAdm (SymMat.singletonPartialPartition {1, 2} hI)),
      HAdj.single (adjP4.admBlocksClass _ hAdm) 1 ⊗ₜ[ℂ]
        HAdj.single (adjP4.admQuotClass _) 1 = eK2 ⊗ₜ[ℂ] eP3 := fun hI hAdm ↦ by
    dsimp only [eK2, eP3]
    rw [admBlocksClass_singleton_iso adjP4 {1, 2} hI hAdm i12, ← classK2_def,
      adjP4_sing_quot_pair {1, 2} hI hAdm (by decide) 0 3 (by simp) (by simp) (by decide)
        (by simp only [adjP4_mat]; decide)
        (Or.inl ⟨by simp only [adjP4_mat]; decide, by rw [adjP4_mat]; decide⟩)]
  have ht23' : ∀ (hI : ({2, 3} : Finset (Fin 4)).Nonempty)
      (hAdm : adjP4.IsAdm (SymMat.singletonPartialPartition {2, 3} hI)),
      HAdj.single (adjP4.admBlocksClass _ hAdm) 1 ⊗ₜ[ℂ]
        HAdj.single (adjP4.admQuotClass _) 1 = eK2 ⊗ₜ[ℂ] eP3 := fun hI hAdm ↦ by
    dsimp only [eK2, eP3]
    rw [admBlocksClass_singleton_iso adjP4 {2, 3} hI hAdm i23, ← classK2_def,
      adjP4_sing_quot_pair {2, 3} hI hAdm (by decide) 1 0 (by simp) (by simp) (by decide)
        (by simp only [adjP4_mat]; decide)
        (Or.inr ⟨by simp only [adjP4_mat]; decide, by rw [adjP4_mat]; decide⟩)]
  have ht012' : ∀ (hI : ({0, 1, 2} : Finset (Fin 4)).Nonempty)
      (hAdm : adjP4.IsAdm (SymMat.singletonPartialPartition {0, 1, 2} hI)),
      HAdj.single (adjP4.admBlocksClass _ hAdm) 1 ⊗ₜ[ℂ]
        HAdj.single (adjP4.admQuotClass _) 1 = eP3 ⊗ₜ[ℂ] eK2 := fun hI hAdm ↦ by
    dsimp only [eP3, eK2]
    rw [admBlocksClass_singleton_iso adjP4 {0, 1, 2} hI hAdm i012, ← classP3_def,
      adjP4_sing_quot_triple {0, 1, 2} hI hAdm (by decide) 3 (by simp)
        (by simp only [adjP4_mat]; decide)]
  have ht123' : ∀ (hI : ({1, 2, 3} : Finset (Fin 4)).Nonempty)
      (hAdm : adjP4.IsAdm (SymMat.singletonPartialPartition {1, 2, 3} hI)),
      HAdj.single (adjP4.admBlocksClass _ hAdm) 1 ⊗ₜ[ℂ]
        HAdj.single (adjP4.admQuotClass _) 1 = eP3 ⊗ₜ[ℂ] eK2 := fun hI hAdm ↦ by
    dsimp only [eP3, eK2]
    rw [admBlocksClass_singleton_iso adjP4 {1, 2, 3} hI hAdm i123, ← classP3_def,
      adjP4_sing_quot_triple {1, 2, 3} hI hAdm (by decide) 0 (by simp)
        (by simp only [adjP4_mat]; decide)]
  have ht01 : HAdj.single (adjP4.admBlocksClass p4P01 hAdm01) 1 ⊗ₜ[ℂ]
      HAdj.single (adjP4.admQuotClass p4P01) 1 = eK2 ⊗ₜ[ℂ] eP3 := ht01' _ hAdm01
  have ht12 : HAdj.single (adjP4.admBlocksClass p4P12 hAdm12) 1 ⊗ₜ[ℂ]
      HAdj.single (adjP4.admQuotClass p4P12) 1 = eK2 ⊗ₜ[ℂ] eP3 := ht12' _ hAdm12
  have ht23 : HAdj.single (adjP4.admBlocksClass p4P23 hAdm23) 1 ⊗ₜ[ℂ]
      HAdj.single (adjP4.admQuotClass p4P23) 1 = eK2 ⊗ₜ[ℂ] eP3 := ht23' _ hAdm23
  have ht012 : HAdj.single (adjP4.admBlocksClass p4P012 hAdm012) 1 ⊗ₜ[ℂ]
      HAdj.single (adjP4.admQuotClass p4P012) 1 = eP3 ⊗ₜ[ℂ] eK2 := ht012' _ hAdm012
  have ht123 : HAdj.single (adjP4.admBlocksClass p4P123 hAdm123) 1 ⊗ₜ[ℂ]
      HAdj.single (adjP4.admQuotClass p4P123) 1 = eP3 ⊗ₜ[ℂ] eK2 := ht123' _ hAdm123
  have ht01_23 : HAdj.single (adjP4.admBlocksClass p4P01_23 hAdm0123) 1 ⊗ₜ[ℂ]
      HAdj.single (adjP4.admQuotClass p4P01_23) 1 =
      HAdj.single (classK2 * classK2) 1 ⊗ₜ[ℂ] eK2 := by
    dsimp only [eK2]
    congr 2
    · rw [SymMat.admBlocksClass_def]
      let b01 : p4P01_23.parts := ⟨{0, 1}, by simp [p4P01_23]⟩
      let b23 : p4P01_23.parts := ⟨{2, 3}, by simp [p4P01_23]⟩
      have hbne : b01 ≠ b23 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
      have huniv : (Finset.univ : Finset p4P01_23.parts) = {b01, b23} := by
        ext ⟨B, hB⟩; simp only [p4P01_23, Finset.mem_insert, Finset.mem_singleton] at hB
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
          true_iff]; exact hB
      rw [huniv, Finset.prod_pair hbne, classK2_def]
      congr 1
      · exact AdjClass.ofSymMat_eq_iff.mpr ⟨i01⟩
      · exact AdjClass.ofSymMat_eq_iff.mpr ⟨i23⟩
    · have hact := SymMat.activeVerts_eq_univ_of_isConn adjP4_isConn p4P01_23 hAdm0123 hnu0123
      let b01 : p4P01_23.parts := ⟨{0, 1}, by simp [p4P01_23]⟩
      let b23 : p4P01_23.parts := ⟨{2, 3}, by simp [p4P01_23]⟩
      let a : adjP4.activeVerts p4P01_23 := ⟨Sum.inl b01, hact.symm ▸ Finset.mem_univ _⟩
      let b : adjP4.activeVerts p4P01_23 := ⟨Sum.inl b23, hact.symm ▸ Finset.mem_univ _⟩
      have hab : a ≠ b := fun h ↦
        absurd (congrArg Subtype.val (Sum.inl.inj (congrArg Subtype.val h))) (by decide)
      have hcard : ∀ x : adjP4.activeVerts p4P01_23, x = a ∨ x = b := fun ⟨z, _⟩ ↦ by
        cases z with
        | inl B =>
          have hB := B.2; simp only [p4P01_23, Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with hB | hB
          · left; exact Subtype.ext (congrArg Sum.inl (Subtype.ext hB))
          · right; exact Subtype.ext (congrArg Sum.inl (Subtype.ext hB))
        | inr w => exact absurd (Finset.eq_univ_iff_forall.mp hsup0123 w.1) w.2
      have hab1 : (adjP4.contractAdm p4P01_23).mat a b = 1 := by
        rw [SymMat.contractAdm_mat]; dsimp only [a, b]
        rw [SymMat.contractBlocks_mat_ne _ _ (fun h ↦ hab (Subtype.ext h)), blockFiber_inl,
          blockFiber_inl]
        dsimp only [b01, b23]; simp only [adjP4_mat]; decide
      rw [SymMat.admQuotClass_def, classK2_def, AdjClass.ofSymMat_eq_iff]
      exact ⟨isoAdjK2_of_two a b hab hcard hab1⟩
  have h5sum : ∑ P ∈ ({P01, P12, P23, P012, P123} : Finset adjP4.admFinset),
      HAdj.single (adjP4.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2)) 1 ⊗ₜ[ℂ]
        HAdj.single (adjP4.admQuotClass P.1) 1 =
      (3 : ℂ) • (eK2 ⊗ₜ[ℂ] eP3) + (2 : ℂ) • (eP3 ⊗ₜ[ℂ] eK2) := by
    rw [Finset.sum_insert (by simp [
        hPair_disj P01 P12 {0, 1} {1, 2} (by simp [P01, p4P01]) (by simp [P12, p4P12]) (by decide),
        hPair_disj P01 P23 {0, 1} {2, 3} (by simp [P01, p4P01]) (by simp [P23, p4P23]) (by decide),
        hPair_disj P01 P012 {0, 1} {0, 1, 2} (by simp [P01, p4P01]) (by simp [P012, p4P012])
          (by decide),
        hPair_disj P01 P123 {0, 1} {1, 2, 3} (by simp [P01, p4P01]) (by simp [P123, p4P123])
          (by decide)]),
      Finset.sum_insert (by simp [
        hPair_disj P12 P23 {1, 2} {2, 3} (by simp [P12, p4P12]) (by simp [P23, p4P23]) (by decide),
        hPair_disj P12 P012 {1, 2} {0, 1, 2} (by simp [P12, p4P12]) (by simp [P012, p4P012])
          (by decide),
        hPair_disj P12 P123 {1, 2} {1, 2, 3} (by simp [P12, p4P12]) (by simp [P123, p4P123])
          (by decide)]),
      Finset.sum_insert (by simp [
        hPair_disj P23 P012 {2, 3} {0, 1, 2} (by simp [P23, p4P23]) (by simp [P012, p4P012])
          (by decide),
        hPair_disj P23 P123 {2, 3} {1, 2, 3} (by simp [P23, p4P23]) (by simp [P123, p4P123])
          (by decide)]),
      Finset.sum_pair (hPair_disj P012 P123 {0, 1, 2} {1, 2, 3} (by simp [P012, p4P012])
        (by simp [P123, p4P123]) (by decide))]
    have h3 : (3 : ℂ) • (eK2 ⊗ₜ[ℂ] eP3) =
        eK2 ⊗ₜ[ℂ] eP3 + (eK2 ⊗ₜ[ℂ] eP3 + eK2 ⊗ₜ[ℂ] eP3) := by
      rw [show (3 : ℂ) = 1 + (1 + 1) by norm_num, add_smul, add_smul, one_smul]
    have h2 : (2 : ℂ) • (eP3 ⊗ₜ[ℂ] eK2) = eP3 ⊗ₜ[ℂ] eK2 + eP3 ⊗ₜ[ℂ] eK2 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [ht01, ht12, ht23, ht012, ht123, h3, h2]
    abel
  have hLitEq : comulLitAlgHom eP4 = eP4 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] eP4 +
      (3 : ℂ) • (eK2 ⊗ₜ[ℂ] eP3) + (2 : ℂ) • (eP3 ⊗ₜ[ℂ] eK2) := by
    have hc := comulLitAlgHom_ofSymMat_isConn adjP4 adjP4_isConn
    dsimp only [eP4] at hc ⊢
    rw [classP4_def, hc, comulLitConnTerm_def, hfLit, h5sum, ← classP4_def]
    abel
  have hAdjEq : comulAdjAlgHom eP4 = comulLitAlgHom eP4 +
      HAdj.single (classK2 * classK2) 1 ⊗ₜ[ℂ] eK2 := by
    have hc := comulAdjAlgHom_ofSymMat_isConn adjP4 adjP4_isConn
    have hLitEq' : comulLitAlgHom (HAdj.single classP4 1) =
        HAdj.single classP4 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] HAdj.single classP4 1 +
          (3 : ℂ) • (eK2 ⊗ₜ[ℂ] eP3) + (2 : ℂ) • (eP3 ⊗ₜ[ℂ] eK2) := hLitEq
    dsimp only at hc; dsimp only [eP4]
    rw [classP4_def, hc, hfAdj, Finset.sum_insert h0123_ne, h5sum, ht01_23, ← classP4_def,
      hLitEq']
    abel
  refine ⟨hLitEq, hAdjEq, ?_⟩
  let S : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}, {2, 3}, {0, 1, 2}, {1, 2, 3}}
  let F : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Finset (Fin 4))).filter
    fun I ↦ I.Nonempty ∧ I ≠ Finset.univ ∧ (adjP4.submat I).NoIsolated
  have hFiltSub : F = S := by
    ext I
    simp only [F, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hne, hnu, hno⟩
      have hm := adjP4_noIsolated_mem hne hno
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | h
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
        Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inr rfl))),
        (hnu h).elim]
    · intro hm
      have hne : I.Nonempty := by
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp
      have hnu : I ≠ Finset.univ := by
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
      have hno : (adjP4.submat I).NoIsolated := by
        rcases hm with rfl | rfl | rfl | rfl | rfl
        exacts [(i01.isConn_iff.mpr adjK2_isConn).noIsolated,
          (i12.isConn_iff.mpr adjK2_isConn).noIsolated,
          (i23.isConn_iff.mpr adjK2_isConn).noIsolated,
          (i012.isConn_iff.mpr adjP3_isConn).noIsolated,
          (i123.isConn_iff.mpr adjP3_isConn).noIsolated]
      exact ⟨hne, hnu, hno⟩
  have hsingTerm : ∀ (I : Finset (Fin 4)) (hI : I.Nonempty) (hInu : I ≠ Finset.univ)
      (hNo : (adjP4.submat I).NoIsolated)
      (hAdm : adjP4.IsAdm (SymMat.singletonPartialPartition I hI)),
      HAdj.single (AdjClass.ofSymMat (adjP4.submat I) hNo) 1 ⊗ₜ[ℂ]
          HAdj.single (AdjClass.ofSymMat (adjP4.contractSingle I)
            (adjP4_contractSingle_isConn hI hInu).noIsolated) 1 =
        HAdj.single (adjP4.admBlocksClass (SymMat.singletonPartialPartition I hI) hAdm) 1 ⊗ₜ[ℂ]
          HAdj.single (adjP4.admQuotClass (SymMat.singletonPartialPartition I hI)) 1 := by
    intro I hI hInu hNo hAdm
    congr 2
    · exact (admBlocksClass_singleton adjP4 I hI hAdm).symm
    · let P := SymMat.singletonPartialPartition I hI
      have hne : P.parts ≠ {Finset.univ} := fun h ↦ hInu (by
        rw [SymMat.singletonPartialPartition_parts] at h
        exact Finset.singleton_injective h)
      have hact := SymMat.activeVerts_eq_univ_of_isConn adjP4_isConn P hAdm hne
      let e1 := adjP4.contractSingleIsoBlocks I hI
      let e2 : MatrixIso (adjP4.contractBlocks P) (adjP4.contractAdm P) :=
        { toEquiv :=
            { toFun := fun z ↦ ⟨z, hact.symm ▸ Finset.mem_univ _⟩
              invFun := Subtype.val
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          map_mat := fun z w ↦ (adjP4.contractAdm_mat P ⟨z, _⟩ ⟨w, _⟩).symm }
      rw [SymMat.admQuotClass_def, AdjClass.ofSymMat_eq_iff]; exact ⟨e1.trans e2⟩
  let termFn : Finset (Fin 4) → HAdj ⊗[ℂ] HAdj := fun I ↦
    if I = {0, 1} ∨ I = {1, 2} ∨ I = {2, 3} then eK2 ⊗ₜ[ℂ] eP3 else eP3 ⊗ₜ[ℂ] eK2
  have hS_term : ∀ (I : Finset (Fin 4)) (hI : I.Nonempty) (hInu : I ≠ Finset.univ)
      (hNo : (adjP4.submat I).NoIsolated), I ∈ S →
      HAdj.single (AdjClass.ofSymMat (adjP4.submat I) hNo) 1 ⊗ₜ[ℂ]
          HAdj.single (AdjClass.ofSymMat (adjP4.contractSingle I)
            (adjP4_contractSingle_isConn hI hInu).noIsolated) 1 =
        termFn I := by
    intro I hI hInu hNo hIS
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hIS
    rcases hIS with rfl | rfl | rfl | rfl | rfl
    · rw [hsingTerm _ hI hInu hNo hAdm01, ht01' hI hAdm01]
      dsimp only [termFn]; split_ifs with h <;> first | rfl | exact absurd (by decide) h
    · rw [hsingTerm _ hI hInu hNo hAdm12, ht12' hI hAdm12]
      dsimp only [termFn]; split_ifs with h <;> first | rfl | exact absurd (by decide) h
    · rw [hsingTerm _ hI hInu hNo hAdm23, ht23' hI hAdm23]
      dsimp only [termFn]; split_ifs with h <;> first | rfl | exact absurd (by decide) h
    · rw [hsingTerm _ hI hInu hNo hAdm012, ht012' hI hAdm012]
      dsimp only [termFn]; split_ifs with h <;> first | rfl | exact absurd h (by decide)
    · rw [hsingTerm _ hI hInu hNo hAdm123, ht123' hI hAdm123]
      dsimp only [termFn]; split_ifs with h <;> first | rfl | exact absurd h (by decide)
  have hSumEq :
      ∑ I ∈ F.attach,
          HAdj.single (AdjClass.ofSymMat (adjP4.submat I.1)
            (Finset.mem_filter.mp I.2).2.2.2) 1 ⊗ₜ[ℂ]
            HAdj.single (AdjClass.ofSymMat (adjP4.contractSingle I.1)
              (adjP4_contractSingle_isConn (Finset.mem_filter.mp I.2).2.1
                (Finset.mem_filter.mp I.2).2.2.1).noIsolated) 1 =
        ∑ I ∈ S, termFn I :=
    Finset.sum_bij (fun I _ ↦ I.1) (fun I _ ↦ hFiltSub ▸ I.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun I hI ↦ ⟨⟨I, hFiltSub.symm ▸ hI⟩, Finset.mem_attach _ _, rfl⟩)
      (fun I _ ↦ hS_term I.1 (Finset.mem_filter.mp I.2).2.1
        (Finset.mem_filter.mp I.2).2.2.1 _ (hFiltSub ▸ I.2))
  have hSumS : ∑ I ∈ S, termFn I =
      (3 : ℂ) • (eK2 ⊗ₜ[ℂ] eP3) + (2 : ℂ) • (eP3 ⊗ₜ[ℂ] eK2) := by
    dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have t1 : termFn {0, 1} = eK2 ⊗ₜ[ℂ] eP3 := by
      dsimp only [termFn]; split_ifs with h <;> first | rfl | exact absurd (by decide) h
    have t2 : termFn {1, 2} = eK2 ⊗ₜ[ℂ] eP3 := by
      dsimp only [termFn]; split_ifs with h <;> first | rfl | exact absurd (by decide) h
    have t3 : termFn {2, 3} = eK2 ⊗ₜ[ℂ] eP3 := by
      dsimp only [termFn]; split_ifs with h <;> first | rfl | exact absurd (by decide) h
    have t4 : termFn {0, 1, 2} = eP3 ⊗ₜ[ℂ] eK2 := by
      dsimp only [termFn]; split_ifs with h <;> first | rfl | exact absurd h (by decide)
    have t5 : termFn {1, 2, 3} = eP3 ⊗ₜ[ℂ] eK2 := by
      dsimp only [termFn]; split_ifs with h <;> first | rfl | exact absurd h (by decide)
    have h3 : (3 : ℂ) • (eK2 ⊗ₜ[ℂ] eP3) =
        eK2 ⊗ₜ[ℂ] eP3 + (eK2 ⊗ₜ[ℂ] eP3 + eK2 ⊗ₜ[ℂ] eP3) := by
      rw [show (3 : ℂ) = 1 + (1 + 1) by norm_num, add_smul, add_smul, one_smul]
    have h2 : (2 : ℂ) • (eP3 ⊗ₜ[ℂ] eK2) = eP3 ⊗ₜ[ℂ] eK2 + eP3 ⊗ₜ[ℂ] eK2 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [t1, t2, t3, t4, t5, h3, h2]
    abel
  rw [p4LitSubsetComul]
  change HAdj.single classP4 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] HAdj.single classP4 1 + ∑ I ∈ F.attach, _ = _
  rw [hSumEq, hSumS]
  have hLitEq' : comulLitAlgHom (HAdj.single classP4 1) =
      HAdj.single classP4 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] HAdj.single classP4 1 +
        (3 : ℂ) • (eK2 ⊗ₜ[ℂ] eP3) + (2 : ℂ) • (eP3 ⊗ₜ[ℂ] eK2) := hLitEq
  rw [hLitEq']
  abel

/-- Erratum 5 (Equation (2.14), `main.tex`:1669–1673): summing `Δ_lit` over proper nonempty
subsets `I ⊂ [m], I ≠ [m]` omits the spanning two-block partition `{{0, 1}, {2, 3}}` on `P₄`
(`Δ(e_{P₄}) - Δ_lit(e_{P₄}) = {K₂ ⊕ K₂} ⊗ {K₂}`), breaking coassociativity on `{P₄}` (`6 ≠ 4`
at `f_{K₂} ⊗ f_{K₂} ⊗ f_{K₂}`). -/
theorem erratum_eq_2_14_coassoc_fails_P4 :
    let eP4 := HAdj.single classP4 1
    let eK2 := HAdj.single classK2 1
    comulAdjAlgHom eP4 - comulLitAlgHom eP4 =
        HAdj.single (classK2 * classK2) 1 ⊗ₜ[ℂ] eK2 ∧
      p4LitSubsetComul = comulLitAlgHom eP4 ∧
      (Algebra.TensorProduct.map (.id ℂ HAdj) comulLitAlgHom).comp comulLitAlgHom eP4 ≠
        (Algebra.TensorProduct.assoc ℂ ℂ ℂ HAdj HAdj HAdj).toAlgHom.comp
          ((Algebra.TensorProduct.map comulLitAlgHom (.id ℂ HAdj)).comp comulLitAlgHom) eP4 ∧
      dualPairTriple (dualBasis classK2 ⊗ₜ[ℂ] (dualBasis classK2 ⊗ₜ[ℂ] dualBasis classK2))
        ((Algebra.TensorProduct.map (.id ℂ HAdj) comulLitAlgHom).comp comulLitAlgHom eP4) = 6 ∧
      dualPairTriple (dualBasis classK2 ⊗ₜ[ℂ] (dualBasis classK2 ⊗ₜ[ℂ] dualBasis classK2))
        ((Algebra.TensorProduct.assoc ℂ ℂ ℂ HAdj HAdj HAdj).toAlgHom.comp
          ((Algebra.TensorProduct.map comulLitAlgHom (.id ℂ HAdj)).comp comulLitAlgHom) eP4) =
        4 := by
  classical
  intro eP4 eK2
  have ⟨hLitP4, hDiff, hSubEq⟩ := comul_classP4
  have hSub : comulAdjAlgHom eP4 - comulLitAlgHom eP4 =
      HAdj.single (classK2 * classK2) 1 ⊗ₜ[ℂ] eK2 := by
    rw [hDiff]; abel
  let φ := dualPairTriple (dualBasis classK2 ⊗ₜ[ℂ] (dualBasis classK2 ⊗ₜ[ℂ] dualBasis classK2))
  have hd1 : dualPair (dualBasis classK2) (1 : HAdj) = 0 := by
    rw [← HAdj.single_one_one, dualPair_dualBasis_single]; simp [classK2_ne_one]
  have hdK2 : dualPair (dualBasis classK2) (HAdj.single classK2 1) = 1 := by
    rw [dualPair_dualBasis_single]; simp
  have hdP3 : dualPair (dualBasis classK2) (HAdj.single classP3 1) = 0 := by
    rw [dualPair_dualBasis_single]; simp [classP3_ne_classK2.symm]
  have hφ_tmul : ∀ a b c : HAdj, φ (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)) =
      dualPair (dualBasis classK2) a *
        (dualPair (dualBasis classK2) b * dualPair (dualBasis classK2) c) :=
    fun a b c ↦ dualPairTriple_tmul_apply _ _ _ a b c
  have hφ_1L : ∀ x : HAdj ⊗[ℂ] HAdj, φ ((1 : HAdj) ⊗ₜ[ℂ] x) = 0 := fun x ↦ by
    induction x using _root_.TensorProduct.inductionOn with
    | tmul b c => rw [hφ_tmul, hd1, zero_mul]
    | add x y hx hy => rw [_root_.TensorProduct.tmul_add, map_add, hx, hy, add_zero]
  have hφ_P3L : ∀ x : HAdj ⊗[ℂ] HAdj, φ (HAdj.single classP3 1 ⊗ₜ[ℂ] x) = 0 := fun x ↦ by
    induction x using _root_.TensorProduct.inductionOn with
    | tmul b c => rw [hφ_tmul, hdP3, zero_mul]
    | add x y hx hy => rw [_root_.TensorProduct.tmul_add, map_add, hx, hy, add_zero]
  have hφ_assoc_1R : ∀ x : HAdj ⊗[ℂ] HAdj,
      φ ((Algebra.TensorProduct.assoc ℂ ℂ ℂ HAdj HAdj HAdj) (x ⊗ₜ[ℂ] (1 : HAdj))) = 0 := by
    intro x
    induction x using _root_.TensorProduct.inductionOn with
    | tmul a b => rw [Algebra.TensorProduct.assoc_tmul, hφ_tmul, hd1, mul_zero, mul_zero]
    | add x y hx hy =>
      rw [_root_.TensorProduct.add_tmul, map_add, map_add, hx, hy, add_zero]
  have hφ_assoc_P3R : ∀ x : HAdj ⊗[ℂ] HAdj,
      φ ((Algebra.TensorProduct.assoc ℂ ℂ ℂ HAdj HAdj HAdj)
        (x ⊗ₜ[ℂ] HAdj.single classP3 1)) = 0 := by
    intro x
    induction x using _root_.TensorProduct.inductionOn with
    | tmul a b => rw [Algebra.TensorProduct.assoc_tmul, hφ_tmul, hdP3, mul_zero, mul_zero]
    | add x y hx hy =>
      rw [_root_.TensorProduct.add_tmul, map_add, map_add, hx, hy, add_zero]
  have hLitP4' : comulLitAlgHom (HAdj.single classP4 1) =
      HAdj.single classP4 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] HAdj.single classP4 1 +
        (3 : ℂ) • (HAdj.single classK2 1 ⊗ₜ[ℂ] HAdj.single classP3 1) +
        (2 : ℂ) • (HAdj.single classP3 1 ⊗ₜ[ℂ] HAdj.single classK2 1) := hLitP4
  have hmap1 : comulLitAlgHom 1 = 1 := map_one comulLitAlgHom
  have hLHS : φ ((Algebra.TensorProduct.map (.id ℂ HAdj) comulLitAlgHom).comp
      comulLitAlgHom eP4) = 6 := by
    rw [AlgHom.comp_apply]
    dsimp only [eP4]
    rw [hLitP4']
    simp only [map_add, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      comul_classP3.2, comul_classK2.2, smul_eq_mul]
    rw [hmap1, Algebra.TensorProduct.one_def, hφ_tmul, hd1, mul_zero, mul_zero, zero_add,
      hφ_1L, zero_add, hφ_P3L, mul_zero, add_zero,
      _root_.TensorProduct.tmul_add, _root_.TensorProduct.tmul_add,
      _root_.TensorProduct.tmul_smul, map_add, map_add, map_smul, smul_eq_mul,
      hφ_tmul, hd1, mul_zero, mul_zero, zero_add,
      hφ_tmul, hd1, zero_mul, mul_zero, zero_add,
      hφ_tmul, hdK2, mul_one, mul_one]
    norm_num
  have hRHS : φ ((Algebra.TensorProduct.assoc ℂ ℂ ℂ HAdj HAdj HAdj).toAlgHom.comp
      ((Algebra.TensorProduct.map comulLitAlgHom (.id ℂ HAdj)).comp comulLitAlgHom) eP4) = 4 := by
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    dsimp only [eP4]
    rw [hLitP4']
    simp only [map_add, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      comul_classP3.2, comul_classK2.2, AlgEquiv.coe_toAlgHom, smul_eq_mul]
    rw [hφ_assoc_1R, zero_add,
      hmap1, Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul, hφ_1L, zero_add,
      hφ_assoc_P3R, mul_zero, zero_add]
    simp only [_root_.TensorProduct.add_tmul, ← _root_.TensorProduct.smul_tmul',
      map_add, map_smul, Algebra.TensorProduct.assoc_tmul, smul_eq_mul]
    rw [hφ_tmul, hdP3, zero_mul, hφ_tmul, hd1, zero_mul, zero_add,
      hφ_tmul, hdK2, mul_one, mul_one]
    norm_num
  refine ⟨hSub, hSubEq, fun hEq ↦ ?_, hLHS, hRHS⟩
  have hval := congrArg φ hEq
  rw [hLHS, hRHS] at hval; norm_num at hval

end Papers.arxiv_2309_05009
