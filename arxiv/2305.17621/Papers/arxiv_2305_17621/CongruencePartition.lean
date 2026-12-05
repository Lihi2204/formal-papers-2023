module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sekhar Jyoti Baishya, "On groups with same
   number of centralizers", arXiv:2305.17621, https://arxiv.org/abs/2305.17621, DOI:
   https://doi.org/10.1080/00927872.2023.2210666. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Centralizer.Invariant

import PaperLib.GroupTheory.Subgroup.CongruencePartition

/-!
# Section 3 (Part 4): Congruence Partition Theorem for $(n + 2)$-Centralizer $(n, 1)$-Groups

Formalization of the concluding main theorem (Theorem `\label{b7}`) of S. J. Baishya,
*On groups with same number of centralizers* (`arXiv:2305.17621`),
`main.tex` (lines 509–515).

All declarations live inside `namespace Papers.arxiv_2305_17621` and are stated directly on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Group.HasCentralizerCount`,
`Group.HasConjugateType`, `Group.IsCAGroup`, `Subgroup.IsCongruencePartition`).

## Main declarations

* `thm_conjugate_type_centralizer_count_ca_elem_abelian`: any finite `(n + 2)`-centralizer group
  of conjugate type `(n, 1)` is a CA-group and its central quotient `G ⧸ Subgroup.center G` is an
  elementary abelian `p`-group of order `n ^ 2` for some prime `p`.

## Source correspondence

`main.tex` (`arXiv:2305.17621`):

* `\label{b7}` (lines 509–515): `thm_conjugate_type_centralizer_count_ca_elem_abelian`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_17621

open scoped IsMulCommutative Pointwise

/-! ### 1. Counting and Congruence-Partition Helpers for Proper Element Centralizers -/

section CongruencePartitionHelpers

private lemma natCard_mul_natCard_eq_mul_inf {G : Type*} [Group G] [Finite G]
    (X Y : Subgroup G) :
    Nat.card ↥X * Nat.card ↥Y =
      Nat.card ↥((X : Set G) * (Y : Set G)) * Nat.card ↥(X ⊓ Y) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Fintype ↥(X ⊓ Y) := Fintype.ofFinite ↥(X ⊓ Y)
  let _ : Fintype ↥((X : Set G) * (Y : Set G)) := Fintype.ofFinite _
  let m : X × Y → ↥((X : Set G) * (Y : Set G)) :=
    fun p ↦ ⟨p.1.1 * p.2.1, Set.mul_mem_mul p.1.2 p.2.2⟩
  have hfiber : ∀ z : ↥((X : Set G) * (Y : Set G)),
      (Finset.univ.filter fun p : X × Y ↦ m p = z).card = Fintype.card ↥(X ⊓ Y) := by
    intro ⟨g, hg⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg
    let e : ↥(X ⊓ Y) ≃ {p : X × Y // m p = ⟨a * b, Set.mul_mem_mul ha hb⟩} :=
      { toFun := fun k ↦ ⟨(⟨a * k.1, X.mul_mem ha k.2.1⟩,
            ⟨k.1⁻¹ * b, Y.mul_mem (Y.inv_mem k.2.2) hb⟩),
          Subtype.ext (by simp [m, mul_assoc])⟩
        invFun := fun p ↦ ⟨a⁻¹ * p.1.1.1, X.mul_mem (X.inv_mem ha) p.1.1.2, by
          have heq : p.1.1.1 * p.1.2.1 = a * b := congrArg Subtype.val p.2
          have hmem : b * p.1.2.1⁻¹ ∈ Y := Y.mul_mem hb (Y.inv_mem p.1.2.2)
          have hcalc : a⁻¹ * p.1.1.1 = b * p.1.2.1⁻¹ := by
            have h1 := congrArg (fun t ↦ a⁻¹ * t * p.1.2.1⁻¹) heq
            simpa [mul_assoc] using h1
          exact hcalc.symm ▸ hmem⟩
        left_inv := fun k ↦ Subtype.ext (by simp)
        right_inv := fun p ↦ Subtype.ext <| Prod.ext
          (Subtype.ext (by simp))
          (Subtype.ext <| by
            have heq : p.1.1.1 * p.1.2.1 = a * b := congrArg Subtype.val p.2
            have h1 := congrArg (fun t ↦ p.1.1.1⁻¹ * t) heq
            simpa [mul_assoc] using h1.symm) }
    rw [← Fintype.card_subtype, ← Fintype.card_congr e]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := m) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  simp only [Finset.card_univ, hfiber, Finset.sum_const, smul_eq_mul,
    ← Nat.card_eq_fintype_card] at hsum
  rwa [Nat.card_prod] at hsum

private lemma pairwiseDisjoint_of_card_biUnion_eq_sum {ι α : Type*}
    [DecidableEq α] {s : Finset ι} {f : ι → Finset α}
    (heq : (s.biUnion f).card = ∑ i ∈ s, (f i).card) :
    (s : Set ι).PairwiseDisjoint f := by
  classical
  intro i hi j hj hij
  change Disjoint (f i) (f j)
  rw [Finset.disjoint_left]
  intro a hai haj
  have hsub : s.biUnion f = ((s.erase i).erase j).biUnion f ∪ (f i ∪ f j) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, hkx⟩
      by_cases hki : k = i
      · exact Or.inr (Or.inl (hki ▸ hkx))
      · by_cases hkj : k = j
        · exact Or.inr (Or.inr (hkj ▸ hkx))
        · exact Or.inl ⟨k, ⟨hkj, hki, hk⟩, hkx⟩
    · rintro (⟨k, ⟨_, _, hk⟩, hkx⟩ | hxi | hxj)
      · exact ⟨k, hk, hkx⟩
      · exact ⟨i, hi, hxi⟩
      · exact ⟨j, hj, hxj⟩
  have hcard_lt : (f i ∪ f j).card < (f i).card + (f j).card := by
    have h1 := Finset.card_union_add_card_inter (f i) (f j)
    have hpos : 0 < (f i ∩ f j).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨hai, haj⟩⟩
    omega
  have hsum_eq : ∑ k ∈ s, (f k).card =
      (∑ k ∈ (s.erase i).erase j, (f k).card) + ((f i).card + (f j).card) := by
    rw [← Finset.add_sum_erase s _ hi,
      ← Finset.add_sum_erase (s.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)]
    omega
  have hle : (s.biUnion f).card ≤
      (∑ k ∈ (s.erase i).erase j, (f k).card) + (f i ∪ f j).card := by
    rw [hsub]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_biUnion_le _)
  omega

private lemma properCentralizer_erase_props {G : Type*} [Group G] [DecidableEq (Subgroup G)] {n : ℕ}
    (htype : Group.HasConjugateType G n) {S : Finset (Subgroup G)}
    (hmemS : ∀ W : Subgroup G, W ∈ S ↔ W ∈ Group.centSet G ∧ W ≠ ⊤)
    (hScard : S.card = n + 1) {B : Subgroup G} (hB : B ∈ S) :
    (∀ A ∈ S.erase B, n ^ 2 * Nat.card ↥(A ⊓ B) = Nat.card G ∧
      (A : Set G) * (B : Set G) = Set.univ) ∧
    ((S.erase B : Set (Subgroup G)).PairwiseDisjoint
      fun A ↦ (A : Set G) \ (B : Set G)) := by
  classical
  have hfinG : Finite G := htype.1
  have hn1 : 1 < n := htype.one_lt
  let _ : Fintype G := Fintype.ofFinite G
  have hZ_le_S : ∀ W ∈ S, Subgroup.center G ≤ W := fun W hW ↦ by
    obtain ⟨⟨x, rfl⟩, _⟩ := (hmemS W).mp hW
    exact Subgroup.center_le_centralizer _
  have hidx_S : ∀ W ∈ S, W.index = n := fun W hW ↦ by
    obtain ⟨⟨x, rfl⟩, hne⟩ := (hmemS W).mp hW
    exact htype.2.2 x fun hmem ↦
      hne (Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hmem))
  have hmul_S : ∀ W ∈ S, n * Nat.card ↥W = Nat.card G := fun W hW ↦ by
    rw [← hidx_S W hW, Subgroup.index_mul_card]
  have hinf_lb : ∀ A ∈ S, Nat.card G ≤ n ^ 2 * Nat.card ↥(A ⊓ B) := fun A hA ↦ by
    have h1 := natCard_mul_natCard_eq_mul_inf A B
    have h2 : Nat.card ↥((A : Set G) * (B : Set G)) ≤ Nat.card G := by
      rw [Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq (Set.ncard_univ G)
    have h3 : Nat.card ↥A * Nat.card ↥B ≤ Nat.card G * Nat.card ↥(A ⊓ B) :=
      h1 ▸ Nat.mul_le_mul_right _ h2
    have h4 : Nat.card G * Nat.card G ≤ Nat.card G * (n ^ 2 * Nat.card ↥(A ⊓ B)) := by
      calc Nat.card G * Nat.card G
          = (n * Nat.card ↥A) * (n * Nat.card ↥B) := by rw [hmul_S A hA, hmul_S B hB]
        _ = n ^ 2 * (Nat.card ↥A * Nat.card ↥B) := by ring
        _ ≤ n ^ 2 * (Nat.card G * Nat.card ↥(A ⊓ B)) := Nat.mul_le_mul_left _ h3
        _ = Nat.card G * (n ^ 2 * Nat.card ↥(A ⊓ B)) := by ring
    exact Nat.le_of_mul_le_mul_left h4 Nat.card_pos
  let fX : Subgroup G → Finset G := fun A ↦ (A : Set G).toFinset
  have hcard_fX : ∀ A : Subgroup G, (fX A).card = Nat.card ↥A := fun A ↦ by simp [fX]
  have hcard_sdiff : ∀ A : Subgroup G,
      (fX A \ fX B).card = Nat.card ↥A - Nat.card ↥(A ⊓ B) := fun A ↦ by
    have hinter : fX A ∩ fX B = fX (A ⊓ B) := by ext g; simp [fX]
    have h1 := Finset.card_sdiff_add_card_inter (fX A) (fX B)
    rw [hinter, hcard_fX A, hcard_fX (A ⊓ B)] at h1
    omega
  have hcov : Finset.univ \ fX B ⊆ (S.erase B).biUnion fun A ↦ fX A \ fX B := by
    intro g hg
    have hgB : g ∉ B := by simpa [fX] using (Finset.mem_sdiff.mp hg).2
    have hgZ : g ∉ Subgroup.center G := fun hmem ↦ hgB (hZ_le_S B hB hmem)
    let A : Subgroup G := Subgroup.centralizer ({g} : Set G)
    have hA_mem : A ∈ S := (hmemS A).mpr ⟨⟨g, rfl⟩, fun htop ↦
      hgZ ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton g))⟩
    have hA_ne : A ≠ B := fun hAB ↦
      hgB (hAB ▸ Subgroup.mem_centralizer_singleton_iff.mpr rfl)
    exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_erase.mpr ⟨hA_ne, hA_mem⟩,
      Finset.mem_sdiff.mpr ⟨by simpa [fX] using Subgroup.mem_centralizer_singleton_iff.mpr rfl,
        by simpa [fX] using hgB⟩⟩
  have hle_biUnion : Nat.card G - Nat.card ↥B ≤
      ((S.erase B).biUnion fun A ↦ fX A \ fX B).card := by
    have h1 : (Finset.univ \ fX B).card = Nat.card G - Nat.card ↥B := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        ← Nat.card_eq_fintype_card, hcard_fX B]
    exact h1 ▸ Finset.card_le_card hcov
  have hle_sum : ((S.erase B).biUnion fun A ↦ fX A \ fX B).card ≤
      ∑ A ∈ S.erase B, (fX A \ fX B).card := Finset.card_biUnion_le
  have hterm_le : ∀ A ∈ S.erase B,
      n ^ 2 * (fX A \ fX B).card ≤ (n - 1) * Nat.card G := fun A hA ↦ by
    have hAS : A ∈ S := Finset.mem_of_mem_erase hA
    rw [hcard_sdiff A, Nat.mul_sub_left_distrib,
      show n ^ 2 * Nat.card ↥A = n * Nat.card G by
        calc n ^ 2 * Nat.card ↥A = n * (n * Nat.card ↥A) := by ring
          _ = n * Nat.card G := by rw [hmul_S A hAS],
      Nat.sub_mul, one_mul]
    exact Nat.sub_le_sub_left (hinf_lb A hAS) _
  have hconst : ∑ _A ∈ S.erase B, (n - 1) * Nat.card G = n * ((n - 1) * Nat.card G) := by
    rw [Finset.sum_const, Finset.card_erase_of_mem hB, hScard, Nat.add_sub_cancel, smul_eq_mul]
  have hsum_ub : n ^ 2 * (∑ A ∈ S.erase B, (fX A \ fX B).card) ≤
      n * ((n - 1) * Nat.card G) := by
    rw [Finset.mul_sum, ← hconst]; exact Finset.sum_le_sum hterm_le
  have hlhs : n ^ 2 * (Nat.card G - Nat.card ↥B) = n * ((n - 1) * Nat.card G) := by
    rw [Nat.mul_sub_left_distrib,
      show n ^ 2 * Nat.card ↥B = n * Nat.card G by
        calc n ^ 2 * Nat.card ↥B = n * (n * Nat.card ↥B) := by ring
          _ = n * Nat.card G := by rw [hmul_S B hB],
      Nat.sub_mul, one_mul, Nat.mul_sub_left_distrib, sq, mul_assoc]
  have hchain1 := Nat.mul_le_mul_left (n ^ 2) hle_biUnion
  have hchain2 := Nat.mul_le_mul_left (n ^ 2) hle_sum
  have hsum_eq : ∑ A ∈ S.erase B, n ^ 2 * (fX A \ fX B).card =
      ∑ _A ∈ S.erase B, (n - 1) * Nat.card G := by rw [← Finset.mul_sum]; omega
  have hbiUnion_eq : ((S.erase B).biUnion fun A ↦ fX A \ fX B).card =
      ∑ A ∈ S.erase B, (fX A \ fX B).card :=
    Nat.mul_left_cancel (by positivity : 0 < n ^ 2) (by omega)
  have hdisj_fin := pairwiseDisjoint_of_card_biUnion_eq_sum hbiUnion_eq
  refine ⟨fun A hA ↦ ?_, fun A₁ hA₁ A₂ hA₂ hne ↦ Set.disjoint_left.mpr fun g h₁ h₂ ↦
    Finset.disjoint_left.mp (hdisj_fin hA₁ hA₂ hne)
      (Finset.mem_sdiff.mpr ⟨by simpa [fX] using h₁.1, by simpa [fX] using h₁.2⟩)
      (Finset.mem_sdiff.mpr ⟨by simpa [fX] using h₂.1, by simpa [fX] using h₂.2⟩)⟩
  have hAS : A ∈ S := Finset.mem_of_mem_erase hA
  have hterm_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq A hA
  rw [hcard_sdiff A, Nat.mul_sub_left_distrib,
    show n ^ 2 * Nat.card ↥A = n * Nat.card G by
      calc n ^ 2 * Nat.card ↥A = n * (n * Nat.card ↥A) := by ring
        _ = n * Nat.card G := by rw [hmul_S A hAS],
    Nat.sub_mul, one_mul] at hterm_eq
  have hinf_le_top : n ^ 2 * Nat.card ↥(A ⊓ B) ≤ n * Nat.card G := by
    calc n ^ 2 * Nat.card ↥(A ⊓ B) ≤ n ^ 2 * Nat.card ↥A :=
            Nat.mul_le_mul_left _ (Subgroup.card_le_of_le inf_le_left)
      _ = n * Nat.card G := by
            calc n ^ 2 * Nat.card ↥A = n * (n * Nat.card ↥A) := by ring
              _ = n * Nat.card G := by rw [hmul_S A hAS]
  have hinf_eq : n ^ 2 * Nat.card ↥(A ⊓ B) = Nat.card G := by
    have hlb := hinf_lb A hAS; omega
  refine ⟨hinf_eq, ?_⟩
  have hprod_card : Nat.card ↥((A : Set G) * (B : Set G)) = Nat.card G := by
    have h1 := natCard_mul_natCard_eq_mul_inf A B
    have h3 : Nat.card ↥((A : Set G) * (B : Set G)) * Nat.card G = Nat.card G * Nat.card G := by
      calc Nat.card ↥((A : Set G) * (B : Set G)) * Nat.card G
          = Nat.card ↥((A : Set G) * (B : Set G)) * (n ^ 2 * Nat.card ↥(A ⊓ B)) := by
              rw [hinf_eq]
        _ = n ^ 2 * (Nat.card ↥((A : Set G) * (B : Set G)) * Nat.card ↥(A ⊓ B)) := by ring
        _ = (n * Nat.card ↥A) * (n * Nat.card ↥B) := by rw [← h1]; ring
        _ = Nat.card G * Nat.card G := by rw [hmul_S A hAS, hmul_S B hB]
    exact Nat.mul_right_cancel Nat.card_pos h3
  rw [Nat.card_coe_set_eq] at hprod_card
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    (by rw [Set.ncard_univ G, hprod_card]) (Set.toFinite _)

private lemma properCentralizer_pair_props {G : Type*} [Group G] {n : ℕ}
    (hcnt : Group.HasCentralizerCount G (n + 2)) (htype : Group.HasConjugateType G n)
    {X Y : Subgroup G} (hX : X ∈ Group.centSet G) (hXne : X ≠ ⊤)
    (hY : Y ∈ Group.centSet G) (hYne : Y ≠ ⊤) (hXY : X ≠ Y) :
    n ^ 2 * Nat.card ↥(X ⊓ Y) = Nat.card G ∧
      (X : Set G) * (Y : Set G) = Set.univ ∧ X ⊓ Y = Subgroup.center G := by
  classical
  let Sset : Set (Subgroup G) := Group.centSet G \ {(⊤ : Subgroup G)}
  let S : Finset (Subgroup G) :=
    (hcnt.1.subset (Set.sdiff_subset : Sset ⊆ Group.centSet G)).toFinset
  have hmemS : ∀ W : Subgroup G, W ∈ S ↔ W ∈ Group.centSet G ∧ W ≠ ⊤ := fun W ↦ by simp [S]
  have hScard : S.card = n + 1 := by
    have h1 := Set.ncard_sdiff_singleton_add_one (Group.top_mem_centSet (G := G)) hcnt.1
    have h2 : S.card = Sset.ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext W; simp [S, Sset]
    rw [hcnt.2] at h1
    change Sset.ncard + 1 = n + 2 at h1
    omega
  have hZ_le_S : ∀ W ∈ S, Subgroup.center G ≤ W := fun W hW ↦ by
    obtain ⟨⟨x, rfl⟩, _⟩ := (hmemS W).mp hW
    exact Subgroup.center_le_centralizer _
  have hXS : X ∈ S := (hmemS X).mpr ⟨hX, hXne⟩
  have hYS : Y ∈ S := (hmemS Y).mpr ⟨hY, hYne⟩
  have hXY_eq := (properCentralizer_erase_props htype hmemS hScard hYS).1 X
    (Finset.mem_erase.mpr ⟨hXY, hXS⟩)
  refine ⟨hXY_eq.1, hXY_eq.2, le_antisymm ?_ (le_inf (hZ_le_S X hXS) (hZ_le_S Y hYS))⟩
  intro g ⟨hgX, hgY⟩
  refine Subgroup.mem_center_iff.mpr fun a ↦ ?_
  by_cases haZ : a ∈ Subgroup.center G
  · exact (Subgroup.mem_center_iff.mp haZ g).symm
  · let W : Subgroup G := Subgroup.centralizer ({a} : Set G)
    have hW_mem : W ∈ S := (hmemS W).mpr ⟨⟨a, rfl⟩, fun htop ↦
      haZ ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton a))⟩
    suffices hgW : g ∈ W from (Subgroup.mem_centralizer_singleton_iff.mp hgW).symm
    by_cases hWX : W = X
    · exact hWX ▸ hgX
    · by_cases hWY : W = Y
      · exact hWY ▸ hgY
      · by_contra hgW
        have hdisj := (properCentralizer_erase_props htype hmemS hScard hW_mem).2
          (Finset.mem_erase.mpr ⟨Ne.symm hWX, hXS⟩)
          (Finset.mem_erase.mpr ⟨Ne.symm hWY, hYS⟩) hXY
        exact Set.disjoint_left.mp hdisj ⟨hgX, hgW⟩ ⟨hgY, hgW⟩

end CongruencePartitionHelpers

/-! ### 2. Main Theorem -/

/-- If `G` is a finite `(n + 2)`-centralizer group of conjugate type `(n, 1)`, then `G` is a
CA-group and its central quotient `G ⧸ Subgroup.center G` is an elementary abelian `p`-group of
order `n ^ 2` for some prime `p`. -/
theorem thm_conjugate_type_centralizer_count_ca_elem_abelian {G : Type*} [Group G] {n : ℕ}
    (hcnt : Group.HasCentralizerCount G (n + 2)) (htype : Group.HasConjugateType G n) :
    Group.IsCAGroup G ∧ Nat.card (G ⧸ Subgroup.center G) = n ^ 2 ∧
      IsMulCommutative (G ⧸ Subgroup.center G) ∧
      ∃ p : ℕ, p.Prime ∧ ∀ x : G ⧸ Subgroup.center G, x ^ p = 1 := by
  classical
  have hfinG : Finite G := htype.1
  have hn1 : 1 < n := htype.one_lt
  let Sset : Set (Subgroup G) := Group.centSet G \ {(⊤ : Subgroup G)}
  let S : Finset (Subgroup G) :=
    (hcnt.1.subset (Set.sdiff_subset : Sset ⊆ Group.centSet G)).toFinset
  have hmemS : ∀ W : Subgroup G, W ∈ S ↔ W ∈ Group.centSet G ∧ W ≠ ⊤ := fun W ↦ by
    simp [S]
  have hScard : S.card = n + 1 := by
    have h1 := Set.ncard_sdiff_singleton_add_one (Group.top_mem_centSet (G := G)) hcnt.1
    have h2 : S.card = Sset.ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext W; simp [S, Sset]
    rw [hcnt.2] at h1
    change Sset.ncard + 1 = n + 2 at h1
    omega
  have hZ_le_S : ∀ W ∈ S, Subgroup.center G ≤ W := fun W hW ↦ by
    obtain ⟨⟨x, rfl⟩, _⟩ := (hmemS W).mp hW
    exact Subgroup.center_le_centralizer _
  have hthree : ∃ X₁ ∈ S, ∃ X₂ ∈ S, ∃ X₃ ∈ S, X₁ ≠ X₂ ∧ X₁ ≠ X₃ ∧ X₂ ≠ X₃ := by
    obtain ⟨X₁, hX₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨X₂, hX₂⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hX₁]; omega : 0 < (S.erase X₁).card)
    obtain ⟨X₃, hX₃⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hX₂, Finset.card_erase_of_mem hX₁]; omega :
        0 < ((S.erase X₁).erase X₂).card)
    exact ⟨X₁, hX₁, X₂, Finset.mem_of_mem_erase hX₂,
      X₃, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hX₃),
      (Finset.mem_erase.mp hX₂).1.symm,
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hX₃)).1.symm,
      (Finset.mem_erase.mp hX₃).1.symm⟩
  obtain ⟨X₁, hX₁, X₂, hX₂, X₃, hX₃, h12, h13, h23⟩ := hthree
  have hpair : ∀ {A B : Subgroup G}, A ∈ S → B ∈ S → A ≠ B →
      n ^ 2 * Nat.card ↥(A ⊓ B) = Nat.card G ∧
        (A : Set G) * (B : Set G) = Set.univ ∧ A ⊓ B = Subgroup.center G :=
    fun hA hB hAB ↦ properCentralizer_pair_props hcnt htype
      ((hmemS _).mp hA).1 ((hmemS _).mp hA).2 ((hmemS _).mp hB).1 ((hmemS _).mp hB).2 hAB
  have hCA : Group.IsCAGroup G := by
    intro x hxZ
    let X := Subgroup.centralizer ({x} : Set G)
    have hX : X ∈ S := (hmemS X).mpr ⟨⟨x, rfl⟩, fun htop ↦
      hxZ ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton x))⟩
    refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩⟩
    change a * b = b * a
    by_cases haZ : a ∈ Subgroup.center G
    · exact (Subgroup.mem_center_iff.mp haZ b).symm
    · let W := Subgroup.centralizer ({a} : Set G)
      have hW : W ∈ S := (hmemS W).mpr ⟨⟨a, rfl⟩, fun htop ↦
        haZ ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton a))⟩
      have hWX : W = X := by
        by_contra hne
        have hx_inf : x ∈ W ⊓ X :=
          ⟨Subgroup.mem_centralizer_singleton_iff.mpr
            (Subgroup.mem_centralizer_singleton_iff.mp ha).symm,
            Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
        rw [(hpair hW hX hne).2.2] at hx_inf
        exact hxZ hx_inf
      have hbW : b ∈ W := hWX.symm ▸ hb
      exact (Subgroup.mem_centralizer_singleton_iff.mp hbW).symm
  have hcardQ : Nat.card (G ⧸ Subgroup.center G) = n ^ 2 := by
    have h1 := (hpair hX₁ hX₂ h12).1
    rw [(hpair hX₁ hX₂ h12).2.2,
      Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)] at h1
    exact Nat.mul_right_cancel Nat.card_pos h1.symm
  let π := QuotientGroup.mk' (Subgroup.center G)
  let T : ↥(S : Set (Subgroup G)) → Subgroup (G ⧸ Subgroup.center G) := fun X ↦ X.1.map π
  have hT : Subgroup.IsCongruencePartition T := by
    refine ⟨⟨⟨X₁, hX₁⟩, ⟨X₂, hX₂⟩, ⟨X₃, hX₃⟩,
      fun h ↦ h12 (congrArg Subtype.val h),
      fun h ↦ h13 (congrArg Subtype.val h),
      fun h ↦ h23 (congrArg Subtype.val h)⟩, ?_, ?_, ?_, ?_⟩
    · rintro ⟨X, hX⟩ hbot
      obtain ⟨⟨x, rfl⟩, hne⟩ := (hmemS X).mp hX
      have hxZ : x ∉ Subgroup.center G := fun hmem ↦ hne
        (Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hmem))
      have hx1 : π x = 1 := Subgroup.mem_bot.mp (hbot ▸
        ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr rfl, rfl⟩)
      exact hxZ ((QuotientGroup.eq_one_iff x).mp hx1)
    · rintro ⟨X, hX⟩ ⟨Y, hY⟩ hne
      have hXY : X ≠ Y := fun h ↦ hne (Subtype.ext h)
      refine eq_bot_iff.mpr ?_
      rintro q ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
      have hinv : x⁻¹ * y ∈ Subgroup.center G := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        change (π x)⁻¹ * π y = 1
        rw [hyx, inv_mul_cancel]
      have hyX : y ∈ X := by
        rw [show y = x * (x⁻¹ * y) from (mul_inv_cancel_left x y).symm]
        exact X.mul_mem hx (hZ_le_S X hX hinv)
      have hyZ : y ∈ Subgroup.center G := (hpair hX hY hXY).2.2 ▸ ⟨hyX, hy⟩
      exact Subgroup.mem_bot.mpr (hyx.symm.trans ((QuotientGroup.eq_one_iff y).mpr hyZ))
    · rintro ⟨X, hX⟩ ⟨Y, hY⟩ hne
      have hXY : X ≠ Y := fun h ↦ hne (Subtype.ext h)
      have hmul_univ := (hpair hX hY hXY).2.1
      refine Set.eq_univ_of_forall fun q ↦ ?_
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hg : g ∈ (X : Set G) * (Y : Set G) := by rw [hmul_univ]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg
      exact Set.mem_mul.mpr ⟨π a, ⟨a, ha, rfl⟩, π b, ⟨b, hb, rfl⟩, (map_mul π a b).symm⟩
    · refine Set.eq_univ_of_forall fun q ↦ ?_
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      by_cases hgZ : g ∈ Subgroup.center G
      · exact Set.mem_iUnion.mpr ⟨⟨X₁, hX₁⟩,
          ⟨1, X₁.one_mem, (map_one π).trans ((QuotientGroup.eq_one_iff g).mpr hgZ).symm⟩⟩
      · let X := Subgroup.centralizer ({g} : Set G)
        have hX : X ∈ S := (hmemS X).mpr ⟨⟨g, rfl⟩, fun htop ↦
          hgZ ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton g))⟩
        exact Set.mem_iUnion.mpr ⟨⟨X, hX⟩,
          ⟨g, Subgroup.mem_centralizer_singleton_iff.mpr rfl, rfl⟩⟩
  refine ⟨hCA, hcardQ, hT.isMulCommutative, ?_⟩
  rcases hT.surjective_pow_or_exists_prime_pow_eq_one with hsurj | ⟨p, hp, hpow, -⟩
  · exfalso
    have hnt := hT.nontrivial
    obtain ⟨q₀, hq₀⟩ := exists_ne (1 : G ⧸ Subgroup.center G)
    have hpos : Nat.card (G ⧸ Subgroup.center G) ≠ 0 := Nat.card_pos.ne'
    obtain ⟨q, hq⟩ := (hsurj (Nat.card (G ⧸ Subgroup.center G)) hpos).1 q₀
    exact hq₀ (hq.symm.trans pow_card_eq_one')
  · exact ⟨p, hp, hpow⟩

end Papers.arxiv_2305_17621
