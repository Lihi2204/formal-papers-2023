module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John S. Caughman, Ari J. Herman, Taiyo S.
   Terada, "The girth, odd girth, distance function, and diameter of generalized Johnson
   graphs", arXiv:2304.02864, https://arxiv.org/abs/2304.02864, DOI:
   https://doi.org/10.1016/j.disc.2017.08.022. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedJohnson

/-!
# Common Neighbors in Generalized Johnson Graphs

This module formalizes the global parameter regime and common-neighbor characterization for
generalized Johnson graphs `SimpleGraph.generalizedJohnsonGraph V k i` on `k`-subsets of a finite
ground set `V`, together with the resulting distance-`≤ 2`, distance-`2`, and distance-`> 2`
characterizations in terms of the intersection cardinality `(A.1 ∩ B.1).card`.

Under the global parameters `i < k`, `2 * k ≤ Fintype.card V`, and
`¬ (Fintype.card V = 2 * k ∧ i = 0)`, letting `Δ = Fintype.card V - 2 * k + 2 * i`:

1. **Global parameter consequences**: `Δ > 0`, `Δ > 1` precisely outside the odd-graph regime
   `(2k + 1, k, 0)`, and the vertex type `{s : Finset V // s.card = k}` is nontrivial.
2. **Common-neighbor condition**: two `k`-subsets `A` and `B` admit a common neighbor in
   `generalizedJohnsonGraph V k i` if and only if
   `max ((k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i)) (2 * (i : ℤ) - k) ≤ ((A.1 ∩ B.1).card : ℤ)`.
3. **Extended-distance consequences**: characterizations of `edist ≤ 2`, `edist = 2`, and
   `2 < edist` in `generalizedJohnsonGraph V k i`.

## Main declarations

- `Papers.arxiv_2304_02864.generalizedJohnsonGraph_eq_bot_of_eq`
- `Papers.arxiv_2304_02864.generalizedJohnsonGraph_eq_bot_of_card_eq`
- `Papers.arxiv_2304_02864.exists_iso_disjointUnion_K2_of_two_mul_zero`
- `Papers.arxiv_2304_02864.complIso_generalizedJohnsonGraph`
- `Papers.arxiv_2304_02864.gjParamDelta_pos`
- `Papers.arxiv_2304_02864.gjParamDelta_gt_one_iff`
- `Papers.arxiv_2304_02864.gjVertices_nonempty`
- `Papers.arxiv_2304_02864.gjVertices_nontrivial`
- `Papers.arxiv_2304_02864.exists_commonNeighbor_generalizedJohnsonGraph_iff`
- `Papers.arxiv_2304_02864.commonNeighbors_nonempty_generalizedJohnsonGraph_iff`
- `Papers.arxiv_2304_02864.edist_generalizedJohnsonGraph_le_two_of_le`
- `Papers.arxiv_2304_02864.edist_generalizedJohnsonGraph_eq_two_iff`
- `Papers.arxiv_2304_02864.two_lt_edist_generalizedJohnsonGraph_iff`

## Source correspondence

Corresponds to `arXiv:2304.02864` (*The girth, odd girth, distance function, and diameter of
generalized Johnson graphs* by J. S. Caughman, A. J. Herman, and T. S. Terada),
`main.tex`:
- Section 1 boundary and complement remarks (lines 153–154):
  `Papers.arxiv_2304_02864.generalizedJohnsonGraph_eq_bot_of_eq`,
  `Papers.arxiv_2304_02864.generalizedJohnsonGraph_eq_bot_of_card_eq`,
  `Papers.arxiv_2304_02864.exists_iso_disjointUnion_K2_of_two_mul_zero`,
  `Papers.arxiv_2304_02864.complIso_generalizedJohnsonGraph`.
- Definition `\label{global}` (lines 156–161): `Papers.arxiv_2304_02864.gjParamDelta_pos`,
  `Papers.arxiv_2304_02864.gjParamDelta_gt_one_iff`,
  `Papers.arxiv_2304_02864.gjVertices_nonempty`,
  `Papers.arxiv_2304_02864.gjVertices_nontrivial`.
- Lemma `\label{dist2-lem}` (lines 169–190):
  `Papers.arxiv_2304_02864.exists_commonNeighbor_generalizedJohnsonGraph_iff`,
  `Papers.arxiv_2304_02864.commonNeighbors_nonempty_generalizedJohnsonGraph_iff`,
  `Papers.arxiv_2304_02864.edist_generalizedJohnsonGraph_le_two_of_le`,
  `Papers.arxiv_2304_02864.edist_generalizedJohnsonGraph_eq_two_iff`,
  `Papers.arxiv_2304_02864.two_lt_edist_generalizedJohnsonGraph_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02864

open SimpleGraph Finset

/-! ### 1. Section 1 Boundary Cases and Global Parameter Consequences -/

section SectionOneRecalls

/-- When `k = i`, `generalizedJohnsonGraph V k i` is edgeless (`⊥`). -/
theorem generalizedJohnsonGraph_eq_bot_of_eq (V : Type*) [DecidableEq V] {k i : ℕ} (hki : k = i) :
    generalizedJohnsonGraph V k i = ⊥ :=
  hki ▸ generalizedJohnsonGraph_self V k

/-- When `Fintype.card V = k`, `generalizedJohnsonGraph V k i` is edgeless (`⊥`). -/
theorem generalizedJohnsonGraph_eq_bot_of_card_eq {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ}
    (hcard : Fintype.card V = k) : generalizedJohnsonGraph V k i = ⊥ :=
  generalizedJohnsonGraph_eq_bot_of_card_le hcard.le

/-- When `Fintype.card V = 2 * k` and `0 < k`, `generalizedJohnsonGraph V k 0` is isomorphic to
the disjoint union of `(2 * k).choose k / 2` copies of `K₂`. -/
theorem exists_iso_disjointUnion_K2_of_two_mul_zero {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hcard : Fintype.card V = 2 * k) (hk : 0 < k) :
    Nonempty (generalizedJohnsonGraph V k 0 ≃g
      disjointUnion (fun _ : Fin ((2 * k).choose k / 2) ↦ (⊤ : SimpleGraph (Fin 2)))) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := exists_iso_disjointUnion_top_fin_two_of_two_mul_zero hcard hk
  have hneq : n = (2 * k).choose k / 2 := by rw [← hcard]; omega
  exact ⟨hneq ▸ e⟩

/-- Complement isomorphism `J(v, k, i) ≃g J(v, v - k, v - 2k + i)` for `k ≤ v` and
`2 * k ≤ v + i`. -/
abbrev complIso_generalizedJohnsonGraph :=
  @SimpleGraph.generalizedJohnsonGraphComplIso

end SectionOneRecalls

section GlobalParams

variable {V : Type*} [Fintype V] {k i : ℕ}

/-- Under `2 * k ≤ Fintype.card V` and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, the quantity
`Δ = Fintype.card V - 2 * k + 2 * i` is strictly positive. -/
theorem gjParamDelta_pos (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    0 < Fintype.card V - 2 * k + 2 * i := by
  omega

/-- Under `2 * k ≤ Fintype.card V` and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, the quantity
`Δ = Fintype.card V - 2 * k + 2 * i` exceeds `1` if and only if the parameters are not in the
odd-graph case `(Fintype.card V = 2 * k + 1 ∧ i = 0)`. -/
theorem gjParamDelta_gt_one_iff (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    1 < Fintype.card V - 2 * k + 2 * i ↔ ¬ (Fintype.card V = 2 * k + 1 ∧ i = 0) := by
  omega

/-- Under `2 * k ≤ Fintype.card V`, the vertex type `{s : Finset V // s.card = k}` is nonempty. -/
theorem gjVertices_nonempty (h2k : 2 * k ≤ Fintype.card V) :
    Nonempty {s : Finset V // s.card = k} := by
  have hk_le : k ≤ (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨A, -, hAcard⟩ := (Finset.univ : Finset V).exists_subset_card_eq hk_le
  exact ⟨⟨A, hAcard⟩⟩

/-- Under `i < k` and `2 * k ≤ Fintype.card V`, the vertex type `{s : Finset V // s.card = k}` is
nontrivial. -/
theorem gjVertices_nontrivial (hik : i < k) (h2k : 2 * k ≤ Fintype.card V) :
    Nontrivial {s : Finset V // s.card = k} := by
  classical
  obtain ⟨⟨A, hAcard⟩⟩ := gjVertices_nonempty (V := V) h2k
  have hAc : k ≤ (Aᶜ).card := by
    rw [Finset.card_compl, hAcard]
    omega
  obtain ⟨B, hBsub, hBcard⟩ := (Aᶜ).exists_subset_card_eq hAc
  refine ⟨⟨A, hAcard⟩, ⟨B, hBcard⟩, fun hAB ↦ ?_⟩
  have hAB' : A = B := congrArg Subtype.val hAB
  obtain ⟨x, hxA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  exact Finset.mem_compl.mp (hBsub (hAB' ▸ hxA)) hxA

end GlobalParams

/-! ### 2. Common Neighbor Characterization and Distance-`2` Corollaries -/

section CommonNeighbor

private lemma card_sdiff_eq_card_sub_inter {V : Type*} [DecidableEq V] (A B : Finset V) :
    (A \ B).card = A.card - (A ∩ B).card := by
  have h := Finset.card_sdiff_add_card_inter A B
  omega

variable {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ}

private lemma card_inter_le_card_inter_add_compl (A B C : Finset V) :
    C.card + (A ∩ B ∩ C).card ≤ (A ∩ C).card + (B ∩ C).card + (A ∪ B)ᶜ.card := by
  have hsub : C ⊆ (A ∩ C) ∪ (B ∩ C) ∪ (A ∪ B)ᶜ := by
    intro z hzC
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    by_cases hzA : z ∈ A
    · exact Or.inl (Or.inl ⟨hzA, hzC⟩)
    · by_cases hzB : z ∈ B
      · exact Or.inl (Or.inr ⟨hzB, hzC⟩)
      · exact Or.inr (fun h ↦ h.elim hzA hzB)
  have h1 : C.card ≤ ((A ∩ C) ∪ (B ∩ C) ∪ (A ∪ B)ᶜ).card := Finset.card_le_card hsub
  have h2 : ((A ∩ C) ∪ (B ∩ C) ∪ (A ∪ B)ᶜ).card ≤ ((A ∩ C) ∪ (B ∩ C)).card + (A ∪ B)ᶜ.card :=
    Finset.card_union_le _ _
  have h3 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have h4 : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext z
    simp only [Finset.mem_inter]
    tauto
  rw [h4] at h3
  omega

/-- **Common Neighbor Condition** for generalized Johnson graphs: under `i < k`,
`2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, two `k`-subsets `A` and `B`
have a common neighbor in `generalizedJohnsonGraph V k i` if and only if
`max ((k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i)) (2 * (i : ℤ) - k) ≤ ((A.1 ∩ B.1).card : ℤ)`.
-/
theorem exists_commonNeighbor_generalizedJohnsonGraph_iff (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (A B : {s : Finset V // s.card = k}) :
    (∃ C, (generalizedJohnsonGraph V k i).Adj A C ∧ (generalizedJohnsonGraph V k i).Adj B C) ↔
      max ((k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i)) (2 * (i : ℤ) - k) ≤
        ((A.1 ∩ B.1).card : ℤ) := by
  have hki : k ≠ i := by omega
  have hcard_venn := card_union_add_card_compl A.1 B.1
  rw [A.2, B.2] at hcard_venn
  have hx_le_k : (A.1 ∩ B.1).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
  constructor
  · rintro ⟨C, hAC, hBC⟩
    rw [generalizedJohnsonGraph_adj_iff_of_ne hki] at hAC hBC
    set s := (A.1 ∩ B.1 ∩ C.1).card
    have hs_le_x : s ≤ (A.1 ∩ B.1).card := Finset.card_le_card Finset.inter_subset_left
    have hs_le_i : s ≤ i := by
      have hsub : A.1 ∩ B.1 ∩ C.1 ⊆ A.1 ∩ C.1 := by
        intro z hz
        simp only [Finset.mem_inter] at hz ⊢
        exact ⟨hz.1.1, hz.2⟩
      exact (Finset.card_le_card hsub).trans_eq hAC
    have h2i_sub_k : (A.1 ∩ C.1).card + (B.1 ∩ C.1).card ≤ C.1.card + s := by
      have hu := Finset.card_union_add_card_inter (A.1 ∩ C.1) (B.1 ∩ C.1)
      have hsub : (A.1 ∩ C.1) ∪ (B.1 ∩ C.1) ⊆ C.1 :=
        Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hle : ((A.1 ∩ C.1) ∪ (B.1 ∩ C.1)).card ≤ C.1.card := Finset.card_le_card hsub
      have hinter : (A.1 ∩ C.1) ∩ (B.1 ∩ C.1) = A.1 ∩ B.1 ∩ C.1 := by
        ext z
        simp only [Finset.mem_inter]
        tauto
      rw [hinter] at hu
      omega
    have hcompl := card_inter_le_card_inter_add_compl A.1 B.1 C.1
    rw [C.2, hAC, hBC] at h2i_sub_k hcompl
    omega
  · intro hbound
    set x := (A.1 ∩ B.1).card
    set sZ : ℤ := max 0 (max ((i : ℤ) + (x : ℤ) - k) (2 * (i : ℤ) - k))
    have hsZ_nonneg : 0 ≤ sZ := le_max_left _ _
    set s : ℕ := sZ.toNat
    have hs_cast : (s : ℤ) = sZ := Int.toNat_of_nonneg hsZ_nonneg
    have hs_le_i : s ≤ i := by omega
    have h2i_le_ks : 2 * i ≤ k + s := by omega
    have hp_le : i - s ≤ (A.1 \ B.1).card := by
      rw [card_sdiff_eq_card_sub_inter, A.2]
      omega
    have hq_le : i - s ≤ (B.1 \ A.1).card := by
      rw [card_sdiff_eq_card_sub_inter, B.2, Finset.inter_comm]
      omega
    have hr_le : s ≤ (A.1 ∩ B.1).card := by omega
    have ht_le : k + s - 2 * i ≤ (A.1 ∪ B.1)ᶜ.card := by omega
    obtain ⟨C, hCcard, hAC, hBC, _⟩ :=
      exists_finset_card_inter_triple A.1 B.1 hp_le hq_le hr_le ht_le
    have hCcard_k : C.card = k := by omega
    have hAC_i : (A.1 ∩ C).card = i := by omega
    have hBC_i : (B.1 ∩ C).card = i := by omega
    refine ⟨⟨C, hCcard_k⟩, ?_, ?_⟩
    · exact (generalizedJohnsonGraph_adj_iff_of_ne hki A ⟨C, hCcard_k⟩).mpr hAC_i
    · exact (generalizedJohnsonGraph_adj_iff_of_ne hki B ⟨C, hCcard_k⟩).mpr hBC_i

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, the common
neighborhood `(generalizedJohnsonGraph V k i).commonNeighbors A B` is nonempty if and only if
`max ((k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i)) (2 * (i : ℤ) - k) ≤ ((A.1 ∩ B.1).card : ℤ)`.
-/
theorem commonNeighbors_nonempty_generalizedJohnsonGraph_iff (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (A B : {s : Finset V // s.card = k}) :
    ((generalizedJohnsonGraph V k i).commonNeighbors A B).Nonempty ↔
      max ((k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i)) (2 * (i : ℤ) - k) ≤
        ((A.1 ∩ B.1).card : ℤ) := by
  simp only [Set.Nonempty, mem_commonNeighbors]
  exact exists_commonNeighbor_generalizedJohnsonGraph_iff hik h2k hne A B

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, whenever
`A` and `B` satisfy the common-neighbor threshold
`max ((k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i)) (2 * (i : ℤ) - k) ≤ ((A.1 ∩ B.1).card : ℤ)`,
their extended distance in `generalizedJohnsonGraph V k i` is at most `2`. -/
theorem edist_generalizedJohnsonGraph_le_two_of_le (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    {A B : {s : Finset V // s.card = k}}
    (h : max ((k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i)) (2 * (i : ℤ) - k) ≤
      ((A.1 ∩ B.1).card : ℤ)) :
    (generalizedJohnsonGraph V k i).edist A B ≤ 2 := by
  obtain ⟨C, hAC, hBC⟩ :=
    (exists_commonNeighbor_generalizedJohnsonGraph_iff hik h2k hne A B).mpr h
  let hwalk : (generalizedJohnsonGraph V k i).Walk A B :=
    Walk.cons hAC (Walk.cons hBC.symm Walk.nil)
  exact hwalk.edist_le

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, two vertices
`A` and `B` are at extended distance `2` in `generalizedJohnsonGraph V k i` if and only if
`A ≠ B`, `(A.1 ∩ B.1).card ≠ i`, and
`max ((k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i)) (2 * (i : ℤ) - k) ≤ ((A.1 ∩ B.1).card : ℤ)`.
-/
theorem edist_generalizedJohnsonGraph_eq_two_iff (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (A B : {s : Finset V // s.card = k}) :
    (generalizedJohnsonGraph V k i).edist A B = 2 ↔
      A ≠ B ∧ (A.1 ∩ B.1).card ≠ i ∧
        max ((k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i)) (2 * (i : ℤ) - k) ≤
          ((A.1 ∩ B.1).card : ℤ) := by
  rw [edist_eq_two_iff, generalizedJohnsonGraph_adj_iff_of_ne (by omega : k ≠ i),
    commonNeighbors_nonempty_generalizedJohnsonGraph_iff hik h2k hne A B]

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, two vertices
`A` and `B` have extended distance strictly greater than `2` in `generalizedJohnsonGraph V k i` if
and only if `A ≠ B`, `(A.1 ∩ B.1).card ≠ i`, and
`((A.1 ∩ B.1).card : ℤ) < max ((k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i)) (2 * (i : ℤ) - k)`.
-/
theorem two_lt_edist_generalizedJohnsonGraph_iff (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (A B : {s : Finset V // s.card = k}) :
    2 < (generalizedJohnsonGraph V k i).edist A B ↔
      A ≠ B ∧ (A.1 ∩ B.1).card ≠ i ∧
        ((A.1 ∩ B.1).card : ℤ) <
          max ((k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i)) (2 * (i : ℤ) - k) := by
  rw [two_lt_edist_iff, generalizedJohnsonGraph_adj_iff_of_ne (by omega : k ≠ i),
    ← Set.not_nonempty_iff_eq_empty,
    commonNeighbors_nonempty_generalizedJohnsonGraph_iff hik h2k hne A B, not_le]

end CommonNeighbor

end Papers.arxiv_2304_02864
