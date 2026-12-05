module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaocong He, Yongtao Li, Lihua Feng, "Spectral extremal graphs without intersecting triangles as a
minor", arXiv:2301.06008, https://arxiv.org/abs/2301.06008 (published in The Electronic Journal of
Combinatorics, 2024, https://doi.org/10.37236/11808). Original paper copyright (c) 2023-2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Papers.arxiv_2301_06008.Defs

import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Papers.arxiv_2301_06008.FsStructure
import Papers.arxiv_2301_06008.Preliminaries

/-!
# Section 4 Claims 1–7 for $F_s$-Minor-Free Spectral Maximizers (`arXiv:2301.06008`)

This module formalizes all seven progressive refinement claims in Section 4 of Xiaocong He,
Yongtao Li, and Lihua Feng, *Spectral extremal graphs without intersecting triangles as a minor*
(`arXiv:2301.06008`, EJC 2024), under standard Lean axioms:

1. **Partition and degree bounds (Claims 1–3)**: for an $F_s$-minor-free spectral maximizer `G` with
   unit-max positive Perron eigenvector `x`, `L = {v | ε < x v}` and `S = {v | x v ≤ ε}` satisfy
   `#L = O(√n)`, `#(G.interedges L S) ≤ (s + ε) n`, and `2 #E(G[L]) ≤ ε n`; any `u` with
   `1 - α ≤ x u` has degree `≥ (1 - C₃ (α + ε)) n`, yielding `A ⊆ L` of size `s` with entries and
   normalized degrees at least `1 - C₄ ε`.
2. **Exact structural refinement (Claims 4–7)**: `A` is a clique, entries outside `A` are
   `≤ 1 / (C₁ + 3)`, common neighbors `B` of `A` are independent, and `V \ (A ∪ B) = ∅` via
   degeneracy ordering and Rayleigh perturbation against `K_s ∨ I_{n-s}`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2301_06008`:

* `friendshipMinorFree_claim1_bounds`
* `friendshipMinorFree_claim2_degree_ge`
* `friendshipMinorFree_claim3_exists_high_degree_set`
* `friendshipMinorFree_claim4_isClique`
* `friendshipMinorFree_claim5_entry_le`
* `friendshipMinorFree_claim6_common_neighbors_indep`
* `friendshipMinorFree_claim7_remainder_empty_and_degree_eq`

## Source correspondence

* Section 4, Claims 1–3:
  `friendshipMinorFree_claim1_bounds`, `friendshipMinorFree_claim2_degree_ge`,
  `friendshipMinorFree_claim3_exists_high_degree_set`.
* Section 4, Claims 4–7:
  `friendshipMinorFree_claim4_isClique`, `friendshipMinorFree_claim5_entry_le`,
  `friendshipMinorFree_claim6_common_neighbors_indep`,
  `friendshipMinorFree_claim7_remainder_empty_and_degree_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_06008

open SimpleGraph
open scoped Finset Matrix

universe u

/-! ### 1. Combinatorial, Spectral, and Split-Model Helpers -/

section Helpers

private def fsMaderConst (s : ℕ) : ℝ := 2 * (2 : ℝ) ^ (2 * s + 1)

private lemma fsMaderConst_eq (s : ℕ) : fsMaderConst s = 2 * (2 : ℝ) ^ (2 * s + 1) := rfl

private lemma eight_le_fsMaderConst {s : ℕ} (hs : 1 ≤ s) : 8 ≤ fsMaderConst s := by
  have h : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * s + 1) :=
    (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [fsMaderConst_eq]; linarith

private lemma mem_filter_univ_of_forall {V : Type*} [Fintype V] {p : V → Prop}
    {dp : DecidablePred p} {x : V} (hx : p x) : x ∈ @Finset.filter V p dp Finset.univ :=
  (@Finset.mem_filter V p dp Finset.univ x).mpr ⟨Finset.mem_univ x, hx⟩

private lemma two_mul_card_edgeFinset_le_fsMaderConst {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} (hfree : ¬ IsMinor (friendshipGraph s) G) :
    2 * (#G.edgeFinset : ℝ) ≤ fsMaderConst s * (Fintype.card V : ℝ) := by
  have hnat := card_edgeFinset_le_of_not_isMinor hfree
  rw [natCard_friendshipGraph_verts] at hnat
  have hreal : (#G.edgeFinset : ℝ) ≤ (2 : ℝ) ^ (2 * s + 1) * (Fintype.card V : ℝ) := by
    exact_mod_cast hnat
  rw [fsMaderConst_eq]; linarith

private lemma two_mul_card_edgeFinset_induce_le_fsMaderConst {V : Type*} {G : SimpleGraph V}
    {s : ℕ} (hfree : ¬ IsMinor (friendshipGraph s) G) (X : Finset V)
    [Fintype (X : Set V)] [DecidableRel (G.induce (X : Set V)).Adj] :
    2 * (#((G.induce (X : Set V)).edgeFinset) : ℝ) ≤ fsMaderConst s * (#X : ℝ) := by
  have h := two_mul_card_edgeFinset_le_fsMaderConst fun hm ↦
    hfree (hm.trans (isMinor_induce G (X : Set V)))
  rwa [show Fintype.card (X : Set V) = #X by simp] at h

private lemma two_mul_card_edgeFinset_induce_le_card_verts {V : Type*} [Fintype V]
    {G : SimpleGraph V} {s : ℕ} (hs : 1 ≤ s) (hfree : ¬ IsMinor (friendshipGraph s) G)
    (X : Finset V) [Fintype (X : Set V)] [DecidableRel (G.induce (X : Set V)).Adj] :
    2 * (#((G.induce (X : Set V)).edgeFinset) : ℝ) ≤ fsMaderConst s * (Fintype.card V : ℝ) := by
  have hX : (#X : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ X
  exact (two_mul_card_edgeFinset_induce_le_fsMaderConst hfree X).trans
    (mul_le_mul_of_nonneg_left hX (by linarith [eight_le_fsMaderConst hs]))

private lemma card_interedges_eq_sum_filter {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) :
    #(G.interedges X Y) = ∑ u ∈ X, #(Y.filter (G.Adj u)) := by
  rw [G.interedges_def, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]

private lemma card_interedges_self_eq_two_mul_induce {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) [Fintype (X : Set V)]
    [DecidableRel (G.induce (X : Set V)).Adj] :
    #(G.interedges X X) = 2 * #((G.induce (X : Set V)).edgeFinset) := by
  let GX := G.induce (X : Set V)
  rw [card_interedges_eq_sum_filter, ← GX.sum_degrees_eq_twice_card_edges]
  refine (Finset.sum_bij (fun (u : (X : Set V)) _ ↦ u.1) (fun u _ ↦ u.2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun u hu ↦ ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩)
    fun u _ ↦ ?_).symm
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_bij (fun (v : (X : Set V)) _ ↦ v.1)
    (fun v hv ↦ Finset.mem_filter.mpr ⟨v.2, (mem_neighborFinset GX u v).mp hv⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).1⟩,
      (mem_neighborFinset GX u _).mpr (Finset.mem_filter.mp hv).2, rfl⟩

section FiniteDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma degree_eq_add_filter_of_partition {X Y : Finset V}
    (hdisj : Disjoint X Y) (hcov : X ∪ Y = Finset.univ) (u : V) :
    G.degree u = #(X.filter (G.Adj u)) + #(Y.filter (G.Adj u)) := by
  rw [← Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ X) (Finset.filter_subset _ Y)),
    ← Finset.filter_union, hcov, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree]

private lemma sum_degree_part_left {L S : Finset V}
    (hdisj : Disjoint L S) (hcov : L ∪ S = Finset.univ) :
    ∑ u ∈ L, G.degree u = 2 * #((G.induce (L : Set V)).edgeFinset) + #(G.interedges L S) := by
  simp_rw [degree_eq_add_filter_of_partition G hdisj hcov, Finset.sum_add_distrib,
    ← card_interedges_eq_sum_filter, card_interedges_self_eq_two_mul_induce]

private lemma sum_degree_part_right {L S : Finset V}
    (hdisj : Disjoint L S) (hcov : L ∪ S = Finset.univ) :
    ∑ u ∈ S, G.degree u = #(G.interedges L S) + 2 * #((G.induce (S : Set V)).edgeFinset) := by
  have := G.symm
  rw [sum_degree_part_left G hdisj.symm (Finset.union_comm L S ▸ hcov), add_comm,
    G.interedges_def, G.interedges_def]
  exact congrArg (· + _) (Rel.card_interedges_comm S L)

private lemma sum_degree_small_part_le {L S : Finset V} {x : V → ℝ} {ε : ℝ}
    (hdisj : Disjoint L S) (hcov : L ∪ S = Finset.univ) (hS_le : ∀ z ∈ S, x z ≤ ε) :
    ∑ z ∈ S, (G.degree z : ℝ) * x z ≤
      ε * ((#(G.interedges L S) : ℝ) + 2 * (#((G.induce (S : Set V)).edgeFinset) : ℝ)) := by
  have hdegS : (∑ z ∈ S, (G.degree z : ℝ)) =
      (#(G.interedges L S) : ℝ) + 2 * (#((G.induce (S : Set V)).edgeFinset) : ℝ) := by
    have := sum_degree_part_right G hdisj hcov; exact_mod_cast this
  rw [← hdegS, Finset.mul_sum]
  exact Finset.sum_le_sum fun z hz ↦ by
    nlinarith [hS_le z hz, Nat.cast_nonneg (α := ℝ) (G.degree z)]

end FiniteDecidable

private lemma partition_gt_le {V : Type*} [Fintype V] [DecidableEq V] (x : V → ℝ) (ε : ℝ) :
    Disjoint (Finset.univ.filter fun v ↦ ε < x v) (Finset.univ.filter fun v ↦ x v ≤ ε) ∧
      (Finset.univ.filter fun v ↦ ε < x v) ∪ (Finset.univ.filter fun v ↦ x v ≤ ε) =
        Finset.univ := by
  refine ⟨Finset.disjoint_left.mpr fun _ h1 h2 ↦
    not_lt_of_ge (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2, ?_⟩
  ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun _ ↦ trivial, fun _ ↦ lt_or_ge ε (x v)⟩

private lemma mul_sqrt_div_le_eps_mul {K L_r C₁ ε s_r n_r : ℝ}
    (hK : 0 ≤ K) (hε : 0 < ε) (hs : 0 < s_r) (hn : 0 < n_r)
    (hL : L_r ≤ 2 * C₁ * Real.sqrt n_r / (ε * Real.sqrt s_r))
    (hB : (2 * C₁ * K / (ε ^ 2 * Real.sqrt s_r)) ^ 2 ≤ n_r) : K * L_r ≤ ε * n_r := by
  have hsqrt_s : 0 < Real.sqrt s_r := Real.sqrt_pos.mpr hs
  have hle : 2 * C₁ * K / (ε ^ 2 * Real.sqrt s_r) ≤ Real.sqrt n_r :=
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.sqrt_nonneg _) (by rwa [Real.sq_sqrt hn.le])
  have h1 := (div_le_iff₀ (mul_pos (sq_pos_of_pos hε) hsqrt_s)).mp hle
  calc K * L_r ≤ K * (2 * C₁ * Real.sqrt n_r / (ε * Real.sqrt s_r)) :=
        mul_le_mul_of_nonneg_left hL hK
    _ = (2 * C₁ * K) * Real.sqrt n_r / (ε * Real.sqrt s_r) := by ring
    _ ≤ (Real.sqrt n_r * (ε ^ 2 * Real.sqrt s_r)) * Real.sqrt n_r / (ε * Real.sqrt s_r) := by gcongr
    _ = ε * n_r := by
        have : ε * Real.sqrt s_r ≠ 0 := (mul_pos hε hsqrt_s).ne'
        rw [show (Real.sqrt n_r * (ε ^ 2 * Real.sqrt s_r)) * Real.sqrt n_r /
          (ε * Real.sqrt s_r) = ε * (Real.sqrt n_r) ^ 2 by field_simp, Real.sq_sqrt hn.le]

private lemma eig_row_sum {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ} (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (u : V) :
    G.adjSpectralRadius * x u = ∑ z ∈ G.neighborFinset u, x z := by
  have h := congrFun heig u
  simp only [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h; exact h.symm

private lemma adjSpectralRadius_mul_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V → ℝ} (hx_le : ∀ v, x v ≤ 1)
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (u : V) :
    G.adjSpectralRadius * x u ≤ (G.degree u : ℝ) := by
  rw [eig_row_sum heig u]
  exact (Finset.sum_le_sum fun z _ ↦ hx_le z).trans_eq (by simp [card_neighborFinset_eq_degree])

private lemma sum_univ_sum_neighborFinset_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    ∑ v : V, ∑ z ∈ G.neighborFinset v, x z = ∑ z : V, (G.degree z : ℝ) * x z := by
  have hcomm :
      ∑ v : V, ∑ z ∈ G.neighborFinset v, x z = ∑ z : V, ∑ _v ∈ G.neighborFinset z, x z := by
    simp_rw [neighborFinset_eq_filter, Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [adj_comm]
  exact hcomm.trans (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul])

private lemma sum_degree_mul_eq_adjSpectralRadius_mul_sum {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ}
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    ∑ v : V, (G.degree v : ℝ) * x v = G.adjSpectralRadius * ∑ v : V, x v := by
  rw [← sum_univ_sum_neighborFinset_eq G x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ (eig_row_sum heig v).symm

private lemma max_friendshipMinorFree_adjSpectralRadius_bounds {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} (hs : 1 ≤ s) (hn : 2 * s ≤ Fintype.card V)
    (hmax : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      ¬ IsMinor (friendshipGraph s) G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius) :
    0 < G.adjSpectralRadius ∧
      Real.sqrt ((s : ℝ) * ((Fintype.card V - s : ℕ) : ℝ)) ≤ G.adjSpectralRadius ∧
      (s : ℝ) * ((Fintype.card V : ℝ) - (s : ℝ)) ≤ G.adjSpectralRadius ^ 2 := by
  have hs_n : s ≤ Fintype.card V := by omega
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hns_pos : (0 : ℝ) < ((Fintype.card V - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ_ge := sqrt_mul_le_adjSpectralRadius_of_max_friendshipMinorFree hs hs_n
    fun G' _ _ hfree' ↦ hmax G' hfree'
  refine ⟨lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos hs_pos hns_pos)) hρ_ge, hρ_ge, ?_⟩
  rw [← Nat.cast_sub hs_n, ← Real.sq_sqrt (mul_nonneg hs_pos.le hns_pos.le)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hρ_ge 2

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha,
      show t a ∪ s.biUnion t = t a ∪ (s.biUnion t \ t a) from
        Finset.union_sdiff_self_eq_union.symm, Finset.sum_union Finset.disjoint_sdiff]
    linarith [Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_subset (s := s.biUnion t) (t := t a)) fun b _ _ ↦ hf b]

private lemma common_neighbors_disjoint {V : Type*} {G : SimpleGraph V}
    {A B : Finset V} (hB : ∀ b, b ∈ B ↔ ∀ a ∈ A, G.Adj a b) : Disjoint A B :=
  Finset.disjoint_left.mpr fun a ha hb ↦ G.loopless.irrefl a ((hB a).mp hb a ha)

private lemma common_neighbors_card_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} {s : ℕ} {η : ℝ}
    (hA : #A = s) (hB : ∀ b, b ∈ B ↔ ∀ a ∈ A, G.Adj a b)
    (hdeg : ∀ a ∈ A, (1 - η) * (Fintype.card V : ℝ) ≤ (G.degree a : ℝ)) :
    (1 - (s : ℝ) * η) * (Fintype.card V : ℝ) ≤ (#B : ℝ) ∧
      (#(Finset.univ \ (A ∪ B)) : ℝ) ≤ (s : ℝ) * η * (Fintype.card V : ℝ) := by
  let Bc := Finset.univ \ B
  have hcov_Bc : Bc ⊆ A.biUnion (fun a ↦ Finset.univ \ G.neighborFinset a) := fun v hv ↦ by
    have hnot : ¬ ∀ a ∈ A, G.Adj a v := fun hall ↦ (Finset.mem_sdiff.mp hv).2 ((hB v).mpr hall)
    push Not at hnot; obtain ⟨a, haA, hnav⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨a, haA, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ v, fun hm ↦ hnav ((mem_neighborFinset G a v).mp hm)⟩⟩
  have h1 : (#Bc : ℝ) ≤ ∑ a ∈ A, (#(Finset.univ \ G.neighborFinset a) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov_Bc).trans Finset.card_biUnion_le
  have h2 : ∀ a ∈ A, (#(Finset.univ \ G.neighborFinset a) : ℝ) ≤ η * (Fintype.card V : ℝ) := by
    intro a ha
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      card_neighborFinset_eq_degree, Nat.cast_sub (G.degree_lt_card_verts a).le]
    linarith [hdeg a ha]
  have hBc_real : (#Bc : ℝ) ≤ (s : ℝ) * η * (Fintype.card V : ℝ) :=
    (h1.trans (Finset.sum_le_sum h2)).trans_eq
      (by rw [Finset.sum_const, hA, nsmul_eq_mul]; ring)
  have hnat : #B + #Bc = Fintype.card V := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]
    have := Finset.card_le_univ B; omega
  have hB_add : (#B : ℝ) + (#Bc : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hnat
  have hR_le : (#(Finset.univ \ (A ∪ B)) : ℝ) ≤ (#Bc : ℝ) := by
    exact_mod_cast Finset.card_le_card fun v hv ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1,
      fun hvB ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right A hvB)⟩
  exact ⟨by linarith, hR_le.trans hBc_real⟩

private lemma two_mul_le_card_common_neighbors {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} {s : ℕ} {η : ℝ}
    (hη : (s : ℝ) * η < 1) (hN : Nat.ceil ((2 * (s : ℝ)) / (1 - (s : ℝ) * η)) ≤ Fintype.card V)
    (hA : #A = s) (hB : ∀ b, b ∈ B ↔ ∀ a ∈ A, G.Adj a b)
    (hdeg : ∀ a ∈ A, (1 - η) * (Fintype.card V : ℝ) ≤ (G.degree a : ℝ)) : 2 * s ≤ #B := by
  classical
  obtain ⟨hB_ge, _⟩ := common_neighbors_card_bounds hA hB hdeg
  have hdiv : (2 * (s : ℝ)) / (1 - (s : ℝ) * η) ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hmul := (div_le_iff₀ (by linarith : 0 < 1 - (s : ℝ) * η)).mp hdiv
  have hreal : ((2 * s : ℕ) : ℝ) ≤ (#B : ℝ) := by push_cast; linarith
  exact_mod_cast hreal

private lemma eta_bounds_of_prod_le {s : ℕ} (hs : 1 ≤ s) {η : ℝ}
    (hη : (2 * (2 : ℝ) ^ (2 * s + 1) + (s : ℝ)) * η *
      (2 * (2 : ℝ) ^ (2 * s + 1) + 3) ≤ 1 / 4) :
    2 * (s : ℝ) * η < 1 ∧ (s : ℝ) * η < 1 ∧ η < 2 / (fsMaderConst s + 3) := by
  have hC₁ : 8 ≤ fsMaderConst s := eight_le_fsMaderConst hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hη' : (fsMaderConst s + (s : ℝ)) * η * (fsMaderConst s + 3) ≤ 1 / 4 := by
    rwa [fsMaderConst_eq]
  have h1 : 2 * (s : ℝ) * η < 1 := by
    by_cases h0 : η ≤ 0
    · nlinarith
    · push Not at h0
      have : 2 * (s : ℝ) ≤ 2 * (fsMaderConst s + (s : ℝ)) * (fsMaderConst s + 3) := by nlinarith
      nlinarith
  refine ⟨h1, by by_cases h0 : η ≤ 0 <;> nlinarith, (lt_div_iff₀ (by linarith)).mpr ?_⟩
  by_cases h0 : η ≤ 0 <;> nlinarith

private def splitModel {V : Type*} (A : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (u ∈ A ∨ v ∈ A)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp] private lemma splitModel_adj {V : Type*} {A : Finset V} {u v : V} :
    (splitModel A).Adj u v ↔ u ≠ v ∧ (u ∈ A ∨ v ∈ A) := Iff.rfl

private instance instDecidableRelSplitModelAdj {V : Type*} [DecidableEq V] (A : Finset V) :
    DecidableRel (splitModel A).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

private noncomputable def splitModelIso {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) {s : ℕ} (hA : #A = s) :
    splitModel A ≃g splitExtremalGraph s (Fintype.card V - s) := by
  let eA : (A : Set V) ≃ Fin s := Fintype.equivOfCardEq (by simp [hA])
  let eAc : ((Finset.univ \ A : Finset V) : Set V) ≃ Fin (Fintype.card V - s) :=
    Fintype.equivOfCardEq (by simp [hA])
  let φ : V ≃ Fin s ⊕ Fin (Fintype.card V - s) :=
    { toFun := fun v ↦ if hv : v ∈ A then .inl (eA ⟨v, hv⟩)
        else .inr (eAc ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
      invFun := Sum.elim (fun i ↦ (eA.symm i).1) (fun j ↦ (eAc.symm j).1)
      left_inv := fun v ↦ by by_cases hv : v ∈ A <;> simp [hv]
      right_inv := Sum.rec (fun _ ↦ by simp)
        fun j ↦ by simp [(Finset.mem_sdiff.mp (eAc.symm j).2).2] }
  refine ⟨φ, fun {u v} ↦ ?_⟩
  change (splitExtremalGraph s (Fintype.card V - s)).Adj (φ u) (φ v) ↔ (splitModel A).Adj u v
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
  · simp only [φ, Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, splitExtremalGraph_adj_inl, splitModel_adj,
      or_self, and_true, ne_eq, eA.injective.eq_iff, Subtype.mk.injEq]
  · have hne : u ≠ v := fun h ↦ hv (h ▸ hu); simp [φ, hu, hv, hne]
  · have hne : u ≠ v := fun h ↦ hu (h.symm ▸ hv); simp [φ, hu, hv, hne]
  · simp [φ, hu, hv]

end Helpers

/-! ### 2. Section 4 Claim 1: Large-Entry Vertex Partition Bounds -/

section Claim1

/-- For `1 ≤ s` and `0 < ε < 1`, there exists `N₁ : ℕ` such that for any finite graph `G` on at
least `N₁` vertices maximizing `adjSpectralRadius` among all $F_s$-minor-free graphs on `V` and any
eigenvector `x` for `G.adjSpectralRadius` bounded above by `1` with maximum entry `1`, the vertex
partition `L = {v | ε < x v}` and `S = {v | x v ≤ ε}` satisfies `L.Nonempty`,
`#L ≤ 2 C₁ √|V| / (ε √s)`, `#(G.interedges L S) ≤ (s + ε) |V|`, and `2 #E(G[L]) ≤ ε |V|`, where
`C₁ = 2 · 2^(2s + 1)`. -/
theorem friendshipMinorFree_claim1_bounds {s : ℕ} (hs : 1 ≤ s) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ N₁ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ),
      N₁ ≤ Fintype.card V → ¬ IsMinor (friendshipGraph s) G →
      (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
        ¬ IsMinor (friendshipGraph s) G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius) →
      (∀ v, x v ≤ 1) → (∃ w, x w = 1) →
      G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
      let L := Finset.univ.filter (fun v ↦ ε < x v)
      let S := Finset.univ.filter (fun v ↦ x v ≤ ε)
      L.Nonempty ∧
        (#L : ℝ) ≤ 2 * (2 * (2 : ℝ) ^ (2 * s + 1)) * Real.sqrt (Fintype.card V) /
          (ε * Real.sqrt s) ∧
        (#(G.interedges L S) : ℝ) ≤ ((s : ℝ) + ε) * (Fintype.card V : ℝ) ∧
        2 * (#((G.induce (L : Set V)).edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
  let C₁ : ℝ := fsMaderConst s
  have hC₁_ge : 8 ≤ C₁ := eight_le_fsMaderConst hs
  let C₂_nat : ℕ :=
    2 ^ (3 * s + 1) * (1 + 2 ^ (3 * s + 1) + (2 * s - 1) * (2 * 2 ^ (3 * s + 1)).choose s)
  let B₁ : ℝ := (2 * C₁ * (C₂_nat : ℝ) / (ε ^ 2 * Real.sqrt s)) ^ 2
  let B₂ : ℝ := (2 * C₁ * C₁ / (ε ^ 2 * Real.sqrt s)) ^ 2
  refine ⟨max (2 * s) (Nat.ceil (max B₁ B₂)),
    fun {V} _ _ G _ x hN hfree hmax hx_le hx_max heig ↦ ?_⟩
  intro L S; set n : ℕ := Fintype.card V
  obtain ⟨w₀, hw₀⟩ := hx_max
  have hL_ne : L.Nonempty := ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀ ▸ hε₁⟩⟩
  have hn_2s : 2 * s ≤ n := (le_max_left _ _).trans hN
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hsqrt_s_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hns_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hρ_pos, hρ_ge, _⟩ := max_friendshipMinorFree_adjSpectralRadius_bounds hs hn_2s hmax
  have hL_mul : (#L : ℝ) * (G.adjSpectralRadius * ε) ≤ C₁ * (n : ℝ) := by
    have hstep : ∀ v ∈ L, G.adjSpectralRadius * ε ≤ (G.degree v : ℝ) := fun v hv ↦
      (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hv).2.le hρ_pos.le).trans
        (adjSpectralRadius_mul_le_degree hx_le heig v)
    have hsub := Finset.sum_le_univ_sum_of_nonneg (s := L) (f := fun v ↦ G.degree v)
      fun _ ↦ Nat.zero_le _
    rw [G.sum_degrees_eq_twice_card_edges] at hsub
    exact ((by rw [Finset.sum_const, nsmul_eq_mul] :
      (#L : ℝ) * (G.adjSpectralRadius * ε) = ∑ _v ∈ L, G.adjSpectralRadius * ε).trans_le
      ((Finset.sum_le_sum hstep).trans (by exact_mod_cast hsub))).trans
      (two_mul_card_edgeFinset_le_fsMaderConst hfree)
  have hsqrt_ineq : Real.sqrt s * (n : ℝ) ≤ 2 * Real.sqrt n * G.adjSpectralRadius := by
    have hn_le_4 : (n : ℝ) ≤ 4 * ((n - s : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 4 * (n - s))
    have hn_sq : (n : ℝ) ^ 2 ≤ 4 * (n : ℝ) * ((n - s : ℕ) : ℝ) := by nlinarith
    have hsq : (Real.sqrt s * (n : ℝ)) ^ 2 ≤
        (2 * Real.sqrt n * Real.sqrt ((s : ℝ) * ((n - s : ℕ) : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hs_pos.le, Real.sq_sqrt hn_pos.le,
        Real.sq_sqrt (mul_nonneg hs_pos.le hns_pos.le)]
      linarith [mul_le_mul_of_nonneg_left hn_sq hs_pos.le,
        show (2 : ℝ) ^ 2 * (n : ℝ) * ((s : ℝ) * ((n - s : ℕ) : ℝ)) =
          (s : ℝ) * (4 * (n : ℝ) * ((n - s : ℕ) : ℝ)) by ring]
    exact (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq).trans (by gcongr)
  have hL_bound : (#L : ℝ) ≤ 2 * C₁ * Real.sqrt n / (ε * Real.sqrt s) := by
    have hprod : (#L : ℝ) * (ε * Real.sqrt s) * G.adjSpectralRadius ≤
        (2 * C₁ * Real.sqrt n) * G.adjSpectralRadius := by
      nlinarith [mul_le_mul_of_nonneg_left hL_mul hsqrt_s_pos.le,
        mul_le_mul_of_nonneg_left hsqrt_ineq (by linarith : 0 ≤ C₁)]
    exact (le_div_iff₀ (mul_pos hε₀ hsqrt_s_pos)).mpr (le_of_mul_le_mul_right hprod hρ_pos)
  obtain ⟨hdisj, hcov⟩ := partition_gt_le x ε
  have hN_ceil : max B₁ B₂ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hLS_bound : (#(G.interedges L S) : ℝ) ≤ ((s : ℝ) + ε) * (n : ℝ) := by
    let Gbip : SimpleGraph V :=
      { Adj := fun u v ↦ G.Adj u v ∧ ((u ∈ L ∧ v ∈ S) ∨ (u ∈ S ∧ v ∈ L))
        symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩)
          fun h ↦ Or.inl ⟨h.2, h.1⟩⟩⟩
        loopless := ⟨fun u ⟨huu, _⟩ ↦ G.loopless.irrefl u huu⟩ }
    let _ : DecidableRel Gbip.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))
    have hGbip_free : ¬ IsMinor (friendshipGraph s) Gbip := fun h ↦
      hfree (h.trans (IsMinor.of_le fun _ _ (hadj : Gbip.Adj _ _) ↦ hadj.1))
    have hGbip_edges : #(G.interedges L S) = #Gbip.edgeFinset :=
      Finset.card_bij (fun p _ ↦ s(p.1, p.2))
        (fun _ hp ↦ let ⟨hL', hS', hadj⟩ := G.mem_interedges_iff.mp hp
          mem_edgeFinset.mpr ⟨hadj, Or.inl ⟨hL', hS'⟩⟩)
        (fun _ hp₁ _ hp₂ heq ↦ (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2)
          fun ⟨h1, _⟩ ↦ False.elim (Finset.disjoint_left.mp hdisj
            (G.mem_interedges_iff.mp hp₁).1 (h1 ▸ (G.mem_interedges_iff.mp hp₂).2.1)))
        (Sym2.ind fun a b he ↦ (mem_edgeFinset.mp he).2.elim
          (fun ⟨haL, hbS⟩ ↦ ⟨(a, b), G.mk_mem_interedges_iff.mpr ⟨haL, hbS,
            (mem_edgeFinset.mp he).1⟩, rfl⟩)
          fun ⟨haS, hbL⟩ ↦ ⟨(b, a), G.mk_mem_interedges_iff.mpr ⟨hbL, haS,
            (mem_edgeFinset.mp he).1.symm⟩, Sym2.eq_swap⟩)
    have hbip_nat : #Gbip.edgeFinset ≤ C₂_nat * #L + s * n :=
      (bipartite_card_edgeFinset_le_of_not_isMinor_friendshipGraph L S hs hdisj hcov
        (fun _ _ (hadj : Gbip.Adj _ _) ↦ hadj.2) hGbip_free).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left s (Finset.card_le_univ S)) _)
    have hLS_real : (#(G.interedges L S) : ℝ) ≤ ((C₂_nat * #L + s * n : ℕ) : ℝ) := by
      rw [hGbip_edges]; exact_mod_cast hbip_nat
    push_cast at hLS_real
    linarith [mul_sqrt_div_le_eps_mul (Nat.cast_nonneg C₂_nat) hε₀ hs_pos hn_pos hL_bound
      ((le_max_left B₁ B₂).trans hN_ceil)]
  have h2eL_bound : 2 * (#((G.induce (L : Set V)).edgeFinset) : ℝ) ≤ ε * (n : ℝ) :=
    (two_mul_card_edgeFinset_induce_le_fsMaderConst hfree L).trans
      (mul_sqrt_div_le_eps_mul (by linarith) hε₀ hs_pos hn_pos hL_bound
        ((le_max_right B₁ B₂).trans hN_ceil))
  refine ⟨hL_ne, ?_, hLS_bound, h2eL_bound⟩
  dsimp [C₁] at hL_bound; rwa [fsMaderConst_eq] at hL_bound

end Claim1

/-! ### 3. Section 4 Claim 2: Degree Lower Bound from Perron Entry -/

section Claim2

/-- For `1 ≤ s`, there exists a constant `C₃ > 1` depending only on `s` such that for every
`0 < ε < 1`, there exists `N₂ : ℕ` such that for any finite graph `G` on at least `N₂` vertices
maximizing `adjSpectralRadius` among all $F_s$-minor-free graphs on `V`, any positive Perron
eigenvector `x` normalized to maximum entry `1`, any `0 ≤ α`, and any vertex `u` with
`1 - α ≤ x u`, we have `(1 - C₃ * (α + ε)) * |V| ≤ G.degree u`. -/
theorem friendshipMinorFree_claim2_degree_ge {s : ℕ} (hs : 1 ≤ s) :
    ∃ C₃ : ℝ, 1 < C₃ ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ N₂ : ℕ, ∀ {V : Type u} [Fintype V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) {α : ℝ} (u : V),
        N₂ ≤ Fintype.card V → ¬ IsMinor (friendshipGraph s) G →
        (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
          ¬ IsMinor (friendshipGraph s) G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius) →
        (∀ v, 0 < x v) → (∀ v, x v ≤ 1) → (∃ w, x w = 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x → 0 ≤ α → 1 - α ≤ x u →
        (1 - C₃ * (α + ε)) * (Fintype.card V : ℝ) ≤ (G.degree u : ℝ) := by
  let C₁ : ℝ := fsMaderConst s
  let C₃ : ℝ := C₁ + (s : ℝ) + 4
  have hC₁_ge : 8 ≤ C₁ := eight_le_fsMaderConst hs
  have hC₃_gt : 1 < C₃ := by have : (0 : ℝ) ≤ s := Nat.cast_nonneg s; dsimp [C₃]; linarith
  refine ⟨C₃, hC₃_gt, fun {ε} hε₀ hε₁ ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := friendshipMinorFree_claim1_bounds.{u} hs hε₀ hε₁
  refine ⟨max N₁ (max (2 * s) (Nat.ceil ((s : ℝ) ^ 2 / ε))),
    fun {V} _ G _ x {α} u hN hfree hmax hx_pos hx_le hx_max heig hα hxu ↦ ?_⟩
  classical
  set n : ℕ := Fintype.card V
  by_cases hα1 : 1 ≤ α
  · exact (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Nat.cast_nonneg n)).trans
      (Nat.cast_nonneg _)
  · push Not at hα1
    have hn_2s : 2 * s ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    have hdiv : (s : ℝ) ^ 2 / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hN)
    have hs2_le : (s : ℝ) ^ 2 ≤ ε * (n : ℝ) := by linarith [(div_le_iff₀ hε₀).mp hdiv]
    have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hconn := connected_of_max_adjSpectralRadius_of_not_isMinor
      (two_le_degree_friendshipGraph hs) hfree hmax
    have hinv := inv_adjSpectralRadius_le_of_max_not_isMinor (two_le_degree_friendshipGraph hs)
      hconn hfree hmax hx_pos hx_max heig
    obtain ⟨hρ_pos, _, hρ_sq⟩ := max_friendshipMinorFree_adjSpectralRadius_bounds hs hn_2s hmax
    have hclaim1 := hN₁ G x ((le_max_left _ _).trans hN) hfree hmax hx_le hx_max heig
    let L := Finset.univ.filter (fun v ↦ ε < x v)
    let S := Finset.univ.filter (fun v ↦ x v ≤ ε)
    have hLS_le : (#(G.interedges L S) : ℝ) ≤ ((s : ℝ) + ε) * (n : ℝ) := hclaim1.2.2.1
    have h2eL_le : 2 * (#((G.induce (L : Set V)).edgeFinset) : ℝ) ≤ ε * (n : ℝ) := hclaim1.2.2.2
    obtain ⟨hdisj, hcov⟩ := partition_gt_le x ε
    have h2eS_le := two_mul_card_edgeFinset_induce_le_card_verts hs hfree S
    have hsum_x_mul : G.adjSpectralRadius * ∑ v : V, x v ≤
        2 * (#((G.induce (L : Set V)).edgeFinset) : ℝ) +
          2 * ε * (#((G.induce (S : Set V)).edgeFinset) : ℝ) +
          (1 + ε) * (#(G.interedges L S) : ℝ) := by
      have hsplit : ∑ v : V, (G.degree v : ℝ) * x v =
          (∑ v ∈ L, (G.degree v : ℝ) * x v) + ∑ v ∈ S, (G.degree v : ℝ) * x v := by
        rw [← Finset.sum_union hdisj, hcov]
      have hL_sum : ∑ v ∈ L, (G.degree v : ℝ) * x v ≤ ∑ v ∈ L, (G.degree v : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ mul_le_of_le_one_right (Nat.cast_nonneg _) (hx_le v)
      have hdegL : (∑ v ∈ L, (G.degree v : ℝ)) =
          2 * (#((G.induce (L : Set V)).edgeFinset) : ℝ) + (#(G.interedges L S) : ℝ) := by
        have := sum_degree_part_left G hdisj hcov; exact_mod_cast this
      linarith [sum_degree_small_part_le G hdisj hcov fun z hz ↦ (Finset.mem_filter.mp hz).2,
        sum_degree_mul_eq_adjSpectralRadius_mul_sum heig]
    let Nc := Finset.univ \ G.neighborFinset u
    have h1 : ∀ v ∈ Nc, (1 : ℝ) ≤ G.adjSpectralRadius * x v := fun v _ ↦ by
      linarith [(inv_le_iff_one_le_mul₀ hρ_pos).mp (hinv v)]
    have hsum_Nc : (∑ v ∈ Nc, x v) + ∑ v ∈ G.neighborFinset u, x v = ∑ v : V, x v :=
      Finset.sum_sdiff (Finset.subset_univ _)
    have hNc_bound : (#Nc : ℝ) ≤
        G.adjSpectralRadius * (∑ v : V, x v) - G.adjSpectralRadius ^ 2 * x u :=
      (((by simp : (#Nc : ℝ) = ∑ _v ∈ Nc, (1 : ℝ)).trans_le (Finset.sum_le_sum h1)).trans_eq
        (Finset.mul_sum _ _ _).symm).trans_eq (by rw [← hsum_Nc, ← eig_row_sum heig u]; ring)
    have hρ2_xu := mul_le_mul hρ_sq hxu (by linarith) (sq_nonneg _)
    have hNc_final : (#Nc : ℝ) ≤ C₃ * (α + ε) * (n : ℝ) := by dsimp [C₃]; nlinarith
    have hdeg_eq : (G.degree u : ℝ) = (n : ℝ) - (#Nc : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        card_neighborFinset_eq_degree, Nat.cast_sub (G.degree_lt_card_verts u).le]; ring
    linarith

end Claim2

/-! ### 4. Section 4 Claim 3: Inductive Extraction of $s$ High-Degree Vertices -/

section Claim3

private def fsInductiveConst (s : ℕ) (C₃ : ℝ) : ℕ → ℝ
  | 0 => C₃
  | k + 1 => C₃ * (fsMaderConst s + 2 * (s : ℝ) + 3) * (fsInductiveConst s C₃ k + 1)

private lemma one_lt_fsInductiveConst {s : ℕ} (hs : 1 ≤ s) {C₃ : ℝ} (hC₃ : 1 < C₃) :
    ∀ k : ℕ, 1 < fsInductiveConst s C₃ k
  | 0 => hC₃
  | k + 1 => by
    have hk := one_lt_fsInductiveConst hs hC₃ k
    have hfac : 11 ≤ C₃ * (fsMaderConst s + 2 * (s : ℝ) + 3) := by
      nlinarith [eight_le_fsMaderConst hs, Nat.cast_nonneg (α := ℝ) s]
    dsimp [fsInductiveConst]; nlinarith

private lemma fsInductiveConst_mono {s : ℕ} (hs : 1 ≤ s) {C₃ : ℝ} (hC₃ : 1 < C₃) :
    Monotone (fsInductiveConst s C₃) :=
  monotone_nat_of_le_succ fun k ↦ by
    have hk := one_lt_fsInductiveConst hs hC₃ k
    have hfac : 11 ≤ C₃ * (fsMaderConst s + 2 * (s : ℝ) + 3) := by
      nlinarith [eight_le_fsMaderConst hs, Nat.cast_nonneg (α := ℝ) s]
    dsimp [fsInductiveConst]; nlinarith

private lemma claim3_avg_coef {C₁ s_r k_r cm ε : ℝ}
    (hC₁ : 8 ≤ C₁) (hsk : 1 ≤ s_r - k_r) (hk0 : 0 ≤ k_r) (hcm : 1 < cm)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let M := (C₁ + 2 * s_r + 2) * (cm + 1) * ε
    (1 - M) * (s_r + ε - k_r * (1 - (cm + 1) * ε)) ≤ s_r - k_r - ε * (C₁ + s_r + 2 + ε) := by
  intro M
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hε₀.le
  have hdiff : (s_r - k_r - ε * (C₁ + s_r + 2 + ε)) -
      (1 - M) * (s_r + ε - k_r * (1 - (cm + 1) * ε)) =
      M * (s_r - k_r - 1) + M * (ε + k_r * (cm + 1) * ε) +
        ε * ((C₁ + 2 * s_r + 2 - k_r) * (cm + 1) - (C₁ + s_r + 4)) + ε * (1 - ε) := by
    dsimp [M]; ring
  have h2 : 0 ≤ M * (ε + k_r * (cm + 1) * ε) :=
    mul_nonneg hM_nn (add_nonneg hε₀.le (mul_nonneg (mul_nonneg hk0 (by linarith)) hε₀.le))
  have h3 : 0 ≤ ε * ((C₁ + 2 * s_r + 2 - k_r) * (cm + 1) - (C₁ + s_r + 4)) :=
    mul_nonneg hε₀.le (by nlinarith only [hC₁, hsk, hk0, hcm])
  linarith only [hdiff, mul_nonneg hM_nn (by linarith : 0 ≤ s_r - k_r - 1), h2, h3,
    mul_nonneg hε₀.le (by linarith : 0 ≤ 1 - ε)]

private lemma claim3_exists_next_vertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s m : ℕ} {C₃ ε : ℝ} {x : V → ℝ}
    {L S U : Finset V} (hs : 1 ≤ s) (hC₃_gt : 1 < C₃) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hC₄ε : (fsInductiveConst s C₃ (s - 1) + 1) * ε < 1) (hm_lt : m + 1 < s)
    (hn_pos : 0 < (Fintype.card V : ℝ)) (hdisj : Disjoint L S) (hcov : L ∪ S = Finset.univ)
    (hS_le : ∀ z ∈ S, x z ≤ ε) (hx_le : ∀ v, x v ≤ 1)
    (hL_eps : (#L : ℝ) ≤ ε * (Fintype.card V : ℝ))
    (hLS_le : (#(G.interedges L S) : ℝ) ≤ ((s : ℝ) + ε) * (Fintype.card V : ℝ))
    (h2eL_le : 2 * (#((G.induce (L : Set V)).edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ))
    (h2eS_le : 2 * (#((G.induce (S : Set V)).edgeFinset) : ℝ) ≤
      fsMaderConst s * (Fintype.card V : ℝ))
    (hdeg_sum_ge : ((s : ℝ) - ε) * (Fintype.card V : ℝ) ≤ ∑ z : V, (G.degree z : ℝ) * x z)
    (hU_card : #U = m + 1) (hU_sub : U ⊆ L)
    (hU_deg : ∀ v ∈ U,
      (1 - fsInductiveConst s C₃ m * ε) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    ∃ v ∈ L \ U,
      1 - (fsMaderConst s + 2 * (s : ℝ) + 2) * (fsInductiveConst s C₃ m + 1) * ε ≤ x v := by
  let C₁ : ℝ := fsMaderConst s
  let cm : ℝ := fsInductiveConst s C₃ m
  let ck : ℝ := fsInductiveConst s C₃ (m + 1)
  let k : ℕ := m + 1
  have hcm_gt := one_lt_fsInductiveConst hs hC₃_gt m
  have hck_le := fsInductiveConst_mono hs hC₃_gt (by omega : m + 1 ≤ s - 1)
  have hC₁_ge := eight_le_fsMaderConst hs
  let W : ℝ := ∑ u ∈ L \ U, (#(S.filter (G.Adj u)) : ℝ) * x u
  have hW_ge : ((s : ℝ) - (k : ℝ) - ε * (C₁ + (s : ℝ) + 2 + ε)) * (Fintype.card V : ℝ) ≤ W := by
    have hsplit_V : ∑ z : V, (G.degree z : ℝ) * x z =
        (∑ z ∈ S, (G.degree z : ℝ) * x z) + ∑ z ∈ L, (G.degree z : ℝ) * x z := by
      rw [← Finset.sum_union hdisj.symm, Finset.union_comm, hcov]
    have hS_part : ∑ z ∈ S, (G.degree z : ℝ) * x z ≤
        ε * ((s : ℝ) + ε + C₁) * (Fintype.card V : ℝ) := by
      nlinarith only [sum_degree_small_part_le G hdisj hcov hS_le, hLS_le, h2eS_le, hε₀]
    have hdeg_split : ∀ z : V, (G.degree z : ℝ) * x z =
        (#(L.filter (G.Adj z)) : ℝ) * x z + (#(S.filter (G.Adj z)) : ℝ) * x z := fun z ↦ by
      have hd : (G.degree z : ℝ) = (#(L.filter (G.Adj z)) : ℝ) + (#(S.filter (G.Adj z)) : ℝ) := by
        exact_mod_cast degree_eq_add_filter_of_partition G hdisj hcov z
      rw [hd, add_mul]
    have h2 : (∑ z ∈ L, (#(L.filter (G.Adj z)) : ℝ)) =
        2 * (#((G.induce (L : Set V)).edgeFinset) : ℝ) := by
      have := (card_interedges_eq_sum_filter G L L).symm.trans
        (card_interedges_self_eq_two_mul_induce G L)
      exact_mod_cast this
    have hLL : ∑ z ∈ L, (#(L.filter (G.Adj z)) : ℝ) * x z ≤ ε * (Fintype.card V : ℝ) :=
      (Finset.sum_le_sum fun z _ ↦
        mul_le_of_le_one_right (Nat.cast_nonneg _) (hx_le z)).trans (h2.trans_le h2eL_le)
    have hU_split := Finset.sum_sdiff hU_sub (f := fun z ↦ (#(S.filter (G.Adj z)) : ℝ) * x z)
    have hUS : ∑ z ∈ U, (#(S.filter (G.Adj z)) : ℝ) * x z ≤ (k : ℝ) * (Fintype.card V : ℝ) :=
      (Finset.sum_le_sum (g := fun _ ↦ (Fintype.card V : ℝ)) fun z _ ↦
        (mul_le_of_le_one_right (Nat.cast_nonneg _) (hx_le z)).trans
          (by exact_mod_cast Finset.card_le_univ (S.filter (G.Adj z)))).trans_eq
        (by rw [Finset.sum_const, hU_card, nsmul_eq_mul])
    have hL_eq : ∑ z ∈ L, (G.degree z : ℝ) * x z =
        (∑ z ∈ L, (#(L.filter (G.Adj z)) : ℝ) * x z) +
          ∑ z ∈ L, (#(S.filter (G.Adj z)) : ℝ) * x z := by
      simp_rw [hdeg_split, Finset.sum_add_distrib]
    linarith only [hdeg_sum_ge, hsplit_V, hS_part, hL_eq, hLL, hU_split, hUS]
  let Erem : ℝ := ∑ u ∈ L \ U, (#(S.filter (G.Adj u)) : ℝ)
  have hnat := (Finset.sum_sdiff hU_sub (f := fun u ↦ #(S.filter (G.Adj u)))).trans
    (card_interedges_eq_sum_filter G L S).symm
  have hreal : (((∑ u ∈ L \ U, #(S.filter (G.Adj u))) +
      ∑ u ∈ U, #(S.filter (G.Adj u)) : ℕ) : ℝ) = (#(G.interedges L S) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal
  have hu_step : ∀ u ∈ U,
      (1 - (cm + 1) * ε) * (Fintype.card V : ℝ) ≤ (#(S.filter (G.Adj u)) : ℝ) := fun u hu ↦ by
    have hd : (G.degree u : ℝ) = (#(L.filter (G.Adj u)) : ℝ) + (#(S.filter (G.Adj u)) : ℝ) := by
      exact_mod_cast degree_eq_add_filter_of_partition G hdisj hcov u
    have hLu : (#(L.filter (G.Adj u)) : ℝ) ≤ (#L : ℝ) := by
      exact_mod_cast Finset.card_filter_le L (G.Adj u)
    linarith only [hd, hLu, hU_deg u hu, hL_eps]
  have hUS_ge := ((by rw [Finset.sum_const, hU_card, nsmul_eq_mul]; ring :
    (k : ℝ) * (1 - (cm + 1) * ε) * (Fintype.card V : ℝ) =
      ∑ _u ∈ U, (1 - (cm + 1) * ε) * (Fintype.card V : ℝ))).trans_le (Finset.sum_le_sum hu_step)
  have hErem_le : Erem ≤ ((s : ℝ) + ε - (k : ℝ) * (1 - (cm + 1) * ε)) * (Fintype.card V : ℝ) := by
    linarith only [hLS_le, hreal, hUS_ge]
  let M : ℝ := (C₁ + 2 * (s : ℝ) + 2) * (cm + 1) * ε
  have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hck_eq : ck = C₃ * (C₁ + 2 * (s : ℝ) + 3) * (cm + 1) := rfl
  have hfac_ck : C₁ + 2 * (s : ℝ) + 2 ≤ C₃ * (C₁ + 2 * (s : ℝ) + 3) := by
    nlinarith only [hC₁_ge, hs_nn, hC₃_gt]
  have h1_ck : (C₁ + 2 * (s : ℝ) + 2) * (cm + 1) ≤ ck := by
    rw [hck_eq]; nlinarith only [hfac_ck, hcm_gt]
  have hM_lt_one : M < 1 := by
    have h2 : M ≤ ck * ε := by dsimp [M]; nlinarith only [h1_ck, hε₀]
    nlinarith only [h2, hck_le, hC₄ε, hε₀]
  have hsk_ge : (1 : ℝ) ≤ (s : ℝ) - (k : ℝ) := by
    have hcast : ((k + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hm_lt
    push_cast at hcast; linarith only [hcast]
  have hW_pos : 0 < W := by
    have htmp : C₁ + (s : ℝ) + 3 ≤ (C₁ + 2 * (s : ℝ) + 2) * (cm + 1) := by
      nlinarith only [hC₁_ge, hs_nn, hcm_gt]
    have heps_term : ε * (C₁ + (s : ℝ) + 2 + ε) < 1 := by
      nlinarith only [htmp, h1_ck, hck_le, hC₄ε, hε₀, hε₁]
    exact lt_of_lt_of_le (mul_pos (by linarith only [hsk_ge, heps_term]) hn_pos) hW_ge
  have havg_ineq : (1 - M) * Erem ≤ W :=
    ((mul_le_mul_of_nonneg_left hErem_le (by linarith only [hM_lt_one])).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_right
        (claim3_avg_coef hC₁_ge hsk_ge (Nat.cast_nonneg k) hcm_gt hε₀ hε₁) hn_pos.le).trans hW_ge)
  by_contra hall; push Not at hall
  have hpos_term : ∃ u₀ ∈ L \ U, 0 < (#(S.filter (G.Adj u₀)) : ℝ) := by
    by_contra hzero; push Not at hzero
    have hW0 : W = 0 := Finset.sum_eq_zero fun u hu ↦ by
      rw [le_antisymm (hzero u hu) (Nat.cast_nonneg _), zero_mul]
    linarith only [hW_pos, hW0]
  obtain ⟨u₀, hu₀, hu₀_pos⟩ := hpos_term
  have hstrict : W < ∑ u ∈ L \ U, (#(S.filter (G.Adj u)) : ℝ) * (1 - M) :=
    Finset.sum_lt_sum (fun u hu ↦ mul_le_mul_of_nonneg_left (hall u hu).le (Nat.cast_nonneg _))
      ⟨u₀, hu₀, mul_lt_mul_of_pos_left (hall u₀ hu₀) hu₀_pos⟩
  rw [← Finset.sum_mul] at hstrict; change W < Erem * (1 - M) at hstrict
  linarith only [havg_ineq, hstrict]

/-- For `1 ≤ s`, there exists a constant `C₄ > 0` depending only on `s` such that for every
`0 < ε` with `(C₄ + 1) * ε < 1`, there exists `N₃ : ℕ` such that for any finite graph `G` on at
least `N₃` vertices maximizing `adjSpectralRadius` among all $F_s$-minor-free graphs on `V` and any
positive Perron eigenvector `x` normalized to maximum entry `1`, there exists `A : Finset V` of
cardinality `s` contained in `L = {v | ε < x v}` with `1 - C₄ * ε ≤ x v` and
`(1 - C₄ * ε) * |V| ≤ G.degree v` for all `v ∈ A`. -/
theorem friendshipMinorFree_claim3_exists_high_degree_set {s : ℕ} (hs : 1 ≤ s) :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ {ε : ℝ}, 0 < ε → (C₄ + 1) * ε < 1 →
      ∃ N₃ : ℕ, ∀ {V : Type u} [Fintype V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ),
        N₃ ≤ Fintype.card V → ¬ IsMinor (friendshipGraph s) G →
        (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
          ¬ IsMinor (friendshipGraph s) G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius) →
        (∀ v, 0 < x v) → (∀ v, x v ≤ 1) → (∃ w, x w = 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        ∃ A : Finset V, #A = s ∧ A ⊆ Finset.univ.filter (fun v ↦ ε < x v) ∧
          ∀ v ∈ A, 1 - C₄ * ε ≤ x v ∧
            (1 - C₄ * ε) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ) := by
  obtain ⟨C₃, hC₃_gt, hClaim2⟩ := friendshipMinorFree_claim2_degree_ge.{u} hs
  let C₁ : ℝ := fsMaderConst s
  let c : ℕ → ℝ := fsInductiveConst s C₃
  let C₄ : ℝ := c (s - 1)
  have hC₄_gt_one : 1 < C₄ := one_lt_fsInductiveConst hs hC₃_gt (s - 1)
  refine ⟨C₄, zero_lt_one.trans hC₄_gt_one, fun {ε} hε₀ hC₄ε ↦ ?_⟩
  have hε₁ : ε < 1 := by nlinarith
  obtain ⟨N₁, hN₁⟩ := friendshipMinorFree_claim1_bounds.{u} hs hε₀ hε₁
  obtain ⟨N₂, hN₂⟩ := hClaim2 hε₀ hε₁
  let B₃ : ℝ := (2 * C₁ * 1 / (ε ^ 2 * Real.sqrt s)) ^ 2
  refine ⟨max (max N₁ N₂) (max (2 * s) (Nat.ceil (max ((s : ℝ) ^ 2 / ε) B₃))),
    fun {V} _ G _ x hN hfree hmax hx_pos hx_le hx_max heig ↦ ?_⟩
  classical
  set n : ℕ := Fintype.card V
  have hN₁_le : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN₂_le : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hn_2s : 2 * s ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hceil_le : max ((s : ℝ) ^ 2 / ε) B₃ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  have hs2_le : (s : ℝ) ^ 2 ≤ ε * (n : ℝ) := by
    linarith [(div_le_iff₀ hε₀).mp ((le_max_left _ _).trans hceil_le)]
  have hclaim1 := hN₁ G x hN₁_le hfree hmax hx_le hx_max heig
  let L := Finset.univ.filter (fun v ↦ ε < x v)
  let S := Finset.univ.filter (fun v ↦ x v ≤ ε)
  have hL_sqrt : (#L : ℝ) ≤ 2 * C₁ * Real.sqrt n / (ε * Real.sqrt s) := by
    dsimp [C₁]; rw [fsMaderConst_eq]; exact hclaim1.2.1
  obtain ⟨hdisj, hcov⟩ := partition_gt_le x ε
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hL_eps : (#L : ℝ) ≤ ε * (n : ℝ) := by
    simpa only [one_mul] using mul_sqrt_div_le_eps_mul zero_le_one hε₀ hs_pos hn_pos hL_sqrt
      ((le_max_right _ _).trans hceil_le)
  have hdeg_sum_ge : ((s : ℝ) - ε) * (n : ℝ) ≤ ∑ z : V, (G.degree z : ℝ) * x z := by
    obtain ⟨_, _, hρ_sq⟩ := max_friendshipMinorFree_adjSpectralRadius_bounds hs hn_2s hmax
    obtain ⟨w, hw⟩ := hx_max
    have hrow_w := eig_row_sum heig w; rw [hw, mul_one] at hrow_w
    have hρ2_le : G.adjSpectralRadius ^ 2 ≤ ∑ z : V, (G.degree z : ℝ) * x z := by
      rw [sq]; nth_rw 2 [hrow_w]; rw [Finset.mul_sum, ← sum_univ_sum_neighborFinset_eq G x]
      exact (Finset.sum_congr rfl fun v _ ↦ eig_row_sum heig v).trans_le
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun z _ ↦ (hx_pos z).le)
    nlinarith
  have h2eS_le := two_mul_card_edgeFinset_induce_le_card_verts hs hfree S
  have hind : ∀ j : ℕ, j < s → ∃ U : Finset V, #U = j + 1 ∧ U ⊆ L ∧
      ∀ v ∈ U, 1 - c j * ε ≤ x v ∧ (1 - c j * ε) * (n : ℝ) ≤ (G.degree v : ℝ) := by
    intro j; induction j with
    | zero =>
      intro _
      obtain ⟨w, hw⟩ := hx_max
      have hw_deg := hN₂ G x w hN₂_le hfree hmax hx_pos hx_le ⟨w, hw⟩ heig le_rfl (by linarith)
      rw [zero_add] at hw_deg
      refine ⟨{w}, Finset.card_singleton w,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by linarith⟩),
        fun v hv ↦ ?_⟩
      rw [Finset.mem_singleton] at hv; subst hv
      exact ⟨by change 1 - C₃ * ε ≤ x v; nlinarith, hw_deg⟩
    | succ m ih =>
      intro hm_lt
      obtain ⟨U, hU_card, hU_sub, hU_bounds⟩ := ih (by omega)
      obtain ⟨v_next, hv_sdiff, hv_x⟩ := claim3_exists_next_vertex hs hC₃_gt hε₀ hε₁ hC₄ε hm_lt
        hn_pos hdisj hcov (fun z hz ↦ (Finset.mem_filter.mp hz).2) hx_le hL_eps
        hclaim1.2.2.1 hclaim1.2.2.2 h2eS_le hdeg_sum_ge hU_card hU_sub
        fun v hv ↦ (hU_bounds v hv).2
      obtain ⟨hv_L, hv_notU⟩ := Finset.mem_sdiff.mp hv_sdiff
      let M : ℝ := (C₁ + 2 * (s : ℝ) + 2) * (c m + 1) * ε
      have hcm_gt := one_lt_fsInductiveConst hs hC₃_gt m
      have hM_nn : 0 ≤ M := by
        have := eight_le_fsMaderConst hs; have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        dsimp [M, C₁]; positivity
      have hv_deg := hN₂ G x v_next hN₂_le hfree hmax hx_pos hx_le hx_max heig hM_nn hv_x
      have hck : c (m + 1) = C₃ * (C₁ + 2 * (s : ℝ) + 3) * (c m + 1) := rfl
      have hC₃_M_le : C₃ * (M + ε) ≤ c (m + 1) * ε := by
        have h1 : (C₁ + 2 * (s : ℝ) + 2) * (c m + 1) + 1 ≤
            (C₁ + 2 * (s : ℝ) + 3) * (c m + 1) := by nlinarith
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ C₃)) hε₀.le
        rw [hck]; dsimp [M]; linarith
      have hM_le_ck : M ≤ c (m + 1) * ε := by nlinarith
      have hcm_le_ck : c m ≤ c (m + 1) := fsInductiveConst_mono hs hC₃_gt (Nat.le_succ m)
      refine ⟨insert v_next U, by rw [Finset.card_insert_of_notMem hv_notU, hU_card],
        Finset.insert_subset_iff.mpr ⟨hv_L, hU_sub⟩, fun v hv ↦ ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hvU
      · exact ⟨by linarith, by nlinarith⟩
      · obtain ⟨hvx, hvd⟩ := hU_bounds v hvU; exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨A, hA_card, hA_sub, hA_bounds⟩ := hind (s - 1) (by omega)
  exact ⟨A, by omega, fun _ hv ↦ mem_filter_univ_of_forall (Finset.mem_filter.mp (hA_sub hv)).2,
    hA_bounds⟩

end Claim3

/-! ### 5. Section 4 Claims 4–7: Clique, Entry, Independence, and Empty Remainder -/

section Claims4To7

/-- For `1 ≤ s` and `2 * s * η < 1`, there exists `N₄ : ℕ` such that for any finite graph `G` on at
least `N₄` vertices maximizing `adjSpectralRadius` among all $F_s$-minor-free graphs on `V` and any
`A : Finset V` with `#A = s` and `(1 - η) * |V| ≤ G.degree a` for all `a ∈ A`, `A` induces a clique
in `G`. -/
theorem friendshipMinorFree_claim4_isClique {s : ℕ} (hs : 1 ≤ s) {η : ℝ}
    (hη : 2 * (s : ℝ) * η < 1) :
    ∃ N₄ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (A : Finset V), N₄ ≤ Fintype.card V → ¬ IsMinor (friendshipGraph s) G →
      (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
        ¬ IsMinor (friendshipGraph s) G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius) →
      #A = s → (∀ a ∈ A, (1 - η) * (Fintype.card V : ℝ) ≤ (G.degree a : ℝ)) →
      G.IsClique (A : Set V) := by
  have h1_pos : 0 < 1 - 2 * ((s : ℝ) * η) := by linarith
  refine ⟨max 1 (Nat.ceil ((2 * (s : ℝ) + 1) / (1 - 2 * ((s : ℝ) * η)))),
    fun {V} _ G _ A hN hfree hmax hA hdeg ↦ ?_⟩
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp ((le_max_left _ _).trans hN)
  have hconn := connected_of_max_adjSpectralRadius_of_not_isMinor
    (two_le_degree_friendshipGraph hs) hfree hmax
  let B := Finset.univ.filter (fun b ↦ ∀ a ∈ A, G.Adj a b)
  have hB_iff : ∀ b, b ∈ B ↔ ∀ a ∈ A, G.Adj a b := fun b ↦ by simp [B]
  obtain ⟨hB_ge, _⟩ := common_neighbors_card_bounds hA hB_iff hdeg
  have hdiv : (2 * (s : ℝ) + 1) / (1 - 2 * ((s : ℝ) * η)) ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hδ : (2 * (s : ℝ) + 1) ≤ (1 - 2 * ((s : ℝ) * η)) * (Fintype.card V : ℝ) := by
    linarith [(div_le_iff₀ h1_pos).mp hdiv]
  have hfree_comp := not_isMinor_friendshipGraph_completeOn hs
    (common_neighbors_disjoint hB_iff) hA hB_ge (by exact_mod_cast hδ)
    (fun a ha b hb ↦ (hB_iff b).mp hb a ha) hfree
  intro u hu v hv huv; by_contra hnad
  exact not_lt_of_ge (hmax (completeOn G (A : Set V)) hfree_comp)
    (hconn.adjSpectralRadius_lt_of_lt_left (lt_of_le_of_ne (le_completeOn G (A : Set V))
      fun heq ↦ hnad (heq.symm ▸ isClique_completeOn G (A : Set V) hu hv huv)))

/-- For `1 ≤ s` and `(C₁ + s) * η * (C₁ + 3) ≤ 1 / 4` (with `C₁ = 2 · 2^(2s + 1)`), there exists
`N₅ : ℕ` such that for any finite graph `G` on at least `N₅` vertices maximizing
`adjSpectralRadius` among all $F_s$-minor-free graphs on `V`, any positive Perron eigenvector `x`
with entries at most `1`, and any `A : Finset V` with `#A = s` and
`(1 - η) * |V| ≤ G.degree a` for all `a ∈ A`, every vertex `v ∉ A` satisfies
`x v ≤ 1 / (C₁ + 3)`. -/
theorem friendshipMinorFree_claim5_entry_le {s : ℕ} (hs : 1 ≤ s) {η : ℝ}
    (hη : (2 * (2 : ℝ) ^ (2 * s + 1) + (s : ℝ)) * η *
      (2 * (2 : ℝ) ^ (2 * s + 1) + 3) ≤ 1 / 4) :
    ∃ N₅ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (x : V → ℝ) (A : Finset V), N₅ ≤ Fintype.card V → ¬ IsMinor (friendshipGraph s) G →
      (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
        ¬ IsMinor (friendshipGraph s) G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius) →
      (∀ v, 0 < x v) → (∀ v, x v ≤ 1) → G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
      #A = s → (∀ a ∈ A, (1 - η) * (Fintype.card V : ℝ) ≤ (G.degree a : ℝ)) →
      ∀ v ∉ A, x v ≤ 1 / (2 * (2 : ℝ) ^ (2 * s + 1) + 3) := by
  let C₁ : ℝ := fsMaderConst s
  have hC₁_ge : 8 ≤ C₁ := eight_le_fsMaderConst hs
  have hη' : (C₁ + (s : ℝ)) * η * (C₁ + 3) ≤ 1 / 4 := by dsimp [C₁]; rwa [fsMaderConst_eq]
  refine ⟨max (2 * s) (Nat.ceil (4 * (s : ℝ) * (C₁ + 3) ^ 2 + (s : ℝ))),
    fun {V} _ G _ x A hN hfree hmax hx_pos hx_le heig hA hdeg v hvA ↦ ?_⟩
  classical
  set n : ℕ := Fintype.card V
  have hn_2s : 2 * s ≤ n := (le_max_left _ _).trans hN
  have hs_n : s ≤ n := by omega
  have hn_big : 4 * (s : ℝ) * (C₁ + 3) ^ 2 + (s : ℝ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < η := by
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < #A)
    have hlt : (G.degree a₀ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast G.degree_lt_card_verts a₀
    nlinarith [hdeg a₀ ha₀]
  let B := Finset.univ.filter (fun b ↦ ∀ a ∈ A, G.Adj a b)
  let R := Finset.univ \ (A ∪ B)
  have hB_iff : ∀ b, b ∈ B ↔ ∀ a ∈ A, G.Adj a b := fun b ↦ by simp [B]
  have hdisj : Disjoint A B := common_neighbors_disjoint hB_iff
  obtain ⟨hB_ge, hR_le⟩ := common_neighbors_card_bounds hA hB_iff hdeg
  have hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := fun a ha b hb ↦ (hB_iff b).mp hb a ha
  have h2s_B : 2 * s ≤ #B := by
    have hsη : (s : ℝ) * η ≤ 1 / 4 := by
      nlinarith [show (s : ℝ) ≤ (C₁ + (s : ℝ)) * (C₁ + 3) by nlinarith]
    have h4s_n : 4 * (s : ℝ) ≤ (n : ℝ) := by nlinarith [show 1 ≤ (C₁ + 3) ^ 2 by nlinarith]
    have hreal : ((2 * s : ℕ) : ℝ) ≤ (#B : ℝ) := by push_cast; nlinarith
    exact_mod_cast hreal
  have hnbr_AB : ∀ u : V, u ∉ A → #((A ∪ B).filter (G.Adj u)) ≤ s := fun u huA ↦ by
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ A) (Finset.filter_subset _ B))]
    by_cases huB : u ∈ B
    · have hB0 : #(B.filter (G.Adj u)) = 0 := Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun b hb ↦
          not_adj_of_completeBipartite_of_not_isMinor_friendshipGraph hs hdisj hA h2s_B hAB
            hfree huB hb)
      have := hA ▸ Finset.card_filter_le A (G.Adj u); omega
    · have hnot : ¬ ∀ a ∈ A, G.Adj a u := fun hall ↦ huB ((hB_iff u).mpr hall)
      push Not at hnot; obtain ⟨a₀, ha₀, hnau⟩ := hnot
      have hA_le : #(A.filter (G.Adj u)) ≤ s - 1 :=
        (Finset.card_le_card fun a ha ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ by subst h; exact hnau (Finset.mem_filter.mp ha).2.symm,
           (Finset.mem_filter.mp ha).1⟩).trans_eq (by rw [Finset.card_erase_of_mem ha₀, hA])
      have h1 := card_filter_adj_le_one_of_not_isMinor_friendshipGraph hs hdisj hA h2s_B hAB
        hfree huA huB
      rw [show B.filter (fun b ↦ G.Adj u b) = B.filter (G.Adj u) by ext b; simp] at h1; omega
  obtain ⟨hρ_pos, hρ_ge, hρ_sq_ge⟩ :=
    max_friendshipMinorFree_adjSpectralRadius_bounds hs hn_2s hmax
  have hns_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdisj_R : Disjoint (A ∪ B) R := Finset.disjoint_sdiff
  have hcov_R : (A ∪ B) ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hR_sum : G.adjSpectralRadius * ∑ u ∈ R, x u ≤ (C₁ + (s : ℝ)) * (#R : ℝ) := by
    have h1 : G.adjSpectralRadius * ∑ u ∈ R, x u ≤ ∑ u ∈ R, (G.degree u : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun u _ ↦ adjSpectralRadius_mul_le_degree hx_le heig u
    have hnat := sum_degree_part_left G hdisj_R.symm (Finset.union_comm (A ∪ B) R ▸ hcov_R)
    rw [card_interedges_eq_sum_filter] at hnat
    have hdeg_R : (∑ u ∈ R, (G.degree u : ℝ)) =
        2 * (#((G.induce (R : Set V)).edgeFinset) : ℝ) +
          ∑ u ∈ R, (#((A ∪ B).filter (G.Adj u)) : ℝ) := by exact_mod_cast hnat
    have hRAB : ∑ u ∈ R, (#((A ∪ B).filter (G.Adj u)) : ℝ) ≤ (s : ℝ) * (#R : ℝ) :=
      (Finset.sum_le_sum (g := fun _ ↦ (s : ℝ)) fun u hu ↦ by
        exact_mod_cast hnbr_AB u fun h ↦
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left B h)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
    linarith [two_mul_card_edgeFinset_induce_le_fsMaderConst hfree R]
  have hv_row : G.adjSpectralRadius * x v ≤ (s : ℝ) + ∑ u ∈ R, x u := by
    rw [eig_row_sum heig v, show G.neighborFinset v =
      (A ∪ B).filter (G.Adj v) ∪ R.filter (G.Adj v) by
      rw [← Finset.filter_union, hcov_R, neighborFinset_eq_filter],
      Finset.sum_union (hdisj_R.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hAB_v : ∑ u ∈ (A ∪ B).filter (G.Adj v), x u ≤ (s : ℝ) :=
      ((Finset.sum_le_sum fun u _ ↦ hx_le u).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])).trans (by exact_mod_cast hnbr_AB v hvA)
    linarith [Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (G.Adj v) R)
      fun u _ _ ↦ (hx_pos u).le]
  have hρ2_xv : G.adjSpectralRadius ^ 2 * x v ≤
      (s : ℝ) * G.adjSpectralRadius + (C₁ + (s : ℝ)) * (s : ℝ) * η * (n : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hv_row hρ_pos.le,
      mul_le_mul_of_nonneg_left hR_le (by linarith : 0 ≤ C₁ + (s : ℝ)), hR_sum]
  have hsq : (2 * (s : ℝ) * (C₁ + 3)) ^ 2 ≤ (Real.sqrt ((s : ℝ) * ((n - s : ℕ) : ℝ))) ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg hs_pos.le hns_pos.le), Nat.cast_sub hs_n]; nlinarith
  have hρ_big := (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.sqrt_nonneg _) hsq).trans hρ_ge
  have hn_le_2ns : (n : ℝ) ≤ 2 * ((n : ℝ) - (s : ℝ)) := by
    have : (n : ℝ) ≤ 2 * ((n - s : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - s))
    rwa [Nat.cast_sub hs_n] at this
  have h1 : (C₁ + (s : ℝ)) * η * (2 * (C₁ + 3)) ≤ 1 / 2 := by linarith
  have hterm2 : (C₁ + (s : ℝ)) * (s : ℝ) * η * (n : ℝ) * (2 * (C₁ + 3)) ≤
      G.adjSpectralRadius ^ 2 :=
    ((by ring : (C₁ + (s : ℝ)) * (s : ℝ) * η * (n : ℝ) * (2 * (C₁ + 3)) =
      ((C₁ + (s : ℝ)) * η * (2 * (C₁ + 3))) * ((s : ℝ) * (n : ℝ))).trans_le
      (by gcongr : _ ≤ (1 / 2) * ((s : ℝ) * (2 * ((n : ℝ) - (s : ℝ)))))).trans
      (by linarith [hρ_sq_ge])
  have hcomb : G.adjSpectralRadius ^ 2 * (x v * (C₁ + 3)) ≤ G.adjSpectralRadius ^ 2 * 1 := by
    nlinarith
  have hout := (le_div_iff₀ (by linarith : 0 < C₁ + 3)).mpr
    (le_of_mul_le_mul_left hcomb (sq_pos_of_pos hρ_pos))
  dsimp [C₁] at hout; rwa [fsMaderConst_eq] at hout

/-- For `1 ≤ s` and `s * η < 1`, there exists `N₆ : ℕ` such that for any finite $F_s$-minor-free
graph `G` on at least `N₆` vertices and any `A : Finset V` with `#A = s` and
`(1 - η) * |V| ≤ G.degree a` for all `a ∈ A`, the common-neighborhood
`B = {b | ∀ a ∈ A, G.Adj a b}` is an independent set in `G`. -/
theorem friendshipMinorFree_claim6_common_neighbors_indep {s : ℕ} (hs : 1 ≤ s) {η : ℝ}
    (hη : (s : ℝ) * η < 1) :
    ∃ N₆ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (A : Finset V), N₆ ≤ Fintype.card V → ¬ IsMinor (friendshipGraph s) G → #A = s →
      (∀ a ∈ A, (1 - η) * (Fintype.card V : ℝ) ≤ (G.degree a : ℝ)) →
      let B := Finset.univ.filter (fun b ↦ ∀ a ∈ A, G.Adj a b)
      ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := by
  refine ⟨Nat.ceil ((2 * (s : ℝ)) / (1 - (s : ℝ) * η)), fun {V} _ G _ A hN hfree hA hdeg ↦ ?_⟩
  intro B u hu v hv
  have hu_adj := (Finset.mem_filter.mp hu).2; have hv_adj := (Finset.mem_filter.mp hv).2
  classical
  let B' := Finset.univ.filter (fun b ↦ ∀ a ∈ A, G.Adj a b)
  have hB'_iff : ∀ b, b ∈ B' ↔ ∀ a ∈ A, G.Adj a b := fun b ↦
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ b))
  exact not_adj_of_completeBipartite_of_not_isMinor_friendshipGraph hs
    (common_neighbors_disjoint hB'_iff) hA (two_mul_le_card_common_neighbors hη hN hA hB'_iff hdeg)
    (fun a ha b hb ↦ (hB'_iff b).mp hb a ha) hfree
    ((hB'_iff u).mpr hu_adj) ((hB'_iff v).mpr hv_adj)

private lemma claim7_quad_perturbation_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} {η : ℝ} {x : V → ℝ}
    {A B : Finset V} (hs : 1 ≤ s) (hη_gap : η < 2 / (fsMaderConst s + 3))
    (hfree : ¬ IsMinor (friendshipGraph s) G) (hx_pos : ∀ v, 0 < x v)
    (hA : #A = s) (hB_iff : ∀ b, b ∈ B ↔ ∀ a ∈ A, G.Adj a b)
    (h2s_B : 2 * s ≤ #B) (hA_x : ∀ a ∈ A, 1 - η ≤ x a)
    (hentry : ∀ v ∉ A, x v ≤ 1 / (fsMaderConst s + 3))
    (hindep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) (hR_ne : (Finset.univ \ (A ∪ B)).Nonempty) :
    0 < x ⬝ᵥ (((splitModel A).adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) := by
  let C₁ : ℝ := fsMaderConst s
  have hC₁_ge : 8 ≤ C₁ := eight_le_fsMaderConst hs
  let R := Finset.univ \ (A ∪ B); let Gstar : SimpleGraph V := splitModel A
  have hdisj := common_neighbors_disjoint hB_iff
  have hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := fun a ha b hb ↦ (hB_iff b).mp hb a ha
  let wEdge : Sym2 V → ℝ := Sym2.lift ⟨fun a b ↦ x a * x b, fun _ _ ↦ mul_comm _ _⟩
  have hwEdge_nn : ∀ e : Sym2 V, 0 ≤ wEdge e :=
    Sym2.ind fun a b ↦ mul_nonneg (hx_pos a).le (hx_pos b).le
  have hex_miss : ∀ r ∈ R, ∃ a ∈ A, ¬ G.Adj a r := fun r hr ↦ by
    have hnot : ¬ ∀ a ∈ A, G.Adj a r := fun hall ↦
      (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right A ((hB_iff r).mpr hall))
    push Not at hnot; exact hnot
  let missA : V → V := fun r ↦ if h : ∃ a ∈ A, ¬ G.Adj a r then h.choose else r
  have hmissA : ∀ r ∈ R, missA r ∈ A ∧ ¬ G.Adj (missA r) r := fun r hr ↦ by
    have hex := hex_miss r hr; simp only [missA, hex, ↓reduceDIte]; exact hex.choose_spec
  let fAdd : V → Sym2 V := fun r ↦ s(missA r, r)
  have hfAdd_inj : Set.InjOn fAdd (R : Set V) := fun r₁ hr₁ r₂ hr₂ heq ↦
    (Sym2.eq_iff.mp heq).elim And.right fun ⟨_, h2⟩ ↦ False.elim
      ((Finset.mem_sdiff.mp hr₁).2 (Finset.mem_union_left B (h2.symm ▸ (hmissA r₂ hr₂).1)))
  have himg_sub : R.image fAdd ⊆ Gstar.edgeFinset \ G.edgeFinset := fun e he ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp he
    have hrA : r ∉ A := fun h ↦ (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left B h)
    obtain ⟨hmA, hmn⟩ := hmissA r hr
    have hGs : Gstar.Adj (missA r) r := ⟨fun h ↦ hrA (h ▸ hmA), Or.inl hmA⟩
    exact Finset.mem_sdiff.mpr
      ⟨mem_edgeFinset.mpr hGs, by rw [mem_edgeFinset, mem_edgeSet]; exact hmn⟩
  have hadded_ge := ((Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum fun r hr ↦
    mul_le_mul_of_nonneg_right (hA_x _ (hmissA r hr).1) (hx_pos r).le)).trans
    ((Finset.sum_image hfAdd_inj).symm.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun e _ _ ↦ hwEdge_nn e))
  obtain ⟨ord, hinj, hord_bound⟩ := exists_ordering_forward_neighbors_lt_of_not_isMinor hfree R
  rw [natCard_friendshipGraph_verts] at hord_bound
  let fwd : V → Finset V := fun r ↦
    (R.filter fun u ↦ G.Adj r u ∧ ord r < ord u) ∪ B.filter (G.Adj r)
  let delFrom : V → Finset (Sym2 V) := fun r ↦ (fwd r).image (fun u ↦ s(r, u))
  have hdel_sub : G.edgeFinset \ Gstar.edgeFinset ⊆ R.biUnion delFrom :=
    Sym2.ind fun u v he ↦ by
      obtain ⟨hGuv, hnGs⟩ := Finset.mem_sdiff.mp he
      rw [mem_edgeFinset, mem_edgeSet] at hGuv hnGs
      rw [splitModel_adj, not_and_or, not_or] at hnGs
      obtain ⟨huA, hvA⟩ := hnGs.resolve_left (not_not.mpr hGuv.ne)
      have hmemR : ∀ {z : V}, z ∉ A → z ∉ B → z ∈ R := fun {z} hzA hzB ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h ↦ (Finset.mem_union.mp h).elim hzA hzB⟩
      by_cases huB : u ∈ B
      · exact (em (v ∈ B)).elim (fun hvB ↦ False.elim (hindep u huB v hvB hGuv)) fun hvB ↦
          Finset.mem_biUnion.mpr ⟨v, hmemR hvA hvB, Finset.mem_image.mpr
            ⟨u, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huB, hGuv.symm⟩), Sym2.eq_swap⟩⟩
      · exact (em (v ∈ B)).elim (fun hvB ↦ Finset.mem_biUnion.mpr ⟨u, hmemR huA huB,
            Finset.mem_image.mpr ⟨v, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvB, hGuv⟩),
              rfl⟩⟩) fun hvB ↦ (lt_or_gt_of_ne (hinj.ne hGuv.ne)).elim
          (fun hlt ↦ Finset.mem_biUnion.mpr ⟨u, hmemR huA huB, Finset.mem_image.mpr
            ⟨v, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmemR hvA hvB, hGuv, hlt⟩), rfl⟩⟩)
          fun hgt ↦ Finset.mem_biUnion.mpr ⟨v, hmemR hvA hvB, Finset.mem_image.mpr
            ⟨u, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmemR huA huB, hGuv.symm, hgt⟩),
              Sym2.eq_swap⟩⟩
  have hper_r : ∀ r ∈ R, ∑ e ∈ delFrom r, wEdge e ≤ ((C₁ + 1) / (C₁ + 3)) * x r := fun r hr ↦ by
    have hrA : r ∉ A := fun h ↦ (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left B h)
    have hrB : r ∉ B := fun h ↦ (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right A h)
    have h3 := (Finset.card_union_le (R.filter fun u ↦ G.Adj r u ∧ ord r < ord u)
      (B.filter (G.Adj r))).trans (Nat.add_le_add (hord_bound r hr).le
        (card_filter_adj_le_one_of_not_isMinor_friendshipGraph hs hdisj hA h2s_B hAB hfree hrA hrB))
    have hcard_fwd : (#(fwd r) : ℝ) ≤ C₁ + 1 := by
      dsimp [C₁]; rw [fsMaderConst_eq]; exact_mod_cast h3
    have hxr_nn := mul_nonneg (hx_pos r).le (div_nonneg zero_le_one (by linarith : 0 ≤ C₁ + 3))
    have hstep : ∑ u ∈ fwd r, wEdge s(r, u) ≤ ∑ _u ∈ fwd r, x r * (1 / (C₁ + 3)) :=
      Finset.sum_le_sum fun u hu ↦ by
        have huA : u ∉ A := (Finset.mem_union.mp hu).elim
          (fun huR h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp huR).1).2
            (Finset.mem_union_left B h))
          fun huB h ↦ Finset.disjoint_left.mp hdisj h (Finset.mem_filter.mp huB).1
        exact mul_le_mul_of_nonneg_left (hentry u huA) (hx_pos r).le
    exact ((Finset.sum_image_le_of_nonneg fun e _ ↦ hwEdge_nn e).trans hstep).trans
      (((by rw [Finset.sum_const, nsmul_eq_mul] :
        (∑ _u ∈ fwd r, x r * (1 / (C₁ + 3))) = (#(fwd r) : ℝ) * (x r * (1 / (C₁ + 3)))).trans_le
        (mul_le_mul_of_nonneg_right hcard_fwd hxr_nn)).trans_eq (by ring))
  have hdel_le := ((Finset.sum_le_sum_of_subset_of_nonneg hdel_sub fun e _ _ ↦ hwEdge_nn e).trans
    (sum_biUnion_le_of_nonneg R delFrom hwEdge_nn)).trans
    ((Finset.sum_le_sum hper_r).trans_eq (Finset.mul_sum _ _ _).symm)
  obtain ⟨r₀, hr₀⟩ := hR_ne
  have hsumR_pos := lt_of_lt_of_le (hx_pos r₀) (Finset.single_le_sum (fun r _ ↦ (hx_pos r).le) hr₀)
  have hid : (1 : ℝ) - (C₁ + 1) / (C₁ + 3) = 2 / (C₁ + 3) := by
    have : C₁ + 3 ≠ 0 := by linarith
    field_simp; ring
  rw [dotProduct_adjMatrix_sub_mulVec_self_eq_two_mul_sum_sdiff_edgeFinset G Gstar x]
  change 0 < 2 * ((∑ e ∈ Gstar.edgeFinset \ G.edgeFinset, wEdge e) -
    ∑ e ∈ G.edgeFinset \ Gstar.edgeFinset, wEdge e)
  nlinarith

/-- For `1 ≤ s` and `(C₁ + s) * η * (C₁ + 3) ≤ 1 / 4` (with `C₁ = 2 · 2^(2s + 1)`), there exists
`N₇ : ℕ` such that for any finite graph `G` on at least `N₇` vertices maximizing
`adjSpectralRadius` among all $F_s$-minor-free graphs on `V`, any positive Perron eigenvector `x`
with entries at most `1`, and any `A : Finset V` with `#A = s`, `1 - η ≤ x a`, and
`(1 - η) * |V| ≤ G.degree a` for all `a ∈ A`, the remainder `Finset.univ \ (A ∪ B)` (where
`B = {b | ∀ a ∈ A, G.Adj a b}`) is empty and every vertex in `A` has degree `|V| - 1`. -/
theorem friendshipMinorFree_claim7_remainder_empty_and_degree_eq {s : ℕ} (hs : 1 ≤ s) {η : ℝ}
    (hη : (2 * (2 : ℝ) ^ (2 * s + 1) + (s : ℝ)) * η *
      (2 * (2 : ℝ) ^ (2 * s + 1) + 3) ≤ 1 / 4) :
    ∃ N₇ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (A : Finset V),
      N₇ ≤ Fintype.card V → ¬ IsMinor (friendshipGraph s) G →
      (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
        ¬ IsMinor (friendshipGraph s) G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius) →
      (∀ v, 0 < x v) → (∀ v, x v ≤ 1) → G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
      #A = s → (∀ a ∈ A, 1 - η ≤ x a ∧ (1 - η) * (Fintype.card V : ℝ) ≤ (G.degree a : ℝ)) →
      let B := Finset.univ.filter (fun b ↦ ∀ a ∈ A, G.Adj a b)
      Finset.univ \ (A ∪ B) = ∅ ∧ ∀ v ∈ A, G.degree v = Fintype.card V - 1 := by
  obtain ⟨hη_lt4, hη_lt6, hη_lt_gap⟩ := eta_bounds_of_prod_le hs hη
  obtain ⟨N₄, hN₄⟩ := friendshipMinorFree_claim4_isClique.{u} hs hη_lt4
  obtain ⟨N₅, hN₅⟩ := friendshipMinorFree_claim5_entry_le.{u} hs hη
  obtain ⟨N₆, hN₆⟩ := friendshipMinorFree_claim6_common_neighbors_indep.{u} hs hη_lt6
  refine ⟨max (max N₄ N₅) (max N₆ (Nat.ceil ((2 * (s : ℝ)) / (1 - (s : ℝ) * η)))),
    fun {V} _ _ G _ x A hN hfree hmax hx_pos hx_le heig hA hA_bounds ↦ ?_⟩
  intro B
  have hB_iff : ∀ b, b ∈ B ↔ ∀ a ∈ A, G.Adj a b := fun b ↦
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ b))
  have hdeg : ∀ a ∈ A, (1 - η) * (Fintype.card V : ℝ) ≤ (G.degree a : ℝ) :=
    fun a ha ↦ (hA_bounds a ha).2
  have hclique := hN₄ G A (((le_max_left _ _).trans (le_max_left _ _)).trans hN) hfree hmax hA hdeg
  have hentry : ∀ v ∉ A, x v ≤ 1 / (fsMaderConst s + 3) := by
    rw [fsMaderConst_eq]
    exact hN₅ G x A (((le_max_right _ _).trans (le_max_left _ _)).trans hN) hfree hmax hx_pos
      hx_le heig hA hdeg
  have h6 := hN₆ G A (((le_max_left _ _).trans (le_max_right _ _)).trans hN) hfree hA hdeg
  have hindep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := fun u hu v hv ↦
    h6 u (mem_filter_univ_of_forall ((hB_iff u).mp hu))
      v (mem_filter_univ_of_forall ((hB_iff v).mp hv))
  have h2s_B := two_mul_le_card_common_neighbors hη_lt6
    (((le_max_right _ _).trans (le_max_right _ _)).trans hN) hA hB_iff hdeg
  have hR_empty : Finset.univ \ (A ∪ B) = ∅ := by
    by_contra hR_ne
    classical
    obtain ⟨r₀, hr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hR_ne
    have hGstar_free : ¬ IsMinor (friendshipGraph s) (splitModel A) :=
      (splitModelIso A hA).isMinor_congr_right.not.mpr
        (not_isMinor_friendshipGraph_splitExtremalGraph hs)
    exact not_lt_of_ge (hmax (splitModel A) hGstar_free)
      (adjSpectralRadius_lt_of_quad_sub_pos (Function.ne_iff.mpr ⟨r₀, (hx_pos r₀).ne'⟩) heig
        (claim7_quad_perturbation_pos hs hη_lt_gap hfree hx_pos hA hB_iff h2s_B
          (fun a ha ↦ (hA_bounds a ha).1) hentry hindep ⟨r₀, hr₀⟩))
  refine ⟨hR_empty, fun v hv ↦ ?_⟩
  have hcov_AB := Finset.sdiff_eq_empty_iff_subset.mp hR_empty
  have hnbr_eq : G.neighborFinset v = Finset.univ.erase v := by
    ext w; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hvw ↦ hvw.ne', fun hwv ↦ (Finset.mem_union.mp (hcov_AB (Finset.mem_univ w))).elim
      (fun hwA ↦ hclique hv hwA hwv.symm) fun hwB ↦ (hB_iff w).mp hwB v hv⟩
  rw [← card_neighborFinset_eq_degree, hnbr_eq, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ]

end Claims4To7

end Papers.arxiv_2301_06008
