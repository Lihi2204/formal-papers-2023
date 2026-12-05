module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H.A. Kierstead, E.R. Ren, "Improved upper
   bounds on longest-path and maximal-subdivision transversals", arXiv:2305.05045,
   https://arxiv.org/abs/2305.05045, DOI: https://doi.org/10.1016/j.disc.2023.113514. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_05045/README.md.
-/

public import Papers.arxiv_2305_05045.Defs
public import Papers.arxiv_2305_05045.CycleLemmas

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Subpath Surgery for Subdivision Witnesses

This module develops subpath replacement surgery for paths, cycles, and `SubdivisionWitness`
structures, together with the edge-partitioning lemma that extracts consecutive inner subpaths
between marked vertices on a subdivided edge.

## Main declarations

* `Papers.arxiv_2305_05045.replace_subpath_of_append`,
  `Papers.arxiv_2305_05045.exists_subpath_of_isPath`: replacing an internal subpath of a simple
  path by an internally vertex-disjoint path.
* `Papers.arxiv_2305_05045.replace_subcycle_of_append`: replacing an internal subpath of a cycle
  by an internally vertex-disjoint path.
* `Papers.arxiv_2305_05045.SubdivisionWitness.finite_edgeSet`: deriving finiteness of `E(M)`
  from a subdivision witness in a finite host graph.
* `Papers.arxiv_2305_05045.SubdivisionWitness.replace_edgeWalk`: replacing one subdivided edge
  walk inside a `SubdivisionWitness` with a longer path or cycle whose internal vertices avoid `Q`.
* `Papers.arxiv_2305_05045.SubdivisionWitness.exists_replaceable_subpath`,
  `Papers.arxiv_2305_05045.SubdivisionWitness.exists_replaceable_edge`: extracting a
  replaceable subpath between two distinct vertices (or across a single edge) on a subdivided edge.
* `Papers.arxiv_2305_05045.SubdivisionWitness.exists_inner_subpaths_of_edge`: partitioning a
  subdivided edge at a finite subset `Z` of its vertices into `Z.card - 1` internally disjoint,
  individually replaceable inner subpaths.

## Source correspondence

Supports the edge-enlargement arguments in Section 2 and Section 3 of
H. A. Kierstead and E. R. Ren, *Improved upper bounds on longest-path and maximal-subdivision
transversals*, `arXiv:2305.05045`.
-/

public section

namespace Papers.arxiv_2305_05045

open SimpleGraph Graph Set

section WalkHelpers

private lemma walk_getVert_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') (i : ℕ) :
    (p.copy hu hv).getVert i = p.getVert i := by
  subst hu hv
  rfl

private lemma walk_toSubgraph_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).toSubgraph = p.toSubgraph := by
  subst hu hv
  rfl

private lemma isPath_edge_has_internal_vert {V : Type*} {G : SimpleGraph V} {y₁ y₂ : V}
    {P : G.Walk y₁ y₂} (hP : P.IsPath) (hlen : 2 ≤ P.length) (S : Set V)
    (havoid : ∀ z ∈ P.support, z ≠ y₁ → z ≠ y₂ → z ∉ S)
    {e' : Sym2 V} (he' : e' ∈ P.edges) :
    ∃ z ∈ e', z ∉ S := by
  induction e' using Sym2.ind with
  | _ a b =>
    have haP : a ∈ P.support := P.fst_mem_support_of_mem_edges he'
    have hbP : b ∈ P.support := P.snd_mem_support_of_mem_edges he'
    have hadj : G.Adj a b := P.adj_of_mem_edges he'
    have hab : a ≠ b := hadj.ne
    by_cases ha : a ≠ y₁ ∧ a ≠ y₂
    · exact ⟨a, Sym2.mem_mk_left a b, havoid a haP ha.1 ha.2⟩
    · by_cases hb : b ≠ y₁ ∧ b ≠ y₂
      · exact ⟨b, Sym2.mem_mk_right a b, havoid b hbP hb.1 hb.2⟩
      · exfalso
        have hpair : s(a, b) = s(y₁, y₂) := by
          push Not at ha hb
          rcases eq_or_ne a y₁ with ha1 | ha1
          · have hb2 : b = y₂ := by
              by_cases hb1 : b = y₁
              · exact (hab (ha1.trans hb1.symm)).elim
              · exact hb hb1
            rw [ha1, hb2]
          · have ha2 : a = y₂ := ha ha1
            have hb1 : b = y₁ := by
              by_contra hb1
              exact hab (ha2.trans (hb hb1).symm)
            rw [ha2, hb1]
            exact Sym2.eq_swap
        rw [hpair] at he'
        have h1 := hP.length_eq_one_of_mem_edges he'
        omega

/-- The number of strictly internal vertices of a non-trivial simple path `p` equals
`p.length - 1`. -/
lemma isPath_internal_ncard_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hlen : 1 ≤ p.length) :
    {z : V | z ∈ p.support ∧ z ≠ u ∧ z ≠ v}.ncard = p.length - 1 := by
  classical
  have himg : {z : V | z ∈ p.support ∧ z ≠ u ∧ z ≠ v} =
      p.getVert '' (Finset.Ioo 0 p.length : Set ℕ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_Ioo]
    constructor
    · rintro ⟨hz, hzu, hzv⟩
      obtain ⟨m, hm_eq, hm_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
      have hm0 : m ≠ 0 := fun h => hzu (by simpa [h] using hm_eq.symm)
      have hml : m ≠ p.length := fun h => hzv (by simpa [h] using hm_eq.symm)
      exact ⟨m, ⟨Nat.pos_of_ne_zero hm0, lt_of_le_of_ne hm_le hml⟩, hm_eq⟩
    · rintro ⟨m, ⟨hm0, hml⟩, rfl⟩
      refine ⟨p.getVert_mem_support m, ?_, ?_⟩
      · intro h
        rw [hp.getVert_eq_start_iff hml.le] at h
        omega
      · intro h
        rw [hp.getVert_eq_end_iff hml.le] at h
        omega
  have hinj : Set.InjOn p.getVert (Finset.Ioo 0 p.length : Set ℕ) :=
    hp.getVert_injOn.mono fun m hm => by
      simp only [Finset.mem_coe, Finset.mem_Ioo] at hm
      rw [Set.mem_ofPred_eq]
      omega
  rw [himg, Set.InjOn.ncard_image hinj, Set.ncard_coe_finset, Nat.card_Ioo]
  omega

/-- For a non-trivial simple path `p`, the finset of strictly internal vertices
`p.support.tail.dropLast.toFinset` has cardinality `p.length - 1`. -/
lemma isPath_support_tail_dropLast_card {V : Type*} {G : SimpleGraph V} {u v : V}
    [DecidableEq V] {p : G.Walk u v} (hp : p.IsPath) (hlen : 1 ≤ p.length) :
    p.support.tail.dropLast.toFinset.card = p.length - 1 := by
  have hnod : p.support.tail.dropLast.Nodup :=
    (List.dropLast_sublist _).nodup (hp.support_nodup.sublist (List.tail_sublist _))
  rw [List.toFinset_card_of_nodup hnod, List.length_dropLast, List.length_tail,
    SimpleGraph.Walk.length_support]
  omega

end WalkHelpers

section WalkSurgery

/-- Replacing a middle segment `I` of a simple path `p = A.append (I.append B)` by a path `P_new`
whose internal vertices avoid `p.support` yields a simple path `p' = A.append (P_new.append B)` of
length `p.length + P_new.length - I.length`. -/
theorem replace_subpath_of_append {V : Type*} {G : SimpleGraph V} {u v y₁ y₂ : V}
    {p : G.Walk u v} {A : G.Walk u y₁} {I : G.Walk y₁ y₂} {B : G.Walk y₂ v}
    (hp_eq : p = A.append (I.append B)) (hp : p.IsPath) (hy₁₂ : y₁ ≠ y₂)
    {P_new : G.Walk y₁ y₂} (hP : P_new.IsPath)
    (havoid : ∀ z ∈ P_new.support, z ≠ y₁ → z ≠ y₂ → z ∉ p.support) :
    let p' : G.Walk u v := A.append (P_new.append B)
    p'.IsPath ∧
    p'.length + I.length = p.length + P_new.length ∧
    p'.toSubgraph.verts ⊆ p.toSubgraph.verts ∪ P_new.toSubgraph.verts ∧
    p'.toSubgraph.edgeSet ⊆ p.toSubgraph.edgeSet ∪ P_new.toSubgraph.edgeSet ∧
    (∀ z ∈ p'.support, z ∈ p.support ∨ (z ∈ P_new.support ∧ z ≠ y₁ ∧ z ≠ y₂)) ∧
    (∀ e' ∈ p'.edges, e' ∈ p.edges ∨ e' ∈ P_new.edges) := by
  intro p'
  have hp_nodup : (A.support ++ (I.support.tail ++ B.support.tail)).Nodup := by
    have h := hp.support_nodup
    rw [hp_eq, SimpleGraph.Walk.support_append, SimpleGraph.Walk.tail_support_append] at h
    exact h
  obtain ⟨hA_nodup, hIB_nodup, hA_IB⟩ := List.nodup_append'.mp hp_nodup
  obtain ⟨_, hB_nodup, _⟩ := List.nodup_append'.mp hIB_nodup
  have hI_nil : ¬I.Nil := SimpleGraph.Walk.not_nil_of_ne hy₁₂
  have hy₂_I : y₂ ∈ I.support.tail := I.end_mem_tail_support hI_nil
  have hy₂_not_A : y₂ ∉ A.support := fun h => hA_IB h (List.mem_append_left _ hy₂_I)
  have hB_path : B.IsPath := ((hp_eq ▸ hp).of_append_right).of_append_right
  have hy₂_not_B : y₂ ∉ B.support.tail := by
    have hBn := hB_path.support_nodup
    rw [← B.cons_tail_support, List.nodup_cons] at hBn
    exact hBn.1
  have hP_nodup := hP.support_nodup
  rw [← P_new.cons_tail_support, List.nodup_cons] at hP_nodup
  have hy₁_not_P : y₁ ∉ P_new.support.tail := hP_nodup.1
  have hP_tail_nodup : P_new.support.tail.Nodup := hP_nodup.2
  have hA_sub : A.support ⊆ p.support := by
    rw [hp_eq]
    exact SimpleGraph.Walk.support_subset_support_append_left A (I.append B)
  have hB_tail_sub : B.support.tail ⊆ p.support := by
    intro z hz
    rw [hp_eq, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inr (Or.inr (List.mem_of_mem_tail hz))
  have hP_disj_A : ∀ z ∈ P_new.support.tail, z ∉ A.support := by
    intro z hz hza
    have hzP : z ∈ P_new.support := List.mem_of_mem_tail hz
    have hzy₁ : z ≠ y₁ := fun h => hy₁_not_P (h ▸ hz)
    by_cases hzy₂ : z = y₂
    · exact hy₂_not_A (hzy₂ ▸ hza)
    · exact havoid z hzP hzy₁ hzy₂ (hA_sub hza)
  have hP_disj_B : P_new.support.tail.Disjoint B.support.tail := by
    rw [List.disjoint_left]
    intro z hz hzb
    have hzP : z ∈ P_new.support := List.mem_of_mem_tail hz
    have hzy₁ : z ≠ y₁ := fun h => hy₁_not_P (h ▸ hz)
    by_cases hzy₂ : z = y₂
    · exact hy₂_not_B (hzy₂ ▸ hzb)
    · exact havoid z hzP hzy₁ hzy₂ (hB_tail_sub hzb)
  have hA_disj_B : A.support.Disjoint B.support.tail := fun z hza hzb =>
    hA_IB hza (List.mem_append_right _ hzb)
  have hA_disj_PB : A.support.Disjoint (P_new.support.tail ++ B.support.tail) := by
    rw [List.disjoint_left]
    intro z hza hzp
    rcases List.mem_append.mp hzp with hzP | hzB
    · exact hP_disj_A z hzP hza
    · exact hA_disj_B hza hzB
  have hp'_path : p'.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    dsimp [p']
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.tail_support_append]
    exact List.nodup_append'.mpr ⟨hA_nodup, List.nodup_append'.mpr
      ⟨hP_tail_nodup, hB_nodup, hP_disj_B⟩, hA_disj_PB⟩
  have hp'_len : p'.length + I.length = p.length + P_new.length := by
    dsimp [p']
    rw [hp_eq]
    simp only [SimpleGraph.Walk.length_append]
    omega
  have hp'_supp : ∀ z ∈ p'.support,
      z ∈ p.support ∨ (z ∈ P_new.support ∧ z ≠ y₁ ∧ z ≠ y₂) := by
    intro z hz
    dsimp [p'] at hz
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with hza | hzP | hzB
    · exact Or.inl (hA_sub hza)
    · by_cases hzy₁ : z = y₁
      · subst hzy₁
        exact Or.inl (hA_sub A.end_mem_support)
      · by_cases hzy₂ : z = y₂
        · subst hzy₂
          rw [hp_eq, SimpleGraph.Walk.mem_support_append_iff,
            SimpleGraph.Walk.mem_support_append_iff]
          exact Or.inl (Or.inr (Or.inr B.start_mem_support))
        · exact Or.inr ⟨hzP, hzy₁, hzy₂⟩
    · rw [hp_eq, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl (Or.inr (Or.inr hzB))
  have hp'_verts : p'.toSubgraph.verts ⊆ p.toSubgraph.verts ∪ P_new.toSubgraph.verts := by
    intro z hz
    rw [SimpleGraph.Walk.mem_verts_toSubgraph] at hz
    simp only [Set.mem_union, SimpleGraph.Walk.mem_verts_toSubgraph]
    rcases hp'_supp z hz with hzp | ⟨hzP, _, _⟩
    · exact Or.inl hzp
    · exact Or.inr hzP
  have hp'_edges : ∀ e' ∈ p'.edges, e' ∈ p.edges ∨ e' ∈ P_new.edges := by
    intro e' he'
    dsimp [p'] at he'
    rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append,
      List.mem_append, List.mem_append] at he'
    rcases he' with heA | heP | heB
    · left; rw [hp_eq, SimpleGraph.Walk.edges_append]; exact List.mem_append_left _ heA
    · right; exact heP
    · left; rw [hp_eq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append]
      exact List.mem_append_right _ (List.mem_append_right _ heB)
  have hp'_edgeSet :
      p'.toSubgraph.edgeSet ⊆ p.toSubgraph.edgeSet ∪ P_new.toSubgraph.edgeSet := by
    intro e' he'
    simp only [SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.mem_edgeSet] at he'
    simp only [Set.mem_union, SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.mem_edgeSet]
    exact hp'_edges e' he'
  exact ⟨hp'_path, hp'_len, hp'_verts, hp'_edgeSet, hp'_supp, hp'_edges⟩

/-- Replacing a middle segment `I` of a cycle `c = A.append (I.append B)` by a path `P_new` whose
internal vertices avoid `c.support` produces a cycle `c' = A.append (P_new.append B)` whenever the
resulting closed walk has length at least `3`. -/
theorem replace_subcycle_of_append {V : Type*} {G : SimpleGraph V} {u y₁ y₂ : V}
    {c : G.Walk u u} {A : G.Walk u y₁} {I : G.Walk y₁ y₂} {B : G.Walk y₂ u}
    (hc_eq : c = A.append (I.append B)) (hc : c.IsCycle) (hy₁₂ : y₁ ≠ y₂)
    {P_new : G.Walk y₁ y₂} (hP : P_new.IsPath)
    (havoid : ∀ z ∈ P_new.support, z ≠ y₁ → z ≠ y₂ → z ∉ c.support)
    (h3 : 3 ≤ A.length + P_new.length + B.length) :
    let c' : G.Walk u u := A.append (P_new.append B)
    c'.IsCycle ∧
    c'.length + I.length = c.length + P_new.length ∧
    c'.toSubgraph.verts ⊆ c.toSubgraph.verts ∪ P_new.toSubgraph.verts ∧
    c'.toSubgraph.edgeSet ⊆ c.toSubgraph.edgeSet ∪ P_new.toSubgraph.edgeSet ∧
    (∀ z ∈ c'.support, z ∈ c.support ∨ (z ∈ P_new.support ∧ z ≠ y₁ ∧ z ≠ y₂)) ∧
    (∀ e' ∈ c'.edges, e' ∈ c.edges ∨ e' ∈ P_new.edges) := by
  intro c'
  have hc_nodup : (A.support.tail ++ (I.support.tail ++ B.support.tail)).Nodup := by
    have h := hc.support_nodup
    rw [hc_eq, SimpleGraph.Walk.tail_support_append, SimpleGraph.Walk.tail_support_append] at h
    exact h
  obtain ⟨hA_tail, hIB_nodup, hA_IB⟩ := List.nodup_append'.mp hc_nodup
  obtain ⟨_, hB_tail, _⟩ := List.nodup_append'.mp hIB_nodup
  have hI_nil : ¬I.Nil := SimpleGraph.Walk.not_nil_of_ne hy₁₂
  have hy₂_I : y₂ ∈ I.support.tail := I.end_mem_tail_support hI_nil
  have hy₂_not_A : y₂ ∉ A.support.tail := fun h => hA_IB h (List.mem_append_left _ hy₂_I)
  have hy₂_not_B : y₂ ∉ B.support.tail := by
    by_cases hB : B.Nil
    · rw [SimpleGraph.Walk.nil_iff_support_eq.mp hB]
      simp
    · have hAI_nil : ¬(A.append I).Nil := by
        rw [SimpleGraph.Walk.nil_append_iff]
        exact fun h => hI_nil h.2
      have hB_path : B.IsPath := by
        have hc' : ((A.append I).append B).IsCycle := by
          rwa [← SimpleGraph.Walk.append_assoc, ← hc_eq]
        exact hc'.isPath_of_append_right hAI_nil
      have hBn := hB_path.support_nodup
      rw [← B.cons_tail_support, List.nodup_cons] at hBn
      exact hBn.1
  have hP_nodup := hP.support_nodup
  rw [← P_new.cons_tail_support, List.nodup_cons] at hP_nodup
  have hy₁_not_P : y₁ ∉ P_new.support.tail := hP_nodup.1
  have hP_tail_nodup : P_new.support.tail.Nodup := hP_nodup.2
  have hA_tail_sub : A.support.tail ⊆ c.support := by
    intro z hz
    rw [hc_eq, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inl (List.mem_of_mem_tail hz)
  have hB_tail_sub : B.support.tail ⊆ c.support := by
    intro z hz
    rw [hc_eq, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inr (Or.inr (List.mem_of_mem_tail hz))
  have hP_disj_A : ∀ z ∈ P_new.support.tail, z ∉ A.support.tail := by
    intro z hz hza
    have hzP : z ∈ P_new.support := List.mem_of_mem_tail hz
    have hzy₁ : z ≠ y₁ := fun h => hy₁_not_P (h ▸ hz)
    by_cases hzy₂ : z = y₂
    · exact hy₂_not_A (hzy₂ ▸ hza)
    · exact havoid z hzP hzy₁ hzy₂ (hA_tail_sub hza)
  have hP_disj_B : P_new.support.tail.Disjoint B.support.tail := by
    rw [List.disjoint_left]
    intro z hz hzb
    have hzP : z ∈ P_new.support := List.mem_of_mem_tail hz
    have hzy₁ : z ≠ y₁ := fun h => hy₁_not_P (h ▸ hz)
    by_cases hzy₂ : z = y₂
    · exact hy₂_not_B (hzy₂ ▸ hzb)
    · exact havoid z hzP hzy₁ hzy₂ (hB_tail_sub hzb)
  have hA_disj_B : A.support.tail.Disjoint B.support.tail := fun z hza hzb =>
    hA_IB hza (List.mem_append_right _ hzb)
  have hA_disj_PB : A.support.tail.Disjoint (P_new.support.tail ++ B.support.tail) := by
    rw [List.disjoint_left]
    intro z hza hzp
    rcases List.mem_append.mp hzp with hzP | hzB
    · exact hP_disj_A z hzP hza
    · exact hA_disj_B hza hzB
  have hc'_len_3 : 3 ≤ c'.length := by
    dsimp [c']
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append]
    omega
  have hc'_not_nil : ¬c'.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  have hc'_tail_nodup : c'.tail.support.Nodup := by
    rw [SimpleGraph.Walk.support_tail_of_not_nil c' hc'_not_nil]
    dsimp [c']
    rw [SimpleGraph.Walk.tail_support_append, SimpleGraph.Walk.tail_support_append]
    exact List.nodup_append'.mpr ⟨hA_tail, List.nodup_append'.mpr
      ⟨hP_tail_nodup, hB_tail, hP_disj_B⟩, hA_disj_PB⟩
  have hc'_cycle : c'.IsCycle :=
    SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨SimpleGraph.Walk.IsPath.mk' hc'_tail_nodup, hc'_len_3⟩
  have hc'_len : c'.length + I.length = c.length + P_new.length := by
    dsimp [c']
    rw [hc_eq]
    simp only [SimpleGraph.Walk.length_append]
    omega
  have hc'_supp : ∀ z ∈ c'.support,
      z ∈ c.support ∨ (z ∈ P_new.support ∧ z ≠ y₁ ∧ z ≠ y₂) := by
    intro z hz
    dsimp [c'] at hz
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with hza | hzP | hzB
    · rw [hc_eq, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl (Or.inl hza)
    · by_cases hzy₁ : z = y₁
      · subst hzy₁
        rw [hc_eq, SimpleGraph.Walk.mem_support_append_iff]
        exact Or.inl (Or.inl A.end_mem_support)
      · by_cases hzy₂ : z = y₂
        · subst hzy₂
          rw [hc_eq, SimpleGraph.Walk.mem_support_append_iff,
            SimpleGraph.Walk.mem_support_append_iff]
          exact Or.inl (Or.inr (Or.inr B.start_mem_support))
        · exact Or.inr ⟨hzP, hzy₁, hzy₂⟩
    · rw [hc_eq, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl (Or.inr (Or.inr hzB))
  have hc'_verts : c'.toSubgraph.verts ⊆ c.toSubgraph.verts ∪ P_new.toSubgraph.verts := by
    intro z hz
    rw [SimpleGraph.Walk.mem_verts_toSubgraph] at hz
    simp only [Set.mem_union, SimpleGraph.Walk.mem_verts_toSubgraph]
    rcases hc'_supp z hz with hzc | ⟨hzP, _, _⟩
    · exact Or.inl hzc
    · exact Or.inr hzP
  have hc'_edges : ∀ e' ∈ c'.edges, e' ∈ c.edges ∨ e' ∈ P_new.edges := by
    intro e' he'
    dsimp [c'] at he'
    rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append,
      List.mem_append, List.mem_append] at he'
    rcases he' with heA | heP | heB
    · left; rw [hc_eq, SimpleGraph.Walk.edges_append]; exact List.mem_append_left _ heA
    · right; exact heP
    · left; rw [hc_eq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append]
      exact List.mem_append_right _ (List.mem_append_right _ heB)
  have hc'_edgeSet :
      c'.toSubgraph.edgeSet ⊆ c.toSubgraph.edgeSet ∪ P_new.toSubgraph.edgeSet := by
    intro e' he'
    simp only [SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.mem_edgeSet] at he'
    simp only [Set.mem_union, SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.mem_edgeSet]
    exact hc'_edges e' he'
  exact ⟨hc'_cycle, hc'_len, hc'_verts, hc'_edgeSet, hc'_supp, hc'_edges⟩

private lemma exists_append_of_idx_le {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {u v y₁ y₂ : V} (p : G.Walk u v) (hy₁ : y₁ ∈ p.support) (hy₂ : y₂ ∈ p.support)
    (hle : p.support.idxOf y₁ ≤ p.support.idxOf y₂) :
    ∃ (A : G.Walk u y₁) (I : G.Walk y₁ y₂) (B : G.Walk y₂ v),
      p = A.append (I.append B) := by
  let A := p.takeUntil y₁ hy₁
  let R := p.dropUntil y₁ hy₁
  have hspec : A.append R = p := p.take_spec hy₁
  have hAlen : A.length = p.support.idxOf y₁ := p.length_takeUntil hy₁
  have hy₂R : y₂ ∈ R.support := by
    let j := p.support.idxOf y₂
    have hnot : ¬j < A.length := by
      dsimp [j]
      rw [hAlen]
      omega
    have hj : R.getVert (j - A.length) = y₂ := by
      have hget : (A.append R).getVert j = p.getVert j := congrArg (fun q => q.getVert j) hspec
      rw [SimpleGraph.Walk.getVert_append] at hget
      simp only [hnot, ↓reduceIte] at hget
      rw [hget]
      exact p.getVert_support_idxOf hy₂
    exact hj ▸ R.getVert_mem_support (j - A.length)
  refine ⟨A, R.takeUntil y₂ hy₂R, R.dropUntil y₂ hy₂R, ?_⟩
  rw [R.take_spec hy₂R]
  exact hspec.symm

/-- Given a simple path `p : G.Walk u v` and two distinct vertices `y₁, y₂ ∈ p.support`, there is a
subpath `I : G.Walk y₁ y₂` inside `p.toSubgraph` of length at least `1` such that replacing `I`
with any path `P_new : G.Walk y₁ y₂` whose internal vertices avoid `p.support` yields a path
`p' : G.Walk u v` satisfying `p'.length + I.length = p.length + P_new.length`. -/
theorem exists_subpath_of_isPath {V : Type*} {G : SimpleGraph V} {u v y₁ y₂ : V}
    {p : G.Walk u v} (hp : p.IsPath)
    (hy₁ : y₁ ∈ p.support) (hy₂ : y₂ ∈ p.support) (hy₁₂ : y₁ ≠ y₂) :
    ∃ I : G.Walk y₁ y₂,
      I.IsPath ∧
      1 ≤ I.length ∧
      I.toSubgraph ≤ p.toSubgraph ∧
      ∀ P_new : G.Walk y₁ y₂,
        P_new.IsPath →
        (∀ z ∈ P_new.support, z ≠ y₁ → z ≠ y₂ → z ∉ p.support) →
        ∃ p' : G.Walk u v,
          p'.IsPath ∧
          p'.length + I.length = p.length + P_new.length ∧
          p'.toSubgraph.verts ⊆ p.toSubgraph.verts ∪ P_new.toSubgraph.verts ∧
          p'.toSubgraph.edgeSet ⊆ p.toSubgraph.edgeSet ∪ P_new.toSubgraph.edgeSet ∧
          (∀ z ∈ p'.support, z ∈ p.support ∨ (z ∈ P_new.support ∧ z ≠ y₁ ∧ z ≠ y₂)) ∧
          (∀ e' ∈ p'.edges, e' ∈ p.edges ∨ e' ∈ P_new.edges) := by
  classical
  rcases le_total (p.support.idxOf y₁) (p.support.idxOf y₂) with hle | hle
  · obtain ⟨A, I, B, hp_eq⟩ := exists_append_of_idx_le p hy₁ hy₂ hle
    have hI_path : I.IsPath := ((hp_eq ▸ hp).of_append_right).of_append_left
    have hI_len : 1 ≤ I.length :=
      SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne hy₁₂)
    have hI_sub : I.toSubgraph ≤ p.toSubgraph := by
      rw [hp_eq, SimpleGraph.Walk.toSubgraph_append, SimpleGraph.Walk.toSubgraph_append]
      exact le_trans le_sup_left le_sup_right
    refine ⟨I, hI_path, hI_len, hI_sub, fun P_new hP havoid => ?_⟩
    exact ⟨A.append (P_new.append B),
      replace_subpath_of_append hp_eq hp hy₁₂ hP havoid⟩
  · obtain ⟨A, I', B, hp_eq⟩ := exists_append_of_idx_le p hy₂ hy₁ hle
    have hI'_path : I'.IsPath := ((hp_eq ▸ hp).of_append_right).of_append_left
    let I : G.Walk y₁ y₂ := I'.reverse
    have hI_path : I.IsPath := hI'_path.reverse
    have hI_len : 1 ≤ I.length :=
      SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne hy₁₂)
    have hI_sub : I.toSubgraph ≤ p.toSubgraph := by
      dsimp [I]
      rw [SimpleGraph.Walk.toSubgraph_reverse, hp_eq,
        SimpleGraph.Walk.toSubgraph_append, SimpleGraph.Walk.toSubgraph_append]
      exact le_trans le_sup_left le_sup_right
    refine ⟨I, hI_path, hI_len, hI_sub, fun P_new hP havoid => ?_⟩
    have hPrev : P_new.reverse.IsPath := hP.reverse
    have havoid' : ∀ z ∈ P_new.reverse.support, z ≠ y₂ → z ≠ y₁ → z ∉ p.support := by
      intro z hz hz2 hz1
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
      exact havoid z hz hz1 hz2
    obtain ⟨hp', hlen, hverts, hedgeSet, hsupp, hedges⟩ :=
      replace_subpath_of_append hp_eq hp hy₁₂.symm hPrev havoid'
    refine ⟨A.append (P_new.reverse.append B), hp', ?_, ?_, ?_, ?_, ?_⟩
    · simpa [I] using hlen
    · simpa using hverts
    · simpa using hedgeSet
    · intro z hz
      rcases hsupp z hz with hzp | ⟨hzP, hz2, hz1⟩
      · exact Or.inl hzp
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hzP
        exact Or.inr ⟨hzP, hz1, hz2⟩
    · intro e' he'
      rcases hedges e' he' with he'p | he'P
      · exact Or.inl he'p
      · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he'P
        exact Or.inr he'P

end WalkSurgery

namespace SubdivisionWitness

section EdgeReplacement

variable {W F V : Type*} {M : Graph W F} {G : SimpleGraph V} {Q : G.Subgraph}

/-- When the ambient graph has finite vertex set, every `SubdivisionWitness M G Q` forces `E(M)`
to be finite because distinct edges of `M` carry nonempty edge-disjoint edge sets. -/
lemma finite_edgeSet [Finite V] (w : SubdivisionWitness M G Q) : E(M).Finite := by
  classical
  let pick : E(M) → Sym2 V := fun e =>
    ((w.edgeWalk e.1 e.2).edges).head
      (SimpleGraph.Walk.edges_eq_nil.not.mpr (w.edgeWalk_not_nil e.2))
  have hinj : Function.Injective pick := by
    intro e₁ e₂ heq
    by_contra hne
    have h1 : pick e₁ ∈ (w.edgeWalk e₁.1 e₁.2).toSubgraph.edgeSet := by
      rw [SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.mem_edgeSet]
      exact List.head_mem _
    have h2 : pick e₂ ∈ (w.edgeWalk e₂.1 e₂.2).toSubgraph.edgeSet := by
      rw [SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.mem_edgeSet]
      exact List.head_mem _
    have hdisj := w.edgeWalk_edge_disjoint e₁.1 e₁.2 e₂.1 e₂.2 (fun h => hne (Subtype.ext h))
    exact Set.disjoint_left.mp hdisj h1 (heq ▸ h2)
  have : Finite E(M) := Finite.of_injective pick hinj
  exact Set.toFinite E(M)

/-- Replacing the subdivided walk `w.edgeWalk e he` by a strictly longer walk `p_new` of the same
type (path for non-loop `e`, cycle for loop `e`) whose new vertices and new edges avoid `Q.verts`
produces a new `M`-subdivision `Q'` with strictly more edges than `Q`. -/
theorem replace_edgeWalk (hE : E(M).Finite) (w : SubdivisionWitness M G Q)
    {e : F} (he : e ∈ E(M))
    (p_new : G.Walk (w.branch (w.ep e).1) (w.branch (w.ep e).2))
    (hp_valid : ((w.ep e).1 ≠ (w.ep e).2 → p_new.IsPath) ∧
      (∀ h : (w.ep e).1 = (w.ep e).2, (p_new.copy rfl (congrArg w.branch h.symm)).IsCycle))
    (hp_verts : ∀ z ∈ p_new.support, z ∈ Q.verts → z ∈ (w.edgeWalk e he).support)
    (hp_edges : ∀ e' ∈ p_new.edges, e' ∈ (w.edgeWalk e he).edges ∨ ∃ z ∈ e', z ∉ Q.verts)
    (hp_len : (w.edgeWalk e he).length < p_new.length) :
    ∃ Q' : G.Subgraph, IsSubdivision M G Q' ∧ Q.edgeSet.ncard < Q'.edgeSet.ncard := by
  classical
  let newWalk : ∀ f : F, f ∈ E(M) → G.Walk (w.branch (w.ep f).1) (w.branch (w.ep f).2) :=
    fun f hf =>
      if hfe : f = e then
        p_new.copy (congrArg (fun x => w.branch (w.ep x).1) hfe.symm)
          (congrArg (fun x => w.branch (w.ep x).2) hfe.symm)
      else
        w.edgeWalk f hf
  let Q' : G.Subgraph :=
    (⨆ v : V(M), G.singletonSubgraph (w.branch v.1)) ⊔
      ⨆ f : E(M), (newWalk f.1 f.2).toSubgraph
  have hnew_e : newWalk e he = p_new := by
    simp [newWalk]
  have hnew_ne : ∀ {f : F} (hf : f ∈ E(M)), f ≠ e → newWalk f hf = w.edgeWalk f hf := by
    intro f hf hne
    simp [newWalk, hne]
  let w' : SubdivisionWitness M G Q' :=
    { branch := w.branch
      branch_inj := w.branch_inj
      branch_mem := fun x hx => by
        simp only [Q', Subgraph.verts_sup, Subgraph.verts_iSup, singletonSubgraph_verts,
          Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff]
        left
        exact ⟨⟨x, hx⟩, rfl⟩
      ep := w.ep
      ep_isLink := w.ep_isLink
      edgeWalk := newWalk
      edgeWalk_isPath_or_isCycle := fun f hf => by
        by_cases hfe : f = e
        · subst f
          simpa [hnew_e] using hp_valid
        · simpa [hnew_ne hf hfe] using w.edgeWalk_isPath_or_isCycle f hf
      edgeWalk_branch := fun f hf x hx hz => by
        by_cases hfe : f = e
        · subst f
          rw [hnew_e] at hz
          exact w.edgeWalk_branch e he x hx (hp_verts _ hz (w.branch_mem x hx))
        · rw [hnew_ne hf hfe] at hz
          exact w.edgeWalk_branch f hf x hx hz
      edgeWalk_internal_disjoint := fun f₁ hf₁ f₂ hf₂ hne z hz₁ hz₂ => by
        by_cases hf₁e : f₁ = e
        · subst f₁
          have hf₂e : f₂ ≠ e := hne.symm
          rw [hnew_e] at hz₁
          rw [hnew_ne hf₂ hf₂e] at hz₂
          have hzQ : z ∈ Q.verts := w.edgeWalk_support_subset hf₂ hz₂
          exact w.edgeWalk_internal_disjoint e he f₂ hf₂ hne z (hp_verts z hz₁ hzQ) hz₂
        · by_cases hf₂e : f₂ = e
          · subst f₂
            rw [hnew_ne hf₁ hf₁e] at hz₁
            rw [hnew_e] at hz₂
            have hzQ : z ∈ Q.verts := w.edgeWalk_support_subset hf₁ hz₁
            exact w.edgeWalk_internal_disjoint f₁ hf₁ e he hne z hz₁ (hp_verts z hz₂ hzQ)
          · rw [hnew_ne hf₁ hf₁e] at hz₁
            rw [hnew_ne hf₂ hf₂e] at hz₂
            exact w.edgeWalk_internal_disjoint f₁ hf₁ f₂ hf₂ hne z hz₁ hz₂
      edgeWalk_edge_disjoint := fun f₁ hf₁ f₂ hf₂ hne => by
        rw [Set.disjoint_left]
        intro e' he₁ he₂
        simp only [SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.mem_edgeSet] at he₁ he₂
        by_cases hf₁e : f₁ = e
        · subst f₁
          have hf₂e : f₂ ≠ e := hne.symm
          rw [hnew_e] at he₁
          rw [hnew_ne hf₂ hf₂e] at he₂
          rcases hp_edges e' he₁ with he_old | ⟨z, hz_mem, hzQ⟩
          · have hd := w.edgeWalk_edge_disjoint e he f₂ hf₂ hne
            rw [Set.disjoint_left] at hd
            exact hd (by simpa using he_old) (by simpa using he₂)
          · exact hzQ (w.edgeWalk_support_subset hf₂
              (SimpleGraph.Walk.mem_support_of_mem_edges he₂ hz_mem))
        · by_cases hf₂e : f₂ = e
          · subst f₂
            rw [hnew_ne hf₁ hf₁e] at he₁
            rw [hnew_e] at he₂
            rcases hp_edges e' he₂ with he_old | ⟨z, hz_mem, hzQ⟩
            · have hd := w.edgeWalk_edge_disjoint f₁ hf₁ e he hne
              rw [Set.disjoint_left] at hd
              exact hd (by simpa using he₁) (by simpa using he_old)
            · exact hzQ (w.edgeWalk_support_subset hf₁
                (SimpleGraph.Walk.mem_support_of_mem_edges he₁ hz_mem))
          · rw [hnew_ne hf₁ hf₁e] at he₁
            rw [hnew_ne hf₂ hf₂e] at he₂
            have hd := w.edgeWalk_edge_disjoint f₁ hf₁ f₂ hf₂ hne
            rw [Set.disjoint_left] at hd
            exact hd (by simpa using he₁) (by simpa using he₂)
      subgraph_eq := rfl }
  refine ⟨Q', ⟨w'⟩, ?_⟩
  rw [w.edgeSet_ncard_eq hE, w'.edgeSet_ncard_eq hE]
  refine Finset.sum_lt_sum ?_ ?_
  · intro f _
    by_cases hfe : f.1 = e
    · have hlen_eq : (w'.edgeWalk f.1 (hE.mem_toFinset.mp f.2)).length = p_new.length := by
        dsimp [w', newWalk]
        simp [hfe]
      have hlen_old : (w.edgeWalk f.1 (hE.mem_toFinset.mp f.2)).length =
          (w.edgeWalk e he).length := by
        cases f with
        | mk f₁ hf₁ =>
          dsimp at hfe ⊢
          subst f₁
          rfl
      omega
    · have hlen_eq : (w'.edgeWalk f.1 (hE.mem_toFinset.mp f.2)).length =
          (w.edgeWalk f.1 (hE.mem_toFinset.mp f.2)).length := by
        dsimp [w', newWalk]
        simp [hfe]
      omega
  · refine ⟨⟨e, hE.mem_toFinset.mpr he⟩, Finset.mem_attach _ _, ?_⟩
    have hlen_eq : (w'.edgeWalk e (hE.mem_toFinset.mp (hE.mem_toFinset.mpr he))).length =
        p_new.length := by
      dsimp [w', newWalk]
      simp
    rw [hlen_eq]
    exact hp_len

private theorem replace_edgeWalk_of_path_subpath [Finite V] (w : SubdivisionWitness M G Q)
    {e : F} (he : e ∈ E(M)) {y₁ y₂ : V} (hy₁₂ : y₁ ≠ y₂)
    (hp : (w.edgeWalk e he).IsPath)
    {A : G.Walk (w.branch (w.ep e).1) y₁} {I : G.Walk y₁ y₂}
    {B : G.Walk y₂ (w.branch (w.ep e).2)}
    (hp_eq : w.edgeWalk e he = A.append (I.append B))
    {P_new : G.Walk y₁ y₂} (hP : P_new.IsPath)
    (havoid : ∀ z ∈ P_new.support, z ≠ y₁ → z ≠ y₂ → z ∉ Q.verts)
    (hlt : I.length < P_new.length) :
    ∃ Q' : G.Subgraph, IsSubdivision M G Q' ∧ Q.edgeSet.ncard < Q'.edgeSet.ncard := by
  have hI_len : 1 ≤ I.length :=
    SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne hy₁₂)
  have hP_len : 2 ≤ P_new.length := by omega
  have havoid_p : ∀ z ∈ P_new.support, z ≠ y₁ → z ≠ y₂ → z ∉ (w.edgeWalk e he).support :=
    fun z hz h1 h2 hmem => havoid z hz h1 h2 (w.edgeWalk_support_subset he hmem)
  obtain ⟨hp'_path, hp'_len, _, _, hp'_supp, hp'_edges⟩ :=
    replace_subpath_of_append hp_eq hp hy₁₂ hP havoid_p
  refine w.replace_edgeWalk w.finite_edgeSet he (A.append (P_new.append B))
    ⟨fun _ => hp'_path, fun h => by
      exfalso
      have hnil : (w.edgeWalk e he).Nil := by
        have hp_copy : ((w.edgeWalk e he).copy rfl (congrArg w.branch h.symm)).IsPath :=
          (SimpleGraph.Walk.isPath_copy _ _ _).mpr hp
        have hnil_copy := SimpleGraph.Walk.isPath_iff_nil.mp hp_copy
        rw [← SimpleGraph.Walk.length_eq_zero_iff, SimpleGraph.Walk.length_copy] at hnil_copy
        exact SimpleGraph.Walk.length_eq_zero_iff.mp hnil_copy
      exact w.edgeWalk_not_nil he hnil⟩ ?_ ?_ (by omega)
  · intro z hz hzQ
    rcases hp'_supp z hz with hmem | ⟨hzP, h1, h2⟩
    · exact hmem
    · exact (havoid z hzP h1 h2 hzQ).elim
  · intro e' he'
    rcases hp'_edges e' he' with he_old | he_new
    · exact Or.inl he_old
    · exact Or.inr (isPath_edge_has_internal_vert hP hP_len Q.verts havoid he_new)

private theorem replace_edgeWalk_of_cycle_two_paths [Finite V] (w : SubdivisionWitness M G Q)
    {e : F} (he : e ∈ E(M)) (heq : (w.ep e).1 = (w.ep e).2)
    {y₁ y₂ : V} (hy₁₂ : y₁ ≠ y₂)
    {I rest : G.Walk y₁ y₂} (hI_len : 1 ≤ I.length) (hrest : rest.IsPath)
    (hsum : I.length + rest.length = (w.edgeWalk e he).length)
    (hrest_sub : rest.toSubgraph ≤ (w.edgeWalk e he).toSubgraph)
    (hq : w.branch (w.ep e).1 ∈ rest.support)
    {P_new : G.Walk y₁ y₂} (hP : P_new.IsPath)
    (havoid : ∀ z ∈ P_new.support, z ≠ y₁ → z ≠ y₂ → z ∉ Q.verts)
    (hlt : I.length < P_new.length) :
    ∃ Q' : G.Subgraph, IsSubdivision M G Q' ∧ Q.edgeSet.ncard < Q'.edgeSet.ncard := by
  classical
  let q := w.branch (w.ep e).1
  have hP_len : 2 ≤ P_new.length := by omega
  have hdisj : P_new.InternallyDisjoint rest := by
    rw [SimpleGraph.Walk.internallyDisjoint_def]
    intro z hzP hzrest
    by_contra hne
    push Not at hne
    have hz_supp : z ∈ (w.edgeWalk e he).support :=
      (w.edgeWalk e he).mem_verts_toSubgraph.mp
        (hrest_sub.1 (rest.mem_verts_toSubgraph.mpr hzrest))
    exact havoid z hzP hne.1 hne.2 (w.edgeWalk_support_subset he hz_supp)
  have hne : P_new ≠ rest := by
    intro heq_w
    by_cases hlen : rest.length < 2
    · have := congrArg SimpleGraph.Walk.length heq_w
      omega
    · have hlen2 : 2 ≤ rest.length := by omega
      let z := rest.getVert 1
      have hz_rest : z ∈ rest.support := rest.getVert_mem_support 1
      have hz1 : z ≠ y₁ := by
        intro h
        rw [hrest.getVert_eq_start_iff (by omega)] at h
        omega
      have hz2 : z ≠ y₂ := by
        intro h
        rw [hrest.getVert_eq_end_iff (by omega)] at h
        omega
      have hz_Q : z ∈ Q.verts :=
        w.edgeWalk_support_subset he
          ((w.edgeWalk e he).mem_verts_toSubgraph.mp
            (hrest_sub.1 (rest.mem_verts_toSubgraph.mpr hz_rest)))
      exact havoid z (heq_w ▸ hz_rest) hz1 hz2 hz_Q
  let c₀ : G.Walk y₁ y₁ := P_new.append rest.reverse
  have hc₀ : c₀.IsCycle := hdisj.isCycle_append_reverse hP hrest hne
  have hq₀ : q ∈ c₀.support :=
    (SimpleGraph.Walk.mem_support_append_iff P_new rest.reverse).mpr
      (Or.inr (by simpa [SimpleGraph.Walk.support_reverse] using hq))
  let c_new : G.Walk q q := c₀.rotate q hq₀
  have hc_new : c_new.IsCycle := hc₀.rotate hq₀
  let p_new : G.Walk (w.branch (w.ep e).1) (w.branch (w.ep e).2) :=
    c_new.copy rfl (congrArg w.branch heq)
  refine w.replace_edgeWalk w.finite_edgeSet he p_new ?_ ?_ ?_ ?_
  · refine ⟨fun h => (h heq).elim, fun h => ?_⟩
    simpa [p_new] using hc_new
  · intro z hz hzQ
    have hzc : z ∈ c_new.support := by simpa [p_new] using hz
    rw [c₀.mem_support_rotate_iff q hq₀] at hzc
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hzc
    rcases hzc with hzP | hzrest
    · by_cases hz1 : z = y₁
      · subst hz1
        exact (w.edgeWalk e he).mem_verts_toSubgraph.mp
          (hrest_sub.1 (rest.mem_verts_toSubgraph.mpr rest.start_mem_support))
      · by_cases hz2 : z = y₂
        · subst hz2
          exact (w.edgeWalk e he).mem_verts_toSubgraph.mp
            (hrest_sub.1 (rest.mem_verts_toSubgraph.mpr rest.end_mem_support))
        · exact (havoid z hzP hz1 hz2 hzQ).elim
    · exact (w.edgeWalk e he).mem_verts_toSubgraph.mp
        (hrest_sub.1 (rest.mem_verts_toSubgraph.mpr hzrest))
  · intro e' he'
    have he'_c : e' ∈ c_new.edges := by simpa [p_new] using he'
    have he'_c₀ : e' ∈ c₀.edges := (c₀.rotate_edges q hq₀).mem_iff.mp he'_c
    rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      List.mem_append, List.mem_reverse] at he'_c₀
    rcases he'_c₀ with he'P | he'rest
    · exact Or.inr (isPath_edge_has_internal_vert hP hP_len Q.verts havoid he'P)
    · left
      rw [← SimpleGraph.Walk.mem_edgeSet, ← SimpleGraph.Walk.edgeSet_toSubgraph]
      exact Subgraph.edgeSet_mono hrest_sub
        (by simpa [SimpleGraph.Walk.edgeSet_toSubgraph] using he'rest)
  · have hlen_new : p_new.length = P_new.length + rest.length := by
      dsimp [p_new, c_new, c₀]
      rw [SimpleGraph.Walk.length_copy, c₀.length_rotate q hq₀,
        SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega

private theorem replace_edgeWalk_of_cycle_subpath [Finite V] (w : SubdivisionWitness M G Q)
    {e : F} (he : e ∈ E(M)) (heq : (w.ep e).1 = (w.ep e).2)
    {y₁ y₂ : V} (hy₁₂ : y₁ ≠ y₂)
    {c : G.Walk (w.branch (w.ep e).1) (w.branch (w.ep e).1)}
    (hc_def : c = (w.edgeWalk e he).copy rfl (congrArg w.branch heq.symm))
    (hc : c.IsCycle)
    {A : G.Walk (w.branch (w.ep e).1) y₁} {I : G.Walk y₁ y₂}
    {B : G.Walk y₂ (w.branch (w.ep e).1)}
    (hc_eq : c = A.append (I.append B))
    {P_new : G.Walk y₁ y₂} (hP : P_new.IsPath)
    (havoid : ∀ z ∈ P_new.support, z ≠ y₁ → z ≠ y₂ → z ∉ Q.verts)
    (hlt : I.length < P_new.length) :
    ∃ Q' : G.Subgraph, IsSubdivision M G Q' ∧ Q.edgeSet.ncard < Q'.edgeSet.ncard := by
  have hI_len : 1 ≤ I.length :=
    SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne hy₁₂)
  have hP_len : 2 ≤ P_new.length := by omega
  have hc_len_3 : 3 ≤ c.length := hc.three_le_length
  have h3 : 3 ≤ A.length + P_new.length + B.length := by
    have hclen : c.length = A.length + I.length + B.length := by
      rw [hc_eq]
      simp [SimpleGraph.Walk.length_append, add_assoc]
    omega
  have hcsupp : c.support = (w.edgeWalk e he).support := by
    rw [hc_def, SimpleGraph.Walk.support_copy]
  have hcedges : c.edges = (w.edgeWalk e he).edges := by
    rw [hc_def, SimpleGraph.Walk.edges_copy]
  have havoid_c : ∀ z ∈ P_new.support, z ≠ y₁ → z ≠ y₂ → z ∉ c.support := by
    intro z hz h1 h2 hmem
    rw [hcsupp] at hmem
    exact havoid z hz h1 h2 (w.edgeWalk_support_subset he hmem)
  obtain ⟨hc'_cycle, hc'_len, _, _, hc'_supp, hc'_edges⟩ :=
    replace_subcycle_of_append hc_eq hc hy₁₂ hP havoid_c h3
  let p_new : G.Walk (w.branch (w.ep e).1) (w.branch (w.ep e).2) :=
    (A.append (P_new.append B)).copy rfl (congrArg w.branch heq)
  refine w.replace_edgeWalk w.finite_edgeSet he p_new ?_ ?_ ?_ ?_
  · refine ⟨fun h => (h heq).elim, fun h => ?_⟩
    simpa [p_new] using hc'_cycle
  · intro z hz hzQ
    have hzc : z ∈ (A.append (P_new.append B)).support := by simpa [p_new] using hz
    rcases hc'_supp z hzc with hmem | ⟨hzP, h1, h2⟩
    · rwa [← hcsupp]
    · exact (havoid z hzP h1 h2 hzQ).elim
  · intro e' he'
    have he'_c : e' ∈ (A.append (P_new.append B)).edges := by simpa [p_new] using he'
    rcases hc'_edges e' he'_c with he_old | he_new
    · exact Or.inl (hcedges ▸ he_old)
    · exact Or.inr (isPath_edge_has_internal_vert hP hP_len Q.verts havoid he_new)
  · have hclen_w : c.length = (w.edgeWalk e he).length := by
      rw [hc_def, SimpleGraph.Walk.length_copy]
    have hplen : p_new.length = (A.append (P_new.append B)).length := by
      dsimp [p_new]
      rw [SimpleGraph.Walk.length_copy]
    omega

/-- Given any two distinct vertices `y₁, y₂` on the walk `w.edgeWalk e he` of a subdivision
witness, there exists a path `I : G.Walk y₁ y₂` in `(w.edgeWalk e he).toSubgraph` of length at
least `1` such that replacing `I` by any longer simple path `P_new : G.Walk y₁ y₂` whose internal
vertices avoid `Q.verts` produces an `M`-subdivision `Q'` with strictly more edges than `Q`. -/
theorem exists_replaceable_subpath [Finite V] (w : SubdivisionWitness M G Q)
    {e : F} (he : e ∈ E(M)) {y₁ y₂ : V}
    (hy₁ : y₁ ∈ (w.edgeWalk e he).support) (hy₂ : y₂ ∈ (w.edgeWalk e he).support)
    (hy₁₂ : y₁ ≠ y₂) :
    ∃ I : G.Walk y₁ y₂,
      I.IsPath ∧
      1 ≤ I.length ∧
      I.toSubgraph ≤ (w.edgeWalk e he).toSubgraph ∧
      ∀ P_new : G.Walk y₁ y₂,
        P_new.IsPath →
        (∀ z ∈ P_new.support, z ≠ y₁ → z ≠ y₂ → z ∉ Q.verts) →
        I.length < P_new.length →
        ∃ Q' : G.Subgraph, IsSubdivision M G Q' ∧ Q.edgeSet.ncard < Q'.edgeSet.ncard := by
  classical
  by_cases heq : (w.ep e).1 = (w.ep e).2
  · let c := (w.edgeWalk e he).copy rfl (congrArg w.branch heq.symm)
    have hc : c.IsCycle := (w.edgeWalk_isPath_or_isCycle e he).2 heq
    have hc_sub : c.toSubgraph = (w.edgeWalk e he).toSubgraph :=
      walk_toSubgraph_copy (w.edgeWalk e he) rfl (congrArg w.branch heq.symm)
    have hy₁' : y₁ ∈ c.support := by simpa [c] using hy₁
    have hy₂' : y₂ ∈ c.support := by simpa [c] using hy₂
    obtain ⟨a, b, ha, hb, _, ha1, hb1, hsum, hsub, _, hverts⟩ :=
      IsCycle.exists_two_paths hc hy₁' hy₂' hy₁₂
    have ha_sub : a.toSubgraph ≤ (w.edgeWalk e he).toSubgraph := by
      rw [← hc_sub, ← hsub]
      exact le_sup_left
    have hb_sub : b.toSubgraph ≤ (w.edgeWalk e he).toSubgraph := by
      rw [← hc_sub, ← hsub]
      exact le_sup_right
    have hsum' : a.length + b.length = (w.edgeWalk e he).length := by
      simpa [c] using hsum
    by_cases hqb : w.branch (w.ep e).1 ∈ b.support
    · refine ⟨a, ha, ha1, ha_sub, fun P_new hP havoid hlt => ?_⟩
      exact w.replace_edgeWalk_of_cycle_two_paths he heq hy₁₂ ha1 hb hsum' hb_sub hqb
        hP havoid hlt
    · have hqa : w.branch (w.ep e).1 ∈ a.support := by
        have hqc : w.branch (w.ep e).1 ∈ c.toSubgraph.verts :=
          SimpleGraph.Walk.start_mem_verts_toSubgraph c
        rw [← hverts, Set.mem_union, SimpleGraph.Walk.mem_verts_toSubgraph,
          SimpleGraph.Walk.mem_verts_toSubgraph] at hqc
        exact hqc.resolve_right hqb
      refine ⟨b, hb, hb1, hb_sub, fun P_new hP havoid hlt => ?_⟩
      rw [add_comm] at hsum'
      exact w.replace_edgeWalk_of_cycle_two_paths he heq hy₁₂ hb1 ha hsum' ha_sub hqa
        hP havoid hlt
  · have hp : (w.edgeWalk e he).IsPath := (w.edgeWalk_isPath_or_isCycle e he).1 heq
    rcases le_total ((w.edgeWalk e he).support.idxOf y₁)
        ((w.edgeWalk e he).support.idxOf y₂) with hle | hle
    · obtain ⟨A, I, B, hp_eq⟩ := exists_append_of_idx_le (w.edgeWalk e he) hy₁ hy₂ hle
      have hI_path : I.IsPath := ((hp_eq ▸ hp).of_append_right).of_append_left
      have hI_len : 1 ≤ I.length :=
        SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne hy₁₂)
      have hI_sub : I.toSubgraph ≤ (w.edgeWalk e he).toSubgraph := by
        rw [hp_eq, SimpleGraph.Walk.toSubgraph_append, SimpleGraph.Walk.toSubgraph_append]
        exact le_trans le_sup_left le_sup_right
      refine ⟨I, hI_path, hI_len, hI_sub, fun P_new hP havoid hlt => ?_⟩
      exact w.replace_edgeWalk_of_path_subpath he hy₁₂ hp hp_eq hP havoid hlt
    · obtain ⟨A, I', B, hp_eq⟩ := exists_append_of_idx_le (w.edgeWalk e he) hy₂ hy₁ hle
      have hI'_path : I'.IsPath := ((hp_eq ▸ hp).of_append_right).of_append_left
      let I : G.Walk y₁ y₂ := I'.reverse
      have hI_path : I.IsPath := hI'_path.reverse
      have hI_len : 1 ≤ I.length :=
        SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne hy₁₂)
      have hI_sub : I.toSubgraph ≤ (w.edgeWalk e he).toSubgraph := by
        dsimp [I]
        rw [SimpleGraph.Walk.toSubgraph_reverse, hp_eq,
          SimpleGraph.Walk.toSubgraph_append, SimpleGraph.Walk.toSubgraph_append]
        exact le_trans le_sup_left le_sup_right
      refine ⟨I, hI_path, hI_len, hI_sub, fun P_new hP havoid hlt => ?_⟩
      have havoid' : ∀ z ∈ P_new.reverse.support, z ≠ y₂ → z ≠ y₁ → z ∉ Q.verts := by
        intro z hz hz2 hz1
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
        exact havoid z hz hz1 hz2
      have hlt' : I'.length < P_new.reverse.length := by
        simpa [I] using hlt
      exact w.replace_edgeWalk_of_path_subpath he hy₁₂.symm hp hp_eq hP.reverse havoid' hlt'

/-- Replacing a single edge `s(u, v)` of `w.edgeWalk e he` by any simple `u`–`v` path `P_new` of
length at least `2` whose internal vertices avoid `Q.verts` produces an `M`-subdivision `Q'` with
strictly more edges than `Q`. -/
theorem exists_replaceable_edge [Finite V] (w : SubdivisionWitness M G Q)
    {e : F} (he : e ∈ E(M)) {u v : V}
    (huv : s(u, v) ∈ (w.edgeWalk e he).toSubgraph.edgeSet)
    {P_new : G.Walk u v} (hP : P_new.IsPath)
    (havoid : ∀ z ∈ P_new.support, z ≠ u → z ≠ v → z ∉ Q.verts)
    (hlen : 2 ≤ P_new.length) :
    ∃ Q' : G.Subgraph, IsSubdivision M G Q' ∧ Q.edgeSet.ncard < Q'.edgeSet.ncard := by
  have hedge : s(u, v) ∈ (w.edgeWalk e he).edges := by
    simpa [SimpleGraph.Walk.edgeSet_toSubgraph] using huv
  have hadj : G.Adj u v := (w.edgeWalk e he).adj_of_mem_edges hedge
  have huv_ne : u ≠ v := hadj.ne
  by_cases heq : (w.ep e).1 = (w.ep e).2
  · let c := (w.edgeWalk e he).copy rfl (congrArg w.branch heq.symm)
    have hc : c.IsCycle := (w.edgeWalk_isPath_or_isCycle e he).2 heq
    have hc_sub : c.toSubgraph = (w.edgeWalk e he).toSubgraph :=
      walk_toSubgraph_copy (w.edgeWalk e he) rfl (congrArg w.branch heq.symm)
    have hu : u ∈ c.support := by
      simpa [c] using (w.edgeWalk e he).fst_mem_support_of_mem_edges hedge
    have hv : v ∈ c.support := by
      simpa [c] using (w.edgeWalk e he).snd_mem_support_of_mem_edges hedge
    obtain ⟨a, b, ha, hb, _, _, _, hsum, hsub, _, hverts⟩ :=
      IsCycle.exists_two_paths hc hu hv huv_ne
    have ha_sub : a.toSubgraph ≤ (w.edgeWalk e he).toSubgraph := by
      rw [← hc_sub, ← hsub]; exact le_sup_left
    have hb_sub : b.toSubgraph ≤ (w.edgeWalk e he).toSubgraph := by
      rw [← hc_sub, ← hsub]; exact le_sup_right
    have hsum' : a.length + b.length = (w.edgeWalk e he).length := by
      simpa [c] using hsum
    have huv_c : s(u, v) ∈ c.toSubgraph.edgeSet := by
      simpa [hc_sub] using huv
    rw [← hsub, Subgraph.edgeSet_sup, Set.mem_union] at huv_c
    rcases huv_c with ha_mem | hb_mem
    · rw [SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.mem_edgeSet] at ha_mem
      have ha_len1 : a.length = 1 := ha.length_eq_one_of_mem_edges ha_mem
      have hqb : w.branch (w.ep e).1 ∈ b.support := by
        by_contra hqb
        have hqa : w.branch (w.ep e).1 ∈ a.support := by
          have hqc : w.branch (w.ep e).1 ∈ c.toSubgraph.verts :=
            SimpleGraph.Walk.start_mem_verts_toSubgraph c
          rw [← hverts, Set.mem_union, SimpleGraph.Walk.mem_verts_toSubgraph,
            SimpleGraph.Walk.mem_verts_toSubgraph] at hqc
          exact hqc.resolve_right hqb
        obtain ⟨m, hm_eq, hm_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hqa
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl
        · simp only [SimpleGraph.Walk.getVert_zero] at hm_eq
          exact hqb (hm_eq ▸ b.start_mem_support)
        · have hme : a.getVert 1 = v := ha_len1 ▸ a.getVert_length
          exact hqb (by rw [← hm_eq, hme]; exact b.end_mem_support)
      exact w.replace_edgeWalk_of_cycle_two_paths he heq huv_ne (by omega : 1 ≤ a.length) hb
        hsum' hb_sub hqb hP havoid (by omega : a.length < P_new.length)
    · rw [SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.mem_edgeSet] at hb_mem
      have hb_len1 : b.length = 1 := hb.length_eq_one_of_mem_edges hb_mem
      have hqa : w.branch (w.ep e).1 ∈ a.support := by
        by_contra hqa
        have hqb : w.branch (w.ep e).1 ∈ b.support := by
          have hqc : w.branch (w.ep e).1 ∈ c.toSubgraph.verts :=
            SimpleGraph.Walk.start_mem_verts_toSubgraph c
          rw [← hverts, Set.mem_union, SimpleGraph.Walk.mem_verts_toSubgraph,
            SimpleGraph.Walk.mem_verts_toSubgraph] at hqc
          exact hqc.resolve_left hqa
        obtain ⟨m, hm_eq, hm_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hqb
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl
        · simp only [SimpleGraph.Walk.getVert_zero] at hm_eq
          exact hqa (hm_eq ▸ a.start_mem_support)
        · have hme : b.getVert 1 = v := hb_len1 ▸ b.getVert_length
          exact hqa (by rw [← hm_eq, hme]; exact a.end_mem_support)
      rw [add_comm] at hsum'
      exact w.replace_edgeWalk_of_cycle_two_paths he heq huv_ne (by omega : 1 ≤ b.length) ha
        hsum' ha_sub hqa hP havoid (by omega : b.length < P_new.length)
  · have hp : (w.edgeWalk e he).IsPath := (w.edgeWalk_isPath_or_isCycle e he).1 heq
    rcases (SimpleGraph.Walk.isSubwalk_toWalk_iff_mem_edges hadj).mpr hedge with hsub | hsub
    · obtain ⟨A, B, hp_eq⟩ := hsub
      rw [← SimpleGraph.Walk.append_assoc] at hp_eq
      exact w.replace_edgeWalk_of_path_subpath he huv_ne hp hp_eq hP havoid
        (by simp; omega)
    · obtain ⟨A, B, hp_eq⟩ := hsub
      rw [← SimpleGraph.Walk.append_assoc] at hp_eq
      have havoid' : ∀ z ∈ P_new.reverse.support, z ≠ v → z ≠ u → z ∉ Q.verts := by
        intro z hz hzv hzu
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
        exact havoid z hz hzu hzv
      exact w.replace_edgeWalk_of_path_subpath he huv_ne.symm hp hp_eq hP.reverse havoid'
        (by simp; omega)

end EdgeReplacement

section InnerSubpaths

variable {W F V : Type*} {M : Graph W F} {G : SimpleGraph V} {Q : G.Subgraph}

private lemma exists_inner_subpaths_aux {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {u₀ v₀ : V} (w₀ : G.Walk u₀ v₀) (Z : Finset V) (hZ : ∀ z ∈ Z, z ∈ w₀.support)
    (bound : ℕ) (hbound : bound ≤ w₀.length)
    (hmem_le : ∀ z ∈ Z, w₀.support.idxOf z ≤ bound)
    (hinj : Set.InjOn w₀.getVert {m : ℕ | m ≤ bound})
    (hsub_path : ∀ (i₀ i₁ : ℕ) (hi₀₁ : i₀ < i₁) (_ : i₁ ≤ bound),
      (((w₀.drop i₀).take (i₁ - i₀)).copy rfl
        (by rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le hi₀₁.le])).IsPath) :
    ∃ (a b : Fin (Z.card - 1) → V) (I : ∀ r : Fin (Z.card - 1), G.Walk (a r) (b r)),
      (∀ r : Fin (Z.card - 1),
        a r ∈ Z ∧ b r ∈ Z ∧ a r ≠ b r ∧
        (I r).IsPath ∧ 1 ≤ (I r).length ∧
        (I r).toSubgraph ≤ w₀.toSubgraph ∧
        (∃ (A : G.Walk u₀ (a r)) (B : G.Walk (b r) v₀),
          w₀ = A.append ((I r).append B)) ∧
        (∀ z ∈ (I r).support, z ≠ a r → z ≠ b r →
          ∃ t : ℕ, 0 < t ∧ t < w₀.length ∧ w₀.getVert t = z) ∧
        {z : V | z ∈ (I r).support ∧ z ≠ a r ∧ z ≠ b r}.ncard = (I r).length - 1) ∧
      Pairwise (fun r₁ r₂ : Fin (Z.card - 1) =>
        Disjoint {z : V | z ∈ (I r₁).support ∧ z ≠ a r₁ ∧ z ≠ b r₁}
          {z : V | z ∈ (I r₂).support ∧ z ≠ a r₂ ∧ z ≠ b r₂}) := by
  let idxSet : Finset ℕ := Z.image w₀.support.idxOf
  have hcard : idxSet.card = Z.card := by
    refine Finset.card_image_of_injOn ?_
    intro z₁ hz₁ z₂ hz₂ heq
    dsimp at heq
    have hz₁_supp : z₁ ∈ w₀.support := hZ z₁ hz₁
    have hz₂_supp : z₂ ∈ w₀.support := hZ z₂ hz₂
    have hg₁ := w₀.getVert_support_idxOf hz₁_supp
    have hg₂ := w₀.getVert_support_idxOf hz₂_supp
    rw [← hg₁, ← hg₂, heq]
  let idx : Fin Z.card → ℕ := idxSet.orderEmbOfFin hcard
  have hidx_mem : ∀ i : Fin Z.card, idx i ∈ idxSet := fun i =>
    idxSet.orderEmbOfFin_mem hcard i
  have hidx_le : ∀ i : Fin Z.card, idx i ≤ bound := fun i => by
    obtain ⟨z, hzZ, hzeq⟩ := Finset.mem_image.mp (hidx_mem i)
    exact hzeq ▸ hmem_le z hzZ
  have hidx_vert_mem : ∀ i : Fin Z.card, w₀.getVert (idx i) ∈ Z := fun i => by
    obtain ⟨z, hzZ, hzeq⟩ := Finset.mem_image.mp (hidx_mem i)
    rw [← hzeq, w₀.getVert_support_idxOf (hZ z hzZ)]
    exact hzZ
  let idxL (r : Fin (Z.card - 1)) : ℕ := idx ⟨r.1, by omega⟩
  let idxR (r : Fin (Z.card - 1)) : ℕ := idx ⟨r.1 + 1, by omega⟩
  have hidx_lt : ∀ r : Fin (Z.card - 1), idxL r < idxR r := fun r =>
    (idxSet.orderEmbOfFin hcard).strictMono (by simp [Fin.lt_def])
  have hidxR_le : ∀ r : Fin (Z.card - 1), idxR r ≤ bound := fun r =>
    hidx_le ⟨r.1 + 1, by omega⟩
  let a : Fin (Z.card - 1) → V := fun r => w₀.getVert (idxL r)
  let b : Fin (Z.card - 1) → V := fun r => w₀.getVert (idxR r)
  let I : ∀ r : Fin (Z.card - 1), G.Walk (a r) (b r) := fun r =>
    (((w₀.drop (idxL r)).take (idxR r - idxL r)).copy rfl
      (by rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le (hidx_lt r).le]))
  have hI_path : ∀ r : Fin (Z.card - 1), (I r).IsPath := fun r =>
    hsub_path (idxL r) (idxR r) (hidx_lt r) (hidxR_le r)
  have hI_len : ∀ r : Fin (Z.card - 1), (I r).length = idxR r - idxL r := fun r => by
    dsimp [I]
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
      SimpleGraph.Walk.drop_length]
    have := hidx_lt r
    have := hidxR_le r
    omega
  have hI_internal : ∀ (r : Fin (Z.card - 1)) {z : V},
      z ∈ (I r).support → z ≠ a r → z ≠ b r →
      ∃ t : ℕ, idxL r < t ∧ t < idxR r ∧ w₀.getVert t = z := by
    intro r z hz hza hzb
    obtain ⟨m, hm_eq, hm_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
    have hm0 : m ≠ 0 := fun h => hza (by simpa [h] using hm_eq.symm)
    have hml : m ≠ (I r).length := fun h => hzb (by simpa [h] using hm_eq.symm)
    have hm_lt : m < idxR r - idxL r := by
      rw [hI_len r] at hm_le hml
      omega
    refine ⟨idxL r + m, by omega, by omega, ?_⟩
    rw [← hm_eq]
    dsimp [I]
    rw [walk_getVert_copy, SimpleGraph.Walk.take_getVert,
      Nat.min_eq_right hm_lt.le, SimpleGraph.Walk.drop_getVert]
  refine ⟨a, b, I, fun r => ?_, ?_⟩
  · refine ⟨hidx_vert_mem ⟨r.1, by omega⟩, hidx_vert_mem ⟨r.1 + 1, by omega⟩, ?_,
      hI_path r, ?_, ?_, ?_, ?_, ?_⟩
    · intro hab
      have h1 := hidx_lt r
      have h2 := hidxR_le r
      have heq := hinj (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega) hab
      omega
    · rw [hI_len r]
      have := hidx_lt r
      omega
    · have hdecomp : ∃ (A : G.Walk u₀ (a r)) (B : G.Walk (b r) v₀),
          w₀ = A.append ((I r).append B) := by
        let A : G.Walk u₀ (a r) := w₀.take (idxL r)
        let B : G.Walk (b r) v₀ := ((w₀.drop (idxL r)).drop (idxR r - idxL r)).copy
          (by rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le (hidx_lt r).le]) rfl
        refine ⟨A, B, ?_⟩
        have hIB : (I r).append B = w₀.drop (idxL r) := by
          dsimp [I, B]
          rw [SimpleGraph.Walk.append_copy_copy, SimpleGraph.Walk.append_take_drop_eq,
            SimpleGraph.Walk.copy_rfl_rfl]
        rw [hIB, SimpleGraph.Walk.append_take_drop_eq]
      obtain ⟨A, B, hAB⟩ := hdecomp
      conv_rhs => rw [hAB]
      rw [SimpleGraph.Walk.toSubgraph_append, SimpleGraph.Walk.toSubgraph_append]
      exact le_trans le_sup_left le_sup_right
    · let A : G.Walk u₀ (a r) := w₀.take (idxL r)
      let B : G.Walk (b r) v₀ := ((w₀.drop (idxL r)).drop (idxR r - idxL r)).copy
        (by rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le (hidx_lt r).le]) rfl
      refine ⟨A, B, ?_⟩
      have hIB : (I r).append B = w₀.drop (idxL r) := by
        dsimp [I, B]
        rw [SimpleGraph.Walk.append_copy_copy, SimpleGraph.Walk.append_take_drop_eq,
          SimpleGraph.Walk.copy_rfl_rfl]
      rw [hIB, SimpleGraph.Walk.append_take_drop_eq]
    · intro z hz hza hzb
      obtain ⟨t, ht1, ht2, ht_eq⟩ := hI_internal r hz hza hzb
      have hle_b := hidxR_le r
      exact ⟨t, by omega, by omega, ht_eq⟩
    · have h1 : 1 ≤ (I r).length := by
        rw [hI_len r]
        have := hidx_lt r
        omega
      exact isPath_internal_ncard_eq (hI_path r) h1
  · intro r₁ r₂ hr_ne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    simp only [Set.mem_ofPred_eq] at hz₁ hz₂
    obtain ⟨t₁, ht₁_lo, ht₁_hi, ht₁_eq⟩ := hI_internal r₁ hz₁.1 hz₁.2.1 hz₁.2.2
    obtain ⟨t₂, ht₂_lo, ht₂_hi, ht₂_eq⟩ := hI_internal r₂ hz₂.1 hz₂.2.1 hz₂.2.2
    have hlt_or : r₁.1 < r₂.1 ∨ r₂.1 < r₁.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hr_ne)
    have hbound₁ : t₁ ≤ bound := le_trans ht₁_hi.le (hidxR_le r₁)
    have hbound₂ : t₂ ≤ bound := le_trans ht₂_hi.le (hidxR_le r₂)
    have ht_eq : t₁ = t₂ :=
      hinj (by rw [Set.mem_ofPred_eq]; exact hbound₁)
        (by rw [Set.mem_ofPred_eq]; exact hbound₂) (ht₁_eq.trans ht₂_eq.symm)
    rcases hlt_or with h12 | h21
    · have hmono : idxR r₁ ≤ idxL r₂ := by
        have hle_fin : (⟨r₁.1 + 1, by omega⟩ : Fin Z.card) ≤ ⟨r₂.1, by omega⟩ :=
          Fin.mk_le_mk.mpr (by omega)
        exact (idxSet.orderEmbOfFin hcard).monotone hle_fin
      omega
    · have hmono : idxR r₂ ≤ idxL r₁ := by
        have hle_fin : (⟨r₂.1 + 1, by omega⟩ : Fin Z.card) ≤ ⟨r₁.1, by omega⟩ :=
          Fin.mk_le_mk.mpr (by omega)
        exact (idxSet.orderEmbOfFin hcard).monotone hle_fin
      omega

/-- Given a finite subset `Z` of vertices along `w.edgeWalk e he`, there exist `Z.card - 1`
inner subpaths `I r : G.Walk (a r) (b r)` along `w.edgeWalk e he` with endpoints in `Z` whose
internal vertex sets are pairwise disjoint subsets of `w.internalVerts e he` of cardinality
`(I r).length - 1`, and each `I r` can be replaced individually by any longer simple path
`P_new : G.Walk (a r) (b r)` whose internal vertices avoid `Q.verts` to enlarge `Q`. -/
theorem exists_inner_subpaths_of_edge [Finite V] (w : SubdivisionWitness M G Q)
    {e : F} (he : e ∈ E(M)) (Z : Finset V)
    (hZ : ∀ z ∈ Z, z ∈ (w.edgeWalk e he).support) :
    ∃ (a b : Fin (Z.card - 1) → V) (I : ∀ r : Fin (Z.card - 1), G.Walk (a r) (b r)),
      (∀ r : Fin (Z.card - 1),
        a r ∈ Z ∧ b r ∈ Z ∧ a r ≠ b r ∧
        (I r).IsPath ∧ 1 ≤ (I r).length ∧
        (I r).toSubgraph ≤ (w.edgeWalk e he).toSubgraph ∧
        {z : V | z ∈ (I r).support ∧ z ≠ a r ∧ z ≠ b r} ⊆ w.internalVerts e he ∧
        {z : V | z ∈ (I r).support ∧ z ≠ a r ∧ z ≠ b r}.ncard = (I r).length - 1 ∧
        (∀ P_new : G.Walk (a r) (b r),
          P_new.IsPath →
          (∀ z ∈ P_new.support, z ≠ a r → z ≠ b r → z ∉ Q.verts) →
          (I r).length < P_new.length →
          ∃ Q' : G.Subgraph, IsSubdivision M G Q' ∧ Q.edgeSet.ncard < Q'.edgeSet.ncard)) ∧
      Pairwise (fun r₁ r₂ : Fin (Z.card - 1) =>
        Disjoint {z : V | z ∈ (I r₁).support ∧ z ≠ a r₁ ∧ z ≠ b r₁}
          {z : V | z ∈ (I r₂).support ∧ z ≠ a r₂ ∧ z ≠ b r₂}) := by
  classical
  by_cases heq : (w.ep e).1 = (w.ep e).2
  · let c := (w.edgeWalk e he).copy rfl (congrArg w.branch heq.symm)
    have hc : c.IsCycle := (w.edgeWalk_isPath_or_isCycle e he).2 heq
    have hc_len3 : 3 ≤ c.length := hc.three_le_length
    have hc_sub : c.toSubgraph = (w.edgeWalk e he).toSubgraph :=
      walk_toSubgraph_copy (w.edgeWalk e he) rfl (congrArg w.branch heq.symm)
    have hZ_c : ∀ z ∈ Z, z ∈ c.support := fun z hz => by simpa [c] using hZ z hz
    have hmem_le : ∀ z ∈ Z, c.support.idxOf z ≤ c.length - 1 := by
      intro z hz
      have hzc : z ∈ c.support := hZ_c z hz
      by_cases hzq : z = w.branch (w.ep e).1
      · subst hzq
        have hidx0 : c.support.idxOf (w.branch (w.ep e).1) = 0 := by
          rw [← c.cons_tail_support]
          exact List.idxOf_cons_self
        omega
      · have hmem_dropLast : z ∈ c.support.dropLast := by
          have hcat := c.support_dropLast_concat hc.not_nil
          have hz_cat : z ∈ c.dropLast.support ++ [w.branch (w.ep e).1] := hcat ▸ hzc
          rcases List.mem_append.mp hz_cat with hdl | hlast
          · rwa [← c.support_dropLast hc.not_nil]
          · simp only [List.mem_singleton] at hlast
            exact (hzq hlast).elim
        have hpref : c.support.dropLast <+: c.support := List.dropLast_prefix c.support
        rw [← hpref.idxOf_eq_of_mem hmem_dropLast]
        have hlt : c.support.dropLast.idxOf z < c.support.dropLast.length :=
          List.idxOf_lt_length_of_mem hmem_dropLast
        rw [List.length_dropLast, c.length_support] at hlt
        omega
    have hsub_path : ∀ (i₀ i₁ : ℕ) (hi₀₁ : i₀ < i₁) (hi₁ : i₁ ≤ c.length - 1),
        (((c.drop i₀).take (i₁ - i₀)).copy rfl
          (by rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le hi₀₁.le])).IsPath := by
      intro i₀ i₁ hi₀₁ hi₁
      let A := c.take i₀
      let R := c.drop i₀
      let I := (R.take (i₁ - i₀)).copy rfl
        (by rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le hi₀₁.le])
      let B := (R.drop (i₁ - i₀)).copy
        (by rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le hi₀₁.le]) rfl
      have hIB : I.append B = R := by
        dsimp [I, B]
        rw [SimpleGraph.Walk.append_copy_copy, SimpleGraph.Walk.append_take_drop_eq,
          SimpleGraph.Walk.copy_rfl_rfl]
      have hspec : (A.append I).append B = c := by
        rw [← SimpleGraph.Walk.append_assoc, hIB]
        exact c.append_take_drop_eq i₀
      have hB_len : B.length = c.length - i₁ := by
        dsimp [B, R]
        rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length,
          SimpleGraph.Walk.drop_length]
        omega
      have hB_nil : ¬B.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
      exact ((hspec ▸ hc).isPath_of_append_left hB_nil).of_append_right
    obtain ⟨a, b, I, hprops, hdisj⟩ := exists_inner_subpaths_aux c Z hZ_c (c.length - 1)
      (Nat.sub_le _ _) hmem_le hc.getVert_injOn' hsub_path
    refine ⟨a, b, I, fun r => ?_, hdisj⟩
    obtain ⟨haZ, hbZ, hab, hI_path, hI_len, hI_sub, hdecomp, hint, hcard⟩ := hprops r
    refine ⟨haZ, hbZ, hab, hI_path, hI_len, hc_sub ▸ hI_sub, ?_, hcard, ?_⟩
    · intro z hz
      simp only [Set.mem_ofPred_eq] at hz
      obtain ⟨t, ht0, ht_lt, rfl⟩ := hint z hz.1 hz.2.1 hz.2.2
      rw [w.mem_internalVerts_iff he]
      refine ⟨by simp [c], ?_, ?_⟩
      · intro heq_q
        rw [hc.getVert_endpoint_iff ht_lt.le] at heq_q
        omega
      · intro heq_q
        rw [← heq] at heq_q
        rw [hc.getVert_endpoint_iff ht_lt.le] at heq_q
        omega
    · intro P_new hP havoid hlt
      obtain ⟨A, B, hc_eq⟩ := hdecomp
      exact w.replace_edgeWalk_of_cycle_subpath he heq hab rfl hc hc_eq hP havoid hlt
  · have hp : (w.edgeWalk e he).IsPath := (w.edgeWalk_isPath_or_isCycle e he).1 heq
    have hmem_le : ∀ z ∈ Z, (w.edgeWalk e he).support.idxOf z ≤ (w.edgeWalk e he).length := by
      intro z hz
      have hlt : (w.edgeWalk e he).support.idxOf z < (w.edgeWalk e he).support.length :=
        List.idxOf_lt_length_of_mem (hZ z hz)
      rw [(w.edgeWalk e he).length_support] at hlt
      omega
    have hsub_path : ∀ (i₀ i₁ : ℕ) (hi₀₁ : i₀ < i₁) (_ : i₁ ≤ (w.edgeWalk e he).length),
        ((((w.edgeWalk e he).drop i₀).take (i₁ - i₀)).copy rfl
          (by rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le hi₀₁.le])).IsPath := by
      intro i₀ i₁ _ _
      rw [SimpleGraph.Walk.isPath_copy]
      exact (hp.drop i₀).take (i₁ - i₀)
    obtain ⟨a, b, I, hprops, hdisj⟩ := exists_inner_subpaths_aux (w.edgeWalk e he) Z hZ
      (w.edgeWalk e he).length le_rfl hmem_le hp.getVert_injOn hsub_path
    refine ⟨a, b, I, fun r => ?_, hdisj⟩
    obtain ⟨haZ, hbZ, hab, hI_path, hI_len, hI_sub, hdecomp, hint, hcard⟩ := hprops r
    refine ⟨haZ, hbZ, hab, hI_path, hI_len, hI_sub, ?_, hcard, ?_⟩
    · intro z hz
      simp only [Set.mem_ofPred_eq] at hz
      obtain ⟨t, ht0, ht_lt, rfl⟩ := hint z hz.1 hz.2.1 hz.2.2
      rw [w.mem_internalVerts_iff he]
      refine ⟨(w.edgeWalk e he).getVert_mem_support t, ?_, ?_⟩
      · intro h
        rw [hp.getVert_eq_start_iff ht_lt.le] at h
        omega
      · intro h
        rw [hp.getVert_eq_end_iff ht_lt.le] at h
        omega
    · intro P_new hP havoid hlt
      obtain ⟨A, B, hp_eq⟩ := hdecomp
      exact w.replace_edgeWalk_of_path_subpath he hab hp hp_eq hP havoid hlt

end InnerSubpaths

end SubdivisionWitness

end Papers.arxiv_2305_05045
