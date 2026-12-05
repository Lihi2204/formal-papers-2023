module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Hevia, Benjamin Kallus, Summer
   McClintic, Samantha Reisner, Darren Strash, Johnathan Wilson, "Solving Edge Clique Cover
   Exactly via Synergistic Data Reduction", arXiv:2306.17804, https://arxiv.org/abs/2306.17804.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17804.Defs
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset

/-!
# ECC-to-VCC Transformation, Degeneracy Size Bounds, and Partial-Cover Equivalence

This module formalizes Sections 4.2 and 5.1 (plus the structural degree-2 remark of Section 5.2.2)
of Hevia–Kallus–McClintic–Reisner–Strash–Wilson, *Solving Edge Clique Cover Exactly via Synergistic
Data Reduction* (`arXiv:2306.17804`), reusing `SimpleGraph.degeneracy` and
`SimpleGraph.IsDegeneracyOrdering` from `PaperLib.Combinatorics.SimpleGraph.Degeneracy`.

## Main results

- `obs_triquad` (Observation 1, `obs:triquad`, `main.tex:286-289`): two distinct edges of `G` lie
  in a common clique iff they are incident and induce a triangle, or non-incident and form a
  4-clique.
- `card_clique_le_degeneracy_add_one` & `card_commonNeighbors_lt_degeneracy_of_isClique`
  (`main.tex:266`): degeneracy clique-size bound.
- `card_cliqueFinset_add_two_le_degeneracy`, `vccGraph_size_of_degeneracy`, and
  `vccGraph_edgeFinset_bigO_degeneracy` (Theorem 1, `main.tex:296-304`): for a finite graph of
  degeneracy `d`, `|V_{VCC}| = m ≤ d * n` and `|E_{VCC}| ≤ 3 * d.choose 2 * m` (hence
  `|E_{VCC}| ≤ 2 * d² * m`), together with the average-degree corollary (`main.tex:308`).
- `partialVccGraphIsoInduce` (`main.tex:319`), `obs_same` (Observation 2, `obs:same`,
  `main.tex:333-336`), `thm_equivalent` (Theorem 2, `thm:equivalent`, `main.tex:340-346`),
  `partialECCNum_eq_vccNum`, and `thm_equivalent_min` (`main.tex:348`): exact equivalence between
  partially-covered ECCs of `(G, E')` and VCCs of `G'_{VCC}`.
- `counterexample_nonmin_vcc_card_lt`: formalization note witness for `main.tex:348` showing that
  `|liftCover 𝒞'| < |𝒞'|` can occur for a non-minimum VCC `𝒞'`.
- `not_exists_deg_two_nonadj_neighbors_vccGraph` &
  `exists_deg_two_nonadj_neighbors_partialVccGraph` (`main.tex:487-488`): full `G_{VCC}` has no
  degree-2 vertex with non-adjacent neighbors, whereas `G'_{VCC}` can.
-/

public section

namespace Papers.arxiv_2306_17804

open SimpleGraph

/-! ### 1. Observation 1 (`obs:triquad`) and Clique Characterization in `G'_{VCC}` -/

section TriquadAndCliques

variable {V : Type*}

private lemma toFinset_eq_iff_eq [DecidableEq V] {e₁ e₂ : Sym2 V} :
    e₁.toFinset = e₂.toFinset ↔ e₁ = e₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  induction e₁ with
  | h x y =>
    induction e₂ with
    | h w z =>
      simp only [Sym2.toFinset_mk_eq] at h
      have hx : x ∈ ({w, z} : Finset V) := h ▸ Finset.mem_insert_self x {y}
      have hy : y ∈ ({w, z} : Finset V) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      have hw : w ∈ ({x, y} : Finset V) := h.symm ▸ Finset.mem_insert_self w {z}
      have hz : z ∈ ({x, y} : Finset V) :=
        h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hw hz
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rcases hz with rfl | rfl <;> rfl
      · rfl
      · exact Sym2.eq_swap
      · rcases hw with rfl | rfl <;> rfl

/-- **Observation 1 (`obs:triquad`, `main.tex:286-289`)**: Two distinct edges `e₁, e₂ ∈ E(G)` lie
in a common clique of `G` (equivalently, are adjacent in `G_{VCC}`) if and only if either they
are incident and `e₁ ∪ e₂` induces a triangle (`IsNClique 3`), or they are non-incident (disjoint)
and `e₁ ∪ e₂` forms a 4-clique (`IsNClique 4`). -/
theorem obs_triquad [DecidableEq V] {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} (hne : e₁ ≠ e₂) :
    (vccGraph G).Adj e₁ e₂ ↔
      ((∃ a : V, a ∈ e₁.1 ∧ a ∈ e₂.1) ∧ G.IsNClique 3 (e₁.1.toFinset ∪ e₂.1.toFinset)) ∨
        (Disjoint e₁.1.toFinset e₂.1.toFinset ∧ G.IsNClique 4 (e₁.1.toFinset ∪ e₂.1.toFinset)) := by
  have hnd₁ : ¬ e₁.1.IsDiag := G.not_isDiag_of_mem_edgeSet e₁.2
  have hnd₂ : ¬ e₂.1.IsDiag := G.not_isDiag_of_mem_edgeSet e₂.2
  have hc₁ : e₁.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e₁.1 hnd₁
  have hc₂ : e₂.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e₂.1 hnd₂
  have hset : ((e₁.1.toFinset ∪ e₂.1.toFinset : Finset V) : Set V) =
      {v : V | v ∈ e₁.1 ∨ v ∈ e₂.1} := by
    ext v; simp [Sym2.mem_toFinset]
  have hne_fin : e₁.1.toFinset ≠ e₂.1.toFinset :=
    fun heq ↦ hne (Subtype.ext (toFinset_eq_iff_eq.mp heq))
  have hinter_le : (e₁.1.toFinset ∩ e₂.1.toFinset).card ≤ 1 := by
    by_contra hgt
    have h1 : e₁.1.toFinset ∩ e₂.1.toFinset = e₁.1.toFinset :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : e₁.1.toFinset ∩ e₂.1.toFinset = e₂.1.toFinset :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne_fin (h1.symm.trans h2)
  have hsum := Finset.card_union_add_card_inter e₁.1.toFinset e₂.1.toFinset
  constructor
  · intro hadj
    have hcl : G.IsClique ((e₁.1.toFinset ∪ e₂.1.toFinset : Finset V) : Set V) := by
      rw [hset]; exact hadj.2
    by_cases hinc : (e₁.1.toFinset ∩ e₂.1.toFinset).Nonempty
    · obtain ⟨a, ha⟩ := hinc
      rw [Finset.mem_inter, Sym2.mem_toFinset, Sym2.mem_toFinset] at ha
      have hpos : 0 < (e₁.1.toFinset ∩ e₂.1.toFinset).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr
          ⟨Sym2.mem_toFinset.mpr ha.1, Sym2.mem_toFinset.mpr ha.2⟩⟩
      exact Or.inl ⟨⟨a, ha⟩, hcl, by omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hinc
      have hdisj : Disjoint e₁.1.toFinset e₂.1.toFinset :=
        Finset.disjoint_iff_inter_eq_empty.mpr hinc
      have hcard0 : (e₁.1.toFinset ∩ e₂.1.toFinset).card = 0 := by simp [hinc]
      exact Or.inr ⟨hdisj, hcl, by omega⟩
  · rintro (⟨_, hcl⟩ | ⟨_, hcl⟩)
    · exact ⟨hne, by rw [← hset]; exact hcl.isClique⟩
    · exact ⟨hne, by rw [← hset]; exact hcl.isClique⟩

/-- Explicit vertex-pair formulation of Observation 1 (`obs:triquad`, `main.tex:286-289`). -/
theorem obs_triquad_mk [DecidableEq V] {G : SimpleGraph V} {x y w z : V}
    (hxy : G.Adj x y) (hwz : G.Adj w z) (hne : s(x, y) ≠ s(w, z)) :
    (∃ C : Set V, G.IsClique C ∧ CoversEdge C s(x, y) ∧ CoversEdge C s(w, z)) ↔
      ((∃ a : V, a ∈ s(x, y) ∧ a ∈ s(w, z)) ∧ G.IsNClique 3 ({x, y, w, z} : Finset V)) ∨
        (Disjoint ({x, y} : Finset V) ({w, z} : Finset V) ∧
          G.IsNClique 4 ({x, y, w, z} : Finset V)) := by
  let e₁ : G.edgeSet := ⟨s(x, y), hxy⟩
  let e₂ : G.edgeSet := ⟨s(w, z), hwz⟩
  have hne' : e₁ ≠ e₂ := fun h ↦ hne (congrArg Subtype.val h)
  have hunion : e₁.1.toFinset ∪ e₂.1.toFinset = ({x, y, w, z} : Finset V) := by
    ext v; simp [e₁, e₂, Sym2.mem_toFinset, Sym2.mem_iff, or_assoc]
  have h1 : e₁.1.toFinset = ({x, y} : Finset V) := Sym2.toFinset_mk_eq
  have h2 : e₂.1.toFinset = ({w, z} : Finset V) := Sym2.toFinset_mk_eq
  have hadj := (obs_triquad hne').symm
  rw [hunion, h1, h2] at hadj
  have hiff : (vccGraph G).Adj e₁ e₂ ↔
      ∃ C : Set V, G.IsClique C ∧ CoversEdge C s(x, y) ∧ CoversEdge C s(w, z) :=
    (partialVccGraph_adj_iff_exists_clique (E' := G.edgeSet)).trans
      ⟨fun h ↦ h.2, fun h ↦ ⟨hne', h⟩⟩
  exact hiff.symm.trans hadj.symm

/-- For any uncovered edge set `E' ⊆ E(G)`, the transformed graph `G'_{VCC}` is isomorphic to the
induced subgraph of `G_{VCC}` on `E'` (`main.tex:319`). -/
def partialVccGraphIsoInduce {G : SimpleGraph V} {E' : Set (Sym2 V)} (hE' : E' ⊆ G.edgeSet) :
    partialVccGraph G E' ≃g (vccGraph G).induce {e : G.edgeSet | e.1 ∈ E'} where
  toFun e := ⟨⟨e.1, hE' e.2⟩, e.2⟩
  invFun e := ⟨e.1.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro e₁ e₂
    change (⟨e₁.1, hE' e₁.2⟩ : G.edgeSet) ≠ ⟨e₂.1, hE' e₂.2⟩ ∧
        G.IsClique {v : V | v ∈ e₁.1 ∨ v ∈ e₂.1} ↔
      e₁ ≠ e₂ ∧ G.IsClique {v : V | v ∈ e₁.1 ∨ v ∈ e₂.1}
    exact and_congr_left' ⟨fun hne h ↦ hne (by cases h; rfl),
      fun hne h ↦ hne (Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 V) h))⟩

/-- **Observation 2 (`obs:same`, `main.tex:333-336`)**: If `C'` is a clique in `G'_{VCC}`, then
`C = ⋃_{v_{xy} ∈ C'} {x, y}` is a clique in `G` covering every edge of `C'` (hence covering at
least `|C'|` edges of `E'` in `G`). -/
theorem obs_same {G : SimpleGraph V} {E' : Set (Sym2 V)} (hE' : E' ⊆ G.edgeSet)
    {C' : Finset E'} (hC' : (partialVccGraph G E').IsClique (C' : Set E')) :
    G.IsClique (liftClique C' : Set V) ∧
      (∀ e ∈ C', CoversEdge (liftClique C' : Set V) e.1) ∧
      C'.card ≤ (E' ∩ coveredEdgesByClique (liftClique C' : Set V)).ncard := by
  have hcov : ∀ e ∈ C', CoversEdge (liftClique C' : Set V) e.1 := fun e he ↦
    coversEdge_iff.mpr fun v hv ↦ Finset.mem_coe.mpr (mem_liftClique.mpr ⟨e, he, hv⟩)
  have hcl : G.IsClique (liftClique C' : Set V) := by
    intro a ha b hb hne
    obtain ⟨e₁, he₁, ha₁⟩ := mem_liftClique.mp (Finset.mem_coe.mp ha)
    obtain ⟨e₂, he₂, hb₂⟩ := mem_liftClique.mp (Finset.mem_coe.mp hb)
    by_cases heq : e₁ = e₂
    · subst heq
      have hedge : e₁.1 ∈ G.edgeSet := hE' e₁.2
      obtain ⟨u, v, huv⟩ : ∃ u v, e₁.1 = s(u, v) := Sym2.exists.mp ⟨e₁.1, rfl⟩
      rw [huv] at ha₁ hb₂ hedge
      rcases Sym2.mem_iff.mp ha₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hb₂ with rfl | rfl
      · exact (hne rfl).elim
      · exact hedge
      · exact hedge.symm
      · exact (hne rfl).elim
    · have hadj : (partialVccGraph G E').Adj e₁ e₂ := hC' he₁ he₂ heq
      exact hadj.2 (Or.inl ha₁) (Or.inr hb₂) hne
  refine ⟨hcl, hcov, ?_⟩
  have hfin : (E' ∩ coveredEdgesByClique (liftClique C' : Set V)).Finite := by
    have h1 : ((liftClique C' : Set V) ×ˢ (liftClique C' : Set V)).Finite :=
      (liftClique C').finite_toSet.prod (liftClique C').finite_toSet
    refine (h1.image (fun p : V × V ↦ s(p.1, p.2))).subset ?_
    intro e he
    induction e with
    | h u v =>
      have huv := coversEdge_mk.mp (mem_coveredEdgesByClique.mp he.2)
      exact ⟨(u, v), ⟨huv.1, huv.2⟩, rfl⟩
  have hsub :
      (Subtype.val '' (C' : Set E')) ⊆ E' ∩ coveredEdgesByClique (liftClique C' : Set V) := by
    rintro _ ⟨e, he, rfl⟩
    exact ⟨e.2, mem_coveredEdgesByClique.mpr (hcov e (Finset.mem_coe.mp he))⟩
  calc C'.card
      = (C' : Set E').ncard := (Set.ncard_coe_finset C').symm
    _ = (Subtype.val '' (C' : Set E')).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (E' ∩ coveredEdgesByClique (liftClique C' : Set V)).ncard :=
          Set.ncard_le_ncard hsub hfin

/-- Equivalence of cliques (`main.tex:282`): a finite subset `C'` of `G'_{VCC}` is a clique in
`G'_{VCC}` if and only if its lifted vertex set `liftClique C'` is a clique in `G`. -/
theorem isClique_partialVccGraph_iff {G : SimpleGraph V} {E' : Set (Sym2 V)}
    (hE' : E' ⊆ G.edgeSet) {C' : Finset E'} :
    (partialVccGraph G E').IsClique (C' : Set E') ↔ G.IsClique (liftClique C' : Set V) := by
  refine ⟨fun h ↦ (obs_same hE' h).1, fun h e₁ he₁ e₂ he₂ hne ↦ ⟨hne, ?_⟩⟩
  refine h.subset fun v hv ↦ Finset.mem_coe.mpr (mem_liftClique.mpr ?_)
  rcases hv with h1 | h2
  · exact ⟨e₁, Finset.mem_coe.mp he₁, h1⟩
  · exact ⟨e₂, Finset.mem_coe.mp he₂, h2⟩

/-- Lowering any clique `C` of `G` yields a clique `lowerClique C` in `G'_{VCC}`. -/
theorem isClique_lowerClique [Finite V] {G : SimpleGraph V} {E' : Set (Sym2 V)}
    {C : Finset V} (hC : G.IsClique (C : Set V)) :
    (partialVccGraph G E').IsClique (lowerClique (E' := E') C : Set E') := by
  intro e₁ he₁ e₂ he₂ hne
  have h1 : CoversEdge (C : Set V) e₁.1 := mem_lowerClique.mp (Finset.mem_coe.mp he₁)
  have h2 : CoversEdge (C : Set V) e₂.1 := mem_lowerClique.mp (Finset.mem_coe.mp he₂)
  exact partialVccGraph_adj_iff_exists_clique.mpr ⟨hne, C, hC, h1, h2⟩

end TriquadAndCliques

/-! ### 2. Theorem 1 (`main.tex:296-308`): Degeneracy Bounds on `G_{VCC}` -/

section DegeneracyBounds

variable {V : Type*}

/-- Every clique in a finite simple graph `G` has cardinality at most `G.degeneracy + 1`
(`main.tex:266`). -/
theorem card_clique_le_degeneracy_add_one [Finite V] {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsClique (C : Set V)) : C.card ≤ G.degeneracy + 1 := by
  by_cases hne : C.Nonempty
  · classical
    obtain ⟨v, hvC, hdeg⟩ :=
      G.isSubgraphDegenerate_degeneracy_of_finite (C : Set V) C.finite_toSet hne
    have hset : {w ∈ (C : Set V) | G.Adj v w} = ((C.erase v : Finset V) : Set V) := by
      ext w
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_erase]
      refine ⟨fun ⟨hwC, hadj⟩ ↦ ⟨hadj.ne', hwC⟩, fun ⟨hne, hwC⟩ ↦ ⟨hwC, hC hvC hwC hne.symm⟩⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem hvC] at hdeg
    have hpos : 0 < C.card := Finset.card_pos.mpr hne
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Whenever `G.Adj u v` and `N_{u,v}` is a clique (triggering ECC Reduction 2), the common
neighborhood satisfies `|N_{u,v}| < G.degeneracy` (`main.tex:266`). -/
theorem card_commonNeighbors_lt_degeneracy_of_isClique [Finite V] {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hcl : G.IsClique (G.commonNeighbors u v)) :
    (G.commonNeighbors u v).ncard < G.degeneracy := by
  classical
  have hfin : (G.commonNeighbors u v).Finite := Set.toFinite _
  let N : Finset V := hfin.toFinset
  have huN : u ∉ N := fun h ↦ G.loopless.irrefl u (hfin.mem_toFinset.mp h).1
  have hvN : v ∉ N := fun h ↦ G.loopless.irrefl v (hfin.mem_toFinset.mp h).2
  have hCcl : G.IsClique ((insert u (insert v N) : Finset V) : Set V) := by
    intro a ha b hb hne
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, hfin.mem_toFinset, N] at ha hb
    rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
    · exact (hne rfl).elim
    · exact huv
    · exact hb.1
    · exact huv.symm
    · exact (hne rfl).elim
    · exact hb.2
    · exact ha.1.symm
    · exact ha.2.symm
    · exact hcl ha hb hne
  have hle := card_clique_le_degeneracy_add_one hCcl
  have hcard : (insert u (insert v N)).card = N.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [huv.ne, huN]),
      Finset.card_insert_of_notMem hvN]
  have hncard : (G.commonNeighbors u v).ncard = N.card := by
    rw [← Set.ncard_coe_finset N, Set.Finite.coe_toFinset]
  omega

private lemma exists_ordered_endpoints {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (ord : Fin n ≃ V) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ j k : Fin n, j < k ∧ e = s(ord j, ord k) ∧ j ∈ G.earlierNeighborFinset ord k := by
  induction e with
  | h x y =>
    have hxy : G.Adj x y := he
    let ix := ord.symm x
    let iy := ord.symm y
    have hne : ix ≠ iy := fun h ↦ hxy.ne (ord.symm.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨ix, iy, hlt, ?_, mem_earlierNeighborFinset.mpr ⟨hlt, ?_⟩⟩
      · simp [ix, iy]
      · simpa [ix, iy] using hxy
    · refine ⟨iy, ix, hgt, ?_, mem_earlierNeighborFinset.mpr ⟨hgt, ?_⟩⟩
      · rw [Sym2.eq_swap]; simp [ix, iy]
      · simpa [ix, iy] using hxy.symm

private noncomputable def orderedEndpoints {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (e : G.edgeSet) : Fin n × Fin n :=
  let h := exists_ordered_endpoints ord e.2
  (h.choose, h.choose_spec.choose)

private lemma orderedEndpoints_spec {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (e : G.edgeSet) :
    (orderedEndpoints ord e).1 < (orderedEndpoints ord e).2 ∧
      e.1 = s(ord (orderedEndpoints ord e).1, ord (orderedEndpoints ord e).2) ∧
      (orderedEndpoints ord e).1 ∈ G.earlierNeighborFinset ord (orderedEndpoints ord e).2 :=
  (exists_ordered_endpoints ord e.2).choose_spec.choose_spec

private lemma orderedEndpoints_eq {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (ord : Fin n ≃ V) {e : G.edgeSet} {j k : Fin n} (hjk : j < k)
    (heq : e.1 = s(ord j, ord k)) : orderedEndpoints ord e = (j, k) := by
  obtain ⟨hlt, heq', _⟩ := orderedEndpoints_spec ord e
  have hsym : s(ord (orderedEndpoints ord e).1, ord (orderedEndpoints ord e).2) =
      s(ord j, ord k) := heq'.symm.trans heq
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext (ord.injective h1) (ord.injective h2)
  · have h1' := ord.injective h1
    have h2' := ord.injective h2
    omega

/-- Unified degeneracy clique-counting bound: in a finite graph `G` of degeneracy `d`, for every
`r : ℕ`, the number of `(r + 2)`-cliques in `G` is at most `((d - 1) choose r) * m`. In
particular, `G` has at most `(d - 1) * m` triangles (`r = 1`) and at most `((d - 1) choose 2) * m`
4-cliques (`r = 2`). -/
theorem card_cliqueFinset_add_two_le_degeneracy [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) :
    (G.cliqueFinset (r + 2)).card ≤ (G.degeneracy - 1).choose r * G.edgeFinset.card := by
  classical
  obtain ⟨ord, hord⟩ := G.isDegenerate_degeneracy_of_finite
  let d := G.degeneracy
  let S : G.edgeSet → Finset (Fin (Nat.card V)) := fun e ↦
    (G.earlierNeighborFinset ord (orderedEndpoints ord e).2).erase (orderedEndpoints ord e).1
  have hScard : ∀ e : G.edgeSet, (S e).card ≤ d - 1 := fun e ↦ by
    have hmem := (orderedEndpoints_spec ord e).2.2
    have hle := isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp hord
      (orderedEndpoints ord e).2
    rw [Finset.card_erase_of_mem hmem]
    omega
  let F : G.edgeSet → Finset (Finset V) := fun e ↦
    ((S e).powersetCard r).image fun A ↦
      insert (ord (orderedEndpoints ord e).1)
        (insert (ord (orderedEndpoints ord e).2) (A.image ord))
  have hsub : G.cliqueFinset (r + 2) ⊆ Finset.univ.biUnion F := by
    intro T hT
    have hT' := mem_cliqueFinset_iff.mp hT
    let I : Finset (Fin (Nat.card V)) := T.image ord.symm
    have hIcard : I.card = r + 2 := by
      rw [Finset.card_image_of_injective _ ord.symm.injective, hT'.card_eq]
    have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    let k := I.max' hIne
    have hkI : k ∈ I := Finset.max'_mem I hIne
    have hI1card : (I.erase k).card = r + 1 := by
      rw [Finset.card_erase_of_mem hkI, hIcard]; omega
    have hI1ne : (I.erase k).Nonempty := Finset.card_pos.mp (by omega)
    let j := (I.erase k).max' hI1ne
    have hjI1 : j ∈ I.erase k := Finset.max'_mem _ hI1ne
    have hjk_ne : j ≠ k := (Finset.mem_erase.mp hjI1).1
    have hjI : j ∈ I := (Finset.mem_erase.mp hjI1).2
    have hjk : j < k := lt_of_le_of_ne (Finset.le_max' I j hjI) hjk_ne
    have hordj : ord j ∈ T := by
      obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hjI
      simpa [← heq] using hv
    have hordk : ord k ∈ T := by
      obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hkI
      simpa [← heq] using hv
    have hedge : s(ord j, ord k) ∈ G.edgeSet :=
      hT'.isClique hordj hordk (ord.injective.ne hjk_ne)
    let e : G.edgeSet := ⟨s(ord j, ord k), hedge⟩
    have hoe : orderedEndpoints ord e = (j, k) := orderedEndpoints_eq ord hjk rfl
    let A : Finset (Fin (Nat.card V)) := (I.erase k).erase j
    have hAsub : A ⊆ S e := by
      intro a ha
      have haj : a ≠ j := (Finset.mem_erase.mp ha).1
      have ha1 : a ∈ I.erase k := (Finset.mem_erase.mp ha).2
      have hak_ne : a ≠ k := (Finset.mem_erase.mp ha1).1
      have haI : a ∈ I := (Finset.mem_erase.mp ha1).2
      have hak : a < k := lt_of_le_of_ne (Finset.le_max' I a haI) hak_ne
      have horda : ord a ∈ T := by
        obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp haI
        simpa [← heq] using hv
      have hadj : G.Adj (ord a) (ord k) := hT'.isClique horda hordk (ord.injective.ne hak_ne)
      simp only [S, hoe, Finset.mem_erase, mem_earlierNeighborFinset]
      exact ⟨haj, hak, hadj⟩
    have hAcard : A.card = r := by
      rw [Finset.card_erase_of_mem hjI1, hI1card]; omega
    have hA_mem : A ∈ (S e).powersetCard r := Finset.mem_powersetCard.mpr ⟨hAsub, hAcard⟩
    have hTeq : insert (ord j) (insert (ord k) (A.image ord)) = T := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_image, A, Finset.mem_erase, I]
      constructor
      · rintro (rfl | rfl | ⟨a, ⟨_, _, w, hw, haw⟩, rfl⟩)
        · exact hordj
        · exact hordk
        · simpa [← haw] using hw
      · intro hv
        by_cases hvj : v = ord j
        · exact Or.inl hvj
        · by_cases hvk : v = ord k
          · exact Or.inr (Or.inl hvk)
          · refine Or.inr (Or.inr ⟨ord.symm v, ⟨?_, ?_, v, hv, rfl⟩, ord.apply_symm_apply v⟩)
            · intro h; exact hvj (ord.symm.injective (by simpa using h))
            · intro h; exact hvk (ord.symm.injective (by simpa using h))
    refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, Finset.mem_image.mpr ⟨A, hA_mem, ?_⟩⟩
    rw [hoe]
    exact hTeq
  calc (G.cliqueFinset (r + 2)).card
      ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ e : G.edgeSet, (F e).card := Finset.card_biUnion_le
    _ ≤ ∑ e : G.edgeSet, ((S e).powersetCard r).card :=
          Finset.sum_le_sum fun e _ ↦ Finset.card_image_le
    _ = ∑ e : G.edgeSet, (S e).card.choose r := by simp [Finset.card_powersetCard]
    _ ≤ ∑ _e : G.edgeSet, (d - 1).choose r :=
          Finset.sum_le_sum fun e _ ↦ Nat.choose_le_choose r (hScard e)
    _ = Fintype.card G.edgeSet * (d - 1).choose r := by simp
    _ = (d - 1).choose r * G.edgeFinset.card := by
          rw [mul_comm, ← Set.toFinset_card]; rfl

private lemma vccGraph_edgeFinset_le_three_mul_tri_quad [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (vccGraph G).Adj] :
    (vccGraph G).edgeFinset.card ≤
      3 * (G.cliqueFinset 3).card + 3 * (G.cliqueFinset 4).card := by
  classical
  -- Map each edge ε = s(e₁, e₂) of G_{VCC} to its vertex union e₁.toFinset ∪ e₂.toFinset.
  let unionOf : Sym2 G.edgeSet → Finset V :=
    Sym2.lift ⟨fun e₁ e₂ ↦ e₁.1.toFinset ∪ e₂.1.toFinset, fun _ _ ↦ Finset.union_comm _ _⟩
  let E3 := (vccGraph G).edgeFinset.filter fun ε ↦ unionOf ε ∈ G.cliqueFinset 3
  let E4 := (vccGraph G).edgeFinset.filter fun ε ↦ unionOf ε ∈ G.cliqueFinset 4
  have hcov : (vccGraph G).edgeFinset ⊆ E3 ∪ E4 := by
    intro ε hε
    induction ε with
    | h e₁ e₂ =>
      have hadj : (vccGraph G).Adj e₁ e₂ := mem_edgeFinset.mp hε
      have hne : e₁ ≠ e₂ := hadj.ne
      rcases (obs_triquad hne).mp hadj with ⟨_, h3⟩ | ⟨_, h4⟩
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hε, mem_cliqueFinset_iff.mpr (by simpa [unionOf] using h3)⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hε, mem_cliqueFinset_iff.mpr (by simpa [unionOf] using h4)⟩)
  -- Step 1: Each triangle T ∈ G.cliqueFinset 3 accounts for at most 3 edges in E3.
  have hE3 : E3.card ≤ 3 * (G.cliqueFinset 3).card := by
    have hE3_sub : E3 ⊆ (G.cliqueFinset 3).biUnion fun T ↦ E3.filter fun ε ↦ unionOf ε = T := by
      intro ε hε
      exact Finset.mem_biUnion.mpr ⟨unionOf ε, (Finset.mem_filter.mp hε).2,
        Finset.mem_filter.mpr ⟨hε, rfl⟩⟩
    have hfiber3 : ∀ T ∈ G.cliqueFinset 3, (E3.filter fun ε ↦ unionOf ε = T).card ≤ 3 := by
      intro T hT
      have hTcard : T.card = 3 := (mem_cliqueFinset_iff.mp hT).card_eq
      -- For an incident pair s(e₁, e₂) with e₁ ∪ e₂ = T, pick the unique shared vertex a ∈ T.
      have hexShared : ∀ ε ∈ E3.filter fun ε ↦ unionOf ε = T,
          ∃ a ∈ T, ∀ e₁ e₂ : G.edgeSet, ε = s(e₁, e₂) → a ∈ e₁.1 ∧ a ∈ e₂.1 := by
        intro ε hε
        induction ε with
        | h e₁ e₂ =>
          have hmemE3 : s(e₁, e₂) ∈ E3 := (Finset.mem_filter.mp hε).1
          have hunion : e₁.1.toFinset ∪ e₂.1.toFinset = T := (Finset.mem_filter.mp hε).2
          have hadj : (vccGraph G).Adj e₁ e₂ := mem_edgeFinset.mp (Finset.mem_filter.mp hmemE3).1
          rcases (obs_triquad hadj.ne).mp hadj with ⟨⟨a, ha1, ha2⟩, _⟩ | ⟨_, h4⟩
          · refine ⟨a, hunion ▸ Finset.mem_union_left _ (Sym2.mem_toFinset.mpr ha1), ?_⟩
            intro f₁ f₂ hfeq
            rcases Sym2.eq_iff.mp hfeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨ha1, ha2⟩
            · exact ⟨ha2, ha1⟩
          · exfalso
            have h4c := h4.card_eq
            rw [hunion, hTcard] at h4c
            omega
      let sharedVert : Sym2 G.edgeSet → V := fun ε ↦
        if h : ε ∈ E3.filter fun ε ↦ unionOf ε = T then (hexShared ε h).choose
        else (Finset.card_pos.mp (by omega : 0 < T.card)).choose
      have hinj3 :
          Set.InjOn sharedVert (E3.filter fun ε ↦ unionOf ε = T : Set (Sym2 G.edgeSet)) := by
        intro ε₁ hε₁ ε₂ hε₂ heq
        have hε₁' : ε₁ ∈ E3.filter fun ε ↦ unionOf ε = T := hε₁
        have hε₂' : ε₂ ∈ E3.filter fun ε ↦ unionOf ε = T := hε₂
        simp only [sharedVert, hε₁', hε₂', ↓reduceDIte] at heq
        let a := (hexShared ε₁ hε₁').choose
        have ha1 : ∀ e₁ e₂ : G.edgeSet, ε₁ = s(e₁, e₂) → a ∈ e₁.1 ∧ a ∈ e₂.1 :=
          (hexShared ε₁ hε₁').choose_spec.2
        have ha2 : ∀ f₁ f₂ : G.edgeSet, ε₂ = s(f₁, f₂) → a ∈ f₁.1 ∧ a ∈ f₂.1 := by
          change ∀ f₁ f₂ : G.edgeSet, ε₂ = s(f₁, f₂) →
            (hexShared ε₁ hε₁').choose ∈ f₁.1 ∧ (hexShared ε₁ hε₁').choose ∈ f₂.1
          rw [heq]
          exact (hexShared ε₂ hε₂').choose_spec.2
        induction ε₁ with
        | h e₁ e₂ =>
          induction ε₂ with
          | h f₁ f₂ =>
            have h1 := ha1 e₁ e₂ rfl
            have h2 := ha2 f₁ f₂ rfl
            have hu1 : e₁.1.toFinset ∪ e₂.1.toFinset = T := (Finset.mem_filter.mp hε₁').2
            have hu2 : f₁.1.toFinset ∪ f₂.1.toFinset = T := (Finset.mem_filter.mp hε₂').2
            obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp h1.1
            obtain ⟨c, hc⟩ := Sym2.mem_iff_exists.mp h1.2
            obtain ⟨b', hb'⟩ := Sym2.mem_iff_exists.mp h2.1
            obtain ⟨c', hc'⟩ := Sym2.mem_iff_exists.mp h2.2
            have hadj1 : (vccGraph G).Adj e₁ e₂ :=
              mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hε₁').1).1
            have hadj2 : (vccGraph G).Adj f₁ f₂ :=
              mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hε₂').1).1
            have hab : a ≠ b := by
              have := e₁.2; rw [hb] at this; exact this.ne
            have hac : a ≠ c := by
              have := e₂.2; rw [hc] at this; exact this.ne
            have hab' : a ≠ b' := by
              have := f₁.2; rw [hb'] at this; exact this.ne
            have hac' : a ≠ c' := by
              have := f₂.2; rw [hc'] at this; exact this.ne
            have hbc : b ≠ c := fun h ↦ hadj1.ne (Subtype.ext (by rw [hb, hc, h]))
            have hpair1 : ({b, c} : Finset V) = T.erase a := by
              ext x
              rw [Finset.mem_erase, ← hu1, Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_toFinset,
                hb, hc, Sym2.mem_iff, Sym2.mem_iff]
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl)
                · exact ⟨hab.symm, Or.inl (Or.inr rfl)⟩
                · exact ⟨hac.symm, Or.inr (Or.inr rfl)⟩
              · rintro ⟨hxa, (rfl | rfl) | (rfl | rfl)⟩
                · exact (hxa rfl).elim
                · exact Or.inl rfl
                · exact (hxa rfl).elim
                · exact Or.inr rfl
            have hpair2 : ({b', c'} : Finset V) = T.erase a := by
              ext x
              rw [Finset.mem_erase, ← hu2, Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_toFinset,
                hb', hc', Sym2.mem_iff, Sym2.mem_iff]
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl)
                · exact ⟨hab'.symm, Or.inl (Or.inr rfl)⟩
                · exact ⟨hac'.symm, Or.inr (Or.inr rfl)⟩
              · rintro ⟨hxa, (rfl | rfl) | (rfl | rfl)⟩
                · exact (hxa rfl).elim
                · exact Or.inl rfl
                · exact (hxa rfl).elim
                · exact Or.inr rfl
            have hpeq : ({b, c} : Finset V) = {b', c'} := hpair1.trans hpair2.symm
            have hb_mem : b ∈ ({b', c'} : Finset V) := hpeq ▸ Finset.mem_insert_self b {c}
            have hc_mem : c ∈ ({b', c'} : Finset V) :=
              hpeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem hc_mem
            rcases hb_mem with rfl | rfl <;> rcases hc_mem with rfl | rfl
            · exact (hbc rfl).elim
            · have he1 : e₁ = f₁ := Subtype.ext (hb.trans hb'.symm)
              have he2 : e₂ = f₂ := Subtype.ext (hc.trans hc'.symm)
              rw [he1, he2]
            · have he1 : e₁ = f₂ := Subtype.ext (hb.trans hc'.symm)
              have he2 : e₂ = f₁ := Subtype.ext (hc.trans hb'.symm)
              rw [he1, he2, Sym2.eq_swap]
            · exact (hbc rfl).elim
      have hmaps3 : Set.MapsTo sharedVert (E3.filter fun ε ↦ unionOf ε = T : Set (Sym2 G.edgeSet))
          (T : Set V) := fun ε hε ↦ by
        have hε' : ε ∈ E3.filter fun ε ↦ unionOf ε = T := hε
        simp only [sharedVert, hε', ↓reduceDIte]
        exact (hexShared ε hε').choose_spec.1
      calc (E3.filter fun ε ↦ unionOf ε = T).card
          ≤ T.card := Finset.card_le_card_of_injOn sharedVert hmaps3 hinj3
        _ = 3 := hTcard
    calc E3.card
        ≤ ((G.cliqueFinset 3).biUnion fun T ↦ E3.filter fun ε ↦ unionOf ε = T).card :=
            Finset.card_le_card hE3_sub
      _ ≤ ∑ T ∈ G.cliqueFinset 3, (E3.filter fun ε ↦ unionOf ε = T).card := Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ G.cliqueFinset 3, 3 := Finset.sum_le_sum hfiber3
      _ = 3 * (G.cliqueFinset 3).card := by simp [mul_comm]
  -- Step 2: Each 4-clique Q ∈ G.cliqueFinset 4 accounts for at most 3 edges in E4.
  have hE4 : E4.card ≤ 3 * (G.cliqueFinset 4).card := by
    have hE4_sub : E4 ⊆ (G.cliqueFinset 4).biUnion fun Q ↦ E4.filter fun ε ↦ unionOf ε = Q := by
      intro ε hε
      exact Finset.mem_biUnion.mpr ⟨unionOf ε, (Finset.mem_filter.mp hε).2,
        Finset.mem_filter.mpr ⟨hε, rfl⟩⟩
    have hfiber4 : ∀ Q ∈ G.cliqueFinset 4, (E4.filter fun ε ↦ unionOf ε = Q).card ≤ 3 := by
      intro Q hQ
      have hQcard : Q.card = 4 := (mem_cliqueFinset_iff.mp hQ).card_eq
      have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
      let a := hQne.choose
      have haQ : a ∈ Q := hQne.choose_spec
      have hexPartner : ∀ ε ∈ E4.filter fun ε ↦ unionOf ε = Q,
          ∃ b ∈ Q.erase a, ∀ e₁ e₂ : G.edgeSet, ε = s(e₁, e₂) →
            e₁.1 = s(a, b) ∨ e₂.1 = s(a, b) := by
        intro ε hε
        induction ε with
        | h e₁ e₂ =>
          have hunion : e₁.1.toFinset ∪ e₂.1.toFinset = Q := (Finset.mem_filter.mp hε).2
          have haU : a ∈ e₁.1.toFinset ∪ e₂.1.toFinset := hunion ▸ haQ
          rcases Finset.mem_union.mp haU with ha1 | ha2
          · obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp ha1)
            have hab : b ≠ a := by
              have := e₁.2; rw [hb] at this; exact this.ne.symm
            have hbQ : b ∈ Q := hunion ▸ Finset.mem_union_left _
              (Sym2.mem_toFinset.mpr (hb ▸ Sym2.mem_iff.mpr (Or.inr rfl)))
            refine ⟨b, Finset.mem_erase.mpr ⟨hab, hbQ⟩, fun f₁ f₂ hfeq ↦ ?_⟩
            rcases Sym2.eq_iff.mp hfeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl hb
            · exact Or.inr hb
          · obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp ha2)
            have hab : b ≠ a := by
              have := e₂.2; rw [hb] at this; exact this.ne.symm
            have hbQ : b ∈ Q := hunion ▸ Finset.mem_union_right _
              (Sym2.mem_toFinset.mpr (hb ▸ Sym2.mem_iff.mpr (Or.inr rfl)))
            refine ⟨b, Finset.mem_erase.mpr ⟨hab, hbQ⟩, fun f₁ f₂ hfeq ↦ ?_⟩
            rcases Sym2.eq_iff.mp hfeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr hb
            · exact Or.inl hb
      let partner : Sym2 G.edgeSet → V := fun ε ↦
        if h : ε ∈ E4.filter fun ε ↦ unionOf ε = Q then (hexPartner ε h).choose else a
      have hdisjOf : ∀ {e₁ e₂ : G.edgeSet}, s(e₁, e₂) ∈ E4.filter (fun ε ↦ unionOf ε = Q) →
          Disjoint e₁.1.toFinset e₂.1.toFinset := by
        intro e₁ e₂ hε
        have hadj : (vccGraph G).Adj e₁ e₂ :=
          mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hε).1).1
        have hunion : e₁.1.toFinset ∪ e₂.1.toFinset = Q := (Finset.mem_filter.mp hε).2
        rcases (obs_triquad hadj.ne).mp hadj with ⟨_, h3⟩ | ⟨hd, _⟩
        · exfalso; have h3c := h3.card_eq; rw [hunion, hQcard] at h3c; omega
        · exact hd
      have hinj4 : Set.InjOn partner (E4.filter fun ε ↦ unionOf ε = Q : Set (Sym2 G.edgeSet)) := by
        intro ε₁ hε₁ ε₂ hε₂ heq
        have hε₁' : ε₁ ∈ E4.filter fun ε ↦ unionOf ε = Q := hε₁
        have hε₂' : ε₂ ∈ E4.filter fun ε ↦ unionOf ε = Q := hε₂
        simp only [partner, hε₁', hε₂', ↓reduceDIte] at heq
        let b := (hexPartner ε₁ hε₁').choose
        have h1 : ∀ e₁ e₂ : G.edgeSet, ε₁ = s(e₁, e₂) → e₁.1 = s(a, b) ∨ e₂.1 = s(a, b) :=
          (hexPartner ε₁ hε₁').choose_spec.2
        have h2 : ∀ f₁ f₂ : G.edgeSet, ε₂ = s(f₁, f₂) → f₁.1 = s(a, b) ∨ f₂.1 = s(a, b) := by
          change ∀ f₁ f₂ : G.edgeSet, ε₂ = s(f₁, f₂) →
            f₁.1 = s(a, (hexPartner ε₁ hε₁').choose) ∨ f₂.1 = s(a, (hexPartner ε₁ hε₁').choose)
          rw [heq]
          exact (hexPartner ε₂ hε₂').choose_spec.2
        induction ε₁ with
        | h e₁ e₂ =>
          induction ε₂ with
          | h f₁ f₂ =>
            have hd1 := hdisjOf hε₁'
            have hd2 := hdisjOf hε₂'
            have hu1 : e₁.1.toFinset ∪ e₂.1.toFinset = Q := (Finset.mem_filter.mp hε₁').2
            have hu2 : f₁.1.toFinset ∪ f₂.1.toFinset = Q := (Finset.mem_filter.mp hε₂').2
            have hcomp : ∀ {u₁ u₂ v₁ v₂ : G.edgeSet},
                Disjoint u₁.1.toFinset u₂.1.toFinset → Disjoint v₁.1.toFinset v₂.1.toFinset →
                u₁.1.toFinset ∪ u₂.1.toFinset = Q → v₁.1.toFinset ∪ v₂.1.toFinset = Q →
                u₁.1 = s(a, b) → v₁.1 = s(a, b) → s(u₁, u₂) = s(v₁, v₂) := by
              intro u₁ u₂ v₁ v₂ hdu hdv hu hv hu1 hv1
              have hfst : u₁ = v₁ := Subtype.ext (hu1.trans hv1.symm)
              have hsnd_fin : u₂.1.toFinset = v₂.1.toFinset := by
                have h1' : Q \ u₁.1.toFinset = u₂.1.toFinset := by
                  rw [← hu, Finset.union_sdiff_cancel_left hdu]
                have h2' : Q \ v₁.1.toFinset = v₂.1.toFinset := by
                  rw [← hv, Finset.union_sdiff_cancel_left hdv]
                rw [← h1', ← h2', hfst]
              have hsnd : u₂ = v₂ := Subtype.ext (toFinset_eq_iff_eq.mp hsnd_fin)
              rw [hfst, hsnd]
            rcases h1 e₁ e₂ rfl with he1 | he2 <;> rcases h2 f₁ f₂ rfl with hf1 | hf2
            · exact hcomp hd1 hd2 hu1 hu2 he1 hf1
            · rw [Sym2.eq_swap (a := f₁) (b := f₂)]
              exact hcomp hd1 hd2.symm hu1 (by rw [Finset.union_comm]; exact hu2) he1 hf2
            · rw [Sym2.eq_swap (a := e₁) (b := e₂)]
              exact hcomp hd1.symm hd2 (by rw [Finset.union_comm]; exact hu1) hu2 he2 hf1
            · rw [Sym2.eq_swap (a := e₁) (b := e₂), Sym2.eq_swap (a := f₁) (b := f₂)]
              exact hcomp hd1.symm hd2.symm (by rw [Finset.union_comm]; exact hu1)
                (by rw [Finset.union_comm]; exact hu2) he2 hf2
      have hmaps4 : Set.MapsTo partner (E4.filter fun ε ↦ unionOf ε = Q : Set (Sym2 G.edgeSet))
          (Q.erase a : Set V) := fun ε hε ↦ by
        have hε' : ε ∈ E4.filter fun ε ↦ unionOf ε = Q := hε
        simp only [partner, hε', ↓reduceDIte]
        exact (hexPartner ε hε').choose_spec.1
      calc (E4.filter fun ε ↦ unionOf ε = Q).card
          ≤ (Q.erase a).card := Finset.card_le_card_of_injOn partner hmaps4 hinj4
        _ = 3 := by rw [Finset.card_erase_of_mem haQ, hQcard]
    calc E4.card
        ≤ ((G.cliqueFinset 4).biUnion fun Q ↦ E4.filter fun ε ↦ unionOf ε = Q).card :=
            Finset.card_le_card hE4_sub
      _ ≤ ∑ Q ∈ G.cliqueFinset 4, (E4.filter fun ε ↦ unionOf ε = Q).card := Finset.card_biUnion_le
      _ ≤ ∑ _Q ∈ G.cliqueFinset 4, 3 := Finset.sum_le_sum hfiber4
      _ = 3 * (G.cliqueFinset 4).card := by simp [mul_comm]
  calc (vccGraph G).edgeFinset.card
      ≤ (E3 ∪ E4).card := Finset.card_le_card hcov
    _ ≤ E3.card + E4.card := Finset.card_union_le E3 E4
    _ ≤ 3 * (G.cliqueFinset 3).card + 3 * (G.cliqueFinset 4).card := Nat.add_le_add hE3 hE4

/-- **Theorem 1 (`main.tex:296-304`)**: Let `G = (V, E)` be a finite simple graph with
`n = |V|`, `m = |E|`, and degeneracy `d = G.degeneracy`. Then the Kou et al. transformed graph
`G_{VCC} = (V_{VCC}, E_{VCC})` satisfies:
1. `|V_{VCC}| = m ≤ d * n`,
2. `|E_{VCC}| ≤ 3 * (d choose 2) * m`, and hence `2 * |E_{VCC}| ≤ 3 * d² * m` and
   `|E_{VCC}| ≤ 2 * d² * m`. -/
theorem vccGraph_size_of_degeneracy [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (vccGraph G).Adj] :
    Fintype.card G.edgeSet = G.edgeFinset.card ∧
      Fintype.card G.edgeSet ≤ G.degeneracy * Fintype.card V ∧
      (vccGraph G).edgeFinset.card ≤ 3 * G.degeneracy.choose 2 * G.edgeFinset.card ∧
      (vccGraph G).edgeFinset.card ≤ 2 * G.degeneracy ^ 2 * G.edgeFinset.card := by
  classical
  have hvcard : Fintype.card G.edgeSet = G.edgeFinset.card := by
    rw [← Set.toFinset_card]; rfl
  have hmn : G.edgeFinset.card ≤ G.degeneracy * Fintype.card V :=
    G.isDegenerate_degeneracy_of_finite.card_edgeFinset_le
  have htri : (G.cliqueFinset 3).card ≤ (G.degeneracy - 1) * G.edgeFinset.card := by
    simpa [Nat.choose_one_right] using card_cliqueFinset_add_two_le_degeneracy G 1
  have hquad : (G.cliqueFinset 4).card ≤ (G.degeneracy - 1).choose 2 * G.edgeFinset.card :=
    card_cliqueFinset_add_two_le_degeneracy G 2
  have hbinom : G.degeneracy - 1 + (G.degeneracy - 1).choose 2 = G.degeneracy.choose 2 := by
    cases hd : G.degeneracy with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.choose_one_right]
  have hedge : (vccGraph G).edgeFinset.card ≤ 3 * G.degeneracy.choose 2 * G.edgeFinset.card := by
    calc (vccGraph G).edgeFinset.card
        ≤ 3 * (G.cliqueFinset 3).card + 3 * (G.cliqueFinset 4).card :=
            vccGraph_edgeFinset_le_three_mul_tri_quad G
      _ ≤ 3 * ((G.degeneracy - 1) * G.edgeFinset.card) +
            3 * ((G.degeneracy - 1).choose 2 * G.edgeFinset.card) :=
            Nat.add_le_add (Nat.mul_le_mul_left 3 htri) (Nat.mul_le_mul_left 3 hquad)
      _ = 3 * (G.degeneracy - 1 + (G.degeneracy - 1).choose 2) * G.edgeFinset.card := by
            rw [← mul_assoc, ← mul_assoc, ← Nat.add_mul, ← Nat.mul_add]
      _ = 3 * G.degeneracy.choose 2 * G.edgeFinset.card := by rw [hbinom]
  have hquad_bound : 3 * G.degeneracy.choose 2 ≤ 2 * G.degeneracy ^ 2 := by
    rw [Nat.choose_two_right]
    have hmul : G.degeneracy * (G.degeneracy - 1) ≤ G.degeneracy * G.degeneracy :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hsq : G.degeneracy ^ 2 = G.degeneracy * G.degeneracy := sq G.degeneracy
    omega
  refine ⟨hvcard, hvcard ▸ hmn, hedge, hedge.trans (Nat.mul_le_mul_right _ hquad_bound)⟩

/-- Uniform `O(d² m)` asymptotic corollary of Theorem 1 (`main.tex:296-298`): there exists a
universal constant `C : ℕ` (namely `C = 2`) such that for every finite simple graph `G`,
`|E_{VCC}| ≤ C * d² * m`. -/
theorem vccGraph_edgeFinset_bigO_degeneracy :
    ∃ C : ℕ, ∀ (W : Type*) [Fintype W] (G : SimpleGraph W)
      [DecidableRel G.Adj] [DecidableRel (vccGraph G).Adj],
      (vccGraph G).edgeFinset.card ≤ C * G.degeneracy ^ 2 * G.edgeFinset.card :=
  ⟨2, fun _ _ G _ _ ↦ (vccGraph_size_of_degeneracy G).2.2.2⟩

/-- Average-degree corollary of Theorem 1 (`main.tex:308`): in a finite graph `G` with `n`
vertices, `m` edges, and degeneracy `d`, `2 * m ≤ 2 * d * n` and
`2 * |E_{VCC}| ≤ 3 * d² * |V_{VCC}|`. -/
theorem vccGraph_avgDegree_bound [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (vccGraph G).Adj] :
    2 * G.edgeFinset.card ≤ 2 * G.degeneracy * Fintype.card V ∧
      2 * (vccGraph G).edgeFinset.card ≤ 3 * G.degeneracy ^ 2 * Fintype.card G.edgeSet := by
  obtain ⟨hv, hmn, hedge, _⟩ := vccGraph_size_of_degeneracy G
  have h1 : 2 * G.edgeFinset.card ≤ 2 * G.degeneracy * Fintype.card V := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (hv ▸ hmn)
  have h2 : 2 * (3 * G.degeneracy.choose 2) ≤ 3 * G.degeneracy ^ 2 := by
    have hch : 2 * G.degeneracy.choose 2 = G.degeneracy * (G.degeneracy - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self G.degeneracy).two_dvd
    have hmul : G.degeneracy * (G.degeneracy - 1) ≤ G.degeneracy * G.degeneracy :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hsq : G.degeneracy ^ 2 = G.degeneracy * G.degeneracy := sq G.degeneracy
    omega
  refine ⟨h1, ?_⟩
  calc 2 * (vccGraph G).edgeFinset.card
      ≤ 2 * (3 * G.degeneracy.choose 2 * G.edgeFinset.card) := Nat.mul_le_mul_left 2 hedge
    _ = (2 * (3 * G.degeneracy.choose 2)) * G.edgeFinset.card := (mul_assoc _ _ _).symm
    _ ≤ (3 * G.degeneracy ^ 2) * G.edgeFinset.card := Nat.mul_le_mul_right _ h2
    _ = 3 * G.degeneracy ^ 2 * Fintype.card G.edgeSet := by rw [hv]

end DegeneracyBounds

/-! ### 3. Theorem 2 (`thm:equivalent`, `main.tex:340-348`): Partial ECC / VCC Equivalence -/

section PartialEquivalence

variable {V : Type*}

/-- **Theorem 2 (`thm:equivalent`, `main.tex:340-346`)**: If `𝒞'` is a VCC in `G'_{VCC}`, then
`𝒞 = liftCover 𝒞' = {⋃_{v_{xy} ∈ C'} {x, y} | C' ∈ 𝒞'}` is a set of cliques covering `E'` in `G`
with `|𝒞| ≤ |𝒞'|`. -/
theorem thm_equivalent {G : SimpleGraph V} {E' : Set (Sym2 V)} (hE' : E' ⊆ G.edgeSet)
    {𝒞' : Finset (Finset E')} (h𝒞' : IsVCC (partialVccGraph G E') 𝒞') :
    IsPartialECC G E' (liftCover 𝒞') ∧ (liftCover 𝒞').card ≤ 𝒞'.card := by
  have h𝒞' := isVCC_iff.mp h𝒞'
  refine ⟨isPartialECC_iff.mpr ⟨fun C hC ↦ ?_, fun e he ↦ ?_⟩, card_liftCover_le 𝒞'⟩
  · obtain ⟨C', hC'mem, rfl⟩ := mem_liftCover.mp hC
    exact (obs_same hE' (h𝒞'.1 C' hC'mem)).1
  · obtain ⟨C', hC'mem, heC'⟩ := h𝒞'.2 ⟨e, he⟩
    refine ⟨liftClique C', mem_liftCover.mpr ⟨C', hC'mem, rfl⟩, ?_⟩
    exact (obs_same hE' (h𝒞'.1 C' hC'mem)).2.1 ⟨e, he⟩ heC'

/-- Converse of Theorem 2: lowering any partial ECC `𝒞` of `(G, E')` yields a VCC `lowerCover 𝒞`
of `G'_{VCC}` with `|lowerCover 𝒞| ≤ |𝒞|`. -/
theorem isVCC_lowerCover [Finite V] {G : SimpleGraph V} {E' : Set (Sym2 V)}
    {𝒞 : Finset (Finset V)} (h𝒞 : IsPartialECC G E' 𝒞) :
    IsVCC (partialVccGraph G E') (lowerCover 𝒞) ∧ (lowerCover (E' := E') 𝒞).card ≤ 𝒞.card := by
  have h𝒞 := isPartialECC_iff.mp h𝒞
  refine ⟨isVCC_iff.mpr ⟨fun C' hC' ↦ ?_, fun e ↦ ?_⟩, card_lowerCover_le 𝒞⟩
  · obtain ⟨C, hCmem, rfl⟩ := mem_lowerCover.mp hC'
    exact isClique_lowerClique (h𝒞.1 C hCmem)
  · obtain ⟨C, hCmem, hcov⟩ := h𝒞.2 e.1 e.2
    exact ⟨lowerClique C, mem_lowerCover.mpr ⟨C, hCmem, rfl⟩, mem_lowerClique.mpr hcov⟩

/-- Exact optimum equivalence (`main.tex:348`): for any finite graph `G` and `E' ⊆ E(G)`, the
minimum number of cliques covering `E'` in `G` equals the vertex clique cover number `θ(G'_{VCC})`
of the transformed graph `G'_{VCC}`. -/
theorem partialECCNum_eq_vccNum [Finite V] {G : SimpleGraph V} {E' : Set (Sym2 V)}
    (hE' : E' ⊆ G.edgeSet) :
    partialECCNum G E' = vccNum (partialVccGraph G E') := by
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒞', h𝒞'⟩ := exists_isMinVCC (partialVccGraph G E')
    obtain ⟨hECC, hcard⟩ := thm_equivalent hE' h𝒞'.isVCC
    calc partialECCNum G E'
        ≤ (liftCover 𝒞').card := hECC.partialECCNum_le
      _ ≤ 𝒞'.card := Nat.cast_le.mpr hcard
      _ = vccNum (partialVccGraph G E') := h𝒞'.card_eq_vccNum
  · obtain ⟨𝒞, h𝒞⟩ := exists_isMinPartialECC hE'
    obtain ⟨hVCC, hcard⟩ := isVCC_lowerCover h𝒞.isPartialECC
    calc vccNum (partialVccGraph G E')
        ≤ (lowerCover (E' := E') 𝒞).card := hVCC.vccNum_le
      _ ≤ 𝒞.card := Nat.cast_le.mpr hcard
      _ = partialECCNum G E' := h𝒞.card_eq_partialECCNum

/-- Full Kou et al. optimum equivalence (`main.tex:282`): `θ_E(G) = θ(G_{VCC})`. -/
theorem eccNum_eq_vccNum_vccGraph [Finite V] (G : SimpleGraph V) :
    eccNum G = vccNum (vccGraph G) := by
  rw [eccNum_eq_partialECCNum]
  exact partialECCNum_eq_vccNum (Set.Subset.rfl : G.edgeSet ⊆ G.edgeSet)

/-- Minimum-cover correspondence (`main.tex:348`): if `𝒞'` is a **minimum** VCC of `G'_{VCC}`,
then `liftCover 𝒞'` is a minimum partial ECC of `(G, E')` with `|liftCover 𝒞'| = |𝒞'|` (and
`liftClique` is injective on `𝒞'`). -/
theorem thm_equivalent_min [Finite V] {G : SimpleGraph V} {E' : Set (Sym2 V)}
    (hE' : E' ⊆ G.edgeSet) {𝒞' : Finset (Finset E')} (h𝒞' : IsMinVCC (partialVccGraph G E') 𝒞') :
    IsMinPartialECC G E' (liftCover 𝒞') ∧ (liftCover 𝒞').card = 𝒞'.card := by
  obtain ⟨hECC, hle⟩ := thm_equivalent hE' h𝒞'.isVCC
  have hge_enat : (𝒞'.card : ℕ∞) ≤ (liftCover 𝒞').card := by
    rw [h𝒞'.card_eq_vccNum, ← partialECCNum_eq_vccNum hE']
    exact hECC.partialECCNum_le
  have hcard_eq : (liftCover 𝒞').card = 𝒞'.card := le_antisymm hle (Nat.cast_le.mp hge_enat)
  refine ⟨isMinPartialECC_iff_card_eq_partialECCNum.mpr ⟨hECC, ?_⟩, hcard_eq⟩
  rw [hcard_eq, h𝒞'.card_eq_vccNum, partialECCNum_eq_vccNum hE']

/-- Formalization note witness (`main.tex:348`): for a **non-minimum** VCC `𝒞'` of `G'_{VCC}`,
two distinct cliques in `𝒞'` can lift to the same clique in `G`, yielding `|liftCover 𝒞'| < |𝒞'|`
(here on `K₃` with `|𝒞'| = 2` and `|liftCover 𝒞'| = 1`). -/
theorem counterexample_nonmin_vcc_card_lt :
    ∃ (G : SimpleGraph (Fin 3)) (𝒞' : Finset (Finset G.edgeSet)),
      IsVCC (vccGraph G) 𝒞' ∧ (liftCover 𝒞').card < 𝒞'.card := by
  classical
  let G : SimpleGraph (Fin 3) := ⊤
  let e01 : G.edgeSet := ⟨s(0, 1), by decide⟩
  let e12 : G.edgeSet := ⟨s(1, 2), by decide⟩
  let e02 : G.edgeSet := ⟨s(0, 2), by decide⟩
  let C1 : Finset G.edgeSet := {e01, e12}
  let C2 : Finset G.edgeSet := {e12, e02}
  let 𝒞' : Finset (Finset G.edgeSet) := {C1, C2}
  have hC1neC2 : C1 ≠ C2 := by
    intro h
    have hmem : e01 ∈ C2 := h ▸ Finset.mem_insert_self e01 {e12}
    simp only [C2, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, e01, e12, e02] at hmem
    rcases hmem with h1 | h2
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
  have hcard' : 𝒞'.card = 2 := Finset.card_pair hC1neC2
  have hlift1 : liftClique C1 = Finset.univ := by
    ext x
    simp only [mem_liftClique, Finset.mem_univ, iff_true, C1, Finset.mem_insert,
      Finset.mem_singleton, e01, e12]
    fin_cases x
    · exact ⟨e01, Or.inl rfl, by simp [e01]⟩
    · exact ⟨e01, Or.inl rfl, by simp [e01]⟩
    · exact ⟨e12, Or.inr rfl, by simp [e12]⟩
  have hlift2 : liftClique C2 = Finset.univ := by
    ext x
    simp only [mem_liftClique, Finset.mem_univ, iff_true, C2, Finset.mem_insert,
      Finset.mem_singleton, e12, e02]
    fin_cases x
    · exact ⟨e02, Or.inr rfl, by simp [e02]⟩
    · exact ⟨e12, Or.inl rfl, by simp [e12]⟩
    · exact ⟨e12, Or.inl rfl, by simp [e12]⟩
  have hliftCov : liftCover 𝒞' = {Finset.univ} := by
    ext C
    simp only [mem_liftCover, 𝒞', Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨D, rfl | rfl, rfl⟩
      · exact hlift1
      · exact hlift2
    · rintro rfl
      exact ⟨C1, Or.inl rfl, hlift1⟩
  refine ⟨G, 𝒞', isVCC_iff.mpr ⟨fun D _ ↦ ?_, fun e ↦ ?_⟩, ?_⟩
  · intro x _ y _ hne
    exact ⟨hne, IsClique.top _⟩
  · rcases e with ⟨e, he⟩
    induction e with
    | h a b =>
      have hab : a ≠ b := he
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · exact ⟨C1, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
      · exact ⟨C2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      · refine ⟨C1, Finset.mem_insert_self _ _, ?_⟩
        convert Finset.mem_insert_self e01 {e12} using 1
        exact Subtype.ext Sym2.eq_swap
      · exact (hab rfl).elim
      · exact ⟨C1, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      · refine ⟨C2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
        convert Finset.mem_insert_of_mem (Finset.mem_singleton_self e02) using 1
        exact Subtype.ext Sym2.eq_swap
      · refine ⟨C1, Finset.mem_insert_self _ _, ?_⟩
        convert Finset.mem_insert_of_mem (Finset.mem_singleton_self e12) using 1
        exact Subtype.ext Sym2.eq_swap
      · exact (hab rfl).elim
  · rw [hliftCov, Finset.card_singleton, hcard']; omega

end PartialEquivalence

/-! ### 4. Structural Degree-2 Contrast Between `G_{VCC}` and `G'_{VCC}` (`main.tex:487-488`) -/

section DegreeTwoContrast

variable {V : Type*}

/-- **Section 5.2.2 remark (`main.tex:487`)**: In Kou et al.'s full transformed graph `G_{VCC}`,
no vertex has degree 2 with non-adjacent neighbors (edges forming a triangle or 4-clique in `G`
form a triangle or 6-clique in `G_{VCC}`). -/
theorem not_exists_deg_two_nonadj_neighbors_vccGraph (G : SimpleGraph V) :
    ¬ ∃ (e e₁ e₂ : G.edgeSet), e₁ ≠ e₂ ∧ ¬ (vccGraph G).Adj e₁ e₂ ∧
      (vccGraph G).neighborSet e = {e₁, e₂} := by
  classical
  rintro ⟨e, e₁, e₂, he₁₂, hnadj, hnb⟩
  have h1mem : e₁ ∈ (vccGraph G).neighborSet e := hnb.symm ▸ Set.mem_insert e₁ {e₂}
  have hadj1 : (vccGraph G).Adj e e₁ := h1mem
  rcases (obs_triquad hadj1.ne).mp hadj1 with ⟨⟨a, hae, ha1⟩, htri⟩ | ⟨hdisj, hquad⟩
  · -- Case 1: e and e₁ share vertex `a` and form a triangle {a, b, c}.
    obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hae
    obtain ⟨c, hc⟩ := Sym2.mem_iff_exists.mp ha1
    have hbc_ne : b ≠ c := fun h ↦ hadj1.ne (Subtype.ext (by rw [hb, hc, h]))
    have hb_in : b ∈ e.1.toFinset ∪ e₁.1.toFinset :=
      Finset.mem_union_left _ (Sym2.mem_toFinset.mpr (hb ▸ Sym2.mem_iff.mpr (Or.inr rfl)))
    have hc_in : c ∈ e.1.toFinset ∪ e₁.1.toFinset :=
      Finset.mem_union_right _ (Sym2.mem_toFinset.mpr (hc ▸ Sym2.mem_iff.mpr (Or.inr rfl)))
    have hbc_adj : G.Adj b c := htri.isClique hb_in hc_in hbc_ne
    let e₃ : G.edgeSet := ⟨s(b, c), hbc_adj⟩
    have ha_ne_b : a ≠ b := by have := e.2; rw [hb] at this; exact this.ne
    have ha_ne_c : a ≠ c := by have := e₁.2; rw [hc] at this; exact this.ne
    have he₃_ne_e : e₃ ≠ e := fun h ↦ by
      have hval : s(b, c) = e.1 := congrArg Subtype.val h
      have hm : a ∈ s(b, c) := hval ▸ hae
      rcases Sym2.mem_iff.mp hm with h1 | h2
      · exact ha_ne_b h1
      · exact ha_ne_c h2
    have he₃_ne_e₁ : e₃ ≠ e₁ := fun h ↦ by
      have hval : s(b, c) = e₁.1 := congrArg Subtype.val h
      have hm : a ∈ s(b, c) := hval ▸ ha1
      rcases Sym2.mem_iff.mp hm with h1 | h2
      · exact ha_ne_b h1
      · exact ha_ne_c h2
    have he₃_in_tri : CoversEdge ((e.1.toFinset ∪ e₁.1.toFinset : Finset V) : Set V) e₃.1 :=
      coversEdge_mk.mpr ⟨Finset.mem_coe.mpr hb_in, Finset.mem_coe.mpr hc_in⟩
    have he_in_tri : CoversEdge ((e.1.toFinset ∪ e₁.1.toFinset : Finset V) : Set V) e.1 :=
      coversEdge_iff.mpr fun v hv ↦
        Finset.mem_coe.mpr (Finset.mem_union_left _ (Sym2.mem_toFinset.mpr hv))
    have he₁_in_tri : CoversEdge ((e.1.toFinset ∪ e₁.1.toFinset : Finset V) : Set V) e₁.1 :=
      coversEdge_iff.mpr fun v hv ↦
        Finset.mem_coe.mpr (Finset.mem_union_right _ (Sym2.mem_toFinset.mpr hv))
    have hadj_e_e₃ : (vccGraph G).Adj e e₃ :=
      partialVccGraph_adj_iff_exists_clique.mpr
        ⟨he₃_ne_e.symm, _, htri.isClique, he_in_tri, he₃_in_tri⟩
    have he₃_mem : e₃ ∈ ({e₁, e₂} : Set G.edgeSet) := hnb ▸ hadj_e_e₃
    rcases he₃_mem with h1 | rfl
    · exact he₃_ne_e₁ h1
    · exact hnadj (partialVccGraph_adj_iff_exists_clique.mpr
        ⟨he₁₂, _, htri.isClique, he₁_in_tri, he₃_in_tri⟩)
  · -- Case 2: e and e₁ are disjoint and form a 4-clique, giving ≥ 4 other edges adjacent to e.
    obtain ⟨x, y, hxy⟩ : ∃ x y, e.1 = s(x, y) := Sym2.exists.mp ⟨e.1, rfl⟩
    obtain ⟨w, z, hwz⟩ : ∃ w z, e₁.1 = s(w, z) := Sym2.exists.mp ⟨e₁.1, rfl⟩
    have hmemU : ∀ v, v = x ∨ v = y ∨ v = w ∨ v = z → v ∈ e.1.toFinset ∪ e₁.1.toFinset := by
      intro v hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Sym2.mem_toFinset.mpr (hxy ▸ Sym2.mem_iff.mpr (Or.inl rfl)))
      · exact Finset.mem_union_left _ (Sym2.mem_toFinset.mpr (hxy ▸ Sym2.mem_iff.mpr (Or.inr rfl)))
      · exact Finset.mem_union_right _ (Sym2.mem_toFinset.mpr (hwz ▸ Sym2.mem_iff.mpr (Or.inl rfl)))
      · exact Finset.mem_union_right _ (Sym2.mem_toFinset.mpr (hwz ▸ Sym2.mem_iff.mpr (Or.inr rfl)))
    have hdisj' : ∀ a ∈ e.1.toFinset, a ∉ e₁.1.toFinset :=
      Finset.disjoint_left.mp hdisj
    have hxw : x ≠ w := fun h ↦ hdisj' x (Sym2.mem_toFinset.mpr (hxy ▸ by simp))
      (Sym2.mem_toFinset.mpr (hwz ▸ by simp [h]))
    have hxz : x ≠ z := fun h ↦ hdisj' x (Sym2.mem_toFinset.mpr (hxy ▸ by simp))
      (Sym2.mem_toFinset.mpr (hwz ▸ by simp [h]))
    have hyw : y ≠ w := fun h ↦ hdisj' y (Sym2.mem_toFinset.mpr (hxy ▸ by simp))
      (Sym2.mem_toFinset.mpr (hwz ▸ by simp [h]))
    have hyz : y ≠ z := fun h ↦ hdisj' y (Sym2.mem_toFinset.mpr (hxy ▸ by simp))
      (Sym2.mem_toFinset.mpr (hwz ▸ by simp [h]))
    have hwz_ne : w ≠ z := by have := e₁.2; rw [hwz] at this; exact this.ne
    have hxy_ne : x ≠ y := by have := e.2; rw [hxy] at this; exact this.ne
    let exw : G.edgeSet := ⟨s(x, w), hquad.isClique (hmemU x (by tauto)) (hmemU w (by tauto)) hxw⟩
    let exz : G.edgeSet := ⟨s(x, z), hquad.isClique (hmemU x (by tauto)) (hmemU z (by tauto)) hxz⟩
    have hcov_e : CoversEdge ((e.1.toFinset ∪ e₁.1.toFinset : Finset V) : Set V) e.1 :=
      coversEdge_iff.mpr fun v hv ↦
        Finset.mem_coe.mpr (Finset.mem_union_left _ (Sym2.mem_toFinset.mpr hv))
    have hmem_nb : ∀ f : G.edgeSet, f ≠ e →
        CoversEdge ((e.1.toFinset ∪ e₁.1.toFinset : Finset V) : Set V) f.1 →
        f = e₁ ∨ f = e₂ := fun f hfe hcovf ↦ by
      have hadj : f ∈ (vccGraph G).neighborSet e :=
        partialVccGraph_adj_iff_exists_clique.mpr ⟨hfe.symm, _, hquad.isClique, hcov_e, hcovf⟩
      rw [hnb] at hadj
      exact hadj
    have hexw_ne_e : exw ≠ e := fun h ↦ by
      have hval := congrArg Subtype.val h; rw [hxy] at hval
      rcases Sym2.eq_iff.mp hval with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hyw h2.symm
      · exact hxy_ne h1
    have hexz_ne_e : exz ≠ e := fun h ↦ by
      have hval := congrArg Subtype.val h; rw [hxy] at hval
      rcases Sym2.eq_iff.mp hval with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hyz h2.symm
      · exact hxy_ne h1
    have hexw_ne_e₁ : exw ≠ e₁ := fun h ↦ by
      have hval := congrArg Subtype.val h; rw [hwz] at hval
      rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxw h1
      · exact hxz h1
    have hexz_ne_e₁ : exz ≠ e₁ := fun h ↦ by
      have hval := congrArg Subtype.val h; rw [hwz] at hval
      rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxw h1
      · exact hxz h1
    have hexw_ne_exz : exw ≠ exz := fun h ↦ by
      have hval := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hval with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hwz_ne h2
      · exact hxz h1
    have h1 := hmem_nb exw hexw_ne_e
      (coversEdge_mk.mpr ⟨Finset.mem_coe.mpr (hmemU x (by tauto)),
        Finset.mem_coe.mpr (hmemU w (by tauto))⟩)
    have h2 := hmem_nb exz hexz_ne_e
      (coversEdge_mk.mpr ⟨Finset.mem_coe.mpr (hmemU x (by tauto)),
        Finset.mem_coe.mpr (hmemU z (by tauto))⟩)
    have hxw2 : exw = e₂ := h1.resolve_left hexw_ne_e₁
    have hxz2 : exz = e₂ := h2.resolve_left hexz_ne_e₁
    exact hexw_ne_exz (hxw2.trans hxz2.symm)

/-- **Section 5.2.2 witness (`main.tex:488`, Figure 6b)**: With covered edges excluded, `G'_{VCC}`
can contain a foldable degree-2 vertex with non-adjacent neighbors (witnessed on the 4-vertex
diamond graph with 3 uncovered edges). -/
theorem exists_deg_two_nonadj_neighbors_partialVccGraph :
    ∃ (G : SimpleGraph (Fin 4)) (E' : Set (Sym2 (Fin 4))) (_ : E' ⊆ G.edgeSet)
      (e e₁ e₂ : E'), IsFoldableDegTwo (partialVccGraph G E') e e₁ e₂ := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ a ≠ b ∧ ¬ (a = 2 ∧ b = 3) ∧ ¬ (a = 3 ∧ b = 2)
      symm := ⟨fun a b ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, fun ⟨hb, ha⟩ ↦ h2 ⟨ha, hb⟩,
        fun ⟨hb, ha⟩ ↦ h1 ⟨ha, hb⟩⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let E' : Set (Sym2 (Fin 4)) := {s(0, 1), s(0, 2), s(0, 3)}
  have hE' : E' ⊆ G.edgeSet := by
    intro e he
    rcases he with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  let e0 : E' := ⟨s(0, 1), Or.inl rfl⟩
  let e1 : E' := ⟨s(0, 2), Or.inr (Or.inl rfl)⟩
  let e2 : E' := ⟨s(0, 3), Or.inr (Or.inr rfl)⟩
  have he12 : e1 ≠ e2 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hne01 : e0 ≠ e1 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hne02 : e0 ≠ e2 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hnadj12 : ¬ (partialVccGraph G E').Adj e1 e2 := fun ⟨_, hcl⟩ ↦ by
    have h2 : (2 : Fin 4) ∈ {v : Fin 4 | v ∈ e1.1 ∨ v ∈ e2.1} := Or.inl (by simp [e1])
    have h3 : (3 : Fin 4) ∈ {v : Fin 4 | v ∈ e1.1 ∨ v ∈ e2.1} := Or.inr (by simp [e2])
    have hadj := hcl h2 h3 (by decide)
    exact hadj.2.1 ⟨rfl, rfl⟩
  have hadj01 : (partialVccGraph G E').Adj e0 e1 := by
    refine ⟨hne01, fun a ha b hb hne ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, e0, e1, Sym2.mem_iff] at ha hb
    rcases ha with (rfl | rfl) | (rfl | rfl) <;> rcases hb with (rfl | rfl) | (rfl | rfl) <;>
      first | exact (hne rfl).elim | exact ⟨by decide, by decide, by decide⟩
  have hadj02 : (partialVccGraph G E').Adj e0 e2 := by
    refine ⟨hne02, fun a ha b hb hne ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, e0, e2, Sym2.mem_iff] at ha hb
    rcases ha with (rfl | rfl) | (rfl | rfl) <;> rcases hb with (rfl | rfl) | (rfl | rfl) <;>
      first | exact (hne rfl).elim | exact ⟨by decide, by decide, by decide⟩
  have hnb0 : (partialVccGraph G E').neighborSet e0 = {e1, e2} := by
    ext x
    simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hadj
      rcases x with ⟨ex, hex⟩
      rcases hex with rfl | rfl | rfl
      · exact (hadj.ne rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact hadj01
      · exact hadj02
  have hmem_nb12 : ∀ x : E', x ∈ (partialVccGraph G E').neighborSet e1 ∪
      (partialVccGraph G E').neighborSet e2 → x = e0 := by
    rintro ⟨ex, hex⟩ hx
    rcases hex with rfl | rfl | rfl
    · rfl
    · exfalso; rcases hx with h1 | h2
      · exact h1.1 rfl
      · exact hnadj12 h2.symm
    · exfalso; rcases hx with h1 | h2
      · exact hnadj12 h1
      · exact h2.1 rfl
  have hcross : AreCrossingIndependent (partialVccGraph G E') e1 e2 :=
    areCrossingIndependent_iff.mpr fun x y hxy hx hy ↦ by
      have hx0 : x = e0 := hmem_nb12 x hx
      have hy0 : y = e0 := hmem_nb12 y hy
      exact (hxy.ne (hx0.trans hy0.symm)).elim
  exact ⟨G, E', hE', e0, e1, e2, isFoldableDegTwo_iff.mpr ⟨he12, hnadj12, hnb0, hcross⟩⟩

end DegreeTwoContrast

end Papers.arxiv_2306_17804
