module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Julien Portier, "Bounds for the
   competition-independence game on trees", arXiv:2303.09993, https://arxiv.org/abs/2303.09993,
   DOI: https://doi.org/10.1016/j.disc.2023.113827. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09993.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card

/-!
# Local Sweller Move Existence Lemmas on Forests (`arXiv:2303.09993`, §3.1)

Formalizes the forest neighborhood/edge decompositions (`isAcyclic_deleteClosedNeighborhood`),
4- and 6-cycle exclusion bounds (`ncard_neighborSet_inter_neighborSet_le_one`,
`ncard_neighbors_with_common_neighbor_le_one`) between
$F_{i-1}^D$ and $F_i^S = F_{i-1}^D - N[w_i^S]$, Lemmas 3.4, 3.5, and 3.6(1)–(6), and
leaf/isolated-vertex existence on nonempty finite forests (`arXiv:2303.09993`, `main.tex` lines
201–283 and 430), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_09993

open SimpleGraph

section ForestDecomposition
variable {V : Type*}

private lemma path_support_eq {G : SimpleGraph V} (hAcyc : G.IsAcyclic) {u v : V}
    {p₁ p₂ : G.Walk u v} (hp₁ : p₁.support.Nodup) (hp₂ : p₂.support.Nodup) :
    p₁.support = p₂.support :=
  congrArg (fun q : G.Path u v ↦ q.1.support)
    ((hAcyc.subsingleton_path u v).elim ⟨p₁, .mk' hp₁⟩ ⟨p₂, .mk' hp₂⟩)

private lemma ncard_le_one_of_subsingleton [Finite V] {s : Set V} (hs : s.Subsingleton) :
    s.ncard ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact (Set.ncard_le_ncard (fun y hy ↦ Set.mem_singleton_iff.mpr (hs hy hx))
      (Set.toFinite {x})).trans_eq (Set.ncard_singleton x)

/-- Deleting the closed neighborhood of any vertex in an acyclic graph preserves acyclicity. -/
theorem isAcyclic_deleteClosedNeighborhood {G : SimpleGraph V} (hAcyc : G.IsAcyclic) (u : V) :
    (G.deleteClosedNeighborhood u).IsAcyclic := by
  rw [G.deleteClosedNeighborhood_def]; exact hAcyc.induce _

/-- In an acyclic graph, the open neighborhood of any vertex is an independent set. -/
theorem isIndepSet_neighborSet_of_isAcyclic {G : SimpleGraph V} (hAcyc : G.IsAcyclic) (u : V) :
    G.IsIndepSet (G.neighborSet u) := by
  intro y₁ hy₁ y₂ hy₂ hne hadj; rw [mem_neighborSet] at hy₁ hy₂
  have hsup := path_support_eq hAcyc (p₁ := .cons hy₂ .nil) (p₂ := .cons hy₁ (.cons hadj .nil))
    (by simp [G.ne_of_adj hy₂]) (by simp [G.ne_of_adj hy₁, G.ne_of_adj hy₂, hne])
  simp at hsup

private lemma ncard_neighborSet_sdiff_singleton [Finite V] (G : SimpleGraph V) {u y : V}
    (hy : y ∈ G.neighborSet u) :
    (G.neighborSet y \ {u}).ncard = (G.neighborSet y).ncard - 1 := by
  have huy : u ∈ G.neighborSet y := hy.symm
  have h := Set.ncard_sdiff_singleton_add_one huy (Set.toFinite _); omega

/-- In a finite acyclic graph, the edges removed by playing `u` equal `|N(u)|` plus the sum of
`(|N(y)| - 1)` over all neighbors `y` of `u`. -/
theorem removedEdges_eq_ncard_neighborSet_add_sum [Finite V] {G : SimpleGraph V}
    (hAcyc : G.IsAcyclic) (u : V) :
    removedEdges G u = (G.neighborSet u).ncard +
      ∑ y ∈ (G.neighborSet u).toFinite.toFinset, ((G.neighborSet y).ncard - 1) := by
  classical
  let _ := Fintype.ofFinite V
  rw [removedEdges_eq_ncard_incidentEdges]
  let E₁ : Set (Sym2 V) := {e ∈ G.edgeSet | u ∈ e}
  let E₂ : Set (Sym2 V) := {e ∈ G.edgeSet | u ∉ e ∧ ∃ y ∈ G.neighborSet u, y ∈ e}
  have hpart : {e ∈ G.edgeSet | ∃ v ∈ G.closedNeighborSet u, v ∈ e} = E₁ ∪ E₂ := by
    ext e; simp only [E₁, E₂, Set.mem_sep_iff, Set.mem_union, mem_closedNeighborSet]
    refine ⟨?_, fun h ↦ h.elim (fun ⟨he, hue⟩ ↦ ⟨he, u, Or.inl rfl, hue⟩)
      (fun ⟨he, _, y, hy, hye⟩ ↦ ⟨he, y, Or.inr hy, hye⟩)⟩
    rintro ⟨he, v, rfl | hv, hve⟩
    · exact Or.inl ⟨he, hve⟩
    · exact if hue : u ∈ e then Or.inl ⟨he, hue⟩ else Or.inr ⟨he, hue, v, hv, hve⟩
  have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2.1 h₁.2
  rw [hpart, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  have hE₁ : E₁.ncard = (G.neighborSet u).ncard := by
    let f : G.neighborSet u → Sym2 V := fun y ↦ s(u, y.1)
    have hinj : Function.Injective f := fun y₁ y₂ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h₁, _⟩
      · exact Subtype.ext h
      · have hyu : y₂.1 ∈ G.neighborSet u := y₂.2
        rw [← h₁] at hyu; exact absurd hyu G.notMem_neighborSet_self
    have hrng : Set.range f = E₁ := by
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [f, E₁, Set.mem_range, Subtype.exists, mem_neighborSet, Set.mem_sep_iff,
        mem_edgeSet, Sym2.mem_iff, Sym2.eq_iff]
      refine ⟨fun ⟨_, huy, h⟩ ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ ⟨huy, Or.inl rfl⟩)
        (fun ⟨rfl, rfl⟩ ↦ ⟨huy.symm, Or.inr rfl⟩), ?_⟩
      rintro ⟨hab, rfl | rfl⟩
      · exact ⟨b, hab, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨a, hab.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [← hrng, Set.ncard_range_of_injective hinj, Nat.card_coe_set_eq]
  have hE₂ : E₂.ncard =
      ∑ y ∈ (G.neighborSet u).toFinite.toFinset, ((G.neighborSet y).ncard - 1) := by
    have hindep := isIndepSet_neighborSet_of_isAcyclic hAcyc u
    let g : (Σ y : G.neighborSet u, ↑(G.neighborSet y.1 \ {u})) → Sym2 V :=
      fun p ↦ s(p.1.1, p.2.1)
    have hinj : Function.Injective g := by
      rintro ⟨y₁, a₁⟩ ⟨y₂, a₂⟩ heq
      rcases Sym2.eq_iff.mp heq with ⟨hy, ha⟩ | ⟨hya, _⟩
      · cases Subtype.ext hy; exact congrArg (Sigma.mk y₁) (Subtype.ext ha)
      · have hy₁u : y₁.1 ∈ G.neighborSet u := y₁.2; rw [hya] at hy₁u
        exact absurd hy₁u (fun hp ↦ hindep y₂.2 hp (G.ne_of_adj a₂.2.1) a₂.2.1)
    have hrng : Set.range g = E₂ := by
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [g, E₂, Set.mem_range, Set.mem_sep_iff, mem_edgeSet, Sym2.mem_iff, not_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨y, c⟩, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨c.2.1, ⟨G.ne_of_adj y.2, Ne.symm c.2.2⟩, y.1, y.2, Or.inl rfl⟩
        · exact ⟨c.2.1.symm, ⟨Ne.symm c.2.2, G.ne_of_adj y.2⟩, y.1, y.2, Or.inr rfl⟩
      · rintro ⟨hab, ⟨hua, hub⟩, y, hy, rfl | rfl⟩
        · exact ⟨⟨⟨y, hy⟩, ⟨b, hab, Ne.symm hub⟩⟩, rfl⟩
        · exact ⟨⟨⟨y, hy⟩, ⟨a, hab.symm, Ne.symm hua⟩⟩, Sym2.eq_swap⟩
    rw [← hrng, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hconv : ∀ y : G.neighborSet u,
        Fintype.card ↑(G.neighborSet y.1 \ {u}) = (G.neighborSet y.1).ncard - 1 := fun y ↦ by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        ncard_neighborSet_sdiff_singleton G y.2]
    simp_rw [hconv]
    exact Finset.sum_bij (fun (y : G.neighborSet u) _ ↦ y.1)
      (fun y _ ↦ (G.neighborSet u).toFinite.mem_toFinset.mpr y.2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, (G.neighborSet u).toFinite.mem_toFinset.mp hy⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hE₁, hE₂]

/-- If playing `u` removes `1 + l` vertices and `l + p` edges with `l = 0`, then `p = 0`. -/
theorem eq_zero_of_removedVertices_eq_one_add_zero [Finite V] {G : SimpleGraph V} {u : V}
    {l p : ℕ} (hv : removedVertices G u = 1 + l) (he : removedEdges G u = l + p)
    (hl : l = 0) : p = 0 := by
  subst hl
  have he0 := removedEdges_eq_zero_of_isIsolated
    ((removedVertices_eq_one_iff_isIsolated G u).mp hv)
  omega
end ForestDecomposition

section CycleExclusion
variable {V : Type*}

private abbrev ResVerts (G : SimpleGraph V) (wS : V) : Type _ :=
  {v : V // v ∉ G.closedNeighborSet wS}

private abbrev resNbr (G : SimpleGraph V) (wS : V) (z : ResVerts G wS) : Set (ResVerts G wS) :=
  (G.deleteClosedNeighborhood wS).neighborSet z

private lemma ne_of_notMem_closed {G : SimpleGraph V} {wS z x : V}
    (hz : z ∉ G.closedNeighborSet wS) (hx : x ∈ G.closedNeighborSet wS) : z ≠ x := by
  rintro rfl; exact hz hx

/-- For `z` outside `N_G[wS]`, neighbors of `z` in `N_G[wS]` are common neighbors with `wS`. -/
theorem ncard_closedNeighborSet_sep_adj_eq {G : SimpleGraph V} (wS : V)
    (z : {v : V // v ∉ G.closedNeighborSet wS}) :
    {x : V | x ∈ G.closedNeighborSet wS ∧ G.Adj z.1 x} =
      G.neighborSet z.1 ∩ G.neighborSet wS := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_closedNeighborSet, mem_neighborSet]
  refine ⟨?_, fun ⟨hzx, hwx⟩ ↦ ⟨Or.inr hwx, hzx⟩⟩
  rintro ⟨rfl | hwx, hzx⟩
  · exact absurd (Or.inr hzx.symm) z.2
  · exact ⟨hzx, hwx⟩

private lemma subsingleton_neighborSet_inter {G : SimpleGraph V} (hAcyc : G.IsAcyclic) (wS : V)
    (z : ResVerts G wS) : (G.neighborSet z.1 ∩ G.neighborSet wS).Subsingleton := by
  rintro x₁ ⟨hzx₁, hwx₁⟩ x₂ ⟨hzx₂, hwx₂⟩; rw [mem_neighborSet] at hzx₁ hwx₁ hzx₂ hwx₂
  have hzw := ne_of_notMem_closed z.2 (G.self_mem_closedNeighborSet wS)
  have hsup := path_support_eq hAcyc
    (p₁ := .cons hzx₁ (.cons hwx₁.symm .nil)) (p₂ := .cons hzx₂ (.cons hwx₂.symm .nil))
    (by simp [G.ne_of_adj hzx₁, G.ne_of_adj hwx₁.symm, hzw])
    (by simp [G.ne_of_adj hzx₂, G.ne_of_adj hwx₂.symm, hzw])
  simp only [Walk.support_cons, List.cons.injEq] at hsup; exact hsup.2.1

/-- Four-cycle exclusion: `z` outside `N_G[wS]` shares at most one neighbor with `wS`. -/
theorem ncard_neighborSet_inter_neighborSet_le_one [Finite V] {G : SimpleGraph V}
    (hAcyc : G.IsAcyclic) (wS : V) (z : {v : V // v ∉ G.closedNeighborSet wS}) :
    (G.neighborSet z.1 ∩ G.neighborSet wS).ncard ≤ 1 := by
  exact ncard_le_one_of_subsingleton (subsingleton_neighborSet_inter hAcyc wS z)

private lemma subsingleton_neighbors_common {G : SimpleGraph V} (hAcyc : G.IsAcyclic) (wS : V)
    (wD : ResVerts G wS) :
    {y : ResVerts G wS | (G.deleteClosedNeighborhood wS).Adj wD y ∧
      (G.neighborSet y.1 ∩ G.neighborSet wS).Nonempty}.Subsingleton := by
  rintro y₁ ⟨hadj₁, x₁, hyx₁, hwx₁⟩ y₂ ⟨hadj₂, x₂, hyx₂, hwx₂⟩
  rw [deleteClosedNeighborhood_adj] at hadj₁ hadj₂; rw [mem_neighborSet] at hyx₁ hwx₁ hyx₂ hwx₂
  have hwin := G.self_mem_closedNeighborSet wS
  have hnodup₁ : (Walk.cons hadj₁ (.cons hyx₁ (.cons hwx₁.symm .nil))).support.Nodup := by
    simp [G.ne_of_adj hadj₁, ne_of_notMem_closed wD.2 (Or.inr hwx₁),
      ne_of_notMem_closed wD.2 hwin, G.ne_of_adj hyx₁, ne_of_notMem_closed y₁.2 hwin,
      G.ne_of_adj hwx₁.symm]
  have hnodup₂ : (Walk.cons hadj₂ (.cons hyx₂ (.cons hwx₂.symm .nil))).support.Nodup := by
    simp [G.ne_of_adj hadj₂, ne_of_notMem_closed wD.2 (Or.inr hwx₂),
      ne_of_notMem_closed wD.2 hwin, G.ne_of_adj hyx₂, ne_of_notMem_closed y₂.2 hwin,
      G.ne_of_adj hwx₂.symm]
  have hsup := path_support_eq hAcyc hnodup₁ hnodup₂
  simp only [Walk.support_cons, List.cons.injEq] at hsup; exact Subtype.ext hsup.2.1

/-- Four- and six-cycle exclusion: at most one neighbor `y` of `wD` in `G - N_G[wS]` can share a
neighbor with `wS` in `G`. -/
theorem ncard_neighbors_with_common_neighbor_le_one [Finite V] {G : SimpleGraph V}
    (hAcyc : G.IsAcyclic) (wS : V) (wD : {v : V // v ∉ G.closedNeighborSet wS}) :
    {y : {v : V // v ∉ G.closedNeighborSet wS} |
      (G.deleteClosedNeighborhood wS).Adj wD y ∧
        (G.neighborSet y.1 ∩ G.neighborSet wS).Nonempty}.ncard ≤ 1 := by
  exact ncard_le_one_of_subsingleton (subsingleton_neighbors_common hAcyc wS wD)

private lemma ncard_neighborSet_eq_add [Finite V] {G : SimpleGraph V} (wS : V)
    (z : ResVerts G wS) :
    (G.neighborSet z.1).ncard = (resNbr G wS z).ncard +
      (G.neighborSet z.1 ∩ G.neighborSet wS).ncard := by
  have heq : G.neighborSet z.1 =
      (Subtype.val '' resNbr G wS z) ∪ (G.neighborSet z.1 ∩ G.neighborSet wS) := by
    ext v; simp only [resNbr, Set.mem_union, Set.mem_image, mem_neighborSet,
      deleteClosedNeighborhood_adj, Set.mem_inter_iff]
    refine ⟨fun hzv ↦ ?_, fun h ↦ h.elim (fun ⟨⟨_, _⟩, hzx, hveq⟩ ↦ hveq ▸ hzx) And.left⟩
    by_cases hv : v ∈ G.closedNeighborSet wS
    · have hmem : v ∈ {x : V | x ∈ G.closedNeighborSet wS ∧ G.Adj z.1 x} := ⟨hv, hzv⟩
      rw [ncard_closedNeighborSet_sep_adj_eq wS z] at hmem; exact Or.inr hmem
    · exact Or.inl ⟨⟨v, hv⟩, hzv, rfl⟩
  have hdisj : Disjoint (Subtype.val '' resNbr G wS z) (G.neighborSet z.1 ∩ G.neighborSet wS) :=
    Set.disjoint_left.mpr fun _ ⟨⟨_, hv⟩, _, rfl⟩ ⟨_, hvw⟩ ↦ hv (Or.inr hvw)
  conv_lhs => rw [heq]
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma ncard_resNbr_le [Finite V] {G : SimpleGraph V} (wS : V) (z : ResVerts G wS) :
    (resNbr G wS z).ncard ≤ (G.neighborSet z.1).ncard := by
  rw [ncard_neighborSet_eq_add wS z]; omega
end CycleExclusion

section KeyAndCopyMoves
variable {V : Type*}

private lemma sum_excess_degrees_eq [Finite V] {G : SimpleGraph V} (hAcyc : G.IsAcyclic)
    (wS : V) (wD : ResVerts G wS) {l p : ℕ}
    (hv : removedVertices (G.deleteClosedNeighborhood wS) wD = 1 + l)
    (he : removedEdges (G.deleteClosedNeighborhood wS) wD = l + p) :
    (resNbr G wS wD).ncard = l ∧
      ∑ y ∈ (resNbr G wS wD).toFinite.toFinset, ((resNbr G wS y).ncard - 1) = p := by
  have hv' : removedVertices (G.deleteClosedNeighborhood wS) wD = 1 + (resNbr G wS wD).ncard :=
    removedVertices_eq_one_add_ncard_neighborSet (G.deleteClosedNeighborhood wS) wD
  have he' : removedEdges (G.deleteClosedNeighborhood wS) wD = (resNbr G wS wD).ncard +
      ∑ y ∈ (resNbr G wS wD).toFinite.toFinset, ((resNbr G wS y).ncard - 1) :=
    removedEdges_eq_ncard_neighborSet_add_sum (isAcyclic_deleteClosedNeighborhood hAcyc wS) wD
  exact ⟨by omega, by omega⟩

private lemma ncard_excess_pos_le [Finite V] {G : SimpleGraph V} (wS : V) (wD : ResVerts G wS)
    {p : ℕ} (hsum : ∑ y ∈ (resNbr G wS wD).toFinite.toFinset, ((resNbr G wS y).ncard - 1) = p) :
    {z ∈ resNbr G wS wD | 1 ≤ (resNbr G wS z).ncard - 1}.ncard ≤ p := by
  classical
  let B₁ := {z ∈ resNbr G wS wD | 1 ≤ (resNbr G wS z).ncard - 1}
  rw [Set.ncard_eq_toFinset_card B₁ (Set.toFinite B₁)]
  have hsub : (Set.toFinite B₁).toFinset ⊆ (resNbr G wS wD).toFinite.toFinset := fun z hz ↦
    (resNbr G wS wD).toFinite.mem_toFinset.mpr (((Set.toFinite B₁).mem_toFinset.mp hz).1)
  calc
    (Set.toFinite B₁).toFinset.card = ∑ _ ∈ (Set.toFinite B₁).toFinset, 1 := by simp
    _ ≤ ∑ z ∈ (Set.toFinite B₁).toFinset, ((resNbr G wS z).ncard - 1) :=
        Finset.sum_le_sum fun z hz ↦ ((Set.toFinite B₁).mem_toFinset.mp hz).2
    _ ≤ ∑ z ∈ (resNbr G wS wD).toFinite.toFinset, ((resNbr G wS z).ncard - 1) :=
        Finset.sum_le_sum_of_subset hsub
    _ = p := hsum

private lemma two_le_ncard_common_neighbor [Finite V] {G : SimpleGraph V} {wS x : V}
    (z : ResVerts G wS) (hx : x ∈ G.neighborSet z.1 ∩ G.neighborSet wS) :
    2 ≤ (G.neighborSet x).ncard := by
  have hsub : ({z.1, wS} : Set V) ⊆ G.neighborSet x := fun v hv ↦
    hv.elim (fun h ↦ h ▸ hx.1.symm) (fun h ↦ h ▸ hx.2.symm)
  exact (Set.ncard_pair (ne_of_notMem_closed z.2 (G.self_mem_closedNeighborSet wS))).symm.trans_le
    (Set.ncard_le_ncard hsub (Set.toFinite _))

private lemma neighbor_move_outcomes [Finite V] {G : SimpleGraph V} (hAcyc : G.IsAcyclic)
    (wS : V) (wD : ResVerts G wS) {l q : ℕ} (hl_eq : (resNbr G wS wD).ncard = l) (hl : 1 ≤ l)
    {y : ResVerts G wS} (hy : y ∈ resNbr G wS wD) (hq : (resNbr G wS y).ncard = 1 + q) :
    (G.neighborSet y.1 ∩ G.neighborSet wS = ∅ ∧
        removedVertices G y.1 = q + 2 ∧ q + l ≤ removedEdges G y.1) ∨
      ((G.neighborSet y.1 ∩ G.neighborSet wS).Nonempty ∧
        removedVertices G y.1 = q + 3 ∧ q + l + 2 ≤ removedEdges G y.1) := by
  classical
  have hywD : G.Adj y.1 wD.1 := ((deleteClosedNeighborhood_adj G wS wD y).mp hy).symm
  have hwD_deg : l ≤ (G.neighborSet wD.1).ncard := hl_eq ▸ ncard_resNbr_le wS wD
  rcases (G.neighborSet y.1 ∩ G.neighborSet wS).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
  · left
    have hdeg : (G.neighborSet y.1).ncard = 1 + q := by
      rw [ncard_neighborSet_eq_add wS y, hq, hemp, Set.ncard_empty, Nat.add_zero]
    have hv_out : removedVertices G y.1 = q + 2 := by
      rw [removedVertices_eq_one_add_ncard_neighborSet, hdeg]; omega
    have hsingle := Finset.single_le_sum (f := fun v ↦ (G.neighborSet v).ncard - 1)
      (fun _ _ ↦ Nat.zero_le _) ((G.neighborSet y.1).toFinite.mem_toFinset.mpr hywD)
    rw [removedEdges_eq_ncard_neighborSet_add_sum hAcyc y.1, hdeg]; exact ⟨hemp, hv_out, by omega⟩
  · right
    have hcard_inter : (G.neighborSet y.1 ∩ G.neighborSet wS).ncard = 1 := by
      have hle := ncard_neighborSet_inter_neighborSet_le_one hAcyc wS y
      have hpos := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩; omega
    have hdeg : (G.neighborSet y.1).ncard = q + 2 := by
      rw [ncard_neighborSet_eq_add wS y, hq, hcard_inter]; omega
    have hv_out : removedVertices G y.1 = q + 3 := by
      rw [removedVertices_eq_one_add_ncard_neighborSet, hdeg]; omega
    have hx_deg := two_le_ncard_common_neighbor y hx
    have hwDx := ne_of_notMem_closed wD.2 (Or.inr hx.2)
    have hpair_sub : ({wD.1, x} : Finset V) ⊆ (G.neighborSet y.1).toFinite.toFinset := by
      intro v hv_mem; rw [Set.Finite.mem_toFinset]
      exact (Finset.mem_insert.mp hv_mem).elim (fun h ↦ h ▸ hywD)
        (fun h ↦ Finset.mem_singleton.mp h ▸ hx.1)
    have hsum_ge : ((G.neighborSet wD.1).ncard - 1) + ((G.neighborSet x).ncard - 1) ≤
        ∑ v ∈ (G.neighborSet y.1).toFinite.toFinset, ((G.neighborSet v).ncard - 1) := by
      rw [← Finset.sum_pair hwDx (f := fun v ↦ (G.neighborSet v).ncard - 1)]
      exact Finset.sum_le_sum_of_subset hpair_sub
    rw [removedEdges_eq_ncard_neighborSet_add_sum hAcyc y.1, hdeg]
    exact ⟨⟨x, hx⟩, hv_out, by omega⟩

private lemma isolated_criteria_outside [Finite V] {G : SimpleGraph V} (hAcyc : G.IsAcyclic)
    (wS : V) (wD y z : ResVerts G wS) (hy : y ∈ resNbr G wS wD) (hz : z ∈ resNbr G wS wD)
    (hzy : z ≠ y) (hz_deg1 : (resNbr G wS z).ncard = 1)
    (hz_inter : G.neighborSet z.1 ∩ G.neighborSet wS = ∅) :
    ¬ G.IsIsolated z.1 ∧ z.1 ∉ G.closedNeighborSet y.1 ∧
      G.neighborSet z.1 ⊆ G.closedNeighborSet y.1 := by
  have hywD : G.Adj y.1 wD.1 := ((deleteClosedNeighborhood_adj G wS wD y).mp hy).symm
  have hzwD : G.Adj z.1 wD.1 := ((deleteClosedNeighborhood_adj G wS wD z).mp hz).symm
  have hnotClosed : z.1 ∉ G.closedNeighborSet y.1 := by
    rw [mem_closedNeighborSet]; rintro (hzeq | hyz)
    · exact hzy (Subtype.ext hzeq)
    · exact isIndepSet_neighborSet_of_isAcyclic (isAcyclic_deleteClosedNeighborhood hAcyc wS) wD
        hy hz hzy.symm ((deleteClosedNeighborhood_adj G wS y z).mpr hyz)
  have hG_deg1 : (G.neighborSet z.1).ncard = 1 := by
    rw [ncard_neighborSet_eq_add wS z, hz_deg1, hz_inter, Set.ncard_empty, Nat.add_zero]
  have hsub_singleton : G.neighborSet z.1 = {wD.1} :=
    (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hzwD)
      (by rw [hG_deg1, Set.ncard_singleton]) (Set.toFinite _)).symm
  exact ⟨fun h ↦ h wD.1 hzwD, hnotClosed,
    hsub_singleton ▸ Set.singleton_subset_iff.mpr (Or.inr hywD)⟩

private lemma deg1_of_not_excess [Finite V] {G : SimpleGraph V} (wS : V)
    (wD z : ResVerts G wS) (hz : z ∈ resNbr G wS wD)
    (hnot : ¬ (1 ≤ (resNbr G wS z).ncard - 1)) : (resNbr G wS z).ncard = 1 := by
  have hz_pos : 1 ≤ (resNbr G wS z).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨wD, hz.symm⟩
  omega

/-- Pigeonhole local-move lemma: if Diminisher's reply `wD` in `G - N_G[wS]` removes `1 + l`
vertices (`l ≥ 1`) and `l + p` edges, some neighbor `wHat` of `wD` satisfies one of the two
degree-and-isolation bounds for some `q ≤ p / l`. -/
theorem exists_sweller_move_key_lemma [Finite V] {G : SimpleGraph V}
    (hAcyc : G.IsAcyclic) (wS : V) (wD : {v : V // v ∉ G.closedNeighborSet wS}) {l p : ℕ}
    (hv : removedVertices (G.deleteClosedNeighborhood wS) wD = 1 + l)
    (he : removedEdges (G.deleteClosedNeighborhood wS) wD = l + p) (hl : 1 ≤ l) :
    ∃ wHat : V, ∃ q ≤ p / l,
      (removedVertices G wHat = q + 2 ∧ q + l ≤ removedEdges G wHat ∧
        (l : ℤ) - (p : ℤ) - 2 ≤ isolatedIncrement G wHat) ∨
      (removedVertices G wHat = q + 3 ∧ q + l + 2 ≤ removedEdges G wHat ∧
        (l : ℤ) - (p : ℤ) - 1 ≤ isolatedIncrement G wHat) := by
  classical
  obtain ⟨hl_eq, hsum_p⟩ := sum_excess_degrees_eq hAcyc wS wD hv he
  let Yf := (resNbr G wS wD).toFinite.toFinset
  have hYf_card : Yf.card = l := by
    rw [← Set.ncard_eq_toFinset_card _ (resNbr G wS wD).toFinite, hl_eq]
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := Finset.exists_min_image Yf
    (fun y ↦ (resNbr G wS y).ncard - 1) (Finset.card_pos.mp (by omega))
  have hy₀ := (resNbr G wS wD).toFinite.mem_toFinset.mp hy₀_mem
  let q := (resNbr G wS y₀).ncard - 1
  have hy₀_pos : 1 ≤ (resNbr G wS y₀).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨wD, hy₀.symm⟩
  have hq_deg : (resNbr G wS y₀).ncard = 1 + q := by omega
  have hq_div : q ≤ p / l := by
    have hle := Finset.sum_le_sum (s := Yf) fun y hy ↦ hy₀_min y hy
    rw [Finset.sum_const, hYf_card, smul_eq_mul, Nat.mul_comm, hsum_p] at hle
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hle
  have hy₀_notIso : ¬ G.IsIsolated y₀.1 := fun h ↦
    h wD.1 ((deleteClosedNeighborhood_adj G wS wD y₀).mp hy₀).symm
  let B₁ := {z ∈ resNbr G wS wD | 1 ≤ (resNbr G wS z).ncard - 1}
  let B₂ := {z ∈ resNbr G wS wD | (G.neighborSet z.1 ∩ G.neighborSet wS).Nonempty}
  have hB₁_le : B₁.ncard ≤ p := ncard_excess_pos_le wS wD hsum_p
  have hB₂_le : B₂.ncard ≤ 1 := ncard_neighbors_with_common_neighbor_le_one hAcyc wS wD
  have hS_iso : (((resNbr G wS wD \ ({y₀} ∪ B₁ ∪ B₂)).ncard : ℕ) : ℤ) ≤
      isolatedIncrement G y₀.1 := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine ncard_le_isolatedIncrement_of_subset hy₀_notIso ?_
    rintro _ ⟨z, ⟨hzY, hzNot⟩, rfl⟩
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hzNot
    exact isolated_criteria_outside hAcyc wS wD y₀ z hy₀ hzY hzNot.1.1
      (deg1_of_not_excess wS wD z hzY (fun h ↦ hzNot.1.2 ⟨hzY, h⟩))
      (Set.not_nonempty_iff_eq_empty.mp fun h ↦ hzNot.2 ⟨hzY, h⟩)
  have hdiff := Set.ncard_inter_add_ncard_sdiff_eq_ncard
    (resNbr G wS wD) ({y₀} ∪ B₁ ∪ B₂) (Set.toFinite _)
  rw [hl_eq] at hdiff; refine ⟨y₀.1, q, hq_div, ?_⟩
  rcases neighbor_move_outcomes hAcyc wS wD hl_eq hl hy₀ hq_deg with
    ⟨_, hv_out, he_out⟩ | ⟨hne, hv_out, he_out⟩
  · left
    have hbad_le : (resNbr G wS wD ∩ ({y₀} ∪ B₁ ∪ B₂)).ncard ≤ p + 2 :=
      (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans <|
        (Set.ncard_union_le _ _).trans <| (Nat.add_le_add_right (Set.ncard_union_le _ _) _).trans
          (by rw [Set.ncard_singleton]; omega)
    exact ⟨hv_out, he_out, by omega⟩
  · right
    have hunion_eq : {y₀} ∪ B₁ ∪ B₂ = {y₀} ∪ B₁ := Set.union_eq_self_of_subset_right
      (fun _ hz ↦ Or.inl (subsingleton_neighbors_common hAcyc wS wD hz ⟨hy₀, hne⟩))
    have hbad_le : (resNbr G wS wD ∩ ({y₀} ∪ B₁ ∪ B₂)).ncard ≤ p + 1 := by
      rw [hunion_eq]
      exact (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans <|
        (Set.ncard_union_le _ _).trans (by rw [Set.ncard_singleton]; omega)
    exact ⟨hv_out, he_out, by omega⟩

/-- Copy-move lemma: playing `wHat := wD` directly in `G` removes either `l + 1` vertices and at
least `p + l` edges, or `l + 2` vertices and at least `p + l + 2` edges. -/
theorem exists_sweller_move_copy_move [Finite V] {G : SimpleGraph V}
    (hAcyc : G.IsAcyclic) (wS : V) (wD : {v : V // v ∉ G.closedNeighborSet wS}) {l p : ℕ}
    (hv : removedVertices (G.deleteClosedNeighborhood wS) wD = 1 + l)
    (he : removedEdges (G.deleteClosedNeighborhood wS) wD = l + p) :
    ∃ wHat : V,
      (removedVertices G wHat = l + 1 ∧ p + l ≤ removedEdges G wHat) ∨
      (removedVertices G wHat = l + 2 ∧ p + l + 2 ≤ removedEdges G wHat) := by
  classical
  obtain ⟨hl_eq, hsum_p⟩ := sum_excess_degrees_eq hAcyc wS wD hv he
  let Yf := (resNbr G wS wD).toFinite.toFinset
  have hp_le_img : p ≤ ∑ v ∈ Yf.image Subtype.val, ((G.neighborSet v).ncard - 1) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.val_injective h), ← hsum_p]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hle := ncard_resNbr_le wS y; omega
  have himg_sub : Yf.image Subtype.val ⊆ (G.neighborSet wD.1).toFinite.toFinset := by
    intro v hv_mem; obtain ⟨y, hy_mem, rfl⟩ := Finset.mem_image.mp hv_mem
    have hy : y ∈ resNbr G wS wD := (resNbr G wS wD).toFinite.mem_toFinset.mp hy_mem
    exact (G.neighborSet wD.1).toFinite.mem_toFinset.mpr
      ((deleteClosedNeighborhood_adj G wS wD y).mp hy)
  refine ⟨wD.1, ?_⟩
  rcases (G.neighborSet wD.1 ∩ G.neighborSet wS).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
  · left
    have hdeg : (G.neighborSet wD.1).ncard = l := by
      rw [ncard_neighborSet_eq_add wS wD, hl_eq, hemp, Set.ncard_empty, Nat.add_zero]
    have hv_out : removedVertices G wD.1 = l + 1 := by
      rw [removedVertices_eq_one_add_ncard_neighborSet, hdeg, Nat.add_comm]
    have hsum_ge := hp_le_img.trans (Finset.sum_le_sum_of_subset himg_sub)
    rw [removedEdges_eq_ncard_neighborSet_add_sum hAcyc wD.1, hdeg]; exact ⟨hv_out, by omega⟩
  · right
    have hcard_inter : (G.neighborSet wD.1 ∩ G.neighborSet wS).ncard = 1 := by
      have hle := ncard_neighborSet_inter_neighborSet_le_one hAcyc wS wD
      have hpos := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩; omega
    have hdeg : (G.neighborSet wD.1).ncard = l + 1 := by
      rw [ncard_neighborSet_eq_add wS wD, hl_eq, hcard_inter]
    have hv_out : removedVertices G wD.1 = l + 2 := by
      rw [removedVertices_eq_one_add_ncard_neighborSet, hdeg]; omega
    have hx_not_img : x ∉ Yf.image Subtype.val := by
      rintro hx_mem; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx_mem; exact y.2 (Or.inr hx.2)
    have hins_sub : insert x (Yf.image Subtype.val) ⊆ (G.neighborSet wD.1).toFinite.toFinset := by
      intro v hv_mem; exact (Finset.mem_insert.mp hv_mem).elim
        (fun h ↦ h ▸ (G.neighborSet wD.1).toFinite.mem_toFinset.mpr hx.1) (fun h ↦ himg_sub h)
    have hx_deg := two_le_ncard_common_neighbor wD hx
    have hins_sum := Finset.sum_insert hx_not_img (f := fun v ↦ (G.neighborSet v).ncard - 1)
    have hsub_sum := Finset.sum_le_sum_of_subset hins_sub
      (f := fun v ↦ (G.neighborSet v).ncard - 1)
    rw [removedEdges_eq_ncard_neighborSet_add_sum hAcyc wD.1, hdeg]; exact ⟨hv_out, by omega⟩
end KeyAndCopyMoves

section ForestLeavesAndSpecialCases
variable {V : Type*}

private lemma exists_leaf_in_component [Finite V] {G : SimpleGraph V} (hAcyc : G.IsAcyclic)
    {v y : V} (hy : G.Adj v y) :
    ∃ u : G.connectedComponentMk v, (G.neighborSet u.1).ncard = 1 := by
  classical
  let C := G.connectedComponentMk v
  have hvC : v ∈ C := ConnectedComponent.connectedComponentMk_mem
  let _ := Fintype.ofFinite C
  have hnt : Nontrivial C := ⟨⟨v, hvC⟩, ⟨y, C.mem_supp_of_adj_mem_supp hvC hy⟩,
    fun heq ↦ (G.ne_of_adj hy) (congrArg Subtype.val heq)⟩
  obtain ⟨u, hu_deg⟩ := (hAcyc.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  have himg : Subtype.val '' (C.toSimpleGraph.neighborSet u) = G.neighborSet u.1 := by
    ext w; simp only [Set.mem_image, mem_neighborSet, Subtype.exists]
    exact ⟨fun ⟨z, hz, huz, hzw⟩ ↦ hzw ▸ (C.toSimpleGraph_adj u.2 hz).mp huz, fun huw ↦
      ⟨w, C.mem_supp_of_adj_mem_supp u.2 huw,
        (C.toSimpleGraph_adj u.2 (C.mem_supp_of_adj_mem_supp u.2 huw)).mpr huw, rfl⟩⟩
  refine ⟨u, ?_⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  simpa [degree, neighborFinset] using hu_deg

/-- Every finite acyclic graph possessing a vertex of positive degree contains a leaf. -/
theorem exists_leaf_of_isAcyclic_of_one_le_ncard_neighborSet [Finite V] {G : SimpleGraph V}
    (hAcyc : G.IsAcyclic) (h : ∃ v : V, 1 ≤ (G.neighborSet v).ncard) :
    ∃ u : V, (G.neighborSet u).ncard = 1 := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (G.neighborSet v).ncard)
  obtain ⟨u, hu⟩ := exists_leaf_in_component hAcyc hy; exact ⟨u.1, hu⟩

/-- Every nonempty finite forest contains either an isolated vertex or a leaf. -/
theorem exists_isIsolated_or_leaf_of_isAcyclic [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hAcyc : G.IsAcyclic) :
    (∃ u : V, G.IsIsolated u) ∨ (∃ u : V, (G.neighborSet u).ncard = 1) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases hiso : G.IsIsolated v₀
  · exact Or.inl ⟨v₀, hiso⟩
  · have hne : (G.neighborSet v₀).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
      hiso fun w hvw ↦ by have hw : w ∈ G.neighborSet v₀ := hvw; rw [hemp] at hw; exact hw
    exact Or.inr (exists_leaf_of_isAcyclic_of_one_le_ncard_neighborSet hAcyc
      ⟨v₀, (Set.ncard_pos (Set.toFinite _)).mpr hne⟩)

/-- Every nonempty finite forest admits a move with Sweller score at most `swellerBeta`. -/
theorem exists_moveScore_le_swellerBeta_of_isAcyclic [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hAcyc : G.IsAcyclic) :
    ∃ wHat : V, moveScore G wHat ≤ swellerBeta := by
  rcases exists_isIsolated_or_leaf_of_isAcyclic hAcyc with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact ⟨u, (moveScore_of_isIsolated hu).le⟩
  · exact ⟨u, moveScore_le_swellerBeta_of_ncard_neighborSet_eq_one hu⟩

/-- Any greedy Sweller move on a finite forest achieves move score at most `swellerBeta`. -/
theorem moveScore_le_swellerBeta_of_isGreedySwellerMove [Finite V] {G : SimpleGraph V}
    (hAcyc : G.IsAcyclic) {wS : V} (hw : IsGreedySwellerMove G wS) :
    moveScore G wS ≤ swellerBeta := by
  have _ : Nonempty V := ⟨wS⟩
  obtain ⟨wHat, hle⟩ := exists_moveScore_le_swellerBeta_of_isAcyclic hAcyc
  exact (hw.moveScore_le wHat).trans hle

/-- Every finite acyclic graph containing a vertex of degree at least `2` possesses a leaf whose
unique neighbor also has degree at least `2`. -/
theorem exists_leaf_adj_two_le_ncard_neighborSet_of_isAcyclic [Finite V] {G : SimpleGraph V}
    (hAcyc : G.IsAcyclic) (h : ∃ v : V, 2 ≤ (G.neighborSet v).ncard) :
    ∃ u z : V, G.Adj u z ∧ (G.neighborSet u).ncard = 1 ∧ 2 ≤ (G.neighborSet z).ncard := by
  obtain ⟨v, hv⟩ := h
  let C := G.connectedComponentMk v
  have hvC : v ∈ C := ConnectedComponent.connectedComponentMk_mem
  have hsub_C : insert v (G.neighborSet v) ⊆ C.supp := fun x hx ↦
    hx.elim (fun hxv ↦ hxv ▸ hvC) (C.mem_supp_of_adj_mem_supp hvC)
  have hC_card : 3 ≤ C.supp.ncard := by
    have hins := Set.ncard_insert_of_notMem (G.notMem_neighborSet_self (a := v))
      (Set.toFinite (G.neighborSet v))
    have hle := Set.ncard_le_ncard hsub_C (Set.toFinite _); omega
  obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (G.neighborSet v).ncard)
  obtain ⟨u, hu_ncard⟩ := exists_leaf_in_component hAcyc hy
  obtain ⟨z, hz_eq⟩ := Set.ncard_eq_one.mp hu_ncard
  have huz : G.Adj u.1 z := by rw [← mem_neighborSet, hz_eq]; exact Set.mem_singleton z
  refine ⟨u.1, z, huz, hu_ncard, ?_⟩; by_contra hlt
  have hz_pos : 1 ≤ (G.neighborSet z).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨u.1, huz.symm⟩
  have hz_ncard1 : (G.neighborSet z).ncard = 1 := by omega
  have hz_eq_u : G.neighborSet z = {u.1} := (Set.eq_of_subset_of_ncard_le
    (Set.singleton_subset_iff.mpr huz.symm) (by rw [hz_ncard1, Set.ncard_singleton])
    (Set.toFinite _)).symm
  have hwalk_pair : ∀ {a b : V}, G.Walk a b → (a = u.1 ∨ a = z) → (b = u.1 ∨ b = z) := by
    intro a b p; induction p with
    | nil => exact id
    | @cons x w b hxw _ ih =>
      rintro (hx | hx)
      · rw [hx] at hxw; have hwz : w ∈ G.neighborSet u.1 := hxw
        rw [hz_eq] at hwz; exact ih (Or.inr hwz)
      · rw [hx] at hxw; have hwu : w ∈ G.neighborSet z := hxw
        rw [hz_eq_u] at hwu; exact ih (Or.inl hwu)
  have hC_sub : C.supp ⊆ {u.1, z} := fun x hxC ↦ by
    obtain ⟨p⟩ := C.reachable_of_mem_supp u.2 hxC; exact hwalk_pair p (Or.inl rfl)
  have hC_le_two := (Set.ncard_le_ncard hC_sub (Set.toFinite _)).trans_eq
    (Set.ncard_pair (G.ne_of_adj huz))
  omega

private lemma forall_deg_one_of_sum_eq_zero [Finite V] {G : SimpleGraph V} (wS : V)
    (wD : ResVerts G wS)
    (hsum : ∑ y ∈ (resNbr G wS wD).toFinite.toFinset, ((resNbr G wS y).ncard - 1) = 0) :
    ∀ z ∈ resNbr G wS wD, (resNbr G wS z).ncard = 1 := by
  classical
  intro z hz
  have hle0 := hsum ▸ Finset.single_le_sum (f := fun y ↦ (resNbr G wS y).ncard - 1)
    (fun _ _ ↦ Nat.zero_le _) ((resNbr G wS wD).toFinite.mem_toFinset.mpr hz)
  exact deg1_of_not_excess wS wD z hz (by omega)

private lemma one_le_iso_of_pair [Finite V] {G : SimpleGraph V} (hAcyc : G.IsAcyclic) (wS : V)
    (wD y z : ResVerts G wS) (hy : y ∈ resNbr G wS wD) (hz : z ∈ resNbr G wS wD) (hzy : z ≠ y)
    (hz_deg1 : (resNbr G wS z).ncard = 1) (hz_inter : G.neighborSet z.1 ∩ G.neighborSet wS = ∅) :
    (1 : ℤ) ≤ isolatedIncrement G y.1 := by
  have hnotIso : ¬ G.IsIsolated y.1 := fun h ↦
    h wD.1 ((deleteClosedNeighborhood_adj G wS wD y).mp hy).symm
  simpa using ncard_le_isolatedIncrement_of_subset hnotIso (S := {z.1}) (by
    intro x hx; rw [Set.mem_singleton_iff.mp hx]
    exact isolated_criteria_outside hAcyc wS wD y z hy hz hzy hz_deg1 hz_inter)

private lemma deg1_move_of_empty [Finite V] {G : SimpleGraph V} (hAcyc : G.IsAcyclic) (wS : V)
    (wD y : ResVerts G wS) {l : ℕ} (hl_eq : (resNbr G wS wD).ncard = l) (hl : 1 ≤ l)
    (hy : y ∈ resNbr G wS wD) (hdeg1 : (resNbr G wS y).ncard = 1)
    (hemp : G.neighborSet y.1 ∩ G.neighborSet wS = ∅) :
    removedVertices G y.1 = 2 ∧ l ≤ removedEdges G y.1 := by
  rcases neighbor_move_outcomes (q := 0) hAcyc wS wD hl_eq hl hy hdeg1 with
    ⟨_, hv, he⟩ | ⟨hne, _, _⟩
  · exact ⟨hv, by omega⟩
  · exact absurd hne (by simp [hemp])

private lemma deg1_move_of_nonempty [Finite V] {G : SimpleGraph V} (hAcyc : G.IsAcyclic) (wS : V)
    (wD y : ResVerts G wS) {l : ℕ} (hl_eq : (resNbr G wS wD).ncard = l) (hl : 1 ≤ l)
    (hy : y ∈ resNbr G wS wD) (hdeg1 : (resNbr G wS y).ncard = 1)
    (hne : (G.neighborSet y.1 ∩ G.neighborSet wS).Nonempty) :
    removedVertices G y.1 = 3 ∧ l + 2 ≤ removedEdges G y.1 := by
  rcases neighbor_move_outcomes (q := 0) hAcyc wS wD hl_eq hl hy hdeg1 with
    ⟨hemp, _, _⟩ | ⟨_, hv, he⟩
  · exact absurd hne (by simp [hemp])
  · exact ⟨hv, by omega⟩

/-- First small-parameter refinement (`l = 2, p = 0`): some move `wHat` in `G` satisfies either
`(v = 2, e ≥ 2, k ≥ 1)` or `(v = 3, e ≥ 4, k ≥ 1)`. -/
theorem exists_sweller_move_special_case_one [Finite V] {G : SimpleGraph V}
    (hAcyc : G.IsAcyclic) (wS : V) (wD : {v : V // v ∉ G.closedNeighborSet wS}) {l p : ℕ}
    (hv : removedVertices (G.deleteClosedNeighborhood wS) wD = 1 + l)
    (he : removedEdges (G.deleteClosedNeighborhood wS) wD = l + p) (hl : l = 2) (hp : p = 0) :
    ∃ wHat : V,
      (removedVertices G wHat = 2 ∧ 2 ≤ removedEdges G wHat ∧ 1 ≤ isolatedIncrement G wHat) ∨
      (removedVertices G wHat = 3 ∧ 4 ≤ removedEdges G wHat ∧ 1 ≤ isolatedIncrement G wHat) := by
  subst hl; subst hp
  obtain ⟨hl_eq, hsum_0⟩ := sum_excess_degrees_eq hAcyc wS wD hv he
  have hall_deg1 := forall_deg_one_of_sum_eq_zero wS wD hsum_0
  obtain ⟨y₁, y₂, hne12, hpair_eq⟩ := Set.ncard_eq_two.mp hl_eq
  have hy₁ : y₁ ∈ resNbr G wS wD := hpair_eq ▸ Set.mem_insert y₁ _
  have hy₂ : y₂ ∈ resNbr G wS wD := hpair_eq ▸ Set.mem_insert_of_mem y₁ (Set.mem_singleton y₂)
  by_cases hB₂_y₂ : (G.neighborSet y₂.1 ∩ G.neighborSet wS).Nonempty
  · have hy₁_empty := Set.not_nonempty_iff_eq_empty.mp fun h ↦
      hne12 (subsingleton_neighbors_common hAcyc wS wD ⟨hy₁, h⟩ ⟨hy₂, hB₂_y₂⟩)
    obtain ⟨hv_out, he_out⟩ :=
      deg1_move_of_nonempty hAcyc wS wD y₂ hl_eq (by omega) hy₂ (hall_deg1 y₂ hy₂) hB₂_y₂
    exact ⟨y₂.1, Or.inr ⟨hv_out, he_out,
      one_le_iso_of_pair hAcyc wS wD y₂ y₁ hy₂ hy₁ hne12 (hall_deg1 y₁ hy₁) hy₁_empty⟩⟩
  · have hk := one_le_iso_of_pair hAcyc wS wD y₁ y₂ hy₁ hy₂ hne12.symm (hall_deg1 y₂ hy₂)
      (Set.not_nonempty_iff_eq_empty.mp hB₂_y₂)
    rcases (G.neighborSet y₁.1 ∩ G.neighborSet wS).eq_empty_or_nonempty with hemp | hne
    · obtain ⟨hv_out, he_out⟩ :=
        deg1_move_of_empty hAcyc wS wD y₁ hl_eq (by omega) hy₁ (hall_deg1 y₁ hy₁) hemp
      exact ⟨y₁.1, Or.inl ⟨hv_out, he_out, hk⟩⟩
    · obtain ⟨hv_out, he_out⟩ :=
        deg1_move_of_nonempty hAcyc wS wD y₁ hl_eq (by omega) hy₁ (hall_deg1 y₁ hy₁) hne
      exact ⟨y₁.1, Or.inr ⟨hv_out, he_out, hk⟩⟩

/-- Second small-parameter refinement (`l = 3, p = 0`): some move `wHat` in `G` satisfies
`v = 2`, `e ≥ 3`, and `k ≥ 1`. -/
theorem exists_sweller_move_special_case_two [Finite V] {G : SimpleGraph V}
    (hAcyc : G.IsAcyclic) (wS : V) (wD : {v : V // v ∉ G.closedNeighborSet wS}) {l p : ℕ}
    (hv : removedVertices (G.deleteClosedNeighborhood wS) wD = 1 + l)
    (he : removedEdges (G.deleteClosedNeighborhood wS) wD = l + p) (hl : l = 3) (hp : p = 0) :
    ∃ wHat : V,
      removedVertices G wHat = 2 ∧ 3 ≤ removedEdges G wHat ∧ 1 ≤ isolatedIncrement G wHat := by
  subst hl; subst hp
  obtain ⟨hl_eq, hsum_0⟩ := sum_excess_degrees_eq hAcyc wS wD hv he
  have hall_deg1 := forall_deg_one_of_sum_eq_zero wS wD hsum_0
  let B₂ := {z ∈ resNbr G wS wD | (G.neighborSet z.1 ∩ G.neighborSet wS).Nonempty}
  have hB₂_le : B₂.ncard ≤ 1 := ncard_neighbors_with_common_neighbor_le_one hAcyc wS wD
  have hdiff := Set.ncard_sdiff_add_ncard_of_subset
    (fun _ h ↦ h.1 : B₂ ⊆ resNbr G wS wD) (Set.toFinite _)
  rw [hl_eq] at hdiff
  obtain ⟨y₁, hy₁_mem, y₂, hy₂_mem, hne12⟩ :=
    (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < (resNbr G wS wD \ B₂).ncard)
  obtain ⟨hv_out, he_out⟩ := deg1_move_of_empty hAcyc wS wD y₁ hl_eq (by omega) hy₁_mem.1
    (hall_deg1 y₁ hy₁_mem.1) (Set.not_nonempty_iff_eq_empty.mp fun h ↦ hy₁_mem.2 ⟨hy₁_mem.1, h⟩)
  exact ⟨y₁.1, hv_out, he_out, one_le_iso_of_pair hAcyc wS wD y₁ y₂ hy₁_mem.1 hy₂_mem.1
    hne12.symm (hall_deg1 y₂ hy₂_mem.1)
    (Set.not_nonempty_iff_eq_empty.mp fun h ↦ hy₂_mem.2 ⟨hy₂_mem.1, h⟩)⟩

/-- Third small-parameter refinement (`l = 3, p = 1`): some move `wHat` in `G` satisfies either
`(v = 2, e ≥ 3, k ≥ 1)` or `(v = 3, e ≥ 5, k ≥ 1)`. -/
theorem exists_sweller_move_special_case_three [Finite V] {G : SimpleGraph V}
    (hAcyc : G.IsAcyclic) (wS : V) (wD : {v : V // v ∉ G.closedNeighborSet wS}) {l p : ℕ}
    (hv : removedVertices (G.deleteClosedNeighborhood wS) wD = 1 + l)
    (he : removedEdges (G.deleteClosedNeighborhood wS) wD = l + p) (hl : l = 3) (hp : p = 1) :
    ∃ wHat : V,
      (removedVertices G wHat = 2 ∧ 3 ≤ removedEdges G wHat ∧ 1 ≤ isolatedIncrement G wHat) ∨
      (removedVertices G wHat = 3 ∧ 5 ≤ removedEdges G wHat ∧ 1 ≤ isolatedIncrement G wHat) := by
  subst hl; subst hp
  obtain ⟨hl_eq, hsum_1⟩ := sum_excess_degrees_eq hAcyc wS wD hv he
  let B₁ := {z ∈ resNbr G wS wD | 1 ≤ (resNbr G wS z).ncard - 1}
  let B₂ := {z ∈ resNbr G wS wD | (G.neighborSet z.1 ∩ G.neighborSet wS).Nonempty}
  have hB₁_le : B₁.ncard ≤ 1 := ncard_excess_pos_le wS wD hsum_1
  have hB₂_le : B₂.ncard ≤ 1 := ncard_neighbors_with_common_neighbor_le_one hAcyc wS wD
  have hB₁₂_le : (B₁ ∪ B₂).ncard ≤ 2 := (Set.ncard_union_le B₁ B₂).trans (by omega)
  have hsub₁₂ : B₁ ∪ B₂ ⊆ resNbr G wS wD := fun _ h ↦ h.elim And.left And.left
  have hdiff := Set.ncard_sdiff_add_ncard_of_subset hsub₁₂ (Set.toFinite _); rw [hl_eq] at hdiff
  have hdeg1 : ∀ z ∈ resNbr G wS wD, z ∉ B₁ → (resNbr G wS z).ncard = 1 :=
    fun z hz hnot ↦ deg1_of_not_excess wS wD z hz (fun h ↦ hnot ⟨hz, h⟩)
  by_cases htwo : 1 < (resNbr G wS wD \ (B₁ ∪ B₂)).ncard
  · obtain ⟨y₁, hy₁_mem, y₂, hy₂_mem, hne12⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp htwo
    obtain ⟨hv_out, he_out⟩ := deg1_move_of_empty hAcyc wS wD y₁ hl_eq (by omega) hy₁_mem.1
      (hdeg1 y₁ hy₁_mem.1 (fun h ↦ hy₁_mem.2 (Or.inl h)))
      (Set.not_nonempty_iff_eq_empty.mp fun h ↦ hy₁_mem.2 (Or.inr ⟨hy₁_mem.1, h⟩))
    exact ⟨y₁.1, Or.inl ⟨hv_out, he_out, one_le_iso_of_pair hAcyc wS wD y₁ y₂
      hy₁_mem.1 hy₂_mem.1 hne12.symm (hdeg1 y₂ hy₂_mem.1 (fun h ↦ hy₂_mem.2 (Or.inl h)))
      (Set.not_nonempty_iff_eq_empty.mp fun h ↦ hy₂_mem.2 (Or.inr ⟨hy₂_mem.1, h⟩))⟩⟩
  · have hone : (resNbr G wS wD \ (B₁ ∪ B₂)).ncard = 1 := by omega
    have hunion_two : (B₁ ∪ B₂).ncard = 2 := by omega
    obtain ⟨y₁, hy₁_eq⟩ := Set.ncard_eq_one.mp hone
    have hy₁_mem : y₁ ∈ resNbr G wS wD \ (B₁ ∪ B₂) := hy₁_eq ▸ Set.mem_singleton y₁
    have hB₂_pos : 0 < B₂.ncard := by have hle := Set.ncard_union_le B₁ B₂; omega
    obtain ⟨y₃, hy₃_B₂⟩ := (Set.ncard_pos (Set.toFinite _)).mp hB₂_pos
    have hy₃_not_B₁ : y₃ ∉ B₁ := fun hy₃_B₁ ↦ by
      have hsub : B₂ ⊆ B₁ := fun z hz ↦
        subsingleton_neighbors_common hAcyc wS wD hz hy₃_B₂ ▸ hy₃_B₁
      rw [Set.union_eq_self_of_subset_right hsub] at hunion_two; omega
    obtain ⟨hv_out, he_out⟩ := deg1_move_of_nonempty hAcyc wS wD y₃ hl_eq (by omega) hy₃_B₂.1
      (hdeg1 y₃ hy₃_B₂.1 hy₃_not_B₁) hy₃_B₂.2
    exact ⟨y₃.1, Or.inr ⟨hv_out, he_out, one_le_iso_of_pair hAcyc wS wD y₃ y₁
      hy₃_B₂.1 hy₁_mem.1 (fun h ↦ hy₁_mem.2 (Or.inr (h ▸ hy₃_B₂)))
      (hdeg1 y₁ hy₁_mem.1 (fun h ↦ hy₁_mem.2 (Or.inl h)))
      (Set.not_nonempty_iff_eq_empty.mp fun h ↦ hy₁_mem.2 (Or.inr ⟨hy₁_mem.1, h⟩))⟩⟩

/-- Fourth small-parameter refinement (`(l = 2 ∧ p = 1) ∨ (3 ≤ l ∧ l = p ∧ p ≤ 4)`): some leaf
`wHat` of `G` adjacent to a vertex of degree at least `2` satisfies `v = 2` and `e ≥ 2`. -/
theorem exists_sweller_move_special_case_four [Finite V] {G : SimpleGraph V}
    (hAcyc : G.IsAcyclic) (wS : V) (wD : {v : V // v ∉ G.closedNeighborSet wS}) {l p : ℕ}
    (hv : removedVertices (G.deleteClosedNeighborhood wS) wD = 1 + l)
    (he : removedEdges (G.deleteClosedNeighborhood wS) wD = l + p)
    (hlp : (l = 2 ∧ p = 1) ∨ (3 ≤ l ∧ l = p ∧ p ≤ 4)) :
    ∃ wHat : V, removedVertices G wHat = 2 ∧ 2 ≤ removedEdges G wHat := by
  classical
  obtain ⟨_, hsum_p⟩ := sum_excess_degrees_eq hAcyc wS wD hv he
  have hp_pos : 0 < p := by rcases hlp with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  have hex_pos : ∃ y ∈ (resNbr G wS wD).toFinite.toFinset, 0 < (resNbr G wS y).ncard - 1 := by
    by_contra hall; push Not at hall
    have hzero := Finset.sum_eq_zero fun y hy ↦ Nat.eq_zero_of_le_zero (hall y hy); omega
  obtain ⟨y, _, hy_pos⟩ := hex_pos
  have hy_deg2 : 2 ≤ (G.neighborSet y.1).ncard := by have hle := ncard_resNbr_le wS y; omega
  obtain ⟨u, z, huz, hu_deg1, hz_deg2⟩ :=
    exists_leaf_adj_two_le_ncard_neighborSet_of_isAcyclic hAcyc ⟨y.1, hy_deg2⟩
  refine ⟨u, ?_, ?_⟩
  · rw [removedVertices_eq_one_add_ncard_neighborSet, hu_deg1]
  · have hsingle := Finset.single_le_sum (f := fun x ↦ (G.neighborSet x).ncard - 1)
      (fun _ _ ↦ Nat.zero_le _) ((G.neighborSet u).toFinite.mem_toFinset.mpr huz)
    rw [removedEdges_eq_ncard_neighborSet_add_sum hAcyc u, hu_deg1]; omega

/-- Fifth small-parameter refinement (`l = 1, p = 0`): some leaf `wHat` of `G` satisfies
`v = 2` and `e ≥ 1`. -/
theorem exists_sweller_move_special_case_five [Finite V] {G : SimpleGraph V}
    (hAcyc : G.IsAcyclic) (wS : V) (wD : {v : V // v ∉ G.closedNeighborSet wS}) {l p : ℕ}
    (hv : removedVertices (G.deleteClosedNeighborhood wS) wD = 1 + l)
    (he : removedEdges (G.deleteClosedNeighborhood wS) wD = l + p) (hl : l = 1) (hp : p = 0) :
    ∃ wHat : V, removedVertices G wHat = 2 ∧ 1 ≤ removedEdges G wHat := by
  subst hl; subst hp
  obtain ⟨hl_eq, hsum_0⟩ := sum_excess_degrees_eq hAcyc wS wD hv he
  obtain ⟨y, hy_eq⟩ := Set.ncard_eq_one.mp hl_eq
  have hy : y ∈ resNbr G wS wD := hy_eq ▸ Set.mem_singleton y
  have hy_deg1 := forall_deg_one_of_sum_eq_zero wS wD hsum_0 y hy
  rcases (G.neighborSet wD.1 ∩ G.neighborSet wS).eq_empty_or_nonempty with hemp | ⟨x₁, hx₁L, hx₁R⟩
  · have hwD_deg1 : (G.neighborSet wD.1).ncard = 1 := by
      rw [ncard_neighborSet_eq_add wS wD, hl_eq, hemp, Set.ncard_empty, Nat.add_zero]
    refine ⟨wD.1, ?_, hwD_deg1 ▸ ncard_neighborSet_le_removedEdges G wD.1⟩
    rw [removedVertices_eq_one_add_ncard_neighborSet, hwD_deg1]
  · have hy_empty : G.neighborSet y.1 ∩ G.neighborSet wS = ∅ := by
      rcases (G.neighborSet y.1 ∩ G.neighborSet wS).eq_empty_or_nonempty with h | ⟨x₂, hx₂L, hx₂R⟩
      · exact h
      · exfalso; rw [mem_neighborSet] at hx₁L hx₁R hx₂L hx₂R
        have hwDy : G.Adj wD.1 y.1 := (deleteClosedNeighborhood_adj G wS wD y).mp hy
        have hwin := G.self_mem_closedNeighborSet wS
        have hnodup₁ : (Walk.cons hx₁L (.cons hx₁R.symm .nil)).support.Nodup := by
          simp [ne_of_notMem_closed wD.2 (Or.inr hx₁R), ne_of_notMem_closed wD.2 hwin,
            G.ne_of_adj hx₁R.symm]
        have hnodup₂ : (Walk.cons hwDy (.cons hx₂L (.cons hx₂R.symm .nil))).support.Nodup := by
          simp [G.ne_of_adj hwDy, ne_of_notMem_closed wD.2 (Or.inr hx₂R),
            ne_of_notMem_closed wD.2 hwin, G.ne_of_adj hx₂L, ne_of_notMem_closed y.2 hwin,
            G.ne_of_adj hx₂R.symm]
        have hlen := congrArg List.length (path_support_eq hAcyc hnodup₁ hnodup₂); simp at hlen
    have hyG_deg1 : (G.neighborSet y.1).ncard = 1 := by
      rw [ncard_neighborSet_eq_add wS y, hy_deg1, hy_empty, Set.ncard_empty, Nat.add_zero]
    refine ⟨y.1, ?_, hyG_deg1 ▸ ncard_neighborSet_le_removedEdges G y.1⟩
    rw [removedVertices_eq_one_add_ncard_neighborSet, hyG_deg1]

/-- Sixth small-parameter refinement (`l = 0`, where `p = 0` is automatic from `l = 0` via
`eq_zero_of_removedVertices_eq_one_add_zero`): when `wD` is isolated in `G - N_G[wS]`, some vertex
`wHat` of `G` satisfies either `(v = 2, e ≥ 1)` or `(v = 1, k = -1)`. -/
theorem exists_sweller_move_special_case_six [Finite V] {G : SimpleGraph V}
    (hAcyc : G.IsAcyclic) (wS : V) (wD : {v : V // v ∉ G.closedNeighborSet wS}) {l : ℕ}
    (hv : removedVertices (G.deleteClosedNeighborhood wS) wD = 1 + l) (hl : l = 0) :
    ∃ wHat : V,
      (removedVertices G wHat = 2 ∧ 1 ≤ removedEdges G wHat) ∨
      (removedVertices G wHat = 1 ∧ isolatedIncrement G wHat = -1) := by
  subst hl
  have hl_eq : (resNbr G wS wD).ncard = 0 := by
    have hv' : removedVertices (G.deleteClosedNeighborhood wS) wD = 1 + (resNbr G wS wD).ncard :=
      removedVertices_eq_one_add_ncard_neighborSet (G.deleteClosedNeighborhood wS) wD
    omega
  have hdeg_le : (G.neighborSet wD.1).ncard ≤ 1 := by
    rw [ncard_neighborSet_eq_add wS wD, hl_eq, Nat.zero_add]
    exact ncard_neighborSet_inter_neighborSet_le_one hAcyc wS wD
  refine ⟨wD.1, ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg_le with h0 | h1
  · right
    have hemp := (Set.ncard_eq_zero (hs := Set.toFinite _)).mp h0
    have hiso : G.IsIsolated wD.1 := fun x hwx ↦ by
      have hx : x ∈ G.neighborSet wD.1 := hwx; rw [hemp] at hx; exact hx
    exact ⟨(removedVertices_eq_one_iff_isIsolated G wD.1).mpr hiso,
      isolatedIncrement_of_isIsolated hiso⟩
  · left
    refine ⟨?_, h1 ▸ ncard_neighborSet_le_removedEdges G wD.1⟩
    rw [removedVertices_eq_one_add_ncard_neighborSet, h1]
end ForestLeavesAndSpecialCases

end Papers.arxiv_2303_09993
