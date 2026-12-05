module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Blanco, Linda Cook, Meike Hatzel,
   Claire Hilaire, Freddie Illingworth, Rose McCarty, "On tree decompositions whose trees are
   minors", arXiv:2302.12106, https://arxiv.org/abs/2302.12106, DOI:
   https://doi.org/10.1002/jgt.23083. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12106.MinorSpanning
public import Papers.arxiv_2302_12106.Reduction
public import Papers.arxiv_2302_12106.ReflectedTree
public import Papers.arxiv_2302_12106.ReflectedTreeCycles
public import Papers.arxiv_2302_12106.SubtreeView

/-!
# Main Results: Lower Bound on Grounded Reflected-Tree Decompositions and Theorem 1

This module formalizes Lemma 4.3, the main theorem
(Theorem 1), and the resulting refutations of Dvořák's question and Conjectures 2.2–2.4 from
`arXiv_20230223.tex`:

1. **Lower bound for grounded spanning-tree decompositions of `G_{k+2}`
   (`le_ncard_bag_of_grounded_spanning_tree_reflectedTree`,
   `le_of_grounded_spanning_tree_isTreeDecompositionOfWidthLe_reflectedTree`, Lemma 4.3
   `\label{lem:construction}`)**: any grounded tree decomposition `(T, B)` of
   `reflectedTree (k + 2)` indexed by a spanning tree `T ≤ reflectedTree (k + 2)` has a bag of
   cardinality at least `k + 1` and therefore width at least `k`.
2. **Refutation of the grounded spanning tree-decomposition conjecture
   (`not_groundedSpanningTreeDecompositionConjecture`, Conjecture 2.4 `\label{conj:strong}`)**:
   `reflectedTree (k + 2)` is connected of treewidth `2`, yet requires width at least `k` in any
   grounded spanning-tree decomposition.
3. **Main theorem (`exists_connected_treewidth_two_minor_treeDecomposition_width_ge`,
   `exists_connected_treewidth_two_minor_treeDecomposition_width_gt`, Theorem 1
   `\label{thm:main}`)**: for every `k ≥ 1`, there exists a finite connected simple graph `G` of
   treewidth `2` such that every tree decomposition `(T, B)` of `G` whose index tree `T` is a minor
   of `G` has width at least `k` (equivalently, for every `k : ℕ`, there exists such a graph
   requiring width `> k`).
4. **Refutations of Conjectures 2.2–2.3 and Question 1 (`not_spanningTreeDecompositionConjecture`,
   `not_minorTreeDecompositionConjecture`, `not_dvorakSubgraphQuestion`)** and a joint
   intended-domain non-vacuity witness (`joint_intended_domain_nonvacuity`).

## Main declarations

* `Papers.arxiv_2302_12106.le_ncard_bag_of_grounded_spanning_tree_reflectedTree`
* Width form:
`Papers.arxiv_2302_12106.le_of_grounded_spanning_tree_isTreeDecompositionOfWidthLe_reflectedTree`
* `Papers.arxiv_2302_12106.not_groundedSpanningTreeDecompositionConjecture`
* `Papers.arxiv_2302_12106.exists_connected_treewidth_two_minor_treeDecomposition_width_ge`
* `Papers.arxiv_2302_12106.exists_connected_treewidth_two_minor_treeDecomposition_width_gt`
* `Papers.arxiv_2302_12106.exists_connected_treewidth_two_minor_treeDecomposition_width_ge_univ`
* `Papers.arxiv_2302_12106.not_spanningTreeDecompositionConjecture`
* `Papers.arxiv_2302_12106.not_minorTreeDecompositionConjecture`
* `Papers.arxiv_2302_12106.not_dvorakSubgraphQuestion`
* `Papers.arxiv_2302_12106.joint_intended_domain_nonvacuity`

## Source correspondence

Corresponds to `arXiv_20230223.tex`:

* `\label{lem:construction}` (Lemma 4.3) —
  `le_ncard_bag_of_grounded_spanning_tree_reflectedTree`,
  `le_of_grounded_spanning_tree_isTreeDecompositionOfWidthLe_reflectedTree`.
* `\label{conj:strong}` — `not_groundedSpanningTreeDecompositionConjecture`.
* `\label{thm:main}` (Theorem 1) —
  `exists_connected_treewidth_two_minor_treeDecomposition_width_ge`,
  `exists_connected_treewidth_two_minor_treeDecomposition_width_gt`,
  `exists_connected_treewidth_two_minor_treeDecomposition_width_ge_univ`.
* `\label{conj:spanning}`, `\label{Dvorak}` —
  `not_spanningTreeDecompositionConjecture`,
  `not_minorTreeDecompositionConjecture`,
  `not_dvorakSubgraphQuestion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_12106

open SimpleGraph

/-! ### 1. Lower Bound for Grounded Spanning-Tree Decompositions of $G_{k+2}$ (Lemma 4.3) -/

section Lemma43

private lemma preconnected_induce_union_of_mem {I : Type*} {T : SimpleGraph I}
    {F₁ F₂ : Set I} (hF₁ : (T.induce F₁).Preconnected) (hF₂ : (T.induce F₂).Preconnected)
    {t : I} (ht₁ : t ∈ F₁) (ht₂ : t ∈ F₂) :
    (T.induce (F₁ ∪ F₂)).Preconnected := by
  let ι₁ : T.induce F₁ →g T.induce (F₁ ∪ F₂) :=
    { toFun := fun z ↦ ⟨z.1, Or.inl z.2⟩, map_rel' := @fun _ _ h ↦ h }
  let ι₂ : T.induce F₂ →g T.induce (F₁ ∪ F₂) :=
    { toFun := fun z ↦ ⟨z.1, Or.inr z.2⟩, map_rel' := @fun _ _ h ↦ h }
  have reach_F₁ : ∀ {a b : I} (ha : a ∈ F₁) (hb : b ∈ F₁),
      (T.induce (F₁ ∪ F₂)).Reachable ⟨a, Or.inl ha⟩ ⟨b, Or.inl hb⟩ := fun {a b} ha hb ↦
    (hF₁ ⟨a, ha⟩ ⟨b, hb⟩).map ι₁
  have reach_F₂ : ∀ {a b : I} (ha : a ∈ F₂) (hb : b ∈ F₂),
      (T.induce (F₁ ∪ F₂)).Reachable ⟨a, Or.inr ha⟩ ⟨b, Or.inr hb⟩ := fun {a b} ha hb ↦
    (hF₂ ⟨a, ha⟩ ⟨b, hb⟩).map ι₂
  rintro ⟨x, hx | hx⟩ ⟨y, hy | hy⟩
  · exact reach_F₁ hx hy
  · exact (reach_F₁ hx ht₁).trans (reach_F₂ ht₂ hy)
  · exact (reach_F₂ hx ht₂).trans (reach_F₁ ht₁ hy)
  · exact reach_F₂ hx hy

/-- **Lemma 4.3 (`\label{lem:construction}`, Bag Size Form)**: for every `k : ℕ`, if `(T, B)` is
a tree decomposition of `reflectedTree (k + 2)` such that `T ≤ reflectedTree (k + 2)` is a
spanning tree and `v ∈ B v` for every vertex `v`, then there exists a bag `B x` with
`(B x).ncard ≥ k + 1`. -/
theorem le_ncard_bag_of_grounded_spanning_tree_reflectedTree (k : ℕ)
    {T : SimpleGraph (ReflectedTreeVertex (k + 2))}
    {B : ReflectedTreeVertex (k + 2) → Set (ReflectedTreeVertex (k + 2))}
    (hTG : T ≤ reflectedTree (k + 2)) (hT : T.IsTree)
    (hTD : (reflectedTree (k + 2)).IsTreeDecomposition T B) (hgr : ∀ v, v ∈ B v) :
    ∃ x, k + 1 ≤ (B x).ncard := by
  classical
  obtain ⟨M, hsub, hmatch, hcard, -, x, hx_inter⟩ :=
    exists_matching_fundamentalCycle_inter_nonempty (by omega : 2 ≤ k + 2) hTG hT
  have hhit : ∀ e ∈ M, ∃ w ∈ e, w ∈ B x := by
    intro e heM
    have he_edge : e ∈ (reflectedTree (k + 2)).edgeSet := (hsub heM).1
    have hx_cyc : x ∈ (fundamentalCycle hTG hT (hsub heM)).verts :=
      Set.mem_iInter₂.mp hx_inter e heM
    induction e using Sym2.inductionOn with | _ a b =>
      have hadj : (reflectedTree (k + 2)).Adj a b :=
        (reflectedTree (k + 2)).mem_edgeSet.mp he_edge
      obtain ⟨t, hat, hbt⟩ := hTD.exists_bag_of_adj hadj
      let S : Set (ReflectedTreeVertex (k + 2)) := {y | a ∈ B y} ∪ {y | b ∈ B y}
      have hS_pre : (T.induce S).Preconnected :=
        preconnected_induce_union_of_mem (hTD.preconnected_fiber a)
          (hTD.preconnected_fiber b) hat hbt
      have hx_path : x ∈ (hT.uniquePath a b).support :=
        (mem_verts_fundamentalCycle_mk_iff hTG hT (hsub heM) x).mp hx_cyc
      have hx_S : x ∈ S :=
        (hT.preconnected_induce_iff_forall_isPath_subset.mp hS_pre)
          (Or.inl (hgr a)) (Or.inr (hgr b)) (hT.uniquePath_isPath a b) hx_path
      rcases hx_S with hax | hbx
      · exact ⟨a, Sym2.mem_mk_left a b, hax⟩
      · exact ⟨b, Sym2.mem_mk_right a b, hbx⟩
  let witness : {e // e ∈ M} → B x := fun e ↦
    ⟨(hhit e.1 e.2).choose, (hhit e.1 e.2).choose_spec.2⟩
  have hwitness_inj : Function.Injective witness := by
    intro e₁ e₂ heq
    by_contra hne
    have hval : (hhit e₁.1 e₁.2).choose = (hhit e₂.1 e₂.2).choose := congrArg Subtype.val heq
    have hne_val : e₁.1 ≠ e₂.1 := fun h ↦ hne (Subtype.ext h)
    have h1 : (hhit e₁.1 e₁.2).choose ∈ e₁.1 := (hhit e₁.1 e₁.2).choose_spec.1
    have h2 : (hhit e₁.1 e₁.2).choose ∈ e₂.1 := hval ▸ (hhit e₂.1 e₂.2).choose_spec.1
    exact hmatch e₁.2 e₂.2 hne_val _ h1 h2
  refine ⟨x, ?_⟩
  have hfin : (B x).Finite := Set.toFinite (B x)
  let _ : Fintype (B x) := hfin.fintype
  have hcard_le : Fintype.card {e // e ∈ M} ≤ Fintype.card (B x) :=
    Fintype.card_le_of_injective witness hwitness_inj
  have hcard_bx : Fintype.card (B x) = (B x).ncard := by
    rw [Set.ncard_eq_toFinset_card (B x) hfin]
    exact (Set.toFinset_card (B x)).symm
  rw [Fintype.card_coe, hcard, hcard_bx] at hcard_le
  omega

/-- **Lemma 4.3 (`\label{lem:construction}`, Width Form)**: for every `k : ℕ`, if `(T, B)` is
a tree decomposition of `reflectedTree (k + 2)` of width at most `w` indexed by a grounded spanning
tree `T ≤ reflectedTree (k + 2)`, then `k ≤ w`. -/
theorem le_of_grounded_spanning_tree_isTreeDecompositionOfWidthLe_reflectedTree (k w : ℕ)
    {T : SimpleGraph (ReflectedTreeVertex (k + 2))}
    {B : ReflectedTreeVertex (k + 2) → Set (ReflectedTreeVertex (k + 2))}
    (hTG : T ≤ reflectedTree (k + 2)) (hT : T.IsTree)
    (hTD : (reflectedTree (k + 2)).IsTreeDecompositionOfWidthLe T B w)
    (hgr : ∀ v, v ∈ B v) :
    k ≤ w := by
  rcases isTreeDecompositionOfWidthLe_iff.mp hTD with ⟨hTD₀, hbags⟩
  obtain ⟨x, hx⟩ := le_ncard_bag_of_grounded_spanning_tree_reflectedTree k hTG hT hTD₀ hgr
  have hle := (hbags x).2
  omega

/-- Refutation of Conjecture 2.4: the grounded spanning tree-decomposition
conjecture fails even on the connected treewidth-`2` family `reflectedTree (k + 2)`. -/
theorem not_groundedSpanningTreeDecompositionConjecture :
    ¬ groundedSpanningTreeDecompositionConjecture := by
  intro hconj
  rcases groundedSpanningTreeDecompositionConjecture_iff.mp hconj with ⟨f, hf⟩
  let k : ℕ := f 2 + 1
  obtain ⟨T, B, hTG, hT, hTD, hgr⟩ :=
    hf (ReflectedTreeVertex (k + 2)) (reflectedTree (k + 2))
      (connected_reflectedTree (by omega : 1 ≤ k + 2))
  rw [treewidth_reflectedTree (by omega : 2 ≤ k + 2)] at hTD
  have hle :=
    le_of_grounded_spanning_tree_isTreeDecompositionOfWidthLe_reflectedTree k (f 2) hTG hT hTD hgr
  omega

end Lemma43

/-! ### 2. Main Theorem (Theorem 1) and Refutations of Question 1 & Conjectures 2.2–2.3 -/

section MainTheorem

private theorem exists_connected_treewidth_two_minor_treeDecomposition_width_ge_one :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.treewidth = 2 ∧
        ∀ (W : Type*) (T : SimpleGraph W) (B : W → Set V) (w : ℕ),
          IsMinor T G → G.IsTreeDecompositionOfWidthLe T B w → 1 ≤ w := by
  refine ⟨ReflectedTreeVertex 2, inferInstance, reflectedTree 2,
    connected_reflectedTree (by omega), treewidth_reflectedTree (by omega), ?_⟩
  intro W T B w _ hTD
  by_contra! hw0
  have hw_eq : w = 0 := by omega
  subst hw_eq
  rcases isTreeDecompositionOfWidthLe_iff.mp hTD with ⟨hTD₀, hbags⟩
  let u := reflectedTreeRoot₁ 2
  let xL := reflectedTreeLeft (reflectedTreeRoot₁ 1)
  have hadj : (reflectedTree 2).Adj u xL := (reflectedTree_adj_root₁_left _).mpr rfl
  obtain ⟨t, hut, hxLt⟩ := hTD₀.exists_bag_of_adj hadj
  have hsub : ({u, xL} : Set (ReflectedTreeVertex 2)) ⊆ B t := by
    intro z hz
    rcases hz with rfl | rfl
    exacts [hut, hxLt]
  have hcard_pair : ({u, xL} : Set (ReflectedTreeVertex 2)).ncard = 2 :=
    Set.ncard_pair (reflectedTreeRoot₁_ne_left _)
  have hle := (Set.ncard_le_ncard hsub (hbags t).1).trans (hbags t).2
  omega

/-- **Main Theorem (Theorem 1)**: for every positive integer `k ≥ 1`, there
exists a finite connected simple graph `G` of treewidth `2` such that every tree decomposition
`(T, B)` of `G` whose index tree `T` is a minor of `G` has width at least `k`. -/
theorem exists_connected_treewidth_two_minor_treeDecomposition_width_ge (k : ℕ) (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.treewidth = 2 ∧
        ∀ (W : Type*) (T : SimpleGraph W) (B : W → Set V) (w : ℕ),
          IsMinor T G → G.IsTreeDecompositionOfWidthLe T B w → k ≤ w := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact exists_connected_treewidth_two_minor_treeDecomposition_width_ge_one
  · let r : ℕ := k + 3
    let n : ℕ := Fintype.card (ReflectedTreeVertex r)
    have hn_pos : 0 < n := Fintype.card_pos
    let a : Fin n ≃ ReflectedTreeVertex r := (Fintype.equivFin (ReflectedTreeVertex r)).symm
    let G := reductionGraph (reflectedTree r) a (k - 1)
    have hG_conn : G.Connected :=
      connected_attachedTreesGraph (connected_reflectedTree (by omega : 1 ≤ r)) a _ _
    have hbranch : ∃ j : Fin n, 0 < reductionWidth (k - 1) n j ∧ 1 ≤ reductionHeight (k - 1) j :=
      ⟨⟨0, hn_pos⟩, Nat.lt_of_lt_of_le (Nat.succ_pos _) (le_reductionWidth (k - 1) n 0),
        le_trans (by decide : 1 ≤ 2) (two_le_reductionHeight (k - 1) 0)⟩
    have hG_tw : G.treewidth = 2 := by
      dsimp only [G]
      rw [reductionGraph_def, treewidth_attachedTreesGraph (reflectedTree r) a _ _ hbranch,
        treewidth_reflectedTree (by omega : 2 ≤ r)]
      decide
    refine ⟨ReductionVertex (k - 1) n, inferInstance, G, hG_conn, hG_tw, ?_⟩
    intro W T B w hminor hTD
    by_contra! hw_lt
    have hTD_km1 : G.IsTreeDecompositionOfWidthLe T B (k - 1) :=
      isTreeDecompositionOfWidthLe_iff.mpr
        ⟨(isTreeDecompositionOfWidthLe_iff.mp hTD).1,
          fun x ↦ ⟨((isTreeDecompositionOfWidthLe_iff.mp hTD).2 x).1,
            ((isTreeDecompositionOfWidthLe_iff.mp hTD).2 x).2.trans (by omega)⟩⟩
    obtain ⟨T', B', hT'G, hT'_tree, hTD', _⟩ :=
      exists_spanning_tree_isTreeDecompositionOfWidthLe_of_isMinor hG_conn hTD_km1 hminor
    obtain ⟨T'', B'', hT''R, hT''_tree, hTD'', hgr''⟩ :=
      exists_grounded_spanning_tree_isTreeDecompositionOfWidthLe_of_attachedTreesGraph
        (connected_reflectedTree (by omega : 1 ≤ r)) a hT'G hT'_tree hTD'
    have hbound :=
      le_of_grounded_spanning_tree_isTreeDecompositionOfWidthLe_reflectedTree
        (k + 1) (k - 1 + 1) hT''R hT''_tree hTD'' hgr''
    omega

/-- **Main Theorem (Theorem 1, Strict-Inequality Phrasing)**: for every
`k : ℕ`, there exists a finite connected simple graph `G` of treewidth `2` such that every tree
decomposition `(T, B)` of `G` whose index tree `T` is a minor of `G` has width strictly greater
than `k`. -/
theorem exists_connected_treewidth_two_minor_treeDecomposition_width_gt (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.treewidth = 2 ∧
        ∀ (W : Type*) (T : SimpleGraph W) (B : W → Set V) (w : ℕ),
          IsMinor T G → G.IsTreeDecompositionOfWidthLe T B w → k < w := by
  obtain ⟨V, instFin, G, hconn, htw, hbound⟩ :=
    exists_connected_treewidth_two_minor_treeDecomposition_width_ge (k + 1) (by omega)
  exact ⟨V, instFin, G, hconn, htw, fun W T B w hminor hTD ↦ hbound W T B w hminor hTD⟩

/-- Universe-polymorphic version of Theorem 1 in `Type u` via `ULift.{u}`. -/
theorem exists_connected_treewidth_two_minor_treeDecomposition_width_ge_univ.{u}
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.treewidth = 2 ∧
        ∀ (W : Type*) (T : SimpleGraph W) (B : W → Set V) (w : ℕ),
          IsMinor T G → G.IsTreeDecompositionOfWidthLe T B w → k ≤ w := by
  obtain ⟨V₀, instFin₀, G₀, hconn₀, htw₀, hbound₀⟩ :=
    exists_connected_treewidth_two_minor_treeDecomposition_width_ge k hk
  let e : V₀ ≃ ULift.{u} V₀ := Equiv.ulift.symm
  let φ : G₀ ≃g G₀.map e := Iso.map e G₀
  refine ⟨ULift.{u} V₀, inferInstance, G₀.map e, φ.connected_iff.mp hconn₀,
    φ.treewidth_eq.symm.trans htw₀, ?_⟩
  intro W T B w hminor hTD
  have hminor₀ : IsMinor T G₀ :=
    hminor.trans
      (IsMinor.of_injective_of_adj φ.symm.injective fun _ _ h ↦ φ.symm.map_rel_iff.mpr h)
  rcases isTreeDecompositionOfWidthLe_iff.mp hTD with ⟨hTD₀, hbags⟩
  have hTD' : G₀.IsTreeDecompositionOfWidthLe T (fun x ↦ e ⁻¹' B x) w := by
    refine isTreeDecompositionOfWidthLe_iff.mpr
      ⟨isTreeDecomposition_iff.mpr ⟨hTD₀.isTree, ?_, ?_, fun v ↦ hTD₀.preconnected_fiber (e v)⟩,
        fun x ↦ ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
      exact hTD₀.exists_mem_of_vertex (e v)
    · intro u v hadj
      exact hTD₀.exists_bag_of_adj (φ.map_adj_iff.mpr hadj)
    · have himg : e ⁻¹' B x = e.symm '' B x := by
        ext v
        simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩,
          fun ⟨z, hz, hvz⟩ ↦ hvz ▸ (e.apply_symm_apply z).symm ▸ hz⟩
      rw [himg]
      exact ⟨(hbags x).1.image e.symm,
        (Set.ncard_image_of_injective _ e.symm.injective).trans_le (hbags x).2⟩
  exact hbound₀ W T (fun x ↦ e ⁻¹' B x) w hminor₀ hTD'

/-- Refutation of Conjecture 2.3: the spanning tree-decomposition
conjecture fails on connected graphs of treewidth `2`. -/
theorem not_spanningTreeDecompositionConjecture :
    ¬ spanningTreeDecompositionConjecture :=
  fun h ↦ not_groundedSpanningTreeDecompositionConjecture
    (groundedSpanningTreeDecompositionConjecture_of_spanningTreeDecompositionConjecture h)

/-- Refutation of Conjecture 2.2: the minor tree-decomposition conjecture
fails on connected graphs of treewidth `2`. -/
theorem not_minorTreeDecompositionConjecture :
    ¬ minorTreeDecompositionConjecture :=
  fun h ↦ not_spanningTreeDecompositionConjecture
    (spanningTreeDecompositionConjecture_of_minorTreeDecompositionConjecture h)

/-- Refutation of Question 1: Dvořák's polynomial subgraph tree-decomposition
question has a negative answer even for connected graphs of treewidth `2`. -/
theorem not_dvorakSubgraphQuestion :
    ¬ dvorakSubgraphQuestion :=
  fun h ↦ not_minorTreeDecompositionConjecture
    (minorTreeDecompositionConjecture_of_dvorakSubgraphQuestion h)

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity check: the paper's objects (`reflectedTree 2`,
`reflectedTree 3`, and `reductionGraph (reflectedTree 3) a 1`) are non-trivial, connected,
non-acyclic graphs of exact treewidth `2` admitting explicit rooted subtree decompositions. -/
theorem joint_intended_domain_nonvacuity :
    (reflectedTree 2).Connected ∧ ¬ (reflectedTree 2).IsAcyclic ∧
      (reflectedTree 2).treewidth = 2 ∧
      (reflectedTree 3).Connected ∧ ¬ (reflectedTree 3).IsAcyclic ∧
      (reflectedTree 3).treewidth = 2 ∧
      ∃ (a : Fin (Fintype.card (ReflectedTreeVertex 3)) ≃ ReflectedTreeVertex 3),
        (reductionGraph (reflectedTree 3) a 1).Connected ∧
          (reductionGraph (reflectedTree 3) a 1).treewidth = 2 ∧
          ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set (ReflectedTreeVertex 3)),
            IsSubtreeDecomposition (reflectedTree 3) T X ∧
              (reflectedTree 3).IsTreeDecompositionOfWidthLe T X 2 := by
  let a : Fin (Fintype.card (ReflectedTreeVertex 3)) ≃ ReflectedTreeVertex 3 :=
    (Fintype.equivFin (ReflectedTreeVertex 3)).symm
  have hn_pos : 0 < Fintype.card (ReflectedTreeVertex 3) := Fintype.card_pos
  have hbranch : ∃ j : Fin (Fintype.card (ReflectedTreeVertex 3)),
      0 < reductionWidth 1 (Fintype.card (ReflectedTreeVertex 3)) j ∧
        1 ≤ reductionHeight 1 j :=
    ⟨⟨0, hn_pos⟩,
      Nat.lt_of_lt_of_le (Nat.succ_pos _)
        (le_reductionWidth 1 (Fintype.card (ReflectedTreeVertex 3)) 0),
      le_trans (by decide : 1 ≤ 2) (two_le_reductionHeight 1 0)⟩
  obtain ⟨n, T, X, _, hTD, _, _⟩ :=
    exists_rooted_isTreeDecompositionOfWidthLe_reflectedTree (by omega : 2 ≤ 3)
  refine ⟨connected_reflectedTree (by omega), not_isAcyclic_reflectedTree (by omega),
    treewidth_reflectedTree (by omega),
    connected_reflectedTree (by omega), not_isAcyclic_reflectedTree (by omega),
    treewidth_reflectedTree (by omega),
    a, connected_attachedTreesGraph (connected_reflectedTree (by omega)) a _ _, ?_,
    n, T, X, isTreeDecomposition_iff_isSubtreeDecomposition.mp hTD.1, hTD⟩
  rw [reductionGraph_def,
    treewidth_attachedTreesGraph (reflectedTree 3) a _ _ hbranch,
    treewidth_reflectedTree (by omega : 2 ≤ 3)]
  decide

end MainTheorem

end Papers.arxiv_2302_12106

end
