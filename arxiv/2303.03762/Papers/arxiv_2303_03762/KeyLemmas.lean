module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michitaka Furuya, Shoichi Tsuchiya, "A New
   Strategy for Finding Spanning Trees without Small Degree Stems", arXiv:2303.03762v4,
   https://arxiv.org/abs/2303.03762, DOI: https://doi.org/10.37236/13074. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.IrreducibleSpanningTree.CutBound
public import PaperLib.Combinatorics.SimpleGraph.IrreducibleSpanningTree.MinDegree
public import Papers.arxiv_2303_03762.Defs
public import Papers.arxiv_2303_03762.ForestGluing

import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Minimum-Degree Criteria, Spanning Good Forests, and Spanning Good Trees

Minimum-degree existence criteria for HISTs and `[2, k]`-spanning trees, Section 2 key lemmas on
cut-vertex bounds, connected neighbor selection, spanning `(k, U)`-good forests, and spanning
`(k, U)`-good trees, together with leaf-attachment gluing:

1. **Cited minimum-degree theorems (`exists_isHIST_of_four_mul_sqrt_two_mul_le_minDegree`,
   `exists_isSpanningStemFreeTree_of_stemFreeConst_mul_sqrt_le_minDegree`)** and **cut-vertex
   lemmas (`cutVertexCount_add_card_connectedComponent_sub_one_le`,
   `exists_subset_neighborSet_sdiff_ncard_connected`)**.
2. **Spanning `(k, U)`-good forests and trees (`exists_spanningGoodForest`,
   `exists_spanningGoodForestPartition`, `exists_isSpanningGoodTree`)**: strong induction on `|U|`
   for `|U|`-component good spanning forests under `δ(G) ≥ c_k √|V| + (k + 1)|U| - 1`, and
   iterative connected neighbor deletion of `(k - 1)`-sets for spanning `(k, U)`-good trees under
   `δ(G) ≥ c_k √|V| + k|U| - 1`.
3. **Leaf-attachment gluing (`exists_isSpanningStemFreeTree_of_goodTree_compl`)**: attaching
   degree-`1` leaves across `S` into a spanning `(k, range attach)`-good tree on `G - S`.

## Main declarations

- `exists_isHIST_of_four_mul_sqrt_two_mul_le_minDegree`,
  `exists_isSpanningStemFreeTree_of_stemFreeConst_mul_sqrt_le_minDegree`
- `cutVertexCount_add_card_connectedComponent_sub_one_le`,
  `exists_subset_neighborSet_sdiff_ncard_connected`
- `exists_spanningGoodForest`, `exists_spanningGoodForestPartition`, `exists_isSpanningGoodTree`
- `exists_isSpanningStemFreeTree_of_goodTree_compl`

## Source correspondence

Corresponds to `arXiv:2303.03762v4` (`Part2_202412.tex`):
- `\label{sec1}` (`\label{ThmA}`, lines 258–273):
  `exists_isHIST_of_four_mul_sqrt_two_mul_le_minDegree`,
  `exists_isSpanningStemFreeTree_of_stemFreeConst_mul_sqrt_le_minDegree`.
- `\label{sec-keylem}` (`\label{lem-3-1}`, lines 354–518):
  `cutVertexCount_add_card_connectedComponent_sub_one_le`,
  `exists_subset_neighborSet_sdiff_ncard_connected`, `exists_spanningGoodForest`,
  `exists_spanningGoodForestPartition`, `exists_isSpanningGoodTree`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2303_03762

open SimpleGraph

/-! ### 1. Cited Minimum-Degree Theorems and Cut-Vertex Selection Lemmas -/

section CitedAndCutLemmas

/-- Every finite connected simple graph `G` satisfying `4 √(2|V|) ≤ δ(G)` admits a HIST
(Albertson, Berman, Hutchinson, and Thomassen). -/
theorem exists_isHIST_of_four_mul_sqrt_two_mul_le_minDegree
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : 4 * Real.sqrt (2 * (Fintype.card V : ℝ)) ≤ (G.minDegree : ℝ)) :
    ∃ T : SimpleGraph V, G.IsHIST T :=
  SimpleGraph.exists_isHIST_of_four_mul_sqrt_two_mul_le_minDegree G hconn hdeg

/-- For `2 ≤ k`, every finite connected simple graph `G` satisfying `c_k √|V| ≤ δ(G)` admits a
`[2, k]`-spanning tree (Furuya, Saito, and Tsuchiya). -/
theorem exists_isSpanningStemFreeTree_of_stemFreeConst_mul_sqrt_le_minDegree
    {V : Type*} [Fintype V] {k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hdeg : stemFreeConst k * Real.sqrt (Fintype.card V) ≤ (G.minDegree : ℝ)) :
    ∃ T : SimpleGraph V, G.IsSpanningStemFreeTree k T :=
  SimpleGraph.exists_isSpanningStemFreeTree_of_stemFreeConst_mul_sqrt_le_minDegree hk G hconn hdeg

/-- **Lemma 4**: if a finite simple graph `G` satisfies `2 √|V| ≤ δ(G)`, then
`cut(G) + compo(G) - 1 ≤ 2 √|V|`. -/
theorem cutVertexCount_add_card_connectedComponent_sub_one_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : 2 * Real.sqrt (Fintype.card V) ≤ (G.minDegree : ℝ)) :
    (G.cutVertexCount : ℝ) + (Nat.card G.ConnectedComponent : ℝ) - 1 ≤
      2 * Real.sqrt (Fintype.card V) :=
  SimpleGraph.cutVertexCount_add_card_connectedComponent_sub_one_le G hdeg

/-- **Lemma 5**: if `G` is finite and connected, `u ∉ Y`, and `2 √|V| + m + |Y| ≤ δ(G)`, then
there exists `X ⊆ N_G(u) \ Y` of cardinality `m` such that `G - X` is connected. -/
theorem exists_subset_neighborSet_sdiff_ncard_connected
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (m : ℕ)
    (hconn : G.Connected) (u : V) (Y : Set V) (huY : u ∉ Y)
    (hdeg : 2 * Real.sqrt (Fintype.card V) + (m : ℝ) + (Y.ncard : ℝ) ≤ (G.minDegree : ℝ)) :
    ∃ X : Set V, X ⊆ G.neighborSet u \ Y ∧ X.ncard = m ∧ (G.induce Xᶜ).Connected :=
  SimpleGraph.exists_subset_neighborSet_sdiff_ncard_connected m hconn u Y huY hdeg

end CitedAndCutLemmas

/-! ### 2. Induced-Subgraph Degree Bounds and Leaf Attachment -/

section Helpers

private def induceEqIso {V : Type*} (G : SimpleGraph V) {S T : Set V} (h : S = T) :
    G.induce S ≃g G.induce T where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def induceInduceIso {V : Type*} (G : SimpleGraph V) (S : Set V) (T : Set S) (A : Set V)
    (hTA : ∀ x : T, x.1.1 ∈ A) (hAS : A ⊆ S) (hAT : ∀ y : A, ⟨y.1, hAS y.2⟩ ∈ T) :
    (G.induce S).induce T ≃g G.induce A where
  toFun x := ⟨x.1.1, hTA x⟩
  invFun y := ⟨⟨y.1, hAS y.2⟩, hAT y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma minDegree_induce_compl_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Set V) [Fintype ↥(Dᶜ : Set V)] [DecidableRel (G.induce Dᶜ).Adj]
    (hD_le : (D.ncard : ℝ) ≤ (G.minDegree : ℝ)) :
    (G.minDegree : ℝ) - (D.ncard : ℝ) ≤ ((G.induce Dᶜ).minDegree : ℝ) := by
  classical
  have hnat_le : D.ncard ≤ G.minDegree := by exact_mod_cast hD_le
  have hmin : G.minDegree - D.ncard ≤ (G.induce Dᶜ).minDegree := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
    · simp [SimpleGraph.minDegree]
    · have : Nonempty ↥(Dᶜ : Set V) := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        have hD_univ : D = Set.univ :=
          Set.eq_univ_of_forall fun v ↦ by_contra fun hv ↦ hne.false ⟨v, hv⟩
        have hlt : G.minDegree < D.ncard := by
          rw [hD_univ, Set.ncard_univ, Nat.card_eq_fintype_card]
          exact (G.minDegree_le_degree v₀).trans_lt (G.degree_lt_card_verts v₀)
        omega
      refine (G.induce Dᶜ).le_minDegree_of_forall_le_degree (G.minDegree - D.ncard) fun x ↦ ?_
      have hsub : G.neighborSet x.1 ⊆ Subtype.val '' (G.induce Dᶜ).neighborSet x ∪ D := fun y hy ↦
        if hyD : y ∈ D then Or.inr hyD else Or.inl ⟨⟨y, hyD⟩, hy, rfl⟩
      have hcard := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, G.ncard_neighborSet,
        (G.induce Dᶜ).ncard_neighborSet] at hcard
      have hmx := G.minDegree_le_degree x.1; omega
  have hcast : ((G.minDegree - D.ncard : ℕ) : ℝ) ≤ ((G.induce Dᶜ).minDegree : ℝ) :=
    Nat.cast_le.mpr hmin
  rwa [Nat.cast_sub hnat_le] at hcast

private lemma minDegree_le_minDegree_induce_supp {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (C : H.ConnectedComponent) [Fintype C.supp]
    [DecidableRel (H.induce C.supp).Adj] :
    (H.minDegree : ℝ) ≤ ((H.induce C.supp).minDegree : ℝ) := by
  have : Nonempty C.supp := C.nonempty_supp.to_subtype
  refine Nat.cast_le.mpr ((H.induce C.supp).le_minDegree_of_forall_le_degree H.minDegree fun x ↦ ?_)
  have heq : H.neighborSet x.1 = Subtype.val '' (H.induce C.supp).neighborSet x := by
    ext y; simp only [mem_neighborSet, Set.mem_image]
    exact ⟨fun hy ↦ ⟨⟨y, C.mem_supp_of_adj_mem_supp x.2 hy⟩, hy, rfl⟩,
      fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hz⟩
  have hnc := congrArg Set.ncard heq
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, H.ncard_neighborSet,
    (H.induce C.supp).ncard_neighborSet] at hnc
  exact hnc ▸ H.minDegree_le_degree x.1

private lemma parentTree_treeParent_eq {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (r : W) :
    parentTree r (hT.treeParent r) = T := by
  ext u v; rw [parentTree_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨hu, rfl⟩ ↦ (hT.adj_treeParent hu).symm)
    fun ⟨hv, rfl⟩ ↦ hT.adj_treeParent hv, fun hadj ↦ ⟨T.ne_of_adj hadj, ?_⟩⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hc | hc
  · exact Or.inr ⟨hc.ne_root, (hT.treeParent_eq_iff hc.ne_root).mpr hc⟩
  · exact Or.inl ⟨hc.ne_root, (hT.treeParent_eq_iff hc.ne_root).mpr hc⟩

private lemma treeParent_vertexLength_lt {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (r : W) :
    ∀ w ≠ r, T.vertexLength r (hT.treeParent r w) < T.vertexLength r w := fun w hw ↦ by
  have := hT.vertexLength_treeParent_add_one (o := r) hw; omega

private lemma exists_tree_of_attach_leaves {V : Type*} [Finite V] {G : SimpleGraph V}
    (S : Set V) {T_R : SimpleGraph ↥(Sᶜ : Set V)} (hTR_le : T_R ≤ G.induce Sᶜ)
    (hTR : T_R.IsTree) (attach : S → ↥(Sᶜ : Set V))
    (hadj : ∀ s : S, G.Adj s.1 (attach s).1) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      (∀ s : S, (T.neighborSet s.1).ncard = 1) ∧
      (∀ w : ↥(Sᶜ : Set V), (T.neighborSet w.1).ncard =
        (T_R.neighborSet w).ncard + {s : S | attach s = w}.ncard) := by
  classical
  obtain ⟨r₀⟩ := hTR.connected.nonempty
  let p : V → V := fun v ↦
    if hv : v ∈ S then (attach ⟨v, hv⟩).1 else (hTR.treeParent r₀ ⟨v, hv⟩).1
  let ρ : V → ℕ := fun v ↦
    if hv : v ∈ S then T_R.vertexLength r₀ (attach ⟨v, hv⟩) + 1
    else T_R.vertexLength r₀ ⟨v, hv⟩
  have hp_notS : ∀ v : V, p v ∉ S := fun v ↦ by
    dsimp only [p]; split_ifs with hv
    exacts [(attach ⟨v, hv⟩).2, (hTR.treeParent r₀ ⟨v, hv⟩).2]
  have hρ : ∀ v ≠ r₀.1, ρ (p v) < ρ v := fun v hvr ↦ by
    by_cases hv : v ∈ S
    · have hpv : p v = (attach ⟨v, hv⟩).1 := by simp only [p, hv, ↓reduceDIte]
      have hns : (attach ⟨v, hv⟩).1 ∉ S := (attach ⟨v, hv⟩).2
      have hρp : ρ (p v) = T_R.vertexLength r₀ (attach ⟨v, hv⟩) := by
        simp only [ρ, hpv, hns, ↓reduceDIte]
      have hρv : ρ v = T_R.vertexLength r₀ (attach ⟨v, hv⟩) + 1 := by
        simp only [ρ, hv, ↓reduceDIte]
      omega
    · have hne : (⟨v, hv⟩ : ↥(Sᶜ : Set V)) ≠ r₀ := fun h ↦ hvr (congrArg Subtype.val h)
      have hpv : p v = (hTR.treeParent r₀ ⟨v, hv⟩).1 := by simp only [p, hv, ↓reduceDIte]
      have hns : (hTR.treeParent r₀ ⟨v, hv⟩).1 ∉ S := (hTR.treeParent r₀ ⟨v, hv⟩).2
      have hρp : ρ (p v) = T_R.vertexLength r₀ (hTR.treeParent r₀ ⟨v, hv⟩) := by
        simp only [ρ, hpv, hns, ↓reduceDIte]
      have hρv : ρ v = T_R.vertexLength r₀ ⟨v, hv⟩ := by simp only [ρ, hv, ↓reduceDIte]
      rw [hρp, hρv]; exact treeParent_vertexLength_lt hTR r₀ ⟨v, hv⟩ hne
  have hle : parentTree r₀.1 p ≤ G := parentTree_le fun v hvr ↦ by
    by_cases hv : v ∈ S
    · simp only [p, hv, ↓reduceDIte]; exact hadj ⟨v, hv⟩
    · have hne : (⟨v, hv⟩ : ↥(Sᶜ : Set V)) ≠ r₀ := fun h ↦ hvr (congrArg Subtype.val h)
      simp only [p, hv, ↓reduceDIte]; exact (hTR_le (hTR.adj_treeParent hne)).symm
  refine ⟨parentTree r₀.1 p, hle, isTree_parentTree_of_lt hρ, fun s ↦ ?_, fun w ↦ ?_⟩
  · have hsr : s.1 ≠ r₀.1 := fun h ↦ r₀.2 (h ▸ s.2)
    rw [ncard_neighborSet_parentTree_of_ne hρ hsr]
    have hemp : {u : V | u ≠ r₀.1 ∧ p u = s.1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun u ⟨_, hpu⟩ ↦ hp_notS u (hpu ▸ s.2)
    rw [hemp, Set.ncard_empty]
  · let C_R : Set ↥(Sᶜ : Set V) := {z | z ≠ r₀ ∧ hTR.treeParent r₀ z = w}
    let C_S : Set S := {s | attach s = w}
    have hch : {u : V | u ≠ r₀.1 ∧ p u = w.1} =
        Subtype.val '' C_R ∪ Subtype.val '' C_S := by
      ext u; simp only [Set.mem_ofPred, Set.mem_union, Set.mem_image, C_R, C_S]
      by_cases hu : u ∈ S
      · have hur : u ≠ r₀.1 := fun h ↦ r₀.2 (h ▸ hu)
        simp only [p, hu, ↓reduceDIte]
        exact ⟨fun ⟨_, hpw⟩ ↦ Or.inr ⟨⟨u, hu⟩, Subtype.ext hpw, rfl⟩,
          fun h ↦ h.elim (fun ⟨z, _, hzu⟩ ↦ absurd (hzu ▸ hu) z.2)
            fun ⟨s, hsw, hsu⟩ ↦ ⟨hur, by subst hsu; exact congrArg Subtype.val hsw⟩⟩
      · simp only [p, hu, ↓reduceDIte]
        exact ⟨fun ⟨hur, hpw⟩ ↦ Or.inl ⟨⟨u, hu⟩,
            ⟨fun h ↦ hur (congrArg Subtype.val h), Subtype.ext hpw⟩, rfl⟩,
          fun h ↦ h.elim (fun ⟨z, ⟨hzr, hzw⟩, hzu⟩ ↦
              ⟨fun hr ↦ hzr (Subtype.ext (hzu.trans hr)),
                by subst hzu; exact congrArg Subtype.val hzw⟩)
            fun ⟨s, _, hsu⟩ ↦ absurd (hsu ▸ s.2) hu⟩
    have hdisj : Disjoint (Subtype.val '' C_R) (Subtype.val '' C_S) :=
      Set.disjoint_left.mpr fun _ ⟨z, _, hzx⟩ ⟨s, _, hsx⟩ ↦ z.2 (hzx.trans hsx.symm ▸ s.2)
    have hnc_ch : {u : V | u ≠ r₀.1 ∧ p u = w.1}.ncard = C_R.ncard + C_S.ncard := by
      rw [hch, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ Subtype.val_injective,
        Set.ncard_image_of_injective _ Subtype.val_injective]
    by_cases hwr : w = r₀
    · subst hwr; rw [ncard_neighborSet_parentTree_root, hnc_ch]
      conv_rhs => rw [← parentTree_treeParent_eq hTR w]
      rw [ncard_neighborSet_parentTree_root]
    · have hwr_val : w.1 ≠ r₀.1 := fun h ↦ hwr (Subtype.ext h)
      rw [ncard_neighborSet_parentTree_of_ne hρ hwr_val, hnc_ch]
      have hnw : (T_R.neighborSet w).ncard = 1 + C_R.ncard := by
        conv_lhs => rw [← parentTree_treeParent_eq hTR r₀]
        exact ncard_neighborSet_parentTree_of_ne (treeParent_vertexLength_lt hTR r₀) hwr
      rw [hnw]; dsimp [C_R, C_S]; omega

end Helpers

/-! ### 3. Spanning `(k, U)`-Good Forests (Lemma 6) and Spanning `(k, U)`-Good Trees (Lemma 7) -/

section GoodForestsAndTrees

private lemma exists_adj_of_walk_to_vertex {V : Type*} {G : SimpleGraph V} {X : Set V}
    {u : V} (C : (G.induce (insert u X)ᶜ).ConnectedComponent) :
    ∀ {a b : ↥(Xᶜ : Set V)}, (G.induce Xᶜ).Walk a b → b.1 = u →
      ∀ (haR : a.1 ∉ insert u X), ⟨a.1, haR⟩ ∈ C.supp → ∃ v ∈ C.supp, G.Adj u v.1
  | _, _, .nil, hbu, haR, _ => absurd hbu (fun h ↦ haR (Or.inl h))
  | a, _, .cons (v := w) hadj q, hbu, haR, haC => by
    by_cases hwu : w.1 = u
    · exact ⟨⟨a.1, haR⟩, haC, hwu ▸ hadj.symm⟩
    · have hwR : w.1 ∉ insert u X := fun h ↦ h.elim hwu w.2
      exact exists_adj_of_walk_to_vertex C q hbu hwR (C.mem_supp_of_adj_mem_supp haC hadj)

private lemma exists_neighbor_in_component_of_connected {V : Type*} {G : SimpleGraph V}
    {X : Set V} {u : V} (huX : u ∉ X) (hGX : (G.induce Xᶜ).Connected)
    (C : (G.induce (insert u X)ᶜ).ConnectedComponent) :
    ∃ v ∈ C.supp, G.Adj u v.1 := by
  obtain ⟨z, hzC⟩ := C.nonempty_supp
  obtain ⟨p⟩ := hGX ⟨z.1, fun hX ↦ z.2 (Or.inr hX)⟩ ⟨u, huX⟩
  exact exists_adj_of_walk_to_vertex C p rfl z.2 hzC

private lemma reachable_induce_supp {W : Type*} {H : SimpleGraph W}
    (C : H.ConnectedComponent) : ∀ {a b : W} (ha : a ∈ C.supp) (hb : b ∈ C.supp),
      H.Walk a b → (H.induce C.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, _, _, .nil => Reachable.rfl
  | a, _, ha, hb, .cons (v := w) hadj q => by
    let hw : w ∈ C.supp := C.mem_supp_of_adj_mem_supp ha hadj
    exact (Adj.reachable (G := H.induce C.supp) (u := ⟨a, ha⟩) (v := ⟨w, hw⟩) hadj).trans
      (reachable_induce_supp C hw hb q)

private lemma connected_induce_supp {W : Type*} {H : SimpleGraph W}
    (C : H.ConnectedComponent) : (H.induce C.supp).Connected := by
  have : Nonempty C.supp := C.nonempty_supp.to_subtype
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p⟩ := ConnectedComponent.exact
    (((ConnectedComponent.mem_supp_iff C x.1).mp x.2).trans
      ((ConnectedComponent.mem_supp_iff C y.1).mp y.2).symm)
  exact reachable_induce_supp C x.2 y.2 p

private lemma exists_spanningGoodForest_aux {k : ℕ} (hk : 2 ≤ k) :
    ∀ (t : ℕ) {W : Type u} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj],
      H.Connected → ∀ {U' : Set W}, U'.Nonempty → U'.ncard = t →
      stemFreeConst k * Real.sqrt (Fintype.card W) + ((k : ℝ) + 1) * (t : ℝ) - 1 ≤
        (H.minDegree : ℝ) →
      ∃ F : SimpleGraph W, F ≤ H ∧ F.IsAcyclic ∧ Nat.card F.ConnectedComponent = U'.ncard ∧
        ∀ C : F.ConnectedComponent,
          (C.supp ∩ U').ncard = 1 ∧ IsGoodTree k {x : C.supp | x.1 ∈ U'} (F.induce C.supp) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro W _ H _ hH U' hU' ht hdegH
    classical
    obtain ⟨u_t, hu_t⟩ := hU'
    have ht_pos : 1 ≤ t := ht ▸ (Set.ncard_pos).mpr ⟨u_t, hu_t⟩
    have hc2 : 2 < stemFreeConst k := two_lt_stemFreeConst hk
    have hY_card : (U' \ {u_t}).ncard = t - 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem hu_t, ht]
    have hlem5_deg : 2 * Real.sqrt (Fintype.card W) + (k : ℝ) + ((U' \ {u_t}).ncard : ℝ) ≤
        (H.minDegree : ℝ) := by
      rw [hY_card, Nat.cast_sub ht_pos, Nat.cast_one]
      have hs_nn : 0 ≤ Real.sqrt (Fintype.card W) := Real.sqrt_nonneg _
      have hk_r : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
      have ht_r : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht_pos
      nlinarith
    obtain ⟨X, hX_sub, hX_card, hHX_conn⟩ := exists_subset_neighborSet_sdiff_ncard_connected
      k hH u_t (U' \ {u_t}) (fun h ↦ h.2 rfl) hlem5_deg
    have hX_sdiff : X ⊆ H.neighborSet u_t \ U' := fun x hx ↦
      ⟨(hX_sub hx).1, fun hxU ↦ (hX_sub hx).2 ⟨hxU, (hX_sub hx).1.ne'⟩⟩
    have hu_notMem_X : u_t ∉ X := fun h ↦ (hX_sdiff h).2 hu_t
    by_cases ht1 : t = 1
    · subst ht1
      have hU'_eq : U' = {u_t} :=
        Set.eq_singleton_iff_unique_mem.mpr ⟨hu_t, fun y hy ↦ by
          by_contra hne
          have hsub : ({u_t, y} : Set W) ⊆ U' := by rintro z (rfl | rfl) <;> assumption
          have hle := Set.ncard_le_ncard hsub
          rw [Set.ncard_pair (Ne.symm hne), ht] at hle; omega⟩
      have hk_le_md : (X.ncard : ℝ) ≤ (H.minDegree : ℝ) := by
        rw [hX_card]
        have := mul_nonneg (stemFreeConst_nonneg k) (Real.sqrt_nonneg (Fintype.card W))
        push_cast at hdegH; linarith
      have hmd_compl := minDegree_induce_compl_ge H X hk_le_md
      have hsqrt_le : Real.sqrt (Fintype.card ↥(Xᶜ : Set W)) ≤ Real.sqrt (Fintype.card W) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr (Fintype.card_le_of_injective _ Subtype.val_injective))
      have hThmC_deg : stemFreeConst k * Real.sqrt (Fintype.card ↥(Xᶜ : Set W)) ≤
          ((H.induce Xᶜ).minDegree : ℝ) := by
        have := mul_le_mul_of_nonneg_left hsqrt_le (stemFreeConst_nonneg k)
        rw [hX_card] at hmd_compl; push_cast at hdegH; linarith
      obtain ⟨T₀, hT₀⟩ := exists_isSpanningStemFreeTree_of_stemFreeConst_mul_sqrt_le_minDegree
        hk (H.induce Xᶜ) hHX_conn hThmC_deg
      have : Nonempty ↥(Xᶜ : Set W) := ⟨⟨u_t, hu_notMem_X⟩⟩
      have hcard2 : 2 ≤ Fintype.card ↥(Xᶜ : Set W) := by
        by_contra! hlt
        exact not_stemFreeConst_mul_sqrt_le_minDegree_of_card_le_seventeen hk (by omega)
          (H.induce Xᶜ) hThmC_deg
      obtain ⟨T, hT_le, hT_tree, hT_X, hT_compl⟩ := exists_tree_of_attach_leaves X hT₀.1 hT₀.2.1
        (fun _ ↦ ⟨u_t, hu_notMem_X⟩) (fun x ↦ (hX_sdiff x.2).1.symm)
      have hT_good : IsSpanningGoodTree k {u_t} H T := by
        refine isSpanningGoodTree_iff.mpr ⟨hT_le, isGoodTree_iff.mpr
          ⟨hT_tree, fun v hv ↦ ?_, fun u hu ↦ ?_⟩⟩
        · by_cases hvX : v ∈ X
          · exact Or.inl (hT_X ⟨v, hvX⟩)
          · have hemp : {x : X | (⟨u_t, hu_notMem_X⟩ : ↥(Xᶜ : Set W)) = ⟨v, hvX⟩} = ∅ :=
              Set.eq_empty_of_forall_notMem fun _ h ↦ hv (congrArg Subtype.val h).symm
            have hnc := hT_compl ⟨v, hvX⟩; rw [hemp, Set.ncard_empty, add_zero] at hnc
            have hsf := ((isStemFreeTree_iff_degree_eq_one_or_le hcard2).mp hT₀.2).2 ⟨v, hvX⟩
            rw [← T₀.ncard_neighborSet] at hsf; rwa [hnc]
        · rw [Set.mem_singleton_iff.mp hu]
          have hnc : (T.neighborSet u_t).ncard =
              (T₀.neighborSet ⟨u_t, hu_notMem_X⟩).ncard +
                {x : X | (⟨u_t, hu_notMem_X⟩ : ↥(Xᶜ : Set W)) = ⟨u_t, hu_notMem_X⟩}.ncard :=
            hT_compl ⟨u_t, hu_notMem_X⟩
          have huniv : {x : X | (⟨u_t, hu_notMem_X⟩ : ↥(Xᶜ : Set W)) = ⟨u_t, hu_notMem_X⟩} =
              Set.univ := Set.eq_univ_of_forall fun _ ↦ rfl
          rw [huniv, Set.ncard_univ, Nat.card_coe_set_eq, hX_card] at hnc; omega
      rw [hU'_eq]; exact exists_spanningGoodForest_of_singletonGoodTree hT_good
    · have ht2 : 2 ≤ t := by omega
      let D : Set W := insert u_t X
      have hD_card : D.ncard = k + 1 := by
        rw [Set.ncard_insert_of_notMem hu_notMem_X, hX_card]
      let R : Set W := Dᶜ
      let H_R : SimpleGraph R := H.induce R
      have hD_le_md : (D.ncard : ℝ) ≤ (H.minDegree : ℝ) := by
        rw [hD_card]
        have := mul_nonneg (stemFreeConst_nonneg k) (Real.sqrt_nonneg (Fintype.card W))
        have : (2 : ℝ) ≤ t := Nat.ofNat_le_cast.mpr ht2
        have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
        push_cast at hdegH ⊢; nlinarith
      have hmd_R := minDegree_induce_compl_ge H D hD_le_md
      have hmd_comp : ∀ C : H_R.ConnectedComponent,
          stemFreeConst k * Real.sqrt (Fintype.card C.supp) +
            ((k : ℝ) + 1) * ((t : ℝ) - 1) - 1 ≤ ((H_R.induce C.supp).minDegree : ℝ) := fun C ↦ by
        have h1 := minDegree_le_minDegree_induce_supp H_R C
        have hcard_le : Fintype.card C.supp ≤ Fintype.card W :=
          Fintype.card_le_of_injective (fun z : C.supp ↦ z.1.1) fun _ _ h ↦
            Subtype.ext (Subtype.ext h)
        have hsqrt := mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (Nat.cast_le.mpr hcard_le)) (stemFreeConst_nonneg k)
        rw [hD_card] at hmd_R; push_cast at hmd_R; linarith
      let U_C : ∀ C : H_R.ConnectedComponent, Set C.supp := fun C ↦ {z : C.supp | z.1.1 ∈ U'}
      have hUC_lt : ∀ C : H_R.ConnectedComponent, (U_C C).ncard ≤ t - 1 := fun C ↦ by
        have hinj : Function.Injective (fun z : C.supp ↦ z.1.1) :=
          fun _ _ h ↦ Subtype.ext (Subtype.ext h)
        have hsub : (fun z : C.supp ↦ z.1.1) '' U_C C ⊆ U' \ {u_t} := by
          rintro _ ⟨z, hzU, rfl⟩; exact ⟨hzU, fun hzu ↦ z.1.2 (Or.inl hzu)⟩
        rw [← Set.ncard_image_of_injective _ hinj, ← hY_card]
        exact Set.ncard_le_ncard hsub
      refine exists_spanningGoodForest_of_star_and_components hu_t hX_sdiff hX_card
        (fun C hne ↦ ?_) (fun C hn ↦ ?_)
      · have hlt : (U_C C).ncard < t := by have := hUC_lt C; omega
        have hdeg_C1 : stemFreeConst k * Real.sqrt (Fintype.card C.supp) +
            ((k : ℝ) + 1) * ((U_C C).ncard : ℝ) - 1 ≤ ((H_R.induce C.supp).minDegree : ℝ) := by
          have hmc := hmd_comp C
          have hle_t : ((U_C C).ncard : ℝ) ≤ (t : ℝ) - 1 := by
            have := hUC_lt C; rw [← Nat.cast_one, ← Nat.cast_sub ht_pos]; exact_mod_cast this
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
          nlinarith
        obtain ⟨F_C, hle, _, _, hcomp⟩ :=
          ih (U_C C).ncard hlt (connected_induce_supp C) hne rfl hdeg_C1
        exact ⟨F_C, hle, hcomp⟩
      · obtain ⟨v_R, hvC, hadj_v⟩ := exists_neighbor_in_component_of_connected hu_notMem_X
          hHX_conn C
        let vC : C.supp := ⟨v_R, hvC⟩
        have hdeg_C2 : stemFreeConst k * Real.sqrt (Fintype.card C.supp) +
            ((k : ℝ) + 1) * (1 : ℕ) - 1 ≤ ((H_R.induce C.supp).minDegree : ℝ) := by
          have hmc := hmd_comp C
          have ht_r : (2 : ℝ) ≤ t := Nat.ofNat_le_cast.mpr ht2
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
          push_cast; nlinarith
        obtain ⟨F_C, hle, _, _, hcomp⟩ := ih 1 (by omega) (connected_induce_supp C)
          (Set.singleton_nonempty vC) (Set.ncard_singleton vC) hdeg_C2
        exact ⟨vC, F_C, hadj_v, hle, hcomp⟩

/-- **Lemma 6**: if `2 ≤ k`, `G` is finite and connected, `U ⊆ V` is nonempty, and
`c_k √|V| + (k + 1)|U| - 1 ≤ δ(G)`, then `G` contains a spanning forest `F` with `|U|` connected
components `C`, each intersecting `U` in a single vertex and inducing a `(k, V(C) ∩ U)`-good
tree. -/
theorem exists_spanningGoodForest {V : Type u} [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {U : Set V} (hU : U.Nonempty)
    (hdeg : stemFreeConst k * Real.sqrt (Fintype.card V) +
      ((k : ℝ) + 1) * (U.ncard : ℝ) - 1 ≤ (G.minDegree : ℝ)) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.IsAcyclic ∧ Nat.card F.ConnectedComponent = U.ncard ∧
      ∀ C : F.ConnectedComponent,
        (C.supp ∩ U).ncard = 1 ∧ IsGoodTree k {x : C.supp | x.1 ∈ U} (F.induce C.supp) :=
  exists_spanningGoodForest_aux hk U.ncard hconn hU rfl hdeg

/-- **Lemma 6 (Partition Form)**: if `2 ≤ k`, `G` is finite and connected, `U ⊆ V` is nonempty,
and `c_k √|V| + (k + 1)|U| - 1 ≤ δ(G)`, then `V` partitions into `|U|` vertex sets indexed by
`u : U` carrying spanning `(k, {u})`-good trees. -/
theorem exists_spanningGoodForestPartition {V : Type u} [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {U : Set V} (hU : U.Nonempty)
    (hdeg : stemFreeConst k * Real.sqrt (Fintype.card V) +
      ((k : ℝ) + 1) * (U.ncard : ℝ) - 1 ≤ (G.minDegree : ℝ)) :
    ∃ (part : V → U) (hpart : ∀ u : U, part u.1 = u)
      (F : ∀ u : U, SimpleGraph {v : V | part v = u}),
      ∀ u : U, IsSpanningGoodTree k {⟨u.1, hpart u⟩}
        (G.induce {v : V | part v = u}) (F u) := by
  obtain ⟨F, hFG, _, _, hcomp⟩ := exists_spanningGoodForest hk hconn hU hdeg
  exact exists_spanningGoodForestPartition_of_forest hFG hcomp

/-- **Lemma 7**: if `2 ≤ k`, `G` is finite and connected, `U ⊆ V` is nonempty, and
`c_k √|V| + k|U| - 1 ≤ δ(G)`, then `G` admits a spanning `(k, U)`-good tree. -/
theorem exists_isSpanningGoodTree {V : Type*} [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {U : Set V} (hU : U.Nonempty)
    (hdeg : stemFreeConst k * Real.sqrt (Fintype.card V) +
      (k : ℝ) * (U.ncard : ℝ) - 1 ≤ (G.minDegree : ℝ)) :
    ∃ T : SimpleGraph V, IsSpanningGoodTree k U G T := by
  classical
  let t := U.ncard
  have ht_pos : 1 ≤ t := (Set.ncard_pos).mpr hU
  have hc2 : 2 < stemFreeConst k := two_lt_stemFreeConst hk
  have hrec : ∀ W : Finset V, (W : Set V) ⊆ U →
      ∃ X : V → Set V, (∀ u ∈ W, X u ⊆ G.neighborSet u \ U) ∧
        (∀ u ∈ W, ∀ v ∈ W, u ≠ v → Disjoint (X u) (X v)) ∧
        (∀ u ∈ W, (X u).ncard = k - 1) ∧
        (⋃ u ∈ W, X u).ncard = W.card * (k - 1) ∧
        (G.induce (⋃ u ∈ W, X u)ᶜ).Connected := by
    intro W
    induction W using Finset.cons_induction with
    | empty =>
      intro _
      refine ⟨fun _ ↦ ∅, by simp, by simp, by simp, by simp, ?_⟩
      have heq : (⋃ u ∈ (∅ : Finset V), (∅ : Set V))ᶜ = (Set.univ : Set V) := by simp
      exact (induceEqIso G heq).symm.connected_iff.mp (G.induceUnivIso.connected_iff.mpr hconn)
    | cons u₀ W' hu₀ ih =>
      intro hsub
      have hu₀U : u₀ ∈ U := hsub (Finset.mem_cons_self u₀ W')
      have hW'_sub : (W' : Set V) ⊆ U :=
        Set.Subset.trans (by intro x hx; exact Finset.mem_cons_of_mem hx) hsub
      obtain ⟨X, hX_sub, hX_disj, hX_card, hD_card, hD_conn⟩ := ih hW'_sub
      let D : Set V := ⋃ u ∈ W', X u
      have hW'_lt : W'.card + 1 ≤ t := by
        have hle := Set.ncard_le_ncard hsub
        rwa [Finset.coe_cons, Set.ncard_insert_of_notMem hu₀, Set.ncard_coe_finset] at hle
      have hDU : Disjoint D U := Set.disjoint_left.mpr fun z hz hzU ↦ by
        simp only [D, Set.mem_iUnion] at hz
        obtain ⟨u, huW, hzu⟩ := hz; exact (hX_sub u huW hzu).2 hzU
      have hu₀D : u₀ ∉ D := fun h ↦ hDU.le_bot ⟨h, hu₀U⟩
      let G₀ : SimpleGraph ↥(Dᶜ : Set V) := G.induce Dᶜ
      let Y₀ : Set ↥(Dᶜ : Set V) := {x | x.1 ∈ U \ {u₀}}
      have hY₀_le : Y₀.ncard ≤ t - 1 := by
        have hsubY : Subtype.val '' Y₀ ⊆ U \ {u₀} := by rintro _ ⟨x, hx, rfl⟩; exact hx
        have hcardY : (U \ {u₀}).ncard = t - 1 := Set.ncard_sdiff_singleton_of_mem hu₀U
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← hcardY]
        exact Set.ncard_le_ncard hsubY
      have hD_le_md : (D.ncard : ℝ) ≤ (G.minDegree : ℝ) := by
        change ((⋃ u ∈ W', X u).ncard : ℝ) ≤ _; rw [hD_card]
        have := mul_nonneg (stemFreeConst_nonneg k) (Real.sqrt_nonneg (Fintype.card V))
        have hw_le : (W'.card : ℝ) ≤ (t : ℝ) - 1 := by
          rw [← Nat.cast_one, ← Nat.cast_sub ht_pos]; exact_mod_cast Nat.le_sub_one_of_lt hW'_lt
        have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hk_r : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
        push_cast; rw [hk1]; nlinarith
      have hmd₀ := minDegree_induce_compl_ge G D hD_le_md
      have hsqrt_le : Real.sqrt (Fintype.card ↥(Dᶜ : Set V)) ≤ Real.sqrt (Fintype.card V) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr (Fintype.card_le_of_injective _ Subtype.val_injective))
      have hlem5 : 2 * Real.sqrt (Fintype.card ↥(Dᶜ : Set V)) + ((k - 1 : ℕ) : ℝ) +
          (Y₀.ncard : ℝ) ≤ (G₀.minDegree : ℝ) := by
        change (G.minDegree : ℝ) - ((⋃ u ∈ W', X u).ncard : ℝ) ≤ _ at hmd₀
        rw [hD_card] at hmd₀
        have hw_le : (W'.card : ℝ) ≤ (t : ℝ) - 1 := by
          rw [← Nat.cast_one, ← Nat.cast_sub ht_pos]; exact_mod_cast Nat.le_sub_one_of_lt hW'_lt
        have hy_le : (Y₀.ncard : ℝ) ≤ (t : ℝ) - 1 := by
          rw [← Nat.cast_one, ← Nat.cast_sub ht_pos]; exact_mod_cast hY₀_le
        have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hk_r : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
        have hc_le : 2 * Real.sqrt (Fintype.card ↥(Dᶜ : Set V)) ≤
            stemFreeConst k * Real.sqrt (Fintype.card V) :=
          (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans
            (mul_le_mul_of_nonneg_right hc2.le (Real.sqrt_nonneg _))
        push_cast at hmd₀ ⊢; rw [hk1] at hmd₀ ⊢; nlinarith
      obtain ⟨X₀', hX₀'_sub, hX₀'_card, hX₀'_conn⟩ :=
        exists_subset_neighborSet_sdiff_ncard_connected (k - 1) hD_conn ⟨u₀, hu₀D⟩ Y₀
          (fun h ↦ h.2 rfl) hlem5
      let X₀ : Set V := Subtype.val '' X₀'
      let X' : V → Set V := Function.update X u₀ X₀
      have hX₀_sub : X₀ ⊆ G.neighborSet u₀ \ U := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨(hX₀'_sub hx).1, fun hxU ↦ (hX₀'_sub hx).2 ⟨hxU, (hX₀'_sub hx).1.ne'⟩⟩
      have hX₀_disj_D : Disjoint X₀ D :=
        Set.disjoint_left.mpr fun _ ⟨x, _, hxz⟩ hzD ↦ x.2 (hxz ▸ hzD)
      have hX₀_card : X₀.ncard = k - 1 := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective, hX₀'_card]
      have hunion_eq : (⋃ u ∈ Finset.cons u₀ W' hu₀, X' u) = X₀ ∪ D := by
        ext z; simp only [Set.mem_iUnion, Finset.mem_cons, Set.mem_union, X', Function.update_apply]
        refine ⟨fun ⟨u, hu, hzu⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases hu with rfl | huW'
          · simp only [↓reduceIte] at hzu; exact Or.inl hzu
          · have hne : u ≠ u₀ := fun heq ↦ hu₀ (heq ▸ huW')
            simp only [hne, ↓reduceIte] at hzu
            exact Or.inr (by simp only [D, Set.mem_iUnion]; exact ⟨u, huW', hzu⟩)
        · rcases h with hz0 | hzD
          · exact ⟨u₀, Or.inl rfl, by simp [hz0]⟩
          · simp only [D, Set.mem_iUnion] at hzD
            obtain ⟨u, huW', hzu⟩ := hzD
            have hne : u ≠ u₀ := fun heq ↦ hu₀ (heq ▸ huW')
            exact ⟨u, Or.inr huW', by simp [hne, hzu]⟩
      refine ⟨X', ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu; rcases Finset.mem_cons.mp hu with rfl | huW'
        · simpa [X'] using hX₀_sub
        · simpa [X', show u ≠ u₀ from fun h ↦ hu₀ (h ▸ huW')] using hX_sub u huW'
      · intro u hu v hv huv
        rcases Finset.mem_cons.mp hu with rfl | huW' <;>
          rcases Finset.mem_cons.mp hv with rfl | hvW'
        · exact absurd rfl huv
        · simp only [X', Function.update_self, Function.update_of_ne huv.symm]
          exact hX₀_disj_D.mono_right (Set.subset_iUnion₂ (s := fun a _ ↦ X a) v hvW')
        · simp only [X', Function.update_self, Function.update_of_ne huv]
          exact (hX₀_disj_D.mono_right (Set.subset_iUnion₂ (s := fun a _ ↦ X a) u huW')).symm
        · simpa [X', show u ≠ u₀ from fun h ↦ hu₀ (h ▸ huW'),
            show v ≠ u₀ from fun h ↦ hu₀ (h ▸ hvW')] using hX_disj u huW' v hvW' huv
      · intro u hu; rcases Finset.mem_cons.mp hu with rfl | huW'
        · simpa [X'] using hX₀_card
        · simpa [X', show u ≠ u₀ from fun h ↦ hu₀ (h ▸ huW')] using hX_card u huW'
      · rw [hunion_eq, Set.ncard_union_eq hX₀_disj_D, hX₀_card]
        change k - 1 + (⋃ u ∈ W', X u).ncard = _
        rw [hD_card, Finset.card_cons]; ring
      · rw [hunion_eq]
        let eCompl : G₀.induce X₀'ᶜ ≃g G.induce (X₀ ∪ D)ᶜ :=
          induceInduceIso G Dᶜ X₀'ᶜ (X₀ ∪ D)ᶜ
            (fun x hx ↦ hx.elim (fun ⟨y, hy, hyx⟩ ↦ x.2 ((Subtype.ext hyx : y = x.1) ▸ hy)) x.1.2)
            (fun _ hz hzD ↦ hz (Or.inr hzD))
            (fun z hx' ↦ z.2 (Or.inl ⟨_, hx', rfl⟩))
        exact eCompl.connected_iff.mp hX₀'_conn
  obtain ⟨X, hX_sub, hX_disj, hX_card, hXtot_card, hXtot_conn⟩ := hrec U.toFinset (by simp)
  let X_tot : Set V := ⋃ u ∈ U.toFinset, X u
  have hU_card_fin : U.toFinset.card = t := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hXtot_eq : X_tot.ncard = t * (k - 1) := by
    change (⋃ u ∈ U.toFinset, X u).ncard = _; rw [hXtot_card, hU_card_fin]
  have hXtot_disj : Disjoint X_tot U := Set.disjoint_left.mpr fun z hz hzU ↦ by
    simp only [X_tot, Set.mem_iUnion] at hz
    obtain ⟨u, huW, hzu⟩ := hz; exact (hX_sub u huW hzu).2 hzU
  have hU_compl : U ⊆ X_totᶜ := fun u huU hx ↦ hXtot_disj.le_bot ⟨hx, huU⟩
  let G' : SimpleGraph ↥(X_totᶜ : Set V) := G.induce X_totᶜ
  have hXtot_le_md : (X_tot.ncard : ℝ) ≤ (G.minDegree : ℝ) := by
    rw [hXtot_eq]
    have := mul_nonneg (stemFreeConst_nonneg k) (Real.sqrt_nonneg (Fintype.card V))
    have ht_r : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht_pos
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    push_cast; rw [hk1]; nlinarith
  have hmd' := minDegree_induce_compl_ge G X_tot hXtot_le_md
  have hsqrt_le : Real.sqrt (Fintype.card ↥(X_totᶜ : Set V)) ≤ Real.sqrt (Fintype.card V) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Fintype.card_le_of_injective _ Subtype.val_injective))
  have hThmC : stemFreeConst k * Real.sqrt (Fintype.card ↥(X_totᶜ : Set V)) ≤
      (G'.minDegree : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsqrt_le (stemFreeConst_nonneg k)
    have ht_r : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht_pos
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hXtot_eq] at hmd'; push_cast at hmd'; rw [hk1] at hmd'; nlinarith
  obtain ⟨T₀, hT₀⟩ := exists_isSpanningStemFreeTree_of_stemFreeConst_mul_sqrt_le_minDegree
    hk G' hXtot_conn hThmC
  obtain ⟨u_wit, hu_wit⟩ := hU
  have : Nonempty ↥(X_totᶜ : Set V) := ⟨⟨u_wit, hU_compl hu_wit⟩⟩
  have hcard2 : 2 ≤ Fintype.card ↥(X_totᶜ : Set V) := by
    by_contra! hlt
    exact not_stemFreeConst_mul_sqrt_le_minDegree_of_card_le_seventeen hk (by omega) G' hThmC
  have hex_owner : ∀ x : X_tot, ∃ u : V, u ∈ U.toFinset ∧ x.1 ∈ X u := fun x ↦ by
    have hx := x.2; simp only [X_tot, Set.mem_iUnion] at hx
    obtain ⟨u, hu, hxu⟩ := hx; exact ⟨u, hu, hxu⟩
  let owner : X_tot → V := fun x ↦ (hex_owner x).choose
  have howner_mem : ∀ x : X_tot, owner x ∈ U.toFinset ∧ x.1 ∈ X (owner x) :=
    fun x ↦ (hex_owner x).choose_spec
  let attach : X_tot → ↥(X_totᶜ : Set V) := fun x ↦
    ⟨owner x, hU_compl ((Set.mem_toFinset).mp (howner_mem x).1)⟩
  have hadj : ∀ x : X_tot, G.Adj x.1 (attach x).1 := fun x ↦
    (hX_sub (owner x) (howner_mem x).1 (howner_mem x).2).1.symm
  obtain ⟨T, hT_le, hT_tree, hT_X, hT_compl⟩ :=
    exists_tree_of_attach_leaves X_tot hT₀.1 hT₀.2.1 attach hadj
  refine ⟨T, isSpanningGoodTree_iff.mpr ⟨hT_le, isGoodTree_iff.mpr
    ⟨hT_tree, fun v hvU ↦ ?_, fun u huU ↦ ?_⟩⟩⟩
  · by_cases hvX : v ∈ X_tot
    · exact Or.inl (hT_X ⟨v, hvX⟩)
    · have hemp : {x : X_tot | attach x = ⟨v, hvX⟩} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦
          hvU ((show owner x = v from congrArg Subtype.val hx) ▸
            (Set.mem_toFinset).mp (howner_mem x).1)
      have hnc := hT_compl ⟨v, hvX⟩; rw [hemp, Set.ncard_empty, add_zero] at hnc
      have hsf := ((isStemFreeTree_iff_degree_eq_one_or_le hcard2).mp hT₀.2).2 ⟨v, hvX⟩
      rw [← T₀.ncard_neighborSet] at hsf; rwa [hnc]
  · have huXc : u ∈ X_totᶜ := hU_compl huU
    have hfib : Subtype.val '' {x : X_tot | attach x = ⟨u, huXc⟩} = X u := by
      ext z; simp only [Set.mem_image, Set.mem_ofPred]
      refine ⟨fun ⟨x, hxu, hxz⟩ ↦
        hxz ▸ (show owner x = u from congrArg Subtype.val hxu) ▸ (howner_mem x).2,
        fun hzu ↦ ?_⟩
      have hzX : z ∈ X_tot := by
        simp only [X_tot, Set.mem_iUnion]; exact ⟨u, (Set.mem_toFinset).mpr huU, hzu⟩
      refine ⟨⟨z, hzX⟩, Subtype.ext (by_contra fun hne ↦ ?_), rfl⟩
      exact (hX_disj (owner ⟨z, hzX⟩) (howner_mem ⟨z, hzX⟩).1 u
        ((Set.mem_toFinset).mpr huU) hne).le_bot ⟨(howner_mem ⟨z, hzX⟩).2, hzu⟩
    have hfib_nc : {x : X_tot | attach x = ⟨u, huXc⟩}.ncard = k - 1 := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, hfib,
        hX_card u ((Set.mem_toFinset).mpr huU)]
    have hdeg_pos : 1 ≤ (T₀.neighborSet ⟨u, huXc⟩).ncard := by
      have : Nontrivial ↥(X_totᶜ : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      rw [T₀.ncard_neighborSet]
      exact Nat.succ_le_of_lt (lt_of_lt_of_le
        hT₀.2.1.connected.preconnected.minDegree_pos_of_nontrivial (T₀.minDegree_le_degree _))
    have hnc : (T.neighborSet u).ncard =
        (T₀.neighborSet ⟨u, huXc⟩).ncard + {x : X_tot | attach x = ⟨u, huXc⟩}.ncard :=
      hT_compl ⟨u, huXc⟩
    rw [hfib_nc] at hnc; omega

end GoodForestsAndTrees

/-! ### 4. Leaf-Attachment Gluing into a Spanning Good Tree -/

/-- **Leaf-Attachment Gluing**: if every vertex `s ∈ S` is attached via an edge of `G` to
`attach s ∈ Sᶜ` and `T_R` is a spanning `(k, Set.range attach)`-good tree of `G.induce Sᶜ`, then
`G` admits a `[2, k]`-spanning tree. -/
theorem exists_isSpanningStemFreeTree_of_goodTree_compl {V : Type*} [Finite V] {k : ℕ}
    {G : SimpleGraph V} {S : Set V} (attach : S → ↥(Sᶜ : Set V))
    (hadj : ∀ s : S, G.Adj s.1 (attach s).1) {T_R : SimpleGraph ↥(Sᶜ : Set V)}
    (hTR : IsSpanningGoodTree k (Set.range attach) (G.induce Sᶜ) T_R) :
    ∃ T : SimpleGraph V, G.IsSpanningStemFreeTree k T := by
  obtain ⟨hTR_le, hTR_good⟩ := isSpanningGoodTree_iff.mp hTR
  obtain ⟨hTR_tree, hTR_out, hTR_in⟩ := isGoodTree_iff.mp hTR_good
  obtain ⟨T, hT_le, hT_tree, hT_S, hT_compl⟩ :=
    exists_tree_of_attach_leaves S hTR_le hTR_tree attach hadj
  refine ⟨T, isSpanningStemFreeTree_iff.mpr ⟨hT_le, isStemFreeTree_iff.mpr ⟨hT_tree, fun v ↦ ?_⟩⟩⟩
  by_cases hv : v ∈ S
  · have hs : (T.neighborSet v).ncard = 1 := hT_S ⟨v, hv⟩; omega
  · let w : ↥(Sᶜ : Set V) := ⟨v, hv⟩
    have hnc : (T.neighborSet v).ncard = (T_R.neighborSet w).ncard + {s : S | attach s = w}.ncard :=
      hT_compl w
    by_cases hw : w ∈ Set.range attach
    · obtain ⟨s₀, hs₀⟩ := hw
      have hpos : 1 ≤ {s : S | attach s = w}.ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨s₀, hs₀⟩
      have hge : k ≤ (T_R.neighborSet w).ncard := hTR_in w ⟨s₀, hs₀⟩
      omega
    · have hemp : {s : S | attach s = w} = ∅ :=
        Set.eq_empty_of_forall_notMem fun s hs ↦ hw ⟨s, hs⟩
      rw [hemp, Set.ncard_empty, add_zero] at hnc
      have hout := hTR_out w hw; rw [hnc]; omega

end Papers.arxiv_2303_03762
