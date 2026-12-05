module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramesh Prasad Panda, "Characterizations of
   $p$-groups whose power graphs satisfy certain connectivity conditions", arXiv:2310.11809,
   https://arxiv.org/abs/2310.11809. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PowerGraph.Complement
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Cyclic Connectivity, Subgroup Difference Numbers, and Power Graph Foundations

This module formalizes the connectivity invariants, group-theoretic difference number, and
foundational power-graph lemmas from Section 1 and early Section 2 of Ramesh Prasad Panda,
*"Characterizations of $p$-groups whose power graphs satisfy certain connectivity conditions"*
(`arXiv:2310.11809`), under standard Lean axioms:

1. **Vertex cutsets and vertex connectivity**: `IsVertexCutset`, component and connectedness
   characterizations, graph-isomorphism invariance, and infimum characterizations of
   `SimpleGraph.vertexConnectivity` on finite graphs.
2. **Cyclic vertex cutsets and cyclic vertex connectivity**: `IsCyclicVertexCutset`,
   `IsCyclicallySeparable`, `cyclicVertexConnectivity`, cycle-walk and component characterizations,
   triangle-to-cycle and component-size helpers, attainment on finite cyclically separable graphs,
   and `Γ.vertexConnectivity ≤ cyclicVertexConnectivity Γ`.
3. **Cyclic edge connectivity**: `IsEdgeCutset`, `IsCyclicEdgeCutset`,
   `IsCyclicallyEdgeSeparable`, `cyclicEdgeConnectivity`, isomorphism invariance, and
   `Γ.edgeConnectivity ≤ cyclicEdgeConnectivity Γ`.
4. **Subgroup difference number $\partial(G)$**: `subgroupDiffCard`, `differenceNumber`, attainment
   on finite groups, characterizations of `differenceNumber G = 0`, `1 ≤ differenceNumber G`, and
   `2 ≤ differenceNumber G`, and finite $2$-group boundary witnesses.
5. **Power-graph notations and basic lemmas**: `properPowerGraph`, `properEnhancedPowerGraph`,
   `generatorSet` and its totient cardinality, `1 ∈ S` for every vertex cutset of `powerGraph G`,
   completeness of finite power graphs, non-adjacency across subgroup differences, and the
   Aalipour–Akbari–Cameron–Nikandish–Shaveisi equality criterion for `enhancedPowerGraph` and
   `powerGraph`.

## Main declarations

- `Papers.arxiv_2310_11809.IsVertexCutset`,
  `Papers.arxiv_2310_11809.vertexConnectivity_eq_iInf_isVertexCutset`,
  `Papers.arxiv_2310_11809.vertexConnectivity_eq_iInf_isVertexCutset_or_subsingleton`.
- `Papers.arxiv_2310_11809.IsCyclicVertexCutset`,
  `Papers.arxiv_2310_11809.isCyclicVertexCutset_iff_exists_components`,
  `Papers.arxiv_2310_11809.isCyclicVertexCutset_iff_exists_cycles`,
  `Papers.arxiv_2310_11809.exists_isCycle_induce_of_triangle`,
  `Papers.arxiv_2310_11809.three_le_ncard_supp_of_not_isAcyclic`,
  `Papers.arxiv_2310_11809.IsCyclicallySeparable`,
  `Papers.arxiv_2310_11809.cyclicVertexConnectivity`,
  `Papers.arxiv_2310_11809.vertexConnectivity_le_cyclicVertexConnectivity`.
- `Papers.arxiv_2310_11809.IsEdgeCutset`, `Papers.arxiv_2310_11809.IsCyclicEdgeCutset`,
  `Papers.arxiv_2310_11809.IsCyclicallyEdgeSeparable`,
  `Papers.arxiv_2310_11809.cyclicEdgeConnectivity`,
  `Papers.arxiv_2310_11809.edgeConnectivity_le_cyclicEdgeConnectivity`.
- `Papers.arxiv_2310_11809.subgroupDiffCard`, `Papers.arxiv_2310_11809.differenceNumber`,
  `Papers.arxiv_2310_11809.differenceNumber_eq_zero_iff`,
  `Papers.arxiv_2310_11809.one_le_differenceNumber_iff`,
  `Papers.arxiv_2310_11809.two_le_differenceNumber_iff`.
- `Papers.arxiv_2310_11809.properPowerGraph`,
  `Papers.arxiv_2310_11809.properEnhancedPowerGraph`,
  `Papers.arxiv_2310_11809.generatorSet`, `Papers.arxiv_2310_11809.ncard_generatorSet`,
  `Papers.arxiv_2310_11809.one_mem_of_isVertexCutset_powerGraph`,
  `Papers.arxiv_2310_11809.powerGraph_eq_top_iff_isCyclic_and_card_eq_prime_pow`,
  `Papers.arxiv_2310_11809.not_powerGraph_adj_of_mem_sdiff`,
  `Papers.arxiv_2310_11809.not_powerGraph_adj_of_inf_eq_bot`,
  `Papers.arxiv_2310_11809.enhancedPowerGraph_eq_powerGraph_iff`.

## Source correspondence

- Section 1, `main.tex` lines 68–69, 102: `IsVertexCutset`,
  `vertexConnectivity_eq_iInf_isVertexCutset`,
  `vertexConnectivity_eq_iInf_isVertexCutset_or_subsingleton`, `IsCyclicVertexCutset`,
  `IsCyclicallySeparable`, `cyclicVertexConnectivity`,
  `vertexConnectivity_le_cyclicVertexConnectivity`, `IsEdgeCutset`, `IsCyclicEdgeCutset`,
  `IsCyclicallyEdgeSeparable`, `cyclicEdgeConnectivity`,
  `edgeConnectivity_le_cyclicEdgeConnectivity`.
- Section 1, `main.tex` lines 79–85, 112, 120–123: `subgroupDiffCard`, `differenceNumber`,
  `differenceNumber_eq_zero_iff`, `one_le_differenceNumber_iff`, `two_le_differenceNumber_iff`,
  `enhancedPowerGraph_eq_powerGraph_iff`, `properPowerGraph`, `properEnhancedPowerGraph`,
  `generatorSet`, `ncard_generatorSet`.
- Section 2, `main.tex` lines 131–145 (Lemma 2.1 `\label{lemma}` and Lemma 2.2 `\label{lem_adj}`):
  `one_mem_of_isVertexCutset_powerGraph`, `powerGraph_eq_top_iff_isCyclic_and_card_eq_prime_pow`,
  `not_powerGraph_adj_of_mem_sdiff`, `not_powerGraph_adj_of_inf_eq_bot`.

## Formalization Notes

- In Section 1 (`main.tex`, line 84, `arXiv:2310.11809`), an inline remark writes that
  $\partial(G) \ge 2$ holds if and only if $G$ has no maximal subgroup of order $2$. Under the
  literal reading (`IsCoatom H ∧ Nat.card H = 2`), $\mathbb{Z}_2^3$ has no maximal subgroup of
  order $2$ yet satisfies $\partial(\mathbb{Z}_2^3) = 1$
  (`differenceNumber_elementaryAbelian_two_three`,
  `not_exists_isCoatom_card_two_elementaryAbelian_two_three`). Under the reading "maximal cyclic
  subgroup of order $2$", $\mathbb{Z}_4 \times \mathbb{Z}_2$ satisfies
  $\partial(\mathbb{Z}_4 \times \mathbb{Z}_2) \ge 2$ while possessing a maximal cyclic subgroup of
  order $2$ (`two_le_differenceNumber_zmod_four_prod_zmod_two`,
  `exists_maximalCyclicSubgroup_card_two_zmod_four_prod_zmod_two`), and cyclic $p$-groups of order
  $> 2$ have $\partial(G) = 0$. For finite groups, $2 \le \partial(G)$ holds iff $G$ has at least
  two distinct maximal cyclic subgroups of order $> 2$ (`two_le_differenceNumber_iff`).
-/

public section

namespace Papers.arxiv_2310_11809

/-! ### 1. Graph Cutsets, Cyclic Separability, and Cyclic Connectivity -/

section GraphHelpers

private def induceComplIso {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (e : Γ₁ ≃g Γ₂) (S : Set V₁) : Γ₁.induce Sᶜ ≃g Γ₂.induce (e '' S)ᶜ where
  toFun x := ⟨e x.1, by rw [Set.mem_compl_iff, e.injective.mem_set_image]; exact x.2⟩
  invFun y := ⟨e.symm y.1, fun hS ↦ y.2 ⟨e.symm y.1, hS, e.apply_symm_apply y.1⟩⟩
  left_inv x := Subtype.ext (e.left_inv x.1)
  right_inv y := Subtype.ext (e.right_inv y.1)
  map_rel_iff' := by
    intro x₁ x₂; change Γ₂.Adj (e x₁.1) (e x₂.1) ↔ Γ₁.Adj x₁.1 x₂.1; exact e.map_rel_iff

private def deleteEdgesImageIso {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (e : Γ₁ ≃g Γ₂) (F : Set (Sym2 V₁)) :
    Γ₁.deleteEdges F ≃g Γ₂.deleteEdges (Sym2.map e '' F) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [RelIso.coe_fn_toEquiv, SimpleGraph.deleteEdges_adj, e.map_rel_iff]
    refine and_congr_right fun _ ↦ not_congr ?_
    change Sym2.map e s(u, v) ∈ Sym2.map e '' F ↔ s(u, v) ∈ F
    exact (Sym2.map.injective e.injective).mem_set_image

private def connectedComponentToSimpleGraphIso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (φ : H₁ ≃g H₂) (C : H₁.ConnectedComponent) :
    C.toSimpleGraph ≃g (φ.connectedComponentEquiv C).toSimpleGraph where
  toFun x := ⟨φ x.1, SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr x.2⟩
  invFun y := ⟨φ.symm y.1, SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr y.2⟩
  left_inv x := Subtype.ext (φ.left_inv x.1)
  right_inv y := Subtype.ext (φ.right_inv y.1)
  map_rel_iff' := by
    intro x₁ x₂
    rw [SimpleGraph.ConnectedComponent.toSimpleGraph_adj,
      SimpleGraph.ConnectedComponent.toSimpleGraph_adj]
    exact φ.map_rel_iff

private lemma exists_two_cyclic_components_congr {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (φ : H₁ ≃g H₂) :
    (∃ C₁ C₂ : H₁.ConnectedComponent,
      C₁ ≠ C₂ ∧ ¬ C₁.toSimpleGraph.IsAcyclic ∧ ¬ C₂.toSimpleGraph.IsAcyclic) ↔
    (∃ C₁ C₂ : H₂.ConnectedComponent,
      C₁ ≠ C₂ ∧ ¬ C₁.toSimpleGraph.IsAcyclic ∧ ¬ C₂.toSimpleGraph.IsAcyclic) :=
  ⟨fun ⟨C₁, C₂, hne, h1, h2⟩ ↦ ⟨φ.connectedComponentEquiv C₁, φ.connectedComponentEquiv C₂,
    φ.connectedComponentEquiv.injective.ne hne,
    mt (connectedComponentToSimpleGraphIso φ C₁).isAcyclic_iff.mpr h1,
    mt (connectedComponentToSimpleGraphIso φ C₂).isAcyclic_iff.mpr h2⟩,
   fun ⟨D₁, D₂, hne, h1, h2⟩ ↦ ⟨φ.symm.connectedComponentEquiv D₁,
    φ.symm.connectedComponentEquiv D₂, φ.symm.connectedComponentEquiv.injective.ne hne,
    mt (connectedComponentToSimpleGraphIso φ.symm D₁).isAcyclic_iff.mpr h1,
    mt (connectedComponentToSimpleGraphIso φ.symm D₂).isAcyclic_iff.mpr h2⟩⟩

private lemma isCycle_of_map {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (f : H₁ →g H₂) {u : W₁} {p : H₁.Walk u u} (hp : (p.map f).IsCycle) : p.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def] at hp ⊢
  obtain ⟨htrail, hnnil, hnodup⟩ := hp
  refine ⟨?_, fun hnil ↦ hnnil (hnil ▸ rfl), ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def] at htrail ⊢
    rw [SimpleGraph.Walk.edges_map] at htrail
    exact htrail.of_map _
  · rw [SimpleGraph.Walk.support_map, ← List.map_tail] at hnodup
    exact hnodup.of_map _

private lemma map_induce_toHom {W : Type*} {H : SimpleGraph W} (T : Set W) {u v : W}
    (p : H.Walk u v) (hp : ∀ z ∈ p.support, z ∈ T) :
    (p.induce T hp).map (SimpleGraph.Embedding.induce T).toHom = p := by
  induction p with
  | nil => rfl
  | cons hadj rest ih =>
    simp only [SimpleGraph.Walk.induce_cons, SimpleGraph.Walk.map_cons]
    exact congrArg (SimpleGraph.Walk.cons hadj) (ih fun z hz ↦ hp z (by simp [hz]))

private lemma not_isAcyclic_toSimpleGraph_iff {W : Type*} {H : SimpleGraph W}
    (C : H.ConnectedComponent) :
    ¬ C.toSimpleGraph.IsAcyclic ↔ ∃ (u : W) (_ : u ∈ C) (c : H.Walk u u), c.IsCycle := by
  rw [SimpleGraph.not_isAcyclic_iff_exists_isCycle]
  refine ⟨fun ⟨v, c, hc⟩ ↦ ⟨v.1, v.2, c.map C.toSimpleGraph_hom, hc.map Subtype.val_injective⟩, ?_⟩
  rintro ⟨u, hu, c, hc⟩
  have hsupp : ∀ z ∈ c.support, z ∈ C.supp := fun z hz ↦ by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hu]
    exact (SimpleGraph.ConnectedComponent.sound
      (c.reachable_of_mem_support c.start_mem_support hz)).symm
  let cC : C.toSimpleGraph.Walk ⟨u, hu⟩ ⟨u, hu⟩ := c.induce C.supp hsupp
  have hmap : cC.map (SimpleGraph.Embedding.induce C.supp).toHom = c :=
    map_induce_toHom C.supp c hsupp
  exact ⟨⟨u, hu⟩, cC, isCycle_of_map (SimpleGraph.Embedding.induce C.supp).toHom (hmap ▸ hc)⟩

end GraphHelpers

/-! #### 1.1 Vertex Cutsets and Vertex Connectivity -/

section VertexCutsets

/-- A subset `S` of vertices of `Γ` is a **vertex cutset** if `Γ.induce Sᶜ` is not preconnected. -/
def IsVertexCutset {V : Type*} (Γ : SimpleGraph V) (S : Set V) : Prop :=
  ¬ (Γ.induce Sᶜ).Preconnected

lemma isVertexCutset_def {V : Type*} (Γ : SimpleGraph V) (S : Set V) :
    IsVertexCutset Γ S ↔ ¬ (Γ.induce Sᶜ).Preconnected := by rfl

@[simp, grind =] theorem isVertexCutset_iff {V : Type*} {Γ : SimpleGraph V} {S : Set V} :
    IsVertexCutset Γ S ↔ ¬ (Γ.induce Sᶜ).Preconnected := by rfl

/-- `S` is a vertex cutset of `Γ` iff `Γ.induce Sᶜ` has at least two connected components. -/
theorem isVertexCutset_iff_nontrivial_connectedComponent {V : Type*} {Γ : SimpleGraph V}
    {S : Set V} : IsVertexCutset Γ S ↔ Nontrivial (Γ.induce Sᶜ).ConnectedComponent := by
  rw [isVertexCutset_iff, ← SimpleGraph.subsingleton_connectedComponent_iff,
    not_subsingleton_iff_nontrivial]

/-- `S` is a vertex cutset of `Γ` iff `Sᶜ` is nonempty and `Γ.induce Sᶜ` is disconnected. -/
theorem isVertexCutset_iff_nonempty_and_not_connected {V : Type*} {Γ : SimpleGraph V}
    {S : Set V} : IsVertexCutset Γ S ↔ Nonempty ↑(Sᶜ : Set V) ∧ ¬ (Γ.induce Sᶜ).Connected := by
  rw [isVertexCutset_iff, SimpleGraph.connected_iff]
  refine ⟨fun h ↦ ⟨?_, fun hc ↦ h hc.1⟩, fun ⟨hne, hnc⟩ hpre ↦ hnc ⟨hpre, hne⟩⟩
  by_contra hemp; rw [not_nonempty_iff] at hemp; exact h SimpleGraph.Preconnected.of_subsingleton

/-- Complete graphs have no vertex cutsets. -/
theorem not_isVertexCutset_top {V : Type*} (S : Set V) :
    ¬ IsVertexCutset (⊤ : SimpleGraph V) S := by
  rw [isVertexCutset_iff]; push Not; intro u v
  obtain rfl | hne := eq_or_ne u v
  · exact .rfl
  · exact SimpleGraph.Adj.reachable (Subtype.coe_ne_coe.mpr hne)

/-- Graph isomorphisms preserve and reflect vertex cutsets under set image. -/
theorem Iso.isVertexCutset_iff {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (e : Γ₁ ≃g Γ₂) {S : Set V₁} : IsVertexCutset Γ₂ (e '' S) ↔ IsVertexCutset Γ₁ S := by
  rw [Papers.arxiv_2310_11809.isVertexCutset_iff, Papers.arxiv_2310_11809.isVertexCutset_iff]
  exact not_congr (induceComplIso e S).preconnected_iff.symm

/-- Graph isomorphisms preserve and reflect vertex cutsets under set preimage. -/
theorem Iso.isVertexCutset_preimage_iff {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁}
    {Γ₂ : SimpleGraph V₂} (e : Γ₁ ≃g Γ₂) {T : Set V₂} :
    IsVertexCutset Γ₁ (e ⁻¹' T) ↔ IsVertexCutset Γ₂ T := by
  rw [← Iso.isVertexCutset_iff e, e.surjective.image_preimage]

/-- Vertex connectivity is at most the extended cardinality of any vertex cutset. -/
theorem vertexConnectivity_le_encard_of_isVertexCutset {V : Type*} {Γ : SimpleGraph V}
    {S : Set V} (hS : IsVertexCutset Γ S) : Γ.vertexConnectivity ≤ S.encard := by
  rw [SimpleGraph.vertexConnectivity_def]
  refine iSup₂_le fun k hk ↦ ?_
  by_contra! hlt
  exact isVertexCutset_iff.mp hS ((SimpleGraph.isVertexConnected_iff.mp hk).2 hlt)

/-- On any finite nonempty graph `Γ`, `Γ.vertexConnectivity` equals the minimum cardinality of a
vertex set whose deletion yields a disconnected or trivial (`Subsingleton ↑Sᶜ`) subgraph. -/
theorem vertexConnectivity_eq_iInf_isVertexCutset_or_subsingleton {V : Type*} [Finite V]
    [Nonempty V] (Γ : SimpleGraph V) :
    Γ.vertexConnectivity =
      ⨅ (S : Set V) (_ : IsVertexCutset Γ S ∨ Subsingleton ↑(Sᶜ : Set V)), S.encard := by
  refine le_antisymm (le_iInf₂ fun S hS ↦ ?_) ?_
  · rcases hS with hcut | hsub
    · exact vertexConnectivity_le_encard_of_isVertexCutset hcut
    · have hsc : Sᶜ.encard ≤ 1 := Set.encard_le_one_iff_subsingleton.mpr
        fun x hx y hy ↦ congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨x, hx⟩ ⟨y, hy⟩)
      have huniv : S.encard + Sᶜ.encard = ENat.card V := by
        rw [← Set.encard_union_eq disjoint_compl_right, Set.union_compl_self, Set.encard_univ]
      have hle : Γ.vertexConnectivity + 1 ≤ S.encard + 1 :=
        Γ.vertexConnectivity_add_one_le_card.trans (huniv ▸ add_le_add le_rfl hsc)
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp hle
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp Γ.vertexConnectivity_ne_top
    have hnk : ¬ Γ.IsVertexConnected ((k + 1 : ℕ) : ℕ∞) := by
      rw [SimpleGraph.isVertexConnected_iff_le_vertexConnectivity (k + 1), ← hk]; norm_cast; omega
    rw [SimpleGraph.isVertexConnected_iff] at hnk
    by_cases hcard : ((k + 1 : ℕ) : ℕ∞) + 1 ≤ ENat.card V
    · have hex : ∃ S : Set V, S.encard < ((k + 1 : ℕ) : ℕ∞) ∧ ¬ (Γ.induce Sᶜ).Preconnected := by
        by_contra! hall; exact hnk ⟨hcard, fun s hs ↦ hall s hs⟩
      obtain ⟨S, hSlt, hSpre⟩ := hex
      have hSle : S.encard ≤ (k : ℕ∞) := Order.le_of_lt_add_one (by simpa using hSlt)
      exact (iInf₂_le S (Or.inl hSpre)).trans (hk ▸ hSle)
    · push Not at hcard
      have hcard_le : ENat.card V ≤ (k : ℕ∞) + 1 := Order.le_of_lt_add_one hcard
      obtain ⟨v₀⟩ := ‹Nonempty V›
      let S : Set V := ({v₀} : Set V)ᶜ
      have hSsub : Subsingleton ↑(Sᶜ : Set V) := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        have ha' : a = v₀ := by simpa [S] using ha
        have hb' : b = v₀ := by simpa [S] using hb
        exact Subtype.ext (ha'.trans hb'.symm)⟩
      have huniv : S.encard + 1 = ENat.card V := by
        rw [← Set.encard_singleton v₀, ← Set.encard_union_eq disjoint_compl_left,
          Set.compl_union_self, Set.encard_univ]
      have hSle : S.encard ≤ (k : ℕ∞) :=
        (ENat.add_le_add_iff_right ENat.one_ne_top).mp (huniv.symm ▸ hcard_le)
      exact (iInf₂_le S (Or.inr hSsub)).trans (hk ▸ hSle)

/-- On any finite non-complete graph `Γ`, `Γ.vertexConnectivity` equals the minimum cardinality of
a vertex cutset of `Γ`. -/
theorem vertexConnectivity_eq_iInf_isVertexCutset {V : Type*} [Finite V] {Γ : SimpleGraph V}
    (hntop : Γ ≠ ⊤) : Γ.vertexConnectivity = ⨅ (S : Set V) (_ : IsVertexCutset Γ S), S.encard := by
  refine le_antisymm (le_iInf₂ fun S hS ↦ vertexConnectivity_le_encard_of_isVertexCutset hS) ?_
  have hex_nonadj : ∃ u v : V, u ≠ v ∧ ¬ Γ.Adj u v := by
    by_contra! hall; apply hntop; ext u v; exact ⟨Γ.ne_of_adj, hall u v⟩
  obtain ⟨u, v, huv, hnadj⟩ := hex_nonadj
  have : Nonempty V := ⟨u⟩
  let S₀ : Set V := ({u, v} : Set V)ᶜ
  have hS₀ : IsVertexCutset Γ S₀ := by
    rw [isVertexCutset_iff]; intro hpre
    have hu : u ∈ S₀ᶜ := by simp [S₀]
    have hv : v ∈ S₀ᶜ := by simp [S₀]
    obtain ⟨p⟩ := hpre ⟨u, hu⟩ ⟨v, hv⟩
    have hne_uv : (⟨u, hu⟩ : ↑S₀ᶜ) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
    have hadj : Γ.Adj u p.snd.1 := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hne_uv)
    have hw : p.snd.1 ∈ ({u, v} : Set V) := by simpa [S₀] using p.snd.2
    rcases hw with hwu | hwv
    · rw [hwu] at hadj; exact Γ.loopless.irrefl u hadj
    · rw [hwv] at hadj; exact hnadj hadj
  have hcard_S₀ : S₀.encard + 2 = ENat.card V := by
    rw [← Set.encard_pair huv, ← Set.encard_union_eq disjoint_compl_left,
      Set.compl_union_self, Set.encard_univ]
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp Γ.vertexConnectivity_ne_top
  have hnk : ¬ Γ.IsVertexConnected ((k + 1 : ℕ) : ℕ∞) := by
    rw [SimpleGraph.isVertexConnected_iff_le_vertexConnectivity (k + 1), ← hk]; norm_cast; omega
  have hk_card : ((k + 1 : ℕ) : ℕ∞) + 1 ≤ ENat.card V := by
    have hk_le : (k : ℕ∞) ≤ S₀.encard := hk ▸ vertexConnectivity_le_encard_of_isVertexCutset hS₀
    calc
      ((k + 1 : ℕ) : ℕ∞) + 1 = (k : ℕ∞) + 2 := by norm_cast
      _ ≤ S₀.encard + 2 := add_le_add hk_le le_rfl
      _ = ENat.card V := hcard_S₀
  rw [SimpleGraph.isVertexConnected_iff] at hnk
  have hex : ∃ S : Set V, S.encard < ((k + 1 : ℕ) : ℕ∞) ∧ ¬ (Γ.induce Sᶜ).Preconnected := by
    by_contra! hall; exact hnk ⟨hk_card, fun s hs ↦ hall s hs⟩
  obtain ⟨S, hSlt, hSpre⟩ := hex
  have hSle : S.encard ≤ (k : ℕ∞) := Order.le_of_lt_add_one (by simpa using hSlt)
  exact (iInf₂_le S hSpre).trans (hk ▸ hSle)

end VertexCutsets

/-! #### 1.2 Cyclic Vertex Cutsets, Cyclic Separability, and Cyclic Vertex Connectivity -/

section CyclicVertexConnectivity

/-- A subset `S` of vertices of `Γ` is a **cyclic vertex cutset** if `S` is a vertex cutset of `Γ`
and `Γ.induce Sᶜ` has at least two distinct connected components containing cycles. -/
def IsCyclicVertexCutset {V : Type*} (Γ : SimpleGraph V) (S : Set V) : Prop :=
  IsVertexCutset Γ S ∧ ∃ C₁ C₂ : (Γ.induce Sᶜ).ConnectedComponent,
    C₁ ≠ C₂ ∧ ¬ C₁.toSimpleGraph.IsAcyclic ∧ ¬ C₂.toSimpleGraph.IsAcyclic

lemma isCyclicVertexCutset_def {V : Type*} (Γ : SimpleGraph V) (S : Set V) :
    IsCyclicVertexCutset Γ S ↔ IsVertexCutset Γ S ∧ ∃ C₁ C₂ : (Γ.induce Sᶜ).ConnectedComponent,
      C₁ ≠ C₂ ∧ ¬ C₁.toSimpleGraph.IsAcyclic ∧ ¬ C₂.toSimpleGraph.IsAcyclic := by rfl

@[simp, grind =]
theorem isCyclicVertexCutset_iff {V : Type*} {Γ : SimpleGraph V} {S : Set V} :
    IsCyclicVertexCutset Γ S ↔ IsVertexCutset Γ S ∧ ∃ C₁ C₂ : (Γ.induce Sᶜ).ConnectedComponent,
      C₁ ≠ C₂ ∧ ¬ C₁.toSimpleGraph.IsAcyclic ∧ ¬ C₂.toSimpleGraph.IsAcyclic := by rfl

/-- Every cyclic vertex cutset is a vertex cutset. -/
theorem IsCyclicVertexCutset.isVertexCutset {V : Type*} {Γ : SimpleGraph V} {S : Set V}
    (h : IsCyclicVertexCutset Γ S) : IsVertexCutset Γ S := h.1

/-- `S` is a cyclic vertex cutset of `Γ` iff `Γ.induce Sᶜ` has at least two distinct non-acyclic
connected components. -/
theorem isCyclicVertexCutset_iff_exists_components {V : Type*} {Γ : SimpleGraph V} {S : Set V} :
    IsCyclicVertexCutset Γ S ↔ ∃ C₁ C₂ : (Γ.induce Sᶜ).ConnectedComponent,
      C₁ ≠ C₂ ∧ ¬ C₁.toSimpleGraph.IsAcyclic ∧ ¬ C₂.toSimpleGraph.IsAcyclic :=
  ⟨And.right, fun ⟨C₁, C₂, hne, h1, h2⟩ ↦
    ⟨isVertexCutset_iff_nontrivial_connectedComponent.mpr ⟨C₁, C₂, hne⟩, C₁, C₂, hne, h1, h2⟩⟩

/-- `S` is a cyclic vertex cutset of `Γ` iff there exist two mutually unreachable vertices in `Sᶜ`
each supporting a cycle in `Γ.induce Sᶜ`. -/
theorem isCyclicVertexCutset_iff_exists_cycles {V : Type*} {Γ : SimpleGraph V} {S : Set V} :
    IsCyclicVertexCutset Γ S ↔ ∃ u₁ u₂ : ↑(Sᶜ : Set V), ¬ (Γ.induce Sᶜ).Reachable u₁ u₂ ∧
      (∃ c₁ : (Γ.induce Sᶜ).Walk u₁ u₁, c₁.IsCycle) ∧
      (∃ c₂ : (Γ.induce Sᶜ).Walk u₂ u₂, c₂.IsCycle) := by
  rw [isCyclicVertexCutset_iff_exists_components]
  refine ⟨?_, ?_⟩
  · rintro ⟨C₁, C₂, hne, h1, h2⟩
    obtain ⟨u₁, hu₁, c₁, hc₁⟩ := (not_isAcyclic_toSimpleGraph_iff C₁).mp h1
    obtain ⟨u₂, hu₂, c₂, hc₂⟩ := (not_isAcyclic_toSimpleGraph_iff C₂).mp h2
    refine ⟨u₁, u₂, fun hr ↦ hne ?_, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    have heq₁ : (Γ.induce Sᶜ).connectedComponentMk u₁ = C₁ := hu₁
    have heq₂ : (Γ.induce Sᶜ).connectedComponentMk u₂ = C₂ := hu₂
    exact heq₁.symm.trans ((SimpleGraph.ConnectedComponent.sound hr).trans heq₂)
  · rintro ⟨u₁, u₂, hnr, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    exact ⟨(Γ.induce Sᶜ).connectedComponentMk u₁, (Γ.induce Sᶜ).connectedComponentMk u₂,
      fun heq ↦ hnr (SimpleGraph.ConnectedComponent.exact heq),
      (not_isAcyclic_toSimpleGraph_iff _).mpr ⟨u₁, rfl, c₁, hc₁⟩,
      (not_isAcyclic_toSimpleGraph_iff _).mpr ⟨u₂, rfl, c₂, hc₂⟩⟩

/-- Graph isomorphisms preserve and reflect cyclic vertex cutsets under set image. -/
theorem Iso.isCyclicVertexCutset_iff {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (e : Γ₁ ≃g Γ₂) {S : Set V₁} :
    IsCyclicVertexCutset Γ₂ (e '' S) ↔ IsCyclicVertexCutset Γ₁ S := by
  rw [isCyclicVertexCutset_iff_exists_components, isCyclicVertexCutset_iff_exists_components]
  exact (exists_two_cyclic_components_congr (induceComplIso e S)).symm

/-- Graph isomorphisms preserve and reflect cyclic vertex cutsets under set preimage. -/
theorem Iso.isCyclicVertexCutset_preimage_iff {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁}
    {Γ₂ : SimpleGraph V₂} (e : Γ₁ ≃g Γ₂) {T : Set V₂} :
    IsCyclicVertexCutset Γ₁ (e ⁻¹' T) ↔ IsCyclicVertexCutset Γ₂ T := by
  rw [← Iso.isCyclicVertexCutset_iff e, e.surjective.image_preimage]

/-- Three pairwise adjacent vertices `x, y, z ∈ T` in `Γ` form a `3`-cycle in `Γ.induce T`. -/
theorem exists_isCycle_induce_of_triangle {V : Type*} {Γ : SimpleGraph V} {T : Set V}
    {x y z : V} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (hxy : Γ.Adj x y) (hyz : Γ.Adj y z) (hzx : Γ.Adj z x) :
    ∃ c : (Γ.induce T).Walk ⟨x, hx⟩ ⟨x, hx⟩, c.IsCycle := by
  let u : ↑T := ⟨x, hx⟩; let v : ↑T := ⟨y, hy⟩; let w : ↑T := ⟨z, hz⟩
  have huv : (Γ.induce T).Adj u v := hxy
  have hvw : (Γ.induce T).Adj v w := hyz
  have hwu : (Γ.induce T).Adj w u := hzx
  refine ⟨.cons huv (.cons hvw (.cons hwu .nil)), ?_⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
    exact ⟨⟨SimpleGraph.Walk.IsPath.nil, by simp [hwu.ne]⟩, by simp [hvw.ne, huv.ne.symm]⟩
  · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huv.ne h1
      · exact hwu.ne.symm h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hwu.ne.symm h1
      · exact hvw.ne h2

/-- If `x, y, z ∈ T` are pairwise adjacent in `Γ`, the component of `⟨x, hx⟩` in `Γ.induce T` is
not acyclic. -/
theorem not_isAcyclic_connectedComponentMk_induce_of_triangle {V : Type*} {Γ : SimpleGraph V}
    {T : Set V} {x y z : V} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (hxy : Γ.Adj x y) (hyz : Γ.Adj y z) (hzx : Γ.Adj z x) :
    ¬ ((Γ.induce T).connectedComponentMk ⟨x, hx⟩).toSimpleGraph.IsAcyclic := by
  obtain ⟨c, hc⟩ := exists_isCycle_induce_of_triangle hx hy hz hxy hyz hzx
  exact (not_isAcyclic_toSimpleGraph_iff _).mpr ⟨⟨x, hx⟩, rfl, c, hc⟩

/-- Every non-acyclic connected component `C` has extended cardinality at least `3`. -/
theorem three_le_card_of_not_isAcyclic {W : Type*} {H : SimpleGraph W}
    {C : H.ConnectedComponent} (hC : ¬ C.toSimpleGraph.IsAcyclic) : 3 ≤ ENat.card C := by
  by_contra! hlt
  exact hC (SimpleGraph.IsAcyclic.of_card_le_two (Order.le_of_lt_add_one hlt))

/-- On a finite vertex type, every non-acyclic connected component `C` satisfies
`3 ≤ C.supp.ncard`. -/
theorem three_le_ncard_supp_of_not_isAcyclic {W : Type*} [Finite W] {H : SimpleGraph W}
    {C : H.ConnectedComponent} (hC : ¬ C.toSimpleGraph.IsAcyclic) : 3 ≤ C.supp.ncard := by
  have hcard : (3 : ℕ∞) ≤ (C.supp.ncard : ℕ∞) := by
    rw [(Set.toFinite C.supp).cast_ncard_eq, C.encard_supp]
    exact three_le_card_of_not_isAcyclic hC
  exact_mod_cast hcard

/-- A simple graph `Γ` is **cyclically separable** if it possesses a cyclic vertex cutset. -/
def IsCyclicallySeparable {V : Type*} (Γ : SimpleGraph V) : Prop :=
  ∃ S : Set V, IsCyclicVertexCutset Γ S

lemma isCyclicallySeparable_def {V : Type*} (Γ : SimpleGraph V) :
    IsCyclicallySeparable Γ ↔ ∃ S : Set V, IsCyclicVertexCutset Γ S := by rfl

@[simp, grind =] theorem isCyclicallySeparable_iff {V : Type*} {Γ : SimpleGraph V} :
    IsCyclicallySeparable Γ ↔ ∃ S : Set V, IsCyclicVertexCutset Γ S := by rfl

/-- Complete graphs are not cyclically separable. -/
theorem not_isCyclicallySeparable_top {V : Type*} :
    ¬ IsCyclicallySeparable (⊤ : SimpleGraph V) :=
  fun ⟨S, hS⟩ ↦ not_isVertexCutset_top S hS.1

/-- Graph isomorphisms preserve cyclic separability. -/
theorem isCyclicallySeparable_congr {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (e : Γ₁ ≃g Γ₂) : IsCyclicallySeparable Γ₁ ↔ IsCyclicallySeparable Γ₂ :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨e '' S, (Iso.isCyclicVertexCutset_iff e).mpr hS⟩,
   fun ⟨T, hT⟩ ↦ ⟨e.symm '' T, (Iso.isCyclicVertexCutset_iff e.symm).mpr hT⟩⟩

/-- The **cyclic vertex connectivity** $c\kappa(\Gamma)$ of a simple graph `Γ`: the infimum in `ℕ∞`
of the extended cardinalities of all cyclic vertex cutsets of `Γ`. -/
noncomputable def cyclicVertexConnectivity {V : Type*} (Γ : SimpleGraph V) : ℕ∞ :=
  ⨅ (S : Set V) (_ : IsCyclicVertexCutset Γ S), S.encard

lemma cyclicVertexConnectivity_def {V : Type*} (Γ : SimpleGraph V) :
    cyclicVertexConnectivity Γ = ⨅ (S : Set V) (_ : IsCyclicVertexCutset Γ S), S.encard := by rfl

/-- Every cyclic vertex cutset has extended cardinality at least `cyclicVertexConnectivity Γ`. -/
theorem cyclicVertexConnectivity_le_encard_of_isCyclicVertexCutset {V : Type*}
    {Γ : SimpleGraph V} {S : Set V} (hS : IsCyclicVertexCutset Γ S) :
    cyclicVertexConnectivity Γ ≤ S.encard := by
  rw [cyclicVertexConnectivity_def]; exact iInf₂_le S hS

/-- Graph isomorphisms preserve cyclic vertex connectivity. -/
theorem cyclicVertexConnectivity_congr {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁}
    {Γ₂ : SimpleGraph V₂} (e : Γ₁ ≃g Γ₂) :
    cyclicVertexConnectivity Γ₁ = cyclicVertexConnectivity Γ₂ := by
  refine le_antisymm ?_ ?_
  · rw [cyclicVertexConnectivity_def]; refine le_iInf₂ fun T hT ↦ ?_
    have hS : IsCyclicVertexCutset Γ₁ (e ⁻¹' T) := (Iso.isCyclicVertexCutset_preimage_iff e).mpr hT
    have hcard : (e ⁻¹' T).encard = T.encard := calc
      (e ⁻¹' T).encard = (e '' (e ⁻¹' T)).encard := (e.injective.encard_image _).symm
      _ = T.encard := congrArg Set.encard (e.surjective.image_preimage T)
    exact (cyclicVertexConnectivity_le_encard_of_isCyclicVertexCutset hS).trans hcard.le
  · rw [cyclicVertexConnectivity_def]; refine le_iInf₂ fun S hS ↦ ?_
    have hT : IsCyclicVertexCutset Γ₂ (e '' S) := (Iso.isCyclicVertexCutset_iff e).mpr hS
    exact (cyclicVertexConnectivity_le_encard_of_isCyclicVertexCutset hT).trans
      (e.injective.encard_image S).le

/-- If `Γ` has no cyclic vertex cutset, then `cyclicVertexConnectivity Γ = ⊤`. -/
theorem cyclicVertexConnectivity_eq_top_of_not_isCyclicallySeparable {V : Type*}
    {Γ : SimpleGraph V} (h : ¬ IsCyclicallySeparable Γ) : cyclicVertexConnectivity Γ = ⊤ := by
  rw [cyclicVertexConnectivity_def, iInf_eq_top]; intro S; rw [iInf_eq_top]
  exact fun hS ↦ (h ⟨S, hS⟩).elim

/-- On a finite vertex type, `cyclicVertexConnectivity Γ = ⊤` iff `Γ` is not cyclically
separable. -/
@[simp] theorem cyclicVertexConnectivity_eq_top_iff {V : Type*} [Finite V] {Γ : SimpleGraph V} :
    cyclicVertexConnectivity Γ = ⊤ ↔ ¬ IsCyclicallySeparable Γ := by
  refine ⟨fun htop ⟨S, hS⟩ ↦ ?_, cyclicVertexConnectivity_eq_top_of_not_isCyclicallySeparable⟩
  exact (Set.toFinite S).encard_lt_top.not_ge
    (htop ▸ cyclicVertexConnectivity_le_encard_of_isCyclicVertexCutset hS)

/-- On a finite vertex type, `cyclicVertexConnectivity Γ ≠ ⊤` iff `Γ` is cyclically separable. -/
theorem cyclicVertexConnectivity_ne_top_iff {V : Type*} [Finite V] {Γ : SimpleGraph V} :
    cyclicVertexConnectivity Γ ≠ ⊤ ↔ IsCyclicallySeparable Γ := by
  simp [cyclicVertexConnectivity_eq_top_iff]

/-- Every finite cyclically separable graph possesses a cyclic vertex cutset of minimum
cardinality. -/
theorem exists_isCyclicVertexCutset_encard_eq {V : Type*} [Finite V] {Γ : SimpleGraph V}
    (h : IsCyclicallySeparable Γ) :
    ∃ S : Set V, IsCyclicVertexCutset Γ S ∧ S.encard = cyclicVertexConnectivity Γ := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (cyclicVertexConnectivity_ne_top_iff.mpr h)
  have hex : ∃ S : Set V, IsCyclicVertexCutset Γ S ∧ S.encard < (n : ℕ∞) + 1 := by
    by_contra! hall
    have hle : (n : ℕ∞) + 1 ≤ cyclicVertexConnectivity Γ := by
      rw [cyclicVertexConnectivity_def]; exact le_iInf₂ hall
    rw [← hn] at hle; norm_cast at hle; omega
  obtain ⟨S, hS, hlt⟩ := hex
  exact ⟨S, hS, le_antisymm (hn ▸ Order.le_of_lt_add_one hlt)
    (cyclicVertexConnectivity_le_encard_of_isCyclicVertexCutset hS)⟩

/-- For every simple graph `Γ`, vertex connectivity is bounded above by cyclic vertex connectivity
($\kappa(\Gamma) \le c\kappa(\Gamma)$). -/
theorem vertexConnectivity_le_cyclicVertexConnectivity {V : Type*} (Γ : SimpleGraph V) :
    Γ.vertexConnectivity ≤ cyclicVertexConnectivity Γ := by
  rw [cyclicVertexConnectivity_def]
  exact le_iInf₂ fun _ hS ↦ vertexConnectivity_le_encard_of_isVertexCutset hS.1

end CyclicVertexConnectivity

/-! #### 1.3 Analogous Cyclic Edge Connectivity -/

section CyclicEdgeConnectivity

/-- A subset `F` of edges is an **edge cutset** of `Γ` if `Γ.deleteEdges F` is not preconnected. -/
def IsEdgeCutset {V : Type*} (Γ : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  ¬ (Γ.deleteEdges F).Preconnected

lemma isEdgeCutset_def {V : Type*} (Γ : SimpleGraph V) (F : Set (Sym2 V)) :
    IsEdgeCutset Γ F ↔ ¬ (Γ.deleteEdges F).Preconnected := by rfl

@[simp, grind =] theorem isEdgeCutset_iff {V : Type*} {Γ : SimpleGraph V} {F : Set (Sym2 V)} :
    IsEdgeCutset Γ F ↔ ¬ (Γ.deleteEdges F).Preconnected := by rfl

/-- `F` is an edge cutset of `Γ` iff `Γ.deleteEdges F` has at least two connected components. -/
theorem isEdgeCutset_iff_nontrivial_connectedComponent {V : Type*} {Γ : SimpleGraph V}
    {F : Set (Sym2 V)} : IsEdgeCutset Γ F ↔ Nontrivial (Γ.deleteEdges F).ConnectedComponent := by
  rw [isEdgeCutset_iff, ← SimpleGraph.subsingleton_connectedComponent_iff,
    not_subsingleton_iff_nontrivial]

/-- Graph isomorphisms preserve and reflect edge cutsets under `Sym2.map` image. -/
theorem Iso.isEdgeCutset_iff {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (e : Γ₁ ≃g Γ₂) {F : Set (Sym2 V₁)} :
    IsEdgeCutset Γ₂ (Sym2.map e '' F) ↔ IsEdgeCutset Γ₁ F := by
  rw [Papers.arxiv_2310_11809.isEdgeCutset_iff, Papers.arxiv_2310_11809.isEdgeCutset_iff]
  exact not_congr (deleteEdgesImageIso e F).preconnected_iff.symm

/-- Edge connectivity is at most the extended cardinality of any edge cutset. -/
theorem edgeConnectivity_le_encard_of_isEdgeCutset {V : Type*} {Γ : SimpleGraph V}
    {F : Set (Sym2 V)} (hF : IsEdgeCutset Γ F) : Γ.edgeConnectivity ≤ F.encard := by
  by_contra! hlt
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  have hec : Γ.IsEdgeConnected (F.encard + 1) :=
    SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity.mpr (Order.add_one_le_of_lt hlt)
  have hlt1 : F.encard < F.encard + 1 := by rw [← hn]; norm_cast; omega
  exact isEdgeCutset_iff.mp hF (SimpleGraph.isEdgeConnected_iff.mp hec hlt1)

/-- A subset `F` of edges is a **cyclic edge cutset** of `Γ` if `F` is an edge cutset of `Γ` and
`Γ.deleteEdges F` has at least two distinct connected components containing cycles. -/
def IsCyclicEdgeCutset {V : Type*} (Γ : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  IsEdgeCutset Γ F ∧ ∃ C₁ C₂ : (Γ.deleteEdges F).ConnectedComponent,
    C₁ ≠ C₂ ∧ ¬ C₁.toSimpleGraph.IsAcyclic ∧ ¬ C₂.toSimpleGraph.IsAcyclic

lemma isCyclicEdgeCutset_def {V : Type*} (Γ : SimpleGraph V) (F : Set (Sym2 V)) :
    IsCyclicEdgeCutset Γ F ↔ IsEdgeCutset Γ F ∧ ∃ C₁ C₂ : (Γ.deleteEdges F).ConnectedComponent,
      C₁ ≠ C₂ ∧ ¬ C₁.toSimpleGraph.IsAcyclic ∧ ¬ C₂.toSimpleGraph.IsAcyclic := by rfl

@[simp, grind =]
theorem isCyclicEdgeCutset_iff {V : Type*} {Γ : SimpleGraph V} {F : Set (Sym2 V)} :
    IsCyclicEdgeCutset Γ F ↔ IsEdgeCutset Γ F ∧ ∃ C₁ C₂ : (Γ.deleteEdges F).ConnectedComponent,
      C₁ ≠ C₂ ∧ ¬ C₁.toSimpleGraph.IsAcyclic ∧ ¬ C₂.toSimpleGraph.IsAcyclic := by rfl

/-- Every cyclic edge cutset is an edge cutset. -/
theorem IsCyclicEdgeCutset.isEdgeCutset {V : Type*} {Γ : SimpleGraph V} {F : Set (Sym2 V)}
    (h : IsCyclicEdgeCutset Γ F) : IsEdgeCutset Γ F := h.1

/-- `F` is a cyclic edge cutset of `Γ` iff `Γ.deleteEdges F` has at least two distinct non-acyclic
connected components. -/
theorem isCyclicEdgeCutset_iff_exists_components {V : Type*} {Γ : SimpleGraph V}
    {F : Set (Sym2 V)} :
    IsCyclicEdgeCutset Γ F ↔ ∃ C₁ C₂ : (Γ.deleteEdges F).ConnectedComponent,
      C₁ ≠ C₂ ∧ ¬ C₁.toSimpleGraph.IsAcyclic ∧ ¬ C₂.toSimpleGraph.IsAcyclic :=
  ⟨And.right, fun ⟨C₁, C₂, hne, h1, h2⟩ ↦
    ⟨isEdgeCutset_iff_nontrivial_connectedComponent.mpr ⟨C₁, C₂, hne⟩, C₁, C₂, hne, h1, h2⟩⟩

/-- `F` is a cyclic edge cutset of `Γ` iff there exist two mutually unreachable vertices in
`Γ.deleteEdges F` each supporting a cycle in `Γ.deleteEdges F`. -/
theorem isCyclicEdgeCutset_iff_exists_cycles {V : Type*} {Γ : SimpleGraph V}
    {F : Set (Sym2 V)} :
    IsCyclicEdgeCutset Γ F ↔ ∃ u₁ u₂ : V, ¬ (Γ.deleteEdges F).Reachable u₁ u₂ ∧
      (∃ c₁ : (Γ.deleteEdges F).Walk u₁ u₁, c₁.IsCycle) ∧
      (∃ c₂ : (Γ.deleteEdges F).Walk u₂ u₂, c₂.IsCycle) := by
  rw [isCyclicEdgeCutset_iff_exists_components]
  refine ⟨?_, ?_⟩
  · rintro ⟨C₁, C₂, hne, h1, h2⟩
    obtain ⟨u₁, hu₁, c₁, hc₁⟩ := (not_isAcyclic_toSimpleGraph_iff C₁).mp h1
    obtain ⟨u₂, hu₂, c₂, hc₂⟩ := (not_isAcyclic_toSimpleGraph_iff C₂).mp h2
    refine ⟨u₁, u₂, fun hr ↦ hne ?_, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    have heq₁ : (Γ.deleteEdges F).connectedComponentMk u₁ = C₁ := hu₁
    have heq₂ : (Γ.deleteEdges F).connectedComponentMk u₂ = C₂ := hu₂
    exact heq₁.symm.trans ((SimpleGraph.ConnectedComponent.sound hr).trans heq₂)
  · rintro ⟨u₁, u₂, hnr, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    exact ⟨(Γ.deleteEdges F).connectedComponentMk u₁, (Γ.deleteEdges F).connectedComponentMk u₂,
      fun heq ↦ hnr (SimpleGraph.ConnectedComponent.exact heq),
      (not_isAcyclic_toSimpleGraph_iff _).mpr ⟨u₁, rfl, c₁, hc₁⟩,
      (not_isAcyclic_toSimpleGraph_iff _).mpr ⟨u₂, rfl, c₂, hc₂⟩⟩

/-- Graph isomorphisms preserve and reflect cyclic edge cutsets under `Sym2.map` image. -/
theorem Iso.isCyclicEdgeCutset_iff {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (e : Γ₁ ≃g Γ₂) {F : Set (Sym2 V₁)} :
    IsCyclicEdgeCutset Γ₂ (Sym2.map e '' F) ↔ IsCyclicEdgeCutset Γ₁ F := by
  rw [isCyclicEdgeCutset_iff_exists_components, isCyclicEdgeCutset_iff_exists_components]
  exact (exists_two_cyclic_components_congr (deleteEdgesImageIso e F)).symm

/-- A simple graph `Γ` is **cyclically edge-separable** if it possesses a cyclic edge cutset. -/
def IsCyclicallyEdgeSeparable {V : Type*} (Γ : SimpleGraph V) : Prop :=
  ∃ F : Set (Sym2 V), IsCyclicEdgeCutset Γ F

lemma isCyclicallyEdgeSeparable_def {V : Type*} (Γ : SimpleGraph V) :
    IsCyclicallyEdgeSeparable Γ ↔ ∃ F : Set (Sym2 V), IsCyclicEdgeCutset Γ F := by rfl

@[simp, grind =] theorem isCyclicallyEdgeSeparable_iff {V : Type*} {Γ : SimpleGraph V} :
    IsCyclicallyEdgeSeparable Γ ↔ ∃ F : Set (Sym2 V), IsCyclicEdgeCutset Γ F := by rfl

/-- Graph isomorphisms preserve cyclic edge separability. -/
theorem isCyclicallyEdgeSeparable_congr {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁}
    {Γ₂ : SimpleGraph V₂} (e : Γ₁ ≃g Γ₂) :
    IsCyclicallyEdgeSeparable Γ₁ ↔ IsCyclicallyEdgeSeparable Γ₂ :=
  ⟨fun ⟨F, hF⟩ ↦ ⟨Sym2.map e '' F, (Iso.isCyclicEdgeCutset_iff e).mpr hF⟩,
   fun ⟨E, hE⟩ ↦ ⟨Sym2.map e.symm '' E, (Iso.isCyclicEdgeCutset_iff e.symm).mpr hE⟩⟩

/-- The **cyclic edge connectivity** of a simple graph `Γ`: the infimum in `ℕ∞` of the extended
cardinalities of all cyclic edge cutsets of `Γ`. -/
noncomputable def cyclicEdgeConnectivity {V : Type*} (Γ : SimpleGraph V) : ℕ∞ :=
  ⨅ (F : Set (Sym2 V)) (_ : IsCyclicEdgeCutset Γ F), F.encard

lemma cyclicEdgeConnectivity_def {V : Type*} (Γ : SimpleGraph V) :
    cyclicEdgeConnectivity Γ = ⨅ (F : Set (Sym2 V)) (_ : IsCyclicEdgeCutset Γ F), F.encard := by rfl

/-- Every cyclic edge cutset has extended cardinality at least `cyclicEdgeConnectivity Γ`. -/
theorem cyclicEdgeConnectivity_le_encard_of_isCyclicEdgeCutset {V : Type*} {Γ : SimpleGraph V}
    {F : Set (Sym2 V)} (hF : IsCyclicEdgeCutset Γ F) : cyclicEdgeConnectivity Γ ≤ F.encard := by
  rw [cyclicEdgeConnectivity_def]; exact iInf₂_le F hF

/-- Graph isomorphisms preserve cyclic edge connectivity. -/
theorem cyclicEdgeConnectivity_congr {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁}
    {Γ₂ : SimpleGraph V₂} (e : Γ₁ ≃g Γ₂) :
    cyclicEdgeConnectivity Γ₁ = cyclicEdgeConnectivity Γ₂ := by
  refine le_antisymm ?_ ?_
  · rw [cyclicEdgeConnectivity_def]; refine le_iInf₂ fun E hE ↦ ?_
    have hF : IsCyclicEdgeCutset Γ₁ (Sym2.map e.symm '' E) :=
      (Iso.isCyclicEdgeCutset_iff e.symm).mpr hE
    exact (cyclicEdgeConnectivity_le_encard_of_isCyclicEdgeCutset hF).trans
      ((Sym2.map.injective e.symm.injective).encard_image E).le
  · rw [cyclicEdgeConnectivity_def]; refine le_iInf₂ fun F hF ↦ ?_
    have hE : IsCyclicEdgeCutset Γ₂ (Sym2.map e '' F) := (Iso.isCyclicEdgeCutset_iff e).mpr hF
    exact (cyclicEdgeConnectivity_le_encard_of_isCyclicEdgeCutset hE).trans
      ((Sym2.map.injective e.injective).encard_image F).le

/-- If `Γ` has no cyclic edge cutset, then `cyclicEdgeConnectivity Γ = ⊤`. -/
theorem cyclicEdgeConnectivity_eq_top_of_not_isCyclicallyEdgeSeparable {V : Type*}
    {Γ : SimpleGraph V} (h : ¬ IsCyclicallyEdgeSeparable Γ) : cyclicEdgeConnectivity Γ = ⊤ := by
  rw [cyclicEdgeConnectivity_def, iInf_eq_top]; intro F; rw [iInf_eq_top]
  exact fun hF ↦ (h ⟨F, hF⟩).elim

/-- On a finite vertex type, `cyclicEdgeConnectivity Γ = ⊤` iff `Γ` is not cyclically
edge-separable. -/
@[simp] theorem cyclicEdgeConnectivity_eq_top_iff {V : Type*} [Finite V] {Γ : SimpleGraph V} :
    cyclicEdgeConnectivity Γ = ⊤ ↔ ¬ IsCyclicallyEdgeSeparable Γ := by
  refine ⟨fun htop ⟨F, hF⟩ ↦ ?_, cyclicEdgeConnectivity_eq_top_of_not_isCyclicallyEdgeSeparable⟩
  exact (Set.toFinite F).encard_lt_top.not_ge
    (htop ▸ cyclicEdgeConnectivity_le_encard_of_isCyclicEdgeCutset hF)

/-- On a finite vertex type, `cyclicEdgeConnectivity Γ ≠ ⊤` iff `Γ` is cyclically
edge-separable. -/
theorem cyclicEdgeConnectivity_ne_top_iff {V : Type*} [Finite V] {Γ : SimpleGraph V} :
    cyclicEdgeConnectivity Γ ≠ ⊤ ↔ IsCyclicallyEdgeSeparable Γ := by
  simp [cyclicEdgeConnectivity_eq_top_iff]

/-- Every finite cyclically edge-separable graph possesses a cyclic edge cutset of minimum
cardinality. -/
theorem exists_isCyclicEdgeCutset_encard_eq {V : Type*} [Finite V] {Γ : SimpleGraph V}
    (h : IsCyclicallyEdgeSeparable Γ) :
    ∃ F : Set (Sym2 V), IsCyclicEdgeCutset Γ F ∧ F.encard = cyclicEdgeConnectivity Γ := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (cyclicEdgeConnectivity_ne_top_iff.mpr h)
  have hex : ∃ F : Set (Sym2 V), IsCyclicEdgeCutset Γ F ∧ F.encard < (n : ℕ∞) + 1 := by
    by_contra! hall
    have hle : (n : ℕ∞) + 1 ≤ cyclicEdgeConnectivity Γ := by
      rw [cyclicEdgeConnectivity_def]; exact le_iInf₂ hall
    rw [← hn] at hle; norm_cast at hle; omega
  obtain ⟨F, hF, hlt⟩ := hex
  exact ⟨F, hF, le_antisymm (hn ▸ Order.le_of_lt_add_one hlt)
    (cyclicEdgeConnectivity_le_encard_of_isCyclicEdgeCutset hF)⟩

/-- For every simple graph `Γ`, edge connectivity is bounded above by cyclic edge connectivity. -/
theorem edgeConnectivity_le_cyclicEdgeConnectivity {V : Type*} (Γ : SimpleGraph V) :
    Γ.edgeConnectivity ≤ cyclicEdgeConnectivity Γ := by
  rw [cyclicEdgeConnectivity_def]
  exact le_iInf₂ fun _ hF ↦ edgeConnectivity_le_encard_of_isEdgeCutset hF.1

end CyclicEdgeConnectivity

/-! ### 2. Subgroup Difference Number $\partial(G)$ and Power-Graph Foundations -/

section DifferenceNumber

/-- For subgroups `M, N ≤ G`, the minimum difference cardinality
$\mathrm{d}(M, N) = \min(|M \setminus N|, |N \setminus M|)$. -/
noncomputable def subgroupDiffCard {G : Type*} [Group G] (M N : Subgroup G) : ℕ :=
  min ((M : Set G) \ N).ncard ((N : Set G) \ M).ncard

lemma subgroupDiffCard_def {G : Type*} [Group G] (M N : Subgroup G) :
    subgroupDiffCard M N = min ((M : Set G) \ N).ncard ((N : Set G) \ M).ncard := by rfl

/-- `subgroupDiffCard` is symmetric in its two subgroup arguments. -/
theorem subgroupDiffCard_comm {G : Type*} [Group G] (M N : Subgroup G) :
    subgroupDiffCard M N = subgroupDiffCard N M := min_comm _ _

/-- The difference cardinality of a subgroup with itself is `0`. -/
@[simp] theorem subgroupDiffCard_self {G : Type*} [Group G] (M : Subgroup G) :
    subgroupDiffCard M M = 0 := by simp [subgroupDiffCard_def]

/-- Group isomorphisms preserve `subgroupDiffCard` under subgroup image. -/
theorem subgroupDiffCard_map {G H : Type*} [Group G] [Group H] (e : G ≃* H) (M N : Subgroup G) :
    subgroupDiffCard (M.map e.toMonoidHom) (N.map e.toMonoidHom) = subgroupDiffCard M N := by
  have hcard : ∀ A B : Subgroup G,
      (((A.map e.toMonoidHom : Subgroup H) : Set H) \ (B.map e.toMonoidHom : Subgroup H)).ncard =
        ((A : Set G) \ B).ncard := fun A B ↦ by
    rw [Subgroup.coe_map, Subgroup.coe_map, MulEquiv.coe_toMonoidHom,
      ← Set.image_sdiff e.injective, Set.ncard_image_of_injective _ e.injective]
  rw [subgroupDiffCard_def, subgroupDiffCard_def, hcard M N, hcard N M]

/-- In a finite group `G`, `((M : Set G) \ N).ncard = Nat.card M - Nat.card ↥(M ⊓ N)`. -/
theorem ncard_sdiff_subgroup {G : Type*} [Group G] [Finite G] (M N : Subgroup G) :
    ((M : Set G) \ N).ncard = Nat.card M - Nat.card ↥(M ⊓ N) := by
  have heq : (M : Set G) \ (N : Set G) = (M : Set G) \ ((M ⊓ N : Subgroup G) : Set G) := by
    ext x; simp only [Set.mem_sdiff, SetLike.mem_coe, Subgroup.mem_inf]; tauto
  rw [heq, Set.ncard_sdiff (show ((M ⊓ N : Subgroup G) : Set G) ⊆ (M : Set G) from inf_le_left)
    (Set.toFinite _), ← Nat.card_coe_set_eq (M : Set G),
    ← Nat.card_coe_set_eq ((M ⊓ N : Subgroup G) : Set G)]
  rfl

/-- The **difference number** $\partial(G)$ of a group `G`: the supremum of `subgroupDiffCard M N`
over all maximal cyclic subgroups `M, N` of `G`. -/
noncomputable def differenceNumber (G : Type*) [Group G] : ℕ :=
  sSup {k : ℕ | ∃ M ∈ Group.maximalCyclicSubgroups G,
    ∃ N ∈ Group.maximalCyclicSubgroups G, k = subgroupDiffCard M N}

lemma differenceNumber_def (G : Type*) [Group G] :
    differenceNumber G = sSup {k : ℕ | ∃ M ∈ Group.maximalCyclicSubgroups G,
      ∃ N ∈ Group.maximalCyclicSubgroups G, k = subgroupDiffCard M N} := by rfl

/-- Isomorphic groups have equal difference numbers. -/
theorem differenceNumber_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    differenceNumber G = differenceNumber H := by
  rw [differenceNumber_def, differenceNumber_def]
  congr 1; ext k; refine ⟨?_, ?_⟩
  · rintro ⟨M, hM, N, hN, rfl⟩
    exact ⟨M.map e.toMonoidHom, Group.mem_maximalCyclicSubgroups_iff.mpr
      ((Group.isMaximalCyclicSubgroup_map_iff e).mpr (Group.mem_maximalCyclicSubgroups_iff.mp hM)),
      N.map e.toMonoidHom, Group.mem_maximalCyclicSubgroups_iff.mpr
      ((Group.isMaximalCyclicSubgroup_map_iff e).mpr (Group.mem_maximalCyclicSubgroups_iff.mp hN)),
      (subgroupDiffCard_map e M N).symm⟩
  · rintro ⟨M', hM', N', hN', rfl⟩
    exact ⟨M'.map e.symm.toMonoidHom, Group.mem_maximalCyclicSubgroups_iff.mpr
      ((Group.isMaximalCyclicSubgroup_map_iff e.symm).mpr
        (Group.mem_maximalCyclicSubgroups_iff.mp hM')),
      N'.map e.symm.toMonoidHom, Group.mem_maximalCyclicSubgroups_iff.mpr
      ((Group.isMaximalCyclicSubgroup_map_iff e.symm).mpr
        (Group.mem_maximalCyclicSubgroups_iff.mp hN')),
      (subgroupDiffCard_map e.symm M' N').symm⟩

private lemma maximalCyclicSubgroups_nonempty (G : Type*) [Group G] [Finite G] :
    (Group.maximalCyclicSubgroups G).Nonempty := by
  obtain ⟨M, hM, -⟩ := Group.exists_isMaximalCyclicSubgroup_le (Bot.isCyclic (α := G))
  exact ⟨M, Group.mem_maximalCyclicSubgroups_iff.mpr hM⟩

private lemma finite_diffCardSet (G : Type*) [Group G] [Finite G] :
    {k : ℕ | ∃ M ∈ Group.maximalCyclicSubgroups G,
      ∃ N ∈ Group.maximalCyclicSubgroups G, k = subgroupDiffCard M N}.Finite := by
  refine (Set.finite_Iic (Nat.card G)).subset fun k ⟨M, _, N, _, hk⟩ ↦ ?_
  rw [Set.mem_Iic, hk, subgroupDiffCard_def]
  exact (min_le_left _ _).trans
    ((Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq (Set.ncard_univ G))

private lemma nonempty_diffCardSet (G : Type*) [Group G] [Finite G] :
    {k : ℕ | ∃ M ∈ Group.maximalCyclicSubgroups G,
      ∃ N ∈ Group.maximalCyclicSubgroups G, k = subgroupDiffCard M N}.Nonempty := by
  obtain ⟨M, hM⟩ := maximalCyclicSubgroups_nonempty G
  exact ⟨0, M, hM, M, hM, (subgroupDiffCard_self M).symm⟩

/-- In a finite group `G`, `subgroupDiffCard M N ≤ differenceNumber G` for all maximal cyclic
subgroups `M, N`. -/
theorem le_differenceNumber_of_mem {G : Type*} [Group G] [Finite G] {M N : Subgroup G}
    (hM : M ∈ Group.maximalCyclicSubgroups G) (hN : N ∈ Group.maximalCyclicSubgroups G) :
    subgroupDiffCard M N ≤ differenceNumber G :=
  le_csSup (finite_diffCardSet G).bddAbove ⟨M, hM, N, hN, rfl⟩

/-- Every finite group `G` possesses maximal cyclic subgroups attaining `differenceNumber G`. -/
theorem exists_mem_maximalCyclicSubgroups_subgroupDiffCard_eq {G : Type*} [Group G] [Finite G] :
    ∃ M ∈ Group.maximalCyclicSubgroups G,
      ∃ N ∈ Group.maximalCyclicSubgroups G, subgroupDiffCard M N = differenceNumber G := by
  obtain ⟨M, hM, N, hN, heq⟩ := (nonempty_diffCardSet G).csSup_mem (finite_diffCardSet G)
  exact ⟨M, hM, N, hN, heq.symm⟩

/-- In a finite group `G`, `k ≤ differenceNumber G` iff some maximal cyclic subgroups `M, N`
satisfy `k ≤ subgroupDiffCard M N`. -/
theorem le_differenceNumber_iff {G : Type*} [Group G] [Finite G] {k : ℕ} :
    k ≤ differenceNumber G ↔ ∃ M ∈ Group.maximalCyclicSubgroups G,
      ∃ N ∈ Group.maximalCyclicSubgroups G, k ≤ subgroupDiffCard M N := by
  refine ⟨fun hk ↦ ?_, fun ⟨M, hM, N, hN, hk⟩ ↦ hk.trans (le_differenceNumber_of_mem hM hN)⟩
  obtain ⟨M, hM, N, hN, heq⟩ := exists_mem_maximalCyclicSubgroups_subgroupDiffCard_eq (G := G)
  exact ⟨M, hM, N, hN, heq.symm ▸ hk⟩

private lemma one_le_subgroupDiffCard_iff_of_mem {G : Type*} [Group G] [Finite G]
    {M N : Subgroup G} (hM : M ∈ Group.maximalCyclicSubgroups G)
    (hN : N ∈ Group.maximalCyclicSubgroups G) : 1 ≤ subgroupDiffCard M N ↔ M ≠ N := by
  have hMmax := Group.mem_maximalCyclicSubgroups_iff.mp hM
  have hNmax := Group.mem_maximalCyclicSubgroups_iff.mp hN
  rw [Nat.one_le_iff_ne_zero, ne_eq, subgroupDiffCard_def, Nat.min_eq_zero_iff]
  refine not_congr ⟨?_, fun heq ↦ Or.inl (by simp [heq])⟩
  rintro (h1 | h2)
  · rw [Set.ncard_eq_zero (Set.toFinite _), Set.sdiff_eq_empty] at h1
    exact hMmax.eq_of_le hNmax.isCyclic h1
  · rw [Set.ncard_eq_zero (Set.toFinite _), Set.sdiff_eq_empty] at h2
    exact (hNmax.eq_of_le hMmax.isCyclic h2).symm

/-- For any finite group `G`, `1 ≤ differenceNumber G` holds iff `G` is not cyclic. -/
theorem one_le_differenceNumber_iff {G : Type*} [Group G] [Finite G] :
    1 ≤ differenceNumber G ↔ ¬ IsCyclic G := by
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  rw [le_differenceNumber_iff, ← Group.ncard_maximalCyclicSubgroups_eq_one_iff_isCyclic, ← ne_eq]
  have hpos : 0 < (Group.maximalCyclicSubgroups G).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (maximalCyclicSubgroups_nonempty G)
  have hlt_iff : (Group.maximalCyclicSubgroups G).ncard ≠ 1 ↔
      1 < (Group.maximalCyclicSubgroups G).ncard := by omega
  rw [hlt_iff, Set.one_lt_ncard_iff (Set.toFinite _)]
  exact ⟨fun ⟨M, hM, N, hN, h1⟩ ↦ ⟨M, N, hM, hN, (one_le_subgroupDiffCard_iff_of_mem hM hN).mp h1⟩,
    fun ⟨M, N, hM, hN, hne⟩ ↦ ⟨M, hM, N, hN, (one_le_subgroupDiffCard_iff_of_mem hM hN).mpr hne⟩⟩

/-- For any finite group `G`, `differenceNumber G = 0` iff `G` is cyclic. -/
theorem differenceNumber_eq_zero_iff {G : Type*} [Group G] [Finite G] :
    differenceNumber G = 0 ↔ IsCyclic G := by
  rw [← not_iff_not, ← ne_eq, ← Nat.one_le_iff_ne_zero, one_le_differenceNumber_iff]

private lemma card_inf_dvd_left {G : Type*} [Group G] (M N : Subgroup G) :
    Nat.card ↥(M ⊓ N) ∣ Nat.card M := by
  have hequiv : ↥(M ⊓ N) ≃ ↥(N.subgroupOf M) :=
    ⟨fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun y ↦ ⟨y.1.1, y.1.2, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr hequiv]
  exact Subgroup.card_subgroup_dvd_card (N.subgroupOf M)

/-- For any finite group `G`, `2 ≤ differenceNumber G` holds iff `G` possesses at least two
distinct maximal cyclic subgroups of order strictly greater than `2`. -/
theorem two_le_differenceNumber_iff {G : Type*} [Group G] [Finite G] :
    2 ≤ differenceNumber G ↔ ∃ M ∈ Group.maximalCyclicSubgroups G,
      ∃ N ∈ Group.maximalCyclicSubgroups G, M ≠ N ∧ 2 < Nat.card M ∧ 2 < Nat.card N := by
  rw [le_differenceNumber_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨M, hM, N, hN, h2⟩
    have hne : M ≠ N := (one_le_subgroupDiffCard_iff_of_mem hM hN).mp (by omega)
    rw [subgroupDiffCard_def, le_min_iff, ncard_sdiff_subgroup, ncard_sdiff_subgroup] at h2
    have hpos₁ : 0 < Nat.card ↥(M ⊓ N) := Nat.card_pos
    have hpos₂ : 0 < Nat.card ↥(N ⊓ M) := Nat.card_pos
    exact ⟨M, hM, N, hN, hne, by omega, by omega⟩
  · rintro ⟨M, hM, N, hN, hne, hcardM, hcardN⟩
    refine ⟨M, hM, N, hN, ?_⟩
    rw [subgroupDiffCard_def, le_min_iff]
    have hsdiff : ∀ (A B : Subgroup G),
        A ∈ Group.maximalCyclicSubgroups G → B ∈ Group.maximalCyclicSubgroups G →
        A ≠ B → 2 < Nat.card A → 2 ≤ ((A : Set G) \ B).ncard := by
      intro A B hA hB hAB hcardA
      rw [ncard_sdiff_subgroup]
      obtain ⟨k, hk⟩ := card_inf_dvd_left A B
      have hd_pos : 0 < Nat.card ↥(A ⊓ B) := Nat.card_pos
      have hk_ne_zero : k ≠ 0 := by rintro rfl; simp at hk; omega
      have hk_ne_one : k ≠ 1 := by
        rintro rfl; rw [mul_one] at hk
        have hzero : ((A : Set G) \ B).ncard = 0 := by rw [ncard_sdiff_subgroup, hk, Nat.sub_self]
        rw [Set.ncard_eq_zero (Set.toFinite _), Set.sdiff_eq_empty] at hzero
        exact hAB ((Group.mem_maximalCyclicSubgroups_iff.mp hA).eq_of_le
          (Group.mem_maximalCyclicSubgroups_iff.mp hB).isCyclic hzero)
      have hk2 : 2 ≤ k := by omega
      have h2d : Nat.card ↥(A ⊓ B) * 2 ≤ Nat.card A :=
        (Nat.mul_le_mul_left _ hk2).trans hk.symm.le
      omega
    exact ⟨hsdiff M N hM hN hne hcardM, hsdiff N M hN hM hne.symm hcardN⟩

end DifferenceNumber

/-! #### 2.2 Power-Graph Notations and Foundational Lemmas -/

section PowerGraphFoundations

/-- The **proper power graph** $\mathcal{P}(G^*)$ on non-identity elements `({1}ᶜ : Set G)`. -/
def properPowerGraph (G : Type*) [Group G] : SimpleGraph ({1}ᶜ : Set G) :=
  (Group.powerGraph G).induce ({1}ᶜ : Set G)

lemma properPowerGraph_def (G : Type*) [Group G] :
    properPowerGraph G = (Group.powerGraph G).induce ({1}ᶜ : Set G) := by rfl

@[simp, grind =] theorem properPowerGraph_adj {G : Type*} [Group G] {u v : ({1}ᶜ : Set G)} :
    (properPowerGraph G).Adj u v ↔ (Group.powerGraph G).Adj u.1 v.1 := by rfl

/-- The **proper enhanced power graph** on non-identity elements `({1}ᶜ : Set G)`. -/
def properEnhancedPowerGraph (G : Type*) [Group G] : SimpleGraph ({1}ᶜ : Set G) :=
  (Group.enhancedPowerGraph G).induce ({1}ᶜ : Set G)

lemma properEnhancedPowerGraph_def (G : Type*) [Group G] :
    properEnhancedPowerGraph G = (Group.enhancedPowerGraph G).induce ({1}ᶜ : Set G) := by rfl

@[simp, grind =]
theorem properEnhancedPowerGraph_adj {G : Type*} [Group G] {u v : ({1}ᶜ : Set G)} :
    (properEnhancedPowerGraph G).Adj u v ↔ (Group.enhancedPowerGraph G).Adj u.1 v.1 := by rfl

/-- On any `p`-group (`p` prime), `properEnhancedPowerGraph G = properPowerGraph G`. -/
theorem properEnhancedPowerGraph_eq_properPowerGraph_of_isPGroup {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) : properEnhancedPowerGraph G = properPowerGraph G := by
  rw [properEnhancedPowerGraph_def, properPowerGraph_def,
    Group.enhancedPowerGraph_eq_powerGraph_of_isPGroup hp hG]

/-- The **generator set** $[x] = \{y \in G \mid \langle y \rangle = \langle x \rangle\}$. -/
def generatorSet {G : Type*} [Group G] (x : G) : Set G :=
  {y : G | Subgroup.zpowers y = Subgroup.zpowers x}

lemma generatorSet_def {G : Type*} [Group G] (x : G) :
    generatorSet x = {y : G | Subgroup.zpowers y = Subgroup.zpowers x} := by rfl

@[simp, grind =] theorem mem_generatorSet_iff {G : Type*} [Group G] {x y : G} :
    y ∈ generatorSet x ↔ Subgroup.zpowers y = Subgroup.zpowers x := by rfl

/-- Every element belongs to its own `generatorSet`. -/
theorem self_mem_generatorSet {G : Type*} [Group G] (x : G) : x ∈ generatorSet x := by simp

/-- Every element of `generatorSet x` belongs to `Subgroup.zpowers x`. -/
theorem generatorSet_subset_zpowers {G : Type*} [Group G] (x : G) :
    generatorSet x ⊆ (Subgroup.zpowers x : Set G) := fun y hy ↦
  mem_generatorSet_iff.mp hy ▸ Subgroup.mem_zpowers y

/-- In any finite group `G`, `(generatorSet x).ncard = Nat.totient (orderOf x)`. -/
theorem ncard_generatorSet {G : Type*} [Group G] [Finite G] (x : G) :
    (generatorSet x).ncard = Nat.totient (orderOf x) := by
  classical
  let H : Subgroup G := Subgroup.zpowers x
  let _ : Fintype H := Fintype.ofFinite H
  have himg : generatorSet x = Subtype.val '' {u : H | orderOf u = orderOf x} := by
    ext y
    simp only [mem_generatorSet_iff, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · have hyH : y ∈ H := by change y ∈ Subgroup.zpowers x; rw [← hy]; exact Subgroup.mem_zpowers y
      refine ⟨y, hyH, ?_, rfl⟩
      rw [(Subgroup.orderOf_coe ⟨y, hyH⟩).symm, ← Nat.card_zpowers, hy, Nat.card_zpowers]
    · rintro ⟨z, hzH, hord, rfl⟩
      rw [(Subgroup.orderOf_coe ⟨z, hzH⟩).symm] at hord
      have hsub : (Subgroup.zpowers z : Set G) ⊆ (H : Set G) := Subgroup.zpowers_le.mpr hzH
      have hcard : (H : Set G).ncard ≤ (Subgroup.zpowers z : Set G).ncard := by
        rw [← Nat.card_coe_set_eq (H : Set G), ← Nat.card_coe_set_eq (Subgroup.zpowers z : Set G)]
        change Nat.card (Subgroup.zpowers x) ≤ Nat.card (Subgroup.zpowers z)
        rw [Nat.card_zpowers, Nat.card_zpowers, hord]
      exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _))
  rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hfin : ({u : H | orderOf u = orderOf x} : Set H) =
      (Finset.univ.filter fun u : H ↦ orderOf u = orderOf x) := by ext u; simp
  rw [hfin, Set.ncard_coe_finset]
  have hdvd : orderOf x ∣ Fintype.card H := by
    rw [← Nat.card_eq_fintype_card]; change orderOf x ∣ Nat.card (Subgroup.zpowers x)
    rw [Nat.card_zpowers]
  exact IsCyclic.card_orderOf_eq_totient hdvd

/-- If `Subgroup.zpowers x` and `N` are distinct maximal cyclic subgroups of `G`, then
`generatorSet x ⊆ (Subgroup.zpowers x : Set G) \ N`. -/
theorem generatorSet_subset_sdiff_of_ne {G : Type*} [Group G] {x : G} {N : Subgroup G}
    (hx : Subgroup.zpowers x ∈ Group.maximalCyclicSubgroups G)
    (hN : N ∈ Group.maximalCyclicSubgroups G) (hne : Subgroup.zpowers x ≠ N) :
    generatorSet x ⊆ (Subgroup.zpowers x : Set G) \ N := by
  intro y hy; rw [mem_generatorSet_iff] at hy
  refine ⟨hy ▸ Subgroup.mem_zpowers y, fun hyN ↦ hne ?_⟩
  exact (Group.mem_maximalCyclicSubgroups_iff.mp hx).eq_of_le
    (Group.mem_maximalCyclicSubgroups_iff.mp hN).isCyclic (hy ▸ Subgroup.zpowers_le.mpr hyN)

/-- For distinct maximal cyclic subgroups `M, N` of a finite group `G`,
`Nat.totient (Nat.card M) ≤ ((M : Set G) \ N).ncard`. -/
theorem totient_card_le_ncard_sdiff_of_mem_maximalCyclicSubgroups {G : Type*} [Group G] [Finite G]
    {M N : Subgroup G} (hM : M ∈ Group.maximalCyclicSubgroups G)
    (hN : N ∈ Group.maximalCyclicSubgroups G) (hne : M ≠ N) :
    Nat.totient (Nat.card M) ≤ ((M : Set G) \ N).ncard := by
  obtain ⟨x, rfl⟩ :=
    M.isCyclic_iff_exists_zpowers_eq.mp (Group.mem_maximalCyclicSubgroups_iff.mp hM).isCyclic
  rw [Nat.card_zpowers, ← ncard_generatorSet]
  exact Set.ncard_le_ncard (generatorSet_subset_sdiff_of_ne hM hN hne) (Set.toFinite _)

/-- The identity `1 : G` belongs to every vertex cutset `S` of `Group.powerGraph G`. -/
theorem one_mem_of_isVertexCutset_powerGraph {G : Type*} [Group G] {S : Set G}
    (hS : IsVertexCutset (Group.powerGraph G) S) : (1 : G) ∈ S := by
  by_contra h1; apply isVertexCutset_iff.mp hS
  let e₀ : ↑(Sᶜ : Set G) := ⟨1, h1⟩
  have hreach : ∀ u : ↑(Sᶜ : Set G), ((Group.powerGraph G).induce Sᶜ).Reachable e₀ u := fun u ↦ by
    by_cases hu : u.1 = 1
    · have heq : u = e₀ := Subtype.ext hu
      rw [heq]
    · exact SimpleGraph.Adj.reachable (Group.powerGraph_adj_one_left.mpr hu)
  exact fun u v ↦ (hreach u).symm.trans (hreach v)

/-- The identity `1 : G` belongs to every cyclic vertex cutset `S` of `Group.powerGraph G`. -/
theorem one_mem_of_isCyclicVertexCutset_powerGraph {G : Type*} [Group G] {S : Set G}
    (hS : IsCyclicVertexCutset (Group.powerGraph G) S) : (1 : G) ∈ S :=
  one_mem_of_isVertexCutset_powerGraph hS.1

/-- For any finite group `G`, `Group.powerGraph G` is complete iff `G` is cyclic and
`Nat.card G = p ^ k` for some prime `p` and `k : ℕ`. -/
theorem powerGraph_eq_top_iff_isCyclic_and_card_eq_prime_pow {G : Type*} [Group G] [Finite G] :
    Group.powerGraph G = ⊤ ↔ IsCyclic G ∧ ∃ p k : ℕ, p.Prime ∧ Nat.card G = p ^ k := by
  rw [Group.powerGraph_eq_top_iff_isCyclic_and_exists_isPGroup]
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨p, k, hp, hk⟩ ↦ ⟨p, hp, IsPGroup.of_card hk⟩⟩
  rintro ⟨p, hp, hG⟩; have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hG; exact ⟨p, k, hp, hk⟩

/-- Elements `x ∈ H \ K` and `y ∈ K \ H` of subgroups `H, K ≤ G` are not adjacent in
`Group.powerGraph G`. -/
theorem not_powerGraph_adj_of_mem_sdiff {G : Type*} [Group G] {H K : Subgroup G} {x y : G}
    (hx : x ∈ (H : Set G) \ K) (hy : y ∈ (K : Set G) \ H) : ¬ (Group.powerGraph G).Adj x y := by
  intro hadj; rcases (Group.powerGraph_adj.mp hadj).2 with hxy | hyx
  · exact hx.2 (Subgroup.zpowers_le.mpr hy.1 hxy)
  · exact hy.2 (Subgroup.zpowers_le.mpr hx.1 hyx)

/-- If `H ⊓ K = ⊥`, non-identity elements `x ∈ H \ {1}` and `y ∈ K \ {1}` are not adjacent in
`Group.powerGraph G`. -/
theorem not_powerGraph_adj_of_inf_eq_bot {G : Type*} [Group G] {H K : Subgroup G}
    (hinf : H ⊓ K = ⊥) {x y : G} (hx : x ∈ (H : Set G) \ {1}) (hy : y ∈ (K : Set G) \ {1}) :
    ¬ (Group.powerGraph G).Adj x y := by
  refine not_powerGraph_adj_of_mem_sdiff ⟨hx.1, fun hxK ↦ hx.2 ?_⟩ ⟨hy.1, fun hyH ↦ hy.2 ?_⟩
  · exact Set.mem_singleton_iff.mpr (Subgroup.mem_bot.mp (hinf ▸ ⟨hx.1, hxK⟩))
  · exact Set.mem_singleton_iff.mpr (Subgroup.mem_bot.mp (hinf ▸ ⟨hyH, hy.1⟩))

/-- For any finite group `G`, `Group.enhancedPowerGraph G = Group.powerGraph G` iff every cyclic
subgroup of `G` has prime-power order. -/
theorem enhancedPowerGraph_eq_powerGraph_iff {G : Type*} [Group G] [Finite G] :
    Group.enhancedPowerGraph G = Group.powerGraph G ↔
      ∀ H : Subgroup G, IsCyclic H → ∃ p k : ℕ, p.Prime ∧ Nat.card H = p ^ k := by
  refine ⟨fun heq H hH ↦ ?_, fun hall ↦ ?_⟩
  · have htop : Group.powerGraph H = ⊤ := by
      ext u v; simp only [SimpleGraph.top_adj]
      refine ⟨(Group.powerGraph H).ne_of_adj, fun huv ↦ ?_⟩
      obtain ⟨z, hz⟩ := H.isCyclic_iff_exists_zpowers_eq.mp hH
      have hadj_pow : (Group.powerGraph G).Adj u.1 v.1 := heq ▸
        Group.enhancedPowerGraph_adj.mpr ⟨Subtype.coe_ne_coe.mpr huv, z, hz ▸ u.2, hz ▸ v.2⟩
      refine Group.powerGraph_adj.mpr ⟨huv, ?_⟩
      rcases (Group.powerGraph_adj.mp hadj_pow).2 with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact Or.inl ⟨m, Subtype.ext hm⟩
      · exact Or.inr ⟨m, Subtype.ext hm⟩
    exact (powerGraph_eq_top_iff_isCyclic_and_card_eq_prime_pow.mp htop).2
  · refine le_antisymm ?_ (Group.powerGraph_le_enhancedPowerGraph G)
    intro u v hadj
    obtain ⟨hne, z, hu, hv⟩ := Group.enhancedPowerGraph_adj.mp hadj
    let Z : Subgroup G := Subgroup.zpowers z
    obtain ⟨p, k, hp, hcard⟩ := hall Z (Subgroup.isCyclic_zpowers z)
    have hZeq := Group.enhancedPowerGraph_eq_powerGraph_of_isPGroup hp (IsPGroup.of_card hcard)
    let uZ : Z := ⟨u, hu⟩; let vZ : Z := ⟨v, hv⟩
    have hadjZ : (Group.enhancedPowerGraph Z).Adj uZ vZ := by
      refine Group.enhancedPowerGraph_adj.mpr ⟨fun h ↦ hne (congrArg Subtype.val h),
        ⟨z, Subgroup.mem_zpowers z⟩, ?_, ?_⟩
      · obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hu; exact ⟨a, Subtype.ext ha⟩
      · obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp hv; exact ⟨b, Subtype.ext hb⟩
    refine Group.powerGraph_adj.mpr ⟨hne, ?_⟩
    rcases (Group.powerGraph_adj.mp (hZeq ▸ hadjZ)).2 with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact Or.inl ⟨m, congrArg Subtype.val hm⟩
    · exact Or.inr ⟨m, congrArg Subtype.val hm⟩

end PowerGraphFoundations

/-! #### 2.3 Benchmark Finite $2$-Group Values and Boundary Witnesses -/

section BenchmarkExamples

private lemma elemAbelian_sq_eq_one (g : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) :
    g ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]
  obtain ⟨a, b, c⟩ := Multiplicative.toAdd g
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma card_elemAbelian : Nat.card (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) = 8 := by
  rw [Nat.card_congr Multiplicative.toAdd]; simp

/-- The elementary abelian $2$-group $\mathbb{Z}_2^3$ has difference number $1$. -/
theorem differenceNumber_elementaryAbelian_two_three :
    differenceNumber (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) = 1 := by
  have hnot_cyc : ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) := fun hcyc ↦ by
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
    have hle := orderOf_le_of_pow_eq_one (by omega) (elemAbelian_sq_eq_one g)
    have hcard := card_elemAbelian; omega
  have h1 := one_le_differenceNumber_iff.mpr hnot_cyc
  have hn2 : ¬ 2 ≤ differenceNumber (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) := by
    rw [two_le_differenceNumber_iff]; rintro ⟨M, hM, -, -, -, hcardM, -⟩
    obtain ⟨x, rfl⟩ :=
      M.isCyclic_iff_exists_zpowers_eq.mp (Group.mem_maximalCyclicSubgroups_iff.mp hM).isCyclic
    rw [Nat.card_zpowers] at hcardM
    have hle := orderOf_le_of_pow_eq_one (by omega) (elemAbelian_sq_eq_one x); omega
  omega

/-- No maximal subgroup (`IsCoatom`) of $\mathbb{Z}_2^3$ has order $2$. -/
theorem not_exists_isCoatom_card_two_elementaryAbelian_two_three :
    ¬ ∃ H : Subgroup (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)),
      IsCoatom H ∧ Nat.card H = 2 := by
  let E := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)
  rintro ⟨H, hcoatom, hcardH⟩
  have hcardE : Nat.card E = 8 := card_elemAbelian
  have hH_ncard : (H : Set E).ncard = 2 := (Nat.card_coe_set_eq (H : Set E)).symm.trans hcardH
  have hH_ne_top : (H : Set E) ≠ Set.univ := fun huniv ↦ by
    have h8 : (H : Set E).ncard = 8 := by rw [huniv, Set.ncard_univ, hcardE]
    omega
  obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hH_ne_top
  let K : Subgroup E := H ⊔ Subgroup.zpowers x
  have hHK : H < K := lt_of_le_of_ne le_sup_left fun heq ↦
    hx (heq ▸ (le_sup_right : Subgroup.zpowers x ≤ K) (Subgroup.mem_zpowers x))
  have hKtop : K = ⊤ := hcoatom.2 K hHK
  have hKsub : (K : Set E) ⊆ (H : Set E) ∪ ((· * x) '' (H : Set E)) := by
    have hcl : K ≤
        { carrier := (H : Set E) ∪ ((· * x) '' (H : Set E))
          one_mem' := Or.inl H.one_mem
          mul_mem' := by
            rintro u v (hu | ⟨a, ha, rfl⟩) (hv | ⟨b, hb, rfl⟩)
            · exact Or.inl (H.mul_mem hu hv)
            · exact Or.inr ⟨u * b, H.mul_mem hu hb, mul_assoc u b x⟩
            · rw [mul_assoc, mul_comm x v, ← mul_assoc]; exact Or.inr ⟨a * v, H.mul_mem ha hv, rfl⟩
            · have hxx : x * x = 1 := by simpa [sq] using elemAbelian_sq_eq_one x
              have heq_mul : a * x * (b * x) = a * b * (x * x) := by
                rw [mul_assoc a x (b * x), ← mul_assoc x b x, mul_comm x b, mul_assoc b x x,
                  ← mul_assoc a b (x * x)]
              rw [heq_mul, hxx, mul_one]; exact Or.inl (H.mul_mem ha hb)
          inv_mem' := fun {u} hu ↦ by
            have hu1 : u * u = 1 := by simpa [sq] using elemAbelian_sq_eq_one u
            rwa [inv_eq_of_mul_eq_one_right hu1] } :=
      sup_le (fun _ hh ↦ Or.inl hh) (Subgroup.zpowers_le.mpr (Or.inr ⟨1, H.one_mem, one_mul x⟩))
    exact hcl
  have hKcard : (K : Set E).ncard ≤ 4 := calc
    (K : Set E).ncard ≤ ((H : Set E) ∪ ((· * x) '' (H : Set E))).ncard :=
      Set.ncard_le_ncard hKsub (Set.toFinite _)
    _ ≤ (H : Set E).ncard + ((· * x) '' (H : Set E)).ncard := Set.ncard_union_le _ _
    _ ≤ 2 + 2 := by have himg := Set.ncard_image_le (f := (· * x)) (Set.toFinite (H : Set E)); omega
  have hK8 : (K : Set E).ncard = 8 := by rw [hKtop, Subgroup.coe_top, Set.ncard_univ, hcardE]
  omega

private lemma zmodFourProdTwo_pow_four (g : Multiplicative (ZMod 4 × ZMod 2)) : g ^ 4 = 1 := by
  apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]
  obtain ⟨a, b⟩ := Multiplicative.toAdd g; fin_cases a <;> fin_cases b <;> decide

private lemma orderOf_eq_four_of_pow_two_ne_one {G : Type*} [Group G] [Finite G] {g : G}
    (h4 : g ^ 4 = 1) (h2 : g ^ 2 ≠ 1) : orderOf g = 4 := by
  have hpos : 0 < orderOf g := orderOf_pos g
  have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by omega) hdvd
  interval_cases h : orderOf g
  · exact (h2 (by rw [orderOf_eq_one_iff.mp h, one_pow])).elim
  · exact (h2 (h ▸ pow_orderOf_eq_one g)).elim
  · omega
  · rfl

/-- The finite $2$-group $\mathbb{Z}_4 \times \mathbb{Z}_2$ satisfies
$2 \le \partial(\mathbb{Z}_4 \times \mathbb{Z}_2)$. -/
theorem two_le_differenceNumber_zmod_four_prod_zmod_two :
    2 ≤ differenceNumber (Multiplicative (ZMod 4 × ZMod 2)) := by
  let G := Multiplicative (ZMod 4 × ZMod 2)
  have hmax : ∀ g : G, orderOf g = 4 → Subgroup.zpowers g ∈ Group.maximalCyclicSubgroups G := by
    intro g hg; rw [Group.mem_maximalCyclicSubgroups_iff, Group.isMaximalCyclicSubgroup_iff]
    refine ⟨Subgroup.isCyclic_zpowers g, fun K hK hle ↦ ?_⟩
    obtain ⟨w, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
    have hcard_le : (Subgroup.zpowers w : Set G).ncard ≤ (Subgroup.zpowers g : Set G).ncard := by
      rw [← Nat.card_coe_set_eq (Subgroup.zpowers w : Set G),
        ← Nat.card_coe_set_eq (Subgroup.zpowers g : Set G)]
      change Nat.card (Subgroup.zpowers w) ≤ Nat.card (Subgroup.zpowers g)
      rw [Nat.card_zpowers, Nat.card_zpowers, hg]
      exact orderOf_le_of_pow_eq_one (by omega) (zmodFourProdTwo_pow_four w)
    exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hle hcard_le (Set.toFinite _))
  let g₁ : G := Multiplicative.ofAdd (1, 0); let g₂ : G := Multiplicative.ofAdd (1, 1)
  have hg₁ := orderOf_eq_four_of_pow_two_ne_one (zmodFourProdTwo_pow_four g₁) (by decide)
  have hg₂ := orderOf_eq_four_of_pow_two_ne_one (zmodFourProdTwo_pow_four g₂) (by decide)
  have hne : Subgroup.zpowers g₁ ≠ Subgroup.zpowers g₂ := fun heq ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (heq ▸ Subgroup.mem_zpowers g₂)
    have hsnd : (g₁ ^ k).toAdd.2 = 0 := by rw [toAdd_zpow]; simp [g₁]
    rw [hk] at hsnd; exact one_ne_zero hsnd
  rw [two_le_differenceNumber_iff]
  exact ⟨Subgroup.zpowers g₁, hmax g₁ hg₁, Subgroup.zpowers g₂, hmax g₂ hg₂, hne,
    by rw [Nat.card_zpowers, hg₁]; omega, by rw [Nat.card_zpowers, hg₂]; omega⟩

/-- The finite $2$-group $\mathbb{Z}_4 \times \mathbb{Z}_2$ possesses a maximal cyclic subgroup of
order $2$. -/
theorem exists_maximalCyclicSubgroup_card_two_zmod_four_prod_zmod_two :
    ∃ M ∈ Group.maximalCyclicSubgroups (Multiplicative (ZMod 4 × ZMod 2)), Nat.card M = 2 := by
  let G := Multiplicative (ZMod 4 × ZMod 2)
  let u : G := Multiplicative.ofAdd (0, 1)
  have hu_sq : u ^ 2 = 1 := by decide
  have hu_ord : orderOf u = 2 := orderOf_eq_prime hu_sq (by decide)
  refine ⟨Subgroup.zpowers u, ?_, by rw [Nat.card_zpowers, hu_ord]⟩
  rw [Group.mem_maximalCyclicSubgroups_iff, Group.isMaximalCyclicSubgroup_iff]
  refine ⟨Subgroup.isCyclic_zpowers u, fun K hK hle ↦ ?_⟩
  obtain ⟨w, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
  have hmem : u ∈ Subgroup.zpowers w := hle (Subgroup.mem_zpowers u)
  have hw_pos : 0 < orderOf w := orderOf_pos w
  have hw_le : orderOf w ≤ 4 := orderOf_le_of_pow_eq_one (by omega) (zmodFourProdTwo_pow_four w)
  have hu_dvd_w : 2 ∣ orderOf w := by
    have hdvd := card_inf_dvd_left (Subgroup.zpowers w) (Subgroup.zpowers u)
    rwa [inf_eq_right.mpr hle, Nat.card_zpowers, Nat.card_zpowers, hu_ord] at hdvd
  have hw_cases : orderOf w = 2 ∨ orderOf w = 4 := by interval_cases orderOf w <;> simp_all
  rcases hw_cases with hw2 | hw4
  · have hcard_le : (Subgroup.zpowers w : Set G).ncard ≤ (Subgroup.zpowers u : Set G).ncard := by
      rw [← Nat.card_coe_set_eq (Subgroup.zpowers w : Set G),
        ← Nat.card_coe_set_eq (Subgroup.zpowers u : Set G)]
      change Nat.card (Subgroup.zpowers w) ≤ Nat.card (Subgroup.zpowers u)
      rw [Nat.card_zpowers, Nat.card_zpowers, hw2, hu_ord]
    exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hle hcard_le (Set.toFinite _))
  · exfalso
    obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr hmem
    dsimp only at hm
    have hm_even : ¬ Odd m := by
      rintro ⟨q, rfl⟩
      have hpow : (w ^ (2 * q + 1)) ^ 2 = w ^ 2 := by
        rw [← pow_mul, show (2 * q + 1) * 2 = 4 * q + 2 by omega, pow_add, pow_mul,
          zmodFourProdTwo_pow_four w, one_pow, one_mul]
      rw [hm, hu_sq] at hpow
      have hle2 := orderOf_le_of_pow_eq_one (by omega) hpow.symm; omega
    rw [Nat.not_odd_iff_even] at hm_even
    obtain ⟨q, rfl⟩ := hm_even
    have hsnd : (w ^ (q + q)).toAdd.2 = 0 := by
      rw [toAdd_pow]; obtain ⟨_, b⟩ := w.toAdd
      change ((q + q) • b : ZMod 2) = 0
      rw [add_nsmul]
      generalize q • b = c
      fin_cases c <;> decide
    rw [hm] at hsnd; exact one_ne_zero hsnd

end BenchmarkExamples

end Papers.arxiv_2310_11809
