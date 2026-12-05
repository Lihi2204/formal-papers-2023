module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2310_04118.QueryPlans

/-!
# Join-Tree Surgery and Rooted-Tree Separation Helpers

Polymorphic join trees (`IsJoinTreeOn`), tree-surgery primitives (`bridgeGraph`,
`addLeafGraph`, `eraseVertexGraph`, `eraseUnaryVertex_isJoinTreeOn`), and rooted-tree
descendant/separation lemmas supporting `QueryPlanEquiv` and `GuardedQP`.
-/

namespace Papers.arxiv_2310_04118

public section

section TreeSurgery

/-- Polymorphic join-tree predicate on an arbitrary vertex type `V`. -/
@[expose] public def IsJoinTreeOn {V : Type*} (bags : V → Finset Var) (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∀ z : Var, ∀ i j : V, z ∈ bags i → z ∈ bags j →
    ∃ p : T.Walk i j, ∀ u ∈ p.support, z ∈ bags u

/-- On `Fin n`, `IsJoinTreeOn` coincides definitionally with `CQ.IsJoinTree`. -/
public theorem isJoinTreeOn_iff_cq {n : ℕ} {bags : Fin n → Finset Var}
    {T : SimpleGraph (Fin n)} : IsJoinTreeOn bags T ↔ CQ.IsJoinTree bags T := Iff.rfl

/-- In a join tree, every variable at endpoints `i, j` occurs at every vertex on the unique
simple path between `i` and `j`. -/
public theorem IsJoinTreeOn.mem_of_mem_path {V : Type*} {bags : V → Finset Var} {T : SimpleGraph V}
    (hjt : IsJoinTreeOn bags T) {z : Var} {i j : V} (hi : z ∈ bags i) (hj : z ∈ bags j)
    (p : T.Path i j) : ∀ u ∈ p.1.support, z ∈ bags u := by
  classical
  rcases hjt.2 z i j hi hj with ⟨w, hw⟩
  have hpeq : p.1 = w.toPath.1 :=
    (hjt.1.existsUnique_path i j).unique p.2 w.toPath.2
  rw [hpeq]
  exact fun u hu => hw u (SimpleGraph.Walk.support_toPath_subset_support w hu)

/-- Transport `IsJoinTreeOn` along a bijection `e : V ≃ W`. -/
public theorem IsJoinTreeOn.mapEquiv {V W : Type*} {bags : V → Finset Var} {T : SimpleGraph V}
    (hjt : IsJoinTreeOn bags T) (e : V ≃ W) :
    IsJoinTreeOn (bags ∘ e.symm) (T.map e.toEmbedding) := by
  let iso : T ≃g T.map e.toEmbedding := {
    toEquiv := e
    map_rel_iff' := by
      intro a b
      rw [SimpleGraph.map_adj]
      constructor
      · rintro ⟨a', b', hab, ha, hb⟩
        exact e.injective ha ▸ e.injective hb ▸ hab
      · intro hab
        exact ⟨a, b, hab, rfl, rfl⟩ }
  refine ⟨(iso.isTree_iff).mp hjt.1, fun z i j hi hj => ?_⟩
  rcases hjt.2 z (e.symm i) (e.symm j) hi hj with ⟨w, hw⟩
  refine ⟨(w.map iso.toHom).copy (e.apply_symm_apply i) (e.apply_symm_apply j), fun u hu => ?_⟩
  rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hu
  rcases hu with ⟨v, hv, rfl⟩
  simpa [Function.comp_apply, iso] using hw v hv

/-- Disjoint union of two graphs bridged by a single edge `(inl g₁, inr g₂)`. -/
@[expose] public def bridgeGraph {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (g₁ : V₁) (g₂ : V₂) : SimpleGraph (V₁ ⊕ V₂) where
  Adj u v := match u, v with
    | .inl a, .inl b => G₁.Adj a b
    | .inr a, .inr b => G₂.Adj a b
    | .inl a, .inr b => a = g₁ ∧ b = g₂
    | .inr b, .inl a => a = g₁ ∧ b = g₂
  symm := ⟨fun u v h => by
    cases u <;> cases v
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun u h => by
    cases u with
    | inl a => exact G₁.loopless.irrefl a h
    | inr b => exact G₂.loopless.irrefl b h⟩

public theorem bridgeGraph_isTree {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (g₁ : V₁) (g₂ : V₂) :
    (bridgeGraph G₁ G₂ g₁ g₂).IsTree := by
  classical
  have := Fintype.ofFinite V₁
  have := Fintype.ofFinite V₂
  let G := bridgeGraph G₁ G₂ g₁ g₂
  have hinl : ∀ {a b : V₁}, G₁.Reachable a b → G.Reachable (.inl a) (.inl b) := by
    intro a b h
    rcases h with ⟨w⟩
    exact ⟨w.map ⟨Sum.inl, fun hab => hab⟩⟩
  have hinr : ∀ {a b : V₂}, G₂.Reachable a b → G.Reachable (.inr a) (.inr b) := by
    intro a b h
    rcases h with ⟨w⟩
    exact ⟨w.map ⟨Sum.inr, fun hab => hab⟩⟩
  have hbridge : G.Adj (.inl g₁) (.inr g₂) := ⟨rfl, rfl⟩
  have hconn : G.Connected := by
    have : Nonempty (V₁ ⊕ V₂) := ⟨.inl g₁⟩
    refine ⟨fun u v => ?_⟩
    cases u with
    | inl a =>
      cases v with
      | inl b => exact hinl (h₁.connected a b)
      | inr b =>
        exact ((hinl (h₁.connected a g₁)).trans hbridge.reachable).trans
          (hinr (h₂.connected g₂ b))
    | inr a =>
      cases v with
      | inl b =>
        exact ((hinr (h₂.connected a g₂)).trans hbridge.symm.reachable).trans
          (hinl (h₁.connected g₁ b))
      | inr b => exact hinr (h₂.connected a b)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hc1 := (SimpleGraph.isTree_iff_connected_and_card.mp h₁).2
  have hc2 := (SimpleGraph.isTree_iff_connected_and_card.mp h₂).2
  let f₁ : G₁.edgeSet → G.edgeSet := fun ⟨e, he⟩ =>
    ⟨Sym2.map Sum.inl e, by
      induction e using Sym2.ind with
      | _ a b => exact he⟩
  let f₂ : G₂.edgeSet → G.edgeSet := fun ⟨e, he⟩ =>
    ⟨Sym2.map Sum.inr e, by
      induction e using Sym2.ind with
      | _ a b => exact he⟩
  let e₀ : G.edgeSet := ⟨s(.inl g₁, .inr g₂), hbridge⟩
  have hequiv : G.edgeSet ≃ (G₁.edgeSet ⊕ G₂.edgeSet) ⊕ Unit := {
    toFun := fun ⟨e, he⟩ =>
      if h : ∃ e₁ : G₁.edgeSet, (f₁ e₁).1 = e then .inl (.inl h.choose)
      else if h2 : ∃ e₂ : G₂.edgeSet, (f₂ e₂).1 = e then .inl (.inr h2.choose)
      else .inr ()
    invFun := fun
      | .inl (.inl x) => f₁ x
      | .inl (.inr x) => f₂ x
      | .inr () => e₀
    left_inv := fun ⟨e, he⟩ => by
      dsimp only
      split_ifs with h1 h2
      · exact Subtype.ext h1.choose_spec
      · exact Subtype.ext h2.choose_spec
      · induction e using Sym2.ind with
        | _ u v =>
          cases u with
          | inl a =>
            cases v with
            | inl b =>
              exfalso; exact h1 ⟨⟨s(a, b), he⟩, rfl⟩
            | inr b =>
              rcases he with ⟨rfl, rfl⟩; rfl
          | inr a =>
            cases v with
            | inl b =>
              rcases he with ⟨rfl, rfl⟩
              exact Subtype.ext (Sym2.eq_swap)
            | inr b =>
              exfalso; exact h2 ⟨⟨s(a, b), he⟩, rfl⟩
    right_inv := fun x => by
      rcases x with (⟨⟨e₁, he₁⟩⟩ | ⟨⟨e₂, he₂⟩⟩) | ⟨⟩
      · have hex : ∃ y : G₁.edgeSet, (f₁ y).1 = (f₁ ⟨e₁, he₁⟩).1 := ⟨⟨e₁, he₁⟩, rfl⟩
        simp only [hex, ↓reduceDIte]
        congr 2
        have hinj : Function.Injective (Sym2.map (Sum.inl : V₁ → V₁ ⊕ V₂)) :=
          Sym2.map.injective Sum.inl_injective
        exact Subtype.ext (hinj hex.choose_spec)
      · have hnot : ¬ ∃ y : G₁.edgeSet, (f₁ y).1 = (f₂ ⟨e₂, he₂⟩).1 := by
          rintro ⟨⟨e₁, _⟩, h⟩
          induction e₁ using Sym2.ind with
          | _ a b =>
            induction e₂ using Sym2.ind with
            | _ c d => simp [f₁, f₂] at h
        have hex : ∃ y : G₂.edgeSet, (f₂ y).1 = (f₂ ⟨e₂, he₂⟩).1 := ⟨⟨e₂, he₂⟩, rfl⟩
        simp only [hnot, ↓reduceDIte, hex]
        congr 2
        have hinj : Function.Injective (Sym2.map (Sum.inr : V₂ → V₁ ⊕ V₂)) :=
          Sym2.map.injective Sum.inr_injective
        exact Subtype.ext (hinj hex.choose_spec)
      · have hnot1 : ¬ ∃ y : G₁.edgeSet, (f₁ y).1 = e₀.1 := by
          rintro ⟨⟨e₁, _⟩, h⟩
          induction e₁ using Sym2.ind with
          | _ a b => simp [f₁, e₀] at h
        have hnot2 : ¬ ∃ y : G₂.edgeSet, (f₂ y).1 = e₀.1 := by
          rintro ⟨⟨e₂, _⟩, h⟩
          induction e₂ using Sym2.ind with
          | _ a b => simp [f₂, e₀] at h
        simp only [hnot1, hnot2, ↓reduceDIte] }
  have hcardE : Nat.card G.edgeSet = Nat.card G₁.edgeSet + Nat.card G₂.edgeSet + 1 := by
    rw [Nat.card_congr hequiv]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit]
  have hcardV : Nat.card (V₁ ⊕ V₂) = Nat.card V₁ + Nat.card V₂ := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum]
  change Nat.card G.edgeSet + 1 = Nat.card (V₁ ⊕ V₂)
  omega

/-- Adding a single leaf `none` attached to `some u₀` on `Option V`. -/
@[expose] public def addLeafGraph {V : Type*} (G : SimpleGraph V) (u₀ : V) :
    SimpleGraph (Option V) where
  Adj u v := match u, v with
    | some a, some b => G.Adj a b
    | none, some b => b = u₀
    | some a, none => a = u₀
    | none, none => False
  symm := ⟨fun u v h => by
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun u h => by
    cases u with
    | none => exact h
    | some a => exact G.loopless.irrefl a h⟩

/-- `addLeafGraph` preserves `IsTree`. -/
public theorem addLeafGraph_isTree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (u₀ : V) : (addLeafGraph G u₀).IsTree := by
  let e : V ⊕ Unit ≃ Option V := {
    toFun := fun | .inl v => some v | .inr () => none
    invFun := fun | some v => .inl v | none => .inr ()
    left_inv := fun x => by cases x with | inl _ => rfl | inr u => cases u; rfl
    right_inv := fun x => by cases x <;> rfl }
  have hunit : (⊥ : SimpleGraph Unit).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨fun a b => by cases a; cases b; exact SimpleGraph.Reachable.refl ()⟩, ?_⟩
    have : (⊥ : SimpleGraph Unit).edgeSet = ∅ := by ext e; simp
    rw [this]
    simp [Nat.card_eq_fintype_card]
  have hbr := bridgeGraph_isTree hG hunit u₀ ()
  let iso : bridgeGraph G (⊥ : SimpleGraph Unit) u₀ () ≃g addLeafGraph G u₀ := {
    toEquiv := e
    map_rel_iff' := by
      intro a b
      cases a with
      | inl x => cases b with
        | inl y => rfl
        | inr u => cases u; simp [e, bridgeGraph, addLeafGraph]
      | inr u => cases u; cases b with
        | inl y => simp [e, bridgeGraph, addLeafGraph]
        | inr v => cases v; simp [e, bridgeGraph, addLeafGraph] }
  exact (iso.isTree_iff).mp hbr

/-- Adding a leaf `none` with bag `b` attached to `some u₀` preserves `IsJoinTreeOn` whenever
every variable in `b` that already appears in `G` is in `bags u₀`. -/
public theorem addLeafGraph_isJoinTreeOn {V : Type*} [Finite V] {bags : V → Finset Var}
    {G : SimpleGraph V} (hjt : IsJoinTreeOn bags G) (u₀ : V) (b : Finset Var)
    (hshared : ∀ z ∈ b, (∃ v : V, z ∈ bags v) → z ∈ bags u₀) :
    IsJoinTreeOn (Option.elim' b bags) (addLeafGraph G u₀) := by
  refine ⟨addLeafGraph_isTree hjt.1 u₀, fun z i j hi hj => ?_⟩
  have hlift : ∀ {x y : V} (w : G.Walk x y), (∀ v ∈ w.support, z ∈ bags v) →
      ∃ w' : (addLeafGraph G u₀).Walk (some x) (some y),
        ∀ u ∈ w'.support, z ∈ Option.elim' b bags u := by
    intro x y w hw
    refine ⟨w.map ⟨some, fun h => h⟩, fun u hu => ?_⟩
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hu
    rcases hu with ⟨v, hv, rfl⟩
    exact hw v hv
  have hadj : (addLeafGraph G u₀).Adj none (some u₀) := rfl
  cases i with
  | none =>
    cases j with
    | none =>
      refine ⟨.nil, fun u hu => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu; subst hu; exact hi
    | some y =>
      have hu₀ : z ∈ bags u₀ := hshared z hi ⟨y, hj⟩
      rcases hjt.2 z u₀ y hu₀ hj with ⟨w, hw⟩
      rcases hlift w hw with ⟨w', hw'⟩
      refine ⟨.cons hadj w', fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hi
      · exact hw' u hu'
  | some x =>
    cases j with
    | none =>
      have hu₀ : z ∈ bags u₀ := hshared z hj ⟨x, hi⟩
      rcases hjt.2 z x u₀ hi hu₀ with ⟨w, hw⟩
      rcases hlift w hw with ⟨w', hw'⟩
      refine ⟨w'.append (.cons hadj.symm .nil), fun u hu => ?_⟩
      rcases (SimpleGraph.Walk.mem_support_append_iff w' _).mp hu with h1 | h2
      · exact hw' u h1
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · exact hu₀
        · exact hj
    | some y =>
      rcases hjt.2 z x y hi hj with ⟨w, hw⟩
      exact hlift w hw

/-- Deleting a vertex `v₀` from a tree `G` by contracting `v₀` into one of its neighbors `u₀`:
all other neighbors of `v₀` become directly adjacent to `u₀`. -/
@[expose] public def eraseVertexGraph {V : Type*} (G : SimpleGraph V) (v₀ u₀ : V) :
    SimpleGraph { x : V // x ≠ v₀ } where
  Adj x y := G.Adj x.1 y.1 ∨
    (x.1 = u₀ ∧ G.Adj v₀ y.1 ∧ y.1 ≠ u₀) ∨
    (y.1 = u₀ ∧ G.Adj v₀ x.1 ∧ x.1 ≠ u₀)
  symm := ⟨fun x y h => by
    rcases h with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
  loopless := ⟨fun x h => by
    rcases h with h | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
    · exact G.loopless.irrefl x.1 h
    · exact h3 h1
    · exact h3 h1⟩

/-- In a tree, two distinct neighbors of `v₀` cannot be adjacent to each other (no 3-cycles). -/
private theorem not_adj_of_tree_common_neighbor {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {v₀ a b : V} (ha : G.Adj v₀ a) (hb : G.Adj v₀ b) : ¬ G.Adj a b := by
  intro hab
  let c : G.Walk v₀ v₀ := .cons ha (.cons hab (.cons hb.symm .nil))
  have hc : c.IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp [c]⟩, ?_⟩
    · simp only [c, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or,
        not_false_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact G.ne_of_adj ha h1
        · exact G.ne_of_adj hb h1
      · intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact G.ne_of_adj hb h1
        · exact G.ne_of_adj hab h2
      · intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact G.ne_of_adj hab h1
        · exact G.ne_of_adj ha h1.symm
    · simp only [c, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
        not_or, not_false_eq_true]
      exact ⟨⟨G.ne_of_adj hab, G.ne_of_adj ha.symm⟩, G.ne_of_adj hb.symm⟩
  exact hG.isAcyclic c hc

/-- Deleting `v₀` and routing its neighbors through a chosen neighbor `u₀` preserves `IsTree`. -/
public theorem eraseVertexGraph_isTree {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsTree) {v₀ u₀ : V} (hadj : G.Adj v₀ u₀) :
    (eraseVertexGraph G v₀ u₀).IsTree := by
  classical
  have := Fintype.ofFinite V
  let H := eraseVertexGraph G v₀ u₀
  have hu₀_ne : u₀ ≠ v₀ := G.ne_of_adj hadj.symm
  let u₀' : { x : V // x ≠ v₀ } := ⟨u₀, hu₀_ne⟩
  have hreach_u₀ : ∀ x : { x : V // x ≠ v₀ }, H.Reachable x u₀' := by
    intro ⟨x, hx⟩
    obtain ⟨p⟩ := hG.connected x v₀
    have hex : ∃ y : V, ∃ (hy : y ≠ v₀), G.Adj v₀ y ∧ H.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      suffices ∀ (a b : V) (w : G.Walk a b), b = v₀ → (ha : a ≠ v₀) →
          ∃ y : V, ∃ (hy : y ≠ v₀), G.Adj v₀ y ∧ H.Reachable ⟨a, ha⟩ ⟨y, hy⟩ from
        this x v₀ p rfl hx
      intro a b w hb ha
      induction w with
      | nil => exact absurd hb ha
      | @cons s t _ hst rest ih =>
        by_cases ht : t = v₀
        · exact ⟨s, ha, (ht ▸ hst).symm, SimpleGraph.Reachable.refl _⟩
        · rcases ih hb ht with ⟨y, hy, hvy, hreach⟩
          exact ⟨y, hy, hvy,
            (SimpleGraph.Adj.reachable (Or.inl hst : H.Adj ⟨s, ha⟩ ⟨t, ht⟩)).trans hreach⟩
    rcases hex with ⟨y, hy, hvy, hxy⟩
    by_cases hyu : y = u₀
    · exact hxy.trans (by
        have heq : (⟨y, hy⟩ : { x : V // x ≠ v₀ }) = u₀' := Subtype.ext hyu
        rw [heq])
    · exact hxy.trans (SimpleGraph.Adj.reachable (Or.inr (Or.inr ⟨rfl, hvy, hyu⟩) :
        H.Adj ⟨y, hy⟩ u₀'))
  have : Nonempty { x : V // x ≠ v₀ } := ⟨u₀'⟩
  have hconn : H.Connected := ⟨fun x y => (hreach_u₀ x).trans (hreach_u₀ y).symm⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hcardG := (SimpleGraph.isTree_iff_connected_and_card.mp hG).2
  let φ : H.edgeSet ⊕ Unit → G.edgeSet := fun
    | .inr () => ⟨s(v₀, u₀), hadj⟩
    | .inl ⟨e, he⟩ =>
      if h : Sym2.map Subtype.val e ∈ G.edgeSet then ⟨Sym2.map Subtype.val e, h⟩
      else
        have hex : ∃ y : { x : V // x ≠ v₀ }, e = s(u₀', y) ∧ G.Adj v₀ y.1 := by
          induction e using Sym2.ind with
          | _ x y =>
            rcases he with hxy | ⟨hx, hvy, _⟩ | ⟨hy, hvx, _⟩
            · exact absurd hxy h
            · exact ⟨y, by congr 1; exact Subtype.ext hx, hvy⟩
            · exact ⟨x, by rw [Sym2.eq_swap]; congr 1; exact Subtype.ext hy, hvx⟩
        ⟨s(v₀, hex.choose.1), hex.choose_spec.2⟩
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    cases a with
    | inr u =>
      cases u
      cases b with
      | inr v => cases v; rfl
      | inl e =>
        rcases e with ⟨e, he⟩
        dsimp only [φ] at hval
        split_ifs at hval with h1
        · induction e using Sym2.ind with
          | _ x y =>
            change s(v₀, u₀) = s(x.1, y.1) at hval
            rw [Sym2.eq_iff] at hval
            rcases hval with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h.symm x.2
            · exact absurd h.symm y.2
        · exfalso
          have hex : ∃ y : { x : V // x ≠ v₀ }, e = s(u₀', y) ∧ G.Adj v₀ y.1 := by
            induction e using Sym2.ind with
            | _ x y =>
              rcases he with hxy | ⟨hx, hvy, _⟩ | ⟨hy, hvx, _⟩
              · exact absurd hxy h1
              · exact ⟨y, by congr 1; exact Subtype.ext hx, hvy⟩
              · exact ⟨x, by rw [Sym2.eq_swap]; congr 1; exact Subtype.ext hy, hvx⟩
          have hspec := hex.choose_spec
          have hne_u : hex.choose.1 ≠ u₀ := by
            intro hequ
            have heeq : e = s(u₀', u₀') := hspec.1.trans (by congr 1; exact Subtype.ext hequ)
            rw [heeq] at he
            exact H.loopless.irrefl u₀' he
          rw [Sym2.eq_iff] at hval
          rcases hval with ⟨_, h⟩ | ⟨h, _⟩
          · exact hne_u h.symm
          · exact hex.choose.2 h.symm
    | inl e₁ =>
      cases b with
      | inr v =>
        cases v
        rcases e₁ with ⟨e₁, he₁⟩
        dsimp only [φ] at hval
        split_ifs at hval with h1
        · induction e₁ using Sym2.ind with
          | _ x y =>
            change s(x.1, y.1) = s(v₀, u₀) at hval
            rw [Sym2.eq_iff] at hval
            rcases hval with ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd h x.2
            · exact absurd h y.2
        · exfalso
          have hex : ∃ y : { x : V // x ≠ v₀ }, e₁ = s(u₀', y) ∧ G.Adj v₀ y.1 := by
            induction e₁ using Sym2.ind with
            | _ x y =>
              rcases he₁ with hxy | ⟨hx, hvy, _⟩ | ⟨hy, hvx, _⟩
              · exact absurd hxy h1
              · exact ⟨y, by congr 1; exact Subtype.ext hx, hvy⟩
              · exact ⟨x, by rw [Sym2.eq_swap]; congr 1; exact Subtype.ext hy, hvx⟩
          have hspec := hex.choose_spec
          have hne_u : hex.choose.1 ≠ u₀ := by
            intro hequ
            have heeq : e₁ = s(u₀', u₀') := hspec.1.trans (by congr 1; exact Subtype.ext hequ)
            rw [heeq] at he₁
            exact H.loopless.irrefl u₀' he₁
          rw [Sym2.eq_iff] at hval
          rcases hval with ⟨_, h⟩ | ⟨h, _⟩
          · exact hne_u h
          · exact hu₀_ne h.symm
      | inl e₂ =>
        rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
        dsimp only [φ] at hval
        congr 1; apply Subtype.ext
        by_cases h1 : Sym2.map Subtype.val e₁ ∈ G.edgeSet <;>
          by_cases h2 : Sym2.map Subtype.val e₂ ∈ G.edgeSet <;>
          simp only [h1, h2, ↓reduceDIte] at hval
        · exact Sym2.map.injective Subtype.val_injective hval
        · exfalso
          induction e₁ using Sym2.ind with
          | _ x y =>
            change s(x.1, y.1) = s(v₀, _) at hval
            rw [Sym2.eq_iff] at hval
            rcases hval with ⟨h, _⟩ | ⟨_, h⟩
            · exact x.2 h
            · exact y.2 h
        · exfalso
          induction e₂ using Sym2.ind with
          | _ x y =>
            change s(v₀, _) = s(x.1, y.1) at hval
            rw [Sym2.eq_iff] at hval
            rcases hval with ⟨h, _⟩ | ⟨h, _⟩
            · exact x.2 h.symm
            · exact y.2 h.symm
        · have hex1 : ∃ y : { x : V // x ≠ v₀ }, e₁ = s(u₀', y) ∧ G.Adj v₀ y.1 := by
            induction e₁ using Sym2.ind with
            | _ x y =>
              rcases he₁ with hxy | ⟨hx, hvy, _⟩ | ⟨hy, hvx, _⟩
              · exact absurd hxy h1
              · exact ⟨y, by congr 1; exact Subtype.ext hx, hvy⟩
              · exact ⟨x, by rw [Sym2.eq_swap]; congr 1; exact Subtype.ext hy, hvx⟩
          have hex2 : ∃ y : { x : V // x ≠ v₀ }, e₂ = s(u₀', y) ∧ G.Adj v₀ y.1 := by
            induction e₂ using Sym2.ind with
            | _ x y =>
              rcases he₂ with hxy | ⟨hx, hvy, _⟩ | ⟨hy, hvx, _⟩
              · exact absurd hxy h2
              · exact ⟨y, by congr 1; exact Subtype.ext hx, hvy⟩
              · exact ⟨x, by rw [Sym2.eq_swap]; congr 1; exact Subtype.ext hy, hvx⟩
          rw [Sym2.eq_iff] at hval
          have hy12 : hex1.choose = hex2.choose := by
            apply Subtype.ext
            rcases hval with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h.symm hex2.choose.2
          exact hex1.choose_spec.1.trans (hy12 ▸ hex2.choose_spec.1.symm)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hx : x = v₀
      · subst x
        by_cases hy : y = u₀
        · subst y; exact ⟨.inr (), rfl⟩
        · have hyne : y ≠ v₀ := G.ne_of_adj he.symm
          have hadjH : H.Adj u₀' ⟨y, hyne⟩ := Or.inr (Or.inl ⟨rfl, he, hy⟩)
          refine ⟨.inl ⟨s(u₀', ⟨y, hyne⟩), hadjH⟩, Subtype.ext ?_⟩
          have hnot : Sym2.map Subtype.val s(u₀', ⟨y, hyne⟩) ∉ G.edgeSet := by
            simpa [u₀'] using not_adj_of_tree_common_neighbor hG hadj he
          dsimp only [φ]
          rw [dite_eq_right_of_eq_false (eq_false hnot)]
          have hex : ∃ z : { x : V // x ≠ v₀ }, s(u₀', ⟨y, hyne⟩) = s(u₀', z) ∧ G.Adj v₀ z.1 :=
            ⟨⟨y, hyne⟩, rfl, he⟩
          have hchoose : hex.choose.1 = y := by
            have h := hex.choose_spec.1
            rw [Sym2.eq_iff] at h
            rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact (congrArg Subtype.val h2).symm
            · exact absurd (congrArg Subtype.val h2) hy
          exact congrArg (fun z => s(v₀, z)) hchoose
      · by_cases hy : y = v₀
        · subst y
          by_cases hxu : x = u₀
          · subst x; exact ⟨.inr (), Subtype.ext Sym2.eq_swap⟩
          · have hadjH : H.Adj u₀' ⟨x, hx⟩ := Or.inr (Or.inl ⟨rfl, he.symm, hxu⟩)
            refine ⟨.inl ⟨s(u₀', ⟨x, hx⟩), hadjH⟩, Subtype.ext ?_⟩
            have hnot : Sym2.map Subtype.val s(u₀', ⟨x, hx⟩) ∉ G.edgeSet := by
              simpa [u₀'] using not_adj_of_tree_common_neighbor hG hadj he.symm
            dsimp only [φ]
            rw [dite_eq_right_of_eq_false (eq_false hnot)]
            have hex : ∃ z : { z : V // z ≠ v₀ }, s(u₀', ⟨x, hx⟩) = s(u₀', z) ∧ G.Adj v₀ z.1 :=
              ⟨⟨x, hx⟩, rfl, he.symm⟩
            have hchoose : hex.choose.1 = x := by
              have h := hex.choose_spec.1
              rw [Sym2.eq_iff] at h
              rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact (congrArg Subtype.val h2).symm
              · exact absurd (congrArg Subtype.val h2) hxu
            exact (congrArg (fun z => s(v₀, z)) hchoose).trans Sym2.eq_swap
        · have hadjH : H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := Or.inl he
          refine ⟨.inl ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hadjH⟩, Subtype.ext ?_⟩
          dsimp only [φ]
          have hin : Sym2.map Subtype.val
              s((⟨x, hx⟩ : { z : V // z ≠ v₀ }), ⟨y, hy⟩) ∈ G.edgeSet := he
          simp only [hin, ↓reduceDIte]; rfl
  have hbij := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hcardE : Nat.card H.edgeSet + 1 = Nat.card G.edgeSet := by
    rw [← Nat.card_congr hbij]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit]
  have hcardV : Nat.card { x : V // x ≠ v₀ } + 1 = Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    omega
  change Nat.card H.edgeSet + 1 = Nat.card { x : V // x ≠ v₀ }
  omega

/-- Erasing a vertex `v₀` whose bag has size at most 1 from a join tree preserves `IsJoinTreeOn`
provided `|V| ≥ 2` (so `v₀` has a neighbor, and if any neighbor contains the unique variable of
`bags v₀`, we pick that neighbor as the contraction hub `u₀`). -/
public theorem eraseUnaryVertex_isJoinTreeOn {V : Type*} [Fintype V]
    {bags : V → Finset Var} {G : SimpleGraph V} (hjt : IsJoinTreeOn bags G)
    (v₀ : V) (hunary : (bags v₀).card ≤ 1) (hgt : 1 < Fintype.card V) :
    ∃ T' : SimpleGraph { x : V // x ≠ v₀ }, IsJoinTreeOn (fun x => bags x.1) T' := by
  classical
  have hex_other : ∃ y : V, y ≠ v₀ := by
    by_contra hall
    push Not at hall
    have : Fintype.card V ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
    omega
  rcases hex_other with ⟨y₀, hy₀⟩
  have hex_nbr : ∃ u : V, G.Adj v₀ u := by
    obtain ⟨w⟩ := hjt.1.connected v₀ y₀
    cases w with
    | nil => exact absurd rfl hy₀
    | cons hadj _ => exact ⟨_, hadj⟩
  let hasGood := ∃ u : V, G.Adj v₀ u ∧ (bags v₀ ∩ bags u).Nonempty
  let u₀ : V := if h : hasGood then h.choose else hex_nbr.choose
  have hadj : G.Adj v₀ u₀ := by
    dsimp only [u₀]; split_ifs with h
    · exact h.choose_spec.1
    · exact hex_nbr.choose_spec
  have hgood : ∀ z ∈ bags v₀, ∀ w : V, G.Adj v₀ w → z ∈ bags w → z ∈ bags u₀ := by
    intro z hz w hvw hzw
    have hg : hasGood := ⟨w, hvw, ⟨z, Finset.mem_inter.mpr ⟨hz, hzw⟩⟩⟩
    have hu_spec : G.Adj v₀ u₀ ∧ (bags v₀ ∩ bags u₀).Nonempty := by
      dsimp only [u₀]; simp only [hg, ↓reduceDIte]; exact hg.choose_spec
    rcases hu_spec.2 with ⟨z', hz'⟩
    have hz'1 := (Finset.mem_inter.mp hz').1
    have hz'2 := (Finset.mem_inter.mp hz').2
    have hzz' : z = z' := Finset.card_le_one.mp hunary z hz z' hz'1
    exact hzz' ▸ hz'2
  refine ⟨eraseVertexGraph G v₀ u₀, eraseVertexGraph_isTree hjt.1 hadj, fun z x y hx hy => ?_⟩
  let u₀' : { x : V // x ≠ v₀ } := ⟨u₀, G.ne_of_adj hadj.symm⟩
  rcases (hjt.1.existsUnique_path x.1 y.1).exists with ⟨pw, hpw⟩
  have hp_mem := hjt.mem_of_mem_path hx hy ⟨pw, hpw⟩
  suffices ∀ {a b : V} (w : G.Walk a b), w.IsPath → (∀ v ∈ w.support, z ∈ bags v) →
      (ha : a ≠ v₀) → (hb : b ≠ v₀) →
      ∃ w' : (eraseVertexGraph G v₀ u₀).Walk ⟨a, ha⟩ ⟨b, hb⟩,
        ∀ u ∈ w'.support, z ∈ bags u.1 from
    this pw hpw hp_mem x.2 y.2
  intro a b w hw hzw ha hb
  induction w with
  | nil =>
    exact ⟨.nil, fun u hu => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu; subst hu
      exact hzw _ (SimpleGraph.Walk.start_mem_support _)⟩
  | @cons s t c hst rest ih =>
    have hrest_path : rest.IsPath := hw.of_cons
    have hzw_rest : ∀ v ∈ rest.support, z ∈ bags v := fun v hv => hzw v (List.mem_cons_of_mem _ hv)
    by_cases ht : t = v₀
    · subst t
      cases rest with
      | nil => exact absurd rfl hb
      | @cons _ w' _ hvw' rest' =>
        have hw'_ne : w' ≠ v₀ := G.ne_of_adj hvw'.symm
        have hzw_rest' : ∀ v ∈ rest'.support, z ∈ bags v := fun v hv =>
          hzw_rest v (List.mem_cons_of_mem _ hv)
        have hv₀_not : v₀ ∉ rest'.support := by
          have hnod := hw.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
          exact hnod.2.1
        have hlift : ∀ {p₁ p₂ : V} (q : G.Walk p₁ p₂), v₀ ∉ q.support →
            (∀ v ∈ q.support, z ∈ bags v) → (h1 : p₁ ≠ v₀) → (h2 : p₂ ≠ v₀) →
            ∃ q' : (eraseVertexGraph G v₀ u₀).Walk ⟨p₁, h1⟩ ⟨p₂, h2⟩,
              ∀ u ∈ q'.support, z ∈ bags u.1 := by
          intro p₁ p₂ q hnq hzq h1 h2
          induction q with
          | nil =>
            exact ⟨.nil, fun u hu => by
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu; subst hu
              exact hzq _ (SimpleGraph.Walk.start_mem_support _)⟩
          | @cons d e f hde q' ihq =>
            have he : e ≠ v₀ := fun h => hnq (by
              rw [← h]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
            rcases ihq (fun h => hnq (List.mem_cons_of_mem _ h))
              (fun v hv => hzq v (List.mem_cons_of_mem _ hv)) he h2 with ⟨q'', hq''⟩
            refine ⟨.cons (Or.inl hde) q'', fun u hu => ?_⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hzq d (SimpleGraph.Walk.start_mem_support _)
            · exact hq'' u hu'
        rcases hlift rest' hv₀_not hzw_rest' hw'_ne hb with ⟨q', hq'⟩
        have hz_s : z ∈ bags s := hzw s (by simp)
        have hz_v : z ∈ bags v₀ := hzw v₀ (by simp)
        have hz_u : z ∈ bags u₀ := hgood z hz_v s hst.symm hz_s
        by_cases hsu : s = u₀
        · subst s
          by_cases hwu : w' = u₀
          · subst w'
            exact ⟨q', hq'⟩
          · refine ⟨.cons (Or.inr (Or.inl ⟨rfl, hvw', hwu⟩)) q', fun u hu => ?_⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hz_s
            · exact hq' u hu'
        · by_cases hwu : w' = u₀
          · subst w'
            refine ⟨.cons (Or.inr (Or.inr ⟨rfl, hst.symm, hsu⟩)) q', fun u hu => ?_⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hz_s
            · exact hq' u hu'
          · refine ⟨.cons (v := u₀') (Or.inr (Or.inr ⟨rfl, hst.symm, hsu⟩))
                (.cons (Or.inr (Or.inl ⟨rfl, hvw', hwu⟩)) q'), fun u hu => ?_⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hz_s
            · rcases List.mem_cons.mp hu' with rfl | hu''
              · exact hz_u
              · exact hq' u hu''
    · rcases ih hrest_path hzw_rest ht hb with ⟨q', hq'⟩
      refine ⟨.cons (Or.inl hst) q', fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hzw s (by simp)
      · exact hq' u hu'

end TreeSurgery

section RootedTreeHelpers

/-- Helper: a permutation `l₁.Perm l₂` induces a bijection `Fin l₁.length ≃ Fin l₂.length`
preserving elements. -/
public theorem perm_to_finEquiv {α : Type*} {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₂[e i] = l₁[i] := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨e, he⟩
    let e' : Fin (x :: l₁).length ≃ Fin (x :: l₂).length :=
      (finCongr (List.length_cons ..)).trans
        { toFun := fun i => Fin.cases 0 (fun j => (e j).succ) i
          invFun := fun i => Fin.cases 0 (fun j => (e.symm j).succ) i
          left_inv := fun i => by refine Fin.cases rfl (fun j => by simp) i
          right_inv := fun i => by refine Fin.cases rfl (fun j => by simp) i }
    refine ⟨e', fun i => ?_⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact he j
  | @swap x y l =>
    let e' : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length := {
      toFun := fun i =>
        match hk : i.val with
        | 0 => ⟨1, by simp⟩
        | 1 => ⟨0, by simp⟩
        | n => ⟨n, hk ▸ i.isLt⟩
      invFun := fun i =>
        match hk : i.val with
        | 0 => ⟨1, by simp⟩
        | 1 => ⟨0, by simp⟩
        | n => ⟨n, hk ▸ i.isLt⟩
      left_inv := fun ⟨k, hk⟩ => by
        apply Fin.ext
        match k with
        | 0 => rfl
        | 1 => rfl
        | m + 2 => rfl
      right_inv := fun ⟨k, hk⟩ => by
        apply Fin.ext
        match k with
        | 0 => rfl
        | 1 => rfl
        | m + 2 => rfl }
    refine ⟨e', fun ⟨k, hk⟩ => ?_⟩
    match k with
    | 0 => rfl
    | 1 => rfl
    | m + 2 => rfl
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩; rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun i => (he₂ (e₁ i)).trans (he₁ i)⟩

/-- The unique simple path between `u` and `v` in a tree `T`. -/
public noncomputable def treePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    T.Path u v :=
  ⟨(hT.existsUnique_path u v).choose, (hT.existsUnique_path u v).choose_spec.1⟩

/-- Uniqueness of simple paths in a tree `T`. -/
public theorem treePath_unique {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (p : T.Path u v) : p = treePath hT u v :=
  Subtype.ext ((hT.existsUnique_path u v).unique p.2 (treePath hT u v).2)

/-- Helper: rooted-tree descendants in a finite tree `T` rooted at `r`. -/
@[expose] public noncomputable def treeDescendants {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r u : V) : Finset V :=
  let _ : DecidableEq V := Classical.decEq V
  Finset.univ.filter fun v => u ∈ (treePath hT r v).1.support

/-- Helper: children of `u` in a finite tree `T` rooted at `r`. -/
@[expose] public noncomputable def treeChildren {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r u : V) : Finset V :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidablePred (fun v => T.Adj u v ∧ u ∈ (treePath hT r v).1.support) :=
    Classical.decPred _
  Finset.univ.filter fun v => T.Adj u v ∧ u ∈ (treePath hT r v).1.support

public theorem mem_treeChildren {V : Type*} [Fintype V]
    {T : SimpleGraph V} {hT : T.IsTree} {r u v : V} :
    v ∈ treeChildren hT r u ↔ T.Adj u v ∧ u ∈ (treePath hT r v).1.support := by
  simp [treeChildren]

public theorem mem_treeDescendants_self {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r u : V) : u ∈ treeDescendants hT r u := by
  simp [treeDescendants, SimpleGraph.Walk.end_mem_support]

/-- In a rooted tree, the unique path from `r` to a child `v` of `u` equals the unique path from
`r` to `u` followed by the edge `(u, v)`. -/
public theorem path_child_eq {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) (hv : v ∈ treeChildren hT r u) :
    (treePath hT r v).1 = (treePath hT r u).1.concat (mem_treeChildren.mp hv).1 := by
  classical
  have hadj : T.Adj u v := (mem_treeChildren.mp hv).1
  have hu_in_pv : u ∈ (treePath hT r v).1.support := (mem_treeChildren.mp hv).2
  let pu := treePath hT r u
  let pv := treePath hT r v
  have hv_not_pu : v ∉ pu.1.support := by
    intro hvin
    have htake : (pu.1.takeUntil v hvin).IsPath := pu.2.takeUntil hvin
    have hpeq : pv = ⟨pu.1.takeUntil v hvin, htake⟩ :=
      (treePath_unique hT ⟨pu.1.takeUntil v hvin, htake⟩).symm
    have hpeq_val : pv.1 = pu.1.takeUntil v hvin := congrArg Subtype.val hpeq
    have hu_in_take : u ∈ (pu.1.takeUntil v hvin).support := by rw [← hpeq_val]; exact hu_in_pv
    have hdrop := SimpleGraph.Walk.take_spec pu.1 hvin
    have hnod : pu.1.support.Nodup := pu.2.support_nodup
    have hne : v ≠ u := T.ne_of_adj hadj.symm
    have htail : u ∈ (pu.1.dropUntil v hvin).support.tail := by
      cases pu.1.dropUntil v hvin with
      | nil => exact absurd rfl hne
      | cons _ rest =>
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
        exact SimpleGraph.Walk.end_mem_support rest
    have happ : pu.1.support =
        (pu.1.takeUntil v hvin).support ++ (pu.1.dropUntil v hvin).support.tail :=
      (congrArg SimpleGraph.Walk.support hdrop).symm.trans (SimpleGraph.Walk.support_append _ _)
    rw [happ, List.nodup_append] at hnod
    exact hnod.2.2 u hu_in_take u htail rfl
  have hconcat_path : (pu.1.concat hadj).IsPath := pu.2.concat hv_not_pu hadj
  have hpeq : pv = ⟨pu.1.concat hadj, hconcat_path⟩ :=
    (treePath_unique hT ⟨pu.1.concat hadj, hconcat_path⟩).symm
  exact congrArg Subtype.val hpeq

/-- Every descendant `w ≠ u` of `u` belongs to `treeDescendants v` for a UNIQUE child `v` of `u`. -/
public theorem mem_treeDescendants_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r u w : V) :
    w ∈ treeDescendants hT r u ↔ w = u ∨ ∃ v ∈ treeChildren hT r u, w ∈ treeDescendants hT r v := by
  classical
  constructor
  · intro hw
    by_cases hwu : w = u
    · exact Or.inl hwu
    · right
      have hu_in : u ∈ (treePath hT r w).1.support := (Finset.mem_filter.mp hw).2
      let pw := treePath hT r w
      have hdrop := SimpleGraph.Walk.take_spec pw.1 hu_in
      cases hd : pw.1.dropUntil u hu_in with
      | nil => exact absurd rfl hwu
      | @cons _ v _ huv rest =>
        have hv_in : v ∈ pw.1.support := by
          rw [← hdrop, hd, SimpleGraph.Walk.mem_support_append_iff]
          exact Or.inr (by simp)
        have hv_child : v ∈ treeChildren hT r u := by
          refine mem_treeChildren.mpr ⟨huv, ?_⟩
          have htake : (pw.1.takeUntil u hu_in).concat huv = pw.1.takeUntil v hv_in := by
            have h1 : ((pw.1.takeUntil u hu_in).concat huv).IsPath := by
              have hnod := pw.2.support_nodup
              rw [← hdrop, hd, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
                List.tail_cons, List.nodup_append] at hnod
              exact (pw.2.takeUntil hu_in).concat
                (fun hvin => hnod.2.2 v hvin v (by simp) rfl) huv
            have h2 := (treePath_unique hT ⟨_, h1⟩).trans
              (treePath_unique hT ⟨_, pw.2.takeUntil hv_in⟩).symm
            exact congrArg Subtype.val h2
          have hpv : (treePath hT r v).1 = pw.1.takeUntil v hv_in :=
            congrArg Subtype.val (treePath_unique hT ⟨_, pw.2.takeUntil hv_in⟩).symm
          rw [hpv, ← htake]
          simp [SimpleGraph.Walk.support_concat]
        exact ⟨v, hv_child, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_in⟩⟩
  · rintro (rfl | ⟨v, hv, hwv⟩)
    · exact mem_treeDescendants_self hT r w
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hv_in : v ∈ (treePath hT r w).1.support := (Finset.mem_filter.mp hwv).2
      let pw := treePath hT r w
      have hpv : (treePath hT r v).1 = pw.1.takeUntil v hv_in :=
        congrArg Subtype.val (treePath_unique hT ⟨_, pw.2.takeUntil hv_in⟩).symm
      have hu_in_pv : u ∈ (treePath hT r v).1.support := (mem_treeChildren.mp hv).2
      rw [hpv] at hu_in_pv
      exact SimpleGraph.Walk.support_takeUntil_subset_support pw.1 hv_in hu_in_pv

/-- Distinct children of `u` have disjoint descendant sets, and `u` is not in any child's
descendants. -/
public theorem treeDescendants_child_props {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r u : V) :
    (∀ v ∈ treeChildren hT r u, u ∉ treeDescendants hT r v) ∧
    (∀ v₁ ∈ treeChildren hT r u, ∀ v₂ ∈ treeChildren hT r u, v₁ ≠ v₂ →
      Disjoint (treeDescendants hT r v₁) (treeDescendants hT r v₂)) := by
  classical
  refine ⟨fun v hv hu => ?_, fun v₁ hv₁ v₂ hv₂ hne => ?_⟩
  · have hpc := path_child_eq hT r u v hv
    have hv_in : v ∈ (treePath hT r u).1.support := (Finset.mem_filter.mp hu).2
    have hnod := (treePath hT r v).2.support_nodup
    rw [hpc, SimpleGraph.Walk.support_concat, List.nodup_append] at hnod
    exact hnod.2.2 v hv_in v (by simp) rfl
  · rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    let pw := treePath hT r w
    have h1 : v₁ ∈ pw.1.support := (Finset.mem_filter.mp hw₁).2
    have h2 : v₂ ∈ pw.1.support := (Finset.mem_filter.mp hw₂).2
    have hp1 : (treePath hT r v₁).1 = pw.1.takeUntil v₁ h1 :=
      congrArg Subtype.val (treePath_unique hT ⟨_, pw.2.takeUntil h1⟩).symm
    have hp2 : (treePath hT r v₂).1 = pw.1.takeUntil v₂ h2 :=
      congrArg Subtype.val (treePath_unique hT ⟨_, pw.2.takeUntil h2⟩).symm
    have hlen1 : (pw.1.takeUntil v₁ h1).length = (treePath hT r u).1.length + 1 := by
      have h := congrArg SimpleGraph.Walk.length (path_child_eq hT r u v₁ hv₁)
      rw [SimpleGraph.Walk.length_concat] at h
      exact (congrArg SimpleGraph.Walk.length hp1).symm.trans h
    have hlen2 : (pw.1.takeUntil v₂ h2).length = (treePath hT r u).1.length + 1 := by
      have h := congrArg SimpleGraph.Walk.length (path_child_eq hT r u v₂ hv₂)
      rw [SimpleGraph.Walk.length_concat] at h
      exact (congrArg SimpleGraph.Walk.length hp2).symm.trans h
    have hget : ∀ (x : V) (hx : x ∈ pw.1.support),
        pw.1.getVert (pw.1.takeUntil x hx).length = x := by
      intro x hx
      have hsp := SimpleGraph.Walk.take_spec pw.1 hx
      have hgv := SimpleGraph.Walk.getVert_append (pw.1.takeUntil x hx) (pw.1.dropUntil x hx)
        (pw.1.takeUntil x hx).length
      rw [hsp] at hgv
      simp [hgv]
    have hg1 := hget v₁ h1
    rw [hlen1] at hg1
    have hg2 := hget v₂ h2
    rw [hlen2] at hg2
    exact hne (hg1.symm.trans hg2)

/-- In a join tree `T` rooted at `r`, if `v ∈ treeChildren u`, then:
(1) any variable in `bags u` and `bags w` (`w ∈ treeDescendants v`) is in `bags v`;
(2) any variable in `bags w₁` (`w₁ ∈ treeDescendants v₁`) and `bags w₂` (`w₂ ∈ treeDescendants v₂`)
    for distinct children `v₁ ≠ v₂` of `u` is in `bags u`. -/
public theorem joinTree_rooted_separation {V : Type*} [Fintype V]
    {bags : V → Finset Var} {T : SimpleGraph V} (hjt : IsJoinTreeOn bags T) (r u : V) :
    (∀ v ∈ treeChildren hjt.1 r u, ∀ w ∈ treeDescendants hjt.1 r v,
      ∀ z, z ∈ bags u → z ∈ bags w → z ∈ bags v) ∧
    (∀ v₁ ∈ treeChildren hjt.1 r u, ∀ v₂ ∈ treeChildren hjt.1 r u, v₁ ≠ v₂ →
      ∀ w₁ ∈ treeDescendants hjt.1 r v₁, ∀ w₂ ∈ treeDescendants hjt.1 r v₂,
      ∀ z, z ∈ bags w₁ → z ∈ bags w₂ → z ∈ bags u) := by
  classical
  have hT := hjt.1
  have hpath_vw : ∀ v ∈ treeChildren hT r u, ∀ w ∈ treeDescendants hT r v,
      ∃ q : T.Path v w, u ∉ q.1.support ∧ (∀ x ∈ q.1.support, x ∈ treeDescendants hT r v) := by
    intro v hv w hw
    let pw := treePath hT r w
    have hv_in : v ∈ pw.1.support := (Finset.mem_filter.mp hw).2
    let q : T.Path v w := ⟨pw.1.dropUntil v hv_in, pw.2.dropUntil hv_in⟩
    refine ⟨q, ?_, ?_⟩
    · intro hu_in
      have hdrop := SimpleGraph.Walk.take_spec pw.1 hv_in
      have hpv : (treePath hT r v).1 = pw.1.takeUntil v hv_in :=
        congrArg Subtype.val (treePath_unique hT ⟨_, pw.2.takeUntil hv_in⟩).symm
      have hu_take : u ∈ (pw.1.takeUntil v hv_in).support := by
        rw [← hpv]; exact (mem_treeChildren.mp hv).2
      have hne : u ≠ v := T.ne_of_adj (mem_treeChildren.mp hv).1
      have hnod := pw.2.support_nodup
      rw [← hdrop, SimpleGraph.Walk.support_append, List.nodup_append] at hnod
      have hu_tail : u ∈ (pw.1.dropUntil v hv_in).support.tail := by
        cases h : pw.1.dropUntil v hv_in with
        | nil =>
          have h' : u ∈ (SimpleGraph.Walk.nil : T.Walk v v).support := by
            have := hu_in; dsimp only [q] at this; rw [h] at this; exact this
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at h'
          exact absurd h' hne
        | cons _ rest =>
          have h' : u ∈ (SimpleGraph.Walk.cons ‹_› rest).support := by
            have := hu_in; dsimp only [q] at this; rw [h] at this; exact this
          rcases List.mem_cons.mp h' with rfl | ht
          · exact absurd rfl hne
          · exact ht
      exact hnod.2.2 u hu_take u hu_tail rfl
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hx_pw : x ∈ pw.1.support :=
        SimpleGraph.Walk.support_dropUntil_subset_support pw.1 hv_in hx
      have hpx : (treePath hT r x).1 = pw.1.takeUntil x hx_pw :=
        congrArg Subtype.val (treePath_unique hT ⟨_, pw.2.takeUntil hx_pw⟩).symm
      rw [hpx]
      have hdrop_x := SimpleGraph.Walk.take_spec (pw.1.dropUntil v hv_in) hx
      have hcomp : (pw.1.takeUntil v hv_in).append ((pw.1.dropUntil v hv_in).takeUntil x hx) =
          pw.1.takeUntil x hx_pw := by
        have hpath_c : ((pw.1.takeUntil v hv_in).append
            ((pw.1.dropUntil v hv_in).takeUntil x hx)).IsPath := by
          have hwhole : ((pw.1.takeUntil v hv_in).append
              ((pw.1.dropUntil v hv_in).takeUntil x hx)).append
              ((pw.1.dropUntil v hv_in).dropUntil x hx) = pw.1 := by
            rw [← SimpleGraph.Walk.append_assoc, hdrop_x, SimpleGraph.Walk.take_spec pw.1 hv_in]
          have hnod : (((pw.1.takeUntil v hv_in).append
              ((pw.1.dropUntil v hv_in).takeUntil x hx)).append
              ((pw.1.dropUntil v hv_in).dropUntil x hx)).support.Nodup := by
            rw [hwhole]; exact pw.2.support_nodup
          rw [SimpleGraph.Walk.support_append, List.nodup_append] at hnod
          exact SimpleGraph.Walk.IsPath.mk' hnod.1
        have heq := (treePath_unique hT ⟨_, hpath_c⟩).trans
          (treePath_unique hT ⟨_, pw.2.takeUntil hx_pw⟩).symm
        exact congrArg Subtype.val heq
      rw [← hcomp, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl (SimpleGraph.Walk.end_mem_support _)
  refine ⟨fun v hv w hw z hzu hzw => ?_, fun v₁ hv₁ v₂ hv₂ hne w₁ hw₁ w₂ hw₂ z hz₁ hz₂ => ?_⟩
  · rcases hpath_vw v hv w hw with ⟨q, hu_not, _⟩
    have hadj : T.Adj u v := (mem_treeChildren.mp hv).1
    let p : T.Path u w := ⟨.cons hadj q.1, SimpleGraph.Walk.IsPath.cons q.2 hu_not⟩
    exact hjt.mem_of_mem_path hzu hzw p v (by simp [p])
  · rcases hpath_vw v₁ hv₁ w₁ hw₁ with ⟨q₁, hu_not₁, hsub₁⟩
    rcases hpath_vw v₂ hv₂ w₂ hw₂ with ⟨q₂, hu_not₂, hsub₂⟩
    have hadj₁ : T.Adj u v₁ := (mem_treeChildren.mp hv₁).1
    have hadj₂ : T.Adj u v₂ := (mem_treeChildren.mp hv₂).1
    have hdisj := (treeDescendants_child_props hT r u).2 v₁ hv₁ v₂ hv₂ hne
    have hwalk_path : (q₁.1.reverse.append (.cons hadj₁.symm (.cons hadj₂ q₂.1))).IsPath := by
      refine SimpleGraph.Walk.IsPath.mk' ?_
      rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_reverse]
      rw [List.nodup_append]
      refine ⟨List.nodup_reverse.mpr q₁.2.support_nodup, ?_, ?_⟩
      · rw [List.nodup_cons]
        exact ⟨hu_not₂, q₂.2.support_nodup⟩
      · intro a ha b hb heq
        subst heq
        have ha1 : a ∈ treeDescendants hT r v₁ := hsub₁ a (List.mem_reverse.mp ha)
        rcases List.mem_cons.mp hb with hau | hb2
        · rw [hau] at ha1; exact (treeDescendants_child_props hT r u).1 v₁ hv₁ ha1
        · exact Finset.disjoint_left.mp hdisj ha1 (hsub₂ a hb2)
    let p : T.Path w₁ w₂ := ⟨_, hwalk_path⟩
    refine hjt.mem_of_mem_path hz₁ hz₂ p u ?_
    simp [p, SimpleGraph.Walk.mem_support_append_iff]

/-- In any tree `T`, the unique paths between three vertices `u, v, w` share a common median
vertex `m`. -/
public theorem tree_median {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v w : V) :
    ∃ m : V, m ∈ (treePath hT u v).1.support ∧
      m ∈ (treePath hT u w).1.support ∧ m ∈ (treePath hT v w).1.support := by
  classical
  let pUV := treePath hT u v
  let pUW := treePath hT u w
  have hmem_end : u ∈ pUW.1.support := SimpleGraph.Walk.start_mem_support _
  have hex_inter : ∃ x ∈ pUV.1.reverse.support, x ∈ pUW.1.support :=
    ⟨u, SimpleGraph.Walk.end_mem_support _, hmem_end⟩
  suffices ∀ {a b : V} (p : T.Walk a b), b = u → p.IsPath →
      (∃ x ∈ p.support, x ∈ pUW.1.support) →
      ∃ m : V, m ∈ p.support ∧ m ∈ pUW.1.support ∧ m ∈ (treePath hT a w).1.support by
    rcases this pUV.1.reverse rfl pUV.2.reverse hex_inter with ⟨m, hm1, hm2, hm3⟩
    exact ⟨m, by simpa [SimpleGraph.Walk.support_reverse] using hm1, hm2, hm3⟩
  intro a b p hb hp hex
  induction p with
  | nil =>
    cases hb
    exact ⟨u, by simp, hmem_end, SimpleGraph.Walk.start_mem_support _⟩
  | @cons s t c hst rest ih =>
    by_cases hs : s ∈ pUW.1.support
    · exact ⟨s, by simp, hs, SimpleGraph.Walk.start_mem_support _⟩
    · have hex' : ∃ x ∈ rest.support, x ∈ pUW.1.support := by
        rcases hex with ⟨x, hx, hxW⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd hxW hs
        · exact ⟨x, hx', hxW⟩
      rcases ih hb hp.of_cons hex' with ⟨m, hm1, hm2, hm3⟩
      cases hb
      let ptW := treePath hT t w
      have hs_not : s ∉ ptW.1.support := by
        have hpt_sub : ∀ x ∈ ptW.1.support, x ∈ rest.support ∨ x ∈ pUW.1.support := by
          intro x hx
          have heq : ptW = (rest.append pUW.1).toPath :=
            (treePath_unique hT (rest.append pUW.1).toPath).symm
          rw [heq] at hx
          have hx' := SimpleGraph.Walk.support_toPath_subset_support _ hx
          exact (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx'
        intro hsin
        rcases hpt_sub s hsin with h1 | h2
        · exact (List.nodup_cons.mp hp.support_nodup).1 h1
        · exact hs h2
      have hps : treePath hT s w =
          ⟨.cons hst ptW.1, SimpleGraph.Walk.IsPath.cons ptW.2 hs_not⟩ :=
        (treePath_unique hT ⟨.cons hst ptW.1, SimpleGraph.Walk.IsPath.cons ptW.2 hs_not⟩).symm
      exact ⟨m, List.mem_cons_of_mem _ hm1, hm2, by rw [hps]; exact List.mem_cons_of_mem _ hm3⟩

public theorem treeDescendants_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u : V) :
    treeDescendants hT r u =
      let _ : DecidableEq V := Classical.decEq V
      Finset.univ.filter fun v => u ∈ (treePath hT r v).1.support := rfl

end RootedTreeHelpers

end

end Papers.arxiv_2310_04118
