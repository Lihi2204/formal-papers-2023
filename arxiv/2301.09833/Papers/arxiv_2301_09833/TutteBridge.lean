module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moshe Y. Vardi, Zhiwei Zhang, "Solving
   Quantum-Inspired Perfect Matching Problems via Tutte's Theorem-Based Hybrid Boolean
   Constraints", arXiv:2301.09833 (v2), https://arxiv.org/abs/2301.09833v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Tutte
public import Papers.arxiv_2301_09833.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Tutte's Theorem for Loopless Multigraphs and the $K_{n-2,n}$ Example

Lifts Mathlib's `SimpleGraph.tutte` and `SimpleGraph.IsTutteViolator` / `SimpleGraph.oddComponents`
API (`Mathlib.Combinatorics.SimpleGraph.Tutte`) to loopless multigraphs `Graph V β`
(`TauCeti.Combinatorics.Graph.Matching.Basic`) and `BicoloredGraph`, proving:

- Exact equivalence between multigraph perfect matchings (`Graph.IsPerfectMatching`) and
  simple-graph perfect matchings on `G.toSimpleGraph`
  (`multigraph_exists_isPerfectMatching_iff_toSimpleGraph`).
- **Theorem 1 (Tutte's Theorem)**: a finite loopless multigraph (and in particular `G_c` for a
  bicolored graph `G` and coloring `c`) lacks a perfect matching if and only if there exists a
  Tutte set `S : Finset V` with `S.card < oddComponentsCount G hV S`.
- Isomorphism invariance (`oddComponentsCount_congr`), partition-based odd-component counting
  (`oddComponentsCount_eq_card_filter_odd_of_components`), and component enumeration
  (`exists_components_deleteVerts`), used in Sections 5.2 and 5.3.
- The Section 5.2 example (`mainPaper.tex:347`): the complete bipartite graph $K_{m, m+2}$ has no
  perfect matching, witnessed by the unique $m$-vertex Tutte set whose deletion leaves $m + 2$
  isolated vertices.

## Source correspondence

- `mainPaper.tex`:
  - Section 5.2 (`mainPaper.tex:344-347`): Tutte's Theorem and the $K_{n-2, n}$ Tutte-set example.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2301_09833

open Finset
open scoped Graph

/-! ### 1. Equivalence Between Multigraph and Simple-Graph Perfect Matchings -/

/-- A loopless multigraph `G` admits a multigraph perfect matching `M : Set E(G)` if and only if
its underlying simple graph `G.toSimpleGraph` admits a simple-graph perfect matching. -/
theorem multigraph_exists_isPerfectMatching_iff_toSimpleGraph {V β : Type*}
    (G : Graph V β) [G.Loopless] :
    (∃ M : Set E(G), G.IsPerfectMatching M) ↔
      ∃ M : G.toSimpleGraph.Subgraph, M.IsPerfectMatching := by
  classical
  constructor
  · rintro ⟨M, hM⟩
    let M' : G.toSimpleGraph.Subgraph :=
      { verts := Set.univ
        Adj := fun x y ↦ ∃ e ∈ M, G.IsLink e.1 x.1 y.1
        adj_sub := fun {x y} ⟨e, _, he⟩ ↦ by
          rw [G.toSimpleGraph_adj_iff]
          exact he.adj
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ⟨fun _ _ ⟨e, heM, he⟩ ↦ ⟨e, heM, he.symm⟩⟩ }
    refine ⟨M', fun x _ ↦ ?_, fun x ↦ Set.mem_univ x⟩
    obtain ⟨e, heM, hex⟩ := (Graph.isPerfectMatching_def.mp hM).2 x
    obtain ⟨y, hy⟩ := hex
    refine ⟨⟨y, hy.right_mem⟩, ⟨e, heM, hy⟩, fun z ⟨f, hfM, hfz⟩ ↦ ?_⟩
    have hfEq : f = e :=
      (Graph.isPerfectMatching_def.mp hM).1.eq_of_inc hfM heM hfz.inc_left hy.inc_left
    subst hfEq
    exact Subtype.ext (hy.right_unique hfz).symm
  · rintro ⟨M', hM'⟩
    have hlink : ∀ e ∈ M'.edgeSet,
        ∃ f : E(G), ∀ x y : V(G), e = s(x, y) → G.IsLink f.1 x.1 y.1 := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hadjM : M'.Adj x y := by simpa [SimpleGraph.Subgraph.mem_edgeSet] using he
        have hadjS : G.toSimpleGraph.Adj x y := M'.adj_sub hadjM
        rw [G.toSimpleGraph_adj_iff] at hadjS
        obtain ⟨f, hf⟩ := hadjS
        refine ⟨⟨f, hf.edge_mem⟩, fun a b hab ↦ ?_⟩
        rw [Sym2.eq_iff] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hf
        · exact hf.symm
    let pick : M'.edgeSet → E(G) := fun e ↦ (hlink e.1 e.2).choose
    have hpick : ∀ (e : M'.edgeSet) (x y : V(G)), e.1 = s(x, y) → G.IsLink (pick e).1 x.1 y.1 :=
      fun e x y hxy ↦ (hlink e.1 e.2).choose_spec x y hxy
    let M : Set E(G) := Set.range pick
    refine ⟨M, ?_⟩
    rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
    refine ⟨⟨fun f _ x hloop ↦ G.not_isLoopAt f.1 x hloop,
        fun f₁ hf₁ f₂ hf₂ hne x ⟨hx₁, hx₂⟩ ↦ ?_⟩, fun x ↦ ?_⟩
    · rcases hf₁ with ⟨e₁, rfl⟩
      rcases hf₂ with ⟨e₂, rfl⟩
      have he12 : e₁ = e₂ := by
        obtain ⟨y₁, hy₁⟩ := hx₁
        obtain ⟨y₂, hy₂⟩ := hx₂
        induction h₁ : e₁.1 using Sym2.ind with | _ a₁ b₁ =>
        induction h₂ : e₂.1 using Sym2.ind with | _ a₂ b₂ =>
        have hl₁ := hpick e₁ a₁ b₁ h₁
        have hl₂ := hpick e₂ a₂ b₂ h₂
        have hadj₁ : M'.Adj a₁ b₁ := by
          have := e₁.2; rwa [h₁, SimpleGraph.Subgraph.mem_edgeSet] at this
        have hadj₂ : M'.Adj a₂ b₂ := by
          have := e₂.2; rwa [h₂, SimpleGraph.Subgraph.mem_edgeSet] at this
        have hmem₁ : x = a₁.1 ∨ x = b₁.1 := Graph.IsLink.left_eq_or_eq hy₁ hl₁
        have hmem₂ : x = a₂.1 ∨ x = b₂.1 := Graph.IsLink.left_eq_or_eq hy₂ hl₂
        have heq_s : e₁.1 = e₂.1 := by
          rcases hmem₁ with hxa₁ | hxb₁ <;> rcases hmem₂ with hxa₂ | hxb₂
          · have ha : a₁ = a₂ := Subtype.ext (hxa₁.symm.trans hxa₂)
            subst ha
            have hb := hM'.1.eq_of_adj_left hadj₁ hadj₂
            rw [h₁, h₂, hb]
          · have ha : a₁ = b₂ := Subtype.ext (hxa₁.symm.trans hxb₂)
            subst ha
            have hb := hM'.1.eq_of_adj_left hadj₁ hadj₂.symm
            rw [h₁, h₂, hb, Sym2.eq_swap]
          · have hb : b₁ = a₂ := Subtype.ext (hxb₁.symm.trans hxa₂)
            subst hb
            have ha := hM'.1.eq_of_adj_left hadj₁.symm hadj₂
            rw [h₁, h₂, ha, Sym2.eq_swap]
          · have hb : b₁ = b₂ := Subtype.ext (hxb₁.symm.trans hxb₂)
            subst hb
            have ha := hM'.1.eq_of_adj_right hadj₁ hadj₂
            rw [h₁, h₂, ha]
        exact Subtype.ext heq_s
      exact hne (congrArg pick he12)
    · obtain ⟨y, hy, -⟩ := hM'.1 (hM'.2 x)
      let e : M'.edgeSet := ⟨s(x, y), by simpa [SimpleGraph.Subgraph.mem_edgeSet] using hy⟩
      exact ⟨pick e, ⟨e, rfl⟩, (hpick e x y rfl).inc_left⟩

/-! ### 2. Odd-Component Counting and Tutte's Theorem on `Graph V β` -/

/-- Canonical embedding `V ↪ V(G)` when `V(G) = Set.univ`. -/
def vertexSetEmb {V β : Type*} (G : Graph V β) (hV : V(G) = Set.univ) : V ↪ V(G) where
  toFun v := ⟨v, hV ▸ Set.mem_univ v⟩
  inj' _ _ h := Subtype.ext_iff.mp h

@[simp, grind =]
theorem vertexSetEmb_apply {V β : Type*} (G : Graph V β) (hV : V(G) = Set.univ) (v : V) :
    (vertexSetEmb G hV v).1 = v := by
  rfl

/-- Number `#odd(G[V \ S])` of odd-cardinality connected components of `G.toSimpleGraph` after
deleting `S : Finset V`, when `V(G) = Set.univ`. -/
noncomputable def oddComponentsCount {V β : Type*} (G : Graph V β) (hV : V(G) = Set.univ)
    (S : Finset V) : ℕ :=
  ((⊤ : G.toSimpleGraph.Subgraph).deleteVerts
    ((S.map (vertexSetEmb G hV) : Finset V(G)) : Set V(G))).coe.oddComponents.ncard

theorem oddComponentsCount_def {V β : Type*} (G : Graph V β) (hV : V(G) = Set.univ)
    (S : Finset V) :
    oddComponentsCount G hV S =
      ((⊤ : G.toSimpleGraph.Subgraph).deleteVerts
        ((S.map (vertexSetEmb G hV) : Finset V(G)) : Set V(G))).coe.oddComponents.ncard := by
  rfl

private def deleteVertsTopInduceComplIso {V : Type*} (G : SimpleGraph V) (u : Set V) :
    ((⊤ : G.Subgraph).deleteVerts u).coe ≃g G.induce uᶜ where
  toFun x := ⟨x.1, x.2.2⟩
  invFun x := ⟨x.1, ⟨Set.mem_univ _, x.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by
    intro x y
    change G.Adj x.1 y.1 ↔ ((⊤ : G.Subgraph).deleteVerts u).Adj x.1 y.1
    rw [SimpleGraph.Subgraph.deleteVerts_adj]
    exact ⟨fun h ↦ ⟨x.2.1, x.2.2, y.2.1, y.2.2, h⟩, fun h ↦ h.2.2.2.2⟩

private lemma oddComponents_ncard_congr {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) :
    G.oddComponents.ncard = H.oddComponents.ncard := by
  have hsupp : ∀ C : G.ConnectedComponent, (φ.connectedComponentEquiv C).supp = φ '' C.supp := by
    intro C
    ext w
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.Iso.connectedComponentEquiv_apply,
      ← SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map,
      ← SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact ⟨fun hw ↦ ⟨φ.symm w, hw, φ.apply_symm_apply w⟩,
      by rintro ⟨v, hv, rfl⟩; simpa using hv⟩
  let e : G.oddComponents ≃ H.oddComponents :=
    { toFun := fun ⟨C, hC⟩ ↦ ⟨φ.connectedComponentEquiv C, by
        change Odd (φ.connectedComponentEquiv C).supp.ncard
        rw [hsupp C, Set.ncard_image_of_injective _ φ.injective]
        exact hC⟩
      invFun := fun ⟨K, hK⟩ ↦ ⟨φ.connectedComponentEquiv.symm K, by
        change Odd (φ.connectedComponentEquiv.symm K).supp.ncard
        have hK' : Odd (φ.connectedComponentEquiv (φ.connectedComponentEquiv.symm K)).supp.ncard :=
          by simpa using hK
        rwa [hsupp, Set.ncard_image_of_injective _ φ.injective] at hK'⟩
      left_inv := fun ⟨C, _⟩ ↦ Subtype.ext (φ.connectedComponentEquiv.left_inv C)
      right_inv := fun ⟨K, _⟩ ↦ Subtype.ext (φ.connectedComponentEquiv.right_inv K) }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e

/-- Graph isomorphisms preserve `oddComponentsCount` along mapped vertex subsets. -/
theorem oddComponentsCount_congr {V₁ V₂ β₁ β₂ : Type*}
    {G₁ : Graph V₁ β₁} {G₂ : Graph V₂ β₂}
    (hV₁ : V(G₁) = Set.univ) (hV₂ : V(G₂) = Set.univ)
    (φ : G₁.toSimpleGraph ≃g G₂.toSimpleGraph) (S : Finset V₁) (T : Finset V₂)
    (hmap : (S.map (vertexSetEmb G₁ hV₁)).map φ.toEquiv.toEmbedding =
      T.map (vertexSetEmb G₂ hV₂)) :
    oddComponentsCount G₁ hV₁ S = oddComponentsCount G₂ hV₂ T := by
  rw [oddComponentsCount_def, oddComponentsCount_def, ← hmap]
  let B₁ : Finset V(G₁) := S.map (vertexSetEmb G₁ hV₁)
  let B₂ : Finset V(G₂) := B₁.map φ.toEquiv.toEmbedding
  let ψ : G₁.toSimpleGraph.induce (B₁ : Set V(G₁))ᶜ ≃g
      G₂.toSimpleGraph.induce (B₂ : Set V(G₂))ᶜ :=
    { toFun := fun x ↦ ⟨φ x.1, fun h ↦ by
        rw [Finset.mem_coe, Finset.mem_map] at h
        obtain ⟨v, hv, hvEq⟩ := h
        exact x.2 (φ.injective hvEq ▸ hv)⟩
      invFun := fun y ↦ ⟨φ.symm y.1, fun hB ↦ y.2 (by
        rw [Finset.mem_coe, Finset.mem_map]
        exact ⟨φ.symm y.1, hB, φ.apply_symm_apply y.1⟩)⟩
      left_inv := fun x ↦ Subtype.ext (φ.left_inv x.1)
      right_inv := fun y ↦ Subtype.ext (φ.right_inv y.1)
      map_rel_iff' := φ.map_rel_iff }
  exact oddComponents_ncard_congr
    (((deleteVertsTopInduceComplIso G₁.toSimpleGraph (B₁ : Set V(G₁))).trans ψ).trans
      (deleteVertsTopInduceComplIso G₂.toSimpleGraph (B₂ : Set V(G₂))).symm)

/-- **Theorem 1 (Tutte's Theorem for loopless finite multigraphs)**: a finite loopless multigraph
`G` with `V(G) = Set.univ` has no perfect matching if and only if there exists a Tutte set
`S : Finset V` with `S.card < oddComponentsCount G hV S`. -/
theorem not_exists_isPerfectMatching_iff_exists_tutteSet {V β : Type*} [Finite V]
    (G : Graph V β) [G.Loopless] (hV : V(G) = Set.univ) :
    ¬ (∃ M : Set E(G), G.IsPerfectMatching M) ↔
      ∃ S : Finset V, S.card < oddComponentsCount G hV S := by
  classical
  cases nonempty_fintype V
  rw [multigraph_exists_isPerfectMatching_iff_toSimpleGraph G, SimpleGraph.tutte]
  push Not
  constructor
  · rintro ⟨T, hT⟩
    let S : Finset V := Finset.univ.filter fun v ↦ vertexSetEmb G hV v ∈ T
    have hmap : ((S.map (vertexSetEmb G hV) : Finset V(G)) : Set V(G)) = T := by
      ext x
      simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ hv,
        fun hx ↦ ⟨x.1, (show vertexSetEmb G hV x.1 = x from Subtype.ext rfl) ▸ hx,
          Subtype.ext rfl⟩⟩
    have hviol : G.toSimpleGraph.IsTutteViolator
        ((S.map (vertexSetEmb G hV) : Finset V(G)) : Set V(G)) := by
      simpa [hmap] using hT
    rw [SimpleGraph.IsTutteViolator, Set.ncard_coe_finset, Finset.card_map] at hviol
    exact ⟨S, hviol⟩
  · rintro ⟨S, hS⟩
    refine ⟨((S.map (vertexSetEmb G hV) : Finset V(G)) : Set V(G)), ?_⟩
    rw [SimpleGraph.IsTutteViolator, Set.ncard_coe_finset, Finset.card_map]
    exact hS

/-- Partition-based computation of `oddComponentsCount` for `G : Graph V β` with `V(G) = Set.univ`:
if `A : Fin m → Finset V` partitions `V \ S` into nonempty induced-connected sets with no `G`-edges
between distinct `A i` and `A j`, then `oddComponentsCount G hV S` is the number of odd `A i`. -/
theorem oddComponentsCount_eq_card_filter_odd_of_components {V β : Type*}
    (G : Graph V β) [G.Loopless] (hV : V(G) = Set.univ)
    {S : Finset V} {m : ℕ} {A : Fin m → Finset V}
    (hdisjS : ∀ i, Disjoint S (A i))
    (hpair : Pairwise (Function.onFun Disjoint A))
    (hcov : ∀ v : V, v ∈ S ∨ ∃ i, v ∈ A i)
    (hconn : ∀ i, (G.toSimpleGraph.induce
      ((A i).map (vertexSetEmb G hV) : Set V(G))).Connected)
    (hno : ∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → ¬ G.Adj u v) :
    oddComponentsCount G hV S = (Finset.univ.filter fun i : Fin m ↦ Odd (A i).card).card := by
  classical
  let emb := vertexSetEmb G hV
  let B' : Finset V(G) := S.map emb
  let A' : Fin m → Finset V(G) := fun i ↦ (A i).map emb
  let K := ((⊤ : G.toSimpleGraph.Subgraph).deleteVerts (B' : Set V(G))).coe
  have h1 : ∀ i, Disjoint B' (A' i) := fun i ↦ by
    rw [Finset.disjoint_left]
    intro x hxB hxA
    obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hxB
    obtain ⟨v, hvA, hvu⟩ := Finset.mem_map.mp hxA
    have heq : v = u := emb.injective hvu
    exact Finset.disjoint_left.mp (hdisjS i) huS (heq ▸ hvA)
  have h2 : Pairwise (Function.onFun Disjoint A') := fun i j hij ↦ by
    change Disjoint (A' i) (A' j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨u, hui, rfl⟩ := Finset.mem_map.mp hxi
    obtain ⟨v, hvj, hvu⟩ := Finset.mem_map.mp hxj
    have heq : v = u := emb.injective hvu
    exact Finset.disjoint_left.mp (hpair hij) hui (heq ▸ hvj)
  have h3 : ∀ x : V(G), x ∈ B' ∨ ∃ i, x ∈ A' i := fun x ↦ by
    rcases hcov x.1 with hx | ⟨i, hx⟩
    · exact Or.inl (Finset.mem_map.mpr ⟨x.1, hx, Subtype.ext rfl⟩)
    · exact Or.inr ⟨i, Finset.mem_map.mpr ⟨x.1, hx, Subtype.ext rfl⟩⟩
  have h5 : ∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃u : V(G)⦄, u ∈ A' i → ∀ ⦃v : V(G)⦄, v ∈ A' j →
      ¬ G.toSimpleGraph.Adj u v := by
    intro i j hij u hu v hv hadj
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    rw [G.toSimpleGraph_adj_iff] at hadj
    exact hno hij hu' hv' hadj
  have hv_notB : ∀ (i : Fin m) {u : V(G)}, u ∈ A' i → u ∉ (B' : Set V(G)) := fun i u hu huB ↦
    Finset.disjoint_left.mp (h1 i) huB hu
  let mkV (i : Fin m) (x : (A' i : Set V(G))) :
      ((⊤ : G.toSimpleGraph.Subgraph).deleteVerts (B' : Set V(G))).verts :=
    ⟨x.1, ⟨Set.mem_univ _, hv_notB i x.2⟩⟩
  have hrep : ∀ i : Fin m, ∃ _ : (A' i : Set V(G)), True := fun i ↦ by
    obtain ⟨x⟩ := (hconn i).nonempty
    exact ⟨x, trivial⟩
  let toComp (i : Fin m) : K.ConnectedComponent :=
    K.connectedComponentMk (mkV i (hrep i).choose)
  have hwalk_stay : ∀ {i : Fin m}
      {a b : ((⊤ : G.toSimpleGraph.Subgraph).deleteVerts (B' : Set V(G))).verts},
      K.Walk a b → a.1 ∈ A' i → b.1 ∈ A' i := by
    intro i a b p
    induction p with
    | nil => exact id
    | @cons a c b hac p ih =>
      intro ha
      have hacG : G.toSimpleGraph.Adj a.1 c.1 :=
        (SimpleGraph.Subgraph.deleteVerts_adj.mp hac).2.2.2.2
      rcases h3 c.1 with hcB | ⟨j, hcj⟩
      · exact (c.2.2 hcB).elim
      · by_cases hij : i = j
        · exact ih (hij ▸ hcj)
        · exact (h5 hij ha hcj hacG).elim
  have hwalk_lift : ∀ {i : Fin m} {x y : (A' i : Set V(G))},
      (G.toSimpleGraph.induce (A' i : Set V(G))).Walk x y →
        K.Reachable (mkV i x) (mkV i y) := by
    intro i x y p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x z y hxz p ih =>
      have hKadj : K.Adj (mkV i x) (mkV i z) :=
        SimpleGraph.Subgraph.deleteVerts_adj.mpr
          ⟨trivial, hv_notB i x.2, trivial, hv_notB i z.2, hxz⟩
      exact hKadj.reachable.trans ih
  have hsupp : ∀ i : Fin m,
      ∀ z : ((⊤ : G.toSimpleGraph.Subgraph).deleteVerts (B' : Set V(G))).verts,
      z ∈ (toComp i).supp ↔ z.1 ∈ A' i := by
    intro i z
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    dsimp only [toComp]
    rw [SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro h
      obtain ⟨p⟩ := h.symm
      exact hwalk_stay p (hrep i).choose.2
    · intro hz
      obtain ⟨p⟩ := (hconn i).preconnected ⟨z.1, hz⟩ (hrep i).choose
      exact hwalk_lift p
  have htoComp_inj : Function.Injective toComp := by
    intro i j hij
    obtain ⟨x⟩ := (hconn i).nonempty
    have hx_j : (mkV i x).1 ∈ A' j := (hsupp j (mkV i x)).mp (hij ▸ (hsupp i (mkV i x)).mpr x.2)
    by_contra hne
    exact Finset.disjoint_left.mp (h2 hne) x.2 hx_j
  have htoComp_surj : Function.Surjective toComp := by
    intro C
    obtain ⟨z, hzC⟩ := C.nonempty_supp
    rcases h3 z.1 with hzB | ⟨i, hzi⟩
    · exact (z.2.2 hzB).elim
    · refine ⟨i, SimpleGraph.ConnectedComponent.supp_injective ?_⟩
      ext w
      have hw1 : w ∈ (toComp i).supp ↔ K.Reachable w z := by
        have hz_i : K.connectedComponentMk z = toComp i :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp ((hsupp i z).mpr hzi)
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hz_i,
          SimpleGraph.ConnectedComponent.eq]
      have hw2 : w ∈ C.supp ↔ K.Reachable w z := by
        have hz_C : K.connectedComponentMk z = C :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hzC
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hz_C,
          SimpleGraph.ConnectedComponent.eq]
      exact hw1.trans hw2.symm
  have hsupp_ncard : ∀ i : Fin m, (toComp i).supp.ncard = (A i).card := by
    intro i
    have himg : Subtype.val '' (toComp i).supp = (A' i : Set V(G)) := by
      ext v
      simp only [Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact (hsupp i z).mp hz
      · intro hv
        exact ⟨⟨v, ⟨Set.mem_univ _, hv_notB i hv⟩⟩, (hsupp i _).mpr hv, rfl⟩
    rw [← Finset.card_map emb (s := A i), ← Set.ncard_coe_finset, ← himg,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  let eqv : Fin m ≃ K.ConnectedComponent := Equiv.ofBijective toComp ⟨htoComp_inj, htoComp_surj⟩
  let oddEqv : {i : Fin m // Odd (A i).card} ≃ K.oddComponents :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨eqv i, by change Odd (toComp i).supp.ncard; rwa [hsupp_ncard i]⟩
      invFun := fun ⟨C, hC⟩ ↦ ⟨eqv.symm C, by
        have hC' : Odd (toComp (eqv.symm C)).supp.ncard := by
          have heq : toComp (eqv.symm C) = C := eqv.apply_symm_apply C
          rw [heq]; exact hC
        rwa [hsupp_ncard] at hC'⟩
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (eqv.left_inv i)
      right_inv := fun ⟨C, _⟩ ↦ Subtype.ext (eqv.right_inv C) }
  rw [oddComponentsCount_def, ← Nat.card_coe_set_eq, ← Nat.card_congr oddEqv,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Component enumeration for `G : Graph V β` after deleting `S : Finset V`. -/
theorem exists_components_deleteVerts {V β : Type*} [Finite V]
    (G : Graph V β) [G.Loopless] (hV : V(G) = Set.univ) (S : Finset V) :
    ∃ (m : ℕ) (A : Fin m → Finset V),
      (∀ i, Disjoint S (A i)) ∧
      Pairwise (Function.onFun Disjoint A) ∧
      (∀ v : V, v ∈ S ∨ ∃ i, v ∈ A i) ∧
      (∀ i, (G.toSimpleGraph.induce
        ((A i).map (vertexSetEmb G hV) : Set V(G))).Connected) ∧
      (∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → ¬ G.Adj u v) := by
  classical
  cases nonempty_fintype V
  let emb := vertexSetEmb G hV
  let B' : Finset V(G) := S.map emb
  let K := ((⊤ : G.toSimpleGraph.Subgraph).deleteVerts (B' : Set V(G))).coe
  let KV := ((⊤ : G.toSimpleGraph.Subgraph).deleteVerts (B' : Set V(G))).verts
  let compFinset (C : K.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v : V ↦
      ∃ hv : emb v ∉ (B' : Set V(G)), K.connectedComponentMk ⟨emb v, ⟨Set.mem_univ _, hv⟩⟩ = C
  have hmem_cf : ∀ (C : K.ConnectedComponent) (v : V),
      v ∈ compFinset C ↔ ∃ hv : emb v ∉ (B' : Set V(G)),
        K.connectedComponentMk ⟨emb v, ⟨Set.mem_univ _, hv⟩⟩ = C := by
    intro C v
    simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  let m := Fintype.card K.ConnectedComponent
  let e0 : Fin m ≃ K.ConnectedComponent := (Fintype.equivFin K.ConnectedComponent).symm
  let A : Fin m → Finset V := fun i ↦ compFinset (e0 i)
  refine ⟨m, A, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Finset.disjoint_left.mpr fun v hvS hvA ↦ ?_
    obtain ⟨hvNotB, _⟩ := (hmem_cf (e0 i) v).mp hvA
    exact hvNotB (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨v, hvS, rfl⟩))
  · intro i j hij
    refine Finset.disjoint_left.mpr fun v hvi hvj ↦ hij ?_
    obtain ⟨_, hc1⟩ := (hmem_cf (e0 i) v).mp hvi
    obtain ⟨_, hc2⟩ := (hmem_cf (e0 j) v).mp hvj
    exact e0.injective (hc1.symm.trans hc2)
  · intro v
    by_cases hvS : v ∈ S
    · exact Or.inl hvS
    · refine Or.inr ?_
      have hvNotB : emb v ∉ (B' : Set V(G)) := by
        simp only [Finset.mem_coe, Finset.mem_map, B']
        rintro ⟨w, hwS, hwv⟩
        exact hvS (emb.injective hwv ▸ hwS)
      obtain ⟨i, hi⟩ := e0.surjective (K.connectedComponentMk ⟨emb v, ⟨Set.mem_univ _, hvNotB⟩⟩)
      exact ⟨i, (hmem_cf (e0 i) v).mpr ⟨hvNotB, hi.symm⟩⟩
  · intro i
    obtain ⟨z, hz⟩ := (e0 i).nonempty_supp
    have hzNotB : emb z.1.1 ∉ (B' : Set V(G)) := z.2.2
    have hzeq : (⟨emb z.1.1, ⟨Set.mem_univ _, hzNotB⟩⟩ : KV) = z :=
      Subtype.ext (Subtype.ext rfl)
    have hzC : K.connectedComponentMk ⟨emb z.1.1, ⟨Set.mem_univ _, hzNotB⟩⟩ = e0 i := by
      rw [hzeq]
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hz
    have hzA : z.1.1 ∈ A i := (hmem_cf (e0 i) z.1.1).mpr ⟨hzNotB, hzC⟩
    have hne : ((A i).map emb : Set V(G)).Nonempty :=
      ⟨emb z.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨z.1.1, hzA, rfl⟩)⟩
    let _ : Nonempty ((A i).map emb : Set V(G)) := hne.to_subtype
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    have hx_mem : x.1.1 ∈ A i := by
      have hx := x.2
      simp only [Finset.mem_coe, Finset.mem_map] at hx
      obtain ⟨w, hw, hwx⟩ := hx
      exact (congrArg Subtype.val hwx) ▸ hw
    have hy_mem : y.1.1 ∈ A i := by
      have hy := y.2
      simp only [Finset.mem_coe, Finset.mem_map] at hy
      obtain ⟨w, hw, hwy⟩ := hy
      exact (congrArg Subtype.val hwy) ▸ hw
    obtain ⟨hxNotB, hxC⟩ := (hmem_cf (e0 i) x.1.1).mp hx_mem
    obtain ⟨hyNotB, hyC⟩ := (hmem_cf (e0 i) y.1.1).mp hy_mem
    have hKreach : K.Reachable
        ⟨emb x.1.1, ⟨Set.mem_univ _, hxNotB⟩⟩ ⟨emb y.1.1, ⟨Set.mem_univ _, hyNotB⟩⟩ :=
      SimpleGraph.ConnectedComponent.eq.mp (hxC.trans hyC.symm)
    obtain ⟨p⟩ := hKreach
    have hwalk : ∀ {a b : KV}, K.Walk a b →
        (ha : a.1 ∈ ((A i).map emb : Set V(G))) →
        (hb : b.1 ∈ ((A i).map emb : Set V(G))) →
        (G.toSimpleGraph.induce ((A i).map emb : Set V(G))).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro ha _; exact SimpleGraph.Reachable.refl _
      | @cons a c b hac q ih =>
        intro ha hb
        have haA : a.1.1 ∈ A i := by
          have := ha; simp only [Finset.mem_coe, Finset.mem_map] at this
          obtain ⟨w, hw, hwa⟩ := this; exact (congrArg Subtype.val hwa) ▸ hw
        obtain ⟨haNotB, haC⟩ := (hmem_cf (e0 i) a.1.1).mp haA
        have haeq : (⟨emb a.1.1, ⟨Set.mem_univ _, haNotB⟩⟩ : KV) = a :=
          Subtype.ext (Subtype.ext rfl)
        have haC' : K.connectedComponentMk a = e0 i := haeq ▸ haC
        have hcC : K.connectedComponentMk c = e0 i :=
          (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hac)).symm.trans haC'
        have hcNotB : emb c.1.1 ∉ (B' : Set V(G)) := c.2.2
        have hceq : (⟨emb c.1.1, ⟨Set.mem_univ _, hcNotB⟩⟩ : KV) = c :=
          Subtype.ext (Subtype.ext rfl)
        have hcA : c.1.1 ∈ A i := (hmem_cf (e0 i) c.1.1).mpr
          ⟨hcNotB, by rw [hceq]; exact hcC⟩
        have hcMem : c.1 ∈ ((A i).map emb : Set V(G)) :=
          Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨c.1.1, hcA, Subtype.ext rfl⟩)
        have hacG : (G.toSimpleGraph.induce ((A i).map emb : Set V(G))).Adj
            ⟨a.1, ha⟩ ⟨c.1, hcMem⟩ :=
          (SimpleGraph.Subgraph.deleteVerts_adj.mp hac).2.2.2.2
        exact hacG.reachable.trans (ih hcMem hb)
    have hx2 : (⟨emb x.1.1, ⟨Set.mem_univ _, hxNotB⟩⟩ : KV).1 ∈ ((A i).map emb : Set V(G)) := by
      rw [show (⟨emb x.1.1, ⟨Set.mem_univ _, hxNotB⟩⟩ : KV).1 = x.1 from Subtype.ext rfl]
      exact x.2
    have hy2 : (⟨emb y.1.1, ⟨Set.mem_univ _, hyNotB⟩⟩ : KV).1 ∈ ((A i).map emb : Set V(G)) := by
      rw [show (⟨emb y.1.1, ⟨Set.mem_univ _, hyNotB⟩⟩ : KV).1 = y.1 from Subtype.ext rfl]
      exact y.2
    exact hwalk p hx2 hy2
  · intro i j hij u hu v hv hadj
    obtain ⟨huNotB, huC⟩ := (hmem_cf (e0 i) u).mp hu
    obtain ⟨hvNotB, hvC⟩ := (hmem_cf (e0 j) v).mp hv
    have huvS : G.toSimpleGraph.Adj (emb u) (emb v) :=
      (G.toSimpleGraph_adj_iff (emb u) (emb v)).mpr hadj
    have hKadj : K.Adj ⟨emb u, ⟨Set.mem_univ _, huNotB⟩⟩ ⟨emb v, ⟨Set.mem_univ _, hvNotB⟩⟩ :=
      SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨trivial, huNotB, trivial, hvNotB, huvS⟩
    exact hij (e0.injective
      (huC.symm.trans ((SimpleGraph.ConnectedComponent.sound hKadj.reachable).trans hvC)))

/-! ### 3. Section 5.2 Example: Complete Bipartite Graph $K_{m, m+2}$ -/

/-- The uncolored complete bipartite graph $K_{m, m+2}$ (modeling $K_{n-2, n}$ for $n = m + 2$)
on `Fin m ⊕ Fin (m + 2)` with `Sym2` edges between the two parts. -/
def kSubTwoBipartiteGraph (m : ℕ) : Graph (Fin m ⊕ Fin (m + 2)) (Sym2 (Fin m ⊕ Fin (m + 2))) :=
  Graph.ofSimpleGraph (completeBipartiteGraph (Fin m) (Fin (m + 2)))

theorem kSubTwoBipartiteGraph_vertexSet (m : ℕ) :
    V(kSubTwoBipartiteGraph m) = Set.univ := by
  rfl

lemma kSubTwoBipartiteGraph_loopless (m : ℕ) : (kSubTwoBipartiteGraph m).Loopless where
  not_isLoopAt _ x hl := by
    have hadj : (kSubTwoBipartiteGraph m).Adj x x := hl.adj
    rw [kSubTwoBipartiteGraph, Graph.ofSimpleGraph_adj_iff] at hadj
    exact (completeBipartiteGraph (Fin m) (Fin (m + 2))).loopless.irrefl x hadj

/-- Deleting the `m`-vertex left part `V₁` from $K_{m, m+2}$ leaves `m + 2` isolated vertices,
giving `m + 2 > m` odd connected components; hence $K_{m, m+2}$ has no perfect matching. -/
theorem kSubTwoBipartiteGraph_tutteSet_and_no_pm (m : ℕ) :
    let G := kSubTwoBipartiteGraph m
    let _ := kSubTwoBipartiteGraph_loopless m
    let S : Finset (Fin m ⊕ Fin (m + 2)) := Finset.univ.image Sum.inl
    (S.card = m ∧ oddComponentsCount G (kSubTwoBipartiteGraph_vertexSet m) S = m + 2) ∧
    ¬ ∃ M : Set E(G), G.IsPerfectMatching M := by
  classical
  let G := kSubTwoBipartiteGraph m
  let _ : G.Loopless := kSubTwoBipartiteGraph_loopless m
  let S : Finset (Fin m ⊕ Fin (m + 2)) := Finset.univ.image Sum.inl
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  let A : Fin (m + 2) → Finset (Fin m ⊕ Fin (m + 2)) := fun i ↦ {Sum.inr i}
  have hodd : oddComponentsCount G (kSubTwoBipartiteGraph_vertexSet m) S = m + 2 := by
    have hcomp := oddComponentsCount_eq_card_filter_odd_of_components G
      (kSubTwoBipartiteGraph_vertexSet m) (S := S) (A := A)
      (fun i ↦ by simp [S, A])
      (fun i j hij ↦ by simp [A, hij])
      (fun v ↦ by
        rcases v with u | w
        · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ u))
        · exact Or.inr ⟨w, Finset.mem_singleton_self _⟩)
      (fun i ↦ by
        let _ : Nonempty ((A i).map (vertexSetEmb G (kSubTwoBipartiteGraph_vertexSet m)) :
            Set V(G)) :=
          ⟨⟨vertexSetEmb G (kSubTwoBipartiteGraph_vertexSet m) (Sum.inr i), by simp [A]⟩⟩
        refine SimpleGraph.Connected.mk (fun x y ↦ ?_)
        have hx : x.1.1 = Sum.inr i := by
          have := x.2
          simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, A, Finset.mem_singleton] at this
          obtain ⟨w, rfl, hwx⟩ := this
          exact (congrArg Subtype.val hwx).symm
        have hy : y.1.1 = Sum.inr i := by
          have := y.2
          simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, A, Finset.mem_singleton] at this
          obtain ⟨w, rfl, hwy⟩ := this
          exact (congrArg Subtype.val hwy).symm
        have hxy : x = y := Subtype.ext (Subtype.ext (hx.trans hy.symm))
        subst hxy
        exact SimpleGraph.Reachable.refl _)
      (fun i j hij u hu v hv hadj ↦ by
        simp only [A, Finset.mem_singleton] at hu hv
        subst hu; subst hv
        have hne : (kSubTwoBipartiteGraph m).Adj (Sum.inr i) (Sum.inr j) := hadj
        rw [kSubTwoBipartiteGraph, Graph.ofSimpleGraph_adj_iff] at hne
        simp [completeBipartiteGraph] at hne)
    rw [hcomp]
    have hfilt : (Finset.univ.filter fun i : Fin (m + 2) ↦ Odd (A i).card) = Finset.univ := by
      ext i; simp [A]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨hScard, hodd⟩, ?_⟩
  rw [not_exists_isPerfectMatching_iff_exists_tutteSet G (kSubTwoBipartiteGraph_vertexSet m)]
  exact ⟨S, by omega⟩

/-- The `m`-vertex left part `V₁` is the unique Tutte set of $K_{m, m+2}$ (`mainPaper.tex:347`). -/
theorem kSubTwoBipartiteGraph_unique_tutteSet (m : ℕ)
    (S : Finset (Fin m ⊕ Fin (m + 2))) :
    let G := kSubTwoBipartiteGraph m
    S.card < oddComponentsCount G (kSubTwoBipartiteGraph_vertexSet m) S ↔
      S = Finset.univ.image Sum.inl := by
  classical
  let G := kSubTwoBipartiteGraph m
  let hV := kSubTwoBipartiteGraph_vertexSet m
  let _ : G.Loopless := kSubTwoBipartiteGraph_loopless m
  constructor
  · intro hS
    have hS' : S.card < oddComponentsCount G hV S := hS
    let L : Finset (Fin m) := Finset.univ.filter fun i ↦ Sum.inl i ∉ S
    let R : Finset (Fin (m + 2)) := Finset.univ.filter fun j ↦ Sum.inr j ∉ S
    have hScard_eq : S.card + (L.card + R.card) = m + (m + 2) := by
      let Scomp : Finset (Fin m ⊕ Fin (m + 2)) :=
        L.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ R.map ⟨Sum.inr, Sum.inr_injective⟩
      have hdisjLR : Disjoint (L.map ⟨Sum.inl, Sum.inl_injective⟩)
          (R.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]; intro x hxL hxR
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hxL hxR
        obtain ⟨_, _, rfl⟩ := hxL
        obtain ⟨_, _, h⟩ := hxR
        cases h
      have hScomp_card : Scomp.card = L.card + R.card := by
        rw [Finset.card_union_of_disjoint hdisjLR, Finset.card_map, Finset.card_map]
      have hun : S ∪ Scomp = Finset.univ := by
        ext v; rcases v with i | j <;> simp [Scomp, L, R, em]
      have hdisjSS : Disjoint S Scomp := by
        rw [Finset.disjoint_left]; intro v hvS hvC
        rcases v with i | j <;>
          simp only [Scomp, L, R, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hvC
        · rcases hvC with ⟨_, hi, h⟩ | ⟨_, _, h⟩
          · exact hi ((Sum.inl.inj h) ▸ hvS)
          · cases h
        · rcases hvC with ⟨_, _, h⟩ | ⟨_, hj, h⟩
          · cases h
          · exact hj ((Sum.inr.inj h) ▸ hvS)
      have hcard := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hdisjSS, hScomp_card, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin] at hcard
      exact hcard
    by_cases hL : L = ∅
    · have hL0 : L.card = 0 := by rw [hL, Finset.card_empty]
      let eR : Fin R.card ≃ R := (Finset.equivFin R).symm
      let A : Fin R.card → Finset (Fin m ⊕ Fin (m + 2)) := fun idx ↦ {Sum.inr (eR idx).1}
      have hodd : oddComponentsCount G hV S = R.card := by
        have hcomp := oddComponentsCount_eq_card_filter_odd_of_components G hV (S := S) (A := A)
          (fun idx ↦ by
            rw [Finset.disjoint_singleton_right]
            exact (Finset.mem_filter.mp (eR idx).2).2)
          (fun idx₁ idx₂ hne ↦ by
            dsimp [Function.onFun]
            rw [Finset.disjoint_singleton]
            intro h
            exact hne (eR.injective (Subtype.ext (Sum.inr.inj h))))
          (fun v ↦ by
            by_cases hv : v ∈ S
            · exact Or.inl hv
            · rcases v with i | j
              · have hi : i ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
                rw [hL] at hi; exact (Finset.notMem_empty _ hi).elim
              · have hj : j ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
                exact Or.inr ⟨Finset.equivFin R ⟨j, hj⟩, by
                  simp [A, eR]⟩)
          (fun idx ↦ by
            let _ : Nonempty ((A idx).map (vertexSetEmb G hV) : Set V(G)) :=
              ⟨⟨vertexSetEmb G hV (Sum.inr (eR idx).1), by simp [A]⟩⟩
            refine SimpleGraph.Connected.mk fun x y ↦ ?_
            have hx : x.1.1 = Sum.inr (eR idx).1 := by
              have := x.2
              simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, A,
                Finset.mem_singleton] at this
              obtain ⟨_, rfl, hw⟩ := this; exact (congrArg Subtype.val hw).symm
            have hy : y.1.1 = Sum.inr (eR idx).1 := by
              have := y.2
              simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, A,
                Finset.mem_singleton] at this
              obtain ⟨_, rfl, hw⟩ := this; exact (congrArg Subtype.val hw).symm
            have hxy : x = y := Subtype.ext (Subtype.ext (hx.trans hy.symm))
            subst hxy; exact SimpleGraph.Reachable.refl _)
          (fun idx₁ idx₂ _ u hu v hv hadj ↦ by
            simp only [A, Finset.mem_singleton] at hu hv
            subst hu; subst hv
            have hne :
                (kSubTwoBipartiteGraph m).Adj (Sum.inr (eR idx₁).1) (Sum.inr (eR idx₂).1) :=
              hadj
            rw [kSubTwoBipartiteGraph, Graph.ofSimpleGraph_adj_iff] at hne
            simp [completeBipartiteGraph] at hne)
        rw [hcomp]
        have hfilt : (Finset.univ.filter fun idx : Fin R.card ↦ Odd (A idx).card) =
            Finset.univ := by
          ext idx; simp [A]
        rw [hfilt, Finset.card_univ, Fintype.card_fin]
      have hR_le : R.card ≤ m + 2 :=
        (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
      rw [hodd] at hS'
      have hR_eq : R.card = m + 2 := by omega
      have hR_univ : R = Finset.univ :=
        Finset.eq_univ_of_card R (by rw [hR_eq, Fintype.card_fin])
      ext v
      rcases v with i | j
      · have hiL : i ∉ L := by rw [hL]; exact Finset.notMem_empty i
        have hiS : Sum.inl i ∈ S := by
          by_contra hnot
          exact hiL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        simp [hiS]
      · have hjR : j ∈ R := by rw [hR_univ]; exact Finset.mem_univ j
        have hjS : Sum.inr j ∉ S := (Finset.mem_filter.mp hjR).2
        simp [hjS]
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hL
      have hi₀S : Sum.inl i₀ ∉ S := (Finset.mem_filter.mp hi₀).2
      by_cases hR : R = ∅
      · have hR0 : R.card = 0 := by rw [hR, Finset.card_empty]
        have hL_le : L.card ≤ m :=
          (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
        let eL : Fin L.card ≃ L := (Finset.equivFin L).symm
        let A : Fin L.card → Finset (Fin m ⊕ Fin (m + 2)) := fun idx ↦ {Sum.inl (eL idx).1}
        have hodd : oddComponentsCount G hV S = L.card := by
          have hcomp := oddComponentsCount_eq_card_filter_odd_of_components G hV (S := S) (A := A)
            (fun idx ↦ by
              rw [Finset.disjoint_singleton_right]
              exact (Finset.mem_filter.mp (eL idx).2).2)
            (fun idx₁ idx₂ hne ↦ by
              dsimp [Function.onFun]
              rw [Finset.disjoint_singleton]
              intro h; exact hne (eL.injective (Subtype.ext (Sum.inl.inj h))))
            (fun v ↦ by
              by_cases hv : v ∈ S
              · exact Or.inl hv
              · rcases v with i | j
                · have hi : i ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
                  exact Or.inr ⟨Finset.equivFin L ⟨i, hi⟩, by simp [A, eL]⟩
                · have hj : j ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
                  rw [hR] at hj; exact (Finset.notMem_empty _ hj).elim)
            (fun idx ↦ by
              let _ : Nonempty ((A idx).map (vertexSetEmb G hV) : Set V(G)) :=
                ⟨⟨vertexSetEmb G hV (Sum.inl (eL idx).1), by simp [A]⟩⟩
              refine SimpleGraph.Connected.mk fun x y ↦ ?_
              have hx : x.1.1 = Sum.inl (eL idx).1 := by
                have := x.2
                simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, A,
                  Finset.mem_singleton] at this
                obtain ⟨_, rfl, hw⟩ := this; exact (congrArg Subtype.val hw).symm
              have hy : y.1.1 = Sum.inl (eL idx).1 := by
                have := y.2
                simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, A,
                  Finset.mem_singleton] at this
                obtain ⟨_, rfl, hw⟩ := this; exact (congrArg Subtype.val hw).symm
              have hxy : x = y := Subtype.ext (Subtype.ext (hx.trans hy.symm))
              subst hxy; exact SimpleGraph.Reachable.refl _)
            (fun idx₁ idx₂ _ u hu v hv hadj ↦ by
              simp only [A, Finset.mem_singleton] at hu hv
              subst hu; subst hv
              have hne :
                  (kSubTwoBipartiteGraph m).Adj (Sum.inl (eL idx₁).1) (Sum.inl (eL idx₂).1) :=
                hadj
              rw [kSubTwoBipartiteGraph, Graph.ofSimpleGraph_adj_iff] at hne
              simp [completeBipartiteGraph] at hne)
          rw [hcomp]
          have hfilt : (Finset.univ.filter fun idx : Fin L.card ↦ Odd (A idx).card) =
              Finset.univ := by
            ext idx; simp [A]
          rw [hfilt, Finset.card_univ, Fintype.card_fin]
        rw [hodd] at hS'
        omega
      · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hR
        have hj₀S : Sum.inr j₀ ∉ S := (Finset.mem_filter.mp hj₀).2
        let W : Finset (Fin m ⊕ Fin (m + 2)) := Finset.univ \ S
        let A : Fin 1 → Finset (Fin m ⊕ Fin (m + 2)) := fun _ ↦ W
        have hconnW : (G.toSimpleGraph.induce
            ((A 0).map (vertexSetEmb G hV) : Set V(G))).Connected := by
          let embW := vertexSetEmb G hV
          let v₀ : ((A 0).map embW : Set V(G)) :=
            ⟨embW (Sum.inl i₀), Finset.mem_coe.mpr (Finset.mem_map.mpr
              ⟨Sum.inl i₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₀S⟩, rfl⟩)⟩
          let w₀ : ((A 0).map embW : Set V(G)) :=
            ⟨embW (Sum.inr j₀), Finset.mem_coe.mpr (Finset.mem_map.mpr
              ⟨Sum.inr j₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj₀S⟩, rfl⟩)⟩
          have hadj_vw : ∀ (a : Fin m) (b : Fin (m + 2))
              (ha : embW (Sum.inl a) ∈ ((A 0).map embW : Set V(G)))
              (hb : embW (Sum.inr b) ∈ ((A 0).map embW : Set V(G))),
              (G.toSimpleGraph.induce ((A 0).map embW : Set V(G))).Adj
                ⟨embW (Sum.inl a), ha⟩ ⟨embW (Sum.inr b), hb⟩ := fun a b _ _ ↦ by
            rw [SimpleGraph.induce_adj, G.toSimpleGraph_adj_iff]
            change (kSubTwoBipartiteGraph m).Adj (Sum.inl a) (Sum.inr b)
            rw [kSubTwoBipartiteGraph, Graph.ofSimpleGraph_adj_iff]
            simp [completeBipartiteGraph]
          let _ : Nonempty ((A 0).map embW : Set V(G)) := ⟨v₀⟩
          refine SimpleGraph.Connected.mk fun x y ↦ ?_
          have hreach_v0 : ∀ z : ((A 0).map embW : Set V(G)),
              (G.toSimpleGraph.induce ((A 0).map embW : Set V(G))).Reachable z v₀ := by
            intro z
            have hzW : z.1.1 ∈ W := by
              have := z.2
              simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, A] at this
              obtain ⟨w, hw, hwz⟩ := this
              exact (congrArg Subtype.val hwz) ▸ hw
            rcases hzw : z.1.1 with a | b
            · have hz_eq : z = ⟨embW (Sum.inl a), hzw ▸ z.2⟩ :=
                Subtype.ext (Subtype.ext hzw)
              rw [hz_eq]
              have h1 := hadj_vw a j₀ (hzw ▸ z.2) w₀.2
              have h2 := hadj_vw i₀ j₀ v₀.2 w₀.2
              exact h1.reachable.trans h2.symm.reachable
            · have hz_eq : z = ⟨embW (Sum.inr b), hzw ▸ z.2⟩ :=
                Subtype.ext (Subtype.ext hzw)
              rw [hz_eq]
              exact (hadj_vw i₀ b v₀.2 (hzw ▸ z.2)).symm.reachable
          exact (hreach_v0 x).trans (hreach_v0 y).symm
        have hodd : oddComponentsCount G hV S =
            (Finset.univ.filter fun i : Fin 1 ↦ Odd (A i).card).card := by
          refine oddComponentsCount_eq_card_filter_odd_of_components G hV (S := S) (A := A)
            (fun _ ↦ by simp [A, W, Finset.disjoint_sdiff])
            (fun i j hij ↦ (hij (Fin.ext (by omega))).elim)
            (fun v ↦ if hv : v ∈ S then Or.inl hv else Or.inr ⟨0, by simp [A, W, hv]⟩)
            (fun i ↦ by fin_cases i; exact hconnW)
            (fun i j hij ↦ (hij (Fin.ext (by omega))).elim)
        rw [hodd] at hS'
        by_cases hS0 : S = ∅
        · have hWcard : (A 0).card = 2 * (m + 1) := by
            simp only [A, W, hS0, Finset.sdiff_empty, Finset.card_univ, Fintype.card_sum,
              Fintype.card_fin]
            omega
          have hne_odd : ¬ Odd (A 0).card := by
            rw [hWcard]
            exact Nat.not_odd_iff_even.mpr ⟨m + 1, by omega⟩
          have hemp : (Finset.univ.filter fun i : Fin 1 ↦ Odd (A i).card) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro i hi
            fin_cases i
            exact hne_odd (Finset.mem_filter.mp hi).2
          rw [hemp, Finset.card_empty] at hS'
          omega
        · have hSpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
          have hle1 : (Finset.univ.filter fun i : Fin 1 ↦ Odd (A i).card).card ≤ 1 :=
            (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
          omega
  · rintro rfl
    have h1 := (kSubTwoBipartiteGraph_tutteSet_and_no_pm m).1
    omega

end Papers.arxiv_2301_09833
