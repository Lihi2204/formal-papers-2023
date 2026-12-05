module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Khosh-Ahang Ghasr, "Vertex
   decomposability, shellability and Cohen-Macaulayness of graphs upon graph operations",
   arXiv:2306.07354, https://arxiv.org/abs/2306.07354. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07354.UnionJoinCorona

import PaperLib.Combinatorics.SimpleGraph.SpacingCoarsening
import Mathlib.Order.PiLex

/-!
# Rooted Product and Corona of Graphs

This module formalizes Sections 2.3 and 2.4 of Fahimeh Khosh-Ahang Ghasr's *"Vertex
decomposability, shellability and Cohen-Macaulayness of graphs upon graph operations"*
(`arXiv:2306.07354v1`), proved under standard Lean axioms.

1. **Rooted product (`rootedProd G H root`)**:
   We establish the sharp forward and backward criteria
   `isVertexDecomposable_rootedProd_of_forall`, `isVertexDecomposable_of_rootedProd`, and
   `isShellableGraph_of_rootedProd`, together with explicit finite nonempty simple-graph
   counterexamples (`houseGraph`, `exists_counterexample_rootedProd_part1`,
   `exists_counterexample_rootedProd_part2`) witnessing the boundary hypotheses omitted when
   quoting `\cite[Proposition 2.3 and Remark 2.4]{Mousi}`.
2. **Corona (`familyCorona G H` and `G.corona H₀`)**:
   Combining `familyCoronaIsoRootedProd` with the repaired rooted-product and join theorems proves
   `isVertexDecomposable_familyCorona_iff` and the forward implication of
   `isShellableGraph_familyCorona_iff`. An explicit lexicographic shelling order on valid fiber
   tuples proves the reverse implication of `isShellableGraph_familyCorona_iff`, from which
   `isCohenMacaulayGraph_familyCorona_iff` (`familyCorona G H` is Cohen–Macaulay iff `∀ x, H x = ⊤`)
   and the constant-fiber specializations `isVertexDecomposable_corona_iff`,
   `isShellableGraph_corona_iff`, and `isCohenMacaulayGraph_corona_iff` follow.

## Main declarations

- `Papers.arxiv_2306_07354.isVertexDecomposable_rootedProd_of_forall`,
  `Papers.arxiv_2306_07354.isVertexDecomposable_of_rootedProd`,
  `Papers.arxiv_2306_07354.isShellableGraph_of_rootedProd`,
  `Papers.arxiv_2306_07354.houseGraph`,
  `Papers.arxiv_2306_07354.exists_counterexample_rootedProd_part1`,
  `Papers.arxiv_2306_07354.exists_counterexample_rootedProd_part2`.
- `Papers.arxiv_2306_07354.isVertexDecomposable_familyCorona_iff`,
  `Papers.arxiv_2306_07354.isShellableGraph_familyCorona_iff`,
  `Papers.arxiv_2306_07354.isCohenMacaulayGraph_familyCorona_iff`,
  `Papers.arxiv_2306_07354.isVertexDecomposable_corona_iff`,
  `Papers.arxiv_2306_07354.isShellableGraph_corona_iff`,
  `Papers.arxiv_2306_07354.isCohenMacaulayGraph_corona_iff`.

## Source correspondence

- Section 2.3, `\label{rooted}`: `isVertexDecomposable_rootedProd_of_forall`,
  `isVertexDecomposable_of_rootedProd`, `isShellableGraph_of_rootedProd`, `houseGraph`,
  `exists_counterexample_rootedProd_part1`, `exists_counterexample_rootedProd_part2`.
- Section 2.4, `\label{theorem2.4}` and `\label{cor2.7}`: `isVertexDecomposable_familyCorona_iff`,
  `isShellableGraph_familyCorona_iff`, `isCohenMacaulayGraph_familyCorona_iff`,
  `isVertexDecomposable_corona_iff`, `isShellableGraph_corona_iff`,
  `isCohenMacaulayGraph_corona_iff`.

## Formalization Notes

In Section 2.3 (`\label{rooted}`, `arXiv:2306.07354v1`, lines 184–190), the paper quotes
`\cite[Proposition 2.3 and Remark 2.4]{Mousi}` (Mousivand, Seyed Fakhari, and Yassemi, *Comm.
Algebra* 43 (2015), 5104–5112) under the definitions and standing conventions of Sections 1–2:

1. **Part 1 (`\label{rooted}`, item 1)**: Section 1 (`main.tex` lines 88–93) defines a *shedding
   vertex* $x$ of $H_x$ solely by Woodroofe's independence-extension condition (no independent set
   of $H_x \setminus N_{H_x}[x]$ is maximal in $H_x \setminus x$), without requiring
   $H_x \setminus x$ itself to be vertex decomposable. Under this definition, the 5-vertex house
   graph $H_0$ (`houseGraph`: the 4-cycle $0\text{-}1\text{-}2\text{-}3\text{-}0$ with apex $4$
   adjacent to $0$ and $1$) is vertex decomposable and its apex $4$ is a shedding vertex of $H_0$,
   yet $H_0 \setminus 4 \cong C_4$ is not vertex decomposable; taking $G = K_2$ and $H_1 = K_2$
   gives a rooted product whose link at the root of $H_1$ is isomorphic to $C_4$, so
   $G(\mathcal{H})$ is neither shellable nor vertex decomposable
   (`exists_counterexample_rootedProd_part1`). Adding the deletion hypothesis
   `∀ x, IsVertexDecomposable ((H x).induce ({root x}ᶜ))` (implicit in `\cite{Mousi}`'s recursive
   shedding convention) yields the valid statement `isVertexDecomposable_rootedProd_of_forall`.
2. **Part 2 (`\label{rooted}`, item 2)**: Under the standing assumption that all graphs are finite,
   nonempty, and simple (`main.tex` line 103), a rooted factor $H_z$ may be $K_1$ (or more
   generally have an isolated root). Taking $G = K_2$, $H_0 = C_4$, and $H_1 = K_1$ attaches a
   single pendant edge to one vertex of $C_4$; the resulting 5-vertex rooted product is vertex
   decomposable and shellable, whereas $H_0 = C_4$ is neither shellable nor vertex decomposable
   (`exists_counterexample_rootedProd_part2`). Requiring that the root of $H_z$ is non-isolated in
   $H_z$ for every neighbor $z \in N_G(x)$ yields the sharp statements
   `isVertexDecomposable_of_rootedProd` and `isShellableGraph_of_rootedProd`. Note that in Section
   2.4 (`familyCorona`), each factor $K_1 + H_x$ with nonempty $H_x$ has non-isolated $K_1$ root
   and deletion $(K_1 + H_x) \setminus \mathrm{root} \cong H_x$, so `\label{theorem2.4}` holds
   without modification.
-/

public section

namespace Papers.arxiv_2306_07354

/-! ### 3. Rooted Product (`rootedProd G H root`) and Section 2.3 Counterexamples -/

section RootedProduct

universe u v

private lemma exists_maximal_isIndepSet_superset {α : Type*} {G : SimpleGraph α} {S : Set α}
    (hS : G.IsIndepSet S) : ∃ M : Set α, S ⊆ M ∧ Maximal G.IsIndepSet M := by
  refine zorn_subset_nonempty {A | G.IsIndepSet A} (fun c hc hchain _ ↦ ?_) S hS
  refine ⟨⋃₀ c, fun a ha b hb hab hadj ↦ ?_, fun A hAc ↦ Set.subset_sUnion_of_mem hAc⟩
  obtain ⟨A, hAc, haA⟩ := Set.mem_sUnion.mp ha; obtain ⟨B, hBc, hbB⟩ := Set.mem_sUnion.mp hb
  exact (hchain.total hAc hBc).elim (fun h ↦ hc hBc (h haA) hbB hab hadj)
    (fun h ↦ hc hAc haA (h hbB) hab hadj)

private lemma nonempty_of_maximal_isIndepSet {α : Type*} [Nonempty α] {K : SimpleGraph α}
    {M : Set α} (hM : Maximal K.IsIndepSet M) : M.Nonempty := by
  obtain ⟨v₀⟩ := ‹Nonempty α›; by_cases hv₀ : v₀ ∈ M; · exact ⟨v₀, hv₀⟩
  obtain ⟨u, hu, -⟩ := (SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj.mp hM).2 v₀ hv₀
  exact ⟨u, hu⟩

private lemma eq_singleton_of_maximal_isIndepSet_top {α : Type*} [Nonempty α] {M : Set α}
    (hM : Maximal (⊤ : SimpleGraph α).IsIndepSet M) : ∃ v : α, M = {v} := by
  obtain ⟨v, hv⟩ := nonempty_of_maximal_isIndepSet hM
  refine ⟨v, Set.Subset.antisymm (fun u hu ↦ ?_) (Set.singleton_subset_iff.mpr hv)⟩
  by_contra huv; exact hM.prop hu hv huv ((SimpleGraph.top_adj u v).mpr huv)

private lemma natCard_compl_singleton_lt {α : Type*} [Finite α] (x : α) :
    Nat.card ↥({x}ᶜ : Set α) < Nat.card α := by
  let _ := Fintype.ofFinite α; let _ : DecidableEq α := Classical.decEq α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_compl_set]
  have h1 : Fintype.card ↥({x} : Set α) = 1 := by simp
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩; omega

private lemma natCard_compl_closedNeighborSet_lt {α : Type*} [Finite α] (K : SimpleGraph α)
    (x : α) : Nat.card ↥(K.closedNeighborSet x)ᶜ < Nat.card α := by
  let _ := Fintype.ofFinite α; let _ := Classical.decPred (· ∈ K.closedNeighborSet x)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_compl_set]
  have hposV : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
  have hposN : 0 < Fintype.card ↥(K.closedNeighborSet x) :=
    Fintype.card_pos_iff.mpr ⟨⟨x, K.self_mem_closedNeighborSet x⟩⟩
  omega

private noncomputable def isoRootedProdDelRoot {V : Type u} {W : V → Type v} (G : SimpleGraph V)
    (H : ∀ x : V, SimpleGraph (W x)) (root : ∀ x : V, W x) (x₀ : V) :
    ((rootedProd G H root).induce ({⟨x₀, root x₀⟩}ᶜ : Set (Σ x : V, W x))) ≃g
      ((H x₀).induce ({root x₀}ᶜ : Set (W x₀)) ⊕g
        rootedProd (G.induce ({x₀}ᶜ : Set V)) (fun z ↦ H z.1) (fun z ↦ root z.1)) := by
  classical
  refine
    { toEquiv :=
        { toFun := fun ⟨⟨x, y⟩, hne⟩ ↦
            if hx : x = x₀ then .inl ⟨hx ▸ y, fun h ↦ hne (by subst hx; exact congrArg _ h)⟩
            else .inr ⟨⟨x, hx⟩, y⟩
          invFun := fun
            | .inl ⟨y, hy⟩ => ⟨⟨x₀, y⟩, fun h ↦ hy (by
                exact eq_of_heq (Sigma.ext_iff.mp h).2)⟩
            | .inr ⟨⟨x, hx⟩, y⟩ => ⟨⟨x, y⟩, fun h ↦ hx (Sigma.ext_iff.mp h).1⟩
          left_inv := fun ⟨⟨x, y⟩, hne⟩ ↦ by
            by_cases hx : x = x₀
            · subst hx; simp
            · simp [hx]
          right_inv := fun
            | .inl ⟨y, hy⟩ => by simp
            | .inr ⟨⟨x, hx⟩, y⟩ => by
              have hne : x ≠ x₀ := hx
              simp [hne] }
      map_rel_iff' := by
        rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩
        by_cases hx₁ : x₁ = x₀ <;> by_cases hx₂ : x₂ = x₀
        · subst hx₁ hx₂
          simp
        · subst hx₁
          have hy₁ : y₁ ≠ root x₁ := fun h ↦ h₁ (by subst h; rfl)
          simp only [↓reduceDIte, hx₂, Equiv.coe_fn_mk, SimpleGraph.sum_adj,
            SimpleGraph.induce_adj, rootedProd_adj]
          refine ⟨False.elim, fun h ↦ ?_⟩
          rcases h with ⟨h, _⟩ | ⟨_, ha, _⟩
          · exact hx₂ h.symm
          · exact hy₁ ha
        · subst hx₂
          have hy₂ : y₂ ≠ root x₂ := fun h ↦ h₂ (by subst h; rfl)
          have hne : x₁ ≠ x₂ := hx₁
          simp only [hne, ↓reduceDIte, Equiv.coe_fn_mk, SimpleGraph.sum_adj,
            SimpleGraph.induce_adj, rootedProd_adj]
          refine ⟨False.elim, fun h ↦ ?_⟩
          rcases h with ⟨h, _⟩ | ⟨_, _, hb⟩
          · exact False.elim h
          · exact hy₂ hb
        · simp only [hx₁, hx₂, ↓reduceDIte, Equiv.coe_fn_mk, SimpleGraph.sum_adj,
            rootedProd_adj, SimpleGraph.induce_adj]
          constructor
          · rintro (⟨h, hadj⟩ | ⟨hadj, ha, hb⟩)
            · have h' : x₁ = x₂ := congrArg Subtype.val h
              exact Or.inl ⟨h', by subst h'; exact hadj⟩
            · exact Or.inr ⟨hadj, ha, hb⟩
          · rintro (⟨h, hadj⟩ | ⟨hadj, ha, hb⟩)
            · exact Or.inl ⟨Subtype.ext h, by subst h; exact hadj⟩
            · exact Or.inr ⟨hadj, ha, hb⟩ }

private noncomputable def isoRootedProdLinkRoot {V : Type u} {W : V → Type v} (G : SimpleGraph V)
    (H : ∀ x : V, SimpleGraph (W x)) (root : ∀ x : V, W x) (x₀ : V) :
    ((rootedProd G H root).induce
        ((rootedProd G H root).closedNeighborSet ⟨x₀, root x₀⟩)ᶜ) ≃g
      ((H x₀).induce ((H x₀).closedNeighborSet (root x₀))ᶜ ⊕g
        (SimpleGraph.disjointUnion (fun z : ↥(G.neighborSet x₀) ↦
          (H z.1).induce ({root z.1}ᶜ : Set (W z.1))) ⊕g
        rootedProd (G.induce (G.closedNeighborSet x₀)ᶜ) (fun z ↦ H z.1) (fun z ↦ root z.1))) := by
  classical
  have hmem_iff : ∀ {x : V} {y : W x},
      (⟨x, y⟩ : Σ z, W z) ∈ ((rootedProd G H root).closedNeighborSet ⟨x₀, root x₀⟩)ᶜ ↔
      (∀ h : x = x₀, h ▸ y ∈ ((H x₀).closedNeighborSet (root x₀))ᶜ) ∧
      (G.Adj x₀ x → y ≠ root x) := by
    intro x y
    simp only [Set.mem_compl_iff, SimpleGraph.mem_closedNeighborSet, rootedProd_adj,
      not_or, not_exists, not_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, ?_⟩
      · intro h
        subst h
        refine ⟨fun hy ↦ h1 (congrArg (Sigma.mk x) hy), fun hadj ↦ h2 rfl hadj⟩
      · intro hadj hyr
        exact h3 hadj trivial hyr
    · rintro ⟨h1, h2⟩
      refine ⟨fun h ↦ ?_, fun hx hadj ↦ ?_, fun hadj _ hyr ↦ h2 hadj hyr⟩
      · have hx : x = x₀ := (Sigma.ext_iff.mp h).1
        subst hx
        have hy : y = root x := eq_of_heq (Sigma.ext_iff.mp h).2
        exact (h1 rfl).1 hy
      · subst hx
        exact (h1 rfl).2 hadj
  refine
    { toEquiv :=
        { toFun := fun ⟨⟨x, y⟩, hmem⟩ ↦
            if hx : x = x₀ then
              .inl ⟨hx ▸ y, (hmem_iff.mp hmem).1 hx⟩
            else if hadj : G.Adj x₀ x then
              .inr (.inl ⟨⟨x, hadj⟩, ⟨y, (hmem_iff.mp hmem).2 hadj⟩⟩)
            else
              .inr (.inr ⟨⟨x, fun h ↦ h.elim (fun h' ↦ hx h') (fun h' ↦ hadj h')⟩, y⟩)
          invFun := fun
            | .inl ⟨y, hy⟩ => ⟨⟨x₀, y⟩, hmem_iff.mpr
                ⟨fun _ ↦ hy, fun hadj _ ↦ G.loopless.irrefl x₀ hadj⟩⟩
            | .inr (.inl ⟨⟨x, hx⟩, ⟨y, hy⟩⟩) => ⟨⟨x, y⟩, hmem_iff.mpr
                ⟨fun h ↦ False.elim (G.ne_of_adj hx h.symm), fun _ ↦ hy⟩⟩
            | .inr (.inr ⟨⟨x, hx⟩, y⟩) => ⟨⟨x, y⟩, hmem_iff.mpr
                ⟨fun h ↦ False.elim (hx (Or.inl h)),
                 fun hadj _ ↦ False.elim (hx (Or.inr hadj))⟩⟩
          left_inv := fun ⟨⟨x, y⟩, hmem⟩ ↦ by
            by_cases hx : x = x₀
            · subst hx; simp
            · by_cases hadj : G.Adj x₀ x <;> simp [hx, hadj]
          right_inv := fun z ↦ by
            rcases z with ⟨y, hy⟩ | ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩ | ⟨⟨x, hx⟩, y⟩⟩
            · simp
            · have hne : x ≠ x₀ := G.ne_of_adj hx.symm
              have hadj : G.Adj x₀ x := hx
              simp only [hne, ↓reduceDIte]
              split_ifs
              rfl
            · have hne : x ≠ x₀ := fun h ↦ hx (Or.inl h)
              have hna : ¬ G.Adj x₀ x := fun h ↦ hx (Or.inr h)
              simp only [hne, ↓reduceDIte, hna] }
      map_rel_iff' := by
        rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩
        by_cases hx₁ : x₁ = x₀ <;> by_cases hx₂ : x₂ = x₀
        · subst hx₁ hx₂
          simp
        · subst hx₁
          have h1' := (hmem_iff.mp h₁).1 rfl
          have hy₁ : y₁ ≠ root x₁ := fun h ↦ h1' (Or.inl h)
          by_cases hadj₂ : G.Adj x₁ x₂ <;>
            simp only [↓reduceDIte, hx₂, hadj₂, Equiv.coe_fn_mk, SimpleGraph.sum_adj,
              SimpleGraph.induce_adj, rootedProd_adj] <;>
            exact ⟨False.elim, fun h ↦ by
              rcases h with ⟨h, _⟩ | ⟨_, ha, _⟩
              · exact hx₂ h.symm
              · exact hy₁ ha⟩
        · subst hx₂
          have h2' := (hmem_iff.mp h₂).1 rfl
          have hy₂ : y₂ ≠ root x₂ := fun h ↦ h2' (Or.inl h)
          have hne : x₁ ≠ x₂ := hx₁
          by_cases hadj₁ : G.Adj x₂ x₁ <;>
            simp only [hne, ↓reduceDIte, hadj₁, Equiv.coe_fn_mk, SimpleGraph.sum_adj,
              SimpleGraph.induce_adj, rootedProd_adj] <;>
            refine ⟨False.elim, fun h ↦ ?_⟩
          · rcases h with ⟨h, _⟩ | ⟨_, _, hb⟩
            · exact False.elim h
            · exact hy₂ hb
          · rcases h with ⟨h, _⟩ | ⟨_, _, hb⟩
            · exact False.elim h
            · exact hy₂ hb
        · by_cases hadj₁ : G.Adj x₀ x₁ <;> by_cases hadj₂ : G.Adj x₀ x₂
          · simp only [hx₁, hx₂, hadj₁, hadj₂, ↓reduceDIte, Equiv.coe_fn_mk, SimpleGraph.sum_adj,
              SimpleGraph.disjointUnion_adj, SimpleGraph.induce_adj, rootedProd_adj]
            have hnr₁ := (hmem_iff.mp h₁).2 hadj₁
            constructor
            · rintro ⟨h, hadj⟩
              have h' : x₁ = x₂ := congrArg Subtype.val h
              exact Or.inl ⟨h', by subst h'; exact hadj⟩
            · rintro (⟨h, hadj⟩ | ⟨_, ha, _⟩)
              · exact ⟨Subtype.ext h, by subst h; exact hadj⟩
              · exact False.elim (hnr₁ ha)
          · have hnr₁ := (hmem_iff.mp h₁).2 hadj₁
            simp only [hx₁, hx₂, hadj₁, hadj₂, ↓reduceDIte, Equiv.coe_fn_mk, SimpleGraph.sum_adj,
              SimpleGraph.induce_adj, rootedProd_adj]
            refine ⟨False.elim, fun h ↦ ?_⟩
            rcases h with ⟨h, _⟩ | ⟨_, ha, _⟩
            · exact hadj₂ (h ▸ hadj₁)
            · exact hnr₁ ha
          · have hnr₂ := (hmem_iff.mp h₂).2 hadj₂
            simp only [hx₁, hx₂, hadj₁, hadj₂, ↓reduceDIte, Equiv.coe_fn_mk, SimpleGraph.sum_adj,
              SimpleGraph.induce_adj, rootedProd_adj]
            refine ⟨False.elim, fun h ↦ ?_⟩
            rcases h with ⟨h, _⟩ | ⟨_, _, hb⟩
            · exact hadj₁ (h.symm ▸ hadj₂)
            · exact hnr₂ hb
          · simp only [hx₁, hx₂, hadj₁, hadj₂, ↓reduceDIte, Equiv.coe_fn_mk, SimpleGraph.sum_adj,
              SimpleGraph.induce_adj, rootedProd_adj]
            constructor
            · rintro (⟨h, hadj⟩ | ⟨hadj, ha, hb⟩)
              · have h' : x₁ = x₂ := congrArg Subtype.val h
                exact Or.inl ⟨h', by subst h'; exact hadj⟩
              · exact Or.inr ⟨hadj, ha, hb⟩
            · rintro (⟨h, hadj⟩ | ⟨hadj, ha, hb⟩)
              · exact Or.inl ⟨Subtype.ext h, by subst h; exact hadj⟩
              · exact Or.inr ⟨hadj, ha, hb⟩ }

private lemma isVertexDecomposable_rootedProd_of_card_le :
    ∀ n : ℕ, ∀ {V : Type u} {W : V → Type v} [Finite V] [∀ x, Finite (W x)]
      {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)} {root : ∀ x : V, W x},
      Nat.card V ≤ n →
      (∀ x : V, IsVertexDecomposable (H x)) →
      (∀ x : V, IsSheddingVertex (H x) (root x)) →
      (∀ x : V, IsVertexDecomposable ((H x).induce ({root x}ᶜ : Set (W x)))) →
      IsVertexDecomposable (rootedProd G H root) := by
  intro n
  induction n with
  | zero =>
    intro V W _ _ G H root hn _ _ _
    have hcard0 : Nat.card V = 0 := Nat.le_zero.mp hn
    have : IsEmpty V := by
      by_contra hne
      have : Nonempty V := not_isEmpty_iff.mp hne
      let _ := Fintype.ofFinite V
      rw [Nat.card_eq_fintype_card] at hcard0
      exact Fintype.card_ne_zero hcard0
    have hbot : rootedProd G H root = ⊥ := Subsingleton.elim _ _
    rw [hbot]; exact .of_bot
  | succ n ih =>
    intro V W _ _ G H root hn hVD hShed hDel
    rcases isEmpty_or_nonempty V with hEV | hNV
    · have hbot : rootedProd G H root = ⊥ := Subsingleton.elim _ _
      rw [hbot]; exact .of_bot
    · obtain ⟨x₀⟩ := hNV
      let r₀ : Σ x : V, W x := ⟨x₀, root x₀⟩
      have hr₀_shed : IsSheddingVertex (rootedProd G H root) r₀ := by
        rw [isSheddingVertex_iff_exists_adj_of_subtype]
        intro M hM
        let lift : ↥((H x₀).closedNeighborSet (root x₀))ᶜ →
            ↥((rootedProd G H root).closedNeighborSet r₀)ᶜ := fun y ↦
          ⟨⟨x₀, y.1⟩, fun hmem ↦ by
            apply y.2
            rcases hmem with h1 | h2
            · exact Or.inl (eq_of_heq (Sigma.ext_iff.mp h1).2)
            · exact Or.inr (rootedProd_adj_mk_same.mp h2)⟩
        let M₀ : Set ↥((H x₀).closedNeighborSet (root x₀))ᶜ := {y | lift y ∈ M}
        have hM₀_ind : ((H x₀).induce ((H x₀).closedNeighborSet (root x₀))ᶜ).IsIndepSet M₀ := by
          intro a ha b hb hab hadj
          exact hM.prop ha hb (fun h ↦ hab (Subtype.ext (eq_of_heq (Sigma.ext_iff.mp
            (congrArg Subtype.val h)).2))) (rootedProd_adj_mk_same.mpr hadj)
        obtain ⟨N₀, hMN₀, hN₀max⟩ := exists_maximal_isIndepSet_superset
          (G := (H x₀).induce ((H x₀).closedNeighborSet (root x₀))ᶜ) hM₀_ind
        obtain ⟨y, hyNx, hyno⟩ :=
          isSheddingVertex_iff_exists_adj_of_subtype.mp (hShed x₀) N₀ hN₀max
        have hy_ne_root : y ≠ root x₀ := (H x₀).ne_of_adj hyNx.symm
        refine ⟨⟨x₀, y⟩, rootedProd_adj_mk_same.mpr hyNx, fun u huM hadj ↦ ?_⟩
        rcases u with ⟨⟨x, w⟩, hw⟩
        rcases rootedProd_adj.mp hadj with ⟨hxeq, hadj'⟩ | ⟨_, _, hyr⟩
        · dsimp only at hxeq hadj'
          subst hxeq
          have hw' : w ∈ ((H x).closedNeighborSet (root x))ᶜ := by
            intro hmem
            apply hw
            rcases hmem with h_eq | hrx
            · exact Or.inl (congrArg (Sigma.mk x) h_eq)
            · exact Or.inr (rootedProd_adj_mk_same.mpr hrx)
          have hmem₀ : (⟨w, hw'⟩ : ↥((H x).closedNeighborSet (root x))ᶜ) ∈ M₀ := huM
          exact hyno ⟨w, hw'⟩ (hMN₀ hmem₀) hadj'
        · exact hy_ne_root hyr
      have hlt_del : Nat.card ↥({x₀}ᶜ : Set V) ≤ n :=
        Nat.lt_succ_iff.mp (lt_of_lt_of_le (natCard_compl_singleton_lt x₀) hn)
      let Vdel := ↥({x₀}ᶜ : Set V)
      have hdel_rest := ih (V := Vdel) (W := fun z : Vdel ↦ W z.1)
        (G := G.induce ({x₀}ᶜ : Set V)) hlt_del
        (fun z ↦ hVD z.1) (fun z ↦ hShed z.1) (fun z ↦ hDel z.1)
      have hdel := Iso.isVertexDecomposable ((hDel x₀).sum hdel_rest)
        (isoRootedProdDelRoot G H root x₀).symm
      have hlt_link : Nat.card ↥(G.closedNeighborSet x₀)ᶜ ≤ n :=
        Nat.lt_succ_iff.mp (lt_of_lt_of_le (natCard_compl_closedNeighborSet_lt G x₀) hn)
      let Vlink := ↥(G.closedNeighborSet x₀)ᶜ
      have hlink_rest := ih (V := Vlink) (W := fun z : Vlink ↦ W z.1)
        (G := G.induce (G.closedNeighborSet x₀)ᶜ) hlt_link
        (fun z ↦ hVD z.1) (fun z ↦ hShed z.1) (fun z ↦ hDel z.1)
      have hlink_fib := isVertexDecomposable_disjointUnion_of_forall
        (fun (z : ↥(G.neighborSet x₀)) ↦ hDel z.1)
      have hlink := Iso.isVertexDecomposable
        (((hVD x₀).induce_compl_closedNeighborSet (root x₀)).sum (hlink_fib.sum hlink_rest))
        (isoRootedProdLinkRoot G H root x₀).symm
      exact .of_shedding r₀ hr₀_shed hdel hlink

/-- If each factor `H x` is vertex decomposable, `root x` is a shedding vertex of `H x`, and
`H x \ root x` is vertex decomposable for all `x : V`, then the rooted product
`rootedProd G H root` is vertex decomposable. -/
theorem isVertexDecomposable_rootedProd_of_forall {V : Type u} {W : V → Type v}
    [Finite V] [∀ x, Finite (W x)] {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)}
    {root : ∀ x : V, W x} (hVD : ∀ x : V, IsVertexDecomposable (H x))
    (hShed : ∀ x : V, IsSheddingVertex (H x) (root x))
    (hDel : ∀ x : V, IsVertexDecomposable ((H x).induce ({root x}ᶜ : Set (W x)))) :
    IsVertexDecomposable (rootedProd G H root) :=
  isVertexDecomposable_rootedProd_of_card_le (Nat.card V) le_rfl hVD hShed hDel

private noncomputable def isoRootedProdAfterLink {V : Type u} {W : V → Type v} (G : SimpleGraph V)
    (H : ∀ z : V, SimpleGraph (W z)) (root : ∀ z : V, W z) (x : V)
    (w : ∀ z : ↥(G.neighborSet x), W z.1)
    (hw_adj : ∀ z : ↥(G.neighborSet x), (H z.1).Adj (root z.1) (w z)) :
    let R := rootedProd G H root
    let S : Set (Σ z : V, W z) := Set.range fun z : ↥(G.neighborSet x) ↦ ⟨z.1, w z⟩
    (R.induce (⋃ s ∈ S, R.closedNeighborSet s)ᶜ) ≃g
      (H x ⊕g R.induce ({a : Σ z : V, W z | a.1 ≠ x} ∩ (⋃ s ∈ S, R.closedNeighborSet s)ᶜ)) := by
  classical
  intro R S
  have hmem_fiber_x : ∀ y : W x, (⟨x, y⟩ : Σ z : V, W z) ∈ (⋃ s ∈ S, R.closedNeighborSet s)ᶜ := by
    intro y hmem
    simp only [S, Set.mem_iUnion, Set.mem_range, exists_prop] at hmem
    obtain ⟨_, ⟨z, rfl⟩, hmemN⟩ := hmem
    have hzx : z.1 ≠ x := G.ne_of_adj z.2.symm
    rcases hmemN with h1 | h2
    · exact hzx (Sigma.ext_iff.mp h1).1.symm
    · have h2' : R.Adj ⟨z.1, w z⟩ ⟨x, y⟩ := h2
      obtain ⟨_, hwr, _⟩ := (rootedProd_adj_mk_ne hzx).mp h2'
      exact (H z.1).ne_of_adj (hw_adj z) hwr.symm
  refine
    { toEquiv :=
        { toFun := fun ⟨⟨z, y⟩, hz⟩ ↦
            if hzx : z = x then .inl (hzx ▸ y) else .inr ⟨⟨z, y⟩, hzx, hz⟩
          invFun := fun
            | .inl y => ⟨⟨x, y⟩, hmem_fiber_x y⟩
            | .inr ⟨⟨z, y⟩, _, hz⟩ => ⟨⟨z, y⟩, hz⟩
          left_inv := fun ⟨⟨z, y⟩, hz⟩ ↦ by by_cases hzx : z = x <;> simp [hzx]
          right_inv := fun
            | .inl y => by simp
            | .inr ⟨⟨z, y⟩, hzx, hz⟩ => by have hne : z ≠ x := hzx; simp [hne] }
      map_rel_iff' := by
        rintro ⟨⟨z₁, y₁⟩, h₁⟩ ⟨⟨z₂, y₂⟩, h₂⟩
        by_cases hz₁ : z₁ = x <;> by_cases hz₂ : z₂ = x
        · subst hz₁ hz₂; simp [R]
        · subst hz₁
          simp only [↓reduceDIte, hz₂, Equiv.coe_fn_mk, SimpleGraph.sum_adj, SimpleGraph.induce_adj]
          refine ⟨False.elim, fun hadj ↦ h₂ ?_⟩
          obtain ⟨hadjG, _, hz₂r⟩ := (rootedProd_adj_mk_ne (Ne.symm hz₂)).mp hadj
          simp only [S, Set.mem_iUnion, Set.mem_range, exists_prop]
          exact ⟨⟨z₂, w ⟨z₂, hadjG⟩⟩, ⟨⟨z₂, hadjG⟩, rfl⟩, Or.inr
            (rootedProd_adj_mk_same.mpr ((H z₂).adj_symm (hz₂r.symm ▸ hw_adj ⟨z₂, hadjG⟩)))⟩
        · subst hz₂
          have hne : z₁ ≠ z₂ := hz₁
          simp only [hne, ↓reduceDIte, Equiv.coe_fn_mk, SimpleGraph.sum_adj, SimpleGraph.induce_adj]
          refine ⟨False.elim, fun hadj ↦ h₁ ?_⟩
          obtain ⟨hadjG, hz₁r, _⟩ := (rootedProd_adj_mk_ne hne).mp hadj
          simp only [S, Set.mem_iUnion, Set.mem_range, exists_prop]
          exact ⟨⟨z₁, w ⟨z₁, hadjG.symm⟩⟩, ⟨⟨z₁, hadjG.symm⟩, rfl⟩, Or.inr
            (rootedProd_adj_mk_same.mpr ((H z₁).adj_symm (hz₁r.symm ▸ hw_adj ⟨z₁, hadjG.symm⟩)))⟩
        · simp only [hz₁, hz₂, ↓reduceDIte, Equiv.coe_fn_mk, SimpleGraph.sum_adj,
            SimpleGraph.induce_adj] }

private lemma isIndepSet_rootedProd_fiber_choices {V : Type u} {W : V → Type v}
    (G : SimpleGraph V) (H : ∀ z : V, SimpleGraph (W z)) (root : ∀ z : V, W z)
    (x : V) (w : ∀ z : ↥(G.neighborSet x), W z.1)
    (hw_adj : ∀ z : ↥(G.neighborSet x), (H z.1).Adj (root z.1) (w z)) :
    (rootedProd G H root).IsIndepSet
      (Set.range fun z : ↥(G.neighborSet x) ↦ (⟨z.1, w z⟩ : Σ z : V, W z)) := by
  rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ hne hadj
  have hz₁₂ : z₁.1 ≠ z₂.1 := fun h ↦ hne (by rw [Subtype.ext h])
  obtain ⟨_, hw₁, _⟩ := (rootedProd_adj_mk_ne hz₁₂).mp hadj
  exact (H z₁.1).ne_of_adj (hw_adj z₁) hw₁.symm

/-- If `rootedProd G H root` is vertex decomposable and for every neighbor `z` of `x` in `G` the
root `root z` is not isolated in `H z`, then `H x` is vertex decomposable. -/
theorem isVertexDecomposable_of_rootedProd {V : Type u} {W : V → Type v}
    [Finite V] [∀ z, Finite (W z)] {G : SimpleGraph V} {H : ∀ z : V, SimpleGraph (W z)}
    {root : ∀ z : V, W z} (hR : IsVertexDecomposable (rootedProd G H root)) {x : V}
    (hnoniso : ∀ z ∈ G.neighborSet x, ¬ (H z).IsIsolated (root z)) :
    IsVertexDecomposable (H x) := by
  classical
  have hchoice : ∀ z : ↥(G.neighborSet x), ∃ y : W z.1, (H z.1).Adj (root z.1) y := fun z ↦ by
    by_contra! hall; exact hnoniso z.1 z.2 fun y hy ↦ hall y hy
  choose w hw using hchoice
  let S : Set (Σ z : V, W z) := Set.range fun z : ↥(G.neighborSet x) ↦ ⟨z.1, w z⟩
  have hvd := induce_compl_biUnion_closedNeighborSet_vd hR (Set.finite_range _)
    (isIndepSet_rootedProd_fiber_choices G H root x w hw)
  exact (isVertexDecomposable_sum_iff.mpr
    (Iso.isVertexDecomposable hvd (isoRootedProdAfterLink G H root x w hw))).1

/-- If `rootedProd G H root` is shellable and for every neighbor `z` of `x` in `G` the root
`root z` is not isolated in `H z`, then `H x` is shellable. -/
theorem isShellableGraph_of_rootedProd {V : Type u} {W : V → Type v}
    [Finite V] [∀ z, Finite (W z)] {G : SimpleGraph V} {H : ∀ z : V, SimpleGraph (W z)}
    {root : ∀ z : V, W z} (hR : IsShellableGraph (rootedProd G H root)) {x : V}
    (hnoniso : ∀ z ∈ G.neighborSet x, ¬ (H z).IsIsolated (root z)) :
    IsShellableGraph (H x) := by
  classical
  have hchoice : ∀ z : ↥(G.neighborSet x), ∃ y : W z.1, (H z.1).Adj (root z.1) y := fun z ↦ by
    by_contra! hall; exact hnoniso z.1 z.2 fun y hy ↦ hall y hy
  choose w hw using hchoice
  let S : Set (Σ z : V, W z) := Set.range fun z : ↥(G.neighborSet x) ↦ ⟨z.1, w z⟩
  have hsh := induce_compl_biUnion_closedNeighborSet_sh hR (Set.finite_range _)
    (isIndepSet_rootedProd_fiber_choices G H root x w hw)
  exact (isShellableGraph_sum_iff.mpr
    ((Iso.isShellableGraph_iff (isoRootedProdAfterLink G H root x w hw)).mp hsh)).1

/-- The 5-vertex **house graph** on `Fin 5`: a 4-cycle `0-1-2-3-0` together with roof apex `4`
adjacent to `0` and `1`. -/
@[expose]
def houseGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
    (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨ (u = 1 ∧ v = 4)
  symm := ⟨fun {u v} h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

lemma houseGraph_def :
    houseGraph.Adj = fun u v ↦
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
      (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨ (u = 1 ∧ v = 4) := rfl

@[simp, grind =]
lemma houseGraph_adj {u v : Fin 5} :
    houseGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
      (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨ (u = 1 ∧ v = 4) := Iff.rfl

/-- Decidability of adjacency in `houseGraph`. -/
instance instDecidableRelHouseGraphAdj : DecidableRel houseGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ _))

private lemma fin5_cases (u : Fin 5) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by
  revert u; decide

private lemma fin4_cases (u : Fin 4) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
  revert u; decide

private lemma fin3_cases (u : Fin 3) : u = 0 ∨ u = 1 ∨ u = 2 := by
  revert u; decide

private lemma houseGraph_isVertexDecomposable : IsVertexDecomposable houseGraph := by
  have hshed0 : IsSheddingVertex houseGraph 0 := by
    rw [isSheddingVertex_iff]
    intro S hSsub _
    have h0 : (0 : Fin 5) ∉ S := fun h ↦ hSsub h (houseGraph.self_mem_closedNeighborSet 0)
    have h1 : (1 : Fin 5) ∉ S := fun h ↦ hSsub h (Or.inr (by decide))
    have h3 : (3 : Fin 5) ∉ S := fun h ↦ hSsub h (Or.inr (by decide))
    have h4 : (4 : Fin 5) ∉ S := fun h ↦ hSsub h (Or.inr (by decide))
    refine ⟨4, by decide, h4, fun u hu hadj ↦ ?_⟩
    rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl
    · exact h0 hu
    · exact h1 hu
    · exact (by decide : ¬ houseGraph.Adj 2 4) hadj
    · exact h3 hu
    · exact h4 hu
  let H₁ := houseGraph.induce ({(0 : Fin 5)}ᶜ : Set (Fin 5))
  let v₂ : ↥({(0 : Fin 5)}ᶜ : Set (Fin 5)) := ⟨2, by decide⟩
  have hshed2 : IsSheddingVertex H₁ v₂ := by
    rw [isSheddingVertex_iff]
    intro S hSsub _
    have h2 : v₂ ∉ S := fun h ↦ hSsub h (H₁.self_mem_closedNeighborSet v₂)
    have h1 : (⟨1, by decide⟩ : ↥({(0 : Fin 5)}ᶜ : Set (Fin 5))) ∉ S :=
      fun h ↦ hSsub h (Or.inr (by decide))
    have h3 : (⟨3, by decide⟩ : ↥({(0 : Fin 5)}ᶜ : Set (Fin 5))) ∉ S :=
      fun h ↦ hSsub h (Or.inr (by decide))
    refine ⟨⟨3, by decide⟩, by decide, h3, fun ⟨u, hu0⟩ hu hadj ↦ ?_⟩
    rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl
    · exact hu0 rfl
    · exact h1 hu
    · exact h2 hu
    · exact h3 hu
    · exact (by decide : ¬ houseGraph.Adj 4 3) hadj
  have hH₁_link : IsVertexDecomposable (H₁.induce (H₁.closedNeighborSet v₂)ᶜ) := by
    have hbot : H₁.induce (H₁.closedNeighborSet v₂)ᶜ = ⊥ := by
      ext ⟨⟨a, ha0⟩, haN⟩ ⟨⟨b, hb0⟩, hbN⟩
      simp only [H₁, SimpleGraph.bot_adj, SimpleGraph.induce_adj]
      refine ⟨fun hadj ↦ ?_, False.elim⟩
      rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact ha0 rfl | exact hb0 rfl
        | exact haN (Or.inl (Subtype.ext rfl)) | exact hbN (Or.inl (Subtype.ext rfl))
        | exact haN (Or.inr (by decide : houseGraph.Adj 2 1))
        | exact hbN (Or.inr (by decide : houseGraph.Adj 2 1))
        | exact haN (Or.inr (by decide : houseGraph.Adj 2 3))
        | exact hbN (Or.inr (by decide : houseGraph.Adj 2 3))
        | exact (by decide : ¬ houseGraph.Adj _ _) hadj
    rw [hbot]; exact .of_bot
  let H₂ := H₁.induce ({v₂}ᶜ : Set ↥({(0 : Fin 5)}ᶜ : Set (Fin 5)))
  let v₁ : ↥({v₂}ᶜ : Set ↥({(0 : Fin 5)}ᶜ : Set (Fin 5))) := ⟨⟨1, by decide⟩, by decide⟩
  have hshed1 : IsSheddingVertex H₂ v₁ := by
    rw [isSheddingVertex_iff]
    intro S hSsub _
    have h1 : v₁ ∉ S := fun h ↦ hSsub h (H₂.self_mem_closedNeighborSet v₁)
    have h4 : (⟨⟨4, by decide⟩, by decide⟩ :
        ↥({v₂}ᶜ : Set ↥({(0 : Fin 5)}ᶜ : Set (Fin 5)))) ∉ S :=
      fun h ↦ hSsub h (Or.inr (by decide))
    refine ⟨⟨⟨4, by decide⟩, by decide⟩, by decide, h4, fun ⟨⟨u, hu0⟩, hu2⟩ hu hadj ↦ ?_⟩
    rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl
    · exact hu0 rfl
    · exact h1 hu
    · exact hu2 (Subtype.ext rfl)
    · exact (by decide : ¬ houseGraph.Adj 3 4) hadj
    · exact h4 hu
  have hH₂_del : IsVertexDecomposable (H₂.induce ({v₁}ᶜ)) := by
    have hbot : H₂.induce ({v₁}ᶜ) = ⊥ := by
      ext ⟨⟨⟨a, ha0⟩, ha2⟩, ha1⟩ ⟨⟨⟨b, hb0⟩, hb2⟩, hb1⟩
      simp only [H₂, H₁, SimpleGraph.bot_adj, SimpleGraph.induce_adj]
      refine ⟨fun hadj ↦ ?_, False.elim⟩
      rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact ha0 rfl | exact hb0 rfl
        | exact ha2 (Subtype.ext rfl) | exact hb2 (Subtype.ext rfl)
        | exact ha1 (Subtype.ext (Subtype.ext rfl)) | exact hb1 (Subtype.ext (Subtype.ext rfl))
        | exact (by decide : ¬ houseGraph.Adj _ _) hadj
    rw [hbot]; exact .of_bot
  have hH₂_link : IsVertexDecomposable (H₂.induce (H₂.closedNeighborSet v₁)ᶜ) := by
    have hbot : H₂.induce (H₂.closedNeighborSet v₁)ᶜ = ⊥ := by
      ext ⟨⟨⟨a, ha0⟩, ha2⟩, haN⟩ ⟨⟨⟨b, hb0⟩, hb2⟩, hbN⟩
      simp only [H₂, H₁, SimpleGraph.bot_adj, SimpleGraph.induce_adj]
      refine ⟨fun hadj ↦ ?_, False.elim⟩
      rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact ha0 rfl | exact hb0 rfl
        | exact ha2 (Subtype.ext rfl) | exact hb2 (Subtype.ext rfl)
        | exact haN (Or.inl (Subtype.ext (Subtype.ext rfl)))
        | exact hbN (Or.inl (Subtype.ext (Subtype.ext rfl)))
        | exact haN (Or.inr (by decide : houseGraph.Adj 1 4))
        | exact hbN (Or.inr (by decide : houseGraph.Adj 1 4))
        | exact (by decide : ¬ houseGraph.Adj _ _) hadj
    rw [hbot]; exact .of_bot
  have hH₀_link : IsVertexDecomposable (houseGraph.induce (houseGraph.closedNeighborSet 0)ᶜ) := by
    have hbot : houseGraph.induce (houseGraph.closedNeighborSet 0)ᶜ = ⊥ := by
      ext ⟨a, haN⟩ ⟨b, hbN⟩
      simp only [SimpleGraph.bot_adj, SimpleGraph.induce_adj]
      refine ⟨fun hadj ↦ ?_, False.elim⟩
      rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact haN (Or.inl rfl) | exact hbN (Or.inl rfl)
        | exact haN (Or.inr (by decide : houseGraph.Adj 0 _))
        | exact hbN (Or.inr (by decide : houseGraph.Adj 0 _))
        | exact (by decide : ¬ houseGraph.Adj _ _) hadj
    rw [hbot]; exact .of_bot
  exact .of_shedding 0 hshed0
    (.of_shedding v₂ hshed2 (.of_shedding v₁ hshed1 hH₂_del hH₂_link) hH₁_link)
    hH₀_link

private lemma houseGraph_isSheddingVertex_four : IsSheddingVertex houseGraph 4 := by
  rw [isSheddingVertex_iff]
  intro S hSsub hSind
  have h4 : (4 : Fin 5) ∉ S := fun h ↦ hSsub h (houseGraph.self_mem_closedNeighborSet 4)
  have h0 : (0 : Fin 5) ∉ S := fun h ↦ hSsub h (Or.inr (by decide))
  have h1 : (1 : Fin 5) ∉ S := fun h ↦ hSsub h (Or.inr (by decide))
  by_cases h3 : (3 : Fin 5) ∈ S
  · have h2 : (2 : Fin 5) ∉ S := fun h2' ↦ hSind h3 h2' (by decide) (by decide)
    refine ⟨1, by decide, h1, fun u hu hadj ↦ ?_⟩
    rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl
    · exact h0 hu
    · exact h1 hu
    · exact h2 hu
    · exact (by decide : ¬ houseGraph.Adj 3 1) hadj
    · exact h4 hu
  · refine ⟨0, by decide, h0, fun u hu hadj ↦ ?_⟩
    rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl
    · exact h0 hu
    · exact h1 hu
    · exact (by decide : ¬ houseGraph.Adj 2 0) hadj
    · exact h3 hu
    · exact h4 hu

private def castAddOneToFin4 (y : Fin 5) (hy : y ≠ 4) : Fin 4 :=
  match y with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => False.elim (hy rfl)

/-- There exist finite nonempty simple graphs `G = K_2` (`Fin 2`), `H 0 = houseGraph` with root
`4`, and `H 1 = K_2` (`Fin 2`) with root `0`, such that every `H x` is vertex decomposable and
every `root x` is a shedding vertex of `H x`, yet `rootedProd G H root` is neither shellable nor
vertex decomposable. -/
theorem exists_counterexample_rootedProd_part1 :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V)
      (W : V → Type) (_ : ∀ x, Fintype (W x)) (_ : ∀ x, Nonempty (W x))
      (G : SimpleGraph V) (H : ∀ x : V, SimpleGraph (W x)) (root : ∀ x : V, W x),
      (∀ x : V, IsVertexDecomposable (H x)) ∧
      (∀ x : V, IsSheddingVertex (H x) (root x)) ∧
      ¬ IsShellableGraph (rootedProd G H root) ∧
      ¬ IsVertexDecomposable (rootedProd G H root) := by
  let V := Fin 2
  let W : Fin 2 → Type := fun | 0 => Fin 5 | 1 => Fin 2
  let G : SimpleGraph (Fin 2) := ⊤
  let H : ∀ x : Fin 2, SimpleGraph (W x) := fun | 0 => houseGraph | 1 => (⊤ : SimpleGraph (Fin 2))
  let root : ∀ x : Fin 2, W x := fun | 0 => (4 : Fin 5) | 1 => (0 : Fin 2)
  have hVD : ∀ x : Fin 2, IsVertexDecomposable (H x) := fun
    | 0 => houseGraph_isVertexDecomposable
    | 1 => isVertexDecomposable_top
  have hShed : ∀ x : Fin 2, IsSheddingVertex (H x) (root x) := fun
    | 0 => houseGraph_isSheddingVertex_four
    | 1 => isSheddingVertex_of_closedNeighborSet_subset
        (by decide : (H 1).Adj (root 1) 1)
        (fun z _ ↦ by
          dsimp only [H, root]
          have hfin : ∀ w : Fin 2, w = 0 ∨ w = 1 := by decide
          rcases hfin z with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (by decide))
  let R := rootedProd G H root
  have hnotSh : ¬ IsShellableGraph R := by
    intro hSh
    have hlink := hSh.induce_compl_closedNeighborSet ⟨1, (0 : Fin 2)⟩
    have h0_mem : ∀ i : Fin 4,
        (⟨0, Fin.castAdd 1 i⟩ : Σ x : Fin 2, W x) ∈ (R.closedNeighborSet ⟨1, (0 : Fin 2)⟩)ᶜ := by
      intro i
      rintro (h | h)
      · have h1 := (Sigma.ext_iff.mp h).1; exact (by decide : (0 : Fin 2) ≠ 1) h1
      · have hadjG : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
        obtain ⟨_, _, ha⟩ := (rootedProd_adj_mk_ne hadjG).mp h
        have h4 : (Fin.castAdd 1 i : Fin 5) = 4 := ha
        revert h4; fin_cases i <;> decide
    have h1_not : ∀ (y : Fin 2),
        (⟨1, y⟩ : Σ x : Fin 2, W x) ∉ (R.closedNeighborSet ⟨1, (0 : Fin 2)⟩)ᶜ := by
      intro y hy
      fin_cases y
      · exact hy (Or.inl rfl)
      · exact hy (Or.inr ((rootedProd_adj_mk_same (G := G) (H := H) (root := root)).mpr
          (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)))
    have h04_not : (⟨0, (4 : Fin 5)⟩ : Σ x : Fin 2, W x) ∉
        (R.closedNeighborSet ⟨1, (0 : Fin 2)⟩)ᶜ := by
      intro hmem
      exact hmem (Or.inr ((rootedProd_adj_mk_ne (by decide : (1 : Fin 2) ≠ 0)).mpr
        ⟨by decide, rfl, rfl⟩))
    let e : SimpleGraph.cycleGraph 4 ≃g
        R.induce (R.closedNeighborSet ⟨1, (0 : Fin 2)⟩)ᶜ :=
      { toEquiv :=
          { toFun := fun i ↦ ⟨⟨0, Fin.castAdd 1 i⟩, h0_mem i⟩
            invFun := fun ⟨⟨x, y⟩, hy⟩ ↦
              match x with
              | 0 => castAddOneToFin4 y fun h ↦ h04_not (h ▸ hy)
              | 1 => False.elim (h1_not y hy)
            left_inv := fun i ↦ by fin_cases i <;> rfl
            right_inv := fun ⟨⟨x, y⟩, hy⟩ ↦ by
              match x with
              | 0 => rcases fin5_cases y with rfl | rfl | rfl | rfl | rfl <;>
                first | rfl | exact False.elim (h04_not hy)
              | 1 => exact False.elim (h1_not y hy) }
        map_rel_iff' := by
          intro a b
          simp only [Equiv.coe_fn_mk, SimpleGraph.induce_adj]
          rw [rootedProd_adj_mk_same]
          fin_cases a <;> fin_cases b <;> decide }
    have hC4 : IsShellableGraph (SimpleGraph.cycleGraph 4) :=
      (Iso.isShellableGraph_iff e).mpr hlink
    have h34 : (4 = 3 ∨ 4 = 5) := (isShellableGraph_cycleGraph_iff (by omega)).mp hC4
    omega
  exact ⟨V, inferInstance, inferInstance, W, fun | 0 => inferInstance | 1 => inferInstance,
    fun | 0 => inferInstance | 1 => inferInstance, G, H, root, hVD, hShed, hnotSh,
    fun hVD' ↦ hnotSh hVD'.isShellableGraph⟩

private def rootedProdPart2P3 : SimpleGraph (Fin 3) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
  symm := ⟨fun {a b} h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun a h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> revert h <;> decide⟩

private instance instDecidableRelPart2P3 : DecidableRel rootedProdPart2P3.Adj := fun a b ↦
  inferInstanceAs <| Decidable
    ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))

private def subOneFin4ToFin3 (y : Fin 4) (hy : y ≠ 0) : Fin 3 :=
  match y with
  | 0 => False.elim (hy rfl)
  | 1 => 0
  | 2 => 1
  | 3 => 2

/-- Taking `G = K_2` (`Fin 2`), `H 0 = C_4` with root `0`, and `H 1 = K_1` (`Fin 1`) with root
`0`, all factors are finite nonempty simple graphs and `rootedProd G H root` is vertex
decomposable and shellable, whereas `H 0 = C_4` is neither shellable nor vertex decomposable. -/
theorem exists_counterexample_rootedProd_part2 :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V)
      (W : V → Type) (_ : ∀ x, Fintype (W x)) (_ : ∀ x, Nonempty (W x))
      (G : SimpleGraph V) (H : ∀ x : V, SimpleGraph (W x)) (root : ∀ x : V, W x),
      IsVertexDecomposable (rootedProd G H root) ∧
      IsShellableGraph (rootedProd G H root) ∧
      ∃ x : V, ¬ IsShellableGraph (H x) ∧ ¬ IsVertexDecomposable (H x) := by
  let V := Fin 2
  let W : Fin 2 → Type := fun | 0 => Fin 4 | 1 => Fin 1
  let G : SimpleGraph (Fin 2) := ⊤
  let H : ∀ x : Fin 2, SimpleGraph (W x) :=
    fun | 0 => SimpleGraph.cycleGraph 4 | 1 => (⊥ : SimpleGraph (Fin 1))
  let root : ∀ x : Fin 2, W x := fun | 0 => (0 : Fin 4) | 1 => (0 : Fin 1)
  let R := rootedProd G H root
  let r₀ : Σ x : Fin 2, W x := ⟨0, (0 : Fin 4)⟩
  have hr₀_shed : IsSheddingVertex R r₀ := by
    apply isSheddingVertex_of_closedNeighborSet_subset (y := ⟨1, (0 : Fin 1)⟩)
    · exact Or.inr ⟨by decide, rfl, rfl⟩
    · rintro ⟨x, y⟩ (heq | hadj)
      · exact Or.inr (heq ▸ Or.inr ⟨by decide, rfl, rfl⟩)
      · match x with
        | 0 =>
          rcases (rootedProd_adj_mk_ne (by decide : (1 : Fin 2) ≠ 0)).mp hadj with ⟨_, _, rfl⟩
          exact Or.inl rfl
        | 1 =>
          have hy0 : y = 0 := Subsingleton.elim _ _
          subst hy0
          exact False.elim (R.ne_of_adj hadj rfl)
  have hdel_vd : IsVertexDecomposable (R.induce ({r₀}ᶜ : Set (Σ x : Fin 2, W x))) := by
    have hP3_vd : IsVertexDecomposable rootedProdPart2P3 := by
      have hshed1 : IsSheddingVertex rootedProdPart2P3 1 := by
        apply isSheddingVertex_of_closedNeighborSet_subset (y := 0) (by decide)
        intro z hz
        rcases fin3_cases z with rfl | rfl | rfl
        · exact Or.inr (by decide)
        · exact Or.inl rfl
        · rcases hz with hz0 | hz0 <;> exact absurd hz0 (by decide)
      have hdel_bot : rootedProdPart2P3.induce ({(1 : Fin 3)}ᶜ : Set (Fin 3)) = ⊥ := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        simp only [SimpleGraph.bot_adj, SimpleGraph.induce_adj]
        refine ⟨fun hadj ↦ ?_, False.elim⟩
        rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
        all_goals first
          | exact ha rfl | exact hb rfl | exact (by decide : ¬ rootedProdPart2P3.Adj _ _) hadj
      have hlink_bot : rootedProdPart2P3.induce (rootedProdPart2P3.closedNeighborSet 1)ᶜ = ⊥ := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        simp only [SimpleGraph.bot_adj, SimpleGraph.induce_adj]
        refine ⟨fun hadj ↦ ?_, False.elim⟩
        rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
        all_goals first
          | exact ha (Or.inl rfl) | exact hb (Or.inl rfl)
          | exact ha (Or.inr (by decide : rootedProdPart2P3.Adj 1 _))
      exact .of_shedding 1 hshed1 (hdel_bot ▸ .of_bot) (hlink_bot ▸ .of_bot)
    let e : (rootedProdPart2P3 ⊕g (⊥ : SimpleGraph (Fin 1))) ≃g
        R.induce ({r₀}ᶜ : Set (Σ x : Fin 2, W x)) :=
      { toEquiv :=
          { toFun := fun
              | .inl a => ⟨⟨0, a.succ⟩, fun h ↦ by
                  have h' := eq_of_heq (Sigma.ext_iff.mp h).2
                  revert h'; fin_cases a <;> decide⟩
              | .inr _ => ⟨⟨1, (0 : Fin 1)⟩, fun h ↦ by
                  have := (Sigma.ext_iff.mp h).1; revert this; decide⟩
            invFun := fun ⟨⟨x, y⟩, hy⟩ ↦
              match x with
              | 0 => .inl (subOneFin4ToFin3 y fun h0 ↦ hy (Sigma.ext rfl (heq_of_eq h0)))
              | 1 => .inr 0
            left_inv := fun
              | .inl a => by fin_cases a <;> rfl
              | .inr a => by fin_cases a; rfl
            right_inv := fun ⟨⟨x, y⟩, hy⟩ ↦ by
              match x with
              | 0 => rcases fin4_cases y with rfl | rfl | rfl | rfl <;>
                first | rfl | exact False.elim (hy rfl)
              | 1 => have : y = 0 := Subsingleton.elim _ _; subst this; rfl }
        map_rel_iff' := by
          intro a b
          rcases a with a | a <;> rcases b with b | b
          · simp only [Equiv.coe_fn_mk, SimpleGraph.sum_adj, SimpleGraph.induce_adj, R]
            rw [rootedProd_adj_mk_same]
            fin_cases a <;> fin_cases b <;> decide
          · simp only [Equiv.coe_fn_mk, SimpleGraph.sum_adj, SimpleGraph.induce_adj, R]
            refine ⟨fun hadj ↦ ?_, False.elim⟩
            rcases (rootedProd_adj_mk_ne (by decide : (0 : Fin 2) ≠ 1)).mp hadj with ⟨_, ha, _⟩
            revert ha; fin_cases a <;> decide
          · simp only [Equiv.coe_fn_mk, SimpleGraph.sum_adj, SimpleGraph.induce_adj, R]
            refine ⟨fun hadj ↦ ?_, False.elim⟩
            rcases (rootedProd_adj_mk_ne (by decide : (1 : Fin 2) ≠ 0)).mp hadj with ⟨_, _, hb⟩
            revert hb; fin_cases b <;> decide
          · fin_cases a; fin_cases b; simp [R] }
    exact Iso.isVertexDecomposable (hP3_vd.sum .of_bot) e
  have hlink_vd : IsVertexDecomposable (R.induce (R.closedNeighborSet r₀)ᶜ) := by
    have hbot : R.induce (R.closedNeighborSet r₀)ᶜ = ⊥ := by
      ext ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩
      simp only [SimpleGraph.bot_adj, SimpleGraph.induce_adj]
      refine ⟨fun hadj ↦ ?_, False.elim⟩
      match x₁, x₂ with
      | 0, 0 =>
        rw [rootedProd_adj_mk_same] at hadj
        rcases fin4_cases y₁ with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases y₂ with rfl | rfl | rfl | rfl
        all_goals
          first
          | exact h₁ (Or.inl rfl)
          | exact h₂ (Or.inl rfl)
          | exact h₁ (Or.inr (rootedProd_adj_mk_same.mpr
              (by decide : (SimpleGraph.cycleGraph 4).Adj 0 _)))
          | exact h₂ (Or.inr (rootedProd_adj_mk_same.mpr
              (by decide : (SimpleGraph.cycleGraph 4).Adj 0 _)))
          | exact (by decide : ¬ (SimpleGraph.cycleGraph 4).Adj _ _) hadj
      | 0, 1 =>
        obtain ⟨_, ha, _⟩ := (rootedProd_adj_mk_ne (by decide : (0 : Fin 2) ≠ 1)).mp hadj
        exact h₁ (Or.inl (Sigma.ext rfl (heq_of_eq ha)))
      | 1, 0 =>
        obtain ⟨_, _, hb⟩ := (rootedProd_adj_mk_ne (by decide : (1 : Fin 2) ≠ 0)).mp hadj
        exact h₂ (Or.inl (Sigma.ext rfl (heq_of_eq hb)))
      | 1, 1 =>
        have : y₁ = y₂ := Subsingleton.elim _ _
        exact R.ne_of_adj hadj (congrArg (Sigma.mk 1) this)
    rw [hbot]; exact .of_bot
  have hR_vd : IsVertexDecomposable R := .of_shedding r₀ hr₀_shed hdel_vd hlink_vd
  refine ⟨V, inferInstance, inferInstance, W, fun | 0 => inferInstance | 1 => inferInstance,
    fun | 0 => inferInstance | 1 => inferInstance, G, H, root, hR_vd, hR_vd.isShellableGraph,
    0, fun hSh ↦ ?_, fun hVD ↦ ?_⟩
  · have h35 := (isShellableGraph_cycleGraph_iff (by omega)).mp hSh
    omega
  · have h35 := (isVertexDecomposable_cycleGraph_iff (by omega)).mp hVD
    omega

end RootedProduct

/-! ### 4. Corona (`familyCorona G H` and `G.corona H₀`) -/

section Corona

universe u v

private def isoJoinUnitComplRoot {W : Type v} (H : SimpleGraph W) :
    ((⊤ : SimpleGraph Unit).join H).induce ({Sum.inl ()}ᶜ : Set (Unit ⊕ W)) ≃g H where
  toEquiv :=
    { toFun := fun | ⟨.inl (), h⟩ => False.elim (h rfl) | ⟨.inr w, _⟩ => w
      invFun := fun w ↦ ⟨.inr w, by simp⟩
      left_inv := fun | ⟨.inl (), h⟩ => False.elim (h rfl) | ⟨.inr _, _⟩ => rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨u₁ | w₁, h₁⟩ ⟨u₂ | w₂, h₂⟩
    · exact False.elim (h₁ (by cases u₁; rfl))
    · exact False.elim (h₁ (by cases u₁; rfl))
    · exact False.elim (h₂ (by cases u₂; rfl))
    · simp

/-- For finite graphs `H x` on nonempty vertex types `W x`, `familyCorona G H` is vertex
decomposable if and only if each `H x` is vertex decomposable. -/
theorem isVertexDecomposable_familyCorona_iff {V : Type u} {W : V → Type v} [Finite V]
    [∀ x, Finite (W x)] [∀ x, Nonempty (W x)] {G : SimpleGraph V}
    {H : ∀ x : V, SimpleGraph (W x)} :
    IsVertexDecomposable (familyCorona G H) ↔ ∀ x : V, IsVertexDecomposable (H x) := by
  rw [Iso.isVertexDecomposable_iff (familyCoronaIsoRootedProd G H)]
  constructor
  · intro hR x
    have hJ : IsVertexDecomposable ((⊤ : SimpleGraph Unit).join (H x)) := by
      refine isVertexDecomposable_of_rootedProd hR fun z _ hiso ↦ ?_
      obtain ⟨w₀⟩ := ‹∀ z, Nonempty (W z)› z
      exact hiso (.inr w₀) (SimpleGraph.join_adj_inl_inr () w₀)
    exact (isVertexDecomposable_join_iff.mp hJ).2.1
  · intro hVD
    refine isVertexDecomposable_rootedProd_of_forall
      (fun x ↦ isVertexDecomposable_join_iff.mpr
        ⟨isVertexDecomposable_top, hVD x, Or.inl rfl⟩)
      (fun x ↦ ?_)
      (fun x ↦ Iso.isVertexDecomposable (hVD x) (isoJoinUnitComplRoot (H x)).symm)
    obtain ⟨w₀⟩ := ‹∀ z, Nonempty (W z)› x
    let J := (⊤ : SimpleGraph Unit).join (H x)
    exact isSheddingVertex_of_closedNeighborSet_subset (G := J)
      (SimpleGraph.join_adj_inl_inr (G := (⊤ : SimpleGraph Unit)) (H := H x) () w₀)
      fun z _ ↦ by
        rcases z with ⟨⟩ | w
        · exact Or.inl rfl
        · exact Or.inr
            (SimpleGraph.join_adj_inl_inr (G := (⊤ : SimpleGraph Unit)) (H := H x) () w)

private lemma maximal_isIndepSet_familyCorona_iff {V : Type u} {W : V → Type v}
    [∀ x, Nonempty (W x)] {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)}
    {K : Set (V ⊕ (Σ x : V, W x))} :
    Maximal (familyCorona G H).IsIndepSet K ↔
      let A : Set V := Sum.inl ⁻¹' K
      G.IsIndepSet A ∧
      (∀ x ∈ A, ∀ y : W x, Sum.inr ⟨x, y⟩ ∉ K) ∧
      (∀ x ∉ A, Maximal (H x).IsIndepSet {y : W x | Sum.inr ⟨x, y⟩ ∈ K}) := by
  classical
  dsimp only
  rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj]
  refine ⟨fun ⟨hKind, hKdom⟩ ↦ ?_, fun ⟨hAind, hAempty, hFmax⟩ ↦ ?_⟩
  · refine ⟨fun a ha b hb hab hadj ↦ hKind ha hb (fun h ↦ hab (Sum.inl.inj h))
      (familyCorona_adj_inl_inl.mpr hadj), fun x hxA y hyK ↦
        hKind hxA hyK Sum.inl_ne_inr (familyCorona_adj_inl_inr.mpr rfl), fun x hxA ↦ ?_⟩
    rw [SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj]
    refine ⟨fun a ha b hb hab hadj ↦ hKind ha hb (fun h ↦ hab (eq_of_heq (Sigma.ext_iff.mp
      (Sum.inr.inj h)).2)) (familyCorona_adj_inr_inr.mpr ⟨rfl, hadj⟩), fun w hw ↦ ?_⟩
    obtain ⟨z, hzK, hadj⟩ := hKdom (.inr ⟨x, w⟩) hw
    rcases z with x' | ⟨x', w'⟩
    · have hx' : x' = x := familyCorona_adj_inl_inr.mp hadj
      subst hx'; exact False.elim (hxA hzK)
    · obtain ⟨hxeq, hadj'⟩ := familyCorona_adj_inr_inr.mp hadj
      dsimp only at hxeq hadj'; subst hxeq
      exact ⟨w', hzK, hadj'⟩
  · refine ⟨?_, ?_⟩
    · rintro (x₁ | ⟨x₁, y₁⟩) h₁ (x₂ | ⟨x₂, y₂⟩) h₂ hne hadj
      · exact hAind h₁ h₂ (fun h ↦ hne (congrArg Sum.inl h)) (familyCorona_adj_inl_inl.mp hadj)
      · have hx : x₁ = x₂ := familyCorona_adj_inl_inr.mp hadj
        subst hx; exact hAempty x₁ h₁ y₂ h₂
      · have hx : x₁ = x₂ := familyCorona_adj_inr_inl.mp hadj
        subst hx; exact hAempty x₁ h₂ y₁ h₁
      · obtain ⟨hx, hadj'⟩ := familyCorona_adj_inr_inr.mp hadj
        dsimp only at hx hadj'; subst hx
        by_cases hx₁A : x₁ ∈ Sum.inl ⁻¹' K
        · exact hAempty x₁ hx₁A y₁ h₁
        · exact (hFmax x₁ hx₁A).prop h₁ h₂ (fun h ↦ hne (by subst h; rfl)) hadj'
    · rintro (x | ⟨x, y⟩) hnotK
      · have hxA : x ∉ Sum.inl ⁻¹' K := hnotK
        obtain ⟨y₀, hy₀⟩ := nonempty_of_maximal_isIndepSet (hFmax x hxA)
        exact ⟨.inr ⟨x, y₀⟩, hy₀, (familyCorona_adj_inr_inl (G := G) (H := H)).mpr rfl⟩
      · by_cases hxA : x ∈ Sum.inl ⁻¹' K
        · exact ⟨.inl x, hxA, (familyCorona_adj_inl_inr (G := G) (H := H)).mpr rfl⟩
        · have hyF : y ∉ {w : W x | Sum.inr ⟨x, w⟩ ∈ K} := hnotK
          obtain ⟨w, hwF, hadj⟩ :=
            (SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj.mp (hFmax x hxA)).2 y hyF
          exact ⟨.inr ⟨x, w⟩, hwF, familyCorona_adj_inr_inr.mpr ⟨rfl, hadj⟩⟩

private inductive CoronaCoord (m : ℕ) : Type
  | some : Fin m → CoronaCoord m
  | none : CoronaCoord m
  deriving DecidableEq, Fintype

private def coronaCoordToEquiv {m : ℕ} : CoronaCoord m ≃ WithTop (Fin m) where
  toFun | .some r => (r : WithTop (Fin m)) | .none => ⊤
  invFun | .some r => .some r | .none => .none
  left_inv | .some _ => rfl | .none => rfl
  right_inv | .some _ => rfl | .none => rfl

private instance instLinearOrderCoronaCoord (m : ℕ) : LinearOrder (CoronaCoord m) :=
  LinearOrder.lift' coronaCoordToEquiv coronaCoordToEquiv.injective

private lemma coronaCoord_lt_some_iff {m : ℕ} {r₁ r₂ : Fin m} :
    (CoronaCoord.some r₁ < CoronaCoord.some r₂) ↔ r₁ < r₂ := by
  change (coronaCoordToEquiv (.some r₁) < coronaCoordToEquiv (.some r₂)) ↔ r₁ < r₂
  exact WithTop.coe_lt_coe

private lemma coronaCoord_some_lt_none {m : ℕ} (r : Fin m) :
    CoronaCoord.some r < CoronaCoord.none := WithTop.coe_lt_top r

private lemma isShellableGraph_familyCorona_of_forall_fin {n : ℕ} {W : Fin n → Type v}
    [∀ i, Nonempty (W i)] {G : SimpleGraph (Fin n)} {H : ∀ i : Fin n, SimpleGraph (W i)}
    (hSh : ∀ i : Fin n, IsShellableGraph (H i)) : IsShellableGraph (familyCorona G H) := by
  classical
  choose m F hF using fun i : Fin n ↦ isShellableGraph_iff.mp (hSh i)
  let Tuple := ∀ i : Fin n, CoronaCoord (m i)
  let _ : Fintype Tuple := Pi.instFintype
  let isValid : Tuple → Prop := fun g ↦ G.IsIndepSet {i : Fin n | g i = .none}
  let toSet : Tuple → Set (Fin n ⊕ (Σ i : Fin n, W i)) := fun g ↦
    {z | match z with
      | .inl i => g i = .none
      | .inr ⟨i, y⟩ => ∃ r, g i = .some r ∧ y ∈ F i r}
  let validLexSet : Finset (Lex Tuple) := Finset.univ.filter fun g ↦ isValid (ofLex g)
  let M : ℕ := validLexSet.card
  let ι : Fin M ≃o ↥validLexSet := validLexSet.orderIsoOfFin rfl
  let K : Fin M → Set (Fin n ⊕ (Σ i : Fin n, W i)) := fun a ↦ toSet (ofLex (ι a).1)
  have hK_max : ∀ g : Tuple, isValid g → Maximal (familyCorona G H).IsIndepSet (toSet g) := by
    intro g hg
    rw [maximal_isIndepSet_familyCorona_iff]
    have hpre : Sum.inl ⁻¹' toSet g = {i : Fin n | g i = .none} := rfl
    rw [hpre]
    refine ⟨hg, fun i hi y ⟨r, hr, _⟩ ↦ ?_, fun i hi ↦ ?_⟩
    · change g i = .none at hi; rw [hi] at hr; cases hr
    · cases hgi : g i with
      | none => exact False.elim (hi hgi)
      | some r =>
        have hfib : {y : W i | Sum.inr ⟨i, y⟩ ∈ toSet g} = F i r := by
          ext y; simp only [Set.mem_ofPred_eq, toSet, hgi]
          exact ⟨fun ⟨_, hr', hy⟩ ↦ by cases hr'; exact hy, fun hy ↦ ⟨r, rfl, hy⟩⟩
        rw [hfib]; exact (hF i).1 r
  have htoSet_inj : ∀ {g₁ g₂ : Tuple}, toSet g₁ = toSet g₂ → g₁ = g₂ := by
    intro g₁ g₂ heq
    funext i
    cases hg₁ : g₁ i with
    | none =>
      have hinl : Sum.inl i ∈ toSet g₁ := hg₁
      rw [heq] at hinl; exact hinl.symm
    | some r₁ =>
      cases hg₂ : g₂ i with
      | none =>
        have hinl : Sum.inl i ∈ toSet g₂ := hg₂
        rw [← heq] at hinl; change g₁ i = .none at hinl; rw [hg₁] at hinl; cases hinl
      | some r₂ =>
        have hfib : F i r₁ = F i r₂ := by
          ext y
          have hy := congrArg (Sum.inr ⟨i, y⟩ ∈ ·) heq
          simp only [toSet, Set.mem_ofPred_eq, hg₁, hg₂] at hy
          exact ⟨fun hy₁ ↦ by obtain ⟨_, hr', hy₂⟩ := hy.mp ⟨r₁, rfl, hy₁⟩; cases hr'; exact hy₂,
            fun hy₂ ↦ by obtain ⟨_, hr', hy₁⟩ := hy.mpr ⟨r₂, rfl, hy₂⟩; cases hr'; exact hy₁⟩
        exact congrArg CoronaCoord.some ((hF i).2.1 hfib)
  refine isShellableGraph_iff.mpr ⟨M, K, fun a ↦ hK_max _ (Finset.mem_filter.mp (ι a).2).2,
    fun a b hab ↦ Subtype.val_injective.comp ι.injective (ofLex_inj.mp (htoSet_inj hab)),
    fun S hS ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨hAind, hAempty, hFmax⟩ := maximal_isIndepSet_familyCorona_iff.mp hS
    have hex_coord : ∀ i : Fin n, ∃ c : CoronaCoord (m i),
        (c = .none ↔ i ∈ Sum.inl ⁻¹' S) ∧
        (∀ r, c = .some r → F i r = {y : W i | Sum.inr ⟨i, y⟩ ∈ S}) := by
      intro i
      by_cases hi : i ∈ Sum.inl ⁻¹' S
      · refine ⟨.none, ⟨fun _ ↦ hi, fun _ ↦ rfl⟩, fun r hr ↦ ?_⟩
        cases hr
      · obtain ⟨r, hr⟩ := (hF i).2.2.1 _ (hFmax i hi)
        refine ⟨.some r, ⟨?_, fun h ↦ False.elim (hi h)⟩, ?_⟩
        · intro h; cases h
        · intro r' hr'
          have hrr' : r = r' := CoronaCoord.some.inj hr'
          subst hrr'; exact hr
    choose g hg using hex_coord
    have hg_valid : isValid g := by
      have heqA : {i : Fin n | g i = .none} = Sum.inl ⁻¹' S := by ext i; exact (hg i).1
      change G.IsIndepSet {i : Fin n | g i = .none}; rwa [heqA]
    have hg_mem : toLex g ∈ validLexSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_valid⟩
    refine ⟨ι.symm ⟨toLex g, hg_mem⟩, ?_⟩
    change toSet (ofLex (ι (ι.symm ⟨toLex g, hg_mem⟩)).1) = S
    rw [ι.apply_symm_apply, Subtype.coe_mk, ofLex_toLex]
    ext (i | ⟨i, y⟩)
    · exact (hg i).1
    · simp only [toSet, Set.mem_ofPred_eq]
      refine ⟨fun ⟨r, hr, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
      · have hEq := (hg i).2 r hr
        have hy_set : y ∈ {w : W i | Sum.inr ⟨i, w⟩ ∈ S} := by rw [← hEq]; exact hy
        exact hy_set
      · by_cases hiS : i ∈ Sum.inl ⁻¹' S
        · exact False.elim (hAempty i hiS y hy)
        · have hnot : g i ≠ .none := fun h ↦ hiS ((hg i).1.mp h)
          cases hgi : g i with
          | none => exact False.elim (hnot hgi)
          | some r => refine ⟨r, rfl, ?_⟩; rw [(hg i).2 r hgi]; exact hy
  · have hlt : (ι a).1 < (ι b).1 := ι.strictMono hab
    let g₁ : Tuple := ofLex (ι a).1
    let g₂ : Tuple := ofLex (ι b).1
    obtain ⟨i₀, _, hi₀_lt⟩ := (hlt : Pi.Lex (· < ·) (· < ·) g₁ g₂)
    have hi₀_lt' : g₁ i₀ < g₂ i₀ := hi₀_lt
    have hval₂ : isValid g₂ := (Finset.mem_filter.mp (ι b).2).2
    cases hg₁ : g₁ i₀ with
    | none =>
      rw [hg₁] at hi₀_lt'
      have hnot : ¬ (CoronaCoord.none < g₂ i₀) := by
        cases g₂ i₀ with
        | none => exact lt_irrefl _
        | some r => exact not_lt_of_gt (coronaCoord_some_lt_none r)
      exact False.elim (hnot hi₀_lt')
    | some r₁ =>
      cases hg₂ : g₂ i₀ with
      | some r₂ =>
        rw [hg₁, hg₂, coronaCoord_lt_some_iff] at hi₀_lt'
        obtain ⟨v, ⟨hv₂, hv₁⟩, r'', hr''_lt, hdiff⟩ := (hF i₀).2.2.2 hi₀_lt'
        let g₃ : Tuple := Function.update g₂ i₀ (.some r'')
        have hg₃_valid : isValid g₃ := by
          have heq_none : {i : Fin n | g₃ i = .none} = {i : Fin n | g₂ i = .none} := by
            ext i; by_cases hxi : i = i₀
            · subst hxi; simp [g₃, hg₂]
            · simp [g₃, hxi]
          change G.IsIndepSet {i : Fin n | g₃ i = .none}; rw [heq_none]; exact hval₂
        have hg₃_mem : toLex g₃ ∈ validLexSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₃_valid⟩
        let c : Fin M := ι.symm ⟨toLex g₃, hg₃_mem⟩
        have hcb : c < b := by
          rw [← ι.lt_iff_lt, ι.apply_symm_apply]
          refine ⟨i₀, fun j hj ↦ ?_, ?_⟩
          · change Function.update g₂ i₀ (.some r'') j = g₂ j
            exact Function.update_of_ne hj.ne _ _
          · change Function.update g₂ i₀ (.some r'') i₀ < g₂ i₀
            rw [Function.update_self, hg₂]; exact coronaCoord_lt_some_iff.mpr hr''_lt
        have hKc : K c = toSet g₃ := by
          change toSet (ofLex (ι (ι.symm ⟨toLex g₃, hg₃_mem⟩)).1) = toSet g₃
          rw [ι.apply_symm_apply]; rfl
        refine ⟨Sum.inr ⟨i₀, v⟩, ?_, c, hcb, ?_⟩
        · simp only [K, Set.mem_sdiff, toSet, Set.mem_ofPred_eq]
          refine ⟨⟨r₂, hg₂, hv₂⟩, fun ⟨r, hr, hvr⟩ ↦ ?_⟩
          change g₁ i₀ = .some r at hr; rw [hg₁] at hr; cases hr; exact hv₁ hvr
        · rw [hKc]
          ext (i | ⟨i, y⟩)
          · by_cases hxi : i = i₀
            · subst hxi
              simp only [K, toSet, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
                reduceCtorEq, iff_false, not_and]
              intro h; change g₂ i = .none at h; rw [hg₂] at h; cases h
            · simp only [K, toSet, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
                reduceCtorEq, iff_false, not_and, not_not]
              change g₂ i = .none → g₃ i = .none; simp [g₃, hxi]
          · by_cases hxi : i = i₀
            · subst hxi
              simp only [K, toSet, Set.mem_sdiff, Set.mem_ofPred_eq,
                Set.mem_singleton_iff, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
              constructor
              · rintro ⟨⟨r, hr, hy₂⟩, hnot⟩
                change g₂ i = .some r at hr; rw [hg₂] at hr; cases hr
                have hy_not : y ∉ F i r'' := fun hy'' ↦ hnot ⟨r'', Function.update_self _ _ _, hy''⟩
                have hm : y ∈ F i r₂ \ F i r'' := ⟨hy₂, hy_not⟩
                rw [hdiff, Set.mem_singleton_iff] at hm; exact hm
              · intro hy_eq; subst hy_eq
                have hm : y ∈ F i r₂ \ F i r'' := by rw [hdiff]; exact Set.mem_singleton _
                refine ⟨⟨r₂, hg₂, hm.1⟩, fun ⟨r, hr, hy⟩ ↦ ?_⟩
                change Function.update g₂ i (.some r'') i = .some r at hr
                rw [Function.update_self] at hr; cases hr; exact hm.2 hy
            · simp only [K, toSet, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
                Sum.inr.injEq, Sigma.mk.inj_iff, hxi, false_and, iff_false, not_and, not_not]
              rintro ⟨r, hr, hy⟩
              have hne' : ¬ (i = i₀) := hxi
              exact ⟨r, by simpa only [g₃, Function.update_of_ne hne'] using hr, hy⟩
      | none =>
        let g₃ : Tuple := Function.update g₂ i₀ (.some r₁)
        have hg₃_valid : isValid g₃ := by
          have hsub : {i : Fin n | g₃ i = .none} ⊆ {i : Fin n | g₂ i = .none} := fun i hi ↦ by
            by_cases hxi : i = i₀
            · subst hxi; simp only [g₃, Function.update_self, Set.mem_ofPred_eq] at hi; cases hi
            · simpa [g₃, hxi] using hi
          exact hval₂.mono hsub
        have hg₃_mem : toLex g₃ ∈ validLexSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₃_valid⟩
        let c : Fin M := ι.symm ⟨toLex g₃, hg₃_mem⟩
        have hcb : c < b := by
          rw [← ι.lt_iff_lt, ι.apply_symm_apply]
          refine ⟨i₀, fun j hj ↦ ?_, ?_⟩
          · change Function.update g₂ i₀ (.some r₁) j = g₂ j
            exact Function.update_of_ne hj.ne _ _
          · change Function.update g₂ i₀ (.some r₁) i₀ < g₂ i₀
            rw [Function.update_self, hg₂]; exact coronaCoord_some_lt_none r₁
        have hKc : K c = toSet g₃ := by
          change toSet (ofLex (ι (ι.symm ⟨toLex g₃, hg₃_mem⟩)).1) = toSet g₃
          rw [ι.apply_symm_apply]; rfl
        refine ⟨Sum.inl i₀, ?_, c, hcb, ?_⟩
        · simp only [K, Set.mem_sdiff, toSet, Set.mem_ofPred_eq]
          change g₂ i₀ = .none ∧ ¬ g₁ i₀ = .none; rw [hg₂, hg₁]; exact ⟨rfl, fun h ↦ by cases h⟩
        · rw [hKc]
          ext (i | ⟨i, y⟩)
          · by_cases hxi : i = i₀
            · subst hxi
              simp only [K, toSet, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
              change (g₂ i = .none ∧ ¬ Function.update g₂ i (.some r₁) i = .none) ↔ True
              rw [hg₂, Function.update_self]
              exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨rfl, fun h ↦ by cases h⟩⟩
            · simp only [K, toSet, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
                Sum.inl.injEq, hxi, iff_false, not_and, not_not]
              change g₂ i = .none → g₃ i = .none; simp [g₃, hxi]
          · by_cases hxi : i = i₀
            · subst hxi
              simp only [K, toSet, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
                reduceCtorEq, iff_false, not_and]
              rintro ⟨r, hr, _⟩; change g₂ i = .some r at hr; rw [hg₂] at hr; cases hr
            · simp only [K, toSet, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
                reduceCtorEq, iff_false, not_and, not_not]
              rintro ⟨r, hr, hy⟩
              have hne' : ¬ (i = i₀) := hxi
              exact ⟨r, by simpa only [g₃, Function.update_of_ne hne'] using hr, hy⟩

private def isoFamilyCoronaOfEquiv {V : Type u} {W : V → Type v} {n : ℕ} (e : Fin n ≃ V)
    (G : SimpleGraph V) (H : ∀ x : V, SimpleGraph (W x)) :
    familyCorona (G.comap e) (fun i ↦ H (e i)) ≃g familyCorona G H where
  toEquiv :=
    { toFun := fun | .inl i => .inl (e i) | .inr ⟨i, y⟩ => .inr ⟨e i, y⟩
      invFun := fun
        | .inl x => .inl (e.symm x)
        | .inr ⟨x, y⟩ => .inr ⟨e.symm x, (e.apply_symm_apply x).symm ▸ y⟩
      left_inv := fun
        | .inl i => by simp
        | .inr ⟨i, y⟩ => by
          refine congrArg Sum.inr (Sigma.ext (e.symm_apply_apply i) ?_)
          exact eqRec_heq_iff.mpr HEq.rfl
      right_inv := fun
        | .inl x => by simp
        | .inr ⟨x, y⟩ => by
          refine congrArg Sum.inr (Sigma.ext (e.apply_symm_apply x) ?_)
          exact eqRec_heq_iff.mpr HEq.rfl }
  map_rel_iff' := by
    rintro (i₁ | ⟨i₁, y₁⟩) (i₂ | ⟨i₂, y₂⟩)
    · simp [familyCorona_adj_inl_inl]
    · exact ⟨fun h ↦ e.injective h, fun h ↦ congrArg e h⟩
    · exact ⟨fun h ↦ e.injective h, fun h ↦ congrArg e h⟩
    · simp only [familyCorona_adj_inr_inr, Equiv.coe_fn_mk]
      exact ⟨fun ⟨heq, hadj⟩ ↦ by
        have h : i₁ = i₂ := e.injective heq; subst h; exact ⟨rfl, hadj⟩,
        fun ⟨heq, hadj⟩ ↦ by subst heq; exact ⟨rfl, hadj⟩⟩

/-- For finite graphs `H x` on nonempty vertex types `W x`, `familyCorona G H` is shellable if and
only if each `H x` is shellable. -/
theorem isShellableGraph_familyCorona_iff {V : Type u} {W : V → Type v} [Finite V]
    [∀ x, Finite (W x)] [∀ x, Nonempty (W x)] {G : SimpleGraph V}
    {H : ∀ x : V, SimpleGraph (W x)} :
    IsShellableGraph (familyCorona G H) ↔ ∀ x : V, IsShellableGraph (H x) := by
  refine ⟨fun hR x ↦ ?_, fun hSh ↦ ?_⟩
  · have hR' := (Iso.isShellableGraph_iff (familyCoronaIsoRootedProd G H)).mp hR
    have hJ : IsShellableGraph ((⊤ : SimpleGraph Unit).join (H x)) := by
      refine isShellableGraph_of_rootedProd hR' fun z _ hiso ↦ ?_
      obtain ⟨w₀⟩ := ‹∀ z, Nonempty (W z)› z
      exact hiso (.inr w₀) (SimpleGraph.join_adj_inl_inr () w₀)
    exact (isShellableGraph_join_iff.mp hJ).2.1
  · classical
    let e : Fin (Nat.card V) ≃ V := (Finite.equivFin V).symm
    have hfin := isShellableGraph_familyCorona_of_forall_fin (G := G.comap e)
      (H := fun i ↦ H (e i)) (fun i ↦ hSh (e i))
    exact (Iso.isShellableGraph_iff (isoFamilyCoronaOfEquiv e G H)).mp hfin

/-- For finite graphs `H x` on nonempty vertex types `W x` and any field `K`, `familyCorona G H`
is Cohen–Macaulay over `K` if and only if `H x = ⊤` for every `x : V`. -/
theorem isCohenMacaulayGraph_familyCorona_iff (K : Type*) [Field K] {V : Type u}
    {W : V → Type v} [Finite V] [∀ x, Finite (W x)] [∀ x, Nonempty (W x)]
    {G : SimpleGraph V} {H : ∀ x : V, SimpleGraph (W x)} :
    IsCohenMacaulayGraph K (familyCorona G H) ↔ ∀ x : V, H x = ⊤ := by
  classical
  constructor
  · intro hCM x
    have hUnm := hCM.isUnmixedGraph
    obtain ⟨A, hxA, hA⟩ := exists_maximal_isIndepSet_superset (G := G) (Set.pairwise_singleton x _)
    have hxA' : x ∈ A := hxA (Set.mem_singleton x)
    choose B_fib hB_fib using fun z : V ↦
      exists_maximal_isIndepSet_superset (G := H z) (Set.pairwise_empty _)
    let K₀ : Set (V ⊕ (Σ z : V, W z)) :=
      {p | match p with
        | .inl z => z ∈ A \ {x}
        | .inr ⟨z, y⟩ => z ≠ x ∧ z ∉ A ∧ y ∈ B_fib z}
    let K₁ : Set (V ⊕ (Σ z : V, W z)) := insert (.inl x) K₀
    have hK₁_pre : Sum.inl ⁻¹' K₁ = A := by
      ext z; by_cases hzx : z = x <;> simp [K₁, K₀, hzx, hxA']
    have hK₁_max : Maximal (familyCorona G H).IsIndepSet K₁ := by
      rw [maximal_isIndepSet_familyCorona_iff, hK₁_pre]
      refine ⟨hA.prop, fun z hzA y hyK ↦ ?_, fun z hzA ↦ ?_⟩
      · rcases hyK with h | hyK₀
        · exact Sum.inl_ne_inr h.symm
        · exact hyK₀.2.1 hzA
      · have hzx : z ≠ x := fun h ↦ hzA (h ▸ hxA')
        have hfib : {y : W z | Sum.inr ⟨z, y⟩ ∈ K₁} = B_fib z := by
          ext y; simp [K₁, K₀, hzx, hzA]
        rw [hfib]; exact (hB_fib z).2
    ext a b
    refine ⟨fun hadj ↦ (SimpleGraph.top_adj a b).mpr hadj.ne, fun htop ↦ ?_⟩
    by_contra hna
    have hab : a ≠ b := (SimpleGraph.top_adj a b).mp htop
    have hind_ab : (H x).IsIndepSet ({a, b} : Set (W x)) := by
      rintro u (rfl | rfl) v (rfl | rfl) huv hadj
      · exact huv rfl
      · exact hna hadj
      · exact hna hadj.symm
      · exact huv rfl
    obtain ⟨Bx, hsubBx, hBx_max⟩ := exists_maximal_isIndepSet_superset hind_ab
    let K₂ : Set (V ⊕ (Σ z : V, W z)) :=
      K₀ ∪ (fun y : W x ↦ Sum.inr (⟨x, y⟩ : Σ z : V, W z)) '' Bx
    have hK₂_pre : Sum.inl ⁻¹' K₂ = A \ {x} := by ext z; simp [K₂, K₀]
    have hK₂_max : Maximal (familyCorona G H).IsIndepSet K₂ := by
      rw [maximal_isIndepSet_familyCorona_iff, hK₂_pre]
      refine ⟨hA.prop.mono Set.sdiff_subset, fun z ⟨hzA, hzx⟩ y hyK ↦ ?_, fun z hzAx ↦ ?_⟩
      · rcases hyK with hyK₀ | ⟨_, _, heq⟩
        · exact hyK₀.2.1 hzA
        · exact hzx (Sigma.ext_iff.mp (Sum.inr.inj heq)).1.symm
      · by_cases hzx : z = x
        · subst hzx
          have hfib : {y : W z | Sum.inr ⟨z, y⟩ ∈ K₂} = Bx := by
            ext y; simp only [K₂, K₀, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, ne_eq,
              not_true_eq_false, false_and, false_or, Sum.inr.injEq, Sigma.mk.inj_iff,
              heq_eq_eq, true_and, exists_eq_right]
          rw [hfib]; exact hBx_max
        · have hzA : z ∉ A := fun h ↦ hzAx ⟨h, hzx⟩
          have hfib : {y : W z | Sum.inr ⟨z, y⟩ ∈ K₂} = B_fib z := by
            ext y
            simp only [K₂, K₀, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Sum.inr.injEq]
            exact ⟨fun h ↦ h.elim (fun ⟨_, _, hy⟩ ↦ hy)
              (fun ⟨_, _, heq⟩ ↦ False.elim (hzx (Sigma.ext_iff.mp heq).1.symm)),
              fun hy ↦ Or.inl ⟨hzx, hzA, hy⟩⟩
          rw [hfib]; exact (hB_fib z).2
    have hnot_K₀ : Sum.inl x ∉ K₀ := by simp [K₀]
    have hdisj : Disjoint K₀ ((fun y : W x ↦ Sum.inr (⟨x, y⟩ : Σ z : V, W z)) '' Bx) := by
      rw [Set.disjoint_left]; rintro p hp ⟨y, _, rfl⟩; exact hp.1 rfl
    have heq_card := isUnmixedGraph_iff.mp hUnm hK₁_max hK₂_max
    have h1 : K₁.ncard = K₀.ncard + 1 := Set.ncard_insert_of_notMem hnot_K₀ (Set.toFinite K₀)
    have h2 : K₂.ncard = K₀.ncard + Bx.ncard := by
      rw [Set.ncard_union_eq hdisj (Set.toFinite K₀) ((Set.toFinite Bx).image _),
        Set.ncard_image_of_injective _ fun y₁ y₂ h ↦
          eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj h)).2]
    have hBx1 : Bx.ncard = 1 := by omega
    have h2le : 2 ≤ Bx.ncard := by
      rw [← Set.ncard_pair hab]; exact Set.ncard_le_ncard hsubBx (Set.toFinite Bx)
    omega
  · intro htop
    have hSh : IsShellableGraph (familyCorona G H) :=
      isShellableGraph_familyCorona_iff.mpr fun x ↦ (htop x).symm ▸ isShellableGraph_top
    have hUnm : IsUnmixedGraph (familyCorona G H) := by
      rw [isUnmixedGraph_iff]
      have hcard : ∀ {S : Set (V ⊕ (Σ x : V, W x))},
          Maximal (familyCorona G H).IsIndepSet S → S.ncard = Nat.card V := by
        intro S hS
        obtain ⟨hAind, hAempty, hFmax⟩ := maximal_isIndepSet_familyCorona_iff.mp hS
        let A : Set V := Sum.inl ⁻¹' S
        have hchoice : ∀ x : V, ∃ z : V ⊕ (Σ x : V, W x),
            z ∈ S ∧ (z = .inl x ∨ ∃ y : W x, z = .inr ⟨x, y⟩) := by
          intro x
          by_cases hxA : x ∈ A
          · exact ⟨.inl x, hxA, Or.inl rfl⟩
          · have hmax' : Maximal (⊤ : SimpleGraph (W x)).IsIndepSet
                {y : W x | Sum.inr ⟨x, y⟩ ∈ S} := (htop x) ▸ hFmax x hxA
            obtain ⟨y, hy⟩ := eq_singleton_of_maximal_isIndepSet_top hmax'
            have hyS : y ∈ {y : W x | Sum.inr ⟨x, y⟩ ∈ S} := by rw [hy]; exact rfl
            exact ⟨.inr ⟨x, y⟩, hyS, Or.inr ⟨y, rfl⟩⟩
        choose f hf using hchoice
        have hS_eq : S = Set.range f := by
          ext z
          refine ⟨fun hz ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ (hf x).1⟩
          rcases z with x | ⟨x, y⟩
          · refine ⟨x, ?_⟩
            rcases (hf x).2 with h | ⟨y', h⟩
            · exact h
            · exact False.elim (hAempty x hz y' (h ▸ (hf x).1))
          · refine ⟨x, ?_⟩
            by_cases hxA : x ∈ A
            · exact False.elim (hAempty x hxA y hz)
            · rcases (hf x).2 with h | ⟨y', h⟩
              · exact False.elim (hxA (by change Sum.inl x ∈ S; rw [← h]; exact (hf x).1))
              · have hmax' : Maximal (⊤ : SimpleGraph (W x)).IsIndepSet
                    {w : W x | Sum.inr ⟨x, w⟩ ∈ S} := (htop x) ▸ hFmax x hxA
                obtain ⟨y₀, hy₀⟩ := eq_singleton_of_maximal_isIndepSet_top hmax'
                have hy_mem : y ∈ ({y₀} : Set (W x)) := by rw [← hy₀]; exact hz
                have hy'_mem : y' ∈ ({y₀} : Set (W x)) := by
                  rw [← hy₀]; change Sum.inr ⟨x, y'⟩ ∈ S; rw [← h]; exact (hf x).1
                rw [Set.mem_singleton_iff] at hy_mem hy'_mem
                rw [h, hy_mem, hy'_mem]
        have hf_inj : Function.Injective f := by
          intro x₁ x₂ heq
          rcases (hf x₁).2 with h₁ | ⟨_, h₁⟩ <;> rcases (hf x₂).2 with h₂ | ⟨_, h₂⟩
          · exact Sum.inl.inj (h₁.symm.trans (heq.trans h₂))
          · exact False.elim (Sum.inl_ne_inr (h₁.symm.trans (heq.trans h₂)))
          · exact False.elim (Sum.inl_ne_inr (h₂.symm.trans (heq.symm.trans h₁)))
          · exact (Sigma.ext_iff.mp (Sum.inr.inj (h₁.symm.trans (heq.trans h₂)))).1
        rw [hS_eq, Set.ncard_range_of_injective hf_inj]
      intro S T hS hT; rw [hcard hS, hcard hT]
    exact hUnm.isCohenMacaulayGraph_of_isShellableGraph K hSh

/-- For finite `G` on nonempty `V` and finite `H₀` on nonempty `W`, `G.corona H₀` is vertex
decomposable if and only if `H₀` is vertex decomposable. -/
theorem isVertexDecomposable_corona_iff {V : Type u} {W : Type v} [Finite V] [Nonempty V]
    [Finite W] [Nonempty W] {G : SimpleGraph V} {H₀ : SimpleGraph W} :
    IsVertexDecomposable (G.corona H₀) ↔ IsVertexDecomposable H₀ := by
  rw [← Iso.isVertexDecomposable_iff (familyCoronaConstIso G H₀),
    isVertexDecomposable_familyCorona_iff]
  exact ⟨fun h ↦ h ‹Nonempty V›.some, fun h _ ↦ h⟩

/-- For finite `G` on nonempty `V` and finite `H₀` on nonempty `W`, `G.corona H₀` is shellable if
and only if `H₀` is shellable. -/
theorem isShellableGraph_corona_iff {V : Type u} {W : Type v} [Finite V] [Nonempty V] [Finite W]
    [Nonempty W] {G : SimpleGraph V} {H₀ : SimpleGraph W} :
    IsShellableGraph (G.corona H₀) ↔ IsShellableGraph H₀ := by
  rw [← Iso.isShellableGraph_iff (familyCoronaConstIso G H₀),
    isShellableGraph_familyCorona_iff]
  exact ⟨fun h ↦ h ‹Nonempty V›.some, fun h _ ↦ h⟩

/-- For finite `G` on nonempty `V`, finite `H₀` on nonempty `W`, and any field `K`, `G.corona H₀`
is Cohen–Macaulay over `K` if and only if `H₀ = ⊤`. -/
theorem isCohenMacaulayGraph_corona_iff (K : Type*) [Field K] {V : Type u} {W : Type v}
    [Finite V] [Nonempty V] [Finite W] [Nonempty W] {G : SimpleGraph V} {H₀ : SimpleGraph W} :
    IsCohenMacaulayGraph K (G.corona H₀) ↔ H₀ = ⊤ := by
  rw [← Iso.isCohenMacaulayGraph_iff (R := K) (familyCoronaConstIso G H₀),
    isCohenMacaulayGraph_familyCorona_iff]
  exact ⟨fun h ↦ h ‹Nonempty V›.some, fun h _ ↦ h⟩

end Corona

end Papers.arxiv_2306_07354

end
