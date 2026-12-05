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

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2306_07354.CyclesChordal
public import Papers.arxiv_2306_07354.CohenMacaulay

import PaperLib.Combinatorics.SimpleGraph.SpacingCoarsening

/-!
# Cartesian Products of Graphs

This module formalizes Section 2.5 (Cartesian product $G \square H$) of Fahimeh Khosh-Ahang Ghasr's
*"Vertex decomposability, shellability and Cohen-Macaulayness of graphs upon graph operations"*
(`arXiv:2306.07354v1`), proved under standard Lean axioms.

1. **Prism graphs $K_m \square K_2$ ($m \ge 3$)**:
   Every maximal independent set of $K_m \square K_2$ meets each copy of $K_m$ in one vertex, hence
   has cardinality $2$ (`isUnmixedGraph_top_boxProd_two`). By induction on $m \ge 3$—checking the
   base case $K_3 \square K_2$ via the house-graph deletion $(K_3 \square K_2) \setminus (0, 0)$
   and shedding $(0, 0)$ followed by $(0, 1)$ in the inductive step—$K_m \square K_2$ is vertex
   decomposable (`isVertexDecomposable_top_boxProd_two`) and hence Cohen–Macaulay over every field
   (`isCohenMacaulayGraph_top_boxProd_two`), along with type-polymorphic transfers for
   `(⊤ : SimpleGraph V) □ (⊤ : SimpleGraph W)` when `3 ≤ Nat.card V` and `Nat.card W = 2`.
2. **Shedding vertices and vertex decomposability obstructions for $G \square H$**:
   If $(x, y)$ is a shedding vertex of $G \square H$, then $x$ is a shedding vertex of $G$ or $y$
   is a shedding vertex of $H$ (`isSheddingVertex_boxProd_imp`). Consequently, if $G$ and $H$ have
   no isolated vertices and the neighborhood of every shedding vertex in $G$ and in $H$ is
   independent, then $G \square H$ has no shedding vertex (`not_isSheddingVertex_boxProd`) and is
   not vertex decomposable (`not_isVertexDecomposable_boxProd`).
3. **Triangle-freeness, girth, and Cartesian products of cycles**:
   If $G$ and $H$ are $C_3$-free with no isolated vertices, then $G \square H$ is not vertex
   decomposable (`not_isVertexDecomposable_boxProd_of_isCycleFree_three`); hence vertex
   decomposability of $G \square H$ forces $\min\{\mathrm{girth}\,G, \mathrm{girth}\,H\} = 3$
   (`min_egirth_eq_three_of_isVertexDecomposable_boxProd`,
   `girth_eq_three_or_girth_eq_three_of_isVertexDecomposable_boxProd`). Specializing to
   $C_n \square C_m$ ($n, m \ge 3$) and constructing maximal independent sets of distinct sizes
   when $n, m \ge 4$ (`not_isUnmixedGraph_cycleGraph_boxProd`) shows that if $C_n \square C_m$ is
   vertex decomposable or Cohen–Macaulay, then $n = 3$ or $m = 3$
   (`eq_three_or_eq_three_of_cycleGraph_boxProd`).

## Main declarations

- `Papers.arxiv_2306_07354.isUnmixedGraph_top_boxProd_two`,
  `Papers.arxiv_2306_07354.isVertexDecomposable_top_boxProd_two`,
  `Papers.arxiv_2306_07354.isCohenMacaulayGraph_top_boxProd_two`,
  `Papers.arxiv_2306_07354.top_boxProd_two_unmixed_vertexDecomposable_cohenMacaulay`.
- `Papers.arxiv_2306_07354.isUnmixedGraph_top_boxProd_of_card_eq_two`,
  `Papers.arxiv_2306_07354.isVertexDecomposable_top_boxProd_of_card_eq_two`,
  `Papers.arxiv_2306_07354.isCohenMacaulayGraph_top_boxProd_of_card_eq_two`.
- `Papers.arxiv_2306_07354.isSheddingVertex_boxProd_imp`.
- `Papers.arxiv_2306_07354.not_isSheddingVertex_boxProd`,
  `Papers.arxiv_2306_07354.not_isVertexDecomposable_boxProd`.
- `Papers.arxiv_2306_07354.not_isVertexDecomposable_boxProd_of_isCycleFree_three`,
  `Papers.arxiv_2306_07354.min_egirth_eq_three_of_isVertexDecomposable_boxProd`,
  `Papers.arxiv_2306_07354.girth_eq_three_or_girth_eq_three_of_isVertexDecomposable_boxProd`.
- `Papers.arxiv_2306_07354.not_isUnmixedGraph_cycleGraph_boxProd`,
  `Papers.arxiv_2306_07354.eq_three_or_eq_three_of_isVertexDecomposable_cycleGraph_boxProd`,
  `Papers.arxiv_2306_07354.eq_three_or_eq_three_of_isCohenMacaulayGraph_cycleGraph_boxProd`,
  `Papers.arxiv_2306_07354.eq_three_or_eq_three_of_cycleGraph_boxProd`.

## Source correspondence

- Section 2.5, Proposition 2.8 (`arXiv:2306.07354v1`):
  `isUnmixedGraph_top_boxProd_two`, `isVertexDecomposable_top_boxProd_two`,
  `isCohenMacaulayGraph_top_boxProd_two`,
  `top_boxProd_two_unmixed_vertexDecomposable_cohenMacaulay`.
- Section 2.5, Lemma 2.9 (`arXiv:2306.07354v1`): `isSheddingVertex_boxProd_imp`.
- Section 2.5, Proposition 2.10 (`arXiv:2306.07354v1`): `not_isSheddingVertex_boxProd`,
  `not_isVertexDecomposable_boxProd`.
- Section 2.5, Corollary 2.11 (`arXiv:2306.07354v1`):
  `not_isVertexDecomposable_boxProd_of_isCycleFree_three`,
  `min_egirth_eq_three_of_isVertexDecomposable_boxProd`,
  `girth_eq_three_or_girth_eq_three_of_isVertexDecomposable_boxProd`.
- Section 2.5, Corollary 2.12 on $C_n \square C_m$ (`arXiv:2306.07354v1`, lines 347–349):
  `not_isUnmixedGraph_cycleGraph_boxProd`,
  `eq_three_or_eq_three_of_isVertexDecomposable_cycleGraph_boxProd`,
  `eq_three_or_eq_three_of_isCohenMacaulayGraph_cycleGraph_boxProd`,
  `eq_three_or_eq_three_of_cycleGraph_boxProd`.
-/

public section

namespace Papers.arxiv_2306_07354

/-! ### 1. Private Combinatorial and Algebraic Helpers -/

section Helpers

private lemma exists_maximal_indepSet_superset_of_finite {α : Type*} [Finite α]
    {K : SimpleGraph α} {U : Set α} {S : Set ↥U}
    (hS : (K.induce U).IsIndepSet S) :
    ∃ M : Set ↥U, S ⊆ M ∧ Maximal (K.induce U).IsIndepSet M := by
  let 𝒜 : Set (Set ↥U) := {A | S ⊆ A ∧ (K.induce U).IsIndepSet A}
  obtain ⟨M, ⟨hSM, hMind⟩, hMmax⟩ :=
    (Set.toFinite 𝒜).exists_maximalFor id 𝒜 ⟨S, Set.Subset.rfl, hS⟩
  exact ⟨M, hSM, hMind, fun T hT hMT ↦ hMmax ⟨hSM.trans hMT, hT⟩ hMT⟩

private lemma not_isSheddingVertex_of_dominating_indepSet {α : Type*} [Finite α]
    {K : SimpleGraph α} {v : α} {S : Set α}
    (hS_sub : S ⊆ (K.closedNeighborSet v)ᶜ)
    (hS_ind : K.IsIndepSet S)
    (hS_dom : ∀ w ∈ K.neighborSet v, ∃ u ∈ S, K.Adj u w) :
    ¬ IsSheddingVertex K v := by
  intro hv
  obtain ⟨M, hSM, hMmax⟩ :=
    exists_maximal_indepSet_superset_of_finite (isIndepSet_induce_preimage hS_ind)
  obtain ⟨w, hwNv, hno⟩ := isSheddingVertex_iff_exists_adj_of_subtype.mp hv M hMmax
  obtain ⟨u, huS, huw⟩ := hS_dom w hwNv
  exact hno ⟨u, hS_sub huS⟩ (hSM huS) huw

private lemma exists_dominating_indepSet_of_not_isSheddingVertex {α : Type*}
    {K : SimpleGraph α} {v : α} (hv : ¬ IsSheddingVertex K v) :
    ∃ S : Set α, S ⊆ (K.closedNeighborSet v)ᶜ ∧ K.IsIndepSet S ∧
      ∀ w ∈ K.neighborSet v, ∃ u ∈ S, K.Adj u w := by
  rw [isSheddingVertex_iff] at hv
  push Not at hv
  obtain ⟨S, hS_sub, hS_ind, hdom⟩ := hv
  refine ⟨S, hS_sub, hS_ind, fun w hw ↦ ?_⟩
  exact hdom w (K.ne_of_adj hw.symm) fun hwS ↦ hS_sub hwS (Or.inr hw)

private lemma eq_bot_or_exists_shedding_of_isVertexDecomposable {α : Type*}
    {K : SimpleGraph α} (hVD : IsVertexDecomposable K) :
    K = ⊥ ∨ ∃ v : α, IsSheddingVertex K v := by
  cases hVD with
  | of_bot => exact Or.inl rfl
  | of_shedding v hv _ _ => exact Or.inr ⟨v, hv⟩

private lemma isCohenMacaulayGraph_of_isUnmixedGraph_of_isShellableGraph
    (K : Type*) [Field K] {V : Type*} [Finite V] {G : SimpleGraph V}
    (hUnm : IsUnmixedGraph G) (hShell : IsShellableGraph G) :
    IsCohenMacaulayGraph K G := by
  rw [isUnmixedGraph_iff] at hUnm
  rw [isShellableGraph_iff] at hShell
  obtain ⟨m, F, hFacet, hInj, hSurj, hExch⟩ := hShell
  have hFacIff : ∀ S : Set V, G.indepLowerSet.IsFacet S ↔ Maximal G.IsIndepSet S := fun S ↦ by
    rw [LowerSet.isFacet_iff_eq, maximal_iff]
    exact and_congr SimpleGraph.mem_indepLowerSet_iff
      (forall_congr' fun _ ↦ imp_congr SimpleGraph.mem_indepLowerSet_iff
        (imp_congr_right fun _ ↦ eq_comm))
  let F' : Fin m → Finset V := fun i ↦ (F i).toFinite.toFinset
  have hF'coe : ∀ i : Fin m, (F' i : Set V) = F i := fun i ↦ Set.Finite.coe_toFinset _
  refine isCohenMacaulayGraph_of_pure_facets K hUnm ⟨m, F', fun i ↦ ?_, fun i j hij ↦ ?_,
    fun A hA ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [hF'coe i, hFacIff]
    exact hFacet i
  · apply hInj
    rw [← hF'coe i, ← hF'coe j, hij]
  · obtain ⟨i, hi⟩ := hSurj (A : Set V) ((hFacIff _).mp hA)
    refine ⟨i, Finset.coe_injective ?_⟩
    rw [hF'coe i, hi]
  · obtain ⟨v, hv, l, hlj, hdiff⟩ := hExch hij
    refine ⟨v, ?_, l, hlj, ?_⟩
    · rwa [hF'coe j, hF'coe i]
    · rwa [hF'coe j, hF'coe l]

end Helpers

/-! ### 2. Unmixedness, Vertex Decomposability, and Cohen–Macaulayness of $K_m \square K_2$ -/

section PrismCompleteTwo

universe u v

private lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  revert b; decide

private lemma fin3_prod_fin2_cases (p : Fin 3 × Fin 2) :
    p = (0, 0) ∨ p = (1, 0) ∨ p = (2, 0) ∨ p = (0, 1) ∨ p = (1, 1) ∨ p = (2, 1) := by
  revert p; decide

private lemma ncard_eq_two_of_maximal_top_boxProd_two {m : ℕ} (hm : 3 ≤ m)
    {S : Set (Fin m × Fin 2)}
    (hS : Maximal ((⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin 2))).IsIndepSet S) :
    S.ncard = 2 := by
  obtain ⟨hS_ind, hS_dom⟩ := SimpleGraph.maximal_isIndepSet_iff_forall_exists_adj.mp hS
  have hinj : Set.InjOn Prod.snd S := by
    intro p hp q hq hsnd
    by_contra hpq
    have hf : p.1 ≠ q.1 := fun h ↦ hpq (Prod.ext h hsnd)
    exact hS_ind hp hq hpq (Or.inl ⟨(SimpleGraph.top_adj p.1 q.1).mpr hf, hsnd⟩)
  have hsurj : Prod.snd '' S = Set.univ := by
    refine Set.eq_univ_of_forall fun b ↦ ?_
    by_contra hb
    rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · let w : Fin m × Fin 2 := (⟨0, by omega⟩, b)
      obtain ⟨u, hu, _⟩ := hS_dom w (Set.notMem_empty w)
      exact hu
    · have hp₀_ne : p₀.2 ≠ b := fun h ↦ hb ⟨p₀, hp₀, h⟩
      have hS_eq : ∀ p ∈ S, p = p₀ := by
        intro p hp
        have hp_ne : p.2 ≠ b := fun h ↦ hb ⟨p, hp, h⟩
        have hsnd : p.2 = p₀.2 := by
          rcases fin2_cases p.2 with h1 | h1 <;>
            rcases fin2_cases p₀.2 with h2 | h2 <;>
              rcases fin2_cases b with h3 | h3
          all_goals first | exact h1.trans h2.symm | exact False.elim (hp_ne (h1.trans h3.symm)) |
            exact False.elim (hp₀_ne (h2.trans h3.symm))
        exact hinj hp hp₀ hsnd
      let i₁ : Fin m := if p₀.1 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hi₁ : p₀.1 ≠ i₁ := by
        dsimp only [i₁]
        split_ifs with h0
        · rw [h0]; exact fun h ↦ by have := congrArg Fin.val h; simp at this
        · exact h0
      have hwS : (i₁, b) ∉ S := fun hw ↦ hb ⟨(i₁, b), hw, rfl⟩
      obtain ⟨p, hp, hadj⟩ := hS_dom (i₁, b) hwS
      rw [hS_eq p hp] at hadj
      rcases hadj with ⟨_, hsnd⟩ | ⟨_, hfst⟩
      · exact hp₀_ne hsnd
      · exact hi₁ hfst
  have hcard : (Prod.snd '' S).ncard = 2 := by
    rw [hsurj, Set.ncard_univ, Nat.card_fin]
  rwa [hinj.ncard_image] at hcard

/-- For every integer $m \ge 3$, the prism graph $K_m \square K_2$ is unmixed. -/
theorem isUnmixedGraph_top_boxProd_two {m : ℕ} (hm : 3 ≤ m) :
    IsUnmixedGraph ((⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin 2))) := by
  rw [isUnmixedGraph_iff]
  intro S T hS hT
  rw [ncard_eq_two_of_maximal_top_boxProd_two hm hS,
    ncard_eq_two_of_maximal_top_boxProd_two hm hT]

private lemma top_boxProd_adj_iff {α β : Type*} {p q : α × β} :
    ((⊤ : SimpleGraph α) □ (⊤ : SimpleGraph β)).Adj p q ↔
      (p.1 ≠ q.1 ∧ p.2 = q.2) ∨ (p.2 ≠ q.2 ∧ p.1 = q.1) := by
  simp [SimpleGraph.boxProd_adj, SimpleGraph.top_adj]

private lemma isVertexDecomposable_top_boxProd_two_three :
    IsVertexDecomposable ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))) := by
  let G := (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))
  let v₀ : Fin 3 × Fin 2 := (0, 0)
  have hshed0 : IsSheddingVertex G v₀ := by
    rw [isSheddingVertex_iff]
    intro S hSsub hSind
    have hmem : ∀ p ∈ S, p = (1, 1) ∨ p = (2, 1) := by
      intro p hp
      have hpN := hSsub hp
      rcases fin3_prod_fin2_cases p with rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hpN (Or.inl rfl))
      · exact False.elim (hpN (Or.inr (top_boxProd_adj_iff.mpr (by decide))))
      · exact False.elim (hpN (Or.inr (top_boxProd_adj_iff.mpr (by decide))))
      · exact False.elim (hpN (Or.inr (top_boxProd_adj_iff.mpr (by decide))))
      · exact Or.inl rfl
      · exact Or.inr rfl
    by_cases h11 : ((1 : Fin 3), (1 : Fin 2)) ∈ S
    · have h21 : ((2 : Fin 3), (1 : Fin 2)) ∉ S := fun h ↦
        hSind h11 h (by decide) (top_boxProd_adj_iff.mpr (by decide))
      have h20 : ((2 : Fin 3), (0 : Fin 2)) ∉ S := fun h ↦
        hSsub h (Or.inr (top_boxProd_adj_iff.mpr (by decide)))
      refine ⟨(2, 0), by decide, h20, fun u hu hadj ↦ ?_⟩
      rcases hmem u hu with rfl | rfl
      · exact (mt top_boxProd_adj_iff.mp (by decide)) hadj
      · exact h21 hu
    · have h10 : ((1 : Fin 3), (0 : Fin 2)) ∉ S := fun h ↦
        hSsub h (Or.inr (top_boxProd_adj_iff.mpr (by decide)))
      refine ⟨(1, 0), by decide, h10, fun u hu hadj ↦ ?_⟩
      rcases hmem u hu with rfl | rfl
      · exact h11 hu
      · exact (mt top_boxProd_adj_iff.mp (by decide)) hadj
  have hlink0 : IsVertexDecomposable (G.induce (G.closedNeighborSet v₀)ᶜ) := by
    have htop : G.induce (G.closedNeighborSet v₀)ᶜ = ⊤ := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [G, SimpleGraph.induce_adj, top_boxProd_adj_iff, SimpleGraph.top_adj, ne_eq,
        Subtype.mk.injEq]
      rcases fin3_prod_fin2_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin3_prod_fin2_cases b with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact False.elim (ha (Or.inl rfl))
        | exact False.elim (hb (Or.inl rfl))
        | exact False.elim (ha (Or.inr (top_boxProd_adj_iff.mpr (by decide))))
        | exact False.elim (hb (Or.inr (top_boxProd_adj_iff.mpr (by decide))))
        | decide
    rw [htop]
    exact isVertexDecomposable_top
  let G₁ := G.induce ({v₀}ᶜ : Set (Fin 3 × Fin 2))
  let x₁ : ↥({v₀}ᶜ : Set (Fin 3 × Fin 2)) := ⟨(1, 1), by decide⟩
  let s₁ : ↥({v₀}ᶜ : Set (Fin 3 × Fin 2)) := ⟨(0, 1), by decide⟩
  have hshed1 : IsSheddingVertex G₁ x₁ := by
    refine isSheddingVertex_of_closedNeighborSet_subset (y := s₁)
      (SimpleGraph.induce_adj.mpr (top_boxProd_adj_iff.mpr (by decide))) ?_
    intro ⟨z, hz⟩ h
    have hz' : z ≠ (0, 0) := hz
    simp only [G₁, G, x₁, s₁, SimpleGraph.mem_closedNeighborSet, Subtype.mk.injEq,
      SimpleGraph.induce_adj, top_boxProd_adj_iff] at h ⊢
    clear hz
    revert z hz' h; decide
  have hlink1 : IsVertexDecomposable (G₁.induce (G₁.closedNeighborSet x₁)ᶜ) := by
    have hbot : G₁.induce (G₁.closedNeighborSet x₁)ᶜ = ⊥ := by
      ext ⟨⟨a, ha⟩, haN⟩ ⟨⟨b, hb⟩, hbN⟩
      simp only [G₁, G, SimpleGraph.induce_adj, top_boxProd_adj_iff, SimpleGraph.bot_adj,
        iff_false]
      rcases fin3_prod_fin2_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin3_prod_fin2_cases b with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact False.elim (ha rfl)
        | exact False.elim (hb rfl)
        | exact False.elim (haN (Or.inl (Subtype.ext rfl)))
        | exact False.elim (hbN (Or.inl (Subtype.ext rfl)))
        | exact False.elim (haN (Or.inr (SimpleGraph.induce_adj.mpr
            (top_boxProd_adj_iff.mpr (by dsimp only [x₁]; decide)))))
        | exact False.elim (hbN (Or.inr (SimpleGraph.induce_adj.mpr
            (top_boxProd_adj_iff.mpr (by dsimp only [x₁]; decide)))))
        | decide
    rw [hbot]; exact .of_bot
  let G₂ := G₁.induce ({x₁}ᶜ)
  let x₂ : ↥({x₁}ᶜ : Set ↥({v₀}ᶜ : Set (Fin 3 × Fin 2))) := ⟨⟨(2, 1), by decide⟩, by decide⟩
  let s₂ : ↥({x₁}ᶜ : Set ↥({v₀}ᶜ : Set (Fin 3 × Fin 2))) := ⟨s₁, by decide⟩
  have hshed2 : IsSheddingVertex G₂ x₂ := by
    refine isSheddingVertex_of_closedNeighborSet_subset (y := s₂)
      (SimpleGraph.induce_adj.mpr (SimpleGraph.induce_adj.mpr
        (top_boxProd_adj_iff.mpr (by decide)))) ?_
    intro ⟨⟨z, hz0⟩, hz1⟩ h
    have hz0' : z ≠ (0, 0) := hz0
    have hz1' : z ≠ (1, 1) := fun heq ↦ hz1 (Subtype.ext heq)
    simp only [G₂, G₁, G, x₂, s₂, s₁, SimpleGraph.mem_closedNeighborSet, Subtype.mk.injEq,
      SimpleGraph.induce_adj, top_boxProd_adj_iff] at h ⊢
    clear hz1 hz0
    revert z hz0' hz1' h; decide
  have hlink2 : IsVertexDecomposable (G₂.induce (G₂.closedNeighborSet x₂)ᶜ) := by
    have hbot : G₂.induce (G₂.closedNeighborSet x₂)ᶜ = ⊥ := by
      ext ⟨⟨⟨a, ha0⟩, ha1⟩, haN⟩ ⟨⟨⟨b, hb0⟩, hb1⟩, hbN⟩
      simp only [G₂, G₁, G, SimpleGraph.induce_adj, top_boxProd_adj_iff, SimpleGraph.bot_adj,
        iff_false]
      rcases fin3_prod_fin2_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin3_prod_fin2_cases b with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact False.elim (ha0 rfl)
        | exact False.elim (hb0 rfl)
        | exact False.elim (ha1 (Subtype.ext rfl))
        | exact False.elim (hb1 (Subtype.ext rfl))
        | exact False.elim (haN (Or.inl (Subtype.ext (Subtype.ext rfl))))
        | exact False.elim (hbN (Or.inl (Subtype.ext (Subtype.ext rfl))))
        | exact False.elim (haN (Or.inr (SimpleGraph.induce_adj.mpr
            (SimpleGraph.induce_adj.mpr (top_boxProd_adj_iff.mpr (by dsimp only [x₂]; decide))))))
        | exact False.elim (hbN (Or.inr (SimpleGraph.induce_adj.mpr
            (SimpleGraph.induce_adj.mpr (top_boxProd_adj_iff.mpr (by dsimp only [x₂]; decide))))))
        | decide
    rw [hbot]; exact .of_bot
  let G₃ := G₂.induce ({x₂}ᶜ)
  let x₃ : ↥({x₂}ᶜ : Set ↥({x₁}ᶜ : Set ↥({v₀}ᶜ : Set (Fin 3 × Fin 2)))) :=
    ⟨⟨⟨(2, 0), by decide⟩, by decide⟩, by decide⟩
  let s₃ : ↥({x₂}ᶜ : Set ↥({x₁}ᶜ : Set ↥({v₀}ᶜ : Set (Fin 3 × Fin 2)))) :=
    ⟨⟨⟨(1, 0), by decide⟩, by decide⟩, by decide⟩
  have hshed3 : IsSheddingVertex G₃ x₃ := by
    refine isSheddingVertex_of_closedNeighborSet_subset (y := s₃)
      (SimpleGraph.induce_adj.mpr (SimpleGraph.induce_adj.mpr
        (SimpleGraph.induce_adj.mpr (top_boxProd_adj_iff.mpr (by decide))))) ?_
    intro ⟨⟨⟨z, hz0⟩, hz1⟩, hz2⟩ h
    have hz0' : z ≠ (0, 0) := hz0
    have hz1' : z ≠ (1, 1) := fun heq ↦ hz1 (Subtype.ext heq)
    have hz2' : z ≠ (2, 1) := fun heq ↦ hz2 (Subtype.ext (Subtype.ext heq))
    simp only [G₃, G₂, G₁, G, x₃, s₃, SimpleGraph.mem_closedNeighborSet, Subtype.mk.injEq,
      SimpleGraph.induce_adj, top_boxProd_adj_iff] at h ⊢
    clear hz2 hz1 hz0
    revert z hz0' hz1' hz2' h; decide
  have hlink3 : IsVertexDecomposable (G₃.induce (G₃.closedNeighborSet x₃)ᶜ) := by
    have hbot : G₃.induce (G₃.closedNeighborSet x₃)ᶜ = ⊥ := by
      ext ⟨⟨⟨⟨a, ha0⟩, ha1⟩, ha2⟩, haN⟩ ⟨⟨⟨⟨b, hb0⟩, hb1⟩, hb2⟩, hbN⟩
      simp only [G₃, G₂, G₁, G, SimpleGraph.induce_adj, top_boxProd_adj_iff, SimpleGraph.bot_adj,
        iff_false]
      rcases fin3_prod_fin2_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin3_prod_fin2_cases b with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact False.elim (ha0 rfl)
        | exact False.elim (hb0 rfl)
        | exact False.elim (ha1 (Subtype.ext rfl))
        | exact False.elim (hb1 (Subtype.ext rfl))
        | exact False.elim (ha2 (Subtype.ext (Subtype.ext rfl)))
        | exact False.elim (hb2 (Subtype.ext (Subtype.ext rfl)))
        | exact False.elim (haN (Or.inl (Subtype.ext (Subtype.ext (Subtype.ext rfl)))))
        | exact False.elim (hbN (Or.inl (Subtype.ext (Subtype.ext (Subtype.ext rfl)))))
        | exact False.elim (haN (Or.inr (SimpleGraph.induce_adj.mpr (SimpleGraph.induce_adj.mpr
            (SimpleGraph.induce_adj.mpr (top_boxProd_adj_iff.mpr (by dsimp only [x₃]; decide)))))))
        | exact False.elim (hbN (Or.inr (SimpleGraph.induce_adj.mpr (SimpleGraph.induce_adj.mpr
            (SimpleGraph.induce_adj.mpr (top_boxProd_adj_iff.mpr (by dsimp only [x₃]; decide)))))))
        | decide
    rw [hbot]; exact .of_bot
  have hdel3 : IsVertexDecomposable (G₃.induce ({x₃}ᶜ)) := by
    have hbot : G₃.induce ({x₃}ᶜ) = ⊥ := by
      ext ⟨⟨⟨⟨a, ha0⟩, ha1⟩, ha2⟩, ha3⟩ ⟨⟨⟨⟨b, hb0⟩, hb1⟩, hb2⟩, hb3⟩
      simp only [G₃, G₂, G₁, G, SimpleGraph.induce_adj, top_boxProd_adj_iff, SimpleGraph.bot_adj,
        iff_false]
      rcases fin3_prod_fin2_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin3_prod_fin2_cases b with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact False.elim (ha0 rfl)
        | exact False.elim (hb0 rfl)
        | exact False.elim (ha1 (Subtype.ext rfl))
        | exact False.elim (hb1 (Subtype.ext rfl))
        | exact False.elim (ha2 (Subtype.ext (Subtype.ext rfl)))
        | exact False.elim (hb2 (Subtype.ext (Subtype.ext rfl)))
        | exact False.elim (ha3 (Subtype.ext (Subtype.ext (Subtype.ext rfl))))
        | exact False.elim (hb3 (Subtype.ext (Subtype.ext (Subtype.ext rfl))))
        | decide
    rw [hbot]; exact .of_bot
  exact .of_shedding v₀ hshed0
    (.of_shedding x₁ hshed1
      (.of_shedding x₂ hshed2 (.of_shedding x₃ hshed3 hdel3 hlink3) hlink2)
      hlink1)
    hlink0

private lemma exists_fin_ne_zero_ne {m : ℕ} (hm : 3 ≤ m) (i : Fin (m + 1)) :
    ∃ j : Fin (m + 1), j ≠ 0 ∧ j ≠ i := by
  let j₁ : Fin (m + 1) := ⟨1, by omega⟩
  let j₂ : Fin (m + 1) := ⟨2, by omega⟩
  have hj₁0 : j₁ ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [j₁] at this
  have hj₂0 : j₂ ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [j₂] at this
  have hj₁₂ : j₁ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; simp [j₁, j₂] at this
  by_cases hi : i = j₁
  · exact ⟨j₂, hj₂0, fun h ↦ hj₁₂ (hi ▸ h.symm)⟩
  · exact ⟨j₁, hj₁0, Ne.symm hi⟩

/-- For every integer $m \ge 3$, the prism graph $K_m \square K_2$ is vertex decomposable. -/
theorem isVertexDecomposable_top_boxProd_two {m : ℕ} (hm : 3 ≤ m) :
    IsVertexDecomposable ((⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin 2))) := by
  induction m, hm using Nat.le_induction with
  | base => exact isVertexDecomposable_top_boxProd_two_three
  | succ m hm ih =>
    let G := (⊤ : SimpleGraph (Fin (m + 1))) □ (⊤ : SimpleGraph (Fin 2))
    let v₀ : Fin (m + 1) × Fin 2 := (0, 0)
    have hshed0 : IsSheddingVertex G v₀ := by
      rw [isSheddingVertex_iff]
      intro S hSsub hSind
      have hS_snd : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 = 1 := by
        intro p hp
        have hpN := hSsub hp
        rcases fin2_cases p.2 with hp2 | hp2
        · exfalso
          by_cases hp1 : p.1 = 0
          · exact hpN (Or.inl (Prod.ext hp1 hp2))
          · exact hpN (Or.inr (Or.inl ⟨(SimpleGraph.top_adj 0 p.1).mpr (Ne.symm hp1), hp2.symm⟩))
        · refine ⟨fun hp1 ↦ hpN ?_, hp2⟩
          exact Or.inr (Or.inr ⟨(SimpleGraph.top_adj 0 p.2).mpr (by rw [hp2]; decide), hp1.symm⟩)
      rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
      · obtain ⟨j, hj0, _⟩ := exists_fin_ne_zero_ne hm 0
        exact ⟨(j, 0), fun h ↦ hj0 (congrArg Prod.fst h), Set.notMem_empty _,
          fun _ hu ↦ hu.elim⟩
      · obtain ⟨j, hj0, hjp₀⟩ := exists_fin_ne_zero_ne hm p₀.1
        refine ⟨(j, 0), fun h ↦ hj0 (congrArg Prod.fst h),
          fun hw ↦ by
            have h01 : (0 : Fin 2) = 1 := (hS_snd (j, 0) hw).2
            exact absurd h01 (by decide),
          fun u hu hadj ↦ ?_⟩
        have hu_eq : u = p₀ := by
          by_contra hne
          have hu2 := (hS_snd u hu).2
          have hp₀2 := (hS_snd p₀ hp₀).2
          have hf : u.1 ≠ p₀.1 := fun h ↦ hne (Prod.ext h (hu2.trans hp₀2.symm))
          exact hSind hu hp₀ hne (Or.inl ⟨(SimpleGraph.top_adj u.1 p₀.1).mpr hf,
            hu2.trans hp₀2.symm⟩)
        rw [hu_eq] at hadj
        have hp₀2 := (hS_snd p₀ hp₀).2
        rcases hadj with ⟨_, hsnd⟩ | ⟨_, hfst⟩
        · change p₀.2 = 0 at hsnd
          rw [hp₀2] at hsnd
          exact absurd hsnd (by decide)
        · exact hjp₀ hfst.symm
    have hlink0 : IsVertexDecomposable (G.induce (G.closedNeighborSet v₀)ᶜ) := by
      have htop : G.induce (G.closedNeighborSet v₀)ᶜ = ⊤ := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj]
        have ha2 : a.2 = 1 := by
          rcases fin2_cases a.2 with h0 | h1
          · exfalso
            by_cases ha1 : a.1 = 0
            · exact ha (Or.inl (Prod.ext ha1 h0))
            · exact ha (Or.inr (Or.inl ⟨(SimpleGraph.top_adj 0 a.1).mpr (Ne.symm ha1), h0.symm⟩))
          · exact h1
        have hb2 : b.2 = 1 := by
          rcases fin2_cases b.2 with h0 | h1
          · exfalso
            by_cases hb1 : b.1 = 0
            · exact hb (Or.inl (Prod.ext hb1 h0))
            · exact hb (Or.inr (Or.inl ⟨(SimpleGraph.top_adj 0 b.1).mpr (Ne.symm hb1), h0.symm⟩))
          · exact h1
        refine ⟨fun h hab ↦ G.ne_of_adj h (congrArg Subtype.val hab), fun hab ↦ ?_⟩
        have hf : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext (Prod.ext h (ha2.trans hb2.symm)))
        exact Or.inl ⟨(SimpleGraph.top_adj a.1 b.1).mpr hf, ha2.trans hb2.symm⟩
      rw [htop]
      exact isVertexDecomposable_top
    let G' := G.induce ({v₀}ᶜ : Set (Fin (m + 1) × Fin 2))
    let v₁ : ↥({v₀}ᶜ : Set (Fin (m + 1) × Fin 2)) :=
      ⟨(0, 1), fun h ↦ by
        have h10 : (1 : Fin 2) = 0 := congrArg Prod.snd h
        exact absurd h10 (by decide)⟩
    have hshed1 : IsSheddingVertex G' v₁ := by
      rw [isSheddingVertex_iff]
      intro S hSsub hSind
      have hS_snd : ∀ u ∈ S, u.1.1 ≠ 0 ∧ u.1.2 = 0 := by
        intro u hu
        have huN := hSsub hu
        rcases fin2_cases u.1.2 with hu2 | hu2
        · refine ⟨fun hu1 ↦ u.2 (Prod.ext hu1 hu2), hu2⟩
        · exfalso
          by_cases hu1 : u.1.1 = 0
          · exact huN (Or.inl (Subtype.ext (Prod.ext hu1 hu2)))
          · exact huN (Or.inr (Or.inl ⟨(SimpleGraph.top_adj 0 u.1.1).mpr (Ne.symm hu1),
              hu2.symm⟩))
      rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
      · obtain ⟨j, hj0, _⟩ := exists_fin_ne_zero_ne hm 0
        let w : ↥({v₀}ᶜ : Set (Fin (m + 1) × Fin 2)) := ⟨(j, 1), fun h ↦ hj0 (congrArg Prod.fst h)⟩
        exact ⟨w, fun h ↦ hj0 (congrArg (fun z ↦ z.1.1) h), Set.notMem_empty _,
          fun _ hu ↦ hu.elim⟩
      · obtain ⟨j, hj0, hju₀⟩ := exists_fin_ne_zero_ne hm u₀.1.1
        let w : ↥({v₀}ᶜ : Set (Fin (m + 1) × Fin 2)) := ⟨(j, 1), fun h ↦ hj0 (congrArg Prod.fst h)⟩
        refine ⟨w, fun h ↦ hj0 (congrArg (fun z ↦ z.1.1) h),
          fun hw ↦ by
            have h10 : (1 : Fin 2) = 0 := (hS_snd w hw).2
            exact absurd h10 (by decide),
          fun u hu hadj ↦ ?_⟩
        have hu_eq : u = u₀ := by
          by_contra hne
          have hu2 := (hS_snd u hu).2
          have hu₀2 := (hS_snd u₀ hu₀).2
          have hf : u.1.1 ≠ u₀.1.1 := fun h ↦
            hne (Subtype.ext (Prod.ext h (hu2.trans hu₀2.symm)))
          exact hSind hu hu₀ hne (Or.inl ⟨(SimpleGraph.top_adj u.1.1 u₀.1.1).mpr hf,
            hu2.trans hu₀2.symm⟩)
        rw [hu_eq] at hadj
        have hu₀2 := (hS_snd u₀ hu₀).2
        rcases hadj with ⟨_, hsnd⟩ | ⟨_, hfst⟩
        · change u₀.1.2 = 1 at hsnd
          rw [hu₀2] at hsnd
          exact absurd hsnd (by decide)
        · exact hju₀ hfst.symm
    have hlink1 : IsVertexDecomposable (G'.induce (G'.closedNeighborSet v₁)ᶜ) := by
      have htop : G'.induce (G'.closedNeighborSet v₁)ᶜ = ⊤ := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj]
        have ha2 : a.1.2 = 0 := by
          rcases fin2_cases a.1.2 with h0 | h1
          · exact h0
          · exfalso
            by_cases ha1 : a.1.1 = 0
            · exact ha (Or.inl (Subtype.ext (Prod.ext ha1 h1)))
            · exact ha (Or.inr (Or.inl ⟨(SimpleGraph.top_adj 0 a.1.1).mpr (Ne.symm ha1),
                h1.symm⟩))
        have hb2 : b.1.2 = 0 := by
          rcases fin2_cases b.1.2 with h0 | h1
          · exact h0
          · exfalso
            by_cases hb1 : b.1.1 = 0
            · exact hb (Or.inl (Subtype.ext (Prod.ext hb1 h1)))
            · exact hb (Or.inr (Or.inl ⟨(SimpleGraph.top_adj 0 b.1.1).mpr (Ne.symm hb1),
                h1.symm⟩))
        refine ⟨fun h hab ↦ G.ne_of_adj h (congrArg (fun z ↦ z.1.1) hab), fun hab ↦ ?_⟩
        have hf : a.1.1 ≠ b.1.1 := fun h ↦
          hab (Subtype.ext (Subtype.ext (Prod.ext h (ha2.trans hb2.symm))))
        exact Or.inl ⟨(SimpleGraph.top_adj a.1.1 b.1.1).mpr hf, ha2.trans hb2.symm⟩
      rw [htop]
      exact isVertexDecomposable_top
    have hdel1 : IsVertexDecomposable (G'.induce ({v₁}ᶜ)) := by
      have hfst_ne_zero : ∀ z : ↥({v₁}ᶜ : Set ↥({v₀}ᶜ : Set (Fin (m + 1) × Fin 2))),
          z.1.1.1 ≠ 0 := by
        intro ⟨⟨(i, b), h00⟩, h01⟩ hi
        rcases fin2_cases b with hb | hb
        · exact h00 (Prod.ext hi hb)
        · exact h01 (Subtype.ext (Prod.ext hi hb))
      let e : ((⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin 2))) ≃g G'.induce ({v₁}ᶜ) :=
        { toEquiv :=
          { toFun := fun ⟨k, b⟩ ↦
              ⟨⟨(k.succ, b), fun h ↦ Fin.succ_ne_zero k (congrArg Prod.fst h)⟩,
                fun h ↦ Fin.succ_ne_zero k (congrArg (fun z ↦ z.1.1) h)⟩
            invFun := fun z ↦ (z.1.1.1.pred (hfst_ne_zero z), z.1.1.2)
            left_inv := fun ⟨k, b⟩ ↦ Prod.ext (Fin.ext (by simp)) rfl
            right_inv := fun z ↦ Subtype.ext (Subtype.ext
              (Prod.ext (Fin.succ_pred z.1.1.1 (hfst_ne_zero z)) rfl)) }
          map_rel_iff' := fun {p q} ↦ by
            rcases p with ⟨k₁, b₁⟩
            rcases q with ⟨k₂, b₂⟩
            simp [G', G, Fin.succ_inj] }
      exact Iso.isVertexDecomposable ih e
    exact .of_shedding v₀ hshed0 (.of_shedding v₁ hshed1 hdel1 hlink1) hlink0

/-- Over every field `K` and for every integer $m \ge 3$, the prism graph $K_m \square K_2$ is
Cohen–Macaulay. -/
theorem isCohenMacaulayGraph_top_boxProd_two (K : Type*) [Field K] {m : ℕ} (hm : 3 ≤ m) :
    IsCohenMacaulayGraph K ((⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin 2))) :=
  isCohenMacaulayGraph_of_isUnmixedGraph_of_isShellableGraph K
    (isUnmixedGraph_top_boxProd_two hm)
    (isVertexDecomposable_top_boxProd_two hm).isShellableGraph

/-- Combined prism theorem: for every integer $m \ge 3$ and field `K`, $K_m \square K_2$ is
unmixed, vertex decomposable, and Cohen–Macaulay over `K`. -/
theorem top_boxProd_two_unmixed_vertexDecomposable_cohenMacaulay (K : Type*) [Field K]
    {m : ℕ} (hm : 3 ≤ m) :
    IsUnmixedGraph ((⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin 2))) ∧
      IsVertexDecomposable ((⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin 2))) ∧
      IsCohenMacaulayGraph K ((⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin 2))) :=
  ⟨isUnmixedGraph_top_boxProd_two hm,
   isVertexDecomposable_top_boxProd_two hm,
   isCohenMacaulayGraph_top_boxProd_two K hm⟩

private noncomputable def isoTopBoxProdFin {V : Type u} {W : Type v} [Finite V] [Finite W]
    (hW : Nat.card W = 2) :
    ((⊤ : SimpleGraph V) □ (⊤ : SimpleGraph W)) ≃g
      ((⊤ : SimpleGraph (Fin (Nat.card V))) □ (⊤ : SimpleGraph (Fin 2))) where
  toEquiv := Equiv.prodCongr (Finite.equivFin V) ((Finite.equivFin W).trans (finCongr hW))
  map_rel_iff' := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp

/-- General vertex-type version: if `V` and `W` are finite with `3 ≤ Nat.card V` and
`Nat.card W = 2`, then `(⊤ : SimpleGraph V) □ (⊤ : SimpleGraph W)` is unmixed. -/
theorem isUnmixedGraph_top_boxProd_of_card_eq_two {V : Type u} {W : Type v}
    [Finite V] [Finite W] (hV : 3 ≤ Nat.card V) (hW : Nat.card W = 2) :
    IsUnmixedGraph ((⊤ : SimpleGraph V) □ (⊤ : SimpleGraph W)) :=
  (Iso.isUnmixedGraph_iff (isoTopBoxProdFin hW)).mpr (isUnmixedGraph_top_boxProd_two hV)

/-- General vertex-type version: if `V` and `W` are finite with `3 ≤ Nat.card V` and
`Nat.card W = 2`, then `(⊤ : SimpleGraph V) □ (⊤ : SimpleGraph W)` is vertex decomposable. -/
theorem isVertexDecomposable_top_boxProd_of_card_eq_two {V : Type u} {W : Type v}
    [Finite V] [Finite W] (hV : 3 ≤ Nat.card V) (hW : Nat.card W = 2) :
    IsVertexDecomposable ((⊤ : SimpleGraph V) □ (⊤ : SimpleGraph W)) :=
  (Iso.isVertexDecomposable_iff (isoTopBoxProdFin hW)).mpr
    (isVertexDecomposable_top_boxProd_two hV)

/-- General vertex-type version: over any field `K`, if `V` and `W` are finite with
`3 ≤ Nat.card V` and `Nat.card W = 2`, then `(⊤ : SimpleGraph V) □ (⊤ : SimpleGraph W)` is
Cohen–Macaulay. -/
theorem isCohenMacaulayGraph_top_boxProd_of_card_eq_two (K : Type*) [Field K]
    {V : Type u} {W : Type v} [Finite V] [Finite W]
    (hV : 3 ≤ Nat.card V) (hW : Nat.card W = 2) :
    IsCohenMacaulayGraph K ((⊤ : SimpleGraph V) □ (⊤ : SimpleGraph W)) :=
  (Iso.isCohenMacaulayGraph_iff (isoTopBoxProdFin hW)).mpr
    (isCohenMacaulayGraph_top_boxProd_two K hV)

end PrismCompleteTwo

/-! ### 3. Shedding Vertices and Non-Decomposability of Cartesian Products -/

section SheddingBoxProd

universe u v

/-- If `(x, y)` is a shedding vertex of the Cartesian product `G □ H` of two finite simple graphs,
then `x` is a shedding vertex of `G` or `y` is a shedding vertex of `H`. -/
theorem isSheddingVertex_boxProd_imp {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {x : V} {y : W}
    (h : IsSheddingVertex (G □ H) (x, y)) :
    IsSheddingVertex G x ∨ IsSheddingVertex H y := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hx, hy⟩ := hnot
  obtain ⟨S₁, hS₁_sub, hS₁_ind, hS₁_dom⟩ := exists_dominating_indepSet_of_not_isSheddingVertex hx
  obtain ⟨S₂, hS₂_sub, hS₂_ind, hS₂_dom⟩ := exists_dominating_indepSet_of_not_isSheddingVertex hy
  let S : Set (V × W) := (S₁ ×ˢ {y}) ∪ ({x} ×ˢ S₂)
  have hS_sub : S ⊆ ((G □ H).closedNeighborSet (x, y))ᶜ := by
    rintro ⟨a, b⟩ (⟨ha, rfl⟩ | ⟨rfl, hb⟩) hmem
    · apply hS₁_sub ha
      rcases hmem with heq | (⟨hadj, _⟩ | ⟨hadj, _⟩)
      · exact Or.inl (congrArg Prod.fst heq)
      · exact Or.inr hadj
      · exact False.elim (H.ne_of_adj hadj rfl)
    · apply hS₂_sub hb
      rcases hmem with heq | (⟨hadj, _⟩ | ⟨hadj, _⟩)
      · exact Or.inl (congrArg Prod.snd heq)
      · exact False.elim (G.ne_of_adj hadj rfl)
      · exact Or.inr hadj
  have hS_ind : (G □ H).IsIndepSet S := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hne hadj
    rcases h₁ with ⟨ha₁, hb₁eq⟩ | ⟨ha₁eq, hb₁⟩ <;>
      rcases h₂ with ⟨ha₂, hb₂eq⟩ | ⟨ha₂eq, hb₂⟩
    · dsimp only [Set.mem_singleton_iff] at ha₁ hb₁eq ha₂ hb₂eq
      subst b₁; subst b₂
      have ha_ne : a₁ ≠ a₂ := fun h' ↦ hne (Prod.ext h' rfl)
      exact hS₁_ind ha₁ ha₂ ha_ne (SimpleGraph.boxProd_adj_left.mp hadj)
    · dsimp only [Set.mem_singleton_iff] at ha₁ hb₁eq ha₂eq hb₂
      subst b₁; subst a₂
      have ha₁x : a₁ ≠ x := fun h' ↦ hS₁_sub ha₁ (Or.inl h')
      have hyb₂ : y ≠ b₂ := fun h' ↦ hS₂_sub hb₂ (Or.inl h'.symm)
      rcases hadj with ⟨_, hy'⟩ | ⟨_, hx'⟩
      · exact hyb₂ hy'
      · exact ha₁x hx'
    · dsimp only [Set.mem_singleton_iff] at ha₁eq hb₁ ha₂ hb₂eq
      subst a₁; subst b₂
      have hx_a₂ : x ≠ a₂ := fun h' ↦ hS₁_sub ha₂ (Or.inl h'.symm)
      have hb₁y : b₁ ≠ y := fun h' ↦ hS₂_sub hb₁ (Or.inl h')
      rcases hadj with ⟨_, hy'⟩ | ⟨_, hx'⟩
      · exact hb₁y hy'
      · exact hx_a₂ hx'
    · dsimp only [Set.mem_singleton_iff] at ha₁eq hb₁ ha₂eq hb₂
      subst a₁; subst a₂
      have hb_ne : b₁ ≠ b₂ := fun h' ↦ hne (Prod.ext rfl h')
      exact hS₂_ind hb₁ hb₂ hb_ne (SimpleGraph.boxProd_adj_right.mp hadj)
  have hS_dom : ∀ w ∈ (G □ H).neighborSet (x, y), ∃ u ∈ S, (G □ H).Adj u w := by
    rintro ⟨a, b⟩ (⟨hxa, hyb⟩ | ⟨hyb, hxa⟩)
    · obtain ⟨u, huS₁, hua⟩ := hS₁_dom a hxa
      exact ⟨(u, y), Or.inl ⟨huS₁, rfl⟩, Or.inl ⟨hua, hyb⟩⟩
    · obtain ⟨v, hvS₂, hvb⟩ := hS₂_dom b hyb
      exact ⟨(x, v), Or.inr ⟨rfl, hvS₂⟩, Or.inr ⟨hvb, hxa⟩⟩
  exact not_isSheddingVertex_of_dominating_indepSet hS_sub hS_ind hS_dom h

private lemma not_isSheddingVertex_boxProd_of_left {V : Type u} {W : Type v}
    [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG_iso : ∀ x : V, ¬ G.IsIsolated x)
    (hH_iso : ∀ y : W, ¬ H.IsIsolated y)
    (hG_ind : ∀ x : V, IsSheddingVertex G x → G.IsIndepSet (G.neighborSet x))
    (hH_ind : ∀ y : W, IsSheddingVertex H y → H.IsIndepSet (H.neighborSet y))
    {x : V} {y : W} (hx : IsSheddingVertex G x) :
    ¬ IsSheddingVertex (G □ H) (x, y) := by
  have hx_ind : G.IsIndepSet (G.neighborSet x) := hG_ind x hx
  obtain ⟨x₁, hx₁⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (hG_iso x)
  obtain ⟨y₁, hy₁⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (hH_iso y)
  by_cases hy : IsSheddingVertex H y
  · have hy_ind : H.IsIndepSet (H.neighborSet y) := hH_ind y hy
    let S : Set (V × W) := G.neighborSet x ×ˢ H.neighborSet y
    have hS_sub : S ⊆ ((G □ H).closedNeighborSet (x, y))ᶜ := by
      rintro ⟨u, v⟩ ⟨hu, hv⟩ hmem
      rcases hmem with heq | (⟨_, hyv⟩ | ⟨_, hxu⟩)
      · exact G.ne_of_adj hu (congrArg Prod.fst heq).symm
      · exact H.ne_of_adj hv hyv
      · exact G.ne_of_adj hu hxu
    have hS_ind : (G □ H).IsIndepSet S := by
      rintro ⟨u₁, v₁⟩ ⟨hu₁, hv₁⟩ ⟨u₂, v₂⟩ ⟨hu₂, hv₂⟩ _ (⟨hu, _⟩ | ⟨hv, _⟩)
      · exact hx_ind hu₁ hu₂ (G.ne_of_adj hu) hu
      · exact hy_ind hv₁ hv₂ (H.ne_of_adj hv) hv
    have hS_dom : ∀ w ∈ (G □ H).neighborSet (x, y), ∃ u ∈ S, (G □ H).Adj u w := by
      rintro ⟨a, b⟩ (⟨hxa, hyb⟩ | ⟨hyb, hxa⟩)
      · exact ⟨(a, y₁), ⟨hxa, hy₁⟩, Or.inr ⟨hyb ▸ hy₁.symm, rfl⟩⟩
      · exact ⟨(x₁, b), ⟨hx₁, hyb⟩, Or.inl ⟨hxa ▸ hx₁.symm, rfl⟩⟩
    exact not_isSheddingVertex_of_dominating_indepSet hS_sub hS_ind hS_dom
  · obtain ⟨S₂, hS₂_sub, hS₂_ind, hS₂_dom⟩ :=
      exists_dominating_indepSet_of_not_isSheddingVertex hy
    let S : Set (V × W) := (G.neighborSet x ×ˢ {y₁}) ∪ ({x} ×ˢ S₂)
    have hS_sub : S ⊆ ((G □ H).closedNeighborSet (x, y))ᶜ := by
      rintro ⟨a, b⟩ (⟨ha, hby₁⟩ | ⟨hax, hb⟩) hmem
      · dsimp only [Set.mem_singleton_iff] at ha hby₁
        subst b
        rcases hmem with heq | (⟨_, hyy₁⟩ | ⟨_, hxa⟩)
        · exact G.ne_of_adj ha (congrArg Prod.fst heq).symm
        · exact H.ne_of_adj hy₁ hyy₁
        · exact G.ne_of_adj ha hxa
      · dsimp only [Set.mem_singleton_iff] at hax hb
        subst a
        apply hS₂_sub hb
        rcases hmem with heq | (⟨hadj, _⟩ | ⟨hadj, _⟩)
        · exact Or.inl (congrArg Prod.snd heq)
        · exact False.elim (G.ne_of_adj hadj rfl)
        · exact Or.inr hadj
    have hS_ind : (G □ H).IsIndepSet S := by
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hne hadj
      rcases h₁ with ⟨ha₁, hb₁eq⟩ | ⟨ha₁eq, hb₁⟩ <;>
        rcases h₂ with ⟨ha₂, hb₂eq⟩ | ⟨ha₂eq, hb₂⟩
      · dsimp only [Set.mem_singleton_iff] at ha₁ hb₁eq ha₂ hb₂eq
        subst b₁; subst b₂
        have ha_ne : a₁ ≠ a₂ := fun h' ↦ hne (Prod.ext h' rfl)
        exact hx_ind ha₁ ha₂ ha_ne (SimpleGraph.boxProd_adj_left.mp hadj)
      · dsimp only [Set.mem_singleton_iff] at ha₁ hb₁eq ha₂eq hb₂
        subst b₁; subst a₂
        have ha₁x : a₁ ≠ x := (G.ne_of_adj ha₁).symm
        have hy₁b₂ : y₁ ≠ b₂ := fun h' ↦ hS₂_sub hb₂ (Or.inr (h' ▸ hy₁))
        rcases hadj with ⟨_, hy'⟩ | ⟨_, hx'⟩
        · exact hy₁b₂ hy'
        · exact ha₁x hx'
      · dsimp only [Set.mem_singleton_iff] at ha₁eq hb₁ ha₂ hb₂eq
        subst a₁; subst b₂
        have hxa₂ : x ≠ a₂ := G.ne_of_adj ha₂
        have hb₁y₁ : b₁ ≠ y₁ := fun h' ↦ hS₂_sub hb₁ (Or.inr (h'.symm ▸ hy₁))
        rcases hadj with ⟨_, hy'⟩ | ⟨_, hx'⟩
        · exact hb₁y₁ hy'
        · exact hxa₂ hx'
      · dsimp only [Set.mem_singleton_iff] at ha₁eq hb₁ ha₂eq hb₂
        subst a₁; subst a₂
        have hb_ne : b₁ ≠ b₂ := fun h' ↦ hne (Prod.ext rfl h')
        exact hS₂_ind hb₁ hb₂ hb_ne (SimpleGraph.boxProd_adj_right.mp hadj)
    have hS_dom : ∀ w ∈ (G □ H).neighborSet (x, y), ∃ u ∈ S, (G □ H).Adj u w := by
      rintro ⟨a, b⟩ (⟨hxa, hyb⟩ | ⟨hyb, hxa⟩)
      · exact ⟨(a, y₁), Or.inl ⟨hxa, rfl⟩, Or.inr ⟨hyb ▸ hy₁.symm, rfl⟩⟩
      · obtain ⟨z, hzS₂, hzb⟩ := hS₂_dom b hyb
        exact ⟨(x, z), Or.inr ⟨rfl, hzS₂⟩, Or.inr ⟨hzb, hxa⟩⟩
    exact not_isSheddingVertex_of_dominating_indepSet hS_sub hS_ind hS_dom

/-- Suppose `G` and `H` are finite simple graphs with no isolated vertices in which the open
neighborhood of every shedding vertex is an independent set. Then `G □ H` has no shedding vertex. -/
theorem not_isSheddingVertex_boxProd {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG_iso : ∀ x : V, ¬ G.IsIsolated x)
    (hH_iso : ∀ y : W, ¬ H.IsIsolated y)
    (hG_ind : ∀ x : V, IsSheddingVertex G x → G.IsIndepSet (G.neighborSet x))
    (hH_ind : ∀ y : W, IsSheddingVertex H y → H.IsIndepSet (H.neighborSet y))
    (p : V × W) : ¬ IsSheddingVertex (G □ H) p := by
  rcases p with ⟨x, y⟩
  intro hp
  rcases isSheddingVertex_boxProd_imp hp with hx | hy
  · exact not_isSheddingVertex_boxProd_of_left hG_iso hH_iso hG_ind hH_ind hx hp
  · have hp' : IsSheddingVertex (H □ G) (y, x) :=
      (Iso.isSheddingVertex_iff (SimpleGraph.boxProdComm G H)).mp hp
    exact not_isSheddingVertex_boxProd_of_left hH_iso hG_iso hH_ind hG_ind hy hp'

/-- Suppose `G` and `H` are finite nonempty simple graphs with no isolated vertices in which the
open neighborhood of every shedding vertex is an independent set. Then `G □ H` is not vertex
decomposable. -/
theorem not_isVertexDecomposable_boxProd {V : Type u} {W : Type v}
    [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG_iso : ∀ x : V, ¬ G.IsIsolated x)
    (hH_iso : ∀ y : W, ¬ H.IsIsolated y)
    (hG_ind : ∀ x : V, IsSheddingVertex G x → G.IsIndepSet (G.neighborSet x))
    (hH_ind : ∀ y : W, IsSheddingVertex H y → H.IsIndepSet (H.neighborSet y)) :
    ¬ IsVertexDecomposable (G □ H) := by
  intro hVD
  rcases eq_bot_or_exists_shedding_of_isVertexDecomposable hVD with hbot | ⟨p, hp⟩
  · obtain ⟨x₀⟩ := ‹Nonempty V›
    obtain ⟨y₀⟩ := ‹Nonempty W›
    obtain ⟨x₁, hx₀₁⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (hG_iso x₀)
    have hadj : (G □ H).Adj (x₀, y₀) (x₁, y₀) := Or.inl ⟨hx₀₁, rfl⟩
    rw [hbot] at hadj
    exact hadj
  · exact not_isSheddingVertex_boxProd hG_iso hH_iso hG_ind hH_ind p hp

end SheddingBoxProd

/-! ### 4. Triangle-Freeness and Girth Necessary Conditions -/

section GirthCorollary

universe u v

/-- If `G` and `H` are finite nonempty $C_3$-free simple graphs with no isolated vertices, then
`G □ H` is not vertex decomposable. -/
theorem not_isVertexDecomposable_boxProd_of_isCycleFree_three {V : Type u} {W : Type v}
    [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG3 : IsCycleFree 3 G) (hH3 : IsCycleFree 3 H)
    (hG_iso : ∀ x : V, ¬ G.IsIsolated x) (hH_iso : ∀ y : W, ¬ H.IsIsolated y) :
    ¬ IsVertexDecomposable (G □ H) := by
  have hG_ind := isCycleFree_three_iff_isIndepSet_neighborSet.mp hG3
  have hH_ind := isCycleFree_three_iff_isIndepSet_neighborSet.mp hH3
  exact not_isVertexDecomposable_boxProd hG_iso hH_iso
    (fun x _ ↦ hG_ind x) (fun y _ ↦ hH_ind y)

private lemma egirth_eq_three_and_girth_eq_three_of_not_isCycleFree_three {α : Type*}
    {K : SimpleGraph α} (h : ¬ IsCycleFree 3 K) :
    K.egirth = 3 ∧ K.girth = 3 := by
  rw [isCycleFree_iff] at h
  push Not at h
  obtain ⟨u, c, hc, hlen⟩ := h
  have heg : K.egirth = 3 := by
    refine le_antisymm ?_ K.three_le_egirth
    have hle := hc.egirth_le_length
    rw [hlen] at hle
    exact hle
  have hnotA : ¬ K.IsAcyclic := fun hA ↦ hA c hc
  have hg : K.girth = 3 := by
    refine le_antisymm ?_ (K.three_le_girth hnotA)
    have hle := hc.girth_le_length
    rw [hlen] at hle
    exact hle
  exact ⟨heg, hg⟩

/-- If `G` and `H` are finite nonempty simple graphs with no isolated vertices and `G □ H` is
vertex decomposable, then $\min\{\mathrm{girth}\,G, \mathrm{girth}\,H\} = 3$ in extended girth
`SimpleGraph.egirth : ℕ∞` (where acyclic graphs have extended girth `⊤`). -/
theorem min_egirth_eq_three_of_isVertexDecomposable_boxProd {V : Type u} {W : Type v}
    [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG_iso : ∀ x : V, ¬ G.IsIsolated x) (hH_iso : ∀ y : W, ¬ H.IsIsolated y)
    (hVD : IsVertexDecomposable (G □ H)) :
    min G.egirth H.egirth = 3 := by
  by_cases hG3 : IsCycleFree 3 G
  · have hH3 : ¬ IsCycleFree 3 H := fun hH3 ↦
      not_isVertexDecomposable_boxProd_of_isCycleFree_three hG3 hH3 hG_iso hH_iso hVD
    rw [(egirth_eq_three_and_girth_eq_three_of_not_isCycleFree_three hH3).1]
    exact min_eq_right G.three_le_egirth
  · rw [(egirth_eq_three_and_girth_eq_three_of_not_isCycleFree_three hG3).1]
    exact min_eq_left H.three_le_egirth

/-- If `G` and `H` are finite nonempty simple graphs with no isolated vertices and `G □ H` is
vertex decomposable, then `G.girth = 3` or `H.girth = 3`. -/
theorem girth_eq_three_or_girth_eq_three_of_isVertexDecomposable_boxProd
    {V : Type u} {W : Type v} [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG_iso : ∀ x : V, ¬ G.IsIsolated x) (hH_iso : ∀ y : W, ¬ H.IsIsolated y)
    (hVD : IsVertexDecomposable (G □ H)) :
    G.girth = 3 ∨ H.girth = 3 := by
  by_cases hG3 : IsCycleFree 3 G
  · have hH3 : ¬ IsCycleFree 3 H := fun hH3 ↦
      not_isVertexDecomposable_boxProd_of_isCycleFree_three hG3 hH3 hG_iso hH_iso hVD
    exact Or.inr (egirth_eq_three_and_girth_eq_three_of_not_isCycleFree_three hH3).2
  · exact Or.inl (egirth_eq_three_and_girth_eq_three_of_not_isCycleFree_three hG3).2

end GirthCorollary

/-! ### 5. Cartesian Products of Cycle Graphs $C_n \square C_m$ -/

section CycleBoxProd

open SimpleGraph

private lemma cycleGraph_adj_val_iff {k : ℕ} (hk : 3 ≤ k) {u v : Fin k} :
    (cycleGraph k).Adj u v ↔
      (v.val = u.val + 1 ∨ (u.val = k - 1 ∧ v.val = 0)) ∨
      (u.val = v.val + 1 ∨ (v.val = k - 1 ∧ u.val = 0)) := by
  have : NeZero k := ⟨by omega⟩
  have h1val : (1 : Fin k).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hsucc : ∀ a b : Fin k,
      b = a + 1 ↔ b.val = a.val + 1 ∨ (a.val = k - 1 ∧ b.val = 0) := by
    intro a b
    have ha := a.isLt
    have hb := b.isLt
    rw [Fin.ext_iff, Fin.val_add, h1val]
    by_cases hlt : a.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlt]
      omega
    · have ha_eq : a.val + 1 = k := by omega
      rw [ha_eq, Nat.mod_self]
      omega
  rw [← hsucc u v, ← hsucc v u]
  refine ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, ?_⟩
  rintro (rfl | rfl)
  · exact TauCeti.cycleGraph_adj_add_one hk u
  · exact (TauCeti.cycleGraph_adj_add_one hk v).symm

private lemma not_isIsolated_cycleGraph {k : ℕ} (hk : 3 ≤ k) (x : Fin k) :
    ¬ (cycleGraph k).IsIsolated x := by
  have : NeZero k := ⟨by omega⟩
  exact exists_adj_iff_not_isIsolated.mp ⟨x + 1, TauCeti.cycleGraph_adj_add_one hk x⟩

private lemma isCycleFree_three_cycleGraph_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    IsCycleFree 3 (cycleGraph k) := by
  rw [isCycleFree_three_iff_isIndepSet_neighborSet]
  intro v a ha b hb hab hadj
  have hk3 : 3 ≤ k := by omega
  have hva := (cycleGraph_adj_val_iff hk3).mp ha
  have hvb := (cycleGraph_adj_val_iff hk3).mp hb
  have hab' := (cycleGraph_adj_val_iff hk3).mp hadj
  have hne_val : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  have hv_lt := v.isLt
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  omega

private lemma not_isUnmixedGraph_of_same_setClosedNeighborSet {α : Type*} [Finite α]
    {K : SimpleGraph α} {I₁ I₂ : Set α}
    (hI₁ : K.IsIndepSet I₁) (hI₂ : K.IsIndepSet I₂)
    (hN : K.setClosedNeighborSet I₁ = K.setClosedNeighborSet I₂)
    (hne : I₁.ncard ≠ I₂.ncard) :
    ¬ IsUnmixedGraph K := by
  let U : Set α := (K.setClosedNeighborSet I₁)ᶜ
  obtain ⟨R, _, hRmax⟩ :=
    exists_maximal_indepSet_superset_of_finite (K := K) (U := U)
      (S := ∅) (Set.pairwise_empty _)
  let R₀ : Set α := Subtype.val '' R
  obtain ⟨hR₀_ind, hR₀_dom⟩ := maximal_isIndepSet_induce_iff.mp hRmax
  have hR₀_sub : R₀ ⊆ U := fun _ ⟨u, _, hu⟩ ↦ hu ▸ u.2
  have hext : ∀ {I : Set α}, K.IsIndepSet I →
      K.setClosedNeighborSet I = K.setClosedNeighborSet I₁ →
      Maximal K.IsIndepSet (I ∪ R₀) ∧ (I ∪ R₀).ncard = I.ncard + R₀.ncard := by
    intro I hI hIEq
    have hmem_N : ∀ {w : α}, w ∈ K.setClosedNeighborSet I₁ ↔ w ∈ I ∨ ∃ u ∈ I, K.Adj u w := by
      intro w
      rw [← hIEq, SimpleGraph.mem_setClosedNeighborSet]
    have hdisj : Disjoint I R₀ := Set.disjoint_left.mpr fun v hvI hvR₀ ↦
      hR₀_sub hvR₀ (hmem_N.mpr (Or.inl hvI))
    have hind : K.IsIndepSet (I ∪ R₀) := by
      rintro a (ha | ha) b (hb | hb) hab hadj
      · exact hI ha hb hab hadj
      · exact hR₀_sub hb (hmem_N.mpr (Or.inr ⟨a, ha, hadj⟩))
      · exact hR₀_sub ha (hmem_N.mpr (Or.inr ⟨b, hb, hadj.symm⟩))
      · exact hR₀_ind ha hb hab hadj
    have hmax : Maximal K.IsIndepSet (I ∪ R₀) := by
      rw [maximal_isIndepSet_iff_forall_exists_adj]
      refine ⟨hind, fun w hw ↦ ?_⟩
      by_cases hwN : w ∈ K.setClosedNeighborSet I₁
      · rcases hmem_N.mp hwN with hwI | ⟨u, huI, huw⟩
        · exact False.elim (hw (Or.inl hwI))
        · exact ⟨u, Or.inl huI, huw⟩
      · obtain ⟨u, huR₀, huw⟩ := hR₀_dom w hwN (fun h ↦ hw (Or.inr h))
        exact ⟨u, Or.inr huR₀, huw⟩
    exact ⟨hmax, Set.ncard_union_eq hdisj⟩
  obtain ⟨hM₁, hcard₁⟩ := hext hI₁ rfl
  obtain ⟨hM₂, hcard₂⟩ := hext hI₂ hN.symm
  intro hUnm
  have heq := isUnmixedGraph_iff.mp hUnm hM₁ hM₂
  rw [hcard₁, hcard₂] at heq
  exact hne (Nat.add_right_cancel heq)

/-- For all integers $n \ge 4$ and $m \ge 4$, the Cartesian product $C_n \square C_m$ is not
unmixed: the $8$-element pinwheel set and $5$-element centered set share the same closed
neighborhood, hence extend to maximal independent sets of distinct cardinalities. -/
theorem not_isUnmixedGraph_cycleGraph_boxProd {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) :
    ¬ IsUnmixedGraph (cycleGraph n □ cycleGraph m) := by
  have hn3 : 3 ≤ n := by omega
  have hm3 : 3 ≤ m := by omega
  let K := cycleGraph n □ cycleGraph m
  let f₁ : Fin 8 → Fin n × Fin m
    | 0 => (⟨0, by omega⟩, ⟨1, by omega⟩)
    | 1 => (⟨2, by omega⟩, ⟨1, by omega⟩)
    | 2 => (⟨1, by omega⟩, ⟨0, by omega⟩)
    | 3 => (⟨1, by omega⟩, ⟨2, by omega⟩)
    | 4 => (⟨n - 1, by omega⟩, ⟨0, by omega⟩)
    | 5 => (⟨0, by omega⟩, ⟨3, by omega⟩)
    | 6 => (⟨3, by omega⟩, ⟨2, by omega⟩)
    | 7 => (⟨2, by omega⟩, ⟨m - 1, by omega⟩)
  let f₂ : Fin 5 → Fin n × Fin m
    | 0 => (⟨1, by omega⟩, ⟨1, by omega⟩)
    | 1 => (⟨n - 1, by omega⟩, ⟨0, by omega⟩)
    | 2 => (⟨0, by omega⟩, ⟨3, by omega⟩)
    | 3 => (⟨3, by omega⟩, ⟨2, by omega⟩)
    | 4 => (⟨2, by omega⟩, ⟨m - 1, by omega⟩)
  have hf₁_inj : Function.Injective f₁ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      first
      | rfl
      | (exfalso; simp only [f₁, Prod.mk.injEq, Fin.mk.injEq] at hij; omega)
  have hf₂_inj : Function.Injective f₂ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      first
      | rfl
      | (exfalso; simp only [f₂, Prod.mk.injEq, Fin.mk.injEq] at hij; omega)
  have hI₁_ind : K.IsIndepSet (Set.range f₁) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hadj
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact hne rfl
      | (simp only [K, f₁, boxProd_adj, cycleGraph_adj_val_iff hn3, cycleGraph_adj_val_iff hm3,
          Fin.mk.injEq] at hadj; omega)
  have hI₂_ind : K.IsIndepSet (Set.range f₂) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hadj
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact hne rfl
      | (simp only [K, f₂, boxProd_adj, cycleGraph_adj_val_iff hn3, cycleGraph_adj_val_iff hm3,
          Fin.mk.injEq] at hadj; omega)
  have hN_eq : K.setClosedNeighborSet (Set.range f₁) = K.setClosedNeighborSet (Set.range f₂) := by
    ext ⟨x, y⟩
    simp only [SimpleGraph.mem_setClosedNeighborSet]
    have hx_lt := x.isLt
    have hy_lt := y.isLt
    have hadj_iff : ∀ a b : Fin n × Fin m, K.Adj a b ↔
        (((b.1.val = a.1.val + 1 ∨ (a.1.val = n - 1 ∧ b.1.val = 0)) ∨
          (a.1.val = b.1.val + 1 ∨ (b.1.val = n - 1 ∧ a.1.val = 0))) ∧ a.2.val = b.2.val) ∨
        (((b.2.val = a.2.val + 1 ∨ (a.2.val = m - 1 ∧ b.2.val = 0)) ∨
          (a.2.val = b.2.val + 1 ∨ (b.2.val = m - 1 ∧ a.2.val = 0))) ∧ a.1.val = b.1.val) := by
      intro a b
      rw [boxProd_adj, cycleGraph_adj_val_iff hn3, cycleGraph_adj_val_iff hm3,
        Fin.ext_iff, Fin.ext_iff]
    constructor
    · rintro (⟨i, hfi⟩ | ⟨_, ⟨i, rfl⟩, hadj⟩)
      · fin_cases i
        · exact Or.inr ⟨f₂ 0, ⟨0, rfl⟩, (hadj_iff _ _).mpr (by rw [← hfi]; dsimp [f₁, f₂]; omega)⟩
        · exact Or.inr ⟨f₂ 0, ⟨0, rfl⟩, (hadj_iff _ _).mpr (by rw [← hfi]; dsimp [f₁, f₂]; omega)⟩
        · exact Or.inr ⟨f₂ 0, ⟨0, rfl⟩, (hadj_iff _ _).mpr (by rw [← hfi]; dsimp [f₁, f₂]; omega)⟩
        · exact Or.inr ⟨f₂ 0, ⟨0, rfl⟩, (hadj_iff _ _).mpr (by rw [← hfi]; dsimp [f₁, f₂]; omega)⟩
        · exact Or.inl ⟨1, hfi⟩
        · exact Or.inl ⟨2, hfi⟩
        · exact Or.inl ⟨3, hfi⟩
        · exact Or.inl ⟨4, hfi⟩
      · rw [hadj_iff] at hadj
        fin_cases i
        · dsimp only [f₁] at hadj
          by_cases hx1 : x.val = 1 ∧ y.val = 1
          · exact Or.inl ⟨0, Prod.ext (Fin.ext hx1.1.symm) (Fin.ext hx1.2.symm)⟩
          · by_cases hb1 : (x.val = n - 1 ∧ y.val = 1) ∨ (x.val = 0 ∧ y.val = 0)
            · exact Or.inr ⟨f₂ 1, ⟨1, rfl⟩, (hadj_iff _ _).mpr (by dsimp [f₂]; omega)⟩
            · exact Or.inr ⟨f₂ 2, ⟨2, rfl⟩, (hadj_iff _ _).mpr (by dsimp [f₂]; omega)⟩
        · dsimp only [f₁] at hadj
          by_cases hx1 : x.val = 1 ∧ y.val = 1
          · exact Or.inl ⟨0, Prod.ext (Fin.ext hx1.1.symm) (Fin.ext hx1.2.symm)⟩
          · by_cases hb3 : (x.val = 3 ∧ y.val = 1) ∨ (x.val = 2 ∧ y.val = 2)
            · exact Or.inr ⟨f₂ 3, ⟨3, rfl⟩, (hadj_iff _ _).mpr (by dsimp [f₂]; omega)⟩
            · exact Or.inr ⟨f₂ 4, ⟨4, rfl⟩, (hadj_iff _ _).mpr (by dsimp [f₂]; omega)⟩
        · dsimp only [f₁] at hadj
          by_cases hx1 : x.val = 1 ∧ y.val = 1
          · exact Or.inl ⟨0, Prod.ext (Fin.ext hx1.1.symm) (Fin.ext hx1.2.symm)⟩
          · by_cases hb1 : x.val = 0 ∧ y.val = 0
            · exact Or.inr ⟨f₂ 1, ⟨1, rfl⟩, (hadj_iff _ _).mpr (by dsimp [f₂]; omega)⟩
            · exact Or.inr ⟨f₂ 4, ⟨4, rfl⟩, (hadj_iff _ _).mpr (by dsimp [f₂]; omega)⟩
        · dsimp only [f₁] at hadj
          by_cases hx1 : x.val = 1 ∧ y.val = 1
          · exact Or.inl ⟨0, Prod.ext (Fin.ext hx1.1.symm) (Fin.ext hx1.2.symm)⟩
          · by_cases hb3 : x.val = 2 ∧ y.val = 2
            · exact Or.inr ⟨f₂ 3, ⟨3, rfl⟩, (hadj_iff _ _).mpr (by dsimp [f₂]; omega)⟩
            · exact Or.inr ⟨f₂ 2, ⟨2, rfl⟩, (hadj_iff _ _).mpr (by dsimp [f₂]; omega)⟩
        · exact Or.inr ⟨f₂ 1, ⟨1, rfl⟩, (hadj_iff _ _).mpr hadj⟩
        · exact Or.inr ⟨f₂ 2, ⟨2, rfl⟩, (hadj_iff _ _).mpr hadj⟩
        · exact Or.inr ⟨f₂ 3, ⟨3, rfl⟩, (hadj_iff _ _).mpr hadj⟩
        · exact Or.inr ⟨f₂ 4, ⟨4, rfl⟩, (hadj_iff _ _).mpr hadj⟩
    · rintro (⟨i, hfi⟩ | ⟨_, ⟨i, rfl⟩, hadj⟩)
      · fin_cases i
        · exact Or.inr ⟨f₁ 0, ⟨0, rfl⟩, (hadj_iff _ _).mpr (by rw [← hfi]; dsimp [f₁, f₂]; omega)⟩
        · exact Or.inl ⟨4, hfi⟩
        · exact Or.inl ⟨5, hfi⟩
        · exact Or.inl ⟨6, hfi⟩
        · exact Or.inl ⟨7, hfi⟩
      · rw [hadj_iff] at hadj
        fin_cases i
        · dsimp only [f₂] at hadj
          by_cases h0 : x.val = 0 ∧ y.val = 1
          · exact Or.inl ⟨0, Prod.ext (Fin.ext h0.1.symm) (Fin.ext h0.2.symm)⟩
          · by_cases h1 : x.val = 2 ∧ y.val = 1
            · exact Or.inl ⟨1, Prod.ext (Fin.ext h1.1.symm) (Fin.ext h1.2.symm)⟩
            · by_cases h2 : x.val = 1 ∧ y.val = 0
              · exact Or.inl ⟨2, Prod.ext (Fin.ext h2.1.symm) (Fin.ext h2.2.symm)⟩
              · have h3 : x.val = 1 ∧ y.val = 2 := by omega
                exact Or.inl ⟨3, Prod.ext (Fin.ext h3.1.symm) (Fin.ext h3.2.symm)⟩
        · exact Or.inr ⟨f₁ 4, ⟨4, rfl⟩, (hadj_iff _ _).mpr hadj⟩
        · exact Or.inr ⟨f₁ 5, ⟨5, rfl⟩, (hadj_iff _ _).mpr hadj⟩
        · exact Or.inr ⟨f₁ 6, ⟨6, rfl⟩, (hadj_iff _ _).mpr hadj⟩
        · exact Or.inr ⟨f₁ 7, ⟨7, rfl⟩, (hadj_iff _ _).mpr hadj⟩
  have hncard_ne : (Set.range f₁).ncard ≠ (Set.range f₂).ncard := by
    rw [Set.ncard_range_of_injective hf₁_inj, Set.ncard_range_of_injective hf₂_inj,
      Nat.card_fin, Nat.card_fin]
    decide
  exact not_isUnmixedGraph_of_same_setClosedNeighborSet hI₁_ind hI₂_ind hN_eq hncard_ne

/-- For integers $n \ge 3$ and $m \ge 3$, if $C_n \square C_m$ is vertex decomposable, then
$n = 3$ or $m = 3$. -/
theorem eq_three_or_eq_three_of_isVertexDecomposable_cycleGraph_boxProd
    {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hVD : IsVertexDecomposable (cycleGraph n □ cycleGraph m)) :
    n = 3 ∨ m = 3 := by
  by_contra hnot
  have hn4 : 4 ≤ n := by omega
  have hm4 : 4 ≤ m := by omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  exact not_isVertexDecomposable_boxProd_of_isCycleFree_three
    (isCycleFree_three_cycleGraph_of_four_le hn4)
    (isCycleFree_three_cycleGraph_of_four_le hm4)
    (not_isIsolated_cycleGraph hn)
    (not_isIsolated_cycleGraph hm)
    hVD

/-- For integers $n \ge 3$ and $m \ge 3$, if $C_n \square C_m$ is Cohen–Macaulay over a field
`K`, then $n = 3$ or $m = 3$. -/
theorem eq_three_or_eq_three_of_isCohenMacaulayGraph_cycleGraph_boxProd
    {K : Type*} [Field K] {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hCM : IsCohenMacaulayGraph K (cycleGraph n □ cycleGraph m)) :
    n = 3 ∨ m = 3 := by
  by_contra hnot
  have hn4 : 4 ≤ n := by omega
  have hm4 : 4 ≤ m := by omega
  have hUnm : IsUnmixedGraph (cycleGraph n □ cycleGraph m) :=
    isUnmixedGraph_iff.mpr fun _ _ hS hT ↦ ncard_eq_ncard_of_isCohenMacaulayGraph hCM hS hT
  exact not_isUnmixedGraph_cycleGraph_boxProd hn4 hm4 hUnm

/-- For integers $n \ge 3$ and $m \ge 3$, if $C_n \square C_m$ is vertex decomposable or
Cohen–Macaulay over a field `K`, then $n = 3$ or $m = 3$. -/
theorem eq_three_or_eq_three_of_cycleGraph_boxProd
    {K : Type*} [Field K] {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (h : IsVertexDecomposable (cycleGraph n □ cycleGraph m) ∨
      IsCohenMacaulayGraph K (cycleGraph n □ cycleGraph m)) :
    n = 3 ∨ m = 3 :=
  h.elim (eq_three_or_eq_three_of_isVertexDecomposable_cycleGraph_boxProd hn hm)
    (eq_three_or_eq_three_of_isCohenMacaulayGraph_cycleGraph_boxProd hn hm)

end CycleBoxProd

end Papers.arxiv_2306_07354

end
