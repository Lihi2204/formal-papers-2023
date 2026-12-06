module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Cominetti, Valerio Dose, Marco
   Scarsini, "Monotonicity of Equilibria in Nonatomic Congestion Games", arXiv:2308.00434 (v2),
   https://arxiv.org/abs/2308.00434, DOI: https://doi.org/10.1016/j.ejor.2024.01.050. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00434.ConstrainedRouting

/-!
# Two-Terminal Series-Parallel Networks and the Bypass Embedding (Proposition 19)

This module formalizes two-terminal series-parallel directed multigraphs, the series-parallel
bypass chain multigraph `chainSPGraph`, and the common-OD series-parallel routing representation
`bypassCRG` of arbitrary congestion games (Proposition 19) from Section 5 of Roberto Cominetti,
Valerio Dose, and Marco Scarsini, *"Monotonicity of Equilibria in Nonatomic Congestion Games"*
(`arXiv:2308.00434v2`).

## Main declarations

- `Papers.arxiv_2308_00434.IsSeriesParallelSubgraph`,
  `Papers.arxiv_2308_00434.IsSeriesParallelGraph`,
  `Papers.arxiv_2308_00434.IsSeriesParallelSubgraph.terminals_mem_and_ne`,
  `Papers.arxiv_2308_00434.IsSeriesParallelSubgraph.edge_endpoints`: inductive two-terminal
  series-parallel multigraph decompositions and structural invariants.
- `Papers.arxiv_2308_00434.chainSPGraph`,
  `Papers.arxiv_2308_00434.chainPath`,
  `Papers.arxiv_2308_00434.chainSPGraph_isSeriesParallelGraph`,
  `Papers.arxiv_2308_00434.bypassRoute`,
  `Papers.arxiv_2308_00434.bypassCRG`,
  `Papers.arxiv_2308_00434.bypassCRGEquiv`,
  `Papers.arxiv_2308_00434.exists_seriesParallel_commonOD_equiv`: the bypass chain network and
  Proposition 19 embedding of an arbitrary finite congestion game into an equivalent common-OD
  series-parallel constrained routing game.

## Source correspondence

- Section 5, Proposition 19,
  and Figure 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_00434

open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-! ### Two-Terminal Series-Parallel Directed Multigraphs and Proposition 19 -/

section SeriesParallel

variable {V E : Type*}

/-- An inductive two-terminal series-parallel decomposition of a directed multigraph `G` on a
vertex subset `verts : Set V` and edge subset `edges : Set E` from `O` to `D`. -/
inductive IsSeriesParallelSubgraph (G : DirectedMultigraph V E) :
    Set V → Set E → V → V → Prop
  | parallel {O D : V} {edges : Set E} (hne : O ≠ D) (hedges : edges.Nonempty)
      (hsrc : ∀ e ∈ edges, G.src e = O) (hdst : ∀ e ∈ edges, G.tgt e = D) :
      IsSeriesParallelSubgraph G {O, D} edges O D
  | series {verts₁ verts₂ : Set V} {edges₁ edges₂ : Set E} {O M D : V}
      (h₁ : IsSeriesParallelSubgraph G verts₁ edges₁ O M)
      (h₂ : IsSeriesParallelSubgraph G verts₂ edges₂ M D)
      (hV : verts₁ ∩ verts₂ = {M}) (hE : Disjoint edges₁ edges₂) :
      IsSeriesParallelSubgraph G (verts₁ ∪ verts₂) (edges₁ ∪ edges₂) O D
  | parallelComp {verts₁ verts₂ : Set V} {edges₁ edges₂ : Set E} {O D : V}
      (h₁ : IsSeriesParallelSubgraph G verts₁ edges₁ O D)
      (h₂ : IsSeriesParallelSubgraph G verts₂ edges₂ O D)
      (hV : verts₁ ∩ verts₂ = {O, D}) (hE : Disjoint edges₁ edges₂) :
      IsSeriesParallelSubgraph G (verts₁ ∪ verts₂) (edges₁ ∪ edges₂) O D

/-- A directed multigraph `G` is a two-terminal series-parallel graph with origin `O` and
destination `D` if `(Set.univ, Set.univ)` admits a series-parallel decomposition from `O` to `D`. -/
def IsSeriesParallelGraph (G : DirectedMultigraph V E) (O D : V) : Prop :=
  IsSeriesParallelSubgraph G Set.univ Set.univ O D

theorem isSeriesParallelGraph_def (G : DirectedMultigraph V E) (O D : V) :
    IsSeriesParallelGraph G O D ↔ IsSeriesParallelSubgraph G Set.univ Set.univ O D := Iff.rfl

/-- Every series-parallel subgraph has distinct terminals `O ≠ D` belonging to `verts` and a
nonempty edge set `edges`. -/
theorem IsSeriesParallelSubgraph.terminals_mem_and_ne {G : DirectedMultigraph V E}
    {verts : Set V} {edges : Set E} {O D : V}
    (h : IsSeriesParallelSubgraph G verts edges O D) :
    O ∈ verts ∧ D ∈ verts ∧ O ≠ D ∧ edges.Nonempty := by
  induction h with
  | parallel hne hedges _ _ => exact ⟨Or.inl rfl, Or.inr rfl, hne, hedges⟩
  | @series verts₁ verts₂ _ _ O M D _ _ hV _ ih₁ ih₂ =>
    rcases ih₁ with ⟨hO₁, _, hOM, hne₁⟩; rcases ih₂ with ⟨_, hD₂, _, _⟩
    refine ⟨Or.inl hO₁, Or.inr hD₂, fun hOD ↦ ?_, hne₁.mono Set.subset_union_left⟩
    have : O ∈ verts₁ ∩ verts₂ := ⟨hO₁, hOD ▸ hD₂⟩
    rw [hV, Set.mem_singleton_iff] at this; exact hOM this
  | parallelComp _ _ _ _ ih₁ _ =>
    rcases ih₁ with ⟨hO₁, hD₁, hOD, hne₁⟩
    exact ⟨Or.inl hO₁, Or.inl hD₁, hOD, hne₁.mono Set.subset_union_left⟩

/-- In a series-parallel subgraph `(verts, edges, O, D)`, every edge `e ∈ edges` has endpoints in
`verts`, never leaves `D` (`G.src e ≠ D`), and never enters `O` (`G.tgt e ≠ O`). -/
theorem IsSeriesParallelSubgraph.edge_endpoints {G : DirectedMultigraph V E}
    {verts : Set V} {edges : Set E} {O D : V}
    (h : IsSeriesParallelSubgraph G verts edges O D) {e : E} (he : e ∈ edges) :
    G.src e ∈ verts ∧ G.tgt e ∈ verts ∧ G.src e ≠ D ∧ G.tgt e ≠ O := by
  induction h with
  | parallel hne _ hsrc hdst =>
    rw [hsrc e he, hdst e he]; exact ⟨Or.inl rfl, Or.inr rfl, hne, hne.symm⟩
  | @series verts₁ verts₂ _ _ O M D h₁ h₂ hV _ ih₁ ih₂ =>
    rcases h₁.terminals_mem_and_ne with ⟨hO₁, _, hOM, _⟩
    rcases h₂.terminals_mem_and_ne with ⟨_, hD₂, hMD, _⟩
    rcases he with he₁ | he₂
    · rcases ih₁ he₁ with ⟨hs₁, hd₁, _, hdO⟩
      refine ⟨Or.inl hs₁, Or.inl hd₁, fun hsD ↦ ?_, hdO⟩
      have : D ∈ verts₁ ∩ verts₂ := ⟨hsD ▸ hs₁, hD₂⟩
      rw [hV, Set.mem_singleton_iff] at this; exact hMD this.symm
    · rcases ih₂ he₂ with ⟨hs₂, hd₂, hsD, _⟩
      refine ⟨Or.inr hs₂, Or.inr hd₂, hsD, fun hdO ↦ ?_⟩
      have : O ∈ verts₁ ∩ verts₂ := ⟨hO₁, hdO ▸ hd₂⟩
      rw [hV, Set.mem_singleton_iff] at this; exact hOM this
  | parallelComp _ _ _ _ ih₁ ih₂ =>
    rcases he with he₁ | he₂
    · rcases ih₁ he₁ with ⟨hs₁, hd₁, hsD, hdO⟩; exact ⟨Or.inl hs₁, Or.inl hd₁, hsD, hdO⟩
    · rcases ih₂ he₂ with ⟨hs₂, hd₂, hsD, hdO⟩; exact ⟨Or.inr hs₂, Or.inr hd₂, hsD, hdO⟩

/-- Two-link `n + 1`-stage series-parallel chain multigraph with vertices `Fin (n + 2)` and edges
`Fin (n + 1) × Bool`. -/
def chainSPGraph (n : ℕ) : DirectedMultigraph (Fin (n + 2)) (Fin (n + 1) × Bool) where
  src e := e.1.castSucc
  tgt e := e.1.succ

@[simp] theorem chainSPGraph_src (n : ℕ) (e : Fin (n + 1) × Bool) :
    (chainSPGraph n).src e = e.1.castSucc := by rfl

@[simp] theorem chainSPGraph_tgt (n : ℕ) (e : Fin (n + 1) × Bool) :
    (chainSPGraph n).tgt e = e.1.succ := by rfl

private theorem chainSPGraph_isSeriesParallelSubgraph (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n),
      IsSeriesParallelSubgraph (chainSPGraph n)
        {v : Fin (n + 2) | v.val ≤ m + 1} {e : Fin (n + 1) × Bool | e.1.val ≤ m}
        0 ⟨m + 1, Nat.add_lt_add_right (Nat.lt_succ_of_le hm) 1⟩ := by
  intro m; induction m with
  | zero =>
    intro hm
    have hv : {v : Fin (n + 2) | v.val ≤ 1} =
        {(0 : Fin (n + 2)), ⟨1, Nat.add_lt_add_right (Nat.lt_succ_of_le hm) 1⟩} := by
      ext ⟨v, hv⟩
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff,
        Fin.val_zero]; omega
    rw [hv]
    refine IsSeriesParallelSubgraph.parallel
      (fun h01 ↦ by have : (0 : ℕ) = 1 := congrArg Fin.val h01; omega)
      ⟨(0, true), by simp⟩ ?_ ?_
    · rintro ⟨⟨k, hk⟩, b⟩ (hk0 : k ≤ 0); ext; change k = 0; omega
    · rintro ⟨⟨k, hk⟩, b⟩ (hk0 : k ≤ 0); ext; change k + 1 = 1; omega
  | succ m ih =>
    intro hm; have hm' : m ≤ n := Nat.le_of_succ_le hm
    let M : Fin (n + 2) := ⟨m + 1, Nat.add_lt_add_right (Nat.lt_succ_of_le hm') 1⟩
    let D : Fin (n + 2) := ⟨m + 2, Nat.add_lt_add_right (Nat.lt_succ_of_le hm) 1⟩
    have h₂ : IsSeriesParallelSubgraph (chainSPGraph n)
        {M, D} {e : Fin (n + 1) × Bool | e.1.val = m + 1} M D := by
      refine IsSeriesParallelSubgraph.parallel (by simp [M, D, Fin.ext_iff])
        ⟨(⟨m + 1, Nat.lt_succ_of_le hm⟩, true), rfl⟩ ?_ ?_
      · rintro ⟨⟨k, hk⟩, b⟩ (hkm : k = m + 1); ext; exact hkm
      · rintro ⟨⟨k, hk⟩, b⟩ (hkm : k = m + 1); ext; dsimp [chainSPGraph, D]; omega
    have hVu : {v : Fin (n + 2) | v.val ≤ m + 1} ∪ {M, D} =
        {v : Fin (n + 2) | v.val ≤ m + 2} := by
      ext ⟨v, _⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.ext_iff, M, D]; omega
    have hEu : {e : Fin (n + 1) × Bool | e.1.val ≤ m} ∪
        {e : Fin (n + 1) × Bool | e.1.val = m + 1} =
        {e : Fin (n + 1) × Bool | e.1.val ≤ m + 1} := by
      ext ⟨⟨k, _⟩, _⟩; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega
    have hVi : {v : Fin (n + 2) | v.val ≤ m + 1} ∩ {M, D} = {M} := by
      ext ⟨v, _⟩
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.ext_iff, M, D]; omega
    have hEd : Disjoint {e : Fin (n + 1) × Bool | e.1.val ≤ m}
        {e : Fin (n + 1) × Bool | e.1.val = m + 1} := by
      rw [Set.disjoint_iff]
      rintro ⟨⟨k, _⟩, _⟩ ⟨h₁, h₂⟩; simp only [Set.mem_ofPred_eq] at h₁ h₂; omega
    rw [← hVu, ← hEu]; exact IsSeriesParallelSubgraph.series (ih hm') h₂ hVi hEd

/-- For every `n : ℕ`, `chainSPGraph n` is a two-terminal series-parallel graph with origin `0`
and destination `Fin.last (n + 1)`. -/
theorem chainSPGraph_isSeriesParallelGraph (n : ℕ) :
    IsSeriesParallelGraph (chainSPGraph n) 0 (Fin.last (n + 1)) := by
  have h := chainSPGraph_isSeriesParallelSubgraph n n le_rfl
  have hV : {v : Fin (n + 2) | v.val ≤ n + 1} = Set.univ := by
    ext ⟨v, _⟩; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
  have hE : {e : Fin (n + 1) × Bool | e.1.val ≤ n} = Set.univ := by
    ext ⟨⟨k, _⟩, _⟩; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
  rw [isSeriesParallelGraph_def, ← hV, ← hE]; exact h

/-- Directed path in `chainSPGraph n` choosing edge `(k, b k)` at each stage `k : Fin (n + 1)`. -/
def chainPath (n : ℕ) (b : Fin (n + 1) → Bool) : List (Fin (n + 1) × Bool) :=
  (List.finRange (n + 1)).map (fun k ↦ (k, b k))

theorem chainPath_def (n : ℕ) (b : Fin (n + 1) → Bool) :
    chainPath n b = (List.finRange (n + 1)).map (fun k ↦ (k, b k)) := by rfl

private theorem chainSPGraph_walk_drop (n : ℕ) (b : Fin (n + 1) → Bool) :
    ∀ (j : ℕ) (hj : j ≤ n + 1),
      IsDirectedWalk (chainSPGraph n) ⟨j, Nat.lt_succ_of_le hj⟩ (Fin.last (n + 1))
        (((List.finRange (n + 1)).drop j).map (fun k ↦ (k, b k))) := by
  intro j; induction hrem : (n + 1) - j generalizing j with
  | zero =>
    intro hj; obtain rfl : j = n + 1 := by omega
    have hdrop : (List.finRange (n + 1)).drop (n + 1) = [] := by simp [List.drop_eq_nil_of_le]
    rw [hdrop, List.map_nil]; exact IsDirectedWalk.nil (Fin.last (n + 1))
  | succ d ih =>
    intro hj; have hjlt : j < n + 1 := by omega
    have hdrop : (List.finRange (n + 1)).drop j =
        (⟨j, hjlt⟩ : Fin (n + 1)) :: (List.finRange (n + 1)).drop (j + 1) := by
      rw [← List.getElem_cons_drop (by simpa using hjlt)]; simp
    rw [hdrop, List.map_cons]
    exact IsDirectedWalk.cons _ _ rfl rfl (ih (j + 1) (by omega) hjlt)

theorem chainPath_isDirectedPath (n : ℕ) (b : Fin (n + 1) → Bool) :
    IsDirectedPath (chainSPGraph n) 0 (Fin.last (n + 1)) (chainPath n b) := by
  rw [isDirectedPath_def]
  refine ⟨by simpa [chainPath] using chainSPGraph_walk_drop n b 0 (Nat.zero_le _), ?_⟩
  rw [walkVertices_def, chainPath, List.map_map, List.nodup_cons]
  refine ⟨fun h ↦ ?_, (List.nodup_finRange (n + 1)).map fun _ _ h ↦ Fin.succ_injective _ h⟩
  rcases List.mem_map.mp h with ⟨k, _, hk⟩
  exact Fin.succ_ne_zero k hk

theorem walkVertices_chainPath (n : ℕ) (b : Fin (n + 1) → Bool) :
    walkVertices (chainSPGraph n) 0 (chainPath n b) =
      0 :: (List.finRange (n + 1)).map Fin.succ := by
  simp [walkVertices_def, chainPath]

@[simp] theorem mem_chainPath_iff (n : ℕ) (b : Fin (n + 1) → Bool)
    (e : Fin (n + 1) × Bool) : e ∈ chainPath n b ↔ e.2 = b e.1 := by
  rcases e with ⟨k, c⟩
  simp only [chainPath, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
  exact ⟨fun ⟨_, rfl, h⟩ ↦ h.symm, fun hc ↦ ⟨k, rfl, hc.symm⟩⟩

private noncomputable def bypassChoice {R : Type*} [Fintype R] [DecidableEq R]
    (s : Finset R) (k : Fin (Fintype.card R + 1)) : Bool :=
  if hk : k.val < Fintype.card R then decide ((Fintype.equivFin R).symm ⟨k.val, hk⟩ ∈ s) else false

/-- Route in `chainSPGraph (Fintype.card R)` encoding a strategy `s : Finset R` via top edges for
`r ∈ s` and zero-cost bypass edges otherwise. -/
noncomputable def bypassRoute {R : Type*} [Fintype R] [DecidableEq R]
    (s : Finset R) : List (Fin (Fintype.card R + 1) × Bool) :=
  chainPath (Fintype.card R) (bypassChoice s)

private noncomputable def bypassStratMap {R : Type*} [Fintype R] [DecidableEq R]
    (s : Finset R) : Finset (Fin (Fintype.card R + 1) × Bool) := (bypassRoute s).toFinset

@[simp] private theorem mem_bypassStratMap_iff {R : Type*} [Fintype R] [DecidableEq R]
    (s : Finset R) (e : Fin (Fintype.card R + 1) × Bool) :
    e ∈ bypassStratMap s ↔ e.2 = bypassChoice s e.1 := by
  simp [bypassStratMap, bypassRoute]

theorem mem_bypassRoute_top_iff {R : Type*} [Fintype R] [DecidableEq R]
    (s : Finset R) (r : R) :
    ((Fintype.equivFin R r).castSucc, true) ∈ bypassRoute s ↔ r ∈ s := by
  simp [bypassRoute, bypassChoice]

private theorem mem_bypassStratMap_top_iff {R : Type*} [Fintype R] [DecidableEq R]
    (s : Finset R) (r : R) :
    ((Fintype.equivFin R r).castSucc, true) ∈ bypassStratMap s ↔ r ∈ s := by
  simp [mem_bypassStratMap_iff, bypassChoice]

private theorem bypassStratMap_injective {R : Type*} [Fintype R] [DecidableEq R] :
    Function.Injective (bypassStratMap (R := R)) := by
  intro s₁ s₂ h; ext r
  rw [← mem_bypassStratMap_top_iff s₁ r, ← mem_bypassStratMap_top_iff s₂ r, h]

/-- The series-parallel bypass constrained routing game associated to a finite-resource congestion
game `G : CongestionGame R H`. -/
noncomputable def bypassCRG {R H : Type*} [Fintype R] [DecidableEq R] (G : CongestionGame R H) :
    ConstrainedRoutingGame (Fin (Fintype.card R + 2)) (Fin (Fintype.card R + 1) × Bool) H where
  graph := chainSPGraph (Fintype.card R)
  cost e x :=
    if hk : e.1.val < Fintype.card R then
      if e.2 then G.cost ((Fintype.equivFin R).symm ⟨e.1.val, hk⟩) x else 0
    else 0
  cost_continuousOn e := by
    split_ifs <;> first | exact G.cost_continuousOn _ | exact continuousOn_const
  cost_monotoneOn e := by
    split_ifs <;> first | exact G.cost_monotoneOn _ | exact monotoneOn_const
  cost_nonneg e x hx := by split_ifs <;> first | exact G.cost_nonneg _ hx | exact le_rfl
  origin _ := 0
  destination _ := Fin.last (Fintype.card R + 1)
  routes h := (G.strategies h).image bypassRoute
  routes_nonempty h := (G.strategies_nonempty h).image _
  routes_isDirectedPath h p hp := by
    rcases Finset.mem_image.mp hp with ⟨s, _, rfl⟩
    exact chainPath_isDirectedPath (Fintype.card R) (bypassChoice s)
  routes_ne_nil h p hp := by
    rcases Finset.mem_image.mp hp with ⟨s, _, rfl⟩
    intro hnil
    have hlen := congrArg List.length hnil
    simp [bypassRoute, chainPath] at hlen
  routes_toFinset_injOn h p₁ hp₁ p₂ hp₂ hfin := by
    rcases Finset.mem_image.mp hp₁ with ⟨s₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨s₂, _, rfl⟩
    exact congrArg bypassRoute (bypassStratMap_injective hfin)

@[simp] theorem bypassCRG_graph {R H : Type*} [Fintype R] [DecidableEq R]
    (G : CongestionGame R H) : (bypassCRG G).graph = chainSPGraph (Fintype.card R) := by rfl

@[simp] theorem bypassCRG_origin {R H : Type*} [Fintype R] [DecidableEq R]
    (G : CongestionGame R H) (h : H) : (bypassCRG G).origin h = 0 := by rfl

@[simp] theorem bypassCRG_destination {R H : Type*} [Fintype R] [DecidableEq R]
    (G : CongestionGame R H) (h : H) :
    (bypassCRG G).destination h = Fin.last (Fintype.card R + 1) := by rfl

@[simp] theorem bypassCRG_routes {R H : Type*} [Fintype R] [DecidableEq R]
    (G : CongestionGame R H) (h : H) :
    (bypassCRG G).routes h = (G.strategies h).image bypassRoute := by rfl

/-- Explicit congestion-game equivalence between `G` and `(bypassCRG G).toCongestionGame`. -/
noncomputable def bypassCRGEquiv {R H : Type*}
    [Fintype R] [Fintype H] [DecidableEq R] (G : CongestionGame R H) :
    GameEquiv G (bypassCRG G).toCongestionGame := by
  have hstr : ∀ h : H, (bypassCRG G).toCongestionGame.strategies h =
      (G.strategies h).image bypassStratMap := fun h ↦ by
    ext s'
    simp [ConstrainedRoutingGame.toCongestionGame_strategies, bypassCRG, bypassStratMap]
  let eS : (h : H) → {s // s ∈ G.strategies h} ≃
      {s' // s' ∈ (bypassCRG G).toCongestionGame.strategies (Equiv.refl H h)} := fun h ↦
    Equiv.ofBijective
      (fun s ↦ ⟨bypassStratMap s.1, by
        change bypassStratMap s.1 ∈ (bypassCRG G).toCongestionGame.strategies h
        rw [hstr h]; exact Finset.mem_image_of_mem bypassStratMap s.2⟩)
      ⟨fun s₁ s₂ h12 ↦ Subtype.ext (bypassStratMap_injective (congrArg Subtype.val h12)),
       fun ⟨s', hs'⟩ ↦ by
         change s' ∈ (bypassCRG G).toCongestionGame.strategies h at hs'
         rw [hstr h, Finset.mem_image] at hs'
         rcases hs' with ⟨s, hs, rfl⟩; exact ⟨⟨s, hs⟩, rfl⟩⟩
  refine ⟨Equiv.refl H, eS, fun {μ f} hf h s ↦ ?_⟩
  have hload_top : ∀ r : R,
      (bypassCRG G).toCongestionGame.flowLoad (transferFlow (Equiv.refl H) eS f)
        ((Fintype.equivFin R r).castSucc, true) = G.flowLoad f r := fun r ↦ by
    rw [CongestionGame.flowLoad_def, CongestionGame.flowLoad_def]
    refine Finset.sum_congr rfl fun h' _ ↦ ?_
    rw [hstr h', Finset.sum_image (fun _ _ _ _ h12 ↦ bypassStratMap_injective h12)]
    refine Finset.sum_congr rfl fun s' hs' ↦ ?_
    have htf : transferFlow (Equiv.refl H) eS f h' (bypassStratMap s') = f h' s' :=
      transferFlow_apply (Equiv.refl H) eS f h' ⟨s', hs'⟩
    have hmem := mem_bypassStratMap_top_iff s' r
    rw [htf]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact False.elim (h₂ (hmem.mp h₁))
    · exact False.elim (h₁ (hmem.mpr h₂))
    · rfl
  change (bypassCRG G).toCongestionGame.strategyCost
      (transferFlow (Equiv.refl H) eS f) (bypassStratMap s.1) = G.strategyCost f s.1
  rw [CongestionGame.strategyCost_def, CongestionGame.strategyCost_def]
  let topMap : R → Fin (Fintype.card R + 1) × Bool :=
    fun r ↦ ((Fintype.equivFin R r).castSucc, true)
  have htop_inj : Function.Injective topMap := fun r₁ r₂ h12 ↦
    (Fintype.equivFin R).injective (Fin.castSucc_injective _ (Prod.mk.inj h12).1)
  have hsub : s.1.image topMap ⊆ bypassStratMap s.1 := fun e he ↦ by
    rcases Finset.mem_image.mp he with ⟨r, hr, rfl⟩
    exact (mem_bypassStratMap_top_iff s.1 r).mpr hr
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h12 ↦ htop_inj h12)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [topMap]; rw [hload_top r]
    simp [ConstrainedRoutingGame.toCongestionGame_cost, bypassCRG]
  · rintro ⟨k, b⟩ he hnot
    rw [mem_bypassStratMap_iff] at he; dsimp [bypassChoice] at he
    by_cases hk : k.val < Fintype.card R
    · simp only [hk, ↓reduceDIte] at he
      cases b
      · simp [ConstrainedRoutingGame.toCongestionGame_cost, bypassCRG]
      · exfalso; apply hnot; rw [Finset.mem_image]
        refine ⟨(Fintype.equivFin R).symm ⟨k.val, hk⟩, of_decide_eq_true he.symm, ?_⟩
        simp [topMap]
    · simp [ConstrainedRoutingGame.toCongestionGame_cost, bypassCRG, hk]

theorem mem_bypassCRGEquiv_strategyEquiv_top_iff {R H : Type*}
    [Fintype R] [Fintype H] [DecidableEq R] (G : CongestionGame R H)
    (h : H) (s : {s // s ∈ G.strategies h}) (r : R) :
    ((Fintype.equivFin R r).castSucc, true) ∈ ((bypassCRGEquiv G).strategyEquiv h s).1 ↔
      r ∈ s.1 := by
  rw [show ((bypassCRGEquiv G).strategyEquiv h s).1 = bypassStratMap s.1 from rfl]
  exact mem_bypassStratMap_top_iff s.1 r

/-- Every congestion game is equivalent to a common-OD constrained routing game over a
series-parallel network. -/
theorem exists_seriesParallel_commonOD_equiv {R H : Type*}
    [Fintype R] [Fintype H] [DecidableEq R] (G : CongestionGame R H) :
    ∃ (CRG : ConstrainedRoutingGame (Fin (Fintype.card R + 2))
        (Fin (Fintype.card R + 1) × Bool) H),
      CRG.IsCommonOD 0 (Fin.last (Fintype.card R + 1)) ∧
        IsSeriesParallelGraph CRG.graph 0 (Fin.last (Fintype.card R + 1)) ∧
        IsEquivalentGame G CRG.toCongestionGame :=
  ⟨bypassCRG G, (ConstrainedRoutingGame.isCommonOD_def _ _ _).mpr fun _ ↦ ⟨rfl, rfl⟩,
    chainSPGraph_isSeriesParallelGraph (Fintype.card R),
    (isEquivalentGame_def _ _).mpr ⟨bypassCRGEquiv G⟩⟩

end SeriesParallel

attribute [nolint defsWithUnderscore]
  IsSeriesParallelGraph chainSPGraph chainPath bypassRoute bypassCRG bypassCRGEquiv

end Papers.arxiv_2308_00434
