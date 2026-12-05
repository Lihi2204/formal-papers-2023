module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Finite matchability under the
   matroidal Hall's condition", arXiv:2305.12803, https://arxiv.org/abs/2305.12803, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.006. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.InfiniteMatching.CantorBernstein
public import PaperLib.Combinatorics.Matroid.Intersection
public import Papers.arxiv_2305_12803.Prelims

import PaperLib.Combinatorics.InfiniteMatching.AharoniKonig

/-!
# Introduction: Infinite Hall, Finite Matroidal Hall, and the Aharoni–Ziv Conjecture

This module formalizes the remaining Section 1 results of Attila Joó, "Finite matchability
under the matroidal Hall's condition" (`arXiv:2305.12803`), building on
`Papers.arxiv_2305_12803.Prelims`:

1. **Aharoni's infinite Hall theorem (`infinite_hall`)**: for an arbitrary bipartite graph
   `G : BipartiteGraph S T`, a matching covering `T` exists if and only if there is no subset
   `X : Set T` such that `botNeighborUnion G X` can be matched into `X` (`CanMatchTo G X`) while no
   matching covers `X` (`¬ HasCoveringMatching G X`). The proof combines Aharoni's infinite König
   duality theorem (`SimpleGraph.IsBipartite.exists_isMatching_isVertexCover`) with the bipartite
   Cantor–Bernstein theorem (`BipartiteGraph.exists_isPerfectMatching_of_coversTop_coversBot`).
   We also formalize the classical "playboy paradox" counterexample (`playboyGraph`) on `ℕ × ℕ`,
   showing that naive cardinal Hall holds for all subsets while no matching covers `Set.univ`,
   together with a positive witness on `BipartiteGraph.natShiftBipartiteGraph`.
2. **Edmonds' finite matroidal matching theorem (`finite_matroidal_hall`)**: for finite matroids
   `M, N : Matroid α` on a common ground set `M.E = N.E`, `(M, N)` is matchable if and only if
   there is no `X ⊆ M.E` with `M.rk X < (N.contractTo X).rk X` (equivalently
   `M.rk X < (N.contractTo X).rank`).
3. **Aharoni–Ziv conjecture (`aharoniZivHallConjectureFor_iff_isMatchable`)**: expresses
   `Matroid.AharoniZivHallConjectureFor α` in terms of `IsMatchable` and
   `HasMatroidalHallCondition`, together with its obstruction formulation
   (`aharoniZivHallConjectureFor_iff_not_isMatchable`).

## Axiom status

- `infinite_hall` and `infinite_hall_hasCoveringMatching` depend on the allowlisted megatheorem
  `SimpleGraph.IsBipartite.exists_isMatching_isVertexCover`.
- `finite_matroidal_hall`, `finite_matroidal_hall_rank`,
  `aharoniZivHallConjectureFor_iff_isMatchable`, `aharoniZivHallConjectureFor_iff_not_isMatchable`,
  and the graph witnesses (`playboyGraph_*`, `natShiftBipartiteGraph_*`) are proved entirely under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2305_12803.botNeighborUnion`,
  `Papers.arxiv_2305_12803.CanMatchTo`, `Papers.arxiv_2305_12803.canMatchTo_iff_induce`,
  `Papers.arxiv_2305_12803.HasCoveringMatching`,
  `Papers.arxiv_2305_12803.infinite_hall`: Aharoni's infinite Hall theorem and neighborhood/
  matching predicates.
- `Papers.arxiv_2305_12803.playboyGraph`,
  `Papers.arxiv_2305_12803.playboyGraph_encard_le_botNeighborUnion`,
  `Papers.arxiv_2305_12803.playboyGraph_canMatchTo_univ`,
  `Papers.arxiv_2305_12803.not_hasCoveringMatching_playboyGraph_univ`,
  `Papers.arxiv_2305_12803.natShiftBipartiteGraph_hasCoveringMatching_univ`: infinite bipartite
  graph witnesses.
- `Papers.arxiv_2305_12803.contractTo_rk_eq_rank`,
  `Papers.arxiv_2305_12803.contractTo_rk_add_rk_sdiff`,
  `Papers.arxiv_2305_12803.finite_matroidal_hall`,
  `Papers.arxiv_2305_12803.finite_matroidal_hall_rank`: Edmonds' finite matroidal matching
  theorem and contraction rank identities.
- `Papers.arxiv_2305_12803.hasMatroidalHallCondition_iff_isMatchable`,
  `Papers.arxiv_2305_12803.aharoniZivHallConjectureFor_iff_isMatchable`,
  `Papers.arxiv_2305_12803.aharoniZivHallConjectureFor_iff_not_isMatchable`: Aharoni–Ziv
  conjecture equivalences in terms of `IsMatchable`.

## Source correspondence

In `Finite_matchability.tex` (`arXiv:2305.12803`):
- Section 1 playboy paradox discussion (lines 110–115): `playboyGraph`,
  `playboyGraph_encard_le_botNeighborUnion`, `playboyGraph_canMatchTo_univ`,
  `not_hasCoveringMatching_playboyGraph_univ`.
- `\label{thm: infinite Hall}` (lines 120–124): `botNeighborUnion`, `CanMatchTo`,
  `HasCoveringMatching`, `infinite_hall`, `infinite_hall_hasCoveringMatching`.
- `\label{thm: matroidal matching finite}` (lines 147–150): `contractTo_rk_eq_rank`,
  `contractTo_rk_add_rk_sdiff`, `finite_matroidal_hall`, `finite_matroidal_hall_rank`.
- `\label{conj: Hall MIC}` (lines 169–176): `hasMatroidalHallCondition_iff_isMatchable`,
  `aharoniZivHallConjectureFor_iff_isMatchable`, `aharoniZivHallConjectureFor_iff_not_isMatchable`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Matroid

namespace Papers.arxiv_2305_12803

/-! ### 1. Aharoni's Infinite Hall Theorem -/

section InfiniteHall

variable {S T : Type*}

/-- The top-part neighborhood `N_G(X)` of a subset `X : Set T` in a bipartite graph
`G : BipartiteGraph S T`, consisting of all `s : S` adjacent to at least one `t ∈ X`. -/
def botNeighborUnion (G : BipartiteGraph S T) (X : Set T) : Set S :=
  {s : S | ∃ t ∈ X, G.Adj s t}

/-- Definitional expansion of `botNeighborUnion`. -/
lemma botNeighborUnion_def (G : BipartiteGraph S T) (X : Set T) :
    botNeighborUnion G X = {s : S | ∃ t ∈ X, G.Adj s t} :=
  rfl

/-- Membership characterization for `botNeighborUnion`. -/
@[simp, grind =]
lemma mem_botNeighborUnion_iff (G : BipartiteGraph S T) (X : Set T) (s : S) :
    s ∈ botNeighborUnion G X ↔ ∃ t ∈ X, G.Adj s t :=
  Iff.rfl

/-- The neighborhood of the empty bottom subset is empty. -/
@[simp]
lemma botNeighborUnion_empty (G : BipartiteGraph S T) : botNeighborUnion G ∅ = ∅ := by
  ext s
  simp

/-- Monotonicity of `botNeighborUnion` with respect to set inclusion. -/
lemma botNeighborUnion_mono (G : BipartiteGraph S T) {X Y : Set T} (hXY : X ⊆ Y) :
    botNeighborUnion G X ⊆ botNeighborUnion G Y :=
  fun _ ⟨t, htX, hadj⟩ ↦ ⟨t, hXY htX, hadj⟩

/-- Predicate asserting that `botNeighborUnion G X` can be matched into `X` in `G`: there exists a
matching `M₁` of `G` covering `botNeighborUnion G X` on the top whose edges all have right
endpoint in `X`. -/
def CanMatchTo (G : BipartiteGraph S T) (X : Set T) : Prop :=
  ∃ M₁ : Set (S × T),
    G.IsMatching M₁ ∧ BipartiteGraph.CoversTop M₁ (botNeighborUnion G X) ∧ ∀ e ∈ M₁, e.2 ∈ X

/-- Definitional expansion of `CanMatchTo`. -/
lemma canMatchTo_def (G : BipartiteGraph S T) (X : Set T) :
    CanMatchTo G X ↔
      ∃ M₁ : Set (S × T),
        G.IsMatching M₁ ∧
          BipartiteGraph.CoversTop M₁ (botNeighborUnion G X) ∧ ∀ e ∈ M₁, e.2 ∈ X :=
  Iff.rfl

/-- `CanMatchTo G X` holds if and only if the induced bipartite subgraph
`G.induce (botNeighborUnion G X) X` admits a matching covering its entire top part. -/
theorem canMatchTo_iff_induce (G : BipartiteGraph S T) (X : Set T) :
    CanMatchTo G X ↔
      ∃ M₁' : Set ((botNeighborUnion G X) × X),
        (G.induce (botNeighborUnion G X) X).IsMatching M₁' ∧
          BipartiteGraph.CoversTop M₁' Set.univ := by
  constructor
  · rintro ⟨M₁, hM₁, hcov, hsub⟩
    refine ⟨{p : (botNeighborUnion G X) × X | (p.1.1, p.2.1) ∈ M₁}, ?_, ?_⟩
    · rw [BipartiteGraph.isMatching_def]
      refine ⟨fun ⟨s, t⟩ hst ↦ ?_,
        fun s t₁ t₂ h₁ h₂ ↦ Subtype.ext (hM₁.eq_of_left h₁ h₂),
        fun s₁ s₂ t h₁ h₂ ↦ Subtype.ext (hM₁.eq_of_right h₁ h₂)⟩
      rw [BipartiteGraph.mem_edgeSet_iff, BipartiteGraph.induce_adj]
      exact hM₁.adj hst
    · rw [BipartiteGraph.coversTop_def]
      intro s _
      obtain ⟨t, ht⟩ := (BipartiteGraph.coversTop_def M₁ (botNeighborUnion G X)).mp hcov s.1 s.2
      exact ⟨⟨t, hsub (s.1, t) ht⟩, ht⟩
  · rintro ⟨M₁', hM₁', hcov'⟩
    refine ⟨Prod.map Subtype.val Subtype.val '' M₁', hM₁'.induce_image, ?_, ?_⟩
    · rw [BipartiteGraph.coversTop_def]
      intro s hs
      obtain ⟨t, ht⟩ := (BipartiteGraph.coversTop_def M₁' Set.univ).mp hcov' ⟨s, hs⟩ trivial
      exact ⟨t.1, ⟨(⟨s, hs⟩, t), ht, rfl⟩⟩
    · rintro _ ⟨⟨s, t⟩, _, rfl⟩
      exact t.2

/-- `CanMatchTo G ∅` holds vacuously for every bipartite graph `G`. -/
@[simp]
lemma canMatchTo_empty (G : BipartiteGraph S T) : CanMatchTo G ∅ := by
  refine ⟨∅, BipartiteGraph.isMatching_empty G, ?_, fun _ h ↦ False.elim h⟩
  simp

/-- Predicate asserting that `G` admits a matching covering `X : Set T` on the bottom part. -/
def HasCoveringMatching (G : BipartiteGraph S T) (X : Set T) : Prop :=
  ∃ M : Set (S × T), G.IsMatching M ∧ BipartiteGraph.CoversBot M X

/-- Definitional expansion of `HasCoveringMatching`. -/
lemma hasCoveringMatching_def (G : BipartiteGraph S T) (X : Set T) :
    HasCoveringMatching G X ↔
      ∃ M : Set (S × T), G.IsMatching M ∧ BipartiteGraph.CoversBot M X :=
  Iff.rfl

/-- Every bipartite graph admits a matching covering `∅` on the bottom part. -/
@[simp]
lemma hasCoveringMatching_empty (G : BipartiteGraph S T) : HasCoveringMatching G ∅ :=
  ⟨∅, BipartiteGraph.isMatching_empty G, BipartiteGraph.coversBot_empty ∅⟩

/-- `HasCoveringMatching` is downward closed under inclusion on the target subset. -/
lemma HasCoveringMatching.mono {G : BipartiteGraph S T} {X Y : Set T}
    (h : HasCoveringMatching G Y) (hXY : X ⊆ Y) : HasCoveringMatching G X := by
  obtain ⟨M, hM, hcov⟩ := h
  exact ⟨M, hM, hcov.mono Subset.rfl hXY⟩

private lemma toSimpleGraph_isBipartite (G : BipartiteGraph S T) : G.toSimpleGraph.IsBipartite := by
  have hbip : G.toSimpleGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    ⟨Set.disjoint_left.mpr fun _ ⟨s, hs⟩ ⟨t, ht⟩ ↦ Sum.inl_ne_inr (hs.trans ht.symm), by
      rintro (s | t) (s' | t') hadj
      · exact False.elim (G.toSimpleGraph_adj_inl_inl s s' hadj)
      · exact Or.inl ⟨⟨s, rfl⟩, ⟨t', rfl⟩⟩
      · exact Or.inr ⟨⟨t, rfl⟩, ⟨s', rfl⟩⟩
      · exact False.elim (G.toSimpleGraph_adj_inr_inr t t' hadj)⟩
  exact hbip.isBipartite

private lemma exists_isMatching_coversBot_of_forall_canMatchTo (G : BipartiteGraph S T)
    (hall : ∀ X : Set T, CanMatchTo G X → HasCoveringMatching G X) :
    ∃ M : Set (S × T), G.IsMatching M ∧ BipartiteGraph.CoversBot M Set.univ := by
  obtain ⟨M₀, C, hM₀, hC, hCM₀, hsel⟩ :=
    (toSimpleGraph_isBipartite G).exists_isMatching_isVertexCover
  let C_S : Set S := {s : S | Sum.inl s ∈ C}
  let C_T : Set T := {t : T | Sum.inr t ∈ C}
  let X : Set T := C_Tᶜ
  have hCS_match : ∀ s ∈ C_S, ∃ t : T, M₀.Adj (Sum.inl s) (Sum.inr t) ∧ t ∈ X := by
    intro s hs
    obtain ⟨v, hv, -⟩ := hM₀ (hCM₀ hs)
    rcases v with s' | t
    · exact False.elim (G.toSimpleGraph_adj_inl_inl s s' (M₀.adj_sub hv))
    · exact ⟨t, hv, fun htC ↦ (hsel hv).mp hs htC⟩
  have hCT_match : ∀ t ∈ C_T, ∃ s : S, M₀.Adj (Sum.inl s) (Sum.inr t) ∧ s ∉ C_S := by
    intro t ht
    obtain ⟨u, hu, -⟩ := hM₀ (hCM₀ ht)
    rcases u with s | t'
    · exact ⟨s, hu.symm, fun hsC ↦ (hsel hu.symm).mp hsC ht⟩
    · exact False.elim (G.toSimpleGraph_adj_inr_inr t t' (M₀.adj_sub hu))
  have hN_eq : botNeighborUnion G X = C_S := by
    ext s
    rw [mem_botNeighborUnion_iff]
    constructor
    · rintro ⟨t, htX, hadj⟩
      have hadj' : G.toSimpleGraph.Adj (Sum.inl s) (Sum.inr t) :=
        (G.toSimpleGraph_adj_inl_inr s t).mpr hadj
      exact (hC hadj').resolve_right htX
    · intro hs
      obtain ⟨t, htM₀, htX⟩ := hCS_match s hs
      exact ⟨t, htX, (G.toSimpleGraph_adj_inl_inr s t).mp (M₀.adj_sub htM₀)⟩
  let M₁ : Set (S × T) := {p : S × T | M₀.Adj (Sum.inl p.1) (Sum.inr p.2) ∧ p.1 ∈ C_S}
  have hcan : CanMatchTo G X := by
    refine ⟨M₁, ?_, ?_, ?_⟩
    · rw [BipartiteGraph.isMatching_def]
      refine ⟨fun ⟨s, t⟩ ⟨hM, _⟩ ↦
          (G.mem_edgeSet_iff s t).mpr ((G.toSimpleGraph_adj_inl_inr s t).mp (M₀.adj_sub hM)),
        fun s t₁ t₂ ⟨h₁, _⟩ ⟨h₂, _⟩ ↦ Sum.inr.inj (hM₀.eq_of_adj_left h₁ h₂),
        fun s₁ s₂ t ⟨h₁, _⟩ ⟨h₂, _⟩ ↦ Sum.inl.inj (hM₀.eq_of_adj_right h₁ h₂)⟩
    · rw [BipartiteGraph.coversTop_def, hN_eq]
      intro s hs
      obtain ⟨t, htM₀, _⟩ := hCS_match s hs
      exact ⟨t, htM₀, hs⟩
    · rintro ⟨s, t⟩ ⟨hM, hs⟩ htC
      exact (hsel hM).mp hs htC
  obtain ⟨M₂, hM₂, hcov₂⟩ := hall X hcan
  let M₁' : Set (C_S × X) := {p | (p.1.1, p.2.1) ∈ M₁}
  have hM₁' : (G.induce C_S X).IsMatching M₁' := by
    rw [BipartiteGraph.isMatching_def]
    refine ⟨fun ⟨s, t⟩ ⟨hM, _⟩ ↦ ?_,
      fun s t₁ t₂ ⟨h₁, _⟩ ⟨h₂, _⟩ ↦ Subtype.ext (Sum.inr.inj (hM₀.eq_of_adj_left h₁ h₂)),
      fun s₁ s₂ t ⟨h₁, _⟩ ⟨h₂, _⟩ ↦ Subtype.ext (Sum.inl.inj (hM₀.eq_of_adj_right h₁ h₂))⟩
    rw [BipartiteGraph.mem_edgeSet_iff, BipartiteGraph.induce_adj]
    exact (G.toSimpleGraph_adj_inl_inr s.1 t.1).mp (M₀.adj_sub hM)
  have hcov₁' : BipartiteGraph.CoversTop M₁' Set.univ := by
    rw [BipartiteGraph.coversTop_def]
    intro s _
    obtain ⟨t, htM₀, htX⟩ := hCS_match s.1 s.2
    exact ⟨⟨t, htX⟩, htM₀, s.2⟩
  let M₂' : Set (C_S × X) := {p | (p.1.1, p.2.1) ∈ M₂}
  have hM₂' : (G.induce C_S X).IsMatching M₂' := by
    rw [BipartiteGraph.isMatching_def]
    refine ⟨fun ⟨s, t⟩ hst ↦ ?_,
      fun s t₁ t₂ h₁ h₂ ↦ Subtype.ext (hM₂.eq_of_left h₁ h₂),
      fun s₁ s₂ t h₁ h₂ ↦ Subtype.ext (hM₂.eq_of_right h₁ h₂)⟩
    rw [BipartiteGraph.mem_edgeSet_iff, BipartiteGraph.induce_adj]
    exact hM₂.adj hst
  have hcov₂' : BipartiteGraph.CoversBot M₂' Set.univ := by
    rw [BipartiteGraph.coversBot_def]
    intro t _
    obtain ⟨s, hs⟩ := (BipartiteGraph.coversBot_def M₂ X).mp hcov₂ t.1 t.2
    have hsCS : s ∈ C_S := by
      rw [← hN_eq, mem_botNeighborUnion_iff]
      exact ⟨t.1, t.2, hM₂.adj hs⟩
    exact ⟨⟨s, hsCS⟩, hs⟩
  obtain ⟨M_perf', -, hPM'⟩ :=
    BipartiteGraph.exists_isPerfectMatching_of_coversTop_coversBot hM₁' hcov₁' hM₂' hcov₂'
  let M_perf : Set (S × T) := Prod.map Subtype.val Subtype.val '' M_perf'
  have hM_perf : G.IsMatching M_perf := hPM'.isMatching.induce_image
  have hM_perf_mem : ∀ ⦃s : S⦄ ⦃t : T⦄, (s, t) ∈ M_perf → s ∈ C_S ∧ t ∈ X := by
    rintro s t ⟨⟨s', t'⟩, _, hEq⟩
    simp only [Prod.map_apply, Prod.mk.injEq] at hEq
    exact ⟨hEq.1 ▸ s'.2, hEq.2 ▸ t'.2⟩
  let M_rest : Set (S × T) := {p : S × T | M₀.Adj (Sum.inl p.1) (Sum.inr p.2) ∧ p.2 ∈ C_T}
  have hM_rest_nmem : ∀ ⦃s : S⦄ ⦃t : T⦄, (s, t) ∈ M_rest → s ∉ C_S ∧ t ∈ C_T := by
    rintro s t ⟨hM, ht⟩
    exact ⟨fun hs ↦ (hsel hM).mp hs ht, ht⟩
  refine ⟨M_perf ∪ M_rest, ?_, ?_⟩
  · rw [BipartiteGraph.isMatching_def]
    refine ⟨Set.union_subset hM_perf.subset_edgeSet fun ⟨s, t⟩ ⟨hM, _⟩ ↦
        (G.mem_edgeSet_iff s t).mpr ((G.toSimpleGraph_adj_inl_inr s t).mp (M₀.adj_sub hM)),
      ?_, ?_⟩
    · rintro s t₁ t₂ (h₁ | h₁) (h₂ | h₂)
      · exact hM_perf.eq_of_left h₁ h₂
      · exact False.elim ((hM_rest_nmem h₂).1 (hM_perf_mem h₁).1)
      · exact False.elim ((hM_rest_nmem h₁).1 (hM_perf_mem h₂).1)
      · exact Sum.inr.inj (hM₀.eq_of_adj_left h₁.1 h₂.1)
    · rintro s₁ s₂ t (h₁ | h₁) (h₂ | h₂)
      · exact hM_perf.eq_of_right h₁ h₂
      · exact False.elim ((hM_perf_mem h₁).2 (hM_rest_nmem h₂).2)
      · exact False.elim ((hM_perf_mem h₂).2 (hM_rest_nmem h₁).2)
      · exact Sum.inl.inj (hM₀.eq_of_adj_right h₁.1 h₂.1)
  · rw [BipartiteGraph.coversBot_def]
    intro t _
    by_cases ht : t ∈ C_T
    · obtain ⟨s, hsM₀, _⟩ := hCT_match t ht
      exact ⟨s, Or.inr ⟨hsM₀, ht⟩⟩
    · obtain ⟨s', hs'⟩ := hPM'.coversBot_univ ⟨t, ht⟩ trivial
      exact ⟨s'.1, Or.inl ⟨(s', ⟨t, ht⟩), hs', rfl⟩⟩

/-- **Aharoni's infinite Hall theorem**: a bipartite graph `G : BipartiteGraph S T` admits a
matching covering `T` on the bottom if and only if there is no `X : Set T` such that
`botNeighborUnion G X` can be matched into `X` while no matching of `G` covers `X`. -/
theorem infinite_hall (G : BipartiteGraph S T) :
    (∃ M : Set (S × T), G.IsMatching M ∧ BipartiteGraph.CoversBot M Set.univ) ↔
      ¬ ∃ X : Set T, CanMatchTo G X ∧ ¬ HasCoveringMatching G X := by
  constructor
  · rintro ⟨M, hM, hcov⟩ ⟨X, _, hno⟩
    exact hno ⟨M, hM, hcov.mono Subset.rfl (Set.subset_univ X)⟩
  · intro hno
    push Not at hno
    exact exists_isMatching_coversBot_of_forall_canMatchTo G hno

/-- Equivalent `HasCoveringMatching` formulation of Aharoni's infinite Hall theorem. -/
theorem infinite_hall_hasCoveringMatching (G : BipartiteGraph S T) :
    HasCoveringMatching G Set.univ ↔
      ¬ ∃ X : Set T, CanMatchTo G X ∧ ¬ HasCoveringMatching G X :=
  infinite_hall G

/-! #### Infinite Graph Witnesses (Playboy Paradox and Shift Graph) -/

/-- The classical "playboy paradox" bipartite graph on `ℕ × ℕ`: bottom vertex `0` is adjacent to
every top vertex `s : ℕ`, while each bottom vertex `s + 1` is adjacent uniquely to `s`. -/
def playboyGraph : BipartiteGraph ℕ ℕ :=
  BipartiteGraph.ofAdj fun s t ↦ t = 0 ∨ t = s + 1

/-- Adjacency characterization for `playboyGraph`. -/
@[simp, grind =]
lemma playboyGraph_adj (s t : ℕ) : playboyGraph.Adj s t ↔ t = 0 ∨ t = s + 1 :=
  Iff.rfl

/-- Every subset `X : Set ℕ` satisfies the naive cardinal Hall condition
`X.encard ≤ (botNeighborUnion playboyGraph X).encard`. -/
theorem playboyGraph_encard_le_botNeighborUnion (X : Set ℕ) :
    X.encard ≤ (botNeighborUnion playboyGraph X).encard := by
  by_cases h0 : (0 : ℕ) ∈ X
  · have hN : botNeighborUnion playboyGraph X = Set.univ := by
      ext s
      simp only [mem_botNeighborUnion_iff, playboyGraph_adj, Set.mem_univ, iff_true]
      exact ⟨0, h0, Or.inl rfl⟩
    rw [hN]
    exact Set.encard_le_encard (Set.subset_univ X)
  · have hinj : Set.InjOn (fun t : ℕ ↦ t - 1) X := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hne₁ : t₁ ≠ 0 := fun h ↦ h0 (h ▸ ht₁)
      have hne₂ : t₂ ≠ 0 := fun h ↦ h0 (h ▸ ht₂)
      dsimp only at heq
      omega
    have himg : (fun t : ℕ ↦ t - 1) '' X ⊆ botNeighborUnion playboyGraph X := by
      rintro s ⟨t, htX, rfl⟩
      have hne : t ≠ 0 := fun h ↦ h0 (h ▸ htX)
      rw [mem_botNeighborUnion_iff]
      exact ⟨t, htX, Or.inr (Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)).symm⟩
    rw [← hinj.encard_image]
    exact Set.encard_le_encard himg

/-- In `playboyGraph`, `botNeighborUnion playboyGraph Set.univ` can be matched into `Set.univ`
via the shift `s ↦ (s, s + 1)`. -/
theorem playboyGraph_canMatchTo_univ : CanMatchTo playboyGraph Set.univ := by
  let M₁ : Set (ℕ × ℕ) := Set.range fun s : ℕ ↦ (s, s + 1)
  refine ⟨M₁, ?_, ?_, fun _ _ ↦ Set.mem_univ _⟩
  · rw [BipartiteGraph.isMatching_def]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨s, rfl⟩
      rw [BipartiteGraph.mem_edgeSet_iff, playboyGraph_adj]
      exact Or.inr rfl
    · rintro s t₁ t₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
      simp only [Prod.mk.injEq] at ha₁ ha₂
      omega
    · rintro s₁ s₂ t ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
      simp only [Prod.mk.injEq] at ha₁ ha₂
      omega
  · rw [BipartiteGraph.coversTop_def]
    intro s _
    exact ⟨s + 1, s, rfl⟩

/-- `playboyGraph` admits no matching covering `Set.univ : Set ℕ` on the bottom, so
`X = Set.univ` witnesses Aharoni's Hall obstruction even though naive cardinal Hall holds. -/
theorem not_hasCoveringMatching_playboyGraph_univ :
    ¬ HasCoveringMatching playboyGraph Set.univ := by
  rintro ⟨M, hM, hcov⟩
  have hshift : ∀ s : ℕ, (s, s + 1) ∈ M := by
    intro s
    obtain ⟨a, ha⟩ := (BipartiteGraph.coversBot_def M Set.univ).mp hcov (s + 1) trivial
    rcases (playboyGraph_adj a (s + 1)).mp (hM.adj ha) with h0 | hsucc
    · omega
    · have ha_eq : a = s := by omega
      exact ha_eq ▸ ha
  obtain ⟨s₀, hs₀⟩ := (BipartiteGraph.coversBot_def M Set.univ).mp hcov 0 trivial
  have h0_eq : 0 = s₀ + 1 := hM.eq_of_left hs₀ (hshift s₀)
  omega

/-- Positive infinite witness under standard Lean axioms: `BipartiteGraph.natShiftBipartiteGraph`
admits a matching covering `Set.univ : Set ℕ` on the bottom. -/
theorem natShiftBipartiteGraph_hasCoveringMatching_univ :
    HasCoveringMatching BipartiteGraph.natShiftBipartiteGraph Set.univ :=
  ⟨BipartiteGraph.natShiftBackwardMatching,
    BipartiteGraph.isMatching_natShiftBackwardMatching,
    BipartiteGraph.coversBot_natShiftBackwardMatching⟩

end InfiniteHall

/-! ### 2. Edmonds' Finite Matroidal Matching Theorem -/

section FiniteMatroidalHall

variable {α : Type*}

/-- For any `X ⊆ N.E`, the natural-number rank `(N.contractTo X).rk X` equals the ambient rank
`(N.contractTo X).rank`. -/
lemma contractTo_rk_eq_rank {N : Matroid α} {X : Set α} (hX : X ⊆ N.E) :
    (N.contractTo X).rk X = (N.contractTo X).rank := by
  rw [← rk_ground, contractTo_ground_of_subset hX]

/-- Unconditional form of `contractTo_rk_eq_rank`: `(N.contractTo X).rk X = (N.contractTo X).rank`
for every `X : Set α`. -/
lemma contractTo_rk_self_eq_rank (N : Matroid α) (X : Set α) :
    (N.contractTo X).rk X = (N.contractTo X).rank := by
  rw [← rk_inter_ground, contractTo_ground, inter_comm X (N.E ∩ X),
    inter_assoc, inter_self, ← contractTo_ground, rk_ground]

/-- Contraction rank identity for `N.contractTo X`: when `RankFinite N` and `X ⊆ N.E`,
`(N.contractTo X).rk X + N.rk (N.E \ X) = N.rank`. -/
lemma contractTo_rk_add_rk_sdiff {N : Matroid α} [RankFinite N] {X : Set α} (hX : X ⊆ N.E) :
    (N.contractTo X).rk X + N.rk (N.E \ X) = N.rank := by
  rw [contractTo_def, contract_rk_add_rk_eq N (N.E \ X) X, union_sdiff_cancel hX, rk_ground]

/-- **Edmonds' finite matroidal matching theorem**: for finite matroids `M, N : Matroid α` on a
common ground set `M.E = N.E`, `(M, N)` is matchable if and only if there is no `X ⊆ M.E` with
`M.rk X < (N.contractTo X).rk X`. -/
theorem finite_matroidal_hall {M N : Matroid α} [M.Finite] (hE : M.E = N.E) :
    IsMatchable M N ↔ ¬ ∃ X ⊆ M.E, M.rk X < (N.contractTo X).rk X := by
  let _ : N.Finite := ⟨hE ▸ M.ground_finite⟩
  constructor
  · rintro ⟨B, hBN, hBM⟩ ⟨X, hXM, hlt⟩
    have hcard : B.ncard = N.rank := hBN.ncard_eq_rank
    have hweak : B.ncard ≤ M.rk X + N.rk (M.E \ X) := hBM.ncard_le_rk_add_rk_compl hBN.indep X
    have hrk : (N.contractTo X).rk X + N.rk (N.E \ X) = N.rank :=
      contractTo_rk_add_rk_sdiff (hE ▸ hXM)
    rw [hE] at hweak
    omega
  · intro hno
    push Not at hno
    obtain ⟨I, X, hIM, hIN, hXM, hcard⟩ := exists_common_indep_ncard_eq_rk_add_rk_compl M N
    have hrk : (N.contractTo X).rk X + N.rk (N.E \ X) = N.rank :=
      contractTo_rk_add_rk_sdiff (hE ▸ hXM)
    have hle_rk : (N.contractTo X).rk X ≤ M.rk X := hno X hXM
    have hrank_le : N.rank ≤ I.ncard := by
      rw [hcard, hE]
      omega
    have hIfin : I.Finite := N.set_finite I hIN.subset_ground
    have heRank_le : N.eRank ≤ N.eRk I := by
      rw [← cast_rank_eq, hIN.eRk_eq_encard, ← hIfin.cast_ncard_eq, Nat.cast_le]
      exact hrank_le
    exact (isMatchable_def M N).mpr ⟨I, hIN.isBase_of_eRk_ge hIfin heRank_le, hIM⟩

/-- Rank-of-contraction formulation of Edmonds' finite matroidal matching theorem: for finite
matroids `M, N : Matroid α` on a common ground set `M.E = N.E`, `(M, N)` is matchable if and
only if there is no `X ⊆ M.E` with `M.rk X < (N.contractTo X).rank`. -/
theorem finite_matroidal_hall_rank {M N : Matroid α} [M.Finite] (hE : M.E = N.E) :
    IsMatchable M N ↔ ¬ ∃ X ⊆ M.E, M.rk X < (N.contractTo X).rank := by
  rw [finite_matroidal_hall hE]
  refine not_congr (exists_congr fun X ↦ and_congr_right fun hXM ↦ ?_)
  rw [contractTo_rk_eq_rank (hE ▸ hXM)]

/-- Concrete finite witnesses illustrating `finite_matroidal_hall` on `Fin 2`:
`(freeOn univ, unif 1 2)` is matchable, whereas `(unif 1 2, freeOn univ)` fails matchability at
`X = Set.univ`. -/
theorem finite_matroidal_hall_fin2_witnesses :
    IsMatchable (freeOn (Set.univ : Set (Fin 2))) (unif 1 2) ∧
      ¬ IsMatchable (unif 1 2) (freeOn (Set.univ : Set (Fin 2))) := by
  constructor
  · rw [finite_matroidal_hall (by simp)]
    rintro ⟨X, -, hlt⟩
    have hle : ((unif 1 2).contractTo X).rk X ≤ X.ncard :=
      rk_le_ncard (Set.toFinite X)
    have hrk : (freeOn (Set.univ : Set (Fin 2))).rk X = X.ncard :=
      (freeOn_indep (Set.subset_univ X)).rk_eq_ncard
    omega
  · rw [finite_matroidal_hall (by simp)]
    push Not
    refine ⟨Set.univ, Subset.rfl, ?_⟩
    have h1 : (unif 1 2).rk Set.univ = 1 := by
      rw [unif_rk_eq]; simp
    have hcon :
        (freeOn (Set.univ : Set (Fin 2))).contractTo Set.univ =
          freeOn (Set.univ : Set (Fin 2)) := by
      simpa using contractTo_ground_self (freeOn (Set.univ : Set (Fin 2)))
    have h2 : ((freeOn (Set.univ : Set (Fin 2))).contractTo Set.univ).rk Set.univ = 2 := by
      rw [hcon, (freeOn_indep Subset.rfl).rk_eq_ncard]
      simp
    omega

end FiniteMatroidalHall

/-! ### 3. The Aharoni–Ziv Conjecture -/

section AharoniZiv

variable {α : Type*}

/-- Reformulation of `Matroid.HasMatroidalHallCondition` in terms of `IsMatchable`. -/
lemma hasMatroidalHallCondition_iff_isMatchable (M N : Matroid α) :
    M.HasMatroidalHallCondition N ↔
      M.E = N.E ∧
        ∀ X ⊆ M.E,
          IsMatchable (N.contractTo X) (M ↾ X) → IsMatchable (M ↾ X) (N.contractTo X) := by
  simp only [hasMatroidalHallCondition_def, isMatchable_def]

/-- `Matroid.AharoniZivHallConjectureFor α` holds if and only if every pair of finitary matroids
`M, N : Matroid α` satisfying `M.HasMatroidalHallCondition N` satisfies `IsMatchable M N`. -/
theorem aharoniZivHallConjectureFor_iff_isMatchable (α : Type*) :
    Matroid.AharoniZivHallConjectureFor α ↔
      ∀ ⦃M N : Matroid α⦄ [M.Finitary] [N.Finitary],
        M.HasMatroidalHallCondition N → IsMatchable M N := by
  simp only [aharoniZivHallConjectureFor_iff, isMatchable_def]

/-- Obstruction formulation of the Aharoni–Ziv conjecture: for finitary matroids `M, N` on a
common ground set `M.E = N.E`, `(M, N)` is not matchable if and only if there exists `X ⊆ M.E`
such that `IsMatchable (N.contractTo X) (M ↾ X)` holds while `IsMatchable (M ↾ X) (N.contractTo X)`
fails. -/
theorem aharoniZivHallConjectureFor_iff_not_isMatchable (α : Type*) :
    Matroid.AharoniZivHallConjectureFor α ↔
      ∀ ⦃M N : Matroid α⦄ [M.Finitary] [N.Finitary], M.E = N.E →
        (¬ IsMatchable M N ↔
          ∃ X ⊆ M.E,
            IsMatchable (N.contractTo X) (M ↾ X) ∧ ¬ IsMatchable (M ↾ X) (N.contractTo X)) := by
  simp only [aharoniZivHallConjectureFor_iff_not_exists_isBase_iff, isMatchable_def]

/-- Unconditional matchability under `HasMatroidalHallCondition` on every countable carrier `α`. -/
theorem isMatchable_of_hasMatroidalHallCondition_of_countable [Countable α]
    {M N : Matroid α} [M.Finitary] [N.Finitary] (h : M.HasMatroidalHallCondition N) :
    IsMatchable M N :=
  (aharoniZivHallConjectureFor_iff_isMatchable α).mp aharoniZivHallConjectureFor_of_countable h

/-- Unconditional matchability under `HasMatroidalHallCondition` on every finite carrier `α`. -/
theorem isMatchable_of_hasMatroidalHallCondition_of_finite [Finite α]
    {M N : Matroid α} (h : M.HasMatroidalHallCondition N) :
    IsMatchable M N :=
  (aharoniZivHallConjectureFor_iff_isMatchable α).mp aharoniZivHallConjectureFor_of_finite h

end AharoniZiv

end Papers.arxiv_2305_12803
