module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Akane Kanno, Ryota
   Ueji, "Behaviors of pairs of dimensions and depths of edge ideals", arXiv:2301.04763,
   https://arxiv.org/abs/2301.04763, DOI: https://doi.org/10.1080/00927872.2023.2186698.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.StanleyReisner.Bouquet
public import Papers.arxiv_2301_04763.Defs

import Papers.arxiv_2301_04763.LargeIndep

/-!
# Bouquet Bounds and the Chordal Inclusion in $C^*(n)$ (`arXiv:2301.04763v1`, Sections 2.2 & 4.2)

This module formalizes the paper-level bouquet characterizations of projective dimension, the
vertex-deletion and perfect-elimination formulas and bounds for edge-ring dimension and depth
(together with the 4-path counterexample to the literal equality in Lemma 4.2(2)), and the main
chordal upper-bound inclusion
$\mathrm{Graph}_{\mathrm{depth},\dim}^{\mathrm{chordal}}(n) \subseteq C^*(n)$ for $n \ge 2$ from
Akihiro Higashitani, Akane Kanno, and Ryota Ueji, *Behaviors of pairs of dimensions and depths of
edge ideals* (`arXiv:2301.04763v1`).

1. **Kimura's bouquet bounds and chordal projective dimension characterizations**:
   Nonemptiness, boundedness above, and attainment (`IsGreatest`) of the flower-count set of
   strongly disjoint bouquet families on any finite simple graph `G`, Kimura's maximum bound
   `sSup {m | ∃ ℬ, G.IsStronglyDisjointBouquets ℬ ∧ (G.bouquetFlowers ℬ).ncard = m} ≤
   G.edgeRingProjDim k`, and the combined chordal equality equating `G.edgeRingProjDim k` with both
   the maximum flower count over semi-strongly disjoint bouquet families and the maximum cardinality
   of a minimal vertex cover of `G`.
2. **Vertex-elimination formulas for `edgeRingDim`, sharp `edgeRingDepth` bounds, and $P_4$
   witness**:
   General vertex-deletion maximum formula `edgeRingDim_eq_max_deleteClosedNbr_deleteVert`, its
   simplicial and perfect-elimination specializations
   `IsSimplicial.edgeRingDim_eq_deleteClosedNbr_add_one` and
   `IsPerfectElimination.edgeRingDim_eq_deleteClosedNbr_zero_add_one`, the two-sided depth sandwich
   `IsPerfectElimination.min_le_edgeRingDepth_and_le_deleteClosedNbr_add_one` at the initial vertex
   `σ 0` of a perfect elimination ordering (paired with the exact equality
   `IsPerfectElimination.edgeRingDepth_eq_min_of_adj_zero` at any neighbor of `σ 0`), and the
   connected chordal 4-vertex counterexample
   `exists_connected_isChordal_isPerfectElimination_edgeRingDepth_ne_min`.
3. **Multiplicative depth–dimension inequality and chordal inclusion in $C^*(n)$**:
   For every finite chordal graph `G` without isolated vertices,
   `(G.edgeRingDim k : ℤ) ≤
   (Nat.card V - G.edgeRingDim k) * (G.edgeRingDim k - G.edgeRingDepth k + 1)`
   (`IsChordal.edgeRingDim_le_mul_of_forall_exists_adj`), proved by strong induction on
   `Nat.card V` after decomposing `G \ N[v]` into its isolated vertices and isolation-free induced
   core. Specializing to connected chordal graphs on `Fin n` (`2 ≤ n`) yields
   `chordalGraphDepthDim k n ⊆ cStar n` (`chordalGraphDepthDim_subset_cStar`), with `n ≥ 2`
   shown sharp at `n = 1` (`not_chordalGraphDepthDim_one_subset_cStar`).

## Main declarations

- `nonempty_ncard_stronglyDisjointBouquetFlowers`, `bddAbove_ncard_stronglyDisjointBouquetFlowers`,
  `isGreatest_sSup_ncard_stronglyDisjointBouquetFlowers`,
  `sSup_ncard_stronglyDisjointBouquetFlowers_le_edgeRingProjDim`,
  `IsChordal.sSup_ncard_bouquetFlowers_eq_sSup_ncard_isMinimalVertexCover`,
  `IsChordal.edgeRingProjDim_eq_sSup_bouquetFlowers_and_isMinimalVertexCover`
- `IsPerfectElimination.isChordal`, `edgeRingDim_eq_max_deleteClosedNbr_deleteVert`,
  `IsSimplicial.edgeRingDim_eq_deleteClosedNbr_add_one`,
  `IsPerfectElimination.edgeRingDim_eq_deleteClosedNbr_zero_add_one`,
  `IsPerfectElimination.min_le_edgeRingDepth_and_le_deleteClosedNbr_add_one`,
  `IsPerfectElimination.edgeRingDepth_eq_min_of_adj_zero`,
  `exists_connected_isChordal_isPerfectElimination_edgeRingDepth_ne_min`
- `IsChordal.edgeRingDim_le_mul_of_forall_exists_adj`, `chordalGraphDepthDim_subset_cStar`,
  `not_chordalGraphDepthDim_one_subset_cStar`

## Source correspondence

- Source document: `main.tex` (`arXiv:2301.04763v1`).
- Section 2.2 (`Bouquets and projective dimensions of S/I(G)`, lines 249–288):
  `nonempty_ncard_stronglyDisjointBouquetFlowers`,
  `bddAbove_ncard_stronglyDisjointBouquetFlowers`,
  `isGreatest_sSup_ncard_stronglyDisjointBouquetFlowers`,
  `sSup_ncard_stronglyDisjointBouquetFlowers_le_edgeRingProjDim`,
  `IsChordal.sSup_ncard_bouquetFlowers_eq_sSup_ncard_isMinimalVertexCover`,
  `IsChordal.edgeRingProjDim_eq_sSup_bouquetFlowers_and_isMinimalVertexCover` (together with
  `SimpleGraph.IsStronglyDisjointBouquets.isSemiStronglyDisjointBouquets`,
  `SimpleGraph.ncard_bouquetFlowers_le_edgeRingProjDim_of_isStronglyDisjointBouquets`,
  `SimpleGraph.ncard_neighborSet_le_edgeRingProjDim`, `SimpleGraph.degree_le_edgeRingProjDim`,
  `SimpleGraph.IsChordal.edgeRingProjDim_eq_sSup_ncard_bouquetFlowers`, and
  `SimpleGraph.IsChordal.edgeRingProjDim_eq_sSup_ncard_isMinimalVertexCover`).
- Section 4.2 (`\label{lem:chordal}`, lines 746–782): `IsPerfectElimination.isChordal`,
  `edgeRingDim_eq_max_deleteClosedNbr_deleteVert`,
  `IsSimplicial.edgeRingDim_eq_deleteClosedNbr_add_one`,
  `IsPerfectElimination.edgeRingDim_eq_deleteClosedNbr_zero_add_one`,
  `IsPerfectElimination.min_le_edgeRingDepth_and_le_deleteClosedNbr_add_one`,
  `IsPerfectElimination.edgeRingDepth_eq_min_of_adj_zero`,
  `exists_connected_isChordal_isPerfectElimination_edgeRingDepth_ne_min`.
- Section 4.2 (`The inclusion \gddcc(n) \subset C^*(n)`, lines 784–809):
  `IsChordal.edgeRingDim_le_mul_of_forall_exists_adj`, `chordalGraphDepthDim_subset_cStar`,
  `not_chordalGraphDepthDim_one_subset_cStar`.

## Formalization notes

- **Statement discrepancy in Lemma 4.2(2) (`\label{lem:chordal}`, `main.tex` lines 749–782,
  `arXiv:2301.04763v1`)**:
  Lemma 4.2(2) states that for a chordal graph $G$ and a perfect elimination ordering
  $v_n, \ldots, v_1$ of $G$,
  $\mathrm{depth}\, G = \min\{\mathrm{depth}(G \setminus N[v_n]) + 1,
  \mathrm{depth}(G \setminus v_n)\}$.
  In the proof (`main.tex` lines 768–772), when $v_n \in C$ for a minimal vertex cover $C$ of $G$
  with $|C| = \mathrm{pdim}\, G$, the reduced cover $C' = C \setminus \{v_n\}$ of $G \setminus v_n$
  need not attain $\mathrm{pdim}(G \setminus v_n)$: on the connected chordal 4-path $P_4$
  (`0 — 1 — 2 — 3`) with perfect elimination ordering $v_4 = 0, v_3 = 1, v_2 = 2, v_1 = 3$,
  $C = \{0, 2\}$ satisfies $|C| = \mathrm{pdim}(P_4) = 2$, whereas $C \setminus \{0\} = \{2\}$ has
  cardinality $1 < 2 = \mathrm{pdim}(P_4 \setminus 0)$ (attained by $\{1, 3\}$ on $1 — 2 — 3$).
  Consequently $\mathrm{depth}(P_4) = 2$, while
  $\min\{\mathrm{depth}(P_4 \setminus N[0]) + 1, \mathrm{depth}(P_4 \setminus 0)\} =
  \min\{2, 1\} = 1$
  (`exists_connected_isChordal_isPerfectElimination_edgeRingDepth_ne_min`). What holds at `σ 0`
  ($= v_n$) for every perfect elimination ordering `σ` is the two-sided inequality
  `min (depth(G \ N[σ 0]) + 1) (depth(G \ σ 0)) ≤ depth G ≤ depth(G \ N[σ 0]) + 1`
  (`IsPerfectElimination.min_le_edgeRingDepth_and_le_deleteClosedNbr_add_one`), while exact
  equality holds at any neighbor $w$ of `σ 0`
  (`IsPerfectElimination.edgeRingDepth_eq_min_of_adj_zero`).
- **Formalization note on isolated vertices in Section 4.2 (`\label{goal}`, `main.tex` lines
  799–808, `arXiv:2301.04763v1`)**:
  First, because $v = v_n$ is simplicial, Lemma 4.2(1) always selects $b = b'' + 1$
  (`IsSimplicial.edgeRingDim_eq_deleteClosedNbr_add_one`), so the $b = b'$ case (which cites
  Lemma 4.2(2) for $a \le a'$) is never needed and only the valid upper bound $a \le a'' + 1$ is
  used. Second, in the $b = b'' + 1$ branch (`main.tex` line 805), the induction step applies
  $b'' \le ((n - \deg v - 1) - b'')(b'' - a'' + 1)$ directly to $G \setminus N[v]$; however,
  deleting $N[v]$ from a connected chordal graph can leave isolated vertices (for example, on
  $P_3$: `0 — 1 — 2` at $v = 0$, $P_3 \setminus N[0] \cong K_1$ has $1 > (1 - 1)(1 - 1 + 1) = 0$).
  Decomposing $H = G \setminus N[v]$ into its isolated-vertex set $I_2$ and isolation-free chordal
  subgraph $H' = H \setminus I_2$ and bounding $|I_2| \le \deg(v)(b - a)$ establishes
  $b \le (|V(G)| - b)(b - a + 1)$ unconditionally for all finite chordal graphs without isolated
  vertices (`IsChordal.edgeRingDim_le_mul_of_forall_exists_adj`), yielding
  `chordalGraphDepthDim_subset_cStar` for all $n \ge 2$.
-/

public section

namespace Papers.arxiv_2301_04763

open SimpleGraph

/-! ### 1. Kimura's Bouquet Maximum Bounds and Chordal Characterizations -/

section BouquetCharacterizations
universe u v
variable {V : Type u}

/-- The set of flower counts `(G.bouquetFlowers ℬ).ncard` of strongly disjoint bouquet families `ℬ`
of `G` is always nonempty (containing `0` via `ℬ = ∅`). -/
theorem nonempty_ncard_stronglyDisjointBouquetFlowers (G : SimpleGraph V) :
    {m : ℕ | ∃ ℬ : Set G.Bouquet,
      G.IsStronglyDisjointBouquets ℬ ∧ (G.bouquetFlowers ℬ).ncard = m}.Nonempty :=
  ⟨0, ∅, G.isStronglyDisjointBouquets_empty, by simp⟩

/-- On a finite vertex type `V`, the set of flower counts of strongly disjoint bouquet families of
`G` is bounded above (by `Nat.card V`). -/
theorem bddAbove_ncard_stronglyDisjointBouquetFlowers [Finite V] (G : SimpleGraph V) :
    BddAbove {m : ℕ | ∃ ℬ : Set G.Bouquet,
      G.IsStronglyDisjointBouquets ℬ ∧ (G.bouquetFlowers ℬ).ncard = m} := by
  refine ⟨Nat.card V, fun _ ⟨ℬ, _, hm⟩ ↦ hm ▸ ?_⟩
  simpa using Set.ncard_le_ncard (Set.subset_univ (G.bouquetFlowers ℬ))

/-- On a finite vertex type `V`, the supremum of flower counts over strongly disjoint bouquet
families of `G` is attained as the greatest element (`IsGreatest`). -/
theorem isGreatest_sSup_ncard_stronglyDisjointBouquetFlowers [Finite V] (G : SimpleGraph V) :
    IsGreatest
      {m : ℕ | ∃ ℬ : Set G.Bouquet,
        G.IsStronglyDisjointBouquets ℬ ∧ (G.bouquetFlowers ℬ).ncard = m}
      (sSup {m : ℕ | ∃ ℬ : Set G.Bouquet,
        G.IsStronglyDisjointBouquets ℬ ∧ (G.bouquetFlowers ℬ).ncard = m}) :=
  ⟨Nat.sSup_mem (nonempty_ncard_stronglyDisjointBouquetFlowers G)
      (bddAbove_ncard_stronglyDisjointBouquetFlowers G),
    fun _ hm ↦ le_csSup (bddAbove_ncard_stronglyDisjointBouquetFlowers G) hm⟩

/-- **Kimura's strongly disjoint bouquet maximum bound**: for every field `k` and finite simple
graph `G`, the maximum flower count over strongly disjoint bouquet families of `G` is at most
`G.edgeRingProjDim k`. -/
theorem sSup_ncard_stronglyDisjointBouquetFlowers_le_edgeRingProjDim (k : Type v) [Field k]
    [Finite V] (G : SimpleGraph V) :
    sSup {m : ℕ | ∃ ℬ : Set G.Bouquet,
      G.IsStronglyDisjointBouquets ℬ ∧ (G.bouquetFlowers ℬ).ncard = m} ≤
      G.edgeRingProjDim k :=
  csSup_le (nonempty_ncard_stronglyDisjointBouquetFlowers G) fun _ ⟨_, hℬ, hm⟩ ↦
    hm ▸ ncard_bouquetFlowers_le_edgeRingProjDim_of_isStronglyDisjointBouquets k hℬ

/-- On any finite chordal graph `G`, the maximum flower count over semi-strongly disjoint bouquet
families of `G` equals the maximum cardinality of a minimal vertex cover of `G`. -/
theorem IsChordal.sSup_ncard_bouquetFlowers_eq_sSup_ncard_isMinimalVertexCover [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) :
    sSup {m : ℕ | ∃ ℬ : Set G.Bouquet,
      G.IsSemiStronglyDisjointBouquets ℬ ∧ (G.bouquetFlowers ℬ).ncard = m} =
      sSup {m : ℕ | ∃ C : Set V, G.IsMinimalVertexCover C ∧ C.ncard = m} :=
  (hG.edgeRingProjDim_eq_sSup_ncard_bouquetFlowers ℚ).symm.trans
    (hG.edgeRingProjDim_eq_sSup_ncard_isMinimalVertexCover ℚ)

/-- Combined chordal projective dimension characterization: over any field `k`,
`G.edgeRingProjDim k` equals both the maximum flower count of a semi-strongly disjoint bouquet
family of `G` and the maximum cardinality of a minimal vertex cover of `G`. -/
theorem IsChordal.edgeRingProjDim_eq_sSup_bouquetFlowers_and_isMinimalVertexCover (k : Type v)
    [Field k] [Finite V] {G : SimpleGraph V} (hG : G.IsChordal) :
    G.edgeRingProjDim k =
        sSup {m : ℕ | ∃ ℬ : Set G.Bouquet,
          G.IsSemiStronglyDisjointBouquets ℬ ∧ (G.bouquetFlowers ℬ).ncard = m} ∧
      G.edgeRingProjDim k =
        sSup {m : ℕ | ∃ C : Set V, G.IsMinimalVertexCover C ∧ C.ncard = m} :=
  ⟨hG.edgeRingProjDim_eq_sSup_ncard_bouquetFlowers k,
    hG.edgeRingProjDim_eq_sSup_ncard_isMinimalVertexCover k⟩

end BouquetCharacterizations

/-! ### 2. Vertex and Perfect-Elimination Formulas, Depth Bounds, and `P_4` Counterexample -/

section EliminationAndCounterexample
universe u v
variable {V : Type u}

/-- Any simple graph `G` admitting a perfect elimination ordering `σ : Fin n ≃ V` is chordal. -/
theorem IsPerfectElimination.isChordal {n : ℕ} {G : SimpleGraph V} {σ : Fin n ≃ V}
    (hσ : G.IsPerfectElimination σ) : G.IsChordal := by
  let e : G.comap σ ≃g G := { toEquiv := σ, map_rel_iff' := Iff.rfl }
  let τ : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  have hτ : (G.comap σ).IsPerfectElimination τ := by
    rw [isPerfectElimination_iff]
    intro i j k hij hik hjk hadj_j hadj_k
    have hij' : τ i < τ j := by simpa [τ] using hij
    have hik' : τ i < τ k := by simpa [τ] using hik
    exact isPerfectElimination_iff.mp hσ hij' hik' (τ.injective.ne hjk) hadj_j hadj_k
  exact e.isChordal_iff.mp (isChordal_iff_exists_isPerfectElimination.mpr ⟨τ, hτ⟩)

/-- **Vertex-deletion maximum formula for `edgeRingDim`**: for every field `k`, finite simple graph
`G`, and vertex `v : V`, `G.edgeRingDim k` equals the maximum of
`(G.induce {u | u ≠ v ∧ ¬ G.Adj v u}).edgeRingDim k + 1` and
`(G.induce {u | u ≠ v}).edgeRingDim k`. -/
theorem edgeRingDim_eq_max_deleteClosedNbr_deleteVert (k : Type v) [Field k] [Finite V]
    (G : SimpleGraph V) (v : V) :
    G.edgeRingDim k =
      max ((G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}).edgeRingDim k + 1)
        ((G.induce {u : V | u ≠ v}).edgeRingDim k) := by
  simp only [edgeRingDim_eq_indepNum]
  exact G.indepNum_eq_max_deleteClosedNbr_deleteVert v

/-- **Simplicial elimination formula for `edgeRingDim`**: if `v` is simplicial in a finite graph
`G`, then `G.edgeRingDim k = (G.induce {u | u ≠ v ∧ ¬ G.Adj v u}).edgeRingDim k + 1`. -/
theorem IsSimplicial.edgeRingDim_eq_deleteClosedNbr_add_one (k : Type v) [Field k] [Finite V]
    {G : SimpleGraph V} {v : V} (hv : G.IsSimplicial v) :
    G.edgeRingDim k = (G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}).edgeRingDim k + 1 := by
  simp only [edgeRingDim_eq_indepNum]
  exact hv.indepNum_eq_deleteClosedNbr_add_one

/-- At the initial vertex `σ 0` of a perfect elimination ordering `σ : Fin (n + 1) ≃ V` of `G`,
`G.edgeRingDim k = (G.induce {u | u ≠ σ 0 ∧ ¬ G.Adj (σ 0) u}).edgeRingDim k + 1`. -/
theorem IsPerfectElimination.edgeRingDim_eq_deleteClosedNbr_zero_add_one (k : Type v) [Field k]
    {n : ℕ} {G : SimpleGraph V} {σ : Fin (n + 1) ≃ V} (hσ : G.IsPerfectElimination σ) :
    G.edgeRingDim k =
      (G.induce {u : V | u ≠ σ 0 ∧ ¬ G.Adj (σ 0) u}).edgeRingDim k + 1 := by
  have : Finite V := Finite.of_equiv (Fin (n + 1)) σ
  exact IsSimplicial.edgeRingDim_eq_deleteClosedNbr_add_one k hσ.isSimplicial_zero

/-- **Sharp perfect-elimination depth sandwich**: for every perfect elimination ordering
`σ : Fin (n + 1) ≃ V` of `G` and field `k`, `G.edgeRingDepth k` lies between
`min ((G.induce {u | u ≠ σ 0 ∧ ¬ G.Adj (σ 0) u}).edgeRingDepth k + 1)
((G.induce {u | u ≠ σ 0}).edgeRingDepth k)` and
`(G.induce {u | u ≠ σ 0 ∧ ¬ G.Adj (σ 0) u}).edgeRingDepth k + 1`. -/
theorem IsPerfectElimination.min_le_edgeRingDepth_and_le_deleteClosedNbr_add_one (k : Type v)
    [Field k] {n : ℕ} {G : SimpleGraph V} {σ : Fin (n + 1) ≃ V}
    (hσ : G.IsPerfectElimination σ) :
    min ((G.induce {u : V | u ≠ σ 0 ∧ ¬ G.Adj (σ 0) u}).edgeRingDepth k + 1)
        ((G.induce {u : V | u ≠ σ 0}).edgeRingDepth k) ≤ G.edgeRingDepth k ∧
      G.edgeRingDepth k ≤
        (G.induce {u : V | u ≠ σ 0 ∧ ¬ G.Adj (σ 0) u}).edgeRingDepth k + 1 := by
  have : Finite V := Finite.of_equiv (Fin (n + 1)) σ
  exact (IsPerfectElimination.isChordal hσ).min_le_edgeRingDepth_and_le_deleteClosedNbr_add_one k
    (σ 0)

/-- **Exact depth recursion at a neighbor of `σ 0`**: for any perfect elimination ordering
`σ : Fin (n + 1) ≃ V` of `G` and any vertex `w` adjacent to `σ 0`, `G.edgeRingDepth k` equals
`min ((G.induce {u | u ≠ w ∧ ¬ G.Adj w u}).edgeRingDepth k + 1)
((G.induce {u | u ≠ w}).edgeRingDepth k)`. -/
theorem IsPerfectElimination.edgeRingDepth_eq_min_of_adj_zero (k : Type v) [Field k] {n : ℕ}
    {G : SimpleGraph V} {σ : Fin (n + 1) ≃ V} (hσ : G.IsPerfectElimination σ) {w : V}
    (hadj : G.Adj (σ 0) w) :
    G.edgeRingDepth k =
      min ((G.induce {u : V | u ≠ w ∧ ¬ G.Adj w u}).edgeRingDepth k + 1)
        ((G.induce {u : V | u ≠ w}).edgeRingDepth k) := by
  have : Finite V := Finite.of_equiv (Fin (n + 1)) σ
  exact (IsPerfectElimination.isChordal hσ).edgeRingDepth_eq_min_of_adj_isSimplicial k
    hσ.isSimplicial_zero hadj

/-- **Counterexample to the literal equality at `σ 0` on `Fin 4`**: over every field `k`, there
exists a connected chordal simple graph `G` on `Fin 4` and a perfect elimination ordering `σ` of `G`
such that `G.edgeRingDepth k` does not equal
`min ((G.induce {u | u ≠ σ 0 ∧ ¬ G.Adj (σ 0) u}).edgeRingDepth k + 1)
((G.induce {u | u ≠ σ 0}).edgeRingDepth k)`. -/
theorem exists_connected_isChordal_isPerfectElimination_edgeRingDepth_ne_min (k : Type v)
    [Field k] :
    ∃ (G : SimpleGraph (Fin 4)) (σ : Fin 4 ≃ Fin 4),
      G.Connected ∧ G.IsChordal ∧ G.IsPerfectElimination σ ∧
        G.edgeRingDepth k ≠
          min ((G.induce {u : Fin 4 | u ≠ σ 0 ∧ ¬ G.Adj (σ 0) u}).edgeRingDepth k + 1)
            ((G.induce {u : Fin 4 | u ≠ σ 0}).edgeRingDepth k) :=
  ⟨pathFour, Equiv.refl (Fin 4), connected_pathFour, isChordal_pathFour,
    isPerfectElimination_pathFour, (min_lt_edgeRingDepth_pathFour k).ne'⟩

end EliminationAndCounterexample

/-! ### 3. Multiplicative Depth–Dimension Bound and `chordalGraphDepthDim k n ⊆ cStar n` -/

section ChordalUpperBound
universe u v
variable {V : Type u}

private lemma natCard_deleteClosedNbr_eq {W : Type u} [Finite W] (G : SimpleGraph W) (v : W) :
    1 + (G.neighborSet v).ncard + Nat.card ↥{u : W | u ≠ v ∧ ¬ G.Adj v u} = Nat.card W := by
  let A : Set W := insert v (G.neighborSet v)
  let S : Set W := {u : W | u ≠ v ∧ ¬ G.Adj v u}
  have hA : A.ncard = 1 + (G.neighborSet v).ncard := by
    rw [Set.ncard_insert_of_notMem (G.loopless.irrefl v) (Set.toFinite _), add_comm]
  have hdisj : Disjoint A S :=
    Set.disjoint_left.mpr fun _ hx hxS ↦ (Set.mem_insert_iff.mp hx).elim hxS.1 hxS.2
  have hunion : A ∪ S = Set.univ := by
    ext x
    simp only [A, S, Set.mem_union, Set.mem_insert_iff, mem_neighborSet, Set.mem_ofPred_eq,
      Set.mem_univ, iff_true]
    exact (em (x = v)).elim (Or.inl ∘ Or.inl) fun hxv ↦
      (em (G.Adj v x)).elim (Or.inl ∘ Or.inr) fun hadj ↦ Or.inr ⟨hxv, hadj⟩
  have htot : (A ∪ S).ncard = Nat.card W := by rw [hunion, Set.ncard_univ]
  rwa [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hA,
    ← Nat.card_coe_set_eq S] at htot

private lemma isolated_split_invariants (k : Type v) [Field k] {Q : Type u} [Finite Q]
    (H : SimpleGraph Q) {I : Set Q} (hI : I = {x : Q | ∀ y : Q, ¬ H.Adj x y}) :
    H.indepNum = I.ncard + (H.induce Iᶜ).indepNum ∧
      H.edgeRingDepth k = I.ncard + (H.induce Iᶜ).edgeRingDepth k ∧
      I.ncard + Nat.card ↥Iᶜ = Nat.card Q ∧
      (∀ x : ↥Iᶜ, ∃ y : ↥Iᶜ, (H.induce Iᶜ).Adj x y) := by
  classical
  have hmemI : ∀ {x : Q}, x ∈ I ↔ ∀ y : Q, ¬ H.Adj x y := fun {x} ↦ by rw [hI]; rfl
  let iso : (⊥ : SimpleGraph ↥I) ⊕g H.induce Iᶜ ≃g H :=
    { toEquiv := Equiv.Set.sumCompl I
      map_rel_iff' := fun {x y} ↦ by
        rcases x with a | a <;> rcases y with b | b
        · simp only [Equiv.Set.sumCompl_apply_inl, sum_adj_inl, bot_adj]
          exact ⟨fun h ↦ hmemI.mp a.2 b.1 h, False.elim⟩
        · simp only [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr]
          exact ⟨fun h ↦ (hmemI.mp a.2 b.1 h).elim, fun h ↦ (not_adj_sum_inl_inr a b h).elim⟩
        · simp only [Equiv.Set.sumCompl_apply_inr, Equiv.Set.sumCompl_apply_inl]
          exact ⟨fun h ↦ (hmemI.mp b.2 a.1 h.symm).elim,
            fun h ↦ (not_adj_sum_inl_inr b a h.symm).elim⟩
        · simp only [Equiv.Set.sumCompl_apply_inr, sum_adj_inr, induce_adj] }
  have hbot_dim : (⊥ : SimpleGraph ↥I).edgeRingDim k = I.ncard := by
    have h := (⊥ : SimpleGraph ↥I).coe_edgeRingDim k
    rw [ringKrullDim_edgeRing_bot, Nat.card_coe_set_eq] at h
    exact_mod_cast h
  have hdim := iso.symm.edgeRingDim_eq k
  rw [edgeRingDim_sum, hbot_dim, edgeRingDim_eq_indepNum, edgeRingDim_eq_indepNum] at hdim
  have hdep := iso.symm.edgeRingDepth_eq k
  rw [edgeRingDepth_sum, edgeRingDepth_bot, Nat.card_coe_set_eq] at hdep
  refine ⟨hdim, hdep, ?_, fun x ↦ ?_⟩
  · rw [Nat.card_coe_set_eq, Set.ncard_add_ncard_compl]
  · have hxnot : ¬ ∀ y : Q, ¬ H.Adj x.1 y := fun hall ↦ x.2 (hmemI.mpr hall)
    push Not at hxnot
    obtain ⟨y, hadj⟩ := hxnot
    exact ⟨⟨y, fun hyI ↦ hmemI.mp hyI x.1 hadj.symm⟩, hadj⟩

private lemma ncard_isolated_inter_adj_le (k : Type v) [Field k] {W : Type u} [Finite W]
    {G : SimpleGraph W} (hG : G.IsChordal) {v w : W} (hv : G.IsSimplicial v) (hvw : G.Adj v w)
    {S : Set W} (hS : S = {u : W | u ≠ v ∧ ¬ G.Adj v u})
    {I₂ : Set ↥S} (hI₂ : I₂ = {x : ↥S | ∀ y : ↥S, ¬ (G.induce S).Adj x y}) :
    {x : ↥S | x ∈ I₂ ∧ G.Adj w x.1}.ncard + G.edgeRingDepth k ≤ G.edgeRingDim k := by
  subst hS hI₂
  let S₀ : Set W := {u : W | u ≠ v ∧ ¬ G.Adj v u}
  let I₀ : Set ↥S₀ := {x : ↥S₀ | ∀ y : ↥S₀, ¬ (G.induce S₀).Adj x y}
  let J : Set ↥S₀ := {x : ↥S₀ | x ∈ I₀ ∧ G.Adj w x.1}
  let U : Set W := {u : W | u ≠ w ∧ ¬ G.Adj w u}
  let f : ↥U → ↥S₀ := fun u ↦
    ⟨u.1, fun huv ↦ u.2.2 (huv ▸ hvw.symm),
      fun hvu ↦ u.2.2 (hv hvw hvu (Ne.symm u.2.1))⟩
  have hf_inj : Function.Injective f :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥S₀ → W) h)
  obtain ⟨T₀, hT₀⟩ := (G.induce U).exists_isNIndepSet_indepNum
  let T : Set ↥S₀ := f '' (T₀ : Set ↥U)
  have hdisj : Disjoint T J := by
    refine Set.disjoint_left.mpr fun _ hxT hxJ ↦ ?_
    rcases hxT with ⟨u, -, rfl⟩
    exact u.2.2 hxJ.2
  have hTJ_ind : (G.induce S₀).IsIndepSet (T ∪ J) := by
    intro x hx y hy hne hadj
    rcases hx with ⟨u₁, hu₁, rfl⟩ | hxJ
    · rcases hy with ⟨u₂, hu₂, rfl⟩ | hyJ
      · exact hT₀.isIndepSet hu₁ hu₂ (fun h ↦ hne (congrArg f h)) hadj
      · exact hyJ.1 (f u₁) hadj.symm
    · exact hxJ.1 y hadj
  let tj : Finset ↥S₀ := (T ∪ J).toFinite.toFinset
  have htj_coe : (tj : Set ↥S₀) = T ∪ J := Set.Finite.coe_toFinset _
  have hTJ_le : (T ∪ J).ncard ≤ (G.induce S₀).indepNum := by
    rw [← htj_coe, Set.ncard_coe_finset]
    exact (htj_coe.symm ▸ hTJ_ind).card_le_indepNum
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset, hT₀.card_eq] at hTJ_le
  have hdim : G.edgeRingDim k = (G.induce S₀).indepNum + 1 := by
    rw [edgeRingDim_eq_indepNum, hv.indepNum_eq_deleteClosedNbr_add_one]
  have hdep₁ : G.edgeRingDepth k ≤ (G.induce U).edgeRingDepth k + 1 :=
    hG.edgeRingDepth_le_deleteClosedNbr_add_one k w
  have hdep₂ : (G.induce U).edgeRingDepth k ≤ (G.induce U).indepNum :=
    (G.induce U).edgeRingDepth_le_indepNum k
  change J.ncard + G.edgeRingDepth k ≤ G.edgeRingDim k
  omega

private lemma ncard_isolated_deleteClosedNbr_le (k : Type v) [Field k] {W : Type u} [Finite W]
    {G : SimpleGraph W} (hG : G.IsChordal) (hno_iso : ∀ u : W, ∃ w : W, G.Adj u w) {v : W}
    (hv : G.IsSimplicial v) {S : Set W} (hS : S = {u : W | u ≠ v ∧ ¬ G.Adj v u})
    {I₂ : Set ↥S} (hI₂ : I₂ = {x : ↥S | ∀ y : ↥S, ¬ (G.induce S).Adj x y}) :
    I₂.ncard ≤ (G.neighborSet v).ncard * (G.edgeRingDim k - G.edgeRingDepth k) := by
  classical
  subst hS hI₂
  let S₀ : Set W := {u : W | u ≠ v ∧ ¬ G.Adj v u}
  let I₀ : Set ↥S₀ := {x : ↥S₀ | ∀ y : ↥S₀, ¬ (G.induce S₀).Adj x y}
  let NF : Finset W := (G.neighborSet v).toFinite.toFinset
  let JF : W → Finset ↥S₀ := fun w ↦ {x : ↥S₀ | x ∈ I₀ ∧ G.Adj w x.1}.toFinite.toFinset
  let IF : Finset ↥S₀ := I₀.toFinite.toFinset
  have hsub : IF ⊆ NF.biUnion JF := by
    intro x hx
    have hxI : x ∈ I₀ := (Set.Finite.mem_toFinset _).mp hx
    obtain ⟨w, hxw⟩ := hno_iso x.1
    have hwv : w ≠ v := fun heq ↦ x.2.2 (heq ▸ hxw.symm)
    have hvw : G.Adj v w := by
      by_contra hnadj
      exact hxI ⟨w, hwv, hnadj⟩ hxw
    exact Finset.mem_biUnion.mpr ⟨w, (Set.Finite.mem_toFinset _).mpr hvw,
      (Set.Finite.mem_toFinset _).mpr ⟨hxI, hxw.symm⟩⟩
  have hcard_IF : I₀.ncard = IF.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hcard_NF : (G.neighborSet v).ncard = NF.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hbound_w : ∀ w ∈ NF, (JF w).card ≤ G.edgeRingDim k - G.edgeRingDepth k := by
    intro w hw
    have hvw : G.Adj v w := (Set.Finite.mem_toFinset _).mp hw
    have hle := ncard_isolated_inter_adj_le k hG hv hvw (S := S₀) rfl (I₂ := I₀) rfl
    have hcard_JF : {x : ↥S₀ | x ∈ I₀ ∧ G.Adj w x.1}.ncard = (JF w).card := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    omega
  change I₀.ncard ≤ (G.neighborSet v).ncard * (G.edgeRingDim k - G.edgeRingDepth k)
  rw [hcard_IF, hcard_NF]
  calc IF.card
      ≤ (NF.biUnion JF).card := Finset.card_le_card hsub
    _ ≤ ∑ w ∈ NF, (JF w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ NF, (G.edgeRingDim k - G.edgeRingDepth k) := Finset.sum_le_sum hbound_w
    _ = NF.card * (G.edgeRingDim k - G.edgeRingDepth k) := by
        rw [Finset.sum_const, smul_eq_mul]

private lemma chordal_mul_bound_strong_ind (k : Type v) [Field k] :
    ∀ (N : ℕ) {W : Type u} [Finite W] (G : SimpleGraph W),
      Nat.card W = N → G.IsChordal → (∀ u : W, ∃ w : W, G.Adj u w) →
      (G.edgeRingDim k : ℤ) ≤
        ((Nat.card W : ℤ) - (G.edgeRingDim k : ℤ)) *
          ((G.edgeRingDim k : ℤ) - (G.edgeRingDepth k : ℤ) + 1) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro W _ G hN hG hno_iso
    by_cases hemp : IsEmpty W
    · have hcard0 : Nat.card W = 0 := Nat.card_eq_zero.mpr (Or.inl hemp)
      have hdim0 : G.edgeRingDim k = 0 := by
        have hle := G.edgeRingDim_le_natCard k
        omega
      rw [hcard0, hdim0]
      simp
    · have : Nonempty W := not_isEmpty_iff.mp hemp
      obtain ⟨v, hv⟩ := hG.exists_isSimplicial
      obtain ⟨w₀, hw₀⟩ := hno_iso v
      have hm_pos : 1 ≤ (G.neighborSet v).ncard :=
        Set.Nonempty.ncard_pos (Set.toFinite _) ⟨w₀, hw₀⟩
      let S : Set W := {u : W | u ≠ v ∧ ¬ G.Adj v u}
      let H : SimpleGraph ↥S := G.induce S
      let I₂ : Set ↥S := {x : ↥S | ∀ y : ↥S, ¬ H.Adj x y}
      let H' : SimpleGraph ↥I₂ᶜ := H.induce I₂ᶜ
      have hcS : 1 + (G.neighborSet v).ncard + Nat.card ↥S = N :=
        hN ▸ natCard_deleteClosedNbr_eq G v
      obtain ⟨hH_ind, hH_dep, hcI, hH'_no_iso⟩ := isolated_split_invariants k H (I := I₂) rfl
      change H.indepNum = I₂.ncard + H'.indepNum at hH_ind
      change H.edgeRingDepth k = I₂.ncard + H'.edgeRingDepth k at hH_dep
      have hcard_lt : Nat.card ↥I₂ᶜ < N := by omega
      have hih := ih (Nat.card ↥I₂ᶜ) hcard_lt H' rfl ((hG.induce S).induce I₂ᶜ) hH'_no_iso
      have hb_eq : G.edgeRingDim k = H.indepNum + 1 := by
        rw [edgeRingDim_eq_indepNum]
        exact hv.indepNum_eq_deleteClosedNbr_add_one
      have ha_le : G.edgeRingDepth k ≤ H.edgeRingDepth k + 1 :=
        hG.edgeRingDepth_le_deleteClosedNbr_add_one k v
      have hab_le : G.edgeRingDepth k ≤ G.edgeRingDim k := G.edgeRingDepth_le_edgeRingDim k
      have hH'_dim : H'.edgeRingDim k = H'.indepNum := H'.edgeRingDim_eq_indepNum k
      have hH'_le_card : H'.indepNum ≤ Nat.card ↥I₂ᶜ := H'.indepNum_le_natCard
      have hc₂_le : I₂.ncard ≤
          (G.neighborSet v).ncard * (G.edgeRingDim k - G.edgeRingDepth k) :=
        ncard_isolated_deleteClosedNbr_le k hG hno_iso hv (S := S) rfl (I₂ := I₂) rfl
      set a : ℤ := (G.edgeRingDepth k : ℤ) with ha_def
      set b : ℤ := (G.edgeRingDim k : ℤ) with hb_def
      set m : ℤ := ((G.neighborSet v).ncard : ℤ) with hm_def
      set c₂ : ℤ := (I₂.ncard : ℤ) with hc₂_def
      have hdim_sub : (H'.edgeRingDim k : ℤ) = b - 1 - c₂ := by omega
      have hcard_sub : (Nat.card ↥I₂ᶜ : ℤ) - (H'.edgeRingDim k : ℤ) = (N : ℤ) - m - b := by omega
      have hnonneg : 0 ≤ (N : ℤ) - m - b := by omega
      have hgap_le : (H'.edgeRingDim k : ℤ) - (H'.edgeRingDepth k : ℤ) + 1 ≤ b - a + 1 := by omega
      have hstep₁ : b - 1 - c₂ ≤ ((N : ℤ) - m - b) * (b - a + 1) := by
        calc b - 1 - c₂
            = (H'.edgeRingDim k : ℤ) := hdim_sub.symm
          _ ≤ ((Nat.card ↥I₂ᶜ : ℤ) - (H'.edgeRingDim k : ℤ)) *
                ((H'.edgeRingDim k : ℤ) - (H'.edgeRingDepth k : ℤ) + 1) := hih
          _ = ((N : ℤ) - m - b) *
                ((H'.edgeRingDim k : ℤ) - (H'.edgeRingDepth k : ℤ) + 1) := by rw [hcard_sub]
          _ ≤ ((N : ℤ) - m - b) * (b - a + 1) := mul_le_mul_of_nonneg_left hgap_le hnonneg
      have hstep₂ : c₂ ≤ m * (b - a) := by
        have hcast : ((G.edgeRingDim k - G.edgeRingDepth k : ℕ) : ℤ) = b - a := by omega
        have hc₂_cast : (I₂.ncard : ℤ) ≤
            ((G.neighborSet v).ncard : ℤ) * ((G.edgeRingDim k - G.edgeRingDepth k : ℕ) : ℤ) := by
          exact_mod_cast hc₂_le
        rw [hc₂_def, hm_def, ← hcast]
        exact hc₂_cast
      have hm_one : (1 : ℤ) ≤ m := by omega
      rw [hN]
      nlinarith

/-- **Multiplicative depth–dimension upper bound for chordal graphs without isolated vertices**:
for every field `k` and finite chordal graph `G` in which every vertex has at least one neighbor,
`(G.edgeRingDim k : ℤ) ≤
(Nat.card V - G.edgeRingDim k) * (G.edgeRingDim k - G.edgeRingDepth k + 1)`. -/
theorem IsChordal.edgeRingDim_le_mul_of_forall_exists_adj (k : Type v) [Field k] [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) (hno_iso : ∀ u : V, ∃ w : V, G.Adj u w) :
    (G.edgeRingDim k : ℤ) ≤
      ((Nat.card V : ℤ) - (G.edgeRingDim k : ℤ)) *
        ((G.edgeRingDim k : ℤ) - (G.edgeRingDepth k : ℤ) + 1) :=
  chordal_mul_bound_strong_ind k (Nat.card V) G rfl hG hno_iso

/-- **Main chordal upper-bound inclusion**: for every field `k` and vertex count `2 ≤ n`,
`chordalGraphDepthDim k n ⊆ cStar n`. -/
theorem chordalGraphDepthDim_subset_cStar (k : Type v) [Field k] {n : ℕ} (hn : 2 ≤ n) :
    chordalGraphDepthDim k n ⊆ cStar n := by
  rintro ⟨a, b⟩ hmem
  have ⟨ha1, hab, hbn1⟩ :=
    bounds_of_mem_graphDepthDim hn (chordalGraphDepthDim_subset_graphDepthDim k n hmem)
  obtain ⟨G, hconn, hG, hp⟩ := mem_chordalGraphDepthDim_iff_edgeRing.mp hmem
  rw [Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl⟩
  have hno_iso : ∀ u : Fin n, ∃ w : Fin n, G.Adj u w := fun u ↦ by
    obtain ⟨z, huz⟩ : ∃ z : Fin n, u ≠ z := by
      refine ⟨if u.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, fun heq ↦ ?_⟩
      have hval := congrArg Fin.val heq
      by_cases hu0 : u.val = 0 <;> simp [hu0] at hval
    obtain ⟨p⟩ := hconn u z
    cases p with
    | nil => exact (huz rfl).elim
    | @cons _ w _ hadj _ => exact ⟨w, hadj⟩
  have hmul := IsChordal.edgeRingDim_le_mul_of_forall_exists_adj k hG hno_iso
  rw [Nat.card_fin] at hmul
  exact mem_cStar_iff_mul.mpr ⟨ha1, hab, hbn1, hmul⟩

/-- Sharpness of `2 ≤ n` in `chordalGraphDepthDim_subset_cStar`: at `n = 1`,
`chordalGraphDepthDim k 1 = {(1, 1)}` whereas `cStar 1 = ∅`. -/
theorem not_chordalGraphDepthDim_one_subset_cStar (k : Type v) [Field k] :
    ¬ chordalGraphDepthDim k 1 ⊆ cStar 1 := by
  rw [chordalGraphDepthDim_one, cStar_one]
  exact fun h ↦ h (Set.mem_singleton (1, 1))

end ChordalUpperBound

end Papers.arxiv_2301_04763

end
