module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, "On the maximum
   number of connected induced subgraphs of a graph", arXiv:2303.01964 (v1),
   https://arxiv.org/abs/2303.01964v1. Original paper copyright (c) 2023 Audace A. V. Dossou-Olory,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2303_01964.ConnectedInducedSubgraphs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Extremal Connected Induced Subgraph Counts for Minimum Degree and Connectivity

For a finite simple graph $G$ of order $n$, let $\eta(G)$ denote the number of connected induced
subgraphs of $G$. Given $n, d \in \mathbb{N}$, the graph $G_{n, d}$ (`extremalMinDegGraph n d`) on
`Fin n` consists of a clique on the $n - 1$ nonzero vertices together with edges joining vertex `0`
to the nonzero vertices `j` satisfying `j.val ≤ d`. Whenever $1 \le n$ and $d \le n - 1$, $G_{n, d}$
has minimum degree $d$, vertex connectivity $d$, edge connectivity $d$ (for $2 \le n$), and exactly
$\eta(G_{n, d}) = 2^n - 2^{n - 1 - d}$ connected induced subgraphs.

This module proves that $G_{n, d}$ is the unique graph (up to isomorphism) maximizing $\eta(G)$ in
each of three prescribed-parameter classes of order-$n$ simple graphs:
1. graphs with minimum degree $\delta$;
2. graphs with vertex connectivity $c$;
3. graphs with edge connectivity $e < n - 1$.

It also establishes the component-increase infimum characterizations of vertex connectivity and edge
connectivity on connected finite graphs, and verifies all hypotheses and strict inequalities jointly
on the non-degenerate 4-cycle $C_4$ (`13 < 14`).

## Main declarations

- **Extremal graph $G_{n, d}$ and structural properties**:
  `extremalMinDegGraph`, `extremalMinDegGraph_def`,
  `extremalMinDegGraph_adj`, `instDecidableRelExtremalMinDegGraphAdj`,
  `extremalMinDegGraph_mono`, `extremalMinDegGraph_eq_top_of_le`,
  `induce_compl_zero_extremalMinDegGraph`,
  `extremalMinDegGraphInduceComplZeroIso`.
- **Degrees, connectivities, and exact $\eta$-counts of $G_{n, d}$**:
  `isUniversal_extremalMinDegGraph_of_le`,
  `degree_extremalMinDegGraph_zero`,
  `degree_extremalMinDegGraph_of_le`,
  `degree_extremalMinDegGraph_of_gt`,
  `minDegree_extremalMinDegGraph`,
  `vertexConnectivity_extremalMinDegGraph`,
  `edgeConnectivity_extremalMinDegGraph`,
  `connectedInducedSubgraphCountAt_extremalMinDegGraph_zero`,
  `connectedInducedSubgraphCount_extremalMinDegGraph`,
  `connectedInducedSubgraphCount_extremalMinDegGraph_strictMono`.
- **Component-increase connectivity characterizations**:
  `vertexConnectivity_eq_iInf_encard_of_connected`,
  `edgeConnectivity_eq_iInf_encard_of_connected`.
- **Unique extremal maximization theorems**:
  `connectedInducedSubgraphCount_lt_extremalMinDegGraph_of_minDegree`,
  `connectedInducedSubgraphCount_lt_extremalMinDegGraph_of_vertexConnectivity`,
  `connectedInducedSubgraphCount_lt_extremalMinDegGraph_of_edgeConnectivity`.
- **Non-degenerate intended-domain witness ($C_4$)**:
  `minDegree_cycleGraph_four`, `vertexConnectivity_cycleGraph_four`,
  `edgeConnectivity_cycleGraph_four`,
  `not_nonempty_iso_cycleGraph_four_extremalMinDegGraph`,
  `connectedInducedSubgraphCount_cycleGraph_four`,
  `connectedInducedSubgraphCount_extremalMinDegGraph_four_two`,
  `connectedInducedSubgraphCount_cycleGraph_four_lt`.

## Source correspondence

- `arXiv:2303.01964v1`:
  - Section 1, lines 79–84: minimum degree $\delta(G)$, vertex connectivity $c(G)$, and edge
    connectivity $e(G)$ via component increase (`vertexConnectivity_eq_iInf_encard_of_connected`,
    `edgeConnectivity_eq_iInf_encard_of_connected`).
  - Section 2, lines 106–116, Proposition 2.1: extremal graph
    $G_{n, \delta}$ (`extremalMinDegGraph`) and unique maximization of $\eta(G)$ for fixed order and
    minimum degree (`connectedInducedSubgraphCount_lt_extremalMinDegGraph_of_minDegree`).
  - Section 2, lines 140–168, Theorem 2.3: exact rooted count
    $\eta(G_{n, x})_u = 1 + (2^x - 1) 2^{n - 1 - x}$
    (`connectedInducedSubgraphCountAt_extremalMinDegGraph_zero`), total count
    $\eta(G_{n, x}) = 2^n - 2^{n - 1 - x}$ (`connectedInducedSubgraphCount_extremalMinDegGraph`),
    strict monotonicity in $x$ (`connectedInducedSubgraphCount_extremalMinDegGraph_strictMono`), and
    unique maximization of $\eta(G)$ for fixed order and vertex connectivity
    (`connectedInducedSubgraphCount_lt_extremalMinDegGraph_of_vertexConnectivity`) or edge
    connectivity $e < n - 1$
    (`connectedInducedSubgraphCount_lt_extremalMinDegGraph_of_edgeConnectivity`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01964

open SimpleGraph

/-! ### The extremal graph $G_{n, d}$ and its structural properties -/

section ExtremalGraph

/-- The extremal graph $G_{n, d}$ on `Fin n`, formed by a clique on all nonzero vertices together
with edges between `0` and the nonzero vertices `j` satisfying `j.val ≤ d`. -/
def extremalMinDegGraph (n d : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧
    ((i.val ≠ 0 ∧ j.val ≠ 0) ∨ (i.val = 0 ∧ j.val ≤ d) ∨ (j.val = 0 ∧ i.val ≤ d))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun h' ↦ .inl ⟨h'.2, h'.1⟩)
    (fun h' ↦ h'.elim (.inr ∘ .inr) (.inr ∘ .inl))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit structure unfolding of `extremalMinDegGraph`. -/
theorem extremalMinDegGraph_def (n d : ℕ) :
    extremalMinDegGraph n d =
      { Adj := fun i j ↦ i ≠ j ∧
          ((i.val ≠ 0 ∧ j.val ≠ 0) ∨ (i.val = 0 ∧ j.val ≤ d) ∨ (j.val = 0 ∧ i.val ≤ d))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun h' ↦ .inl ⟨h'.2, h'.1⟩)
          (fun h' ↦ h'.elim (.inr ∘ .inr) (.inr ∘ .inl))⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := (rfl)

@[simp, grind =] theorem extremalMinDegGraph_adj {n d : ℕ} {i j : Fin n} :
    (extremalMinDegGraph n d).Adj i j ↔
      i ≠ j ∧ ((i.val ≠ 0 ∧ j.val ≠ 0) ∨ (i.val = 0 ∧ j.val ≤ d) ∨ (j.val = 0 ∧ i.val ≤ d)) :=
  .rfl

/-- Decidability of adjacency in `extremalMinDegGraph`. -/
instance instDecidableRelExtremalMinDegGraphAdj (n d : ℕ) :
    DecidableRel (extremalMinDegGraph n d).Adj :=
  fun i j ↦ inferInstanceAs (Decidable
    (i ≠ j ∧ ((i.val ≠ 0 ∧ j.val ≠ 0) ∨ (i.val = 0 ∧ j.val ≤ d) ∨ (j.val = 0 ∧ i.val ≤ d))))

/-- Increasing the degree parameter `d` yields a spanning supergraph of `extremalMinDegGraph`. -/
@[gcongr] theorem extremalMinDegGraph_mono {n d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    extremalMinDegGraph n d₁ ≤ extremalMinDegGraph n d₂ := by
  intro i j h
  rw [extremalMinDegGraph_adj] at h ⊢
  refine ⟨h.1, h.2.elim .inl (fun h' ↦ h'.elim ?_ ?_)⟩
  · exact fun ⟨hi, hj⟩ ↦ .inr (.inl ⟨hi, hj.trans hd⟩)
  · exact fun ⟨hj, hi⟩ ↦ .inr (.inr ⟨hj, hi.trans hd⟩)

/-- Whenever `n - 1 ≤ d`, `extremalMinDegGraph n d` is the complete graph on `Fin n`. -/
theorem extremalMinDegGraph_eq_top_of_le {n d : ℕ} (hd : n - 1 ≤ d) :
    extremalMinDegGraph n d = ⊤ := by
  ext i j
  simp only [extremalMinDegGraph_adj, top_adj]
  refine ⟨And.left, fun hne ↦ ⟨hne, ?_⟩⟩
  by_cases hi : i.val = 0
  · exact .inr (.inl ⟨hi, by omega⟩)
  · by_cases hj : j.val = 0
    · exact .inr (.inr ⟨hj, by omega⟩)
    · exact .inl ⟨hi, hj⟩

/-- Deleting vertex `0` from `extremalMinDegGraph n d` yields the complete graph on `{0}ᶜ`. -/
@[simp] theorem induce_compl_zero_extremalMinDegGraph {n d : ℕ} (hn : 1 ≤ n) :
    (extremalMinDegGraph n d).induce ({(⟨0, hn⟩ : Fin n)}ᶜ : Set (Fin n)) = ⊤ := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
  rw [induce_adj, extremalMinDegGraph_adj, top_adj]
  exact ⟨fun h hsub ↦ h.1 (congrArg Subtype.val hsub),
    fun hne ↦ ⟨fun hij ↦ hne (Subtype.ext hij), .inl ⟨hi0, hj0⟩⟩⟩

/-- Canonical graph isomorphism between the subgraph of `extremalMinDegGraph n d` induced by `{0}ᶜ`
and the complete graph `⊤ : SimpleGraph (Fin (n - 1))`. -/
def extremalMinDegGraphInduceComplZeroIso {n d : ℕ} (hn : 1 ≤ n) :
    (extremalMinDegGraph n d).induce ({(⟨0, hn⟩ : Fin n)}ᶜ : Set (Fin n)) ≃g
      (⊤ : SimpleGraph (Fin (n - 1))) where
  toFun x := ⟨x.1.val - 1, by
    have hx0 : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h)
    omega⟩
  invFun y := ⟨⟨y.val + 1, by omega⟩, fun h ↦ by
    have := congrArg Fin.val h
    dsimp at this
    omega⟩
  left_inv x := by
    have hx0 : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h)
    ext
    dsimp
    omega
  right_inv y := by ext; simp
  map_rel_iff' := by
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    dsimp only [Equiv.coe_fn_mk]
    rw [top_adj, induce_adj, extremalMinDegGraph_adj]
    refine ⟨fun hne ↦ ⟨fun hij ↦ hne (by subst hij; rfl), .inl ⟨hi0, hj0⟩⟩, fun h hsub ↦ h.1 ?_⟩
    have hval : i.val - 1 = j.val - 1 := congrArg Fin.val hsub
    change i = j
    exact Fin.ext (by omega)

@[simp] theorem extremalMinDegGraphInduceComplZeroIso_apply {n d : ℕ} (hn : 1 ≤ n)
    (x : ({(⟨0, hn⟩ : Fin n)}ᶜ : Set (Fin n))) :
    (extremalMinDegGraphInduceComplZeroIso (d := d) hn x).val = x.1.val - 1 := (rfl)

@[simp] theorem extremalMinDegGraphInduceComplZeroIso_symm_apply {n d : ℕ} (hn : 1 ≤ n)
    (y : Fin (n - 1)) :
    ((extremalMinDegGraphInduceComplZeroIso (d := d) hn).symm y : Fin n).val = y.val + 1 := (rfl)

/-! ### Degrees and connectivities of $G_{n, d}$ -/

private def finEquivNeighborZero {n d : ℕ} (hd : d ≤ n - 1) :
    Fin d ≃ {j : Fin n // j.val ≠ 0 ∧ j.val ≤ d} where
  toFun k := ⟨⟨k.val + 1, by omega⟩, Nat.succ_ne_zero k.val, by dsimp; omega⟩
  invFun j := ⟨j.1.val - 1, by have := j.2.1; have := j.2.2; omega⟩
  left_inv k := by ext; simp
  right_inv j := by ext; have := j.2.1; dsimp; omega

private def finSubEquivNonNeighborZero (n d : ℕ) :
    Fin (n - 1 - d) ≃ {j : Fin n // d < j.val} where
  toFun k := ⟨⟨d + 1 + k.val, by omega⟩, by dsimp; omega⟩
  invFun j := ⟨j.1.val - (d + 1), by have := j.1.isLt; have := j.2; omega⟩
  left_inv k := by ext; dsimp; omega
  right_inv j := by ext; have := j.2; dsimp; omega

private lemma neighborSet_extremalMinDegGraph_zero {n d : ℕ} (hn : 1 ≤ n) :
    (extremalMinDegGraph n d).neighborSet ⟨0, hn⟩ = {j : Fin n | j.val ≠ 0 ∧ j.val ≤ d} := by
  ext j
  rw [mem_neighborSet, extremalMinDegGraph_adj, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hne, h⟩ ↦ ?_, fun ⟨hj0, hjd⟩ ↦
    ⟨fun h ↦ hj0 (congrArg Fin.val h).symm, .inr (.inl ⟨rfl, hjd⟩)⟩⟩
  have hj0 : j.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0.symm)
  refine ⟨hj0, ?_⟩
  rcases h with ⟨h0, _⟩ | ⟨_, hjd⟩ | ⟨hj0', _⟩
  · exact (h0 rfl).elim
  · exact hjd
  · exact (hj0 hj0').elim

/-- Every nonzero vertex `i : Fin n` with `i.val ≤ d` is universal in `extremalMinDegGraph n d`. -/
theorem isUniversal_extremalMinDegGraph_of_le {n d : ℕ} {i : Fin n} (hi0 : i.val ≠ 0)
    (hid : i.val ≤ d) : (extremalMinDegGraph n d).IsUniversal i := by
  intro j hij
  rw [extremalMinDegGraph_adj]
  refine ⟨hij, ?_⟩
  by_cases hj0 : j.val = 0
  · exact .inr (.inr ⟨hj0, hid⟩)
  · exact .inl ⟨hi0, hj0⟩

/-- In `extremalMinDegGraph n d` with `1 ≤ n` and `d ≤ n - 1`, vertex `0` has degree `d`. -/
theorem degree_extremalMinDegGraph_zero {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n - 1) :
    (extremalMinDegGraph n d).degree ⟨0, hn⟩ = d := by
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    neighborSet_extremalMinDegGraph_zero hn]
  exact (Nat.card_congr (finEquivNeighborZero hd).symm).trans (Nat.card_fin d)

/-- Every nonzero vertex `i : Fin n` with `i.val ≤ d` has degree `n - 1` in
`extremalMinDegGraph n d`. -/
theorem degree_extremalMinDegGraph_of_le {n d : ℕ} {i : Fin n} (hi0 : i.val ≠ 0)
    (hid : i.val ≤ d) : (extremalMinDegGraph n d).degree i = n - 1 := by
  have hfn : (extremalMinDegGraph n d).neighborFinset i = Finset.univ.erase i := by
    ext j
    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.ne', fun hji ↦ isUniversal_extremalMinDegGraph_of_le hi0 hid hji.symm⟩
  rw [← card_neighborFinset_eq_degree, hfn, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_fin]

/-- Every vertex `i : Fin n` with `d < i.val` has degree `n - 2` in `extremalMinDegGraph n d`. -/
theorem degree_extremalMinDegGraph_of_gt {n d : ℕ} {i : Fin n} (hid : d < i.val) :
    (extremalMinDegGraph n d).degree i = n - 2 := by
  have hn : 1 ≤ n := by omega
  let z : Fin n := ⟨0, hn⟩
  have hiz : i ≠ z := fun h ↦ by have := congrArg Fin.val h; dsimp [z] at this; omega
  have hfn : (extremalMinDegGraph n d).neighborFinset i = (Finset.univ.erase z).erase i := by
    ext j
    simp only [mem_neighborFinset, extremalMinDegGraph_adj, Finset.mem_erase, Finset.mem_univ,
      and_true]
    refine ⟨fun ⟨hij, h⟩ ↦ ⟨hij.symm, fun hjz ↦ ?_⟩, fun ⟨hji, hjz⟩ ↦ ⟨hji.symm, .inl ⟨by omega,
      fun hj0 ↦ hjz (Fin.ext hj0)⟩⟩⟩
    have hj0 : j.val = 0 := congrArg Fin.val hjz
    rcases h with ⟨_, hj0'⟩ | ⟨hi0, _⟩ | ⟨_, hle⟩ <;> omega
  have hmem : i ∈ (Finset.univ : Finset (Fin n)).erase z :=
    Finset.mem_erase.mpr ⟨hiz, Finset.mem_univ i⟩
  rw [← card_neighborFinset_eq_degree, hfn, Finset.card_erase_of_mem hmem,
    Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_fin]
  omega

/-- For `1 ≤ n` and `d ≤ n - 1`, `extremalMinDegGraph n d` has minimum degree `d`. -/
theorem minDegree_extremalMinDegGraph {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n - 1) :
    (extremalMinDegGraph n d).minDegree = d := by
  let z : Fin n := ⟨0, hn⟩
  have : Nonempty (Fin n) := ⟨z⟩
  refine le_antisymm ?_ ?_
  · exact ((extremalMinDegGraph n d).minDegree_le_degree z).trans_eq
      (degree_extremalMinDegGraph_zero hn hd)
  · refine (extremalMinDegGraph n d).le_minDegree_of_forall_le_degree d fun i ↦ ?_
    by_cases hi0 : i.val = 0
    · rw [(Fin.ext hi0 : i = z), degree_extremalMinDegGraph_zero hn hd]
    · by_cases hid : i.val ≤ d
      · rw [degree_extremalMinDegGraph_of_le hi0 hid]
        exact hd
      · rw [degree_extremalMinDegGraph_of_gt (Nat.lt_of_not_ge hid)]
        omega

private lemma isVertexConnected_extremalMinDegGraph {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n - 1) :
    (extremalMinDegGraph n d).IsVertexConnected d := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast (by omega : d + 1 ≤ n)
  · let N₀ : Set (Fin n) := {j : Fin n | j.val ≠ 0 ∧ j.val ≤ d}
    have hcardN : N₀.encard = d := by
      rw [← ENat.card_coe_set_eq]
      have heq : ENat.card N₀ = ENat.card (Fin d) :=
        ENat.card_congr (finEquivNeighborZero hd).symm
      rw [heq, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    have hnotSub : ¬ N₀ ⊆ s := fun hsub ↦ (Set.encard_le_encard hsub).not_gt (hcardN ▸ hs)
    obtain ⟨w, hwN, hws⟩ := Set.not_subset.mp hnotSub
    have huniv := isUniversal_extremalMinDegGraph_of_le hwN.1 hwN.2
    let w' : (sᶜ : Set (Fin n)) := ⟨w, hws⟩
    have hreach : ∀ u : (sᶜ : Set (Fin n)),
        ((extremalMinDegGraph n d).induce sᶜ).Reachable w' u := fun u ↦
      (eq_or_ne u w').elim (fun h ↦ h ▸ .rfl) fun hne ↦
        Adj.reachable (huniv fun h ↦ hne (Subtype.ext h.symm))
    exact fun u v ↦ (hreach u).symm.trans (hreach v)

/-- For `1 ≤ n` and `d ≤ n - 1`, `extremalMinDegGraph n d` has vertex connectivity `d`. -/
theorem vertexConnectivity_extremalMinDegGraph {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n - 1) :
    (extremalMinDegGraph n d).vertexConnectivity = d := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hd0 : d = 0 := by omega
    rw [hd0, Nat.cast_zero]
    exact vertexConnectivity_of_subsingleton
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nontrivial (Fin n) := ⟨⟨0, hn⟩, ⟨1, hn2⟩, by simp⟩
    refine le_antisymm ?_ ((isVertexConnected_iff_le_vertexConnectivity d).mp
      (isVertexConnected_extremalMinDegGraph hn hd))
    calc (extremalMinDegGraph n d).vertexConnectivity
      _ ≤ (extremalMinDegGraph n d).edgeConnectivity := vertexConnectivity_le_edgeConnectivity
      _ ≤ (extremalMinDegGraph n d).minDegree := edgeConnectivity_le_minDegree
      _ = d := by rw [minDegree_extremalMinDegGraph hn hd]

/-- For `2 ≤ n` and `d ≤ n - 1`, `extremalMinDegGraph n d` has edge connectivity `d`. -/
theorem edgeConnectivity_extremalMinDegGraph {n d : ℕ} (hn : 2 ≤ n) (hd : d ≤ n - 1) :
    (extremalMinDegGraph n d).edgeConnectivity = d := by
  have hn1 : 1 ≤ n := by omega
  have : Nontrivial (Fin n) := ⟨⟨0, hn1⟩, ⟨1, hn⟩, by simp⟩
  refine le_antisymm ?_ ?_
  · calc (extremalMinDegGraph n d).edgeConnectivity
      _ ≤ (extremalMinDegGraph n d).minDegree := edgeConnectivity_le_minDegree
      _ = d := by rw [minDegree_extremalMinDegGraph hn1 hd]
  · rw [← vertexConnectivity_extremalMinDegGraph hn1 hd]
    exact vertexConnectivity_le_edgeConnectivity

/-! ### Exact connected induced subgraph counts and strict monotonicity -/

private lemma natCard_set_eq_two_pow {W : Type*} [Finite W] :
    Nat.card (Set W) = 2 ^ Nat.card W := by
  have := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]

private def nonemptyInterEquiv {W : Type*} (A : Set W) :
    {T : Set W // (T ∩ A).Nonempty} ≃
      (connectedInducedSubgraphSet (⊤ : SimpleGraph A)) × Set (Aᶜ : Set W) where
  toFun T :=
    ⟨⟨Subtype.val ⁻¹' T.1, mem_connectedInducedSubgraphSet_top_iff.mpr
        (let ⟨x, hxT, hxA⟩ := T.2; ⟨⟨x, hxA⟩, hxT⟩)⟩,
      Subtype.val ⁻¹' T.1⟩
  invFun P :=
    ⟨Subtype.val '' P.1.1 ∪ Subtype.val '' P.2,
      let ⟨a, ha⟩ := mem_connectedInducedSubgraphSet_top_iff.mp P.1.2
      ⟨a.1, .inl ⟨a, ha, rfl⟩, a.2⟩⟩
  left_inv T := by
    ext w; dsimp only
    by_cases hw : w ∈ A
    · refine ⟨?_, fun hT ↦ .inl ⟨⟨w, hw⟩, hT, rfl⟩⟩
      rintro (⟨⟨_, _⟩, hxT, rfl⟩ | ⟨⟨_, hxAc⟩, _, rfl⟩)
      · exact hxT
      · exact (hxAc hw).elim
    · refine ⟨?_, fun hT ↦ .inr ⟨⟨w, hw⟩, hT, rfl⟩⟩
      rintro (⟨⟨_, hxA⟩, _, rfl⟩ | ⟨⟨_, _⟩, hxT, rfl⟩)
      · exact (hw hxA).elim
      · exact hxT
  right_inv P := by
    ext x
    · dsimp only; simp only [Set.mem_preimage, Set.mem_union]
      exact ⟨fun h ↦ h.elim (fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy)
        (fun ⟨y, _, hyx⟩ ↦ (y.2 (hyx ▸ x.2)).elim), fun hx ↦ .inl ⟨x, hx, rfl⟩⟩
    · dsimp only; simp only [Set.mem_preimage, Set.mem_union]
      exact ⟨fun h ↦ h.elim (fun ⟨y, _, hyx⟩ ↦ (x.2 (hyx ▸ y.2)).elim)
        (fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy), fun hx ↦ .inr ⟨x, hx, rfl⟩⟩

private lemma natCard_nonemptyInter {W : Type*} [Finite W] (A : Set W) :
    Nat.card {T : Set W | (T ∩ A).Nonempty} =
      (2 ^ Nat.card A - 1) * 2 ^ Nat.card (Aᶜ : Set W) := by
  have heq : Nat.card {T : Set W | (T ∩ A).Nonempty} =
      Nat.card ((connectedInducedSubgraphSet (⊤ : SimpleGraph A)) × Set (Aᶜ : Set W)) :=
    Nat.card_congr (nonemptyInterEquiv A)
  rw [heq, Nat.card_prod, ← connectedInducedSubgraphCount_def, connectedInducedSubgraphCount_top,
    natCard_set_eq_two_pow]

/-- Exact vertex-rooted count $\eta(G_{n, d})_0 = 1 + (2^d - 1) 2^{n - 1 - d}$ for `1 ≤ n` and
`d ≤ n - 1`. -/
theorem connectedInducedSubgraphCountAt_extremalMinDegGraph_zero {n d : ℕ} (hn : 1 ≤ n)
    (hd : d ≤ n - 1) :
    (connectedInducedSubgraphCountAt (extremalMinDegGraph n d)) ⟨0, hn⟩ =
      1 + (2 ^ d - 1) * 2 ^ (n - 1 - d) := by
  let z : Fin n := ⟨0, hn⟩
  let N₀ : Set (Fin n) := {j : Fin n | j.val ≠ 0 ∧ j.val ≤ d}
  have hset : (connectedInducedSubgraphSetAt (extremalMinDegGraph n d)) z =
      {{z}} ∪ {S : Set (Fin n) | z ∈ S ∧ (S ∩ N₀).Nonempty} := by
    ext S
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun hS ↦ ?_, ?_⟩
    · by_cases hSz : S = {z}
      · exact .inl hSz
      · obtain ⟨w, hwS, hwN⟩ :=
          nonempty_inter_neighborSet_of_mem_connectedInducedSubgraphSetAt hS hSz
        rw [neighborSet_extremalMinDegGraph_zero hn] at hwN
        exact .inr ⟨(mem_connectedInducedSubgraphSetAt_iff.mp hS).1, w, hwS, hwN⟩
    · rintro (rfl | ⟨hzS, w, hwS, hwN⟩)
      · exact singleton_mem_connectedInducedSubgraphSetAt z
      · exact mem_connectedInducedSubgraphSetAt_iff_mem.mpr ⟨hzS,
          mem_connectedInducedSubgraphSet_of_forall_adj hwS fun v _ hvw ↦
            isUniversal_extremalMinDegGraph_of_le hwN.1 hwN.2 hvw.symm⟩
  have hdisj : Disjoint ({{z}} : Set (Set (Fin n)))
      {S : Set (Fin n) | z ∈ S ∧ (S ∩ N₀).Nonempty} := by
    rw [Set.disjoint_singleton_left, Set.mem_ofPred_eq]
    rintro ⟨_, w, hwz, hwN⟩
    exact hwN.1 (congrArg Fin.val (Set.mem_singleton_iff.mp hwz))
  let W := ({z}ᶜ : Set (Fin n))
  let A : Set W := Subtype.val ⁻¹' N₀
  let eInsert : {U : Set W | (U ∩ A).Nonempty} ≃
      {S : Set (Fin n) | z ∈ S ∧ (S ∩ N₀).Nonempty} :=
    { toFun := fun U ↦ ⟨insert z (Subtype.val '' U.1), Set.mem_insert _ _,
        let ⟨x, hxU, hxA⟩ := U.2; ⟨x.1, .inr ⟨x, hxU, rfl⟩, hxA⟩⟩
      invFun := fun S ↦ ⟨Subtype.val ⁻¹' S.1,
        let ⟨w, hwS, hwN⟩ := S.2.2
        ⟨⟨w, fun h ↦ hwN.1 (congrArg Fin.val h)⟩, hwS, hwN⟩⟩
      left_inv := fun U ↦ by
        ext x; dsimp only; simp only [Set.mem_preimage, Set.mem_insert_iff]
        exact ⟨fun h ↦ h.elim (fun hxz ↦ (x.2 hxz).elim) (fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy),
          fun hx ↦ .inr ⟨x, hx, rfl⟩⟩
      right_inv := fun S ↦ by
        ext x; dsimp only; simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_preimage]
        by_cases hxz : x = z
        · exact ⟨fun _ ↦ hxz ▸ S.2.1, fun _ ↦ .inl hxz⟩
        · exact ⟨fun h ↦ let ⟨y, hyS, hyx⟩ := h.resolve_left hxz; hyx ▸ hyS,
            fun hxS ↦ .inr ⟨⟨x, hxz⟩, hxS, rfl⟩⟩ }
  have hcardA : Nat.card A = d := by
    refine (Nat.card_congr ?_).trans ((Nat.card_congr (finEquivNeighborZero hd).symm).trans
      (Nat.card_fin d))
    exact
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, fun h ↦ y.2.1 (congrArg Fin.val h)⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hcardW : Nat.card W = n - 1 := by
    rw [Nat.card_congr (extremalMinDegGraphInduceComplZeroIso (d := d) hn).toEquiv, Nat.card_fin]
  have hcardAc : Nat.card (Aᶜ : Set W) = n - 1 - d := by
    have h := Set.ncard_add_ncard_compl A
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hcardA, hcardW] at h
    omega
  rw [connectedInducedSubgraphCountAt_def, hset, Nat.card_coe_set_eq, Set.ncard_union_eq hdisj,
    Set.ncard_singleton, ← Nat.card_coe_set_eq, ← Nat.card_congr eInsert, natCard_nonemptyInter A,
    hcardA, hcardAc]

/-- Exact total count $\eta(G_{n, d}) = 2^n - 2^{n - 1 - d}$ for `1 ≤ n` and `d ≤ n - 1`. -/
theorem connectedInducedSubgraphCount_extremalMinDegGraph {n d : ℕ} (hn : 1 ≤ n)
    (hd : d ≤ n - 1) :
    connectedInducedSubgraphCount (extremalMinDegGraph n d) = 2 ^ n - 2 ^ (n - 1 - d) := by
  rw [connectedInducedSubgraphCount_eq_induce_compl_singleton_add
      (extremalMinDegGraph n d) ⟨0, hn⟩,
    (connectedInducedSubgraphCount_eq_of_iso (extremalMinDegGraphInduceComplZeroIso (d := d) hn)),
    connectedInducedSubgraphCount_top, Nat.card_fin,
    connectedInducedSubgraphCountAt_extremalMinDegGraph_zero hn hd]
  have hsplit : n - 1 = d + (n - 1 - d) := by omega
  have hpow1 : 2 ^ (n - 1) = 2 ^ d * 2 ^ (n - 1 - d) := by rw [← pow_add, ← hsplit]
  have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [pow_succ']
  have hd_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hn_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  have hmul : (2 ^ d - 1) * 2 ^ (n - 1 - d) + 2 ^ (n - 1 - d) = 2 ^ (n - 1) := by
    calc (2 ^ d - 1) * 2 ^ (n - 1 - d) + 2 ^ (n - 1 - d)
      _ = (2 ^ d - 1 + 1) * 2 ^ (n - 1 - d) := by rw [Nat.add_mul, one_mul]
      _ = 2 ^ d * 2 ^ (n - 1 - d) := by rw [Nat.sub_add_cancel hd_pos]
      _ = 2 ^ (n - 1) := hpow1.symm
  omega

/-- For fixed `1 ≤ n`, $\eta(G_{n, d})$ is strictly increasing in `d` on `0 ≤ d ≤ n - 1`. -/
theorem connectedInducedSubgraphCount_extremalMinDegGraph_strictMono {n d₁ d₂ : ℕ} (hn : 1 ≤ n)
    (hd : d₁ < d₂) (hd₂ : d₂ ≤ n - 1) :
    (connectedInducedSubgraphCount (extremalMinDegGraph n d₁)) <
      (connectedInducedSubgraphCount (extremalMinDegGraph n d₂)) := by
  have hd₁ : d₁ ≤ n - 1 := le_of_lt (lt_of_lt_of_le hd hd₂)
  rw [connectedInducedSubgraphCount_extremalMinDegGraph hn hd₁,
    connectedInducedSubgraphCount_extremalMinDegGraph hn hd₂]
  have hlt_pow : 2 ^ (n - 1 - d₂) < 2 ^ (n - 1 - d₁) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hle_pow : 2 ^ (n - 1 - d₁) ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

end ExtremalGraph

/-! ### Vertex alignment bijection and extremal minimum-degree theorem -/

section MinDegreeExtremal

private noncomputable def equivNeighborZeroOfCard {A : Type*} [Finite A] {n d : ℕ}
    (hd : d ≤ n - 1) (hA : Nat.card A = d) :
    A ≃ {j : Fin n // j.val ≠ 0 ∧ j.val ≤ d} := by
  have := Fintype.ofFinite A
  have hcard : Fintype.card A = Fintype.card (Fin d) := by
    rw [← Nat.card_eq_fintype_card, hA, Fintype.card_fin]
  exact (Fintype.equivOfCardEq hcard).trans (finEquivNeighborZero hd)

private noncomputable def equivNonNeighborZeroOfCard {B : Type*} [Finite B] {n d : ℕ}
    (hB : Nat.card B = n - 1 - d) :
    B ≃ {j : Fin n // d < j.val} := by
  have := Fintype.ofFinite B
  have hcard : Fintype.card B = Fintype.card (Fin (n - 1 - d)) := by
    rw [← Nat.card_eq_fintype_card, hB, Fintype.card_fin]
  exact (Fintype.equivOfCardEq hcard).trans (finSubEquivNonNeighborZero n d)

private lemma natCard_nonNeighborSet {V : Type*} [Finite V] {n d : ℕ}
    (hcard : Nat.card V = n) (u : V) {A : Set V} (huA : u ∉ A) (hA : Nat.card A = d) :
    Nat.card {v : V | v ≠ u ∧ v ∉ A} = n - 1 - d := by
  have heq : {v : V | v ≠ u ∧ v ∉ A} = (({u} ∪ A)ᶜ : Set V) := by ext v; simp [not_or]
  have hdisj : Disjoint ({u} : Set V) A := Set.disjoint_singleton_left.mpr huA
  have h1 := Set.ncard_add_ncard_compl ({u} ∪ A)
  rw [Set.ncard_union_eq hdisj, Set.ncard_singleton, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq, ← heq, hA, hcard] at h1
  omega

/-- Given a finite type `V` of cardinality `n ≥ 1`, a vertex `u : V`, and a subset `A ⊆ V`
not containing `u` of cardinality `d ≤ n - 1`, constructs an equivalence `f : V ≃ Fin n` sending
`u` to `0` and `A` onto `{j : Fin n | j.val ≠ 0 ∧ j.val ≤ d}`. -/
private noncomputable def alignVertexEquiv {V : Type*} [Finite V] {n d : ℕ} (hn : 1 ≤ n)
    (hd : d ≤ n - 1) (hcard : Nat.card V = n) (u : V) {A : Set V} (huA : u ∉ A)
    (hA : Nat.card A = d) : V ≃ Fin n := by
  classical
  let e₁ := equivNeighborZeroOfCard hd hA
  let e₂ := equivNonNeighborZeroOfCard (natCard_nonNeighborSet hcard u huA hA)
  exact
    { toFun := fun v ↦
        if hvu : v = u then ⟨0, hn⟩
        else if hvA : v ∈ A then (e₁ ⟨v, hvA⟩).1
        else (e₂ ⟨v, hvu, hvA⟩).1
      invFun := fun j ↦
        if hj0 : j.val = 0 then u
        else if hjd : j.val ≤ d then (e₁.symm ⟨j, hj0, hjd⟩).1
        else (e₂.symm ⟨j, Nat.lt_of_not_ge hjd⟩).1
      left_inv := fun v ↦ by
        dsimp only
        by_cases hvu : v = u
        · simp [hvu]
        · by_cases hvA : v ∈ A
          · simp only [hvu, ↓reduceDIte, hvA]
            have h0 : (e₁ ⟨v, hvA⟩).1.val ≠ 0 := (e₁ ⟨v, hvA⟩).2.1
            have hd' : (e₁ ⟨v, hvA⟩).1.val ≤ d := (e₁ ⟨v, hvA⟩).2.2
            simp [h0, hd']
          · simp only [hvu, ↓reduceDIte, hvA]
            have hgt : d < (e₂ ⟨v, hvu, hvA⟩).1.val := (e₂ ⟨v, hvu, hvA⟩).2
            have h0 : (e₂ ⟨v, hvu, hvA⟩).1.val ≠ 0 := by omega
            have hd' : ¬ (e₂ ⟨v, hvu, hvA⟩).1.val ≤ d := by omega
            simp [h0, hd']
      right_inv := fun j ↦ by
        dsimp only
        by_cases hj0 : j.val = 0
        · rw [dite_eq_left hj0, dite_eq_left rfl]
          exact Fin.ext hj0.symm
        · by_cases hjd : j.val ≤ d
          · rw [dite_eq_right hj0, dite_eq_left hjd]
            set x := e₁.symm ⟨j, hj0, hjd⟩
            have hxu : x.1 ≠ u := fun h ↦ huA (h ▸ x.2)
            rw [dite_eq_right hxu, dite_eq_left x.2]
            exact congrArg Subtype.val (e₁.apply_symm_apply ⟨j, hj0, hjd⟩)
          · rw [dite_eq_right hj0, dite_eq_right hjd]
            set x := e₂.symm ⟨j, Nat.lt_of_not_ge hjd⟩
            rw [dite_eq_right x.2.1, dite_eq_right x.2.2]
            exact congrArg Subtype.val (e₂.apply_symm_apply ⟨j, Nat.lt_of_not_ge hjd⟩) }

private lemma alignVertexEquiv_val_eq_zero_iff {V : Type*} [Finite V] {n d : ℕ} (hn : 1 ≤ n)
    (hd : d ≤ n - 1) (hcard : Nat.card V = n) (u : V) {A : Set V} (huA : u ∉ A)
    (hA : Nat.card A = d) (v : V) :
    (alignVertexEquiv hn hd hcard u huA hA v).val = 0 ↔ v = u := by
  classical
  simp only [alignVertexEquiv, Equiv.coe_fn_mk]
  split_ifs with hvu hvA
  · exact ⟨fun _ ↦ hvu, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ ((equivNeighborZeroOfCard hd hA ⟨v, hvA⟩).2.1 h0).elim,
      fun h ↦ (hvu h).elim⟩
  · refine ⟨fun h0 ↦ ?_, fun h ↦ (hvu h).elim⟩
    have hgt := (equivNonNeighborZeroOfCard (natCard_nonNeighborSet hcard u huA hA)
      ⟨v, hvu, hvA⟩).2
    omega

private lemma alignVertexEquiv_le_iff {V : Type*} [Finite V] {n d : ℕ} (hn : 1 ≤ n)
    (hd : d ≤ n - 1) (hcard : Nat.card V = n) (u : V) {A : Set V} (huA : u ∉ A)
    (hA : Nat.card A = d) {v : V} (hvu : v ≠ u) :
    (alignVertexEquiv hn hd hcard u huA hA v).val ≤ d ↔ v ∈ A := by
  classical
  simp only [alignVertexEquiv, Equiv.coe_fn_mk, hvu, ↓reduceDIte]
  split_ifs with hvA
  · exact ⟨fun _ ↦ hvA, fun _ ↦ (equivNeighborZeroOfCard hd hA ⟨v, hvA⟩).2.2⟩
  · refine ⟨fun hle ↦ ?_, fun h ↦ (hvA h).elim⟩
    have hgt := (equivNonNeighborZeroOfCard (natCard_nonNeighborSet hcard u huA hA)
      ⟨v, hvu, hvA⟩).2
    omega

private lemma adj_extremalMinDegGraph_alignVertexEquiv_iff {V : Type*} [Finite V] {n d : ℕ}
    (hn : 1 ≤ n) (hd : d ≤ n - 1) (hcard : Nat.card V = n) (u : V) {A : Set V} (huA : u ∉ A)
    (hA : Nat.card A = d) (a b : V) :
    (extremalMinDegGraph n d).Adj (alignVertexEquiv hn hd hcard u huA hA a)
        (alignVertexEquiv hn hd hcard u huA hA b) ↔
      a ≠ b ∧ ((a ≠ u ∧ b ≠ u) ∨ (a = u ∧ b ∈ A) ∨ (b = u ∧ a ∈ A)) := by
  let f := alignVertexEquiv hn hd hcard u huA hA
  rw [extremalMinDegGraph_adj, f.injective.ne_iff,
    ne_eq ((f a).val) 0, ne_eq ((f b).val) 0,
    alignVertexEquiv_val_eq_zero_iff hn hd hcard u huA hA a,
    alignVertexEquiv_val_eq_zero_iff hn hd hcard u huA hA b]
  refine and_congr_right fun hab ↦ or_congr_right (or_congr ?_ ?_)
  · exact and_congr_right fun hau ↦
      alignVertexEquiv_le_iff hn hd hcard u huA hA (hau ▸ hab.symm)
  · exact and_congr_right fun hbu ↦
      alignVertexEquiv_le_iff hn hd hcard u huA hA (hbu ▸ hab)

/-- Every finite simple graph `G` of order `n` and minimum degree `δ` not isomorphic to
`extremalMinDegGraph n δ` has strictly fewer connected induced subgraphs than
`extremalMinDegGraph n δ`. -/
theorem connectedInducedSubgraphCount_lt_extremalMinDegGraph_of_minDegree
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {n δ : ℕ}
    (hn : Fintype.card V = n) (hδ : G.minDegree = δ)
    (hne : ¬ Nonempty (G ≃g extremalMinDegGraph n δ)) :
    connectedInducedSubgraphCount G < connectedInducedSubgraphCount (extremalMinDegGraph n δ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    exact (hne ⟨{ Equiv.equivOfIsEmpty V (Fin 0) with
      map_rel_iff' := fun {a} ↦ isEmptyElim a }⟩).elim
  · have : Nonempty V := Fintype.card_pos_iff.mp (hn ▸ hn_pos)
    have hn_nat : Nat.card V = n := by rw [Nat.card_eq_fintype_card, hn]
    obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
    have hdeg : G.degree u = δ := hu.symm.trans hδ
    have hδ_le : δ ≤ n - 1 := by have := G.minDegree_lt_card; omega
    have huA : u ∉ G.neighborSet u := G.loopless.irrefl u
    have hcardA : Nat.card (G.neighborSet u) = δ := by
      rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, hdeg]
    let f := alignVertexEquiv hn_pos hδ_le hn_nat u huA hcardA
    have hle : G.map f.toEmbedding ≤ extremalMinDegGraph n δ := by
      intro i j hadj
      rw [map_adj] at hadj
      obtain ⟨a, b, hab, rfl, rfl⟩ := hadj
      change (extremalMinDegGraph n δ).Adj (f a) (f b)
      rw [adj_extremalMinDegGraph_alignVertexEquiv_iff]
      refine ⟨hab.ne, ?_⟩
      by_cases hau : a = u
      · exact .inr (.inl ⟨hau, hau ▸ hab⟩)
      · by_cases hbu : b = u
        · exact .inr (.inr ⟨hbu, hbu ▸ hab.symm⟩)
        · exact .inl ⟨hau, hbu⟩
    have hne_map : G.map f.toEmbedding ≠ extremalMinDegGraph n δ := fun heq ↦
      hne ⟨heq ▸ Iso.map f G⟩
    rw [← connectedInducedSubgraphCount_map_toEmbedding f G]
    exact connectedInducedSubgraphCount_lt_of_le_of_ne hle hne_map

end MinDegreeExtremal

/-! ### Component-increase characterizations of vertex and edge connectivity -/

section ConnectivityCharacterizations

private lemma one_lt_natCard_iff_nontrivial {W : Type*} [Finite W] :
    1 < Nat.card W ↔ Nontrivial W := by
  have := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff_nontrivial]

private lemma one_lt_natCard_connectedComponent_iff {W : Type*} [Finite W] (H : SimpleGraph W) :
    1 < Nat.card H.ConnectedComponent ↔ ¬ H.Preconnected := by
  rw [one_lt_natCard_iff_nontrivial, ← not_subsingleton_iff_nontrivial,
    subsingleton_connectedComponent_iff]

/-- On a connected finite graph `G ≠ ⊤`, `G.vertexConnectivity` equals the minimum cardinality of a
vertex set `S` whose deletion strictly increases the number of connected components. -/
theorem vertexConnectivity_eq_iInf_encard_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hne_top : G ≠ ⊤) :
    G.vertexConnectivity =
      ⨅ (S : Set V)
        (_ : Nat.card G.ConnectedComponent < Nat.card (G.induce Sᶜ).ConnectedComponent),
        S.encard := by
  have : Nonempty V := hconn.nonempty
  have hG1 : Nat.card G.ConnectedComponent = 1 := card_connectedComponent_eq_one_iff.mpr hconn
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp G.vertexConnectivity_ne_top
  have hvc : G.IsVertexConnected c :=
    (isVertexConnected_iff_le_vertexConnectivity c).mpr hc.le
  have hle_of_not_pre : ∀ S : Set V, ¬ (G.induce Sᶜ).Preconnected → (c : ℕ∞) ≤ S.encard := by
    intro S hnot
    by_contra! hlt
    exact hnot ((isVertexConnected_iff.mp hvc).2 hlt)
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun S hlt ↦ ?_
    rw [hG1, one_lt_natCard_connectedComponent_iff] at hlt
    exact hc ▸ hle_of_not_pre S hlt
  · obtain ⟨u, v, huv, hadj⟩ := ne_top_iff_exists_not_adj.mp hne_top
    let S₀ : Set V := ({u, v} : Set V)ᶜ
    have hnot₀ : ¬ (G.induce S₀ᶜ).Preconnected := by
      rw [compl_compl]
      intro hpre
      have hconn₀ : (G.induce ({u, v} : Set V)).Connected :=
        (connected_iff _).mpr ⟨hpre, ⟨⟨u, Set.mem_insert u {v}⟩⟩⟩
      exact (pair_mem_connectedInducedSubgraphSet_iff.mp
        (mem_connectedInducedSubgraphSet_iff.mpr hconn₀)).elim huv hadj
    have hc_le₀ : (c : ℕ∞) ≤ S₀.encard := hle_of_not_pre S₀ hnot₀
    have hcard_le : (c + 1 : ℕ∞) + 1 ≤ ENat.card V := by
      have hpair := Set.ncard_add_ncard_compl ({u, v} : Set V)
      rw [Set.ncard_pair huv] at hpair
      change 2 + S₀.ncard = Nat.card V at hpair
      rw [← (Set.toFinite S₀).cast_ncard_eq, Nat.cast_le] at hc_le₀
      rw [ENat.card_eq_coe_natCard]
      exact_mod_cast (by omega : c + 2 ≤ Nat.card V)
    have hnot_vc1 : ¬ G.IsVertexConnected (c + 1 : ℕ) := by
      rw [isVertexConnected_iff_le_vertexConnectivity, ← hc]
      norm_cast; omega
    rw [isVertexConnected_iff] at hnot_vc1
    push Not at hnot_vc1
    obtain ⟨S, hS_lt, hS_not⟩ := hnot_vc1 hcard_le
    have hS_cmp : Nat.card G.ConnectedComponent < Nat.card (G.induce Sᶜ).ConnectedComponent := by
      rw [hG1, one_lt_natCard_connectedComponent_iff]
      exact hS_not
    exact (iInf₂_le S hS_cmp).trans (hc ▸ Order.le_of_lt_add_one hS_lt)

/-- On a connected finite graph `G` with at least two vertices, `G.edgeConnectivity` equals the
minimum cardinality of an edge set `F` whose deletion strictly increases the number of connected
components. -/
theorem edgeConnectivity_eq_iInf_encard_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hV : 2 ≤ Nat.card V) (hconn : G.Connected) :
    G.edgeConnectivity =
      ⨅ (F : Set (Sym2 V))
        (_ : Nat.card G.ConnectedComponent < Nat.card (G.deleteEdges F).ConnectedComponent),
        F.encard := by
  have hG1 : Nat.card G.ConnectedComponent = 1 := card_connectedComponent_eq_one_iff.mpr hconn
  have : Nontrivial V := one_lt_natCard_iff_nontrivial.mp (by omega)
  have hne_top : G.edgeConnectivity ≠ ⊤ :=
    mt edgeConnectivity_eq_top_iff.mp (not_subsingleton_iff_nontrivial.mpr inferInstance)
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hec : G.IsEdgeConnected e := isEdgeConnected_iff_le_edgeConnectivity.mpr he.le
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun F hlt ↦ ?_
    rw [hG1, one_lt_natCard_connectedComponent_iff] at hlt
    rw [← he]
    by_contra! hF
    exact hlt (isEdgeConnected_iff.mp hec hF)
  · have hnot_ec1 : ¬ G.IsEdgeConnected (e + 1 : ℕ) := by
      rw [isEdgeConnected_iff_le_edgeConnectivity, ← he]
      norm_cast; omega
    rw [isEdgeConnected_iff] at hnot_ec1
    push Not at hnot_ec1
    obtain ⟨F, hF_lt, hF_not⟩ := hnot_ec1
    have hF_cmp :
        Nat.card G.ConnectedComponent < Nat.card (G.deleteEdges F).ConnectedComponent := by
      rw [hG1, one_lt_natCard_connectedComponent_iff]
      exact hF_not
    exact (iInf₂_le F hF_cmp).trans (he ▸ Order.le_of_lt_add_one hF_lt)

end ConnectivityCharacterizations

/-! ### Extremal theorems for vertex connectivity and edge connectivity -/

section ConnectivityExtremal

private def separatedJoin {V : Type*} (C₁ C₂ : Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ¬ (u ∈ C₁ ∧ v ∈ C₂) ∧ ¬ (u ∈ C₂ ∧ v ∈ C₁)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨hv1, hu2⟩ ↦ h.2.2 ⟨hu2, hv1⟩,
    fun ⟨hv2, hu1⟩ ↦ h.2.1 ⟨hu1, hv2⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma separatedJoin_comm {V : Type*} (C₁ C₂ : Set V) :
    separatedJoin C₁ C₂ = separatedJoin C₂ C₁ := by
  ext u v
  exact ⟨fun ⟨hne, h1, h2⟩ ↦ ⟨hne, h2, h1⟩, fun ⟨hne, h1, h2⟩ ↦ ⟨hne, h2, h1⟩⟩

private lemma separatedJoin_count {V : Type*} [Finite V] {C₁ C₂ : Set V}
    (hdisj : Disjoint C₁ C₂) :
    connectedInducedSubgraphCount (separatedJoin C₁ C₂) =
      (2 ^ Nat.card ((C₁ ∪ C₂)ᶜ : Set V) - 1) * 2 ^ Nat.card (C₁ ∪ C₂ : Set V) +
        ((2 ^ Nat.card C₁ - 1) + (2 ^ Nat.card C₂ - 1)) := by
  let S : Set V := (C₁ ∪ C₂)ᶜ
  let J := separatedJoin C₁ C₂
  have hunivS : ∀ s ∈ S, J.IsUniversal s := fun s hs w hsw ↦
    ⟨hsw, fun ⟨hs1, _⟩ ↦ hs (.inl hs1), fun ⟨hs2, _⟩ ↦ hs (.inr hs2)⟩
  have hcliq₁ : J.IsClique C₁ := fun a ha b hb hab ↦
    ⟨hab, fun ⟨_, hb2⟩ ↦ Set.disjoint_left.mp hdisj hb hb2,
      fun ⟨ha2, _⟩ ↦ Set.disjoint_left.mp hdisj ha ha2⟩
  have hcliq₂ : J.IsClique C₂ := fun a ha b hb hab ↦
    ⟨hab, fun ⟨ha1, _⟩ ↦ Set.disjoint_left.mp hdisj ha1 ha,
      fun ⟨_, hb1⟩ ↦ Set.disjoint_left.mp hdisj hb1 hb⟩
  have hno₁₂ : ∀ a ∈ C₁, ∀ b ∈ C₂, ¬ J.Adj a b := fun _ ha _ hb h ↦ h.2.1 ⟨ha, hb⟩
  have hset : (connectedInducedSubgraphSet J) =
      {T : Set V | (T ∩ S).Nonempty} ∪
        ({T : Set V | T ⊆ C₁ ∧ T ∈ (connectedInducedSubgraphSet (⊤ : SimpleGraph V))} ∪
          {T : Set V | T ⊆ C₂ ∧ T ∈ (connectedInducedSubgraphSet (⊤ : SimpleGraph V))}) := by
    ext T
    simp only [Set.mem_union, Set.mem_ofPred_eq, mem_connectedInducedSubgraphSet_top_iff]
    by_cases hTS : (T ∩ S).Nonempty
    · refine ⟨fun _ ↦ .inl hTS, fun _ ↦ ?_⟩
      obtain ⟨s, hsT, hsS⟩ := hTS
      exact mem_connectedInducedSubgraphSet_of_forall_adj hsT fun v _ hvs ↦ hunivS s hsS hvs.symm
    · have hTsub : T ⊆ C₁ ∪ C₂ := fun x hxT ↦ by by_contra hx; exact hTS ⟨x, hxT, hx⟩
      rw [mem_connectedInducedSubgraphSet_union_disjoint_iff hTsub hdisj hno₁₂]
      simp only [hTS, false_or]
      exact or_congr
        (and_congr_right fun hsub ↦
          mem_connectedInducedSubgraphSet_iff_of_isClique (hcliq₁.subset hsub))
        (and_congr_right fun hsub ↦
          mem_connectedInducedSubgraphSet_iff_of_isClique (hcliq₂.subset hsub))
  have hdisjA : Disjoint {T : Set V | (T ∩ S).Nonempty}
      ({T : Set V | T ⊆ C₁ ∧ T ∈ (connectedInducedSubgraphSet (⊤ : SimpleGraph V))} ∪
        {T : Set V | T ⊆ C₂ ∧ T ∈ (connectedInducedSubgraphSet (⊤ : SimpleGraph V))}) := by
    rw [Set.disjoint_left]
    rintro T ⟨s, hsT, hsS⟩ (⟨hsub, _⟩ | ⟨hsub, _⟩)
    · exact hsS (.inl (hsub hsT))
    · exact hsS (.inr (hsub hsT))
  have hdisjB : Disjoint
      {T : Set V | T ⊆ C₁ ∧ T ∈ (connectedInducedSubgraphSet (⊤ : SimpleGraph V))}
      {T : Set V | T ⊆ C₂ ∧ T ∈ (connectedInducedSubgraphSet (⊤ : SimpleGraph V))} := by
    rw [Set.disjoint_left]
    intro T ⟨h1, hne⟩ ⟨h2, _⟩
    obtain ⟨x, hx⟩ := mem_connectedInducedSubgraphSet_top_iff.mp hne
    exact Set.disjoint_left.mp hdisj (h1 hx) (h2 hx)
  have hcard_part : ∀ X : Set V,
      Nat.card {T : Set V | T ⊆ X ∧ T ∈ (connectedInducedSubgraphSet (⊤ : SimpleGraph V))} =
        2 ^ Nat.card X - 1 := by
    intro X
    rw [← connectedInducedSubgraphCount_induce (⊤ : SimpleGraph V) X]
    have heq : (⊤ : SimpleGraph V).induce X = ⊤ := by ext x y; simp
    rw [heq, connectedInducedSubgraphCount_top]
  rw [connectedInducedSubgraphCount_def, hset, Nat.card_coe_set_eq, Set.ncard_union_eq hdisjA,
    Set.ncard_union_eq hdisjB, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq, natCard_nonemptyInter S, compl_compl (C₁ ∪ C₂),
    hcard_part C₁, hcard_part C₂]

private lemma nonempty_separatedJoin_iso_of_singleton {V : Type*} [Finite V] {n c : ℕ}
    (hn : 1 ≤ n) (hc : c ≤ n - 1) (hcard : Nat.card V = n) {u : V} {C₂ : Set V}
    (huC₂ : u ∉ C₂) (hS : Nat.card (({u} ∪ C₂)ᶜ : Set V) = c) :
    Nonempty (separatedJoin ({u} : Set V) C₂ ≃g extremalMinDegGraph n c) := by
  let S : Set V := ({u} ∪ C₂)ᶜ
  have huS : u ∉ S := fun h ↦ h (.inl (Set.mem_singleton u))
  let f := alignVertexEquiv hn hc hcard u huS hS
  refine ⟨{ f with map_rel_iff' := ?_ }⟩
  intro a b
  change (extremalMinDegGraph n c).Adj (f a) (f b) ↔
    a ≠ b ∧ ¬ (a ∈ ({u} : Set V) ∧ b ∈ C₂) ∧ ¬ (a ∈ C₂ ∧ b ∈ ({u} : Set V))
  rw [adj_extremalMinDegGraph_alignVertexEquiv_iff]
  simp only [Set.mem_singleton_iff]
  refine and_congr_right fun hab ↦ ?_
  by_cases hau : a = u <;> by_cases hbu : b = u
  · exact (hab (hau.trans hbu.symm)).elim
  · subst hau
    exact ⟨fun h ↦ ⟨fun ⟨_, hbC⟩ ↦ (h.resolve_left (by simp)).resolve_right
      (by simp [hbu]) |>.2 (.inr hbC), fun ⟨haC, _⟩ ↦ huC₂ haC⟩,
      fun ⟨h1, _⟩ ↦ .inr (.inl ⟨rfl, fun hbU ↦ hbU.elim hbu fun hbC ↦ h1 ⟨rfl, hbC⟩⟩)⟩
  · subst hbu
    exact ⟨fun h ↦ ⟨fun ⟨ha', _⟩ ↦ hau ha', fun ⟨haC, _⟩ ↦
      (h.resolve_left (by simp)).resolve_left (by simp [hau]) |>.2 (.inr haC)⟩,
      fun ⟨_, h2⟩ ↦ .inr (.inr ⟨rfl, fun haU ↦ haU.elim hau fun haC ↦ h2 ⟨haC, rfl⟩⟩)⟩
  · simp [hau, hbu]

private lemma lt_of_le_separatedJoin_of_card_one {V : Type*} [Finite V] {G : SimpleGraph V}
    {n c : ℕ} (hn1 : 1 ≤ n) (hc_le : c ≤ n - 1) (hn : Nat.card V = n)
    (hne : ¬ Nonempty (G ≃g extremalMinDegGraph n c)) {C₁ C₂ : Set V}
    (hdisj : Disjoint C₁ C₂) (hSc_card : Nat.card ((C₁ ∪ C₂)ᶜ : Set V) = c)
    (hleJ : G ≤ separatedJoin C₁ C₂) (hcard1 : Nat.card C₁ = 1) :
    connectedInducedSubgraphCount G < connectedInducedSubgraphCount (extremalMinDegGraph n c) := by
  rw [Nat.card_coe_set_eq, Set.ncard_eq_one] at hcard1
  obtain ⟨u, rfl⟩ := hcard1
  have huC₂ : u ∉ C₂ := fun hu ↦ Set.disjoint_left.mp hdisj (Set.mem_singleton u) hu
  obtain ⟨eIso⟩ := nonempty_separatedJoin_iso_of_singleton hn1 hc_le hn huC₂ hSc_card
  have hne_GJ : G ≠ separatedJoin ({u} : Set V) C₂ := fun heq ↦ hne ⟨heq ▸ eIso⟩
  rw [← (connectedInducedSubgraphCount_eq_of_iso eIso)]
  exact connectedInducedSubgraphCount_lt_of_le_of_ne hleJ hne_GJ

private lemma separatedJoin_count_lt_extremalMinDegGraph {V : Type*} [Finite V] {n c : ℕ}
    (hn1 : 1 ≤ n) (hc_le : c ≤ n - 1) {C₁ C₂ : Set V} (hdisj : Disjoint C₁ C₂)
    (hSc_card : Nat.card ((C₁ ∪ C₂)ᶜ : Set V) = c)
    (hn_sum : c + (Nat.card C₁ + Nat.card C₂) = n)
    (hn₁_2 : 2 ≤ Nat.card C₁) (hn₂_2 : 2 ≤ Nat.card C₂) :
    (connectedInducedSubgraphCount (separatedJoin C₁ C₂)) <
      (connectedInducedSubgraphCount (extremalMinDegGraph n c)) := by
  let n₁ := Nat.card C₁
  let n₂ := Nat.card C₂
  have hn₁_def : Nat.card C₁ = n₁ := rfl
  have hn₂_def : Nat.card C₂ = n₂ := rfl
  have hcard_u : Nat.card (C₁ ∪ C₂ : Set V) = n₁ + n₂ := by
    rw [Nat.card_coe_set_eq, Set.ncard_union_eq hdisj, ← Nat.card_coe_set_eq,
      ← Nat.card_coe_set_eq, hn₁_def, hn₂_def]
  rw [separatedJoin_count hdisj, hSc_card, hcard_u, hn₁_def, hn₂_def,
    connectedInducedSubgraphCount_extremalMinDegGraph hn1 hc_le]
  have hpow_lt := two_pow_add_two_pow_lt hn₁_2 hn₂_2
  rw [hn₁_def, hn₂_def] at hpow_lt
  have hexp1 : n - 1 - c = n₁ + n₂ - 1 := by omega
  rw [hexp1]
  have hc_pos : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  have hn1_pos : 1 ≤ 2 ^ n₁ := Nat.one_le_two_pow
  have hn2_pos : 1 ≤ 2 ^ n₂ := Nat.one_le_two_pow
  have hsum_pow : (2 ^ c - 1) * 2 ^ (n₁ + n₂) + 2 ^ (n₁ + n₂) = 2 ^ n := by
    calc (2 ^ c - 1) * 2 ^ (n₁ + n₂) + 2 ^ (n₁ + n₂)
      _ = (2 ^ c - 1 + 1) * 2 ^ (n₁ + n₂) := by rw [Nat.add_mul, one_mul]
      _ = 2 ^ c * 2 ^ (n₁ + n₂) := by rw [Nat.sub_add_cancel hc_pos]
      _ = 2 ^ (c + (n₁ + n₂)) := (pow_add 2 c (n₁ + n₂)).symm
      _ = 2 ^ n := by rw [← hn₁_def, ← hn₂_def, hn_sum]
  have hsplit_pow : 2 ^ (n₁ + n₂) = 2 * 2 ^ (n₁ + n₂ - 1) := by
    have h : n₁ + n₂ = (n₁ + n₂ - 1) + 1 := by omega
    nth_rw 1 [h]
    exact pow_succ' 2 (n₁ + n₂ - 1)
  omega

private lemma eq_top_of_isVertexConnected_sub_one {V : Type*} [Finite V] {G : SimpleGraph V}
    {n : ℕ} (hn : Nat.card V = n) (hvc : G.IsVertexConnected (n - 1 : ℕ)) : G = ⊤ := by
  by_contra hne_top
  obtain ⟨u, v, huv, hadj⟩ := ne_top_iff_exists_not_adj.mp hne_top
  let S₀ : Set V := ({u, v} : Set V)ᶜ
  have hpair := Set.ncard_add_ncard_compl ({u, v} : Set V)
  rw [Set.ncard_pair huv, hn] at hpair
  change 2 + S₀.ncard = n at hpair
  have hS₀_lt : S₀.encard < (n - 1 : ℕ) := by
    rw [← (Set.toFinite S₀).cast_ncard_eq]
    exact_mod_cast (by omega : S₀.ncard < n - 1)
  have hpre := (isVertexConnected_iff.mp hvc).2 hS₀_lt
  rw [compl_compl] at hpre
  have hconn₀ : (G.induce ({u, v} : Set V)).Connected :=
    (connected_iff _).mpr ⟨hpre, ⟨⟨u, Set.mem_insert u {v}⟩⟩⟩
  exact (pair_mem_connectedInducedSubgraphSet_iff.mp
    (mem_connectedInducedSubgraphSet_iff.mpr hconn₀)).elim huv hadj

/-- Every finite simple graph `G` of order `n` and vertex connectivity `c` not isomorphic to
`extremalMinDegGraph n c` has strictly fewer connected induced subgraphs than
`extremalMinDegGraph n c`. -/
theorem connectedInducedSubgraphCount_lt_extremalMinDegGraph_of_vertexConnectivity
    {V : Type*} [Finite V] (G : SimpleGraph V) {n c : ℕ}
    (hn : Nat.card V = n) (hc : G.vertexConnectivity = c)
    (hne : ¬ Nonempty (G ≃g extremalMinDegGraph n c)) :
    connectedInducedSubgraphCount G < connectedInducedSubgraphCount (extremalMinDegGraph n c) := by
  have := Fintype.ofFinite V
  have hcardF : Fintype.card V = n := by rw [← Nat.card_eq_fintype_card, hn]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcardF
    exact (hne ⟨{ Equiv.equivOfIsEmpty V (Fin 0) with
      map_rel_iff' := fun {a} ↦ isEmptyElim a }⟩).elim
  · have hn1 : 1 ≤ n := hn_pos
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · have hSub : Subsingleton V := (Nat.card_eq_one_iff_unique.mp hn).1
      let f : V ≃ Fin 1 := Fintype.equivFinOfCardEq hcardF
      refine (hne ⟨{ f with map_rel_iff' := fun {a b} ↦ ?_ }⟩).elim
      cases Subsingleton.elim a b
      simp
    · have : Nonempty V := Fintype.card_pos_iff.mp (hcardF ▸ hn_pos)
      have hc_le : c ≤ n - 1 := by
        have h := G.vertexConnectivity_le_card_sub_one
        rw [hc, ENat.card_eq_coe_natCard, hn] at h
        have hsub : ((n : ℕ∞) - 1) = ((n - 1 : ℕ) : ℕ∞) := by norm_cast
        rwa [hsub, Nat.cast_le] at h
      have hvc : G.IsVertexConnected c :=
        (isVertexConnected_iff_le_vertexConnectivity c).mpr hc.symm.le
      rcases eq_or_lt_of_le hc_le with rfl | hc_lt
      · have htop := eq_top_of_isVertexConnected_sub_one hn hvc
        let f : V ≃ Fin n := Fintype.equivFinOfCardEq hcardF
        refine (hne ⟨{ f with map_rel_iff' := fun {a b} ↦ ?_ }⟩).elim
        rw [htop, extremalMinDegGraph_eq_top_of_le le_rfl]
        simp [f.injective.eq_iff]
      · have hcard_c1 : (c + 1 : ℕ∞) + 1 ≤ ENat.card V := by
          rw [ENat.card_eq_coe_natCard, hn]
          exact_mod_cast (by omega : c + 2 ≤ n)
        have hnot_vc1 : ¬ G.IsVertexConnected (c + 1 : ℕ) := by
          rw [isVertexConnected_iff_le_vertexConnectivity, hc]
          norm_cast; omega
        rw [isVertexConnected_iff] at hnot_vc1
        push Not at hnot_vc1
        obtain ⟨S, hS_lt, hS_not⟩ := hnot_vc1 hcard_c1
        have hS_ge : (c : ℕ∞) ≤ S.encard := by
          by_contra! hlt
          exact hS_not ((isVertexConnected_iff.mp hvc).2 hlt)
        have hS_card : Nat.card S = c := by
          have h := ENat.card_coe_set_eq S
          rw [le_antisymm (Order.le_of_lt_add_one hS_lt) hS_ge,
            ENat.card_eq_coe_natCard, Nat.cast_inj] at h
          exact h
        let H := G.induce Sᶜ
        have hnotpre : ¬ H.Preconnected := hS_not
        unfold Preconnected at hnotpre
        push Not at hnotpre
        obtain ⟨x, y, hxy⟩ := hnotpre
        let C₁ : Set V := Subtype.val '' (H.connectedComponentMk x).supp
        let C₂ : Set V := Sᶜ \ C₁
        have hdisj : Disjoint C₁ C₂ := disjoint_sdiff_self_right
        have hunion : C₁ ∪ C₂ = Sᶜ := Set.union_sdiff_cancel (Subtype.coe_image_subset Sᶜ _)
        have hSc_card : Nat.card ((C₁ ∪ C₂)ᶜ : Set V) = c := by rw [hunion, compl_compl, hS_card]
        have hxC₁ : x.1 ∈ C₁ := ⟨x, ConnectedComponent.connectedComponentMk_mem, rfl⟩
        have hyC₂ : y.1 ∈ C₂ := ⟨y.2, fun ⟨z, hz, hzy⟩ ↦ by
          rw [Subtype.ext hzy, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
            reachable_comm] at hz
          exact hxy hz⟩
        have hno_G : ∀ a ∈ C₁, ∀ b ∈ C₂, ¬ G.Adj a b := by
          rintro a ⟨a', ha', rfl⟩ b ⟨hbSc, hbC₁⟩ hadj
          have hadjH : H.Adj a' ⟨b, hbSc⟩ := hadj
          exact hbC₁ ⟨⟨b, hbSc⟩,
            ((H.connectedComponentMk x).mem_supp_congr_adj hadjH).mp ha', rfl⟩
        have hleJ : G ≤ separatedJoin C₁ C₂ := fun a b hadj ↦
          ⟨hadj.ne, fun ⟨ha, hb⟩ ↦ hno_G a ha b hb hadj,
            fun ⟨ha, hb⟩ ↦ hno_G b hb a ha hadj.symm⟩
        have hn₁_pos : 1 ≤ Nat.card C₁ :=
          let _ : Nonempty C₁ := ⟨⟨x.1, hxC₁⟩⟩
          Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
        have hn₂_pos : 1 ≤ Nat.card C₂ :=
          let _ : Nonempty C₂ := ⟨⟨y.1, hyC₂⟩⟩
          Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
        have hn_sum : c + (Nat.card C₁ + Nat.card C₂) = n := by
          have h1 := Set.ncard_add_ncard_compl S
          have h2 := Set.ncard_union_eq hdisj
          rw [hunion, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h2
          rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hS_card, h2, hn] at h1
          exact h1
        by_cases hn₁_eq : Nat.card C₁ = 1
        · exact lt_of_le_separatedJoin_of_card_one hn1 hc_le hn hne hdisj hSc_card hleJ hn₁_eq
        · by_cases hn₂_eq : Nat.card C₂ = 1
          · have hSc_card' : Nat.card ((C₂ ∪ C₁)ᶜ : Set V) = c := by rwa [Set.union_comm]
            have hleJ' : G ≤ separatedJoin C₂ C₁ := separatedJoin_comm C₁ C₂ ▸ hleJ
            exact lt_of_le_separatedJoin_of_card_one hn1 hc_le hn hne hdisj.symm hSc_card' hleJ'
              hn₂_eq
          · exact lt_of_le_of_lt (connectedInducedSubgraphCount_mono hleJ)
              (separatedJoin_count_lt_extremalMinDegGraph hn1 hc_le hdisj hSc_card hn_sum
                (by omega) (by omega))

/-- Every finite simple graph `G` of order `n` and edge connectivity `e < n - 1` not isomorphic to
`extremalMinDegGraph n e` has strictly fewer connected induced subgraphs than
`extremalMinDegGraph n e`. -/
theorem connectedInducedSubgraphCount_lt_extremalMinDegGraph_of_edgeConnectivity
    {V : Type*} [Finite V] (G : SimpleGraph V) {n e : ℕ}
    (hn : Nat.card V = n) (he : G.edgeConnectivity = e) (hlt : e < n - 1)
    (hne : ¬ Nonempty (G ≃g extremalMinDegGraph n e)) :
    connectedInducedSubgraphCount G < connectedInducedSubgraphCount (extremalMinDegGraph n e) := by
  have hn1 : 1 ≤ n := le_of_lt (Nat.lt_of_sub_pos (Nat.zero_lt_of_lt hlt))
  have he_le : e ≤ n - 1 := le_of_lt hlt
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp G.vertexConnectivity_ne_top
  have hce : c ≤ e := by
    have h := G.vertexConnectivity_le_edgeConnectivity
    rw [← hc, he] at h
    exact Nat.cast_le.mp h
  rcases lt_or_eq_of_le hce with hlt_ce | rfl
  · have hle : (connectedInducedSubgraphCount G) ≤
        (connectedInducedSubgraphCount (extremalMinDegGraph n c)) := by
      by_cases hiso : Nonempty (G ≃g extremalMinDegGraph n c)
      · exact le_of_eq (connectedInducedSubgraphCount_eq_of_iso hiso.some)
      · exact le_of_lt
          (connectedInducedSubgraphCount_lt_extremalMinDegGraph_of_vertexConnectivity
            G hn hc.symm hiso)
    exact lt_of_le_of_lt hle
      (connectedInducedSubgraphCount_extremalMinDegGraph_strictMono hn1 hlt_ce he_le)
  · exact connectedInducedSubgraphCount_lt_extremalMinDegGraph_of_vertexConnectivity
      G hn hc.symm hne

end ConnectivityExtremal

/-! ### Non-degenerate intended-domain witness: the 4-cycle $C_4$ -/

section CycleFourWitness

/-- The 4-cycle `cycleGraph 4` has minimum degree `2`. -/
theorem minDegree_cycleGraph_four : (cycleGraph 4).minDegree = 2 :=
  IsRegularOfDegree.minDegree_eq (G := cycleGraph 4) fun v ↦
    cycleGraph_degree_three_le (n := 1) (v := v)

/-- The 4-cycle `cycleGraph 4` has vertex connectivity `2`. -/
theorem vertexConnectivity_cycleGraph_four : (cycleGraph 4).vertexConnectivity = 2 := by
  have hvc2 : (cycleGraph 4).IsVertexConnected 2 := by
    rw [isVertexConnected_iff]
    refine ⟨?_, fun s hs ↦ ?_⟩
    · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide
    · rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · intro u v
        obtain ⟨p⟩ := preconnected_cycleGraph u.1 v.1
        exact ⟨p.induce (∅ : Set (Fin 4))ᶜ fun _ _ h ↦ h⟩
      · have hs1 : s.encard ≤ 1 := Order.le_of_lt_add_one hs
        have hsub : ∀ z ∈ s, z = x₀ := fun z hz ↦ Set.encard_le_one_iff.mp hs1 z x₀ hz hx₀
        have hc_ne : x₀ + 2 ≠ x₀ := by fin_cases x₀ <;> decide
        let c : (sᶜ : Set (Fin 4)) := ⟨x₀ + 2, fun hc ↦ hc_ne (hsub (x₀ + 2) hc)⟩
        have hadj_center : ∀ y : Fin 4, y ≠ x₀ → y ≠ x₀ + 2 → (cycleGraph 4).Adj (x₀ + 2) y := by
          fin_cases x₀ <;> decide
        have hreach : ∀ u : (sᶜ : Set (Fin 4)), ((cycleGraph 4).induce sᶜ).Reachable c u :=
          fun u ↦ (eq_or_ne u c).elim (fun h ↦ h ▸ .rfl) fun hne ↦
            Adj.reachable (hadj_center u.1 (fun h ↦ u.2 (h ▸ hx₀)) fun h ↦ hne (Subtype.ext h))
        exact fun u v ↦ (hreach u).symm.trans (hreach v)
  refine le_antisymm ?_ ((isVertexConnected_iff_le_vertexConnectivity 2).mp hvc2)
  calc (cycleGraph 4).vertexConnectivity
    _ ≤ (cycleGraph 4).edgeConnectivity := vertexConnectivity_le_edgeConnectivity
    _ ≤ (cycleGraph 4).minDegree := edgeConnectivity_le_minDegree
    _ = (2 : ℕ) := by rw [minDegree_cycleGraph_four]
    _ = 2 := rfl

/-- The 4-cycle `cycleGraph 4` has edge connectivity `2`. -/
theorem edgeConnectivity_cycleGraph_four : (cycleGraph 4).edgeConnectivity = 2 := by
  refine le_antisymm ?_ ?_
  · calc (cycleGraph 4).edgeConnectivity
      _ ≤ (cycleGraph 4).minDegree := edgeConnectivity_le_minDegree
      _ = (2 : ℕ) := by rw [minDegree_cycleGraph_four]
      _ = 2 := rfl
  · rw [← vertexConnectivity_cycleGraph_four]
    exact vertexConnectivity_le_edgeConnectivity

/-- The 4-cycle `cycleGraph 4` is not isomorphic to `extremalMinDegGraph 4 2` (the diamond
graph). -/
theorem not_nonempty_iso_cycleGraph_four_extremalMinDegGraph :
    ¬ Nonempty (cycleGraph 4 ≃g extremalMinDegGraph 4 2) := by
  rintro ⟨e⟩
  let w : Fin 4 := ⟨1, by omega⟩
  have hdeg_ext : (extremalMinDegGraph 4 2).degree w = 3 :=
    degree_extremalMinDegGraph_of_le (i := w) (by decide) (by decide)
  have hdeg_cyc : (cycleGraph 4).degree (e.symm w) = 2 :=
    cycleGraph_degree_three_le (n := 1) (v := e.symm w)
  have heq := e.symm.degree_eq w
  omega

/-- The extremal graph `extremalMinDegGraph 4 2` has `14` connected induced subgraphs. -/
theorem connectedInducedSubgraphCount_extremalMinDegGraph_four_two :
    connectedInducedSubgraphCount (extremalMinDegGraph 4 2) = 14 := by
  rw [connectedInducedSubgraphCount_extremalMinDegGraph (by omega) (by omega)]
  norm_num

private lemma mem_connectedInducedSubgraphSetAt_cycleGraph_four_of_adj {S : Set (Fin 4)}
    (h0 : (0 : Fin 4) ∈ S) {k : Fin 4} (hk : k ∈ S) (hadj0 : (cycleGraph 4).Adj 0 k)
    (hadj2 : (cycleGraph 4).Adj k 2) :
    S ∈ (connectedInducedSubgraphSetAt (cycleGraph 4)) 0 := by
  refine mem_connectedInducedSubgraphSetAt_iff.mpr
    ⟨h0, (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨⟨0, h0⟩⟩⟩⟩
  have hreach : ∀ x : S, ((cycleGraph 4).induce S).Reachable ⟨0, h0⟩ x := by
    intro ⟨x, hx⟩
    fin_cases x
    · exact .rfl
    · exact Adj.reachable (by decide : (cycleGraph 4).Adj 0 1)
    · exact (Adj.reachable (show ((cycleGraph 4).induce S).Adj ⟨0, h0⟩ ⟨k, hk⟩ from hadj0)).trans
        (Adj.reachable (show ((cycleGraph 4).induce S).Adj ⟨k, hk⟩ ⟨2, hx⟩ from hadj2))
    · exact Adj.reachable (by decide : (cycleGraph 4).Adj 0 3)
  exact (hreach u).symm.trans (hreach v)

/-- The 4-cycle `cycleGraph 4` has `13` connected induced subgraphs. -/
theorem connectedInducedSubgraphCount_cycleGraph_four :
    connectedInducedSubgraphCount (cycleGraph 4) = 13 := by
  rw [connectedInducedSubgraphCount_eq_induce_compl_singleton_add (cycleGraph 4) 0]
  let c2 : ({(0 : Fin 4)}ᶜ : Set (Fin 4)) := ⟨2, by decide⟩
  have hstar : (cycleGraph 4).induce ({(0 : Fin 4)}ᶜ : Set (Fin 4)) = starGraph c2 := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    have hx0 : x ≠ 0 := hx
    have hy0 : y ≠ 0 := hy
    rw [induce_adj, starGraph_adj]
    change (cycleGraph 4).Adj x y ↔
      (⟨x, hx⟩ : ({(0 : Fin 4)}ᶜ : Set (Fin 4))) ≠ ⟨y, hy⟩ ∧
        ((⟨x, hx⟩ : ({(0 : Fin 4)}ᶜ : Set (Fin 4))) = c2 ∨
          (⟨y, hy⟩ : ({(0 : Fin 4)}ᶜ : Set (Fin 4))) = c2)
    simp only [ne_eq, Subtype.mk.injEq, c2]
    revert hx0 hy0
    fin_cases x <;> fin_cases y <;> decide
  have hcard3 : Nat.card ({(0 : Fin 4)}ᶜ : Set (Fin 4)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [hstar, connectedInducedSubgraphCount_starGraph, hcard3]
  have hnot_mem : ({0, 2} : Set (Fin 4)) ∉ (connectedInducedSubgraphSetAt (cycleGraph 4)) 0 := by
    intro hS
    have hpair := (pair_mem_connectedInducedSubgraphSet_iff_of_ne (G := cycleGraph 4)
      (u := (0 : Fin 4)) (v := 2) (by decide)).mp
      (mem_connectedInducedSubgraphSetAt_iff_mem.mp hS).2
    exact (by decide : ¬ (cycleGraph 4).Adj 0 2) hpair
  have hinsert : insert ({0, 2} : Set (Fin 4)) ((connectedInducedSubgraphSetAt (cycleGraph 4)) 0) =
      (connectedInducedSubgraphSetAt (⊤ : SimpleGraph (Fin 4))) 0 := by
    ext S
    rw [Set.mem_insert_iff, mem_connectedInducedSubgraphSetAt_top_iff]
    refine ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ Set.mem_insert 0 {2})
      fun h' ↦ (mem_connectedInducedSubgraphSetAt_iff.mp h').1, fun h0 ↦ ?_⟩
    by_cases hne : S = {0, 2}
    · exact .inl hne
    · right
      by_cases h1 : (1 : Fin 4) ∈ S
      · exact mem_connectedInducedSubgraphSetAt_cycleGraph_four_of_adj h0 h1
          (by decide) (by decide)
      · by_cases h3 : (3 : Fin 4) ∈ S
        · exact mem_connectedInducedSubgraphSetAt_cycleGraph_four_of_adj h0 h3
            (by decide) (by decide)
        · have h2 : (2 : Fin 4) ∉ S := fun h2 ↦
            hne (by ext x; fin_cases x <;> simp [h0, h1, h2, h3])
          have hS0 : S = {0} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
          exact hS0 ▸ singleton_mem_connectedInducedSubgraphSetAt 0
  have htop8 := connectedInducedSubgraphCountAt_top (V := Fin 4) 0
  rw [connectedInducedSubgraphCountAt_def, Nat.card_fin, Nat.card_coe_set_eq, ← hinsert,
    Set.ncard_insert_of_notMem hnot_mem, ← Nat.card_coe_set_eq,
    ← connectedInducedSubgraphCountAt_def] at htop8
  omega

private lemma connectedInducedSubgraphCount_cycleGraph_four_lt_via_minDegree :
    (connectedInducedSubgraphCount (cycleGraph 4)) <
      (connectedInducedSubgraphCount (extremalMinDegGraph 4 2)) :=
  connectedInducedSubgraphCount_lt_extremalMinDegGraph_of_minDegree (cycleGraph 4)
    (Fintype.card_fin 4) minDegree_cycleGraph_four
    not_nonempty_iso_cycleGraph_four_extremalMinDegGraph

private lemma connectedInducedSubgraphCount_cycleGraph_four_lt_via_vertexConnectivity :
    (connectedInducedSubgraphCount (cycleGraph 4)) <
      (connectedInducedSubgraphCount (extremalMinDegGraph 4 2)) :=
  connectedInducedSubgraphCount_lt_extremalMinDegGraph_of_vertexConnectivity (cycleGraph 4)
    (Nat.card_fin 4) vertexConnectivity_cycleGraph_four
    not_nonempty_iso_cycleGraph_four_extremalMinDegGraph

/-- Non-degenerate joint witness on `cycleGraph 4` simultaneously instantiating the minimum-degree,
vertex-connectivity, and edge-connectivity strict extremal bounds (`13 < 14`). -/
theorem connectedInducedSubgraphCount_cycleGraph_four_lt :
    Fintype.card (Fin 4) = 4 ∧
      (cycleGraph 4).minDegree = 2 ∧
      (cycleGraph 4).vertexConnectivity = 2 ∧
      (cycleGraph 4).edgeConnectivity = 2 ∧
      ¬ Nonempty (cycleGraph 4 ≃g extremalMinDegGraph 4 2) ∧
      (connectedInducedSubgraphCount (cycleGraph 4)) <
        (connectedInducedSubgraphCount (extremalMinDegGraph 4 2)) :=
  ⟨Fintype.card_fin 4,
    minDegree_cycleGraph_four,
    vertexConnectivity_cycleGraph_four,
    edgeConnectivity_cycleGraph_four,
    not_nonempty_iso_cycleGraph_four_extremalMinDegGraph,
    connectedInducedSubgraphCount_lt_extremalMinDegGraph_of_edgeConnectivity
      (cycleGraph 4) (Nat.card_fin 4) edgeConnectivity_cycleGraph_four (by omega)
      not_nonempty_iso_cycleGraph_four_extremalMinDegGraph⟩

end CycleFourWitness

end Papers.arxiv_2303_01964
