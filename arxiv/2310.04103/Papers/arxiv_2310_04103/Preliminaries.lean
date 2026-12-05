module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pakanun Dokyeesun, "Maker-Breaker
   domination game on Cartesian products of graphs", arXiv:2310.04103 (v1),
   https://arxiv.org/abs/2310.04103. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.MakerBreaker
public import PaperLib.Combinatorics.SimpleGraph.MakerBreakerDomination
public import PaperLib.Combinatorics.SimpleGraph.PathCover

/-!
# Maker–Breaker Domination Game Preliminaries

This module formalizes Section 2 ("Preliminaries", excluding Theorem 2.10 which is proved in
`ThinGrids.lean`) of Pakanun Dokyeesun, *Maker-Breaker domination game on Cartesian products of
graphs* (`arXiv:2310.04103v1`), proved under standard Lean axioms.

We record the outcome classification $o(G) \in \{\mathcal{D}, \mathcal{S}, \mathcal{N}\}$, the
disjoint-union outcome and move-count bounds, edge-deletion monotonicity, the generalized pairing
strategy on Dominator's and Staller's turns, the No-Skip Lemma and first-mover inequalities, the
sharp order bounds on $\gamma_{\mathrm{MB}}(G)$ and $\gamma_{\mathrm{MB}}'(G)$, the Cartesian
product outcome theorem and its specialization to $P_{2m} \mathbin{\square} P_n$, and Lovász's
nontrivial path cover criterion together with its application to unbalanced complete bipartite
graphs $K_{r, s}$.

## Main declarations

- **Outcome characterization and disjoint unions**:
  - `Papers.«arxiv-2310.04103».mbdOutcome_spec`
  - `Papers.«arxiv-2310.04103».mbdOutcome_disjointUnion`
  - `Papers.«arxiv-2310.04103».mbdNumber_disjointUnion_bounds`
  - `Papers.«arxiv-2310.04103».mbdSecondNumber_disjointUnion_bounds`
- **Edge deletion, pairing, No-Skip, and order bounds**:
  - `Papers.«arxiv-2310.04103».mbd_deleteEdge_of_D`,
    `Papers.«arxiv-2310.04103».smbd_deleteEdge_of_S`
  - `Papers.«arxiv-2310.04103».generalized_pairing_dominator`,
    `Papers.«arxiv-2310.04103».generalized_pairing_stallerTurn`
  - `Papers.«arxiv-2310.04103».no_skip_dominator`,
    `Papers.«arxiv-2310.04103».no_skip_staller`,
    `Papers.«arxiv-2310.04103».mbdNumber_le_mbdSecondNumber_and_smbdSecondNumber_le_smbdNumber`
  - `Papers.«arxiv-2310.04103».mbdNumber_bounds_of_ne_top`,
    `Papers.«arxiv-2310.04103».mbdSecondNumber_bounds_of_ne_top`
- **Cartesian products and nontrivial path covers**:
  - `Papers.«arxiv-2310.04103».mbdOutcome_cartesianProduct_eq_D`,
    `Papers.«arxiv-2310.04103».mbdOutcome_pathGraph_even_boxProd`
  - `Papers.«arxiv-2310.04103».hasNontrivialPathCover_iff_lovasz`,
    `Papers.«arxiv-2310.04103».not_hasNontrivialPathCover_completeBipartite`

## Source correspondence

- `main.tex`, Section 2:
  - Definition 2.1 (`\label{def: outcome}`): `mbdOutcome_spec`.
  - Theorem 2.2 (`\label{thm:union}`): `mbdOutcome_disjointUnion`.
  - Theorem 2.3 (`\label{thm:gmb-union}`): `mbdNumber_disjointUnion_bounds`,
    `mbdSecondNumber_disjointUnion_bounds`.
  - Lemma 2.4 (`\label{lem:o_edgedelete}`): `mbd_deleteEdge_of_D`, `smbd_deleteEdge_of_S`.
  - Lemma 2.5 (`\label{lem:pairing}`) and Remark 2.6 (`\label{re:pairing}`):
    `generalized_pairing_dominator`, `generalized_pairing_stallerTurn`.
  - Lemma 2.7 (`\label{lem:no-skip}`) and Corollary 2.8 (`\label{cor:skip}`): `no_skip_dominator`,
    `no_skip_staller`, `mbdNumber_le_mbdSecondNumber_and_smbdSecondNumber_le_smbdNumber`.
  - Equations (1)–(2) (`\label{bound1}`, `\label{bound2}`): `mbdNumber_bounds_of_ne_top`,
    `mbdSecondNumber_bounds_of_ne_top`.
  - Theorem 2.9 (`\label{thm:cart}`): `mbdOutcome_cartesianProduct_eq_D`,
    `mbdOutcome_pathGraph_even_boxProd`.
  - Theorem 2.11 (`\label{thm: factor}`): `hasNontrivialPathCover_iff_lovasz`,
    `not_hasNontrivialPathCover_completeBipartite`.
-/

public section

namespace Papers.arxiv_2310_04103

/-- Complete characterization of the three possible outcomes $\mathcal{D}$, $\mathcal{S}$, and
$\mathcal{N}$ of the Maker–Breaker domination game on a finite graph `G`. -/
theorem mbdOutcome_spec {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G.mbdOutcome = .D ↔ G.DominatorWinsDGame ∧ G.DominatorWinsSGame) ∧
    (G.mbdOutcome = .S ↔ G.StallerWinsDGame ∧ G.StallerWinsSGame) ∧
    (G.mbdOutcome = .N ↔ G.DominatorWinsDGame ∧ G.StallerWinsSGame) :=
  ⟨G.mbdOutcome_eq_D_iff, G.mbdOutcome_eq_S_iff, G.mbdOutcome_eq_N_iff⟩

/-- Duchêne–Gledel–Parreau–Renault outcome classification for the disjoint union `G ⊕g H` of two
finite graphs. -/
theorem mbdOutcome_disjointUnion {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    ((G.mbdOutcome = .S ∨ H.mbdOutcome = .S) → (G ⊕g H).mbdOutcome = .S) ∧
    (G.mbdOutcome = .N ∧ H.mbdOutcome = .N → (G ⊕g H).mbdOutcome = .S) ∧
    (G.mbdOutcome = .D ∧ H.mbdOutcome = .D → (G ⊕g H).mbdOutcome = .D) ∧
    (¬ (G.mbdOutcome = .S ∨ H.mbdOutcome = .S) →
      ¬ (G.mbdOutcome = .N ∧ H.mbdOutcome = .N) →
      ¬ (G.mbdOutcome = .D ∧ H.mbdOutcome = .D) → (G ⊕g H).mbdOutcome = .N) := by
  refine ⟨SimpleGraph.mbdOutcome_sum_eq_S_of_or,
    fun ⟨hG, hH⟩ ↦ SimpleGraph.mbdOutcome_sum_eq_S_of_N hG hH,
    fun ⟨hG, hH⟩ ↦ SimpleGraph.mbdOutcome_sum_eq_D hG hH,
    fun hS hN hD ↦ SimpleGraph.mbdOutcome_sum_eq_N ?_⟩
  cases hGo : G.mbdOutcome <;> cases hHo : H.mbdOutcome <;> simp_all

/-- Gledel–Iršič–Klavžar bounds on the D-game Maker–Breaker domination number of a disjoint union
`G ⊕g H` of finite graphs. -/
theorem mbdNumber_disjointUnion_bounds {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.mbdNumber + H.mbdNumber ≤ (G ⊕g H).mbdNumber ∧
    (G ⊕g H).mbdNumber ≤
      min (G.mbdSecondNumber + H.mbdNumber) (G.mbdNumber + H.mbdSecondNumber) :=
  ⟨SimpleGraph.mbdNumber_add_mbdNumber_le_sum G H, SimpleGraph.mbdNumber_sum_le_min G H⟩

/-- Gledel–Iršič–Klavžar bounds on the S-game Maker–Breaker domination number of a disjoint union
`G ⊕g H` of finite graphs. -/
theorem mbdSecondNumber_disjointUnion_bounds {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    max (G.mbdSecondNumber + H.mbdNumber) (G.mbdNumber + H.mbdSecondNumber) ≤
      (G ⊕g H).mbdSecondNumber ∧
    (G ⊕g H).mbdSecondNumber ≤ G.mbdSecondNumber + H.mbdSecondNumber :=
  ⟨SimpleGraph.max_le_mbdSecondNumber_sum G H, SimpleGraph.mbdSecondNumber_sum_le G H⟩

/-- Deleting a single edge `e` of a finite graph `G` cannot help Dominator: if
$o(G - e) = \mathcal{D}$ then $o(G) = \mathcal{D}$, and moreover
$\gamma_{\mathrm{MB}}(G) \le \gamma_{\mathrm{MB}}(G - e)$ and
$\gamma_{\mathrm{MB}}'(G) \le \gamma_{\mathrm{MB}}'(G - e)$. -/
theorem mbd_deleteEdge_of_D {V : Type*} [Fintype V] (G : SimpleGraph V) (e : G.edgeSet) :
    ((G.deleteEdges {(e : Sym2 V)}).mbdOutcome = .D → G.mbdOutcome = .D) ∧
    G.mbdNumber ≤ (G.deleteEdges {(e : Sym2 V)}).mbdNumber ∧
    G.mbdSecondNumber ≤ (G.deleteEdges {(e : Sym2 V)}).mbdSecondNumber :=
  ⟨G.mbdOutcome_eq_D_of_deleteEdges {(e : Sym2 V)},
   G.mbdNumber_le_deleteEdges {(e : Sym2 V)},
   G.mbdSecondNumber_le_deleteEdges {(e : Sym2 V)}⟩

/-- Deleting a single edge `e` of a finite graph `G` cannot disadvantage Staller: if
$o(G) = \mathcal{S}$ then $o(G - e) = \mathcal{S}$, and moreover
$\gamma_{\mathrm{SMB}}(G - e) \le \gamma_{\mathrm{SMB}}(G)$ and
$\gamma_{\mathrm{SMB}}'(G - e) \le \gamma_{\mathrm{SMB}}'(G)$. -/
theorem smbd_deleteEdge_of_S {V : Type*} [Finite V] (G : SimpleGraph V) (e : G.edgeSet) :
    (G.mbdOutcome = .S → (G.deleteEdges {(e : Sym2 V)}).mbdOutcome = .S) ∧
    (G.deleteEdges {(e : Sym2 V)}).smbdNumber ≤ G.smbdNumber ∧
    (G.deleteEdges {(e : Sym2 V)}).smbdSecondNumber ≤ G.smbdSecondNumber :=
  ⟨G.mbdOutcome_deleteEdges_eq_S {(e : Sym2 V)},
   G.smbdNumber_deleteEdges_le {(e : Sym2 V)},
   G.smbdSecondNumber_deleteEdges_le {(e : Sym2 V)}⟩

/-- Generalized pairing strategy on Dominator's turn (Bujtás–Dokyeesun): if `M` is a matching in
the unplayed subgraph `G - (X ∪ Y)` covering all vertices not yet dominated by `X`, then Dominator
wins the continuation from `(X, Y)` within `M.edgeSet.ncard` additional moves, yielding a final
dominating set of size at most `X.ncard + M.edgeSet.ncard`. -/
theorem generalized_pairing_dominator {V : Type*} [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : Disjoint X Y) (M : G.Subgraph) (hM : M.IsMatching)
    (hverts : M.verts ⊆ (X ∪ Y)ᶜ) (hdom : (M.verts)ᶜ ⊆ G.setClosedNeighborSet X) :
    G.DominatorWinsIn M.edgeSet.ncard X Y :=
  SimpleGraph.dominatorWinsIn_of_isMatching hXY M hM hverts hdom

/-- Generalized pairing strategy on Staller's turn (Bujtás–Dokyeesun): if `M` is a matching in
`G - (X ∪ Y)` covering all vertices outside `N_G[X]`, then Dominator wins the continuation on
Staller's turn within `M.edgeSet.ncard` additional moves (at most `X.ncard + M.edgeSet.ncard`
total Dominator moves). -/
theorem generalized_pairing_stallerTurn {V : Type*} [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : Disjoint X Y) (M : G.Subgraph) (hM : M.IsMatching)
    (hverts : M.verts ⊆ (X ∪ Y)ᶜ) (hdom : (M.verts)ᶜ ⊆ G.setClosedNeighborSet X) :
    G.StallerTurnDomWinsIn M.edgeSet.ncard X Y :=
  SimpleGraph.stallerTurnDomWinsIn_of_isMatching hXY M hM hverts hdom

/-- No-Skip Lemma for Dominator (Gledel–Iršič–Klavžar; Bujtás–Dokyeesun): extra Dominator vertices,
fewer Staller vertices, or having the move rather than passing can never hurt Dominator. -/
theorem no_skip_dominator {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (∀ {X Y : Set V}, G.StallerTurnDomWinsIn k X Y → G.DominatorWinsIn k X Y) ∧
    (∀ {X X' Y Y' : Set V}, X ⊆ X' → Y' ⊆ Y →
      G.DominatorWinsIn k X Y → G.DominatorWinsIn k X' Y') ∧
    (∀ {X X' Y Y' : Set V}, X ⊆ X' → Y' ⊆ Y →
      G.StallerTurnDomWinsIn k X Y → G.StallerTurnDomWinsIn k X' Y') :=
  ⟨fun h ↦ h.to_dominatorWinsIn,
   fun hX hY h ↦ h.mono hX hY,
   fun hX hY h ↦ h.mono hX hY⟩

/-- No-Skip Lemma for Staller (Gledel–Iršič–Klavžar; Bujtás–Dokyeesun): extra Staller vertices,
fewer Dominator vertices, or having the move rather than passing can never hurt Staller. -/
theorem no_skip_staller {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (∀ {X Y : Set V}, G.DominatorTurnStallerWinsIn k X Y → G.StallerWinsIn k X Y) ∧
    (∀ {X X' Y Y' : Set V}, X' ⊆ X → Y ⊆ Y' →
      G.StallerWinsIn k X Y → G.StallerWinsIn k X' Y') ∧
    (∀ {X X' Y Y' : Set V}, X' ⊆ X → Y ⊆ Y' →
      G.DominatorTurnStallerWinsIn k X Y → G.DominatorTurnStallerWinsIn k X' Y') :=
  ⟨fun h ↦ h.to_stallerWinsIn,
   fun hX hY h ↦ h.mono hX hY,
   fun hX hY h ↦ h.mono hX hY⟩

/-- Starting first is never a disadvantage for either player on a finite graph:
$\gamma_{\mathrm{MB}}(G) \le \gamma_{\mathrm{MB}}'(G)$ and
$\gamma_{\mathrm{SMB}}'(G) \le \gamma_{\mathrm{SMB}}(G)$. -/
theorem mbdNumber_le_mbdSecondNumber_and_smbdSecondNumber_le_smbdNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.mbdNumber ≤ G.mbdSecondNumber ∧ G.smbdSecondNumber ≤ G.smbdNumber :=
  ⟨G.mbdNumber_le_mbdSecondNumber, G.smbdSecondNumber_le_smbdNumber⟩

/-- Sharp move-count bounds for the D-game on a nonempty finite graph `G`: whenever
$\gamma_{\mathrm{MB}}(G) < \infty$, one has
$1 \le \gamma_{\mathrm{MB}}(G) \le \lceil |V(G)| / 2 \rceil$. -/
theorem mbdNumber_bounds_of_ne_top {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (h : G.mbdNumber ≠ ⊤) :
    1 ≤ G.mbdNumber ∧ G.mbdNumber ≤ ↑((Fintype.card V + 1) / 2) :=
  ⟨G.one_le_mbdNumber, G.mbdNumber_le_card_add_one_div_two h⟩

/-- Sharp move-count bounds for the S-game on a nonempty finite graph `G`: whenever
$\gamma_{\mathrm{MB}}'(G) < \infty$, one has
$1 \le \gamma_{\mathrm{MB}}'(G) \le \lfloor |V(G)| / 2 \rfloor$. -/
theorem mbdSecondNumber_bounds_of_ne_top {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (h : G.mbdSecondNumber ≠ ⊤) :
    1 ≤ G.mbdSecondNumber ∧ G.mbdSecondNumber ≤ ↑(Fintype.card V / 2) :=
  ⟨G.one_le_mbdSecondNumber, G.mbdSecondNumber_le_card_div_two h⟩

/-- Forcan–Qi Cartesian product outcome theorem: if $o(G) = \mathcal{D}$ or
$o(H) = \mathcal{D}$, then $o(G \mathbin{\square} H) = \mathcal{D}$. -/
theorem mbdOutcome_cartesianProduct_eq_D {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G.mbdOutcome = .D ∨ H.mbdOutcome = .D) :
    (G □ H).mbdOutcome = .D :=
  SimpleGraph.mbdOutcome_boxProd_eq_D h

private lemma mbdOutcome_pathGraph_even_eq_D (m : ℕ) :
    (SimpleGraph.pathGraph (2 * m)).mbdOutcome = .D := by
  let M : (SimpleGraph.pathGraph (2 * m)).Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ u.val / 2 = v.val / 2 ∧ u ≠ v
      adj_sub := fun {u v} ⟨hdiv, hne⟩ ↦ by
        have hu := u.isLt; have hv := v.isLt
        have hval : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
        rw [SimpleGraph.pathGraph_adj]; omega
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ ⟨hdiv, hne⟩ ↦ ⟨hdiv.symm, hne.symm⟩⟩ }
  have hperf : M.IsPerfectMatching := by
    refine ⟨fun {u} _ ↦ ?_, fun _ ↦ Set.mem_univ _⟩
    have hu := u.isLt
    let v : Fin (2 * m) :=
      ⟨if u.val % 2 = 0 then u.val + 1 else u.val - 1, by split_ifs <;> omega⟩
    refine ⟨v, ⟨?_, ?_⟩, fun w ⟨hdiv, hne⟩ ↦ Fin.ext ?_⟩
    · dsimp [v]; split_ifs <;> omega
    · intro heq; have hval := congrArg Fin.val heq; dsimp [v] at hval; split_ifs at hval <;> omega
    · have hw := w.isLt; have hval : u.val ≠ w.val := fun h ↦ hne (Fin.ext h)
      dsimp [v]; split_ifs <;> omega
  exact SimpleGraph.mbdOutcome_eq_D_of_isPerfectMatching hperf

/-- Dominator wins both the D-game and the S-game on every even-by-arbitrary grid
$P_{2m} \mathbin{\square} P_n$. -/
theorem mbdOutcome_pathGraph_even_boxProd (m n : ℕ) :
    (SimpleGraph.pathGraph (2 * m) □ SimpleGraph.pathGraph n).mbdOutcome = .D :=
  SimpleGraph.mbdOutcome_boxProd_eq_D (Or.inl (mbdOutcome_pathGraph_even_eq_D m))

/-- Lovász's nontrivial path cover criterion: a finite graph `G` admits a nontrivial path cover if
and only if deleting any vertex subset `S` leaves at most `2 * S.ncard` isolated vertices. -/
theorem hasNontrivialPathCover_iff_lovasz {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.HasNontrivialPathCover ↔ ∀ S : Set V, G.deletedIsolatedCard S ≤ 2 * S.ncard :=
  G.hasNontrivialPathCover_iff_forall_deletedIsolatedCard_le

/-- Complete bipartite graphs $K_{r, s}$ with $2r < s$ do not admit a nontrivial path cover. -/
theorem not_hasNontrivialPathCover_completeBipartite {r s : ℕ} (hrs : 2 * r < s) :
    ¬ (completeBipartiteGraph (Fin r) (Fin s)).HasNontrivialPathCover :=
  SimpleGraph.not_hasNontrivialPathCover_completeBipartiteGraph_of_two_mul_lt hrs

end Papers.arxiv_2310_04103
