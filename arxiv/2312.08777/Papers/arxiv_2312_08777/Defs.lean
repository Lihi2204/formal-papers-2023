module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Josef Lauri, Xandru Mifsud,
   Raphael Yuster, Christina Zarb, "Flip colouring of graphs", arXiv:2312.08777 (v1),
   https://arxiv.org/abs/2312.08777v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.ColorSubgraph
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

/-!
# Flip Colourings, Flip Sequences, $(r,c)$-Constant Graphs, and $t$-Neighbourhood Flips

Core definitions and basic structural API for Caro, Lauri, Mifsud, Yuster, and Zarb,
*Flip colouring of graphs* (`arXiv:2312.08777v1`), built on canonical Mathlib `SimpleGraph` and
`SimpleGraph.EdgeLabeling` carriers.

## Main declarations

- **Edge-colour counting (`sec:intro`, `sec:t_neigh`)**:
  - `Papers.arxiv_2312_08777.colorDeg` ($\deg_j(v)$),
  - `Papers.arxiv_2312_08777.colorEdgeCount` ($e_j(G)$),
  - `Papers.arxiv_2312_08777.colorOpenNeighEdges` ($e_j(v)$),
  - `Papers.arxiv_2312_08777.colorClosedNeighEdges` ($e_j[v]$),
  - `Papers.arxiv_2312_08777.colorClosedNeighEdges_eq_open_add_colorDeg`:
    $e_j[v] = e_j(v) + \deg_j(v)$.
- **Flip colourings, flip sequences, flipping intervals, and minimum order**:
  - `Papers.arxiv_2312_08777.IsFlipColoring`, `Papers.arxiv_2312_08777.IsFlipGraph`,
  - `Papers.arxiv_2312_08777.IsSeqFlipColoring`, `Papers.arxiv_2312_08777.IsSeqFlipGraph`,
  - `Papers.arxiv_2312_08777.IsFlipSequence`, `Papers.arxiv_2312_08777.IsFlippingInterval`,
  - `Papers.arxiv_2312_08777.minFlipOrder` ($h(b, r)$),
  - `Papers.arxiv_2312_08777.IsWeakFlipColoring`, `Papers.arxiv_2312_08777.IsWeakFlipGraph`.
- **Locally regular and $(r,c)$-constant graphs (`sec:ccp`, `sec:rc_const`)**:
  - `Papers.arxiv_2312_08777.IsConstantLink`,
  - `Papers.arxiv_2312_08777.IsLocallyRegular` ($(r, b)$-regular),
  - `Papers.arxiv_2312_08777.IsRCConstant` ($(r, c)$-constant),
  - `Papers.arxiv_2312_08777.rcSpectrum` ($\mathsf{spec}(r)$).
- **$t$-Neighbourhood flip graphs (`sec:t_neigh`)**:
  - `Papers.arxiv_2312_08777.openTNeigh` ($N_t(v)$),
  - `Papers.arxiv_2312_08777.closedTNeigh` ($N_t[v]$),
  - `Papers.arxiv_2312_08777.colorOpenTNeighEdges` ($e_{j, t}(v)$),
  - `Papers.arxiv_2312_08777.colorClosedTNeighEdges` ($e_{j, t}[v]$),
  - `Papers.arxiv_2312_08777.IsTFlipColoring`, `Papers.arxiv_2312_08777.IsTFlipGraph`,
  - `Papers.arxiv_2312_08777.IsSeqTFlipColoring`, `Papers.arxiv_2312_08777.IsSeqTFlipGraph`.

## Source correspondence

Corresponds to `arXiv:2312.08777v1`:
- Section 1 (`sections/section1.tex`, lines 11–36): `colorDeg`, `colorEdgeCount`,
  `colorOpenNeighEdges`, `colorClosedNeighEdges`, `IsFlipColoring`, `IsFlipGraph`,
  `IsSeqFlipColoring`, `IsSeqFlipGraph`, `IsFlipSequence`, `IsFlippingInterval`.
- Section 2.2 (`sections/section2.tex`, lines 36–43): `IsConstantLink`, `IsLocallyRegular`,
  `IsRCConstant`.
- Section 3 (`sections/section3.tex`, lines 4, 134): `minFlipOrder`, `IsWeakFlipColoring`,
  `IsWeakFlipGraph`.
- Section 5.1 (`sections/section5.tex`, line 12): `rcSpectrum`.
- Section 6 (`sections/section6.tex`, lines 5–23): `openTNeigh`, `closedTNeigh`,
  `colorOpenTNeighEdges`, `colorClosedTNeighEdges`, `IsTFlipColoring`, `IsTFlipGraph`,
  `IsSeqTFlipColoring`, `IsSeqTFlipGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08777

open SimpleGraph Finset

section EdgeCounts

variable {V K : Type*}

/-- Number `deg_j(v)` of edges incident with `v` assigned colour `j` under `C`. -/
noncomputable def colorDeg {G : SimpleGraph V} (C : G.EdgeLabeling K) (j : K) (v : V) : ℕ :=
  ((C.labelGraph j).neighborSet v).ncard

/-- Where `v` has finite `j`-neighbourhood, `colorDeg C j v = (C.labelGraph j).degree v`. -/
theorem colorDeg_eq_degree {G : SimpleGraph V} (C : G.EdgeLabeling K) (j : K) (v : V)
    [Fintype ((C.labelGraph j).neighborSet v)] :
    colorDeg C j v = (C.labelGraph j).degree v :=
  (C.labelGraph j).ncard_neighborSet v

/-- Total number `e_j(G)` of edges of `G` assigned colour `j` under `C`. -/
noncomputable def colorEdgeCount [Fintype V] {G : SimpleGraph V} (C : G.EdgeLabeling K)
    (j : K) : ℕ := by
  classical
  exact #((C.labelGraph j).edgeFinset)

/-- `colorEdgeCount` equals `#(C.labelGraph j).edgeFinset`. -/
theorem colorEdgeCount_eq_card [Fintype V] {G : SimpleGraph V} (C : G.EdgeLabeling K)
    (j : K) [Fintype (C.labelGraph j).edgeSet] :
    colorEdgeCount C j = #((C.labelGraph j).edgeFinset) := by
  classical
  dsimp only [colorEdgeCount]
  convert rfl

/-- Number `e_j(v)` of colour-`j` edges in the open neighbourhood `N(v)`. -/
noncomputable def colorOpenNeighEdges [Fintype V] {G : SimpleGraph V} (C : G.EdgeLabeling K)
    (j : K) (v : V) : ℕ := by
  classical
  exact #((C.labelGraph j).edgeFinset.filter fun e ↦ ∀ w ∈ e, G.Adj v w)

/-- `colorOpenNeighEdges` expressed as a filtered `edgeFinset` cardinality. -/
theorem colorOpenNeighEdges_eq_card_filter [Fintype V] {G : SimpleGraph V} (C : G.EdgeLabeling K)
    (j : K) (v : V) [Fintype (C.labelGraph j).edgeSet]
    [DecidablePred fun e : Sym2 V ↦ ∀ w ∈ e, G.Adj v w] :
    colorOpenNeighEdges C j v =
      #((C.labelGraph j).edgeFinset.filter fun e ↦ ∀ w ∈ e, G.Adj v w) := by
  classical
  dsimp only [colorOpenNeighEdges]
  convert rfl

/-- Number `e_j[v]` of colour-`j` edges in the closed neighbourhood `N[v] = N(v) ∪ {v}`. -/
noncomputable def colorClosedNeighEdges [Fintype V] {G : SimpleGraph V} (C : G.EdgeLabeling K)
    (j : K) (v : V) : ℕ := by
  classical
  exact #((C.labelGraph j).edgeFinset.filter fun e ↦ ∀ w ∈ e, w = v ∨ G.Adj v w)

/-- `colorClosedNeighEdges` expressed as a filtered `edgeFinset` cardinality. -/
theorem colorClosedNeighEdges_eq_card_filter [Fintype V] {G : SimpleGraph V} (C : G.EdgeLabeling K)
    (j : K) (v : V) [Fintype (C.labelGraph j).edgeSet]
    [DecidablePred fun e : Sym2 V ↦ ∀ w ∈ e, w = v ∨ G.Adj v w] :
    colorClosedNeighEdges C j v =
      #((C.labelGraph j).edgeFinset.filter fun e ↦ ∀ w ∈ e, w = v ∨ G.Adj v w) := by
  classical
  dsimp only [colorClosedNeighEdges]
  convert rfl

/-- Fundamental identity `e_j[v] = e_j(v) + deg_j(v)`. -/
theorem colorClosedNeighEdges_eq_open_add_colorDeg [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling K) (j : K) (v : V) :
    colorClosedNeighEdges C j v = colorOpenNeighEdges C j v + colorDeg C j v := by
  classical
  let H := C.labelGraph j
  have hpart :
      (H.edgeFinset.filter fun e ↦ ∀ w ∈ e, w = v ∨ G.Adj v w) =
        (H.edgeFinset.filter fun e ↦ ∀ w ∈ e, G.Adj v w) ∪
          (H.neighborFinset v).image fun u ↦ s(v, u) := by
    ext e
    induction e using Sym2.inductionOn with
    | hf a b =>
      simp only [mem_filter, mem_edgeFinset, mem_union, mem_image, mem_neighborFinset,
        Sym2.mem_iff, forall_eq_or_imp, forall_eq, Sym2.eq_iff]
      constructor
      · rintro ⟨hab, ha, hb⟩
        rcases ha with rfl | ha'
        · exact Or.inr ⟨b, hab, Or.inl ⟨rfl, rfl⟩⟩
        · rcases hb with rfl | hb'
          · exact Or.inr ⟨a, hab.symm, Or.inr ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨hab, ha', hb'⟩
      · rintro (⟨hab, ha, hb⟩ | ⟨u, hvu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · exact ⟨hab, Or.inr ha, Or.inr hb⟩
        · exact ⟨hvu, Or.inl rfl, Or.inr (C.labelGraph_le hvu)⟩
        · exact ⟨hvu.symm, Or.inr (C.labelGraph_le hvu), Or.inl rfl⟩
  have hdisj : Disjoint (H.edgeFinset.filter fun e ↦ ∀ w ∈ e, G.Adj v w)
      ((H.neighborFinset v).image fun u ↦ s(v, u)) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [mem_filter, mem_image, mem_neighborFinset] at he₁ he₂
    rcases he₂ with ⟨u, _, rfl⟩
    exact G.loopless.irrefl v (he₁.2 v (Sym2.mem_mk_left v u))
  have hinj : Set.InjOn (fun u : V ↦ s(v, u)) (H.neighborFinset v) := by
    intro u₁ _ u₂ _ h
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  have hdeg : ((H.neighborFinset v).image fun u ↦ s(v, u)).card = colorDeg C j v := by
    rw [Finset.card_image_of_injOn hinj, card_neighborFinset_eq_degree, ← colorDeg_eq_degree]
  rw [colorClosedNeighEdges_eq_card_filter, colorOpenNeighEdges_eq_card_filter]
  exact (congr_arg Finset.card hpart).trans
    ((Finset.card_union_of_disjoint hdisj).trans (congr_arg _ hdeg))

/-- Handshaking lemma for a single colour class: `∑ v, deg_j(v) = 2 * e_j(G)`. -/
theorem sum_colorDeg_eq_two_mul_colorEdgeCount [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling K) (j : K) :
    ∑ v : V, colorDeg C j v = 2 * colorEdgeCount C j := by
  classical
  have hsum : ∑ v : V, colorDeg C j v = ∑ v : V, (C.labelGraph j).degree v :=
    Finset.sum_congr rfl fun v _ ↦ colorDeg_eq_degree C j v
  rw [hsum, colorEdgeCount_eq_card]
  exact (C.labelGraph j).sum_degrees_eq_twice_card_edges

/-- Closed-neighbourhood edge count `e[v]` in a simple graph `G`. -/
noncomputable def closedNeighEdgeCount [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact #(G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w = v ∨ G.Adj v w)

/-- `closedNeighEdgeCount` expressed as a filtered `edgeFinset` cardinality. -/
theorem closedNeighEdgeCount_eq_card_filter [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype G.edgeSet] [DecidablePred fun e : Sym2 V ↦ ∀ w ∈ e, w = v ∨ G.Adj v w] :
    closedNeighEdgeCount G v = #(G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w = v ∨ G.Adj v w) := by
  classical
  dsimp only [closedNeighEdgeCount]
  convert rfl

/-- Open-neighbourhood edge count `e(v)` in a simple graph `G`. -/
noncomputable def openNeighEdgeCount [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact #(G.edgeFinset.filter fun e ↦ ∀ w ∈ e, G.Adj v w)

/-- `openNeighEdgeCount` expressed as a filtered `edgeFinset` cardinality. -/
theorem openNeighEdgeCount_eq_card_filter [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype G.edgeSet] [DecidablePred fun e : Sym2 V ↦ ∀ w ∈ e, G.Adj v w] :
    openNeighEdgeCount G v = #(G.edgeFinset.filter fun e ↦ ∀ w ∈ e, G.Adj v w) := by
  classical
  dsimp only [openNeighEdgeCount]
  convert rfl

/-- For a constant edge colouring with value `j`, `colorClosedNeighEdges` equals
`closedNeighEdgeCount`. -/
theorem colorClosedNeighEdges_const [Fintype V] (G : SimpleGraph V) (j : K) (v : V) :
    colorClosedNeighEdges (EdgeLabeling.mk (G := G) (fun _ _ _ ↦ j) fun _ _ _ ↦ rfl) j v =
      closedNeighEdgeCount G v := by
  classical
  let C : G.EdgeLabeling K := EdgeLabeling.mk (fun _ _ _ ↦ j) fun _ _ _ ↦ rfl
  have hlg : C.labelGraph j = G := by
    ext x y
    simp only [C, EdgeLabeling.labelGraph_adj]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, rfl⟩⟩
  rw [colorClosedNeighEdges_eq_card_filter, closedNeighEdgeCount_eq_card_filter]
  congr 1
  ext e
  simp [C, hlg]

/-- For a constant edge colouring with value `j`, `colorOpenNeighEdges` equals
`openNeighEdgeCount`. -/
theorem colorOpenNeighEdges_const [Fintype V] (G : SimpleGraph V) (j : K) (v : V) :
    colorOpenNeighEdges (EdgeLabeling.mk (G := G) (fun _ _ _ ↦ j) fun _ _ _ ↦ rfl) j v =
      openNeighEdgeCount G v := by
  classical
  let C : G.EdgeLabeling K := EdgeLabeling.mk (fun _ _ _ ↦ j) fun _ _ _ ↦ rfl
  have hlg : C.labelGraph j = G := by
    ext x y
    simp only [C, EdgeLabeling.labelGraph_adj]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, rfl⟩⟩
  rw [colorOpenNeighEdges_eq_card_filter, openNeighEdgeCount_eq_card_filter]
  congr 1
  ext e
  simp [C, hlg]

/-- `e[v] = e(v) + deg(v)` in any finite simple graph `G`. -/
theorem closedNeighEdgeCount_eq_open_add_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    closedNeighEdgeCount G v = openNeighEdgeCount G v + G.degree v := by
  classical
  let C : G.EdgeLabeling Unit := EdgeLabeling.mk (fun _ _ _ ↦ ()) fun _ _ _ ↦ rfl
  have h1 := colorClosedNeighEdges_eq_open_add_colorDeg C () v
  rw [colorClosedNeighEdges_const G () v, colorOpenNeighEdges_const G () v] at h1
  have hlg : C.labelGraph () = G := by
    ext x y
    simp only [C, EdgeLabeling.labelGraph_adj]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, trivial⟩⟩
  have hdeg : colorDeg C () v = G.degree v := by
    simp [colorDeg, hlg, G.ncard_neighborSet v]
  rwa [hdeg] at h1

end EdgeCounts

section FlipDefinitions

variable {V : Type*}

/-- A `k`-edge-colouring `C` of a nonempty finite graph `G` is a **`k`-flip colouring** if for
every vertex `v` and colours `i < j`, `deg_j(v) > deg_i(v)` and `e_j[v] < e_i[v]`. -/
def IsFlipColoring [Fintype V] {k : ℕ} (G : SimpleGraph V) (C : G.EdgeLabeling (Fin k)) : Prop :=
  2 ≤ k ∧ Nonempty V ∧
    (∀ (v : V) {i j : Fin k}, i < j → colorDeg C i v < colorDeg C j v) ∧
    (∀ (v : V) {i j : Fin k}, i < j → colorClosedNeighEdges C j v < colorClosedNeighEdges C i v)

/-- Definitional unfolding of `IsFlipColoring`. -/
lemma isFlipColoring_def [Fintype V] {k : ℕ} (G : SimpleGraph V) (C : G.EdgeLabeling (Fin k)) :
    IsFlipColoring G C = (2 ≤ k ∧ Nonempty V ∧
      (∀ (v : V) {i j : Fin k}, i < j → colorDeg C i v < colorDeg C j v) ∧
      (∀ (v : V) {i j : Fin k}, i < j →
        colorClosedNeighEdges C j v < colorClosedNeighEdges C i v)) := rfl

/-- Logical characterization of `IsFlipColoring`. -/
@[simp, grind =]
lemma isFlipColoring_iff [Fintype V] {k : ℕ} {G : SimpleGraph V} {C : G.EdgeLabeling (Fin k)} :
    IsFlipColoring G C ↔ 2 ≤ k ∧ Nonempty V ∧
      (∀ (v : V) {i j : Fin k}, i < j → colorDeg C i v < colorDeg C j v) ∧
      (∀ (v : V) {i j : Fin k}, i < j →
        colorClosedNeighEdges C j v < colorClosedNeighEdges C i v) := Iff.rfl

/-- In any `k`-flip colouring on a nonempty finite graph, global colour edge counts strictly
increase with the colour index: `e_i(G) < e_j(G)` for `i < j`. -/
theorem IsFlipColoring.colorEdgeCount_lt [Fintype V] {k : ℕ} {G : SimpleGraph V}
    {C : G.EdgeLabeling (Fin k)} (hC : IsFlipColoring G C) {i j : Fin k} (hij : i < j) :
    colorEdgeCount C i < colorEdgeCount C j := by
  rcases hC with ⟨_, hne, hdeg, _⟩
  have hsum : ∑ v : V, colorDeg C i v < ∑ v : V, colorDeg C j v :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ ↦ hdeg v hij
  rw [sum_colorDeg_eq_two_mul_colorEdgeCount, sum_colorDeg_eq_two_mul_colorEdgeCount] at hsum
  omega

/-- A finite graph `G` is a **`k`-flip graph** if it admits a `k`-flip colouring. -/
def IsFlipGraph [Fintype V] (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ C : G.EdgeLabeling (Fin k), IsFlipColoring G C

/-- For a strictly increasing positive sequence `a : Fin k → ℕ` (`k ≥ 2`), `C` is an
**`a`-flip colouring** of `G` if each colour `j` spans an `a j`-regular subgraph and
`e_j[v] < e_i[v]` for all `v` and `i < j`. -/
def IsSeqFlipColoring [Fintype V] {k : ℕ} (a : Fin k → ℕ) (G : SimpleGraph V)
    (C : G.EdgeLabeling (Fin k)) : Prop :=
  2 ≤ k ∧ Nonempty V ∧ StrictMono a ∧ (∀ j : Fin k, 0 < a j) ∧
    (∀ (v : V) (j : Fin k), colorDeg C j v = a j) ∧
    (∀ (v : V) {i j : Fin k}, i < j → colorClosedNeighEdges C j v < colorClosedNeighEdges C i v)

/-- Every `a`-flip colouring is in particular a `k`-flip colouring. -/
theorem IsSeqFlipColoring.isFlipColoring [Fintype V] {k : ℕ} {a : Fin k → ℕ} {G : SimpleGraph V}
    {C : G.EdgeLabeling (Fin k)} (h : IsSeqFlipColoring a G C) : IsFlipColoring G C := by
  rcases h with ⟨hk, hne, hmono, _, hdeg, hclosed⟩
  refine ⟨hk, hne, fun v {i j} hij ↦ ?_, hclosed⟩
  rw [hdeg v i, hdeg v j]
  exact hmono hij

/-- A finite graph `G` is an **`a`-flip graph** if it admits an `a`-flip colouring. -/
def IsSeqFlipGraph [Fintype V] {k : ℕ} (a : Fin k → ℕ) (G : SimpleGraph V) : Prop :=
  ∃ C : G.EdgeLabeling (Fin k), IsSeqFlipColoring a G C

/-- A sequence `a : Fin k → ℕ` is a **flip sequence** if there exists a finite `a`-flip graph. -/
def IsFlipSequence {k : ℕ} (a : Fin k → ℕ) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), IsSeqFlipGraph a G

/-- Transporting an `a`-flip graph along a graph isomorphism preserves `IsSeqFlipGraph`. -/
theorem IsSeqFlipGraph.of_iso [Fintype V] {W : Type*} [Fintype W] {k : ℕ} {a : Fin k → ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : IsSeqFlipGraph a G) :
    IsSeqFlipGraph a H := by
  classical
  rcases hG with ⟨C, hk, ⟨v₀⟩, hmono, hpos, hdeg, hclosed⟩
  let C' : H.EdgeLabeling (Fin k) := C.pullback e.symm.toHom
  have hlg_adj : ∀ (j : Fin k) (x y : W),
      (C'.labelGraph j).Adj x y ↔ (C.labelGraph j).Adj (e.symm x) (e.symm y) := by
    intro j x y
    simp only [EdgeLabeling.labelGraph_adj, C', EdgeLabeling.pullback_apply]
    constructor
    · rintro ⟨hadj, hcol⟩
      exact ⟨e.symm.map_rel_iff.mpr (by simpa [e.apply_symm_apply] using hadj), hcol⟩
    · rintro ⟨hadj, hcol⟩
      refine ⟨e.symm.map_rel_iff.mp hadj, hcol⟩
  let hlg_iso : ∀ j : Fin k, C.labelGraph j ≃g C'.labelGraph j := fun j ↦
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro u v
        simp only [RelIso.coe_fn_toEquiv, hlg_adj, e.symm_apply_apply] }
  have hdeg_eq : ∀ (w : W) (j : Fin k), colorDeg C' j w = colorDeg C j (e.symm w) := by
    intro w j
    rw [colorDeg_eq_degree, colorDeg_eq_degree]
    have h1 : (C'.labelGraph j).degree ((hlg_iso j) (e.symm w)) =
        (C.labelGraph j).degree (e.symm w) :=
      (hlg_iso j).degree_eq (e.symm w)
    have h2 : (hlg_iso j) (e.symm w) = w := e.apply_symm_apply w
    rwa [h2] at h1
  have hclosed_eq : ∀ (w : W) (j : Fin k),
      colorClosedNeighEdges C' j w = colorClosedNeighEdges C j (e.symm w) := by
    intro w j
    rw [colorClosedNeighEdges_eq_card_filter, colorClosedNeighEdges_eq_card_filter]
    refine Finset.card_bij (fun edge _ ↦ edge.map e.symm) ?_ ?_ ?_
    · intro edge hedge
      simp only [mem_filter, mem_edgeFinset] at hedge ⊢
      induction edge using Sym2.inductionOn with
      | hf x y =>
        simp only [Sym2.map_mk, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hedge ⊢
        refine ⟨(hlg_adj j x y).mp hedge.1, ?_, ?_⟩
        · rcases hedge.2.1 with rfl | hx
          · exact Or.inl rfl
          · exact Or.inr (e.symm.map_rel_iff.mpr (by simpa [e.apply_symm_apply] using hx))
        · rcases hedge.2.2 with rfl | hy
          · exact Or.inl rfl
          · exact Or.inr (e.symm.map_rel_iff.mpr (by simpa [e.apply_symm_apply] using hy))
    · intro edge₁ _ edge₂ _ h
      exact Sym2.map.injective e.symm.injective h
    · intro edge hedge
      simp only [mem_filter, mem_edgeFinset] at hedge ⊢
      induction edge using Sym2.inductionOn with
      | hf x y =>
        simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hedge
        refine ⟨s(e x, e y), ⟨(hlg_adj j (e x) (e y)).mpr (by
          simpa [e.symm_apply_apply] using hedge.1), ?_⟩, ?_⟩
        · simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
          refine ⟨?_, ?_⟩
          · rcases hedge.2.1 with rfl | hx
            · exact Or.inl (e.apply_symm_apply w)
            · exact Or.inr (by simpa [e.apply_symm_apply] using e.map_rel_iff.mpr hx)
          · rcases hedge.2.2 with rfl | hy
            · exact Or.inl (e.apply_symm_apply w)
            · exact Or.inr (by simpa [e.apply_symm_apply] using e.map_rel_iff.mpr hy)
        · simp [Sym2.map_mk, e.symm_apply_apply]
  refine ⟨C', hk, ⟨e v₀⟩, hmono, hpos, ?_, ?_⟩
  · intro w j
    rw [hdeg_eq, hdeg]
  · intro w i j hij
    rw [hclosed_eq, hclosed_eq]
    exact hclosed (e.symm w) hij

/-- Any finite `a`-flip graph yields a canonical `Fin n` witness for `IsFlipSequence a`. -/
theorem IsSeqFlipGraph.isFlipSequence [Fintype V] {k : ℕ} {a : Fin k → ℕ} {G : SimpleGraph V}
    (hG : IsSeqFlipGraph a G) : IsFlipSequence a := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  exact ⟨Fintype.card V, G.map e.toEmbedding, hG.of_iso (Iso.map e G)⟩

/-- An integer interval `[b, b + m]` (`m ≥ 1`) is a **flipping interval** if
`(b, b + 1, ..., b + m)` is an `(m + 1)`-flip sequence. -/
def IsFlippingInterval (b m : ℕ) : Prop :=
  1 ≤ m ∧ IsFlipSequence (fun i : Fin (m + 1) ↦ b + i.val)

/-- Minimum vertex count `h(b, r)` of a `(b, r)`-flip graph (`0` if `(b, r)` is not a flip
sequence). -/
noncomputable def minFlipOrder (b r : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ G : SimpleGraph (Fin n), IsSeqFlipGraph ![b, r] G}

/-- A `(b, r)`-weak-flip colouring (`0 < b < r`) requires `deg_0(v) = b`, `deg_1(v) = r`, and
`e_1[v] ≤ e_0[v]` at every vertex `v`. -/
def IsWeakFlipColoring [Fintype V] (b r : ℕ) (G : SimpleGraph V)
    (C : G.EdgeLabeling (Fin 2)) : Prop :=
  Nonempty V ∧ 0 < b ∧ b < r ∧
    (∀ v : V, colorDeg C 0 v = b) ∧
    (∀ v : V, colorDeg C 1 v = r) ∧
    (∀ v : V, colorClosedNeighEdges C 1 v ≤ colorClosedNeighEdges C 0 v)

/-- A finite graph `G` is a **`(b, r)`-weak-flip graph** if it admits a `(b, r)`-weak-flip
colouring. -/
def IsWeakFlipGraph [Fintype V] (b r : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ C : G.EdgeLabeling (Fin 2), IsWeakFlipColoring b r G C

end FlipDefinitions

section RCConstantDefinitions

/-- A graph `G` has **constant link `L`** if for every vertex `v`, the subgraph induced on the
open neighbourhood `G.neighborSet v` is isomorphic to `L`. -/
def IsConstantLink {V W : Type*} (G : SimpleGraph V) (L : SimpleGraph W) : Prop :=
  ∀ v : V, Nonempty (G.induce (G.neighborSet v) ≃g L)

/-- A graph `G` is **`(r, b)`-regular** if `G` is `r`-regular and for every vertex `v`, the
subgraph induced on the open neighbourhood `G.neighborSet v` is `b`-regular. -/
def IsLocallyRegular {V : Type*} (G : SimpleGraph V) (r b : ℕ) : Prop :=
  (∀ v : V, (G.neighborSet v).ncard = r) ∧
    ∀ v : V, ∀ u : G.neighborSet v, ((G.induce (G.neighborSet v)).neighborSet u).ncard = b

/-- A finite graph `G` is **`(r, c)`-constant** if `G` is `r`-regular and every vertex `v` has
`e(v) = c` edges in its open neighbourhood `N(v)`. -/
def IsRCConstant {V : Type*} [Fintype V] (G : SimpleGraph V) (r c : ℕ) : Prop :=
  (∀ v : V, (G.neighborSet v).ncard = r) ∧ ∀ v : V, openNeighEdgeCount G v = c

/-- On a graph with `[Fintype (G.neighborSet v)]`, `IsRCConstant G r c` is equivalent to
`G.IsRegularOfDegree r ∧ ∀ v, openNeighEdgeCount G v = c`. -/
theorem isRCConstant_iff_isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r c : ℕ} :
    IsRCConstant G r c ↔ G.IsRegularOfDegree r ∧ ∀ v : V, openNeighEdgeCount G v = c := by
  simp [IsRCConstant, IsRegularOfDegree, G.ncard_neighborSet]

/-- In an `(r, c)`-constant graph, every vertex has `e[v] = r + c`. -/
theorem IsRCConstant.closedNeighEdgeCount_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r c : ℕ} (h : IsRCConstant G r c) (v : V) :
    closedNeighEdgeCount G v = r + c := by
  classical
  rw [closedNeighEdgeCount_eq_open_add_degree, h.2 v, ← G.ncard_neighborSet v, h.1 v, Nat.add_comm]

/-- Transporting `IsRCConstant` along a graph isomorphism. -/
theorem IsRCConstant.of_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {r c : ℕ} (e : G ≃g H) (hG : IsRCConstant G r c) :
    IsRCConstant H r c := by
  classical
  refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [H.ncard_neighborSet w, ← e.symm.degree_eq w, ← G.ncard_neighborSet (e.symm w),
      hG.1 (e.symm w)]
  · have hcount : openNeighEdgeCount H w = openNeighEdgeCount G (e.symm w) := by
      rw [openNeighEdgeCount_eq_card_filter, openNeighEdgeCount_eq_card_filter]
      refine Finset.card_bij (fun edge _ ↦ edge.map e.symm) ?_ ?_ ?_
      · intro edge hedge
        simp only [mem_filter, mem_edgeFinset] at hedge ⊢
        induction edge using Sym2.inductionOn with
        | hf x y =>
          simp only [Sym2.map_mk, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hedge ⊢
          exact ⟨e.symm.map_rel_iff.mpr (by simpa [e.apply_symm_apply] using hedge.1),
            e.symm.map_rel_iff.mpr (by simpa [e.apply_symm_apply] using hedge.2.1),
            e.symm.map_rel_iff.mpr (by simpa [e.apply_symm_apply] using hedge.2.2)⟩
      · intro edge₁ _ edge₂ _ h
        exact Sym2.map.injective e.symm.injective h
      · intro edge hedge
        simp only [mem_filter, mem_edgeFinset] at hedge ⊢
        induction edge using Sym2.inductionOn with
        | hf x y =>
          simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hedge
          refine ⟨s(e x, e y), ⟨e.map_rel_iff.mpr (by simpa [e.symm_apply_apply] using hedge.1),
            ?_⟩, ?_⟩
          · simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
            exact ⟨by simpa [e.apply_symm_apply] using e.map_rel_iff.mpr hedge.2.1,
              by simpa [e.apply_symm_apply] using e.map_rel_iff.mpr hedge.2.2⟩
          · simp [Sym2.map_mk, e.symm_apply_apply]
    rw [hcount, hG.2 (e.symm w)]

/-- The **spectrum `spec(r)`** of `r`: the set of integers `c` for which there exists a nonempty
finite `(r, c)`-constant graph. -/
def rcSpectrum (r : ℕ) : Set ℕ :=
  {c : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n ∧ IsRCConstant G r c}

end RCConstantDefinitions

section TNeighborhoodDefinitions

variable {V K : Type*}

/-- Open `t`-neighbourhood `N_t(v) = {u ∈ V | 1 ≤ d(u, v) ≤ t}` using `SimpleGraph.edist` so
unreachable vertices (`edist = ⊤`) are excluded. -/
noncomputable def openTNeigh [Fintype V] (G : SimpleGraph V) (t : ℕ) (v : V) : Finset V :=
  (Set.toFinite {u : V | u ≠ v ∧ G.edist v u ≤ t}).toFinset

/-- Membership characterization for `openTNeigh`. -/
@[simp]
lemma mem_openTNeigh_iff [Fintype V] {G : SimpleGraph V} {t : ℕ} {v u : V} :
    u ∈ openTNeigh G t v ↔ u ≠ v ∧ G.edist v u ≤ t := by
  simp [openTNeigh]

/-- Closed `t`-neighbourhood `N_t[v] = {u ∈ V | d(u, v) ≤ t}` using `SimpleGraph.edist`. -/
noncomputable def closedTNeigh [Fintype V] (G : SimpleGraph V) (t : ℕ) (v : V) : Finset V :=
  (Set.toFinite {u : V | G.edist v u ≤ t}).toFinset

/-- Membership characterization for `closedTNeigh`. -/
@[simp]
lemma mem_closedTNeigh_iff [Fintype V] {G : SimpleGraph V} {t : ℕ} {v u : V} :
    u ∈ closedTNeigh G t v ↔ G.edist v u ≤ t := by
  simp [closedTNeigh]

/-- Number `e_{j, t}(v)` of colour-`j` edges in the open `t`-neighbourhood `N_t(v)`. -/
noncomputable def colorOpenTNeighEdges [Fintype V] {G : SimpleGraph V} (C : G.EdgeLabeling K)
    (j : K) (t : ℕ) (v : V) : ℕ :=
  {e ∈ (C.labelGraph j).edgeSet | ∀ w ∈ e, w ∈ openTNeigh G t v}.ncard

/-- `colorOpenTNeighEdges` expressed as a filtered `edgeFinset` cardinality. -/
theorem colorOpenTNeighEdges_eq_card_filter [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling K) (j : K) (t : ℕ) (v : V) [Fintype (C.labelGraph j).edgeSet]
    [DecidablePred fun e : Sym2 V ↦ ∀ w ∈ e, w ∈ openTNeigh G t v] :
    colorOpenTNeighEdges C j t v =
      #((C.labelGraph j).edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ openTNeigh G t v) := by
  rw [colorOpenTNeighEdges, ← Set.ncard_coe_finset]
  congr 1
  ext e
  simp [mem_edgeFinset]

/-- Number `e_{j, t}[v]` of colour-`j` edges in the closed `t`-neighbourhood `N_t[v]`. -/
noncomputable def colorClosedTNeighEdges [Fintype V] {G : SimpleGraph V} (C : G.EdgeLabeling K)
    (j : K) (t : ℕ) (v : V) : ℕ :=
  {e ∈ (C.labelGraph j).edgeSet | ∀ w ∈ e, w ∈ closedTNeigh G t v}.ncard

/-- `colorClosedTNeighEdges` expressed as a filtered `edgeFinset` cardinality. -/
theorem colorClosedTNeighEdges_eq_card_filter [Fintype V] {G : SimpleGraph V}
    (C : G.EdgeLabeling K) (j : K) (t : ℕ) (v : V) [Fintype (C.labelGraph j).edgeSet]
    [DecidablePred fun e : Sym2 V ↦ ∀ w ∈ e, w ∈ closedTNeigh G t v] :
    colorClosedTNeighEdges C j t v =
      #((C.labelGraph j).edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ closedTNeigh G t v) := by
  rw [colorClosedTNeighEdges, ← Set.ncard_coe_finset]
  congr 1
  ext e
  simp [mem_edgeFinset]

/-- At `t = 1`, `closedTNeigh G 1 v` coincides with `{w | w = v ∨ G.Adj v w}`. -/
theorem mem_closedTNeigh_one_iff [Fintype V] {G : SimpleGraph V} {v w : V} :
    w ∈ closedTNeigh G 1 v ↔ w = v ∨ G.Adj v w := by
  rw [mem_closedTNeigh_iff, Nat.cast_one]
  constructor
  · intro h
    by_cases hwv : w = v
    · exact Or.inl hwv
    · right
      have hne : G.edist v w ≠ ⊤ := ne_top_of_le_ne_top ENat.one_ne_top h
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
      have hlen : p.length ≤ 1 := by
        have : (p.length : ℕ∞) ≤ 1 := hp ▸ h
        exact Nat.cast_le.mp this
      cases p with
      | nil => exact (hwv rfl).elim
      | @cons _ u _ hvu q =>
        cases q with
        | nil => exact hvu
        | cons _ _ => simp at hlen
  · rintro (rfl | hadj)
    · simp
    · exact Walk.edist_le (Walk.cons hadj Walk.nil)

/-- A `([t], k)`-flip colouring requires `deg_j(v) > deg_i(v)` and `e_{j, s}[v] < e_{i, s}[v]`
for all `1 ≤ s ≤ t`, `v ∈ V`, and `i < j`. -/
def IsTFlipColoring [Fintype V] {k : ℕ} (t : ℕ) (G : SimpleGraph V)
    (C : G.EdgeLabeling (Fin k)) : Prop :=
  2 ≤ k ∧ Nonempty V ∧
    (∀ (v : V) {i j : Fin k}, i < j → colorDeg C i v < colorDeg C j v) ∧
    (∀ (s : ℕ), 1 ≤ s → s ≤ t → ∀ (v : V) {i j : Fin k}, i < j →
      colorClosedTNeighEdges C j s v < colorClosedTNeighEdges C i s v)

/-- A finite graph `G` is a **`([t], k)`-flip graph** if it admits a `([t], k)`-flip colouring. -/
def IsTFlipGraph [Fintype V] (t k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ C : G.EdgeLabeling (Fin k), IsTFlipColoring t G C

/-- Regular `([t], a)`-flip colouring of `G`. -/
def IsSeqTFlipColoring [Fintype V] {k : ℕ} (t : ℕ) (a : Fin k → ℕ) (G : SimpleGraph V)
    (C : G.EdgeLabeling (Fin k)) : Prop :=
  2 ≤ k ∧ Nonempty V ∧ StrictMono a ∧ (∀ j : Fin k, 0 < a j) ∧
    (∀ (v : V) (j : Fin k), colorDeg C j v = a j) ∧
    (∀ (s : ℕ), 1 ≤ s → s ≤ t → ∀ (v : V) {i j : Fin k}, i < j →
      colorClosedTNeighEdges C j s v < colorClosedTNeighEdges C i s v)

/-- Every `([t], a)`-flip colouring is a `([t], k)`-flip colouring. -/
theorem IsSeqTFlipColoring.isTFlipColoring [Fintype V] {k : ℕ} {t : ℕ} {a : Fin k → ℕ}
    {G : SimpleGraph V} {C : G.EdgeLabeling (Fin k)} (h : IsSeqTFlipColoring t a G C) :
    IsTFlipColoring t G C := by
  rcases h with ⟨hk, hne, hmono, _, hdeg, hclosed⟩
  refine ⟨hk, hne, fun v {i j} hij ↦ ?_, hclosed⟩
  rw [hdeg v i, hdeg v j]
  exact hmono hij

/-- A finite graph `G` is a **`([t], a)`-flip graph** if it admits a `([t], a)`-flip colouring. -/
def IsSeqTFlipGraph [Fintype V] {k : ℕ} (t : ℕ) (a : Fin k → ℕ) (G : SimpleGraph V) : Prop :=
  ∃ C : G.EdgeLabeling (Fin k), IsSeqTFlipColoring t a G C

end TNeighborhoodDefinitions

end Papers.arxiv_2312_08777
