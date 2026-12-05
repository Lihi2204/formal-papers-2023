module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Porupsánszki, "On edge-girth-regular
   graphs: lower bounds and new families", arXiv:2305.17014, https://arxiv.org/abs/2305.17014.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.SimpleGraph.MooreBound
public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Density

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge-Girth-Regular Graphs, Moore Bounds, and DFJR Lower Bounds

This module formalizes the foundational definitions and lower bounds for edge-girth-regular graphs
($\mathrm{egr}(n, k, g, \lambda)$), bipartite edge-girth-regular graphs, extremal orders
$n(k, g, \lambda)$ and $n_2(k, g, \lambda)$, the Moore lower bound $n_0(k, g)$, and the
Drglin–Filipovski–Jajcay–Raiman (DFJR) lower bounds in Lean under standard Lean axioms.

## Main declarations

- **Unoriented cycle incidence counts**:
  `Papers.arxiv_2305_17014.edgeCycleCount`, `Papers.arxiv_2305_17014.vertexCycleCount`,
  together with isomorphism invariance (`Iso.edgeCycleCount_map`, `Iso.vertexCycleCount_apply`).
- **Edge-girth-regular graphs and extremal orders**:
  `Papers.arxiv_2305_17014.IsEGR`, `Papers.arxiv_2305_17014.IsBipartiteEGR`,
  `Papers.arxiv_2305_17014.ExistsEGR`, `Papers.arxiv_2305_17014.ExistsBipartiteEGR`,
  `Papers.arxiv_2305_17014.IsExtremalEGR`, `Papers.arxiv_2305_17014.IsExtremalBipartiteEGR`,
  `Papers.arxiv_2305_17014.extremalOrder`, `Papers.arxiv_2305_17014.extremalBipartiteOrder`,
  and structural double-counting identities (`IsEGR.two_mul_vertexCycleCount_girth`,
  `IsEGR.girth_mul_cycleCount_girth`, `IsBipartiteEGR.even_girth`, `IsBipartiteEGR.even_order`).
- **Moore bound**:
  `Papers.arxiv_2305_17014.mooreOrderBound`, `Papers.arxiv_2305_17014.mooreOrderBound_odd_real`,
  `Papers.arxiv_2305_17014.mooreOrderBound_even_real`,
  `Papers.arxiv_2305_17014.mooreOrderBound_le_card`,
  `Papers.arxiv_2305_17014.mooreOrderBound_real_le_card`.
- **Distance-sphere foundations**:
  `Papers.arxiv_2305_17014.distSphere`, `Papers.arxiv_2305_17014.IsEGR.card_distSphere_half`,
  `Papers.arxiv_2305_17014.IsEGR.sum_card_distSphere_le_half` (with the DFJR lower bounds and
  non-degenerate benchmark witness formalized in `Papers.arxiv-2305.17014.LowerBounds`).

## Source correspondence

Corresponds to `main.tex` (`\label{one}`, lines 37–54):
- Definition 1.1 (lines 40–43): `edgeCycleCount`, `vertexCycleCount`, `IsEGR`, `IsBipartiteEGR`,
  `ExistsEGR`, `ExistsBipartiteEGR`, `IsExtremalEGR`, `IsExtremalBipartiteEGR`, `extremalOrder`,
  `extremalBipartiteOrder`.
- Theorem 1.2 (Moore bound, lines 45–52): `mooreOrderBound`, `mooreOrderBound_odd_real`,
  `mooreOrderBound_even_real`, `mooreOrderBound_le_card`, `mooreOrderBound_real_le_card`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset
open SimpleGraph

namespace Papers.arxiv_2305_17014

/-! ### 1. Unoriented Cycle Incidence Counts -/

section CycleIncidence

/-- Number of unoriented simple cycles of length $g$ in $G$ containing the unordered vertex pair
$e \in \mathrm{Sym2}(V)$. -/
noncomputable def edgeCycleCount {V : Type*} (G : SimpleGraph V) [Fintype V]
    (g : ℕ) (e : Sym2 V) : ℕ :=
  (@Finset.filter _ (fun γ ↦ e ∈ γ.edges) (Classical.decPred _) (G.cyclesOfLength g)).card

/-- Definitional unfolding of `edgeCycleCount`. -/
lemma edgeCycleCount_def {V : Type*} (G : SimpleGraph V) [Fintype V] (g : ℕ) (e : Sym2 V) :
    edgeCycleCount G g e =
      (@Finset.filter _ (fun γ ↦ e ∈ γ.edges) (Classical.decPred _) (G.cyclesOfLength g)).card :=
  rfl

/-- Decidable filter characterization of `edgeCycleCount`. -/
@[simp, grind =]
lemma edgeCycleCount_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (g : ℕ) (e : Sym2 V) :
    edgeCycleCount G g e = ((G.cyclesOfLength g).filter fun γ ↦ e ∈ γ.edges).card := by
  rw [edgeCycleCount_def]
  congr 2

/-- For $e \notin G.\mathrm{edgeSet}$, no simple cycle of $G$ contains $e$. -/
lemma edgeCycleCount_eq_zero_of_notMem_edgeSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {g : ℕ} {e : Sym2 V} (he : e ∉ G.edgeSet) :
    edgeCycleCount G g e = 0 := by
  classical
  rw [edgeCycleCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro γ _ hmem
  exact he (γ.edges_subset_edgeSet hmem)

private lemma isSimpleCycleEdgeSet_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e_iso : G ≃g H) {s : Finset (Sym2 V)} (hs : G.IsSimpleCycleEdgeSet s) :
    H.IsSimpleCycleEdgeSet (s.map ⟨Sym2.map e_iso, Sym2.map.injective e_iso.injective⟩) := by
  obtain ⟨u, c, hc, hmem⟩ := hs
  refine ⟨e_iso u, c.map e_iso.toHom, hc.map e_iso.injective, fun x ↦ ?_⟩
  rw [Finset.mem_map, Function.Embedding.coeFn_mk, Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨y, hy, hx⟩ ↦ ⟨y, (hmem y).mp hy, hx⟩, fun ⟨y, hy, hx⟩ ↦ ⟨y, (hmem y).mpr hy, hx⟩⟩

/-- Graph isomorphisms preserve `edgeCycleCount`. -/
theorem Iso.edgeCycleCount_map {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e_iso : G ≃g H) (g : ℕ) (e : Sym2 V) :
    edgeCycleCount H g (e.map e_iso) = edgeCycleCount G g e := by
  classical
  rw [edgeCycleCount_eq_card_filter, edgeCycleCount_eq_card_filter]
  let f : Sym2 V ↪ Sym2 W := ⟨Sym2.map e_iso, Sym2.map.injective e_iso.injective⟩
  let f_inv : Sym2 W ↪ Sym2 V := ⟨Sym2.map e_iso.symm, Sym2.map.injective e_iso.symm.injective⟩
  have hinv : ∀ s : Finset (Sym2 V), (s.map f).map f_inv = s := fun s ↦ by
    ext x
    simp only [Finset.mem_map, f, f_inv, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa [Sym2.map_map] using hz
    · intro hx
      exact ⟨Sym2.map e_iso x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩
  let mapCycle : SimpleCycle G → SimpleCycle H :=
    fun γ ↦ ⟨γ.edges.map f, isSimpleCycleEdgeSet_map_iso e_iso γ.isSimpleCycleEdgeSet⟩
  symm
  refine Finset.card_bij (fun γ _ ↦ mapCycle γ) ?_ ?_ ?_
  · intro γ hγ
    simp only [Finset.mem_filter, mem_cyclesOfLength] at hγ ⊢
    refine ⟨?_, ?_⟩
    · rw [SimpleCycle.length_mk, Finset.card_map, ← SimpleCycle.length_def, hγ.1]
    · rw [SimpleCycle.edges_mk]
      exact Finset.mem_map.mpr ⟨e, hγ.2, rfl⟩
  · intro γ₁ _ γ₂ _ heq
    apply SimpleCycle.ext
    have hmap : (γ₁.edges.map f).map f_inv = (γ₂.edges.map f).map f_inv :=
      congrArg (Finset.map f_inv) (congrArg SimpleCycle.edges heq)
    simpa [hinv] using hmap
  · intro γ' hγ'
    simp only [Finset.mem_filter, mem_cyclesOfLength] at hγ'
    let γ : SimpleCycle G :=
      ⟨γ'.edges.map f_inv, isSimpleCycleEdgeSet_map_iso e_iso.symm γ'.isSimpleCycleEdgeSet⟩
    refine ⟨γ, ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_cyclesOfLength]
      refine ⟨?_, ?_⟩
      · rw [SimpleCycle.length_mk, Finset.card_map, ← SimpleCycle.length_def, hγ'.1]
      · rw [SimpleCycle.edges_mk, Finset.mem_map]
        exact ⟨e.map e_iso, hγ'.2, by simp [f_inv, Sym2.map_map]⟩
    · apply SimpleCycle.ext
      ext x
      simp only [mapCycle, γ, SimpleCycle.edges_mk, Finset.mem_map, f, f_inv,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        simpa [Sym2.map_map] using hz
      · intro hx
        exact ⟨Sym2.map e_iso.symm x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩

/-- Number of unoriented simple cycles of length $g$ in $G$ passing through the vertex $v$. -/
noncomputable def vertexCycleCount {V : Type*} (G : SimpleGraph V) [Fintype V]
    (g : ℕ) (v : V) : ℕ :=
  (@Finset.filter _ (fun γ ↦ ∃ e ∈ γ.edges, v ∈ e) (Classical.decPred _)
    (G.cyclesOfLength g)).card

/-- Definitional unfolding of `vertexCycleCount`. -/
lemma vertexCycleCount_def {V : Type*} (G : SimpleGraph V) [Fintype V] (g : ℕ) (v : V) :
    vertexCycleCount G g v =
      (@Finset.filter _ (fun γ ↦ ∃ e ∈ γ.edges, v ∈ e) (Classical.decPred _)
        (G.cyclesOfLength g)).card :=
  rfl

/-- Decidable filter characterization of `vertexCycleCount`. -/
@[simp, grind =]
lemma vertexCycleCount_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (g : ℕ) (v : V) :
    vertexCycleCount G g v =
      ((G.cyclesOfLength g).filter fun γ ↦ ∃ e ∈ γ.edges, v ∈ e).card := by
  rw [vertexCycleCount_def]
  congr 2

/-- Graph isomorphisms preserve `vertexCycleCount`. -/
theorem Iso.vertexCycleCount_apply {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e_iso : G ≃g H) (g : ℕ) (v : V) :
    vertexCycleCount H g (e_iso v) = vertexCycleCount G g v := by
  classical
  rw [vertexCycleCount_eq_card_filter, vertexCycleCount_eq_card_filter]
  let f : Sym2 V ↪ Sym2 W := ⟨Sym2.map e_iso, Sym2.map.injective e_iso.injective⟩
  let f_inv : Sym2 W ↪ Sym2 V := ⟨Sym2.map e_iso.symm, Sym2.map.injective e_iso.symm.injective⟩
  have hinv : ∀ s : Finset (Sym2 V), (s.map f).map f_inv = s := fun s ↦ by
    ext x
    simp only [Finset.mem_map, f, f_inv, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa [Sym2.map_map] using hz
    · intro hx
      exact ⟨Sym2.map e_iso x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩
  let mapCycle : SimpleCycle G → SimpleCycle H :=
    fun γ ↦ ⟨γ.edges.map f, isSimpleCycleEdgeSet_map_iso e_iso γ.isSimpleCycleEdgeSet⟩
  symm
  refine Finset.card_bij (fun γ _ ↦ mapCycle γ) ?_ ?_ ?_
  · intro γ hγ
    simp only [Finset.mem_filter, mem_cyclesOfLength] at hγ ⊢
    rcases hγ with ⟨hlen, e, he, hve⟩
    refine ⟨?_, e.map e_iso, ?_, Sym2.mem_map.mpr ⟨v, hve, rfl⟩⟩
    · rw [SimpleCycle.length_mk, Finset.card_map, ← SimpleCycle.length_def, hlen]
    · rw [SimpleCycle.edges_mk, Finset.mem_map]
      exact ⟨e, he, rfl⟩
  · intro γ₁ _ γ₂ _ heq
    apply SimpleCycle.ext
    have hmap : (γ₁.edges.map f).map f_inv = (γ₂.edges.map f).map f_inv :=
      congrArg (Finset.map f_inv) (congrArg SimpleCycle.edges heq)
    simpa [hinv] using hmap
  · intro γ' hγ'
    simp only [Finset.mem_filter, mem_cyclesOfLength] at hγ'
    rcases hγ' with ⟨hlen', e', he', hve'⟩
    let γ : SimpleCycle G :=
      ⟨γ'.edges.map f_inv, isSimpleCycleEdgeSet_map_iso e_iso.symm γ'.isSimpleCycleEdgeSet⟩
    refine ⟨γ, ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_cyclesOfLength]
      refine ⟨?_, e'.map e_iso.symm, Finset.mem_map.mpr ⟨e', he', rfl⟩, ?_⟩
      · rw [SimpleCycle.length_mk, Finset.card_map, ← SimpleCycle.length_def, hlen']
      · have hm : e_iso.symm (e_iso v) ∈ e'.map e_iso.symm :=
          Sym2.mem_map.mpr ⟨e_iso v, hve', rfl⟩
        simpa using hm
    · apply SimpleCycle.ext
      ext x
      simp only [mapCycle, γ, SimpleCycle.edges_mk, Finset.mem_map, f, f_inv,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        simpa [Sym2.map_map] using hz
      · intro hx
        exact ⟨Sym2.map e_iso.symm x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩

end CycleIncidence

/-! ### 2. Edge-Girth-Regular Graphs and Extremal Orders -/

section EGRDefinitions

/-- Predicate asserting that a finite simple graph $G$ is an edge-girth-regular graph
$\mathrm{egr}(n, k, g, \lambda)$: $G$ has order $n$, is $k$-regular, is not acyclic, has girth $g$,
and every edge of $G$ lies in exactly $\lambda$ distinct unoriented $g$-cycles. -/
def IsEGR {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k g lam : ℕ) : Prop :=
  Fintype.card V = n ∧ G.IsRegularOfDegree k ∧ ¬ G.IsAcyclic ∧ G.girth = g ∧
    ∀ e ∈ G.edgeSet, edgeCycleCount G g e = lam

lemma IsEGR_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k g lam : ℕ) :
    IsEGR G n k g lam =
      (Fintype.card V = n ∧ G.IsRegularOfDegree k ∧ ¬ G.IsAcyclic ∧ G.girth = g ∧
        ∀ e ∈ G.edgeSet, edgeCycleCount G g e = lam) :=
  rfl

@[simp, grind =]
lemma isEGR_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k g lam : ℕ) :
    IsEGR G n k g lam ↔
      Fintype.card V = n ∧ G.IsRegularOfDegree k ∧ ¬ G.IsAcyclic ∧ G.girth = g ∧
        ∀ e ∈ G.edgeSet, edgeCycleCount G g e = lam :=
  Iff.rfl

/-- Predicate asserting that $G$ is a bipartite edge-girth-regular graph
$\mathrm{egr}(n, k, g, \lambda)$. -/
def IsBipartiteEGR {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k g lam : ℕ) : Prop :=
  G.IsBipartite ∧ IsEGR G n k g lam

lemma IsBipartiteEGR_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k g lam : ℕ) :
    IsBipartiteEGR G n k g lam = (G.IsBipartite ∧ IsEGR G n k g lam) :=
  rfl

@[simp, grind =]
lemma isBipartiteEGR_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k g lam : ℕ) :
    IsBipartiteEGR G n k g lam ↔ G.IsBipartite ∧ IsEGR G n k g lam :=
  Iff.rfl

/-- Existence of an edge-girth-regular graph $\mathrm{egr}(n, k, g, \lambda)$ on `Fin n`. -/
def ExistsEGR (n k g lam : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), IsEGR G n k g lam

lemma ExistsEGR_def (n k g lam : ℕ) :
    ExistsEGR n k g lam =
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), IsEGR G n k g lam :=
  rfl

@[simp, grind =]
lemma existsEGR_iff (n k g lam : ℕ) :
    ExistsEGR n k g lam ↔
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), IsEGR G n k g lam :=
  Iff.rfl

/-- Existence of a bipartite edge-girth-regular graph $\mathrm{egr}(n, k, g, \lambda)$ on
`Fin n`. -/
def ExistsBipartiteEGR (n k g lam : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), IsBipartiteEGR G n k g lam

lemma ExistsBipartiteEGR_def (n k g lam : ℕ) :
    ExistsBipartiteEGR n k g lam =
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), IsBipartiteEGR G n k g lam :=
  rfl

@[simp, grind =]
lemma existsBipartiteEGR_iff (n k g lam : ℕ) :
    ExistsBipartiteEGR n k g lam ↔
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), IsBipartiteEGR G n k g lam :=
  Iff.rfl

/-- Predicate asserting that $G$ is an extremal $\mathrm{egr}(n, k, g, \lambda)$ graph, having
minimum order $n$ among all $\mathrm{egr}(m, k, g, \lambda)$ graphs. -/
def IsExtremalEGR {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k g lam : ℕ) : Prop :=
  IsEGR G n k g lam ∧ ∀ ⦃m : ℕ⦄, ExistsEGR m k g lam → n ≤ m

lemma IsExtremalEGR_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k g lam : ℕ) :
    IsExtremalEGR G n k g lam =
      (IsEGR G n k g lam ∧ ∀ ⦃m : ℕ⦄, ExistsEGR m k g lam → n ≤ m) :=
  rfl

@[simp, grind =]
lemma isExtremalEGR_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k g lam : ℕ) :
    IsExtremalEGR G n k g lam ↔ IsEGR G n k g lam ∧ ∀ ⦃m : ℕ⦄, ExistsEGR m k g lam → n ≤ m :=
  Iff.rfl

/-- Predicate asserting that $G$ is an extremal bipartite $\mathrm{egr}(n, k, g, \lambda)$ graph,
having minimum order $n$ among all bipartite $\mathrm{egr}(m, k, g, \lambda)$ graphs. -/
def IsExtremalBipartiteEGR {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k g lam : ℕ) : Prop :=
  IsBipartiteEGR G n k g lam ∧ ∀ ⦃m : ℕ⦄, ExistsBipartiteEGR m k g lam → n ≤ m

lemma IsExtremalBipartiteEGR_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k g lam : ℕ) :
    IsExtremalBipartiteEGR G n k g lam =
      (IsBipartiteEGR G n k g lam ∧ ∀ ⦃m : ℕ⦄, ExistsBipartiteEGR m k g lam → n ≤ m) :=
  rfl

@[simp, grind =]
lemma isExtremalBipartiteEGR_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k g lam : ℕ) :
    IsExtremalBipartiteEGR G n k g lam ↔
      IsBipartiteEGR G n k g lam ∧ ∀ ⦃m : ℕ⦄, ExistsBipartiteEGR m k g lam → n ≤ m :=
  Iff.rfl

/-- Extremal order $n(k, g, \lambda)$, the smallest order of any $\mathrm{egr}(n, k, g, \lambda)$
graph. -/
noncomputable def extremalOrder (k g lam : ℕ) : ℕ :=
  sInf {n : ℕ | ExistsEGR n k g lam}

lemma extremalOrder_def (k g lam : ℕ) :
    extremalOrder k g lam = sInf {n : ℕ | ExistsEGR n k g lam} :=
  rfl

/-- Extremal bipartite order $n_2(k, g, \lambda)$, the smallest order of any bipartite
$\mathrm{egr}(n, k, g, \lambda)$ graph. -/
noncomputable def extremalBipartiteOrder (k g lam : ℕ) : ℕ :=
  sInf {n : ℕ | ExistsBipartiteEGR n k g lam}

lemma extremalBipartiteOrder_def (k g lam : ℕ) :
    extremalBipartiteOrder k g lam = sInf {n : ℕ | ExistsBipartiteEGR n k g lam} :=
  rfl

/-- Transfer of `IsEGR` along a graph isomorphism. -/
theorem IsEGR.iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {n k g lam : ℕ}
    (h : IsEGR G n k g lam) (e_iso : G ≃g H) :
    IsEGR H n k g lam := by
  rcases h with ⟨hn, hreg, hacyc, hg, hlam⟩
  refine ⟨(Fintype.card_congr e_iso.toEquiv.symm).trans hn, ?_, ?_, ?_, ?_⟩
  · intro w
    have hdeg := e_iso.degree_eq (e_iso.symm w)
    rw [e_iso.apply_symm_apply] at hdeg
    exact hdeg.trans (hreg (e_iso.symm w))
  · intro hH
    apply hacyc
    intro u c hc
    exact hH (c.map e_iso.toHom) (hc.map e_iso.injective)
  · exact e_iso.girth_eq.symm.trans hg
  · intro e' he'
    have he_mem : e'.map e_iso.symm ∈ G.edgeSet := by
      induction e' using Sym2.ind with | _ a b =>
      rw [mem_edgeSet] at he'
      simpa [mem_edgeSet] using e_iso.symm.map_adj_iff.mpr he'
    have hmap : (e'.map e_iso.symm).map e_iso = e' := by simp [Sym2.map_map]
    rw [← hmap, Iso.edgeCycleCount_map e_iso g (e'.map e_iso.symm)]
    exact hlam _ he_mem

/-- Transfer of `IsBipartiteEGR` along a graph isomorphism. -/
theorem IsBipartiteEGR.iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] {n k g lam : ℕ}
    (h : IsBipartiteEGR G n k g lam) (e_iso : G ≃g H) :
    IsBipartiteEGR H n k g lam := by
  refine ⟨?_, h.2.iso e_iso⟩
  obtain ⟨c⟩ := h.1
  exact ⟨Coloring.mk (fun w ↦ c (e_iso.symm w)) fun {x y} hxy ↦
    c.valid (e_iso.symm.map_adj_iff.mpr hxy)⟩

/-- Every `IsEGR` witness on an arbitrary finite type `V` yields `ExistsEGR n k g lam` on
`Fin n`. -/
theorem IsEGR.existsEGR {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k g lam : ℕ} (h : IsEGR G n k g lam) :
    ExistsEGR n k g lam := by
  classical
  let eqv : V ≃ Fin n := Fintype.equivOfCardEq (h.1.trans (Fintype.card_fin n).symm)
  let H : SimpleGraph (Fin n) := SimpleGraph.comap eqv.symm G
  let e_iso : G ≃g H :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro a b
        simp [H] }
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  exact ⟨H, inferInstance, h.iso e_iso⟩

/-- Every `IsBipartiteEGR` witness on an arbitrary finite type `V` yields
`ExistsBipartiteEGR n k g lam` on `Fin n`. -/
theorem IsBipartiteEGR.existsBipartiteEGR {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsBipartiteEGR G n k g lam) :
    ExistsBipartiteEGR n k g lam := by
  classical
  let eqv : V ≃ Fin n := Fintype.equivOfCardEq (h.2.1.trans (Fintype.card_fin n).symm)
  let H : SimpleGraph (Fin n) := SimpleGraph.comap eqv.symm G
  let e_iso : G ≃g H :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro a b
        simp [H] }
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  exact ⟨H, inferInstance, h.iso e_iso⟩

lemma ExistsBipartiteEGR.existsEGR {n k g lam : ℕ} (h : ExistsBipartiteEGR n k g lam) :
    ExistsEGR n k g lam := by
  rcases h with ⟨G, d, hG⟩
  exact ⟨G, d, hG.2⟩

/-- Universe-polymorphic extremality: an extremal $\mathrm{egr}(n, k, g, \lambda)$ graph has order
at most the order of any $\mathrm{egr}(m, k, g, \lambda)$ graph on any finite vertex type. -/
theorem IsExtremalEGR.le_card_of_isEGR {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {n m k g lam : ℕ} (hG : IsExtremalEGR G n k g lam) (hH : IsEGR H m k g lam) :
    n ≤ Fintype.card W := by
  rw [hH.1]
  exact hG.2 hH.existsEGR

/-- Universe-polymorphic bipartite extremality. -/
theorem IsExtremalBipartiteEGR.le_card_of_isBipartiteEGR {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {n m k g lam : ℕ} (hG : IsExtremalBipartiteEGR G n k g lam)
    (hH : IsBipartiteEGR H m k g lam) :
    n ≤ Fintype.card W := by
  rw [hH.2.1]
  exact hG.2 hH.existsBipartiteEGR

/-- Criterion for `IsExtremalEGR` from an order lower bound holding for all $\mathrm{egr}$ graphs
with parameters $(k, g, \lambda)$. -/
theorem IsExtremalEGR.of_le_of_isEGR {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (hG : IsEGR G n k g lam)
    (hle : ∀ ⦃m : ℕ⦄, ExistsEGR m k g lam → n ≤ m) :
    IsExtremalEGR G n k g lam :=
  ⟨hG, hle⟩

/-- Criterion for `IsExtremalBipartiteEGR` from an order lower bound holding for all bipartite
$\mathrm{egr}$ graphs with parameters $(k, g, \lambda)$. -/
theorem IsExtremalBipartiteEGR.of_le_of_isBipartiteEGR {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (hG : IsBipartiteEGR G n k g lam)
    (hle : ∀ ⦃m : ℕ⦄, ExistsBipartiteEGR m k g lam → n ≤ m) :
    IsExtremalBipartiteEGR G n k g lam :=
  ⟨hG, hle⟩

lemma extremalOrder_le_of_existsEGR {n k g lam : ℕ} (h : ExistsEGR n k g lam) :
    extremalOrder k g lam ≤ n :=
  Nat.sInf_le h

lemma extremalBipartiteOrder_le_of_existsBipartiteEGR {n k g lam : ℕ}
    (h : ExistsBipartiteEGR n k g lam) :
    extremalBipartiteOrder k g lam ≤ n :=
  Nat.sInf_le h

lemma IsEGR.extremalOrder_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k g lam : ℕ} (h : IsEGR G n k g lam) :
    extremalOrder k g lam ≤ n :=
  extremalOrder_le_of_existsEGR h.existsEGR

lemma IsBipartiteEGR.extremalBipartiteOrder_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsBipartiteEGR G n k g lam) :
    extremalBipartiteOrder k g lam ≤ n :=
  extremalBipartiteOrder_le_of_existsBipartiteEGR h.existsBipartiteEGR

/-- If an $\mathrm{egr}$ graph with parameters $(k, g, \lambda)$ exists, then
`ExistsEGR (extremalOrder k g lam) k g lam` holds. -/
lemma existsEGR_extremalOrder {k g lam : ℕ} (h : ∃ n, ExistsEGR n k g lam) :
    ExistsEGR (extremalOrder k g lam) k g lam :=
  Nat.sInf_mem (show Set.Nonempty {n : ℕ | ExistsEGR n k g lam} from h)

/-- If a bipartite $\mathrm{egr}$ graph with parameters $(k, g, \lambda)$ exists, then
`ExistsBipartiteEGR (extremalBipartiteOrder k g lam) k g lam` holds. -/
lemma existsBipartiteEGR_extremalBipartiteOrder {k g lam : ℕ}
    (h : ∃ n, ExistsBipartiteEGR n k g lam) :
    ExistsBipartiteEGR (extremalBipartiteOrder k g lam) k g lam :=
  Nat.sInf_mem (show Set.Nonempty {n : ℕ | ExistsBipartiteEGR n k g lam} from h)

/-- The order of an extremal $\mathrm{egr}(n, k, g, \lambda)$ graph equals
`extremalOrder k g lam`. -/
theorem IsExtremalEGR.extremalOrder_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsExtremalEGR G n k g lam) :
    extremalOrder k g lam = n :=
  le_antisymm h.1.extremalOrder_le (le_csInf ⟨n, h.1.existsEGR⟩ fun _ hm ↦ h.2 hm)

/-- The order of an extremal bipartite $\mathrm{egr}(n, k, g, \lambda)$ graph equals
`extremalBipartiteOrder k g lam`. -/
theorem IsExtremalBipartiteEGR.extremalBipartiteOrder_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k g lam : ℕ}
    (h : IsExtremalBipartiteEGR G n k g lam) :
    extremalBipartiteOrder k g lam = n :=
  le_antisymm h.1.extremalBipartiteOrder_le
    (le_csInf ⟨n, h.1.existsBipartiteEGR⟩ fun _ hm ↦ h.2 hm)

end EGRDefinitions

/-! ### 3. Structural and Double-Counting Properties of `IsEGR` and `IsBipartiteEGR` -/

section EGRProperties

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k g lam : ℕ}

/-- Every $\mathrm{egr}(n, k, g, \lambda)$ graph has girth $g \ge 3$. -/
theorem IsEGR.three_le_girth (h : IsEGR G n k g lam) : 3 ≤ g :=
  h.2.2.2.1 ▸ SimpleGraph.three_le_girth h.2.2.1

/-- For an $\mathrm{egr}(n, k, g, \lambda)$ graph, the extended girth equals `(g : ℕ∞)`. -/
theorem IsEGR.egirth_eq (h : IsEGR G n k g lam) : G.egirth = g := by
  have hne : G.egirth ≠ ⊤ := egirth_eq_top.not.mpr h.2.2.1
  rw [← h.2.2.2.1, girth]
  exact (ENat.natCast_toNat hne).symm

/-- Every $\mathrm{egr}(n, k, g, \lambda)$ graph has vertex type `Nonempty V`. -/
theorem IsEGR.nonempty_vertex (h : IsEGR G n k g lam) : Nonempty V := by
  obtain ⟨u, _, _, _⟩ := exists_girth_eq_length.mpr h.2.2.1
  exact ⟨u⟩

/-- Every $\mathrm{egr}(n, k, g, \lambda)$ graph has degree $k \ge 2$. -/
theorem IsEGR.two_le_degree (h : IsEGR G n k g lam) : 2 ≤ k := by
  classical
  obtain ⟨u, c, hc, _⟩ := exists_girth_eq_length.mpr h.2.2.1
  have hdeg : G.degree u = k := h.2.1 u
  rw [← hdeg, ← card_neighborFinset_eq_degree]
  have hv₁ : c.snd ∈ G.neighborFinset u :=
    (mem_neighborFinset G u c.snd).mpr (c.adj_snd hc.not_nil)
  have hv₂ : c.penultimate ∈ G.neighborFinset u :=
    (mem_neighborFinset G u c.penultimate).mpr (c.adj_penultimate hc.not_nil).symm
  have hsub : ({c.snd, c.penultimate} : Finset V) ⊆ G.neighborFinset u := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hv₁
    · exact Finset.mem_singleton.mp hx' ▸ hv₂
  calc 2 = ({c.snd, c.penultimate} : Finset V).card :=
          (Finset.card_pair hc.snd_ne_penultimate).symm
    _ ≤ (G.neighborFinset u).card := Finset.card_le_card hsub

/-- Every $\mathrm{egr}(n, k, g, \lambda)$ graph satisfies $g \le n$. -/
theorem IsEGR.girth_le_order (h : IsEGR G n k g lam) : g ≤ n := by
  obtain ⟨u, c, hc, hlen⟩ := exists_girth_eq_length.mpr h.2.2.1
  have hle := (SimpleCycle.ofWalk c hc).length_le_card
  rw [SimpleCycle.length_ofWalk, ← hlen, h.2.2.2.1, h.1] at hle
  exact hle

/-- Every $\mathrm{egr}(n, k, g, \lambda)$ graph has $\lambda \ge 1$. -/
theorem IsEGR.one_le_lam (h : IsEGR G n k g lam) : 1 ≤ lam := by
  classical
  obtain ⟨u, c, hc, hlen⟩ := exists_girth_eq_length.mpr h.2.2.1
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ w _ hadj q =>
    have he_mem : s(u, w) ∈ G.edgeSet := by simpa [mem_edgeSet] using hadj
    rw [← h.2.2.2.2 s(u, w) he_mem, edgeCycleCount_eq_card_filter, Nat.one_le_iff_ne_zero,
      ← Nat.pos_iff_ne_zero, Finset.card_pos]
    refine ⟨SimpleCycle.ofWalk (Walk.cons hadj q) hc, ?_⟩
    rw [Finset.mem_filter, mem_cyclesOfLength, SimpleCycle.length_ofWalk,
      SimpleCycle.mem_edges_ofWalk_iff]
    exact ⟨hlen.symm.trans h.2.2.2.1, by simp⟩

/-- Handshaking identity $2 |E(G)| = n k$ for an $\mathrm{egr}(n, k, g, \lambda)$ graph. -/
theorem IsEGR.two_mul_card_edgeFinset (h : IsEGR G n k g lam) :
    2 * G.edgeFinset.card = n * k := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc ∑ v : V, G.degree v = ∑ _v : V, k := Finset.sum_congr rfl fun v _ ↦ h.2.1 v
    _ = n * k := by rw [Finset.sum_const, Finset.card_univ, h.1, smul_eq_mul]

/-- Double-counting girth cycles at a vertex: in an $\mathrm{egr}(n, k, g, \lambda)$ graph, every
vertex $v$ lies on exactly $k \lambda / 2$ unoriented $g$-cycles, expressed multiplication-free as
$2 \cdot \mathrm{vertexCycleCount}(G, g, v) = k \lambda$. -/
theorem IsEGR.two_mul_vertexCycleCount_girth (h : IsEGR G n k g lam) (v : V) :
    2 * vertexCycleCount G g v = k * lam := by
  classical
  let Ev : Finset (Sym2 V) := (G.neighborFinset v).map
    ⟨fun w ↦ s(v, w), fun w₁ w₂ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1⟩
  have hEv_card : Ev.card = k := by
    rw [Finset.card_map, card_neighborFinset_eq_degree, h.2.1 v]
  have hEv_mem : ∀ e : Sym2 V, e ∈ Ev ↔ e ∈ G.edgeFinset ∧ v ∈ e := by
    intro e
    simp only [Ev, Finset.mem_map, mem_neighborFinset, mem_edgeFinset]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hadj, rfl⟩
      exact ⟨(G.mem_edgeSet).mpr hadj, Sym2.mem_mk_left v w⟩
    · rintro ⟨hed, hve⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
      exact ⟨w, (G.mem_edgeSet).mp hed, rfl⟩
  let Cv : Finset (SimpleCycle G) := (G.cyclesOfLength g).filter fun γ ↦ ∃ e ∈ γ.edges, v ∈ e
  have hCv_card : Cv.card = vertexCycleCount G g v := (vertexCycleCount_eq_card_filter G g v).symm
  have hsum_left :
      ∑ γ ∈ Cv, (Ev.filter fun e ↦ e ∈ γ.edges).card = 2 * vertexCycleCount G g v := by
    have hfib : ∀ γ ∈ Cv, (Ev.filter fun e ↦ e ∈ γ.edges).card = 2 := by
      intro γ hγ
      have hv : ∃ e ∈ γ.edges, v ∈ e := (Finset.mem_filter.mp hγ).2
      have heq_set : (Ev.filter fun e ↦ e ∈ γ.edges) = (γ.edges.filter fun e ↦ v ∈ e) := by
        ext e
        simp only [Finset.mem_filter, hEv_mem, mem_edgeFinset]
        exact ⟨fun ⟨⟨_, hve⟩, heγ⟩ ↦ ⟨heγ, hve⟩,
          fun ⟨heγ, hve⟩ ↦ ⟨⟨γ.edges_subset_edgeSet heγ, hve⟩, heγ⟩⟩
      rw [heq_set]
      exact γ.card_edges_incident_of_mem hv
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, hCv_card, smul_eq_mul, mul_comm]
  have hsum_right :
      ∑ e ∈ Ev, (Cv.filter fun γ ↦ e ∈ γ.edges).card = k * lam := by
    have hfib : ∀ e ∈ Ev, (Cv.filter fun γ ↦ e ∈ γ.edges).card = lam := by
      intro e he
      obtain ⟨hed, hve⟩ := (hEv_mem e).mp he
      have heq_set : (Cv.filter fun γ ↦ e ∈ γ.edges) =
          ((G.cyclesOfLength g).filter fun γ ↦ e ∈ γ.edges) := by
        ext γ
        simp only [Cv, Finset.mem_filter]
        exact ⟨fun ⟨⟨hg, _⟩, heγ⟩ ↦ ⟨hg, heγ⟩, fun ⟨hg, heγ⟩ ↦ ⟨⟨hg, e, heγ, hve⟩, heγ⟩⟩
      rw [heq_set, ← edgeCycleCount_eq_card_filter]
      exact h.2.2.2.2 e (mem_edgeFinset.mp hed)
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, hEv_card, smul_eq_mul]
  have hswap :
      ∑ γ ∈ Cv, (Ev.filter fun e ↦ e ∈ γ.edges).card =
        ∑ e ∈ Ev, (Cv.filter fun γ ↦ e ∈ γ.edges).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  exact hsum_left.symm.trans (hswap.trans hsum_right)

/-- Edge-cycle double counting: in an $\mathrm{egr}(n, k, g, \lambda)$ graph,
$g \cdot \mathrm{cycleCount}(G, g) = |E(G)| \cdot \lambda$. -/
theorem IsEGR.girth_mul_cycleCount_girth (h : IsEGR G n k g lam) :
    g * G.cycleCount g = G.edgeFinset.card * lam := by
  classical
  have hleft :
      ∑ γ ∈ G.cyclesOfLength g, (G.edgeFinset.filter fun e ↦ e ∈ γ.edges).card =
        g * G.cycleCount g := by
    have hfib : ∀ γ ∈ G.cyclesOfLength g,
        (G.edgeFinset.filter fun e ↦ e ∈ γ.edges).card = g := by
      intro γ hγ
      have heq_set : (G.edgeFinset.filter fun e ↦ e ∈ γ.edges) = γ.edges := by
        ext e
        simp only [Finset.mem_filter, mem_edgeFinset]
        exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨γ.edges_subset_edgeSet h1, h1⟩⟩
      rw [heq_set, ← SimpleCycle.length_def, (mem_cyclesOfLength G g γ).mp hγ]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, ← cycleCount_def, smul_eq_mul, mul_comm]
  have hright :
      ∑ e ∈ G.edgeFinset, ((G.cyclesOfLength g).filter fun γ ↦ e ∈ γ.edges).card =
        G.edgeFinset.card * lam := by
    have hfib : ∀ e ∈ G.edgeFinset,
        ((G.cyclesOfLength g).filter fun γ ↦ e ∈ γ.edges).card = lam := by
      intro e he
      rw [← edgeCycleCount_eq_card_filter]
      exact h.2.2.2.2 e (mem_edgeFinset.mp he)
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hswap :
      ∑ γ ∈ G.cyclesOfLength g, (G.edgeFinset.filter fun e ↦ e ∈ γ.edges).card =
        ∑ e ∈ G.edgeFinset, ((G.cyclesOfLength g).filter fun γ ↦ e ∈ γ.edges).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  exact hleft.symm.trans (hswap.trans hright)

/-- Twice the girth-cycle count identity: $2 g \cdot \mathrm{cycleCount}(G, g) = n k \lambda$. -/
theorem IsEGR.two_mul_girth_mul_cycleCount_girth (h : IsEGR G n k g lam) :
    2 * g * G.cycleCount g = n * k * lam := by
  calc 2 * g * G.cycleCount g = 2 * (g * G.cycleCount g) := by ring
    _ = 2 * (G.edgeFinset.card * lam) := by rw [h.girth_mul_cycleCount_girth]
    _ = (2 * G.edgeFinset.card) * lam := by ring
    _ = n * k * lam := by rw [h.two_mul_card_edgeFinset]

/-- Every bipartite $\mathrm{egr}(n, k, g, \lambda)$ graph has even girth $g$. -/
theorem IsBipartiteEGR.even_girth (h : IsBipartiteEGR G n k g lam) : Even g := by
  obtain ⟨u, c, _, hlen⟩ := exists_girth_eq_length.mpr h.2.2.2.1
  rw [← h.2.2.2.2.1, hlen]
  exact isBipartite_iff_forall_walk_even.mp h.1 u c

/-- Every $k$-regular bipartite finite graph with $1 \le k$ has even order (its two color classes
have equal cardinality by edge double counting). -/
lemma even_card_of_isBipartite_of_isRegularOfDegree (hBip : G.IsBipartite)
    (hReg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    Even (Fintype.card V) := by
  classical
  obtain ⟨c⟩ := hBip
  let S : Finset V := Finset.univ.filter fun v ↦ c v = 0
  let T : Finset V := Finset.univ.filter fun v ↦ c v = 1
  have hdisj : Disjoint (S : Set V) (T : Set V) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    intro v hvS hvT
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hvS hvT
    exact absurd (hvS.symm.trans hvT) (by decide)
  have hunion : S ∪ T = Finset.univ := by
    ext v
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hv := (c v).2
    rcases (by omega : (c v : ℕ) = 0 ∨ (c v : ℕ) = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  have hbw : G.IsBipartiteWith (S : Set V) (T : Set V) := by
    refine ⟨hdisj, fun v w hadj ↦ ?_⟩
    have hne : c v ≠ c w := c.valid hadj
    have hv_or : v ∈ S ∨ v ∈ T := Finset.mem_union.mp (hunion ▸ Finset.mem_univ v)
    have hw_or : w ∈ S ∨ w ∈ T := Finset.mem_union.mp (hunion ▸ Finset.mem_univ w)
    simp only [Finset.mem_coe]
    rcases hv_or with hvS | hvT <;> rcases hw_or with hwS | hwT
    · exfalso
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvS hwS
      exact hne (hvS.trans hwS.symm)
    · exact Or.inl ⟨hvS, hwT⟩
    · exact Or.inr ⟨hvT, hwS⟩
    · exfalso
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hvT hwT
      exact hne (hvT.trans hwT.symm)
  have hsum_eq := isBipartiteWith_sum_degrees_eq (s := S) (t := T) hbw
  have hS_sum : ∑ v ∈ S, G.degree v = S.card * k := by
    rw [Finset.sum_congr rfl fun v _ ↦ hReg v, Finset.sum_const, smul_eq_mul]
  have hT_sum : ∑ w ∈ T, G.degree w = T.card * k := by
    rw [Finset.sum_congr rfl fun w _ ↦ hReg w, Finset.sum_const, smul_eq_mul]
  have hcard_eq : S.card = T.card :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (hS_sum.symm.trans (hsum_eq.trans hT_sum))
  have htot : Fintype.card V = S.card + T.card := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hdisj)]
  exact ⟨S.card, by rw [htot, hcard_eq]⟩

/-- Every bipartite $\mathrm{egr}(n, k, g, \lambda)$ graph has even order $n$. -/
theorem IsBipartiteEGR.even_order (h : IsBipartiteEGR G n k g lam) : Even n := by
  rw [← h.2.1]
  have hk2 := h.2.two_le_degree
  exact even_card_of_isBipartite_of_isRegularOfDegree h.1 h.2.2.1 (by omega)

end EGRProperties

/-! ### 4. Moore Bound $n_0(k, g)$ and Real Closed Forms -/

section MooreBoundSection

/-- The Moore order lower bound $n_0(k, g)$ for $k$-regular graphs of girth $g$, unifying
`SimpleGraph.mooreBoundOdd` when $g$ is odd and `SimpleGraph.mooreBoundEven` when $g$ is even. -/
def mooreOrderBound (k g : ℕ) : ℕ :=
  if Odd g then SimpleGraph.mooreBoundOdd k ((g - 1) / 2)
  else SimpleGraph.mooreBoundEven k (g / 2)

lemma mooreOrderBound_def (k g : ℕ) :
    mooreOrderBound k g =
      if Odd g then SimpleGraph.mooreBoundOdd k ((g - 1) / 2)
      else SimpleGraph.mooreBoundEven k (g / 2) :=
  rfl

lemma mooreOrderBound_of_odd {k g : ℕ} (hg : Odd g) :
    mooreOrderBound k g = SimpleGraph.mooreBoundOdd k ((g - 1) / 2) :=
  ite_eq_left_iff.mpr fun h ↦ (h hg).elim

lemma mooreOrderBound_of_even {k g : ℕ} (hg : Even g) :
    mooreOrderBound k g = SimpleGraph.mooreBoundEven k (g / 2) :=
  ite_eq_right_iff.mpr fun hodd ↦ ((Nat.not_odd_iff_even.mpr hg) hodd).elim

lemma even_mooreOrderBound_of_even {k g : ℕ} (hg : Even g) :
    Even (mooreOrderBound k g) := by
  rw [mooreOrderBound_of_even hg, mooreBoundEven_def]
  exact ⟨∑ i ∈ Finset.range (g / 2), (k - 1) ^ i, two_mul _⟩

private lemma geom_sum_nat_sub_one_real {k t : ℕ} (hk : 2 < k) :
    ((∑ i ∈ Finset.range t, (k - 1) ^ i : ℕ) : ℝ) * ((k : ℝ) - 2) =
      ((k : ℝ) - 1) ^ t - 1 := by
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  induction t with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_pow, hk1, add_mul, ih, pow_succ]
    ring

/-- Closed-form real identity for $n_0(k, g)$ when $g$ is odd ($k > 2$):
$n_0(k, g) = \frac{k (k - 1)^{(g - 1)/2} - 2}{k - 2}$. -/
theorem mooreOrderBound_odd_real {k g : ℕ} (hk : 2 < k) (hg : Odd g) :
    (mooreOrderBound k g : ℝ) = ((k : ℝ) * (k - 1 : ℝ) ^ ((g - 1) / 2) - 2) / (k - 2) := by
  rw [mooreOrderBound_of_odd hg, mooreBoundOdd_def, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
  have hk2_ne : (k : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < k := by exact_mod_cast hk
    linarith
  rw [eq_div_iff hk2_ne]
  have hgeom := geom_sum_nat_sub_one_real (t := (g - 1) / 2) hk
  calc (1 + (k : ℝ) * ↑(∑ i ∈ Finset.range ((g - 1) / 2), (k - 1) ^ i)) * ((k : ℝ) - 2)
      = ((k : ℝ) - 2) + (k : ℝ) *
          (↑(∑ i ∈ Finset.range ((g - 1) / 2), (k - 1) ^ i) * ((k : ℝ) - 2)) := by ring
    _ = ((k : ℝ) - 2) + (k : ℝ) * (((k : ℝ) - 1) ^ ((g - 1) / 2) - 1) := by rw [hgeom]
    _ = (k : ℝ) * ((k : ℝ) - 1) ^ ((g - 1) / 2) - 2 := by ring

/-- Closed-form real identity for $n_0(k, g)$ when $g$ is even ($k > 2$):
$n_0(k, g) = \frac{2 (k - 1)^{g/2} - 2}{k - 2}$. -/
theorem mooreOrderBound_even_real {k g : ℕ} (hk : 2 < k) (hg : Even g) :
    (mooreOrderBound k g : ℝ) = (2 * (k - 1 : ℝ) ^ (g / 2) - 2) / (k - 2) := by
  rw [mooreOrderBound_of_even hg, mooreBoundEven_def, Nat.cast_mul, Nat.cast_ofNat]
  have hk2_ne : (k : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < k := by exact_mod_cast hk
    linarith
  rw [eq_div_iff hk2_ne]
  have hgeom := geom_sum_nat_sub_one_real (t := g / 2) hk
  calc 2 * ↑(∑ i ∈ Finset.range (g / 2), (k - 1) ^ i) * ((k : ℝ) - 2)
      = 2 * (↑(∑ i ∈ Finset.range (g / 2), (k - 1) ^ i) * ((k : ℝ) - 2)) := by ring
    _ = 2 * (((k : ℝ) - 1) ^ (g / 2) - 1) := by rw [hgeom]
    _ = 2 * ((k : ℝ) - 1) ^ (g / 2) - 2 := by ring

/-- **Moore Bound**: for any $k$-regular finite simple graph $G$ of girth $g$ with $k > 2$ (and
not acyclic, so $g \ge 3$), the order of $G$ is at least `mooreOrderBound k g`. -/
theorem mooreOrderBound_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k g : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 2 < k) (hacyc : ¬ G.IsAcyclic)
    (hg : G.girth = g) :
    mooreOrderBound k g ≤ Fintype.card V := by
  have hne_top : G.egirth ≠ ⊤ := egirth_eq_top.not.mpr hacyc
  have heg : G.egirth = g := by
    rw [← hg, girth]
    exact (ENat.natCast_toNat hne_top).symm
  have hg3 : 3 ≤ g := hg ▸ SimpleGraph.three_le_girth hacyc
  obtain ⟨u₀, _, _, _⟩ := exists_girth_eq_length.mpr hacyc
  have _ : Nonempty V := ⟨u₀⟩
  by_cases hodd : Odd g
  · rw [mooreOrderBound_of_odd hodd]
    obtain ⟨t, rfl⟩ := hodd
    have ht : (2 * t + 1 - 1) / 2 = t := by omega
    rw [ht]
    refine mooreBoundOdd_le_card (G := G) (d := k) (t := t) (fun v ↦ (hreg v).ge) ?_
    rw [heg]
    exact_mod_cast le_rfl
  · have heven : Even g := Nat.not_odd_iff_even.mp hodd
    rw [mooreOrderBound_of_even heven]
    obtain ⟨t, ht_eq⟩ := heven
    have ht_div : g / 2 = t := by omega
    have ht1 : 1 ≤ t := by omega
    rw [ht_div]
    refine mooreBoundEven_le_card (G := G) (d := k) (t := t) (by omega) ht1
      (fun v ↦ (hreg v).ge) ?_
    rw [heg, ht_eq]
    exact_mod_cast (by omega : 2 * t ≤ t + t)

/-- Real closed-form statement of the Moore bound matching $n_0(k, g)$ in `ℝ`. -/
theorem mooreOrderBound_real_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k g : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 2 < k)
    (hacyc : ¬ G.IsAcyclic) (hg : G.girth = g) :
    (if Odd g then ((k : ℝ) * (k - 1 : ℝ) ^ ((g - 1) / 2) - 2) / (k - 2)
      else (2 * (k - 1 : ℝ) ^ (g / 2) - 2) / (k - 2)) ≤ (Fintype.card V : ℝ) := by
  have hle : (mooreOrderBound k g : ℝ) ≤ (Fintype.card V : ℝ) :=
    Nat.cast_le.mpr (mooreOrderBound_le_card hreg hk hacyc hg)
  by_cases hodd : Odd g
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hodd).elim, ← mooreOrderBound_odd_real hk hodd]
    exact hle
  · have heven : Even g := Nat.not_odd_iff_even.mp hodd
    rw [ite_eq_right_iff.mpr fun h ↦ (hodd h).elim, ← mooreOrderBound_even_real hk heven]
    exact hle

end MooreBoundSection

/-! ### 5. Distance Spheres, Edge-Branch Layers, and DFJR Lower Bounds -/

section DFJRBounds

section PathUniquenessHelpers

variable {V : Type*} {G : SimpleGraph V}

lemma eq_of_isPath_of_length_add_lt_egirth {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (hlen : (p.length + q.length : ℕ∞) < G.egirth) :
    p = q := by
  by_contra hne
  obtain ⟨w, -, -, c, hc, hcl⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have hle : G.egirth ≤ (p.length + q.length : ℕ∞) :=
    hc.egirth_le_length.trans (by exact_mod_cast hcl)
  exact not_lt_of_ge hle hlen

lemma edist_eq_length_of_isPath_of_two_mul_lt_egirth {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : (2 * p.length : ℕ∞) < G.egirth) :
    G.edist u v = p.length := by
  refine le_antisymm p.edist_le ?_
  obtain ⟨q, hq, hq_dist⟩ := p.reachable.exists_path_of_dist
  have hq_le : q.length ≤ p.length := hq_dist ▸ G.dist_le p
  have hsum : (p.length + q.length : ℕ∞) < G.egirth :=
    lt_of_le_of_lt (by exact_mod_cast (by omega : p.length + q.length ≤ 2 * p.length)) hlen
  have hpq : p = q := eq_of_isPath_of_length_add_lt_egirth hp hq hsum
  rw [hpq, hq_dist, p.reachable.coe_dist_eq_edist]

lemma exists_unique_path_of_edist_eq {u v : V} {i : ℕ} (hed : G.edist u v = i)
    (hg : (2 * i : ℕ∞) < G.egirth) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = i ∧
      ∀ q : G.Walk u v, q.IsPath → q.length = i → q = p := by
  have hr : G.Reachable u v := edist_ne_top_iff_reachable.mp (by rw [hed]; simp)
  obtain ⟨p, hp, hpl⟩ := hr.exists_path_of_dist
  have hdist : G.dist u v = i := Nat.cast_injective (hr.coe_dist_eq_edist.trans hed)
  have hpi : p.length = i := hpl.trans hdist
  refine ⟨p, hp, hpi, fun q hq hqi ↦ ?_⟩
  refine eq_of_isPath_of_length_add_lt_egirth hq hp ?_
  rw [hqi, hpi]
  exact lt_of_eq_of_lt (by exact_mod_cast (two_mul i).symm) hg

lemma penultimate_append_of_not_nil {u w v : V} (q : G.Walk u w) {r : G.Walk w v}
    (hr : ¬ r.Nil) : (q.append r).penultimate = r.penultimate := by
  induction q with
  | nil => rfl
  | cons _ q' ih =>
    have hne : ¬ (q'.append r).Nil := fun hn ↦ by
      cases q' with
      | nil => exact hr hn
      | cons _ _ => exact Walk.not_nil_cons hn
    rw [Walk.cons_append, Walk.penultimate_cons_of_not_nil _ _ hne, ih hr]

/-- A path of length `i` with `2 * i + 1 < G.egirth` appended by an edge to `w ≠ p.penultimate`
is again a path. -/
lemma isPath_concat_of_ne_penultimate {u v w : V} {p : G.Walk u v}
    (hp : p.IsPath) (hadj : G.Adj v w) (hw : w ≠ p.penultimate)
    (hlen : (2 * p.length + 1 : ℕ∞) < G.egirth) :
    (p.concat hadj).IsPath := by
  refine hp.concat (fun hmem ↦ ?_) hadj
  obtain ⟨q, r, _, hr, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hmem
  have hr_not_nil : ¬ r.Nil := fun hnil ↦ by
    cases hnil
    exact hadj.ne rfl
  have hp_pen : p.penultimate = r.penultimate := by
    rw [hp_eq]
    exact penultimate_append_of_not_nil q hr_not_nil
  have he_not_mem : s(v, w) ∉ r.edges := fun he ↦
    hw ((hr.eq_penultimate_of_mem_edges he).trans hp_pen.symm)
  have hc : (Walk.cons hadj r).IsCycle := (Walk.cons_isCycle_iff r hadj).mpr ⟨hr, he_not_mem⟩
  have hrl : r.length ≤ p.length := by
    have := congrArg Walk.length hp_eq
    rw [Walk.length_append] at this
    omega
  have hcl : ((Walk.cons hadj r).length : ℕ∞) < G.egirth := by
    refine lt_of_le_of_lt ?_ hlen
    rw [Walk.length_cons]
    exact_mod_cast (by omega : r.length + 1 ≤ 2 * p.length + 1)
  exact not_le_of_gt hcl hc.egirth_le_length

/-- Splitting a walk at an internal repeated vertex in `q.support` (`¬ q.support.Nodup`) yields a
nontrivial closed subwalk of length at most `q.length`. -/
lemma exists_closed_subwalk_of_not_nodup_support {a b : V} (q : G.Walk a b)
    (hnodup : ¬ q.support.Nodup) :
    ∃ (z : V) (q₁ : G.Walk a z) (q₂ : G.Walk z z) (q₃ : G.Walk z b),
      0 < q₂.length ∧ q = q₁.append (q₂.append q₃) := by
  classical
  induction q with
  | nil => simp at hnodup
  | @cons x y c h r ih =>
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    by_cases hxr : x ∈ r.support
    · refine ⟨x, .nil, .cons h (r.takeUntil x hxr), r.dropUntil x hxr, by simp, ?_⟩
      simp
    · have hrnot : ¬ r.support.Nodup := fun hr ↦ hnodup ⟨hxr, hr⟩
      obtain ⟨z, r₁, r₂, r₃, hr₂, rfl⟩ := ih hrnot
      exact ⟨z, .cons h r₁, r₂, r₃, hr₂, by simp⟩

/-- Every nontrivial closed walk with no adjacent 2-step backtrack (`getVert i ≠ getVert (i + 2)`)
contains a simple cycle of length at most its own length. -/
lemma exists_isCycle_le_of_no_backtrack {u : V} (q : G.Walk u u) (hpos : 0 < q.length)
    (hno_back : ∀ i, i + 2 ≤ q.length → q.getVert i ≠ q.getVert (i + 2)) :
    ∃ (z : V) (c : G.Walk z z), c.IsCycle ∧ c.length ≤ q.length := by
  classical
  induction hm : q.length using Nat.strongRec generalizing u with
  | ind m ih =>
    subst hm
    by_cases hq_cyc : q.IsCycle
    · exact ⟨u, q, hq_cyc, le_rfl⟩
    · cases q with
      | nil => simp at hpos
      | @cons _ x _ hadj rest =>
        by_cases hrest_path : rest.IsPath
        · have hmem : s(u, x) ∈ rest.edges := by
            by_contra hnot
            exact hq_cyc ((Walk.cons_isCycle_iff rest hadj).mpr ⟨hrest_path, hnot⟩)
          have hsnd := hrest_path.eq_snd_of_mem_edges (Sym2.eq_swap ▸ hmem)
          have hlen_ge2 : 2 ≤ (Walk.cons hadj rest).length := by
            have h1 : s(x, u) ∈ rest.edges := Sym2.eq_swap ▸ hmem
            cases rest with
            | nil => simp at h1
            | cons _ _ => simp
          have hgv0 : (Walk.cons hadj rest).getVert 0 = u := rfl
          have hgv2 : (Walk.cons hadj rest).getVert 2 = u := by
            rw [show (2 : ℕ) = 1 + 1 by rfl, Walk.getVert_cons _ _ (by simp)]
            exact hsnd.symm
          exact (hno_back 0 hlen_ge2 (hgv0.trans hgv2.symm)).elim
        · have hnot_nodup : ¬ rest.support.Nodup := by
            simpa [Walk.isPath_def] using hrest_path
          obtain ⟨z, q₁, q₂, q₃, hq₂_pos, hq_eq⟩ :=
            exists_closed_subwalk_of_not_nodup_support rest hnot_nodup
          have hq₂_lt : q₂.length < (Walk.cons hadj rest).length := by
            have := congrArg Walk.length hq_eq
            rw [Walk.length_append, Walk.length_append] at this
            simp only [Walk.length_cons]
            omega
          have hq₂_no_back : ∀ i, i + 2 ≤ q₂.length → q₂.getVert i ≠ q₂.getVert (i + 2) := by
            intro i hi heq
            have hidx : q₁.length + i + 1 + 2 ≤ (Walk.cons hadj rest).length := by
              have := congrArg Walk.length hq_eq
              rw [Walk.length_append, Walk.length_append] at this
              simp only [Walk.length_cons]
              omega
            have ha : (Walk.cons hadj rest).getVert (q₁.length + i + 1) = q₂.getVert i := by
              rw [Walk.getVert_cons _ _ (by simp), Nat.add_sub_cancel, hq_eq,
                Walk.getVert_append, ite_eq_right_iff.mpr (by intro; omega),
                Nat.add_sub_cancel_left, Walk.getVert_append,
                ite_eq_left_iff.mpr (by intro; omega)]
            have hb : (Walk.cons hadj rest).getVert (q₁.length + i + 1 + 2) =
                q₂.getVert (i + 2) := by
              have hsub : q₁.length + i + 1 + 2 = (q₁.length + (i + 2)) + 1 := by omega
              rw [hsub, Walk.getVert_cons _ _ (by simp), Nat.add_sub_cancel, hq_eq,
                Walk.getVert_append, ite_eq_right_iff.mpr (by intro; omega),
                Nat.add_sub_cancel_left, Walk.getVert_append']
              rw [ite_eq_left_iff.mpr (by intro hnot; exact (hnot hi).elim)]
            exact hno_back (q₁.length + i + 1) hidx (ha.trans (heq.trans hb.symm))
          obtain ⟨z', c, hc, hcl⟩ := ih q₂.length hq₂_lt q₂ hq₂_pos hq₂_no_back rfl
          exact ⟨z', c, hc, hcl.trans hq₂_lt.le⟩

/-- If a closed walk `w : G.Walk u u` has length equal to `G.egirth`, has no adjacent
backtrack (`w.getVert i ≠ w.getVert (i + 2)`), and satisfies `w.snd ≠ w.penultimate`, then `w`
is a simple cycle. -/
lemma isCycle_of_length_eq_egirth {u : V} {w : G.Walk u u}
    (hlen : (w.length : ℕ∞) = G.egirth)
    (hno_back : ∀ i, i + 2 ≤ w.length → w.getVert i ≠ w.getVert (i + 2))
    (hfirst_last : w.snd ≠ w.penultimate) :
    w.IsCycle := by
  have hg3 : 3 ≤ w.length := by
    have h3 : (3 : ℕ∞) ≤ G.egirth := three_le_egirth
    rw [← hlen] at h3
    exact Nat.cast_le.mp h3
  cases w with
  | nil => simp at hg3
  | @cons _ x _ h₁ q =>
    have hq_path : q.IsPath := by
      by_contra hq_not_path
      have hq_not_nodup : ¬ q.support.Nodup := by
        simpa [Walk.isPath_def] using hq_not_path
      obtain ⟨z, q₁, q₂, q₃, hq₂_pos, hq_eq⟩ :=
        exists_closed_subwalk_of_not_nodup_support q hq_not_nodup
      have hq₂_lt : q₂.length < (Walk.cons h₁ q).length := by
        have := congrArg Walk.length hq_eq
        rw [Walk.length_append, Walk.length_append] at this
        simp only [Walk.length_cons]
        omega
      have hq₂_no_back : ∀ i, i + 2 ≤ q₂.length → q₂.getVert i ≠ q₂.getVert (i + 2) := by
        intro i hi heq
        have hidx : q₁.length + i + 1 + 2 ≤ (Walk.cons h₁ q).length := by
          have := congrArg Walk.length hq_eq
          rw [Walk.length_append, Walk.length_append] at this
          simp only [Walk.length_cons]
          omega
        have ha : (Walk.cons h₁ q).getVert (q₁.length + i + 1) = q₂.getVert i := by
          rw [Walk.getVert_cons _ _ (by simp), Nat.add_sub_cancel, hq_eq,
            Walk.getVert_append, ite_eq_right_iff.mpr (by intro; omega),
            Nat.add_sub_cancel_left, Walk.getVert_append,
            ite_eq_left_iff.mpr (by intro; omega)]
        have hb : (Walk.cons h₁ q).getVert (q₁.length + i + 1 + 2) =
            q₂.getVert (i + 2) := by
          have hsub : q₁.length + i + 1 + 2 = (q₁.length + (i + 2)) + 1 := by omega
          rw [hsub, Walk.getVert_cons _ _ (by simp), Nat.add_sub_cancel, hq_eq,
            Walk.getVert_append, ite_eq_right_iff.mpr (by intro; omega),
            Nat.add_sub_cancel_left, Walk.getVert_append']
          rw [ite_eq_left_iff.mpr (by intro hnot; exact (hnot hi).elim)]
        exact hno_back (q₁.length + i + 1) hidx (ha.trans (heq.trans hb.symm))
      obtain ⟨z', c, hc, hcl⟩ := exists_isCycle_le_of_no_backtrack q₂ hq₂_pos hq₂_no_back
      have hlt : (c.length : ℕ∞) < G.egirth := by
        rw [← hlen]
        exact_mod_cast lt_of_le_of_lt hcl hq₂_lt
      exact not_le_of_gt hlt hc.egirth_le_length
    refine (Walk.cons_isCycle_iff q h₁).mpr ⟨hq_path, fun hmem ↦ ?_⟩
    have hpen_eq : x = q.penultimate := hq_path.eq_penultimate_of_mem_edges hmem
    have hsnd_eq : (Walk.cons h₁ q).snd = x := Walk.snd_cons q h₁
    have hpen_cons : (Walk.cons h₁ q).penultimate = q.penultimate := by
      refine Walk.penultimate_cons_of_not_nil h₁ q fun hn ↦ ?_
      cases hn
      simp at hg3
    exact hfirst_last (hsnd_eq.trans (hpen_eq.trans hpen_cons.symm))

end PathUniquenessHelpers

/-! #### 5a. Odd-Girth Distance Spheres and DFJR Odd Bound -/

/-- Distance sphere $D_i(v) = \{u \in V \mid \mathrm{edist}_G(v, u) = i\}$ around a vertex $v$ in a
finite simple graph $G$. -/
noncomputable def distSphere {V : Type*} (G : SimpleGraph V) [Fintype V] (v : V) (i : ℕ) :
    Finset V :=
  (@Finset.univ V _).filter fun u ↦ @decide (G.edist v u = i) (Classical.propDecidable _)

lemma distSphere_def {V : Type*} (G : SimpleGraph V) [Fintype V] (v : V) (i : ℕ) :
    distSphere G v i =
      (@Finset.univ V _).filter
        fun u ↦ @decide (G.edist v u = i) (Classical.propDecidable _) :=
  rfl

@[simp, grind =]
lemma mem_distSphere {V : Type*} {G : SimpleGraph V} [Fintype V] {v u : V} {i : ℕ} :
    u ∈ distSphere G v i ↔ G.edist v u = i := by
  simp [distSphere_def]

lemma disjoint_distSphere {V : Type*} (G : SimpleGraph V) [Fintype V] (v : V) {i j : ℕ}
    (hij : i ≠ j) :
    Disjoint (distSphere G v i) (distSphere G v j) := by
  rw [Finset.disjoint_left]
  intro u hi hj
  rw [mem_distSphere] at hi hj
  exact hij (Nat.cast_injective (hi.symm.trans hj))

@[simp]
lemma card_distSphere_zero {V : Type*} (G : SimpleGraph V) [Fintype V] (v : V) :
    (distSphere G v 0).card = 1 := by
  classical
  have heq : distSphere G v 0 = {v} := by
    ext u
    simp only [mem_distSphere, Nat.cast_zero, edist_eq_zero_iff, Finset.mem_singleton]
    exact eq_comm
  rw [heq, Finset.card_singleton]

lemma card_distSphere_one {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (v : V) :
    (distSphere G v 1).card = G.degree v := by
  have heq : distSphere G v 1 = G.neighborFinset v := by
    ext u
    simp [mem_distSphere, mem_neighborFinset]
  rw [heq, card_neighborFinset_eq_degree]

private lemma card_distSphere_succ_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} {k i : ℕ} (hreg : G.IsRegularOfDegree k) (hi : 1 ≤ i)
    (hg : (2 * i + 3 : ℕ∞) ≤ G.egirth) :
    (distSphere G v (i + 1)).card = (k - 1) * (distSphere G v i).card := by
  classical
  have hg_lt : (2 * i : ℕ∞) < G.egirth :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * i < 2 * i + 3)) hg
  have hex : ∀ x ∈ distSphere G v i, ∃ p : G.Walk v x, p.IsPath ∧ p.length = i := fun x hx ↦ by
    obtain ⟨p, hp, hpl, _⟩ := exists_unique_path_of_edist_eq (mem_distSphere.mp hx) hg_lt
    exact ⟨p, hp, hpl⟩
  let fwd : V → Finset V := fun x ↦
    if hx : x ∈ distSphere G v i then
      (G.neighborFinset x).erase (Classical.choose (hex x hx)).penultimate
    else ∅
  have hbij : (distSphere G v i).biUnion fwd = distSphere G v (i + 1) := by
    ext w
    simp only [Finset.mem_biUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, hwf⟩
      simp only [fwd, hx, ↓reduceDIte, Finset.mem_erase, mem_neighborFinset] at hwf
      set p := Classical.choose (hex x hx)
      obtain ⟨hp, hpl⟩ := Classical.choose_spec (hex x hx)
      have hlt1 : (2 * p.length + 1 : ℕ∞) < G.egirth := by
        rw [hpl]
        exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * i + 1 < 2 * i + 3)) hg
      have hp_cat : (p.concat hwf.2).IsPath :=
        isPath_concat_of_ne_penultimate hp hwf.2 hwf.1 hlt1
      have hlt2 : (2 * (p.concat hwf.2).length : ℕ∞) < G.egirth := by
        rw [Walk.length_concat, hpl]
        exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * (i + 1) < 2 * i + 3)) hg
      have hed := edist_eq_length_of_isPath_of_two_mul_lt_egirth hp_cat hlt2
      rw [Walk.length_concat, hpl] at hed
      exact mem_distSphere.mpr (by exact_mod_cast hed)
    · intro hmem_w
      have hwed : G.edist v w = ((i + 1 : ℕ) : ℕ∞) := mem_distSphere.mp hmem_w
      have hg_w : (2 * (i + 1) : ℕ∞) < G.egirth :=
        lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * (i + 1) < 2 * i + 3)) hg
      obtain ⟨q, hq, hql, _⟩ := exists_unique_path_of_edist_eq hwed hg_w
      have hq_not_nil : ¬ q.Nil := fun hn ↦ by
        have := hn.length_eq_zero
        omega
      let x := q.penultimate
      let q' : G.Walk v x := q.dropLast
      have hq'_path : q'.IsPath := hq.dropLast
      have hq'_len : q'.length = i := by
        change (q.take (q.length - 1)).length = i
        rw [Walk.take_length]
        omega
      have hx_ed : G.edist v x = i := by
        have hlt_q' : (2 * q'.length : ℕ∞) < G.egirth := by rwa [hq'_len]
        have hed := edist_eq_length_of_isPath_of_two_mul_lt_egirth hq'_path hlt_q'
        rwa [hq'_len] at hed
      have hx_mem : x ∈ distSphere G v i := mem_distSphere.mpr hx_ed
      refine ⟨x, hx_mem, ?_⟩
      simp only [fwd, hx_mem, ↓reduceDIte, Finset.mem_erase, mem_neighborFinset]
      set p := Classical.choose (hex x hx_mem)
      obtain ⟨hp, hpl⟩ := Classical.choose_spec (hex x hx_mem)
      have hp_eq_q' : p = q' :=
        eq_of_isPath_of_length_add_lt_egirth hp hq'_path (by
          rw [hpl, hq'_len]
          exact lt_of_lt_of_le (by exact_mod_cast (by omega : i + i < 2 * i + 3)) hg)
      have hadj_xw : G.Adj x w := q.adj_penultimate hq_not_nil
      refine ⟨?_, hadj_xw⟩
      intro hw_eq
      have hq_eq : q'.concat hadj_xw = q := q.concat_dropLast hadj_xw
      have hnodup := hq.support_nodup
      rw [← hq_eq, Walk.support_concat, List.nodup_append] at hnodup
      apply hnodup.2.2 w _ w (by simp) rfl
      rw [hw_eq, hp_eq_q']
      have hq'_not_nil : ¬ q'.Nil := fun hn ↦ by
        have := hn.length_eq_zero
        omega
      exact List.mem_of_mem_dropLast (q'.penultimate_mem_dropLast_support hq'_not_nil)
  have hdisj : (distSphere G v i : Set V).PairwiseDisjoint fwd := by
    intro x₁ hx₁ x₂ hx₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_coe] at hx₁ hx₂
    simp only [fwd, hx₁, hx₂, ↓reduceDIte, Finset.mem_erase, mem_neighborFinset] at hw₁ hw₂
    set p₁ := Classical.choose (hex x₁ hx₁)
    obtain ⟨hp₁, hpl₁⟩ := Classical.choose_spec (hex x₁ hx₁)
    set p₂ := Classical.choose (hex x₂ hx₂)
    obtain ⟨hp₂, hpl₂⟩ := Classical.choose_spec (hex x₂ hx₂)
    have hlt₁ : (2 * p₁.length + 1 : ℕ∞) < G.egirth := by
      rw [hpl₁]
      exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * i + 1 < 2 * i + 3)) hg
    have hlt₂ : (2 * p₂.length + 1 : ℕ∞) < G.egirth := by
      rw [hpl₂]
      exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * i + 1 < 2 * i + 3)) hg
    have hc₁ : (p₁.concat hw₁.2).IsPath :=
      isPath_concat_of_ne_penultimate hp₁ hw₁.2 hw₁.1 hlt₁
    have hc₂ : (p₂.concat hw₂.2).IsPath :=
      isPath_concat_of_ne_penultimate hp₂ hw₂.2 hw₂.1 hlt₂
    have heq := eq_of_isPath_of_length_add_lt_egirth hc₁ hc₂ (by
      rw [Walk.length_concat, Walk.length_concat, hpl₁, hpl₂]
      exact lt_of_lt_of_le (by exact_mod_cast (by omega : (i + 1) + (i + 1) < 2 * i + 3)) hg)
    have hpen := congrArg Walk.penultimate heq
    rw [Walk.penultimate_concat, Walk.penultimate_concat] at hpen
    exact hne hpen
  have hcard_fwd : ∀ x ∈ distSphere G v i, (fwd x).card = k - 1 := fun x hx ↦ by
    simp only [fwd, hx, ↓reduceDIte]
    set p := Classical.choose (hex x hx)
    obtain ⟨_, hpl⟩ := Classical.choose_spec (hex x hx)
    have hpl' : p.length = i := hpl
    have hne0 : ¬ p.Nil := fun hn ↦ by have := hn.length_eq_zero; omega
    have hmem_pen : p.penultimate ∈ G.neighborFinset x :=
      (mem_neighborFinset G x p.penultimate).mpr (p.adj_penultimate hne0).symm
    rw [Finset.card_erase_of_mem hmem_pen, card_neighborFinset_eq_degree, hreg x]
  rw [← hbij, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_fwd, Finset.sum_const,
    smul_eq_mul, mul_comm]

private lemma card_distSphere_eq_of_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} {k i : ℕ} (hreg : G.IsRegularOfDegree k) (hi : 1 ≤ i)
    (hg : (2 * i + 1 : ℕ∞) ≤ G.egirth) :
    (distSphere G v i).card = k * (k - 1) ^ (i - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    simp [card_distSphere_one, hreg v]
  | succ r ih =>
    have hg_prev : (2 * (r + 1) + 1 : ℕ∞) ≤ G.egirth :=
      le_trans (by exact_mod_cast (by omega : 2 * (r + 1) + 1 ≤ 2 * (r + 1 + 1) + 1)) hg
    have hg_step : (2 * (r + 1) + 3 : ℕ∞) ≤ G.egirth :=
      le_trans (by exact_mod_cast (by omega : 2 * (r + 1) + 3 ≤ 2 * (r + 1 + 1) + 1)) hg
    rw [card_distSphere_succ_eq hreg (Nat.succ_pos r) hg_step, ih (Nat.succ_pos r) hg_prev,
      pow_succ']
    ring

/-- Exact sphere size $|D_h(v)| = k (k - 1)^{h - 1}$ at radius $h = (g - 1) / 2$ in an
$\mathrm{egr}(n, k, g, \lambda)$ graph of odd girth $g$. -/
theorem IsEGR.card_distSphere_half {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsEGR G n k g lam) (hodd : Odd g) (v : V) :
    (distSphere G v ((g - 1) / 2)).card = k * (k - 1) ^ ((g - 1) / 2 - 1) := by
  have hg3 := h.three_le_girth
  obtain ⟨m, rfl⟩ := hodd
  have hm1 : 1 ≤ m := by omega
  have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hdiv]
  refine card_distSphere_eq_of_pos h.2.1 hm1 ?_
  rw [h.egirth_eq]
  exact_mod_cast le_rfl

/-- Exact ball cardinality $\sum_{i=0}^{h} |D_i(v)| = \mathrm{mooreOrderBound}(k, g)$ in an
$\mathrm{egr}(n, k, g, \lambda)$ graph of odd girth $g$. -/
theorem IsEGR.sum_card_distSphere_le_half {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (h : IsEGR G n k g lam) (hodd : Odd g) (v : V) :
    ∑ i ∈ Finset.range ((g - 1) / 2 + 1), (distSphere G v i).card = mooreOrderBound k g := by
  have hg3 := h.three_le_girth
  rw [mooreOrderBound_of_odd hodd, mooreBoundOdd_def, Finset.sum_range_succ', card_distSphere_zero,
    add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hit : i < (g - 1) / 2 := Finset.mem_range.mp hi
  obtain ⟨m, rfl⟩ := hodd
  have hgi : (2 * (i + 1) + 1 : ℕ∞) ≤ G.egirth := by
    rw [h.egirth_eq]
    exact_mod_cast (by omega : 2 * (i + 1) + 1 ≤ 2 * m + 1)
  simpa using card_distSphere_eq_of_pos (v := v) h.2.1 (Nat.succ_pos i) hgi

end DFJRBounds

end Papers.arxiv_2305_17014
