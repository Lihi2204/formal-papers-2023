module

/- Source paper attribution (adapted work):
Title: Dispersion entropy: A Measure of Irregularity for Graph Signals
Authors: John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero
Source: arXiv:2303.18079 (https://arxiv.org/abs/2303.18079)
Copyright: Copyright © 2023 John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties of any kind (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The authors/licensors do not endorse this formalization or its creators. -/

public import Papers.arxiv_2303_18079.Embedding
public import Papers.arxiv_2303_18079.MapFunctions

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Graph, Weighted-Matrix, and Directed Dispersion Entropy

Formalization of dispersion pattern rows, undirected graph dispersion entropy $\mathrm{DE}_G$,
weighted/matrix dispersion entropy, directed graph dispersion entropy
$\mathrm{DE}_{\overrightarrow{G}}$, `[0, 1]` enclosures, constant-signal vanishing, extremal
characterizations, isomorphism and reindexing invariance, undirected/directed consistency, and
concrete `C₄` non-vacuity witnesses from Fabila-Carrasco, Tan, and Escudero,
*Dispersion entropy: A Measure of Irregularity for Graph Signals* (`arXiv:2303.18079`).

## Main declarations

- **Dispersion pattern rows**: `Papers.arxiv_2303_18079.matrixPatternRow`,
  `Papers.arxiv_2303_18079.matrixPatternRow_def`,
  `Papers.arxiv_2303_18079.matrixPatternRow_apply`,
  `Papers.arxiv_2303_18079.matrixPatternRow_reindex`,
  `Papers.arxiv_2303_18079.matrixPatternRow_const_of_mem_activeVertices`.
- **Undirected graph dispersion entropy ($\mathrm{DE}_G$)**:
  `Papers.arxiv_2303_18079.graphDispersionEntropyWith`,
  `Papers.arxiv_2303_18079.graphDispersionEntropyWith_def`,
  `Papers.arxiv_2303_18079.graphDispersionEntropy`,
  `Papers.arxiv_2303_18079.graphDispersionEntropy_def`,
  `Papers.arxiv_2303_18079.graphDispersionEntropyWith_nonneg`,
  `Papers.arxiv_2303_18079.graphDispersionEntropyWith_le_one`,
  `Papers.arxiv_2303_18079.graphDispersionEntropyWith_mem_Icc`,
  `Papers.arxiv_2303_18079.graphDispersionEntropy_nonneg`,
  `Papers.arxiv_2303_18079.graphDispersionEntropy_le_one`,
  `Papers.arxiv_2303_18079.graphDispersionEntropy_mem_Icc`,
  `Papers.arxiv_2303_18079.graphDispersionEntropy_eq_neg_sum`,
  `Papers.arxiv_2303_18079.graphDispersionEntropyWith_const_of_not_isIsolated`,
  `Papers.arxiv_2303_18079.graphDispersionEntropy_const_of_not_isIsolated`,
  `Papers.arxiv_2303_18079.graphDispersionEntropyWith_const`,
  `Papers.arxiv_2303_18079.graphDispersionEntropy_const`,
  `Papers.arxiv_2303_18079.graphDispersionEntropyWith_eq_zero_iff`,
  `Papers.arxiv_2303_18079.graphDispersionEntropyWith_eq_one_iff`,
  `Papers.arxiv_2303_18079.Iso.graphDispersionEntropyWith_eq`,
  `Papers.arxiv_2303_18079.Iso.graphDispersionEntropy_eq`.
- **Weighted/matrix and directed dispersion entropy ($\mathrm{DE}_{\overrightarrow{G}}$)**:
  `Papers.arxiv_2303_18079.matrixDispersionEntropyWith`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropyWith_def`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropy`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropy_def`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropyWith`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropyWith_def`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropy`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropy_def`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropyWith_nonneg`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropyWith_le_one`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropyWith_mem_Icc`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropy_nonneg`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropy_le_one`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropy_mem_Icc`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropyWith_nonneg`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropyWith_le_one`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropyWith_mem_Icc`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropy_nonneg`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropy_le_one`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropy_mem_Icc`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropy_eq_neg_sum`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropyWith_const`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropy_const`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropyWith_const`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropy_const`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropyWith_eq_zero_iff`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropyWith_eq_one_iff`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropyWith_reindex`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropy_reindex`,
  `Papers.arxiv_2303_18079.Digraph.Iso.digraphDispersionEntropyWith_eq`,
  `Papers.arxiv_2303_18079.Digraph.Iso.digraphDispersionEntropy_eq`.
- **Undirected/directed consistency**:
  `Papers.arxiv_2303_18079.digraphDispersionEntropyWith_toDigraph_eq_of_not_isIsolated`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropy_toDigraph_eq_of_not_isIsolated`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropyWith_toDigraph_eq`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropy_toDigraph_eq`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropy_toDigraph_eq_of_connected`.
- **Non-vacuity witnesses**: `Papers.arxiv_2303_18079.exists_cycleFour_dispersionEntropy_witness`,
  `Papers.arxiv_2303_18079.exists_cycleFour_strict_interior_witness`.

## Source correspondence

Corresponds to `Dispersion_Entropy_Arxiv.tex` (`arXiv:2303.18079`):
- Lines 161–180 & 192 (Steps 3–5, $\mathrm{DE}_G$, and $0 \le \mathrm{DE}_G \le 1$):
  `Papers.arxiv_2303_18079.matrixPatternRow`,
  `Papers.arxiv_2303_18079.graphDispersionEntropyWith`,
  `Papers.arxiv_2303_18079.graphDispersionEntropy`,
  `Papers.arxiv_2303_18079.graphDispersionEntropyWith_nonneg`,
  `Papers.arxiv_2303_18079.graphDispersionEntropyWith_le_one`,
  `Papers.arxiv_2303_18079.graphDispersionEntropyWith_mem_Icc`,
  `Papers.arxiv_2303_18079.graphDispersionEntropy_nonneg`,
  `Papers.arxiv_2303_18079.graphDispersionEntropy_le_one`,
  `Papers.arxiv_2303_18079.graphDispersionEntropy_mem_Icc`,
  `Papers.arxiv_2303_18079.graphDispersionEntropy_eq_neg_sum`,
  `Papers.arxiv_2303_18079.graphDispersionEntropyWith_const_of_not_isIsolated`,
  `Papers.arxiv_2303_18079.graphDispersionEntropy_const_of_not_isIsolated`,
  `Papers.arxiv_2303_18079.graphDispersionEntropyWith_const`,
  `Papers.arxiv_2303_18079.graphDispersionEntropy_const`,
  `Papers.arxiv_2303_18079.graphDispersionEntropyWith_eq_zero_iff`,
  `Papers.arxiv_2303_18079.graphDispersionEntropyWith_eq_one_iff`,
  `Papers.arxiv_2303_18079.Iso.graphDispersionEntropyWith_eq`,
  `Papers.arxiv_2303_18079.Iso.graphDispersionEntropy_eq`.
- Lines 328–370 (Supplemental Section I, $\mathrm{DE}_{\overrightarrow{G}}$ on $V^*$,
  weighted matrices $\mathbf{W}$, and consistency with $\mathrm{DE}_G$):
  `Papers.arxiv_2303_18079.matrixDispersionEntropyWith`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropy`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropyWith`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropy`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropy_eq_neg_sum`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropyWith_const`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropy_const`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropyWith_const`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropy_const`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropyWith_eq_zero_iff`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropyWith_eq_one_iff`,
  `Papers.arxiv_2303_18079.matrixDispersionEntropyWith_reindex`,
  `Papers.arxiv_2303_18079.Digraph.Iso.digraphDispersionEntropyWith_eq`,
  `Papers.arxiv_2303_18079.Digraph.Iso.digraphDispersionEntropy_eq`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropyWith_toDigraph_eq_of_not_isIsolated`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropy_toDigraph_eq_of_not_isIsolated`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropyWith_toDigraph_eq`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropy_toDigraph_eq`,
  `Papers.arxiv_2303_18079.digraphDispersionEntropy_toDigraph_eq_of_connected`.

## Formalization notes

In Supplemental Section I (lines 344–354 of `Dispersion_Entropy_Arxiv.tex`, `arXiv:2303.18079`),
the active-vertex restriction $\mathbf{Y}^*$ has $|V^*|$ rows indexed by $i \in V^*$; the
relative-frequency display at lines 352–354 writes $i \in \mathcal{V}$ in the numerator while
normalizing by $|V^*|$, which is formalized with the repaired $i \in V^*$ restriction and
documented with a counterexample in `TimeSeriesEquivalence.lean` and
`Papers/arxiv_2303_18079/README.md` (`## Formalization Notes`). The extremal `0`/`1`
characterizations make explicit the standing domain hypotheses `1 ≤ m` and `2 ≤ c`
(`0 < Real.log (c ^ m)`), and connected-graph consistency carries `[Nontrivial V]` so no singleton
vertex is isolated.
-/

public section

namespace Papers.arxiv_2303_18079

/-! ### 1. Dispersion Pattern Rows -/

section DispersionPatternRows

/-- The `m`-tuple dispersion pattern row `(F (y_{i,0}), ..., F (y_{i,m-1})) : Fin m → Fin c`
associated to vertex `i` for matrix `W`, signal `X`, and class map `F : ℝ → Fin c`. -/
noncomputable def matrixPatternRow {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) (i : V) : Fin m → Fin c :=
  fun k ↦ F (embeddingRow W X m L i k)

/-- Definitional expansion of `Papers.arxiv_2303_18079.matrixPatternRow`. -/
lemma matrixPatternRow_def {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) (i : V) :
    matrixPatternRow W X F m L i = fun k ↦ F (embeddingRow W X m L i k) := by
  rfl

/-- Coordinate `k` of `Papers.arxiv_2303_18079.matrixPatternRow` at vertex `i`. -/
@[simp, grind =]
theorem matrixPatternRow_apply {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ)
    (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) (i : V) (k : Fin m) :
    matrixPatternRow W X F m L i k = F (embeddingRow W X m L i k) := by
  rfl

/-- Reindexing `W` by `e : V ≃ U` transports the dispersion pattern row at `i : U` to the
pattern row at `e.symm i` for the pulled-back signal `X ∘ e`. -/
theorem matrixPatternRow_reindex {V U : Type*} [Fintype V] [Fintype U] [DecidableEq V]
    [DecidableEq U] (e : V ≃ U) (W : Matrix V V ℝ) (X : U → ℝ) {c : ℕ} (F : ℝ → Fin c)
    (m L : ℕ) (i : U) :
    matrixPatternRow (W.reindex e e) X F m L i =
      matrixPatternRow W (X ∘ e) F m L (e.symm i) := by
  funext k
  rw [matrixPatternRow_apply, matrixPatternRow_apply, embeddingRow_reindex]

/-- On a constant signal `Function.const V a`, every active vertex `i ∈ activeVertices W m L`
has constant dispersion pattern row `fun _ ↦ F a`. -/
theorem matrixPatternRow_const_of_mem_activeVertices {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} {m L : ℕ} {i : V} (hi : i ∈ activeVertices W m L) (a : ℝ)
    {c : ℕ} (F : ℝ → Fin c) :
    matrixPatternRow W (Function.const V a) F m L i = fun _ ↦ F a := by
  funext k
  rw [matrixPatternRow_apply, embeddingRow_apply,
    embeddingCol_const_eq_of_rowSum_ne_zero (mem_activeVertices_iff.mp hi k)]

end DispersionPatternRows

/-! ### 2. Undirected Graph Dispersion Entropy -/

section UndirectedDispersionEntropy

private lemma two_le_card_pattern {m c : ℕ} (hm : 1 ≤ m) (hc : 2 ≤ c) :
    2 ≤ Fintype.card (Fin m → Fin c) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  calc
    2 ≤ c := hc
    _ = c ^ 1 := (pow_one c).symm
    _ ≤ c ^ m := Nat.pow_le_pow_right (by omega) hm

/-- Undirected graph dispersion entropy $\mathrm{DE}_G$ with an arbitrary class map
`F : ℝ → Fin c`, embedding dimension `m`, and delay time `L`. -/
noncomputable def graphDispersionEntropyWith {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c)
    (m L : ℕ) : ℝ :=
  normalizedPatternEntropy (matrixPatternRow (G.adjMatrix ℝ) X F m L) Finset.univ

/-- Definitional expansion of `Papers.arxiv_2303_18079.graphDispersionEntropyWith`. -/
lemma graphDispersionEntropyWith_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c)
    (m L : ℕ) :
    graphDispersionEntropyWith G X F m L =
      normalizedPatternEntropy (matrixPatternRow (G.adjMatrix ℝ) X F m L) Finset.univ := by
  rfl

/-- Undirected graph dispersion entropy $\mathrm{DE}_G(\mathbf{X}, m, L, c)$ using the empirical
NCDF class map `signalNcdfMap X c`. -/
noncomputable def graphDispersionEntropy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) (m L c : ℕ) [NeZero c] : ℝ :=
  graphDispersionEntropyWith G X (signalNcdfMap X c) m L

/-- Definitional expansion of `Papers.arxiv_2303_18079.graphDispersionEntropy`. -/
lemma graphDispersionEntropy_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    graphDispersionEntropy G X m L c =
      graphDispersionEntropyWith G X (signalNcdfMap X c) m L := by
  rfl

/-- `Papers.arxiv_2303_18079.graphDispersionEntropyWith` is nonnegative. -/
theorem graphDispersionEntropyWith_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c)
    (m L : ℕ) : 0 ≤ graphDispersionEntropyWith G X F m L :=
  normalizedPatternEntropy_nonneg _ _

/-- `Papers.arxiv_2303_18079.graphDispersionEntropyWith` is at most `1`. -/
theorem graphDispersionEntropyWith_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c)
    (m L : ℕ) : graphDispersionEntropyWith G X F m L ≤ 1 :=
  normalizedPatternEntropy_le_one _ _

/-- `Papers.arxiv_2303_18079.graphDispersionEntropyWith` lies in `[0, 1]`. -/
theorem graphDispersionEntropyWith_mem_Icc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c)
    (m L : ℕ) : graphDispersionEntropyWith G X F m L ∈ Set.Icc 0 1 :=
  normalizedPatternEntropy_mem_Icc _ _

/-- `Papers.arxiv_2303_18079.graphDispersionEntropy` is nonnegative. -/
theorem graphDispersionEntropy_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    0 ≤ graphDispersionEntropy G X m L c :=
  graphDispersionEntropyWith_nonneg G X _ m L

/-- `Papers.arxiv_2303_18079.graphDispersionEntropy` is at most `1`. -/
theorem graphDispersionEntropy_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    graphDispersionEntropy G X m L c ≤ 1 :=
  graphDispersionEntropyWith_le_one G X _ m L

/-- `Papers.arxiv_2303_18079.graphDispersionEntropy` lies in `[0, 1]`. -/
theorem graphDispersionEntropy_mem_Icc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    graphDispersionEntropy G X m L c ∈ Set.Icc 0 1 :=
  graphDispersionEntropyWith_mem_Icc G X _ m L

/-- Explicit Step-5 negative-sum formula for `Papers.arxiv_2303_18079.graphDispersionEntropy`:
$\mathrm{DE}_G(\mathbf{X}, m, L, c) = -\frac{1}{\log(c^m)} \sum_{\pi} p(\pi) \log p(\pi)$. -/
theorem graphDispersionEntropy_eq_neg_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    graphDispersionEntropy G X m L c =
      -(∑ π : Fin m → Fin c,
          patternFreq (matrixPatternRow (G.adjMatrix ℝ) X (signalNcdfMap X c) m L)
            Finset.univ π *
          Real.log (patternFreq (matrixPatternRow (G.adjMatrix ℝ) X (signalNcdfMap X c) m L)
            Finset.univ π)) /
        Real.log ((c : ℝ) ^ m) := by
  rw [graphDispersionEntropy_def, graphDispersionEntropyWith_def,
    normalizedPatternEntropy_eq_neg_sum]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- On a simple graph without isolated vertices, `graphDispersionEntropyWith` of any constant
signal vanishes. -/
theorem graphDispersionEntropyWith_const_of_not_isIsolated {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ∀ v : V, ¬ G.IsIsolated v) (a : ℝ)
    {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) :
    graphDispersionEntropyWith G (Function.const V a) F m L = 0 := by
  have hact := activeVertices_simpleGraph_eq_univ_of_not_isIsolated hG m L
  rw [graphDispersionEntropyWith_def]
  refine normalizedPatternEntropy_eq_zero_of_const (π := fun _ : Fin m ↦ F a) fun v hv ↦ ?_
  rw [← hact] at hv
  exact matrixPatternRow_const_of_mem_activeVertices hv a F

/-- On a simple graph without isolated vertices, `graphDispersionEntropy` of any constant signal
vanishes. -/
theorem graphDispersionEntropy_const_of_not_isIsolated {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ∀ v : V, ¬ G.IsIsolated v) (a : ℝ)
    (m L c : ℕ) [NeZero c] :
    graphDispersionEntropy G (Function.const V a) m L c = 0 :=
  graphDispersionEntropyWith_const_of_not_isIsolated hG a _ m L

/-- On a simple graph satisfying `G.HasNoIsolatedVertices`, `graphDispersionEntropyWith` of any
constant signal vanishes. -/
theorem graphDispersionEntropyWith_const {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices) (a : ℝ)
    {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) :
    graphDispersionEntropyWith G (Function.const V a) F m L = 0 :=
  graphDispersionEntropyWith_const_of_not_isIsolated
    ((not_isIsolated_iff_hasNoIsolatedVertices G).mpr hG) a F m L

/-- On a simple graph satisfying `G.HasNoIsolatedVertices`, `graphDispersionEntropy` of any
constant signal vanishes. -/
theorem graphDispersionEntropy_const {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices) (a : ℝ)
    (m L c : ℕ) [NeZero c] :
    graphDispersionEntropy G (Function.const V a) m L c = 0 :=
  graphDispersionEntropyWith_const hG a _ m L

/-- On a nonempty finite vertex type with `1 ≤ m` and `2 ≤ c`, `graphDispersionEntropyWith`
vanishes if and only if all vertices share the same dispersion pattern row. -/
theorem graphDispersionEntropyWith_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) {c : ℕ}
    (F : ℝ → Fin c) {m : ℕ} (hm : 1 ≤ m) (hc : 2 ≤ c) (L : ℕ) :
    graphDispersionEntropyWith G X F m L = 0 ↔
      ∃ π : Fin m → Fin c, ∀ v : V, matrixPatternRow (G.adjMatrix ℝ) X F m L v = π := by
  rw [graphDispersionEntropyWith_def,
    normalizedPatternEntropy_eq_zero_iff Finset.univ_nonempty (two_le_card_pattern hm hc)]
  simp only [Finset.mem_univ, forall_true_left]

/-- On a nonempty finite vertex type with `1 ≤ m` and `2 ≤ c`, `graphDispersionEntropyWith`
equals `1` if and only if every dispersion pattern occurs with uniform frequency `(c ^ m)⁻¹`. -/
theorem graphDispersionEntropyWith_eq_one_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → ℝ) {c : ℕ}
    (F : ℝ → Fin c) {m : ℕ} (hm : 1 ≤ m) (hc : 2 ≤ c) (L : ℕ) :
    graphDispersionEntropyWith G X F m L = 1 ↔
      ∀ π : Fin m → Fin c,
        patternFreq (matrixPatternRow (G.adjMatrix ℝ) X F m L) Finset.univ π =
          ((c : ℝ) ^ m)⁻¹ := by
  rw [graphDispersionEntropyWith_def,
    normalizedPatternEntropy_eq_one_iff Finset.univ_nonempty (two_le_card_pattern hm hc)]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- Invariance of `graphDispersionEntropyWith` under graph isomorphism `e : G ≃g H`. -/
theorem Iso.graphDispersionEntropyWith_eq {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (X : W → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) :
    graphDispersionEntropyWith H X F m L = graphDispersionEntropyWith G (X ∘ e) F m L := by
  rw [graphDispersionEntropyWith_def, graphDispersionEntropyWith_def, ← e.reindex_adjMatrix ℝ]
  have hcomp :
      matrixPatternRow ((G.adjMatrix ℝ).reindex e.toEquiv e.toEquiv) X F m L ∘ e.toEquiv =
        matrixPatternRow (G.adjMatrix ℝ) (X ∘ e) F m L := by
    funext v
    rw [Function.comp_apply, matrixPatternRow_reindex e.toEquiv, e.toEquiv.symm_apply_apply]
    rfl
  rw [← hcomp]
  exact (normalizedPatternEntropy_univ_comp_equiv e.toEquiv
    (matrixPatternRow ((G.adjMatrix ℝ).reindex e.toEquiv e.toEquiv) X F m L)).symm

/-- Invariance of `graphDispersionEntropy` under graph isomorphism `e : G ≃g H`. -/
theorem Iso.graphDispersionEntropy_eq {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (X : W → ℝ) (m L c : ℕ) [NeZero c] :
    graphDispersionEntropy H X m L c = graphDispersionEntropy G (X ∘ e) m L c := by
  rw [graphDispersionEntropy_def, graphDispersionEntropy_def,
    Iso.graphDispersionEntropyWith_eq e]
  have hmap : signalNcdfMap X c = signalNcdfMap (X ∘ e) c :=
    funext fun x ↦ (signalNcdfMap_comp_equiv e.toEquiv X c x).symm
  rw [hmap]

end UndirectedDispersionEntropy

/-! ### 3. Weighted / Matrix and Directed Dispersion Entropy -/

section MatrixAndDirectedDispersionEntropy

/-- Weighted/matrix dispersion entropy restricted to the active vertex set `activeVertices W m L`
for an arbitrary class map `F : ℝ → Fin c`. -/
noncomputable def matrixDispersionEntropyWith {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) : ℝ :=
  normalizedPatternEntropy (matrixPatternRow W X F m L) (activeVertices W m L)

/-- Definitional expansion of `Papers.arxiv_2303_18079.matrixDispersionEntropyWith`. -/
lemma matrixDispersionEntropyWith_def {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) :
    matrixDispersionEntropyWith W X F m L =
      normalizedPatternEntropy (matrixPatternRow W X F m L) (activeVertices W m L) := by
  rfl

/-- Weighted/matrix dispersion entropy using the empirical NCDF class map `signalNcdfMap X c`. -/
noncomputable def matrixDispersionEntropy {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (X : V → ℝ) (m L c : ℕ) [NeZero c] : ℝ :=
  matrixDispersionEntropyWith W X (signalNcdfMap X c) m L

/-- Definitional expansion of `Papers.arxiv_2303_18079.matrixDispersionEntropy`. -/
lemma matrixDispersionEntropy_def {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    matrixDispersionEntropy W X m L c =
      matrixDispersionEntropyWith W X (signalNcdfMap X c) m L := by
  rfl

/-- Directed graph dispersion entropy $\mathrm{DE}_{\overrightarrow{G}}$ with an arbitrary class
map `F : ℝ → Fin c`. -/
noncomputable def digraphDispersionEntropyWith {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) : ℝ :=
  matrixDispersionEntropyWith (D.adjMatrix ℝ) X F m L

/-- Definitional expansion of `Papers.arxiv_2303_18079.digraphDispersionEntropyWith`. -/
lemma digraphDispersionEntropyWith_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) :
    digraphDispersionEntropyWith D X F m L =
      matrixDispersionEntropyWith (D.adjMatrix ℝ) X F m L := by
  rfl

/-- Directed graph dispersion entropy $\mathrm{DE}_{\overrightarrow{G}}(\mathbf{X}, m, L, c)$
using the empirical NCDF class map `signalNcdfMap X c`. -/
noncomputable def digraphDispersionEntropy {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : V → ℝ) (m L c : ℕ) [NeZero c] : ℝ :=
  digraphDispersionEntropyWith D X (signalNcdfMap X c) m L

/-- Definitional expansion of `Papers.arxiv_2303_18079.digraphDispersionEntropy`. -/
lemma digraphDispersionEntropy_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    digraphDispersionEntropy D X m L c =
      digraphDispersionEntropyWith D X (signalNcdfMap X c) m L := by
  rfl

/-- `Papers.arxiv_2303_18079.matrixDispersionEntropyWith` is nonnegative. -/
theorem matrixDispersionEntropyWith_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) :
    0 ≤ matrixDispersionEntropyWith W X F m L :=
  normalizedPatternEntropy_nonneg _ _

/-- `Papers.arxiv_2303_18079.matrixDispersionEntropyWith` is at most `1`. -/
theorem matrixDispersionEntropyWith_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) :
    matrixDispersionEntropyWith W X F m L ≤ 1 :=
  normalizedPatternEntropy_le_one _ _

/-- `Papers.arxiv_2303_18079.matrixDispersionEntropyWith` lies in `[0, 1]`. -/
theorem matrixDispersionEntropyWith_mem_Icc {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) :
    matrixDispersionEntropyWith W X F m L ∈ Set.Icc 0 1 :=
  normalizedPatternEntropy_mem_Icc _ _

/-- `Papers.arxiv_2303_18079.matrixDispersionEntropy` is nonnegative. -/
theorem matrixDispersionEntropy_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    0 ≤ matrixDispersionEntropy W X m L c :=
  matrixDispersionEntropyWith_nonneg W X _ m L

/-- `Papers.arxiv_2303_18079.matrixDispersionEntropy` is at most `1`. -/
theorem matrixDispersionEntropy_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    matrixDispersionEntropy W X m L c ≤ 1 :=
  matrixDispersionEntropyWith_le_one W X _ m L

/-- `Papers.arxiv_2303_18079.matrixDispersionEntropy` lies in `[0, 1]`. -/
theorem matrixDispersionEntropy_mem_Icc {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    matrixDispersionEntropy W X m L c ∈ Set.Icc 0 1 :=
  matrixDispersionEntropyWith_mem_Icc W X _ m L

/-- `Papers.arxiv_2303_18079.digraphDispersionEntropyWith` is nonnegative. -/
theorem digraphDispersionEntropyWith_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) :
    0 ≤ digraphDispersionEntropyWith D X F m L :=
  matrixDispersionEntropyWith_nonneg (D.adjMatrix ℝ) X F m L

/-- `Papers.arxiv_2303_18079.digraphDispersionEntropyWith` is at most `1`. -/
theorem digraphDispersionEntropyWith_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) :
    digraphDispersionEntropyWith D X F m L ≤ 1 :=
  matrixDispersionEntropyWith_le_one (D.adjMatrix ℝ) X F m L

/-- `Papers.arxiv_2303_18079.digraphDispersionEntropyWith` lies in `[0, 1]`. -/
theorem digraphDispersionEntropyWith_mem_Icc {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) :
    digraphDispersionEntropyWith D X F m L ∈ Set.Icc 0 1 :=
  matrixDispersionEntropyWith_mem_Icc (D.adjMatrix ℝ) X F m L

/-- `Papers.arxiv_2303_18079.digraphDispersionEntropy` is nonnegative. -/
theorem digraphDispersionEntropy_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    0 ≤ digraphDispersionEntropy D X m L c :=
  digraphDispersionEntropyWith_nonneg D X _ m L

/-- `Papers.arxiv_2303_18079.digraphDispersionEntropy` is at most `1`. -/
theorem digraphDispersionEntropy_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    digraphDispersionEntropy D X m L c ≤ 1 :=
  digraphDispersionEntropyWith_le_one D X _ m L

/-- `Papers.arxiv_2303_18079.digraphDispersionEntropy` lies in `[0, 1]`. -/
theorem digraphDispersionEntropy_mem_Icc {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    digraphDispersionEntropy D X m L c ∈ Set.Icc 0 1 :=
  digraphDispersionEntropyWith_mem_Icc D X _ m L

/-- Explicit Step-5 negative-sum formula for `Papers.arxiv_2303_18079.digraphDispersionEntropy`:
$\mathrm{DE}_{\overrightarrow{G}}(\mathbf{X}, m, L, c) =
-\frac{1}{\log(c^m)} \sum_{\pi} p(\pi) \log p(\pi)$ over the active vertex set $V^*$. -/
theorem digraphDispersionEntropy_eq_neg_sum {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    digraphDispersionEntropy D X m L c =
      -(∑ π : Fin m → Fin c,
          patternFreq (matrixPatternRow (D.adjMatrix ℝ) X (signalNcdfMap X c) m L)
            (activeVertices (D.adjMatrix ℝ) m L) π *
          Real.log (patternFreq (matrixPatternRow (D.adjMatrix ℝ) X (signalNcdfMap X c) m L)
            (activeVertices (D.adjMatrix ℝ) m L) π)) /
        Real.log ((c : ℝ) ^ m) := by
  rw [digraphDispersionEntropy_def, digraphDispersionEntropyWith_def,
    matrixDispersionEntropyWith_def, normalizedPatternEntropy_eq_neg_sum]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- On any matrix `W`, `matrixDispersionEntropyWith` of a constant signal vanishes. -/
theorem matrixDispersionEntropyWith_const {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (a : ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) :
    matrixDispersionEntropyWith W (Function.const V a) F m L = 0 := by
  rw [matrixDispersionEntropyWith_def]
  exact normalizedPatternEntropy_eq_zero_of_const (π := fun _ : Fin m ↦ F a) fun i hi ↦
    matrixPatternRow_const_of_mem_activeVertices hi a F

/-- On any matrix `W`, `matrixDispersionEntropy` of a constant signal vanishes. -/
theorem matrixDispersionEntropy_const {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (a : ℝ) (m L c : ℕ) [NeZero c] :
    matrixDispersionEntropy W (Function.const V a) m L c = 0 :=
  matrixDispersionEntropyWith_const W a _ m L

/-- On any digraph `D`, `digraphDispersionEntropyWith` of a constant signal vanishes. -/
theorem digraphDispersionEntropyWith_const {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (a : ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) :
    digraphDispersionEntropyWith D (Function.const V a) F m L = 0 :=
  matrixDispersionEntropyWith_const (D.adjMatrix ℝ) a F m L

/-- On any digraph `D`, `digraphDispersionEntropy` of a constant signal vanishes. -/
theorem digraphDispersionEntropy_const {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (a : ℝ) (m L c : ℕ) [NeZero c] :
    digraphDispersionEntropy D (Function.const V a) m L c = 0 :=
  digraphDispersionEntropyWith_const D a _ m L

/-- When `(activeVertices W m L).Nonempty`, `1 ≤ m`, and `2 ≤ c`,
`matrixDispersionEntropyWith` vanishes if and only if all active vertices share the same
dispersion pattern row. -/
theorem matrixDispersionEntropyWith_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c) {m : ℕ} (hm : 1 ≤ m)
    (hc : 2 ≤ c) (L : ℕ) (hact : (activeVertices W m L).Nonempty) :
    matrixDispersionEntropyWith W X F m L = 0 ↔
      ∃ π : Fin m → Fin c,
        ∀ v ∈ activeVertices W m L, matrixPatternRow W X F m L v = π := by
  rw [matrixDispersionEntropyWith_def]
  exact normalizedPatternEntropy_eq_zero_iff hact (two_le_card_pattern hm hc)

/-- When `(activeVertices W m L).Nonempty`, `1 ≤ m`, and `2 ≤ c`,
`matrixDispersionEntropyWith` equals `1` if and only if every dispersion pattern occurs on
`activeVertices W m L` with uniform frequency `(c ^ m)⁻¹`. -/
theorem matrixDispersionEntropyWith_eq_one_iff {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c) {m : ℕ} (hm : 1 ≤ m)
    (hc : 2 ≤ c) (L : ℕ) (hact : (activeVertices W m L).Nonempty) :
    matrixDispersionEntropyWith W X F m L = 1 ↔
      ∀ π : Fin m → Fin c,
        patternFreq (matrixPatternRow W X F m L) (activeVertices W m L) π =
          ((c : ℝ) ^ m)⁻¹ := by
  rw [matrixDispersionEntropyWith_def,
    normalizedPatternEntropy_eq_one_iff hact (two_le_card_pattern hm hc)]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- Reindexing `W` by `e : V ≃ U` preserves `matrixDispersionEntropyWith` along pulled-back
signals `X ∘ e`. -/
theorem matrixDispersionEntropyWith_reindex {V U : Type*} [Fintype V] [Fintype U] [DecidableEq V]
    [DecidableEq U] (e : V ≃ U) (W : Matrix V V ℝ) (X : U → ℝ) {c : ℕ} (F : ℝ → Fin c)
    (m L : ℕ) :
    matrixDispersionEntropyWith (W.reindex e e) X F m L =
      matrixDispersionEntropyWith W (X ∘ e) F m L := by
  rw [matrixDispersionEntropyWith_def, matrixDispersionEntropyWith_def, activeVertices_reindex]
  have hcomp :
      matrixPatternRow (W.reindex e e) X F m L ∘ e.toEmbedding =
        matrixPatternRow W (X ∘ e) F m L := by
    funext v
    rw [Function.comp_apply, Equiv.coe_toEmbedding, matrixPatternRow_reindex, e.symm_apply_apply]
  exact normalizedPatternEntropy_map_finset e.toEmbedding hcomp (activeVertices W m L)

/-- Reindexing `W` by `e : V ≃ U` preserves `matrixDispersionEntropy` along pulled-back signals
`X ∘ e`. -/
theorem matrixDispersionEntropy_reindex {V U : Type*} [Fintype V] [Fintype U] [DecidableEq V]
    [DecidableEq U] (e : V ≃ U) (W : Matrix V V ℝ) (X : U → ℝ) (m L c : ℕ) [NeZero c] :
    matrixDispersionEntropy (W.reindex e e) X m L c =
      matrixDispersionEntropy W (X ∘ e) m L c := by
  rw [matrixDispersionEntropy_def, matrixDispersionEntropy_def,
    matrixDispersionEntropyWith_reindex e]
  have hmap : signalNcdfMap X c = signalNcdfMap (X ∘ e) c :=
    funext fun x ↦ (signalNcdfMap_comp_equiv e X c x).symm
  rw [hmap]

private lemma digraph_iso_reindex_adjMatrix {V U : Type*} {D₁ : Digraph V} {D₂ : Digraph U}
    (e : D₁.Iso D₂) : (D₁.adjMatrix ℝ).reindex e.toEquiv e.toEquiv = D₂.adjMatrix ℝ := by
  classical
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Digraph.adjMatrix_apply,
    Digraph.adjMatrix_apply]
  have hadj : D₁.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) ↔ D₂.Adj u v := by
    rw [← e.map_rel_iff]
    change D₂.Adj (e.toEquiv (e.toEquiv.symm u)) (e.toEquiv (e.toEquiv.symm v)) ↔ D₂.Adj u v
    simp only [e.toEquiv.apply_symm_apply]
  simp only [hadj]

/-- Invariance of `digraphDispersionEntropyWith` under digraph isomorphism `e : D₁.Iso D₂`. -/
theorem Digraph.Iso.digraphDispersionEntropyWith_eq {V U : Type*} [Fintype V] [Fintype U]
    [DecidableEq V] [DecidableEq U] {D₁ : Digraph V} {D₂ : Digraph U} (e : D₁.Iso D₂)
    (X : U → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) :
    digraphDispersionEntropyWith D₂ X F m L = digraphDispersionEntropyWith D₁ (X ∘ e) F m L := by
  rw [digraphDispersionEntropyWith_def, digraphDispersionEntropyWith_def,
    ← digraph_iso_reindex_adjMatrix e]
  exact matrixDispersionEntropyWith_reindex e.toEquiv (D₁.adjMatrix ℝ) X F m L

/-- Invariance of `digraphDispersionEntropy` under digraph isomorphism `e : D₁.Iso D₂`. -/
theorem Digraph.Iso.digraphDispersionEntropy_eq {V U : Type*} [Fintype V] [Fintype U]
    [DecidableEq V] [DecidableEq U] {D₁ : Digraph V} {D₂ : Digraph U} (e : D₁.Iso D₂)
    (X : U → ℝ) (m L c : ℕ) [NeZero c] :
    digraphDispersionEntropy D₂ X m L c = digraphDispersionEntropy D₁ (X ∘ e) m L c := by
  rw [digraphDispersionEntropy_def, digraphDispersionEntropy_def,
    Digraph.Iso.digraphDispersionEntropyWith_eq e]
  have hmap : signalNcdfMap X c = signalNcdfMap (X ∘ e) c :=
    funext fun x ↦ (signalNcdfMap_comp_equiv e.toEquiv X c x).symm
  rw [hmap]

end MatrixAndDirectedDispersionEntropy

/-! ### 4. Consistency of Directed and Undirected Dispersion Entropy -/

section UndirectedDirectedConsistency

/-- On any simple graph `G` without isolated vertices, `digraphDispersionEntropyWith` of the
bidirected digraph `G.toDigraph` agrees with `graphDispersionEntropyWith G`. -/
theorem digraphDispersionEntropyWith_toDigraph_eq_of_not_isIsolated {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ∀ v : V, ¬ G.IsIsolated v)
    (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) :
    digraphDispersionEntropyWith G.toDigraph X F m L = graphDispersionEntropyWith G X F m L := by
  rw [digraphDispersionEntropyWith_def, matrixDispersionEntropyWith_def,
    graphDispersionEntropyWith_def, toDigraph_adjMatrix,
    activeVertices_simpleGraph_eq_univ_of_not_isIsolated hG m L]

/-- On any simple graph `G` without isolated vertices, `digraphDispersionEntropy` of `G.toDigraph`
agrees with `graphDispersionEntropy G`. -/
theorem digraphDispersionEntropy_toDigraph_eq_of_not_isIsolated {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ∀ v : V, ¬ G.IsIsolated v)
    (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    digraphDispersionEntropy G.toDigraph X m L c = graphDispersionEntropy G X m L c :=
  digraphDispersionEntropyWith_toDigraph_eq_of_not_isIsolated hG X (signalNcdfMap X c) m L

/-- On any simple graph `G` satisfying `G.HasNoIsolatedVertices`, `digraphDispersionEntropyWith`
of the bidirected digraph `G.toDigraph` agrees with `graphDispersionEntropyWith G`. -/
theorem digraphDispersionEntropyWith_toDigraph_eq {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices)
    (X : V → ℝ) {c : ℕ} (F : ℝ → Fin c) (m L : ℕ) :
    digraphDispersionEntropyWith G.toDigraph X F m L = graphDispersionEntropyWith G X F m L :=
  digraphDispersionEntropyWith_toDigraph_eq_of_not_isIsolated
    ((not_isIsolated_iff_hasNoIsolatedVertices G).mpr hG) X F m L

/-- On any simple graph `G` satisfying `G.HasNoIsolatedVertices`, `digraphDispersionEntropy` of
`G.toDigraph` agrees with `graphDispersionEntropy G`. -/
theorem digraphDispersionEntropy_toDigraph_eq {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices)
    (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    digraphDispersionEntropy G.toDigraph X m L c = graphDispersionEntropy G X m L c :=
  digraphDispersionEntropyWith_toDigraph_eq hG X (signalNcdfMap X c) m L

/-- On any connected simple graph `G` on a nontrivial finite vertex type,
`digraphDispersionEntropy G.toDigraph` coincides with `graphDispersionEntropy G`. -/
theorem digraphDispersionEntropy_toDigraph_eq_of_connected {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (X : V → ℝ) (m L c : ℕ) [NeZero c] :
    digraphDispersionEntropy G.toDigraph X m L c = graphDispersionEntropy G X m L c :=
  digraphDispersionEntropy_toDigraph_eq_of_not_isIsolated
    (fun v ↦ hG.preconnected.not_isIsolated v) X m L c

end UndirectedDirectedConsistency

/-! ### 5. Non-Vacuity Witness on `C₄` -/

section Witnesses

private lemma cycleFour_adj_iff (i j : Fin 4) :
    (SimpleGraph.cycleGraph 4).Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 3)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
        (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 0 ∨ j = 2)) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma cycleFour_walkRowSum_one (i : Fin 4) :
    walkRowSum (SimpleGraph.cycleGraph 4 |>.adjMatrix ℝ) 1 i = 2 := by
  rw [walkRowSum_one, Fin.sum_univ_four]
  fin_cases i <;>
    simp [SimpleGraph.adjMatrix_apply, cycleFour_adj_iff] <;>
    norm_num

private lemma cycleFour_embeddingCol_one (i : Fin 4) :
    embeddingCol (SimpleGraph.cycleGraph 4 |>.adjMatrix ℝ) ![0, 1, 2, 3] 1 1 i =
      if i = 0 ∨ i = 2 then 2 else 1 := by
  rw [embeddingCol_apply, one_mul, pow_one, cycleFour_walkRowSum_one, Fin.sum_univ_four]
  fin_cases i <;>
    simp [SimpleGraph.adjMatrix_apply, cycleFour_adj_iff] <;>
    norm_num

/-- Non-vacuity witness on `C₄` (`SimpleGraph.cycleGraph 4`) with signal `![0, 1, 2, 3]`:
exhibits a connected nontrivial simple graph and nonconstant signal with `0 < signalStd X`,
`activeVertices = Finset.univ`, `digraphDispersionEntropy G.toDigraph = graphDispersionEntropy G`,
and `0 < graphDispersionEntropy G X 2 1 2 ≤ 1`. -/
theorem exists_cycleFour_dispersionEntropy_witness :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (X : Fin 4 → ℝ),
      G.Connected ∧
      0 < signalStd X ∧
      activeVertices (G.adjMatrix ℝ) 2 1 = Finset.univ ∧
      digraphDispersionEntropy G.toDigraph X 2 1 2 = graphDispersionEntropy G X 2 1 2 ∧
      0 < graphDispersionEntropy G X 2 1 2 ∧
      graphDispersionEntropy G X 2 1 2 ≤ 1 := by
  let G := SimpleGraph.cycleGraph 4
  let X : Fin 4 → ℝ := ![0, 1, 2, 3]
  have hconn : G.Connected := SimpleGraph.connected_cycleGraph_add_one (n := 3)
  have hmean : signalMean X = 3 / 2 := by
    rw [signalMean_def]
    norm_num [X, Fin.sum_univ_four]
  have hstd : 0 < signalStd X := (signalStd_pos_iff X).mpr ⟨0, 1, by norm_num [X]⟩
  have hact : activeVertices (G.adjMatrix ℝ) 2 1 = Finset.univ :=
    activeVertices_simpleGraph_eq_univ_of_connected hconn 2 1
  have hcons : digraphDispersionEntropy G.toDigraph X 2 1 2 = graphDispersionEntropy G X 2 1 2 :=
    digraphDispersionEntropy_toDigraph_eq_of_connected hconn X 2 1 2
  let f : Fin 4 → Fin 2 → Fin 2 := ![ ![0, 1], ![0, 0], ![1, 1], ![1, 0] ]
  have hf : ∀ v : Fin 4,
      matrixPatternRow (G.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1 v = f v := by
    intro v
    fin_cases v <;>
      · funext k
        rw [matrixPatternRow_apply, embeddingRow_apply]
        fin_cases k
        · rw [embeddingCol_zero]
          first
          | exact signalNcdfMap_two_lt_mean hstd _ (by rw [hmean]; norm_num [X])
          | exact signalNcdfMap_two_ge_mean hstd _ (by rw [hmean]; norm_num [X])
        · rw [cycleFour_embeddingCol_one]
          first
          | exact signalNcdfMap_two_lt_mean hstd _ (by rw [hmean]; norm_num)
          | exact signalNcdfMap_two_ge_mean hstd _ (by rw [hmean]; norm_num)
  have hde_one : graphDispersionEntropy G X 2 1 2 = 1 := by
    rw [graphDispersionEntropy_def,
      graphDispersionEntropyWith_eq_one_iff G X (signalNcdfMap X 2) (by norm_num) (by norm_num) 1]
    intro π
    have hcard :
        (Finset.univ.filter fun v : Fin 4 ↦
          matrixPatternRow (G.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1 v = π).card = 1 := by
      simp_rw [hf]
      obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, π = ![a, b] :=
        ⟨π 0, π 1, funext fun k ↦ by fin_cases k <;> rfl⟩
      fin_cases a <;> fin_cases b <;> decide
    rw [patternFreq_def, hcard, Finset.card_univ, Fintype.card_fin]
    norm_num
  exact ⟨G, inferInstance, X, hconn, hstd, hact, hcons, by rw [hde_one]; norm_num,
    by rw [hde_one]⟩

private lemma cycleFour_embeddingCol_one_interior (i : Fin 4) :
    embeddingCol (SimpleGraph.cycleGraph 4 |>.adjMatrix ℝ) ![0, 0, 0, 4] 1 1 i =
      if i = 0 ∨ i = 2 then 2 else 0 := by
  rw [embeddingCol_apply, one_mul, pow_one, cycleFour_walkRowSum_one, Fin.sum_univ_four]
  fin_cases i <;>
    simp [SimpleGraph.adjMatrix_apply, cycleFour_adj_iff] <;>
    norm_num

/-- Strict interior non-vacuity witness on `C₄` (`SimpleGraph.cycleGraph 4`) with signal
`![0, 0, 0, 4]`: exhibits `0 < graphDispersionEntropy G X 2 1 2 < 1`. -/
theorem exists_cycleFour_strict_interior_witness :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (X : Fin 4 → ℝ),
      G.Connected ∧
      0 < signalStd X ∧
      0 < graphDispersionEntropy G X 2 1 2 ∧
      graphDispersionEntropy G X 2 1 2 < 1 := by
  let G := SimpleGraph.cycleGraph 4
  let X : Fin 4 → ℝ := ![0, 0, 0, 4]
  have hconn : G.Connected := SimpleGraph.connected_cycleGraph_add_one (n := 3)
  have hmean : signalMean X = 1 := by
    rw [signalMean_def]
    norm_num [X, Fin.sum_univ_four]
  have hstd : 0 < signalStd X := (signalStd_pos_iff X).mpr ⟨0, 3, by norm_num [X]⟩
  have hmem := graphDispersionEntropy_mem_Icc G X 2 1 2
  have hne_zero : graphDispersionEntropy G X 2 1 2 ≠ 0 := by
    rw [ne_eq, graphDispersionEntropy_def,
      graphDispersionEntropyWith_eq_zero_iff G X (signalNcdfMap X 2) (m := 2)
        (by norm_num) (by norm_num) 1]
    rintro ⟨π, hπ⟩
    have h01 : matrixPatternRow (G.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1 0 1 = 1 := by
      rw [matrixPatternRow_apply, embeddingRow_apply, Fin.val_one,
        cycleFour_embeddingCol_one_interior]
      exact signalNcdfMap_two_ge_mean hstd _ (by rw [hmean]; norm_num)
    have h11 : matrixPatternRow (G.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1 1 1 = 0 := by
      rw [matrixPatternRow_apply, embeddingRow_apply, Fin.val_one,
        cycleFour_embeddingCol_one_interior]
      exact signalNcdfMap_two_lt_mean hstd _ (by rw [hmean]; norm_num)
    have heq : (0 : Fin 2) = 1 := by
      calc
        (0 : Fin 2) = matrixPatternRow (G.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1 1 1 := h11.symm
        _ = π 1 := by rw [hπ 1]
        _ = matrixPatternRow (G.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1 0 1 := by rw [hπ 0]
        _ = 1 := h01
    exact Fin.zero_ne_one heq
  have hne_one : graphDispersionEntropy G X 2 1 2 ≠ 1 := by
    rw [ne_eq, graphDispersionEntropy_def,
      graphDispersionEntropyWith_eq_one_iff G X (signalNcdfMap X 2) (m := 2)
        (by norm_num) (by norm_num) 1]
    intro hunif
    have havoid :
        ∀ v ∈ (Finset.univ : Finset (Fin 4)),
          matrixPatternRow (G.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1 v ≠ ![1, 1] := by
      intro v _ hv
      have hv0 := congrFun hv 0
      have hv1 := congrFun hv 1
      rw [matrixPatternRow_apply, embeddingRow_apply] at hv0 hv1
      by_cases hv3 : v = 3
      · subst hv3
        rw [Fin.val_one, cycleFour_embeddingCol_one_interior,
          signalNcdfMap_two_lt_mean hstd _ (by rw [hmean]; norm_num)] at hv1
        exact Fin.zero_ne_one hv1
      · have hlt : X v < signalMean X := by
          rw [hmean]; fin_cases v <;> first | exact absurd rfl hv3 | norm_num [X]
        rw [Fin.val_zero, embeddingCol_zero, signalNcdfMap_two_lt_mean hstd (X v) hlt] at hv0
        exact Fin.zero_ne_one hv0
    have hfreq0 :
        patternFreq (matrixPatternRow (G.adjMatrix ℝ) X (signalNcdfMap X 2) 2 1) Finset.univ
          ![1, 1] = 0 :=
      (patternFreq_eq_zero_iff _ Finset.univ_nonempty ![1, 1]).mpr havoid
    have hfreq1 := hunif ![1, 1]
    rw [hfreq0] at hfreq1
    norm_num at hfreq1
  exact ⟨G, inferInstance, X, hconn, hstd, lt_of_le_of_ne hmem.1 hne_zero.symm,
    lt_of_le_of_ne hmem.2 hne_one⟩

end Witnesses

end Papers.arxiv_2303_18079
