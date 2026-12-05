module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Khodabandehlou, Christian Maes,
   Karel Netočný, "On the Poisson equation for nonreversible Markov jump processes",
   arXiv:2310.19219 (v1), https://arxiv.org/abs/2310.19219, DOI:
   https://doi.org/10.1063/5.0184909. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Directed
public import PaperLib.Combinatorics.MatrixTree.DirectedForest
public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import Papers.arxiv_2310_19219.SetupAndGenerator

/-!
# Kirchhoff Spanning-Tree Formula and Constructive Edge-Swap Tree Markov Chain

This module formalizes the directed spanning-tree representation of the stationary distribution of
a finite irreducible continuous-time Markov jump process, its constructive edge-swap proof via the
ensemble of rooted spanning trees, and the identity between the backward generator and the negated
out-degree Laplacian matrix of the weighted jump digraph:

## Main declarations

1. **Canonical weighted jump digraph and generator–Laplacian identity**:
   `JumpArc`, `rateDigraph`, `arcWeight`, `outLaplacianMatrix_rateDigraph`,
   `backwardGenerator_eq_neg_outLaplacianMatrix`.
2. **Rooted spanning trees, tree weights, and forest dimension one**:
   `RootedSpanningTree`, `spanningTreeWeight`, `vertexTreeWeight`, `totalTreeWeight`,
   `max_spanningTreeWeight_le_totalTreeWeight`, `nonempty_rootedSpanningTree`,
   `inForestDim_rateDigraph_eq_one`, `vertexTreeWeight_pos`, `totalTreeWeight_pos`.
3. **Constructive tree-grafting bijection, reversible tree ensemble chain, and Kirchhoff formula**:
   `outArcOfTree`, `outNeighborOfTree`, `graftSpanningTree`, `cycleEntryArc`,
   `ungraftSpanningTree`, `graftEquiv`, `AllRootedSpanningTrees`, `treeStationaryDist`,
   `treePullRate`, `treePushRate`, `treeEnsembleRates`, `treeStationaryDist_mul_treePullRate`,
   `isReversibleMeasure_treeEnsembleRates`, `sum_vertexTreeWeight_mul_rate`,
   `vertexTreeWeight_vecMul_backwardGenerator`, `stationaryDist_eq_vertexTreeWeight_div`,
   `eq_vertexTreeWeight_div_iff_stationary`.

All results are proved under standard Lean axioms.

## Source correspondence

`version1.tex` (`arXiv:2310.19219v1`):
- Section IV.A (`\label{seckir}`, lines 534–553), Proposition IV.1 (`\label{prokir}`,
  `\eqref{kir}`): `RootedSpanningTree`, `spanningTreeWeight`, `vertexTreeWeight`,
  `totalTreeWeight`, `stationaryDist_eq_vertexTreeWeight_div`,
  `eq_vertexTreeWeight_div_iff_stationary`.
- Section V (line 819, lower bound `W ≥ max_{T, x} w(T_x)`):
  `spanningTreeWeight_le_vertexTreeWeight`, `vertexTreeWeight_le_totalTreeWeight`,
  `max_spanningTreeWeight_le_totalTreeWeight`.
- Appendix A (`\label{rki}`, lines 828–850, Fig. 5 `\label{kirtree}`):
  `outArcOfTree`, `outNeighborOfTree`, `graftSpanningTree`,
  `spanningTreeWeight_div_eq_graftSpanningTree_div`, `graftEquiv`, `AllRootedSpanningTrees`,
  `treePullRate`, `treePushRate`, `treeEnsembleRates`, `treeStationaryDist_mul_treePullRate`,
  `isReversibleMeasure_treeEnsembleRates`, `sum_vertexTreeWeight_mul_rate`,
  `sum_vertexTreeWeight_master_eq`, `vertexTreeWeight_vecMul_backwardGenerator`.
- Appendix B.1 (`\label{Laplacian}`, `\eqref{lapla}`, lines 853–862, `L = -ℒ`):
  `outLaplacianMatrix_rateDigraph`, `backwardGenerator_eq_neg_outLaplacianMatrix`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2310_19219

/-! ### 1. Canonical directed multigraph of a jump rate system and Laplacian identity -/

section RateDigraph

variable {K : Type*}

/-- Distinctness `u ≠ v` from adjacency `(supportDigraph k).Adj u v`. -/
theorem supportDigraph_ne {k : K → K → ℝ} {u v : K} (h : (supportDigraph k).Adj u v) :
    u ≠ v := by
  exact ((supportDigraph_adj k u v).mp h).1

/-- Strict rate positivity `0 < k u v` from adjacency `(supportDigraph k).Adj u v`. -/
theorem supportDigraph_rate_pos {k : K → K → ℝ} {u v : K} (h : (supportDigraph k).Adj u v) :
    0 < k u v := by
  exact ((supportDigraph_adj k u v).mp h).2

private lemma supportAdj_mk {k : K → K → ℝ} {u v : K} (hne : u ≠ v) (hpos : 0 < k u v) :
    (supportDigraph k).Adj u v :=
  (supportDigraph_adj k u v).mpr ⟨hne, hpos⟩

/-- Positive-rate directed jump arcs `(x, y)` (`x ≠ y` and `0 < k x y`) in `supportDigraph k`. -/
abbrev JumpArc (k : K → K → ℝ) : Type _ :=
  {p : K × K // (supportDigraph k).Adj p.1 p.2}

/-- Definitional expansion of `JumpArc`. -/
theorem jumpArc_def (k : K → K → ℝ) :
    JumpArc k = {p : K × K // (supportDigraph k).Adj p.1 p.2} := by rfl

/-- Finite-type instance on `JumpArc k` when `K` is finite. -/
noncomputable instance instFintypeJumpArc [Fintype K] (k : K → K → ℝ) : Fintype (JumpArc k) :=
  @Subtype.fintype (K × K) (fun p ↦ (supportDigraph k).Adj p.1 p.2)
    (Classical.decPred _) inferInstance

/-- Canonical simple loopless `DirectedMultigraph` induced by jump rates `k : K → K → ℝ`. -/
def rateDigraph (k : K → K → ℝ) : DirectedMultigraph K (JumpArc k) where
  src e := e.1.1
  tgt e := e.1.2

/-- Definitional expansion of `rateDigraph`. -/
theorem rateDigraph_def (k : K → K → ℝ) :
    rateDigraph k = ⟨fun e ↦ e.1.1, fun e ↦ e.1.2⟩ := by rfl

/-- Source vertex of an arc in `rateDigraph k`. -/
@[simp, grind =] theorem rateDigraph_src (k : K → K → ℝ) (e : JumpArc k) :
    (rateDigraph k).src e = e.1.1 := by rfl

/-- Target vertex of an arc in `rateDigraph k`. -/
@[simp, grind =] theorem rateDigraph_tgt (k : K → K → ℝ) (e : JumpArc k) :
    (rateDigraph k).tgt e = e.1.2 := by rfl

/-- Every arc in `rateDigraph k` has distinct source and target. -/
theorem rateDigraph_src_ne_tgt (k : K → K → ℝ) (e : JumpArc k) :
    (rateDigraph k).src e ≠ (rateDigraph k).tgt e := by
  exact supportDigraph_ne e.2

/-- `rateDigraph k` is loopless. -/
theorem isLoopless_rateDigraph (k : K → K → ℝ) : (rateDigraph k).IsLoopless := by
  exact (DirectedMultigraph.isLoopless_def (rateDigraph k)).mpr (rateDigraph_src_ne_tgt k)

/-- Every arc of `rateDigraph k` witnesses adjacency in `supportDigraph k`. -/
theorem adj_supportDigraph_rateDigraph (k : K → K → ℝ) (e : JumpArc k) :
    (supportDigraph k).Adj ((rateDigraph k).src e) ((rateDigraph k).tgt e) := by
  exact e.2

/-- Arcs in `rateDigraph k` are uniquely determined by their endpoint pair (`rateDigraph k` has no
parallel arcs). -/
theorem inj_endpoints_rateDigraph {k : K → K → ℝ} {e₁ e₂ : JumpArc k} (h : e₁.1 = e₂.1) :
    e₁ = e₂ := by
  exact Subtype.ext h

/-- Two arcs in `rateDigraph k` with equal sources and equal targets are equal. -/
theorem eq_of_src_eq_of_tgt_eq_rateDigraph {k : K → K → ℝ} {e₁ e₂ : JumpArc k}
    (hs : (rateDigraph k).src e₁ = (rateDigraph k).src e₂)
    (ht : (rateDigraph k).tgt e₁ = (rateDigraph k).tgt e₂) : e₁ = e₂ := by
  exact Subtype.ext (Prod.ext hs ht)

/-- Positive jump-rate weight `k(u, v)` assigned to an arc `e = (u, v) : JumpArc k`. -/
def arcWeight (k : K → K → ℝ) (e : JumpArc k) : ℝ :=
  k e.1.1 e.1.2

/-- Unapplied definitional expansion of `arcWeight`. -/
theorem arcWeight_def (k : K → K → ℝ) :
    arcWeight k = fun e : JumpArc k ↦ k e.1.1 e.1.2 := by rfl

/-- Pointwise evaluation of `arcWeight`. -/
@[simp, grind =] theorem arcWeight_apply (k : K → K → ℝ) (e : JumpArc k) :
    arcWeight k e = k e.1.1 e.1.2 := by rfl

/-- Every arc in `JumpArc k` has strictly positive weight `0 < arcWeight k e`. -/
theorem arcWeight_pos (k : K → K → ℝ) (e : JumpArc k) : 0 < arcWeight k e := by
  exact supportDigraph_rate_pos e.2

/-- Every arc in `JumpArc k` has nonnegative weight `0 ≤ arcWeight k e`. -/
theorem arcWeight_nonneg (k : K → K → ℝ) (e : JumpArc k) : 0 ≤ arcWeight k e := by
  exact (arcWeight_pos k e).le

private lemma sum_outEdges_filter_tgt_rateDigraph [Fintype K] [DecidableEq K]
    {k : K → K → ℝ} (hk : ∀ u v, u ≠ v → 0 ≤ k u v) {u v : K} (huv : u ≠ v) :
    ∑ e ∈ ((rateDigraph k).outEdges u).filter (fun e ↦ (rateDigraph k).tgt e = v),
      arcWeight k e = k u v := by
  by_cases hpos : 0 < k u v
  · have hadj : (supportDigraph k).Adj u v := supportAdj_mk huv hpos
    let e₀ : JumpArc k := ⟨(u, v), hadj⟩
    have hfilter : ((rateDigraph k).outEdges u).filter (fun e ↦ (rateDigraph k).tgt e = v) =
        {e₀} := by
      ext e
      simp only [Finset.mem_filter, DirectedMultigraph.mem_outEdges, rateDigraph_src,
        rateDigraph_tgt, Finset.mem_singleton]
      exact ⟨fun ⟨hs, ht⟩ ↦ Subtype.ext (Prod.ext hs ht), fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
    rw [hfilter, Finset.sum_singleton, arcWeight_apply]
  · have hzero : k u v = 0 := le_antisymm (not_lt.mp hpos) (hk u v huv)
    have hempty : ((rateDigraph k).outEdges u).filter (fun e ↦ (rateDigraph k).tgt e = v) =
        ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      simp only [Finset.mem_filter, DirectedMultigraph.mem_outEdges, rateDigraph_src,
        rateDigraph_tgt] at he
      exact hpos (he.1 ▸ he.2 ▸ supportDigraph_rate_pos e.2)
    rw [hempty, Finset.sum_empty, hzero]

private lemma sum_outEdges_arcWeight_eq_sum_erase [Fintype K] [DecidableEq K]
    {k : K → K → ℝ} (hk : ∀ u v, u ≠ v → 0 ≤ k u v) (u : K) :
    ∑ e ∈ (rateDigraph k).outEdges u, arcWeight k e = ∑ v ∈ Finset.univ.erase u, k u v := by
  have hpart : ∑ v ∈ Finset.univ.erase u,
      ∑ e ∈ ((rateDigraph k).outEdges u).filter (fun e ↦ (rateDigraph k).tgt e = v),
        arcWeight k e = ∑ e ∈ (rateDigraph k).outEdges u, arcWeight k e := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_filter, DirectedMultigraph.mem_outEdges, rateDigraph_src, rateDigraph_tgt]
      exact ⟨fun ⟨v, _, hs, _⟩ ↦ hs,
        fun hs ↦ ⟨e.1.2, (hs ▸ supportDigraph_ne e.2).symm, hs, rfl⟩⟩
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [Finset.mem_filter] at he₁ he₂
      exact hne (he₁.2.symm.trans he₂.2)
  rw [← hpart]
  exact Finset.sum_congr rfl fun v hv ↦
    sum_outEdges_filter_tgt_rateDigraph hk (Finset.ne_of_mem_erase hv).symm

/-- Out-degree Laplacian identity: for irreducible jump rates `k`, the out-degree Laplacian matrix
of `(rateDigraph k, arcWeight k)` equals `-backwardGenerator k`. -/
theorem outLaplacianMatrix_rateDigraph [Fintype K] [DecidableEq K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) :
    (rateDigraph k).outLaplacianMatrix (arcWeight k) = -backwardGenerator k := by
  ext u v
  rw [DirectedMultigraph.outLaplacianMatrix_apply, Matrix.neg_apply]
  split_ifs with huv
  · subst huv
    have hempty : ((rateDigraph k).outEdges u).filter (fun e ↦ (rateDigraph k).tgt e = u) =
        ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      simp only [Finset.mem_filter, DirectedMultigraph.mem_outEdges, rateDigraph_src,
        rateDigraph_tgt] at he
      exact supportDigraph_ne e.2 (he.1.trans he.2.symm)
    rw [hempty, Finset.sum_empty, sub_zero,
      sum_outEdges_arcWeight_eq_sum_erase (fun a b _ ↦ hk.nonneg a b) u,
      backwardGenerator_apply_diag_erase, neg_neg]
  · rw [zero_sub,
      sum_outEdges_filter_tgt_rateDigraph (fun a b _ ↦ hk.nonneg a b) huv,
      backwardGenerator_apply_of_ne huv]

/-- Generator–Laplacian identity: `backwardGenerator k` is minus the out-degree Laplacian matrix
of `(rateDigraph k, arcWeight k)`. -/
theorem backwardGenerator_eq_neg_outLaplacianMatrix [Fintype K] [DecidableEq K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) :
    backwardGenerator k = -(rateDigraph k).outLaplacianMatrix (arcWeight k) := by
  rw [outLaplacianMatrix_rateDigraph hk, neg_neg]

end RateDigraph

/-! ### 2. Rooted spanning trees, tree weights, and forest dimension one -/

section SpanningTreeWeights

variable {K : Type*}

/-- The type of spanning trees of `rateDigraph k` rooted at `x : K` (directed in-arborescences
oriented toward `x`). -/
abbrev RootedSpanningTree (k : K → K → ℝ) (x : K) : Type _ :=
  {T : Finset (JumpArc k) // (rateDigraph k).IsInArborescence x T}

/-- Definitional expansion of `RootedSpanningTree`. -/
theorem rootedSpanningTree_def (k : K → K → ℝ) (x : K) :
    RootedSpanningTree k x =
      {T : Finset (JumpArc k) // (rateDigraph k).IsInArborescence x T} := by
  rfl

/-- Finite-type instance on `RootedSpanningTree k x` when `K` is finite. -/
noncomputable instance instFintypeRootedSpanningTree [Fintype K] (k : K → K → ℝ) (x : K) :
    Fintype (RootedSpanningTree k x) := by
  let _ : DecidableEq (JumpArc k) := Classical.decEq (JumpArc k)
  exact @Subtype.fintype (Finset (JumpArc k)) ((rateDigraph k).IsInArborescence x)
    (Classical.decPred _) inferInstance

/-- Product weight `w(T_x) = ∏_{e ∈ T_x} k(e)` of a spanning tree `T_x` rooted at `x`. -/
noncomputable def spanningTreeWeight (k : K → K → ℝ) {x : K} (T : RootedSpanningTree k x) : ℝ :=
  ∏ e ∈ T.1, arcWeight k e

/-- Unapplied definitional expansion of `spanningTreeWeight`. -/
theorem spanningTreeWeight_def (k : K → K → ℝ) (x : K) :
    spanningTreeWeight k (x := x) =
      fun T : RootedSpanningTree k x ↦ ∏ e ∈ T.1, arcWeight k e := by
  rfl

/-- Pointwise evaluation of `spanningTreeWeight`. -/
@[simp, grind =] theorem spanningTreeWeight_apply (k : K → K → ℝ) {x : K}
    (T : RootedSpanningTree k x) :
    spanningTreeWeight k T = ∏ e ∈ T.1, arcWeight k e := by rfl

/-- Strict positivity `0 < spanningTreeWeight k T` of every rooted spanning tree weight. -/
theorem spanningTreeWeight_pos (k : K → K → ℝ) {x : K} (T : RootedSpanningTree k x) :
    0 < spanningTreeWeight k T := by
  rw [spanningTreeWeight_apply]
  exact Finset.prod_pos fun e _ ↦ arcWeight_pos k e

/-- Nonnegativity `0 ≤ spanningTreeWeight k T` of every rooted spanning tree weight. -/
theorem spanningTreeWeight_nonneg (k : K → K → ℝ) {x : K} (T : RootedSpanningTree k x) :
    0 ≤ spanningTreeWeight k T := by
  exact (spanningTreeWeight_pos k T).le

/-- Sum `w(x) = ∑_{T_x} w(T_x)` of weights of all spanning trees rooted at `x : K`. -/
noncomputable def vertexTreeWeight [Fintype K] (k : K → K → ℝ) (x : K) : ℝ :=
  (rateDigraph k).arborescenceWeightSum (arcWeight k) x

/-- Unapplied definitional expansion of `vertexTreeWeight`. -/
theorem vertexTreeWeight_def [Fintype K] (k : K → K → ℝ) :
    vertexTreeWeight k =
      fun x : K ↦ (rateDigraph k).arborescenceWeightSum (arcWeight k) x := by
  rfl

/-- Pointwise evaluation of `vertexTreeWeight` as `arborescenceWeightSum`. -/
@[simp, grind =] theorem vertexTreeWeight_apply [Fintype K] (k : K → K → ℝ) (x : K) :
    vertexTreeWeight k x = (rateDigraph k).arborescenceWeightSum (arcWeight k) x := by rfl

/-- `vertexTreeWeight k x` equals the sum of `spanningTreeWeight k T` over all
`T : RootedSpanningTree k x`. -/
theorem vertexTreeWeight_eq_sum_rootedSpanningTree [Fintype K] (k : K → K → ℝ) (x : K) :
    vertexTreeWeight k x = ∑ T : RootedSpanningTree k x, spanningTreeWeight k T := by
  rw [vertexTreeWeight_apply, DirectedMultigraph.arborescenceWeightSum_def]
  symm
  refine Finset.sum_bij (fun (T : RootedSpanningTree k x) _ ↦ T.1) ?_ ?_ ?_ ?_
  · intro T _
    exact (@Finset.mem_filter _ ((rateDigraph k).IsInArborescence x)
      (Classical.decPred _) Finset.univ T.1).mpr ⟨Finset.mem_univ T.1, T.2⟩
  · intro T₁ _ T₂ _ h
    exact Subtype.ext h
  · intro S hS
    have hmem := (@Finset.mem_filter _ ((rateDigraph k).IsInArborescence x)
      (Classical.decPred _) Finset.univ S).mp hS
    exact ⟨⟨S, hmem.2⟩, Finset.mem_univ _, rfl⟩
  · intro T _
    exact spanningTreeWeight_apply k T

/-- Nonnegativity `0 ≤ vertexTreeWeight k x` at every vertex `x : K`. -/
theorem vertexTreeWeight_nonneg [Fintype K] (k : K → K → ℝ) (x : K) :
    0 ≤ vertexTreeWeight k x := by
  rw [vertexTreeWeight_eq_sum_rootedSpanningTree]
  exact Finset.sum_nonneg fun T _ ↦ spanningTreeWeight_nonneg k T

/-- Adjugate Matrix-Tree identity for `rateDigraph k`: every column `x` of the adjugate of
`(rateDigraph k).outLaplacianMatrix (arcWeight k)` equals `vertexTreeWeight k x`. -/
theorem adjugate_outLaplacianMatrix_rateDigraph [Fintype K] [DecidableEq K] (k : K → K → ℝ)
    (v x : K) :
    ((rateDigraph k).outLaplacianMatrix (arcWeight k)).adjugate v x =
      vertexTreeWeight k x := by
  rw [vertexTreeWeight_apply]
  exact (rateDigraph k).adjugate_outLaplacianMatrix (arcWeight k) v x

/-- Total spanning-tree weight `W = ∑_y w(y)` summed over all root vertices `y : K`. -/
noncomputable def totalTreeWeight [Fintype K] (k : K → K → ℝ) : ℝ :=
  ∑ y : K, vertexTreeWeight k y

/-- Definitional expansion of `totalTreeWeight`. -/
theorem totalTreeWeight_def [Fintype K] (k : K → K → ℝ) :
    totalTreeWeight k = ∑ y : K, vertexTreeWeight k y := by rfl

/-- Nonnegativity `0 ≤ totalTreeWeight k`. -/
theorem totalTreeWeight_nonneg [Fintype K] (k : K → K → ℝ) : 0 ≤ totalTreeWeight k := by
  rw [totalTreeWeight_def]
  exact Finset.sum_nonneg fun y _ ↦ vertexTreeWeight_nonneg k y

/-- Every rooted spanning tree weight `w(T_x)` is bounded above by `vertexTreeWeight k x`. -/
theorem spanningTreeWeight_le_vertexTreeWeight [Fintype K] (k : K → K → ℝ) {x : K}
    (T : RootedSpanningTree k x) :
    spanningTreeWeight k T ≤ vertexTreeWeight k x := by
  rw [vertexTreeWeight_eq_sum_rootedSpanningTree]
  exact Finset.single_le_sum (fun S _ ↦ spanningTreeWeight_nonneg k S) (Finset.mem_univ T)

/-- Every vertex tree weight `w(x)` is bounded above by `totalTreeWeight k`. -/
theorem vertexTreeWeight_le_totalTreeWeight [Fintype K] (k : K → K → ℝ) (x : K) :
    vertexTreeWeight k x ≤ totalTreeWeight k := by
  rw [totalTreeWeight_def]
  exact Finset.single_le_sum (fun y _ ↦ vertexTreeWeight_nonneg k y) (Finset.mem_univ x)

/-- Uniform lower bound on `totalTreeWeight k`: `W ≥ w(T_x)` for every root `x : K` and every
spanning tree `T : RootedSpanningTree k x`. -/
theorem max_spanningTreeWeight_le_totalTreeWeight [Fintype K] (k : K → K → ℝ) {x : K}
    (T : RootedSpanningTree k x) :
    spanningTreeWeight k T ≤ totalTreeWeight k := by
  exact (spanningTreeWeight_le_vertexTreeWeight k T).trans (vertexTreeWeight_le_totalTreeWeight k x)

private def hasSupportWalkLen (k : K → K → ℝ) (x : K) : ℕ → K → Prop
  | 0, u => u = x
  | n + 1, u => ∃ w : K, (supportDigraph k).Adj u w ∧ hasSupportWalkLen k x n w

private lemma exists_hasSupportWalkLen {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (v x : K) : ∃ n : ℕ, hasSupportWalkLen k x n v := by
  have hpath := hk.stronglyConnected v x
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | @head a b hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, b, hab, hn⟩

/-- For irreducible jump rates `k` on a finite state space `K`, every vertex `x : K` admits at
least one spanning tree rooted at `x` in `rateDigraph k`. -/
theorem nonempty_rootedSpanningTree [Finite K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (x : K) : Nonempty (RootedSpanningTree k x) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let dist : K → ℕ := fun v ↦ Nat.find (exists_hasSupportWalkLen hk v x)
  have hstep : ∀ v : {v : K // v ≠ x},
      ∃ w : K, (supportDigraph k).Adj v.1 w ∧ dist w < dist v.1 := by
    intro v
    have hspec : hasSupportWalkLen k x (dist v.1) v.1 :=
      Nat.find_spec (exists_hasSupportWalkLen hk v.1 x)
    rcases hp : dist v.1 with _ | m
    · rw [hp] at hspec; exact absurd hspec v.2
    · rw [hp] at hspec
      obtain ⟨w, hadj, hw⟩ := hspec
      exact ⟨w, hadj, Nat.lt_succ_of_le (Nat.find_min' (exists_hasSupportWalkLen hk w x) hw)⟩
  let φ : {v : K // v ≠ x} → JumpArc k := fun v ↦
    ⟨(v.1, (hstep v).choose), (hstep v).choose_spec.1⟩
  have hφ_acyc : (rateDigraph k).IsAcyclicChoice x φ := by
    rw [DirectedMultigraph.isAcyclicChoice_def]
    refine ⟨fun v ↦ rfl, fun v ↦ ?_⟩
    suffices ∀ n : ℕ, ∀ u : K, dist u = n →
        Relation.ReflTransGen
          (fun a b ↦ ∃ ha : a ≠ x, (rateDigraph k).tgt (φ ⟨a, ha⟩) = b) u x from
      this (dist v.1) v.1 rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hu
      by_cases hux : u = x
      · cases hux; exact Relation.ReflTransGen.refl
      · let w : K := (hstep ⟨u, hux⟩).choose
        have hlt : dist w < n := hu ▸ (hstep ⟨u, hux⟩).choose_spec.2
        exact Relation.ReflTransGen.head ⟨hux, rfl⟩ (ih (dist w) hlt w rfl)
  exact ⟨((rateDigraph k).inArborescenceEquivAcyclicChoice x).symm ⟨φ, hφ_acyc⟩⟩

/-- For irreducible jump rates `k` on a finite nonempty state space `K`, the minimum number of
directed tree components (`inForestDim`) of `rateDigraph k` equals `1`. -/
theorem inForestDim_rateDigraph_eq_one [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) :
    (rateDigraph k).inForestDim = 1 := by
  obtain ⟨x⟩ := ‹Nonempty K›
  obtain ⟨T, hT⟩ := nonempty_rootedSpanningTree hk x
  exact ((rateDigraph k).exists_isInArborescence_iff_inForestDim_eq_one).mp ⟨x, T, hT⟩

/-- Strict positivity `0 < vertexTreeWeight k x` at every state `x : K` under irreducible jump
rates. -/
theorem vertexTreeWeight_pos [Fintype K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (x : K) : 0 < vertexTreeWeight k x := by
  obtain ⟨T⟩ := nonempty_rootedSpanningTree hk x
  exact (spanningTreeWeight_pos k T).trans_le (spanningTreeWeight_le_vertexTreeWeight k T)

/-- Strict positivity `0 < totalTreeWeight k` of the normalizing denominator `W` under irreducible
jump rates on a finite nonempty state space. -/
theorem totalTreeWeight_pos [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) : 0 < totalTreeWeight k := by
  rw [totalTreeWeight_def]
  exact Finset.sum_pos (fun y _ ↦ vertexTreeWeight_pos hk y) Finset.univ_nonempty

/-- `totalTreeWeight k` is nonzero for irreducible jump rates on a finite nonempty state space. -/
theorem totalTreeWeight_ne_zero [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) : totalTreeWeight k ≠ 0 := by
  exact (totalTreeWeight_pos hk).ne'

end SpanningTreeWeights

/-! ### 3. Constructive edge-swap bijection, reversible tree chain, and Kirchhoff formula -/

section TreeGraftingAndKirchhoff

variable {K : Type*}

/-- Unique outgoing arc `(x, y')` in `T_y : RootedSpanningTree k y` from any non-root vertex
`x ≠ y`. -/
noncomputable def outArcOfTree {k : K → K → ℝ} {x y : K} (T : RootedSpanningTree k y)
    (hxy : x ≠ y) : JumpArc k :=
  (((DirectedMultigraph.isInArborescence_def (rateDigraph k) y T.1).mp T.2).2.1 x hxy).choose

/-- `outArcOfTree T hxy` belongs to the arc set `T.1`. -/
theorem outArcOfTree_mem {k : K → K → ℝ} {x y : K} (T : RootedSpanningTree k y) (hxy : x ≠ y) :
    outArcOfTree T hxy ∈ T.1 := by
  exact (((DirectedMultigraph.isInArborescence_def (rateDigraph k) y T.1).mp T.2).2.1 x
    hxy).choose_spec.1.1

/-- The source of `outArcOfTree T hxy` is `x`. -/
@[simp, grind =] theorem outArcOfTree_src {k : K → K → ℝ} {x y : K}
    (T : RootedSpanningTree k y) (hxy : x ≠ y) :
    (outArcOfTree T hxy).1.1 = x := by
  exact (((DirectedMultigraph.isInArborescence_def (rateDigraph k) y T.1).mp T.2).2.1 x
    hxy).choose_spec.1.2

/-- Uniqueness of `outArcOfTree T hxy` among arcs in `T.1` outgoing from `x`. -/
theorem outArcOfTree_unique {k : K → K → ℝ} {x y : K} {T : RootedSpanningTree k y}
    {hxy : x ≠ y} {e : JumpArc k} (he : e ∈ T.1) (hsrc : (rateDigraph k).src e = x) :
    e = outArcOfTree T hxy := by
  exact (((DirectedMultigraph.isInArborescence_def (rateDigraph k) y T.1).mp T.2).2.1 x
    hxy).choose_spec.2 e ⟨he, hsrc⟩

/-- Characterization of `outArcOfTree T hxy` by membership in `T.1` and source `x`. -/
theorem eq_outArcOfTree_iff {k : K → K → ℝ} {x y : K} (T : RootedSpanningTree k y)
    (hxy : x ≠ y) (e : JumpArc k) :
    e = outArcOfTree T hxy ↔ e ∈ T.1 ∧ (rateDigraph k).src e = x := by
  exact ⟨fun h ↦ h ▸ ⟨outArcOfTree_mem T hxy, outArcOfTree_src T hxy⟩,
    fun ⟨he, hs⟩ ↦ outArcOfTree_unique he hs⟩

/-- Target vertex `y'` of the unique outgoing arc `(x, y')` from `x` in
`T : RootedSpanningTree k y`. -/
noncomputable def outNeighborOfTree {k : K → K → ℝ} {x y : K} (T : RootedSpanningTree k y)
    (hxy : x ≠ y) : K :=
  (outArcOfTree T hxy).1.2

/-- Definitional expansion of `outNeighborOfTree`. -/
theorem outNeighborOfTree_def {k : K → K → ℝ} {x y : K} (T : RootedSpanningTree k y)
    (hxy : x ≠ y) :
    outNeighborOfTree T hxy = (outArcOfTree T hxy).1.2 := by rfl

/-- Target coordinate of `outArcOfTree T hxy`. -/
@[simp, grind =] theorem outArcOfTree_tgt {k : K → K → ℝ} {x y : K}
    (T : RootedSpanningTree k y) (hxy : x ≠ y) :
    (outArcOfTree T hxy).1.2 = outNeighborOfTree T hxy := by rfl

/-- Endpoint pair `(x, outNeighborOfTree T hxy)` of `outArcOfTree T hxy`. -/
theorem outArcOfTree_val {k : K → K → ℝ} {x y : K} (T : RootedSpanningTree k y) (hxy : x ≠ y) :
    (outArcOfTree T hxy).1 = (x, outNeighborOfTree T hxy) := by
  exact Prod.ext (outArcOfTree_src T hxy) rfl

/-- Adjacency `(supportDigraph k).Adj x (outNeighborOfTree T hxy)` of the removed arc `(x, y')`. -/
theorem adj_outNeighborOfTree {k : K → K → ℝ} {x y : K} (T : RootedSpanningTree k y)
    (hxy : x ≠ y) :
    (supportDigraph k).Adj x (outNeighborOfTree T hxy) := by
  have h := (outArcOfTree T hxy).2
  rwa [outArcOfTree_src T hxy, outArcOfTree_tgt T hxy] at h

/-- Strict positivity `0 < k x (outNeighborOfTree T hxy)` of the rate along the removed arc. -/
theorem rate_outNeighborOfTree_pos {k : K → K → ℝ} {x y : K} (T : RootedSpanningTree k y)
    (hxy : x ≠ y) :
    0 < k x (outNeighborOfTree T hxy) := by
  exact supportDigraph_rate_pos (adj_outNeighborOfTree T hxy)

/-- Weight of `outArcOfTree T hxy` equals `k x (outNeighborOfTree T hxy)`. -/
theorem arcWeight_outArcOfTree {k : K → K → ℝ} {x y : K} (T : RootedSpanningTree k y)
    (hxy : x ≠ y) :
    arcWeight k (outArcOfTree T hxy) = k x (outNeighborOfTree T hxy) := by
  rw [arcWeight_apply, outArcOfTree_src, outArcOfTree_tgt]

/-- Removing `(x, y') = outArcOfTree T hxy` from `T : RootedSpanningTree k y` and inserting
`⟨(y, x), hyx⟩` yields an `x`-rooted in-arborescence. -/
theorem isInArborescence_graftSpanningTree [DecidableEq K] {k : K → K → ℝ} {x y : K}
    (T : RootedSpanningTree k y) (hxy : x ≠ y) (hyx : (supportDigraph k).Adj y x) :
    (rateDigraph k).IsInArborescence x
      (insert (⟨(y, x), hyx⟩ : JumpArc k) (T.1.erase (outArcOfTree T hxy))) := by
  obtain ⟨hno_y, huniq_y, hreach_y⟩ :=
    (DirectedMultigraph.isInArborescence_def (rateDigraph k) y T.1).mp T.2
  set e_out : JumpArc k := outArcOfTree T hxy
  set e_in : JumpArc k := ⟨(y, x), hyx⟩
  set T' : Finset (JumpArc k) := insert e_in (T.1.erase e_out)
  rw [DirectedMultigraph.isInArborescence_def]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he_er
    · exact supportDigraph_ne hyx
    · obtain ⟨hne, heT⟩ := Finset.mem_erase.mp he_er
      exact fun hs ↦ hne (outArcOfTree_unique heT hs)
  · intro v hvx
    by_cases hvy : v = y
    · subst hvy
      refine ⟨e_in, ⟨Finset.mem_insert_self e_in _, rfl⟩, fun e ⟨he, hs⟩ ↦ ?_⟩
      rcases Finset.mem_insert.mp he with rfl | he_er
      · rfl
      · exact absurd hs (hno_y e (Finset.mem_of_mem_erase he_er))
    · obtain ⟨e_v, ⟨hevT, hev_s⟩, hev_uniq⟩ := huniq_y v hvy
      have hev_ne : e_v ≠ e_out := fun h ↦
        hvx (hev_s.symm.trans (h ▸ outArcOfTree_src T hxy))
      refine ⟨e_v, ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hev_ne, hevT⟩), hev_s⟩,
        fun e ⟨he, hs⟩ ↦ ?_⟩
      rcases Finset.mem_insert.mp he with rfl | he_er
      · exact absurd hs.symm hvy
      · exact hev_uniq e ⟨Finset.mem_of_mem_erase he_er, hs⟩
  · intro v
    have hp := (DirectedMultigraph.reachesIn_def (rateDigraph k) T.1 v y).mp (hreach_y v)
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact DirectedMultigraph.ReachesIn.single (G := rateDigraph k)
        (Finset.mem_insert_self e_in _)
    | @head a b hab _ ih =>
      by_cases hax : a = x
      · exact hax ▸ DirectedMultigraph.ReachesIn.refl (rateDigraph k) T' a
      · obtain ⟨e, heT, hsa, htb⟩ := hab
        have he_ne : e ≠ e_out := fun h ↦
          hax (hsa.symm.trans (h ▸ outArcOfTree_src T hxy))
        have heT' : e ∈ T' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he_ne, heT⟩)
        exact (hsa ▸ htb ▸ DirectedMultigraph.ReachesIn.single (G := rateDigraph k) heT').trans ih

/-- Edge-swap tree-grafting construction: given `T : RootedSpanningTree k y`, `x ≠ y`, and
`(supportDigraph k).Adj y x`, removing `(x, y')` from `T` and adding `(y, x)` yields a spanning
tree `T'_x : RootedSpanningTree k x` rooted at `x`. -/
noncomputable def graftSpanningTree {k : K → K → ℝ} {x y : K} (T : RootedSpanningTree k y)
    (hxy : x ≠ y) (hyx : (supportDigraph k).Adj y x) : RootedSpanningTree k x :=
  let _ : DecidableEq K := Classical.decEq K
  ⟨insert (⟨(y, x), hyx⟩ : JumpArc k) (T.1.erase (outArcOfTree T hxy)),
    isInArborescence_graftSpanningTree T hxy hyx⟩

/-- Arc membership characterization of `graftSpanningTree T hxy hyx` without decidability
assumptions. -/
@[simp, grind =] theorem mem_graftSpanningTree_iff {k : K → K → ℝ} {x y : K}
    (T : RootedSpanningTree k y) (hxy : x ≠ y) (hyx : (supportDigraph k).Adj y x)
    (e : JumpArc k) :
    e ∈ (graftSpanningTree T hxy hyx).1 ↔
      e = (⟨(y, x), hyx⟩ : JumpArc k) ∨ (e ≠ outArcOfTree T hxy ∧ e ∈ T.1) := by
  classical
  dsimp only [graftSpanningTree]
  rw [Finset.mem_insert, Finset.mem_erase]

/-- Underlying `Finset` of `graftSpanningTree T hxy hyx` under `[DecidableEq K]`. -/
@[simp] theorem coe_graftSpanningTree [DecidableEq K] {k : K → K → ℝ} {x y : K}
    (T : RootedSpanningTree k y) (hxy : x ≠ y) (hyx : (supportDigraph k).Adj y x) :
    (graftSpanningTree T hxy hyx).1 =
      insert (⟨(y, x), hyx⟩ : JumpArc k) (T.1.erase (outArcOfTree T hxy)) := by
  ext e
  rw [mem_graftSpanningTree_iff, Finset.mem_insert, Finset.mem_erase]

/-- Multiplicative weight-swap identity `w(T_y) * k(y, x) = w(T'_x) * k(x, y')` for
`graftSpanningTree`. -/
theorem spanningTreeWeight_mul_eq_graftSpanningTree {k : K → K → ℝ} {x y : K}
    (T : RootedSpanningTree k y) (hxy : x ≠ y) (hyx : (supportDigraph k).Adj y x) :
    spanningTreeWeight k T * k y x =
      spanningTreeWeight k (graftSpanningTree T hxy hyx) * k x (outNeighborOfTree T hxy) := by
  classical
  let e_in : JumpArc k := ⟨(y, x), hyx⟩
  let e_out : JumpArc k := outArcOfTree T hxy
  have hnot_mem : e_in ∉ T.1.erase e_out := by
    intro hmem
    have heT := Finset.mem_of_mem_erase hmem
    exact (((DirectedMultigraph.isInArborescence_def (rateDigraph k) y T.1).mp T.2).1 _ heT) rfl
  have hT_prod : spanningTreeWeight k T =
      k x (outNeighborOfTree T hxy) * ∏ e ∈ T.1.erase e_out, arcWeight k e := by
    rw [spanningTreeWeight_apply, ← Finset.mul_prod_erase T.1 (arcWeight k)
      (outArcOfTree_mem T hxy), arcWeight_outArcOfTree]
  have hT'_prod : spanningTreeWeight k (graftSpanningTree T hxy hyx) =
      k y x * ∏ e ∈ T.1.erase e_out, arcWeight k e := by
    rw [spanningTreeWeight_apply, coe_graftSpanningTree, Finset.prod_insert hnot_mem,
      arcWeight_apply]
  rw [hT_prod, hT'_prod]
  ring

/-- Ratio form `w(T_y) / k(x, y') = w(T'_x) / k(y, x)` of the tree-grafting weight identity. -/
theorem spanningTreeWeight_div_eq_graftSpanningTree_div {k : K → K → ℝ} {x y : K}
    (T : RootedSpanningTree k y) (hxy : x ≠ y) (hyx : (supportDigraph k).Adj y x) :
    spanningTreeWeight k T / k x (outNeighborOfTree T hxy) =
      spanningTreeWeight k (graftSpanningTree T hxy hyx) / k y x := by
  rw [div_eq_div_iff (rate_outNeighborOfTree_pos T hxy).ne' (supportDigraph_rate_pos hyx).ne']
  exact spanningTreeWeight_mul_eq_graftSpanningTree T hxy hyx

private def walkLastEdge {V E : Type*} {G : DirectedMultigraph V E} {T : Finset E} :
    ∀ {u v : V}, G.DirectedWalk T u v → Option E
  | _, _, .nil _ => none
  | _, _, .cons e _ _ _ q => (walkLastEdge q).or (some e)

private lemma walkLastEdge_append_singleton {V E : Type*} {G : DirectedMultigraph V E}
    {T : Finset E} {u v w : V} (p : G.DirectedWalk T u v) (e : E) (he : e ∈ T)
    (hs : G.src e = v) (ht : G.tgt e = w) :
    walkLastEdge (p.append (.cons e he hs ht (.nil w))) = some e := by
  induction p with
  | nil _ => rfl
  | cons e₀ he₀ hs₀ ht₀ p' ih =>
    simp only [DirectedMultigraph.DirectedWalk.cons_append, walkLastEdge, ih, Option.some_or]

/-- For an `x`-rooted spanning tree `T' : RootedSpanningTree k x` and any vertex `y' ≠ x`, there
is a unique arc `e ∈ T'.1` entering the root `x` along the unique directed path from `y'` to `x`
in `T'`. -/
theorem existsUnique_cycleEntryArc {k : K → K → ℝ} {x y' : K} (T' : RootedSpanningTree k x)
    (hy'x : y' ≠ x) :
    ∃! e : JumpArc k,
      e ∈ T'.1 ∧ (rateDigraph k).tgt e = x ∧
        (rateDigraph k).ReachesIn T'.1 y' ((rateDigraph k).src e) := by
  obtain ⟨_, _, hreach⟩ :=
    (DirectedMultigraph.isInArborescence_def (rateDigraph k) x T'.1).mp T'.2
  have huniq_walk :=
    (DirectedMultigraph.isInArborescence_iff_unique_directedWalk (rateDigraph k) x T'.1).mp T'.2
  have hp := (DirectedMultigraph.reachesIn_def (rateDigraph k) T'.1 y' x).mp (hreach y')
  cases hp with
  | refl => exact absurd rfl hy'x
  | @tail u _ hreach_u hstep =>
    obtain ⟨e₀, he₀T, hs₀, ht₀⟩ := hstep
    have hreach_s₀ : (rateDigraph k).ReachesIn T'.1 y' ((rateDigraph k).src e₀) :=
      hs₀.symm ▸ (DirectedMultigraph.reachesIn_def (rateDigraph k) T'.1 y' u).mpr hreach_u
    refine ⟨e₀, ⟨he₀T, ht₀, hreach_s₀⟩, fun e₁ ⟨he₁T, ht₁, hreach_s₁⟩ ↦ ?_⟩
    obtain ⟨p₀⟩ := (DirectedMultigraph.reachesIn_iff_nonempty_directedWalk
      (rateDigraph k) T'.1 y' ((rateDigraph k).src e₀)).mp hreach_s₀
    obtain ⟨p₁⟩ := (DirectedMultigraph.reachesIn_iff_nonempty_directedWalk
      (rateDigraph k) T'.1 y' ((rateDigraph k).src e₁)).mp hreach_s₁
    let w₀ := p₀.append (.cons e₀ he₀T rfl ht₀ (.nil x))
    let w₁ := p₁.append (.cons e₁ he₁T rfl ht₁ (.nil x))
    have hw_eq : w₀ = w₁ := @Subsingleton.elim _
      (@Unique.instSubsingleton _ (Classical.choice (huniq_walk y'))) w₀ w₁
    have hlast := congrArg walkLastEdge hw_eq
    rw [walkLastEdge_append_singleton, walkLastEdge_append_singleton] at hlast
    exact (Option.some.inj hlast).symm

/-- The unique arc `(y, x) ∈ T'.1` entering the root `x` along the directed path from `y' ≠ x` to
`x` in `T' : RootedSpanningTree k x` (the deleted cycle edge in the reverse root-push move). -/
noncomputable def cycleEntryArc {k : K → K → ℝ} {x y' : K} (T' : RootedSpanningTree k x)
    (hy'x : y' ≠ x) : JumpArc k :=
  (existsUnique_cycleEntryArc T' hy'x).choose

/-- `cycleEntryArc T' hy'x` belongs to `T'.1`, has target `x`, and is reached from `y'` in `T'`. -/
theorem cycleEntryArc_spec {k : K → K → ℝ} {x y' : K} (T' : RootedSpanningTree k x)
    (hy'x : y' ≠ x) :
    cycleEntryArc T' hy'x ∈ T'.1 ∧ (cycleEntryArc T' hy'x).1.2 = x ∧
      (rateDigraph k).ReachesIn T'.1 y' (cycleEntryArc T' hy'x).1.1 := by
  exact (existsUnique_cycleEntryArc T' hy'x).choose_spec.1

/-- Uniqueness characterization of `cycleEntryArc T' hy'x`. -/
theorem cycleEntryArc_unique {k : K → K → ℝ} {x y' : K} {T' : RootedSpanningTree k x}
    {hy'x : y' ≠ x} {e : JumpArc k} (he : e ∈ T'.1) (ht : (rateDigraph k).tgt e = x)
    (hr : (rateDigraph k).ReachesIn T'.1 y' ((rateDigraph k).src e)) :
    e = cycleEntryArc T' hy'x := by
  exact (existsUnique_cycleEntryArc T' hy'x).choose_spec.2 e ⟨he, ht, hr⟩

/-- Target vertex of `cycleEntryArc T' hy'x` is `x`. -/
@[simp, grind =] theorem cycleEntryArc_tgt {k : K → K → ℝ} {x y' : K}
    (T' : RootedSpanningTree k x) (hy'x : y' ≠ x) :
    (cycleEntryArc T' hy'x).1.2 = x := by
  exact (cycleEntryArc_spec T' hy'x).2.1

/-- Source vertex `y` of `cycleEntryArc T' hy'x` (the new root after the root-push move). -/
noncomputable def cycleEntrySrc {k : K → K → ℝ} {x y' : K} (T' : RootedSpanningTree k x)
    (hy'x : y' ≠ x) : K :=
  (cycleEntryArc T' hy'x).1.1

/-- Definitional expansion of `cycleEntrySrc`. -/
theorem cycleEntrySrc_def {k : K → K → ℝ} {x y' : K} (T' : RootedSpanningTree k x)
    (hy'x : y' ≠ x) :
    cycleEntrySrc T' hy'x = (cycleEntryArc T' hy'x).1.1 := by rfl

/-- Adjacency `(supportDigraph k).Adj (cycleEntrySrc T' hy'x) x` in `supportDigraph k`. -/
theorem adj_cycleEntrySrc {k : K → K → ℝ} {x y' : K} (T' : RootedSpanningTree k x)
    (hy'x : y' ≠ x) :
    (supportDigraph k).Adj (cycleEntrySrc T' hy'x) x := by
  have h := (cycleEntryArc T' hy'x).2
  rwa [cycleEntryArc_tgt T' hy'x] at h

/-- Adding `(x, y')` to `T' : RootedSpanningTree k x` and deleting the cycle-entry arc
`cycleEntryArc T' (supportDigraph_ne hxy').symm` produces an in-arborescence rooted at
`cycleEntrySrc T' (supportDigraph_ne hxy').symm`. -/
theorem isInArborescence_ungraftSpanningTree [DecidableEq K] {k : K → K → ℝ} {x y' : K}
    (T' : RootedSpanningTree k x) (hxy' : (supportDigraph k).Adj x y') :
    (rateDigraph k).IsInArborescence (cycleEntrySrc T' (supportDigraph_ne hxy').symm)
      (insert (⟨(x, y'), hxy'⟩ : JumpArc k)
        (T'.1.erase (cycleEntryArc T' (supportDigraph_ne hxy').symm))) := by
  set hy'x : y' ≠ x := (supportDigraph_ne hxy').symm
  set e_in : JumpArc k := cycleEntryArc T' hy'x
  set y : K := cycleEntrySrc T' hy'x
  set e_out : JumpArc k := ⟨(x, y'), hxy'⟩
  set T_set : Finset (JumpArc k) := insert e_out (T'.1.erase e_in)
  obtain ⟨he_in_mem, he_in_tgt, hreach_y'_y⟩ := cycleEntryArc_spec T' hy'x
  obtain ⟨hno_x, huniq_x, hreach_x⟩ :=
    (DirectedMultigraph.isInArborescence_def (rateDigraph k) x T'.1).mp T'.2
  have hyx_ne : y ≠ x := supportDigraph_ne (adj_cycleEntrySrc T' hy'x)
  rw [DirectedMultigraph.isInArborescence_def]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he_er
    · exact hyx_ne.symm
    · obtain ⟨hne, heT'⟩ := Finset.mem_erase.mp he_er
      intro hs
      obtain ⟨_, _, huniq_y⟩ := huniq_x y hyx_ne
      exact hne (huniq_y e ⟨heT', hs⟩ ▸ (huniq_y e_in ⟨he_in_mem, rfl⟩).symm)
  · intro v hvy
    by_cases hvx : v = x
    · subst hvx
      refine ⟨e_out, ⟨Finset.mem_insert_self e_out _, rfl⟩, fun e ⟨he, hs⟩ ↦ ?_⟩
      rcases Finset.mem_insert.mp he with rfl | he_er
      · rfl
      · exact absurd hs (hno_x e (Finset.mem_of_mem_erase he_er))
    · obtain ⟨e_v, ⟨hevT', hev_s⟩, hev_uniq⟩ := huniq_x v hvx
      have hev_ne : e_v ≠ e_in := fun h ↦ hvy (hev_s.symm.trans (congrArg (fun a ↦ a.1.1) h))
      refine ⟨e_v, ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hev_ne, hevT'⟩), hev_s⟩,
        fun e ⟨he, hs⟩ ↦ ?_⟩
      rcases Finset.mem_insert.mp he with rfl | he_er
      · exact absurd hs.symm hvx
      · exact hev_uniq e ⟨Finset.mem_of_mem_erase he_er, hs⟩
  · have hno_walk_from_x : ∀ w : K, (rateDigraph k).ReachesIn T'.1 x w → w = x := by
      intro w hw
      have hp := (DirectedMultigraph.reachesIn_def (rateDigraph k) T'.1 x w).mp hw
      cases hp using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | @head _ b hab _ _ =>
        obtain ⟨e, heT', hsx, _⟩ := hab
        exact absurd hsx (hno_x e heT')
    have hreach_T_y'_y : (rateDigraph k).ReachesIn T_set y' y := by
      have hp := (DirectedMultigraph.reachesIn_def (rateDigraph k) T'.1 y' y).mp hreach_y'_y
      have haux : ∀ u : K,
          Relation.ReflTransGen (fun a b ↦ ∃ e ∈ T'.1, (rateDigraph k).src e = a ∧
            (rateDigraph k).tgt e = b) u y →
          (rateDigraph k).ReachesIn T_set u y := by
        intro u hpu
        induction hpu using Relation.ReflTransGen.head_induction_on with
        | refl => exact DirectedMultigraph.ReachesIn.refl (rateDigraph k) T_set y
        | @head a b hab hby ih =>
          obtain ⟨e, heT', hsa, htb⟩ := hab
          have he_ne : e ≠ e_in := by
            intro h
            have hbx : b = x := htb.symm.trans (h ▸ he_in_tgt)
            have hxy_eq : y = x := hno_walk_from_x y
              ((DirectedMultigraph.reachesIn_def (rateDigraph k) T'.1 x y).mpr (hbx ▸ hby))
            exact hyx_ne hxy_eq
          have heT : e ∈ T_set := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he_ne, heT'⟩)
          exact (hsa ▸ htb ▸ DirectedMultigraph.ReachesIn.single (G := rateDigraph k) heT).trans ih
      exact haux y' hp
    have hreach_T_x_y : (rateDigraph k).ReachesIn T_set x y :=
      (DirectedMultigraph.ReachesIn.single (G := rateDigraph k)
        (Finset.mem_insert_self e_out _)).trans hreach_T_y'_y
    intro v
    have hp := (DirectedMultigraph.reachesIn_def (rateDigraph k) T'.1 v x).mp (hreach_x v)
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => exact hreach_T_x_y
    | @head a b hab _ ih =>
      by_cases hay : a = y
      · exact hay ▸ DirectedMultigraph.ReachesIn.refl (rateDigraph k) T_set a
      · obtain ⟨e, heT', hsa, htb⟩ := hab
        have he_ne : e ≠ e_in := fun h ↦ hay (hsa.symm.trans (congrArg (fun c ↦ c.1.1) h))
        have heT : e ∈ T_set := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he_ne, heT'⟩)
        exact (hsa ▸ htb ▸ DirectedMultigraph.ReachesIn.single (G := rateDigraph k) heT).trans ih

/-- Reverse root-push construction: given `T' : RootedSpanningTree k x` and an outgoing arc
`hxy' : (supportDigraph k).Adj x y'` from the current root `x`, adding `(x, y')` and deleting
`cycleEntryArc T' (supportDigraph_ne hxy').symm` produces a spanning tree rooted at
`cycleEntrySrc T' (supportDigraph_ne hxy').symm`. -/
noncomputable def ungraftSpanningTree {k : K → K → ℝ} {x y' : K}
    (T' : RootedSpanningTree k x) (hxy' : (supportDigraph k).Adj x y') :
    RootedSpanningTree k (cycleEntrySrc T' (supportDigraph_ne hxy').symm) :=
  let _ : DecidableEq K := Classical.decEq K
  ⟨insert (⟨(x, y'), hxy'⟩ : JumpArc k)
      (T'.1.erase (cycleEntryArc T' (supportDigraph_ne hxy').symm)),
    isInArborescence_ungraftSpanningTree T' hxy'⟩

/-- Arc membership characterization of `ungraftSpanningTree T' hxy'`. -/
@[simp, grind =] theorem mem_ungraftSpanningTree_iff {k : K → K → ℝ} {x y' : K}
    (T' : RootedSpanningTree k x) (hxy' : (supportDigraph k).Adj x y') (e : JumpArc k) :
    e ∈ (ungraftSpanningTree T' hxy').1 ↔
      e = (⟨(x, y'), hxy'⟩ : JumpArc k) ∨
        (e ≠ cycleEntryArc T' (supportDigraph_ne hxy').symm ∧ e ∈ T'.1) := by
  classical
  dsimp only [ungraftSpanningTree]
  rw [Finset.mem_insert, Finset.mem_erase]

private lemma cycleEntryArc_graftSpanningTree {k : K → K → ℝ} {x y : K}
    (T : RootedSpanningTree k y) (hxy : x ≠ y) (hyx : (supportDigraph k).Adj y x) :
    cycleEntryArc (graftSpanningTree T hxy hyx)
        (supportDigraph_ne (adj_outNeighborOfTree T hxy)).symm =
      ⟨(y, x), hyx⟩ := by
  set y' : K := outNeighborOfTree T hxy
  have hno_cyc := ((DirectedMultigraph.isInArborescence_iff_no_cycle (rateDigraph k) y T.1).mp
    T.2).2.2 x
  have hnot_reach_x : ¬ (rateDigraph k).ReachesIn T.1 y' x := by
    intro hrx
    have hstep : ∃ e ∈ T.1, (rateDigraph k).src e = x ∧ (rateDigraph k).tgt e = y' :=
      ⟨outArcOfTree T hxy, outArcOfTree_mem T hxy, outArcOfTree_src T hxy, rfl⟩
    have hp := (DirectedMultigraph.reachesIn_def (rateDigraph k) T.1 y' x).mp hrx
    exact hno_cyc (Relation.TransGen.head' hstep hp)
  have hreach_y'_y : (rateDigraph k).ReachesIn (graftSpanningTree T hxy hyx).1 y' y := by
    have hp := (DirectedMultigraph.reachesIn_def (rateDigraph k) T.1 y' y).mp
      (((DirectedMultigraph.isInArborescence_def (rateDigraph k) y T.1).mp T.2).2.2 y')
    have haux : ∀ u : K,
        Relation.ReflTransGen (fun a b ↦ ∃ e ∈ T.1, (rateDigraph k).src e = a ∧
          (rateDigraph k).tgt e = b) u y →
        ¬ (rateDigraph k).ReachesIn T.1 u x →
        (rateDigraph k).ReachesIn (graftSpanningTree T hxy hyx).1 u y := by
      intro u hpu
      induction hpu using Relation.ReflTransGen.head_induction_on with
      | refl => intro _; exact DirectedMultigraph.ReachesIn.refl _ _ y
      | @head a b hab _ ih =>
        intro hnax
        have hax : a ≠ x := fun h ↦ hnax (h ▸ DirectedMultigraph.ReachesIn.refl _ _ _)
        obtain ⟨e, heT, hsa, htb⟩ := hab
        have hnbx : ¬ (rateDigraph k).ReachesIn T.1 b x := fun hbx ↦
          hnax ((hsa ▸ htb ▸ DirectedMultigraph.ReachesIn.single (G := rateDigraph k) heT).trans
            hbx)
        have he_ne : e ≠ outArcOfTree T hxy := fun h ↦
          hax (hsa.symm.trans (h ▸ outArcOfTree_src T hxy))
        have he_mem : e ∈ (graftSpanningTree T hxy hyx).1 :=
          (mem_graftSpanningTree_iff T hxy hyx e).mpr (Or.inr ⟨he_ne, heT⟩)
        exact (hsa ▸ htb ▸ DirectedMultigraph.ReachesIn.single
          (G := rateDigraph k) he_mem).trans (ih hnbx)
    exact haux y' hp hnot_reach_x
  symm
  exact cycleEntryArc_unique
    ((mem_graftSpanningTree_iff T hxy hyx ⟨(y, x), hyx⟩).mpr (Or.inl rfl)) rfl hreach_y'_y

private lemma rootedSpanningTree_heq_of_coe_eq {k : K → K → ℝ} {r₁ r₂ : K} (hr : r₁ = r₂)
    {S₁ : RootedSpanningTree k r₁} {S₂ : RootedSpanningTree k r₂} (h : S₁.1 = S₂.1) :
    S₁ ≍ S₂ := by
  subst hr
  exact heq_of_eq (Subtype.ext h)

/-- Bijective edge-swap equivalence at a fixed target root `x : K`, pairing incoming neighbors
`(y, T_y)` (`y → x`, `T_y ∈ 𝒯_y`) with outgoing neighbors `(y', T'_x)` (`x → y'`, `T'_x ∈ 𝒯_x`). -/
noncomputable def graftEquiv (k : K → K → ℝ) (x : K) :
    (Σ y : {y : K // (supportDigraph k).Adj y x}, RootedSpanningTree k y.1) ≃
      {y' : K // (supportDigraph k).Adj x y'} × RootedSpanningTree k x where
  toFun p :=
    (⟨outNeighborOfTree p.2 (supportDigraph_ne p.1.2).symm,
        adj_outNeighborOfTree p.2 (supportDigraph_ne p.1.2).symm⟩,
      graftSpanningTree p.2 (supportDigraph_ne p.1.2).symm p.1.2)
  invFun q :=
    ⟨⟨cycleEntrySrc q.2 (supportDigraph_ne q.1.2).symm,
        adj_cycleEntrySrc q.2 (supportDigraph_ne q.1.2).symm⟩,
      ungraftSpanningTree q.2 q.1.2⟩
  left_inv := by
    rintro ⟨⟨y, hyx⟩, T⟩
    have hxy : x ≠ y := (supportDigraph_ne hyx).symm
    have hce := cycleEntryArc_graftSpanningTree T hxy hyx
    have hsrc : cycleEntrySrc (graftSpanningTree T hxy hyx)
        (supportDigraph_ne (adj_outNeighborOfTree T hxy)).symm = y := congrArg (fun e ↦ e.1.1) hce
    refine Sigma.ext (Subtype.ext hsrc) (rootedSpanningTree_heq_of_coe_eq hsrc ?_)
    ext e
    dsimp only
    rw [mem_ungraftSpanningTree_iff, hce]
    have hout_eq : (⟨(x, outNeighborOfTree T hxy), adj_outNeighborOfTree T hxy⟩ : JumpArc k) =
        outArcOfTree T hxy := Subtype.ext (outArcOfTree_val T hxy).symm
    rw [hout_eq, mem_graftSpanningTree_iff]
    have hno_y := ((DirectedMultigraph.isInArborescence_def (rateDigraph k) y T.1).mp T.2).1
    constructor
    · rintro (rfl | ⟨hne_in, rfl | ⟨_, heT⟩⟩)
      · exact outArcOfTree_mem T hxy
      · exact absurd rfl hne_in
      · exact heT
    · intro heT
      by_cases he_out : e = outArcOfTree T hxy
      · exact Or.inl he_out
      · refine Or.inr ⟨?_, Or.inr ⟨he_out, heT⟩⟩
        intro he_in
        exact hno_y e heT (congrArg (fun c ↦ c.1.1) he_in)
  right_inv := by
    rintro ⟨⟨y', hxy'⟩, T'⟩
    have hy'x : y' ≠ x := (supportDigraph_ne hxy').symm
    let T_ug : RootedSpanningTree k (cycleEntrySrc T' hy'x) := ungraftSpanningTree T' hxy'
    have hxy_ug : x ≠ cycleEntrySrc T' hy'x :=
      (supportDigraph_ne (adj_cycleEntrySrc T' hy'x)).symm
    have hout_mem : (⟨(x, y'), hxy'⟩ : JumpArc k) ∈ T_ug.1 :=
      (mem_ungraftSpanningTree_iff T' hxy' _).mpr (Or.inl rfl)
    have hout_ug : outArcOfTree T_ug hxy_ug = ⟨(x, y'), hxy'⟩ :=
      (outArcOfTree_unique hout_mem rfl).symm
    have hy'_eq : outNeighborOfTree T_ug hxy_ug = y' := by
      rw [outNeighborOfTree_def, hout_ug]
    refine Prod.ext (Subtype.ext hy'_eq) (Subtype.ext ?_)
    ext e
    have hein_eq : (⟨(cycleEntrySrc T' hy'x, x), adj_cycleEntrySrc T' hy'x⟩ : JumpArc k) =
        cycleEntryArc T' hy'x :=
      Subtype.ext (Prod.ext rfl (cycleEntryArc_tgt T' hy'x).symm)
    have hno_x := ((DirectedMultigraph.isInArborescence_def (rateDigraph k) x T'.1).mp T'.2).1
    change e ∈ (graftSpanningTree T_ug hxy_ug (adj_cycleEntrySrc T' hy'x)).1 ↔ e ∈ T'.1
    rw [mem_graftSpanningTree_iff, hout_ug, hein_eq, mem_ungraftSpanningTree_iff]
    constructor
    · rintro (rfl | ⟨hne_out, rfl | ⟨_, heT'⟩⟩)
      · exact (cycleEntryArc_spec T' hy'x).1
      · exact absurd rfl hne_out
      · exact heT'
    · intro heT'
      by_cases he_in : e = cycleEntryArc T' hy'x
      · exact Or.inl he_in
      · refine Or.inr ⟨?_, Or.inr ⟨he_in, heT'⟩⟩
        intro he_out
        exact hno_x e heT' (congrArg (fun c ↦ c.1.1) he_out)

/-- Ensemble of all rooted spanning trees `(r, T_r)` across all roots `r : K`. -/
abbrev AllRootedSpanningTrees (k : K → K → ℝ) : Type _ :=
  Σ r : K, RootedSpanningTree k r

/-- Predicate recording that `b : AllRootedSpanningTrees k` is obtained from `a` by the edge-swap
root-pull move (removing `(b.1, y')` from `a.2` and adding `(a.1, b.1)`). -/
def IsTreeGraftStep (k : K → K → ℝ) (a b : AllRootedSpanningTrees k) : Prop :=
  ∃ (h : b.1 ≠ a.1) (hyx : (supportDigraph k).Adj a.1 b.1), b.2 = graftSpanningTree a.2 h hyx

/-- Definitional expansion of `IsTreeGraftStep`. -/
theorem isTreeGraftStep_def (k : K → K → ℝ) (a b : AllRootedSpanningTrees k) :
    IsTreeGraftStep k a b =
      ∃ (h : b.1 ≠ a.1) (hyx : (supportDigraph k).Adj a.1 b.1),
        b.2 = graftSpanningTree a.2 h hyx := by rfl

/-- Unfolding equivalence for `IsTreeGraftStep`. -/
@[simp, grind =] theorem isTreeGraftStep_iff {k : K → K → ℝ} {a b : AllRootedSpanningTrees k} :
    IsTreeGraftStep k a b ↔
      ∃ (h : b.1 ≠ a.1) (hyx : (supportDigraph k).Adj a.1 b.1),
        b.2 = graftSpanningTree a.2 h hyx := by rfl

/-- Normalized stationary distribution `π(r, T_r) = w(T_r) / W` on `AllRootedSpanningTrees k`. -/
noncomputable def treeStationaryDist [Fintype K] (k : K → K → ℝ)
    (a : AllRootedSpanningTrees k) : ℝ :=
  spanningTreeWeight k a.2 / totalTreeWeight k

/-- Unapplied definitional expansion of `treeStationaryDist`. -/
theorem treeStationaryDist_def [Fintype K] (k : K → K → ℝ) :
    treeStationaryDist k =
      fun a : AllRootedSpanningTrees k ↦ spanningTreeWeight k a.2 / totalTreeWeight k := by rfl

/-- Pointwise evaluation of `treeStationaryDist`. -/
@[simp, grind =] theorem treeStationaryDist_apply [Fintype K] (k : K → K → ℝ)
    (a : AllRootedSpanningTrees k) :
    treeStationaryDist k a = spanningTreeWeight k a.2 / totalTreeWeight k := by rfl

/-- `treeStationaryDist k` is a probability distribution on `AllRootedSpanningTrees k` for
irreducible jump rates on a finite nonempty state space. -/
theorem isProbDist_treeStationaryDist [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) :
    ProbabilityTheory.IsProbDist (treeStationaryDist k) := by
  rw [ProbabilityTheory.isProbDist_def]
  have hW : 0 < totalTreeWeight k := totalTreeWeight_pos hk
  refine ⟨fun a ↦ div_nonneg (spanningTreeWeight_nonneg k a.2) hW.le, ?_⟩
  simp only [treeStationaryDist_apply, ← Finset.sum_div]
  have hsum : (∑ a : AllRootedSpanningTrees k, spanningTreeWeight k a.2) = totalTreeWeight k := by
    rw [Fintype.sum_sigma, totalTreeWeight_def]
    exact Finset.sum_congr rfl fun r _ ↦ (vertexTreeWeight_eq_sum_rootedSpanningTree k r).symm
  rw [hsum, div_self hW.ne']

/-- Forward root-pull transition rate `q_pull(a, b) = k(y, x)` when `b = ⟨x, T'_x⟩` is obtained
from `a = ⟨y, T_y⟩` by `graftSpanningTree`, and `0` otherwise. -/
noncomputable def treePullRate (k : K → K → ℝ) (a b : AllRootedSpanningTrees k) : ℝ := by
  classical
  exact if IsTreeGraftStep k a b then k a.1 b.1 else 0

/-- Evaluation of `treePullRate` when `IsTreeGraftStep k a b` holds. -/
theorem treePullRate_of_isTreeGraftStep {k : K → K → ℝ} {a b : AllRootedSpanningTrees k}
    (h : IsTreeGraftStep k a b) :
    treePullRate k a b = k a.1 b.1 := by
  classical
  simp only [treePullRate]
  split_ifs
  rfl

/-- Evaluation of `treePullRate` when `¬ IsTreeGraftStep k a b`. -/
theorem treePullRate_of_not_isTreeGraftStep {k : K → K → ℝ} {a b : AllRootedSpanningTrees k}
    (h : ¬ IsTreeGraftStep k a b) :
    treePullRate k a b = 0 := by
  classical
  simp only [treePullRate]
  split_ifs
  rfl

/-- Adjoint root-push transition rate `q_push(b, a) = k(x, y')` when `a = ⟨y, T_y⟩` and
`b = ⟨x, T'_x⟩` are paired by `graftSpanningTree` with `y' = outNeighborOfTree T_y hxy`, and `0`
otherwise. -/
noncomputable def treePushRate (k : K → K → ℝ) (b a : AllRootedSpanningTrees k) : ℝ := by
  classical
  exact if hg : IsTreeGraftStep k a b then k b.1 (outNeighborOfTree a.2 hg.choose) else 0

/-- Evaluation of `treePushRate` on a tree-grafting pair `(a, b)`. -/
theorem treePushRate_of_graftSpanningTree {k : K → K → ℝ} {x y : K}
    (T : RootedSpanningTree k y) (hxy : x ≠ y) (hyx : (supportDigraph k).Adj y x) :
    treePushRate k ⟨x, graftSpanningTree T hxy hyx⟩ ⟨y, T⟩ =
      k x (outNeighborOfTree T hxy) := by
  classical
  have hg : IsTreeGraftStep k ⟨y, T⟩ ⟨x, graftSpanningTree T hxy hyx⟩ :=
    (isTreeGraftStep_iff).mpr ⟨hxy, hyx, rfl⟩
  simp only [treePushRate]
  split_ifs
  rfl

/-- Evaluation of `treePushRate` when `¬ IsTreeGraftStep k a b`. -/
theorem treePushRate_of_not_isTreeGraftStep {k : K → K → ℝ} {a b : AllRootedSpanningTrees k}
    (h : ¬ IsTreeGraftStep k a b) :
    treePushRate k b a = 0 := by
  classical
  simp only [treePushRate]
  split_ifs
  rfl

/-- Symmetrized transition rate matrix `Q_{ab}` on `AllRootedSpanningTrees k` combining the paired
root-pull and root-push transitions. -/
noncomputable def treeEnsembleRates (k : K → K → ℝ) :
    Matrix (AllRootedSpanningTrees k) (AllRootedSpanningTrees k) ℝ :=
  Matrix.of fun a b ↦ treePullRate k a b + treePushRate k a b

/-- Unapplied definitional expansion of `treeEnsembleRates`. -/
theorem treeEnsembleRates_def (k : K → K → ℝ) :
    treeEnsembleRates k = Matrix.of fun a b ↦ treePullRate k a b + treePushRate k a b := by rfl

/-- Pointwise evaluation of `treeEnsembleRates`. -/
@[simp, grind =] theorem treeEnsembleRates_apply (k : K → K → ℝ)
    (a b : AllRootedSpanningTrees k) :
    treeEnsembleRates k a b = treePullRate k a b + treePushRate k a b := by rfl

/-- Paired detailed-balance identity `π_a * q_pull(a, b) = π_b * q_push(b, a)` between the
forward (`k(y, x)`) and reverse (`k(x, y')`) tree transitions across all pairs `(a, b)`. -/
theorem treeStationaryDist_mul_treePullRate [Fintype K] (k : K → K → ℝ)
    (a b : AllRootedSpanningTrees k) :
    treeStationaryDist k a * treePullRate k a b =
      treeStationaryDist k b * treePushRate k b a := by
  by_cases hg : IsTreeGraftStep k a b
  · obtain ⟨h, hyx, hb2⟩ := (isTreeGraftStep_iff).mp hg
    rcases a with ⟨y, T⟩
    rcases b with ⟨x, T'⟩
    dsimp only at h hyx hb2
    subst hb2
    rw [treePullRate_of_isTreeGraftStep hg,
      treePushRate_of_graftSpanningTree T h hyx, treeStationaryDist_apply,
      treeStationaryDist_apply, div_mul_eq_mul_div, div_mul_eq_mul_div,
      spanningTreeWeight_mul_eq_graftSpanningTree T h hyx]
  · rw [treePullRate_of_not_isTreeGraftStep hg, treePushRate_of_not_isTreeGraftStep hg,
      mul_zero, mul_zero]

/-- Reversibility (detailed balance) of `treeEnsembleRates k` with respect to
`treeStationaryDist k`. -/
theorem isReversibleMeasure_treeEnsembleRates [Fintype K] (k : K → K → ℝ) :
    ProbabilityTheory.IsReversibleMeasure (treeEnsembleRates k) (treeStationaryDist k) := by
  rw [ProbabilityTheory.isReversibleMeasure_iff]
  intro a b
  simp only [treeEnsembleRates_apply, mul_add]
  rw [treeStationaryDist_mul_treePullRate k a b,
    ← treeStationaryDist_mul_treePullRate k b a, add_comm]

/-- Off-diagonal flux-balance identity `∑_{y ≠ x} w(y) k(y, x) = ∑_{y' ≠ x} w(x) k(x, y')` proved
constructively via `graftEquiv`. -/
theorem sum_vertexTreeWeight_mul_rate_erase [Fintype K] [DecidableEq K] {k : K → K → ℝ}
    (hk : ∀ u v, u ≠ v → 0 ≤ k u v) (x : K) :
    ∑ y ∈ Finset.univ.erase x, vertexTreeWeight k y * k y x =
      ∑ y' ∈ Finset.univ.erase x, vertexTreeWeight k x * k x y' := by
  classical
  have hL : ∑ y ∈ Finset.univ.erase x, vertexTreeWeight k y * k y x =
      ∑ p : (Σ y : {y : K // (supportDigraph k).Adj y x}, RootedSpanningTree k y.1),
        spanningTreeWeight k p.2 * k p.1.1 x := by
    rw [Fintype.sum_sigma]
    symm
    refine Finset.sum_bij_ne_zero (fun (y : {y : K // (supportDigraph k).Adj y x}) _ _ ↦ y.1)
      ?_ ?_ ?_ ?_
    · intro y _ _
      exact Finset.mem_erase.mpr ⟨supportDigraph_ne y.2, Finset.mem_univ y.1⟩
    · intro y₁ _ _ y₂ _ _ h
      exact Subtype.ext h
    · intro y hy hne
      have hyx_ne : y ≠ x := (Finset.mem_erase.mp hy).1
      have hkyx_ne : k y x ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero])
      have hkyx_pos : 0 < k y x := lt_of_le_of_ne (hk y x hyx_ne) hkyx_ne.symm
      refine ⟨⟨y, supportAdj_mk hyx_ne hkyx_pos⟩, Finset.mem_univ _, ?_, rfl⟩
      dsimp only
      rwa [← Finset.sum_mul, ← vertexTreeWeight_eq_sum_rootedSpanningTree]
    · intro y _ _
      dsimp only
      rw [← Finset.sum_mul, ← vertexTreeWeight_eq_sum_rootedSpanningTree]
  have hR : ∑ y' ∈ Finset.univ.erase x, vertexTreeWeight k x * k x y' =
      ∑ q : {y' : K // (supportDigraph k).Adj x y'} × RootedSpanningTree k x,
        spanningTreeWeight k q.2 * k x q.1.1 := by
    rw [Fintype.sum_prod_type]
    symm
    refine Finset.sum_bij_ne_zero (fun (y' : {y' : K // (supportDigraph k).Adj x y'}) _ _ ↦ y'.1)
      ?_ ?_ ?_ ?_
    · intro y' _ _
      exact Finset.mem_erase.mpr ⟨(supportDigraph_ne y'.2).symm, Finset.mem_univ y'.1⟩
    · intro y₁ _ _ y₂ _ _ h
      exact Subtype.ext h
    · intro y' hy' hne
      have hxy'_ne : x ≠ y' := (Finset.mem_erase.mp hy').1.symm
      have hkxy'_ne : k x y' ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero])
      have hkxy'_pos : 0 < k x y' := lt_of_le_of_ne (hk x y' hxy'_ne) hkxy'_ne.symm
      refine ⟨⟨y', supportAdj_mk hxy'_ne hkxy'_pos⟩, Finset.mem_univ _, ?_, rfl⟩
      dsimp only
      rwa [← Finset.sum_mul, ← vertexTreeWeight_eq_sum_rootedSpanningTree]
    · intro y' _ _
      dsimp only
      rw [← Finset.sum_mul, ← vertexTreeWeight_eq_sum_rootedSpanningTree]
  rw [hL, hR, ← Equiv.sum_comp (graftEquiv k x)]
  refine Fintype.sum_congr _ _ fun p ↦ ?_
  exact spanningTreeWeight_mul_eq_graftSpanningTree p.2 (supportDigraph_ne p.1.2).symm p.1.2

/-- Full flux-balance identity `∑_y w(y) k(y, x) = ∑_{y'} w(x) k(x, y')` for irreducible jump
rates. -/
theorem sum_vertexTreeWeight_mul_rate [Fintype K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (x : K) :
    ∑ y : K, vertexTreeWeight k y * k y x = ∑ y' : K, vertexTreeWeight k x * k x y' := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hk.diag_zero x, mul_zero, zero_add, zero_add]
  exact sum_vertexTreeWeight_mul_rate_erase (fun u v _ ↦ hk.nonneg u v) x

/-- Stationary Master equation in flux-difference form `∑_y (w(y) k(y, x) - w(x) k(x, y)) = 0`. -/
theorem sum_vertexTreeWeight_master_eq [Fintype K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (x : K) :
    ∑ y : K, (vertexTreeWeight k y * k y x - vertexTreeWeight k x * k x y) = 0 := by
  rw [Finset.sum_sub_distrib, sum_vertexTreeWeight_mul_rate hk x, sub_self]

/-- Unnormalized Kirchhoff vector `vertexTreeWeight k` lies in the left kernel of
`backwardGenerator k`: `w ᵥ* L = 0`. -/
theorem vertexTreeWeight_vecMul_backwardGenerator [Fintype K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) :
    vertexTreeWeight k ᵥ* backwardGenerator k = 0 := by
  classical
  ext x
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), backwardGenerator_apply_diag_erase,
    mul_neg, Finset.mul_sum]
  have hoff : ∑ y ∈ Finset.univ.erase x, vertexTreeWeight k y * backwardGenerator k y x =
      ∑ y ∈ Finset.univ.erase x, vertexTreeWeight k y * k y x :=
    Finset.sum_congr rfl fun y hy ↦ by
      rw [backwardGenerator_apply_of_ne (Finset.ne_of_mem_erase hy)]
  rw [hoff, sum_vertexTreeWeight_mul_rate_erase (fun u v _ ↦ hk.nonneg u v) x, neg_add_cancel]

/-- Normalized Kirchhoff tree-weight distribution `x ↦ w(x) / W` is a probability distribution on
`K` for irreducible jump rates on a finite nonempty state space. -/
theorem isProbDist_vertexTreeWeight_div [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) :
    ProbabilityTheory.IsProbDist (fun x : K ↦ vertexTreeWeight k x / totalTreeWeight k) := by
  rw [ProbabilityTheory.isProbDist_def]
  have hW : 0 < totalTreeWeight k := totalTreeWeight_pos hk
  refine ⟨fun x ↦ div_nonneg (vertexTreeWeight_nonneg k x) hW.le, ?_⟩
  rw [← Finset.sum_div, ← totalTreeWeight_def, div_self hW.ne']

/-- Kirchhoff spanning-tree formula for the stationary distribution:
`stationaryDist k x = vertexTreeWeight k x / totalTreeWeight k`. -/
theorem stationaryDist_eq_vertexTreeWeight_div [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (x : K) :
    stationaryDist k x = vertexTreeWeight k x / totalTreeWeight k := by
  have hsmul : (fun y : K ↦ vertexTreeWeight k y / totalTreeWeight k) =
      (totalTreeWeight k)⁻¹ • vertexTreeWeight k := by
    ext y; simp [div_eq_inv_mul]
  have hstat : (fun y : K ↦ vertexTreeWeight k y / totalTreeWeight k) ᵥ*
      backwardGenerator k = 0 := by
    rw [hsmul, Matrix.smul_vecMul, vertexTreeWeight_vecMul_backwardGenerator hk, smul_zero]
  have heq := eq_stationaryDist_of_isProbDist_of_vecMul hk
    (isProbDist_vertexTreeWeight_div hk) hstat
  exact congr_fun heq.symm x

/-- Unapplied vector form of the Kirchhoff stationary distribution formula. -/
theorem stationaryDist_eq_fun_vertexTreeWeight_div [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) :
    stationaryDist k = fun x : K ↦ vertexTreeWeight k x / totalTreeWeight k := by
  exact funext (stationaryDist_eq_vertexTreeWeight_div hk)

/-- Uniqueness characterization of the Kirchhoff formula: for irreducible jump rates on a finite
nonempty state space, a probability distribution `ρ` solves the stationary Master equation
`ρ ᵥ* backwardGenerator k = 0` if and only if `ρ x = vertexTreeWeight k x / totalTreeWeight k`
for all `x : K`. -/
theorem eq_vertexTreeWeight_div_iff_stationary [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (ρ : K → ℝ) :
    (ProbabilityTheory.IsProbDist ρ ∧ ρ ᵥ* backwardGenerator k = 0) ↔
      ρ = fun x : K ↦ vertexTreeWeight k x / totalTreeWeight k := by
  constructor
  · rintro ⟨hprob, hstat⟩
    rw [eq_stationaryDist_of_isProbDist_of_vecMul hk hprob hstat]
    exact stationaryDist_eq_fun_vertexTreeWeight_div hk
  · rintro rfl
    rw [← stationaryDist_eq_fun_vertexTreeWeight_div hk]
    exact ⟨isProbDist_stationaryDist hk, stationaryDist_vecMul_backwardGenerator hk⟩

/-- Intended-domain witness verification on the non-reversible 3-state biased cycle jump rates:
every vertex has strictly positive tree weight and `w(x) / W = 1 / 3`. -/
theorem vertexTreeWeight_div_biasedCycleRatesFin3 (x : Fin 3) :
    0 < vertexTreeWeight biasedCycleRatesFin3 x ∧
      vertexTreeWeight biasedCycleRatesFin3 x / totalTreeWeight biasedCycleRatesFin3 =
        1 / 3 := by
  refine ⟨vertexTreeWeight_pos isIrreducibleJumpRates_biasedCycleRatesFin3 x, ?_⟩
  rw [← stationaryDist_eq_vertexTreeWeight_div isIrreducibleJumpRates_biasedCycleRatesFin3 x,
    stationaryDist_biasedCycleRatesFin3]

end TreeGraftingAndKirchhoff

end Papers.arxiv_2310_19219
