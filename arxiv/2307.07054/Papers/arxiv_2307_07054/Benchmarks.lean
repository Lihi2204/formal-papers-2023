module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Cook, Keld Helsgaun, Stefan Hougardy, and Rasmus T. Schroeder, "Local elimination in the
traveling salesman problem", arXiv:2307.07054 (v1), https://arxiv.org/abs/2307.07054v1. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2307_07054.Certification
public import Papers.arxiv_2307_07054.CompressedTours
public import Papers.arxiv_2307_07054.Defs
public import Papers.arxiv_2307_07054.HamiltonTutte
public import Papers.arxiv_2307_07054.LPReducedCost
public import Papers.arxiv_2307_07054.PathOrderingReuse
public import Papers.arxiv_2307_07054.SetAndFullWitnesses
public import Papers.arxiv_2307_07054.SmallIncompatible
public import Papers.arxiv_2307_07054.Witnesses

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Benchmarks and Concrete TSP Elimination Instances

Concrete symmetric TSP benchmarks verifying the definitions and theorems from Cook, Helsgaun,
Hougardy, and Schroeder (`arXiv:2307.07054v1`), proved under standard Lean axioms:

1. **4-city quadrangle on $K_4$**: `quadLength`, `quadPerimeterTour`, `quadCrossingTour₁`,
   Flood's 2-opt, `quadTwoOptMove`, witness-family elimination, optimality, and edge fixing.
2. **Subtour LP dual & sparse/fixed LP monotonicity**: `quadSubtourDual` on canonical
   `subtourLPRelaxation ⊤` ($y_{\mathrm{eq}} = 1/2$, $y_{\mathrm{ineq}} = 0$), reduced-cost
   elimination, and `TSPLPDual.lowerBound_liftRestrictSubgraphFixed` on $C_4$.
3. **Jonker-Volgenant, full-witness & set-witness non-vacuity**:
   `isEliminatedEdge_of_jonkerVolgenant` on $K_4$, `isEliminatedEdge_of_jonkerVolgenant_top` on
   $K_4 \setminus \{s(1, 3)\}$, `isFullWitnessFamily_of_vertex`, and
   `isSetWitnessFamily_twoEdgePathNeighborWitnessFamily`.
4. **5-city pentagon on $K_5$**: universal 3-opt, `pentPathSystem`, `card_pathOrdering_two`,
   `pentLocalThreeOptMove`, `pentCompressedTour`, and `extractInsidePathCover`.
5. **TSPLIB norms, Hamilton-Tutte, Algorithm 1 & certificates**: `EUC_2D`/`CEIL_2D`,
   `quadHTGameTree`, `quadHTAlgo_eq_true`, and `quadDiagCertTree_verify`.
-/

public section

namespace Papers.arxiv_2307_07054

open Finset SimpleGraph

/-- A closed walk `Walk.cons h p` of length at least `3` whose tail `p` visits every vertex of `V`
with multiplicity `1` is a Hamiltonian cycle. -/
lemma isHamiltonianCycle_cons_of_support_count {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (h : G.Adj u v) (p : G.Walk v u)
    (hcount : ∀ a : V, p.support.count a = 1) (hlen : 3 ≤ (Walk.cons h p).length) :
    (Walk.cons h p).IsHamiltonianCycle := by
  have hp : p.IsHamiltonian := hcount
  exact ⟨Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using hp.isPath, hlen⟩,
    by simpa using hp⟩

/-! ### Part 1: 4-City Quadrangle TSP Benchmark on `Fin 4` ($K_4$) -/

section QuadrangleBenchmark

/-- Edge lengths on $K_4$: perimeter edges have length `1`, diagonals `s(0, 2), s(1, 3)` have
length `2`. -/
def quadLength (e : Sym2 (Fin 4)) : ℝ :=
  if e = s(0, 2) ∨ e = s(1, 3) then 2 else 1

lemma quadLength_def (e : Sym2 (Fin 4)) :
    quadLength e = if e = s(0, 2) ∨ e = s(1, 3) then 2 else 1 := by rfl

/-- Every edge of $K_4$ has length at least `1` under `quadLength`. -/
lemma one_le_quadLength (e : Sym2 (Fin 4)) : 1 ≤ quadLength e := by
  rw [quadLength_def]; split_ifs <;> norm_num

/-- The perimeter tour `0 → 1 → 2 → 3 → 0` on $K_4$. -/
@[expose] def quadPerimeterTour : Tour (⊤ : SimpleGraph (Fin 4)) where
  base := 0
  walk := Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
    (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
      (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 3)
        (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 3 0) Walk.nil)))
  isHamiltonianCycle := isHamiltonianCycle_cons_of_support_count _ _ (by decide) (by decide)

/-- The undirected edge set of `quadPerimeterTour` is `{s(0, 1), s(1, 2), s(2, 3), s(3, 0)}`. -/
@[simp, grind =]
theorem quadPerimeterTour_edgeSet :
    quadPerimeterTour.edgeSet = {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} := by
  rw [Tour.edgeSet_def]; decide

/-- The perimeter tour `quadPerimeterTour` has total length `4`. -/
@[simp, grind =]
theorem quadPerimeterTour_length : quadPerimeterTour.length quadLength = 4 := by
  rw [Tour.length_def, quadPerimeterTour_edgeSet]
  change ∑ e ∈ ([s(0, 1), s(1, 2), s(2, 3), s(3, 0)] : List (Sym2 (Fin 4))).toFinset,
    quadLength e = 4
  rw [List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, quadLength_def]; norm_num

/-- The crossing diagonal tour `0 → 2 → 1 → 3 → 0` on $K_4$. -/
@[expose] def quadCrossingTour₁ : Tour (⊤ : SimpleGraph (Fin 4)) where
  base := 0
  walk := Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2)
    (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 1)
      (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 3)
        (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 3 0) Walk.nil)))
  isHamiltonianCycle := isHamiltonianCycle_cons_of_support_count _ _ (by decide) (by decide)

/-- The undirected edge set of `quadCrossingTour₁` is `{s(0, 2), s(2, 1), s(1, 3), s(3, 0)}`. -/
@[simp, grind =]
theorem quadCrossingTour₁_edgeSet :
    quadCrossingTour₁.edgeSet = {s(0, 2), s(2, 1), s(1, 3), s(3, 0)} := by
  rw [Tour.edgeSet_def]; decide

/-- The crossing diagonal tour `quadCrossingTour₁` has total length `6`. -/
@[simp, grind =]
theorem quadCrossingTour₁_length : quadCrossingTour₁.length quadLength = 6 := by
  rw [Tour.length_def, quadCrossingTour₁_edgeSet]
  change ∑ e ∈ ([s(0, 2), s(2, 1), s(1, 3), s(3, 0)] : List (Sym2 (Fin 4))).toFinset,
    quadLength e = 6
  rw [List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, quadLength_def]; norm_num

/-- Flood's 2-opt condition (Equation (1)) on the crossing diagonals of the quadrangle. -/
theorem floodTwoOptCondition_quad_diagonals :
    FloodTwoOptCondition quadLength (0 : Fin 4) 2 1 3 := by
  rw [floodTwoOptCondition_iff]; simp only [quadLength_def]; norm_num

/-- The crossing diagonal pair `{s(0, 2), s(1, 3)}` is incompatible with TSP optimality on $K_4$. -/
theorem isIncompatible_quad_diagonals :
    IsIncompatible (⊤ : SimpleGraph (Fin 4)) quadLength {s(0, 2), s(1, 3)} :=
  isIncompatible_of_floodTwoOptCondition
    (by decide) (by decide) (by decide) (by decide) floodTwoOptCondition_quad_diagonals

/-- Explicit 2-opt move replacing `{s(0, 2), s(1, 3)}` by `{s(0, 1), s(2, 3)}` on
`quadCrossingTour₁`. -/
@[expose] def quadTwoOptMove :
    KOptMove (⊤ : SimpleGraph (Fin 4)) quadLength 2 quadCrossingTour₁ where
  deleted := {s(0, 2), s(1, 3)}
  added := {s(0, 1), s(2, 3)}
  newTour := quadPerimeterTour
  two_le_k := le_rfl
  deleted_subset := by rw [quadCrossingTour₁_edgeSet]; decide
  card_deleted := by decide
  card_added := by decide
  newTour_edgeSet := by rw [quadPerimeterTour_edgeSet, quadCrossingTour₁_edgeSet]; decide
  sum_added_lt_sum_deleted := by
    rw [sum_pair (by decide), sum_pair (by decide)]; simp only [quadLength_def]; norm_num

/-- `quadTwoOptMove` certifies that `quadCrossingTour₁` is not optimal. -/
theorem not_isOptimal_quadCrossingTour₁ : ¬quadCrossingTour₁.IsOptimal quadLength :=
  quadTwoOptMove.not_isOptimal

/-- No tour of $K_4$ can contain the triangle `{s(0, 2), s(1, 0), s(1, 2)}`. -/
lemma not_triangle_012_subset_tour (T : Tour (⊤ : SimpleGraph (Fin 4))) :
    ¬({s(0, 2), s(1, 0), s(1, 2)} : Finset (Sym2 (Fin 4))) ⊆ T.edgeSet := by
  intro hsub
  have h01 : s((0 : Fin 4), 1) ∈ T.edgeSet := by
    simpa [Sym2.eq_swap] using hsub (by decide : s((1 : Fin 4), 0) ∈ _)
  have h12 : s((1 : Fin 4), 2) ∈ T.edgeSet := hsub (by decide)
  have h20 : s((2 : Fin 4), 0) ∈ T.edgeSet := by
    simpa [Sym2.eq_swap] using hsub (by decide : s((0 : Fin 4), 2) ∈ _)
  exact T.not_triangle_subset_edgeSet (by decide) h01 h12 h20

/-- Every 3-edge witness set in `vertexPairWitnessFamily (⊤ : SimpleGraph (Fin 4)) s(0, 2) 1` is
incompatible with TSP optimality under `quadLength`. -/
lemma isIncompatible_of_mem_vertexPairWitnessFamily_quad_diag₀₂ {F : Finset (Sym2 (Fin 4))}
    (hF : F ∈ vertexPairWitnessFamily (⊤ : SimpleGraph (Fin 4)) s(0, 2) 1) :
    IsIncompatible (⊤ : SimpleGraph (Fin 4)) quadLength F := by
  rw [mem_vertexPairWitnessFamily_iff] at hF
  obtain ⟨x, y, hxy, h1x, h1y, rfl⟩ := hF
  have h1x' : (1 : Fin 4) ≠ x := h1x.ne
  have h1y' : (1 : Fin 4) ≠ y := h1y.ne
  have hcase :
      ({s(0, 2), s(1, 3)} : Finset (Sym2 (Fin 4))) ⊆ {s(0, 2), s(1, x), s(1, y)} ∨
        ({s(0, 2), s(1, 0), s(1, 2)} : Finset (Sym2 (Fin 4))) ⊆
          {s(0, 2), s(1, x), s(1, y)} := by
    revert x y hxy h1x' h1y'; decide
  rcases hcase with hdiag | htri
  · exact isIncompatible_quad_diagonals.mono hdiag
  · exact (isIncompatible_of_not_subset_any_tour not_triangle_012_subset_tour).mono htri

/-- Elimination of diagonal `s(0, 2)` on $K_4$ via `vertexPairWitnessFamily`. -/
theorem isEliminatedEdge_quad_diag₀₂ :
    IsEliminatedEdge (⊤ : SimpleGraph (Fin 4)) quadLength s(0, 2) :=
  isEliminatedEdge_of_isEdgeWitnessFamily
    (isEdgeWitnessFamily_vertexPairWitnessFamily (by decide) (1 : Fin 4))
    fun _ hF ↦ isIncompatible_of_mem_vertexPairWitnessFamily_quad_diag₀₂ hF

/-- Every tour of $K_4$ has total length at least `4` under `quadLength`. -/
lemma four_le_tour_length_quadLength (T : Tour (⊤ : SimpleGraph (Fin 4))) :
    4 ≤ T.length quadLength := by
  rw [Tour.length_def]
  have hcard : (T.edgeSet.card : ℝ) = 4 := by rw [T.card_edgeSet]; norm_num
  calc
    (4 : ℝ) = ∑ _e ∈ T.edgeSet, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, hcard]
    _ ≤ ∑ e ∈ T.edgeSet, quadLength e := sum_le_sum fun e _ ↦ one_le_quadLength e

/-- Global TSP optimality of `quadPerimeterTour` on `(⊤ : SimpleGraph (Fin 4), quadLength)`. -/
theorem isOptimal_quadPerimeterTour : quadPerimeterTour.IsOptimal quadLength := by
  rw [Tour.isOptimal_iff]; intro T'; rw [quadPerimeterTour_length]
  exact four_le_tour_length_quadLength T'

/-- Edge fixing of `s(0, 1)` on $K_4$ via `edgeFixingCandidateSets`. -/
theorem isFixedEdge_quad_perimeter :
    IsFixedEdge (⊤ : SimpleGraph (Fin 4)) quadLength s(0, 1) := by
  refine isFixedEdge_of_edgeFixingCandidates_incompatible fun F hF ↦ ?_
  rw [mem_edgeFixingCandidateSets_iff] at hF
  obtain ⟨u, v, x, y, ⟨hu1, hu0⟩, ⟨hv1, hv0⟩, huv, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hxy, rfl⟩ := hF
  have h1 : (0 : Fin 4) ≠ u ∧ (0 : Fin 4) ≠ v ∧ (1 : Fin 4) ≠ x ∧ (1 : Fin 4) ≠ y :=
    ⟨hu0.ne, hv0.ne, hx1.ne, hy1.ne⟩
  clear hu0 hv0 hx1 hy1
  exact isIncompatible_quad_diagonals.mono (by
    simp only [insert_subset_iff, singleton_subset_iff]
    revert u v x y hu1 hv1 huv hx0 hy0 hxy h1; decide)

/-- Edge fixing of `s(1, 2)` on $K_4$ via `edgeFixingCandidateSets`. -/
theorem isFixedEdge_quad_12 :
    IsFixedEdge (⊤ : SimpleGraph (Fin 4)) quadLength s(1, 2) := by
  refine isFixedEdge_of_edgeFixingCandidates_incompatible fun F hF ↦ ?_
  rw [mem_edgeFixingCandidateSets_iff] at hF
  obtain ⟨u, v, x, y, ⟨hu2, hu1⟩, ⟨hv2, hv1⟩, huv, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hxy, rfl⟩ := hF
  have h1 : (1 : Fin 4) ≠ u ∧ (1 : Fin 4) ≠ v ∧ (2 : Fin 4) ≠ x ∧ (2 : Fin 4) ≠ y :=
    ⟨hu1.ne, hv1.ne, hx2.ne, hy2.ne⟩
  clear hu1 hv1 hx2 hy2
  exact isIncompatible_quad_diagonals.mono (by
    simp only [insert_subset_iff, singleton_subset_iff]
    revert u v x y hu2 hv2 huv hx1 hy1 hxy h1; decide)

/-- Elimination of diagonal `s(1, 3)` on $K_4$ from the two fixed edges incident to vertex `1`. -/
theorem isEliminatedEdge_quad_diag₁₃ :
    IsEliminatedEdge (⊤ : SimpleGraph (Fin 4)) quadLength s(1, 3) :=
  isEliminatedEdge_of_isFixedEdge_two_incident (by decide) (by decide) (by decide)
    ((by decide : s((1 : Fin 4), 0) = s(0, 1)) ▸ isFixedEdge_quad_perimeter) isFixedEdge_quad_12

end QuadrangleBenchmark

/-! ### Part 2: Subtour LP Dual, Reduced-Cost Elimination, and Sparse/Fixed LP -/

section SubtourLPBenchmark

/-- Target LP reduced-cost function on $K_4$: `0` on perimeter edges and `1` on diagonals. -/
def quadReducedCost (e : Sym2 (Fin 4)) : ℝ :=
  if e = s(0, 2) ∨ e = s(1, 3) then 1 else 0

lemma quadReducedCost_def (e : Sym2 (Fin 4)) :
    quadReducedCost e = if e = s(0, 2) ∨ e = s(1, 3) then 1 else 0 := by rfl

/-- Genuine subtour LP dual solution on $K_4$ (`subtourLPRelaxation ⊤`) with `yEq v = 1 / 2` and
`yIneq _ = 0`. -/
@[expose] noncomputable def quadSubtourDual :
    TSPLPDual (subtourLPRelaxation (⊤ : SimpleGraph (Fin 4))) where
  yEq _ := 1 / 2
  yIneq _ := 0
  yIneq_nonneg _ := le_rfl

/-- On every edge of $K_4$, `quadSubtourDual.reducedCost quadLength e = quadReducedCost e`. -/
theorem quadSubtourDual_reducedCost {e : Sym2 (Fin 4)}
    (he : e ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset) :
    quadSubtourDual.reducedCost quadLength e = quadReducedCost e := by
  induction e with
  | h u v =>
    have huv : u ≠ v := by simpa [mem_edgeFinset] using he
    rw [TSPLPDual.reducedCost_apply]
    simp only [quadSubtourDual, subtourLPRelaxation_eqCoeff, subtourLPRelaxation_ineqCoeff,
      mul_ite, mul_one, mul_zero, ite_self, sum_const_zero, sub_zero]
    have hcond : ∀ w : Fin 4,
        s(u, v) ∈ cutEdges (⊤ : SimpleGraph (Fin 4)) {w} ↔ w = u ∨ w = v := by
      intro w; rw [mem_cutEdges_mk_iff, mem_singleton, mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ Or.inl h.1.symm) (fun h ↦ Or.inr h.2.symm),
        fun h ↦ h.elim (fun hw ↦ by subst hw; exact ⟨huv, Or.inl ⟨rfl, huv.symm⟩⟩)
          (fun hw ↦ by subst hw; exact ⟨huv, Or.inr ⟨huv, rfl⟩⟩)⟩
    have hsum : ∑ w : Fin 4,
        (if s(u, v) ∈ cutEdges (⊤ : SimpleGraph (Fin 4)) {w} then (1 / 2 : ℝ) else 0) = 1 := by
      simp_rw [hcond, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun w : Fin 4 ↦ w = u ∨ w = v) = {u, v} := by ext w; simp
      rw [hfilt, sum_pair huv]; norm_num
    rw [hsum, quadLength_def, quadReducedCost_def]
    split_ifs <;> norm_num

/-- The dual LP lower bound of `quadSubtourDual` on `(⊤, quadLength)` is `4`. -/
@[simp, grind =]
theorem quadSubtourDual_lowerBound : quadSubtourDual.lowerBound quadLength = 4 := by
  rw [TSPLPDual.lowerBound_def]
  have hzero : ∑ e ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset,
      max (-quadSubtourDual.reducedCost quadLength e) 0 = 0 :=
    Finset.sum_eq_zero fun e he ↦ by
      rw [quadSubtourDual_reducedCost he, quadReducedCost_def]; split_ifs <;> norm_num
  rw [hzero]
  simp only [quadSubtourDual, subtourLPRelaxation_eqRhs, subtourLPRelaxation_ineqRhs, zero_mul,
    sum_const_zero, add_zero, sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- DFJ reduced-cost elimination of `s(0, 2)` via `quadSubtourDual` and `quadPerimeterTour`. -/
theorem isEliminatedEdge_quad_diag₀₂_of_lp :
    IsEliminatedEdge (⊤ : SimpleGraph (Fin 4)) quadLength s(0, 2) := by
  refine isEliminatedEdge_of_reducedCost_gt_gap_tour quadLength quadSubtourDual quadPerimeterTour ?_
  rw [integralityGap_eq, quadSubtourDual_lowerBound, quadPerimeterTour_length,
    quadSubtourDual_reducedCost (by decide), quadReducedCost_def]; norm_num

/-- DFJ reduced-cost elimination of `s(1, 3)` via `quadSubtourDual` and `quadPerimeterTour`. -/
theorem isEliminatedEdge_quad_diag₁₃_of_lp :
    IsEliminatedEdge (⊤ : SimpleGraph (Fin 4)) quadLength s(1, 3) := by
  refine isEliminatedEdge_of_reducedCost_gt_gap_tour quadLength quadSubtourDual quadPerimeterTour ?_
  rw [integralityGap_eq, quadSubtourDual_lowerBound, quadPerimeterTour_length,
    quadSubtourDual_reducedCost (by decide), quadReducedCost_def]; norm_num

/-- The 4-cycle perimeter subgraph $C_4$ of $K_4$ (deleting both diagonals). -/
@[expose] def quadCycleGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ s(u, v) ≠ s(0, 2) ∧ s(u, v) ≠ s(1, 3)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2.1,
    by simpa [Sym2.eq_swap] using h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance : DecidableRel quadCycleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ≠ s(0, 2) ∧ s(u, v) ≠ s(1, 3)))

lemma quadCycleGraph_tour_fixes_01 (T : Tour quadCycleGraph) :
    ({s(0, 1)} : Finset (Sym2 (Fin 4))) ⊆ T.edgeSet := by
  have hcard : quadCycleGraph.edgeFinset.card = 4 := by decide
  have hEq : T.edgeSet = quadCycleGraph.edgeFinset :=
    eq_of_subset_of_card_le T.edgeSet_subset_edgeFinset (by rw [hcard, T.card_edgeSet]; decide)
  rw [hEq]; decide

/-- Sparse/fixed LP monotonicity witness (`TSPLPDual.lowerBound_liftRestrictSubgraphFixed`) on the
4-cycle subgraph `quadCycleGraph` with `s(0, 1)` fixed. -/
theorem quadSubtourDual_lowerBound_liftRestrictSubgraphFixed :
    (quadSubtourDual.liftRestrictSubgraphFixed quadLength (le_top : quadCycleGraph ≤ ⊤)
      {s(0, 1)} (by decide) quadCycleGraph_tour_fixes_01).lowerBound quadLength = 4 := by
  rw [quadSubtourDual.lowerBound_liftRestrictSubgraphFixed quadLength le_top
    {s(0, 1)} (by decide) quadCycleGraph_tour_fixes_01, quadSubtourDual_lowerBound,
    Finset.sum_eq_zero fun e he ↦ by
      rw [quadSubtourDual_reducedCost (Finset.mem_sdiff.mp he).1, quadReducedCost_def]
      split_ifs <;> norm_num,
    sum_singleton, quadSubtourDual_reducedCost (by decide), quadReducedCost_def]
  norm_num

/-- Strict sparse/fixed LP lower-bound increase when fixing `s(0, 1)` on `quadCycleGraph` for the
trivial zero dual on `subtourLPRelaxation ⊤`. -/
theorem quadZeroDual_lowerBound_lt_liftRestrictSubgraphFixed :
    let zeroDual : TSPLPDual (subtourLPRelaxation (⊤ : SimpleGraph (Fin 4))) :=
      ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ le_rfl⟩
    zeroDual.lowerBound quadLength <
      (zeroDual.liftRestrictSubgraphFixed quadLength (le_top : quadCycleGraph ≤ ⊤)
        {s(0, 1)} (by decide) quadCycleGraph_tour_fixes_01).lowerBound quadLength := by
  intro zeroDual
  refine zeroDual.lowerBound_lt_liftRestrictSubgraphFixed_of_fixed_pos quadLength
    le_top {s(0, 1)} (by decide) quadCycleGraph_tour_fixes_01 (mem_singleton_self _) ?_
  rw [TSPLPDual.reducedCost_apply]
  simp only [zeroDual, zero_mul, sum_const_zero, sub_zero, quadLength_def]; norm_num

end SubtourLPBenchmark

/-! ### Part 3: Jonker-Volgenant, Full-Witness, and Set-Witness Non-Vacuity Benchmarks -/

section FastElimAndWitnessBenchmarks

/-- Non-vacuous Jonker-Volgenant elimination of `s(0, 2)` on $K_4$ via `y = 1` (`x = 3`). -/
theorem isEliminatedEdge_quad_diag₀₂_of_jonkerVolgenant :
    IsEliminatedEdge (⊤ : SimpleGraph (Fin 4)) quadLength s(0, 2) := by
  refine isEliminatedEdge_of_jonkerVolgenant (y := (1 : Fin 4))
    (by decide) (by decide) (by decide) ?_
  intro x hx
  have hx3 : x = 3 := by revert x hx; decide
  subst hx3
  exact ⟨by decide, by decide,
    by rw [floodTwoOptCondition_iff]; simp only [quadLength_def]; norm_num⟩

/-- Sparse working subgraph $K_4 \setminus \{s(1, 3)\}$ obtained by deleting diagonal `s(1, 3)`. -/
@[expose] def quadSparseGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ s(u, v) ≠ s(1, 3)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance : DecidableRel quadSparseGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ≠ s(1, 3)))

/-- `quadSparseGraph` contains all optimal tours of `(⊤ : SimpleGraph (Fin 4), quadLength)`. -/
theorem containsAllOptimalTours_quadSparseGraph :
    ContainsAllOptimalTours quadSparseGraph quadLength := by
  have hEq : quadSparseGraph = (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(1, 3)} := by
    ext u v; simp [quadSparseGraph]
  rw [hEq]
  exact containsAllOptimalTours_deleteEdges (containsAllOptimalTours_top quadLength)
    fun e he ↦ Set.mem_singleton_iff.mp he ▸ isEliminatedEdge_quad_diag₁₃

/-- Non-vacuous sparse-subgraph Jonker-Volgenant elimination of `s(0, 2)` on `quadSparseGraph`
via `isEliminatedEdge_of_jonkerVolgenant_top` and `ContainsAllOptimalTours`. -/
theorem isEliminatedEdge_quad_diag₀₂_of_jonkerVolgenant_top :
    IsEliminatedEdge quadSparseGraph quadLength s(0, 2) := by
  refine isEliminatedEdge_of_jonkerVolgenant_top (y := (1 : Fin 4))
    containsAllOptimalTours_quadSparseGraph (by decide) (by decide) (by decide) ?_
  intro x hx; exfalso; revert x hx; decide

/-- Non-vacuous full-witness family at vertex `1` on $K_4$ (`isFullWitnessFamily_of_vertex`). -/
theorem isFullWitnessFamily_quad_vertex1 :
    IsFullWitnessFamily (⊤ : SimpleGraph (Fin 4)) quadLength
      ((((⊤ : SimpleGraph (Fin 4)).neighborFinset 1).offDiag).image
        (fun xy ↦ {s(1, xy.1), s(1, xy.2)})) :=
  isFullWitnessFamily_of_vertex quadLength 1

/-- Elimination of `s(0, 2)` on $K_4$ from `isFullWitnessFamily_quad_vertex1`. -/
theorem isEliminatedEdge_quad_diag₀₂_of_fullWitness :
    IsEliminatedEdge (⊤ : SimpleGraph (Fin 4)) quadLength s(0, 2) := by
  refine isEliminatedEdge_of_isFullWitnessFamily isFullWitnessFamily_quad_vertex1 fun F hF ↦ ?_
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hF
  rw [mem_offDiag, mem_neighborFinset, mem_neighborFinset] at hxy
  refine isIncompatible_of_mem_vertexPairWitnessFamily_quad_diag₀₂
    (mem_vertexPairWitnessFamily_iff.mpr ⟨x, y, hxy.2.2, hxy.1, hxy.2.1, ?_⟩)
  ext e; simp only [mem_union, mem_insert, mem_singleton]; tauto

/-- Non-vacuous `{s(0, 2), s(2, 1)}`-witness family at vertex `3` on $K_4$
(`isSetWitnessFamily_twoEdgePathNeighborWitnessFamily`). -/
theorem isSetWitnessFamily_quad_twoEdgePath :
    IsSetWitnessFamily (⊤ : SimpleGraph (Fin 4)) {s(0, 2), s(2, 1)}
      (twoEdgePathNeighborWitnessFamily (⊤ : SimpleGraph (Fin 4)) 0 2 1 3) :=
  isSetWitnessFamily_twoEdgePathNeighborWitnessFamily
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Non-pair incompatibility of `{s(0, 2), s(2, 1)}` via `isSetWitnessFamily_quad_twoEdgePath`. -/
theorem isIncompatible_quad_02_21_of_twoEdgePathWitness :
    IsIncompatible (⊤ : SimpleGraph (Fin 4)) quadLength {s(0, 2), s(2, 1)} := by
  refine isIncompatible_pair_of_isSetWitnessFamily isSetWitnessFamily_quad_twoEdgePath ?_
  intro F hF; rw [mem_twoEdgePathNeighborWitnessFamily_iff] at hF
  obtain ⟨u, w, huw, hu2, hw2, h3u, h3w, rfl⟩ := hF
  have h3u' : (3 : Fin 4) ≠ u := h3u.ne; have h3w' : (3 : Fin 4) ≠ w := h3w.ne
  have hsub : ({s(0, 2), s(1, 3)} : Finset (Sym2 (Fin 4))) ⊆
      {s(0, 2), s(2, 1), s(3, u), s(3, w)} := by
    revert u w huw hu2 hw2 h3u' h3w'; decide
  exact isIncompatible_quad_diagonals.mono hsub

end FastElimAndWitnessBenchmarks

/-! ### Part 4: 5-City Pentagon Benchmark ($K_5$) — Universal 3-Opt & Compressed Tours -/

section PentagonBenchmark

/-- Edge lengths on $K_5$: `{s(0, 1), s(2, 4), s(4, 3)}` have length `2`, all other edges `1`. -/
def pentLength (e : Sym2 (Fin 5)) : ℝ :=
  if e = s(0, 1) ∨ e = s(2, 4) ∨ e = s(4, 3) then 2 else 1

lemma pentLength_def (e : Sym2 (Fin 5)) :
    pentLength e = if e = s(0, 1) ∨ e = s(2, 4) ∨ e = s(4, 3) then 2 else 1 := by rfl

/-- Universal 3-opt condition (Equation (2), Figure 6) on `a = 0, b = 1, x = 2, y = 4, z = 3`. -/
theorem universalThreeOptCondition_pent :
    UniversalThreeOptCondition pentLength (0 : Fin 5) 1 2 4 3 := by
  rw [universalThreeOptCondition_iff]; simp only [pentLength_def]; norm_num

/-- Incompatibility of `{s(0, 1), s(2, 4), s(4, 3)}` on $K_5$ by the universal 3-opt theorem. -/
theorem isIncompatible_pent_threeEdges :
    IsIncompatible (⊤ : SimpleGraph (Fin 5)) pentLength {s(0, 1), s(2, 4), s(4, 3)} :=
  isIncompatible_of_universalThreeOptCondition
    (by decide) (by decide) (by decide) universalThreeOptCondition_pent

/-- Concrete 2-component `PathSystem (⊤ : SimpleGraph (Fin 5)) 2` consisting of $p_0 : 0 \to 1$
and $p_1 : 2 \to 4 \to 3$. -/
@[expose] def pentPathSystem : PathSystem (⊤ : SimpleGraph (Fin 5)) 2 where
  startVert := Fin.cases 0 (fun _ ↦ 2)
  endVert := Fin.cases 1 (fun _ ↦ 3)
  start_ne_end := by decide
  path := Fin.cases
    (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 0 1) Walk.nil)
    (fun _ ↦ Walk.cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 2 4)
      (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 4 3) Walk.nil))
  isPath := fun i ↦ Walk.IsPath.mk' (by revert i; decide)
  pairwise_disjoint_support := by decide

/-- The total edge set of `pentPathSystem` is `{s(0, 1), s(2, 4), s(4, 3)}`. -/
@[simp, grind =]
theorem pentPathSystem_edgeSet :
    pentPathSystem.edgeSet = {s(0, 1), s(2, 4), s(4, 3)} := by
  ext e; rw [PathSystem.mem_edgeSet_iff]; simp only [PathSystem.mem_pathEdges_iff]
  revert e; decide

/-- The vertex set $V_F$ of `pentPathSystem` is all of `Fin 5`. -/
@[simp, grind =]
theorem pentPathSystem_vertexSet : pentPathSystem.vertexSet = Finset.univ := by
  ext v; rw [PathSystem.mem_vertexSet_iff]; simp only [mem_univ, iff_true]; revert v; decide

/-- For a 2-component path system ($m = 2$), there are $2^{2-1}(2-1)! = 2$ path orderings. -/
theorem card_pathOrdering_two : Fintype.card (PathOrdering 2) = 2 := by
  rw [card_pathOrdering (by decide : 1 ≤ 2)]; decide

/-- Local 3-opt move on `pentPathSystem.edgeSet` replacing `{s(0, 1), s(2, 4), s(4, 3)}` with
`{s(0, 4), s(1, 4), s(2, 3)}`. -/
@[expose] def pentLocalThreeOptMove : LocalKOptMove pentLength 3 pentPathSystem.edgeSet where
  deleted := {s(0, 1), s(2, 4), s(4, 3)}
  added := {s(0, 4), s(1, 4), s(2, 3)}
  two_le_k := by decide
  deleted_subset := by rw [pentPathSystem_edgeSet]
  card_deleted := by decide
  card_added := by decide
  sum_added_lt_sum_deleted := by
    change ∑ e ∈ ([s(0, 4), s(1, 4), s(2, 3)] : List (Sym2 (Fin 5))).toFinset, pentLength e <
      ∑ e ∈ ([s(0, 1), s(2, 4), s(4, 3)] : List (Sym2 (Fin 5))).toFinset, pentLength e
    rw [List.sum_toFinset _ (by decide), List.sum_toFinset _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pentLength_def]; norm_num

/-- Concrete compressed tour $T_F(\mathrm{id}, \mathbf{0})$ on `↥pentPathSystem.vertexSet`. -/
@[expose] noncomputable def pentCompressedTour :
    Tour (⊤ : SimpleGraph ↥pentPathSystem.vertexSet) :=
  pentPathSystem.compressedTour (by decide : 1 ≤ 2)
    (by rw [pentPathSystem_vertexSet]; decide) (PathOrdering.trivial 2)

/-- Lifting the edges of `pentCompressedTour` back into `Sym2 (Fin 5)` yields the 5-cycle
`{s(0, 1), s(2, 4), s(4, 3), s(1, 2), s(3, 0)}`. -/
theorem pentCompressedTour_edgeSet_image :
    pentCompressedTour.edgeSet.image (Sym2.map Subtype.val) =
      {s(0, 1), s(2, 4), s(4, 3), s(1, 2), s(3, 0)} := by
  rw [pentCompressedTour, PathSystem.compressedTour_edgeSet_image,
    PathSystem.compressedTourEdges_def, pentPathSystem_edgeSet]
  have hout : pentPathSystem.outsideMatching (PathOrdering.trivial 2) = {s(1, 2), s(3, 0)} := by
    ext e; rw [PathSystem.mem_outsideMatching_iff]
    simp only [PathSystem.outsideEdge_def, PathOrdering.perm_trivial, PathOrdering.orient_trivial,
      Equiv.refl_apply, PathSystem.exitVert_false, PathSystem.entryVert_false, nextFin_def]
    revert e; decide
  rw [hout]; decide

/-- Non-vacuous witness of Extraction Theorem A (`extractInsidePathCover`) on `pentPathSystem` and
`pentCompressedTour`. -/
theorem exists_extractInsidePathCover_pent :
    ∃ cov : InsidePathCover pentPathSystem (⊤ : SimpleGraph (Fin 5)),
      cov.inside.FormsEndpointCircuit (PathOrdering.trivial 2) ∧
      cov.edgeSet = pentPathSystem.edgeSet := by
  obtain ⟨cov, hCirc, hEdges⟩ := extractInsidePathCover pentPathSystem (by decide : 1 ≤ 2)
    (PathOrdering.trivial 2) pentCompressedTour
    (by rw [pentCompressedTour, PathSystem.compressedTour_edgeSet]; exact subset_union_right)
  refine ⟨cov, hCirc, ?_⟩
  rw [hEdges, pentCompressedTour, PathSystem.compressedTour_edgeSet,
    Finset.union_sdiff_cancel_right (pentPathSystem.disjoint_edgeSetSub_outsideMatchingSub _
      (by rw [pentPathSystem_vertexSet]; decide))]
  exact pentPathSystem.image_liftEdgeSub_edgeSetSub

/-- For $m = 2$, extending `PathOrdering.trivial 2` to $3$ paths yields exactly $2 \cdot 2 = 4$
orderings (Section 5.1.2). -/
theorem card_pathOrdering_extensions_two :
    Fintype.card
      {ord' : PathOrdering 3 // ord'.restrict (by decide : 1 ≤ 2) = PathOrdering.trivial 2} = 4 :=
  card_pathOrdering_extensions (by decide : 1 ≤ 2) (PathOrdering.trivial 2)

/-- Concrete witness of uniform nowhere 3-optimality on `pentPathSystem` via the universal 3-opt
reconnection (`isUniformlyNowhereKOptimal_of_exists_in_class`). -/
theorem isUniformlyNowhereKOptimal_pent :
    IsUniformlyNowhereKOptimal (⊤ : SimpleGraph (Fin 5)) pentLength 3 pentPathSystem := by
  refine isUniformlyNowhereKOptimal_of_exists_in_class (by decide : 1 ≤ 2) fun ord ⟨T, hT⟩ ↦ ?_
  have hP : pentPathSystem.edgeSet ⊆ T.edgeSet := (PathSystem.mem_orderingClass_iff.mp hT).1
  rw [pentPathSystem_edgeSet] at hP
  obtain ⟨T', hE, _⟩ := T.exists_threeOpt_reconnection pentLength
    (a := (0 : Fin 5)) (b := 1) (x := 2) (y := 4) (z := 3)
    (hP (by simp)) (hP (by simp)) (hP (by simp)) (by decide) (by decide) (by decide)
  exact ⟨T, hT, pentLocalThreeOptMove.toKOptMove (by rw [pentPathSystem_edgeSet]; exact hP) T' hE,
    pentLocalThreeOptMove.toKOptMove_deleted_subset _ _ _⟩

/-- `pentPathSystem.edgeSet` is nowhere 3-optimal in `(⊤, pentLength)`. -/
theorem isNowhereKOptimal_pentPathSystem :
    IsNowhereKOptimal (⊤ : SimpleGraph (Fin 5)) pentLength 3 pentPathSystem.edgeSet :=
  isUniformlyNowhereKOptimal_pent.isNowhereKOptimal

end PentagonBenchmark

/-! ### Part 5: TSPLIB `EUC_2D`/`CEIL_2D`, Hamilton-Tutte, Algorithm 1, and Certificates -/

section TSPLIBAndHamiltonTutteBenchmarks

/-- The Euclidean distance between `(0, 0)` and `(3, 4)` in $\mathbb{R}^2$ is `5`. -/
@[simp, grind =]
theorem euclideanDist2D_zero_three_four : euclideanDist2D (0, 0) (3, 4) = 5 := by
  rw [euclideanDist2D_def, show ((0 : ℝ) - 3) ^ 2 + ((0 : ℝ) - 4) ^ 2 = 5 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]

/-- The TSPLIB `EUC_2D` distance between `(0, 0)` and `(3, 4)` is `5`. -/
@[simp, grind =]
theorem euc2dDist_zero_three_four : euc2dDist (0, 0) (3, 4) = 5 := by
  rw [euc2dDist_def, euclideanDist2D_zero_three_four]; exact Int.floor_eq_iff.mpr ⟨by norm_num,
    by norm_num⟩

/-- The TSPLIB `CEIL_2D` distance between `(0, 0)` and `(3, 4)` is `5`. -/
@[simp, grind =]
theorem ceil2dDist_zero_three_four : ceil2dDist (0, 0) (3, 4) = 5 := by
  rw [ceil2dDist_def, euclideanDist2D_zero_three_four]; exact Int.ceil_eq_iff.mpr ⟨by norm_num,
    by norm_num⟩

/-- The TSPLIB `CEIL_2D` distance between `(0, 0)` and `(1, 1)` is $\lceil\sqrt{2}\rceil = 2$. -/
@[simp, grind =]
theorem ceil2dDist_zero_one_one : ceil2dDist (0, 0) (1, 1) = 2 := by
  rw [ceil2dDist_def, euclideanDist2D_def,
    show ((0 : ℝ) - 1) ^ 2 + ((0 : ℝ) - 1) ^ 2 = 2 by norm_num]
  refine Int.ceil_eq_iff.mpr ⟨?_, by norm_num⟩
  norm_num; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Concrete complexity threshold configuration (`HTThresholdConfig`) for $t = 1$ and `+4` edges. -/
@[expose] def quadThresholdConfig : HTThresholdConfig := ⟨5, 1, 4, 10, 5, 1⟩

/-- Concrete Hamilton-Tutte game tree rooted at `{s(0, 2)}` with Tutte move `1` on $K_4$. -/
@[expose] def quadHTGameTree : HTGameTree (Fin 4) :=
  HTGameTree.node {s(0, 2)} 1
    [HTGameTree.leaf {s(0, 2), s(1, 0), s(1, 2)},
     HTGameTree.leaf {s(0, 2), s(1, 0), s(1, 3)},
     HTGameTree.leaf {s(0, 2), s(1, 2), s(1, 3)}]

/-- The incident degree of vertex `1 : Fin 4` in `{s(0, 2)}` is `0`. -/
lemma incidentDegree_quad_diag₀₂_one :
    incidentDegree ({s(0, 2)} : Finset (Sym2 (Fin 4))) 1 = 0 := by
  rw [incidentDegree_def, incidentEdges_def]; decide

/-- `quadHTGameTree` is a valid Hamilton-Tutte game tree on $K_4$. -/
theorem quadHTGameTree_isValidFor : quadHTGameTree.IsValidFor (⊤ : SimpleGraph (Fin 4)) := by
  rw [quadHTGameTree, HTGameTree.isValidFor_node]
  refine ⟨by decide, fun H hH ↦ ?_, fun c hc ↦ ?_⟩
  · rw [hamiltonReveals_of_incidentDegree_eq_zero incidentDegree_quad_diag₀₂_one] at hH
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      HTGameTree.rootEdgeSet_leaf]
    obtain ⟨⟨u, w⟩, huw, rfl⟩ := mem_image.mp hH; revert u w huw; decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      · simp only [HTGameTree.rootEdgeSet_leaf, HTGameTree.isValidFor_leaf]; decide

/-- Decidable leaf incompatibility checker on $K_4$ for `vertexPairWitnessFamily ⊤ s(0, 2) 1`. -/
@[expose] def quadLeafChecker (F : Finset (Sym2 (Fin 4))) : Bool :=
  decide (F ∈ vertexPairWitnessFamily (⊤ : SimpleGraph (Fin 4)) s(0, 2) 1)

/-- Soundness of `quadLeafChecker` for `IsIncompatible (⊤ : SimpleGraph (Fin 4)) quadLength`. -/
theorem quadLeafChecker_sound (F : Finset (Sym2 (Fin 4))) (h : quadLeafChecker F = true) :
    IsIncompatible (⊤ : SimpleGraph (Fin 4)) quadLength F :=
  isIncompatible_of_mem_vertexPairWitnessFamily_quad_diag₀₂ (of_decide_eq_true h)

private lemma quadLeafChecker_union_hamiltonReveal {H : Finset (Sym2 (Fin 4))}
    (hH : H ∈ hamiltonReveals (⊤ : SimpleGraph (Fin 4)) {s(0, 2)} 1) :
    quadLeafChecker ({s(0, 2)} ∪ H) = true := by
  rw [hamiltonReveals_of_incidentDegree_eq_zero incidentDegree_quad_diag₀₂_one] at hH
  rw [quadLeafChecker, decide_eq_true_eq, mem_vertexPairWitnessFamily_iff]
  obtain ⟨⟨u, w⟩, huw, rfl⟩ := mem_image.mp hH; rw [mem_offDiag] at huw
  refine ⟨u, w, huw.2.2, (mem_neighborFinset _ _ _).mp huw.1,
    (mem_neighborFinset _ _ _).mp huw.2.1, by ext e; simp only [mem_union, mem_insert,
      mem_singleton]⟩

/-- Non-vacuous execution of Algorithm 1 (`hamiltonTutteAlgo`) on $K_4$ for `s(0, 2)` with
`t = 1` and `fuel = 1`. -/
theorem quadHTAlgo_eq_true :
    hamiltonTutteAlgo (⊤ : SimpleGraph (Fin 4)) (fun _ ↦ false) quadLeafChecker
      (fun _ ↦ [1]) 1 s(0, 2) 1 = true := by
  rw [hamiltonTutteAlgo_eq_true_iff]; intro F₀ hF₀
  obtain ⟨_, _, p, hp, rfl⟩ := mem_centeredPathWitnessFamily_iff.mp hF₀
  rw [Walk.isCenteredPath_iff, centerEdgeIdx_def] at hp
  have hF₀_eq : p.edges.toFinset = {s(0, 2)} := by
    have hlen : p.edges.length = 1 := by rw [Walk.length_edges, hp.2.1]
    rcases hpe : p.edges with _ | ⟨e₀, _ | ⟨_, _⟩⟩
    · simp [hpe] at hlen
    · simp [show e₀ = s(0, 2) by simpa [hpe] using hp.2.2]
    · simp [hpe] at hlen
  rw [hF₀_eq, tutteMoveAlgo_succ]
  by_cases hchk : quadLeafChecker {s(0, 2)} = true
  · simp [hchk]
  · simp only [Bool.false_eq_true, ↓reduceIte, hchk, List.any_cons, List.any_nil, Bool.or_false,
      hamiltonRevealAlgo_eq_true_iff, tutteMoveAlgo_zero]
    exact fun H hH ↦ quadLeafChecker_union_hamiltonReveal hH

/-- End-to-end Algorithm 1 soundness witness on $K_4$ eliminating `s(0, 2)`. -/
theorem isEliminatedEdge_quad_diag₀₂_of_hamiltonTutteAlgo :
    IsEliminatedEdge (⊤ : SimpleGraph (Fin 4)) quadLength s(0, 2) :=
  isEliminatedEdge_of_hamiltonTutteAlgo_eq_true quadLeafChecker_sound
    (by decide) (by decide) quadHTAlgo_eq_true

/-- Stored Hamilton-Tutte certificate root node eliminating `s(0, 2)` via Tutte move `1`. -/
@[expose] def quadDiagCertNode : HTCertNode (Fin 4) := HTCertNode.mk {s(0, 2)} 1 []

/-- Stored Hamilton-Tutte certificate tree targeting `.edgeElim s(0, 2)` on $K_4$. -/
@[expose] def quadDiagCertTree : HTCertTree (Fin 4) :=
  ⟨.edgeElim s(0, 2), quadDiagCertNode, 5, 5, 1⟩

/-- The depth-first certificate verifier `HTCertTree.verify` succeeds on `quadDiagCertTree`. -/
theorem quadDiagCertTree_verify :
    quadDiagCertTree.verify (⊤ : SimpleGraph (Fin 4)) quadLeafChecker = true := by
  rw [HTCertTree.verify_def]
  simp only [quadDiagCertTree, quadDiagCertNode, HTCertNode.nodeCount_mk, HTCertNode.depth_mk,
    HTCertNode.hamiltonReveal_mk, List.foldr_nil, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨by decide, by decide⟩, trivial, verifyHTCertNode_mk_eq_true_iff.mpr fun H hH ↦ ?_⟩
  rw [empty_union] at hH ⊢; rw [verifyHTCertReveal_nil]
  exact quadLeafChecker_union_hamiltonReveal hH

/-- End-to-end certificate verification soundness on $K_4$ eliminating `s(0, 2)`. -/
theorem isEliminatedEdge_quad_diag₀₂_of_certTree :
    IsEliminatedEdge (⊤ : SimpleGraph (Fin 4)) quadLength s(0, 2) :=
  quadDiagCertTree.isEliminatedEdge_of_verify_eq_true quadLeafChecker_sound rfl
    quadDiagCertTree_verify

end TSPLIBAndHamiltonTutteBenchmarks

end Papers.arxiv_2307_07054
