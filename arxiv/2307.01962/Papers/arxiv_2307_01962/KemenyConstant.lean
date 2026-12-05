module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Zhou, Changjiang Bu, "Oriented
   spanning trees and stationary distribution of digraphs", arXiv:2307.01962,
   https://arxiv.org/abs/2307.01962, DOI: https://doi.org/10.1016/j.aam.2023.102576. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01962.Defs
public import Papers.arxiv_2307_01962.MatrixPrelims
public import PaperLib.Probability.MarkovChain.FundamentalMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Stationary Distribution, Kemeny's Constant, and Spectral Identity for `arXiv:2307.01962`

Formalizes the random-walk stationary distribution, mean first passage time, Kemeny's constant,
and the eigenvalue identity for Kemeny's constant from `arXiv:2307.01962` (*Oriented spanning
trees and stationary distribution of digraphs*) under standard Lean axioms:

1. **Stationary distribution (`stationaryDist`, `unitStationaryDist`)**: unichain structure of
   `transitionMatrix D w` on strongly connected positively weighted finite digraphs with positive
   outdegrees everywhere, positivity, normalization, stationarity, uniqueness, and cofactor /
   tree-enumerator formulas (Section 2 & Lemma 2.3).
2. **Mean first passage time and Kemeny's constant (`meanFirstPassageTime`, `kemenyConstantAt`,
   `kemenyConstant`, `unitKemenyConstant`)**: discrete Markov-kernel hitting times `m_{ij}`,
   finiteness guard, starting-vertex independence of `∑_{j ≠ i} m_{ij} π_j`, and trace formula via
   the Kemeny–Snell fundamental matrix (Section 2).
3. **Rectangular characteristic polynomial identity and spectral formula**: commutativity identity
   `X_pow_mul_charpoly_mul_comm` (`X^|β| charpoly(RS) = X^|α| charpoly(SR)`) and both multiset
   (`kemenyConstant_eq_sum_eigenvalue_inv_multiset`) and `Fin (n + 1)` indexed
   (`lemma2_4_kemenyConstant_eigenvalues`, `exists_eigenvalues_transitionMatrix`) forms of Lemma
   2.4 (`\label{lem2.4}`, `K(G) = ∑_{i=2}^n 1 / (1 - λ_i)`).

## Formalization Notes

None. Positive outdegree at every vertex is stated explicitly for the 1-vertex case and holds
automatically under `[Nontrivial V]` via `outDegree_pos_of_isStronglyConnected`.
-/

public section

open ProbabilityTheory
open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2307_01962

/-! ### 1. Unichain Structure and Canonical Stationary Distribution -/

section StationaryDistribution

private theorem measurableSpace_eq_top_of_singleton {α : Type*} [Finite α]
    (m : MeasurableSpace α) (hm : @MeasurableSingletonClass α m) : m = ⊤ := by
  ext s; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  let _ : MeasurableSpace α := m; have _ : MeasurableSingletonClass α := hm
  exact (Set.toFinite s).measurableSet

section DecidableUnichain
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
/-- For a strongly connected weighted digraph on a nonempty finite vertex type with positive
outdegrees everywhere and positive arc weights, `transitionMatrix D w` is a unichain. -/
theorem isUnichain_transitionMatrix (D : Digraph V) (hconn : D.IsStronglyConnected)
    (hd_out : ∀ u, 0 < D.outDegree u) {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) :
    (transitionMatrix D w).IsUnichain :=
  (isIrreducible_transitionMatrix D hconn hw hd_out).isUnichain
    (isStochasticMatrix_transitionMatrix D (fun e ↦ (hw e).le)
      (fun u ↦ weightedOutDeg_pos hw (hd_out u)))

/-- Unweighted specialization: `unitTransitionMatrix D` is a unichain on any strongly connected
nonempty finite digraph with positive outdegrees everywhere. -/
theorem isUnichain_unitTransitionMatrix (D : Digraph V) (hconn : D.IsStronglyConnected)
    (hd_out : ∀ u, 0 < D.outDegree u) : (unitTransitionMatrix D).IsUnichain := by
  rw [unitTransitionMatrix_def]
  exact isUnichain_transitionMatrix D hconn hd_out (fun _ ↦ zero_lt_one)
end DecidableUnichain

/-- Canonical stationary probability distribution vector `π(G)` of `(D, w)`. -/
noncomputable def stationaryDist {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V)
    (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) : V → ℝ := by
  classical exact (isUnichain_transitionMatrix D hconn hd_out hw).stationary
/-- Definitional expansion of `stationaryDist`. -/
theorem stationaryDist_def {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V)
    (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) : stationaryDist D hconn hd_out hw =
      let _ := Classical.decEq V; (isUnichain_transitionMatrix D hconn hd_out hw).stationary := by
  unfold stationaryDist; rfl
/-- Over any `DecidableEq V`, `stationaryDist` agrees with `IsUnichain.stationary`. -/
theorem stationaryDist_eq_unichain_stationary {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) : stationaryDist D hconn hd_out hw =
      (isUnichain_transitionMatrix D hconn hd_out hw).stationary := by
  rw [stationaryDist_def]; congr! 1

section WeightedStationaryProps
variable {V : Type*} [Fintype V] [Nonempty V]
  (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
  {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e)
/-- Every entry of `stationaryDist D hconn hd_out hw` is strictly positive. -/
theorem stationaryDist_pos (u : V) : 0 < stationaryDist D hconn hd_out hw u := by
  classical
  rw [stationaryDist_eq_unichain_stationary]
  have hP := isUnichain_transitionMatrix D hconn hd_out hw
  have huniv := (isIrreducible_transitionMatrix D hconn hw hd_out).uniqueClosedClass_eq_univ hP
  exact (hP.stationary_pos_iff_mem_uniqueClosedClass u).mpr (huniv ▸ Set.mem_univ u)
/-- Every entry of `stationaryDist D hconn hd_out hw` is nonnegative. -/
theorem stationaryDist_nonneg (u : V) : 0 ≤ stationaryDist D hconn hd_out hw u :=
  (stationaryDist_pos D hconn hd_out hw u).le
/-- The entries of `stationaryDist D hconn hd_out hw` sum to `1`. -/
@[simp] theorem sum_stationaryDist : ∑ u : V, stationaryDist D hconn hd_out hw u = 1 := by
  classical
  rw [stationaryDist_eq_unichain_stationary]
  exact (isUnichain_transitionMatrix D hconn hd_out hw).isProbDist_stationary.sum_eq_one
/-- Left eigenvector stationarity `π ᵥ* P = π` for `stationaryDist`. -/
@[simp] theorem stationaryDist_vecMul :
    stationaryDist D hconn hd_out hw ᵥ* transitionMatrix D w =
      stationaryDist D hconn hd_out hw := by
  classical
  rw [stationaryDist_eq_unichain_stationary]
  exact (isStationaryMeasure_iff (transitionMatrix D w) _).mp
    (isUnichain_transitionMatrix D hconn hd_out hw).isStationaryMeasure_stationary
/-- Uniqueness of the stationary probability distribution on `(D, w)`. -/
theorem eq_stationaryDist_of_stationary {π : V → ℝ} (hπ_nonneg : ∀ u, 0 ≤ π u)
    (hπ_sum : ∑ u, π u = 1) (hπP : π ᵥ* transitionMatrix D w = π) :
    π = stationaryDist D hconn hd_out hw := by
  classical
  rw [stationaryDist_eq_unichain_stationary]
  exact (isUnichain_transitionMatrix D hconn hd_out hw).eq_stationary
    ⟨hπ_nonneg, hπ_sum⟩ ((isStationaryMeasure_iff (transitionMatrix D w) π).mpr hπP)
/-- Normalized oriented-spanning-tree enumerator formula for `stationaryDist`. -/
theorem stationaryDist_eq_treeEnumerator_div (u : V) : stationaryDist D hconn hd_out hw u =
    weightedTreeEnumerator D (fun e ↦ w e / weightedOutDeg D w e.tail) u /
      ∑ v : V, weightedTreeEnumerator D (fun e ↦ w e / weightedOutDeg D w e.tail) v :=
  stationaryVec_transitionMatrix_eq_treeEnumerator_div D hconn hd_out hw
    (stationaryDist_pos D hconn hd_out hw) (sum_stationaryDist D hconn hd_out hw)
    (stationaryDist_vecMul D hconn hd_out hw) u
end WeightedStationaryProps

/-- Principal-cofactor formula `π u = det((1 - P)(u, u)) / ∑ v, det((1 - P)(v, v))`. -/
theorem stationaryDist_eq_cofactor_div {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) (u : V) : stationaryDist D hconn hd_out hw u =
      ((1 - transitionMatrix D w).submatrix (fun x : {y : V // y ≠ u} ↦ x.1)
          (fun x : {y : V // y ≠ u} ↦ x.1)).det /
        ∑ v : V, ((1 - transitionMatrix D w).submatrix (fun x : {y : V // y ≠ v} ↦ x.1)
          (fun x : {y : V // y ≠ v} ↦ x.1)).det :=
  stationaryVec_transitionMatrix_eq_cofactor_div D hconn hd_out hw
    (stationaryDist_pos D hconn hd_out hw) (sum_stationaryDist D hconn hd_out hw)
    (stationaryDist_vecMul D hconn hd_out hw) u

/-- Canonical stationary distribution `π(G)` of an unweighted strongly connected digraph `D`. -/
noncomputable def unitStationaryDist {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V)
    (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u) : V → ℝ :=
  stationaryDist D hconn hd_out (fun _ ↦ (zero_lt_one : (0 : ℝ) < 1))

section UnitStationary
variable {V : Type*} [Fintype V] [Nonempty V]
  (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
/-- Definitional expansion of `unitStationaryDist`. -/
theorem unitStationaryDist_def : unitStationaryDist D hconn hd_out =
    stationaryDist D hconn hd_out (fun _ ↦ (zero_lt_one : (0 : ℝ) < 1)) := by
  unfold unitStationaryDist; rfl
/-- Strict positivity of `unitStationaryDist`. -/
theorem unitStationaryDist_pos (u : V) : 0 < unitStationaryDist D hconn hd_out u := by
  rw [unitStationaryDist_def]; exact stationaryDist_pos D hconn hd_out _ u
/-- The entries of `unitStationaryDist D hconn hd_out` sum to `1`. -/
@[simp] theorem sum_unitStationaryDist : ∑ u : V, unitStationaryDist D hconn hd_out u = 1 := by
  rw [unitStationaryDist_def]; exact sum_stationaryDist D hconn hd_out _
/-- Left eigenvector stationarity `π ᵥ* unitTransitionMatrix D = π` for `unitStationaryDist`. -/
@[simp] theorem unitStationaryDist_vecMul :
    unitStationaryDist D hconn hd_out ᵥ* unitTransitionMatrix D =
      unitStationaryDist D hconn hd_out := by
  rw [unitStationaryDist_def, unitTransitionMatrix_def]
  exact stationaryDist_vecMul D hconn hd_out _
/-- Uniqueness characterization of `unitStationaryDist`. -/
theorem eq_unitStationaryDist_of_stationary {π : V → ℝ} (hπ_nonneg : ∀ u, 0 ≤ π u)
    (hπ_sum : ∑ u, π u = 1) (hπP : π ᵥ* unitTransitionMatrix D = π) :
    π = unitStationaryDist D hconn hd_out := by
  rw [unitStationaryDist_def]; rw [unitTransitionMatrix_def] at hπP
  exact eq_stationaryDist_of_stationary D hconn hd_out _ hπ_nonneg hπ_sum hπP
end UnitStationary

/-- Principal-cofactor formula for `unitStationaryDist`. -/
theorem unitStationaryDist_eq_cofactor_div {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u) (u : V) :
    unitStationaryDist D hconn hd_out u =
      ((1 - unitTransitionMatrix D).submatrix (fun x : {y : V // y ≠ u} ↦ x.1)
          (fun x : {y : V // y ≠ u} ↦ x.1)).det /
        ∑ v : V, ((1 - unitTransitionMatrix D).submatrix (fun x : {y : V // y ≠ v} ↦ x.1)
          (fun x : {y : V // y ≠ v} ↦ x.1)).det := by
  rw [unitStationaryDist_def, unitTransitionMatrix_def]
  exact stationaryDist_eq_cofactor_div D hconn hd_out _ u

/-- Principal-cofactor formula for `stationaryDist` on `[Nontrivial V]`. -/
theorem stationaryDist_eq_cofactor_div_of_nontrivial {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (D : Digraph V) (hconn : D.IsStronglyConnected)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) (u : V) :
    stationaryDist D hconn (outDegree_pos_of_isStronglyConnected hconn) hw u =
      ((1 - transitionMatrix D w).submatrix (fun x : {y : V // y ≠ u} ↦ x.1)
          (fun x : {y : V // y ≠ u} ↦ x.1)).det /
        ∑ v : V, ((1 - transitionMatrix D w).submatrix (fun x : {y : V // y ≠ v} ↦ x.1)
          (fun x : {y : V // y ≠ v} ↦ x.1)).det :=
  stationaryDist_eq_cofactor_div D hconn (outDegree_pos_of_isStronglyConnected hconn) hw u

/-- Principal-cofactor formula for `unitStationaryDist` on `[Nontrivial V]`. -/
theorem unitStationaryDist_eq_cofactor_div_of_nontrivial {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (D : Digraph V) (hconn : D.IsStronglyConnected) (u : V) :
    unitStationaryDist D hconn (outDegree_pos_of_isStronglyConnected hconn) u =
      ((1 - unitTransitionMatrix D).submatrix (fun x : {y : V // y ≠ u} ↦ x.1)
          (fun x : {y : V // y ≠ u} ↦ x.1)).det /
        ∑ v : V, ((1 - unitTransitionMatrix D).submatrix (fun x : {y : V // y ≠ v} ↦ x.1)
          (fun x : {y : V // y ≠ v} ↦ x.1)).det :=
  unitStationaryDist_eq_cofactor_div D hconn (outDegree_pos_of_isStronglyConnected hconn) u

end StationaryDistribution

/-! ### 2. Markov Kernel, Mean First Passage Time, and Kemeny's Constant -/

section MeanFirstPassageAndKemeny

private theorem meanHittingTime_congr {α : Type*} [MeasurableSpace α]
    {κ₁ κ₂ : Kernel α α} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (hκ : κ₁ = κ₂) (i j : α) : κ₁.meanHittingTime i j = κ₂.meanHittingTime i j := by
  subst hκ; congr!

section KernelAndHitting
variable {V : Type*} [Fintype V]
/-- Discrete-time Markov kernel on `V` induced by `transitionMatrix D w`. -/
noncomputable def digraphMarkovKernel [MeasurableSpace V] [MeasurableSingletonClass V]
    (D : Digraph V) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) : Kernel V V := by
  classical exact Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic
    (isStochasticMatrix_transitionMatrix D (fun e ↦ (hw e).le)
      (fun u ↦ weightedOutDeg_pos hw (hd_out u))))
/-- Definitional expansion of `digraphMarkovKernel`. -/
theorem digraphMarkovKernel_def [MeasurableSpace V] [MeasurableSingletonClass V]
    (D : Digraph V) (hd_out : ∀ u, 0 < D.outDegree u) {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) :
    digraphMarkovKernel D hd_out hw = let _ := Classical.decEq V
      Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic
        (isStochasticMatrix_transitionMatrix D (fun e ↦ (hw e).le)
          (fun u ↦ weightedOutDeg_pos hw (hd_out u)))) := by
  unfold digraphMarkovKernel; rfl
instance instIsMarkovKernelDigraphMarkovKernel [MeasurableSpace V] [MeasurableSingletonClass V]
    (D : Digraph V) (hd_out : ∀ u, 0 < D.outDegree u) {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) :
    IsMarkovKernel (digraphMarkovKernel D hd_out hw) := by
  rw [digraphMarkovKernel_def]; let _ := Classical.decEq V; infer_instance
/-- Over any `DecidableEq V`, `digraphMarkovKernel` agrees with `rowStochastic.toKernel`. -/
theorem digraphMarkovKernel_eq_toKernel [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (D : Digraph V) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) : digraphMarkovKernel D hd_out hw =
      Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic
        (isStochasticMatrix_transitionMatrix D (fun e ↦ (hw e).le)
          (fun u ↦ weightedOutDeg_pos hw (hd_out u)))) := by
  rw [digraphMarkovKernel_def]; congr! 1
/-- Transition mass of `digraphMarkovKernel` from `u` to `{v}` equals `ENNReal.ofReal P_{uv}`. -/
@[simp] theorem digraphMarkovKernel_apply_singleton [MeasurableSpace V]
    [MeasurableSingletonClass V] (D : Digraph V) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) (u v : V) :
    digraphMarkovKernel D hd_out hw u {v} = ENNReal.ofReal (transitionMatrix D w u v) := by
  classical
  rw [digraphMarkovKernel_eq_toKernel, Matrix.rowStochastic.toKernel_apply_singleton,
    ← ENNReal.ofReal_coe_nnreal, IsStochasticMatrix.coe_toRowStochastic_apply]
/-- Finiteness guard: on a strongly connected positively weighted finite digraph with positive
outdegrees everywhere, the `ℝ≥0∞`-valued mean hitting time between any two vertices is finite. -/
theorem meanHittingTime_digraphMarkovKernel_ne_top [MeasurableSpace V]
    [MeasurableSingletonClass V] (D : Digraph V) (hconn : D.IsStronglyConnected)
    (hd_out : ∀ u, 0 < D.outDegree u) {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) (i j : V) :
    (digraphMarkovKernel D hd_out hw).meanHittingTime i j ≠ ⊤ := by
  classical
  have _ : Nonempty V := ⟨i⟩; let hP := isUnichain_transitionMatrix D hconn hd_out hw
  have huniv := (isIrreducible_transitionMatrix D hconn hw hd_out).uniqueClosedClass_eq_univ hP
  rw [meanHittingTime_congr (digraphMarkovKernel_eq_toKernel D hd_out hw)]
  exact (hP.toReal_meanHittingTime_eq_fundamentalMatrix i (huniv ▸ Set.mem_univ j)).1
/-- Mean first passage time `m_{ij}` from `i` to `j` in the random walk on `(D, w)` (with
`m_{ii} = 0`; Kemeny's constant sums `m_{ij} π_j` over `j ≠ i`). -/
noncomputable def meanFirstPassageTime (D : Digraph V) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) (i j : V) : ℝ :=
  let _ : MeasurableSpace V := ⊤; have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  ((digraphMarkovKernel D hd_out hw).meanHittingTime i j).toReal
/-- Definitional expansion of `meanFirstPassageTime`. -/
theorem meanFirstPassageTime_def (D : Digraph V) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) (i j : V) : meanFirstPassageTime D hd_out hw i j =
      let _ : MeasurableSpace V := ⊤; have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
      ((digraphMarkovKernel D hd_out hw).meanHittingTime i j).toReal := by
  unfold meanFirstPassageTime; rfl
/-- Agreement of `meanFirstPassageTime` with `(κ.meanHittingTime i j).toReal` on any measurable
space on `V` with measurable singletons. -/
theorem meanFirstPassageTime_eq_toReal_meanHittingTime
    [ms : MeasurableSpace V] [hms : MeasurableSingletonClass V] (D : Digraph V)
    (hd_out : ∀ u, 0 < D.outDegree u) {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) (i j : V) :
    meanFirstPassageTime D hd_out hw i j =
      ((digraphMarkovKernel D hd_out hw).meanHittingTime i j).toReal := by
  have hm : ms = ⊤ := measurableSpace_eq_top_of_singleton ms hms
  subst hm; rw [meanFirstPassageTime_def]
/-- Mean first passage time from any vertex `i` to itself is `0`. -/
@[simp] theorem meanFirstPassageTime_self (D : Digraph V) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) (i : V) :
    meanFirstPassageTime D hd_out hw i i = 0 := by
  rw [meanFirstPassageTime_def]
  let _ : MeasurableSpace V := ⊤; have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  simp [Kernel.meanHittingTime_self]
/-- Nonnegativity of `meanFirstPassageTime`. -/
theorem meanFirstPassageTime_nonneg (D : Digraph V) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) (i j : V) :
    0 ≤ meanFirstPassageTime D hd_out hw i j := by
  rw [meanFirstPassageTime_def]; exact ENNReal.toReal_nonneg
/-- Strict positivity of `meanFirstPassageTime` between distinct vertices `i ≠ j`. -/
theorem meanFirstPassageTime_pos_of_ne (D : Digraph V) (hconn : D.IsStronglyConnected)
    (hd_out : ∀ u, 0 < D.outDegree u) {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e)
    {i j : V} (hij : i ≠ j) : 0 < meanFirstPassageTime D hd_out hw i j := by
  let _ : MeasurableSpace V := ⊤; have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  rw [meanFirstPassageTime_eq_toReal_meanHittingTime]
  exact ENNReal.toReal_pos
    (((digraphMarkovKernel D hd_out hw).meanHittingTime_eq_zero_iff).not.mpr hij)
    (meanHittingTime_digraphMarkovKernel_ne_top D hconn hd_out hw i j)
/-- Fundamental-matrix formula `m_{ij} = (Z_{jj} - Z_{ij}) / π_j` for `meanFirstPassageTime`. -/
theorem meanFirstPassageTime_eq_fundamentalMatrix [DecidableEq V] [Nonempty V] (D : Digraph V)
    (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) (i j : V) : meanFirstPassageTime D hd_out hw i j =
      ((isUnichain_transitionMatrix D hconn hd_out hw).fundamentalMatrix j j -
        (isUnichain_transitionMatrix D hconn hd_out hw).fundamentalMatrix i j) /
        stationaryDist D hconn hd_out hw j := by
  let _ : MeasurableSpace V := ⊤; have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  let hP := isUnichain_transitionMatrix D hconn hd_out hw
  have huniv := (isIrreducible_transitionMatrix D hconn hw hd_out).uniqueClosedClass_eq_univ hP
  rw [meanFirstPassageTime_eq_toReal_meanHittingTime,
    meanHittingTime_congr (digraphMarkovKernel_eq_toKernel D hd_out hw),
    stationaryDist_eq_unichain_stationary]
  exact (hP.toReal_meanHittingTime_eq_fundamentalMatrix i (huniv ▸ Set.mem_univ j)).2
end KernelAndHitting

/-- Kemeny's constant sum `∑_{j ∈ V, j ≠ i} m_{ij} π_j(G)` evaluated at starting vertex `i`. -/
noncomputable def kemenyConstantAt {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V)
    (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) (i : V) : ℝ := by
  classical exact ∑ j ∈ Finset.univ.erase i,
    meanFirstPassageTime D hd_out hw i j * stationaryDist D hconn hd_out hw j
/-- Definitional expansion of `kemenyConstantAt`. -/
theorem kemenyConstantAt_def {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V)
    (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) (i : V) : kemenyConstantAt D hconn hd_out hw i =
      let _ := Classical.decEq V
      ∑ j ∈ Finset.univ.erase i,
        meanFirstPassageTime D hd_out hw i j * stationaryDist D hconn hd_out hw j := by
  unfold kemenyConstantAt; rfl

section KemenyDecidable
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
  {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e)
/-- Over any `DecidableEq V`, `kemenyConstantAt` is the `Finset.univ.erase i` sum. -/
theorem kemenyConstantAt_eq_sum_erase (i : V) : kemenyConstantAt D hconn hd_out hw i =
    ∑ j ∈ Finset.univ.erase i,
      meanFirstPassageTime D hd_out hw i j * stationaryDist D hconn hd_out hw j := by
  rw [kemenyConstantAt_def]; congr! 2
/-- Identification of `kemenyConstantAt` with `IsUnichain.kemenyConstant`. -/
theorem kemenyConstantAt_eq_unichain_kemenyConstant (i : V) :
    kemenyConstantAt D hconn hd_out hw i =
      (isUnichain_transitionMatrix D hconn hd_out hw).kemenyConstant := by
  let _ : MeasurableSpace V := ⊤; have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  let hP := isUnichain_transitionMatrix D hconn hd_out hw
  have hadd := Finset.add_sum_erase Finset.univ
    (fun j ↦ meanFirstPassageTime D hd_out hw i j * stationaryDist D hconn hd_out hw j)
    (Finset.mem_univ i)
  rw [meanFirstPassageTime_self, zero_mul, zero_add] at hadd
  rw [kemenyConstantAt_eq_sum_erase, hadd]
  simp_rw [meanFirstPassageTime_eq_toReal_meanHittingTime,
    meanHittingTime_congr (digraphMarkovKernel_eq_toKernel D hd_out hw),
    stationaryDist_eq_unichain_stationary]
  exact hP.sum_toReal_meanHittingTime_mul_stationary_of_isIrreducible
    (isIrreducible_transitionMatrix D hconn hw hd_out) i
end KemenyDecidable

/-- Kemeny's constant `K(G)` of a strongly connected positively weighted digraph `(D, w)`. -/
noncomputable def kemenyConstant {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V)
    (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) : ℝ :=
  kemenyConstantAt D hconn hd_out hw (Classical.arbitrary V)

section KemenyMain
variable {V : Type*} [Fintype V] [Nonempty V]
  (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
  {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e)
/-- Since `m_{ii} = 0`, `kemenyConstantAt` equals the full sum `∑ j : V, m_{ij} π_j`. -/
theorem kemenyConstantAt_eq_sum_univ (i : V) : kemenyConstantAt D hconn hd_out hw i =
    ∑ j : V, meanFirstPassageTime D hd_out hw i j * stationaryDist D hconn hd_out hw j := by
  classical
  rw [kemenyConstantAt_eq_sum_erase]
  have hadd := Finset.add_sum_erase Finset.univ
    (fun j ↦ meanFirstPassageTime D hd_out hw i j * stationaryDist D hconn hd_out hw j)
    (Finset.mem_univ i)
  rwa [meanFirstPassageTime_self, zero_mul, zero_add] at hadd
/-- Starting-vertex independence: `∑_{j ≠ i} m_{ij} π_j(G)` does not depend on `i`. -/
theorem kemenyConstantAt_indep (i₁ i₂ : V) :
    kemenyConstantAt D hconn hd_out hw i₁ = kemenyConstantAt D hconn hd_out hw i₂ := by
  classical
  rw [kemenyConstantAt_eq_unichain_kemenyConstant, kemenyConstantAt_eq_unichain_kemenyConstant]
/-- Definitional expansion of `kemenyConstant`. -/
theorem kemenyConstant_def : kemenyConstant D hconn hd_out hw =
    kemenyConstantAt D hconn hd_out hw (Classical.arbitrary V) := by
  unfold kemenyConstant; rfl
/-- For every vertex `i : V`, `kemenyConstantAt` at `i` equals `kemenyConstant`. -/
@[simp] theorem kemenyConstantAt_eq_kemenyConstant (i : V) :
    kemenyConstantAt D hconn hd_out hw i = kemenyConstant D hconn hd_out hw := by
  rw [kemenyConstant_def]
  exact kemenyConstantAt_indep D hconn hd_out hw i (Classical.arbitrary V)
/-- Rewriting `kemenyConstant` as `kemenyConstantAt` at any chosen vertex `i`. -/
theorem kemenyConstant_eq_kemenyConstantAt (i : V) :
    kemenyConstant D hconn hd_out hw = kemenyConstantAt D hconn hd_out hw i :=
  (kemenyConstantAt_eq_kemenyConstant D hconn hd_out hw i).symm
/-- Nonnegativity of Kemeny's constant `K(G)`. -/
theorem kemenyConstant_nonneg : 0 ≤ kemenyConstant D hconn hd_out hw := by
  classical
  rw [kemenyConstant_def, kemenyConstantAt_eq_sum_erase]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (meanFirstPassageTime_nonneg D hd_out hw _ j) (stationaryDist_nonneg D hconn hd_out hw j)
end KemenyMain

section KemenyMainDecidable
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
  {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e)
/-- Explicit `j ≠ i` summation formula `K(G) = ∑_{j ∈ V, j ≠ i} m_{ij} π_j(G)`. -/
theorem kemenyConstant_eq_sum_erase (i : V) : kemenyConstant D hconn hd_out hw =
    ∑ j ∈ Finset.univ.erase i,
      meanFirstPassageTime D hd_out hw i j * stationaryDist D hconn hd_out hw j := by
  rw [kemenyConstant_eq_kemenyConstantAt D hconn hd_out hw i, kemenyConstantAt_eq_sum_erase]
/-- Identification of `kemenyConstant` with `IsUnichain.kemenyConstant`. -/
theorem kemenyConstant_eq_unichain_kemenyConstant : kemenyConstant D hconn hd_out hw =
    (isUnichain_transitionMatrix D hconn hd_out hw).kemenyConstant := by
  rw [kemenyConstant_def, kemenyConstantAt_eq_unichain_kemenyConstant]
/-- Fundamental-matrix trace identity `K(G) = trace Z - 1`. -/
theorem kemenyConstant_eq_trace_fundamentalMatrix_sub_one : kemenyConstant D hconn hd_out hw =
    Matrix.trace (isUnichain_transitionMatrix D hconn hd_out hw).fundamentalMatrix - 1 := by
  let hP := isUnichain_transitionMatrix D hconn hd_out hw
  rw [kemenyConstant_eq_unichain_kemenyConstant]
  exact hP.kemenyConstant_eq_trace_fundamentalMatrix_sub_one
end KemenyMainDecidable

/-- Kemeny's constant `K(G)` of an unweighted strongly connected finite digraph `D`. -/
noncomputable def unitKemenyConstant {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V)
    (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u) : ℝ :=
  kemenyConstant D hconn hd_out (fun _ ↦ (zero_lt_one : (0 : ℝ) < 1))

section UnitKemeny
variable {V : Type*} [Fintype V] [Nonempty V]
  (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
/-- Definitional expansion of `unitKemenyConstant`. -/
theorem unitKemenyConstant_def : unitKemenyConstant D hconn hd_out =
    kemenyConstant D hconn hd_out (fun _ ↦ (zero_lt_one : (0 : ℝ) < 1)) := by
  unfold unitKemenyConstant; rfl
/-- Nonnegativity of `unitKemenyConstant`. -/
theorem unitKemenyConstant_nonneg : 0 ≤ unitKemenyConstant D hconn hd_out := by
  rw [unitKemenyConstant_def]; exact kemenyConstant_nonneg D hconn hd_out _
end UnitKemeny

/-- Identification of `unitKemenyConstant` with `IsUnichain.kemenyConstant`. -/
theorem unitKemenyConstant_eq_unichain_kemenyConstant {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : Digraph V) (hconn : D.IsStronglyConnected)
    (hd_out : ∀ u, 0 < D.outDegree u) : unitKemenyConstant D hconn hd_out =
      (isUnichain_unitTransitionMatrix D hconn hd_out).kemenyConstant := by
  rw [unitKemenyConstant_def, kemenyConstant_eq_unichain_kemenyConstant]
  have hmat : transitionMatrix D (fun _ ↦ (1 : ℝ)) = unitTransitionMatrix D :=
    (unitTransitionMatrix_def D).symm
  congr! 1

end MeanFirstPassageAndKemeny

/-! ### 3. Rectangular Characteristic Polynomial Identity and Spectral Formula -/

section SpectralKemeny

/-- Rectangular characteristic polynomial commutativity identity over any commutative ring `K`:
`X ^ card β * (R_mat * S_mat).charpoly = X ^ card α * (S_mat * R_mat).charpoly`. -/
theorem X_pow_mul_charpoly_mul_comm {α β K : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing K] (R_mat : Matrix α β K) (S_mat : Matrix β α K) :
    Polynomial.X ^ Fintype.card β * (R_mat * S_mat).charpoly =
      Polynomial.X ^ Fintype.card α * (S_mat * R_mat).charpoly :=
  Matrix.charpoly_mul_comm' R_mat S_mat

private theorem charpoly_one_sub_stationaryMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P.IsUnichain) : (1 - hP.stationaryMatrix).charpoly =
      Polynomial.X * (Polynomial.X - 1) ^ (Fintype.card V - 1) := by
  have _ : Nonempty V := hP.nonempty
  let colNeg : Matrix V Unit ℝ := Matrix.of fun _ _ ↦ -1
  let rowPi : Matrix Unit V ℝ := Matrix.of fun _ j ↦ hP.stationary j
  have hcol_row : colNeg * rowPi = -hP.stationaryMatrix := by
    ext i j; simp [colNeg, rowPi, Matrix.mul_apply]
  have hrow_col : rowPi * colNeg = (-1 : Matrix Unit Unit ℝ) := by
    ext ⟨⟩ ⟨⟩; simp [colNeg, rowPi, Matrix.mul_apply, Finset.sum_neg_distrib,
      hP.isProbDist_stationary.sum_eq_one]
  have hcomm := X_pow_mul_charpoly_mul_comm colNeg rowPi
  have hchar_neg1 : (-1 : Matrix Unit Unit ℝ).charpoly = Polynomial.X + 1 := by
    rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq]; simp
  rw [Fintype.card_unit, pow_one, hcol_row, hrow_col, hchar_neg1] at hcomm
  have hcard : (Fintype.card V - 1) + 1 = Fintype.card V := Nat.sub_add_cancel Fintype.card_pos
  have hneg : (-hP.stationaryMatrix).charpoly =
      Polynomial.X ^ (Fintype.card V - 1) * (Polynomial.X + 1) := by
    refine mul_left_cancel₀ Polynomial.X_ne_zero (hcomm.trans ?_)
    conv_lhs => rw [← hcard]
    ring
  have hsub : 1 - hP.stationaryMatrix = -hP.stationaryMatrix - Matrix.scalar V (-1 : ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_comm]
  rw [hsub, Matrix.charpoly_sub_scalar, hneg]
  simp only [map_neg, map_one, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.one_comp, ← sub_eq_add_neg]
  ring

private theorem X_mul_charpoly_eq_X_sub_one_mul_charpoly_sub_stationaryMatrix
    {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ} (hP : P.IsUnichain) :
    Polynomial.X * P.charpoly = (Polynomial.X - 1) * (P - hP.stationaryMatrix).charpoly := by
  have _ : Nonempty V := hP.nonempty
  let Pstat := hP.stationaryMatrix; let I : Matrix V V ℝ[X] := 1
  have hc_P : P.charmatrix = (Polynomial.X : ℝ[X]) • I - P.map Polynomial.C :=
    Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [I, hij]
  have hc_one : (1 - Pstat).charmatrix =
      (Polynomial.X - 1 : ℝ[X]) • I + Pstat.map Polynomial.C := Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [I, Matrix.charmatrix_apply_eq]; ring
    · simp [I, hij]
  have hc_B : (P - Pstat).charmatrix =
      (Polynomial.X : ℝ[X]) • I - P.map Polynomial.C + Pstat.map Polynomial.C :=
    Matrix.ext fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [I, Matrix.charmatrix_apply_eq]; ring
      · simp [I, hij]; ring
  have hPstat : P.map Polynomial.C * Pstat.map Polynomial.C = Pstat.map Polynomial.C := by
    rw [← Matrix.map_mul, hP.mul_stationaryMatrix]
  have hprod : P.charmatrix * (1 - Pstat).charmatrix =
      ((Polynomial.X - 1 : ℝ[X]) • I) * (P - Pstat).charmatrix := by
    rw [hc_P, hc_one, hc_B]
    simp only [I, sub_smul, one_smul, sub_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, hPstat, smul_sub, smul_smul]
    abel
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_mul, ← Matrix.charpoly, ← Matrix.charpoly, ← Matrix.charpoly,
    charpoly_one_sub_stationaryMatrix hP, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
  have hcard : Fintype.card V = (Fintype.card V - 1) + 1 :=
    (Nat.sub_add_cancel Fintype.card_pos).symm
  refine mul_right_cancel₀ (pow_ne_zero (Fintype.card V - 1) (Polynomial.X_sub_C_ne_zero 1)) ?_
  calc (Polynomial.X * P.charpoly) * (Polynomial.X - 1) ^ (Fintype.card V - 1)
      = P.charpoly * (Polynomial.X * (Polynomial.X - 1) ^ (Fintype.card V - 1)) := by ring
    _ = (Polynomial.X - 1) ^ Fintype.card V * (P - Pstat).charpoly := hdet
    _ = ((Polynomial.X - 1) * (P - Pstat).charpoly) *
          (Polynomial.X - 1) ^ (Fintype.card V - 1) := by conv_lhs => rw [hcard]; skip
                                                          ring

private theorem eval_one_charpoly_sub_stationaryMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P.IsUnichain) :
    (P - hP.stationaryMatrix).charpoly.eval 1 = (1 - P + hP.stationaryMatrix).det ∧
      (P - hP.stationaryMatrix).charpoly.eval 1 ≠ 0 := by
  have heval : (P - hP.stationaryMatrix).charpoly.eval 1 = (1 - P + hP.stationaryMatrix).det := by
    rw [Matrix.eval_charpoly]
    exact congrArg Matrix.det (by ext i j; by_cases hij : i = j <;> simp [hij] <;> ring)
  exact ⟨heval, heval ▸
    ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit_one_sub_add_stationaryMatrix).ne_zero⟩

private theorem trace_fundamentalMatrix_eq_logDeriv_charpoly {V : Type*} [Fintype V]
    [DecidableEq V] {P : Matrix V V ℝ} (hP : P.IsUnichain) : Matrix.trace hP.fundamentalMatrix =
      (P - hP.stationaryMatrix).charpoly.derivative.eval 1 /
        (P - hP.stationaryMatrix).charpoly.eval 1 := by
  let B : Matrix V V ℝ := P - hP.stationaryMatrix
  let A : Matrix V V ℝ := 1 - P + hP.stationaryMatrix
  let Z : Matrix V V ℝ := hP.fundamentalMatrix
  obtain ⟨heval, hne⟩ := eval_one_charpoly_sub_stationaryMatrix hP
  let ψ : ℝ[X] →+* ℝ[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1)
  have hcomp_det : B.charpoly.comp (Polynomial.X + 1) =
      (A.map Polynomial.C + (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X])).det := by
    change ψ B.charpoly = _; rw [Matrix.charpoly, RingHom.map_det ψ]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [ψ, A, B, Matrix.charmatrix_apply_eq]; ring
      · simp [ψ, A, B, hij]; ring)
  have hAZ : A.map Polynomial.C * Z.map Polynomial.C = (1 : Matrix V V ℝ[X]) := by
    rw [← Matrix.map_mul, hP.one_sub_add_stationaryMatrix_mul_fundamentalMatrix]
    exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have hpoly : B.charpoly.comp (Polynomial.X + 1) =
      Polynomial.C A.det * (1 + (Polynomial.X : ℝ[X]) • Z.map Polynomial.C).det := by
    have hfac : A.map Polynomial.C + (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) =
        A.map Polynomial.C * (1 + (Polynomial.X : ℝ[X]) • Z.map Polynomial.C) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hAZ]
    rw [hcomp_det, hfac, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hderiv := congrArg (fun p : ℝ[X] ↦ p.derivative.eval 0) hpoly
  simp only [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_one, add_zero, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, zero_add, Polynomial.derivative_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C, Matrix.derivative_det_one_add_X_smul] at hderiv
  change 1 * B.charpoly.derivative.eval 1 = A.det * Z.trace at hderiv
  rw [← heval] at hderiv
  exact eq_div_of_mul_eq hne (by linarith)

private theorem eval_multiset_prod_X_sub_C {K : Type*} [CommRing K] (s : Multiset K) (a : K) :
    (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod.eval a = (s.map fun r ↦ a - r).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r t ih => simp [ih]

private theorem derivative_eval_div_eval_multiset_prod {K : Type*} [Field K]
    (s : Multiset K) (a : K) (hs : ∀ r ∈ s, a ≠ r) :
    (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod.derivative.eval a /
        (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod.eval a =
      (s.map fun r ↦ 1 / (a - r)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r t ih =>
    have har : a - r ≠ 0 := sub_ne_zero.mpr (hs r (Multiset.mem_cons_self r t))
    have ht : ∀ x ∈ t, a ≠ x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    let q : K[X] := (t.map fun x ↦ Polynomial.X - Polynomial.C x).prod
    have hq_ne : q.eval a ≠ 0 := by
      rw [eval_multiset_prod_X_sub_C]; exact Multiset.prod_ne_zero fun h0 ↦ by
        obtain ⟨x, hx, hsub⟩ := Multiset.mem_map.mp h0; exact ht x hx (sub_eq_zero.mp hsub)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ← ih ht]
    change ((Polynomial.X - Polynomial.C r) * q).derivative.eval a /
        ((Polynomial.X - Polynomial.C r) * q).eval a =
      1 / (a - r) + q.derivative.eval a / q.eval a
    have hderiv : ((Polynomial.X - Polynomial.C r) * q).derivative.eval a =
        q.eval a + (a - r) * q.derivative.eval a := by simp [Polynomial.derivative_mul]
    have heval : ((Polynomial.X - Polynomial.C r) * q).eval a = (a - r) * q.eval a := by simp
    rw [hderiv, heval]; field_simp [har, hq_ne]

private theorem X_mul_charpoly_map_ofReal {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P.IsUnichain) :
    Polynomial.X * (P.map Complex.ofReal).charpoly =
      (Polynomial.X - 1) * ((P - hP.stationaryMatrix).map Complex.ofReal).charpoly := by
  have hP_map : (P.map Complex.ofReal).charpoly = P.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map P Complex.ofRealHom
  have hB_map : ((P - hP.stationaryMatrix).map Complex.ofReal).charpoly =
      (P - hP.stationaryMatrix).charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map (P - hP.stationaryMatrix) Complex.ofRealHom
  have hrel := congrArg (Polynomial.map Complex.ofRealHom)
    (X_mul_charpoly_eq_X_sub_one_mul_charpoly_sub_stationaryMatrix hP)
  simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    ← hP_map, ← hB_map] using hrel

private theorem unichain_kemenyConstant_of_charpoly_factor {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P.IsUnichain) (s : Multiset ℂ)
    (hs_fac : (P.map Complex.ofReal).charpoly =
      (Polynomial.X - 1) * (s.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod) :
    (∀ μ ∈ s, μ ≠ 1) ∧ (hP.kemenyConstant : ℂ) = (s.map fun μ ↦ 1 / (1 - μ)).sum := by
  let B : Matrix V V ℝ := P - hP.stationaryMatrix
  let B_C : Matrix V V ℂ := B.map Complex.ofReal
  have hB_map : B_C.charpoly = B.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map B Complex.ofRealHom
  have hB_prod : B_C.charpoly = ((0 ::ₘ s).map fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by
    have hX1_ne : (Polynomial.X - 1 : ℂ[X]) ≠ 0 := by
      simpa using Polynomial.X_sub_C_ne_zero (1 : ℂ)
    have hmul : (Polynomial.X - 1 : ℂ[X]) *
        (Polynomial.X * (s.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod) =
        (Polynomial.X - 1) * B_C.charpoly := by
      calc (Polynomial.X - 1 : ℂ[X]) *
              (Polynomial.X * (s.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod)
          = Polynomial.X * (P.map Complex.ofReal).charpoly := by rw [hs_fac]; ring
        _ = (Polynomial.X - 1) * B_C.charpoly := X_mul_charpoly_map_ofReal hP
    simpa using (mul_left_cancel₀ hX1_ne hmul).symm
  obtain ⟨_, hB_eval_ne_R⟩ := eval_one_charpoly_sub_stationaryMatrix hP
  have hB_eval_C : B_C.charpoly.eval (1 : ℂ) = Complex.ofReal (B.charpoly.eval (1 : ℝ)) := by
    rw [hB_map, Polynomial.eval_map]; simp
  have hs_ne : ∀ r ∈ (0 ::ₘ s), (1 : ℂ) ≠ r := fun r hr heq ↦ by
    refine Complex.ofReal_ne_zero.mpr hB_eval_ne_R (hB_eval_C.symm.trans ?_)
    rw [hB_prod, eval_multiset_prod_X_sub_C]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr, by simp [heq]⟩)
  have hB_deriv_C : B_C.charpoly.derivative.eval (1 : ℂ) =
      Complex.ofReal (B.charpoly.derivative.eval (1 : ℝ)) := by
    rw [hB_map, Polynomial.derivative_map, Polynomial.eval_map]; simp
  have htrace_C : Complex.ofReal (Matrix.trace hP.fundamentalMatrix) =
      B_C.charpoly.derivative.eval (1 : ℂ) / B_C.charpoly.eval (1 : ℂ) := by
    rw [hB_deriv_C, hB_eval_C, ← Complex.ofReal_div,
      ← trace_fundamentalMatrix_eq_logDeriv_charpoly hP]
  have hlog : B_C.charpoly.derivative.eval (1 : ℂ) / B_C.charpoly.eval (1 : ℂ) =
      1 + (s.map fun μ ↦ 1 / (1 - μ)).sum := by
    rw [hB_prod, derivative_eval_div_eval_multiset_prod (0 ::ₘ s) 1 hs_ne]; simp
  refine ⟨fun μ hμ ↦ (hs_ne μ (Multiset.mem_cons_of_mem hμ)).symm, ?_⟩
  rw [hP.kemenyConstant_eq_trace_fundamentalMatrix_sub_one, Complex.ofReal_sub,
    Complex.ofReal_one, htrace_C, hlog, add_sub_cancel_left]

private theorem unichain_charpoly_factor_roots_erase {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq ℂ] {P : Matrix V V ℝ} (hP : P.IsUnichain) :
    (1 : ℂ) ∈ (P.map Complex.ofReal).charpoly.roots ∧
      (P.map Complex.ofReal).charpoly = (Polynomial.X - 1) *
        (((P.map Complex.ofReal).charpoly.roots.erase 1).map
          fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by
  let P_C : Matrix V V ℂ := P.map Complex.ofReal
  have heval1 : P_C.charpoly.eval 1 = 0 := by
    simpa using congrArg (Polynomial.eval (1 : ℂ)) (X_mul_charpoly_map_ofReal hP)
  have hmonic : P_C.charpoly.Monic := P_C.charpoly_monic
  have h1_mem : (1 : ℂ) ∈ P_C.charpoly.roots := (Polynomial.mem_roots hmonic.ne_zero).mpr heval1
  have hprod : P_C.charpoly =
      (P_C.charpoly.roots.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod := by
    have hsp := (IsAlgClosed.splits P_C.charpoly).eq_prod_roots
    rwa [hmonic.leadingCoeff, map_one, one_mul] at hsp
  refine ⟨h1_mem, ?_⟩
  change P_C.charpoly = (Polynomial.X - 1) *
    ((P_C.charpoly.roots.erase 1).map fun μ ↦ Polynomial.X - Polynomial.C μ).prod
  conv_lhs => rw [hprod, ← Multiset.cons_erase h1_mem]
  simp only [Multiset.map_cons, Multiset.prod_cons, map_one]

/-- Eigenvalue `1` is a simple root of `((transitionMatrix D w).map Complex.ofReal).charpoly`:
`1` lies in its root multiset and every root in `.roots.erase 1` is distinct from `1`. -/
theorem one_mem_and_ne_one_roots_erase_transitionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq ℂ] [Nonempty V] (D : Digraph V) (hconn : D.IsStronglyConnected)
    (hd_out : ∀ u, 0 < D.outDegree u) {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) :
    (1 : ℂ) ∈ ((transitionMatrix D w).map Complex.ofReal).charpoly.roots ∧
      ∀ μ ∈ ((transitionMatrix D w).map Complex.ofReal).charpoly.roots.erase 1, μ ≠ 1 := by
  let hP := isUnichain_transitionMatrix D hconn hd_out hw
  obtain ⟨h1, hfac⟩ := unichain_charpoly_factor_roots_erase hP
  exact ⟨h1, (unichain_kemenyConstant_of_charpoly_factor hP _ hfac).1⟩

section SpectralMultiset
variable {V : Type*} [Fintype V] [DecidableEq V] [DecidableEq ℂ] [Nonempty V]
  (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
/-- Multiset eigenvalue formula `(K(G) : ℂ) = ∑_{μ ∈ roots(charpoly P_G) \ {1}} 1 / (1 - μ)`. -/
theorem kemenyConstant_eq_sum_eigenvalue_inv_multiset {w : DigraphArc D → ℝ}
    (hw : ∀ e, 0 < w e) : (kemenyConstant D hconn hd_out hw : ℂ) =
      (((transitionMatrix D w).map Complex.ofReal).charpoly.roots.erase 1
        |>.map fun μ ↦ 1 / (1 - μ)).sum := by
  let hP := isUnichain_transitionMatrix D hconn hd_out hw
  obtain ⟨_, hfac⟩ := unichain_charpoly_factor_roots_erase hP
  rw [kemenyConstant_eq_unichain_kemenyConstant]
  exact (unichain_kemenyConstant_of_charpoly_factor hP _ hfac).2
/-- Real-part multiset eigenvalue formula `K(G) = ∑_{μ ∈ roots \ {1}} Re(1 / (1 - μ))`. -/
theorem kemenyConstant_eq_sum_eigenvalue_inv_re_multiset {w : DigraphArc D → ℝ}
    (hw : ∀ e, 0 < w e) : kemenyConstant D hconn hd_out hw =
      (((transitionMatrix D w).map Complex.ofReal).charpoly.roots.erase 1
        |>.map fun μ ↦ (1 / (1 - μ)).re).sum := by
  have hC := congrArg Complex.re
    (kemenyConstant_eq_sum_eigenvalue_inv_multiset D hconn hd_out hw)
  rw [Complex.ofReal_re] at hC; rw [hC]
  let s := ((transitionMatrix D w).map Complex.ofReal).charpoly.roots.erase 1
  change (s.map fun μ ↦ 1 / (1 - μ)).sum.re = (s.map fun μ ↦ (1 / (1 - μ)).re).sum
  induction s using Multiset.induction_on with
  | empty => simp
  | cons μ t ih => simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, ih]
/-- Unweighted multiset eigenvalue formula for `unitKemenyConstant`. -/
theorem unitKemenyConstant_eq_sum_eigenvalue_inv_multiset :
    (unitKemenyConstant D hconn hd_out : ℂ) =
      (((unitTransitionMatrix D).map Complex.ofReal).charpoly.roots.erase 1
        |>.map fun μ ↦ 1 / (1 - μ)).sum := by
  rw [unitKemenyConstant_def, unitTransitionMatrix_def]
  exact kemenyConstant_eq_sum_eigenvalue_inv_multiset D hconn hd_out _
end SpectralMultiset

/-- Indexed eigenvalue formula for Kemeny's constant: if `μ : Fin (n + 1) → ℂ` lists the
eigenvalues of `P_G` with multiplicity and `μ 0 = 1`, then every remaining eigenvalue `μ j.succ`
is distinct from `1` and `(K(G) : ℂ) = ∑_{j : Fin n} 1 / (1 - μ j.succ)`. -/
theorem lemma2_4_kemenyConstant_eigenvalues {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {n : ℕ} (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) (μ : Fin (n + 1) → ℂ) (hμ0 : μ 0 = 1)
    (hchar : ((transitionMatrix D w).map Complex.ofReal).charpoly =
      ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (μ i))) :
    (∀ j : Fin n, μ j.succ ≠ 1) ∧
      (kemenyConstant D hconn hd_out hw : ℂ) = ∑ j : Fin n, 1 / (1 - μ j.succ) := by
  let hP := isUnichain_transitionMatrix D hconn hd_out hw
  let s : Multiset ℂ := Finset.univ.val.map fun j : Fin n ↦ μ j.succ
  have hfac : ((transitionMatrix D w).map Complex.ofReal).charpoly =
      (Polynomial.X - 1) * (s.map fun x ↦ Polynomial.X - Polynomial.C x).prod := by
    rw [hchar, Fin.prod_univ_succ, hμ0, map_one, Finset.prod_eq_multiset_prod]
    simp only [s, Multiset.map_map]; rfl
  obtain ⟨hne, hsum⟩ := unichain_kemenyConstant_of_charpoly_factor hP s hfac
  refine ⟨fun j ↦ hne (μ j.succ) (Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩), ?_⟩
  rw [kemenyConstant_eq_unichain_kemenyConstant, hsum, Finset.sum_eq_multiset_sum]
  simp only [s, Multiset.map_map]; rfl

/-- Existence of an indexed eigenvalue enumeration `μ : Fin (n + 1) → ℂ` with `μ 0 = 1`,
`μ j.succ ≠ 1`, and `charpoly P_G = ∏ i, (X - C (μ i))` whenever `Fintype.card V = n + 1`. -/
theorem exists_eigenvalues_transitionMatrix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {n : ℕ} (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) (hn : Fintype.card V = n + 1) :
    ∃ μ : Fin (n + 1) → ℂ, μ 0 = 1 ∧ (∀ j : Fin n, μ j.succ ≠ 1) ∧
      ((transitionMatrix D w).map Complex.ofReal).charpoly =
        ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (μ i)) := by
  classical
  let P_C : Matrix V V ℂ := (transitionMatrix D w).map Complex.ofReal
  obtain ⟨h1_mem, hfac⟩ :=
    unichain_charpoly_factor_roots_erase (isUnichain_transitionMatrix D hconn hd_out hw)
  let s : Multiset ℂ := P_C.charpoly.roots.erase 1
  change P_C.charpoly =
    (Polynomial.X - 1) * (s.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod at hfac
  have hcard_roots : P_C.charpoly.roots.card = n + 1 := by
    have hsp := (IsAlgClosed.splits P_C.charpoly).eq_prod_roots
    rw [P_C.charpoly_monic.leadingCoeff, map_one, one_mul] at hsp
    have hdeg := congrArg Polynomial.natDegree hsp
    rwa [P_C.charpoly_natDegree_eq_dim, hn, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card,
      eq_comm] at hdeg
  obtain ⟨L, hL⟩ := Quot.exists_rep s
  have hL_eq : (L : Multiset ℂ) = s := hL
  have hlen : L.length = n := by
    have hs_card : s.card = n := by
      rw [show s = P_C.charpoly.roots.erase 1 from rfl, Multiset.card_erase_of_mem h1_mem,
        hcard_roots]; rfl
    simpa [← hL_eq] using hs_card
  subst hlen
  let μ : Fin (L.length + 1) → ℂ := Fin.cons 1 (fun j ↦ L[j.val])
  have hchar : P_C.charpoly = ∏ i, (Polynomial.X - Polynomial.C (μ i)) := by
    rw [hfac, Fin.prod_univ_succ]; simp only [μ, Fin.cons_zero, Fin.cons_succ, map_one]; congr 1
    have hlist : (Finset.univ.val.map fun j : Fin L.length ↦ L[j.val]) = (L : Multiset ℂ) := by
      have hfn : (List.ofFn (fun j : Fin L.length ↦ L[j.val]) : Multiset ℂ) = (L : Multiset ℂ) :=
        congrArg (fun l : List ℂ ↦ (l : Multiset ℂ)) List.ofFn_getElem
      rwa [List.ofFn_eq_map] at hfn
    rw [← hL_eq, ← hlist, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  exact ⟨μ, rfl, (lemma2_4_kemenyConstant_eigenvalues D hconn hd_out hw μ rfl hchar).1, hchar⟩

end SpectralKemeny

end Papers.arxiv_2307_01962
