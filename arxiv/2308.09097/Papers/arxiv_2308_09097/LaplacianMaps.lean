module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Amorim, Miriam Manoel, "Synchrony
   patterns in Laplacian networks", arXiv:2308.09097, https://arxiv.org/abs/2308.09097, DOI:
   https://doi.org/10.1007/s40687-024-00428-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PoincareGradient
public import PaperLib.Combinatorics.SpectralGraph.SignedLaplacianInertia
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2308_09097.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Laplacian Inertia Bounds and Laplacian Mappings

Formalization of Sections 4.1 and 4.2 of Tiago Amorim and Miriam Manoel, *Synchrony patterns in
Laplacian networks* (`arXiv:2308.09097`, `Laplacian_network.tex`,
lines 344–496), proved under standard Lean axioms.

## Main declarations

- **Section 4.1 — Signed Graph Laplacian Inertia Bounds**:
  `bronski_inertia_bounds`, `bronski_inertia_bounds_of_isLaplacian`,
  `bronski_inertia_bounds_combinatorial`, `bronski_inertia_bounds_of_connected`,
  `bronski_bound_width_le_card_sub_one`, `bronski_all_bound_widths_le_card_sub_one`,
  `CoupledCellNetwork.signedLaplacian`, `CoupledCellNetwork.combinatorialLaplacian`,
  `CoupledCellNetwork.bronski_inertia_bounds`, `combinatorialSignedLaplacian_k2_counterexample`.
- **Section 4.2 — Laplacian Mappings and Gradient Characterization**:
  `IsLaplacianMap`, `laplacianMapSubmodule`, `CoupledCellNetwork.IsLaplacianNetwork`,
  `jacobianMatrix_eq_zero_of_isAdmissible_of_not_edge`,
  `edge_symm_of_isAdmissible_of_isLaplacianMap`, `diffCoords`, `diffCoordsCLM`, `liftDiffCoords`,
  `eq_of_add_const_smul_one_of_sum_fderiv_eq_zero`, `exists_comp_diffCoords_of_sum_fderiv_eq_zero`,
  `sum_fderiv_comp_diffCoords_eq_zero`, `isLaplacianMap_iff_exists_contDiff_two`,
  `example47Potential`, `example47Map`, `isLaplacianMap_example47Map`, `contDiffTwoSubmodule`,
  `constSubmodule`, `laplacianMapLinearEquiv`, `exists_sum_eq_const_of_isLaplacianMap`,
  `isLaplacianMap_iff_exists_gradient`, `isLaplacianMap_iff_exists_hasGradientAt`,
  `exists_contDiff_two_potential_of_isLaplacianMap`.

## Source correspondence

- Subsection 4.1 (`\label{subseq:Laplacian matrix}`, lines 349–383, Theorem 4.1
  `\label{Bronskiteo}`, eq. `(4.1)` `\label{eq:estimates}`): `bronski_inertia_bounds`,
  `CoupledCellNetwork.bronski_inertia_bounds`, `bronski_inertia_bounds_combinatorial`,
  `bronski_inertia_bounds_of_connected`, `bronski_bound_width_le_card_sub_one`.
- Subsection 4.2 (`\label{subsec:Laplacian maps}`, lines 385–496):
  Definitions 4.2–4.4 (`Matrix.IsLaplacian`, `IsLaplacianMap`,
  `CoupledCellNetwork.IsLaplacianNetwork`),
  Lemma 4.5 (`exists_comp_diffCoords_of_sum_fderiv_eq_zero`),
  Theorem 4.6 (`isLaplacianMap_iff_exists_contDiff_two`),
  Example 4.7 (`isLaplacianMap_example47Map`), Corollary 4.8 (`laplacianMapLinearEquiv`),
  Corollary 4.9 (`exists_sum_eq_const_of_isLaplacianMap`),
  Theorem 4.10 (`isLaplacianMap_iff_exists_gradient`, `isLaplacianMap_iff_exists_hasGradientAt`).

## Formalization Notes

Line 351 recalls the combinatorial graph Laplacian convention `L = D - A`, whereas Theorem 4.1
(`\label{Bronskiteo}`, eq. `(4.1)`, citing Bronski and DeVille, *SIAM J. Appl. Math.* 74 (2014),
Theorem 2.10) and all Jacobian stability applications in Section 5 (e.g. line 694, with
off-diagonal entries `+w_{ij}` and diagonal entries `-∑_{j ≠ i} w_{ij}`) use the Jacobian
Laplacian convention `L = A - D` (`Matrix.signedGraphLaplacian`). Under `D - A`
(`Matrix.combinatorialSignedLaplacian`), the roles of `G_+` and `G_-` swap: on `K_2` with edge
weight `-1`, `c(G_+) = 2` and `c(G) = 1`, yet `n_+(D - A) = 0`; see
`combinatorialSignedLaplacian_k2_counterexample` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2308_09097

/-! ### 1. Graph Laplacian Matrix and Disconnected Bronski–DeVille Inertia Bounds (Section 4.1) -/

section GraphLaplacianInertia

/-- Disconnected Bronski–DeVille inertia bounds in the Jacobian Laplacian convention
`Matrix.signedGraphLaplacian w` (`L = A - D`), bounding positive, negative, and zero eigenvalue
multiplicities via the connected-component counts of `G`, `G_+`, and `G_-`. -/
theorem bronski_inertia_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    ((SimpleGraph.posWeightGraph w hw).connectedComponentCount -
        (SimpleGraph.supportGraph w hw).connectedComponentCount ≤
      (Matrix.isHermitian_signedGraphLaplacian hw).posEigenvalueCount ∧
      (Matrix.isHermitian_signedGraphLaplacian hw).posEigenvalueCount ≤
        Fintype.card V - (SimpleGraph.negWeightGraph w hw).connectedComponentCount) ∧
    ((SimpleGraph.negWeightGraph w hw).connectedComponentCount -
        (SimpleGraph.supportGraph w hw).connectedComponentCount ≤
      (Matrix.isHermitian_signedGraphLaplacian hw).negEigenvalueCount ∧
      (Matrix.isHermitian_signedGraphLaplacian hw).negEigenvalueCount ≤
        Fintype.card V - (SimpleGraph.posWeightGraph w hw).connectedComponentCount) ∧
    ((SimpleGraph.supportGraph w hw).connectedComponentCount ≤
      (Matrix.isHermitian_signedGraphLaplacian hw).zeroEigenvalueCount ∧
      (Matrix.isHermitian_signedGraphLaplacian hw).zeroEigenvalueCount ≤
        Fintype.card V + 2 * (SimpleGraph.supportGraph w hw).connectedComponentCount -
          (SimpleGraph.posWeightGraph w hw).connectedComponentCount -
          (SimpleGraph.negWeightGraph w hw).connectedComponentCount) :=
  Matrix.signedGraphLaplacian_inertia_bounds hw

private lemma eigenvalueCounts_congr {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.posEigenvalueCount = hB.posEigenvalueCount ∧
      hA.negEigenvalueCount = hB.negEigenvalueCount ∧
      hA.zeroEigenvalueCount = hB.zeroEigenvalueCount := by
  subst hAB; exact ⟨rfl, rfl, rfl⟩

/-- Disconnected Bronski–DeVille inertia bounds applied directly to any symmetric zero-row-sum
matrix `L : Matrix V V ℝ` (`L.IsLaplacian`), viewing its off-diagonal entries as edge weights. -/
theorem bronski_inertia_bounds_of_isLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.IsLaplacian) :
    let hw : ∀ i j, L i j = L j i := fun i j ↦ hL.1.apply j i
    ((SimpleGraph.posWeightGraph (fun i j ↦ L i j) hw).connectedComponentCount -
        (SimpleGraph.supportGraph (fun i j ↦ L i j) hw).connectedComponentCount ≤
      hL.isHermitian.posEigenvalueCount ∧
      hL.isHermitian.posEigenvalueCount ≤
        Fintype.card V -
          (SimpleGraph.negWeightGraph (fun i j ↦ L i j) hw).connectedComponentCount) ∧
    ((SimpleGraph.negWeightGraph (fun i j ↦ L i j) hw).connectedComponentCount -
        (SimpleGraph.supportGraph (fun i j ↦ L i j) hw).connectedComponentCount ≤
      hL.isHermitian.negEigenvalueCount ∧
      hL.isHermitian.negEigenvalueCount ≤
        Fintype.card V -
          (SimpleGraph.posWeightGraph (fun i j ↦ L i j) hw).connectedComponentCount) ∧
    ((SimpleGraph.supportGraph (fun i j ↦ L i j) hw).connectedComponentCount ≤
      hL.isHermitian.zeroEigenvalueCount ∧
      hL.isHermitian.zeroEigenvalueCount ≤
        Fintype.card V +
          2 * (SimpleGraph.supportGraph (fun i j ↦ L i j) hw).connectedComponentCount -
          (SimpleGraph.posWeightGraph (fun i j ↦ L i j) hw).connectedComponentCount -
          (SimpleGraph.negWeightGraph (fun i j ↦ L i j) hw).connectedComponentCount) := by
  intro hw
  have hmat : Matrix.signedGraphLaplacian (fun i j ↦ L i j) = L :=
    Matrix.signedGraphLaplacian_of_isLaplacian hL
  obtain ⟨hpos, hneg, hzero⟩ :=
    eigenvalueCounts_congr hmat (Matrix.isHermitian_signedGraphLaplacian hw) hL.isHermitian
  have h := bronski_inertia_bounds hw
  rwa [hpos, hneg, hzero] at h

/-- Dual disconnected Bronski–DeVille inertia bounds for the combinatorial Laplacian
`Matrix.combinatorialSignedLaplacian w` (`L_C = D - A`), interchanging `posWeightGraph` and
`negWeightGraph`. -/
theorem bronski_inertia_bounds_combinatorial {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    ((SimpleGraph.negWeightGraph w hw).connectedComponentCount -
        (SimpleGraph.supportGraph w hw).connectedComponentCount ≤
      (Matrix.isHermitian_combinatorialSignedLaplacian hw).posEigenvalueCount ∧
      (Matrix.isHermitian_combinatorialSignedLaplacian hw).posEigenvalueCount ≤
        Fintype.card V - (SimpleGraph.posWeightGraph w hw).connectedComponentCount) ∧
    ((SimpleGraph.posWeightGraph w hw).connectedComponentCount -
        (SimpleGraph.supportGraph w hw).connectedComponentCount ≤
      (Matrix.isHermitian_combinatorialSignedLaplacian hw).negEigenvalueCount ∧
      (Matrix.isHermitian_combinatorialSignedLaplacian hw).negEigenvalueCount ≤
        Fintype.card V - (SimpleGraph.negWeightGraph w hw).connectedComponentCount) ∧
    ((SimpleGraph.supportGraph w hw).connectedComponentCount ≤
      (Matrix.isHermitian_combinatorialSignedLaplacian hw).zeroEigenvalueCount ∧
      (Matrix.isHermitian_combinatorialSignedLaplacian hw).zeroEigenvalueCount ≤
        Fintype.card V + 2 * (SimpleGraph.supportGraph w hw).connectedComponentCount -
          (SimpleGraph.negWeightGraph w hw).connectedComponentCount -
          (SimpleGraph.posWeightGraph w hw).connectedComponentCount) :=
  Matrix.combinatorialSignedLaplacian_inertia_bounds hw

private lemma connectedComponentCount_eq_one_of_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) : G.connectedComponentCount = 1 := by
  have : Nonempty V := hconn.nonempty
  have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk (Classical.arbitrary V)⟩
  have : Subsingleton G.ConnectedComponent :=
    ⟨SimpleGraph.ConnectedComponent.ind₂ fun u v ↦
      SimpleGraph.ConnectedComponent.sound (hconn.preconnected u v)⟩
  rw [SimpleGraph.connectedComponentCount_def]
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

/-- Connected-graph specialization of the Bronski–DeVille inertia bounds (`c(G) = 1`). -/
theorem bronski_inertia_bounds_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i)
    (hconn : (SimpleGraph.supportGraph w hw).Connected) :
    ((SimpleGraph.posWeightGraph w hw).connectedComponentCount - 1 ≤
      (Matrix.isHermitian_signedGraphLaplacian hw).posEigenvalueCount ∧
      (Matrix.isHermitian_signedGraphLaplacian hw).posEigenvalueCount ≤
        Fintype.card V - (SimpleGraph.negWeightGraph w hw).connectedComponentCount) ∧
    ((SimpleGraph.negWeightGraph w hw).connectedComponentCount - 1 ≤
      (Matrix.isHermitian_signedGraphLaplacian hw).negEigenvalueCount ∧
      (Matrix.isHermitian_signedGraphLaplacian hw).negEigenvalueCount ≤
        Fintype.card V - (SimpleGraph.posWeightGraph w hw).connectedComponentCount) ∧
    (1 ≤ (Matrix.isHermitian_signedGraphLaplacian hw).zeroEigenvalueCount ∧
      (Matrix.isHermitian_signedGraphLaplacian hw).zeroEigenvalueCount ≤
        Fintype.card V + 2 -
          (SimpleGraph.posWeightGraph w hw).connectedComponentCount -
          (SimpleGraph.negWeightGraph w hw).connectedComponentCount) := by
  simpa [connectedComponentCount_eq_one_of_connected hconn] using bronski_inertia_bounds hw

private lemma connectedComponentCount_pos_of_nonempty {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ G.connectedComponentCount := by
  have : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk
      (fun c ↦ SimpleGraph.ConnectedComponent.ind (fun v ↦ ⟨v, rfl⟩) c)
  have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk (Classical.arbitrary V)⟩
  rw [SimpleGraph.connectedComponentCount_def]
  exact Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'

/-- On any nonempty finite vertex set, the width between the upper and lower bounds for `n_+` in
the Bronski–DeVille inertia inequalities is at most `Fintype.card V - 1`. -/
theorem bronski_bound_width_le_card_sub_one {V : Type*} [Fintype V] [Nonempty V]
    {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    (Fintype.card V - (SimpleGraph.negWeightGraph w hw).connectedComponentCount) -
      ((SimpleGraph.posWeightGraph w hw).connectedComponentCount -
        (SimpleGraph.supportGraph w hw).connectedComponentCount) ≤
      Fintype.card V - 1 := by
  have := connectedComponentCount_pos_of_nonempty (SimpleGraph.negWeightGraph w hw)
  omega

/-- On any nonempty finite vertex set, all three Bronski–DeVille bound intervals (`n_+`, `n_-`,
and `n_0`) satisfy `lower ≤ upper` and `upper - lower ≤ Fintype.card V - 1`. -/
theorem bronski_all_bound_widths_le_card_sub_one {V : Type*} [Fintype V]
    [Nonempty V] {w : V → V → ℝ} (hw : ∀ i j, w i j = w j i) :
    let c := (SimpleGraph.supportGraph w hw).connectedComponentCount
    let cPos := (SimpleGraph.posWeightGraph w hw).connectedComponentCount
    let cNeg := (SimpleGraph.negWeightGraph w hw).connectedComponentCount
    let n := Fintype.card V
    (cPos - c ≤ n - cNeg ∧ (n - cNeg) - (cPos - c) ≤ n - 1) ∧
    (cNeg - c ≤ n - cPos ∧ (n - cPos) - (cNeg - c) ≤ n - 1) ∧
    (c ≤ n + 2 * c - cPos - cNeg ∧ (n + 2 * c - cPos - cNeg) - c ≤ n - 1) := by
  classical
  intro c cPos cNeg n
  obtain ⟨⟨hp1, hp2⟩, ⟨hn1, hn2⟩, ⟨hz1, hz2⟩⟩ := bronski_inertia_bounds hw
  have := Matrix.supportGraph_connectedComponentCount_le_posWeightGraph hw
  have := Matrix.supportGraph_connectedComponentCount_le_negWeightGraph hw
  have := connectedComponentCount_pos_of_nonempty (SimpleGraph.posWeightGraph w hw)
  have := connectedComponentCount_pos_of_nonempty (SimpleGraph.negWeightGraph w hw)
  exact ⟨⟨hp1.trans hp2, by omega⟩, ⟨hn1.trans hn2, by omega⟩, ⟨hz1.trans hz2, by omega⟩⟩

namespace CoupledCellNetwork

/-- Jacobian-convention signed graph Laplacian `A_w - D_w` associated to a coupled cell network `G`
and edge-class weights `w : Quotient G.edgeRel → ℝ`. -/
noncomputable def signedLaplacian {C : Type*} [Fintype C] [DecidableEq C]
    (G : CoupledCellNetwork C) (w : Quotient G.edgeRel → ℝ) : Matrix C C ℝ :=
  Matrix.signedGraphLaplacian fun i j ↦ G.weightedAdjMatrix w i j

theorem signedLaplacian_def {C : Type*} [Fintype C] [DecidableEq C]
    (G : CoupledCellNetwork C) (w : Quotient G.edgeRel → ℝ) :
    G.signedLaplacian w = Matrix.signedGraphLaplacian fun i j ↦ G.weightedAdjMatrix w i j := rfl

/-- Combinatorial signed graph Laplacian `D_w - A_w` associated to a coupled cell network `G` and
edge-class weights `w : Quotient G.edgeRel → ℝ`. -/
noncomputable def combinatorialLaplacian {C : Type*} [Fintype C] [DecidableEq C]
    (G : CoupledCellNetwork C) (w : Quotient G.edgeRel → ℝ) : Matrix C C ℝ :=
  Matrix.combinatorialSignedLaplacian fun i j ↦ G.weightedAdjMatrix w i j

theorem combinatorialLaplacian_def {C : Type*} [Fintype C] [DecidableEq C]
    (G : CoupledCellNetwork C) (w : Quotient G.edgeRel → ℝ) :
    G.combinatorialLaplacian w =
      Matrix.combinatorialSignedLaplacian fun i j ↦ G.weightedAdjMatrix w i j := rfl

/-- Decomposition `L_C = D_w - A_w` of the combinatorial network Laplacian into weighted degree
diagonal matrix minus weighted adjacency matrix. -/
theorem combinatorialLaplacian_eq_diagonal_sub {C : Type*} [Fintype C] [DecidableEq C]
    (G : CoupledCellNetwork C) (w : Quotient G.edgeRel → ℝ) :
    G.combinatorialLaplacian w =
      Matrix.diagonal (fun i ↦ ∑ j : C, G.weightedAdjMatrix w i j) - G.weightedAdjMatrix w := by
  ext i j
  have hdiag0 : G.weightedAdjMatrix w i i = 0 :=
    G.weightedAdjMatrix_apply_of_not_edge w (G.loopless i)
  by_cases hij : i = j
  · subst hij
    rw [combinatorialLaplacian_def, Matrix.combinatorialSignedLaplacian_apply_diag,
      Matrix.sub_apply, Matrix.diagonal_apply_eq, hdiag0, sub_zero,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag0, zero_add]
  · rw [combinatorialLaplacian_def, Matrix.combinatorialSignedLaplacian_apply_ne _ hij,
      Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, zero_sub]

/-- Decomposition `L_J = A_w - D_w` of the Jacobian-convention network Laplacian into weighted
adjacency matrix minus weighted degree diagonal matrix. -/
theorem signedLaplacian_eq_sub_diagonal {C : Type*} [Fintype C] [DecidableEq C]
    (G : CoupledCellNetwork C) (w : Quotient G.edgeRel → ℝ) :
    G.signedLaplacian w =
      G.weightedAdjMatrix w - Matrix.diagonal (fun i ↦ ∑ j : C, G.weightedAdjMatrix w i j) := by
  have h := congrArg Neg.neg (G.combinatorialLaplacian_eq_diagonal_sub w)
  rw [combinatorialLaplacian_def, Matrix.combinatorialSignedLaplacian_def, neg_neg, neg_sub] at h
  exact h

/-- When all edge-class weights are nonzero, the support graph of `G.weightedAdjMatrix w` agrees
with `G.toSimpleGraph hbi`. -/
theorem supportGraph_weightedAdjMatrix_eq_toSimpleGraph {C : Type*}
    {G : CoupledCellNetwork C} (hbi : G.IsBidirected)
    {w : Quotient G.edgeRel → ℝ} (hw_nz : ∀ ξ, w ξ ≠ 0) :
    SimpleGraph.supportGraph (fun i j ↦ G.weightedAdjMatrix w i j)
      (fun i j ↦ (hbi.isSymm_weightedAdjMatrix w).apply j i) = G.toSimpleGraph hbi := by
  ext i j
  rw [SimpleGraph.supportGraph_adj, toSimpleGraph_adj]
  refine ⟨fun ⟨_, hne⟩ ↦ ?_, fun hij ↦ ⟨fun h ↦ G.loopless i (h ▸ hij), ?_⟩⟩
  · by_contra hij
    exact hne (G.weightedAdjMatrix_apply_of_not_edge w fun hji ↦ hij (hbi.edge_symm hji))
  · rw [G.weightedAdjMatrix_apply_of_edge w (hbi.edge_symm hij)]; exact hw_nz _

/-- Network-level Bronski–DeVille inertia bounds for a bidirected coupled cell network `G` with
edge-class weights `w : Quotient G.edgeRel → ℝ`. -/
theorem bronski_inertia_bounds {C : Type*} [Fintype C] [DecidableEq C]
    {G : CoupledCellNetwork C} (hbi : G.IsBidirected) (w : Quotient G.edgeRel → ℝ) :
    let wFun : C → C → ℝ := fun i j ↦ G.weightedAdjMatrix w i j
    let hw : ∀ i j, wFun i j = wFun j i :=
      fun i j ↦ (hbi.isSymm_weightedAdjMatrix w).apply j i
    let hH : (G.signedLaplacian w).IsHermitian := Matrix.isHermitian_signedGraphLaplacian hw
    ((SimpleGraph.posWeightGraph wFun hw).connectedComponentCount -
        (SimpleGraph.supportGraph wFun hw).connectedComponentCount ≤
      hH.posEigenvalueCount ∧
      hH.posEigenvalueCount ≤
        Fintype.card C - (SimpleGraph.negWeightGraph wFun hw).connectedComponentCount) ∧
    ((SimpleGraph.negWeightGraph wFun hw).connectedComponentCount -
        (SimpleGraph.supportGraph wFun hw).connectedComponentCount ≤
      hH.negEigenvalueCount ∧
      hH.negEigenvalueCount ≤
        Fintype.card C - (SimpleGraph.posWeightGraph wFun hw).connectedComponentCount) ∧
    ((SimpleGraph.supportGraph wFun hw).connectedComponentCount ≤
      hH.zeroEigenvalueCount ∧
      hH.zeroEigenvalueCount ≤
        Fintype.card C + 2 * (SimpleGraph.supportGraph wFun hw).connectedComponentCount -
          (SimpleGraph.posWeightGraph wFun hw).connectedComponentCount -
          (SimpleGraph.negWeightGraph wFun hw).connectedComponentCount) :=
  Papers.arxiv_2308_09097.bronski_inertia_bounds _

end CoupledCellNetwork

private lemma connectedComponentCount_fin2_bot :
    (⊥ : SimpleGraph (Fin 2)).connectedComponentCount = 2 := by
  have heq : (⊥ : SimpleGraph (Fin 2)).ConnectedComponent ≃ Fin 2 :=
    { toFun := Quot.lift id fun u v ⟨p⟩ ↦ by cases p <;> simp_all
      invFun := (⊥ : SimpleGraph (Fin 2)).connectedComponentMk
      left_inv := SimpleGraph.ConnectedComponent.ind fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [SimpleGraph.connectedComponentCount_def, Nat.card_congr heq, Nat.card_fin]

/-- Counterexample on `Fin 2` (`K₂` with symmetric edge weight `-1`) demonstrating the sign
discrepancy between `L_C = D - A` and `L_J = A - D`: here `c(G) = 1`, `c(G_+) = 2`, and
`c(G_-) = 1`, yet `combinatorialSignedLaplacian w` (`D - A`) has `posEigenvalueCount = 0`,
refuting `c(G_+) - c(G) ≤ n_+(D - A)` while `signedGraphLaplacian w` (`A - D`) has
`posEigenvalueCount = 1`. -/
theorem combinatorialSignedLaplacian_k2_counterexample :
    let w : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else -1
    let hw : ∀ i j, w i j = w j i := fun i j ↦ by by_cases hij : i = j <;> simp [w, hij, eq_comm]
    (SimpleGraph.supportGraph w hw).connectedComponentCount = 1 ∧
      (SimpleGraph.posWeightGraph w hw).connectedComponentCount = 2 ∧
      (SimpleGraph.negWeightGraph w hw).connectedComponentCount = 1 ∧
      (Matrix.isHermitian_combinatorialSignedLaplacian hw).posEigenvalueCount = 0 ∧
      (Matrix.isHermitian_signedGraphLaplacian hw).posEigenvalueCount = 1 ∧
      ¬ ((SimpleGraph.posWeightGraph w hw).connectedComponentCount -
          (SimpleGraph.supportGraph w hw).connectedComponentCount ≤
        (Matrix.isHermitian_combinatorialSignedLaplacian hw).posEigenvalueCount) := by
  intro w hw
  have hsup_conn : (SimpleGraph.supportGraph w hw).Connected :=
    { preconnected := fun i j ↦ by
        by_cases hij : i = j
        · subst hij; exact SimpleGraph.Reachable.refl i
        · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.supportGraph_adj, w, hij])
      nonempty := inferInstance }
  have hsup : (SimpleGraph.supportGraph w hw).connectedComponentCount = 1 :=
    connectedComponentCount_eq_one_of_connected hsup_conn
  have hpos_eq : SimpleGraph.posWeightGraph w hw = ⊥ := by
    ext i j; simp only [SimpleGraph.posWeightGraph_adj, SimpleGraph.bot_adj, w]
    by_cases hij : i = j <;> simp [hij]
  have hpos : (SimpleGraph.posWeightGraph w hw).connectedComponentCount = 2 := by
    rw [hpos_eq]; exact connectedComponentCount_fin2_bot
  have hneg_eq : SimpleGraph.negWeightGraph w hw = SimpleGraph.supportGraph w hw := by
    ext i j; simp only [SimpleGraph.negWeightGraph_adj, SimpleGraph.supportGraph_adj, w]
    by_cases hij : i = j <;> simp [hij]
  have hneg : (SimpleGraph.negWeightGraph w hw).connectedComponentCount = 1 := by rw [hneg_eq, hsup]
  let wPos : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
  have hwPos : ∀ i j, wPos i j = wPos j i := fun i j ↦ by
    by_cases hij : i = j <;> simp [wPos, hij, eq_comm]
  have hw_eq : w = -wPos := by ext i j; by_cases hij : i = j <;> simp [w, wPos, hij]
  have hC_eq : Matrix.combinatorialSignedLaplacian w = Matrix.signedGraphLaplacian wPos := by
    rw [Matrix.combinatorialSignedLaplacian_def, hw_eq, Matrix.signedGraphLaplacian_neg, neg_neg]
  have hJ_eq : Matrix.signedGraphLaplacian w = Matrix.combinatorialSignedLaplacian wPos := by
    rw [Matrix.combinatorialSignedLaplacian_def, hw_eq, Matrix.signedGraphLaplacian_neg]
  obtain ⟨⟨hJPos0, _, _⟩, ⟨hCPos1, _, _⟩⟩ :=
    Matrix.signedGraphLaplacian_completeGraph_fin_two_witness
  have hC0 : (Matrix.isHermitian_combinatorialSignedLaplacian hw).posEigenvalueCount = 0 :=
    (eigenvalueCounts_congr hC_eq
      (Matrix.isHermitian_combinatorialSignedLaplacian hw)
      (Matrix.isHermitian_signedGraphLaplacian hwPos)).1.trans hJPos0
  have hJ1 : (Matrix.isHermitian_signedGraphLaplacian hw).posEigenvalueCount = 1 :=
    (eigenvalueCounts_congr hJ_eq
      (Matrix.isHermitian_signedGraphLaplacian hw)
      (Matrix.isHermitian_combinatorialSignedLaplacian hwPos)).1.trans hCPos1
  refine ⟨hsup, hpos, hneg, hC0, hJ1, ?_⟩
  rw [hpos, hsup, hC0]; decide

end GraphLaplacianInertia

/-! ### 2. Laplacian Mappings and Laplacian Networks (Definitions 4.2–4.4) -/

section LaplacianMappings

/-- A mapping `f : (C → ℝ) → (C → ℝ)` is a Laplacian map (`f ∈ LS(C → ℝ)`) if `f` is of class $C^1$
and its coordinate Jacobian matrix `jacobianMatrix f x` is a symmetric zero-row-sum Laplacian
matrix at every point `x`. -/
def IsLaplacianMap {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ℝ) → (C → ℝ)) : Prop :=
  ContDiff ℝ 1 f ∧ ∀ x : C → ℝ, (jacobianMatrix f x).IsLaplacian

theorem isLaplacianMap_def {C : Type*} [Fintype C] [DecidableEq C] (f : (C → ℝ) → (C → ℝ)) :
    IsLaplacianMap f ↔ ContDiff ℝ 1 f ∧ ∀ x : C → ℝ, (jacobianMatrix f x).IsLaplacian := Iff.rfl

@[simp, grind =]
theorem isLaplacianMap_iff {C : Type*} [Fintype C] [DecidableEq C] (f : (C → ℝ) → (C → ℝ)) :
    IsLaplacianMap f ↔ ContDiff ℝ 1 f ∧ ∀ x : C → ℝ, (jacobianMatrix f x).IsLaplacian := Iff.rfl

theorem IsLaplacianMap.contDiff {C : Type*} [Fintype C] [DecidableEq C]
    {f : (C → ℝ) → (C → ℝ)} (hf : IsLaplacianMap f) : ContDiff ℝ 1 f := hf.1

theorem IsLaplacianMap.differentiable {C : Type*} [Fintype C] [DecidableEq C]
    {f : (C → ℝ) → (C → ℝ)} (hf : IsLaplacianMap f) : Differentiable ℝ f :=
  hf.contDiff.differentiable one_ne_zero

theorem IsLaplacianMap.continuous {C : Type*} [Fintype C] [DecidableEq C]
    {f : (C → ℝ) → (C → ℝ)} (hf : IsLaplacianMap f) : Continuous f :=
  hf.contDiff.continuous

theorem IsLaplacianMap.isLaplacian_jacobianMatrix {C : Type*} [Fintype C] [DecidableEq C]
    {f : (C → ℝ) → (C → ℝ)} (hf : IsLaplacianMap f) (x : C → ℝ) :
    (jacobianMatrix f x).IsLaplacian := hf.2 x

theorem IsLaplacianMap.isSymm_jacobianMatrix {C : Type*} [Fintype C] [DecidableEq C]
    {f : (C → ℝ) → (C → ℝ)} (hf : IsLaplacianMap f) (x : C → ℝ) :
    (jacobianMatrix f x).IsSymm := (hf.2 x).1

theorem IsLaplacianMap.sum_jacobianMatrix_eq_zero {C : Type*} [Fintype C] [DecidableEq C]
    {f : (C → ℝ) → (C → ℝ)} (hf : IsLaplacianMap f) (x : C → ℝ) (i : C) :
    ∑ j : C, jacobianMatrix f x i j = 0 :=
  (Matrix.isLaplacian_iff_sum_eq_zero.mp (hf.2 x)).2 i

private lemma differentiableAt_coord_of_contDiff_one {C : Type*} [Fintype C]
    {f : (C → ℝ) → (C → ℝ)} (hf : ContDiff ℝ 1 f) (x : C → ℝ) (i : C) :
    DifferentiableAt ℝ (fun y ↦ f y i) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) i).contDiff.comp hf).differentiable
    one_ne_zero x

theorem isLaplacianMap_zero {C : Type*} [Fintype C] [DecidableEq C] :
    IsLaplacianMap (0 : (C → ℝ) → (C → ℝ)) :=
  ⟨contDiff_const, fun _ ↦ Matrix.isLaplacian_iff_sum_eq_zero.mpr
    ⟨Matrix.IsSymm.ext fun _ _ ↦ by simp [jacobianMatrix_apply],
      fun _ ↦ by simp [jacobianMatrix_apply]⟩⟩

theorem IsLaplacianMap.add {C : Type*} [Fintype C] [DecidableEq C]
    {f g : (C → ℝ) → (C → ℝ)} (hf : IsLaplacianMap f) (hg : IsLaplacianMap g) :
    IsLaplacianMap (f + g) := by
  refine ⟨hf.contDiff.add hg.contDiff, fun x ↦ ?_⟩
  have hJ : jacobianMatrix (f + g) x = jacobianMatrix f x + jacobianMatrix g x := by
    ext i j; simp only [jacobianMatrix_apply, Pi.add_apply, Matrix.add_apply]
    rw [fderiv_fun_add (differentiableAt_coord_of_contDiff_one hf.contDiff x i)
      (differentiableAt_coord_of_contDiff_one hg.contDiff x i), add_apply]
  rw [hJ]; exact (hf.2 x).add (hg.2 x)

theorem IsLaplacianMap.smul {C : Type*} [Fintype C] [DecidableEq C]
    (r : ℝ) {f : (C → ℝ) → (C → ℝ)} (hf : IsLaplacianMap f) :
    IsLaplacianMap (r • f) := by
  refine ⟨contDiff_const.smul hf.contDiff, fun x ↦ ?_⟩
  have hJ : jacobianMatrix (r • f) x = r • jacobianMatrix f x := by
    ext i j; simp only [jacobianMatrix_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
    rw [fderiv_const_mul (differentiableAt_coord_of_contDiff_one hf.contDiff x i),
      smul_apply, smul_eq_mul]
  rw [hJ]; exact (hf.2 x).smul r

theorem IsLaplacianMap.neg {C : Type*} [Fintype C] [DecidableEq C]
    {f : (C → ℝ) → (C → ℝ)} (hf : IsLaplacianMap f) : IsLaplacianMap (-f) := by
  simpa using hf.smul (-1 : ℝ)

theorem IsLaplacianMap.sub {C : Type*} [Fintype C] [DecidableEq C]
    {f g : (C → ℝ) → (C → ℝ)} (hf : IsLaplacianMap f) (hg : IsLaplacianMap g) :
    IsLaplacianMap (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- The `ℝ`-submodule `LS(C → ℝ)` of Laplacian mappings on `C → ℝ`. -/
def laplacianMapSubmodule (C : Type*) [Fintype C] [DecidableEq C] :
    Submodule ℝ ((C → ℝ) → (C → ℝ)) where
  carrier := {f | IsLaplacianMap f}
  zero_mem' := isLaplacianMap_zero
  add_mem' hf hg := hf.add hg
  smul_mem' r _ hf := hf.smul r

@[simp, grind =]
theorem mem_laplacianMapSubmodule_iff {C : Type*} [Fintype C] [DecidableEq C]
    (f : (C → ℝ) → (C → ℝ)) : f ∈ laplacianMapSubmodule C ↔ IsLaplacianMap f := Iff.rfl

namespace CoupledCellNetwork

/-- A coupled cell network `G` paired with a governing vector field `f : (C → ℝ) → (C → ℝ)` forms a
Laplacian network when `G` is bidirected, `f` is `G`-admissible, and `f` is a Laplacian map. -/
def IsLaplacianNetwork {C : Type*} [Fintype C] [DecidableEq C]
    (G : CoupledCellNetwork C) (f : (C → ℝ) → (C → ℝ)) : Prop :=
  G.IsBidirected ∧ G.IsAdmissible f ∧ IsLaplacianMap f

theorem isLaplacianNetwork_def {C : Type*} [Fintype C] [DecidableEq C]
    (G : CoupledCellNetwork C) (f : (C → ℝ) → (C → ℝ)) :
    G.IsLaplacianNetwork f ↔ G.IsBidirected ∧ G.IsAdmissible f ∧ IsLaplacianMap f := Iff.rfl

@[simp, grind =]
theorem isLaplacianNetwork_iff {C : Type*} [Fintype C] [DecidableEq C]
    (G : CoupledCellNetwork C) (f : (C → ℝ) → (C → ℝ)) :
    G.IsLaplacianNetwork f ↔ G.IsBidirected ∧ G.IsAdmissible f ∧ IsLaplacianMap f := Iff.rfl

end CoupledCellNetwork

/-- If `f` is `G`-admissible and `c ≠ d` with no directed edge from `c` to `d`, then the `(d, c)`
entry of `jacobianMatrix f x` vanishes everywhere. -/
theorem jacobianMatrix_eq_zero_of_isAdmissible_of_not_edge
    {C : Type*} [Finite C] [DecidableEq C] {G : CoupledCellNetwork C} {f : (C → ℝ) → (C → ℝ)}
    (hf : G.IsAdmissible f) {c d : C} (hne : c ≠ d) (hnot : ¬ G.edge c d) (x : C → ℝ) :
    jacobianMatrix f x d c = 0 := by
  let _ : Fintype C := Fintype.ofFinite C
  rw [jacobianMatrix_apply]
  by_cases hd : DifferentiableAt ℝ (fun y ↦ f y d) x
  · have hconst : ∀ s : ℝ, f (x + s • Pi.single c (1 : ℝ)) d = f x d := fun s ↦
      hf.domain (by simp [Pi.single_eq_of_ne hne.symm]) fun e ↦ by
        have hedge : G.edge e.1.1.1 d := (G.inputSetEquiv d e).2
        simp [Pi.single_eq_of_ne (fun h : e.1.1.1 = c ↦ hnot (h ▸ hedge))]
    have hray : HasDerivAt (fun s : ℝ ↦ x + s • Pi.single c (1 : ℝ)) (Pi.single c 1) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single c (1 : ℝ))).const_add x
    have hx0 : x + (0 : ℝ) • Pi.single c (1 : ℝ) = x := by simp
    have hd' : DifferentiableAt ℝ (fun y ↦ f y d) (x + (0 : ℝ) • Pi.single c (1 : ℝ)) := by
      rwa [hx0]
    have hd1 : HasDerivAt (fun s : ℝ ↦ f (x + s • Pi.single c (1 : ℝ)) d)
        (fderiv ℝ (fun y ↦ f y d) x (Pi.single c 1)) (0 : ℝ) := by
      have hc := hd'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hray
      rwa [hx0] at hc
    have hd2 : HasDerivAt (fun s : ℝ ↦ f (x + s • Pi.single c (1 : ℝ)) d) 0 (0 : ℝ) := by
      rw [show (fun s : ℝ ↦ f (x + s • Pi.single c (1 : ℝ)) d) = fun _ ↦ f x d from funext hconst]
      exact hasDerivAt_const (0 : ℝ) (f x d)
    exact hd1.unique hd2
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- Necessity of edge symmetry for Laplacian admissible maps: if `f` is `G`-admissible and a
Laplacian map, and every directed edge `(c, d)` of `G` has nonzero Jacobian entry
`jacobianMatrix f x d c ≠ 0` at some point `x`, then the edge relation of `G` is symmetric. -/
theorem edge_symm_of_isAdmissible_of_isLaplacianMap
    {C : Type*} [Fintype C] [DecidableEq C] {G : CoupledCellNetwork C}
    {f : (C → ℝ) → (C → ℝ)} (hadm : G.IsAdmissible f) (hlap : IsLaplacianMap f)
    (hact : ∀ c d, G.edge c d → ∃ x : C → ℝ, jacobianMatrix f x d c ≠ 0) :
    ∀ c d, G.edge c d ↔ G.edge d c := by
  suffices himp : ∀ c d, G.edge c d → G.edge d c from fun c d ↦ ⟨himp c d, himp d c⟩
  intro c d hcd
  have hne : d ≠ c := fun h ↦ by subst h; exact G.loopless d hcd
  obtain ⟨x, hx⟩ := hact c d hcd
  by_contra hnot
  have hzero := jacobianMatrix_eq_zero_of_isAdmissible_of_not_edge hadm hne hnot x
  rw [(hlap.isSymm_jacobianMatrix x).apply d c] at hzero
  exact hx hzero

end LaplacianMappings

/-! ### 3. Difference Coordinates and Zero-Row-Sum Invariance (Lemma 4.5) -/

section DifferenceCoordinates

/-- Difference coordinates `t_i = x_i - x_m` (`i = 0, ..., m - 1`) on `Fin (m + 1) → ℝ`. -/
def diffCoords {m : ℕ} (x : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  fun i ↦ x (Fin.castSucc i) - x (Fin.last m)

theorem diffCoords_def {m : ℕ} (x : Fin (m + 1) → ℝ) :
    diffCoords x = fun i ↦ x (Fin.castSucc i) - x (Fin.last m) := rfl

@[simp, grind =]
theorem diffCoords_apply {m : ℕ} (x : Fin (m + 1) → ℝ) (i : Fin m) :
    diffCoords x i = x (Fin.castSucc i) - x (Fin.last m) := rfl

/-- Continuous linear map packaging `diffCoords : (Fin (m + 1) → ℝ) → (Fin m → ℝ)`. -/
def diffCoordsCLM (m : ℕ) : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) (Fin.castSucc i) -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)

@[simp] theorem coe_diffCoordsCLM (m : ℕ) : ⇑(diffCoordsCLM m) = diffCoords := rfl

@[simp] theorem diffCoordsCLM_apply (m : ℕ) (x : Fin (m + 1) → ℝ) :
    diffCoordsCLM m x = diffCoords x := rfl

/-- Right-inverse section `(t_1, ..., t_m) ↦ (t_1, ..., t_m, 0)` of `diffCoords`. -/
def liftDiffCoords {m : ℕ} (t : Fin m → ℝ) : Fin (m + 1) → ℝ := Fin.snoc t 0

theorem liftDiffCoords_def {m : ℕ} (t : Fin m → ℝ) : liftDiffCoords t = Fin.snoc t 0 := rfl

@[simp, grind =] theorem liftDiffCoords_castSucc {m : ℕ} (t : Fin m → ℝ) (i : Fin m) :
    liftDiffCoords t (Fin.castSucc i) = t i := by simp [liftDiffCoords_def]

@[simp, grind =] theorem liftDiffCoords_last {m : ℕ} (t : Fin m → ℝ) :
    liftDiffCoords t (Fin.last m) = 0 := by simp [liftDiffCoords_def]

@[simp, grind =] theorem diffCoords_liftDiffCoords {m : ℕ} (t : Fin m → ℝ) :
    diffCoords (liftDiffCoords t) = t := by ext i; simp

@[simp] theorem diffCoords_add_const {m : ℕ} (x : Fin (m + 1) → ℝ) (s : ℝ) :
    diffCoords (x + fun _ ↦ s) = diffCoords x := by ext i; simp

/-- Decomposition of any vector `x : Fin (m + 1) → ℝ` into `liftDiffCoords (diffCoords x)` plus the
uniform diagonal shift `x (Fin.last m) • 1`. -/
theorem eq_liftDiffCoords_diffCoords_add_last {m : ℕ} (x : Fin (m + 1) → ℝ) :
    x = liftDiffCoords (diffCoords x) + x (Fin.last m) • (1 : Fin (m + 1) → ℝ) := by
  ext j; refine Fin.lastCases (by simp) (fun _ ↦ by simp) j

private def liftDiffCoordsCLM (m : ℕ) : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    Fin.lastCases 0 (fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) j

private lemma coe_liftDiffCoordsCLM (m : ℕ) : ⇑(liftDiffCoordsCLM m) = liftDiffCoords := by
  ext t j
  exact Fin.lastCases (by simp [liftDiffCoordsCLM]) (fun _ ↦ by simp [liftDiffCoordsCLM]) j

private lemma liftDiffCoords_single {m : ℕ} (i : Fin m) :
    liftDiffCoords (Pi.single i (1 : ℝ)) = Pi.single (Fin.castSucc i) (1 : ℝ) := by
  ext j; refine Fin.lastCases (by simp) (fun _ ↦ by simp [Pi.single_apply, Fin.castSucc_inj]) j

private lemma diffCoords_single_castSucc {m : ℕ} (i : Fin m) :
    diffCoords (Pi.single (Fin.castSucc i) (1 : ℝ)) = Pi.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply, Fin.castSucc_inj]

private lemma diffCoords_single_last {m : ℕ} :
    diffCoords (Pi.single (Fin.last m) (1 : ℝ)) = -(1 : Fin m → ℝ) := by ext j; simp

/-- Coordinate-free diagonal shift invariance: if `h : (C → ℝ) → ℝ` is differentiable and the sum
of its coordinate partial derivatives vanishes everywhere, then `h (x + fun _ ↦ s) = h x` for all
`x` and `s`. -/
theorem eq_of_add_const_smul_one_of_sum_fderiv_eq_zero
    {C : Type*} [Fintype C] [DecidableEq C] {h : (C → ℝ) → ℝ}
    (hh : Differentiable ℝ h)
    (hsum : ∀ x : C → ℝ, ∑ i : C, fderiv ℝ h x (Pi.single i 1) = 0)
    (x : C → ℝ) (s : ℝ) :
    h (x + fun _ ↦ s) = h x := by
  let φ : ℝ → ℝ := fun u ↦ h (x + u • (1 : C → ℝ))
  have hone : (1 : C → ℝ) = ∑ i : C, Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
  have hderiv : ∀ u : ℝ, HasDerivAt φ 0 u := fun u ↦ by
    have hray : HasDerivAt (fun v : ℝ ↦ x + v • (1 : C → ℝ)) (1 : C → ℝ) u := by
      simpa using ((hasDerivAt_id u).smul_const (1 : C → ℝ)).const_add x
    have hd : HasDerivAt φ (fderiv ℝ h (x + u • (1 : C → ℝ)) 1) u := by
      simpa [φ, Function.comp_def] using
        (hh (x + u • (1 : C → ℝ))).hasFDerivAt.comp_hasDerivAt u hray
    rwa [show fderiv ℝ h (x + u • (1 : C → ℝ)) 1 = 0 by rw [hone, map_sum, hsum]] at hd
  have hconst : φ s = φ 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt) (fun u ↦ (hderiv u).deriv) s 0
  have hxs : (x + s • (1 : C → ℝ)) = (x + fun _ ↦ s) := by ext c; simp
  have hx0 : (x + (0 : ℝ) • (1 : C → ℝ)) = x := by ext c; simp
  simpa [φ, hxs, hx0] using hconst

/-- Every Laplacian map is invariant under uniform diagonal shifts `x ↦ x + fun _ ↦ s`. -/
theorem IsLaplacianMap.apply_add_const {C : Type*} [Fintype C] [DecidableEq C]
    {f : (C → ℝ) → (C → ℝ)} (hf : IsLaplacianMap f) (x : C → ℝ) (s : ℝ) :
    f (x + fun _ ↦ s) = f x := by
  ext c
  exact eq_of_add_const_smul_one_of_sum_fderiv_eq_zero
    (fun y ↦ differentiableAt_coord_of_contDiff_one hf.contDiff y c)
    (fun y ↦ hf.sum_jacobianMatrix_eq_zero y c) x s

/-- Zero-partial-sum factorization: if `h : (Fin (m + 1) → ℝ) → ℝ` is differentiable and
`∑ i, ∂_i h(x) = 0` everywhere, then `h x = α (diffCoords x)` for some `α : (Fin m → ℝ) → ℝ`. -/
theorem exists_comp_diffCoords_of_sum_fderiv_eq_zero {m : ℕ}
    {h : (Fin (m + 1) → ℝ) → ℝ} (hh : Differentiable ℝ h)
    (hsum : ∀ x : Fin (m + 1) → ℝ, ∑ i : Fin (m + 1), fderiv ℝ h x (Pi.single i 1) = 0) :
    ∃ α : (Fin m → ℝ) → ℝ, ∀ x : Fin (m + 1) → ℝ, h x = α (diffCoords x) := by
  refine ⟨fun t ↦ h (liftDiffCoords t), fun x ↦ ?_⟩
  have hx : x = liftDiffCoords (diffCoords x) + fun _ ↦ x (Fin.last m) := by
    simpa [Pi.smul_def] using eq_liftDiffCoords_diffCoords_add_last x
  conv_lhs => rw [hx]
  exact eq_of_add_const_smul_one_of_sum_fderiv_eq_zero hh hsum
    (liftDiffCoords (diffCoords x)) (x (Fin.last m))

/-- Regularity upgrade for zero-partial-sum factorization: if `h : (Fin (m + 1) → ℝ) → ℝ` is $C^n$
(`n ≥ 1`) with zero partial-derivative sum, then `h ∘ liftDiffCoords` is $C^n$ and factors `h`. -/
theorem contDiff_comp_liftDiffCoords_of_sum_fderiv_eq_zero {m : ℕ} {n : WithTop ℕ∞}
    {h : (Fin (m + 1) → ℝ) → ℝ} (hh : ContDiff ℝ n h) (hn : 1 ≤ n)
    (hsum : ∀ x : Fin (m + 1) → ℝ, ∑ i : Fin (m + 1), fderiv ℝ h x (Pi.single i 1) = 0) :
    ContDiff ℝ n (fun t ↦ h (liftDiffCoords t)) ∧
      ∀ x : Fin (m + 1) → ℝ, h x = h (liftDiffCoords (diffCoords x)) := by
  refine ⟨by rw [← coe_liftDiffCoordsCLM m]; exact hh.comp (liftDiffCoordsCLM m).contDiff,
    fun x ↦ ?_⟩
  have hx : x = liftDiffCoords (diffCoords x) + fun _ ↦ x (Fin.last m) := by
    simpa [Pi.smul_def] using eq_liftDiffCoords_diffCoords_add_last x
  conv_lhs => rw [hx]
  exact eq_of_add_const_smul_one_of_sum_fderiv_eq_zero
    (hh.differentiable (by intro h0; rw [h0] at hn; exact not_le_of_gt zero_lt_one hn)) hsum
    (liftDiffCoords (diffCoords x)) (x (Fin.last m))

/-- Any function `x ↦ α (diffCoords x)` factoring through difference coordinates has zero
partial-derivative sum everywhere. -/
theorem sum_fderiv_comp_diffCoords_eq_zero {m : ℕ}
    (α : (Fin m → ℝ) → ℝ) (x : Fin (m + 1) → ℝ) :
    ∑ i : Fin (m + 1), fderiv ℝ (fun y ↦ α (diffCoords y)) x (Pi.single i 1) = 0 := by
  by_cases hα : DifferentiableAt ℝ α (diffCoords x)
  · have hcomp : fderiv ℝ (fun y ↦ α (diffCoords y)) x =
        (fderiv ℝ α (diffCoords x)).comp (diffCoordsCLM m) := by
      simpa [Function.comp_def] using (hα.hasFDerivAt.comp x (diffCoordsCLM m).hasFDerivAt).fderiv
    have hone : (1 : Fin m → ℝ) = ∑ j : Fin m, Pi.single j (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    rw [Fin.sum_univ_castSucc, hcomp]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, diffCoordsCLM_apply,
      diffCoords_single_castSucc, diffCoords_single_last, map_neg, hone, map_sum]
    ring
  · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ α (diffCoords y)) x := by
      intro hd
      let τ : (Fin m → ℝ) → (Fin (m + 1) → ℝ) :=
        fun t ↦ liftDiffCoordsCLM m t + fun _ ↦ x (Fin.last m)
      have hτ : DifferentiableAt ℝ τ (diffCoords x) :=
        (liftDiffCoordsCLM m).differentiableAt.add (differentiableAt_const _)
      have hτx : τ (diffCoords x) = x := by
        simpa [τ, coe_liftDiffCoordsCLM, Pi.smul_def] using
          (eq_liftDiffCoords_diffCoords_add_last x).symm
      have hd' : DifferentiableAt ℝ (fun y ↦ α (diffCoords y)) (τ (diffCoords x)) := by rwa [hτx]
      have hcomp_d : DifferentiableAt ℝ ((fun y ↦ α (diffCoords y)) ∘ τ) (diffCoords x) :=
        hd'.comp (diffCoords x) hτ
      have heq : ((fun y ↦ α (diffCoords y)) ∘ τ) = α := by
        ext t; simp [Function.comp_apply, τ, coe_liftDiffCoordsCLM]
      rw [heq] at hcomp_d
      exact hα hcomp_d
    simp [fderiv_zero_of_not_differentiableAt hnot]

end DifferenceCoordinates

/-! ### 4. General Form, Example, Linear Isomorphism, and Gradient Theorem (4.6–4.10) -/

section GeneralFormAndGradient

private lemma fderiv_comp_liftDiffCoords_single {m : ℕ}
    {f : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)} (hf : ContDiff ℝ 1 f)
    (a : Fin (m + 1)) (t : Fin m → ℝ) (j : Fin m) :
    fderiv ℝ (fun u ↦ f (liftDiffCoords u) a) t (Pi.single j 1) =
      jacobianMatrix f (liftDiffCoords t) a (Fin.castSucc j) := by
  have hd : DifferentiableAt ℝ (fun y ↦ f y a) (liftDiffCoordsCLM m t) := by
    rw [coe_liftDiffCoordsCLM]
    exact differentiableAt_coord_of_contDiff_one hf (liftDiffCoords t) a
  have hfn : (fun u ↦ f (liftDiffCoords u) a) = fun u ↦ f (liftDiffCoordsCLM m u) a := by
    ext u; rw [coe_liftDiffCoordsCLM]
  have hcomp : fderiv ℝ (fun u ↦ f (liftDiffCoordsCLM m u) a) t =
      (fderiv ℝ (fun y ↦ f y a) (liftDiffCoordsCLM m t)).comp (liftDiffCoordsCLM m) := by
    simpa [Function.comp_def] using (hd.hasFDerivAt.comp t (liftDiffCoordsCLM m).hasFDerivAt).fderiv
  rw [hfn, hcomp]
  simp [coe_liftDiffCoordsCLM, liftDiffCoords_single, jacobianMatrix_apply]

private lemma fderiv_comp_diffCoords_eq {m : ℕ} {β : (Fin m → ℝ) → ℝ} (x : Fin (m + 1) → ℝ)
    (hβ : DifferentiableAt ℝ β (diffCoords x)) :
    fderiv ℝ (fun y ↦ β (diffCoords y)) x = (fderiv ℝ β (diffCoords x)).comp (diffCoordsCLM m) := by
  simpa [Function.comp_def] using (hβ.hasFDerivAt.comp x (diffCoordsCLM m).hasFDerivAt).fderiv

/-- General algebraic form of a Laplacian mapping on `Fin (m + 1) → ℝ`: `f ∈ LS(ℝ^{m+1})` if and
only if there exist a $C^2$ scalar function `g : (Fin m → ℝ) → ℝ` and a constant `k : ℝ` such that
`f_i(x) = ∂_i g(diffCoords x)` for `i < m` and `f_m(x) = -∑_{i < m} f_i(x) + k`. -/
theorem isLaplacianMap_iff_exists_contDiff_two {m : ℕ}
    (f : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)) :
    IsLaplacianMap f ↔
      ∃ (g : (Fin m → ℝ) → ℝ) (k : ℝ),
        ContDiff ℝ 2 g ∧
        (∀ (x : Fin (m + 1) → ℝ) (i : Fin m),
          f x (Fin.castSucc i) = fderiv ℝ g (diffCoords x) (Pi.single i 1)) ∧
        (∀ x : Fin (m + 1) → ℝ,
          f x (Fin.last m) = -(∑ i : Fin m, f x (Fin.castSucc i)) + k) := by
  constructor
  · intro hf
    let α : (Fin m → ℝ) → (Fin m → ℝ) := fun t i ↦ f (liftDiffCoords t) (Fin.castSucc i)
    let αLast : (Fin m → ℝ) → ℝ := fun t ↦ f (liftDiffCoords t) (Fin.last m)
    have hfactor : ∀ (x : Fin (m + 1) → ℝ) (a : Fin (m + 1)),
        f x a = f (liftDiffCoords (diffCoords x)) a := fun x a ↦ by
      have hx : x = liftDiffCoords (diffCoords x) + fun _ ↦ x (Fin.last m) := by
        simpa [Pi.smul_def] using eq_liftDiffCoords_diffCoords_add_last x
      conv_lhs => rw [hx]
      exact congrFun (hf.apply_add_const (liftDiffCoords (diffCoords x)) (x (Fin.last m))) a
    have hα_full_cd : ContDiff ℝ 1 (fun t : Fin m → ℝ ↦ f (liftDiffCoords t)) := by
      rw [show (fun t : Fin m → ℝ ↦ f (liftDiffCoords t)) =
          fun t ↦ f (liftDiffCoordsCLM m t) by ext t a; rw [coe_liftDiffCoordsCLM]]
      exact hf.contDiff.comp (liftDiffCoordsCLM m).contDiff
    have hα_cd : ContDiff ℝ 1 α := contDiff_pi.mpr fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ)
        (Fin.castSucc i)).contDiff.comp hα_full_cd
    have hαLast_cd : ContDiff ℝ 1 αLast :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ)
        (Fin.last m)).contDiff.comp hα_full_cd
    have hsymm : ∀ (t : Fin m → ℝ) (i j : Fin m),
        fderiv ℝ (fun u ↦ α u i) t (Pi.single j 1) =
          fderiv ℝ (fun u ↦ α u j) t (Pi.single i 1) := fun t i j ↦ by
      simp only [α]
      rw [fderiv_comp_liftDiffCoords_single hf.contDiff (Fin.castSucc i) t j,
        fderiv_comp_liftDiffCoords_single hf.contDiff (Fin.castSucc j) t i]
      exact (hf.isSymm_jacobianMatrix (liftDiffCoords t)).apply (Fin.castSucc j) (Fin.castSucc i)
    have hlast_pderiv : ∀ (t : Fin m → ℝ) (i : Fin m),
        fderiv ℝ (fun u ↦ αLast u + ∑ j : Fin m, α u j) t (Pi.single i 1) = 0 := fun t i ↦ by
      have hdL : DifferentiableAt ℝ αLast t := hαLast_cd.differentiable one_ne_zero t
      have hdS : ∀ j : Fin m, DifferentiableAt ℝ (fun u ↦ α u j) t := fun j ↦
        differentiableAt_coord_of_contDiff_one hα_cd t j
      rw [fderiv_fun_add hdL (DifferentiableAt.fun_sum fun j _ ↦ hdS j),
        add_apply, fderiv_fun_sum fun j _ ↦ hdS j, FunLike.coe_sum, Finset.sum_apply]
      have hL : fderiv ℝ αLast t (Pi.single i 1) =
          jacobianMatrix f (liftDiffCoords t) (Fin.castSucc i) (Fin.last m) := by
        simp only [αLast]; rw [fderiv_comp_liftDiffCoords_single hf.contDiff (Fin.last m) t i]
        exact (hf.isSymm_jacobianMatrix (liftDiffCoords t)).apply (Fin.castSucc i) (Fin.last m)
      have hS : (∑ j : Fin m, fderiv ℝ (fun u ↦ α u j) t (Pi.single i 1)) =
          ∑ j : Fin m, jacobianMatrix f (liftDiffCoords t) (Fin.castSucc i) (Fin.castSucc j) :=
        Finset.sum_congr rfl fun j _ ↦ (hsymm t i j).symm.trans
          (fderiv_comp_liftDiffCoords_single hf.contDiff (Fin.castSucc i) t j)
      have hrow := hf.sum_jacobianMatrix_eq_zero (liftDiffCoords t) (Fin.castSucc i)
      rw [Fin.sum_univ_castSucc] at hrow; linarith
    have hd_sum : Differentiable ℝ (fun u ↦ αLast u + ∑ j : Fin m, α u j) :=
      (hαLast_cd.differentiable one_ne_zero).add
        (Differentiable.fun_sum fun j _ t ↦ differentiableAt_coord_of_contDiff_one hα_cd t j)
    obtain ⟨k, hk⟩ := ContDiff.exists_add_const_of_fderiv_single_eq hd_sum
      (differentiable_const (0 : ℝ)) fun t i ↦ by simp [hlast_pderiv t i]
    obtain ⟨g, hg_cd, hg_fd⟩ := ContDiff.exists_contDiff_two_fderiv_eq_of_symm_fderiv hα_cd hsymm
    refine ⟨g, k, hg_cd, fun x i ↦ by rw [hfactor x (Fin.castSucc i), hg_fd (diffCoords x) i],
      fun x ↦ ?_⟩
    have hk_x := hk (diffCoords x)
    have hsum_eq : (∑ j : Fin m, α (diffCoords x) j) = ∑ j : Fin m, f x (Fin.castSucc j) :=
      Finset.sum_congr rfl fun j _ ↦ (hfactor x (Fin.castSucc j)).symm
    have hlast_eq : αLast (diffCoords x) = f x (Fin.last m) := (hfactor x (Fin.last m)).symm
    linarith
  · rintro ⟨g, k, hg_cd, hcast, hlast⟩
    let α : (Fin m → ℝ) → (Fin m → ℝ) := fun t i ↦ fderiv ℝ g t (Pi.single i 1)
    obtain ⟨hα_cd, hsymm⟩ :=
      ContDiff.symm_fderiv_of_contDiff_two_fderiv_eq hg_cd (α := α) (fun _ _ ↦ rfl)
    have hf_cast_cd : ∀ i : Fin m, ContDiff ℝ 1 (fun x ↦ f x (Fin.castSucc i)) := fun i ↦ by
      rw [show (fun x ↦ f x (Fin.castSucc i)) = fun x ↦ α (diffCoordsCLM m x) i
        from funext fun x ↦ hcast x i]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).contDiff.comp
        (hα_cd.comp (diffCoordsCLM m).contDiff)
    have hf_cd : ContDiff ℝ 1 f := contDiff_pi.mpr fun a ↦ Fin.lastCases (by
      rw [show (fun x ↦ f x (Fin.last m)) = fun x ↦ -(∑ i : Fin m, f x (Fin.castSucc i)) + k
        from funext hlast]
      exact (ContDiff.sum fun i _ ↦ hf_cast_cd i).neg.add contDiff_const) hf_cast_cd a
    refine ⟨hf_cd, fun x ↦ Matrix.isLaplacian_iff_sum_eq_zero.mpr ⟨?_, fun a ↦ ?_⟩⟩
    · have hJ_cc : ∀ i j : Fin m,
          jacobianMatrix f x (Fin.castSucc i) (Fin.castSucc j) =
            fderiv ℝ (fun u ↦ α u i) (diffCoords x) (Pi.single j 1) := fun i j ↦ by
        rw [jacobianMatrix_apply,
          show (fun y ↦ f y (Fin.castSucc i)) = fun y ↦ α (diffCoords y) i
            from funext fun y ↦ hcast y i,
          fderiv_comp_diffCoords_eq x (differentiableAt_coord_of_contDiff_one hα_cd _ i)]
        simp [diffCoords_single_castSucc]
      have hJ_cl : ∀ i : Fin m,
          jacobianMatrix f x (Fin.castSucc i) (Fin.last m) =
            -(∑ j : Fin m, fderiv ℝ (fun u ↦ α u i) (diffCoords x) (Pi.single j 1)) := fun i ↦ by
        have hone : (1 : Fin m → ℝ) = ∑ j : Fin m, Pi.single j (1 : ℝ) := by
          ext r; simp [Pi.single_apply]
        rw [jacobianMatrix_apply,
          show (fun y ↦ f y (Fin.castSucc i)) = fun y ↦ α (diffCoords y) i
            from funext fun y ↦ hcast y i,
          fderiv_comp_diffCoords_eq x (differentiableAt_coord_of_contDiff_one hα_cd _ i)]
        simp [diffCoords_single_last, hone]
      have hJ_lc : ∀ i : Fin m,
          jacobianMatrix f x (Fin.last m) (Fin.castSucc i) =
            -(∑ j : Fin m, fderiv ℝ (fun u ↦ α u j) (diffCoords x) (Pi.single i 1)) := fun i ↦ by
        rw [jacobianMatrix_apply,
          show (fun y ↦ f y (Fin.last m)) = fun y ↦ -(∑ j : Fin m, f y (Fin.castSucc j)) + k
            from funext hlast,
          fderiv_add_const, fderiv_fun_neg, neg_apply,
          fderiv_fun_sum fun j _ ↦ (hf_cast_cd j).differentiable one_ne_zero x,
          FunLike.coe_sum, Finset.sum_apply]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ hJ_cc j i
      refine Matrix.IsSymm.ext fun a b ↦ ?_
      refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · rfl
      · rw [hJ_lc j, hJ_cl j]; congr 1
        exact Finset.sum_congr rfl fun r _ ↦ hsymm (diffCoords x) j r
      · rw [hJ_cl i, hJ_lc i]; congr 1
        exact Finset.sum_congr rfl fun r _ ↦ hsymm (diffCoords x) r i
      · rw [hJ_cc i j, hJ_cc j i, hsymm (diffCoords x) j i]
    · refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · have heq : (fun y ↦ f y (Fin.last m)) =
            fun y ↦ -(∑ j : Fin m, α (diffCoords y) j) + k :=
          funext fun y ↦ (hlast y).trans
            (by congr 2; exact Finset.sum_congr rfl fun j _ ↦ hcast y j)
        simpa [jacobianMatrix_apply, heq] using
          sum_fderiv_comp_diffCoords_eq_zero (fun t ↦ -(∑ j : Fin m, α t j) + k) x
      · have heq : (fun y ↦ f y (Fin.castSucc i)) = fun y ↦ α (diffCoords y) i :=
          funext fun y ↦ hcast y i
        simpa [jacobianMatrix_apply, heq] using
          sum_fderiv_comp_diffCoords_eq_zero (fun t ↦ α t i) x

/-- Quartic potential `g(t_0, t_1) = t_0^2 * t_1^2 / 2` on `Fin 2 → ℝ` illustrating the general
form of Laplacian mappings in dimension `3`. -/
noncomputable def example47Potential (t : Fin 2 → ℝ) : ℝ := (t 0) ^ 2 * (t 1) ^ 2 / 2

theorem example47Potential_def (t : Fin 2 → ℝ) :
    example47Potential t = (t 0) ^ 2 * (t 1) ^ 2 / 2 := rfl

@[simp, grind =] theorem example47Potential_apply (t : Fin 2 → ℝ) :
    example47Potential t = (t 0) ^ 2 * (t 1) ^ 2 / 2 := rfl

/-- Cubic Laplacian mapping on `Fin 3 → ℝ` associated to `example47Potential` with zero drift. -/
def example47Map (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(x 0 - x 2) * (x 1 - x 2) ^ 2,
    (x 0 - x 2) ^ 2 * (x 1 - x 2),
    -(x 0 - x 2) * (x 1 - x 2) ^ 2 - (x 0 - x 2) ^ 2 * (x 1 - x 2)]

theorem example47Map_def (x : Fin 3 → ℝ) :
    example47Map x =
      ![(x 0 - x 2) * (x 1 - x 2) ^ 2,
        (x 0 - x 2) ^ 2 * (x 1 - x 2),
        -(x 0 - x 2) * (x 1 - x 2) ^ 2 - (x 0 - x 2) ^ 2 * (x 1 - x 2)] := rfl

theorem contDiff_two_example47Potential : ContDiff ℝ 2 example47Potential := by
  have hp0 : ContDiff ℝ 2 (fun t : Fin 2 → ℝ ↦ t 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hp1 : ContDiff ℝ 2 (fun t : Fin 2 → ℝ ↦ t 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  rw [show example47Potential = fun t : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * ((t 0 * t 0) * (t 1 * t 1))
    by ext t; simp; ring]
  exact contDiff_const.mul ((hp0.mul hp0).mul (hp1.mul hp1))

private lemma hasFDerivAt_example47Potential (t : Fin 2 → ℝ) :
    HasFDerivAt example47Potential
      ((t 0 * (t 1) ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        ((t 0) ^ 2 * t 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) t := by
  have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := t)
  have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := t)
  convert (((hp0.fun_mul hp0).fun_mul (hp1.fun_mul hp1)).const_mul (1 / 2 : ℝ)) using 1
  · ext z; simp; ring
  · ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring

/-- Explicit verification that `example47Map` arises from `example47Potential` and `k = 0`, and
therefore belongs to `LS(ℝ^3)`. -/
theorem isLaplacianMap_example47Map :
    (∀ (x : Fin 3 → ℝ) (i : Fin 2),
      example47Map x (Fin.castSucc i) =
        fderiv ℝ example47Potential (diffCoords x) (Pi.single i 1)) ∧
    (∀ x : Fin 3 → ℝ,
      example47Map x (Fin.last 2) = -(∑ i : Fin 2, example47Map x (Fin.castSucc i)) + 0) ∧
    IsLaplacianMap example47Map := by
  have hcast : ∀ (x : Fin 3 → ℝ) (i : Fin 2),
      example47Map x (Fin.castSucc i) =
        fderiv ℝ example47Potential (diffCoords x) (Pi.single i 1) := fun x i ↦ by
    rw [(hasFDerivAt_example47Potential (diffCoords x)).fderiv]
    fin_cases i <;> simp [example47Map_def, diffCoords_apply]
  have hlast : ∀ x : Fin 3 → ℝ,
      example47Map x (Fin.last 2) = -(∑ i : Fin 2, example47Map x (Fin.castSucc i)) + 0 :=
    fun x ↦ by
      rw [Fin.sum_univ_two, show (Fin.last 2 : Fin 3) = 2 from rfl,
        show Fin.castSucc (0 : Fin 2) = 0 from rfl, show Fin.castSucc (1 : Fin 2) = 1 from rfl]
      simp [example47Map_def]; ring
  exact ⟨hcast, hlast, (isLaplacianMap_iff_exists_contDiff_two example47Map).mpr
    ⟨example47Potential, 0, contDiff_two_example47Potential, hcast, hlast⟩⟩

/-- The `ℝ`-submodule `C^2(ι → ℝ)` of twice continuously differentiable real-valued functions on
`ι → ℝ`. -/
def contDiffTwoSubmodule (ι : Type*) [Fintype ι] : Submodule ℝ ((ι → ℝ) → ℝ) where
  carrier := {g | ContDiff ℝ 2 g}
  zero_mem' := by change ContDiff ℝ 2 (fun _ ↦ 0); exact contDiff_const
  add_mem' {g₁ g₂} hg₁ hg₂ := by
    change ContDiff ℝ 2 (fun x ↦ g₁ x + g₂ x); exact ContDiff.add hg₁ hg₂
  smul_mem' c g hg := by
    change ContDiff ℝ 2 (fun y ↦ c • g y); exact ContDiff.const_smul c hg

@[simp, grind =] theorem mem_contDiffTwoSubmodule_iff {ι : Type*} [Fintype ι] (g : (ι → ℝ) → ℝ) :
    g ∈ contDiffTwoSubmodule ι ↔ ContDiff ℝ 2 g := Iff.rfl

/-- The `1`-dimensional `ℝ`-submodule of constant functions inside `contDiffTwoSubmodule ι`. -/
def constSubmodule (ι : Type*) [Fintype ι] : Submodule ℝ (contDiffTwoSubmodule ι) where
  carrier := {g | ∃ c : ℝ, g.1 = fun _ ↦ c}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro g₁ g₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    exact ⟨c₁ + c₂, by ext x; change g₁.1 x + g₂.1 x = c₁ + c₂; simp [h₁, h₂]⟩
  smul_mem' := by
    rintro r g ⟨c, h⟩
    exact ⟨r * c, by ext x; change r * g.1 x = r * c; simp [h]⟩

@[simp, grind =] theorem mem_constSubmodule_iff {ι : Type*} [Fintype ι]
    (g : contDiffTwoSubmodule ι) : g ∈ constSubmodule ι ↔ ∃ c : ℝ, g.1 = fun _ ↦ c := Iff.rfl

/-- Linear synthesis map sending a $C^2$ potential `g` on `Fin m → ℝ` to the zero-sum Laplacian
map on `Fin (m + 1) → ℝ` with components `∂_i g(diffCoords x)` (`i < m`). -/
noncomputable def laplacianOfPotential (m : ℕ) :
    contDiffTwoSubmodule (Fin m) →ₗ[ℝ] laplacianMapSubmodule (Fin (m + 1)) where
  toFun g :=
    ⟨fun x ↦ Fin.lastCases
        (-(∑ i : Fin m, fderiv ℝ g.1 (diffCoords x) (Pi.single i 1)))
        (fun i ↦ fderiv ℝ g.1 (diffCoords x) (Pi.single i 1)),
      (isLaplacianMap_iff_exists_contDiff_two _).mpr ⟨g.1, 0, g.2,
        fun _ _ ↦ by simp, fun _ ↦ by simp⟩⟩
  map_add' g₁ g₂ := by
    have hd₁ : Differentiable ℝ g₁.1 :=
      (mem_contDiffTwoSubmodule_iff g₁.1 |>.mp g₁.2).differentiable (by norm_num)
    have hd₂ : Differentiable ℝ g₂.1 :=
      (mem_contDiffTwoSubmodule_iff g₂.1 |>.mp g₂.2).differentiable (by norm_num)
    ext x a
    simp only [Submodule.coe_add, Pi.add_apply]
    refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · simp only [Fin.lastCases_last]
      have hsum : (∑ i : Fin m, fderiv ℝ (g₁.1 + g₂.1) (diffCoords x) (Pi.single i 1)) =
          (∑ i : Fin m, fderiv ℝ g₁.1 (diffCoords x) (Pi.single i 1)) +
            ∑ i : Fin m, fderiv ℝ g₂.1 (diffCoords x) (Pi.single i 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [fderiv_add (hd₁ (diffCoords x)) (hd₂ (diffCoords x)), add_apply]
      linarith
    · simp only [Fin.lastCases_castSucc]
      rw [fderiv_add (hd₁ (diffCoords x)) (hd₂ (diffCoords x)), add_apply]
  map_smul' r g := by
    have hd : Differentiable ℝ g.1 :=
      (mem_contDiffTwoSubmodule_iff g.1 |>.mp g.2).differentiable (by norm_num)
    ext x a
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
    refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · simp only [Fin.lastCases_last]
      have hsum : (∑ i : Fin m, fderiv ℝ (r • g.1) (diffCoords x) (Pi.single i 1)) =
          r * ∑ i : Fin m, fderiv ℝ g.1 (diffCoords x) (Pi.single i 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change fderiv ℝ (fun y ↦ r * g.1 y) (diffCoords x) (Pi.single i 1) = _
        rw [fderiv_const_mul (hd (diffCoords x)), smul_apply, smul_eq_mul]
      linarith
    · simp only [Fin.lastCases_castSucc]
      change fderiv ℝ (fun y ↦ r * g.1 y) (diffCoords x) (Pi.single i 1) = _
      rw [fderiv_const_mul (hd (diffCoords x)), smul_apply, smul_eq_mul]

/-- The kernel of `laplacianOfPotential m` is precisely `constSubmodule (Fin m)`. -/
theorem constSubmodule_eq_ker_laplacianOfPotential (m : ℕ) :
    constSubmodule (Fin m) = LinearMap.ker (laplacianOfPotential m) := by
  ext g
  rw [mem_constSubmodule_iff, LinearMap.mem_ker]
  refine ⟨?_, fun h0 ↦ ?_⟩
  · rintro ⟨c, hc⟩
    ext x a
    refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp [laplacianOfPotential, hc]
  · have hd : Differentiable ℝ g.1 :=
      (mem_contDiffTwoSubmodule_iff g.1 |>.mp g.2).differentiable (by norm_num)
    have hfd0 : ∀ (t : Fin m → ℝ) (i : Fin m), fderiv ℝ g.1 t (Pi.single i 1) = 0 := fun t i ↦ by
      have hx := congrFun (congrFun (congrArg Subtype.val h0) (liftDiffCoords t)) (Fin.castSucc i)
      simpa [laplacianOfPotential] using hx
    obtain ⟨c, hc⟩ := ContDiff.exists_add_const_of_fderiv_single_eq hd (differentiable_const 0)
      fun t i ↦ by simp [hfd0 t i]
    exact ⟨c, funext fun t ↦ by simpa using hc t⟩

/-- Linear synthesis isomorphism `(C^2(ℝ^m) ⧸ ℝ) × ℝ →ₗ[ℝ] LS(ℝ^{m+1})` combining
`laplacianOfPotential` on the quotient with constant drift on the last coordinate. -/
noncomputable def laplacianFromQuotProd (m : ℕ) :
    ((contDiffTwoSubmodule (Fin m) ⧸ constSubmodule (Fin m)) × ℝ) →ₗ[ℝ]
      laplacianMapSubmodule (Fin (m + 1)) :=
  ((constSubmodule (Fin m)).liftQ (laplacianOfPotential m)
    (constSubmodule_eq_ker_laplacianOfPotential m).le).coprod
    { toFun := fun k ↦
        ⟨fun _ ↦ Pi.single (Fin.last m) k,
          ⟨contDiff_const, fun _ ↦ Matrix.isLaplacian_iff_sum_eq_zero.mpr
            ⟨Matrix.IsSymm.ext fun _ _ ↦ by simp [jacobianMatrix_apply],
              fun _ ↦ by simp [jacobianMatrix_apply]⟩⟩⟩
      map_add' := fun k₁ k₂ ↦ by ext x a; simp [Pi.single_add]
      map_smul' := fun r k ↦ by
        ext x a; by_cases h : a = Fin.last m <;> simp [h] }

theorem laplacianFromQuotProd_bijective (m : ℕ) :
    Function.Bijective (laplacianFromQuotProd m) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q₁, k₁⟩ ⟨q₂, k₂⟩ heq
    have hdiff : laplacianFromQuotProd m ((q₁, k₁) - (q₂, k₂)) = 0 :=
      (LinearMap.map_sub (laplacianFromQuotProd m) (q₁, k₁) (q₂, k₂)).trans (sub_eq_zero.mpr heq)
    obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective (constSubmodule (Fin m)) (q₁ - q₂)
    have hsum0 : ∑ a : Fin (m + 1),
        (laplacianFromQuotProd m (Submodule.Quotient.mk g, k₁ - k₂)).1 0 a = 0 := by
      rw [show (Submodule.Quotient.mk g, k₁ - k₂) = (q₁, k₁) - (q₂, k₂) from Prod.ext hg rfl,
        hdiff]
      simp
    have hsum_calc : ∑ a : Fin (m + 1),
        (laplacianFromQuotProd m (Submodule.Quotient.mk g, k₁ - k₂)).1 0 a = k₁ - k₂ := by
      simp [laplacianFromQuotProd, LinearMap.coprod_apply, Submodule.liftQ_apply,
        Fin.sum_univ_castSucc, laplacianOfPotential]
    have hk : k₁ = k₂ := sub_eq_zero.mp (hsum_calc.symm.trans hsum0)
    subst hk
    have hq_sub : (constSubmodule (Fin m)).liftQ (laplacianOfPotential m)
        (constSubmodule_eq_ker_laplacianOfPotential m).le (Submodule.Quotient.mk g) = 0 := by
      have hp : (Submodule.Quotient.mk g, (0 : ℝ)) = (q₁, k₁) - (q₂, k₁) :=
        Prod.ext hg (sub_self k₁).symm
      have h0 := (congrArg (laplacianFromQuotProd m) hp).trans hdiff
      simp only [laplacianFromQuotProd, LinearMap.coprod_apply, map_zero, add_zero] at h0
      exact h0
    rw [Submodule.liftQ_apply, ← LinearMap.mem_ker,
      ← constSubmodule_eq_ker_laplacianOfPotential m, ← Submodule.Quotient.mk_eq_zero] at hq_sub
    exact Prod.ext (sub_eq_zero.mp (hg.symm.trans hq_sub)) rfl
  · intro f
    obtain ⟨g, k, hg, hcast, hlast⟩ := (isLaplacianMap_iff_exists_contDiff_two f.1).mp f.2
    refine ⟨(Submodule.Quotient.mk ⟨g, hg⟩, k), ?_⟩
    ext x a
    simp only [laplacianFromQuotProd, LinearMap.coprod_apply, Submodule.liftQ_apply,
      Submodule.coe_add, Pi.add_apply]
    refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · simp only [laplacianOfPotential, LinearMap.coe_mk, AddHom.coe_mk, Fin.lastCases_last,
        Pi.single_eq_same, hlast x]
      congr 2; exact Finset.sum_congr rfl fun i _ ↦ (hcast x i).symm
    · simp [laplacianOfPotential, hcast x i]

/-- Linear isomorphism `LS(ℝ^{m+1}) ≃ₗ[ℝ] (C^2(ℝ^m) ⧸ ℝ) × ℝ` identifying every Laplacian map with
its $C^2$ potential modulo additive constants paired with its constant coordinate sum. -/
noncomputable def laplacianMapLinearEquiv (m : ℕ) :
    laplacianMapSubmodule (Fin (m + 1)) ≃ₗ[ℝ]
      (contDiffTwoSubmodule (Fin m) ⧸ constSubmodule (Fin m)) × ℝ :=
  (LinearEquiv.ofBijective (laplacianFromQuotProd m) (laplacianFromQuotProd_bijective m)).symm

/-- Inverse evaluation formula for `laplacianMapLinearEquiv`: a potential class `⟦g⟧` and constant
`k` map to the Laplacian map with components `∂_i g(diffCoords x)` (`i < m`) and
`-∑_{i < m} ∂_i g(diffCoords x) + k`. -/
theorem laplacianMapLinearEquiv_symm_apply {m : ℕ} (g : contDiffTwoSubmodule (Fin m)) (k : ℝ)
    (x : Fin (m + 1) → ℝ) :
    (∀ i : Fin m,
      ((laplacianMapLinearEquiv m).symm (Submodule.Quotient.mk g, k)).1 x (Fin.castSucc i) =
        fderiv ℝ g.1 (diffCoords x) (Pi.single i 1)) ∧
    ((laplacianMapLinearEquiv m).symm (Submodule.Quotient.mk g, k)).1 x (Fin.last m) =
      -(∑ i : Fin m, fderiv ℝ g.1 (diffCoords x) (Pi.single i 1)) + k := by
  refine ⟨fun i ↦ ?_, ?_⟩ <;>
    simp [laplacianMapLinearEquiv, laplacianFromQuotProd, laplacianOfPotential]

/-- The scalar component of `laplacianMapLinearEquiv m f` equals the coordinate sum
`∑ a : Fin (m + 1), f.1 0 a`. -/
theorem laplacianMapLinearEquiv_snd {m : ℕ} (f : laplacianMapSubmodule (Fin (m + 1))) :
    (laplacianMapLinearEquiv m f).2 = ∑ a : Fin (m + 1), f.1 0 a := by
  rcases hqk : laplacianMapLinearEquiv m f with ⟨q, k⟩
  have hsymm : (laplacianMapLinearEquiv m).symm (q, k) = f := by
    rw [← hqk]; exact (laplacianMapLinearEquiv m).symm_apply_apply f
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective (constSubmodule (Fin m)) q
  obtain ⟨hcast, hlast⟩ := laplacianMapLinearEquiv_symm_apply g k 0
  rw [← hsymm, Fin.sum_univ_castSucc, hlast]
  have hsum : ∑ i : Fin m,
      ((laplacianMapLinearEquiv m).symm (Submodule.Quotient.mk g, k)).1 0 (Fin.castSucc i) =
      ∑ i : Fin m, fderiv ℝ g.1 (diffCoords 0) (Pi.single i 1) :=
    Finset.sum_congr rfl fun i _ ↦ hcast i
  linarith

/-- On any finite cell type `C`, the coordinate sum `∑ i : C, f x i` of a Laplacian map `f` equals
`∑ i : C, f 0 i` at every point `x`. -/
theorem sum_apply_eq_sum_zero_of_isLaplacianMap {C : Type*} [Fintype C] [DecidableEq C]
    {f : (C → ℝ) → (C → ℝ)} (hf : IsLaplacianMap f) (x : C → ℝ) :
    ∑ i : C, f x i = ∑ i : C, f 0 i := by
  let S : (C → ℝ) → ℝ := fun y ↦ ∑ i : C, f y i
  have hdS : Differentiable ℝ S :=
    Differentiable.fun_sum fun i _ y ↦ differentiableAt_coord_of_contDiff_one hf.contDiff y i
  have hzero : ∀ (y : C → ℝ) (j : C), fderiv ℝ S y (Pi.single j 1) = 0 := fun y j ↦ by
    change fderiv ℝ (fun z ↦ ∑ i : C, f z i) y (Pi.single j 1) = 0
    rw [fderiv_fun_sum fun i _ ↦ differentiableAt_coord_of_contDiff_one hf.contDiff y i,
      FunLike.coe_sum, Finset.sum_apply]
    have hsym : (∑ i : C, fderiv ℝ (fun z ↦ f z i) y (Pi.single j 1)) =
        ∑ i : C, jacobianMatrix f y j i :=
      Finset.sum_congr rfl fun i _ ↦ (hf.isSymm_jacobianMatrix y).apply j i
    rw [hsym]; exact hf.sum_jacobianMatrix_eq_zero y j
  obtain ⟨k, hk⟩ := ContDiff.exists_add_const_of_fderiv_single_eq hdS (differentiable_const 0)
    fun y j ↦ by simp [hzero y j]
  linarith [hk x, hk 0]

/-- Coordinate-sum constancy for Laplacian maps: if `f ∈ LS(C → ℝ)`, there exists `k : ℝ` such that
`∑ i : C, f x i = k` for all `x`. -/
theorem exists_sum_eq_const_of_isLaplacianMap {C : Type*} [Fintype C] [DecidableEq C]
    {f : (C → ℝ) → (C → ℝ)} (hf : IsLaplacianMap f) :
    ∃ k : ℝ, ∀ x : C → ℝ, ∑ i : C, f x i = k :=
  ⟨∑ i : C, f 0 i, sum_apply_eq_sum_zero_of_isLaplacianMap hf⟩

/-- Explicit forward formula for `laplacianMapLinearEquiv`: any Laplacian map `f` maps to the
quotient class of `ContDiff.radialPotential (fun t i ↦ f.1 (liftDiffCoords t) (Fin.castSucc i))`
paired with `∑ a : Fin (m + 1), f.1 0 a`. -/
theorem laplacianMapLinearEquiv_apply {m : ℕ} (f : laplacianMapSubmodule (Fin (m + 1))) :
    ∃ hV : (ContDiff.radialPotential fun t i ↦ f.1 (liftDiffCoords t) (Fin.castSucc i)) ∈
        contDiffTwoSubmodule (Fin m),
      laplacianMapLinearEquiv m f =
        (Submodule.Quotient.mk ⟨_, hV⟩, ∑ a : Fin (m + 1), f.1 0 a) := by
  have hf : IsLaplacianMap f.1 := f.2
  let α : (Fin m → ℝ) → (Fin m → ℝ) := fun t i ↦ f.1 (liftDiffCoords t) (Fin.castSucc i)
  have hα_full_cd : ContDiff ℝ 1 (fun t : Fin m → ℝ ↦ f.1 (liftDiffCoords t)) := by
    rw [show (fun t : Fin m → ℝ ↦ f.1 (liftDiffCoords t)) =
        fun t ↦ f.1 (liftDiffCoordsCLM m t) by ext t a; rw [coe_liftDiffCoordsCLM]]
    exact hf.contDiff.comp (liftDiffCoordsCLM m).contDiff
  have hα_cd : ContDiff ℝ 1 α := contDiff_pi.mpr fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ)
      (Fin.castSucc i)).contDiff.comp hα_full_cd
  have hsymm : ∀ (t : Fin m → ℝ) (i j : Fin m),
      fderiv ℝ (fun u ↦ α u i) t (Pi.single j 1) =
        fderiv ℝ (fun u ↦ α u j) t (Pi.single i 1) := fun t i j ↦ by
    simp only [α]
    rw [fderiv_comp_liftDiffCoords_single hf.contDiff (Fin.castSucc i) t j,
      fderiv_comp_liftDiffCoords_single hf.contDiff (Fin.castSucc j) t i]
    exact (hf.isSymm_jacobianMatrix (liftDiffCoords t)).apply (Fin.castSucc j) (Fin.castSucc i)
  have hV : ContDiff.radialPotential α ∈ contDiffTwoSubmodule (Fin m) :=
    (mem_contDiffTwoSubmodule_iff _).mpr (ContDiff.contDiff_two_radialPotential hα_cd hsymm)
  refine ⟨hV, (laplacianMapLinearEquiv m).symm.injective ?_⟩
  rw [(laplacianMapLinearEquiv m).symm_apply_apply]
  ext x a
  obtain ⟨hcast, hlast⟩ := laplacianMapLinearEquiv_symm_apply
    ⟨ContDiff.radialPotential α, hV⟩ (∑ b : Fin (m + 1), f.1 0 b) x
  have hfactor : ∀ b : Fin (m + 1), f.1 x b = f.1 (liftDiffCoords (diffCoords x)) b := fun b ↦ by
    have hx : x = liftDiffCoords (diffCoords x) + fun _ ↦ x (Fin.last m) := by
      simpa [Pi.smul_def] using eq_liftDiffCoords_diffCoords_add_last x
    conv_lhs => rw [hx]
    exact congrFun (hf.apply_add_const (liftDiffCoords (diffCoords x)) (x (Fin.last m))) b
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · rw [hlast]
    have hsum_fd : (∑ i : Fin m, fderiv ℝ (ContDiff.radialPotential α)
          (diffCoords x) (Pi.single i 1)) = ∑ i : Fin m, f.1 x (Fin.castSucc i) :=
      Finset.sum_congr rfl fun i _ ↦
        (ContDiff.fderiv_radialPotential_single hα_cd hsymm (diffCoords x) i).trans
          (hfactor (Fin.castSucc i)).symm
    have hsum_x := sum_apply_eq_sum_zero_of_isLaplacianMap hf x
    rw [Fin.sum_univ_castSucc] at hsum_x
    linarith
  · rw [hcast i, ContDiff.fderiv_radialPotential_single hα_cd hsymm (diffCoords x) i]
    exact hfactor (Fin.castSucc i)

private lemma fderiv_potentialBar_single {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    (k : ℝ) (x : Fin (m + 1) → ℝ) :
    let gBar : (Fin (m + 1) → ℝ) → ℝ := fun y ↦ g (diffCoords y) + k * y (Fin.last m)
    (∀ i : Fin m,
      fderiv ℝ gBar x (Pi.single (Fin.castSucc i) 1) =
        fderiv ℝ g (diffCoords x) (Pi.single i 1)) ∧
    fderiv ℝ gBar x (Pi.single (Fin.last m) 1) =
      -(∑ i : Fin m, fderiv ℝ g (diffCoords x) (Pi.single i 1)) + k := by
  intro gBar
  have hgd : DifferentiableAt ℝ g (diffCoords x) :=
    (hg.differentiable (by norm_num)) (diffCoords x)
  have h1 : HasFDerivAt (fun y : Fin (m + 1) → ℝ ↦ g (diffCoords y))
      ((fderiv ℝ g (diffCoords x)).comp (diffCoordsCLM m)) x := by
    simpa [Function.comp_def] using hgd.hasFDerivAt.comp x (diffCoordsCLM m).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Fin (m + 1) → ℝ ↦ k * y (Fin.last m))
      (k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ)
      (Fin.last m)).hasFDerivAt (x := x)).const_mul k
  have hfd : fderiv ℝ gBar x =
      (fderiv ℝ g (diffCoords x)).comp (diffCoordsCLM m) +
        k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m) :=
    (h1.add h2).fderiv
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [hfd]; simp [diffCoords_single_castSucc]
  · have hone : (1 : Fin m → ℝ) = ∑ i : Fin m, Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [hfd]; simp [diffCoords_single_last, hone]

/-- Gradient characterization of Laplacian maps on `Fin (m + 1) → ℝ`: `f ∈ LS(ℝ^{m+1})` if and only
if `f` is the coordinate gradient of `gBar(x) = g(diffCoords x) + k * x_m` for some $C^2$ function
`g : (Fin m → ℝ) → ℝ` and scalar `k : ℝ`. -/
theorem isLaplacianMap_iff_exists_gradient {m : ℕ}
    (f : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)) :
    IsLaplacianMap f ↔
      ∃ (g : (Fin m → ℝ) → ℝ) (k : ℝ),
        ContDiff ℝ 2 g ∧
        ∀ (x : Fin (m + 1) → ℝ) (i : Fin (m + 1)),
          fderiv ℝ (fun y ↦ g (diffCoords y) + k * y (Fin.last m)) x (Pi.single i 1) = f x i := by
  rw [isLaplacianMap_iff_exists_contDiff_two]
  constructor
  · rintro ⟨g, k, hg, hcast, hlast⟩
    refine ⟨g, k, hg, fun x a ↦ ?_⟩
    obtain ⟨hc, hl⟩ := fderiv_potentialBar_single hg k x
    refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · rw [hl, hlast x]; congr 2; exact Finset.sum_congr rfl fun i _ ↦ (hcast x i).symm
    · rw [hc i, hcast x i]
  · rintro ⟨g, k, hg, hgrad⟩
    refine ⟨g, k, hg, fun x i ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨hc, _⟩ := fderiv_potentialBar_single hg k x
      rw [← hgrad x (Fin.castSucc i), hc i]
    · obtain ⟨hc, hl⟩ := fderiv_potentialBar_single hg k x
      rw [← hgrad x (Fin.last m), hl]; congr 2
      exact Finset.sum_congr rfl fun i _ ↦ (hc i).symm.trans (hgrad x (Fin.castSucc i))

/-- Euclidean `HasGradientAt` form of the gradient characterization of Laplacian maps on
`EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem isLaplacianMap_iff_exists_hasGradientAt {m : ℕ}
    (f : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)) :
    IsLaplacianMap f ↔
      ∃ (g : (Fin m → ℝ) → ℝ) (k : ℝ),
        ContDiff ℝ 2 g ∧
        ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
          HasGradientAt
            (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
              let z : Fin (m + 1) → ℝ := EuclideanSpace.equiv (Fin (m + 1)) ℝ y
              g (diffCoords z) + k * z (Fin.last m))
            ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
              (f (EuclideanSpace.equiv (Fin (m + 1)) ℝ x))) x := by
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
    EuclideanSpace.equiv (Fin (m + 1)) ℝ
  rw [isLaplacianMap_iff_exists_gradient]
  constructor
  · rintro ⟨g, k, hg, hgrad⟩
    refine ⟨g, k, hg, fun x ↦ ?_⟩
    let gBar : (Fin (m + 1) → ℝ) → ℝ := fun z ↦ g (diffCoords z) + k * z (Fin.last m)
    have hBar_d : DifferentiableAt ℝ gBar (e x) :=
      ((hg.comp (diffCoordsCLM m).contDiff).differentiable (by norm_num) (e x)).add
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ)
          (Fin.last m)).differentiableAt).const_mul k)
    have hsum := ContDiff.fderiv_apply_eq_sum_of_fderiv_single_eq hgrad (e x)
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hBar_d.hasFDerivAt.comp x e.hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.coe_comp,
      ContinuousLinearEquiv.coe_coe, Function.comp_apply]
    rw [hsum (e v), PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [e, mul_comm]
  · rintro ⟨g, k, hg, hgrad⟩
    refine ⟨g, k, hg, fun x i ↦ ?_⟩
    let gBar : (Fin (m + 1) → ℝ) → ℝ := fun z ↦ g (diffCoords z) + k * z (Fin.last m)
    have hE := (hasGradientAt_iff_hasFDerivAt.mp (hgrad (e.symm x))).comp x e.symm.hasFDerivAt
    have hfn : ((fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ gBar (e y)) ∘ ⇑e.symm) = gBar := by
      ext z; simp [gBar]
    rw [hfn] at hE
    rw [hE.fderiv]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      InnerProductSpace.toDual_apply_apply]
    rw [PiLp.inner_apply]
    simp [e]
    rfl

/-- Coordinate-free $C^2$ potential existence for Laplacian maps on any finite cell type `C`: if
`IsLaplacianMap f`, there exists `V : (C → ℝ) → ℝ` of class $C^2$ whose coordinate partial
derivatives agree with `f` everywhere. -/
theorem exists_contDiff_two_potential_of_isLaplacianMap
    {C : Type*} [Fintype C] [DecidableEq C] {f : (C → ℝ) → (C → ℝ)}
    (hf : IsLaplacianMap f) :
    ∃ V : (C → ℝ) → ℝ, ContDiff ℝ 2 V ∧
      ∀ (x : C → ℝ) (i : C), fderiv ℝ V x (Pi.single i 1) = f x i :=
  ContDiff.exists_contDiff_two_fderiv_eq_of_symm_fderiv hf.contDiff fun x i j ↦
    (hf.isSymm_jacobianMatrix x).apply j i

end GeneralFormAndGradient

end Papers.arxiv_2308_09097
