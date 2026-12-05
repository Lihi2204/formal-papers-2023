module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshit Goyal, Jean-Philippe P. Richard,
   "Globally Solving a Class of Bilevel Programs with Spatial Price Equilibrium Constraints",
   arXiv:2309.13502, https://arxiv.org/abs/2309.13502. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import PaperLib.Optimization.StochasticProgramming.Basic
public import PaperLib.Probability.MonteCarlo.SampleAverage
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2309_13502.AffineRelaxations
public import Papers.arxiv_2309_13502.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Papers.arxiv_2309_13502.DualReformulation
import Papers.arxiv_2309_13502.FollowerKKT

/-!
# Renewable Generation Unit Planning (RGUP) in Power Distribution Networks (`arXiv:2309.13502v1`)

Formalization of Section 4.2 (`sec:RGU-Descrp`, `sec:RGU-InstGen`, `sec:RGU-ComputResults1`) and
Appendix B (`sec:RGU-Appendix_SingleLevel`, `sec:RGU-Appendix_RH`,
`sec:RGU-Appendix_FollowerPrimalDual`) of Goyal and Richard (`arXiv:2309.13502v1`) under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2309.13502».RGUPNetwork`, `RGUPNetwork.IsRgupLeaderFeasible`,
  `RGUPNetwork.followerSet`, `RGUPNetwork.IsRgupScenarioVISol`,
  `RGUPNetwork.IsRgupScenarioKKT`, `RGUPNetwork.scenPhi`: DC OPF power-distribution network with
  KVL loop constraints, variational inequality equilibrium, and unrestricted-`α` KKT system.
* `Papers.«arxiv-2309.13502».RGUPNetwork.scenarioProblem`, `RGUPNetwork.toBilevelSPEProblem`,
  `RGUPNetwork.isRgupScenarioKKT_iff_toBilevel`,
  `RGUPNetwork.isRgupSingleLevelFeasible_iff_toBilevel`,
  `RGUPNetwork.isRgupScenarioVISol_iff_exists_isRgupScenarioKKT`, `RGUPNetwork.saaProblem`:
  exact `α = α⁺ - α⁻` bridges to `BilevelSPEProblem` for single scenarios and `K`-sample SAA.
* `Papers.«arxiv-2309.13502».RGUPNetwork.rgupScenarioMaxRevenue`,
  `RGUPNetwork.rgupTwoStageObj`, `RGUPNetwork.rgupTwoStageObj_empirical_eq`,
  `RGUPNetwork.rgupSaaKKTOptVal`, `RGUPNetwork.rgupSaaDualOptVal`,
  `RGUPNetwork.rgupSaaDualRelaxOptVal`, `RGUPNetwork.rgupSaaDualOptVal_eq_rgupSaaKKTOptVal`,
  `RGUPNetwork.rgupSaaDualRelaxOptVal_lt_top`: two-stage stochastic RGUP objective, empirical
  measure equivalence, SAA KKT/duality equality, and boundedness of the affine dual relaxation.
* `Papers.«arxiv-2309.13502».rgupRounding`, `isRgupLeaderFeasible_rgupRounding`,
  `rgupRounding_isRgupSaaSingleLevelFeasible`, `rgupFollowerPrimalObj`, `rgupFollowerDualObj`,
  `rgupFollowerPrimalObj_sub_rgupFollowerDualObj`, `rgupFollowerDualObj_le_and_eq_iff_isKKT`:
  rounding heuristic feasibility and follower primal-dual quadratic program duality.
* `Papers.«arxiv-2309.13502».threeBusRGUPNetwork`, `threeBusSamples`,
  `threeBus_hasFollowerVISol`, `threeBus_strictlyNegativeAlpha_witness`, `threeBus_saa_theorems`:
  concrete 3-bus / 6-arc / 1-loop / 2-sample RGUP network witness with congested arc forcing
  `α < 0`.

## Source correspondence

* `sn-article_normal.tex:1239-1285` (`sec:RGU-Descrp`) -> `LeaderBus`, `NonLeaderBus`,
  `RGUPNetwork`, `IsRgupUncertainty`, `RGUPNetwork.I0f`, `RGUPNetwork.I1f`, `RGUPNetwork.I0D`,
  `RGUPNetwork.I1D`, `RGUPNetwork.I1S`, `RGUPNetwork.IsRgupLeaderRelaxedFeasible`,
  `RGUPNetwork.IsRgupLeaderFeasible`, `RGUPNetwork.followerSet`, `RGUPNetwork.followerProjDS`,
  `RGUPNetwork.IsRgupScenarioVISol`
* `sn-article_normal.tex:1630-1672` (`sec:RGU-Appendix_SingleLevel`,
  `constr:RDG-MPCC-PFa`–`constr:RDG-EqbmPrice`) -> `RGUPNetwork.scenPhi`,
  `RGUPNetwork.IsRgupScenarioRelaxedKKT`, `RGUPNetwork.IsRgupScenarioKKT`, `scenYbar`, `scenWbar`,
  `scenG0`, `scenG1`, `scenH1`, `RGUPNetwork.scenarioProblem`, `RGUPNetwork.toBilevelSPEProblem`,
  `RGUPNetwork.isRgupScenarioKKT_iff_toBilevel`,
  `RGUPNetwork.isRgupSingleLevelFeasible_iff_toBilevel`,
  `RGUPNetwork.isRgupScenarioVISol_iff_exists_isRgupScenarioKKT`
* `sn-article_normal.tex:1675-1710`, `1303-1306` (`eq:RGU-SL-TwoStageSP`, `eq:RGU-SL-MPCC`,
  `eq:RGU-SL-LagrDual`, `theorem:SL-Reform2`, `lemma:BndRelaxII`) -> `RGUPNetwork.saaProblem`,
  `RGUPNetwork.rgupScenarioMaxRevenue`, `RGUPNetwork.rgupTwoStageObj`,
  `RGUPNetwork.rgupTwoStageObj_empirical_eq`, `RGUPNetwork.rgupSaaKKTObj`,
  `RGUPNetwork.rgupSaaDualObj`, `RGUPNetwork.IsRgupSaaSingleLevelFeasible`,
  `RGUPNetwork.IsRgupSaaRelaxedFeasible`, `RGUPNetwork.rgupSaaKKTOptVal`,
  `RGUPNetwork.rgupSaaDualOptVal`, `RGUPNetwork.rgupSaaDualRelaxOptVal`,
  `RGUPNetwork.rgupSaaDualOptVal_eq_rgupSaaKKTOptVal`,
  `RGUPNetwork.rgupSaaDualRelaxOptVal_lt_top`
* `sn-article_normal.tex:1555-1584`, `1713-1723` (`sec:RGU-Appendix_RH`, `algo:roundingI`) ->
  `rgupRounding`, `isRgupLeaderFeasible_rgupRounding`,
  `rgupRounding_isRgupSaaSingleLevelFeasible`
* `sn-article_normal.tex:1726-1768` (`sec:RGU-Appendix_FollowerPrimalDual`,
  `RGU:Follower_primal`, `RGU:Follower_dual`) -> `rgupFollowerPrimalObj`,
  `radialPotentialPhi_scenPhi_eq_rgupFollowerPrimalObj`, `rgupDualResidD`, `rgupDualResidS`,
  `IsRgupFollowerDualFeasible`, `rgupFollowerDualObj`,
  `rgupFollowerPrimalObj_sub_rgupFollowerDualObj`, `rgupFollowerDualObj_le_and_eq_iff_isKKT`
* `sn-article_normal.tex:1344-1380` (`sec:RGU-ComputResults1`) -> `threeBusRGUPNetwork`,
  `threeBusSamples`, `threeBusSamples_uncertainty`, `threeBus_posDef_and_monotone`,
  `threeBus_hasFollowerVISol`, `threeBus_strictlyNegativeAlpha_witness`, `threeBus_saa_theorems`
-/

public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace BigOperators Matrix ENNReal
namespace Papers.arxiv_2309_13502

/-! ### 1. Diagonal Scaling, Sum/Product Packing, and Block-Matrix Helpers -/
section Helpers
variable {ι α β ιK κ : Type*}
/-- Coordinatewise Hadamard product `diag(ξ) q` of two vectors in `EuclideanSpace ℝ ι`. -/
@[expose] def diagMul (ξ q : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ ξ i * q i)
@[simp] theorem diagMul_apply (ξ q : EuclideanSpace ℝ ι) (i : ι) : diagMul ξ q i = ξ i * q i := rfl
/-- Pack `u : EuclideanSpace ℝ α` and `v : EuclideanSpace ℝ β` into `EuclideanSpace ℝ (α ⊕ β)`. -/
@[expose] def packSum (u : EuclideanSpace ℝ α) (v : EuclideanSpace ℝ β) :
    EuclideanSpace ℝ (α ⊕ β) := WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp)
/-- Left projection of a sum-indexed vector `w : EuclideanSpace ℝ (α ⊕ β)`. -/
@[expose] def fstSum (w : EuclideanSpace ℝ (α ⊕ β)) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 (fun a ↦ w (Sum.inl a))
/-- Right projection of a sum-indexed vector `w : EuclideanSpace ℝ (α ⊕ β)`. -/
@[expose] def sndSum (w : EuclideanSpace ℝ (α ⊕ β)) : EuclideanSpace ℝ β :=
  WithLp.toLp 2 (fun b ↦ w (Sum.inr b))
@[simp] theorem packSum_inl (u : EuclideanSpace ℝ α) (v : EuclideanSpace ℝ β) (a : α) :
    packSum u v (Sum.inl a) = u a := rfl
@[simp] theorem packSum_inr (u : EuclideanSpace ℝ α) (v : EuclideanSpace ℝ β) (b : β) :
    packSum u v (Sum.inr b) = v b := rfl
@[simp] theorem fstSum_apply (w : EuclideanSpace ℝ (α ⊕ β)) (a : α) :
    fstSum w a = w (Sum.inl a) := rfl
@[simp] theorem sndSum_apply (w : EuclideanSpace ℝ (α ⊕ β)) (b : β) :
    sndSum w b = w (Sum.inr b) := rfl
@[simp] theorem packSum_fstSum_sndSum (w : EuclideanSpace ℝ (α ⊕ β)) :
    packSum (fstSum w) (sndSum w) = w := by ext x; rcases x with _ | _ <;> rfl
@[simp] theorem fstSum_packSum (u : EuclideanSpace ℝ α) (v : EuclideanSpace ℝ β) :
    fstSum (packSum u v) = u := by ext; rfl
@[simp] theorem sndSum_packSum (u : EuclideanSpace ℝ α) (v : EuclideanSpace ℝ β) :
    sndSum (packSum u v) = v := by ext; rfl
private theorem inner_packSum [Fintype α] [Fintype β] (u₁ u₂ : EuclideanSpace ℝ α)
    (v₁ v₂ : EuclideanSpace ℝ β) : ⟪packSum u₁ v₁, packSum u₂ v₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ + ⟪v₁, v₂⟫_ℝ := by
  simp [PiLp.inner_apply, Fintype.sum_sum_type]
/-- Pack a family `v : ιK → EuclideanSpace ℝ ι` into `EuclideanSpace ℝ (ιK × ι)`. -/
@[expose] def packProd (v : ιK → EuclideanSpace ℝ ι) : EuclideanSpace ℝ (ιK × ι) :=
  WithLp.toLp 2 (fun p ↦ v p.1 p.2)
/-- Extract the `k`-th slice of a product-indexed vector `w : EuclideanSpace ℝ (ιK × ι)`. -/
@[expose] def sliceProd (w : EuclideanSpace ℝ (ιK × ι)) (k : ιK) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ w (k, i))
@[simp] theorem packProd_apply (v : ιK → EuclideanSpace ℝ ι) (p : ιK × ι) :
    packProd v p = v p.1 p.2 := rfl
@[simp] theorem sliceProd_apply (w : EuclideanSpace ℝ (ιK × ι)) (k : ιK) (i : ι) :
    sliceProd w k i = w (k, i) := rfl
@[simp] theorem sliceProd_packProd (v : ιK → EuclideanSpace ℝ ι) (k : ιK) :
    sliceProd (packProd v) k = v k := by ext; rfl
private theorem inner_packProd [Fintype ιK] [Fintype ι] (u v : ιK → EuclideanSpace ℝ ι) :
    ⟪packProd u, packProd v⟫_ℝ = ∑ k : ιK, ⟪u k, v k⟫_ℝ := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type]
/-- Block-diagonal matrix repeating `M : Matrix κ ι ℝ` along the `ιK`-indexed diagonal blocks. -/
@[expose] def blockDiagMatrix [DecidableEq ιK] (M : Matrix κ ι ℝ) :
    Matrix (ιK × κ) (ιK × ι) ℝ := fun p q ↦ if p.1 = q.1 then M p.2 q.2 else 0
private theorem blockDiagMatrix_transpose [DecidableEq ιK] (M : Matrix κ ι ℝ) :
    (blockDiagMatrix (ιK := ιK) M)ᵀ = blockDiagMatrix Mᵀ := by
  ext ⟨k₁, _⟩ ⟨_, _⟩; simp [Matrix.transpose_apply, blockDiagMatrix, eq_comm (a := k₁)]
private theorem matVec_blockDiagMatrix_packProd [Fintype ιK] [DecidableEq ιK] [Fintype ι]
    (M : Matrix κ ι ℝ) (v : ιK → EuclideanSpace ℝ ι) :
    matVec (blockDiagMatrix (ιK := ιK) M) (packProd v) = packProd fun k ↦ matVec M (v k) := by
  ext ⟨k, _⟩; simp only [matVec_apply, Matrix.mulVec, dotProduct, blockDiagMatrix, packProd_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single k (fun _ _ hk' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hk'.symm])
    (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]; simp
end Helpers

/-! ### 2. RGUP Network, Leader/Follower Sets, and Unrestricted-`α` KKT -/
section RGUPDefs
/-- Subtype of distribution buses controlled by the leader (`isLeaderNode n`). -/
abbrev LeaderBus {ιN : Type*} (isLeaderNode : ιN → Prop) : Type _ := {n : ιN // isLeaderNode n}
/-- Subtype of distribution buses not controlled by the leader (`¬ isLeaderNode n`). -/
abbrev NonLeaderBus {ιN : Type*} (isLeaderNode : ιN → Prop) : Type _ :=
  {n : ιN // ¬ isLeaderNode n}
/-- Renewable Generation Unit Planning (RGUP) power distribution network parameters and follower
cost mappings. -/
structure RGUPNetwork (ιN ιA ιD ιS ιL : Type*) (isLeaderNode : ιN → Prop) where
  /-- Origin bus of each directed transmission arc. -/
  fromNode : ιA → ιN
  /-- Destination bus of each directed transmission arc. -/
  toNode : ιA → ιN
  /-- Distribution bus hosting each demand node. -/
  demandBus : ιD → ιN
  /-- Distribution bus hosting each conventional supply generator. -/
  supplyBus : ιS → ιN
  /-- Conventional supply generators are disjoint from leader buses. -/
  supply_not_leader : ∀ j, ¬ isLeaderNode (supplyBus j)
  /-- Signed reactance loop incidence matrix for Kirchhoff voltage law constraints. -/
  R_kvl : Matrix ιL ιA ℝ
  /-- Fixed investment cost vector for installing renewable units at leader buses. -/
  cz : EuclideanSpace ℝ (LeaderBus isLeaderNode)
  /-- Capacity installation cost vector for renewable units at leader buses. -/
  cq : EuclideanSpace ℝ (LeaderBus isLeaderNode)
  /-- Maximum installable renewable capacity at each leader bus. -/
  qbar : EuclideanSpace ℝ (LeaderBus isLeaderNode)
  /-- Nonnegativity of upper capacity bounds at leader buses. -/
  qbar_nonneg : ∀ i, 0 ≤ qbar i
  /-- Thermal power flow capacity bound on each directed arc. -/
  fbar : EuclideanSpace ℝ ιA
  /-- Nonnegativity of arc flow capacity bounds. -/
  fbar_nonneg : ∀ a, 0 ≤ fbar a
  /-- Generation capacity bound for each conventional supply unit. -/
  Sbar : EuclideanSpace ℝ ιS
  /-- Nonnegativity of conventional supply capacity bounds. -/
  Sbar_nonneg : ∀ s, 0 ≤ Sbar s
  /-- Inverse demand price mapping `β(D)` at demand buses. -/
  beta : EuclideanSpace ℝ ιD → EuclideanSpace ℝ ιD
  /-- Supply bid cost mapping `γ(S)` at conventional generator buses. -/
  gamma : EuclideanSpace ℝ ιS → EuclideanSpace ℝ ιS
variable {ιN ιA ιD ιS ιL : Type*} {isLeaderNode : ιN → Prop}
/-- Realized renewable capacity factor predicate `0 ≤ ξ i ≤ 1` at every leader bus. -/
def IsRgupUncertainty (ξ : EuclideanSpace ℝ (LeaderBus isLeaderNode)) : Prop :=
  ∀ i, 0 ≤ ξ i ∧ ξ i ≤ 1
@[simp] theorem isRgupUncertainty_iff {ξ : EuclideanSpace ℝ (LeaderBus isLeaderNode)} :
    IsRgupUncertainty ξ ↔ ∀ i, 0 ≤ ξ i ∧ ξ i ≤ 1 := Iff.rfl
/-- Merge leader-bus prices `lam0` and non-leader prices `lam1` into a bus price vector on `ιN`. -/
def rgupMergedLam (isLeaderNode : ιN → Prop) [DecidablePred isLeaderNode] (lam0 : EuclideanSpace ℝ
    (LeaderBus isLeaderNode)) (lam1 : EuclideanSpace ℝ (NonLeaderBus isLeaderNode)) (n : ιN) : ℝ :=
  if hn : isLeaderNode n then lam0 ⟨n, hn⟩ else lam1 ⟨n, hn⟩
private theorem transpose_submatrix_add [Fintype ιN] [DecidablePred isLeaderNode] {ι : Type*}
    (M : Matrix ιN ι ℝ) (lam0 : EuclideanSpace ℝ (LeaderBus isLeaderNode))
    (lam1 : EuclideanSpace ℝ (NonLeaderBus isLeaderNode)) (j : ι) :
    (matVec (M.submatrix Subtype.val id)ᵀ lam0 + matVec (M.submatrix Subtype.val id)ᵀ lam1) j =
      (Mᵀ *ᵥ rgupMergedLam isLeaderNode lam0 lam1) j := by
  simp only [PiLp.add_apply, matVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq]; rw [← Fintype.sum_subtype_add_sum_subtype isLeaderNode
    (fun n ↦ M n j * rgupMergedLam isLeaderNode lam0 lam1 n)]
  congr 1 <;> refine Finset.sum_congr rfl fun n _ ↦ ?_ <;> simp [rgupMergedLam, n.2]

section Incidence
variable [DecidableEq ιN] (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode)
/-- Leader-bus rows of the node-arc incidence matrix `-A` (`+1` at origin, `-1` at destination). -/
def RGUPNetwork.I0f : Matrix (LeaderBus isLeaderNode) ιA ℝ :=
  (-ElectricalNetwork.directedIncidenceMatrix P.fromNode P.toNode).submatrix Subtype.val id
/-- Non-leader-bus rows of the node-arc incidence matrix `-A` (`+1` at origin, `-1` at
destination). -/
def RGUPNetwork.I1f : Matrix (NonLeaderBus isLeaderNode) ιA ℝ :=
  (-ElectricalNetwork.directedIncidenceMatrix P.fromNode P.toNode).submatrix Subtype.val id
/-- Leader-bus rows of the demand assignment matrix. -/
def RGUPNetwork.I0D : Matrix (LeaderBus isLeaderNode) ιD ℝ :=
  (ElectricalNetwork.assignmentMatrix P.demandBus).submatrix Subtype.val id
/-- Non-leader-bus rows of the demand assignment matrix. -/
def RGUPNetwork.I1D : Matrix (NonLeaderBus isLeaderNode) ιD ℝ :=
  (ElectricalNetwork.assignmentMatrix P.demandBus).submatrix Subtype.val id
/-- Non-leader-bus rows of the supply assignment matrix. -/
def RGUPNetwork.I1S : Matrix (NonLeaderBus isLeaderNode) ιS ℝ :=
  (ElectricalNetwork.assignmentMatrix P.supplyBus).submatrix Subtype.val id
/-- Sum of transposed leader and non-leader flow incidence actions equals nodal price
differences. -/
theorem RGUPNetwork.add_matVec_If_transpose [Fintype ιN] [DecidablePred isLeaderNode]
    (lam0 : EuclideanSpace ℝ (LeaderBus isLeaderNode))
    (lam1 : EuclideanSpace ℝ (NonLeaderBus isLeaderNode)) (a : ιA) :
    (matVec P.I0fᵀ lam0 + matVec P.I1fᵀ lam1) a = rgupMergedLam isLeaderNode lam0 lam1
      (P.fromNode a) - rgupMergedLam isLeaderNode lam0 lam1 (P.toNode a) := by
  have h := transpose_submatrix_add
    (-ElectricalNetwork.directedIncidenceMatrix P.fromNode P.toNode) lam0 lam1 a
  rwa [Matrix.transpose_neg, Matrix.neg_mulVec, Pi.neg_apply,
    ElectricalNetwork.directedIncidenceMatrix_transpose_mulVec_apply, neg_sub] at h
/-- Sum of transposed leader and non-leader demand incidence actions evaluates the merged bus
price at each demand bus. -/
theorem RGUPNetwork.add_matVec_ID_transpose [Fintype ιN] [DecidablePred isLeaderNode]
    (lam0 : EuclideanSpace ℝ (LeaderBus isLeaderNode))
    (lam1 : EuclideanSpace ℝ (NonLeaderBus isLeaderNode)) (d : ιD) :
    (matVec P.I0Dᵀ lam0 + matVec P.I1Dᵀ lam1) d =
      rgupMergedLam isLeaderNode lam0 lam1 (P.demandBus d) :=
  (transpose_submatrix_add (ElectricalNetwork.assignmentMatrix P.demandBus) lam0 lam1 d).trans
    (ElectricalNetwork.assignmentMatrix_transpose_mulVec_apply P.demandBus _ d)
/-- Transposed supply incidence action evaluates non-leader prices at each generator bus. -/
theorem RGUPNetwork.matVec_IS_transpose [Fintype ιN] [DecidablePred isLeaderNode]
    (lam1 : EuclideanSpace ℝ (NonLeaderBus isLeaderNode)) (s : ιS) :
    matVec P.I1Sᵀ lam1 s = lam1 ⟨P.supplyBus s, P.supply_not_leader s⟩ := by
  simp only [matVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, RGUPNetwork.I1S,
    Matrix.submatrix_apply, id_eq, ElectricalNetwork.assignmentMatrix_apply]
  rw [Finset.sum_eq_single ⟨P.supplyBus s, P.supply_not_leader s⟩ (fun _ _ hne ↦ by
    simp [show P.supplyBus s ≠ _ from fun h ↦ hne (Subtype.ext h.symm)])
    (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]; simp
end Incidence

/-- Continuous relaxation of the leader feasible set: `0 ≤ z ≤ 1` and `0 ≤ q ≤ qbar * z`. -/
def RGUPNetwork.IsRgupLeaderRelaxedFeasible (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode)
    (z q : EuclideanSpace ℝ (LeaderBus isLeaderNode)) : Prop :=
  (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ ∀ i, 0 ≤ q i ∧ q i ≤ P.qbar i * z i
/-- Mixed-integer leader feasible set requiring binary location indicators `z ∈ {0, 1}` and
`0 ≤ q ≤ qbar * z`. -/
def RGUPNetwork.IsRgupLeaderFeasible (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode)
    (z q : EuclideanSpace ℝ (LeaderBus isLeaderNode)) : Prop :=
  P.IsRgupLeaderRelaxedFeasible z q ∧ IsMixedIntSet Set.univ z
section FollowerSet
variable [DecidableEq ιN] [Fintype ιA] [Fintype ιD] [Fintype ιS]
  (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode)
/-- Follower DC OPF feasible set `Ω(q, ξ)` enforcing nodal power balance, Kirchhoff voltage law,
and nonnegative box bounds on `(f, D, S)`. -/
def RGUPNetwork.followerSet (q ξ : EuclideanSpace ℝ (LeaderBus isLeaderNode)) :
    Set (EuclideanSpace ℝ ιA × EuclideanSpace ℝ ιD × EuclideanSpace ℝ ιS) :=
  {p | matVec P.I0f p.1 + matVec P.I0D p.2.1 - diagMul ξ q = 0 ∧
       matVec P.I1f p.1 + matVec P.I1D p.2.1 - matVec P.I1S p.2.2 = 0 ∧ matVec P.R_kvl p.1 = 0 ∧
       (∀ a, 0 ≤ p.1 a ∧ p.1 a ≤ P.fbar a) ∧ (∀ d, 0 ≤ p.2.1 d) ∧
       (∀ s, 0 ≤ p.2.2 s ∧ p.2.2 s ≤ P.Sbar s)}
@[simp] theorem RGUPNetwork.mem_followerSet_iff {q ξ : EuclideanSpace ℝ (LeaderBus isLeaderNode)}
    {f : EuclideanSpace ℝ ιA} {D : EuclideanSpace ℝ ιD} {S : EuclideanSpace ℝ ιS} :
    (f, D, S) ∈ P.followerSet q ξ ↔ matVec P.I0f f + matVec P.I0D D - diagMul ξ q = 0 ∧
      matVec P.I1f f + matVec P.I1D D - matVec P.I1S S = 0 ∧ matVec P.R_kvl f = 0 ∧
      (∀ a, 0 ≤ f a ∧ f a ≤ P.fbar a) ∧ (∀ d, 0 ≤ D d) ∧
      (∀ s, 0 ≤ S s ∧ S s ≤ P.Sbar s) := Iff.rfl
/-- Projection of the follower DC OPF feasible set `P.followerSet q ξ` onto `(D, S)`. -/
def RGUPNetwork.followerProjDS (q ξ : EuclideanSpace ℝ (LeaderBus isLeaderNode)) :
    Set (EuclideanSpace ℝ ιD × EuclideanSpace ℝ ιS) := Prod.snd '' P.followerSet q ξ
/-- Variational inequality equilibrium condition for the DC OPF follower given `(q, ξ)`. -/
def RGUPNetwork.IsRgupScenarioVISol (q ξ : EuclideanSpace ℝ (LeaderBus isLeaderNode))
    (f : EuclideanSpace ℝ ιA) (D : EuclideanSpace ℝ ιD) (S : EuclideanSpace ℝ ιS) : Prop :=
  (f, D, S) ∈ P.followerSet q ξ ∧ ∀ D' S', (D', S') ∈ P.followerProjDS q ξ →
    0 ≤ -⟪P.beta D, D' - D⟫_ℝ + ⟪P.gamma S, S' - S⟫_ℝ
end FollowerSet

/-- Follower equilibrium operator `Φ(D, S) = (-β(D), γ(S))` on `EuclideanSpace ℝ (ιD ⊕ ιS)`. -/
def RGUPNetwork.scenPhi (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode)
    (y : EuclideanSpace ℝ (ιD ⊕ ιS)) : EuclideanSpace ℝ (ιD ⊕ ιS) :=
  packSum (-P.beta (fstSum y)) (P.gamma (sndSum y))
@[simp] theorem RGUPNetwork.scenPhi_packSum (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode)
    (D : EuclideanSpace ℝ ιD) (S : EuclideanSpace ℝ ιS) :
    P.scenPhi (packSum D S) = packSum (-P.beta D) (P.gamma S) := by
  ext x; rcases x with _ | _ <;> simp [RGUPNetwork.scenPhi]
/-- Symmetry of the Jacobian of `P.scenPhi` inherited from symmetric Jacobians of `-P.beta` and
`P.gamma`. -/
theorem RGUPNetwork.hasSymmetricJacobian_scenPhi [Fintype ιD] [Fintype ιS]
    (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode)
    (hb : HasSymmetricJacobian fun D ↦ -P.beta D) (hg : HasSymmetricJacobian P.gamma) :
    HasSymmetricJacobian P.scenPhi := by
  let e1 : EuclideanSpace ℝ (ιD ⊕ ιS) →L[ℝ] EuclideanSpace ℝ ιD :=
    LinearMap.toContinuousLinearMap ⟨⟨fstSum, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let e2 : EuclideanSpace ℝ (ιD ⊕ ιS) →L[ℝ] EuclideanSpace ℝ ιS :=
    LinearMap.toContinuousLinearMap ⟨⟨sndSum, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let j1 : EuclideanSpace ℝ ιD →L[ℝ] EuclideanSpace ℝ (ιD ⊕ ιS) := LinearMap.toContinuousLinearMap
    ⟨⟨(packSum · 0), fun _ _ ↦ by ext x; rcases x with _ | _ <;> simp⟩,
     fun _ _ ↦ by ext x; rcases x with _ | _ <;> simp⟩
  let j2 : EuclideanSpace ℝ ιS →L[ℝ] EuclideanSpace ℝ (ιD ⊕ ιS) := LinearMap.toContinuousLinearMap
    ⟨⟨(packSum 0 ·), fun _ _ ↦ by ext x; rcases x with _ | _ <;> simp⟩,
     fun _ _ ↦ by ext x; rcases x with _ | _ <;> simp⟩
  have hrep : P.scenPhi = fun y ↦ j1 (-P.beta (e1 y)) + j2 (P.gamma (e2 y)) := by
    ext y x; simp only [PiLp.add_apply]
    rcases x with _ | _ <;> [exact (add_zero _).symm; exact (zero_add _).symm]
  rw [hasSymmetricJacobian_iff] at hb hg ⊢
  refine ⟨hrep ▸ (j1.contDiff.comp (hb.1.comp e1.contDiff)).add
    (j2.contDiff.comp (hg.1.comp e2.contDiff)), fun y u v ↦ ?_⟩
  have hfd : HasFDerivAt P.scenPhi (j1.comp ((fderiv ℝ (fun D ↦ -P.beta D) (e1 y)).comp e1) +
      j2.comp ((fderiv ℝ P.gamma (e2 y)).comp e2)) y := hrep ▸ (j1.hasFDerivAt.comp y
    ((hb.1.differentiable one_ne_zero (e1 y)).hasFDerivAt.comp y e1.hasFDerivAt)).add
    (j2.hasFDerivAt.comp y ((hg.1.differentiable one_ne_zero (e2 y)).hasFDerivAt.comp y
      e2.hasFDerivAt))
  have hL (z) : fderiv ℝ P.scenPhi y z = packSum ((fderiv ℝ (fun D ↦ -P.beta D) (e1 y))
      (fstSum z)) ((fderiv ℝ P.gamma (e2 y)) (sndSum z)) := by
    rw [hfd.fderiv]; ext x; simp only [add_apply, ContinuousLinearMap.comp_apply, PiLp.add_apply]
    rcases x with _ | _ <;> [exact add_zero _; exact zero_add _]
  rw [hL u, hL v, ← packSum_fstSum_sndSum v, ← packSum_fstSum_sndSum u, inner_packSum,
    inner_packSum, fstSum_packSum, sndSum_packSum, fstSum_packSum, sndSum_packSum,
    hb.2 (e1 y) (fstSum u) (fstSum v), hg.2 (e2 y) (sndSum u) (sndSum v)]
/-- Strict monotonicity of `P.scenPhi` when `P.beta` is strictly antitone and `P.gamma` is
strictly monotone. -/
theorem RGUPNetwork.isStrictlyMonotonePhi_scenPhi [Fintype ιD] [Fintype ιS]
    (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode)
    (hbeta : ∀ D₁ D₂, D₁ ≠ D₂ → ⟪P.beta D₁ - P.beta D₂, D₁ - D₂⟫_ℝ < 0)
    (hgamma : IsStrictlyMonotonePhi P.gamma) : IsStrictlyMonotonePhi P.scenPhi := by
  rw [isStrictlyMonotonePhi_iff]; intro y₁ y₂ hne
  have h1 : y₁ - y₂ = packSum (fstSum y₁ - fstSum y₂) (sndSum y₁ - sndSum y₂) := by
    ext x; rcases x with _ | _ <;> simp
  have h2 : P.scenPhi y₁ - P.scenPhi y₂ = packSum (-(P.beta (fstSum y₁) - P.beta (fstSum y₂)))
      (P.gamma (sndSum y₁) - P.gamma (sndSum y₂)) := by
    ext x; rcases x with _ | _ <;> simp [RGUPNetwork.scenPhi, sub_eq_add_neg]; ring
  rw [h1, h2, inner_packSum, inner_neg_left]
  rcases eq_or_ne (fstSum y₁) (fstSum y₂) with hD | hD
  · have hS : sndSum y₁ ≠ sndSum y₂ := fun hs ↦
      hne (by rw [← packSum_fstSum_sndSum y₁, ← packSum_fstSum_sndSum y₂, hD, hs])
    simp only [hD, sub_self, inner_zero_right, neg_zero, zero_add]
    exact (isStrictlyMonotonePhi_iff.mp hgamma) _ _ hS
  · have hS : 0 ≤ ⟪P.gamma (sndSum y₁) - P.gamma (sndSum y₂), sndSum y₁ - sndSum y₂⟫_ℝ :=
      if h : sndSum y₁ = sndSum y₂ then by simp [h]
      else ((isStrictlyMonotonePhi_iff.mp hgamma) _ _ h).le
    linarith [neg_pos.mpr (hbeta _ _ hD)]

section KKTDefs
variable [Fintype ιN] [DecidablePred isLeaderNode] [DecidableEq ιN] [Fintype ιA] [Fintype ιD]
  [Fintype ιS] [Fintype ιL] (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode)
  (q ξ : EuclideanSpace ℝ (LeaderBus isLeaderNode)) (f : EuclideanSpace ℝ ιA)
  (D : EuclideanSpace ℝ ιD) (S : EuclideanSpace ℝ ιS)
  (lam0 : EuclideanSpace ℝ (LeaderBus isLeaderNode))
  (lam1 : EuclideanSpace ℝ (NonLeaderBus isLeaderNode)) (alpha : EuclideanSpace ℝ ιL)
  (muf : EuclideanSpace ℝ ιA) (muD : EuclideanSpace ℝ ιD) (muS : EuclideanSpace ℝ ιS)
  (thf : EuclideanSpace ℝ ιA) (thS : EuclideanSpace ℝ ιS)
/-- Relaxed DC OPF follower KKT system (primal feasibility, dual nonnegativity, and stationarity
with unrestricted KVL multipliers `alpha`, omitting complementarity). -/
def RGUPNetwork.IsRgupScenarioRelaxedKKT : Prop :=
  (f, D, S) ∈ P.followerSet q ξ ∧ (∀ a, 0 ≤ muf a) ∧ (∀ d, 0 ≤ muD d) ∧ (∀ s, 0 ≤ muS s) ∧
    (∀ a, 0 ≤ thf a) ∧ (∀ s, 0 ≤ thS s) ∧
    matVec P.I0fᵀ lam0 + matVec P.I1fᵀ lam1 + matVec P.R_kvlᵀ alpha + thf - muf = 0 ∧
    -P.beta D + matVec P.I0Dᵀ lam0 + matVec P.I1Dᵀ lam1 - muD = 0 ∧
    P.gamma S - matVec P.I1Sᵀ lam1 + thS - muS = 0
/-- Full DC OPF follower KKT system combining `IsRgupScenarioRelaxedKKT` with complementarity
slackness for `(f, D, S)` and upper bounds `(fbar, Sbar)`. -/
def RGUPNetwork.IsRgupScenarioKKT : Prop :=
  P.IsRgupScenarioRelaxedKKT q ξ f D S lam0 lam1 alpha muf muD muS thf thS ∧ ⟪f, muf⟫_ℝ = 0 ∧
    ⟪D, muD⟫_ℝ = 0 ∧ ⟪S, muS⟫_ℝ = 0 ∧ ⟪P.fbar - f, thf⟫_ℝ = 0 ∧ ⟪P.Sbar - S, thS⟫_ℝ = 0
end KKTDefs
end RGUPDefs

/-! ### 3. Exact `α = α⁺ - α⁻` Bridges to `BilevelSPEProblem` (Single Scenario & `K`-Sample SAA) -/
section BilevelBridges
variable {ιN ιA ιD ιS ιL : Type*} {isLeaderNode : ιN → Prop}
/-- Upper bounds `(⊤, Sbar)` on demand and supply variables in the single-scenario embedding. -/
def scenYbar (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode) : ιD ⊕ ιS → WithTop ℝ :=
  Sum.elim (fun _ ↦ ⊤) (fun s ↦ (P.Sbar s : WithTop ℝ))
/-- Upper bounds `fbar` on arc flow variables in the single-scenario embedding. -/
def scenWbar (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode) : ιA → WithTop ℝ :=
  fun a ↦ (P.fbar a : WithTop ℝ)
private theorem closed_convex_rgupLeader {ιN₀ ιX' : Type*} (qbar : ιN₀ → ℝ) (idx : ιX' → ιN₀)
    (c : ιX' → ℝ) : let S : Set (EuclideanSpace ℝ (ιN₀ ⊕ ιN₀) × EuclideanSpace ℝ ιX') :=
    {p | (∀ i, p.1 (Sum.inr i) ≤ qbar i * p.1 (Sum.inl i)) ∧
      (∀ k, p.2 k = c k * p.1 (Sum.inr (idx k)))}
    IsClosed S ∧ Convex ℝ S := by
  intro S; refine ⟨?_, fun _ hp₁ _ hp₂ _ _ _ _ _ ↦ ⟨fun i ↦ ?_, fun k ↦ ?_⟩⟩
  · simp only [S, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i ↦ isClosed_le ((PiLp.continuous_apply 2 (fun _ ↦ ℝ)
      (Sum.inr i)).comp continuous_fst) (((PiLp.continuous_apply 2 (fun _ ↦ ℝ)
      (Sum.inl i)).comp continuous_fst).const_mul _)).inter (isClosed_iInter fun k ↦ isClosed_eq
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) k).comp continuous_snd) (((PiLp.continuous_apply 2
      (fun _ ↦ ℝ) (Sum.inr (idx k))).comp continuous_fst).const_mul _))
  · dsimp only [S, Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul] at *; nlinarith [hp₁.1 i, hp₂.1 i]
  · dsimp only [S, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *; rw [hp₁.2 k, hp₂.2 k]; ring

section ScenEmbed
variable [DecidableEq ιN] (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode)
/-- Coupled demand-supply matrix `G₀ = [I₀ᴰ, 0]` in the single-scenario embedding. -/
def scenG0 : Matrix (LeaderBus isLeaderNode) (ιD ⊕ ιS) ℝ :=
  fun i j ↦ match j with | .inl d => P.I0D i d | .inr _ => 0
/-- Uncoupled demand-supply matrix `G₁` combining non-leader balance and zero KVL rows. -/
def scenG1 : Matrix (NonLeaderBus isLeaderNode ⊕ ιL ⊕ ιL) (ιD ⊕ ιS) ℝ := fun r j ↦ match r, j with
  | .inl i, .inl d => P.I1D i d | .inl i, .inr s => -P.I1S i s | _, _ => 0
/-- Uncoupled arc-flow matrix `H₁` stacking `I₁ᶠ`, `R_kvl`, and `-R_kvl`. -/
def scenH1 : Matrix (NonLeaderBus isLeaderNode ⊕ ιL ⊕ ιL) ιA ℝ := fun r a ↦ match r with
  | .inl i => P.I1f i a | .inr (.inl l) => P.R_kvl l a | .inr (.inr l) => -P.R_kvl l a
/-- Single-scenario embedding of an RGUP network at realization `ξ` into `BilevelSPEProblem` by
splitting unrestricted KVL multipliers into `α = α⁺ - α⁻`. -/
def RGUPNetwork.scenarioProblem
    (ξ : EuclideanSpace ℝ (LeaderBus isLeaderNode)) :
    BilevelSPEProblem (LeaderBus isLeaderNode ⊕ LeaderBus isLeaderNode)
      (LeaderBus isLeaderNode) (NonLeaderBus isLeaderNode ⊕ ιL ⊕ ιL) (ιD ⊕ ιS) ιA where
  closedLeaderSet := {p | (∀ i, p.1 (Sum.inr i) ≤ P.qbar i * p.1 (Sum.inl i)) ∧
    (∀ i, p.2 i = ξ i * p.1 (Sum.inr i))}
  isClosed_closedLeaderSet := (closed_convex_rgupLeader P.qbar id ξ).1
  convex_closedLeaderSet := (closed_convex_rgupLeader P.qbar id ξ).2
  intZ := Sum.inl '' Set.univ; intX := ∅; cz := packSum P.cz P.cq; cx := 0
  zbar := packSum (WithLp.toLp 2 (fun _ ↦ 1)) P.qbar; xbar := P.qbar
  G0 := scenG0 P; G1 := scenG1 P; H0 := P.I0f; H1 := scenH1 P; h0 := 0; h1 := 0
  ybar := scenYbar P; wbar := scenWbar P; phi := P.scenPhi
/-- Abbreviation for `P.scenarioProblem ξ`, viewing a single-scenario RGUP instance as a
`BilevelSPEProblem`. -/
abbrev RGUPNetwork.toBilevelSPEProblem
    (ξ : EuclideanSpace ℝ (LeaderBus isLeaderNode)) := P.scenarioProblem ξ
end ScenEmbed

section ScenBridgeLemmas
variable [DecidableEq ιN] (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode)
private theorem matVec_scenG0_add_I0f [Fintype ιA] [Fintype ιD] [Fintype ιS]
    (D : EuclideanSpace ℝ ιD) (S : EuclideanSpace ℝ ιS) (f : EuclideanSpace ℝ ιA) :
    matVec (scenG0 P) (packSum D S) + matVec P.I0f f = matVec P.I0f f + matVec P.I0D D := by
  ext i; simp [matVec_apply, Matrix.mulVec, dotProduct, scenG0, Fintype.sum_sum_type]; ring
private theorem matVec_scenG1_add_scenH1 [Fintype ιA] [Fintype ιD] [Fintype ιS]
    (D : EuclideanSpace ℝ ιD) (S : EuclideanSpace ℝ ιS) (f : EuclideanSpace ℝ ιA) :
    matVec (scenG1 P) (packSum D S) + matVec (scenH1 P) f = packSum (matVec P.I1f f +
      matVec P.I1D D - matVec P.I1S S) (packSum (matVec P.R_kvl f) (-matVec P.R_kvl f)) := by
  ext r; rcases r with _ | (_ | _) <;>
    simp [matVec_apply, Matrix.mulVec, dotProduct, scenG1, scenH1, Fintype.sum_sum_type]; ring
private theorem matVec_scenG0T [Fintype ιN] [DecidablePred isLeaderNode]
    (lam0 : EuclideanSpace ℝ (LeaderBus isLeaderNode)) :
    matVec (scenG0 P)ᵀ lam0 = packSum (matVec P.I0Dᵀ lam0) 0 := by
  ext x; rcases x with _ | _ <;> simp [matVec_apply, Matrix.mulVec, dotProduct, scenG0]
private theorem matVec_scenG1T [Fintype ιN] [DecidablePred isLeaderNode] [Fintype ιL]
    (lam1 : EuclideanSpace ℝ (NonLeaderBus isLeaderNode)) (aPos aNeg : EuclideanSpace ℝ ιL) :
    matVec (scenG1 P)ᵀ (packSum lam1 (packSum aPos aNeg)) =
      packSum (matVec P.I1Dᵀ lam1) (-matVec P.I1Sᵀ lam1) := by
  ext x; rcases x with _ | _ <;>
    simp [matVec_apply, Matrix.mulVec, dotProduct, scenG1, Fintype.sum_sum_type]
private theorem matVec_scenH1T [Fintype ιN] [DecidablePred isLeaderNode] [Fintype ιL]
    (lam1 : EuclideanSpace ℝ (NonLeaderBus isLeaderNode)) (aPos aNeg : EuclideanSpace ℝ ιL) :
    matVec (scenH1 P)ᵀ (packSum lam1 (packSum aPos aNeg)) =
      matVec P.I1fᵀ lam1 + matVec P.R_kvlᵀ (aPos - aNeg) := by
  ext a; simp only [PiLp.add_apply, matVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    scenH1, Fintype.sum_sum_type, packSum_inl, packSum_inr, neg_mul, Finset.sum_neg_distrib,
    PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
end ScenBridgeLemmas

private theorem scen_followerSet_iff [DecidableEq ιN]
    [Fintype ιA] [Fintype ιD] [Fintype ιS] (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode)
    (q ξ : EuclideanSpace ℝ (LeaderBus isLeaderNode)) (f : EuclideanSpace ℝ ιA)
    (D : EuclideanSpace ℝ ιD) (S : EuclideanSpace ℝ ιS) :
    (packSum D S, f) ∈ (P.scenarioProblem ξ).followerSet (diagMul ξ q) ↔
      (f, D, S) ∈ P.followerSet q ξ := by
  rw [(P.scenarioProblem ξ).mem_followerSet_iff, P.mem_followerSet_iff]
  dsimp only [RGUPNetwork.scenarioProblem]; rw [matVec_scenG0_add_I0f, matVec_scenG1_add_scenH1]
  refine ⟨fun ⟨h0, h1, hy, hw⟩ ↦ ⟨h0, by ext i; simpa using congrArg (· (Sum.inl i)) h1,
    by ext l; simpa using congrArg (· (Sum.inr (Sum.inl l))) h1,
    fun a ↦ ⟨(hw a).1, WithTop.coe_le_coe.mp (hw a).2⟩, fun d ↦ (hy (Sum.inl d)).1,
    fun s ↦ ⟨(hy (Sum.inr s)).1, WithTop.coe_le_coe.mp (hy (Sum.inr s)).2⟩⟩,
    fun ⟨h0, h1, hk, hf, hD, hS⟩ ↦ ?_⟩
  refine ⟨h0, ?_, fun x ↦ match x with
    | .inl d => ⟨hD d, le_top⟩
    | .inr s => ⟨(hS s).1, by simpa [scenYbar] using WithTop.coe_le_coe.mpr (hS s).2⟩,
    fun a ↦ ⟨(hf a).1, by simpa [scenWbar] using WithTop.coe_le_coe.mpr (hf a).2⟩⟩
  ext r; rcases r with i | (l | l)
  · simpa using congrArg (· i) h1
  · simpa using congrArg (· l) hk
  · simpa using neg_eq_zero.mpr (congrArg (· l) hk)
private theorem isFiniteBoundMultiplier_scenYbar_iff (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode)
    {thD : EuclideanSpace ℝ ιD} {thS : EuclideanSpace ℝ ιS} :
    IsFiniteBoundMultiplier (scenYbar P) (packSum thD thS) ↔ thD = 0 ∧ ∀ s, 0 ≤ thS s := by
  rw [isFiniteBoundMultiplier_iff]
  exact ⟨fun ⟨hnn, htop⟩ ↦ ⟨by ext d; exact htop (Sum.inl d) rfl, fun s ↦ hnn (Sum.inr s)⟩,
    fun ⟨h0, hnn⟩ ↦ ⟨fun x ↦ match x with | .inl _ => h0 ▸ le_rfl | .inr s => hnn s,
      fun x hx ↦ match x with | .inl d => by simp [h0] | .inr _ => absurd hx (by simp [scenYbar])⟩⟩
private theorem sum_scenYbar_sub [Fintype ιD] [Fintype ιS]
    (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode) (D : EuclideanSpace ℝ ιD)
    (S thS : EuclideanSpace ℝ ιS) : ∑ x, (untopZero (scenYbar P x) - packSum D S x) *
      packSum (0 : EuclideanSpace ℝ ιD) thS x = ⟪P.Sbar - S, thS⟫_ℝ := by
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun _ _ ↦ by simp), zero_add, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [scenYbar, RCLike.inner_apply, mul_comm]
private theorem sum_scenWbar_sub [Fintype ιA] (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode)
    (f thf : EuclideanSpace ℝ ιA) :
    ∑ a, (untopZero (scenWbar P a) - f a) * thf a = ⟪P.fbar - f, thf⟫_ℝ := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [scenWbar, mul_comm]
private theorem comp_packSum_iff [Fintype ιA] [Fintype ιD] [Fintype ιS]
    (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode) {f muf thf : EuclideanSpace ℝ ιA}
    {D muD : EuclideanSpace ℝ ιD} {S muS thS : EuclideanSpace ℝ ιS} (hD : ∀ d, 0 ≤ D d)
    (hS : ∀ s, 0 ≤ S s ∧ S s ≤ P.Sbar s) (hmuD : ∀ d, 0 ≤ muD d) (hmuS : ∀ s, 0 ≤ muS s) :
    (⟪packSum D S, packSum muD muS⟫_ℝ = 0 ∧ (∑ x, (untopZero (scenYbar P x) - packSum D S x) *
        packSum (0 : EuclideanSpace ℝ ιD) thS x) = 0 ∧ ⟪f, muf⟫_ℝ = 0 ∧
      (∑ a, (untopZero (scenWbar P a) - f a) * thf a) = 0) ↔
    (⟪f, muf⟫_ℝ = 0 ∧ ⟪D, muD⟫_ℝ = 0 ∧ ⟪S, muS⟫_ℝ = 0 ∧
      ⟪P.fbar - f, thf⟫_ℝ = 0 ∧ ⟪P.Sbar - S, thS⟫_ℝ = 0) := by
  have hDnn : 0 ≤ ⟪D, muD⟫_ℝ := Finset.sum_nonneg fun d _ ↦ mul_nonneg (hmuD d) (hD d)
  have hSnn : 0 ≤ ⟪S, muS⟫_ℝ := Finset.sum_nonneg fun s _ ↦ mul_nonneg (hmuS s) (hS s).1
  rw [inner_packSum, sum_scenYbar_sub, sum_scenWbar_sub]
  exact ⟨fun ⟨_, h1, h2, h3⟩ ↦ ⟨h2, by linarith, by linarith, h3, h1⟩,
    fun ⟨h2, _, _, h3, h1⟩ ↦ ⟨by linarith, h1, h2, h3⟩⟩

section BridgeThms
variable [Fintype ιN] [DecidablePred isLeaderNode] [DecidableEq ιN] [Fintype ιA] [Fintype ιD]
  [Fintype ιS] [Fintype ιL] (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode)
  {q ξ : EuclideanSpace ℝ (LeaderBus isLeaderNode)} {f : EuclideanSpace ℝ ιA}
  {D : EuclideanSpace ℝ ιD} {S : EuclideanSpace ℝ ιS}
private theorem scenRelKKT_of_toBilevel {lam0 : EuclideanSpace ℝ (LeaderBus isLeaderNode)}
    {muf thf : EuclideanSpace ℝ ιA} {muD : EuclideanSpace ℝ ιD} {muS thS : EuclideanSpace ℝ ιS}
    {lam1 : EuclideanSpace ℝ (NonLeaderBus isLeaderNode)} {aPos aNeg : EuclideanSpace ℝ ιL}
    (hkkt : (P.scenarioProblem ξ).IsFollowerRelaxedKKT (diagMul ξ q) (packSum D S) f lam0
      (packSum lam1 (packSum aPos aNeg)) (packSum muD muS) (packSum 0 thS) muf thf) :
    P.IsRgupScenarioRelaxedKKT q ξ f D S lam0 lam1 (aPos - aNeg) muf muD muS thf thS := by
  rcases (P.scenarioProblem ξ).isFollowerRelaxedKKT_iff.mp hkkt with
    ⟨hmem, hmuY, hmuf, hthY, hthf, hstY, hstW⟩
  dsimp only [RGUPNetwork.scenarioProblem] at hthY hthf hstY hstW
  rw [P.scenPhi_packSum, matVec_scenG0T, matVec_scenG1T] at hstY
  rw [matVec_scenH1T, ← add_assoc] at hstW
  exact ⟨(scen_followerSet_iff P q ξ f D S).mp hmem, hmuf, fun d ↦ hmuY (Sum.inl d),
    fun s ↦ hmuY (Sum.inr s), (isFiniteBoundMultiplier_iff.mp hthf).1,
    ((isFiniteBoundMultiplier_scenYbar_iff P).mp hthY).2, hstW,
    by ext d; simpa using congrArg (· (Sum.inl d)) hstY,
    by ext s; simpa [sub_eq_add_neg, add_assoc] using congrArg (· (Sum.inr s)) hstY⟩

/-- Equivalence between unrestricted-`α` RGUP follower KKT conditions and `IsFollowerKKT` for
`P.scenarioProblem ξ` via `α = aPos - aNeg`. -/
theorem RGUPNetwork.isRgupScenarioKKT_iff_toBilevel {lam0 : EuclideanSpace ℝ (LeaderBus
    isLeaderNode)} {muf thf : EuclideanSpace ℝ ιA} {muD : EuclideanSpace ℝ ιD}
    {muS thS : EuclideanSpace ℝ ιS} {lam1 : EuclideanSpace ℝ (NonLeaderBus isLeaderNode)}
    {alpha : EuclideanSpace ℝ ιL} :
    P.IsRgupScenarioKKT q ξ f D S lam0 lam1 alpha muf muD muS thf thS ↔
      ∃ aPos aNeg : EuclideanSpace ℝ ιL, (∀ l, 0 ≤ aPos l) ∧ (∀ l, 0 ≤ aNeg l) ∧
        aPos - aNeg = alpha ∧ (P.scenarioProblem ξ).IsFollowerKKT (diagMul ξ q) (packSum D S) f
          lam0 (packSum lam1 (packSum aPos aNeg)) (packSum muD muS) (packSum 0 thS) muf thf := by
  constructor
  · rintro ⟨⟨hmem, hmuf, hmuD, hmuS, hthf, hthS, hstf, hstD, hstS⟩, hcomp⟩
    let aPos : EuclideanSpace ℝ ιL := WithLp.toLp 2 (fun l ↦ max (alpha l) 0)
    let aNeg : EuclideanSpace ℝ ιL := WithLp.toLp 2 (fun l ↦ max (-alpha l) 0)
    have hsp : aPos - aNeg = alpha := by ext l; exact max_zero_sub_max_neg_zero_eq_self _
    refine ⟨aPos, aNeg, fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, hsp,
      (P.scenarioProblem ξ).isFollowerKKT_iff.mpr
        ⟨(P.scenarioProblem ξ).isFollowerRelaxedKKT_iff.mpr ⟨(scen_followerSet_iff P q ξ f D S).mpr
          hmem, fun x ↦ by rcases x with d | s <;> [exact hmuD d; exact hmuS s], hmuf,
          (isFiniteBoundMultiplier_scenYbar_iff P).mpr ⟨rfl, hthS⟩, isFiniteBoundMultiplier_iff.mpr
          ⟨hthf, fun _ ha ↦ by simp [RGUPNetwork.scenarioProblem, scenWbar] at ha⟩, ?_, ?_⟩,
        (comp_packSum_iff P hmem.2.2.2.2.1 hmem.2.2.2.2.2 hmuD hmuS).mpr hcomp⟩⟩
    · dsimp only [RGUPNetwork.scenarioProblem]
      rw [P.scenPhi_packSum, matVec_scenG0T, matVec_scenG1T]
      ext x; rcases x with d | s
      · simpa using congrArg (· d) hstD
      · simpa [sub_eq_add_neg, add_assoc] using congrArg (· s) hstS
    · dsimp only [RGUPNetwork.scenarioProblem]; rw [matVec_scenH1T, hsp, ← add_assoc]; exact hstf
  · rintro ⟨aPos, aNeg, _, _, rfl, hkkt⟩
    rcases (P.scenarioProblem ξ).isFollowerKKT_iff.mp hkkt with ⟨hrel', hc⟩
    have hrel := scenRelKKT_of_toBilevel P hrel'
    exact ⟨hrel, (comp_packSum_iff P hrel.1.2.2.2.2.1 hrel.1.2.2.2.2.2 hrel.2.2.1
      hrel.2.2.2.1).mp hc⟩

/-- Given `IsRgupUncertainty ξ`, exact equivalence between unrestricted-`α` single-scenario RGUP
single-level feasibility and `IsSingleLevelFeasible` of `P.toBilevelSPEProblem ξ`. -/
theorem RGUPNetwork.isRgupSingleLevelFeasible_iff_toBilevel {z lam0 : EuclideanSpace ℝ (LeaderBus
    isLeaderNode)} (hξ : IsRgupUncertainty ξ) {muf thf : EuclideanSpace ℝ ιA}
    {muD : EuclideanSpace ℝ ιD} {muS thS : EuclideanSpace ℝ ιS}
    {lam1 : EuclideanSpace ℝ (NonLeaderBus isLeaderNode)} {alpha : EuclideanSpace ℝ ιL} :
    (P.IsRgupLeaderFeasible z q ∧ (∀ i, 0 ≤ lam0 i) ∧ (∀ j, 0 ≤ lam1 j) ∧
      P.IsRgupScenarioKKT q ξ f D S lam0 lam1 alpha muf muD muS thf thS) ↔
      ∃ aPos aNeg : EuclideanSpace ℝ ιL, aPos - aNeg = alpha ∧
        (P.toBilevelSPEProblem ξ).IsSingleLevelFeasible (packSum z q) (diagMul ξ q) (packSum D S)
          f lam0 (packSum lam1 (packSum aPos aNeg)) (packSum muD muS) (packSum 0 thS) muf thf := by
  have hlead : P.IsRgupLeaderFeasible z q ↔
      (P.scenarioProblem ξ).IsLeaderFeasible (packSum z q) (diagMul ξ q) := by
    rw [(P.scenarioProblem ξ).isLeaderFeasible_iff,
      (P.scenarioProblem ξ).isLeaderRelaxedFeasible_iff]
    refine ⟨fun ⟨⟨hz, hq⟩, hzint⟩ ↦ ⟨⟨⟨fun i ↦ (hq i).2, fun _ ↦ rfl⟩, fun x ↦ by
        rcases x with i | i <;> [exact hz i; exact ⟨(hq i).1, (hq i).2.trans
          (mul_le_of_le_one_right (P.qbar_nonneg i) (hz i).2)⟩],
        fun i ↦ ⟨mul_nonneg (hξ i).1 (hq i).1, (mul_le_of_le_one_left (hq i).1 (hξ i).2).trans
          ((hq i).2.trans (mul_le_of_le_one_right (P.qbar_nonneg i) (hz i).2))⟩⟩,
        isMixedIntSet_iff.mpr fun _ ⟨i, _, hi⟩ ↦ hi ▸ isMixedIntSet_iff.mp hzint i ⟨⟩,
        isMixedIntSet_iff.mpr fun _ hj ↦ False.elim hj⟩,
      fun ⟨⟨⟨hqz, _⟩, hzbox, _⟩, hzint, _⟩ ↦ ⟨⟨fun i ↦ hzbox (Sum.inl i), fun i ↦
        ⟨(hzbox (Sum.inr i)).1, hqz i⟩⟩, isMixedIntSet_iff.mpr fun i _ ↦
        isMixedIntSet_iff.mp hzint (Sum.inl i) ⟨i, ⟨⟩, rfl⟩⟩⟩
  refine ⟨fun ⟨hl, hl0, hl1, hkkt⟩ ↦ ?_, fun ⟨aPos, aNeg, hsp, hsgl⟩ ↦ ?_⟩
  · obtain ⟨aPos, aNeg, haP, haN, hsp, hkkt'⟩ := P.isRgupScenarioKKT_iff_toBilevel.mp hkkt
    exact ⟨aPos, aNeg, hsp, (P.toBilevelSPEProblem ξ).isSingleLevelFeasible_iff.mpr
      ⟨hlead.mp hl, hl0, (fun r ↦ match r with
        | .inl j => hl1 j | .inr (.inl l) => haP l | .inr (.inr l) => haN l), hkkt'⟩⟩
  · rcases (P.toBilevelSPEProblem ξ).isSingleLevelFeasible_iff.mp hsgl with ⟨hl, hl0, hl1, hkkt'⟩
    exact ⟨hlead.mpr hl, hl0, fun j ↦ hl1 (Sum.inl j), P.isRgupScenarioKKT_iff_toBilevel.mpr
      ⟨aPos, aNeg, fun l ↦ hl1 (.inr (.inl l)), fun l ↦ hl1 (.inr (.inr l)), hsp, hkkt'⟩⟩

/-- Under `HasSymmetricJacobian P.scenPhi` and `IsStrictlyMonotonePhi P.scenPhi`, polyhedral
KKT necessity and sufficiency for a DC OPF variational inequality solution with unrestricted KVL
multipliers `alpha`. -/
theorem RGUPNetwork.isRgupScenarioVISol_iff_exists_isRgupScenarioKKT
    (hsymm : HasSymmetricJacobian P.scenPhi) (hstrict : IsStrictlyMonotonePhi P.scenPhi) :
    P.IsRgupScenarioVISol q ξ f D S ↔ ∃ lam0 lam1 alpha muf muD muS thf thS,
      P.IsRgupScenarioKKT q ξ f D S lam0 lam1 alpha muf muD muS thf thS := by
  have hdot (D' S') : ⟪(P.scenarioProblem ξ).phi (packSum D S),
      packSum D' S' - packSum D S⟫_ℝ = -⟪P.beta D, D' - D⟫_ℝ + ⟪P.gamma S, S' - S⟫_ℝ := by
    dsimp only [RGUPNetwork.scenarioProblem]
    rw [show packSum D' S' - packSum D S = packSum (D' - D) (S' - S) from by
      ext x; rcases x with _ | _ <;> simp, P.scenPhi_packSum, inner_packSum, inner_neg_left]
  have hvi : P.IsRgupScenarioVISol q ξ f D S ↔
      (P.scenarioProblem ξ).IsFollowerVISol (diagMul ξ q) (packSum D S) f := by
    rw [RGUPNetwork.IsRgupScenarioVISol, (P.scenarioProblem ξ).isFollowerVISol_iff,
      scen_followerSet_iff]
    refine and_congr_right fun _ ↦ ⟨fun h y' hy' ↦ ?_, fun h D' S' ⟨⟨f', _, _⟩, hf', hds⟩ ↦ ?_⟩
    · obtain ⟨f', hf'⟩ := (P.scenarioProblem ξ).mem_followerProjY_iff.mp hy'
      simpa [← hdot (fstSum y') (sndSum y'), packSum_fstSum_sndSum] using h (fstSum y') (sndSum y')
        ⟨(f', fstSum y', sndSum y'), (scen_followerSet_iff P q ξ _ _ _).mp
          (by rwa [packSum_fstSum_sndSum]), rfl⟩
    · cases hds; rw [← hdot D' S']; exact h (packSum D' S')
        ((P.scenarioProblem ξ).mem_followerProjY_iff.mpr ⟨f',
          (scen_followerSet_iff P q ξ f' D' S').mpr hf'⟩)
  rw [hvi, (P.scenarioProblem ξ).isFollowerVISol_iff_exists_isFollowerKKT hsymm hstrict]
  refine ⟨?_, fun ⟨lam0, lam1, _, muf, muD, muS, thf, thS, hkkt⟩ ↦ ?_⟩
  · rintro ⟨pi0, pi1, muY, thY, muf, thf, hkkt⟩
    rcases (P.scenarioProblem ξ).isFollowerKKT_iff.mp hkkt with ⟨hrel, hc1, hc2, hc3, hc4⟩
    have hthY := ((P.scenarioProblem ξ).isFollowerRelaxedKKT_iff.mp hrel).2.2.2.1
    rw [← packSum_fstSum_sndSum thY] at hthY
    have hpack : packSum (0 : EuclideanSpace ℝ ιD) (sndSum thY) = thY := by
      ext x; rcases x with d | _ <;>
        [exact (congrArg (· d) ((isFiniteBoundMultiplier_scenYbar_iff P).mp hthY).1).symm; rfl]
    have hrel'' := scenRelKKT_of_toBilevel P (show (P.scenarioProblem ξ).IsFollowerRelaxedKKT
        (diagMul ξ q) (packSum D S) f pi0 (packSum (fstSum pi1) (packSum (fstSum (sndSum pi1))
          (sndSum (sndSum pi1)))) (packSum (fstSum muY) (sndSum muY)) (packSum 0 (sndSum thY))
        muf thf by rwa [packSum_fstSum_sndSum (sndSum pi1), packSum_fstSum_sndSum pi1,
          packSum_fstSum_sndSum muY, hpack])
    exact ⟨pi0, fstSum pi1, fstSum (sndSum pi1) - sndSum (sndSum pi1), muf, fstSum muY,
      sndSum muY, thf, sndSum thY, hrel'', (comp_packSum_iff P hrel''.1.2.2.2.2.1
      hrel''.1.2.2.2.2.2 hrel''.2.2.1 hrel''.2.2.2.1).mp
        ⟨by rwa [packSum_fstSum_sndSum], by rwa [hpack], hc3, hc4⟩⟩
  · obtain ⟨aPos, aNeg, _, _, _, hkkt'⟩ := P.isRgupScenarioKKT_iff_toBilevel.mp hkkt
    exact ⟨lam0, packSum lam1 (packSum aPos aNeg), packSum muD muS, packSum 0 thS, muf, thf, hkkt'⟩
end BridgeThms

/-- `K`-sample average approximation embedding of an RGUP network into `BilevelSPEProblem` using
block-diagonal scenario constraints. -/
def RGUPNetwork.saaProblem [DecidableEq ιN]
    (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode) {K : ℕ}
    (ξ : Fin K → EuclideanSpace ℝ (LeaderBus isLeaderNode)) :
    BilevelSPEProblem (LeaderBus isLeaderNode ⊕ LeaderBus isLeaderNode)
      (Fin K × LeaderBus isLeaderNode) (Fin K × (NonLeaderBus isLeaderNode ⊕ ιL ⊕ ιL))
      (Fin K × (ιD ⊕ ιS)) (Fin K × ιA) where
  closedLeaderSet := {p | (∀ i, p.1 (Sum.inr i) ≤ P.qbar i * p.1 (Sum.inl i)) ∧
    (∀ k : Fin K × _, p.2 k = ξ k.1 k.2 * p.1 (Sum.inr k.2))}
  isClosed_closedLeaderSet := (closed_convex_rgupLeader P.qbar Prod.snd fun p ↦ ξ p.1 p.2).1
  convex_closedLeaderSet := (closed_convex_rgupLeader P.qbar Prod.snd fun p ↦ ξ p.1 p.2).2
  intZ := Sum.inl '' Set.univ; intX := ∅; cz := packSum P.cz P.cq; cx := 0
  zbar := packSum (WithLp.toLp 2 (fun _ ↦ 1)) P.qbar; xbar := WithLp.toLp 2 (fun p ↦ P.qbar p.2)
  G0 := blockDiagMatrix (scenG0 P); G1 := blockDiagMatrix (scenG1 P)
  H0 := blockDiagMatrix P.I0f; H1 := blockDiagMatrix (scenH1 P); h0 := 0; h1 := 0
  ybar := fun p ↦ scenYbar P p.2; wbar := fun p ↦ scenWbar P p.2
  phi := fun y ↦ packProd fun k ↦ (K : ℝ)⁻¹ • P.scenPhi (sliceProd y k)

private theorem saa_isFollowerRelaxedKKT [Fintype ιN] [DecidablePred isLeaderNode]
    [DecidableEq ιN] [Fintype ιA] [Fintype ιD] [Fintype ιS] [Fintype ιL]
    (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode) {K : ℕ}
    (ξ : Fin K → EuclideanSpace ℝ (LeaderBus isLeaderNode)) (q : EuclideanSpace ℝ (LeaderBus
    isLeaderNode)) (f muf thf : Fin K → EuclideanSpace ℝ ιA) (D muD : Fin K → EuclideanSpace ℝ ιD)
    (S muS thS : Fin K → EuclideanSpace ℝ ιS) (lam0 : Fin K → EuclideanSpace ℝ (LeaderBus
    isLeaderNode)) (lam1 : Fin K → EuclideanSpace ℝ (NonLeaderBus isLeaderNode)) (aPos aNeg :
    Fin K → EuclideanSpace ℝ ιL) (hk : ∀ k : Fin K, P.IsRgupScenarioRelaxedKKT q (ξ k) (f k)
      (D k) (S k) (lam0 k) (lam1 k) (aPos k - aNeg k) (muf k) (muD k) (muS k) (thf k) (thS k)) :
    (P.saaProblem ξ).IsFollowerRelaxedKKT (packProd fun k ↦ diagMul (ξ k) q)
      (packProd fun k ↦ packSum (D k) (S k)) (packProd f) (packProd fun k ↦ (K : ℝ)⁻¹ • lam0 k)
      (packProd fun k ↦ (K : ℝ)⁻¹ • packSum (lam1 k) (packSum (aPos k) (aNeg k)))
      (packProd fun k ↦ (K : ℝ)⁻¹ • packSum (muD k) (muS k)) (packProd fun k ↦ (K : ℝ)⁻¹ •
      packSum 0 (thS k)) (packProd fun k ↦ (K : ℝ)⁻¹ • muf k)
      (packProd fun k ↦ (K : ℝ)⁻¹ • thf k) := by
  have hK : (0 : ℝ) ≤ (K : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg K)
  refine (P.saaProblem ξ).isFollowerRelaxedKKT_iff.mpr ⟨(P.saaProblem ξ).mem_followerSet_iff.mpr
    ⟨?_, ?_, fun ⟨k, x⟩ ↦ by
      { rcases x with d | s
        · exact ⟨(hk k).1.2.2.2.2.1 d, le_top⟩
        · exact ⟨((hk k).1.2.2.2.2.2 s).1, WithTop.coe_le_coe.mpr ((hk k).1.2.2.2.2.2 s).2⟩ },
    fun ⟨k, a⟩ ↦ ⟨((hk k).1.2.2.2.1 a).1, WithTop.coe_le_coe.mpr ((hk k).1.2.2.2.1 a).2⟩⟩,
    fun ⟨k, x⟩ ↦ by
      { rcases x with d | s
        · exact mul_nonneg hK ((hk k).2.2.1 d)
        · exact mul_nonneg hK ((hk k).2.2.2.1 s) },
    fun ⟨k, a⟩ ↦ mul_nonneg hK ((hk k).2.1 a),
    isFiniteBoundMultiplier_iff.mpr ⟨fun ⟨k, x⟩ ↦ by
      { rcases x with _ | s
        · simp
        · exact mul_nonneg hK ((hk k).2.2.2.2.2.1 s) },
      fun ⟨_, x⟩ ht ↦ by
        { rcases x with _ | _
          · simp
          · simp [RGUPNetwork.saaProblem, scenYbar] at ht }⟩,
    isFiniteBoundMultiplier_iff.mpr ⟨fun ⟨k, a⟩ ↦ mul_nonneg hK ((hk k).2.2.2.2.1 a),
      fun ⟨_, _⟩ ht ↦ by simp [RGUPNetwork.saaProblem, scenWbar] at ht⟩, ?_, ?_⟩
  · ext ⟨k, i⟩; dsimp only [RGUPNetwork.saaProblem]
    rw [PiLp.sub_apply, PiLp.add_apply, matVec_blockDiagMatrix_packProd,
      matVec_blockDiagMatrix_packProd, packProd_apply, packProd_apply, packProd_apply]
    have h0 := congrArg (· i) (matVec_scenG0_add_I0f P (D k) (S k) (f k))
    simp only [PiLp.add_apply] at h0; rw [h0]; simpa using congrArg (· i) (hk k).1.1
  · ext ⟨k, r⟩; dsimp only [RGUPNetwork.saaProblem]
    rw [PiLp.add_apply, matVec_blockDiagMatrix_packProd, matVec_blockDiagMatrix_packProd,
      packProd_apply, packProd_apply]
    have h1 := congrArg (· r) (matVec_scenG1_add_scenH1 P (D k) (S k) (f k))
    simp only [PiLp.add_apply] at h1; rw [h1]
    rcases r with i | (l | l) <;> [simpa using congrArg (· i) (hk k).1.2.1;
      simpa using congrArg (· l) (hk k).1.2.2.1;
      simpa using neg_eq_zero.mpr (congrArg (· l) (hk k).1.2.2.1)]
  · ext ⟨k, x⟩; dsimp only [RGUPNetwork.saaProblem]
    simp only [blockDiagMatrix_transpose, matVec_blockDiagMatrix_packProd, matVec_smul,
      sliceProd_packProd, P.scenPhi_packSum, matVec_scenG0T, matVec_scenG1T, PiLp.sub_apply,
      PiLp.add_apply, packProd_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    rcases x with d | s
    · have hd := congrArg (· d) (hk k).2.2.2.2.2.2.2.1
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply] at hd
      simp only [packSum_inl, PiLp.neg_apply, PiLp.zero_apply]; linear_combination (K : ℝ)⁻¹ * hd
    · have hs := congrArg (· s) (hk k).2.2.2.2.2.2.2.2
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply] at hs
      simp only [packSum_inr, PiLp.neg_apply, PiLp.zero_apply]; linear_combination (K : ℝ)⁻¹ * hs
  · ext ⟨k, a⟩; dsimp only [RGUPNetwork.saaProblem]
    simp only [blockDiagMatrix_transpose, matVec_blockDiagMatrix_packProd, matVec_smul,
      matVec_scenH1T, PiLp.sub_apply, PiLp.add_apply, packProd_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply]
    have ha := congrArg (· a) (hk k).2.2.2.2.2.2.1
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply] at ha
    linear_combination (K : ℝ)⁻¹ * ha
end BilevelBridges

/-! ### 4. Two-Stage Stochastic Program and `K`-Sample SAA -/
section StochasticAndSAA
variable {ιN ιA ιD ιS ιL : Type*} {isLeaderNode : ιN → Prop}
section TwoStage
variable [Fintype ιN] [DecidablePred isLeaderNode] [DecidableEq ιN] [Fintype ιA] [Fintype ιD]
  [Fintype ιS] [Fintype ιL] (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode)
/-- Optimal second-stage leader revenue `sup ⟪lam0, diagMul ξ q⟫` over nonnegative follower KKT
solutions at `(q, ξ)`. -/
def RGUPNetwork.rgupScenarioMaxRevenue (q ξ : EuclideanSpace ℝ (LeaderBus isLeaderNode)) : ℝ :=
  sSup {r : ℝ | ∃ f D S lam0 lam1 alpha muf muD muS thf thS,
    P.IsRgupScenarioKKT q ξ f D S lam0 lam1 alpha muf muD muS thf thS ∧
      (∀ i, 0 ≤ lam0 i) ∧ (∀ j, 0 ≤ lam1 j) ∧ r = ⟪lam0, diagMul ξ q⟫_ℝ}
/-- Two-stage stochastic RGUP objective `-⟪cz, z⟫ - ⟪cq, q⟫ + ∫ rgupScenarioMaxRevenue q ξ ∂μ`
with respect to uncertainty measure `μ`. -/
def RGUPNetwork.rgupTwoStageObj (μ : MeasureTheory.Measure (EuclideanSpace ℝ (LeaderBus
    isLeaderNode))) (z q : EuclideanSpace ℝ (LeaderBus isLeaderNode)) : ℝ :=
  -⟪P.cz, z⟫_ℝ - ⟪P.cq, q⟫_ℝ + ∫ ξ, P.rgupScenarioMaxRevenue q ξ ∂μ
/-- For `NeZero K` samples `ξ`, evaluating `rgupTwoStageObj` at the empirical uniform Dirac measure
agrees with `ProbabilityTheory.saaIndexedObjective` and `Optimization.recourseObjective` with
uniform weights. -/
theorem RGUPNetwork.rgupTwoStageObj_empirical_eq {K : ℕ} [NeZero K]
    (ξ : Fin K → EuclideanSpace ℝ (LeaderBus isLeaderNode))
    (z q : EuclideanSpace ℝ (LeaderBus isLeaderNode)) :
    let μEmp : MeasureTheory.Measure (EuclideanSpace ℝ (LeaderBus isLeaderNode)) :=
      MeasureTheory.Measure.sum fun k : Fin K ↦
        ((K : ℝ≥0∞)⁻¹) • MeasureTheory.Measure.dirac (ξ k)
    P.rgupTwoStageObj μEmp z q = -⟪P.cz, z⟫_ℝ - ⟪P.cq, q⟫_ℝ +
      ProbabilityTheory.saaIndexedObjective (fun q' s ↦ P.rgupScenarioMaxRevenue q' s) ξ q ∧
    P.rgupTwoStageObj μEmp z q = -⟪P.cz, z⟫_ℝ - ⟪P.cq, q⟫_ℝ + Optimization.recourseObjective
      (Optimization.uniformWeights (Fin K))
      (fun k q' ↦ P.rgupScenarioMaxRevenue q' (ξ k)) q := by
  intro μEmp; rw [RGUPNetwork.rgupTwoStageObj, MeasureTheory.integral_sum_dirac
    (fun _ ↦ ENNReal.inv_ne_top.mpr (by exact_mod_cast (NeZero.pos K).ne'))]
  simp [tsum_fintype, Finset.mul_sum, ProbabilityTheory.saaIndexedObjective_apply,
    Optimization.recourseObjective_apply, Optimization.uniformWeights_apply]
end TwoStage

section SAAObj
variable [Fintype ιN] [DecidablePred isLeaderNode] (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode)
  {K : ℕ} (z q : EuclideanSpace ℝ (LeaderBus isLeaderNode))
/-- Sample average approximation KKT-based single-level objective averaging
`⟪lam0 k, diagMul (ξ k) q⟫` minus first-stage costs. -/
def RGUPNetwork.rgupSaaKKTObj (ξ : Fin K → EuclideanSpace ℝ (LeaderBus isLeaderNode))
    (lam0 : Fin K → EuclideanSpace ℝ (LeaderBus isLeaderNode)) : ℝ :=
  Optimization.recourseObjective (Optimization.uniformWeights (Fin K))
    (fun k q' ↦ ⟪lam0 k, diagMul (ξ k) q'⟫_ℝ) q - ⟪P.cz, z⟫_ℝ - ⟪P.cq, q⟫_ℝ
/-- Explicit finite-sum expansion of `rgupSaaKKTObj`. -/
theorem RGUPNetwork.rgupSaaKKTObj_eq_sum (ξ : Fin K → EuclideanSpace ℝ (LeaderBus isLeaderNode))
    (lam0 : Fin K → EuclideanSpace ℝ (LeaderBus isLeaderNode)) : P.rgupSaaKKTObj z q ξ lam0 =
      (K : ℝ)⁻¹ * (∑ k : Fin K, ⟪lam0 k, diagMul (ξ k) q⟫_ℝ) - ⟪P.cz, z⟫_ℝ - ⟪P.cq, q⟫_ℝ := by
  simp only [RGUPNetwork.rgupSaaKKTObj, Optimization.recourseObjective_apply,
    Optimization.uniformWeights_apply, Fintype.card_fin]; rw [← Finset.mul_sum]
/-- Sample average approximation duality-based single-level objective using follower primal inner
products and capacity multiplier penalties. -/
def RGUPNetwork.rgupSaaDualObj [Fintype ιA] [Fintype ιD] [Fintype ιS]
    (D : Fin K → EuclideanSpace ℝ ιD) (S : Fin K → EuclideanSpace ℝ ιS)
    (thf : Fin K → EuclideanSpace ℝ ιA) (thS : Fin K → EuclideanSpace ℝ ιS) : ℝ :=
  Optimization.recourseObjective (Optimization.uniformWeights (Fin K))
    (fun k _ ↦ ⟪P.beta (D k), D k⟫_ℝ - ⟪P.gamma (S k), S k⟫_ℝ -
      ⟪P.fbar, thf k⟫_ℝ - ⟪P.Sbar, thS k⟫_ℝ) q - ⟪P.cz, z⟫_ℝ - ⟪P.cq, q⟫_ℝ
/-- Explicit finite-sum expansion of `rgupSaaDualObj`. -/
theorem RGUPNetwork.rgupSaaDualObj_eq_sum [Fintype ιA] [Fintype ιD] [Fintype ιS]
    (D : Fin K → EuclideanSpace ℝ ιD) (S : Fin K → EuclideanSpace ℝ ιS)
    (thf : Fin K → EuclideanSpace ℝ ιA) (thS : Fin K → EuclideanSpace ℝ ιS) :
    P.rgupSaaDualObj z q D S thf thS = (K : ℝ)⁻¹ * (∑ k : Fin K, (⟪P.beta (D k), D k⟫_ℝ -
      ⟪P.gamma (S k), S k⟫_ℝ - ⟪P.fbar, thf k⟫_ℝ - ⟪P.Sbar, thS k⟫_ℝ)) - ⟪P.cz, z⟫_ℝ -
      ⟪P.cq, q⟫_ℝ := by
  simp only [RGUPNetwork.rgupSaaDualObj, Optimization.recourseObjective_apply,
    Optimization.uniformWeights_apply, Fintype.card_fin]; rw [← Finset.mul_sum]
end SAAObj

section SAAThm
variable [Fintype ιN] [DecidablePred isLeaderNode] [DecidableEq ιN] [Fintype ιA] [Fintype ιD]
  [Fintype ιS] [Fintype ιL] (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode) {K : ℕ}
  (ξ : Fin K → EuclideanSpace ℝ (LeaderBus isLeaderNode))
/-- Joint single-level feasibility predicate for the `K`-sample SAA RGUP problem: leader
feasibility together with nonnegative prices and follower KKT conditions in every scenario. -/
def RGUPNetwork.IsRgupSaaSingleLevelFeasible (z q : EuclideanSpace ℝ (LeaderBus isLeaderNode))
    (f muf thf : Fin K → EuclideanSpace ℝ ιA) (D muD : Fin K → EuclideanSpace ℝ ιD)
    (S muS thS : Fin K → EuclideanSpace ℝ ιS) (lam0 : Fin K → EuclideanSpace ℝ (LeaderBus
    isLeaderNode)) (lam1 : Fin K → EuclideanSpace ℝ (NonLeaderBus isLeaderNode))
    (alpha : Fin K → EuclideanSpace ℝ ιL) : Prop :=
  P.IsRgupLeaderFeasible z q ∧ ∀ k : Fin K, (∀ i, 0 ≤ lam0 k i) ∧ (∀ j, 0 ≤ lam1 k j) ∧
    P.IsRgupScenarioKKT q (ξ k) (f k) (D k) (S k) (lam0 k) (lam1 k) (alpha k)
      (muf k) (muD k) (muS k) (thf k) (thS k)
/-- Continuous relaxation of `IsRgupSaaSingleLevelFeasible` using relaxed leader feasibility and
relaxed scenario KKT conditions without complementarity or integrality. -/
def RGUPNetwork.IsRgupSaaRelaxedFeasible (z q : EuclideanSpace ℝ (LeaderBus isLeaderNode))
    (f muf thf : Fin K → EuclideanSpace ℝ ιA) (D muD : Fin K → EuclideanSpace ℝ ιD)
    (S muS thS : Fin K → EuclideanSpace ℝ ιS) (lam0 : Fin K → EuclideanSpace ℝ (LeaderBus
    isLeaderNode)) (lam1 : Fin K → EuclideanSpace ℝ (NonLeaderBus isLeaderNode))
    (alpha : Fin K → EuclideanSpace ℝ ιL) : Prop :=
  P.IsRgupLeaderRelaxedFeasible z q ∧ ∀ k : Fin K, (∀ i, 0 ≤ lam0 k i) ∧ (∀ j, 0 ≤ lam1 k j) ∧
    P.IsRgupScenarioRelaxedKKT q (ξ k) (f k) (D k) (S k) (lam0 k) (lam1 k) (alpha k)
      (muf k) (muD k) (muS k) (thf k) (thS k)
/-- Extended-real optimal value of the `K`-sample SAA KKT-based single-level RGUP problem. -/
def RGUPNetwork.rgupSaaKKTOptVal : EReal :=
  sSup {r : EReal | ∃ z q f muf thf D muD S muS thS lam0 lam1 alpha,
    P.IsRgupSaaSingleLevelFeasible ξ z q f muf thf D muD S muS thS lam0 lam1 alpha ∧
      r = (P.rgupSaaKKTObj z q ξ lam0 : EReal)}
/-- Extended-real optimal value of the `K`-sample SAA duality-based single-level RGUP problem. -/
def RGUPNetwork.rgupSaaDualOptVal : EReal :=
  sSup {r : EReal | ∃ z q f muf thf D muD S muS thS lam0 lam1 alpha,
    P.IsRgupSaaSingleLevelFeasible ξ z q f muf thf D muD S muS thS lam0 lam1 alpha ∧
      r = (P.rgupSaaDualObj z q D S thf thS : EReal)}
/-- Extended-real optimal value of the continuous relaxation of the `K`-sample SAA duality-based
RGUP problem. -/
def RGUPNetwork.rgupSaaDualRelaxOptVal : EReal :=
  sSup {r : EReal | ∃ z q f muf thf D muD S muS thS lam0 lam1 alpha,
    P.IsRgupSaaRelaxedFeasible ξ z q f muf thf D muD S muS thS lam0 lam1 alpha ∧
      r = (P.rgupSaaDualObj z q D S thf thS : EReal)}

/-- Exact equivalence of optimal values between the duality-based and KKT-based `K`-sample SAA
single-level RGUP formulations. -/
theorem RGUPNetwork.rgupSaaDualOptVal_eq_rgupSaaKKTOptVal :
    P.rgupSaaDualOptVal ξ = P.rgupSaaKKTOptVal ξ := by
  have hpt {z q f muf thf D muD S muS thS lam0 lam1 alpha}
      (h : P.IsRgupSaaSingleLevelFeasible ξ z q f muf thf D muD S muS thS lam0 lam1 alpha) :
      P.rgupSaaDualObj z q D S thf thS = P.rgupSaaKKTObj z q ξ lam0 := by
    rw [P.rgupSaaDualObj_eq_sum, P.rgupSaaKKTObj_eq_sum]
    refine congrArg (fun x ↦ (K : ℝ)⁻¹ * x - ⟪P.cz, z⟫_ℝ - ⟪P.cq, q⟫_ℝ)
      (Finset.sum_congr rfl fun k _ ↦ ?_)
    obtain ⟨_, _, _, _, _, hkkt⟩ := P.isRgupScenarioKKT_iff_toBilevel.mp (h.2 k).2.2
    rcases (P.scenarioProblem (ξ k)).isFollowerKKT_iff.mp hkkt with ⟨hrel, hc1, hc2, hc3, hc4⟩
    have hdiff := (P.scenarioProblem (ξ k)).leaderObj_sub_dualFormulationObj_of_isFollowerRelaxedKKT
      (packSum z q) hrel
    rw [hc1, hc2, hc3, hc4, add_zero, add_zero, add_zero, sub_eq_zero,
      BilevelSPEProblem.leaderObj_apply, BilevelSPEProblem.dualFormulationObj_apply] at hdiff
    dsimp only [RGUPNetwork.scenarioProblem] at hdiff
    simp only [inner_zero_left, RGUPNetwork.scenPhi_packSum, inner_packSum, inner_neg_left,
      show ∑ x, untopZero (scenYbar P x) * packSum (0 : EuclideanSpace ℝ ιD) (thS k) x =
        ⟪P.Sbar, thS k⟫_ℝ by simpa using sum_scenYbar_sub P 0 0 (thS k),
      show ∑ a, untopZero (scenWbar P a) * thf k a = ⟪P.fbar, thf k⟫_ℝ by
        simpa using sum_scenWbar_sub P 0 (thf k)] at hdiff; linarith
  refine congrArg sSup (Set.ext fun r ↦ ⟨?_, ?_⟩) <;>
    rintro ⟨z, q, f, muf, thf, D, muD, S, muS, thS, lam0, lam1, alpha, hf, rfl⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hf, congrArg Real.toEReal (hpt hf)⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hf, congrArg Real.toEReal (hpt hf).symm⟩

/-- Under `NeZero K`, `IsRgupUncertainty (ξ k)` for all `k`, and affine inverse demand and supply
maps with positive slopes `0 < beta1 d` and `0 < gamma1 s`, the continuous relaxation of the
`K`-sample SAA duality-based formulation is bounded above (`< ⊤`). -/
theorem RGUPNetwork.rgupSaaDualRelaxOptVal_lt_top [NeZero K] (hξ : ∀ k, IsRgupUncertainty (ξ k))
    (beta1 : ιD → ℝ) (beta0 : EuclideanSpace ℝ ιD) (gamma1 : ιS → ℝ) (gamma0 : EuclideanSpace ℝ ιS)
    (hbeta1 : ∀ d, 0 < beta1 d) (hgamma1 : ∀ s, 0 < gamma1 s)
    (hbeta : P.beta = fun D ↦ WithLp.toLp 2 (fun d ↦ -(beta1 d) * D d + beta0 d))
    (hgamma : P.gamma = fun S ↦ WithLp.toLp 2 (fun s ↦ gamma1 s * S s + gamma0 s)) :
    P.rgupSaaDualRelaxOptVal ξ < ⊤ := by
  classical
  have hKpos : (0 : ℝ) < (K : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos K))
  have hphi : (P.saaProblem ξ).phi = affinePhi
      (Matrix.diagonal fun p : Fin K × (ιD ⊕ ιS) ↦ (K : ℝ)⁻¹ * Sum.elim beta1 gamma1 p.2)
      (packProd fun _ ↦ (K : ℝ)⁻¹ • packSum (-beta0) gamma0) := by
    ext y ⟨k, j⟩; simp only [RGUPNetwork.saaProblem, affinePhi_apply, packProd_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, matVec_apply, Matrix.mulVec_diagonal]
    rcases j with d | s
    · simp [RGUPNetwork.scenPhi, congrArg (· d) (congrFun hbeta (fstSum (sliceProd y k)))]; ring
    · simp [RGUPNetwork.scenPhi, congrArg (· s) (congrFun hgamma (sndSum (sliceProd y k)))]; ring
  refine lt_of_le_of_lt ?_ ((P.saaProblem ξ).dualRelaxOptVal_lt_top_of_posDef_of_h_eq_zero hphi
    (Matrix.PosDef.diagonal fun p ↦ mul_pos hKpos (Sum.rec hbeta1 hgamma1 p.2)) rfl rfl)
  rw [RGUPNetwork.rgupSaaDualRelaxOptVal, (P.saaProblem ξ).dualRelaxOptVal_def]; refine sSup_le ?_
  rintro _ ⟨z, q, f, muf, thf, D, muD, S, muS, thS, lam0, lam1, alpha, ⟨⟨hz, hq⟩, hk⟩, rfl⟩
  let aPos : Fin K → EuclideanSpace ℝ ιL := fun k ↦ WithLp.toLp 2 (fun l ↦ max (alpha k l) 0)
  let aNeg : Fin K → EuclideanSpace ℝ ιL := fun k ↦ WithLp.toLp 2 (fun l ↦ max (-alpha k l) 0)
  have hrel := saa_isFollowerRelaxedKKT P ξ q f muf thf D muD S muS thS lam0 lam1 aPos aNeg
    fun k ↦ by rw [show aPos k - aNeg k = alpha k from by
      ext l; exact max_zero_sub_max_neg_zero_eq_self _]; exact (hk k).2.2
  have hl : (P.saaProblem ξ).IsLeaderRelaxedFeasible (packSum z q)
      (packProd fun k ↦ diagMul (ξ k) q) := (P.saaProblem ξ).isLeaderRelaxedFeasible_iff.mpr
    ⟨⟨fun i ↦ (hq i).2, fun _ ↦ rfl⟩, fun x ↦ by rcases x with i | i <;> [exact hz i;
      exact ⟨(hq i).1, (hq i).2.trans (mul_le_of_le_one_right (P.qbar_nonneg i) (hz i).2)⟩],
      fun ⟨k, i⟩ ↦ ⟨mul_nonneg (hξ k i).1 (hq i).1, (mul_le_of_le_one_left (hq i).1
        (hξ k i).2).trans ((hq i).2.trans (mul_le_of_le_one_right (P.qbar_nonneg i) (hz i).2))⟩⟩
  refine le_sSup ⟨_, _, _, _, _, _, _, _, _, _,
    (P.saaProblem ξ).isRelaxedSingleLevelFeasible_iff.mpr ⟨hl,
      fun ⟨k, i⟩ ↦ mul_nonneg hKpos.le ((hk k).1 i),
      fun ⟨k, x⟩ ↦ match x with
        | .inl j => mul_nonneg hKpos.le ((hk k).2.1 j)
        | .inr (.inl _) => mul_nonneg hKpos.le (le_max_right _ _)
        | .inr (.inr _) => mul_nonneg hKpos.le (le_max_right _ _),
      hrel⟩, congrArg Real.toEReal ?_⟩
  rw [(P.saaProblem ξ).dualFormulationObj_apply, P.rgupSaaDualObj_eq_sum]
  dsimp only [RGUPNetwork.saaProblem]
  have hp : -⟪packProd fun k ↦ (K : ℝ)⁻¹ • P.scenPhi (sliceProd (packProd fun k ↦
      packSum (D k) (S k)) k), packProd fun k ↦ packSum (D k) (S k)⟫_ℝ =
      (K : ℝ)⁻¹ * ∑ k : Fin K, (⟪P.beta (D k), D k⟫_ℝ - ⟪P.gamma (S k), S k⟫_ℝ) := by
    rw [inner_packProd, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [sliceProd_packProd, inner_smul_left, starRingEnd_apply, star_trivial,
      RGUPNetwork.scenPhi_packSum, inner_packSum, inner_neg_left]; ring
  have hw : ∑ p : Fin K × ιA, untopZero (scenWbar P p.2) * (packProd fun k ↦ (K : ℝ)⁻¹ •
      thf k) p = (K : ℝ)⁻¹ * ∑ k : Fin K, ⟪P.fbar, thf k⟫_ℝ := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hW := sum_scenWbar_sub P 0 ((K : ℝ)⁻¹ • thf k)
    simpa [inner_smul_right] using hW
  have hy : ∑ p : Fin K × (ιD ⊕ ιS), untopZero (scenYbar P p.2) * (packProd fun k ↦ (K : ℝ)⁻¹ •
      packSum (0 : EuclideanSpace ℝ ιD) (thS k)) p =
      (K : ℝ)⁻¹ * ∑ k : Fin K, ⟪P.Sbar, thS k⟫_ℝ := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hY := sum_scenYbar_sub P 0 0 ((K : ℝ)⁻¹ • thS k)
    simpa [inner_smul_right] using hY
  rw [inner_zero_left, inner_zero_left, inner_zero_left, hp, hw, hy, inner_packSum]
  simp only [Finset.sum_sub_distrib]; ring
end SAAThm
end StochasticAndSAA

/-! ### 5. Rounding Heuristic, Follower Primal-Dual QPs, and Three-Bus Witness -/
section RoundingAndFollowerQP
variable {ιN ιA ιD ιS ιL ιN₀ : Type*} {isLeaderNode : ιN → Prop}
/-- Threshold rounding heuristic mapping continuous leader relaxation decisions `(zHat, qHat)` at
threshold `τ` to binary installation indicators and capacity values. -/
def rgupRounding (τ : ℝ) (zHat qHat : EuclideanSpace ℝ ιN₀) :
    EuclideanSpace ℝ ιN₀ × EuclideanSpace ℝ ιN₀ :=
  let zTilde : EuclideanSpace ℝ ιN₀ := WithLp.toLp 2 (fun i ↦ if τ < zHat i then (1 : ℝ) else 0)
  (zTilde, WithLp.toLp 2 (fun i ↦ if zTilde i = 1 then qHat i else 0))
@[simp] theorem rgupRounding_fst_apply (τ : ℝ) (zHat qHat : EuclideanSpace ℝ ιN₀) (i : ιN₀) :
    (rgupRounding τ zHat qHat).1 i = if τ < zHat i then (1 : ℝ) else 0 := by
  dsimp [rgupRounding]
@[simp] theorem rgupRounding_snd_apply (τ : ℝ) (zHat qHat : EuclideanSpace ℝ ιN₀) (i : ιN₀) :
    (rgupRounding τ zHat qHat).2 i = if τ < zHat i then qHat i else 0 := by
  dsimp [rgupRounding]; split_ifs <;> simp_all
/-- Threshold rounding preserves leader feasibility: any relaxed leader-feasible pair
`(zHat, qHat)` rounds to a mixed-integer leader-feasible pair. -/
theorem isRgupLeaderFeasible_rgupRounding (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode) (τ : ℝ)
    {zHat qHat : EuclideanSpace ℝ (LeaderBus isLeaderNode)}
    (hrel : P.IsRgupLeaderRelaxedFeasible zHat qHat) :
    P.IsRgupLeaderFeasible (rgupRounding τ zHat qHat).1 (rgupRounding τ zHat qHat).2 := by
  rcases hrel with ⟨hz, hq⟩
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, isMixedIntSet_iff.mpr fun i _ ↦ ?_⟩ <;>
    by_cases h : τ < zHat i <;>
    simp only [rgupRounding_fst_apply, rgupRounding_snd_apply, h, ↓reduceIte, mul_one, mul_zero]
  exacts [⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩,
    ⟨(hq i).1, (hq i).2.trans (mul_le_of_le_one_right (P.qbar_nonneg i) (hz i).2)⟩,
    ⟨le_rfl, le_rfl⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩]
/-- If the rounded capacity vector admits a follower variational inequality solution in every sample
scenario and all scenario KKT bus multipliers are nonnegative, then `rgupRounding τ zHat qHat`
extends to a single-level SAA feasible point. -/
theorem rgupRounding_isRgupSaaSingleLevelFeasible [Fintype ιN] [DecidablePred isLeaderNode]
    [DecidableEq ιN] [Fintype ιA] [Fintype ιD] [Fintype ιS] [Fintype ιL]
    (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode) (hsymm : HasSymmetricJacobian P.scenPhi)
    (hstrict : IsStrictlyMonotonePhi P.scenPhi) {K : ℕ}
    (ξ : Fin K → EuclideanSpace ℝ (LeaderBus isLeaderNode)) (τ : ℝ)
    {zHat qHat : EuclideanSpace ℝ (LeaderBus isLeaderNode)}
    (hrel : P.IsRgupLeaderRelaxedFeasible zHat qHat)
    (hvis : ∀ k : Fin K, ∃ f D S, P.IsRgupScenarioVISol (rgupRounding τ zHat qHat).2 (ξ k) f D S)
    (hnonneg : ∀ k f D S lam0 lam1 alpha muf muD muS thf thS, P.IsRgupScenarioKKT
      (rgupRounding τ zHat qHat).2 (ξ k) f D S lam0 lam1 alpha muf muD muS thf thS →
      (∀ i, 0 ≤ lam0 i) ∧ (∀ j, 0 ≤ lam1 j)) :
    ∃ f muf thf D muD S muS thS lam0 lam1 alpha, P.IsRgupSaaSingleLevelFeasible ξ
      (rgupRounding τ zHat qHat).1 (rgupRounding τ zHat qHat).2
      f muf thf D muD S muS thS lam0 lam1 alpha := by
  choose f D S hvi using hvis
  choose lam0 lam1 alpha muf muD muS thf thS hkkt using
    fun k ↦ (P.isRgupScenarioVISol_iff_exists_isRgupScenarioKKT hsymm hstrict).mp (hvi k)
  exact ⟨f, muf, thf, D, muD, S, muS, thS, lam0, lam1, alpha, isRgupLeaderFeasible_rgupRounding
    P τ hrel, fun k ↦ ⟨(hnonneg k _ _ _ _ _ _ _ _ _ _ _ (hkkt k)).1,
      (hnonneg k _ _ _ _ _ _ _ _ _ _ _ (hkkt k)).2, hkkt k⟩⟩

/-- Separable convex quadratic primal objective for the follower DC OPF problem under affine
inverse demand and supply functions. -/
def rgupFollowerPrimalObj [Fintype ιD] [Fintype ιS] (beta1 : ιD → ℝ) (beta0 : EuclideanSpace ℝ ιD)
    (gamma1 : ιS → ℝ) (gamma0 : EuclideanSpace ℝ ιS) (D : EuclideanSpace ℝ ιD)
    (S : EuclideanSpace ℝ ιS) : ℝ :=
  (∑ d : ιD, ((1 / 2 : ℝ) * beta1 d * (D d) ^ 2 - beta0 d * D d)) +
    (∑ s : ιS, ((1 / 2 : ℝ) * gamma1 s * (S s) ^ 2 + gamma0 s * S s))
/-- Under affine inverse demand and supply mappings, the radial potential of `P.scenPhi`
evaluated at `(D, S)` equals `rgupFollowerPrimalObj`. -/
theorem radialPotentialPhi_scenPhi_eq_rgupFollowerPrimalObj [Fintype ιD] [Fintype ιS]
    (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode) (beta1 : ιD → ℝ) (beta0 : EuclideanSpace ℝ ιD)
    (gamma1 : ιS → ℝ) (gamma0 : EuclideanSpace ℝ ιS)
    (hbeta : P.beta = fun D ↦ WithLp.toLp 2 (fun d ↦ -(beta1 d) * D d + beta0 d))
    (hgamma : P.gamma = fun S ↦ WithLp.toLp 2 (fun s ↦ gamma1 s * S s + gamma0 s))
    (D : EuclideanSpace ℝ ιD) (S : EuclideanSpace ℝ ιS) :
    radialPotentialPhi P.scenPhi (packSum D S) =
      rgupFollowerPrimalObj beta1 beta0 gamma1 gamma0 D S := by
  classical
  have hphi : P.scenPhi = affinePhi (Matrix.diagonal (Sum.elim beta1 gamma1))
      (packSum (-beta0) gamma0) := by
    ext y x; rcases x with d | s
    · simp [RGUPNetwork.scenPhi, matVec_apply, Matrix.mulVec_diagonal,
        congrArg (· d) (congrFun hbeta (fstSum y))]; ring
    · simp [RGUPNetwork.scenPhi, matVec_apply, Matrix.mulVec_diagonal,
        congrArg (· s) (congrFun hgamma (sndSum y))]
  rw [hphi, radialPotentialPhi_affinePhi, rgupFollowerPrimalObj]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matVec_apply,
    Matrix.mulVec_diagonal, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, packSum_inl,
    packSum_inr, PiLp.neg_apply, mul_add, Finset.mul_sum]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
section DualObj
variable [Fintype ιN] [DecidablePred isLeaderNode] [DecidableEq ιN]
  (P : RGUPNetwork ιN ιA ιD ιS ιL isLeaderNode)
/-- Dual residual vector for demand variables in the follower quadratic dual formulation. -/
def rgupDualResidD (beta0 : EuclideanSpace ℝ ιD) (lam0 : EuclideanSpace ℝ (LeaderBus
    isLeaderNode)) (lam1 : EuclideanSpace ℝ (NonLeaderBus isLeaderNode))
    (muD : EuclideanSpace ℝ ιD) : EuclideanSpace ℝ ιD :=
  -beta0 + matVec P.I0Dᵀ lam0 + matVec P.I1Dᵀ lam1 - muD
/-- Dual residual vector for conventional supply variables in the follower quadratic dual
formulation. -/
def rgupDualResidS (gamma0 : EuclideanSpace ℝ ιS)
    (lam1 : EuclideanSpace ℝ (NonLeaderBus isLeaderNode)) (muS thS : EuclideanSpace ℝ ιS) :
    EuclideanSpace ℝ ιS := gamma0 - matVec P.I1Sᵀ lam1 + thS - muS
/-- Dual feasibility conditions for the single-scenario follower DC OPF problem: arc-flow
stationarity and nonnegativity of all bound multipliers. -/
def IsRgupFollowerDualFeasible [Fintype ιL] (lam0 : EuclideanSpace ℝ (LeaderBus isLeaderNode))
    (lam1 : EuclideanSpace ℝ (NonLeaderBus isLeaderNode)) (alpha : EuclideanSpace ℝ ιL)
    (muf : EuclideanSpace ℝ ιA) (muD : EuclideanSpace ℝ ιD) (muS : EuclideanSpace ℝ ιS)
    (thf : EuclideanSpace ℝ ιA) (thS : EuclideanSpace ℝ ιS) : Prop :=
  matVec P.I0fᵀ lam0 + matVec P.I1fᵀ lam1 + matVec P.R_kvlᵀ alpha + thf - muf = 0 ∧
    (∀ a, 0 ≤ muf a) ∧ (∀ d, 0 ≤ muD d) ∧ (∀ s, 0 ≤ muS s) ∧ (∀ a, 0 ≤ thf a) ∧ (∀ s, 0 ≤ thS s)
/-- Concave quadratic dual objective for the single-scenario follower DC OPF problem. -/
def rgupFollowerDualObj [Fintype ιA] [Fintype ιD] [Fintype ιS] (beta1 : ιD → ℝ)
    (beta0 : EuclideanSpace ℝ ιD) (gamma1 : ιS → ℝ) (gamma0 : EuclideanSpace ℝ ιS)
    (q ξ lam0 : EuclideanSpace ℝ (LeaderBus isLeaderNode)) (lam1 : EuclideanSpace ℝ (NonLeaderBus
    isLeaderNode)) (muD : EuclideanSpace ℝ ιD) (muS : EuclideanSpace ℝ ιS)
    (thf : EuclideanSpace ℝ ιA) (thS : EuclideanSpace ℝ ιS) : ℝ :=
  -(1 / 2 : ℝ) * (∑ d : ιD, (rgupDualResidD P beta0 lam0 lam1 muD d) ^ 2 / beta1 d) -
    (1 / 2 : ℝ) * (∑ s : ιS, (rgupDualResidS P gamma0 lam1 muS thS s) ^ 2 / gamma1 s) -
    ⟪P.fbar, thf⟫_ℝ - ⟪P.Sbar, thS⟫_ℝ - ⟪lam0, diagMul ξ q⟫_ℝ

variable [Fintype ιA] [Fintype ιD] [Fintype ιS] [Fintype ιL]
  (beta1 : ιD → ℝ) (beta0 : EuclideanSpace ℝ ιD) (gamma1 : ιS → ℝ) (gamma0 : EuclideanSpace ℝ ιS)
  {q ξ lam0 : EuclideanSpace ℝ (LeaderBus isLeaderNode)} {f muf thf : EuclideanSpace ℝ ιA}
  {D muD : EuclideanSpace ℝ ιD} {S muS thS : EuclideanSpace ℝ ιS}
  {lam1 : EuclideanSpace ℝ (NonLeaderBus isLeaderNode)} {alpha : EuclideanSpace ℝ ιL}
/-- Exact sum-of-squares duality gap identity between the follower primal and dual objectives
under nonzero inverse demand/supply slopes and primal-dual feasibility. -/
theorem rgupFollowerPrimalObj_sub_rgupFollowerDualObj
    (hbeta1 : ∀ d, beta1 d ≠ 0) (hgamma1 : ∀ s, gamma1 s ≠ 0)
    (hprim : (f, D, S) ∈ P.followerSet q ξ)
    (hdual : IsRgupFollowerDualFeasible P lam0 lam1 alpha muf muD muS thf thS) :
    rgupFollowerPrimalObj beta1 beta0 gamma1 gamma0 D S -
      rgupFollowerDualObj P beta1 beta0 gamma1 gamma0 q ξ lam0 lam1 muD muS thf thS =
      (∑ d : ιD, (beta1 d * D d + rgupDualResidD P beta0 lam0 lam1 muD d) ^ 2 / (2 * beta1 d)) +
      (∑ s : ιS, (gamma1 s * S s + rgupDualResidS P gamma0 lam1 muS thS s) ^ 2 /
        (2 * gamma1 s)) +
      ⟪f, muf⟫_ℝ + ⟪D, muD⟫_ℝ + ⟪S, muS⟫_ℝ + ⟪P.fbar - f, thf⟫_ℝ + ⟪P.Sbar - S, thS⟫_ℝ := by
  obtain ⟨heq0, heq1, hkvl, _, _, _⟩ := hprim
  have hlam0 : ⟪lam0, diagMul ξ q⟫_ℝ = ⟪matVec P.I0fᵀ lam0, f⟫_ℝ + ⟪matVec P.I0Dᵀ lam0, D⟫_ℝ := by
    rw [← sub_eq_zero.mp heq0, inner_add_right, inner_matVec_right, inner_matVec_right]
  have hlam1 : ⟪matVec P.I1fᵀ lam1, f⟫_ℝ + ⟪matVec P.I1Dᵀ lam1, D⟫_ℝ -
      ⟪matVec P.I1Sᵀ lam1, S⟫_ℝ = 0 := by
    have h0 := congrArg (⟪lam1, ·⟫_ℝ) heq1
    rwa [inner_zero_right, inner_sub_right, inner_add_right, inner_matVec_right,
      inner_matVec_right, inner_matVec_right] at h0
  have hf_st : ⟪matVec P.I0fᵀ lam0, f⟫_ℝ + ⟪matVec P.I1fᵀ lam1, f⟫_ℝ = ⟪f, muf⟫_ℝ - ⟪f, thf⟫_ℝ := by
    have h0 := congrArg (⟪·, f⟫_ℝ) hdual.1
    rw [inner_zero_left, inner_sub_left, inner_add_left, inner_add_left, inner_add_left,
      show ⟪matVec P.R_kvlᵀ alpha, f⟫_ℝ = 0 by rw [← inner_matVec_right, hkvl, inner_zero_right]]
      at h0; linarith [h0, real_inner_comm muf f, real_inner_comm thf f]
  have hD_sum : (∑ d : ιD, ((1 / 2 : ℝ) * beta1 d * D d ^ 2 - beta0 d * D d)) + (1 / 2 : ℝ) *
      (∑ d : ιD, (rgupDualResidD P beta0 lam0 lam1 muD d) ^ 2 / beta1 d) +
      ⟪matVec P.I0Dᵀ lam0, D⟫_ℝ + ⟪matVec P.I1Dᵀ lam1, D⟫_ℝ = (∑ d : ιD, (beta1 d * D d +
        rgupDualResidD P beta0 lam0 lam1 muD d) ^ 2 / (2 * beta1 d)) + ⟪D, muD⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_; simp [rgupDualResidD]; field_simp [hbeta1 d]; ring
  have hS_sum : (∑ s : ιS, ((1 / 2 : ℝ) * gamma1 s * S s ^ 2 + gamma0 s * S s)) + (1 / 2 : ℝ) *
      (∑ s : ιS, (rgupDualResidS P gamma0 lam1 muS thS s) ^ 2 / gamma1 s) -
      ⟪matVec P.I1Sᵀ lam1, S⟫_ℝ = (∑ s : ιS, (gamma1 s * S s + rgupDualResidS P gamma0 lam1 muS
        thS s) ^ 2 / (2 * gamma1 s)) + ⟪S, muS⟫_ℝ - ⟪S, thS⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; simp [rgupDualResidS]; field_simp [hgamma1 s]; ring
  rw [rgupFollowerPrimalObj, rgupFollowerDualObj]; linarith [hlam0, hlam1, hf_st, hD_sum, hS_sum,
    show ⟪P.fbar, thf⟫_ℝ - ⟪f, thf⟫_ℝ = ⟪P.fbar - f, thf⟫_ℝ from (inner_sub_left _ _ _).symm,
    show ⟪P.Sbar, thS⟫_ℝ - ⟪S, thS⟫_ℝ = ⟪P.Sbar - S, thS⟫_ℝ from (inner_sub_left _ _ _).symm]

private theorem inner_nonneg_of_nonneg {κ : Type*} [Fintype κ] (u v : EuclideanSpace ℝ κ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) : 0 ≤ ⟪u, v⟫_ℝ :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (hu i)

/-- Weak duality between the follower dual and primal objectives, and characterization of zero
duality gap by the scenario follower KKT conditions under positive affine slopes. -/
theorem rgupFollowerDualObj_le_and_eq_iff_isKKT
    (hbeta1 : ∀ d, 0 < beta1 d) (hgamma1 : ∀ s, 0 < gamma1 s)
    (hbeta : P.beta = fun D ↦ WithLp.toLp 2 (fun d ↦ -(beta1 d) * D d + beta0 d))
    (hgamma : P.gamma = fun S ↦ WithLp.toLp 2 (fun s ↦ gamma1 s * S s + gamma0 s))
    (hprim : (f, D, S) ∈ P.followerSet q ξ)
    (hdual : IsRgupFollowerDualFeasible P lam0 lam1 alpha muf muD muS thf thS) :
    rgupFollowerDualObj P beta1 beta0 gamma1 gamma0 q ξ lam0 lam1 muD muS thf thS ≤
        rgupFollowerPrimalObj beta1 beta0 gamma1 gamma0 D S ∧
      (rgupFollowerPrimalObj beta1 beta0 gamma1 gamma0 D S =
          rgupFollowerDualObj P beta1 beta0 gamma1 gamma0 q ξ lam0 lam1 muD muS thf thS ↔
        P.IsRgupScenarioKKT q ξ f D S lam0 lam1 alpha muf muD muS thf thS) := by
  have hgap := rgupFollowerPrimalObj_sub_rgupFollowerDualObj P beta1 beta0 gamma1 gamma0
    (fun d ↦ (hbeta1 d).ne') (fun s ↦ (hgamma1 s).ne') hprim hdual
  obtain ⟨_, _, _, hf, hD, hS⟩ := id hprim; obtain ⟨hstf, hmuf, hmuD, hmuS, hthf, hthS⟩ := id hdual
  have hn1 d : 0 ≤ (beta1 d * D d + rgupDualResidD P beta0 lam0 lam1 muD d) ^ 2 / (2 * beta1 d) :=
    div_nonneg (sq_nonneg _) (by linarith [hbeta1 d])
  have hn2 s : 0 ≤ (gamma1 s * S s + rgupDualResidS P gamma0 lam1 muS thS s) ^ 2 /
      (2 * gamma1 s) := div_nonneg (sq_nonneg _) (by linarith [hgamma1 s])
  have h1 := Finset.sum_nonneg fun d (_ : d ∈ Finset.univ) ↦ hn1 d
  have h2 := Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦ hn2 s
  have h3 := inner_nonneg_of_nonneg f muf (fun a ↦ (hf a).1) hmuf
  have h4 := inner_nonneg_of_nonneg D muD hD hmuD
  have h5 := inner_nonneg_of_nonneg S muS (fun s ↦ (hS s).1) hmuS
  have h6 := inner_nonneg_of_nonneg (P.fbar - f) thf
    (fun a ↦ by rw [PiLp.sub_apply]; exact sub_nonneg.mpr (hf a).2) hthf
  have h7 := inner_nonneg_of_nonneg (P.Sbar - S) thS
    (fun s ↦ by rw [PiLp.sub_apply]; exact sub_nonneg.mpr (hS s).2) hthS
  have hstD_iff : (∀ d, (beta1 d * D d + rgupDualResidD P beta0 lam0 lam1 muD d) ^ 2 /
      (2 * beta1 d) = 0) ↔ -P.beta D + matVec P.I0Dᵀ lam0 + matVec P.I1Dᵀ lam1 - muD = 0 := by
    simp only [div_eq_zero_iff, sq_eq_zero_iff, show ∀ d, (2 : ℝ) * beta1 d ≠ 0 from
      fun d ↦ by linarith [hbeta1 d], or_false, PiLp.ext_iff]
    refine forall_congr' fun d ↦ ?_; have hb := congrArg (· d) (congrFun hbeta D)
    simp only [rgupDualResidD, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply]
      at hb ⊢; rw [hb]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hstS_iff : (∀ s, (gamma1 s * S s + rgupDualResidS P gamma0 lam1 muS thS s) ^ 2 /
      (2 * gamma1 s) = 0) ↔ P.gamma S - matVec P.I1Sᵀ lam1 + thS - muS = 0 := by
    simp only [div_eq_zero_iff, sq_eq_zero_iff, show ∀ s, (2 : ℝ) * gamma1 s ≠ 0 from
      fun s ↦ by linarith [hgamma1 s], or_false, PiLp.ext_iff]
    refine forall_congr' fun s ↦ ?_; have hg := congrArg (· s) (congrFun hgamma S)
    simp only [rgupDualResidS, PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply] at hg ⊢
    rw [hg]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨by linarith, ⟨fun heq ↦ ⟨⟨hprim, hmuf, hmuD, hmuS, hthf, hthS, hstf,
    hstD_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun d _ ↦ hn1 d).mp (by linarith) ·
      (Finset.mem_univ _)), hstS_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hn2 s).mp
      (by linarith) · (Finset.mem_univ _))⟩, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩, fun ⟨⟨_, _, _, _, _, _, _, hstD, hstS⟩, _, _, _, _, _⟩ ↦ by
    have hs1 := Finset.sum_eq_zero (s := Finset.univ) fun d _ ↦ hstD_iff.mpr hstD d
    have hs2 := Finset.sum_eq_zero (s := Finset.univ) fun s _ ↦ hstS_iff.mpr hstS s; linarith⟩⟩
end DualObj

/-- Concrete three-bus, six-arc, single-loop RGUP network witness with leader bus `0`, non-leader
buses `{1, 2}`, and congested arc `2 → 1` forcing `α < 0`. -/
def threeBusRGUPNetwork : RGUPNetwork (Fin 3) (Fin 6) (Fin 2) (Fin 2) (Fin 1) (· = 0) where
  fromNode := ![0, 1, 1, 2, 2, 0]; toNode := ![1, 0, 2, 1, 0, 2]
  demandBus := ![1, 2]; supplyBus := ![1, 2]; supply_not_leader := fun j ↦ by fin_cases j <;> decide
  R_kvl := ![![-1, 1, -1, 1, -1, 1]]
  cz := WithLp.toLp 2 (fun _ ↦ 1); cq := WithLp.toLp 2 (fun _ ↦ 1)
  qbar := WithLp.toLp 2 (fun _ ↦ 2); qbar_nonneg := fun _ ↦ by norm_num
  fbar := WithLp.toLp 2 ![10, 10, 10, 1, 10, 10]; fbar_nonneg := fun a ↦ by fin_cases a <;> norm_num
  Sbar := WithLp.toLp 2 ![10, 10]; Sbar_nonneg := fun s ↦ by fin_cases s <;> norm_num
  beta := fun D ↦ WithLp.toLp 2 (fun d ↦ -1 * D d + (![10, 4] : Fin 2 → ℝ) d)
  gamma := fun S ↦ WithLp.toLp 2 (fun s ↦ 1 * S s + 1)
/-- Two sample capacity-factor realizations (`1 / 2` and `1`) for `threeBusRGUPNetwork`. -/
def threeBusSamples : Fin 2 → EuclideanSpace ℝ (LeaderBus (fun n : Fin 3 ↦ n = 0))
  | ⟨0, _⟩ => WithLp.toLp 2 (fun _ ↦ 1 / 2) | ⟨1, _⟩ => WithLp.toLp 2 (fun _ ↦ 1)
/-- Both samples in `threeBusSamples` satisfy `IsRgupUncertainty` (`0 ≤ ξ ≤ 1`). -/
theorem threeBusSamples_uncertainty (k : Fin 2) : IsRgupUncertainty (threeBusSamples k) := by
  fin_cases k <;> intro i <;> norm_num [threeBusSamples]
/-- Positive definiteness of the affine slope matrix together with Jacobian symmetry and strict
monotonicity of `threeBusRGUPNetwork.scenPhi`. -/
theorem threeBus_posDef_and_monotone :
    (Matrix.diagonal (Sum.elim (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)))).PosDef ∧
      HasSymmetricJacobian threeBusRGUPNetwork.scenPhi ∧
      IsStrictlyMonotonePhi threeBusRGUPNetwork.scenPhi := by
  have heqb : (fun D ↦ -threeBusRGUPNetwork.beta D) =
      affinePhi (Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ))) (-WithLp.toLp 2 ![10, 4]) := by
    ext D d; simp [threeBusRGUPNetwork, affinePhi_apply, matVec_apply]; ring
  have heqg : threeBusRGUPNetwork.gamma =
      affinePhi (Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ))) (WithLp.toLp 2 fun _ ↦ 1) := by
    ext S s; simp [threeBusRGUPNetwork, affinePhi_apply, matVec_apply]
  have hpos (D₁ D₂ : EuclideanSpace ℝ (Fin 2)) (hne : D₁ ≠ D₂) :
      ⟪threeBusRGUPNetwork.beta D₁ - threeBusRGUPNetwork.beta D₂, D₁ - D₂⟫_ℝ < 0 := by
    have h := (isStrictlyMonotonePhi_iff.mp (isStrictlyMonotonePhi_affinePhi
      (Matrix.PosDef.diagonal fun _ : Fin 2 ↦ zero_lt_one) (-WithLp.toLp 2 ![10, 4]))) D₁ D₂ hne
    rw [← heqb, show (-threeBusRGUPNetwork.beta D₁) - (-threeBusRGUPNetwork.beta D₂) =
      -(threeBusRGUPNetwork.beta D₁ - threeBusRGUPNetwork.beta D₂) from by abel,
      inner_neg_left, neg_pos] at h; exact h
  exact ⟨Matrix.PosDef.diagonal (fun x ↦ by cases x <;> exact zero_lt_one),
    threeBusRGUPNetwork.hasSymmetricJacobian_scenPhi
      (heqb ▸ hasSymmetricJacobian_affinePhi (Matrix.diagonal_transpose _) _)
      (heqg ▸ hasSymmetricJacobian_affinePhi (Matrix.diagonal_transpose _) _),
    threeBusRGUPNetwork.isStrictlyMonotonePhi_scenPhi hpos
      (heqg ▸ isStrictlyMonotonePhi_affinePhi (Matrix.PosDef.diagonal fun _ ↦ zero_lt_one) _)⟩

private theorem threeBus_kkt_of_le_two
    (q ξ : EuclideanSpace ℝ (LeaderBus (fun n : Fin 3 ↦ n = 0)))
    (hx0 : 0 ≤ ξ ⟨0, rfl⟩ * q ⟨0, rfl⟩) (hx2 : ξ ⟨0, rfl⟩ * q ⟨0, rfl⟩ ≤ 2) :
    let x := ξ ⟨0, rfl⟩ * q ⟨0, rfl⟩
    ∃ f D S lam0 lam1 alpha muf thf,
      threeBusRGUPNetwork.IsRgupScenarioKKT q ξ f D S lam0 lam1 alpha muf 0 0 thf 0 ∧
      (∀ i, 0 ≤ lam0 i) ∧ (∀ j, 0 ≤ lam1 j) ∧ alpha 0 = -3 / 4 ∧ lam0 ⟨0, rfl⟩ = 4 - x / 4 := by
  intro x
  let f : EuclideanSpace ℝ (Fin 6) :=
    WithLp.toLp 2 ![(x + 1) / 2, 0, 0, 1, max 0 ((1 - x) / 2), max 0 ((x - 1) / 2)]
  let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![21 / 4 + x / 4, 3 / 4 + x / 4]
  let S : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![15 / 4 - x / 4, 9 / 4 - x / 4]
  let lam0 : EuclideanSpace ℝ (LeaderBus (fun n : Fin 3 ↦ n = 0)) := WithLp.toLp 2 fun _ ↦ 4 - x / 4
  let lam1 : EuclideanSpace ℝ (NonLeaderBus (fun n : Fin 3 ↦ n = 0)) :=
    WithLp.toLp 2 fun n ↦ if n.1 = 1 then 19 / 4 - x / 4 else 13 / 4 - x / 4
  let alpha : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-3 / 4]
  let muf : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 0, 9 / 4, 0, 0, 0]
  let thf : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 0, 0, 9 / 4, 0, 0]
  have hmax : max 0 ((1 - x) / 2) - max 0 ((x - 1) / 2) = (1 - x) / 2 := by
    rcases le_or_gt x 1 with h | h <;> [rw [max_eq_right (by linarith), max_eq_left (by linarith)];
      rw [max_eq_left (by linarith), max_eq_right (by linarith)]] <;> linarith
  have hm4 : max 0 ((1 - x) / 2) ≤ 10 := max_le (by norm_num) (by linarith)
  have hm5 : max 0 ((x - 1) / 2) ≤ 10 := max_le (by norm_num) (by linarith)
  refine ⟨f, D, S, lam0, lam1, alpha, muf, thf, ⟨⟨?_, fun a ↦ by fin_cases a <;> norm_num [muf],
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun a ↦ by fin_cases a <;> norm_num [thf], fun _ ↦ le_rfl,
      ?_, ?_, ?_⟩, by simp [PiLp.inner_apply, Fin.sum_univ_six, f, muf], by simp, by simp,
      by simp [PiLp.inner_apply, Fin.sum_univ_six, threeBusRGUPNetwork, f, thf], by simp⟩,
    fun ⟨_, hi⟩ ↦ by subst hi; norm_num [lam0]; linarith,
    fun ⟨j, hj⟩ ↦ by fin_cases j <;> simp [lam1] at hj ⊢ <;> linarith, rfl, rfl⟩
  · refine threeBusRGUPNetwork.mem_followerSet_iff.mpr ⟨PiLp.ext fun ⟨i, hi⟩ ↦ ?_,
      PiLp.ext fun ⟨i, hi⟩ ↦ ?_, PiLp.ext fun l ↦ ?_, fun a ↦ ?_, fun d ↦ ?_, fun j ↦ ?_⟩
    · subst hi; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply, matVec_apply,
        RGUPNetwork.I0f, RGUPNetwork.I0D, Matrix.submatrix_apply, id_eq, Matrix.neg_apply,
        ElectricalNetwork.directedIncidenceMatrix_apply, ElectricalNetwork.assignmentMatrix_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_two, Fin.isValue,
        threeBusRGUPNetwork, f, D, diagMul_apply]; norm_num; change _ - x = 0; linarith
    · fin_cases i
      · exact absurd rfl hi
      all_goals
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply, matVec_apply,
          RGUPNetwork.I1f, RGUPNetwork.I1D, RGUPNetwork.I1S, Matrix.submatrix_apply, id_eq,
          Matrix.neg_apply, Matrix.mulVec, dotProduct,
          ElectricalNetwork.directedIncidenceMatrix_apply,
          ElectricalNetwork.assignmentMatrix_apply, Fin.sum_univ_six, Fin.sum_univ_two,
          Fin.isValue, threeBusRGUPNetwork, f, D, S]
        norm_num; linarith
    · fin_cases l; rw [matVec_apply]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six,
        Fin.isValue, threeBusRGUPNetwork, f, PiLp.zero_apply]; norm_num; linarith
    · fin_cases a <;> simp only [Fin.isValue, threeBusRGUPNetwork, f, WithLp.ofLp_toLp] <;>
        norm_num <;> try exact ⟨by linarith, by linarith⟩
      all_goals linarith [le_max_left 0 ((1 - x) / 2), le_max_left 0 ((x - 1) / 2), hm4, hm5]
    · fin_cases d <;> simp only [D] <;> norm_num <;> linarith
    · fin_cases j <;> simp only [Fin.isValue, threeBusRGUPNetwork, S, WithLp.ofLp_toLp] <;>
        norm_num <;> constructor <;> linarith
  · refine PiLp.ext fun a ↦ ?_
    have hIf := threeBusRGUPNetwork.add_matVec_If_transpose lam0 lam1 a
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply] at hIf ⊢; rw [hIf]
    fin_cases a <;> simp only [Fin.isValue, threeBusRGUPNetwork, rgupMergedLam, lam0, lam1, alpha,
      muf, thf, matVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose, Fin.sum_univ_one] <;>
      norm_num
  · refine PiLp.ext fun d ↦ ?_
    have hID := threeBusRGUPNetwork.add_matVec_ID_transpose lam0 lam1 d
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply, sub_zero] at hID ⊢
    rw [add_assoc (-(threeBusRGUPNetwork.beta D).ofLp d), hID]
    fin_cases d <;> simp only [Fin.isValue, threeBusRGUPNetwork, rgupMergedLam, D, lam0, lam1] <;>
      norm_num <;> ring
  · refine PiLp.ext fun j ↦ ?_; have hIS := threeBusRGUPNetwork.matVec_IS_transpose lam1 j
    simp only [PiLp.sub_apply, PiLp.zero_apply, add_zero, sub_zero] at hIS ⊢; rw [hIS]
    fin_cases j <;> simp only [Fin.isValue, threeBusRGUPNetwork, S, lam1] <;> norm_num <;> ring

/-- Every leader-feasible decision pair on `threeBusRGUPNetwork` admits a follower variational
inequality equilibrium for any capacity-factor vector `ξ`. -/
theorem threeBus_hasFollowerVISol
    (ξ : EuclideanSpace ℝ (LeaderBus (fun n : Fin 3 ↦ n = 0))) :
    (threeBusRGUPNetwork.scenarioProblem ξ).HasFollowerVISol := by
  rw [BilevelSPEProblem.hasFollowerVISol_iff]; intro zx x hx
  rcases (threeBusRGUPNetwork.scenarioProblem ξ).isLeaderFeasible_iff.mp hx with ⟨hrel, _, _⟩
  rcases (threeBusRGUPNetwork.scenarioProblem ξ).isLeaderRelaxedFeasible_iff.mp hrel with
    ⟨⟨_, hxz⟩, _, hb⟩
  have hxeq : x = diagMul ξ (sndSum zx) := by ext ⟨i, hi⟩; subst hi; exact hxz ⟨0, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, hkkt, _⟩ := threeBus_kkt_of_le_two (sndSum zx) ξ
    (by simpa [hxeq] using (hb ⟨0, rfl⟩).1)
    (by simpa [hxeq, RGUPNetwork.scenarioProblem, threeBusRGUPNetwork] using (hb ⟨0, rfl⟩).2)
  obtain ⟨_, _, _, _, _, hkkt'⟩ := threeBusRGUPNetwork.isRgupScenarioKKT_iff_toBilevel.mp hkkt
  exact ⟨(_, _), (threeBusRGUPNetwork.scenarioProblem ξ).mem_followerVISolSet_iff.mpr
    (((threeBusRGUPNetwork.scenarioProblem ξ).isFollowerVISol_iff_exists_isFollowerKKT
      threeBus_posDef_and_monotone.2.1 threeBus_posDef_and_monotone.2.2).mpr
      ⟨_, _, _, _, _, _, hxeq ▸ hkkt'⟩)⟩

/-- Concrete follower KKT witness on `threeBusRGUPNetwork` exhibiting a strictly negative KVL
multiplier `α 0 < 0` due to arc congestion. -/
theorem threeBus_strictlyNegativeAlpha_witness :
    let q : EuclideanSpace ℝ (LeaderBus (fun n : Fin 3 ↦ n = 0)) := WithLp.toLp 2 (fun _ ↦ 2)
    let ξ : EuclideanSpace ℝ (LeaderBus (fun n : Fin 3 ↦ n = 0)) := WithLp.toLp 2 (fun _ ↦ 1 / 2)
    ∃ f D S lam0 lam1 alpha muf thf,
      threeBusRGUPNetwork.IsRgupScenarioKKT q ξ f D S lam0 lam1 alpha muf 0 0 thf 0 ∧
        alpha 0 < 0 := by
  intro q ξ; obtain ⟨f, D, S, lam0, lam1, alpha, muf, thf, hkkt, _, _, ha, _⟩ :=
    threeBus_kkt_of_le_two q ξ (by norm_num [q, ξ]) (by norm_num [q, ξ])
  exact ⟨f, D, S, lam0, lam1, alpha, muf, thf, hkkt, by linarith⟩

/-- On `threeBusRGUPNetwork` with `threeBusSamples`, the SAA duality-based optimal value equals the
KKT optimal value, its continuous relaxation is finite above, and the optimal value is at least
`19 / 8`. -/
theorem threeBus_saa_theorems :
    threeBusRGUPNetwork.rgupSaaDualOptVal threeBusSamples =
        threeBusRGUPNetwork.rgupSaaKKTOptVal threeBusSamples ∧
      threeBusRGUPNetwork.rgupSaaDualRelaxOptVal threeBusSamples < ⊤ ∧
      ((19 / 8 : ℝ) : EReal) ≤ threeBusRGUPNetwork.rgupSaaKKTOptVal threeBusSamples := by
  refine ⟨threeBusRGUPNetwork.rgupSaaDualOptVal_eq_rgupSaaKKTOptVal threeBusSamples,
    threeBusRGUPNetwork.rgupSaaDualRelaxOptVal_lt_top threeBusSamples threeBusSamples_uncertainty
      (fun _ ↦ 1) (WithLp.toLp 2 ![10, 4]) (fun _ ↦ 1) (WithLp.toLp 2 fun _ ↦ 1)
      (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) rfl rfl, ?_⟩
  let z : EuclideanSpace ℝ (LeaderBus (fun n : Fin 3 ↦ n = 0)) := WithLp.toLp 2 (fun _ ↦ 1)
  let q : EuclideanSpace ℝ (LeaderBus (fun n : Fin 3 ↦ n = 0)) := WithLp.toLp 2 (fun _ ↦ 2)
  choose f D S lam0 lam1 alpha muf thf hk hl0 hl1 _ hlam using fun k ↦
    threeBus_kkt_of_le_two q (threeBusSamples k)
      (by fin_cases k <;> norm_num [threeBusSamples, q])
      (by fin_cases k <;> norm_num [threeBusSamples, q])
  have hobj : threeBusRGUPNetwork.rgupSaaKKTObj z q threeBusSamples lam0 = 19 / 8 := by
    rw [threeBusRGUPNetwork.rgupSaaKKTObj_eq_sum, Fin.sum_univ_two]
    have hdef : (default : LeaderBus (fun n : Fin 3 ↦ n = 0)) = ⟨0, rfl⟩ := Subsingleton.elim _ _
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_unique, hdef,
      diagMul_apply, hlam 0, hlam 1, threeBusRGUPNetwork, threeBusSamples, z, q]; norm_num
  rw [RGUPNetwork.rgupSaaKKTOptVal, ← hobj]
  exact le_sSup ⟨z, q, f, muf, thf, D, 0, S, 0, 0, lam0, lam1, alpha,
    ⟨⟨⟨fun ⟨_, hi⟩ ↦ by subst hi; norm_num [z],
        fun ⟨_, hi⟩ ↦ by subst hi; norm_num [threeBusRGUPNetwork, z, q]⟩,
      isMixedIntSet_iff.mpr fun ⟨_, hi⟩ _ ↦ ⟨1, by subst hi; simp [z]⟩⟩,
     fun k ↦ ⟨hl0 k, hl1 k, hk k⟩⟩, rfl⟩
end RoundingAndFollowerQP
end Papers.arxiv_2309_13502
