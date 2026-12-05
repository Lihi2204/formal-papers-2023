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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2309_13502.AffineRelaxations
public import Papers.arxiv_2309_13502.Defs

import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.EReal.Operations
import Papers.arxiv_2309_13502.DualReformulation
import Papers.arxiv_2309_13502.SingleLevelKKT

/-!
# Equilibrium Facility Location on Networks and Rounding Heuristic (`arXiv:2309.13502v1`)

Formalization of Section 4.1 (`sec:EFL-Descrp`, `sec:EFL-InstGen`), Section 3.3.2
(`sec:ToyExample`), and Appendix A (`sec:EFL-Appendix_SingleLevel`, `sec:EFL-Appendix_RH`,
`sec:EFL-Appendix_FollowerPrimalDual`) of Goyal and Richard (`arXiv:2309.13502v1`) under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2309.13502».eflNodeArcMatrix`, `eflBlockMatrix`, `eflPack`, `eflFlow`,
  `eflDemand`, `eflSupply`: directed network incidence matrix and product-space packing helpers.
* `Papers.«arxiv-2309.13502».EFLNetwork`, `eflClosedLeaderSet`,
  `EFLNetwork.toBilevelSPEProblem`: directed network equilibrium facility location (EFL) model
  and canonical embedding into `BilevelSPEProblem`.
* `Papers.«arxiv-2309.13502».EFLNetwork.eflFollowerSet`, `EFLNetwork.IsEFLFollowerVISol`,
  `EFLNetwork.IsEFLSingleLevelFeasible`, `EFLNetwork.dualOptVal_eq_kktOptVal_eq_bilevelOptVal`:
  network follower variational inequality, single-level KKT reformulation, and exact optimal-value
  equivalence.
* `Papers.«arxiv-2309.13502».eflAffineAlpha`, `eflAffineBeta`, `eflAffineGamma`,
  `EFLNetwork.dualRelaxOptVal_lt_top_eflAffine`,
  `EFLNetwork.sSup_eflAffineFollowerDualObj_eq_followerPrimalVal`: diagonal affine EFL
  specialization, boundedness of the dual continuous relaxation, and strong duality between the
  follower primal and dual quadratic programs.
* `Papers.«arxiv-2309.13502».eflRounding`, `eflRounding_isLeaderFeasible`,
  `eflRounding_exists_followerKKT`, `eflRounding_isSingleLevelFeasible`: rounding heuristic for
  constructing a feasible mixed-integer single-level solution from a relaxed leader point.
* `Papers.«arxiv-2309.13502».eflSampleNetwork`, `eflSampleNetwork_nonzero_witness`,
  `bilevelOptVal_toyExampleProblem`: non-degenerate 3-node / 3-arc EFL network witness and exact
  bilevel optimal value `345 / 32` of the Section 3.3.2 toy instance.

## Source correspondence

* `sn-article_normal.tex:951-997` (`sec:EFL-Descrp`) -> `eflNodeArcMatrix`, `EFLNetwork`,
  `eflClosedLeaderSet`, `EFLNetwork.isLeaderFeasible_iff`, `EFLNetwork.eflFollowerSet`,
  `EFLNetwork.IsEFLFollowerVISol`
* `sn-article_normal.tex:1000-1015` (`sec:EFL-InstGen`) -> `eflAffineAlpha`, `eflAffineBeta`,
  `eflAffineGamma`, `eflAffineMatrix`, `eflAffineIntercept`,
  `EFLNetwork.dualRelaxOptVal_lt_top_eflAffine`
* `sn-article_normal.tex:1500-1543` (`sec:EFL-Appendix_SingleLevel`, `constr:EFL-MPCC`,
  `eq:EFL-SL-MPCC`, `eq:EFL-SL-LagrDual`) -> `EFLNetwork.toBilevelSPEProblem`,
  `EFLNetwork.IsEFLSingleLevelFeasible`, `EFLNetwork.leaderObj_toBilevelSPEProblem`,
  `EFLNetwork.isSingleLevelFeasible_toBilevelSPEProblem_iff`,
  `EFLNetwork.dualFormulationObj_toBilevelSPEProblem`,
  `EFLNetwork.dualOptVal_eq_kktOptVal_eq_bilevelOptVal`
* `sn-article_normal.tex:1546-1585` (`sec:EFL-Appendix_RH`, `algo:roundingI`) -> `eflRounding`,
  `eflRounding_isLeaderFeasible`, `eflRounding_exists_followerKKT`,
  `EFLNetwork.isLeaderFeasible_iff`, `eflRounding_isSingleLevelFeasible`
* `sn-article_normal.tex:1588-1620` (`sec:EFL-Appendix_FollowerPrimalDual`,
  `EFL:Follower_primal`, `EFL:Follower_dual`) -> `EFLNetwork.radialPotentialPhi_eflAffine`,
  `EFLNetwork.eflAffineFollowerDualObj`,
  `EFLNetwork.followerDualFun_eq_eflAffineFollowerDualObj`,
  `EFLNetwork.sSup_eflAffineFollowerDualObj_eq_followerPrimalVal`
* `sn-article_normal.tex:883-935` (`sec:ToyExample`) -> `bilevelOptVal_toyExampleProblem`
-/

public section
noncomputable section
open Filter Set
open scoped Topology InnerProductSpace BigOperators Matrix
namespace Papers.arxiv_2309_13502

/-! ### 1. Network Incidence Matrices and Product Space Packing -/
section NetworkAndPacking
variable {κ ιN ιA ιD ιS : Type*}
/-- Node-arc incidence matrix `I_f = -A` (`+1` at `fromNode`, `-1` at `toNode`). -/
def eflNodeArcMatrix [DecidableEq ιN] (fromNode toNode : ιA → ιN) : Matrix ιN ιA ℝ :=
  -ElectricalNetwork.directedIncidenceMatrix fromNode toNode
@[simp] theorem eflNodeArcMatrix_apply [DecidableEq ιN] (fromNode toNode : ιA → ιN) (n : ιN)
    (l : ιA) : eflNodeArcMatrix fromNode toNode n l =
      (if n = fromNode l then (1 : ℝ) else 0) - (if n = toNode l then 1 else 0) := by
  simp [eflNodeArcMatrix, ElectricalNetwork.directedIncidenceMatrix_apply]
/-- Componentwise transpose action `((I_f)ᵀ π)_l = π(fromNode l) - π(toNode l)`. -/
theorem eflNodeArcMatrix_transpose_mulVec_apply [Fintype ιN] [DecidableEq ιN]
    (fromNode toNode : ιA → ιN) (π : ιN → ℝ) (l : ιA) :
    ((eflNodeArcMatrix fromNode toNode)ᵀ *ᵥ π) l = π (fromNode l) - π (toNode l) := by
  rw [eflNodeArcMatrix, Matrix.transpose_neg, Matrix.neg_mulVec, Pi.neg_apply,
    ElectricalNetwork.directedIncidenceMatrix_transpose_mulVec_apply, neg_sub]
/-- Pack flow, demand, and supply vectors into `EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS)`. -/
def eflPack (f : EuclideanSpace ℝ ιA) (D : EuclideanSpace ℝ ιD) (S : EuclideanSpace ℝ ιS) :
    EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS) := WithLp.toLp 2 (Sum.elim f.ofLp (Sum.elim D.ofLp S.ofLp))
/-- Flow projection out of `EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS)`. -/
def eflFlow (y : EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS)) : EuclideanSpace ℝ ιA :=
  WithLp.toLp 2 (fun a ↦ y (Sum.inl a))
/-- Demand projection out of `EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS)`. -/
def eflDemand (y : EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS)) : EuclideanSpace ℝ ιD :=
  WithLp.toLp 2 (fun d ↦ y (Sum.inr (Sum.inl d)))
/-- Supply projection out of `EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS)`. -/
def eflSupply (y : EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS)) : EuclideanSpace ℝ ιS :=
  WithLp.toLp 2 (fun s ↦ y (Sum.inr (Sum.inr s)))
section PackingSimp
variable (f f₁ f₂ : EuclideanSpace ℝ ιA) (D D₁ D₂ : EuclideanSpace ℝ ιD)
  (S S₁ S₂ : EuclideanSpace ℝ ιS) (u : EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS))
@[simp] theorem eflPack_inl (a : ιA) : eflPack f D S (Sum.inl a) = f a := by rfl
@[simp] theorem eflPack_inr_inl (d : ιD) : eflPack f D S (Sum.inr (Sum.inl d)) = D d := by rfl
@[simp] theorem eflPack_inr_inr (s : ιS) : eflPack f D S (Sum.inr (Sum.inr s)) = S s := by rfl
@[simp] theorem eflFlow_apply (a : ιA) : eflFlow u a = u (Sum.inl a) := by rfl
@[simp] theorem eflDemand_apply (d : ιD) : eflDemand u d = u (Sum.inr (Sum.inl d)) := by rfl
@[simp] theorem eflSupply_apply (s : ιS) : eflSupply u s = u (Sum.inr (Sum.inr s)) := by rfl
@[simp] theorem eflFlow_eflPack : eflFlow (eflPack f D S) = f := by ext; rfl
@[simp] theorem eflDemand_eflPack : eflDemand (eflPack f D S) = D := by ext; rfl
@[simp] theorem eflSupply_eflPack : eflSupply (eflPack f D S) = S := by ext; rfl
@[simp] theorem eflPack_unpack : eflPack (eflFlow u) (eflDemand u) (eflSupply u) = u := by
  ext x; rcases x with _ | (_ | _) <;> rfl
@[simp] theorem eflPack_add : eflPack f₁ D₁ S₁ + eflPack f₂ D₂ S₂ =
    eflPack (f₁ + f₂) (D₁ + D₂) (S₁ + S₂) := by ext x; rcases x with _ | (_ | _) <;> rfl
@[simp] theorem eflPack_sub : eflPack f₁ D₁ S₁ - eflPack f₂ D₂ S₂ =
    eflPack (f₁ - f₂) (D₁ - D₂) (S₁ - S₂) := by ext x; rcases x with _ | (_ | _) <;> rfl
@[simp] theorem eflPack_smul (c : ℝ) : c • eflPack f D S =
    eflPack (c • f) (c • D) (c • S) := by ext x; rcases x with _ | (_ | _) <;> rfl
end PackingSimp
/-- Orthogonal decomposition of the product inner product into flow, demand, and supply parts. -/
theorem inner_eq_efl_split [Fintype ιA] [Fintype ιD] [Fintype ιS]
    (u v : EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS)) : ⟪u, v⟫_ℝ =
      ⟪eflFlow u, eflFlow v⟫_ℝ + ⟪eflDemand u, eflDemand v⟫_ℝ + ⟪eflSupply u, eflSupply v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    eflFlow_apply, eflDemand_apply, eflSupply_apply]; ring
/-- Block matrix `[Mf, MD, -MS]` coupling flow, demand, and supply variables in EFL. -/
def eflBlockMatrix (Mf : Matrix κ ιA ℝ) (MD : Matrix κ ιD ℝ) (MS : Matrix κ ιS ℝ) :
    Matrix κ (ιA ⊕ ιD ⊕ ιS) ℝ :=
  Matrix.of fun k j ↦ Sum.elim (Mf k) (Sum.elim (MD k) (fun s ↦ -MS k s)) j
/-- Action of the block matrix `eflBlockMatrix Mf MD MS` on a packed vector `y` decomposes as
`matVec Mf (eflFlow y) + matVec MD (eflDemand y) - matVec MS (eflSupply y)`. -/
theorem matVec_eflBlockMatrix [Fintype ιA] [Fintype ιD] [Fintype ιS] (Mf : Matrix κ ιA ℝ)
    (MD : Matrix κ ιD ℝ) (MS : Matrix κ ιS ℝ) (y : EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS)) :
    matVec (eflBlockMatrix Mf MD MS) y =
      matVec Mf (eflFlow y) + matVec MD (eflDemand y) - matVec MS (eflSupply y) := by
  ext k; simp only [matVec_apply, PiLp.add_apply, PiLp.sub_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, eflBlockMatrix, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
    eflFlow_apply, eflDemand_apply, eflSupply_apply, neg_mul, Finset.sum_neg_distrib]; ring
/-- Action of the transpose `(eflBlockMatrix Mf MD MS)ᵀ` on `π` packs the individual transpose
actions `matVec Mfᵀ π`, `matVec MDᵀ π`, and `-matVec MSᵀ π`. -/
theorem matVec_eflBlockMatrix_transpose [Fintype κ] (Mf : Matrix κ ιA ℝ) (MD : Matrix κ ιD ℝ)
    (MS : Matrix κ ιS ℝ) (π : EuclideanSpace ℝ κ) : matVec (eflBlockMatrix Mf MD MS)ᵀ π =
      eflPack (matVec Mfᵀ π) (matVec MDᵀ π) (-matVec MSᵀ π) := by
  ext x; rcases x with _ | (_ | _) <;>
    simp [matVec_apply, Matrix.mulVec, dotProduct, eflBlockMatrix, Function.swap,
      Finset.sum_neg_distrib]
end NetworkAndPacking

/-! ### 2. EFL Network Structure, Structural Properties, and Single-Level Equivalences -/
section EFLModel
/-- Directed network parameters and cost operators for Equilibrium Facility Location (EFL). -/
structure EFLNetwork (ιN ιA ιD ιS : Type*) where
  /-- Subset of candidate nodes where the leader may locate production facilities. -/
  N0 : Finset ιN
  /-- Tail (origin) node of each directed arc. -/
  fromNode : ιA → ιN
  /-- Head (destination) node of each directed arc. -/
  toNode : ιA → ιN
  /-- Network node associated with each demand market. -/
  locD : ιD → ιN
  /-- Network node associated with each supply market. -/
  locS : ιS → ιN
  /-- Fixed facility opening cost vector on candidate leader nodes `N0`. -/
  cz : EuclideanSpace ℝ {n : ιN // n ∈ N0}
  /-- Unit production cost vector on candidate leader nodes `N0`. -/
  cq : EuclideanSpace ℝ {n : ιN // n ∈ N0}
  /-- Upper production capacity vector at candidate leader nodes `N0`. -/
  qbar : EuclideanSpace ℝ {n : ιN // n ∈ N0}
  /-- Aggregate leader production capacity budget across all facilities. -/
  qMax : ℝ
  /-- Nonnegativity of nodal facility production capacities `qbar`. -/
  hqbar : ∀ i, 0 ≤ qbar i
  /-- Nonnegativity of the aggregate production capacity budget `qMax`. -/
  hqMax : 0 ≤ qMax
  /-- Inverse arc flow cost operator `α(f)`. -/
  alpha : EuclideanSpace ℝ ιA → EuclideanSpace ℝ ιA
  /-- Inverse nodal demand price operator `β(D)`. -/
  beta : EuclideanSpace ℝ ιD → EuclideanSpace ℝ ιD
  /-- Inverse nodal supply cost operator `γ(S)`. -/
  gamma : EuclideanSpace ℝ ιS → EuclideanSpace ℝ ιS
variable {ιN ιA ιD ιS : Type*}
/-- Continuous leader relaxation set `{(z, q) | 0 ≤ q ≤ q̄ z, ∑ q_i ≤ Q_max}`. -/
def eflClosedLeaderSet {ιN₀ : Type*} [Fintype ιN₀] (qbar : EuclideanSpace ℝ ιN₀) (qMax : ℝ) :
    Set (EuclideanSpace ℝ ιN₀ × EuclideanSpace ℝ ιN₀) :=
  {p | (∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ qbar i * p.1 i) ∧ (∑ i, p.2 i ≤ qMax)}
@[simp] theorem mem_eflClosedLeaderSet_iff {ιN₀ : Type*} [Fintype ιN₀]
    {qbar : EuclideanSpace ℝ ιN₀} {qMax : ℝ} {z q : EuclideanSpace ℝ ιN₀} :
    (z, q) ∈ eflClosedLeaderSet qbar qMax ↔
      (∀ i, 0 ≤ q i ∧ q i ≤ qbar i * z i) ∧ (∑ i, q i ≤ qMax) := by rfl
/-- Closedness of the continuous leader relaxation set `eflClosedLeaderSet qbar qMax`. -/
theorem isClosed_eflClosedLeaderSet {ιN₀ : Type*} [Fintype ιN₀]
    (qbar : EuclideanSpace ℝ ιN₀) (qMax : ℝ) : IsClosed (eflClosedLeaderSet qbar qMax) := by
  have hc (i : ιN₀) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  rw [show eflClosedLeaderSet qbar qMax = (⋂ i : ιN₀, ({p | 0 ≤ p.2 i} ∩
      {p | p.2 i ≤ qbar i * p.1 i})) ∩ {p | ⟪p.2, WithLp.toLp 2 (fun _ ↦ (1 : ℝ))⟫_ℝ ≤ qMax} by
    ext p; simp [eflClosedLeaderSet, PiLp.inner_apply]]
  exact (isClosed_iInter fun i ↦
    (isClosed_le continuous_const ((hc i).comp continuous_snd)).inter
      (isClosed_le ((hc i).comp continuous_snd)
        (continuous_const.mul ((hc i).comp continuous_fst)))).inter
    (isClosed_le (continuous_snd.inner continuous_const) continuous_const)
/-- Convexity of the continuous leader relaxation set `eflClosedLeaderSet qbar qMax`. -/
theorem convex_eflClosedLeaderSet {ιN₀ : Type*} [Fintype ιN₀]
    (qbar : EuclideanSpace ℝ ιN₀) (qMax : ℝ) : Convex ℝ (eflClosedLeaderSet qbar qMax) := by
  intro p₁ ⟨h1c, h1s⟩ p₂ ⟨h2c, h2s⟩ a b ha hb hab
  refine ⟨fun i ↦ ⟨add_nonneg (mul_nonneg ha (h1c i).1) (mul_nonneg hb (h2c i).1), by
    change a * p₁.2 i + b * p₂.2 i ≤ qbar i * (a * p₁.1 i + b * p₂.1 i)
    nlinarith [(h1c i).2, (h2c i).2]⟩, ?_⟩
  change ∑ i, (a * p₁.2 i + b * p₂.2 i) ≤ qMax
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hq : a * qMax + b * qMax = qMax := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left h1s ha, mul_le_mul_of_nonneg_left h2s hb]
/-- Merged nodal equilibrium price vector `π : ιN → ℝ` from `π₀` on `N₀` and `π₁` on `N₁`. -/
def EFLNetwork.mergedPrice (P : EFLNetwork ιN ιA ιD ιS) [DecidablePred (· ∈ P.N0)]
    (π0 : EuclideanSpace ℝ {n : ιN // n ∈ P.N0}) (π1 : EuclideanSpace ℝ {n : ιN // n ∉ P.N0})
    (n : ιN) : ℝ := if hn : n ∈ P.N0 then π0 ⟨n, hn⟩ else π1 ⟨n, hn⟩
@[simp] theorem EFLNetwork.mergedPrice_of_mem (P : EFLNetwork ιN ιA ιD ιS)
    [DecidablePred (· ∈ P.N0)] (π0 : EuclideanSpace ℝ {n : ιN // n ∈ P.N0})
    (π1 : EuclideanSpace ℝ {n : ιN // n ∉ P.N0}) {n : ιN} (hn : n ∈ P.N0) :
    P.mergedPrice π0 π1 n = π0 ⟨n, hn⟩ := by simp [mergedPrice, hn]
@[simp] theorem EFLNetwork.mergedPrice_of_notMem (P : EFLNetwork ιN ιA ιD ιS)
    [DecidablePred (· ∈ P.N0)] (π0 : EuclideanSpace ℝ {n : ιN // n ∈ P.N0})
    (π1 : EuclideanSpace ℝ {n : ιN // n ∉ P.N0}) {n : ιN} (hn : n ∉ P.N0) :
    P.mergedPrice π0 π1 n = π1 ⟨n, hn⟩ := by simp [mergedPrice, hn]
section NetworkMatrices
variable [DecidableEq ιN] (P : EFLNetwork ιN ιA ιD ιS)
/-- Leader-node block `I_{0,f}` of `I_f`. -/
def EFLNetwork.I0f : Matrix {n : ιN // n ∈ P.N0} ιA ℝ :=
  (eflNodeArcMatrix P.fromNode P.toNode).submatrix Subtype.val id
/-- Non-leader-node block `I_{1,f}` of `I_f`. -/
def EFLNetwork.I1f : Matrix {n : ιN // n ∉ P.N0} ιA ℝ :=
  (eflNodeArcMatrix P.fromNode P.toNode).submatrix Subtype.val id
/-- Leader-node block `I_{0,D}` of `I_D`. -/
def EFLNetwork.I0D : Matrix {n : ιN // n ∈ P.N0} ιD ℝ :=
  (ElectricalNetwork.assignmentMatrix P.locD).submatrix Subtype.val id
/-- Non-leader-node block `I_{1,D}` of `I_D`. -/
def EFLNetwork.I1D : Matrix {n : ιN // n ∉ P.N0} ιD ℝ :=
  (ElectricalNetwork.assignmentMatrix P.locD).submatrix Subtype.val id
/-- Leader-node block `I_{0,S}` of `I_S`. -/
def EFLNetwork.I0S : Matrix {n : ιN // n ∈ P.N0} ιS ℝ :=
  (ElectricalNetwork.assignmentMatrix P.locS).submatrix Subtype.val id
/-- Non-leader-node block `I_{1,S}` of `I_S`. -/
def EFLNetwork.I1S : Matrix {n : ιN // n ∉ P.N0} ιS ℝ :=
  (ElectricalNetwork.assignmentMatrix P.locS).submatrix Subtype.val id
variable (π0 : EuclideanSpace ℝ {n : ιN // n ∈ P.N0})
  (π1 : EuclideanSpace ℝ {n : ιN // n ∉ P.N0})
private theorem efl_transpose_sum_eq [Fintype ιN] {ι : Type*} (M : Matrix ιN ι ℝ) (j : ι) :
    (matVec (M.submatrix Subtype.val id)ᵀ π0 +
      matVec (M.submatrix Subtype.val id)ᵀ π1) j = (Mᵀ *ᵥ P.mergedPrice π0 π1) j := by
  simp only [PiLp.add_apply, matVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun n ↦ n ∈ P.N0)
    (fun n ↦ M n j * P.mergedPrice π0 π1 n)]
  congr 1 <;> refine Finset.sum_congr (by convert rfl) fun ⟨n, hn⟩ _ ↦ by simp [hn]
/-- Sum of leader and non-leader transpose flow-incidence actions equals the merged nodal price
difference across arc `a`. -/
theorem EFLNetwork.add_matVec_If_transpose [Fintype ιN] (a : ιA) :
    (matVec P.I0fᵀ π0 + matVec P.I1fᵀ π1) a =
      P.mergedPrice π0 π1 (P.fromNode a) - P.mergedPrice π0 π1 (P.toNode a) :=
  (efl_transpose_sum_eq P π0 π1 _ a).trans (eflNodeArcMatrix_transpose_mulVec_apply _ _ _ a)
/-- Sum of leader and non-leader transpose demand-incidence actions evaluates the merged nodal
price at demand location `P.locD d`. -/
theorem EFLNetwork.add_matVec_ID_transpose [Fintype ιN] (d : ιD) :
    (matVec P.I0Dᵀ π0 + matVec P.I1Dᵀ π1) d = P.mergedPrice π0 π1 (P.locD d) :=
  (efl_transpose_sum_eq P π0 π1 _ d).trans
    (ElectricalNetwork.assignmentMatrix_transpose_mulVec_apply _ _ d)
/-- Sum of leader and non-leader transpose supply-incidence actions evaluates the merged nodal
price at supply location `P.locS s`. -/
theorem EFLNetwork.add_matVec_IS_transpose [Fintype ιN] (s : ιS) :
    (matVec P.I0Sᵀ π0 + matVec P.I1Sᵀ π1) s = P.mergedPrice π0 π1 (P.locS s) :=
  (efl_transpose_sum_eq P π0 π1 _ s).trans
    (ElectricalNetwork.assignmentMatrix_transpose_mulVec_apply _ _ s)
end NetworkMatrices
/-- Combined monotone operator `Φ(f, D, S) = (α(f), -β(D), γ(S))` for the EFL follower VI. -/
def EFLNetwork.phi (P : EFLNetwork ιN ιA ιD ιS) :
    EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS) → EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS) :=
  fun y ↦ eflPack (P.alpha (eflFlow y)) (-P.beta (eflDemand y)) (P.gamma (eflSupply y))
@[simp] theorem EFLNetwork.eflFlow_phi (P : EFLNetwork ιN ιA ιD ιS) (y) :
    eflFlow (P.phi y) = P.alpha (eflFlow y) := by simp [EFLNetwork.phi]
@[simp] theorem EFLNetwork.eflDemand_phi (P : EFLNetwork ιN ιA ιD ιS) (y) :
    eflDemand (P.phi y) = -P.beta (eflDemand y) := by simp [EFLNetwork.phi]
@[simp] theorem EFLNetwork.eflSupply_phi (P : EFLNetwork ιN ιA ιD ιS) (y) :
    eflSupply (P.phi y) = P.gamma (eflSupply y) := by simp [EFLNetwork.phi]
/-- Canonical embedding of an `EFLNetwork` into `BilevelSPEProblem`. -/
def EFLNetwork.toBilevelSPEProblem [DecidableEq ιN] (P : EFLNetwork ιN ιA ιD ιS) :
    BilevelSPEProblem {n : ιN // n ∈ P.N0} {n : ιN // n ∈ P.N0} {n : ιN // n ∉ P.N0}
      (ιA ⊕ ιD ⊕ ιS) (Fin 0) where
  closedLeaderSet := eflClosedLeaderSet P.qbar P.qMax
  isClosed_closedLeaderSet := isClosed_eflClosedLeaderSet P.qbar P.qMax
  convex_closedLeaderSet := convex_eflClosedLeaderSet P.qbar P.qMax
  intZ := Set.univ; intX := ∅; cz := P.cz; cx := P.cq
  zbar := WithLp.toLp 2 (fun _ ↦ 1); xbar := P.qbar
  G0 := eflBlockMatrix P.I0f P.I0D P.I0S; G1 := eflBlockMatrix P.I1f P.I1D P.I1S
  H0 := 0; H1 := 0; h0 := 0; h1 := 0; ybar := fun _ ↦ ⊤; wbar := Fin.elim0; phi := P.phi
private def eflCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (ha : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ c : ℝ, ∀ x, f (c • x) = c • f x) : E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap { toFun := f, map_add' := ha, map_smul' := hs }
private theorem eflCLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (ha : ∀ x y, f (x + y) = f x + f y) (hs : ∀ c : ℝ, ∀ x, f (c • x) = c • f x) (x : E) :
    eflCLM f ha hs x = f x := by rfl
private theorem mono_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → E} (hg : IsStrictlyMonotonePhi g) (x y : E) : 0 ≤ ⟪g x - g y, x - y⟫_ℝ := by
  by_cases h : x = y <;> [simp [h]; exact (isStrictlyMonotonePhi_iff.mp hg _ _ h).le]
private theorem inner_nonneg_of_nonneg {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) : 0 ≤ ⟪u, v⟫_ℝ := by
  rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun i _ ↦ by simpa using mul_nonneg (hv i) (hu i)

section ModelTheorems
variable [DecidableEq ιN] (P : EFLNetwork ιN ιA ιD ιS)
@[simp] theorem EFLNetwork.toBilevelSPEProblem_cz : P.toBilevelSPEProblem.cz = P.cz := by rfl
@[simp] theorem EFLNetwork.toBilevelSPEProblem_cx : P.toBilevelSPEProblem.cx = P.cq := by rfl
@[simp] theorem EFLNetwork.toBilevelSPEProblem_h0 : P.toBilevelSPEProblem.h0 = 0 := by rfl
@[simp] theorem EFLNetwork.toBilevelSPEProblem_h1 : P.toBilevelSPEProblem.h1 = 0 := by rfl
@[simp] theorem EFLNetwork.toBilevelSPEProblem_phi : P.toBilevelSPEProblem.phi = P.phi := by rfl
/-- Characterization of leader feasibility for `P.toBilevelSPEProblem` in terms of capacity and
binary location constraints. -/
theorem EFLNetwork.isLeaderFeasible_iff {z q : EuclideanSpace ℝ {n : ιN // n ∈ P.N0}} :
    P.toBilevelSPEProblem.IsLeaderFeasible z q ↔
      (∀ i, 0 ≤ q i ∧ q i ≤ P.qbar i * z i) ∧ (∀ i, z i = 0 ∨ z i = 1) ∧
        (∑ i, q i ≤ P.qMax) := by
  rw [BilevelSPEProblem.isLeaderFeasible_iff, BilevelSPEProblem.isLeaderRelaxedFeasible_iff,
    isMixedIntSet_iff, isMixedIntSet_iff]
  dsimp only [EFLNetwork.toBilevelSPEProblem, mem_eflClosedLeaderSet_iff]
  refine ⟨fun ⟨⟨⟨hqz, hqs⟩, hzb, _⟩, hzint, _⟩ ↦ ⟨hqz, fun i ↦ ?_, hqs⟩,
    fun ⟨hqz, hzb, hqs⟩ ↦ ⟨⟨⟨hqz, hqs⟩, fun i ↦ by rcases hzb i with h | h <;> simp [h],
      fun i ↦ ⟨(hqz i).1, ?_⟩⟩, fun i _ ↦ ?_, fun _ hj ↦ False.elim hj⟩⟩
  · obtain ⟨k, hk⟩ := hzint i (Set.mem_univ i)
    have : (0 : ℤ) ≤ k ∧ k ≤ 1 :=
      ⟨by exact_mod_cast hk ▸ (hzb i).1, by exact_mod_cast hk ▸ (hzb i).2⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [hk]
  · rcases hzb i with h | h
    · exact le_trans (by simpa [h] using (hqz i).2) (P.hqbar i)
    · simpa [h] using (hqz i).2
  · rcases hzb i with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
/-- Single-level KKT leader objective `⟪π₀ - cq, q⟫_ℝ - ⟪cz, z⟫_ℝ` for
`P.toBilevelSPEProblem`. -/
theorem EFLNetwork.leaderObj_toBilevelSPEProblem
    (z q π0 : EuclideanSpace ℝ {n : ιN // n ∈ P.N0}) :
    P.toBilevelSPEProblem.leaderObj z q π0 = ⟪π0 - P.cq, q⟫_ℝ - ⟪P.cz, z⟫_ℝ := by
  rw [BilevelSPEProblem.leaderObj_apply, inner_sub_left]; rfl

variable [Fintype ιA] [Fintype ιD] [Fintype ιS]
/-- Lower-level network flow feasible set `Ω(q)` of nonnegative `(f, D, S)` satisfying nodal
balance at leader and non-leader nodes. -/
def EFLNetwork.eflFollowerSet (q : EuclideanSpace ℝ {n : ιN // n ∈ P.N0}) :
    Set (EuclideanSpace ℝ ιA × EuclideanSpace ℝ ιD × EuclideanSpace ℝ ιS) :=
  {p | matVec P.I0f p.1 + matVec P.I0D p.2.1 - matVec P.I0S p.2.2 - q = 0 ∧
       matVec P.I1f p.1 + matVec P.I1D p.2.1 - matVec P.I1S p.2.2 = 0 ∧
       (∀ a, 0 ≤ p.1 a) ∧ (∀ d, 0 ≤ p.2.1 d) ∧ (∀ s, 0 ≤ p.2.2 s)}
/-- Direct network formulation of the EFL follower variational inequality on
`P.eflFollowerSet q`. -/
def EFLNetwork.IsEFLFollowerVISol (q : EuclideanSpace ℝ {n : ιN // n ∈ P.N0})
    (f : EuclideanSpace ℝ ιA) (D : EuclideanSpace ℝ ιD) (S : EuclideanSpace ℝ ιS) : Prop :=
  (f, D, S) ∈ P.eflFollowerSet q ∧
    ∀ f' D' S', (f', D', S') ∈ P.eflFollowerSet q →
      0 ≤ ⟪P.alpha f, f' - f⟫_ℝ - ⟪P.beta D, D' - D⟫_ℝ + ⟪P.gamma S, S' - S⟫_ℝ
/-- Explicit single-level KKT feasibility predicate for the EFL bilevel program. -/
def EFLNetwork.IsEFLSingleLevelFeasible [Fintype ιN]
    (z q π0 : EuclideanSpace ℝ {n : ιN // n ∈ P.N0})
    (f : EuclideanSpace ℝ ιA) (D : EuclideanSpace ℝ ιD) (S : EuclideanSpace ℝ ιS)
    (π1 : EuclideanSpace ℝ {n : ιN // n ∉ P.N0}) (μf : EuclideanSpace ℝ ιA)
    (μD : EuclideanSpace ℝ ιD) (μS : EuclideanSpace ℝ ιS) : Prop :=
  P.toBilevelSPEProblem.IsLeaderFeasible z q ∧ (∀ i, 0 ≤ π0 i) ∧ (∀ j, 0 ≤ π1 j) ∧
    (f, D, S) ∈ P.eflFollowerSet q ∧ (∀ a, 0 ≤ μf a) ∧ (∀ d, 0 ≤ μD d) ∧ (∀ s, 0 ≤ μS s) ∧
    P.alpha f + matVec P.I0fᵀ π0 + matVec P.I1fᵀ π1 - μf = 0 ∧
    -P.beta D + matVec P.I0Dᵀ π0 + matVec P.I1Dᵀ π1 - μD = 0 ∧
    P.gamma S - matVec P.I0Sᵀ π0 - matVec P.I1Sᵀ π1 - μS = 0 ∧
    ⟪f, μf⟫_ℝ = 0 ∧ ⟪D, μD⟫_ℝ = 0 ∧ ⟪S, μS⟫_ℝ = 0
/-- Symmetric Jacobian property of `P.toBilevelSPEProblem.phi` under symmetric-Jacobian
assumptions on `P.alpha`, `P.beta`, and `P.gamma`. -/
theorem hasSymmetricJacobian_toBilevelSPEProblem
    (hα : HasSymmetricJacobian P.alpha) (hβ : HasSymmetricJacobian P.beta)
    (hγ : HasSymmetricJacobian P.gamma) : HasSymmetricJacobian P.toBilevelSPEProblem.phi := by
  rw [EFLNetwork.toBilevelSPEProblem_phi, hasSymmetricJacobian_iff]
  rw [hasSymmetricJacobian_iff] at hα hβ hγ
  let fC := eflCLM (eflFlow (ιA := ιA) (ιD := ιD) (ιS := ιS)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let dC := eflCLM (eflDemand (ιA := ιA) (ιD := ιD) (ιS := ιS)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let sC := eflCLM (eflSupply (ιA := ιA) (ιD := ιD) (ιS := ιS)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let i1 := eflCLM (fun f : EuclideanSpace ℝ ιA ↦ eflPack f (0 : EuclideanSpace ℝ ιD)
    (0 : EuclideanSpace ℝ ιS)) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  let i2 := eflCLM (fun D : EuclideanSpace ℝ ιD ↦ eflPack (0 : EuclideanSpace ℝ ιA) D
    (0 : EuclideanSpace ℝ ιS)) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  let i3 := eflCLM (fun S : EuclideanSpace ℝ ιS ↦ eflPack (0 : EuclideanSpace ℝ ιA)
    (0 : EuclideanSpace ℝ ιD) S) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hfC (w) : fC w = eflFlow w := eflCLM_apply _ _ _ _
  have hdC (w) : dC w = eflDemand w := eflCLM_apply _ _ _ _
  have hsC (w) : sC w = eflSupply w := eflCLM_apply _ _ _ _
  have hi1 (f) : i1 f = eflPack f 0 0 := eflCLM_apply _ _ _ _
  have hi2 (D) : i2 D = eflPack 0 D 0 := eflCLM_apply _ _ _ _
  have hi3 (S) : i3 S = eflPack 0 0 S := eflCLM_apply _ _ _ _
  have hrep :
      P.phi = fun y ↦ i1 (P.alpha (fC y)) + i2 (-P.beta (dC y)) + i3 (P.gamma (sC y)) := by
    ext y x; rcases x with _ | (_ | _) <;> simp [EFLNetwork.phi, hfC, hdC, hsC, hi1, hi2, hi3]
  refine ⟨hrep ▸ ((i1.contDiff.comp (hα.1.comp fC.contDiff)).add
      (i2.contDiff.comp (hβ.1.comp dC.contDiff).neg)).add
      (i3.contDiff.comp (hγ.1.comp sC.contDiff)), fun y u v ↦ ?_⟩
  let L := i1.comp ((fderiv ℝ P.alpha (eflFlow y)).comp fC) +
    i2.comp ((-(fderiv ℝ P.beta (eflDemand y))).comp dC) +
    i3.comp ((fderiv ℝ P.gamma (eflSupply y)).comp sC)
  have hfd : HasFDerivAt P.phi L y := by
    rw [hrep]
    exact ((i1.hasFDerivAt.comp y ((hα.1.differentiable one_ne_zero _).hasFDerivAt.comp y
      fC.hasFDerivAt)).add (i2.hasFDerivAt.comp y
      ((hβ.1.differentiable one_ne_zero _).hasFDerivAt.neg.comp y dC.hasFDerivAt))).add
      (i3.hasFDerivAt.comp y
        ((hγ.1.differentiable one_ne_zero _).hasFDerivAt.comp y sC.hasFDerivAt))
  have hl (w) : eflFlow (L w) = fderiv ℝ P.alpha (eflFlow y) (eflFlow w) ∧
      eflDemand (L w) = -(fderiv ℝ P.beta (eflDemand y) (eflDemand w)) ∧
      eflSupply (L w) = fderiv ℝ P.gamma (eflSupply y) (eflSupply w) := by
    refine ⟨?_, ?_, ?_⟩ <;> ext _ <;> simp [L, hfC, hdC, hsC, hi1, hi2, hi3]
  rw [hfd.fderiv, inner_eq_efl_split (L u) v, inner_eq_efl_split u (L v), (hl u).1, (hl u).2.1,
    (hl u).2.2, (hl v).1, (hl v).2.1, (hl v).2.2, inner_neg_left, inner_neg_right, hα.2 _ _ _,
    hβ.2 _ _ _, hγ.2 _ _ _]
/-- Global strict monotonicity of `P.toBilevelSPEProblem.phi` when `P.alpha`, `-P.beta`, and
`P.gamma` are strictly monotone. -/
theorem isStrictlyMonotonePhi_toBilevelSPEProblem
    (hα : IsStrictlyMonotonePhi P.alpha) (hβ : IsStrictlyMonotonePhi (fun D ↦ -P.beta D))
    (hγ : IsStrictlyMonotonePhi P.gamma) : IsStrictlyMonotonePhi P.toBilevelSPEProblem.phi := by
  rw [EFLNetwork.toBilevelSPEProblem_phi, isStrictlyMonotonePhi_iff]; intro y₁ y₂ hne
  have hs : ⟪P.phi y₁ - P.phi y₂, y₁ - y₂⟫_ℝ =
      ⟪P.alpha (eflFlow y₁) - P.alpha (eflFlow y₂), eflFlow y₁ - eflFlow y₂⟫_ℝ +
      ⟪(-P.beta (eflDemand y₁)) - (-P.beta (eflDemand y₂)), eflDemand y₁ - eflDemand y₂⟫_ℝ +
      ⟪P.gamma (eflSupply y₁) - P.gamma (eflSupply y₂), eflSupply y₁ - eflSupply y₂⟫_ℝ := by
    rw [inner_eq_efl_split (P.phi y₁ - P.phi y₂) (y₁ - y₂)]; rfl
  have h1 := mono_nonneg hα (eflFlow y₁) (eflFlow y₂)
  have h2 := mono_nonneg hβ (eflDemand y₁) (eflDemand y₂)
  have h3 := mono_nonneg hγ (eflSupply y₁) (eflSupply y₂)
  by_cases hf : eflFlow y₁ ≠ eflFlow y₂; · linarith [isStrictlyMonotonePhi_iff.mp hα _ _ hf]
  by_cases hd : eflDemand y₁ ≠ eflDemand y₂; · linarith [isStrictlyMonotonePhi_iff.mp hβ _ _ hd]
  have hsn : eflSupply y₁ ≠ eflSupply y₂ := fun hs' ↦ hne (by
    rw [← eflPack_unpack y₁, ← eflPack_unpack y₂, not_ne_iff.mp hf, not_ne_iff.mp hd, hs'])
  linarith [isStrictlyMonotonePhi_iff.mp hγ _ _ hsn]
/-- Membership in `P.toBilevelSPEProblem.followerSet q` corresponds to membership of
`(eflFlow y, eflDemand y, eflSupply y)` in `P.eflFollowerSet q`. -/
theorem EFLNetwork.mem_followerSet_toBilevelSPEProblem_iff
    {q : EuclideanSpace ℝ {n : ιN // n ∈ P.N0}} {y : EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS)}
    {w : EuclideanSpace ℝ (Fin 0)} : (y, w) ∈ P.toBilevelSPEProblem.followerSet q ↔
      (eflFlow y, eflDemand y, eflSupply y) ∈ P.eflFollowerSet q := by
  rw [BilevelSPEProblem.mem_followerSet_iff, show w = 0 from by ext i; exact Fin.elim0 i]
  dsimp only [EFLNetwork.toBilevelSPEProblem, eflFollowerSet]
  rw [matVec_eflBlockMatrix, matVec_eflBlockMatrix,
    show matVec (0 : Matrix {n : ιN // n ∈ P.N0} (Fin 0) ℝ) 0 = 0 from by ext; simp,
    show matVec (0 : Matrix {n : ιN // n ∉ P.N0} (Fin 0) ℝ) 0 = 0 from by ext; simp,
    add_zero, add_zero]
  refine ⟨fun ⟨h0, h1, hy, _⟩ ↦ ⟨h0, h1, fun a ↦ (hy (.inl a)).1,
    fun d ↦ (hy (.inr (.inl d))).1, fun s ↦ (hy (.inr (.inr s))).1⟩,
    fun ⟨h0, h1, hf, hD, hS⟩ ↦ ⟨h0, h1, fun j ↦ ?_, fun j ↦ Fin.elim0 j⟩⟩
  rcases j with a | (d | s) <;>
    [exact ⟨hf a, le_top⟩; exact ⟨hD d, le_top⟩; exact ⟨hS s, le_top⟩]
/-- Equivalence between `P.toBilevelSPEProblem.IsFollowerVISol` and
`P.IsEFLFollowerVISol`. -/
theorem EFLNetwork.isFollowerVISol_toBilevelSPEProblem_iff
    {q : EuclideanSpace ℝ {n : ιN // n ∈ P.N0}} {y : EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS)}
    {w : EuclideanSpace ℝ (Fin 0)} : P.toBilevelSPEProblem.IsFollowerVISol q y w ↔
      P.IsEFLFollowerVISol q (eflFlow y) (eflDemand y) (eflSupply y) := by
  have hsub (z z' : EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS)) : ⟪P.phi z, z' - z⟫_ℝ =
      ⟪P.alpha (eflFlow z), eflFlow z' - eflFlow z⟫_ℝ -
        ⟪P.beta (eflDemand z), eflDemand z' - eflDemand z⟫_ℝ +
        ⟪P.gamma (eflSupply z), eflSupply z' - eflSupply z⟫_ℝ := by
    rw [inner_eq_efl_split (P.phi z) (z' - z), P.eflFlow_phi, P.eflDemand_phi, P.eflSupply_phi,
      inner_neg_left]; rfl
  rw [BilevelSPEProblem.isFollowerVISol_iff, P.mem_followerSet_toBilevelSPEProblem_iff,
    IsEFLFollowerVISol]
  refine and_congr_right fun _ ↦ ⟨fun h f' D' S' hm ↦ ?_, fun h y' hy' ↦ ?_⟩
  · have hvi := h (eflPack f' D' S') (P.toBilevelSPEProblem.mem_followerProjY_iff.mpr
      ⟨0, P.mem_followerSet_toBilevelSPEProblem_iff.mpr (by simpa using hm)⟩)
    rwa [EFLNetwork.toBilevelSPEProblem_phi, hsub, eflFlow_eflPack, eflDemand_eflPack,
      eflSupply_eflPack] at hvi
  · obtain ⟨_, hyw'⟩ := P.toBilevelSPEProblem.mem_followerProjY_iff.mp hy'
    rw [EFLNetwork.toBilevelSPEProblem_phi, hsub]
    exact h _ _ _ (P.mem_followerSet_toBilevelSPEProblem_iff.mp hyw')
omit [Fintype ιA] [Fintype ιD] [Fintype ιS] in
private theorem efl_stat_iff [Fintype ιN] (π0 : EuclideanSpace ℝ {n : ιN // n ∈ P.N0})
    (π1 : EuclideanSpace ℝ {n : ιN // n ∉ P.N0}) (y μy : EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS)) :
    P.phi y + matVec P.toBilevelSPEProblem.G0ᵀ π0 + matVec P.toBilevelSPEProblem.G1ᵀ π1 -
        μy = 0 ↔
      P.alpha (eflFlow y) + matVec P.I0fᵀ π0 + matVec P.I1fᵀ π1 - eflFlow μy = 0 ∧
      -P.beta (eflDemand y) + matVec P.I0Dᵀ π0 + matVec P.I1Dᵀ π1 - eflDemand μy = 0 ∧
      P.gamma (eflSupply y) - matVec P.I0Sᵀ π0 - matVec P.I1Sᵀ π1 - eflSupply μy = 0 := by
  simp only [EFLNetwork.toBilevelSPEProblem, matVec_eflBlockMatrix_transpose, PiLp.ext_iff,
    PiLp.zero_apply, PiLp.add_apply, PiLp.neg_apply, EFLNetwork.phi, eflPack_inl,
    eflPack_inr_inl, eflPack_inr_inr, eflFlow_apply, eflDemand_apply, eflSupply_apply, Sum.forall,
    sub_eq_add_neg, add_assoc]
/-- Equivalence between `P.toBilevelSPEProblem.IsSingleLevelFeasible` and
`P.IsEFLSingleLevelFeasible`. -/
theorem EFLNetwork.isSingleLevelFeasible_toBilevelSPEProblem_iff [Fintype ιN]
    {z q π0 : EuclideanSpace ℝ {n : ιN // n ∈ P.N0}}
    {y μy θy : EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS)} {w μw θw : EuclideanSpace ℝ (Fin 0)}
    {π1 : EuclideanSpace ℝ {n : ιN // n ∉ P.N0}} :
    P.toBilevelSPEProblem.IsSingleLevelFeasible z q y w π0 π1 μy θy μw θw ↔
      θy = 0 ∧ P.IsEFLSingleLevelFeasible z q π0 (eflFlow y) (eflDemand y) (eflSupply y) π1
        (eflFlow μy) (eflDemand μy) (eflSupply μy) := by
  rw [BilevelSPEProblem.isSingleLevelFeasible_iff, BilevelSPEProblem.isFollowerKKT_iff,
    BilevelSPEProblem.isFollowerRelaxedKKT_iff, P.mem_followerSet_toBilevelSPEProblem_iff,
    isFiniteBoundMultiplier_iff, isFiniteBoundMultiplier_iff, IsEFLSingleLevelFeasible]
  constructor
  · rintro ⟨hzq, hπ0, hπ1, ⟨hfol, hμy, _, hθy, _, hstY, _⟩, hcy, _, _, _⟩
    have hθ0 : θy = 0 := by ext j; exact hθy.2 j rfl
    obtain ⟨hf, hD, hS⟩ := (efl_stat_iff P π0 π1 y μy).mp (by rwa [hθ0, add_zero] at hstY)
    have h1 := inner_nonneg_of_nonneg (eflFlow y) (eflFlow μy) hfol.2.2.1 (fun a ↦ hμy (.inl a))
    have h2 := inner_nonneg_of_nonneg (eflDemand y) (eflDemand μy) hfol.2.2.2.1
      (fun d ↦ hμy (.inr (.inl d)))
    have h3 := inner_nonneg_of_nonneg (eflSupply y) (eflSupply μy) hfol.2.2.2.2
      (fun s ↦ hμy (.inr (.inr s)))
    have hcs : ⟪eflFlow y, eflFlow μy⟫_ℝ + ⟪eflDemand y, eflDemand μy⟫_ℝ +
        ⟪eflSupply y, eflSupply μy⟫_ℝ = 0 := by simpa [inner_eq_efl_split] using hcy
    exact ⟨hθ0, hzq, hπ0, hπ1, hfol, fun a ↦ hμy (.inl a), fun d ↦ hμy (.inr (.inl d)),
      fun s ↦ hμy (.inr (.inr s)), hf, hD, hS, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, hzq, hπ0, hπ1, hfol, hμf, hμD, hμS, hf, hD, hS, hcf, hcD, hcS⟩
    refine ⟨hzq, hπ0, hπ1, ⟨hfol, fun j ↦ ?_, fun j ↦ Fin.elim0 j,
      ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩, ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩,
      by rw [add_zero]; exact (efl_stat_iff P π0 π1 y μy).mpr ⟨hf, hD, hS⟩,
      by ext j; exact Fin.elim0 j⟩, by rw [inner_eq_efl_split, hcf, hcD, hcS]; norm_num, by simp,
      by rw [PiLp.inner_apply, Fin.sum_univ_zero], by simp⟩
    rcases j with a | (d | s) <;> [exact hμf a; exact hμD d; exact hμS s]
/-- Explicit duality-based single-level objective of `P.toBilevelSPEProblem` with zero auxiliary
dual multipliers. -/
theorem EFLNetwork.dualFormulationObj_toBilevelSPEProblem [Fintype ιN]
    (z q π0 : EuclideanSpace ℝ {n : ιN // n ∈ P.N0}) (π1 : EuclideanSpace ℝ {n : ιN // n ∉ P.N0})
    (y : EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS)) :
    P.toBilevelSPEProblem.dualFormulationObj z q y π0 π1 0 0 =
      -⟪P.alpha (eflFlow y), eflFlow y⟫_ℝ + ⟪P.beta (eflDemand y), eflDemand y⟫_ℝ -
        ⟪P.gamma (eflSupply y), eflSupply y⟫_ℝ - ⟪P.cq, q⟫_ℝ - ⟪P.cz, z⟫_ℝ := by
  rw [BilevelSPEProblem.dualFormulationObj_apply, P.toBilevelSPEProblem_h0,
    P.toBilevelSPEProblem_h1, P.toBilevelSPEProblem_phi, P.toBilevelSPEProblem_cx,
    P.toBilevelSPEProblem_cz, inner_eq_efl_split (P.phi y) y]; simp [inner_neg_left]; ring
/-- Exact equivalence `dualOptVal = kktOptVal = bilevelOptVal` for `P.toBilevelSPEProblem` when
`P.alpha`, `-P.beta`, and `P.gamma` have symmetric Jacobians and are strictly monotone. -/
theorem EFLNetwork.dualOptVal_eq_kktOptVal_eq_bilevelOptVal [Fintype ιN]
    (hα : HasSymmetricJacobian P.alpha) (hβ : HasSymmetricJacobian P.beta)
    (hγ : HasSymmetricJacobian P.gamma) (hαs : IsStrictlyMonotonePhi P.alpha)
    (hβs : IsStrictlyMonotonePhi (fun D ↦ -P.beta D)) (hγs : IsStrictlyMonotonePhi P.gamma) :
    P.toBilevelSPEProblem.dualOptVal = P.toBilevelSPEProblem.kktOptVal ∧
      P.toBilevelSPEProblem.kktOptVal = P.toBilevelSPEProblem.bilevelOptVal :=
  ⟨P.toBilevelSPEProblem.dualOptVal_eq_kktOptVal,
    P.toBilevelSPEProblem.kktOptVal_eq_bilevelOptVal
      (hasSymmetricJacobian_toBilevelSPEProblem P hα hβ hγ)
      (isStrictlyMonotonePhi_toBilevelSPEProblem P hαs hβs hγs)⟩
end ModelTheorems
end EFLModel

/-! ### 3. Affine Diagonal Specialization -/
section AffineEFL
variable {ιN ιA ιD ιS : Type*}
/-- Diagonal affine flow cost operator `α(f) = α₁ ⊙ f + α₀`. -/
def eflAffineAlpha (α₁ α₀ f : EuclideanSpace ℝ ιA) : EuclideanSpace ℝ ιA :=
  WithLp.toLp 2 (fun a ↦ α₁ a * f a + α₀ a)
/-- Diagonal affine demand benefit operator `β(D) = -β₁ ⊙ D + β₀`. -/
def eflAffineBeta (β₁ β₀ D : EuclideanSpace ℝ ιD) : EuclideanSpace ℝ ιD :=
  WithLp.toLp 2 (fun d ↦ -(β₁ d) * D d + β₀ d)
/-- Diagonal affine supply cost operator `γ(S) = γ₁ ⊙ S + γ₀`. -/
def eflAffineGamma (γ₁ γ₀ S : EuclideanSpace ℝ ιS) : EuclideanSpace ℝ ιS :=
  WithLp.toLp 2 (fun s ↦ γ₁ s * S s + γ₀ s)
@[simp] theorem eflAffineAlpha_apply (α₁ α₀ f : EuclideanSpace ℝ ιA) (a : ιA) :
    eflAffineAlpha α₁ α₀ f a = α₁ a * f a + α₀ a := by rfl
@[simp] theorem eflAffineBeta_apply (β₁ β₀ D : EuclideanSpace ℝ ιD) (d : ιD) :
    eflAffineBeta β₁ β₀ D d = -(β₁ d) * D d + β₀ d := by rfl
@[simp] theorem eflAffineGamma_apply (γ₁ γ₀ S : EuclideanSpace ℝ ιS) (s : ιS) :
    eflAffineGamma γ₁ γ₀ S s = γ₁ s * S s + γ₀ s := by rfl
/-- Diagonal Jacobian matrix `R = diag(α₁, β₁, γ₁)` of the affine EFL operator. -/
def eflAffineMatrix [DecidableEq ιA] [DecidableEq ιD] [DecidableEq ιS]
    (α₁ : EuclideanSpace ℝ ιA) (β₁ : EuclideanSpace ℝ ιD) (γ₁ : EuclideanSpace ℝ ιS) :
    Matrix (ιA ⊕ ιD ⊕ ιS) (ιA ⊕ ιD ⊕ ιS) ℝ := Matrix.diagonal (Sum.elim α₁ (Sum.elim β₁ γ₁))
/-- Affine intercept vector `r = (α₀, -β₀, γ₀)` of the affine EFL operator. -/
def eflAffineIntercept (α₀ : EuclideanSpace ℝ ιA) (β₀ : EuclideanSpace ℝ ιD)
    (γ₀ : EuclideanSpace ℝ ιS) : EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS) := eflPack α₀ (-β₀) γ₀
/-- Symmetry of the diagonal affine Jacobian matrix `eflAffineMatrix α₁ β₁ γ₁`. -/
theorem isSymm_eflAffineMatrix [DecidableEq ιA] [DecidableEq ιD] [DecidableEq ιS]
    (α₁ : EuclideanSpace ℝ ιA) (β₁ : EuclideanSpace ℝ ιD) (γ₁ : EuclideanSpace ℝ ιS) :
    (eflAffineMatrix α₁ β₁ γ₁).IsSymm := Matrix.diagonal_transpose _
/-- Positive definiteness of `eflAffineMatrix α₁ β₁ γ₁` under strictly positive coordinate slopes
`α₁`, `β₁`, and `γ₁`. -/
theorem posDef_eflAffineMatrix [DecidableEq ιA] [DecidableEq ιD] [DecidableEq ιS]
    {α₁ : EuclideanSpace ℝ ιA} {β₁ : EuclideanSpace ℝ ιD} {γ₁ : EuclideanSpace ℝ ιS}
    (hα : ∀ a, 0 < α₁ a) (hβ : ∀ d, 0 < β₁ d) (hγ : ∀ s, 0 < γ₁ s) :
    (eflAffineMatrix α₁ β₁ γ₁).PosDef := Matrix.PosDef.diagonal fun j ↦ by
  rcases j with a | (d | s) <;> [exact hα a; exact hβ d; exact hγ s]
private theorem efl_quad_sum {ι : Type*} [Fintype ι] (a b x : ι → ℝ) (c : ℝ) :
    (∑ i, 1 / 2 * (a i * x i * x i)) + ∑ i, x i * (c * b i) =
      ∑ i, (1 / 2 * a i * x i ^ 2 + c * b i * x i) := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem efl_dual_quad_id {ι : Type*} [Fintype ι] {a : EuclideanSpace ℝ ι}
    (ha : ∀ i, 0 < a i) (b z : EuclideanSpace ℝ ι) (c : ℝ) :
    ∑ i : ι, ((1 / 2 : ℝ) * a i * (-(z i / a i)) ^ 2 + (c * b i) * -(z i / a i)) -
      ∑ i : ι, -(z i / a i) * (a i * -(z i / a i) + c * b i) =
      -(1 / 2 : ℝ) * ∑ i : ι, (z i) ^ 2 / a i := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by field_simp [(ha i).ne']; ring

variable [DecidableEq ιN] [Fintype ιA] [Fintype ιD] [Fintype ιS]
  (P : EFLNetwork ιN ιA ιD ιS)
/-- Identification of `P.toBilevelSPEProblem.phi` with
`affinePhi (eflAffineMatrix α₁ β₁ γ₁) (eflAffineIntercept α₀ β₀ γ₀)` under affine cost
operators. -/
theorem EFLNetwork.phi_eq_affinePhi [DecidableEq ιA] [DecidableEq ιD] [DecidableEq ιS]
    {α₁ α₀ : EuclideanSpace ℝ ιA} {β₁ β₀ : EuclideanSpace ℝ ιD} {γ₁ γ₀ : EuclideanSpace ℝ ιS}
    (hα : P.alpha = eflAffineAlpha α₁ α₀) (hβ : P.beta = eflAffineBeta β₁ β₀)
    (hγ : P.gamma = eflAffineGamma γ₁ γ₀) : P.toBilevelSPEProblem.phi =
      affinePhi (eflAffineMatrix α₁ β₁ γ₁) (eflAffineIntercept α₀ β₀ γ₀) := by
  ext y j; rw [P.toBilevelSPEProblem_phi, affinePhi_apply, PiLp.add_apply, matVec_apply,
    eflAffineMatrix, Matrix.mulVec_diagonal, eflAffineIntercept]
  rcases j with a | (d | s) <;> simp [EFLNetwork.phi, hα, hβ, hγ, add_comm]
/-- Agreement of `radialPotentialPhi P.toBilevelSPEProblem.phi` with the separable quadratic
primal EFL objective under affine cost operators. -/
theorem EFLNetwork.radialPotentialPhi_eflAffine
    {α₁ α₀ : EuclideanSpace ℝ ιA} {β₁ β₀ : EuclideanSpace ℝ ιD} {γ₁ γ₀ : EuclideanSpace ℝ ιS}
    (hα : P.alpha = eflAffineAlpha α₁ α₀) (hβ : P.beta = eflAffineBeta β₁ β₀)
    (hγ : P.gamma = eflAffineGamma γ₁ γ₀) (y : EuclideanSpace ℝ (ιA ⊕ ιD ⊕ ιS)) :
    radialPotentialPhi P.toBilevelSPEProblem.phi y =
      (∑ a : ιA, ((1 / 2 : ℝ) * α₁ a * (eflFlow y a) ^ 2 + α₀ a * eflFlow y a)) +
      (∑ d : ιD, ((1 / 2 : ℝ) * β₁ d * (eflDemand y d) ^ 2 - β₀ d * eflDemand y d)) +
      (∑ s : ιS, ((1 / 2 : ℝ) * γ₁ s * (eflSupply y s) ^ 2 + γ₀ s * eflSupply y s)) := by
  classical
  rw [P.phi_eq_affinePhi hα hβ hγ, radialPotentialPhi_affinePhi]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matVec_apply, eflAffineMatrix,
    Matrix.mulVec_diagonal, eflAffineIntercept, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    eflPack_inl, eflPack_inr_inl, eflPack_inr_inr, PiLp.neg_apply, eflFlow_apply, eflDemand_apply,
    eflSupply_apply, mul_add, Finset.mul_sum]
  have h1 := efl_quad_sum α₁ α₀ (fun a ↦ y (.inl a)) 1
  have h2 := efl_quad_sum β₁ β₀ (fun d ↦ y (.inr (.inl d))) (-1)
  have h3 := efl_quad_sum γ₁ γ₀ (fun s ↦ y (.inr (.inr s))) 1
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at h1 h2 h3; linarith
/-- Boundedness (`dualRelaxOptVal < ⊤`) for affine diagonal EFL with positive slopes via the
zero-RHS positive-definite boundedness theorem. -/
theorem EFLNetwork.dualRelaxOptVal_lt_top_eflAffine [Fintype ιN]
    {α₁ α₀ : EuclideanSpace ℝ ιA} {β₁ β₀ : EuclideanSpace ℝ ιD} {γ₁ γ₀ : EuclideanSpace ℝ ιS}
    (hα : P.alpha = eflAffineAlpha α₁ α₀) (hβ : P.beta = eflAffineBeta β₁ β₀)
    (hγ : P.gamma = eflAffineGamma γ₁ γ₀)
    (hαpos : ∀ a, 0 < α₁ a) (hβpos : ∀ d, 0 < β₁ d) (hγpos : ∀ s, 0 < γ₁ s) :
    P.toBilevelSPEProblem.dualRelaxOptVal < ⊤ := by
  classical
  exact P.toBilevelSPEProblem.dualRelaxOptVal_lt_top_of_posDef_of_h_eq_zero
    (P.phi_eq_affinePhi hα hβ hγ) (posDef_eflAffineMatrix hαpos hβpos hγpos) rfl rfl
/-- Flow dual residual `α₀ + I_{0,f}ᵀ π₀ + I_{1,f}ᵀ π₁ - μ_f` in the affine follower dual. -/
def EFLNetwork.eflDualResidFlow [Fintype ιN] (α₀ : EuclideanSpace ℝ ιA)
    (π0 : EuclideanSpace ℝ {n : ιN // n ∈ P.N0}) (π1 : EuclideanSpace ℝ {n : ιN // n ∉ P.N0})
    (μf : EuclideanSpace ℝ ιA) :
    EuclideanSpace ℝ ιA := α₀ + matVec P.I0fᵀ π0 + matVec P.I1fᵀ π1 - μf
/-- Demand dual residual `-β₀ + I_{0,D}ᵀ π₀ + I_{1,D}ᵀ π₁ - μ_D` in the affine follower dual. -/
def EFLNetwork.eflDualResidDemand [Fintype ιN] (β₀ : EuclideanSpace ℝ ιD)
    (π0 : EuclideanSpace ℝ {n : ιN // n ∈ P.N0}) (π1 : EuclideanSpace ℝ {n : ιN // n ∉ P.N0})
    (μD : EuclideanSpace ℝ ιD) : EuclideanSpace ℝ ιD :=
  -β₀ + matVec P.I0Dᵀ π0 + matVec P.I1Dᵀ π1 - μD
/-- Supply dual residual `γ₀ - I_{0,S}ᵀ π₀ - I_{1,S}ᵀ π₁ - μ_S` in the affine follower dual. -/
def EFLNetwork.eflDualResidSupply [Fintype ιN] (γ₀ : EuclideanSpace ℝ ιS)
    (π0 : EuclideanSpace ℝ {n : ιN // n ∈ P.N0}) (π1 : EuclideanSpace ℝ {n : ιN // n ∉ P.N0})
    (μS : EuclideanSpace ℝ ιS) : EuclideanSpace ℝ ιS :=
  γ₀ - matVec P.I0Sᵀ π0 - matVec P.I1Sᵀ π1 - μS
/-- Objective of the concave quadratic affine EFL follower dual. -/
def EFLNetwork.eflAffineFollowerDualObj [Fintype ιN]
    (α₁ α₀ : EuclideanSpace ℝ ιA) (β₁ β₀ : EuclideanSpace ℝ ιD) (γ₁ γ₀ : EuclideanSpace ℝ ιS)
    (q π0 : EuclideanSpace ℝ {n : ιN // n ∈ P.N0}) (π1 : EuclideanSpace ℝ {n : ιN // n ∉ P.N0})
    (μf : EuclideanSpace ℝ ιA) (μD : EuclideanSpace ℝ ιD) (μS : EuclideanSpace ℝ ιS) : ℝ :=
  -(1 / 2 : ℝ) * (∑ a : ιA, (P.eflDualResidFlow α₀ π0 π1 μf a) ^ 2 / α₁ a)
    - (1 / 2 : ℝ) * (∑ d : ιD, (P.eflDualResidDemand β₀ π0 π1 μD d) ^ 2 / β₁ d)
    - (1 / 2 : ℝ) * (∑ s : ιS, (P.eflDualResidSupply γ₀ π0 π1 μS s) ^ 2 / γ₁ s) - ⟪π0, q⟫_ℝ
private theorem efl_affine_props {α₁ α₀ : EuclideanSpace ℝ ιA} {β₁ β₀ : EuclideanSpace ℝ ιD}
    {γ₁ γ₀ : EuclideanSpace ℝ ιS} (hα : P.alpha = eflAffineAlpha α₁ α₀)
    (hβ : P.beta = eflAffineBeta β₁ β₀) (hγ : P.gamma = eflAffineGamma γ₁ γ₀)
    (hαpos : ∀ a, 0 < α₁ a) (hβpos : ∀ d, 0 < β₁ d) (hγpos : ∀ s, 0 < γ₁ s) :
    HasSymmetricJacobian P.toBilevelSPEProblem.phi ∧
      IsStrictlyMonotonePhi P.toBilevelSPEProblem.phi ∧
      Function.Surjective P.toBilevelSPEProblem.phi := by
  classical
  have hphi := P.phi_eq_affinePhi hα hβ hγ; have hR := posDef_eflAffineMatrix hαpos hβpos hγpos
  exact ⟨hphi ▸ hasSymmetricJacobian_affinePhi (isSymm_eflAffineMatrix α₁ β₁ γ₁) _,
    hphi ▸ isStrictlyMonotonePhi_affinePhi hR _, hphi ▸ surjective_affinePhi hR _⟩
/-- Identification of `P.toBilevelSPEProblem.followerDualFun` with `P.eflAffineFollowerDualObj`
for positive-slope affine operators. -/
theorem EFLNetwork.followerDualFun_eq_eflAffineFollowerDualObj [Fintype ιN]
    {α₁ α₀ : EuclideanSpace ℝ ιA} {β₁ β₀ : EuclideanSpace ℝ ιD} {γ₁ γ₀ : EuclideanSpace ℝ ιS}
    (hα : P.alpha = eflAffineAlpha α₁ α₀) (hβ : P.beta = eflAffineBeta β₁ β₀)
    (hγ : P.gamma = eflAffineGamma γ₁ γ₀) (hαpos : ∀ a, 0 < α₁ a) (hβpos : ∀ d, 0 < β₁ d)
    (hγpos : ∀ s, 0 < γ₁ s) (q π0 : EuclideanSpace ℝ {n : ιN // n ∈ P.N0})
    (π1 : EuclideanSpace ℝ {n : ιN // n ∉ P.N0}) (μf : EuclideanSpace ℝ ιA)
    (μD : EuclideanSpace ℝ ιD) (μS : EuclideanSpace ℝ ιS) :
    P.toBilevelSPEProblem.followerDualFun q π0 π1 (eflPack μf μD μS) 0 0 0 =
      (P.eflAffineFollowerDualObj α₁ α₀ β₁ β₀ γ₁ γ₀ q π0 π1 μf μD μS : EReal) := by
  classical
  obtain ⟨hsymm, hstrict, hsurj⟩ := efl_affine_props P hα hβ hγ hαpos hβpos hγpos
  rw [P.toBilevelSPEProblem.followerDualFun_eq_closedDualObj_of_surjective hsymm hstrict hsurj q
    (eflPack μf μD μS) 0 (by ext i; exact Fin.elim0 i)]; congr 1
  let zf := P.eflDualResidFlow α₀ π0 π1 μf; let zD := P.eflDualResidDemand β₀ π0 π1 μD
  let zS := P.eflDualResidSupply γ₀ π0 π1 μS
  let v := eflPack μf μD μS - 0 - matVec P.toBilevelSPEProblem.G0ᵀ π0 -
    matVec P.toBilevelSPEProblem.G1ᵀ π1
  let yStar := eflPack (WithLp.toLp 2 (fun a ↦ -(zf a / α₁ a)))
    (WithLp.toLp 2 (fun d ↦ -(zD d / β₁ d))) (WithLp.toLp 2 (fun s ↦ -(zS s / γ₁ s)))
  have hv : P.toBilevelSPEProblem.phi yStar = v := by
    rw [P.phi_eq_affinePhi hα hβ hγ, affinePhi_apply]
    dsimp only [v, EFLNetwork.toBilevelSPEProblem]
    rw [sub_zero, matVec_eflBlockMatrix_transpose, matVec_eflBlockMatrix_transpose, eflPack_sub,
      eflPack_sub]
    ext j; rw [PiLp.add_apply, matVec_apply, eflAffineMatrix, Matrix.mulVec_diagonal,
      eflAffineIntercept]
    rcases j with a | (d | s) <;> simp [yStar, zf, zD, zS, eflDualResidFlow, eflDualResidDemand,
      eflDualResidSupply] <;> field_simp [(by first | exact (hαpos a).ne' | exact (hβpos d).ne' |
        exact (hγpos s).ne')] <;> ring
  have hyInv : phiInv P.toBilevelSPEProblem.phi v = yStar := hv ▸ hstrict.phiInv_apply yStar
  rw [BilevelSPEProblem.followerClosedDualObj_apply]
  change radialPotentialPhi P.toBilevelSPEProblem.phi (phiInv P.toBilevelSPEProblem.phi v) -
      ⟪v, phiInv P.toBilevelSPEProblem.phi v⟫_ℝ - _ - _ - _ - _ - _ = _
  rw [hyInv, P.radialPotentialPhi_eflAffine hα hβ hγ yStar, ← hv, P.phi_eq_affinePhi hα hβ hγ,
    P.toBilevelSPEProblem_h0, P.toBilevelSPEProblem_h1, inner_zero_left, inner_zero_left]
  simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, affinePhi_apply,
    PiLp.add_apply, matVec_apply, eflAffineMatrix, Matrix.mulVec_diagonal, eflAffineIntercept,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, eflPack_inl, eflPack_inr_inl, eflPack_inr_inr, PiLp.neg_apply, yStar,
    eflFlow_eflPack, eflDemand_eflPack, eflSupply_eflPack, eflAffineFollowerDualObj]
  have hA := efl_dual_quad_id hαpos α₀ zf 1; have hD := efl_dual_quad_id hβpos β₀ zD (-1)
  have hS := efl_dual_quad_id hγpos γ₀ zS 1
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hA hD hS ⊢
  dsimp only [zf, zD, zS] at hA hD hS; linarith
/-- Strong duality between the affine EFL follower primal value and the supremum of
`eflAffineFollowerDualObj` at any leader-feasible `(z, q)`. -/
theorem EFLNetwork.sSup_eflAffineFollowerDualObj_eq_followerPrimalVal [Fintype ιN]
    {α₁ α₀ : EuclideanSpace ℝ ιA} {β₁ β₀ : EuclideanSpace ℝ ιD} {γ₁ γ₀ : EuclideanSpace ℝ ιS}
    (hα : P.alpha = eflAffineAlpha α₁ α₀) (hβ : P.beta = eflAffineBeta β₁ β₀)
    (hγ : P.gamma = eflAffineGamma γ₁ γ₀) (hαpos : ∀ a, 0 < α₁ a) (hβpos : ∀ d, 0 < β₁ d)
    (hγpos : ∀ s, 0 < γ₁ s) (hvi : P.toBilevelSPEProblem.HasFollowerVISol)
    {z q : EuclideanSpace ℝ {n : ιN // n ∈ P.N0}}
    (hzq : P.toBilevelSPEProblem.IsLeaderFeasible z q) :
    sSup {r : EReal | ∃ π0 π1 μf μD μS, (∀ a, 0 ≤ μf a) ∧ (∀ d, 0 ≤ μD d) ∧ (∀ s, 0 ≤ μS s) ∧
      r = (P.eflAffineFollowerDualObj α₁ α₀ β₁ β₀ γ₁ γ₀ q π0 π1 μf μD μS : EReal)} =
      P.toBilevelSPEProblem.followerPrimalVal q := by
  classical
  obtain ⟨hsymm, hstrict, hsurj⟩ := efl_affine_props P hα hβ hγ hαpos hβpos hγpos
  have hcl (π0 π1 μf μD μS) :
      (P.toBilevelSPEProblem.followerClosedDualObj q π0 π1 (eflPack μf μD μS) 0 0 : EReal) =
        (P.eflAffineFollowerDualObj α₁ α₀ β₁ β₀ γ₁ γ₀ q π0 π1 μf μD μS : EReal) := by
    rw [← P.toBilevelSPEProblem.followerDualFun_eq_closedDualObj_of_surjective hsymm hstrict hsurj
      q (eflPack μf μD μS) 0 (by ext i; exact Fin.elim0 i)]
    exact P.followerDualFun_eq_eflAffineFollowerDualObj hα hβ hγ hαpos hβpos hγpos q π0 π1 μf μD μS
  rw [← P.toBilevelSPEProblem.sSup_followerClosedDualObj_eq_followerPrimalVal
    hsymm hstrict hvi hzq]
  refine congrArg sSup (Set.ext fun r ↦ ⟨?_, ?_⟩)
  · rintro ⟨π0, π1, μf, μD, μS, hμf, hμD, hμS, rfl⟩
    refine ⟨π0, π1, eflPack μf μD μS, 0, 0, 0, by ext i; exact Fin.elim0 i, fun j ↦ ?_,
      fun j ↦ Fin.elim0 j, isFiniteBoundMultiplier_iff.mpr ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩,
      isFiniteBoundMultiplier_iff.mpr ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩, hsurj _,
      (hcl π0 π1 μf μD μS).symm⟩
    rcases j with a | (d | s) <;> [exact hμf a; exact hμD d; exact hμS s]
  · rintro ⟨π0, π1, μy, θy, μw, θw, _, hμy, _, hθy, _, _, rfl⟩
    obtain rfl : θy = 0 := by ext j; exact (isFiniteBoundMultiplier_iff.mp hθy).2 j rfl
    obtain rfl : θw = 0 := by ext j; exact Fin.elim0 j
    refine ⟨π0, π1, eflFlow μy, eflDemand μy, eflSupply μy, fun a ↦ hμy (.inl a),
      fun d ↦ hμy (.inr (.inl d)), fun s ↦ hμy (.inr (.inr s)), ?_⟩
    simpa [eflPack_unpack] using hcl π0 π1 (eflFlow μy) (eflDemand μy) (eflSupply μy)
end AffineEFL

/-! ### 4. Rounding Heuristic Procedure -/
section RoundingHeuristic
variable {ιN ιA ιD ιS ιN₀ : Type*}
/-- Threshold rounding heuristic mapping a relaxed leader decision `(zHat, qHat)` to a
binary-compatible leader pair `(zTilde, qTilde)`. -/
def eflRounding (τ : ℝ) (zHat qHat : EuclideanSpace ℝ ιN₀) :
    EuclideanSpace ℝ ιN₀ × EuclideanSpace ℝ ιN₀ :=
  let zTilde : EuclideanSpace ℝ ιN₀ := WithLp.toLp 2 (fun i ↦ if τ < zHat i then (1 : ℝ) else 0)
  (zTilde, WithLp.toLp 2 (fun i ↦ if zTilde i = 1 then qHat i else 0))
@[simp] theorem eflRounding_fst_apply (τ : ℝ) (zHat qHat : EuclideanSpace ℝ ιN₀) (i : ιN₀) :
    (eflRounding τ zHat qHat).1 i = if τ < zHat i then (1 : ℝ) else 0 := by rfl
@[simp] theorem eflRounding_snd_apply (τ : ℝ) (zHat qHat : EuclideanSpace ℝ ιN₀) (i : ιN₀) :
    (eflRounding τ zHat qHat).2 i = if τ < zHat i then qHat i else 0 := by
  by_cases h : τ < zHat i <;> simp [eflRounding, h]
variable [DecidableEq ιN] (P : EFLNetwork ιN ιA ιD ιS)
/-- Rounding a relaxed-feasible leader point `(zHat, qHat)` yields a mixed-integer leader-feasible
point. -/
theorem eflRounding_isLeaderFeasible (τ : ℝ)
    {zHat qHat : EuclideanSpace ℝ {n : ιN // n ∈ P.N0}}
    (hrel : P.toBilevelSPEProblem.IsLeaderRelaxedFeasible zHat qHat) :
    P.toBilevelSPEProblem.IsLeaderFeasible
      (eflRounding τ zHat qHat).1 (eflRounding τ zHat qHat).2 := by
  rw [BilevelSPEProblem.isLeaderRelaxedFeasible_iff] at hrel
  rcases hrel with ⟨⟨hqz, hqsum⟩, hzb, _⟩; rw [P.isLeaderFeasible_iff]
  refine ⟨fun i ↦ ⟨by by_cases h : τ < zHat i <;> simp [h, (hqz i).1], ?_⟩,
    fun i ↦ by by_cases h : τ < zHat i <;> simp [h],
    le_trans (Finset.sum_le_sum fun i _ ↦ by by_cases h : τ < zHat i <;> simp [h, (hqz i).1])
      hqsum⟩
  by_cases h : τ < zHat i
  · have hz1 : zHat i ≤ 1 := by simpa [EFLNetwork.toBilevelSPEProblem] using (hzb i).2
    simpa [h] using
      (hqz i).2.trans (by simpa [mul_one] using mul_le_mul_of_nonneg_left hz1 (P.hqbar i))
  · simp [h]
/-- Under `HasSymmetricJacobian`, `IsStrictlyMonotonePhi`, and `HasFollowerVISol`, the rounded
leader decision admits follower VI and KKT solutions. -/
theorem eflRounding_exists_followerKKT [Fintype ιN] [Fintype ιA] [Fintype ιD] [Fintype ιS]
    (hsymm : HasSymmetricJacobian P.toBilevelSPEProblem.phi)
    (hstrict : IsStrictlyMonotonePhi P.toBilevelSPEProblem.phi)
    (hvi : P.toBilevelSPEProblem.HasFollowerVISol) (τ : ℝ)
    {zHat qHat : EuclideanSpace ℝ {n : ιN // n ∈ P.N0}}
    (hrel : P.toBilevelSPEProblem.IsLeaderRelaxedFeasible zHat qHat) :
    ∃ y π0 π1 μy, P.toBilevelSPEProblem.IsFollowerVISol (eflRounding τ zHat qHat).2 y 0 ∧
      P.toBilevelSPEProblem.IsFollowerKKT (eflRounding τ zHat qHat).2 y 0 π0 π1 μy 0 0 0 := by
  obtain ⟨⟨y, w⟩, hm⟩ := (P.toBilevelSPEProblem.hasFollowerVISol_iff.mp hvi) _ _
    (eflRounding_isLeaderFeasible P τ hrel)
  rw [P.toBilevelSPEProblem.mem_followerVISolSet_iff, show w = 0 from by ext i; exact Fin.elim0 i]
    at hm
  obtain ⟨π0, π1, μy, θy, μw, θw, hkkt⟩ :=
    (P.toBilevelSPEProblem.isFollowerVISol_iff_exists_isFollowerKKT hsymm hstrict).mp hm
  obtain rfl : θy = 0 := by ext j; exact (isFiniteBoundMultiplier_iff.mp
    ((P.toBilevelSPEProblem.isFollowerRelaxedKKT_iff.mp
      ((P.toBilevelSPEProblem.isFollowerKKT_iff.mp hkkt).1)).2.2.2.1)).2 j rfl
  obtain rfl : μw = 0 := by ext j; exact Fin.elim0 j
  obtain rfl : θw = 0 := by ext j; exact Fin.elim0 j
  exact ⟨y, π0, π1, μy, hm, hkkt⟩
/-- Full single-level feasibility of the rounded leader decision under `HasSymmetricJacobian`,
`IsStrictlyMonotonePhi`, `HasFollowerVISol`, and nonnegative equilibrium prices. -/
theorem eflRounding_isSingleLevelFeasible [Fintype ιN] [Fintype ιA] [Fintype ιD] [Fintype ιS]
    (hsymm : HasSymmetricJacobian P.toBilevelSPEProblem.phi)
    (hstrict : IsStrictlyMonotonePhi P.toBilevelSPEProblem.phi)
    (hvi : P.toBilevelSPEProblem.HasFollowerVISol) (τ : ℝ)
    {zHat qHat : EuclideanSpace ℝ {n : ιN // n ∈ P.N0}}
    (hrel : P.toBilevelSPEProblem.IsLeaderRelaxedFeasible zHat qHat)
    (hπ : ∀ y π0 π1 μy,
      P.toBilevelSPEProblem.IsFollowerKKT (eflRounding τ zHat qHat).2 y 0 π0 π1 μy 0 0 0 →
      (∀ i, 0 ≤ π0 i) ∧ (∀ j, 0 ≤ π1 j)) :
    ∃ y π0 π1 μy, P.toBilevelSPEProblem.IsSingleLevelFeasible
      (eflRounding τ zHat qHat).1 (eflRounding τ zHat qHat).2 y 0 π0 π1 μy 0 0 0 := by
  obtain ⟨y, π0, π1, μy, _, hkkt⟩ := eflRounding_exists_followerKKT P hsymm hstrict hvi τ hrel
  exact ⟨y, π0, π1, μy, P.toBilevelSPEProblem.isSingleLevelFeasible_iff.mpr
    ⟨eflRounding_isLeaderFeasible P τ hrel, (hπ y π0 π1 μy hkkt).1,
      (hπ y π0 π1 μy hkkt).2, hkkt⟩⟩
end RoundingHeuristic

/-! ### 5. Concrete 3-Node / 3-Arc Witness and Toy Example `bilevelOptVal` -/
section ConcreteWitness
private def sampleA₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
private def sampleB₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
private def sampleG₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
/-- Concrete non-degenerate 3-node / 3-arc EFL network witness (`N₀ = {0}`, `N₁ = {1, 2}`,
`N_D = {2}`, `N_S = {1}`, arcs `0 → 1`, `0 → 2`, `1 → 2`) with positive affine slopes. -/
def eflSampleNetwork : EFLNetwork (Fin 3) (Fin 3) (Fin 1) (Fin 1) where
  N0 := {0}; fromNode := ![0, 0, 1]; toNode := ![1, 2, 2]; locD := ![2]; locS := ![1]
  cz := WithLp.toLp 2 (fun _ ↦ 1); cq := WithLp.toLp 2 (fun _ ↦ 1)
  qbar := WithLp.toLp 2 (fun _ ↦ 6); qMax := 6; hqbar := fun _ ↦ by norm_num
  hqMax := by norm_num
  alpha := eflAffineAlpha sampleA₁ (WithLp.toLp 2 ![1, 7, 2])
  beta := eflAffineBeta sampleB₁ (WithLp.toLp 2 ![20])
  gamma := eflAffineGamma sampleG₁ (WithLp.toLp 2 ![6])
/-- Nonemptiness and pairwise distinctness of `N₀`, `N₁`, `N_D`, and `N_S` in
`eflSampleNetwork`. -/
theorem eflSampleNetwork_distinct_node_sets :
    let N0 := eflSampleNetwork.N0; let N1 := Finset.univ \ eflSampleNetwork.N0
    let ND := Finset.univ.image eflSampleNetwork.locD
    let NS := Finset.univ.image eflSampleNetwork.locS
    N0.Nonempty ∧ N1.Nonempty ∧ ND.Nonempty ∧ NS.Nonempty ∧
      N0 ≠ N1 ∧ N0 ≠ ND ∧ N0 ≠ NS ∧ N1 ≠ ND ∧ N1 ≠ NS ∧ ND ≠ NS := by decide
private theorem sample_slopes_pos :
    (∀ a, 0 < sampleA₁ a) ∧ (∀ d, 0 < sampleB₁ d) ∧ (∀ s, 0 < sampleG₁ s) :=
  ⟨fun a ↦ by fin_cases a <;> norm_num [sampleA₁],
   fun d ↦ by fin_cases d; norm_num [sampleB₁], fun s ↦ by fin_cases s; norm_num [sampleG₁]⟩
private theorem sample_ne0 {n : Fin 3} (hn : n ∉ eflSampleNetwork.N0) : n = 1 ∨ n = 2 := by
  fin_cases n <;> simp_all [eflSampleNetwork]
/-- Symmetry and positive definiteness of the affine Jacobian matrix for `eflSampleNetwork`. -/
theorem eflSampleNetwork_posDef :
    let R := eflAffineMatrix (WithLp.toLp 2 ![1, 1, 1]) (WithLp.toLp 2 ![1])
      (WithLp.toLp 2 ![1])
    R.IsSymm ∧ R.PosDef :=
  ⟨isSymm_eflAffineMatrix _ _ _,
   posDef_eflAffineMatrix sample_slopes_pos.1 sample_slopes_pos.2.1 sample_slopes_pos.2.2⟩
/-- Symmetric Jacobian property of `eflSampleNetwork.toBilevelSPEProblem.phi`. -/
theorem hasSymmetricJacobian_eflSampleNetwork :
    HasSymmetricJacobian eflSampleNetwork.toBilevelSPEProblem.phi :=
  eflSampleNetwork.phi_eq_affinePhi rfl rfl rfl ▸
    hasSymmetricJacobian_affinePhi eflSampleNetwork_posDef.1 _
/-- Global strict monotonicity of `eflSampleNetwork.toBilevelSPEProblem.phi`. -/
theorem isStrictlyMonotonePhi_eflSampleNetwork :
    IsStrictlyMonotonePhi eflSampleNetwork.toBilevelSPEProblem.phi :=
  eflSampleNetwork.phi_eq_affinePhi rfl rfl rfl ▸
    isStrictlyMonotonePhi_affinePhi eflSampleNetwork_posDef.2 _
/-- Boundedness of the duality-based continuous relaxation (`dualRelaxOptVal < ⊤`) for
`eflSampleNetwork`. -/
theorem dualRelaxOptVal_lt_top_eflSampleNetwork :
    eflSampleNetwork.toBilevelSPEProblem.dualRelaxOptVal < ⊤ :=
  eflSampleNetwork.dualRelaxOptVal_lt_top_eflAffine rfl rfl rfl
    sample_slopes_pos.1 sample_slopes_pos.2.1 sample_slopes_pos.2.2
private theorem sample_kkt {z q : EuclideanSpace ℝ {n : Fin 3 // n ∈ eflSampleNetwork.N0}}
    (hlead : eflSampleNetwork.toBilevelSPEProblem.IsLeaderFeasible z q) :
    let q0 := q ⟨0, by decide⟩
    eflSampleNetwork.toBilevelSPEProblem.IsSingleLevelFeasible z q
      (eflPack (WithLp.toLp 2 ![q0 / 2, q0 / 2, 4]) (WithLp.toLp 2 ![4 + q0 / 2])
        (WithLp.toLp 2 ![4 - q0 / 2]))
      0 (WithLp.toLp 2 (fun _ ↦ 9 - q0))
      (WithLp.toLp 2 (fun n ↦ if n.1 = 1 then 10 - q0 / 2 else 16 - q0 / 2)) 0 0 0 0 := by
  intro q0; have hbox := (eflSampleNetwork.isLeaderFeasible_iff.mp hlead).1 ⟨0, by decide⟩
  have hq0 : 0 ≤ q0 := hbox.1
  have hq6 : q0 ≤ 6 := by
    have hle : q0 ≤ 6 * z ⟨0, by decide⟩ := by
      change q ⟨0, by decide⟩ ≤ 6 * z ⟨0, by decide⟩; simpa [eflSampleNetwork] using hbox.2
    rcases (eflSampleNetwork.isLeaderFeasible_iff.mp hlead).2.1 ⟨0, by decide⟩ with h | h <;>
      linarith [h ▸ hle]
  refine eflSampleNetwork.isSingleLevelFeasible_toBilevelSPEProblem_iff.mpr
    ⟨rfl, hlead, fun _ ↦ by simp; linarith, ?_, ⟨?_, ?_, fun a ↦ by fin_cases a <;> simp <;>
      linarith, fun d ↦ by fin_cases d; simp; linarith, fun j ↦ by fin_cases j; simp; linarith⟩,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_, ?_, ?_,
      inner_zero_right _, inner_zero_right _, inner_zero_right _⟩
  · rintro ⟨j, hj⟩; rcases sample_ne0 hj with rfl | rfl <;> simp <;> linarith
  · ext ⟨i, hi⟩; rcases (by simpa [eflSampleNetwork] using hi : i = 0) with rfl
    rw [PiLp.sub_apply, PiLp.sub_apply, PiLp.add_apply, matVec_apply, matVec_apply, matVec_apply,
      PiLp.zero_apply, show q.ofLp ⟨0, hi⟩ = q0 from rfl]
    simp [EFLNetwork.I0f, EFLNetwork.I0D, EFLNetwork.I0S, eflSampleNetwork, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]
  · ext ⟨i, hi⟩
    rw [PiLp.sub_apply, PiLp.add_apply, matVec_apply, matVec_apply, matVec_apply, PiLp.zero_apply]
    rcases sample_ne0 hi with rfl | rfl <;>
      simp [EFLNetwork.I1f, EFLNetwork.I1D, EFLNetwork.I1S, eflSampleNetwork, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
    ring
  · ext a; rw [PiLp.sub_apply, PiLp.add_apply, PiLp.add_apply, add_assoc, ← PiLp.add_apply,
      eflSampleNetwork.add_matVec_If_transpose]
    fin_cases a <;> simp [EFLNetwork.mergedPrice, eflSampleNetwork, eflAffineAlpha_apply,
      sampleA₁] <;> ring
  · ext d; rw [PiLp.sub_apply, PiLp.add_apply, PiLp.add_apply, add_assoc, ← PiLp.add_apply,
      eflSampleNetwork.add_matVec_ID_transpose]
    fin_cases d; simp [EFLNetwork.mergedPrice, eflSampleNetwork, eflAffineBeta_apply, sampleB₁]
    ring
  · ext j; rw [PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
      sub_sub (eflSampleNetwork.gamma _ j), ← PiLp.add_apply,
      eflSampleNetwork.add_matVec_IS_transpose]
    fin_cases j; simp [EFLNetwork.mergedPrice, eflSampleNetwork, eflAffineGamma_apply, sampleG₁]
    ring
/-- Existence of a follower variational inequality solution for every leader-feasible `(z, q)`
in `eflSampleNetwork`. -/
theorem hasFollowerVISol_eflSampleNetwork :
    eflSampleNetwork.toBilevelSPEProblem.HasFollowerVISol := by
  rw [BilevelSPEProblem.hasFollowerVISol_iff]; intro z q hlead
  refine ⟨(_, 0), eflSampleNetwork.toBilevelSPEProblem.mem_followerVISolSet_iff.mpr
    ((eflSampleNetwork.toBilevelSPEProblem.isFollowerVISol_iff_exists_isFollowerKKT
      hasSymmetricJacobian_eflSampleNetwork isStrictlyMonotonePhi_eflSampleNetwork).mpr
      ⟨_, _, _, _, _, _, (eflSampleNetwork.toBilevelSPEProblem.isSingleLevelFeasible_iff.mp
        (sample_kkt hlead)).2.2.2⟩)⟩
/-- Non-degenerate equilibrium witness for `eflSampleNetwork` at `(z, q) = (1, 4)`. -/
theorem eflSampleNetwork_nonzero_witness :
    let z : EuclideanSpace ℝ {n : Fin 3 // n ∈ eflSampleNetwork.N0} := WithLp.toLp 2 (fun _ ↦ 1)
    let q : EuclideanSpace ℝ {n : Fin 3 // n ∈ eflSampleNetwork.N0} := WithLp.toLp 2 (fun _ ↦ 4)
    let f : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 2, 4]
    let D : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![6]
    let S : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let π0 : EuclideanSpace ℝ {n : Fin 3 // n ∈ eflSampleNetwork.N0} := WithLp.toLp 2 (fun _ ↦ 5)
    let π1 : EuclideanSpace ℝ {n : Fin 3 // n ∉ eflSampleNetwork.N0} :=
      WithLp.toLp 2 (fun n ↦ if n.1 = 1 then 8 else 14)
    eflSampleNetwork.toBilevelSPEProblem.IsLeaderFeasible z q ∧
      eflSampleNetwork.IsEFLFollowerVISol q f D S ∧
      eflSampleNetwork.IsEFLSingleLevelFeasible z q π0 f D S π1 0 0 0 ∧
      eflSampleNetwork.toBilevelSPEProblem.leaderObj z q π0 = 15 := by
  intro z q f D S π0 π1
  have hfin :
      (Finset.univ : Finset {n : Fin 3 // n ∈ eflSampleNetwork.N0}) = {⟨0, by decide⟩} := by
    decide
  have hlead : eflSampleNetwork.toBilevelSPEProblem.IsLeaderFeasible z q :=
    eflSampleNetwork.isLeaderFeasible_iff.mpr
      ⟨fun _ ↦ ⟨by norm_num [q], by simp [z, q, eflSampleNetwork]; norm_num⟩,
       fun _ ↦ Or.inr rfl, by rw [hfin, Finset.sum_singleton]; norm_num [q, eflSampleNetwork]⟩
  have hsingle : eflSampleNetwork.toBilevelSPEProblem.IsSingleLevelFeasible z q
      (eflPack f D S) 0 π0 π1 0 0 0 0 := by
    have hs := sample_kkt hlead; dsimp only at hs
    have hq4 : q ⟨0, by decide⟩ = 4 := rfl
    rw [hq4] at hs
    rwa [show WithLp.toLp 2 ![4 / 2, 4 / 2, 4] = f from by ext a; fin_cases a <;> norm_num [f],
      show WithLp.toLp 2 ![4 + 4 / 2] = D from by ext d; fin_cases d; norm_num [D],
      show WithLp.toLp 2 ![4 - 4 / 2] = S from by ext s; fin_cases s; norm_num [S],
      show WithLp.toLp 2 (fun _ : {n : Fin 3 // n ∈ eflSampleNetwork.N0} ↦ 9 - 4) = π0 from by
        ext i; norm_num [π0],
      show WithLp.toLp 2 (fun n : {n : Fin 3 // n ∉ eflSampleNetwork.N0} ↦ if n.1 = 1 then
        10 - 4 / 2 else 16 - 4 / 2) = π1 from by
          ext ⟨n, hn⟩; rcases sample_ne0 hn with rfl | rfl <;> norm_num [π1]] at hs
  refine ⟨hlead, ?_,
      (eflSampleNetwork.isSingleLevelFeasible_toBilevelSPEProblem_iff.mp hsingle).2, ?_⟩
  · have hvi := (eflSampleNetwork.toBilevelSPEProblem.isFollowerVISol_iff_exists_isFollowerKKT
      hasSymmetricJacobian_eflSampleNetwork isStrictlyMonotonePhi_eflSampleNetwork).mpr
      ⟨_, _, _, _, _, _,
        (eflSampleNetwork.toBilevelSPEProblem.isSingleLevelFeasible_iff.mp hsingle).2.2.2⟩
    simpa using eflSampleNetwork.isFollowerVISol_toBilevelSPEProblem_iff.mp hvi
  · rw [eflSampleNetwork.leaderObj_toBilevelSPEProblem, PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, hfin, Finset.sum_singleton, PiLp.sub_apply]
    simp [eflSampleNetwork]; norm_num
/-- Exact equality `dualOptVal = kktOptVal = bilevelOptVal` for `eflSampleNetwork`. -/
theorem dualOptVal_eq_kktOptVal_eq_bilevelOptVal_eflSampleNetwork :
    eflSampleNetwork.toBilevelSPEProblem.dualOptVal =
        eflSampleNetwork.toBilevelSPEProblem.kktOptVal ∧
      eflSampleNetwork.toBilevelSPEProblem.kktOptVal =
        eflSampleNetwork.toBilevelSPEProblem.bilevelOptVal :=
  ⟨eflSampleNetwork.toBilevelSPEProblem.dualOptVal_eq_kktOptVal,
   eflSampleNetwork.toBilevelSPEProblem.kktOptVal_eq_bilevelOptVal
     hasSymmetricJacobian_eflSampleNetwork isStrictlyMonotonePhi_eflSampleNetwork⟩
/-- Exact bilevel optimal value `345 / 32` (`10.78125`) of `toyExampleProblem`. -/
theorem bilevelOptVal_toyExampleProblem :
    toyExampleProblem.bilevelOptVal = ((345 / 32 : ℝ) : EReal) :=
  (toyExampleProblem.kktOptVal_eq_bilevelOptVal
    hasSymmetricJacobian_toyExampleProblem isStrictlyMonotonePhi_toyExampleProblem).symm.trans
    kktOptVal_toyExampleProblem
end ConcreteWitness

end Papers.arxiv_2309_13502
