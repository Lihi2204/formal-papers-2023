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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2309_13502.Defs

import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Strength of Continuous Relaxations for Affine and Coercive SPE Operators (`arXiv:2309.13502v3`)

Formalization of Section 3.3 (`sec:AffineCase` and `sec:ToyExample`) of Goyal and Richard
(`arXiv:2309.13502v3`), comparing continuous relaxations of the KKT-based and Lagrangian
duality-based single-level formulations under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2309.13502».affinePhi`, `hasSymmetricJacobian_affinePhi`,
  `isStrictlyMonotonePhi_affinePhi`, `surjective_affinePhi`: affine follower operator `R y + r`.
* `Papers.«arxiv-2309.13502».BilevelSPEProblem.IsAffinePartitionedRelaxedKKT`,
  `BilevelSPEProblem.affineDualRelaxObj`, `BilevelSPEProblem.kktRelaxOptVal_eq_affine`,
  `BilevelSPEProblem.dualRelaxOptVal_eq_affine`: partitioned affine relaxation system and objective.
* `Papers.«arxiv-2309.13502».BilevelSPEProblem.IsAffineUnboundedRay`,
  `BilevelSPEProblem.kktRelaxOptVal_eq_top_of_isAffineUnboundedRay`: homogeneous ray certificate
  for unboundedness of the continuous KKT relaxation (`kktRelaxOptVal = ⊤`).
* `Papers.«arxiv-2309.13502».BilevelSPEProblem.dualRelaxOptVal_lt_top_of_coercive`,
  `BilevelSPEProblem.dualRelaxOptVal_lt_top_of_posDef_of_h_eq_zero`, `remark8Phi`: boundedness of
  `dualRelaxOptVal` (`< ⊤`) for coercive and positive-definite affine operators when `h = 0`.
* `Papers.«arxiv-2309.13502».toyExampleProblem`: equilibrium facility location toy instance with
  `kktRelaxOptVal = ⊤`, `dualRelaxOptVal < ⊤`, and `kktOptVal = dualOptVal = 345 / 32`.

## Source correspondence

* `sn-article_normal.tex:725-801` (`sec:AffineCase`, `constrs:AffineCase`, `eq:SLv2-MPCC-Relax`,
  `eq:SLv2-LagrDual-Relax`) -> `affinePhi`, `submatrixUnbd`, `submatrixBd`, `subvecUnbd`,
  `subvecBd`, `identityBd`, `BilevelSPEProblem.IsAffinePartitionedRelaxedKKT`,
  `BilevelSPEProblem.affineDualRelaxObj`, `BilevelSPEProblem.kktRelaxOptVal_eq_affine`,
  `BilevelSPEProblem.dualRelaxOptVal_eq_affine`
* `sn-article_normal.tex:802-839` (`lemma:Unbd_ReformI`, `eq:SystemOfEqns_UnbdRay`) ->
  `BilevelSPEProblem.IsAffineUnboundedRay`, `BilevelSPEProblem.isAffineUnboundedRay_iff_block`,
  `BilevelSPEProblem.kktRelaxOptVal_eq_top_of_isAffineUnboundedRay`
* `sn-article_normal.tex:846-880` (`lemma:BndRelaxII`, Remark 7, Remark 8) ->
  `BilevelSPEProblem.dualRelaxOptVal_lt_top_of_posDef_of_h_eq_zero`,
  `BilevelSPEProblem.kktRelaxOptVal_eq_top_and_dualRelaxOptVal_lt_top`,
  `BilevelSPEProblem.dualRelaxOptVal_lt_top_of_coercive`, `remark8Phi`
* `sn-article_normal.tex:883-936` (`sec:ToyExample`) -> `toyExampleProblem`,
  `kktRelaxOptVal_toyExampleProblem`, `dualRelaxOptVal_lt_top_toyExampleProblem`,
  `kktOptVal_toyExampleProblem`, `dualOptVal_toyExampleProblem`
-/

public section
noncomputable section

open Filter Set
open scoped Topology InnerProductSpace BigOperators Matrix

namespace Papers.arxiv_2309_13502

/-! ### 1. Affine Follower Operator and Partitioned Relaxation System -/

section AffineOperator

variable {ιY : Type*} [Fintype ιY]

/-- Affine follower variational inequality cost operator `Φ(y) = R y + r`. -/
def affinePhi (R : Matrix ιY ιY ℝ) (r : EuclideanSpace ℝ ιY) :
    EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιY := fun y ↦ matVec R y + r

theorem affinePhi_def (R : Matrix ιY ιY ℝ) (r : EuclideanSpace ℝ ιY) :
    affinePhi R r = fun y ↦ matVec R y + r := by rfl

@[simp] theorem affinePhi_apply (R : Matrix ιY ιY ℝ) (r y : EuclideanSpace ℝ ιY) :
    affinePhi R r y = matVec R y + r := by rfl

/-- Continuity of the affine operator `affinePhi R r`. -/
theorem continuous_affinePhi (R : Matrix ιY ιY ℝ) (r : EuclideanSpace ℝ ιY) :
    Continuous (affinePhi R r) := (continuous_matVec R).add continuous_const

/-- Radial Poincaré potential of `affinePhi R r` equals `(1 / 2) * ⟪y, R y⟫ + ⟪r, y⟫`. -/
theorem radialPotentialPhi_affinePhi (R : Matrix ιY ιY ℝ) (r y : EuclideanSpace ℝ ιY) :
    radialPotentialPhi (affinePhi R r) y = (1 / 2 : ℝ) * ⟪y, matVec R y⟫_ℝ + ⟪r, y⟫_ℝ := by
  rw [affinePhi_def]; exact radialPotentialPhi_affine R r y

/-- An affine operator `affinePhi R r` has symmetric Jacobian whenever `R` is symmetric. -/
theorem hasSymmetricJacobian_affinePhi {R : Matrix ιY ιY ℝ} (hR : R.IsSymm)
    (r : EuclideanSpace ℝ ιY) : HasSymmetricJacobian (affinePhi R r) := by
  rw [hasSymmetricJacobian_iff]
  have hclm : affinePhi R r = fun y ↦ matVecCLM R y + r := by ext y i; simp
  refine ⟨hclm ▸ (matVecCLM R).contDiff.add contDiff_const, fun y u v ↦ ?_⟩
  have hfd : HasFDerivAt (affinePhi R r) (matVecCLM R) y := by
    rw [affinePhi_def]; exact (hasFDerivAt_matVec R y).add_const r
  rw [hfd.fderiv, matVecCLM_apply, matVecCLM_apply, inner_matVec_left, hR.eq]

/-- An affine operator `affinePhi R r` is globally strictly monotone when `R` is `PosDef`. -/
theorem isStrictlyMonotonePhi_affinePhi {R : Matrix ιY ιY ℝ} (hR : R.PosDef)
    (r : EuclideanSpace ℝ ιY) : IsStrictlyMonotonePhi (affinePhi R r) := by
  rw [isStrictlyMonotonePhi_iff]; intro y₁ y₂ hne
  have hd : (y₁ - y₂).ofLp ≠ 0 := fun h0 ↦
    hne (by ext i; simpa [sub_eq_zero] using congrFun h0 i)
  rw [affinePhi_apply, affinePhi_apply, add_sub_add_right_eq_sub, ← matVec_sub,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, matVec_def, WithLp.ofLp_toLp]
  simpa using hR.dotProduct_mulVec_pos hd

/-- An affine operator `affinePhi R r` with positive definite `R` is surjective. -/
theorem surjective_affinePhi {R : Matrix ιY ιY ℝ} (hR : R.PosDef)
    (r : EuclideanSpace ℝ ιY) : Function.Surjective (affinePhi R r) := by
  have hinj : Function.Injective (matVecCLM R).toLinearMap := fun u v huv ↦
    (isStrictlyMonotonePhi_affinePhi hR 0).injective (by simpa [affinePhi_apply] using huv)
  intro b; obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hinj (b - r)
  exact ⟨y, by rw [affinePhi_apply, show matVec R y = b - r by simpa using hy, sub_add_cancel]⟩

end AffineOperator

section PartitionedSystem

variable {κ ι ιZ ιX ιEq1 ιY ιW : Type*}

/-- Subtype of coordinates where the extended upper bound equals `⊤` (`+∞`). -/
abbrev UnboundedIdx (ubar : ι → WithTop ℝ) : Type _ := {i : ι // ubar i = ⊤}

/-- Subtype of coordinates where the extended upper bound is finite (`≠ ⊤`). -/
abbrev BoundedIdx (ubar : ι → WithTop ℝ) : Type _ := {i : ι // ubar i ≠ ⊤}

/-- Column submatrix `M_U` restricted to unbounded coordinates `{i // ubar i = ⊤}`. -/
def submatrixUnbd (ubar : ι → WithTop ℝ) (M : Matrix κ ι ℝ) :
    Matrix κ (UnboundedIdx ubar) ℝ := fun k j ↦ M k j.1

theorem submatrixUnbd_def (ubar : ι → WithTop ℝ) (M : Matrix κ ι ℝ) :
    submatrixUnbd ubar M = fun k j ↦ M k j.1 := by rfl

@[simp] theorem submatrixUnbd_apply (ubar : ι → WithTop ℝ) (M : Matrix κ ι ℝ)
    (k : κ) (j : UnboundedIdx ubar) : submatrixUnbd ubar M k j = M k j.1 := by rfl

/-- Column submatrix `M_B` restricted to bounded coordinates `{i // ubar i ≠ ⊤}`. -/
def submatrixBd (ubar : ι → WithTop ℝ) (M : Matrix κ ι ℝ) :
    Matrix κ (BoundedIdx ubar) ℝ := fun k j ↦ M k j.1

theorem submatrixBd_def (ubar : ι → WithTop ℝ) (M : Matrix κ ι ℝ) :
    submatrixBd ubar M = fun k j ↦ M k j.1 := by rfl

@[simp] theorem submatrixBd_apply (ubar : ι → WithTop ℝ) (M : Matrix κ ι ℝ)
    (k : κ) (j : BoundedIdx ubar) : submatrixBd ubar M k j = M k j.1 := by rfl

/-- Identity column submatrix `I_B` selecting columns with finite upper bound (`ubar j ≠ ⊤`). -/
def identityBd (ubar : ι → WithTop ℝ) : Matrix ι (BoundedIdx ubar) ℝ := by
  classical exact submatrixBd ubar (1 : Matrix ι ι ℝ)

@[simp] theorem identityBd_eq_submatrixBd_one [DecidableEq ι] (ubar : ι → WithTop ℝ) :
    identityBd ubar = submatrixBd ubar (1 : Matrix ι ι ℝ) := by
  ext i j; simp [identityBd, Matrix.one_apply]

/-- Subvector `v_U` restricted to unbounded coordinates `{i // ubar i = ⊤}`. -/
def subvecUnbd (ubar : ι → WithTop ℝ) (v : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (UnboundedIdx ubar) := WithLp.toLp 2 (fun i ↦ v i.1)

theorem subvecUnbd_def (ubar : ι → WithTop ℝ) (v : EuclideanSpace ℝ ι) :
    subvecUnbd ubar v = WithLp.toLp 2 (fun i ↦ v i.1) := by rfl

@[simp] theorem subvecUnbd_apply (ubar : ι → WithTop ℝ) (v : EuclideanSpace ℝ ι)
    (i : UnboundedIdx ubar) : subvecUnbd ubar v i = v i.1 := by rfl

/-- Subvector `v_B` restricted to bounded coordinates `{i // ubar i ≠ ⊤}`. -/
def subvecBd (ubar : ι → WithTop ℝ) (v : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (BoundedIdx ubar) := WithLp.toLp 2 (fun i ↦ v i.1)

theorem subvecBd_def (ubar : ι → WithTop ℝ) (v : EuclideanSpace ℝ ι) :
    subvecBd ubar v = WithLp.toLp 2 (fun i ↦ v i.1) := by rfl

@[simp] theorem subvecBd_apply (ubar : ι → WithTop ℝ) (v : EuclideanSpace ℝ ι)
    (i : BoundedIdx ubar) : subvecBd ubar v i = v i.1 := by rfl

/-- Column-partition identity `M_U v_U + M_B v_B = M v` for any matrix `M` and vector `v`. -/
theorem matVec_submatrixUnbd_add_submatrixBd [Fintype ι] (ubar : ι → WithTop ℝ)
    (M : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) :
    matVec (submatrixUnbd ubar M) (subvecUnbd ubar v) +
      matVec (submatrixBd ubar M) (subvecBd ubar v) = matVec M v := by
  ext k; simp only [PiLp.add_apply, matVec_apply, Matrix.mulVec, dotProduct, submatrixUnbd_apply,
    subvecUnbd_apply, submatrixBd_apply, subvecBd_apply]
  exact Fintype.sum_subtype_add_sum_subtype (fun i ↦ ubar i = ⊤) (fun i ↦ M k i * v i)

private theorem matVec_identityBd_apply [Fintype ι] (ubar : ι → WithTop ℝ)
    (θBd : EuclideanSpace ℝ (BoundedIdx ubar)) (i : ι) :
    matVec (identityBd ubar) θBd i = if hi : ubar i ≠ ⊤ then θBd ⟨i, hi⟩ else 0 := by
  classical
  rw [identityBd_eq_submatrixBd_one]
  simp only [matVec_apply, Matrix.mulVec, dotProduct, submatrixBd_apply]
  split_ifs with hi
  · refine (Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hne ↦ ?_)
      fun hmem ↦ False.elim (hmem (Finset.mem_univ _))).trans (by simp)
    simp [show i ≠ j.1 from fun h ↦ hne (Subtype.ext h.symm)]
  · push Not at hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [show i ≠ j.1 from fun h ↦ j.2 (h ▸ hi)]

private theorem matVec_identityBd_subvecBd [Fintype ι] {ubar : ι → WithTop ℝ}
    {θ : EuclideanSpace ℝ ι} (hθ : ∀ i, ubar i = ⊤ → θ i = 0) :
    matVec (identityBd ubar) (subvecBd ubar θ) = θ := by
  ext i; rw [matVec_identityBd_apply]; split_ifs with hi
  · rfl
  · push Not at hi; exact (hθ i hi).symm

/-- Partitioned affine follower relaxed-KKT constraint system separating unbounded (`U`) and
bounded (`B`) primal variables and keeping bounded upper-bound dual multipliers `θ_B^y`, `θ_B^w`. -/
def BilevelSPEProblem.IsAffinePartitionedRelaxedKKT [Fintype ιY] [Fintype ιW] [Fintype ιX]
    [Fintype ιEq1] (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) (R : Matrix ιY ιY ℝ)
    (r : EuclideanSpace ℝ ιY) (x : EuclideanSpace ℝ ιX) (y : EuclideanSpace ℝ ιY)
    (w : EuclideanSpace ℝ ιW) (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (μy : EuclideanSpace ℝ ιY) (μw : EuclideanSpace ℝ ιW)
    (θyBd : EuclideanSpace ℝ (BoundedIdx P.ybar))
    (θwBd : EuclideanSpace ℝ (BoundedIdx P.wbar)) : Prop :=
  (matVec (submatrixUnbd P.ybar P.G0) (subvecUnbd P.ybar y) +
      matVec (submatrixUnbd P.wbar P.H0) (subvecUnbd P.wbar w)) +
    (matVec (submatrixBd P.ybar P.G0) (subvecBd P.ybar y) +
      matVec (submatrixBd P.wbar P.H0) (subvecBd P.wbar w)) = P.h0 + x ∧
  (matVec (submatrixUnbd P.ybar P.G1) (subvecUnbd P.ybar y) +
      matVec (submatrixUnbd P.wbar P.H1) (subvecUnbd P.wbar w)) +
    (matVec (submatrixBd P.ybar P.G1) (subvecBd P.ybar y) +
      matVec (submatrixBd P.wbar P.H1) (subvecBd P.wbar w)) = P.h1 ∧
  (matVec (submatrixUnbd P.ybar R) (subvecUnbd P.ybar y) + matVec P.G0ᵀ π0 +
      matVec P.G1ᵀ π1 - μy + matVec (identityBd P.ybar) θyBd) +
    matVec (submatrixBd P.ybar R) (subvecBd P.ybar y) = -r ∧
  matVec P.H0ᵀ π0 + matVec P.H1ᵀ π1 - μw + matVec (identityBd P.wbar) θwBd = 0 ∧
  (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ w j) ∧
  (∀ i : BoundedIdx P.ybar, subvecBd P.ybar y i ≤ untopZero (P.ybar i.1)) ∧
  (∀ j : BoundedIdx P.wbar, subvecBd P.wbar w j ≤ untopZero (P.wbar j.1)) ∧
  (∀ i, 0 ≤ μy i) ∧ (∀ j, 0 ≤ μw j) ∧ (∀ i, 0 ≤ θyBd i) ∧ (∀ j, 0 ≤ θwBd j)

/-- Partitioned objective of the affine Lagrangian duality relaxation using bounded upper-bound
subvectors `θ_B^y` and `θ_B^w`. -/
def BilevelSPEProblem.affineDualRelaxObj [Fintype ιZ] [Fintype ιX] [Fintype ιEq1] [Fintype ιY]
    [Fintype ιW] (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) (R : Matrix ιY ιY ℝ)
    (r : EuclideanSpace ℝ ιY) (z : EuclideanSpace ℝ ιZ) (x : EuclideanSpace ℝ ιX)
    (y : EuclideanSpace ℝ ιY) (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (θyBd : EuclideanSpace ℝ (BoundedIdx P.ybar))
    (θwBd : EuclideanSpace ℝ (BoundedIdx P.wbar)) : ℝ :=
  -⟪y, matVec R y⟫_ℝ - ⟪r, y⟫_ℝ - (∑ j : BoundedIdx P.wbar, untopZero (P.wbar j.1) * θwBd j)
    - (∑ i : BoundedIdx P.ybar, untopZero (P.ybar i.1) * θyBd i)
    - ⟪P.h0, π0⟫_ℝ - ⟪P.h1, π1⟫_ℝ - ⟪P.cx, x⟫_ℝ - ⟪P.cz, z⟫_ℝ

theorem BilevelSPEProblem.affineDualRelaxObj_def [Fintype ιZ] [Fintype ιX] [Fintype ιEq1]
    [Fintype ιY] [Fintype ιW] (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) (R : Matrix ιY ιY ℝ)
    (r : EuclideanSpace ℝ ιY) (z : EuclideanSpace ℝ ιZ) (x : EuclideanSpace ℝ ιX)
    (y : EuclideanSpace ℝ ιY) (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (θyBd : EuclideanSpace ℝ (BoundedIdx P.ybar))
    (θwBd : EuclideanSpace ℝ (BoundedIdx P.wbar)) :
    P.affineDualRelaxObj R r z x y π0 π1 θyBd θwBd =
      -⟪y, matVec R y⟫_ℝ - ⟪r, y⟫_ℝ - (∑ j : BoundedIdx P.wbar, untopZero (P.wbar j.1) * θwBd j)
        - (∑ i : BoundedIdx P.ybar, untopZero (P.ybar i.1) * θyBd i)
        - ⟪P.h0, π0⟫_ℝ - ⟪P.h1, π1⟫_ℝ - ⟪P.cx, x⟫_ℝ - ⟪P.cz, z⟫_ℝ := by rfl

private theorem matVec_partition_pair [Fintype ιY] [Fintype ιW] (ybar : ιY → WithTop ℝ)
    (wbar : ιW → WithTop ℝ) (G : Matrix κ ιY ℝ) (H : Matrix κ ιW ℝ)
    (y : EuclideanSpace ℝ ιY) (w : EuclideanSpace ℝ ιW) :
    (matVec (submatrixUnbd ybar G) (subvecUnbd ybar y) +
        matVec (submatrixUnbd wbar H) (subvecUnbd wbar w)) +
      (matVec (submatrixBd ybar G) (subvecBd ybar y) +
        matVec (submatrixBd wbar H) (subvecBd wbar w)) = matVec G y + matVec H w := by
  rw [← matVec_submatrixUnbd_add_submatrixBd ybar G y,
    ← matVec_submatrixUnbd_add_submatrixBd wbar H w]; abel

/-- Equivalence between `IsFollowerRelaxedKKT` and `IsAffinePartitionedRelaxedKKT` when
`P.phi = affinePhi R r`. -/
theorem BilevelSPEProblem.isFollowerRelaxedKKT_iff_isAffinePartitionedRelaxedKKT
    [Fintype ιY] [Fintype ιW] [Fintype ιX] [Fintype ιEq1]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) {R : Matrix ιY ιY ℝ} {r : EuclideanSpace ℝ ιY}
    (hphi : P.phi = affinePhi R r) {x π0 : EuclideanSpace ℝ ιX} {y μy θy : EuclideanSpace ℝ ιY}
    {w μw θw : EuclideanSpace ℝ ιW} {π1 : EuclideanSpace ℝ ιEq1} :
    P.IsFollowerRelaxedKKT x y w π0 π1 μy θy μw θw ↔
      (∀ i, P.ybar i = ⊤ → θy i = 0) ∧ (∀ j, P.wbar j = ⊤ → θw j = 0) ∧
        P.IsAffinePartitionedRelaxedKKT R r x y w π0 π1 μy μw
          (subvecBd P.ybar θy) (subvecBd P.wbar θw) := by
  rw [P.isFollowerRelaxedKKT_iff, P.mem_followerSet_iff, hphi, affinePhi_apply]
  unfold BilevelSPEProblem.IsAffinePartitionedRelaxedKKT
  rw [matVec_partition_pair P.ybar P.wbar P.G0 P.H0 y w,
    matVec_partition_pair P.ybar P.wbar P.G1 P.H1 y w]
  constructor
  · rintro ⟨⟨heq0, heq1, hyb, hwb⟩, hμy, hμw, hθy, hθw, hstaty, hstatw⟩
    rw [isFiniteBoundMultiplier_iff] at hθy hθw
    rw [matVec_identityBd_subvecBd hθy.2, matVec_identityBd_subvecBd hθw.2]
    refine ⟨hθy.2, hθw.2, by rw [← heq0, sub_add_cancel, add_comm], heq1, ?_,
      by convert hstatw using 1; abel, fun i ↦ (hyb i).1, fun j ↦ (hwb j).1,
      fun i ↦ le_untopZero_of_le_ne_top i.2 (hyb i.1).2,
      fun j ↦ le_untopZero_of_le_ne_top j.2 (hwb j.1).2,
      hμy, hμw, fun i ↦ hθy.1 i.1, fun j ↦ hθw.1 j.1⟩
    have hsum : (matVec (submatrixUnbd P.ybar R) (subvecUnbd P.ybar y) + matVec P.G0ᵀ π0 +
        matVec P.G1ᵀ π1 - μy + θy) + matVec (submatrixBd P.ybar R) (subvecBd P.ybar y) =
        matVec R y + matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy := by
      rw [← matVec_submatrixUnbd_add_submatrixBd P.ybar R y]; abel
    rw [hsum]; ext i; have hi := congrArg (· i) hstaty
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply] at hi ⊢; linarith
  · rintro ⟨hθy_top, hθw_top, heq0, heq1, hstaty, hstatw, hy0, hw0, hyb, hwb,
      hμy, hμw, hθy0, hθw0⟩
    rw [matVec_identityBd_subvecBd hθy_top] at hstaty
    rw [matVec_identityBd_subvecBd hθw_top] at hstatw
    refine ⟨⟨by rw [heq0]; abel, heq1,
      fun i ↦ ⟨hy0 i, if hi : P.ybar i = ⊤ then hi ▸ le_top
        else (le_withTop_iff_of_ne_top hi).mpr (hyb ⟨i, hi⟩)⟩,
      fun j ↦ ⟨hw0 j, if hj : P.wbar j = ⊤ then hj ▸ le_top
        else (le_withTop_iff_of_ne_top hj).mpr (hwb ⟨j, hj⟩)⟩⟩, hμy, hμw,
      isFiniteBoundMultiplier_iff.mpr ⟨fun i ↦ if hi : P.ybar i = ⊤ then by rw [hθy_top i hi]
        else hθy0 ⟨i, hi⟩, hθy_top⟩,
      isFiniteBoundMultiplier_iff.mpr ⟨fun j ↦ if hj : P.wbar j = ⊤ then by rw [hθw_top j hj]
        else hθw0 ⟨j, hj⟩, hθw_top⟩, ?_, by convert hstatw using 1; abel⟩
    have hR : matVec R y + matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy = -r := by
      rw [← matVec_submatrixUnbd_add_submatrixBd P.ybar R y]; convert hstaty using 1; abel
    ext i; have hi := congrArg (· i) hR
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply] at hi ⊢; linarith

private theorem sum_untopZero_mul_eq_subvecBd [Fintype ι] (ubar : ι → WithTop ℝ)
    (θ : EuclideanSpace ℝ ι) :
    ∑ i : ι, untopZero (ubar i) * θ i =
      ∑ i : BoundedIdx ubar, untopZero (ubar i.1) * subvecBd ubar θ i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ ubar i = ⊤)
    (fun i ↦ untopZero (ubar i) * θ i)]
  have h0 : ∑ i : UnboundedIdx ubar, untopZero (ubar i.1) * θ i.1 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [i.2, untopZero_top, zero_mul]
  rw [h0, zero_add]; rfl

/-- Agreement of `dualFormulationObj` and `affineDualRelaxObj` when `P.phi = affinePhi R r`. -/
theorem BilevelSPEProblem.dualFormulationObj_eq_affineDualRelaxObj
    [Fintype ιZ] [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) {R : Matrix ιY ιY ℝ} {r : EuclideanSpace ℝ ιY}
    (hphi : P.phi = affinePhi R r) (z : EuclideanSpace ℝ ιZ) (x : EuclideanSpace ℝ ιX)
    (y : EuclideanSpace ℝ ιY) (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (θy : EuclideanSpace ℝ ιY) (θw : EuclideanSpace ℝ ιW) :
    P.dualFormulationObj z x y π0 π1 θy θw =
      P.affineDualRelaxObj R r z x y π0 π1 (subvecBd P.ybar θy) (subvecBd P.wbar θw) := by
  rw [P.dualFormulationObj_def, P.affineDualRelaxObj_def, hphi, affinePhi_apply, inner_add_left,
    real_inner_comm (matVec R y) y, sum_untopZero_mul_eq_subvecBd P.ybar θy,
    sum_untopZero_mul_eq_subvecBd P.wbar θw]; ring

private theorem lift_identityBd [Fintype ι] (ubar : ι → WithTop ℝ)
    (θBd : EuclideanSpace ℝ (BoundedIdx ubar)) :
    (∀ i, ubar i = ⊤ → matVec (identityBd ubar) θBd i = 0) ∧
      subvecBd ubar (matVec (identityBd ubar) θBd) = θBd :=
  ⟨fun i hi ↦ by
    rw [matVec_identityBd_apply]
    split_ifs with h
    · exact False.elim (h hi)
    · rfl,
   by
    ext ⟨i, hi⟩
    rw [subvecBd_apply, matVec_identityBd_apply]
    split_ifs with h
    · rfl
    · exact False.elim (h hi)⟩

private theorem lift_isRelaxedSingleLevelFeasible [Fintype ιX] [Fintype ιEq1]
    [Fintype ιY] [Fintype ιW] {P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW} {R : Matrix ιY ιY ℝ}
    {r : EuclideanSpace ℝ ιY} (hphi : P.phi = affinePhi R r) {z : EuclideanSpace ℝ ιZ}
    {x π0 : EuclideanSpace ℝ ιX} {y μy : EuclideanSpace ℝ ιY} {w μw : EuclideanSpace ℝ ιW}
    {π1 : EuclideanSpace ℝ ιEq1} {θyBd : EuclideanSpace ℝ (BoundedIdx P.ybar)}
    {θwBd : EuclideanSpace ℝ (BoundedIdx P.wbar)} (hl : P.IsLeaderRelaxedFeasible z x)
    (hπ0 : ∀ i, 0 ≤ π0 i) (hπ1 : ∀ j, 0 ≤ π1 j)
    (hpart : P.IsAffinePartitionedRelaxedKKT R r x y w π0 π1 μy μw θyBd θwBd) :
    P.IsRelaxedSingleLevelFeasible z x y w π0 π1 μy (matVec (identityBd P.ybar) θyBd) μw
      (matVec (identityBd P.wbar) θwBd) := by
  obtain ⟨hθy_top, hθy_sub⟩ := lift_identityBd P.ybar θyBd
  obtain ⟨hθw_top, hθw_sub⟩ := lift_identityBd P.wbar θwBd
  refine P.isRelaxedSingleLevelFeasible_iff.mpr ⟨hl, hπ0, hπ1, ?_⟩
  rw [P.isFollowerRelaxedKKT_iff_isAffinePartitionedRelaxedKKT hphi, hθy_sub, hθw_sub]
  exact ⟨hθy_top, hθw_top, hpart⟩

/-- Partitioned formulation of `kktRelaxOptVal` when `P.phi = affinePhi R r`. -/
theorem BilevelSPEProblem.kktRelaxOptVal_eq_affine [Fintype ιZ] [Fintype ιX] [Fintype ιEq1]
    [Fintype ιY] [Fintype ιW] (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) {R : Matrix ιY ιY ℝ}
    {r : EuclideanSpace ℝ ιY} (hphi : P.phi = affinePhi R r) :
    P.kktRelaxOptVal =
      sSup {val : EReal | ∃ z x y w π0 π1 μy μw θyBd θwBd,
        P.IsLeaderRelaxedFeasible z x ∧ (∀ i, 0 ≤ π0 i) ∧ (∀ j, 0 ≤ π1 j) ∧
        P.IsAffinePartitionedRelaxedKKT R r x y w π0 π1 μy μw θyBd θwBd ∧
        val = (P.leaderObj z x π0 : EReal)} := by
  rw [P.kktRelaxOptVal_def]; congr 1; ext val; constructor
  · rintro ⟨z, x, y, w, π0, π1, μy, θy, μw, θw, hfeas, rfl⟩
    obtain ⟨hl, hπ0, hπ1, hkkt⟩ := P.isRelaxedSingleLevelFeasible_iff.mp hfeas
    exact ⟨z, x, y, w, π0, π1, μy, μw, subvecBd P.ybar θy, subvecBd P.wbar θw, hl, hπ0, hπ1,
      ((P.isFollowerRelaxedKKT_iff_isAffinePartitionedRelaxedKKT hphi).mp hkkt).2.2, rfl⟩
  · rintro ⟨z, x, y, w, π0, π1, μy, μw, θyBd, θwBd, hl, hπ0, hπ1, hpart, rfl⟩
    exact ⟨z, x, y, w, π0, π1, μy, _, μw, _,
      lift_isRelaxedSingleLevelFeasible hphi hl hπ0 hπ1 hpart, rfl⟩

/-- Partitioned formulation of `dualRelaxOptVal` when `P.phi = affinePhi R r`. -/
theorem BilevelSPEProblem.dualRelaxOptVal_eq_affine [Fintype ιZ] [Fintype ιX] [Fintype ιEq1]
    [Fintype ιY] [Fintype ιW] (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) {R : Matrix ιY ιY ℝ}
    {r : EuclideanSpace ℝ ιY} (hphi : P.phi = affinePhi R r) :
    P.dualRelaxOptVal =
      sSup {val : EReal | ∃ z x y w π0 π1 μy μw θyBd θwBd,
        P.IsLeaderRelaxedFeasible z x ∧ (∀ i, 0 ≤ π0 i) ∧ (∀ j, 0 ≤ π1 j) ∧
        P.IsAffinePartitionedRelaxedKKT R r x y w π0 π1 μy μw θyBd θwBd ∧
        val = (P.affineDualRelaxObj R r z x y π0 π1 θyBd θwBd : EReal)} := by
  rw [P.dualRelaxOptVal_def]; congr 1; ext val; constructor
  · rintro ⟨z, x, y, w, π0, π1, μy, θy, μw, θw, hfeas, rfl⟩
    obtain ⟨hl, hπ0, hπ1, hkkt⟩ := P.isRelaxedSingleLevelFeasible_iff.mp hfeas
    refine ⟨z, x, y, w, π0, π1, μy, μw, subvecBd P.ybar θy, subvecBd P.wbar θw, hl, hπ0, hπ1,
      ((P.isFollowerRelaxedKKT_iff_isAffinePartitionedRelaxedKKT hphi).mp hkkt).2.2, ?_⟩
    rw [P.dualFormulationObj_eq_affineDualRelaxObj hphi]
  · rintro ⟨z, x, y, w, π0, π1, μy, μw, θyBd, θwBd, hl, hπ0, hπ1, hpart, rfl⟩
    refine ⟨z, x, y, w, π0, π1, μy, _, μw, _,
      lift_isRelaxedSingleLevelFeasible hphi hl hπ0 hπ1 hpart, ?_⟩
    rw [P.dualFormulationObj_eq_affineDualRelaxObj hphi, (lift_identityBd P.ybar θyBd).2,
      (lift_identityBd P.wbar θwBd).2]

end PartitionedSystem

/-! ### 2. Unbounded Ray Certificate for the Affine KKT Relaxation -/

section UnboundedRay

variable {ιZ ιX ιEq1 ιY ιW : Type*}

section RayDefs

variable [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]

/-- Nonzero nonnegative homogeneous ray of the affine follower relaxed-KKT system vanishing on
bounded primal coordinates. -/
def BilevelSPEProblem.IsAffineUnboundedRay (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (R : Matrix ιY ιY ℝ) (yRay : EuclideanSpace ℝ ιY) (wRay : EuclideanSpace ℝ ιW)
    (π0Ray : EuclideanSpace ℝ ιX) (π1Ray : EuclideanSpace ℝ ιEq1)
    (μyRay θyRay : EuclideanSpace ℝ ιY) (μwRay θwRay : EuclideanSpace ℝ ιW) : Prop :=
  (∀ i, 0 ≤ yRay i) ∧ (∀ j, 0 ≤ wRay j) ∧ (∀ i, 0 ≤ π0Ray i) ∧ (∀ j, 0 ≤ π1Ray j) ∧
  (∀ i, 0 ≤ μyRay i) ∧ (∀ j, 0 ≤ μwRay j) ∧
  IsFiniteBoundMultiplier P.ybar θyRay ∧ IsFiniteBoundMultiplier P.wbar θwRay ∧
  (∀ i, P.ybar i ≠ ⊤ → yRay i = 0) ∧ (∀ j, P.wbar j ≠ ⊤ → wRay j = 0) ∧
  (yRay, wRay, π0Ray, π1Ray, μyRay, θyRay, μwRay, θwRay) ≠ 0 ∧
  matVec P.G0 yRay + matVec P.H0 wRay = 0 ∧ matVec P.G1 yRay + matVec P.H1 wRay = 0 ∧
  matVec R yRay + matVec P.G0ᵀ π0Ray + matVec P.G1ᵀ π1Ray + θyRay - μyRay = 0 ∧
  matVec P.H0ᵀ π0Ray + matVec P.H1ᵀ π1Ray + θwRay - μwRay = 0

theorem BilevelSPEProblem.isAffineUnboundedRay_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (R : Matrix ιY ιY ℝ) (yRay : EuclideanSpace ℝ ιY) (wRay : EuclideanSpace ℝ ιW)
    (π0Ray : EuclideanSpace ℝ ιX) (π1Ray : EuclideanSpace ℝ ιEq1)
    (μyRay θyRay : EuclideanSpace ℝ ιY) (μwRay θwRay : EuclideanSpace ℝ ιW) :
    P.IsAffineUnboundedRay R yRay wRay π0Ray π1Ray μyRay θyRay μwRay θwRay =
      ((∀ i, 0 ≤ yRay i) ∧ (∀ j, 0 ≤ wRay j) ∧ (∀ i, 0 ≤ π0Ray i) ∧ (∀ j, 0 ≤ π1Ray j) ∧
        (∀ i, 0 ≤ μyRay i) ∧ (∀ j, 0 ≤ μwRay j) ∧
        IsFiniteBoundMultiplier P.ybar θyRay ∧ IsFiniteBoundMultiplier P.wbar θwRay ∧
        (∀ i, P.ybar i ≠ ⊤ → yRay i = 0) ∧ (∀ j, P.wbar j ≠ ⊤ → wRay j = 0) ∧
        (yRay, wRay, π0Ray, π1Ray, μyRay, θyRay, μwRay, θwRay) ≠ 0 ∧
        matVec P.G0 yRay + matVec P.H0 wRay = 0 ∧ matVec P.G1 yRay + matVec P.H1 wRay = 0 ∧
        matVec R yRay + matVec P.G0ᵀ π0Ray + matVec P.G1ᵀ π1Ray + θyRay - μyRay = 0 ∧
        matVec P.H0ᵀ π0Ray + matVec P.H1ᵀ π1Ray + θwRay - μwRay = 0) := by rfl

@[simp] theorem BilevelSPEProblem.isAffineUnboundedRay_iff (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {R : Matrix ιY ιY ℝ} {yRay : EuclideanSpace ℝ ιY} {wRay : EuclideanSpace ℝ ιW}
    {π0Ray : EuclideanSpace ℝ ιX} {π1Ray : EuclideanSpace ℝ ιEq1}
    {μyRay θyRay : EuclideanSpace ℝ ιY} {μwRay θwRay : EuclideanSpace ℝ ιW} :
    P.IsAffineUnboundedRay R yRay wRay π0Ray π1Ray μyRay θyRay μwRay θwRay ↔
      (∀ i, 0 ≤ yRay i) ∧ (∀ j, 0 ≤ wRay j) ∧ (∀ i, 0 ≤ π0Ray i) ∧ (∀ j, 0 ≤ π1Ray j) ∧
        (∀ i, 0 ≤ μyRay i) ∧ (∀ j, 0 ≤ μwRay j) ∧
        IsFiniteBoundMultiplier P.ybar θyRay ∧ IsFiniteBoundMultiplier P.wbar θwRay ∧
        (∀ i, P.ybar i ≠ ⊤ → yRay i = 0) ∧ (∀ j, P.wbar j ≠ ⊤ → wRay j = 0) ∧
        (yRay, wRay, π0Ray, π1Ray, μyRay, θyRay, μwRay, θwRay) ≠ 0 ∧
        matVec P.G0 yRay + matVec P.H0 wRay = 0 ∧ matVec P.G1 yRay + matVec P.H1 wRay = 0 ∧
        matVec R yRay + matVec P.G0ᵀ π0Ray + matVec P.G1ᵀ π1Ray + θyRay - μyRay = 0 ∧
        matVec P.H0ᵀ π0Ray + matVec P.H1ᵀ π1Ray + θwRay - μwRay = 0 := Iff.rfl

/-- Equivalence between `IsAffineUnboundedRay` and the partitioned submatrix/subvector homogeneous
block system on unbounded primal coordinates and bounded dual upper-bound multipliers. -/
theorem BilevelSPEProblem.isAffineUnboundedRay_iff_block (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (R : Matrix ιY ιY ℝ) (yRay : EuclideanSpace ℝ ιY) (wRay : EuclideanSpace ℝ ιW)
    (π0Ray : EuclideanSpace ℝ ιX) (π1Ray : EuclideanSpace ℝ ιEq1)
    (μyRay θyRay : EuclideanSpace ℝ ιY) (μwRay θwRay : EuclideanSpace ℝ ιW) :
    P.IsAffineUnboundedRay R yRay wRay π0Ray π1Ray μyRay θyRay μwRay θwRay ↔
      (∀ i, 0 ≤ yRay i) ∧ (∀ j, 0 ≤ wRay j) ∧ (∀ i, 0 ≤ π0Ray i) ∧ (∀ j, 0 ≤ π1Ray j) ∧
      (∀ i, 0 ≤ μyRay i) ∧ (∀ j, 0 ≤ μwRay j) ∧
      IsFiniteBoundMultiplier P.ybar θyRay ∧ IsFiniteBoundMultiplier P.wbar θwRay ∧
      subvecBd P.ybar yRay = 0 ∧ subvecBd P.wbar wRay = 0 ∧
      (yRay, wRay, π0Ray, π1Ray, μyRay, θyRay, μwRay, θwRay) ≠ 0 ∧
      matVec (submatrixUnbd P.ybar P.G0) (subvecUnbd P.ybar yRay) +
        matVec (submatrixUnbd P.wbar P.H0) (subvecUnbd P.wbar wRay) = 0 ∧
      matVec (submatrixUnbd P.ybar P.G1) (subvecUnbd P.ybar yRay) +
        matVec (submatrixUnbd P.wbar P.H1) (subvecUnbd P.wbar wRay) = 0 ∧
      matVec (submatrixUnbd P.ybar R) (subvecUnbd P.ybar yRay) + matVec P.G0ᵀ π0Ray +
        matVec P.G1ᵀ π1Ray - μyRay + matVec (identityBd P.ybar) (subvecBd P.ybar θyRay) = 0 ∧
      matVec P.H0ᵀ π0Ray + matVec P.H1ᵀ π1Ray - μwRay +
        matVec (identityBd P.wbar) (subvecBd P.wbar θwRay) = 0 := by
  have hyBd : (∀ i, P.ybar i ≠ ⊤ → yRay i = 0) ↔ subvecBd P.ybar yRay = 0 :=
    ⟨fun h ↦ by ext i; exact h i.1 i.2, fun h i hi ↦ by simpa using congrArg (· ⟨i, hi⟩) h⟩
  have hwBd : (∀ j, P.wbar j ≠ ⊤ → wRay j = 0) ↔ subvecBd P.wbar wRay = 0 :=
    ⟨fun h ↦ by ext j; exact h j.1 j.2, fun h j hj ↦ by simpa using congrArg (· ⟨j, hj⟩) h⟩
  rw [P.isAffineUnboundedRay_iff, hyBd, hwBd]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun hθy ↦ and_congr_right fun hθw ↦ and_congr_right fun hy0 ↦
    and_congr_right fun hw0 ↦ and_congr_right fun _ ↦ ?_
  rw [← matVec_submatrixUnbd_add_submatrixBd P.ybar P.G0 yRay,
    ← matVec_submatrixUnbd_add_submatrixBd P.ybar P.G1 yRay,
    ← matVec_submatrixUnbd_add_submatrixBd P.ybar R yRay,
    ← matVec_submatrixUnbd_add_submatrixBd P.wbar P.H0 wRay,
    ← matVec_submatrixUnbd_add_submatrixBd P.wbar P.H1 wRay,
    hy0, hw0, matVec_zero, matVec_zero, matVec_zero, matVec_zero, matVec_zero,
    add_zero, add_zero, add_zero, add_zero, add_zero,
    matVec_identityBd_subvecBd (isFiniteBoundMultiplier_iff.mp hθy).2,
    matVec_identityBd_subvecBd (isFiniteBoundMultiplier_iff.mp hθw).2]
  rw [show matVec (submatrixUnbd P.ybar R) (subvecUnbd P.ybar yRay) + matVec P.G0ᵀ π0Ray +
        matVec P.G1ᵀ π1Ray - μyRay + θyRay = matVec (submatrixUnbd P.ybar R)
        (subvecUnbd P.ybar yRay) + matVec P.G0ᵀ π0Ray + matVec P.G1ᵀ π1Ray + θyRay - μyRay by abel,
      show matVec P.H0ᵀ π0Ray + matVec P.H1ᵀ π1Ray - μwRay + θwRay =
        matVec P.H0ᵀ π0Ray + matVec P.H1ᵀ π1Ray + θwRay - μwRay by abel]

/-- Perturbing a relaxed single-level feasible solution along an `IsAffineUnboundedRay` by any
nonnegative step size `ρ ≥ 0` preserves `IsRelaxedSingleLevelFeasible`. -/
theorem BilevelSPEProblem.isRelaxedSingleLevelFeasible_add_smul_of_isAffineUnboundedRay
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) {R : Matrix ιY ιY ℝ} {r : EuclideanSpace ℝ ιY}
    (hphi : P.phi = affinePhi R r) {zDot : EuclideanSpace ℝ ιZ}
    {xDot π0Dot π0Ray : EuclideanSpace ℝ ιX}
    {yDot yRay μyDot θyDot μyRay θyRay : EuclideanSpace ℝ ιY}
    {wDot wRay μwDot θwDot μwRay θwRay : EuclideanSpace ℝ ιW} {π1Dot π1Ray : EuclideanSpace ℝ ιEq1}
    (hfeas : P.IsRelaxedSingleLevelFeasible zDot xDot yDot wDot π0Dot π1Dot μyDot θyDot μwDot θwDot)
    (hray : P.IsAffineUnboundedRay R yRay wRay π0Ray π1Ray μyRay θyRay μwRay θwRay)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    P.IsRelaxedSingleLevelFeasible zDot xDot
      (yDot + ρ • yRay) (wDot + ρ • wRay) (π0Dot + ρ • π0Ray) (π1Dot + ρ • π1Ray)
      (μyDot + ρ • μyRay) (θyDot + ρ • θyRay) (μwDot + ρ • μwRay) (θwDot + ρ • θwRay) := by
  rw [P.isRelaxedSingleLevelFeasible_iff, P.isFollowerRelaxedKKT_iff, P.mem_followerSet_iff]
    at hfeas ⊢
  rcases hfeas with ⟨hlead, hπ0d, hπ1d, ⟨heq0d, heq1d, hybd, hwbd⟩,
    hμyd, hμwd, hθyd, hθwd, hstatyd, hstatwd⟩
  rcases P.isAffineUnboundedRay_iff.mp hray with ⟨hyr, hwr, hπ0r, hπ1r, hμyr, hμwr, hθyr, hθwr,
    hyBdr, hwBdr, _, heq0r, heq1r, hstatyr, hstatwr⟩
  rw [isFiniteBoundMultiplier_iff] at hθyd hθwd hθyr hθwr
  refine ⟨hlead, fun i ↦ add_nonneg (hπ0d i) (mul_nonneg hρ (hπ0r i)),
    fun j ↦ add_nonneg (hπ1d j) (mul_nonneg hρ (hπ1r j)),
    ⟨?_, ?_, fun i ↦ ⟨add_nonneg (hybd i).1 (mul_nonneg hρ (hyr i)), ?_⟩,
      fun j ↦ ⟨add_nonneg (hwbd j).1 (mul_nonneg hρ (hwr j)), ?_⟩⟩,
    fun i ↦ add_nonneg (hμyd i) (mul_nonneg hρ (hμyr i)),
    fun j ↦ add_nonneg (hμwd j) (mul_nonneg hρ (hμwr j)),
    isFiniteBoundMultiplier_iff.mpr ⟨fun i ↦ add_nonneg (hθyd.1 i) (mul_nonneg hρ (hθyr.1 i)),
      fun i hi ↦ by simp [hθyd.2 i hi, hθyr.2 i hi]⟩,
    isFiniteBoundMultiplier_iff.mpr ⟨fun j ↦ add_nonneg (hθwd.1 j) (mul_nonneg hρ (hθwr.1 j)),
      fun j hj ↦ by simp [hθwd.2 j hj, hθwr.2 j hj]⟩, ?_, ?_⟩
  · rw [show matVec P.G0 (yDot + ρ • yRay) + matVec P.H0 (wDot + ρ • wRay) - xDot =
        (matVec P.G0 yDot + matVec P.H0 wDot - xDot) + ρ • (matVec P.G0 yRay + matVec P.H0 wRay)
        by simp only [matVec_add, matVec_smul]; module, heq0d, heq0r, smul_zero, add_zero]
  · rw [show matVec P.G1 (yDot + ρ • yRay) + matVec P.H1 (wDot + ρ • wRay) =
        (matVec P.G1 yDot + matVec P.H1 wDot) + ρ • (matVec P.G1 yRay + matVec P.H1 wRay)
        by simp only [matVec_add, matVec_smul]; module, heq1d, heq1r, smul_zero, add_zero]
  · by_cases hi : P.ybar i = ⊤
    · exact hi ▸ le_top
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hyBdr i hi, mul_zero, add_zero]
      exact (hybd i).2
  · by_cases hj : P.wbar j = ⊤
    · exact hj ▸ le_top
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hwBdr j hj, mul_zero, add_zero]
      exact (hwbd j).2
  · rw [hphi, affinePhi_apply] at hstatyd ⊢
    rw [show matVec R (yDot + ρ • yRay) + r + matVec P.G0ᵀ (π0Dot + ρ • π0Ray) +
        matVec P.G1ᵀ (π1Dot + ρ • π1Ray) + (θyDot + ρ • θyRay) - (μyDot + ρ • μyRay) =
        (matVec R yDot + r + matVec P.G0ᵀ π0Dot + matVec P.G1ᵀ π1Dot + θyDot - μyDot) +
        ρ • (matVec R yRay + matVec P.G0ᵀ π0Ray + matVec P.G1ᵀ π1Ray + θyRay - μyRay)
        by simp only [matVec_add, matVec_smul]; module, hstatyd, hstatyr, smul_zero, add_zero]
  · rw [show matVec P.H0ᵀ (π0Dot + ρ • π0Ray) + matVec P.H1ᵀ (π1Dot + ρ • π1Ray) +
        (θwDot + ρ • θwRay) - (μwDot + ρ • μwRay) =
        (matVec P.H0ᵀ π0Dot + matVec P.H1ᵀ π1Dot + θwDot - μwDot) +
        ρ • (matVec P.H0ᵀ π0Ray + matVec P.H1ᵀ π1Ray + θwRay - μwRay)
        by simp only [matVec_add, matVec_smul]; module, hstatwd, hstatwr, smul_zero, add_zero]

end RayDefs

/-- Linear growth of `leaderObj` along a dual ray `π0Dot + ρ • π0Ray`. -/
theorem BilevelSPEProblem.leaderObj_add_smul [Fintype ιZ] [Fintype ιX]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) (zDot : EuclideanSpace ℝ ιZ)
    (xDot π0Dot π0Ray : EuclideanSpace ℝ ιX) (ρ : ℝ) :
    P.leaderObj zDot xDot (π0Dot + ρ • π0Ray) =
      P.leaderObj zDot xDot π0Dot + ρ * ⟪π0Ray, xDot⟫_ℝ := by
  rw [P.leaderObj_apply, P.leaderObj_apply, inner_add_left, real_inner_smul_left]; ring

/-- Unboundedness of the continuous KKT relaxation (`kktRelaxOptVal = ⊤`) when `P.phi` is
`affinePhi R r`, `(zDot, xDot)` admits a relaxed single-level feasible base point, and an
`IsAffineUnboundedRay` satisfies `0 < ⟪π0Ray, xDot⟫_ℝ`. -/
theorem BilevelSPEProblem.kktRelaxOptVal_eq_top_of_isAffineUnboundedRay
    [Fintype ιZ] [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) {R : Matrix ιY ιY ℝ} {r : EuclideanSpace ℝ ιY}
    (hphi : P.phi = affinePhi R r) {zDot : EuclideanSpace ℝ ιZ}
    {xDot π0Dot π0Ray : EuclideanSpace ℝ ιX}
    {yDot yRay μyDot θyDot μyRay θyRay : EuclideanSpace ℝ ιY}
    {wDot wRay μwDot θwDot μwRay θwRay : EuclideanSpace ℝ ιW} {π1Dot π1Ray : EuclideanSpace ℝ ιEq1}
    (hfeas : P.IsRelaxedSingleLevelFeasible zDot xDot yDot wDot π0Dot π1Dot μyDot θyDot μwDot θwDot)
    (hray : P.IsAffineUnboundedRay R yRay wRay π0Ray π1Ray μyRay θyRay μwRay θwRay)
    (hpos : 0 < ⟪π0Ray, xDot⟫_ℝ) : P.kktRelaxOptVal = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]; intro M
  let ρ : ℝ := max 0 ((M + 1 - P.leaderObj zDot xDot π0Dot) / ⟪π0Ray, xDot⟫_ℝ)
  have hstep := P.isRelaxedSingleLevelFeasible_add_smul_of_isAffineUnboundedRay hphi hfeas hray
    (le_max_left (0 : ℝ) ((M + 1 - P.leaderObj zDot xDot π0Dot) / ⟪π0Ray, xDot⟫_ℝ))
  have hmem : (P.leaderObj zDot xDot (π0Dot + ρ • π0Ray) : EReal) ≤ P.kktRelaxOptVal := by
    rw [P.kktRelaxOptVal_def]; exact le_sSup ⟨_, _, _, _, _, _, _, _, _, _, hstep, rfl⟩
  have hmul := mul_le_mul_of_nonneg_right (le_max_right 0 _ : _ ≤ ρ) hpos.le
  rw [div_mul_cancel₀ _ hpos.ne'] at hmul
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) hmem
  rw [P.leaderObj_add_smul]; linarith

end UnboundedRay

/-! ### 3. Boundedness of the Duality Relaxation for Positive-Definite and Coercive Operators -/

section CoerciveBound

variable {ιZ ιX ιEq1 ιY ιW : Type*}

/-- Separable non-affine strictly monotone coercive operator `y_i ↦ 1 / √(1 + y_i^2) + 2 * y_i`. -/
def remark8Phi (y : EuclideanSpace ℝ ιY) : EuclideanSpace ℝ ιY :=
  WithLp.toLp 2 (fun i ↦ 1 / Real.sqrt (1 + (y i) ^ 2) + 2 * y i)

theorem remark8Phi_def (y : EuclideanSpace ℝ ιY) :
    remark8Phi y = WithLp.toLp 2 (fun i ↦ 1 / Real.sqrt (1 + (y i) ^ 2) + 2 * y i) := by rfl

@[simp] theorem remark8Phi_apply (y : EuclideanSpace ℝ ιY) (i : ιY) :
    remark8Phi y i = 1 / Real.sqrt (1 + (y i) ^ 2) + 2 * y i := by rfl

section FiniteCoercive

variable [Fintype ιZ] [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]

private theorem box_inner_lower_bound {ι : Type*} [Fintype ι] (c v ubar : EuclideanSpace ℝ ι)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ ubar i) : ∑ i : ι, min 0 (c i * ubar i) ≤ ⟪c, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm (v i) (c i)]
  rcases le_or_gt 0 (c i) with hc | hc
  · exact (min_le_left _ _).trans (mul_nonneg hc (hv i).1)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hv i).2 hc.le)

private theorem dualRelaxOptVal_lt_top_of_inner_lower_bound
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) (hh0 : P.h0 = 0) (hh1 : P.h1 = 0)
    {C : ℝ} (hC : ∀ y : EuclideanSpace ℝ ιY, C ≤ ⟪P.phi y, y⟫_ℝ) :
    P.dualRelaxOptVal < ⊤ := by
  let B : ℝ := -C - (∑ j : ιX, min 0 (P.cx j * P.xbar j)) - (∑ i : ιZ, min 0 (P.cz i * P.zbar i))
  refine lt_of_le_of_lt ?_ (EReal.coe_lt_top B)
  rw [P.dualRelaxOptVal_def]; refine sSup_le ?_
  rintro _ ⟨z, x, y, w, π0, π1, μy, θy, μw, θw, hfeas, rfl⟩
  rw [EReal.coe_le_coe_iff, P.dualFormulationObj_apply, hh0, hh1, inner_zero_left, inner_zero_left]
  rw [P.isRelaxedSingleLevelFeasible_iff, P.isLeaderRelaxedFeasible_iff,
    P.isFollowerRelaxedKKT_iff, P.mem_followerSet_iff] at hfeas
  rcases hfeas with ⟨⟨_, hzbox, hxbox⟩, _, _, ⟨_, _, hyb, hwb⟩, _, _, hθy, hθw, _, _⟩
  rw [isFiniteBoundMultiplier_iff] at hθy hθw
  have hy_sum : 0 ≤ ∑ i : ιY, untopZero (P.ybar i) * θy i :=
    Finset.sum_nonneg fun i _ ↦ if hi : P.ybar i = ⊤ then by rw [hθy.2 i hi, mul_zero]
      else mul_nonneg ((hyb i).1.trans (le_untopZero_of_le_ne_top hi (hyb i).2)) (hθy.1 i)
  have hw_sum : 0 ≤ ∑ j : ιW, untopZero (P.wbar j) * θw j :=
    Finset.sum_nonneg fun j _ ↦ if hj : P.wbar j = ⊤ then by rw [hθw.2 j hj, mul_zero]
      else mul_nonneg ((hwb j).1.trans (le_untopZero_of_le_ne_top hj (hwb j).2)) (hθw.1 j)
  linarith [hC y, box_inner_lower_bound P.cx x P.xbar hxbox,
    box_inner_lower_bound P.cz z P.zbar hzbox]

/-- General coercivity criterion for boundedness of the continuous duality relaxation: if `P.phi` is
continuous, `y ↦ ⟪P.phi y, y⟫_ℝ` tends to `+∞` along `Bornology.cobounded`, and `P.h0 = 0`,
`P.h1 = 0`, then `P.dualRelaxOptVal < ⊤`. -/
theorem BilevelSPEProblem.dualRelaxOptVal_lt_top_of_coercive
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) (hcont : Continuous P.phi)
    (hcoerc : Tendsto (fun y : EuclideanSpace ℝ ιY ↦ ⟪P.phi y, y⟫_ℝ)
      (Bornology.cobounded (EuclideanSpace ℝ ιY)) Filter.atTop)
    (hh0 : P.h0 = 0) (hh1 : P.h1 = 0) : P.dualRelaxOptVal < ⊤ := by
  rw [Metric.cobounded_eq_cocompact] at hcoerc
  obtain ⟨_, hyMin⟩ := (hcont.inner continuous_id).exists_forall_le hcoerc
  exact dualRelaxOptVal_lt_top_of_inner_lower_bound P hh0 hh1 hyMin

private theorem inner_affinePhi_eq_qpObj (R : Matrix ιY ιY ℝ) (r y : EuclideanSpace ℝ ιY) :
    ⟪affinePhi R r y, y⟫_ℝ = Optimization.qpObj ((2 : ℝ) • R) r.ofLp y.ofLp := by
  rw [affinePhi_apply, inner_add_left, Optimization.qpObj_def, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, matVec_def,
    dotProduct_comm y.ofLp r.ofLp]; ring

/-- Coercivity of `y ↦ ⟪affinePhi R r y, y⟫_ℝ` when `R` is positive definite. -/
theorem tendsto_inner_affinePhi_cobounded_atTop {R : Matrix ιY ιY ℝ} (hR : R.PosDef)
    (r : EuclideanSpace ℝ ιY) :
    Tendsto (fun y : EuclideanSpace ℝ ιY ↦ ⟪affinePhi R r y, y⟫_ℝ)
      (Bornology.cobounded (EuclideanSpace ℝ ιY)) Filter.atTop := by
  have h2R : ((2 : ℝ) • R).PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hR.1]) fun x hx ↦ by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos zero_lt_two (hR.dotProduct_mulVec_pos hx)
  obtain ⟨μ, hμ, hlb⟩ := Optimization.exists_quadratic_lower_bound_qpObj_of_posDef h2R r.ofLp
  have hpow : Tendsto (fun y : EuclideanSpace ℝ ιY ↦ -(r.ofLp ⬝ᵥ r.ofLp) / μ + (μ / 4) * ‖y‖ ^ 2)
      (Bornology.cobounded (EuclideanSpace ℝ ιY)) Filter.atTop :=
    tendsto_const_nhds.add_atTop
      (Filter.Tendsto.const_mul_atTop (by positivity : 0 < μ / 4)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cobounded_atTop))
  refine tendsto_atTop_mono (fun y ↦ ?_) hpow
  have hdot : y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [inner_affinePhi_eq_qpObj, ← hdot]; exact hlb y.ofLp

/-- Boundedness of the continuous duality relaxation (`dualRelaxOptVal < ⊤`) when
`P.phi = affinePhi R r` with positive definite `R` and `P.h0 = 0`, `P.h1 = 0`. -/
theorem BilevelSPEProblem.dualRelaxOptVal_lt_top_of_posDef_of_h_eq_zero
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) {R : Matrix ιY ιY ℝ} {r : EuclideanSpace ℝ ιY}
    (hphi : P.phi = affinePhi R r) (hR : R.PosDef) (hh0 : P.h0 = 0) (hh1 : P.h1 = 0) :
    P.dualRelaxOptVal < ⊤ :=
  P.dualRelaxOptVal_lt_top_of_coercive (hphi ▸ continuous_affinePhi R r)
    (hphi ▸ tendsto_inner_affinePhi_cobounded_atTop hR r) hh0 hh1

/-- Simultaneous unboundedness of the KKT relaxation (`kktRelaxOptVal = ⊤`) and boundedness of the
duality relaxation (`dualRelaxOptVal < ⊤`) when `R` is positive definite, `P.h0 = 0`, `P.h1 = 0`,
and `(zDot, xDot)` admits an `IsAffineUnboundedRay` with positive leader slope. -/
theorem BilevelSPEProblem.kktRelaxOptVal_eq_top_and_dualRelaxOptVal_lt_top
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) {R : Matrix ιY ιY ℝ} {r : EuclideanSpace ℝ ιY}
    (hphi : P.phi = affinePhi R r) (hR : R.PosDef) (hh0 : P.h0 = 0) (hh1 : P.h1 = 0)
    {zDot : EuclideanSpace ℝ ιZ} {xDot π0Dot π0Ray : EuclideanSpace ℝ ιX}
    {yDot yRay μyDot θyDot μyRay θyRay : EuclideanSpace ℝ ιY}
    {wDot wRay μwDot θwDot μwRay θwRay : EuclideanSpace ℝ ιW} {π1Dot π1Ray : EuclideanSpace ℝ ιEq1}
    (hfeas : P.IsRelaxedSingleLevelFeasible zDot xDot yDot wDot π0Dot π1Dot μyDot θyDot μwDot θwDot)
    (hray : P.IsAffineUnboundedRay R yRay wRay π0Ray π1Ray μyRay θyRay μwRay θwRay)
    (hpos : 0 < ⟪π0Ray, xDot⟫_ℝ) : P.kktRelaxOptVal = ⊤ ∧ P.dualRelaxOptVal < ⊤ :=
  ⟨P.kktRelaxOptVal_eq_top_of_isAffineUnboundedRay hphi hfeas hray hpos,
   P.dualRelaxOptVal_lt_top_of_posDef_of_h_eq_zero hphi hR hh0 hh1⟩

end FiniteCoercive

section Remark8

variable [Fintype ιY]

private def remark8Scalar (t : ℝ) : ℝ := 1 / Real.sqrt (1 + t ^ 2) + 2 * t
private def remark8ScalarDeriv (t : ℝ) : ℝ := -(t / Real.sqrt (1 + t ^ 2)) / (1 + t ^ 2) + 2

private theorem hasDerivAt_remark8Scalar (t : ℝ) :
    HasDerivAt remark8Scalar (remark8ScalarDeriv t) t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2)) (t / Real.sqrt (1 + t ^ 2)) t :=
    (hsq.sqrt hpos.ne').congr_deriv (by field_simp [(Real.sqrt_pos.mpr hpos).ne'])
  have hinv : HasDerivAt (fun s : ℝ ↦ 1 / Real.sqrt (1 + s ^ 2))
      (-(t / Real.sqrt (1 + t ^ 2)) / (1 + t ^ 2)) t := by
    simp only [one_div]
    exact (hsqrt.inv (Real.sqrt_pos.mpr hpos).ne').congr_deriv (by rw [Real.sq_sqrt hpos.le])
  exact hinv.add (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))

private theorem one_le_remark8ScalarDeriv (t : ℝ) : 1 ≤ remark8ScalarDeriv t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have habs : |t| ≤ Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have ht_div : t / Real.sqrt (1 + t ^ 2) ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr hpos)).mpr ((le_abs_self t).trans habs)
  have hfrac : (t / Real.sqrt (1 + t ^ 2)) / (1 + t ^ 2) ≤ 1 := by
    rcases le_or_gt (t / Real.sqrt (1 + t ^ 2)) 0 with hle | _
    · exact (div_nonpos_of_nonpos_of_nonneg hle hpos.le).trans zero_le_one
    · exact (div_le_one hpos).mpr (ht_div.trans (by linarith [sq_nonneg t]))
  unfold remark8ScalarDeriv; rw [neg_div]; linarith

/-- Symmetric Jacobian property of the non-affine operator `remark8Phi`. -/
theorem hasSymmetricJacobian_remark8Phi : HasSymmetricJacobian (remark8Phi (ιY := ιY)) := by
  rw [hasSymmetricJacobian_iff]
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ιY ↦ ℝ)
  have hcd_scalar : ContDiff ℝ 1 remark8Scalar := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_remark8Scalar t).differentiableAt, ?_⟩
    have hderiv : deriv remark8Scalar = remark8ScalarDeriv := by
      ext t; exact (hasDerivAt_remark8Scalar t).deriv
    rw [hderiv]
    unfold remark8ScalarDeriv
    fun_prop (disch := intro t; positivity)
  have hcd_pi : ContDiff ℝ 1 (fun p : ιY → ℝ ↦ fun i ↦ remark8Scalar (p i)) :=
    contDiff_pi.mpr fun i ↦
      hcd_scalar.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιY ↦ ℝ) i).contDiff
  have hrep : remark8Phi (ιY := ιY) =
      e.symm ∘ (fun p : ιY → ℝ ↦ fun i ↦ remark8Scalar (p i)) ∘ e := by ext y i; rfl
  refine ⟨hrep ▸ e.symm.contDiff.comp (hcd_pi.comp e.contDiff), fun y u v ↦ ?_⟩
  let D : (ιY → ℝ) →L[ℝ] (ιY → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ remark8ScalarDeriv (y i) • ContinuousLinearMap.proj i
  let L : EuclideanSpace ℝ ιY →L[ℝ] EuclideanSpace ℝ ιY :=
    e.symm.toContinuousLinearMap.comp (D.comp e.toContinuousLinearMap)
  have hfd : HasFDerivAt (remark8Phi (ιY := ιY)) L y := by
    rw [hrep]
    refine e.symm.hasFDerivAt.comp y ((hasFDerivAt_pi.mpr fun i ↦ ?_).comp y e.hasFDerivAt)
    exact (hasDerivAt_remark8Scalar (y i)).comp_hasFDerivAt (e y)
      (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt
  rw [hfd.fderiv]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    show ∀ w : EuclideanSpace ℝ ιY, ∀ j : ιY, L w j = remark8ScalarDeriv (y j) * w j
      from fun _ _ ↦ rfl]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Global strict monotonicity of the non-affine operator `remark8Phi`. -/
theorem isStrictlyMonotonePhi_remark8Phi : IsStrictlyMonotonePhi (remark8Phi (ιY := ιY)) := by
  rw [isStrictlyMonotonePhi_iff]
  have hmono : StrictMono remark8Scalar := strictMono_of_deriv_pos fun t ↦ by
    rw [(hasDerivAt_remark8Scalar t).deriv]; linarith [one_le_remark8ScalarDeriv t]
  intro y₁ y₂ hne
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ιY, y₁ i₀ ≠ y₂ i₀ := by
    by_contra hall; push Not at hall; exact hne (by ext i; exact hall i)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, remark8Phi_apply]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · change 0 ≤ (y₁ i - y₂ i) * (remark8Scalar (y₁ i) - remark8Scalar (y₂ i))
    rcases lt_trichotomy (y₁ i) (y₂ i) with hlt | heq | hgt
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (sub_nonpos.mpr (hmono hlt).le)
    · simp [heq]
    · exact mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr (hmono hgt).le)
  · change 0 < (y₁ i₀ - y₂ i₀) * (remark8Scalar (y₁ i₀) - remark8Scalar (y₂ i₀))
    rcases lt_or_gt_of_ne hi₀ with hlt | hgt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (hmono hlt))
    · exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (hmono hgt))

/-- Coercivity of `y ↦ ⟪remark8Phi y, y⟫_ℝ` on `EuclideanSpace ℝ ιY`. -/
theorem tendsto_inner_remark8Phi_cobounded_atTop :
    Tendsto (fun y : EuclideanSpace ℝ ιY ↦ ⟪remark8Phi y, y⟫_ℝ)
      (Bornology.cobounded (EuclideanSpace ℝ ιY)) Filter.atTop := by
  refine tendsto_atTop_mono (fun y ↦ ?_)
    (tendsto_const_nhds.add_atTop (Filter.Tendsto.const_mul_atTop zero_lt_two
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cobounded_atTop)) :
      Tendsto (fun y : EuclideanSpace ℝ ιY ↦ -(Fintype.card ιY : ℝ) + 2 * ‖y‖ ^ 2) _ _)
  have hsq : ‖y‖ ^ 2 = ∑ i : ιY, (y i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsq, Finset.mul_sum, show -(Fintype.card ιY : ℝ) = ∑ _i : ιY, (-1 : ℝ) by simp,
    ← Finset.sum_add_distrib]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, remark8Phi_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have habs : |y i| ≤ Real.sqrt (1 + (y i) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hge : -1 ≤ y i / Real.sqrt (1 + (y i) ^ 2) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]; linarith [neg_abs_le (y i), habs]
  linarith [show y i * (1 / Real.sqrt (1 + (y i) ^ 2) + 2 * y i) =
      y i / Real.sqrt (1 + (y i) ^ 2) + 2 * (y i) ^ 2 by ring]

/-- Boundedness of `dualRelaxOptVal` when `P.phi = remark8Phi` and `P.h0 = 0`, `P.h1 = 0`. -/
theorem BilevelSPEProblem.dualRelaxOptVal_lt_top_of_remark8Phi
    [Fintype ιZ] [Fintype ιX] [Fintype ιEq1] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) (hphi : P.phi = remark8Phi)
    (hh0 : P.h0 = 0) (hh1 : P.h1 = 0) : P.dualRelaxOptVal < ⊤ :=
  P.dualRelaxOptVal_lt_top_of_coercive
    (hphi ▸ (hasSymmetricJacobian_iff.mp hasSymmetricJacobian_remark8Phi).1.continuous)
    (hphi ▸ tendsto_inner_remark8Phi_cobounded_atTop) hh0 hh1

end Remark8

end CoerciveBound

/-! ### 4. Equilibrium Facility Location Toy Example -/

section ToyExample

private theorem matVec_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℝ ι) :
    matVec (1 : Matrix ι ι ℝ) v = v := by ext i; simp [matVec_def]

private theorem matVec_zero_matrix {κ ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    matVec (0 : Matrix κ ι ℝ) v = 0 := by ext i; simp [matVec_def]

private theorem posDef_one_fin4 : (1 : Matrix (Fin 4) (Fin 4) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  simp only [Matrix.one_mulVec, star_trivial, dotProduct]
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Equilibrium facility location toy instance with one binary leader variable `z ∈ {0, 1}`, one
continuous leader variable `x ∈ [0, 15/2]`, four unbounded follower variables `y ∈ ℝ₊⁴`, and no
auxiliary follower variables `w`. -/
def toyExampleProblem : BilevelSPEProblem (Fin 1) (Fin 1) (Fin 1) (Fin 4) (Fin 0) where
  closedLeaderSet := {p | p.2 0 - 10 * p.1 0 ≤ 0}
  isClosed_closedLeaderSet :=
    let p0 := (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous
    isClosed_le ((p0.comp continuous_snd).sub (continuous_const.mul (p0.comp continuous_fst)))
      continuous_const
  convex_closedLeaderSet := fun p₁ hp₁ p₂ hp₂ a b ha hb _ ↦ by
    have h1 : p₁.2 0 - 10 * p₁.1 0 ≤ 0 := hp₁
    have h2 : p₂.2 0 - 10 * p₂.1 0 ≤ 0 := hp₂
    change (a • p₁ + b • p₂).2 0 - 10 * (a • p₁ + b • p₂).1 0 ≤ 0
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; nlinarith
  intZ := Set.univ
  intX := ∅
  cz := EuclideanSpace.single 0 (1 / 2 : ℝ)
  cx := EuclideanSpace.single 0 (1 / 2 : ℝ)
  zbar := EuclideanSpace.single 0 1
  xbar := EuclideanSpace.single 0 (15 / 2 : ℝ)
  G0 := Matrix.of ![![1, 0, -1, 0]]
  G1 := Matrix.of ![![-1, 1, 0, -1]]
  H0 := 0
  H1 := 0
  h0 := 0
  h1 := 0
  ybar := fun _ ↦ ⊤
  wbar := Fin.elim0
  phi := affinePhi 1 (WithLp.toLp 2 ![10, -20, 10, 20])

private theorem mem_followerSet_diag_toyExampleProblem {x : EuclideanSpace ℝ (Fin 1)}
    (hx : 0 ≤ x 0) : (WithLp.toLp 2 ![x 0, x 0, 0, 0], 0) ∈ toyExampleProblem.followerSet x := by
  rw [toyExampleProblem.mem_followerSet_iff]
  refine ⟨?_, ?_, fun i ↦ by fin_cases i <;> simp [toyExampleProblem, hx], fun j ↦ Fin.elim0 j⟩
  · ext i; fin_cases i
    simp [toyExampleProblem, matVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ext i; fin_cases i
    simp [toyExampleProblem, matVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Symmetric Jacobian property of `toyExampleProblem.phi`. -/
theorem hasSymmetricJacobian_toyExampleProblem : HasSymmetricJacobian toyExampleProblem.phi :=
  hasSymmetricJacobian_affinePhi Matrix.isSymm_one _

/-- Global strict monotonicity of `toyExampleProblem.phi`. -/
theorem isStrictlyMonotonePhi_toyExampleProblem : IsStrictlyMonotonePhi toyExampleProblem.phi :=
  isStrictlyMonotonePhi_affinePhi posDef_one_fin4 _

/-- Follower variational inequality solvability (`HasFollowerVISol`) for `toyExampleProblem`,
attained explicitly at `y*(x) = (x₀, x₀, 0, 0)` for every leader-feasible `(z, x)`. -/
theorem hasFollowerVISol_toyExampleProblem : toyExampleProblem.HasFollowerVISol := by
  rw [BilevelSPEProblem.hasFollowerVISol_iff]; intro z x hlead
  have hx0 : 0 ≤ x 0 := ((toyExampleProblem.isLeaderRelaxedFeasible_iff.mp
    (toyExampleProblem.isLeaderFeasible_iff.mp hlead).1).2.2 0).1
  refine ⟨(WithLp.toLp 2 ![x 0, x 0, 0, 0], 0), ?_⟩
  rw [toyExampleProblem.mem_followerVISolSet_iff, toyExampleProblem.isFollowerVISol_iff]
  refine ⟨mem_followerSet_diag_toyExampleProblem hx0, fun y' hy' ↦ ?_⟩
  obtain ⟨w', hyw'⟩ := toyExampleProblem.mem_followerProjY_iff.mp hy'
  rcases toyExampleProblem.mem_followerSet_iff.mp hyw' with ⟨heq0, heq1, hyb, _⟩
  have h0 := congrArg (· 0) heq0; have h1 := congrArg (· 0) heq1
  simp only [toyExampleProblem, matVec_zero_matrix, add_zero, PiLp.sub_apply, PiLp.zero_apply,
    matVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1
  have hy2 := (hyb 2).1; have hy3 := (hyb 3).1
  simp only [toyExampleProblem, affinePhi_apply, matVec_one, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Fin.sum_univ_four, PiLp.add_apply, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith

/-- The ray `yRay = (1, 1, 1, 0)`, `π0Ray = (1)`, `π1Ray = (0)`, `μyRay = (2, 1, 0, 0)` is an
`IsAffineUnboundedRay` for `toyExampleProblem`. -/
theorem isAffineUnboundedRay_toyExampleProblem :
    toyExampleProblem.IsAffineUnboundedRay 1 (WithLp.toLp 2 ![1, 1, 1, 0]) 0
      (EuclideanSpace.single 0 1) 0 (WithLp.toLp 2 ![2, 1, 0, 0]) 0 0 0 := by
  rw [toyExampleProblem.isAffineUnboundedRay_iff]
  refine ⟨by intro i; fin_cases i <;> norm_num, fun j ↦ Fin.elim0 j,
    by intro i; fin_cases i; simp, by intro j; fin_cases j; simp,
    by intro i; fin_cases i <;> norm_num, fun j ↦ Fin.elim0 j,
    isFiniteBoundMultiplier_iff.mpr ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩,
    isFiniteBoundMultiplier_iff.mpr ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩,
    fun _ hi ↦ False.elim (hi rfl), fun j ↦ Fin.elim0 j,
    fun h0 ↦ by have h1 := congrArg (fun t ↦ t.2.2.1 0) h0; simp at h1, ?_, ?_, ?_,
    by ext j; exact Fin.elim0 j⟩
  · ext i; fin_cases i
    simp [toyExampleProblem, matVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ext i; fin_cases i
    simp [toyExampleProblem, matVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ext i; (fin_cases i <;>
      simp [toyExampleProblem, matVec_one, matVec_apply, Matrix.mulVec, dotProduct]); norm_num

/-- Relaxed single-level feasibility at `(zDot, xDot) = ((1), (15/2))` for `toyExampleProblem`. -/
theorem isRelaxedSingleLevelFeasible_dot_toyExampleProblem :
    toyExampleProblem.IsRelaxedSingleLevelFeasible
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 (15 / 2 : ℝ))
      (WithLp.toLp 2 ![15 / 2, 15 / 2, 0, 0]) 0
      (EuclideanSpace.single 0 (5 / 2 : ℝ)) (EuclideanSpace.single 0 20)
      (WithLp.toLp 2 ![0, 15 / 2, 15 / 2, 0]) 0 0 0 := by
  rw [toyExampleProblem.isRelaxedSingleLevelFeasible_iff,
    toyExampleProblem.isLeaderRelaxedFeasible_iff, toyExampleProblem.isFollowerRelaxedKKT_iff]
  refine ⟨⟨by simp [toyExampleProblem]; norm_num,
    by intro i; fin_cases i; simp [toyExampleProblem],
    by intro j; fin_cases j; simp [toyExampleProblem]; norm_num⟩,
    by intro i; fin_cases i; simp; norm_num, by intro j; fin_cases j; simp,
    mem_followerSet_diag_toyExampleProblem (by simp; norm_num),
    by intro i; fin_cases i <;> norm_num, fun j ↦ Fin.elim0 j,
    isFiniteBoundMultiplier_iff.mpr ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩,
    isFiniteBoundMultiplier_iff.mpr ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩, ?_,
    by ext j; exact Fin.elim0 j⟩
  ext i; (fin_cases i <;>
    simp [toyExampleProblem, affinePhi_apply, matVec_one, matVec_apply, Matrix.mulVec, dotProduct])
    <;> norm_num

/-- The continuous KKT relaxation of `toyExampleProblem` is unbounded (`kktRelaxOptVal = ⊤`). -/
theorem kktRelaxOptVal_toyExampleProblem : toyExampleProblem.kktRelaxOptVal = ⊤ :=
  toyExampleProblem.kktRelaxOptVal_eq_top_of_isAffineUnboundedRay rfl
    isRelaxedSingleLevelFeasible_dot_toyExampleProblem isAffineUnboundedRay_toyExampleProblem
    (by simp [PiLp.inner_apply])

/-- The continuous duality relaxation of `toyExampleProblem` is bounded (`dualRelaxOptVal < ⊤`). -/
theorem dualRelaxOptVal_lt_top_toyExampleProblem : toyExampleProblem.dualRelaxOptVal < ⊤ :=
  toyExampleProblem.dualRelaxOptVal_lt_top_of_posDef_of_h_eq_zero rfl posDef_one_fin4 rfl rfl

private theorem isSingleLevelFeasible_opt_toyExampleProblem :
    toyExampleProblem.IsSingleLevelFeasible
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 (19 / 8 : ℝ))
      (WithLp.toLp 2 ![19 / 8, 19 / 8, 0, 0]) 0
      (EuclideanSpace.single 0 (21 / 4 : ℝ)) (EuclideanSpace.single 0 (141 / 8 : ℝ))
      (WithLp.toLp 2 ![0, 0, 19 / 4, 19 / 8]) 0 0 0 := by
  rw [toyExampleProblem.isSingleLevelFeasible_iff, toyExampleProblem.isLeaderFeasible_iff,
    toyExampleProblem.isLeaderRelaxedFeasible_iff, toyExampleProblem.isFollowerKKT_iff,
    toyExampleProblem.isFollowerRelaxedKKT_iff]
  refine ⟨⟨⟨by simp [toyExampleProblem]; norm_num,
    by intro i; fin_cases i; simp [toyExampleProblem],
    by intro j; fin_cases j; simp [toyExampleProblem]; norm_num⟩,
    isMixedIntSet_iff.mpr fun i _ ↦ by fin_cases i; exact ⟨1, by simp⟩,
    isMixedIntSet_iff.mpr fun _ hj ↦ False.elim hj⟩,
    by intro i; fin_cases i; simp; norm_num, by intro j; fin_cases j; simp; norm_num,
    ⟨mem_followerSet_diag_toyExampleProblem (by simp; norm_num),
      by intro i; fin_cases i <;> norm_num, fun j ↦ Fin.elim0 j,
      isFiniteBoundMultiplier_iff.mpr ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩,
      isFiniteBoundMultiplier_iff.mpr ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩, ?_,
      by ext j; exact Fin.elim0 j⟩,
    by simp [PiLp.inner_apply, Fin.sum_univ_four], by simp, by simp, by simp⟩
  ext i; fin_cases i <;>
    (simp [toyExampleProblem, affinePhi_apply, matVec_one, matVec_apply, Matrix.mulVec, dotProduct]
     norm_num)

private theorem obj_eq_and_le_of_isSingleLevelFeasible_toyExampleProblem
    {z x π0 π1 : EuclideanSpace ℝ (Fin 1)} {y μy θy : EuclideanSpace ℝ (Fin 4)}
    {w μw θw : EuclideanSpace ℝ (Fin 0)}
    (hfeas : toyExampleProblem.IsSingleLevelFeasible z x y w π0 π1 μy θy μw θw) :
    toyExampleProblem.dualFormulationObj z x y π0 π1 θy θw =
        toyExampleProblem.leaderObj z x π0 ∧
      toyExampleProblem.leaderObj z x π0 ≤ 345 / 32 := by
  rw [toyExampleProblem.isSingleLevelFeasible_iff, toyExampleProblem.isLeaderFeasible_iff,
    toyExampleProblem.isLeaderRelaxedFeasible_iff, toyExampleProblem.isFollowerKKT_iff,
    toyExampleProblem.isFollowerRelaxedKKT_iff, toyExampleProblem.mem_followerSet_iff] at hfeas
  rcases hfeas with ⟨⟨⟨hcouple, hzbox, hxbox⟩, hzint, _⟩, _, _,
    ⟨⟨heq0, heq1, hyb, _⟩, hμy, _, hθy, _, hstaty, _⟩, hcomp_y, _, _, _⟩
  have hθy0 : ∀ i : Fin 4, θy i = 0 := fun i ↦ (isFiniteBoundMultiplier_iff.mp hθy).2 i rfl
  have he0 := congrArg (· 0) heq0; have he1 := congrArg (· 0) heq1
  have hs0 := congrArg (· 0) hstaty; have hs1 := congrArg (· 1) hstaty
  have hs2 := congrArg (· 2) hstaty; have hs3 := congrArg (· 3) hstaty
  simp only [toyExampleProblem, affinePhi_apply, matVec_one, matVec_zero_matrix, add_zero,
    PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply, matVec_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hθy0]
    at he0 he1 hs0 hs1 hs2 hs3
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four] at hcomp_y
  have hc0 : μy 0 * y 0 = 0 := by
    have p0 := mul_nonneg (hμy 0) (hyb 0).1; have p1 := mul_nonneg (hμy 1) (hyb 1).1
    have p2 := mul_nonneg (hμy 2) (hyb 2).1; have p3 := mul_nonneg (hμy 3) (hyb 3).1
    linarith
  have hc1 : μy 1 * y 1 = 0 := by
    have p0 := mul_nonneg (hμy 0) (hyb 0).1; have p1 := mul_nonneg (hμy 1) (hyb 1).1
    have p2 := mul_nonneg (hμy 2) (hyb 2).1; have p3 := mul_nonneg (hμy 3) (hyb 3).1
    linarith
  have hc2 : μy 2 * y 2 = 0 := by
    have p0 := mul_nonneg (hμy 0) (hyb 0).1; have p1 := mul_nonneg (hμy 1) (hyb 1).1
    have p2 := mul_nonneg (hμy 2) (hyb 2).1; have p3 := mul_nonneg (hμy 3) (hyb 3).1
    linarith
  have hc3 : μy 3 * y 3 = 0 := by
    have p0 := mul_nonneg (hμy 0) (hyb 0).1; have p1 := mul_nonneg (hμy 1) (hyb 1).1
    have p2 := mul_nonneg (hμy 2) (hyb 2).1; have p3 := mul_nonneg (hμy 3) (hyb 3).1
    linarith
  refine ⟨?_, ?_⟩
  · rw [toyExampleProblem.dualFormulationObj_apply, toyExampleProblem.leaderObj_apply]
    simp only [toyExampleProblem, affinePhi_apply, matVec_one, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_zero, Fin.sum_univ_one, Fin.sum_univ_four,
      untopZero_top, zero_mul, PiLp.add_apply, PiLp.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hsum_y : y 0 * (y 0 + 10) + y 1 * (y 1 + -20) + y 2 * (y 2 + 10) + y 3 * (y 3 + 20) +
        x 0 * π0 0 = 0 := by
      calc y 0 * (y 0 + 10) + y 1 * (y 1 + -20) + y 2 * (y 2 + 10) + y 3 * (y 3 + 20) + x 0 * π0 0
          = y 0 * (y 0 + 10 + π0 0 - π1 0 - μy 0) + y 1 * (y 1 - 20 + π1 0 - μy 1) +
              y 2 * (y 2 + 10 - π0 0 - μy 2) + y 3 * (y 3 + 20 - π1 0 - μy 3) -
              (y 0 - y 2 - x 0) * π0 0 - (-y 0 + y 1 - y 3) * π1 0 +
              (μy 0 * y 0 + μy 1 * y 1 + μy 2 * y 2 + μy 3 * y 3) := by ring
        _ = 0 := by
            rw [mul_eq_zero_of_right (y 0) (by linarith), mul_eq_zero_of_right (y 1) (by linarith),
              mul_eq_zero_of_right (y 2) (by linarith), mul_eq_zero_of_right (y 3) (by linarith),
              show y 0 - y 2 - x 0 = 0 by linarith, show -y 0 + y 1 - y 3 = 0 by linarith, hcomp_y]
            norm_num
    linarith
  · rw [toyExampleProblem.leaderObj_apply]
    simp only [toyExampleProblem, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_one, PiLp.single_apply, ite_true]
    obtain ⟨k, hk⟩ := isMixedIntSet_iff.mp hzint 0 (Set.mem_univ 0)
    have hzb := hzbox 0; simp only [toyExampleProblem, PiLp.single_apply, ite_true] at hzb
    have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast (hk ▸ hzb.1 : (0 : ℝ) ≤ (k : ℝ))
    have hk1 : k ≤ 1 := by exact_mod_cast (hk ▸ hzb.2 : (k : ℝ) ≤ (1 : ℝ))
    have hzca : z 0 = 0 ∨ z 0 = 1 := by
      have hk_or : k = 0 ∨ k = 1 := by omega
      rcases hk_or with rfl | rfl <;> simp [hk]
    have hcpl : x 0 - 10 * z 0 ≤ 0 := hcouple
    rcases hzca with hz0 | hz1
    · rw [hz0, show x 0 = 0 by linarith [(hxbox 0).1]]; norm_num
    · rcases eq_or_lt_of_le (hxbox 0).1 with hx0 | hx_pos
      · rw [hz1, ← hx0]; norm_num
      · have hμ0_z : μy 0 = 0 := (mul_eq_zero.mp hc0).resolve_right (by linarith [(hyb 2).1])
        have hμ1_z : μy 1 = 0 :=
          (mul_eq_zero.mp hc1).resolve_right (by linarith [(hyb 2).1, (hyb 3).1])
        have hy3_z : y 3 = 0 :=
          (mul_eq_zero.mp hc3).resolve_left (by linarith [(hyb 2).1, (hyb 3).1])
        have hy2_z : y 2 = 0 :=
          (mul_eq_zero.mp hc2).resolve_left (by linarith [(hyb 2).1, (hyb 3).1])
        rw [hz1, show π0 0 = 10 - 2 * x 0 by linarith]
        linarith [show 0 ≤ 2 * (x 0 - 19 / 8) ^ 2 by positivity,
          show x 0 * (10 - 2 * x 0) - x 0 * (1 / 2) - 1 * (1 / 2) =
            345 / 32 - 2 * (x 0 - 19 / 8) ^ 2 by ring]

/-- Exact global optimal value `kktOptVal = 345 / 32` (`10.78125`) of the KKT-based single-level
formulation on `toyExampleProblem`. -/
theorem kktOptVal_toyExampleProblem :
    toyExampleProblem.kktOptVal = ((345 / 32 : ℝ) : EReal) := by
  rw [toyExampleProblem.kktOptVal_def]; refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨_, _, _, _, _, _, _, _, _, _, hfeas, rfl⟩
    exact EReal.coe_le_coe_iff.mpr
      (obj_eq_and_le_of_isSingleLevelFeasible_toyExampleProblem hfeas).2
  · have hval : toyExampleProblem.leaderObj (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 (19 / 8 : ℝ)) (EuclideanSpace.single 0 (21 / 4 : ℝ)) =
        345 / 32 := by
      rw [toyExampleProblem.leaderObj_apply]; simp [toyExampleProblem, PiLp.inner_apply]; norm_num
    exact hval ▸ le_sSup ⟨_, _, _, _, _, _, _, _, _, _,
      isSingleLevelFeasible_opt_toyExampleProblem, rfl⟩

/-- Exact global optimal value `dualOptVal = 345 / 32` (`10.78125`) of the duality-based
single-level formulation on `toyExampleProblem`. -/
theorem dualOptVal_toyExampleProblem :
    toyExampleProblem.dualOptVal = ((345 / 32 : ℝ) : EReal) := by
  rw [toyExampleProblem.dualOptVal_def]; refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨_, _, _, _, _, _, _, _, _, _, hfeas, rfl⟩
    obtain ⟨heq, hle⟩ := obj_eq_and_le_of_isSingleLevelFeasible_toyExampleProblem hfeas
    exact heq ▸ EReal.coe_le_coe_iff.mpr hle
  · obtain ⟨heq, _⟩ := obj_eq_and_le_of_isSingleLevelFeasible_toyExampleProblem
      isSingleLevelFeasible_opt_toyExampleProblem
    have hval : toyExampleProblem.dualFormulationObj (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 (19 / 8 : ℝ)) (WithLp.toLp 2 ![19 / 8, 19 / 8, 0, 0])
        (EuclideanSpace.single 0 (21 / 4 : ℝ)) (EuclideanSpace.single 0 (141 / 8 : ℝ)) 0 0 =
        345 / 32 := by
      rw [heq, toyExampleProblem.leaderObj_apply]
      simp [toyExampleProblem, PiLp.inner_apply]; norm_num
    exact hval ▸ le_sSup ⟨_, _, _, _, _, _, _, _, _, _,
      isSingleLevelFeasible_opt_toyExampleProblem, rfl⟩

end ToyExample

end Papers.arxiv_2309_13502
