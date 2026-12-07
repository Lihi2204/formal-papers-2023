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

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2309_13502.Potential

import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
import Mathlib.Data.EReal.Operations

/-!
# Bilevel SPE Problem Setup and Formulation Definitions (`arXiv:2309.13502v3`)

Core data structures and optimization formulation definitions for Section 2 and Section 3 of
Goyal and Richard (`arXiv:2309.13502v3`).

## Main declarations

* `Papers.«arxiv-2309.13502».BilevelSPEProblem`: problem data for mixed-integer leader decisions
  `(z, x)` coupled to a linear-constrained follower spatial price equilibrium variational
  inequality `VI(Φ, Y(x))`.
* `Papers.«arxiv-2309.13502».BilevelSPEProblem.IsFollowerVISol` and `isFollowerVISol_iff_isMinOn`:
  follower VI solution predicate via `GameTheory.IsVariationalInequalitySol` and equivalence with
  minimizing `radialPotentialPhi` on `followerSet x`, plus primal `y*` uniqueness
  `eq_y_of_isFollowerVISol`.
* `Papers.«arxiv-2309.13502».BilevelSPEProblem.followerLagrangian`, `followerDualFun`,
  `IsFollowerDualOptimal`, `IsFollowerKKT`, `IsFollowerSOS1`: follower Lagrangian, dual function,
  dual optimality, KKT system, and SOS1 complementarity predicates.
* `Papers.«arxiv-2309.13502».BilevelSPEProblem.IsEquilibriumPriceSelection`, `selectionOptVal`,
  `IsOptimisticBilevelFeasible`, `bilevelOptVal`: single-valued equilibrium-price selection model
  and optimistic bilevel program, together with KKT formulation `kktOptVal`, duality formulation
  `dualOptVal`, and continuous relaxations `kktRelaxOptVal` and `dualRelaxOptVal`.

## Source correspondence

* `sn-article_normal.tex:423-438` (`eq:main`, `eq:EqbmPrice`) -> `BilevelSPEProblem`,
  `IsMixedIntSet`, `IsLeaderRelaxedFeasible`, `IsLeaderFeasible`, `leaderObj`,
  `IsEquilibriumPriceSelection`, `selectionOptVal`, `IsOptimisticBilevelFeasible`, `bilevelOptVal`
* `sn-article_normal.tex:439-462` (`eq:VI-follower`, `eq:varfeasibleset`) -> `followerSet`,
  `followerProjY`, `IsFollowerVISol`, `followerVISolSet`
* `sn-article_normal.tex:482-487` (`eq:OPT-follower`) -> `isFollowerVISol_iff_isMinOn`
* `sn-article_normal.tex:489-491` (`assump:FollowerFeas`) -> `HasFollowerVISol`
* `sn-article_normal.tex:493-496` (`remark:CvxFollower`) -> `eq_y_of_isFollowerVISol`
* `sn-article_normal.tex:533-577` (`eq:SL-MPCC`, `eq:SOS1`, `eq:SL-MPCC-Relax`) ->
  `IsFollowerKKT`, `IsSingleLevelFeasible`, `kktOptVal`, `IsSOS1Pair`, `IsFollowerSOS1`,
  `IsFollowerRelaxedKKT`, `IsRelaxedSingleLevelFeasible`, `kktRelaxOptVal`
* `sn-article_normal.tex:611-686` (`eq:DualObj-Opt`, `eq:SL-LagrDual`, `eq:SL-LagrDual-Relax`) ->
  `followerLagrangian`, `followerLagrangian_eq_split`, `followerDualFun`, `dualFormulationObj`,
  `dualOptVal`, `dualRelaxOptVal`
-/

public section

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace BigOperators Matrix

namespace Papers.arxiv_2309_13502

/-! ### 1. Problem Data, Leader/Follower Feasible Sets, and Variational Inequality -/

section ProblemDef

/-- Data specifying a bilevel optimization problem with spatial price equilibrium variational
inequality constraints. -/
structure BilevelSPEProblem (ιZ ιX ιEq1 ιY ιW : Type*) where
  /-- Closed convex relaxation `P̄` of the leader feasible set. -/
  closedLeaderSet : Set (EuclideanSpace ℝ ιZ × EuclideanSpace ℝ ιX)
  /-- Closedness of the continuous leader relaxation `P̄`. -/
  isClosed_closedLeaderSet : IsClosed closedLeaderSet
  /-- Convexity of the continuous leader relaxation `P̄`. -/
  convex_closedLeaderSet : Convex ℝ closedLeaderSet
  /-- Index set of integer-constrained coordinates of `z`. -/
  intZ : Set ιZ
  /-- Index set of integer-constrained coordinates of `x`. -/
  intX : Set ιX
  /-- Leader cost vector `c_z`. -/
  cz : EuclideanSpace ℝ ιZ
  /-- Leader cost vector `c_x`. -/
  cx : EuclideanSpace ℝ ιX
  /-- Finite upper bound `z̄` on leader variables `z`. -/
  zbar : EuclideanSpace ℝ ιZ
  /-- Finite upper bound `x̄` on leader variables `x`. -/
  xbar : EuclideanSpace ℝ ιX
  /-- Constraint matrix `G₀` multiplying `y` in the `x`-coupled follower equalities. -/
  G0 : Matrix ιX ιY ℝ
  /-- Constraint matrix `G₁` multiplying `y` in the uncoupled follower equalities. -/
  G1 : Matrix ιEq1 ιY ℝ
  /-- Constraint matrix `H₀` multiplying `w` in the `x`-coupled follower equalities. -/
  H0 : Matrix ιX ιW ℝ
  /-- Constraint matrix `H₁` multiplying `w` in the uncoupled follower equalities. -/
  H1 : Matrix ιEq1 ιW ℝ
  /-- Right-hand side `h₀` of the `x`-coupled follower equalities. -/
  h0 : EuclideanSpace ℝ ιX
  /-- Right-hand side `h₁` of the uncoupled follower equalities. -/
  h1 : EuclideanSpace ℝ ιEq1
  /-- Extended real upper bounds `ȳ` on `y` (`⊤` denotes `+∞`). -/
  ybar : ιY → WithTop ℝ
  /-- Extended real upper bounds `w̄` on `w` (`⊤` denotes `+∞`). -/
  wbar : ιW → WithTop ℝ
  /-- Follower variational inequality cost operator `Φ : ℝ^{ιY} → ℝ^{ιY}`. -/
  phi : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιY

variable {ιZ ιX ιEq1 ιY ιW : Type*}

/-- Mixed-integer lattice constraint: every coordinate in `intIdx` is integer-valued. -/
def IsMixedIntSet (intIdx : Set ιZ) (v : EuclideanSpace ℝ ιZ) : Prop :=
  ∀ i ∈ intIdx, ∃ k : ℤ, v i = (k : ℝ)

theorem isMixedIntSet_def (intIdx : Set ιZ) (v : EuclideanSpace ℝ ιZ) :
    IsMixedIntSet intIdx v = (∀ i ∈ intIdx, ∃ k : ℤ, v i = (k : ℝ)) := by rfl

@[simp]
theorem isMixedIntSet_iff {intIdx : Set ιZ} {v : EuclideanSpace ℝ ιZ} :
    IsMixedIntSet intIdx v ↔ ∀ i ∈ intIdx, ∃ k : ℤ, v i = (k : ℝ) := by exact Iff.rfl

/-- Continuous leader relaxation feasibility: `(z, x) ∈ P̄` and box bounds `0 ≤ z ≤ z̄`,
`0 ≤ x ≤ x̄`. -/
def BilevelSPEProblem.IsLeaderRelaxedFeasible (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (z : EuclideanSpace ℝ ιZ) (x : EuclideanSpace ℝ ιX) : Prop :=
  (z, x) ∈ P.closedLeaderSet ∧
    (∀ i, 0 ≤ z i ∧ z i ≤ P.zbar i) ∧
    (∀ j, 0 ≤ x j ∧ x j ≤ P.xbar j)

theorem BilevelSPEProblem.isLeaderRelaxedFeasible_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (z : EuclideanSpace ℝ ιZ) (x : EuclideanSpace ℝ ιX) :
    P.IsLeaderRelaxedFeasible z x =
      ((z, x) ∈ P.closedLeaderSet ∧
        (∀ i, 0 ≤ z i ∧ z i ≤ P.zbar i) ∧
        (∀ j, 0 ≤ x j ∧ x j ≤ P.xbar j)) := by rfl

@[simp]
theorem BilevelSPEProblem.isLeaderRelaxedFeasible_iff (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {z : EuclideanSpace ℝ ιZ} {x : EuclideanSpace ℝ ιX} :
    P.IsLeaderRelaxedFeasible z x ↔
      (z, x) ∈ P.closedLeaderSet ∧
        (∀ i, 0 ≤ z i ∧ z i ≤ P.zbar i) ∧
        (∀ j, 0 ≤ x j ∧ x j ≤ P.xbar j) := by exact Iff.rfl

/-- Exact mixed-integer leader feasibility: `IsLeaderRelaxedFeasible` together with integrality on
`intZ` and `intX`. -/
def BilevelSPEProblem.IsLeaderFeasible (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (z : EuclideanSpace ℝ ιZ) (x : EuclideanSpace ℝ ιX) : Prop :=
  P.IsLeaderRelaxedFeasible z x ∧ IsMixedIntSet P.intZ z ∧ IsMixedIntSet P.intX x

theorem BilevelSPEProblem.isLeaderFeasible_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (z : EuclideanSpace ℝ ιZ) (x : EuclideanSpace ℝ ιX) :
    P.IsLeaderFeasible z x =
      (P.IsLeaderRelaxedFeasible z x ∧ IsMixedIntSet P.intZ z ∧ IsMixedIntSet P.intX x) := by
  rfl

@[simp]
theorem BilevelSPEProblem.isLeaderFeasible_iff (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {z : EuclideanSpace ℝ ιZ} {x : EuclideanSpace ℝ ιX} :
    P.IsLeaderFeasible z x ↔
      P.IsLeaderRelaxedFeasible z x ∧ IsMixedIntSet P.intZ z ∧ IsMixedIntSet P.intX x := by
  exact Iff.rfl

/-- Every mixed-integer leader-feasible pair is relaxed leader-feasible. -/
theorem BilevelSPEProblem.IsLeaderFeasible.toRelaxed {P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW}
    {z : EuclideanSpace ℝ ιZ} {x : EuclideanSpace ℝ ιX}
    (h : P.IsLeaderFeasible z x) : P.IsLeaderRelaxedFeasible z x := h.1

end ProblemDef

section FollowerVI

variable {ιZ ιX ιEq1 ιY ιW : Type*} [Fintype ιY] [Fintype ιW]

/-- Linear feasible set `Y(x)` of follower variables `(y, w)` parameterized by `x`. -/
def BilevelSPEProblem.followerSet (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x : EuclideanSpace ℝ ιX) : Set (EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιW) :=
  {p | matVec P.G0 p.1 + matVec P.H0 p.2 - x = P.h0 ∧
       matVec P.G1 p.1 + matVec P.H1 p.2 = P.h1 ∧
       (∀ i, 0 ≤ p.1 i ∧ (p.1 i : WithTop ℝ) ≤ P.ybar i) ∧
       (∀ j, 0 ≤ p.2 j ∧ (p.2 j : WithTop ℝ) ≤ P.wbar j)}

theorem BilevelSPEProblem.followerSet_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x : EuclideanSpace ℝ ιX) :
    P.followerSet x =
      {p | matVec P.G0 p.1 + matVec P.H0 p.2 - x = P.h0 ∧
           matVec P.G1 p.1 + matVec P.H1 p.2 = P.h1 ∧
           (∀ i, 0 ≤ p.1 i ∧ (p.1 i : WithTop ℝ) ≤ P.ybar i) ∧
           (∀ j, 0 ≤ p.2 j ∧ (p.2 j : WithTop ℝ) ≤ P.wbar j)} := by rfl

@[simp]
theorem BilevelSPEProblem.mem_followerSet_iff (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {x : EuclideanSpace ℝ ιX} {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW} :
    (y, w) ∈ P.followerSet x ↔
      matVec P.G0 y + matVec P.H0 w - x = P.h0 ∧
      matVec P.G1 y + matVec P.H1 w = P.h1 ∧
      (∀ i, 0 ≤ y i ∧ (y i : WithTop ℝ) ≤ P.ybar i) ∧
      (∀ j, 0 ≤ w j ∧ (w j : WithTop ℝ) ≤ P.wbar j) := Iff.rfl

/-- Coordinate projection `proj_y Y(x)` of the follower feasible set onto `y`. -/
def BilevelSPEProblem.followerProjY (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x : EuclideanSpace ℝ ιX) : Set (EuclideanSpace ℝ ιY) :=
  Prod.fst '' P.followerSet x

theorem BilevelSPEProblem.followerProjY_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x : EuclideanSpace ℝ ιX) : P.followerProjY x = Prod.fst '' P.followerSet x := by rfl

@[simp]
theorem BilevelSPEProblem.mem_followerProjY_iff (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {x : EuclideanSpace ℝ ιX} {y : EuclideanSpace ℝ ιY} :
    y ∈ P.followerProjY x ↔ ∃ w : EuclideanSpace ℝ ιW, (y, w) ∈ P.followerSet x := by
  simp [followerProjY_def]

/-- Convexity of the linear follower feasible set `Y(x)`. -/
theorem BilevelSPEProblem.convex_followerSet (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x : EuclideanSpace ℝ ιX) : Convex ℝ (P.followerSet x) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rcases hp₁ with ⟨h1a, h1b, h1y, h1w⟩
  rcases hp₂ with ⟨h2a, h2b, h2y, h2w⟩
  refine ⟨?_, ?_, fun i ↦ ⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩⟩
  · ext k
    have hk1 : (matVec P.G0 p₁.1 + matVec P.H0 p₁.2 - x) k = P.h0 k := congrArg (· k) h1a
    have hk2 : (matVec P.G0 p₂.1 + matVec P.H0 p₂.2 - x) k = P.h0 k := congrArg (· k) h2a
    simp only [PiLp.add_apply, PiLp.sub_apply] at hk1 hk2
    change (matVec P.G0 (a • p₁.1 + b • p₂.1) + matVec P.H0 (a • p₁.2 + b • p₂.2) - x) k = P.h0 k
    simp only [matVec_add, matVec_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    calc a * matVec P.G0 p₁.1 k + b * matVec P.G0 p₂.1 k +
          (a * matVec P.H0 p₁.2 k + b * matVec P.H0 p₂.2 k) - x k
        = a * (matVec P.G0 p₁.1 k + matVec P.H0 p₁.2 k - x k) +
          b * (matVec P.G0 p₂.1 k + matVec P.H0 p₂.2 k - x k) + (a + b - 1) * x k := by ring
      _ = a * P.h0 k + b * P.h0 k + 0 := by rw [hk1, hk2, hab, sub_self, zero_mul]
      _ = P.h0 k := by rw [add_zero, ← add_mul, hab, one_mul]
  · ext k
    have hk1 : (matVec P.G1 p₁.1 + matVec P.H1 p₁.2) k = P.h1 k := congrArg (· k) h1b
    have hk2 : (matVec P.G1 p₂.1 + matVec P.H1 p₂.2) k = P.h1 k := congrArg (· k) h2b
    simp only [PiLp.add_apply] at hk1 hk2
    change (matVec P.G1 (a • p₁.1 + b • p₂.1) + matVec P.H1 (a • p₁.2 + b • p₂.2)) k = P.h1 k
    simp only [matVec_add, matVec_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc a * matVec P.G1 p₁.1 k + b * matVec P.G1 p₂.1 k +
          (a * matVec P.H1 p₁.2 k + b * matVec P.H1 p₂.2 k)
        = a * (matVec P.G1 p₁.1 k + matVec P.H1 p₁.2 k) +
          b * (matVec P.G1 p₂.1 k + matVec P.H1 p₂.2 k) := by ring
      _ = P.h1 k := by rw [hk1, hk2, ← add_mul, hab, one_mul]
  · exact add_nonneg (mul_nonneg ha (h1y i).1) (mul_nonneg hb (h2y i).1)
  · cases hbar : P.ybar i with
    | top => exact le_top
    | coe u =>
      have hy1 : p₁.1 i ≤ u := by simpa [hbar] using (h1y i).2
      have hy2 : p₂.1 i ≤ u := by simpa [hbar] using (h2y i).2
      change ((a * p₁.1 i + b * p₂.1 i : ℝ) : WithTop ℝ) ≤ (u : WithTop ℝ)
      exact WithTop.coe_le_coe.mpr (by
        calc a * p₁.1 i + b * p₂.1 i ≤ a * u + b * u :=
              add_le_add (mul_le_mul_of_nonneg_left hy1 ha) (mul_le_mul_of_nonneg_left hy2 hb)
          _ = u := by rw [← add_mul, hab, one_mul])
  · exact add_nonneg (mul_nonneg ha (h1w j).1) (mul_nonneg hb (h2w j).1)
  · cases hbar : P.wbar j with
    | top => exact le_top
    | coe u =>
      have hw1 : p₁.2 j ≤ u := by simpa [hbar] using (h1w j).2
      have hw2 : p₂.2 j ≤ u := by simpa [hbar] using (h2w j).2
      change ((a * p₁.2 j + b * p₂.2 j : ℝ) : WithTop ℝ) ≤ (u : WithTop ℝ)
      exact WithTop.coe_le_coe.mpr (by
        calc a * p₁.2 j + b * p₂.2 j ≤ a * u + b * u :=
              add_le_add (mul_le_mul_of_nonneg_left hw1 ha) (mul_le_mul_of_nonneg_left hw2 hb)
          _ = u := by rw [← add_mul, hab, one_mul])

/-- Convexity of the projected follower set `proj_y Y(x)`. -/
theorem BilevelSPEProblem.convex_followerProjY (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x : EuclideanSpace ℝ ιX) : Convex ℝ (P.followerProjY x) :=
  (P.convex_followerSet x).linear_image (LinearMap.fst ℝ _ _)

/-- Solution `(y*, w*)` to the follower variational inequality `VI(Φ, Y(x))`. -/
def BilevelSPEProblem.IsFollowerVISol (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x : EuclideanSpace ℝ ιX) (y : EuclideanSpace ℝ ιY) (w : EuclideanSpace ℝ ιW) : Prop :=
  (y, w) ∈ P.followerSet x ∧ GameTheory.IsVariationalInequalitySol (P.followerProjY x) P.phi y

theorem BilevelSPEProblem.isFollowerVISol_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x : EuclideanSpace ℝ ιX) (y : EuclideanSpace ℝ ιY) (w : EuclideanSpace ℝ ιW) :
    P.IsFollowerVISol x y w =
      ((y, w) ∈ P.followerSet x ∧
        GameTheory.IsVariationalInequalitySol (P.followerProjY x) P.phi y) := by rfl

@[simp]
theorem BilevelSPEProblem.isFollowerVISol_iff (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {x : EuclideanSpace ℝ ιX} {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW} :
    P.IsFollowerVISol x y w ↔
      (y, w) ∈ P.followerSet x ∧ ∀ y' ∈ P.followerProjY x, 0 ≤ ⟪P.phi y, y' - y⟫_ℝ := by
  rw [isFollowerVISol_def, GameTheory.isVariationalInequalitySol_iff, P.mem_followerProjY_iff]
  refine ⟨fun ⟨hyw, _, hvi⟩ ↦ ⟨hyw, hvi⟩, fun ⟨hyw, hvi⟩ ↦ ⟨hyw, ⟨w, hyw⟩, hvi⟩⟩

/-- Solution set `Y*(x)` of the follower variational inequality at leader decision `x`. -/
def BilevelSPEProblem.followerVISolSet (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x : EuclideanSpace ℝ ιX) : Set (EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιW) :=
  {p | P.IsFollowerVISol x p.1 p.2}

@[simp]
theorem BilevelSPEProblem.mem_followerVISolSet_iff (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {x : EuclideanSpace ℝ ιX} {p : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιW} :
    p ∈ P.followerVISolSet x ↔ P.IsFollowerVISol x p.1 p.2 := Iff.rfl

/-- Nonemptiness of the follower VI solution set `Y*(x)` for every leader-feasible `(z, x)`. -/
def BilevelSPEProblem.HasFollowerVISol (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) : Prop :=
  ∀ z x, P.IsLeaderFeasible z x → (P.followerVISolSet x).Nonempty

theorem BilevelSPEProblem.hasFollowerVISol_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) :
    P.HasFollowerVISol =
      (∀ z x, P.IsLeaderFeasible z x → (P.followerVISolSet x).Nonempty) := by rfl

@[simp]
theorem BilevelSPEProblem.hasFollowerVISol_iff {P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW} :
    P.HasFollowerVISol ↔ ∀ z x, P.IsLeaderFeasible z x → (P.followerVISolSet x).Nonempty :=
  Iff.rfl

/-- Under `HasSymmetricJacobian` and `IsStrictlyMonotonePhi`, `(y*, w*) ∈ Y(x)` solves the follower
variational inequality `VI(Φ, Y(x))` if and only if `(y*, w*)` minimizes `radialPotentialPhi Φ` on
`Y(x)`. -/
theorem BilevelSPEProblem.isFollowerVISol_iff_isMinOn (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hsymm : HasSymmetricJacobian P.phi) (hstrict : IsStrictlyMonotonePhi P.phi)
    {x : EuclideanSpace ℝ ιX} {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW} :
    P.IsFollowerVISol x y w ↔
      (y, w) ∈ P.followerSet x ∧
        IsMinOn (fun p : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιW ↦
          radialPotentialPhi P.phi p.1) (P.followerSet x) (y, w) := by
  have hconv_phi : ConvexOn ℝ Set.univ (radialPotentialPhi P.phi) :=
    convexOn_radialPotentialPhi hsymm hstrict
  have hconv_proj : ConvexOn ℝ (P.followerProjY x) (radialPotentialPhi P.phi) :=
    hconv_phi.subset (Set.subset_univ _) (P.convex_followerProjY x)
  rw [isFollowerVISol_def, isMinOn_iff]
  refine ⟨fun ⟨hyw, hvi⟩ ↦ ⟨hyw, fun p hp ↦ ?_⟩, fun ⟨hyw, hmin⟩ ↦ ⟨hyw, ?_⟩⟩
  · have hminY : IsMinOn (radialPotentialPhi P.phi) (P.followerProjY x) y :=
      (GameTheory.isMinOn_iff_isVariationalInequalitySol_of_convexOn hconv_proj
        (P.mem_followerProjY_iff.mpr ⟨w, hyw⟩) (hasGradientAt_radialPotentialPhi hsymm y)).mpr hvi
    exact isMinOn_iff.mp hminY p.1 (P.mem_followerProjY_iff.mpr ⟨p.2, hp⟩)
  · refine (GameTheory.isMinOn_iff_isVariationalInequalitySol_of_convexOn hconv_proj
      (P.mem_followerProjY_iff.mpr ⟨w, hyw⟩) (hasGradientAt_radialPotentialPhi hsymm y)).mp ?_
    rw [isMinOn_iff]
    intro y' hy'
    obtain ⟨w', hyw'⟩ := P.mem_followerProjY_iff.mp hy'
    exact hmin (y', w') hyw'

/-- Under `IsStrictlyMonotonePhi`, the `y`-component of any follower VI solution at `x` is
unique. -/
theorem BilevelSPEProblem.eq_y_of_isFollowerVISol (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hstrict : IsStrictlyMonotonePhi P.phi)
    {x : EuclideanSpace ℝ ιX} {y₁ y₂ : EuclideanSpace ℝ ιY} {w₁ w₂ : EuclideanSpace ℝ ιW}
    (h1 : P.IsFollowerVISol x y₁ w₁) (h2 : P.IsFollowerVISol x y₂ w₂) : y₁ = y₂ :=
  GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
    (GameTheory.isStrictlyMonotoneOperatorOn_iff.mpr
      fun u _ v _ hne ↦ isStrictlyMonotonePhi_iff.mp hstrict u v hne) h1.2 h2.2

end FollowerVI

/-! ### 2. Follower Lagrangian, Dual Function, KKT System, and Single-Level Formulations -/

section BoundAndSOS1

variable {ιZ ιX ιEq1 ιY ιW : Type*}

/-- Nonnegative dual upper-bound multipliers `θ ≥ 0` supported on finite upper bounds
(`ubar i ≠ ⊤`), vanishing on unbounded (`⊤`) coordinates. -/
def IsFiniteBoundMultiplier (ubar : ιY → WithTop ℝ) (θ : EuclideanSpace ℝ ιY) : Prop :=
  (∀ i, 0 ≤ θ i) ∧ (∀ i, ubar i = ⊤ → θ i = 0)

theorem isFiniteBoundMultiplier_def (ubar : ιY → WithTop ℝ) (θ : EuclideanSpace ℝ ιY) :
    IsFiniteBoundMultiplier ubar θ = ((∀ i, 0 ≤ θ i) ∧ (∀ i, ubar i = ⊤ → θ i = 0)) := by rfl

@[simp]
theorem isFiniteBoundMultiplier_iff {ubar : ιY → WithTop ℝ} {θ : EuclideanSpace ℝ ιY} :
    IsFiniteBoundMultiplier ubar θ ↔ (∀ i, 0 ≤ θ i) ∧ (∀ i, ubar i = ⊤ → θ i = 0) := Iff.rfl

/-- Leader objective `⟪π₀, x⟫_ℝ - ⟪c_x, x⟫_ℝ - ⟪c_z, z⟫_ℝ`. -/
def BilevelSPEProblem.leaderObj [Fintype ιZ] [Fintype ιX]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (z : EuclideanSpace ℝ ιZ) (x π0 : EuclideanSpace ℝ ιX) : ℝ :=
  ⟪π0, x⟫_ℝ - ⟪P.cx, x⟫_ℝ - ⟪P.cz, z⟫_ℝ

theorem BilevelSPEProblem.leaderObj_def [Fintype ιZ] [Fintype ιX]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (z : EuclideanSpace ℝ ιZ) (x π0 : EuclideanSpace ℝ ιX) :
    P.leaderObj z x π0 = ⟪π0, x⟫_ℝ - ⟪P.cx, x⟫_ℝ - ⟪P.cz, z⟫_ℝ := by rfl

@[simp]
theorem BilevelSPEProblem.leaderObj_apply [Fintype ιZ] [Fintype ιX]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (z : EuclideanSpace ℝ ιZ) (x π0 : EuclideanSpace ℝ ιX) :
    P.leaderObj z x π0 = ⟪π0, x⟫_ℝ - ⟪P.cx, x⟫_ℝ - ⟪P.cz, z⟫_ℝ := by rfl

/-- Primal follower optimal value `inf_{(y, w) ∈ Y(x)} ϕ_p(y)` in `EReal`. -/
def BilevelSPEProblem.followerPrimalVal [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) (x : EuclideanSpace ℝ ιX) : EReal :=
  sInf ((fun p : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιW ↦
    (radialPotentialPhi P.phi p.1 : EReal)) '' P.followerSet x)

theorem BilevelSPEProblem.followerPrimalVal_def [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) (x : EuclideanSpace ℝ ιX) :
    P.followerPrimalVal x =
      sInf ((fun p : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιW ↦
        (radialPotentialPhi P.phi p.1 : EReal)) '' P.followerSet x) := by rfl

/-- Special Ordered Set of Type 1 (SOS1) condition on a pair of real numbers: at most one entry is
nonzero (`a = 0 ∨ b = 0`). -/
def IsSOS1Pair (a b : ℝ) : Prop := a = 0 ∨ b = 0

@[simp]
theorem isSOS1Pair_iff {a b : ℝ} : IsSOS1Pair a b ↔ a = 0 ∨ b = 0 := Iff.rfl

/-- Coordinatewise SOS1 complementarity conditions on `(y, w, μ, θ)`. -/
def BilevelSPEProblem.IsFollowerSOS1
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (y : EuclideanSpace ℝ ιY) (w : EuclideanSpace ℝ ιW)
    (μy θy : EuclideanSpace ℝ ιY) (μw θw : EuclideanSpace ℝ ιW) : Prop :=
  (∀ i, IsSOS1Pair (y i) (μy i) ∧ IsSOS1Pair (untopZero (P.ybar i) - y i) (θy i)) ∧
  (∀ j, IsSOS1Pair (w j) (μw j) ∧ IsSOS1Pair (untopZero (P.wbar j) - w j) (θw j))

@[simp]
theorem BilevelSPEProblem.isFollowerSOS1_iff
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW}
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW} :
    P.IsFollowerSOS1 y w μy θy μw θw ↔
      (∀ i, IsSOS1Pair (y i) (μy i) ∧ IsSOS1Pair (untopZero (P.ybar i) - y i) (θy i)) ∧
      (∀ j, IsSOS1Pair (w j) (μw j) ∧ IsSOS1Pair (untopZero (P.wbar j) - w j) (θw j)) := Iff.rfl

end BoundAndSOS1

section FollowerDualAndKKT

variable {ιZ ιX ιEq1 ιY ιW : Type*} [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]

/-- Follower Lagrangian `L_x(y, w; π, μ, θ)` for the convex follower optimization problem at `x`. -/
def BilevelSPEProblem.followerLagrangian (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x : EuclideanSpace ℝ ιX) (y : EuclideanSpace ℝ ιY) (w : EuclideanSpace ℝ ιW)
    (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (μy θy : EuclideanSpace ℝ ιY) (μw θw : EuclideanSpace ℝ ιW) : ℝ :=
  radialPotentialPhi P.phi y
    + ⟪π0, matVec P.G0 y + matVec P.H0 w - x - P.h0⟫_ℝ
    + ⟪π1, matVec P.G1 y + matVec P.H1 w - P.h1⟫_ℝ
    - ⟪μy, y⟫_ℝ + (∑ i, θy i * (y i - untopZero (P.ybar i)))
    - ⟪μw, w⟫_ℝ + (∑ j, θw j * (w j - untopZero (P.wbar j)))

theorem BilevelSPEProblem.followerLagrangian_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x : EuclideanSpace ℝ ιX) (y : EuclideanSpace ℝ ιY) (w : EuclideanSpace ℝ ιW)
    (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (μy θy : EuclideanSpace ℝ ιY) (μw θw : EuclideanSpace ℝ ιW) :
    P.followerLagrangian x y w π0 π1 μy θy μw θw =
      radialPotentialPhi P.phi y
        + ⟪π0, matVec P.G0 y + matVec P.H0 w - x - P.h0⟫_ℝ
        + ⟪π1, matVec P.G1 y + matVec P.H1 w - P.h1⟫_ℝ
        - ⟪μy, y⟫_ℝ + (∑ i, θy i * (y i - untopZero (P.ybar i)))
        - ⟪μw, w⟫_ℝ + (∑ j, θw j * (w j - untopZero (P.wbar j))) := by rfl

/-- Separable decomposition of `followerLagrangian` into constant dual terms, a linear `w`-term, and
a convex `y`-term. -/
theorem BilevelSPEProblem.followerLagrangian_eq_split (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x : EuclideanSpace ℝ ιX) (y : EuclideanSpace ℝ ιY) (w : EuclideanSpace ℝ ιW)
    (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (μy θy : EuclideanSpace ℝ ιY) (μw θw : EuclideanSpace ℝ ιW) :
    P.followerLagrangian x y w π0 π1 μy θy μw θw =
      -(∑ j, untopZero (P.wbar j) * θw j) - (∑ i, untopZero (P.ybar i) * θy i)
        - ⟪P.h0, π0⟫_ℝ - ⟪P.h1, π1⟫_ℝ - ⟪π0, x⟫_ℝ
        + ⟪matVec P.H0ᵀ π0 + matVec P.H1ᵀ π1 + θw - μw, w⟫_ℝ
        + (radialPotentialPhi P.phi y + ⟪matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy, y⟫_ℝ) := by
  have hy_sum : ∑ i, θy i * (y i - untopZero (P.ybar i)) =
      ⟪θy, y⟫_ℝ - ∑ i, untopZero (P.ybar i) * θy i := by
    simp only [mul_sub, Finset.sum_sub_distrib, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hw_sum : ∑ j, θw j * (w j - untopZero (P.wbar j)) =
      ⟪θw, w⟫_ℝ - ∑ j, untopZero (P.wbar j) * θw j := by
    simp only [mul_sub, Finset.sum_sub_distrib, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [followerLagrangian_def, hy_sum, hw_sum]
  have hpi0 : ⟪π0, matVec P.G0 y + matVec P.H0 w - x - P.h0⟫_ℝ =
      ⟪matVec P.G0ᵀ π0, y⟫_ℝ + ⟪matVec P.H0ᵀ π0, w⟫_ℝ - ⟪π0, x⟫_ℝ - ⟪P.h0, π0⟫_ℝ := by
    rw [inner_sub_right, inner_sub_right, inner_add_right, inner_matVec_right, inner_matVec_right,
      real_inner_comm π0 P.h0]
  have hpi1 : ⟪π1, matVec P.G1 y + matVec P.H1 w - P.h1⟫_ℝ =
      ⟪matVec P.G1ᵀ π1, y⟫_ℝ + ⟪matVec P.H1ᵀ π1, w⟫_ℝ - ⟪P.h1, π1⟫_ℝ := by
    rw [inner_sub_right, inner_add_right, inner_matVec_right, inner_matVec_right,
      real_inner_comm π1 P.h1]
  have hlin_y : ⟪matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy, y⟫_ℝ =
      ⟪matVec P.G0ᵀ π0, y⟫_ℝ + ⟪matVec P.G1ᵀ π1, y⟫_ℝ + ⟪θy, y⟫_ℝ - ⟪μy, y⟫_ℝ := by
    rw [inner_sub_left, inner_add_left, inner_add_left]
  have hlin_w : ⟪matVec P.H0ᵀ π0 + matVec P.H1ᵀ π1 + θw - μw, w⟫_ℝ =
      ⟪matVec P.H0ᵀ π0, w⟫_ℝ + ⟪matVec P.H1ᵀ π1, w⟫_ℝ + ⟪θw, w⟫_ℝ - ⟪μw, w⟫_ℝ := by
    rw [inner_sub_left, inner_add_left, inner_add_left]
  rw [hpi0, hpi1, hlin_y, hlin_w]
  ring

/-- Follower Lagrangian dual function `ϕ_d^x(π, μ, θ) = inf_{(y, w)} L_x(y, w; π, μ, θ)` in
`EReal`. -/
def BilevelSPEProblem.followerDualFun (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (μy θy : EuclideanSpace ℝ ιY) (μw θw : EuclideanSpace ℝ ιW) : EReal :=
  sInf (Set.range fun p : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιW ↦
    (P.followerLagrangian x p.1 p.2 π0 π1 μy θy μw θw : EReal))

theorem BilevelSPEProblem.followerDualFun_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (μy θy : EuclideanSpace ℝ ιY) (μw θw : EuclideanSpace ℝ ιW) :
    P.followerDualFun x π0 π1 μy θy μw θw =
      sInf (Set.range fun p : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιW ↦
        (P.followerLagrangian x p.1 p.2 π0 π1 μy θy μw θw : EReal)) := by rfl

/-- Dual optimality of `(π₀, π₁, μ, θ)` for the follower problem at `x`: dual multipliers are
nonnegative (and vanish on `⊤` upper bounds) and `followerDualFun` attains the finite primal
minimum on `Y(x)`. -/
def BilevelSPEProblem.IsFollowerDualOptimal (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (μy θy : EuclideanSpace ℝ ιY) (μw θw : EuclideanSpace ℝ ιW) : Prop :=
  (∀ i, 0 ≤ μy i) ∧ (∀ j, 0 ≤ μw j) ∧
    IsFiniteBoundMultiplier P.ybar θy ∧ IsFiniteBoundMultiplier P.wbar θw ∧
    ∃ y w, (y, w) ∈ P.followerSet x ∧
      IsMinOn (fun p : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιW ↦
        radialPotentialPhi P.phi p.1) (P.followerSet x) (y, w) ∧
      P.followerDualFun x π0 π1 μy θy μw θw = (radialPotentialPhi P.phi y : EReal)

theorem BilevelSPEProblem.isFollowerDualOptimal_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (μy θy : EuclideanSpace ℝ ιY) (μw θw : EuclideanSpace ℝ ιW) :
    P.IsFollowerDualOptimal x π0 π1 μy θy μw θw =
      ((∀ i, 0 ≤ μy i) ∧ (∀ j, 0 ≤ μw j) ∧
        IsFiniteBoundMultiplier P.ybar θy ∧ IsFiniteBoundMultiplier P.wbar θw ∧
        ∃ y w, (y, w) ∈ P.followerSet x ∧
          IsMinOn (fun p : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιW ↦
            radialPotentialPhi P.phi p.1) (P.followerSet x) (y, w) ∧
          P.followerDualFun x π0 π1 μy θy μw θw = (radialPotentialPhi P.phi y : EReal)) := by rfl

@[simp]
theorem BilevelSPEProblem.isFollowerDualOptimal_iff (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {x π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1}
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW} :
    P.IsFollowerDualOptimal x π0 π1 μy θy μw θw ↔
      (∀ i, 0 ≤ μy i) ∧ (∀ j, 0 ≤ μw j) ∧
        IsFiniteBoundMultiplier P.ybar θy ∧ IsFiniteBoundMultiplier P.wbar θw ∧
        ∃ y w, (y, w) ∈ P.followerSet x ∧
          IsMinOn (fun p : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιW ↦
            radialPotentialPhi P.phi p.1) (P.followerSet x) (y, w) ∧
          P.followerDualFun x π0 π1 μy θy μw θw = (radialPotentialPhi P.phi y : EReal) := Iff.rfl

/-- Primal-dual-stationarity constraints of the follower KKT system without complementarity
slackness. -/
def BilevelSPEProblem.IsFollowerRelaxedKKT (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x : EuclideanSpace ℝ ιX) (y : EuclideanSpace ℝ ιY) (w : EuclideanSpace ℝ ιW)
    (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (μy θy : EuclideanSpace ℝ ιY) (μw θw : EuclideanSpace ℝ ιW) : Prop :=
  (y, w) ∈ P.followerSet x ∧
    (∀ i, 0 ≤ μy i) ∧ (∀ j, 0 ≤ μw j) ∧
    IsFiniteBoundMultiplier P.ybar θy ∧ IsFiniteBoundMultiplier P.wbar θw ∧
    P.phi y + matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy = 0 ∧
    matVec P.H0ᵀ π0 + matVec P.H1ᵀ π1 + θw - μw = 0

theorem BilevelSPEProblem.isFollowerRelaxedKKT_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x : EuclideanSpace ℝ ιX) (y : EuclideanSpace ℝ ιY) (w : EuclideanSpace ℝ ιW)
    (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (μy θy : EuclideanSpace ℝ ιY) (μw θw : EuclideanSpace ℝ ιW) :
    P.IsFollowerRelaxedKKT x y w π0 π1 μy θy μw θw =
      ((y, w) ∈ P.followerSet x ∧
        (∀ i, 0 ≤ μy i) ∧ (∀ j, 0 ≤ μw j) ∧
        IsFiniteBoundMultiplier P.ybar θy ∧ IsFiniteBoundMultiplier P.wbar θw ∧
        P.phi y + matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy = 0 ∧
        matVec P.H0ᵀ π0 + matVec P.H1ᵀ π1 + θw - μw = 0) := by rfl

@[simp]
theorem BilevelSPEProblem.isFollowerRelaxedKKT_iff (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {x : EuclideanSpace ℝ ιX} {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW}
    {π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1}
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW} :
    P.IsFollowerRelaxedKKT x y w π0 π1 μy θy μw θw ↔
      (y, w) ∈ P.followerSet x ∧
        (∀ i, 0 ≤ μy i) ∧ (∀ j, 0 ≤ μw j) ∧
        IsFiniteBoundMultiplier P.ybar θy ∧ IsFiniteBoundMultiplier P.wbar θw ∧
        P.phi y + matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy = 0 ∧
        matVec P.H0ᵀ π0 + matVec P.H1ᵀ π1 + θw - μw = 0 := Iff.rfl

/-- Full follower KKT conditions at fixed `x`, combining `IsFollowerRelaxedKKT` with orthogonality
complementarity slackness `yᵀ μ^y = 0`, `(ȳ - y)ᵀ θ^y = 0`, `wᵀ μ^w = 0`, `(w̄ - w)ᵀ θ^w = 0`. -/
def BilevelSPEProblem.IsFollowerKKT (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x : EuclideanSpace ℝ ιX) (y : EuclideanSpace ℝ ιY) (w : EuclideanSpace ℝ ιW)
    (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (μy θy : EuclideanSpace ℝ ιY) (μw θw : EuclideanSpace ℝ ιW) : Prop :=
  P.IsFollowerRelaxedKKT x y w π0 π1 μy θy μw θw ∧
    ⟪y, μy⟫_ℝ = 0 ∧ (∑ i, (untopZero (P.ybar i) - y i) * θy i) = 0 ∧
    ⟪w, μw⟫_ℝ = 0 ∧ (∑ j, (untopZero (P.wbar j) - w j) * θw j) = 0

theorem BilevelSPEProblem.isFollowerKKT_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x : EuclideanSpace ℝ ιX) (y : EuclideanSpace ℝ ιY) (w : EuclideanSpace ℝ ιW)
    (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (μy θy : EuclideanSpace ℝ ιY) (μw θw : EuclideanSpace ℝ ιW) :
    P.IsFollowerKKT x y w π0 π1 μy θy μw θw =
      (P.IsFollowerRelaxedKKT x y w π0 π1 μy θy μw θw ∧
        ⟪y, μy⟫_ℝ = 0 ∧ (∑ i, (untopZero (P.ybar i) - y i) * θy i) = 0 ∧
        ⟪w, μw⟫_ℝ = 0 ∧ (∑ j, (untopZero (P.wbar j) - w j) * θw j) = 0) := by rfl

@[simp]
theorem BilevelSPEProblem.isFollowerKKT_iff (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {x : EuclideanSpace ℝ ιX} {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW}
    {π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1}
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW} :
    P.IsFollowerKKT x y w π0 π1 μy θy μw θw ↔
      P.IsFollowerRelaxedKKT x y w π0 π1 μy θy μw θw ∧
        ⟪y, μy⟫_ℝ = 0 ∧ (∑ i, (untopZero (P.ybar i) - y i) * θy i) = 0 ∧
        ⟪w, μw⟫_ℝ = 0 ∧ (∑ j, (untopZero (P.wbar j) - w j) * θw j) = 0 := Iff.rfl

/-- Single-valued follower equilibrium price map `ψ : x ↦ (π₀, π₁)` assigning to every leader
decision `x` that admits a dual optimal solution some optimal equality dual pair `(π₀, π₁)`. -/
def BilevelSPEProblem.IsEquilibriumPriceSelection (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (ψ : EuclideanSpace ℝ ιX → EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιEq1) : Prop :=
  ∀ z x, P.IsLeaderFeasible z x →
    (∃ π0 π1 μy θy μw θw, P.IsFollowerDualOptimal x π0 π1 μy θy μw θw) →
    ∃ μy θy μw θw, P.IsFollowerDualOptimal x (ψ x).1 (ψ x).2 μy θy μw θw

theorem BilevelSPEProblem.isEquilibriumPriceSelection_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (ψ : EuclideanSpace ℝ ιX → EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιEq1) :
    P.IsEquilibriumPriceSelection ψ =
      (∀ z x, P.IsLeaderFeasible z x →
        (∃ π0 π1 μy θy μw θw, P.IsFollowerDualOptimal x π0 π1 μy θy μw θw) →
        ∃ μy θy μw θw, P.IsFollowerDualOptimal x (ψ x).1 (ψ x).2 μy θy μw θw) := by rfl

/-- Optimistic bilevel feasibility: `(z, x)` is leader-feasible and `π = (π₀, π₁) ≥ 0` is a dual
optimal equality multiplier vector for the follower problem at `x`. -/
def BilevelSPEProblem.IsOptimisticBilevelFeasible (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (z : EuclideanSpace ℝ ιZ) (x π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1) : Prop :=
  P.IsLeaderFeasible z x ∧ (∀ i, 0 ≤ π0 i) ∧ (∀ j, 0 ≤ π1 j) ∧
    ∃ μy θy μw θw, P.IsFollowerDualOptimal x π0 π1 μy θy μw θw

@[simp]
theorem BilevelSPEProblem.isOptimisticBilevelFeasible_iff (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {z : EuclideanSpace ℝ ιZ} {x π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1} :
    P.IsOptimisticBilevelFeasible z x π0 π1 ↔
      P.IsLeaderFeasible z x ∧ (∀ i, 0 ≤ π0 i) ∧ (∀ j, 0 ≤ π1 j) ∧
        ∃ μy θy μw θw, P.IsFollowerDualOptimal x π0 π1 μy θy μw θw := Iff.rfl

/-- Shared feasible set of the single-level KKT and duality formulations: exact leader feasibility,
nonnegative equilibrium prices `π ≥ 0`, and full follower KKT conditions. -/
def BilevelSPEProblem.IsSingleLevelFeasible (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (z : EuclideanSpace ℝ ιZ) (x : EuclideanSpace ℝ ιX)
    (y : EuclideanSpace ℝ ιY) (w : EuclideanSpace ℝ ιW)
    (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (μy θy : EuclideanSpace ℝ ιY) (μw θw : EuclideanSpace ℝ ιW) : Prop :=
  P.IsLeaderFeasible z x ∧ (∀ i, 0 ≤ π0 i) ∧ (∀ j, 0 ≤ π1 j) ∧
    P.IsFollowerKKT x y w π0 π1 μy θy μw θw

@[simp]
theorem BilevelSPEProblem.isSingleLevelFeasible_iff (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {z : EuclideanSpace ℝ ιZ} {x : EuclideanSpace ℝ ιX}
    {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW}
    {π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1}
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW} :
    P.IsSingleLevelFeasible z x y w π0 π1 μy θy μw θw ↔
      P.IsLeaderFeasible z x ∧ (∀ i, 0 ≤ π0 i) ∧ (∀ j, 0 ≤ π1 j) ∧
        P.IsFollowerKKT x y w π0 π1 μy θy μw θw := Iff.rfl

/-- Shared feasible set of the continuous KKT and duality relaxations: relaxed leader feasibility
`(z, x) ∈ P̄` with box bounds, `π ≥ 0`, and `IsFollowerRelaxedKKT` (dropping integrality and
complementarity slackness). -/
def BilevelSPEProblem.IsRelaxedSingleLevelFeasible (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (z : EuclideanSpace ℝ ιZ) (x : EuclideanSpace ℝ ιX)
    (y : EuclideanSpace ℝ ιY) (w : EuclideanSpace ℝ ιW)
    (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (μy θy : EuclideanSpace ℝ ιY) (μw θw : EuclideanSpace ℝ ιW) : Prop :=
  P.IsLeaderRelaxedFeasible z x ∧ (∀ i, 0 ≤ π0 i) ∧ (∀ j, 0 ≤ π1 j) ∧
    P.IsFollowerRelaxedKKT x y w π0 π1 μy θy μw θw

@[simp]
theorem BilevelSPEProblem.isRelaxedSingleLevelFeasible_iff (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {z : EuclideanSpace ℝ ιZ} {x : EuclideanSpace ℝ ιX}
    {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW}
    {π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1}
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW} :
    P.IsRelaxedSingleLevelFeasible z x y w π0 π1 μy θy μw θw ↔
      P.IsLeaderRelaxedFeasible z x ∧ (∀ i, 0 ≤ π0 i) ∧ (∀ j, 0 ≤ π1 j) ∧
        P.IsFollowerRelaxedKKT x y w π0 π1 μy θy μw θw := Iff.rfl

end FollowerDualAndKKT

section OptVals

variable {ιZ ιX ιEq1 ιY ιW : Type*} [Fintype ιZ] [Fintype ιX] [Fintype ιEq1]
  [Fintype ιY] [Fintype ιW]

/-- Optimal value in `EReal` of the leader problem under a fixed single-valued equilibrium price
selection `ψ`, requiring `ψ x ≥ 0`. -/
def BilevelSPEProblem.selectionOptVal (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (ψ : EuclideanSpace ℝ ιX → EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιEq1) : EReal :=
  sSup {r : EReal | ∃ z x, P.IsLeaderFeasible z x ∧
    (∀ i, 0 ≤ (ψ x).1 i) ∧ (∀ j, 0 ≤ (ψ x).2 j) ∧
    (∃ μy θy μw θw, P.IsFollowerDualOptimal x (ψ x).1 (ψ x).2 μy θy μw θw) ∧
    r = (P.leaderObj z x (ψ x).1 : EReal)}

theorem BilevelSPEProblem.selectionOptVal_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (ψ : EuclideanSpace ℝ ιX → EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιEq1) :
    P.selectionOptVal ψ =
      sSup {r : EReal | ∃ z x, P.IsLeaderFeasible z x ∧
        (∀ i, 0 ≤ (ψ x).1 i) ∧ (∀ j, 0 ≤ (ψ x).2 j) ∧
        (∃ μy θy μw θw, P.IsFollowerDualOptimal x (ψ x).1 (ψ x).2 μy θy μw θw) ∧
        r = (P.leaderObj z x (ψ x).1 : EReal)} := by rfl

/-- Optimal value `ϑ` of the optimistic bilevel program in `EReal`. -/
def BilevelSPEProblem.bilevelOptVal (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) : EReal :=
  sSup {r : EReal | ∃ z x π0 π1,
    P.IsOptimisticBilevelFeasible z x π0 π1 ∧ r = (P.leaderObj z x π0 : EReal)}

theorem BilevelSPEProblem.bilevelOptVal_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) :
    P.bilevelOptVal =
      sSup {r : EReal | ∃ z x π0 π1,
        P.IsOptimisticBilevelFeasible z x π0 π1 ∧ r = (P.leaderObj z x π0 : EReal)} := by rfl

/-- Objective function of the duality-based single-level formulation:
`-⟪Φ(y), y⟫_ℝ - w̄ᵀ θ^w - ȳᵀ θ^y - hᵀ π - c_xᵀ x - c_zᵀ z`. -/
def BilevelSPEProblem.dualFormulationObj (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (z : EuclideanSpace ℝ ιZ) (x : EuclideanSpace ℝ ιX) (y : EuclideanSpace ℝ ιY)
    (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (θy : EuclideanSpace ℝ ιY) (θw : EuclideanSpace ℝ ιW) : ℝ :=
  -⟪P.phi y, y⟫_ℝ - (∑ j, untopZero (P.wbar j) * θw j) - (∑ i, untopZero (P.ybar i) * θy i)
    - ⟪P.h0, π0⟫_ℝ - ⟪P.h1, π1⟫_ℝ - ⟪P.cx, x⟫_ℝ - ⟪P.cz, z⟫_ℝ

theorem BilevelSPEProblem.dualFormulationObj_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (z : EuclideanSpace ℝ ιZ) (x : EuclideanSpace ℝ ιX) (y : EuclideanSpace ℝ ιY)
    (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (θy : EuclideanSpace ℝ ιY) (θw : EuclideanSpace ℝ ιW) :
    P.dualFormulationObj z x y π0 π1 θy θw =
      -⟪P.phi y, y⟫_ℝ - (∑ j, untopZero (P.wbar j) * θw j) - (∑ i, untopZero (P.ybar i) * θy i)
        - ⟪P.h0, π0⟫_ℝ - ⟪P.h1, π1⟫_ℝ - ⟪P.cx, x⟫_ℝ - ⟪P.cz, z⟫_ℝ := by rfl

@[simp]
theorem BilevelSPEProblem.dualFormulationObj_apply (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (z : EuclideanSpace ℝ ιZ) (x : EuclideanSpace ℝ ιX) (y : EuclideanSpace ℝ ιY)
    (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (θy : EuclideanSpace ℝ ιY) (θw : EuclideanSpace ℝ ιW) :
    P.dualFormulationObj z x y π0 π1 θy θw =
      -⟪P.phi y, y⟫_ℝ - (∑ j, untopZero (P.wbar j) * θw j) - (∑ i, untopZero (P.ybar i) * θy i)
        - ⟪P.h0, π0⟫_ℝ - ⟪P.h1, π1⟫_ℝ - ⟪P.cx, x⟫_ℝ - ⟪P.cz, z⟫_ℝ := by rfl

/-- Optimal value `ϑ_KKT` of the KKT-based single-level formulation in `EReal`. -/
def BilevelSPEProblem.kktOptVal (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) : EReal :=
  sSup {r : EReal | ∃ z x y w π0 π1 μy θy μw θw,
    P.IsSingleLevelFeasible z x y w π0 π1 μy θy μw θw ∧ r = (P.leaderObj z x π0 : EReal)}

theorem BilevelSPEProblem.kktOptVal_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) :
    P.kktOptVal =
      sSup {r : EReal | ∃ z x y w π0 π1 μy θy μw θw,
        P.IsSingleLevelFeasible z x y w π0 π1 μy θy μw θw ∧
          r = (P.leaderObj z x π0 : EReal)} := by rfl

/-- Optimal value `ϑ_dual` of the duality-based single-level formulation in `EReal`. -/
def BilevelSPEProblem.dualOptVal (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) : EReal :=
  sSup {r : EReal | ∃ z x y w π0 π1 μy θy μw θw,
    P.IsSingleLevelFeasible z x y w π0 π1 μy θy μw θw ∧
      r = (P.dualFormulationObj z x y π0 π1 θy θw : EReal)}

theorem BilevelSPEProblem.dualOptVal_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) :
    P.dualOptVal =
      sSup {r : EReal | ∃ z x y w π0 π1 μy θy μw θw,
        P.IsSingleLevelFeasible z x y w π0 π1 μy θy μw θw ∧
          r = (P.dualFormulationObj z x y π0 π1 θy θw : EReal)} := by rfl

/-- Optimal value `ϑ_KKT^relax` of the continuous KKT relaxation in `EReal`. -/
def BilevelSPEProblem.kktRelaxOptVal (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) : EReal :=
  sSup {r : EReal | ∃ z x y w π0 π1 μy θy μw θw,
    P.IsRelaxedSingleLevelFeasible z x y w π0 π1 μy θy μw θw ∧
      r = (P.leaderObj z x π0 : EReal)}

theorem BilevelSPEProblem.kktRelaxOptVal_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) :
    P.kktRelaxOptVal =
      sSup {r : EReal | ∃ z x y w π0 π1 μy θy μw θw,
        P.IsRelaxedSingleLevelFeasible z x y w π0 π1 μy θy μw θw ∧
          r = (P.leaderObj z x π0 : EReal)} := by rfl

/-- Optimal value `ϑ_dual^relax` of the continuous duality-based relaxation in `EReal`. -/
def BilevelSPEProblem.dualRelaxOptVal (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) : EReal :=
  sSup {r : EReal | ∃ z x y w π0 π1 μy θy μw θw,
    P.IsRelaxedSingleLevelFeasible z x y w π0 π1 μy θy μw θw ∧
      r = (P.dualFormulationObj z x y π0 π1 θy θw : EReal)}

theorem BilevelSPEProblem.dualRelaxOptVal_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) :
    P.dualRelaxOptVal =
      sSup {r : EReal | ∃ z x y w π0 π1 μy θy μw θw,
        P.IsRelaxedSingleLevelFeasible z x y w π0 π1 μy θy μw θw ∧
          r = (P.dualFormulationObj z x y π0 π1 θy θw : EReal)} := by rfl

end OptVals

end Papers.arxiv_2309_13502
