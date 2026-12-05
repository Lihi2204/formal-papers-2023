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

public import PaperLib.Optimization.Bilevel.DualReformulation
public import Papers.arxiv_2309_13502.FollowerKKT
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Data.EReal.Operations

/-!
# KKT Single-Level Reformulation, Strong Duality, and SOS1 (`arXiv:2309.13502v1`)

Follower primal uniqueness and strong Lagrangian duality (Remarks 2–3), equivalence between the
optimistic bilevel program and KKT single-level reformulation `(1) ↔ (5)`, SOS1 complementarity
`(6)`, polyhedrality of affine continuous relaxations (Remark 4), and bridge to
`Optimization.Bilevel.ParamProgram` from Goyal and Richard (`arXiv:2309.13502v1`).

## Main declarations

* `Papers.«arxiv-2309.13502».BilevelSPEProblem.existsUnique_y_isFollowerVISol_of_isLeaderFeasible`,
  `strongDuality_of_isLeaderFeasible`, `exists_isFollowerDualOptimal_of_isLeaderFeasible`:
  primal uniqueness, zero duality gap, and dual attainment.
* `Papers.«arxiv-2309.13502».BilevelSPEProblem.iSup_selectionOptVal_eq_bilevelOptVal`,
  `isOptimisticBilevelFeasible_iff_exists_isSingleLevelFeasible`, `kktOptVal_eq_bilevelOptVal`,
  `isFollowerKKT_iff_isFollowerSOS1`, `isConvexPolyhedron_relaxedSingleLevelSet`,
  `toParamProgram`: optimistic selection supremum, KKT reformulation exactness, SOS1 equivalence,
  polyhedral relaxation under affine costs, and `ParamProgram` bridge.

## Source correspondence

* `sn-article_normal.tex:493-496` (`remark:CvxFollower`) ->
  `existsUnique_y_isFollowerVISol_of_isLeaderFeasible`
* `sn-article_normal.tex:498-507` (`remark:RefinedSlaterCondition`) ->
  `followerPrimalVal_eq_coe_of_isMinOn`, `strongDuality_of_isLeaderFeasible`,
  `exists_isFollowerDualOptimal_of_isLeaderFeasible`
* `sn-article_normal.tex:531-555` (`eq:SL-MPCC`) ->
  `iSup_selectionOptVal_eq_bilevelOptVal`,
  `isOptimisticBilevelFeasible_iff_exists_isSingleLevelFeasible`, `kktOptVal_eq_bilevelOptVal`
* `sn-article_normal.tex:558-565` (`eq:SOS1`) -> `isFollowerKKT_iff_isFollowerSOS1`
* `sn-article_normal.tex:582-586` -> `relaxedSingleLevelSet`,
  `isConvexPolyhedron_relaxedSingleLevelSet`
-/

public section

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace BigOperators Matrix

namespace Papers.arxiv_2309_13502

section PolyhedralKKTAndStrongDuality

variable {ιZ ιX ιEq1 ιY ιW : Type*} [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]

omit [Fintype ιX] [Fintype ιEq1] in
/-- Under `HasSymmetricJacobian`, `IsStrictlyMonotonePhi`, and `HasFollowerVISol`, for every
leader-feasible `(z, x)` there exists a unique primal vector `y*` solving the follower variational
inequality and uniquely minimizing `radialPotentialPhi` over `followerProjY x`. -/
theorem BilevelSPEProblem.existsUnique_y_isFollowerVISol_of_isLeaderFeasible
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hsymm : HasSymmetricJacobian P.phi) (hstrict : IsStrictlyMonotonePhi P.phi)
    (hfeas : P.HasFollowerVISol) {z : EuclideanSpace ℝ ιZ} {x : EuclideanSpace ℝ ιX}
    (hzx : P.IsLeaderFeasible z x) :
    (∃! y : EuclideanSpace ℝ ιY, ∃ w : EuclideanSpace ℝ ιW, P.IsFollowerVISol x y w) ∧
      (∃! y : EuclideanSpace ℝ ιY,
        y ∈ P.followerProjY x ∧ IsMinOn (radialPotentialPhi P.phi) (P.followerProjY x) y) := by
  obtain ⟨⟨y₀, w₀⟩, hmem₀⟩ := (P.hasFollowerVISol_iff.mp hfeas) z x hzx
  have hvi₀ : P.IsFollowerVISol x y₀ w₀ := (P.mem_followerVISolSet_iff).mp hmem₀
  have hequiv : ∀ y : EuclideanSpace ℝ ιY,
      (∃ w, P.IsFollowerVISol x y w) ↔
        (y ∈ P.followerProjY x ∧ IsMinOn (radialPotentialPhi P.phi) (P.followerProjY x) y) := by
    intro y
    refine ⟨fun ⟨w, hvi⟩ ↦ ?_, fun ⟨hy, hmin⟩ ↦ ?_⟩
    · rcases (P.isFollowerVISol_iff_isMinOn hsymm hstrict).mp hvi with ⟨hyw, hmin_yw⟩
      refine ⟨(P.mem_followerProjY_iff).mpr ⟨w, hyw⟩, isMinOn_iff.mpr fun y' hy' ↦ ?_⟩
      obtain ⟨w', hyw'⟩ := (P.mem_followerProjY_iff).mp hy'
      exact isMinOn_iff.mp hmin_yw (y', w') hyw'
    · obtain ⟨w, hyw⟩ := (P.mem_followerProjY_iff).mp hy
      refine ⟨w, (P.isFollowerVISol_iff_isMinOn hsymm hstrict).mpr ⟨hyw, ?_⟩⟩
      exact isMinOn_iff.mpr fun p hp ↦
        isMinOn_iff.mp hmin p.1 ((P.mem_followerProjY_iff).mpr ⟨p.2, hp⟩)
  have hex : ∃! y : EuclideanSpace ℝ ιY, ∃ w : EuclideanSpace ℝ ιW, P.IsFollowerVISol x y w :=
    ⟨y₀, ⟨w₀, hvi₀⟩, fun y ⟨w, hvi⟩ ↦ P.eq_y_of_isFollowerVISol hstrict hvi hvi₀⟩
  refine ⟨hex, ⟨y₀, (hequiv y₀).mp ⟨w₀, hvi₀⟩, fun y hy ↦ ?_⟩⟩
  rcases (hequiv y).mpr hy with ⟨w, hvi⟩
  exact P.eq_y_of_isFollowerVISol hstrict hvi hvi₀

omit [Fintype ιX] [Fintype ιEq1] in
/-- When `(y, w) ∈ Y(x)` minimizes `radialPotentialPhi` on `Y(x)`, `followerPrimalVal x` equals
`(radialPotentialPhi P.phi y : EReal)`. -/
theorem BilevelSPEProblem.followerPrimalVal_eq_coe_of_isMinOn
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {x : EuclideanSpace ℝ ιX} {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW}
    (hyw : (y, w) ∈ P.followerSet x)
    (hmin : IsMinOn (fun p : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιW ↦
      radialPotentialPhi P.phi p.1) (P.followerSet x) (y, w)) :
    P.followerPrimalVal x = (radialPotentialPhi P.phi y : EReal) := by
  rw [P.followerPrimalVal_def]
  refine le_antisymm (sInf_le ⟨(y, w), hyw, rfl⟩) (le_sInf ?_)
  rintro _ ⟨p, hp, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (isMinOn_iff.mp hmin p hp)

/-- Dual attainment for the follower problem at any leader-feasible `(z, x)` under
`HasSymmetricJacobian`, `IsStrictlyMonotonePhi`, and `HasFollowerVISol`. -/
theorem BilevelSPEProblem.exists_isFollowerDualOptimal_of_isLeaderFeasible
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hsymm : HasSymmetricJacobian P.phi) (hstrict : IsStrictlyMonotonePhi P.phi)
    (hfeas : P.HasFollowerVISol) {z : EuclideanSpace ℝ ιZ} {x : EuclideanSpace ℝ ιX}
    (hzx : P.IsLeaderFeasible z x) :
    ∃ π0 π1 μy θy μw θw, P.IsFollowerDualOptimal x π0 π1 μy θy μw θw := by
  obtain ⟨⟨y, w⟩, hmem⟩ := (P.hasFollowerVISol_iff.mp hfeas) z x hzx
  have hvi : P.IsFollowerVISol x y w := (P.mem_followerVISolSet_iff).mp hmem
  obtain ⟨π0, π1, μy, θy, μw, θw, hkkt⟩ :=
    (P.isFollowerVISol_iff_exists_isFollowerKKT hsymm hstrict).mp hvi
  exact ⟨π0, π1, μy, θy, μw, θw,
    (P.isFollowerDualOptimal_iff_exists_isFollowerKKT hsymm hstrict).mpr ⟨y, w, hkkt⟩⟩

/-- Strong Lagrangian duality and finiteness of the primal optimal value for the follower problem
at any leader-feasible `(z, x)` under `HasSymmetricJacobian`, `IsStrictlyMonotonePhi`, and
`HasFollowerVISol`. -/
theorem BilevelSPEProblem.strongDuality_of_isLeaderFeasible
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hsymm : HasSymmetricJacobian P.phi) (hstrict : IsStrictlyMonotonePhi P.phi)
    (hfeas : P.HasFollowerVISol) {z : EuclideanSpace ℝ ιZ} {x : EuclideanSpace ℝ ιX}
    (hzx : P.IsLeaderFeasible z x) :
    sSup {r : EReal | ∃ π0 π1 μy θy μw θw,
        (∀ i, 0 ≤ μy i) ∧ (∀ j, 0 ≤ μw j) ∧
          IsFiniteBoundMultiplier P.ybar θy ∧ IsFiniteBoundMultiplier P.wbar θw ∧
          r = P.followerDualFun x π0 π1 μy θy μw θw} = P.followerPrimalVal x ∧
      P.followerPrimalVal x ≠ ⊥ ∧ P.followerPrimalVal x ≠ ⊤ := by
  obtain ⟨π0, π1, μy, θy, μw, θw, hopt⟩ :=
    P.exists_isFollowerDualOptimal_of_isLeaderFeasible hsymm hstrict hfeas hzx
  rcases (P.isFollowerDualOptimal_iff).mp hopt with ⟨hμy, hμw, hθy, hθw, y, w, hyw, hmin, hdual⟩
  have hprimal := P.followerPrimalVal_eq_coe_of_isMinOn hyw hmin
  refine ⟨le_antisymm (sSup_le ?_) ?_, ?_, ?_⟩
  · rintro _ ⟨π0', π1', μy', θy', μw', θw', hμy', hμw', hθy', hθw', rfl⟩
    exact P.followerDualFun_le_followerPrimalVal x π0' π1' hμy' hμw' hθy' hθw'
  · rw [hprimal, ← hdual]
    exact le_sSup ⟨π0, π1, μy, θy, μw, θw, hμy, hμw, hθy, hθw, rfl⟩
  · rw [hprimal]; exact EReal.coe_ne_bot _
  · rw [hprimal]; exact EReal.coe_ne_top _

end PolyhedralKKTAndStrongDuality

/-! ### 3. Optimistic Bilevel Equivalence, SOS1, Polyhedrality, and `ParamProgram` Bridge -/

section KKTReformulationAndBridge

variable {ιZ ιX ιEq1 ιY ιW : Type*}

/-- Supremum of `selectionOptVal ψ` over all single-valued equilibrium price selections `ψ` equals
the optimistic bilevel optimal value `bilevelOptVal`. -/
theorem BilevelSPEProblem.iSup_selectionOptVal_eq_bilevelOptVal
    [Fintype ιZ] [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) :
    (⨆ (ψ) (_ : P.IsEquilibriumPriceSelection ψ), P.selectionOptVal ψ) = P.bilevelOptVal := by
  refine le_antisymm (iSup₂_le fun ψ _ ↦ ?_) ?_
  · rw [P.selectionOptVal_def, P.bilevelOptVal_def]
    refine sSup_le fun r hr ↦ ?_
    rcases hr with ⟨z, x, hzx, h0, h1, hopt, rfl⟩
    exact le_sSup ⟨z, x, (ψ x).1, (ψ x).2,
      (P.isOptimisticBilevelFeasible_iff).mpr ⟨hzx, h0, h1, hopt⟩, rfl⟩
  · rw [P.bilevelOptVal_def]
    refine sSup_le fun r hr ↦ ?_
    classical
    rcases hr with ⟨z₀, x₀, π0₀, π1₀, hfeas, rfl⟩
    rcases (P.isOptimisticBilevelFeasible_iff).mp hfeas with ⟨hzx₀, hπ0, hπ1, hopt₀⟩
    let ψ : EuclideanSpace ℝ ιX → EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιEq1 := fun x ↦
      if x = x₀ then (π0₀, π1₀)
      else if h : ∃ π0 π1 μy θy μw θw, P.IsFollowerDualOptimal x π0 π1 μy θy μw θw
      then (h.choose, h.choose_spec.choose) else (0, 0)
    have hψ : P.IsEquilibriumPriceSelection ψ := by
      rw [P.isEquilibriumPriceSelection_def]
      intro z x _ hex
      dsimp only [ψ]
      by_cases hx : x = x₀
      · simp only [hx, ↓reduceIte]; exact hx ▸ hopt₀
      · simp only [hx, ↓reduceIte, dite_eq_left hex]
        exact hex.choose_spec.choose_spec
    have hψ₀ : ψ x₀ = (π0₀, π1₀) := by simp [ψ]
    refine le_iSup₂_of_le ψ hψ ?_
    rw [P.selectionOptVal_def]
    exact le_sSup ⟨z₀, x₀, hzx₀, by simpa [hψ₀] using hπ0, by simpa [hψ₀] using hπ1,
      by simpa [hψ₀] using hopt₀, by simp [hψ₀]⟩

/-- Optimistic bilevel feasibility of `(z, x, π₀, π₁)` coincides with existence of follower
primal-dual variables `(y, w, μ, θ)` satisfying `IsSingleLevelFeasible`. -/
theorem BilevelSPEProblem.isOptimisticBilevelFeasible_iff_exists_isSingleLevelFeasible
    [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hsymm : HasSymmetricJacobian P.phi) (hstrict : IsStrictlyMonotonePhi P.phi)
    {z : EuclideanSpace ℝ ιZ} {x π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1} :
    P.IsOptimisticBilevelFeasible z x π0 π1 ↔
      ∃ y w μy θy μw θw, P.IsSingleLevelFeasible z x y w π0 π1 μy θy μw θw := by
  simp only [P.isOptimisticBilevelFeasible_iff, P.isSingleLevelFeasible_iff,
    P.isFollowerDualOptimal_iff_exists_isFollowerKKT hsymm hstrict]
  exact ⟨fun ⟨hzx, h0, h1, μy, θy, μw, θw, y, w, hkkt⟩ ↦ ⟨y, w, μy, θy, μw, θw, hzx, h0, h1, hkkt⟩,
    fun ⟨y, w, μy, θy, μw, θw, hzx, h0, h1, hkkt⟩ ↦ ⟨hzx, h0, h1, μy, θy, μw, θw, y, w, hkkt⟩⟩

/-- Exactness of the KKT-based single-level reformulation: `kktOptVal = bilevelOptVal` under
`HasSymmetricJacobian` and `IsStrictlyMonotonePhi`. -/
theorem BilevelSPEProblem.kktOptVal_eq_bilevelOptVal
    [Fintype ιZ] [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hsymm : HasSymmetricJacobian P.phi) (hstrict : IsStrictlyMonotonePhi P.phi) :
    P.kktOptVal = P.bilevelOptVal := by
  rw [P.kktOptVal_def, P.bilevelOptVal_def]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq,
    P.isOptimisticBilevelFeasible_iff_exists_isSingleLevelFeasible hsymm hstrict]
  exact ⟨fun ⟨z, x, y, w, π0, π1, μy, θy, μw, θw, h, hr⟩ ↦
      ⟨z, x, π0, π1, ⟨y, w, μy, θy, μw, θw, h⟩, hr⟩,
    fun ⟨z, x, π0, π1, ⟨y, w, μy, θy, μw, θw, h⟩, hr⟩ ↦
      ⟨z, x, y, w, π0, π1, μy, θy, μw, θw, h, hr⟩⟩

/-- Equivalence between orthogonality complementarity slackness in `IsFollowerKKT` and the
coordinatewise SOS1 condition `IsFollowerSOS1`. -/
theorem BilevelSPEProblem.isFollowerKKT_iff_isFollowerSOS1
    [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {x : EuclideanSpace ℝ ιX} {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW}
    {π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1}
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW} :
    P.IsFollowerKKT x y w π0 π1 μy θy μw θw ↔
      P.IsFollowerRelaxedKKT x y w π0 π1 μy θy μw θw ∧ P.IsFollowerSOS1 y w μy θy μw θw := by
  rw [P.isFollowerKKT_iff, P.isFollowerSOS1_iff]
  refine ⟨fun ⟨hrel, hcy, hcty, hcw, hctw⟩ ↦ ⟨hrel, ?_⟩, fun ⟨hrel, hsosY, hsosW⟩ ↦ ⟨hrel, ?_⟩⟩
  · rcases (P.isFollowerRelaxedKKT_iff).mp hrel with ⟨hyw, hμy, hμw, hθy, hθw, -, -⟩
    rcases (P.mem_followerSet_iff).mp hyw with ⟨-, -, hy, hw⟩
    rw [PiLp.inner_apply] at hcy hcw
    have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hμy i) (hy i).1).mp hcy
    have hty0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      upperSlack_mul_nonneg (hy i).2 hθy).mp hcty
    have hw0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hμw j) (hw j).1).mp hcw
    have htw0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      upperSlack_mul_nonneg (hw j).2 hθw).mp hctw
    refine ⟨fun i ↦ ⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩⟩
    · have hi : μy i * y i = 0 := hy0 i (Finset.mem_univ i)
      exact isSOS1Pair_iff.mpr (or_comm.mp (mul_eq_zero.mp hi))
    · exact isSOS1Pair_iff.mpr (mul_eq_zero.mp (hty0 i (Finset.mem_univ i)))
    · have hj : μw j * w j = 0 := hw0 j (Finset.mem_univ j)
      exact isSOS1Pair_iff.mpr (or_comm.mp (mul_eq_zero.mp hj))
    · exact isSOS1Pair_iff.mpr (mul_eq_zero.mp (htw0 j (Finset.mem_univ j)))
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change μy i * y i = 0
      exact mul_eq_zero.mpr (or_comm.mp (isSOS1Pair_iff.mp (hsosY i).1))
    · exact Finset.sum_eq_zero fun i _ ↦ mul_eq_zero.mpr (isSOS1Pair_iff.mp (hsosY i).2)
    · rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      change μw j * w j = 0
      exact mul_eq_zero.mpr (or_comm.mp (isSOS1Pair_iff.mp (hsosW j).1))
    · exact Finset.sum_eq_zero fun j _ ↦ mul_eq_zero.mpr (isSOS1Pair_iff.mp (hsosW j).2)

/-- Ambient product space bundling all primal and dual variables
`((z, x), y, w, π₀, π₁, μ^y, θ^y, μ^w, θ^w)` of the single-level formulations. -/
abbrev SingleLevelSpace (ιZ ιX ιEq1 ιY ιW : Type*) : Type _ :=
  (EuclideanSpace ℝ ιZ × EuclideanSpace ℝ ιX) ×
    EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιW ×
    EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιEq1 ×
    EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιY ×
    EuclideanSpace ℝ ιW × EuclideanSpace ℝ ιW

/-- Bundled feasible set of the exact single-level formulations. -/
def BilevelSPEProblem.singleLevelSet [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) :
    Set (SingleLevelSpace ιZ ιX ιEq1 ιY ιW) :=
  {q | P.IsSingleLevelFeasible q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1
    q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2}

theorem BilevelSPEProblem.singleLevelSet_def [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) :
    P.singleLevelSet =
      {q | P.IsSingleLevelFeasible q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1
        q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2} := by
  simp [singleLevelSet]

@[simp]
theorem BilevelSPEProblem.mem_singleLevelSet_iff
    [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) {q : SingleLevelSpace ιZ ιX ιEq1 ιY ιW} :
    q ∈ P.singleLevelSet ↔
      P.IsSingleLevelFeasible q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1
        q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2 := Iff.rfl

/-- Bundled feasible set of the continuous single-level relaxations. -/
def BilevelSPEProblem.relaxedSingleLevelSet [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) :
    Set (SingleLevelSpace ιZ ιX ιEq1 ιY ιW) :=
  {q | P.IsRelaxedSingleLevelFeasible q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1
    q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2}

theorem BilevelSPEProblem.relaxedSingleLevelSet_def
    [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) :
    P.relaxedSingleLevelSet =
      {q | P.IsRelaxedSingleLevelFeasible q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1
        q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2} := by
  simp [relaxedSingleLevelSet]

@[simp]
theorem BilevelSPEProblem.mem_relaxedSingleLevelSet_iff
    [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) {q : SingleLevelSpace ιZ ιX ιEq1 ιY ιW} :
    q ∈ P.relaxedSingleLevelSet ↔
      P.IsRelaxedSingleLevelFeasible q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1
        q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2 := Iff.rfl

private theorem isConvexPolyhedron_setOf_linear_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {κ : Type*} [Finite κ] (L : κ → V →ₗ[ℝ] ℝ) (b : κ → ℝ) :
    TauCeti.IsConvexPolyhedron {v : V | ∀ k, L k v ≤ b k} := by
  let g : κ → (V →ᴬ[ℝ] ℝ) := fun k ↦
    (L k).toContinuousLinearMap.toContinuousAffineMap - ContinuousAffineMap.const ℝ V (b k)
  have heq : {v : V | ∀ k, L k v ≤ b k} = {v : V | ∀ k, g k v ≤ 0} := by
    ext v; simp [g]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

private theorem isConvexPolyhedron_setOf_linear_eq {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {κ : Type*} [Finite κ] (L : κ → V →ₗ[ℝ] ℝ) (b : κ → ℝ) :
    TauCeti.IsConvexPolyhedron {v : V | ∀ k, L k v = b k} := by
  have heq : {v : V | ∀ k, L k v = b k} =
      {v : V | ∀ k, L k v ≤ b k} ∩ {v : V | ∀ k, (-L k) v ≤ -b k} := by
    ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, LinearMap.neg_apply]
    exact ⟨fun h ↦ ⟨fun k ↦ (h k).le, fun k ↦ neg_le_neg (h k).ge⟩,
      fun ⟨h1, h2⟩ k ↦ le_antisymm (h1 k) (neg_le_neg_iff.mp (h2 k))⟩
  rw [heq]
  exact (isConvexPolyhedron_setOf_linear_le L b).inter
    (isConvexPolyhedron_setOf_linear_le (fun k ↦ -L k) (fun k ↦ -b k))

private def coordL {ι : Type*} (i : ι) : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private theorem coordL_apply {ι : Type*} (i : ι) (v : EuclideanSpace ℝ ι) :
    coordL i v = v i := rfl

private def matRowL {κ ι : Type*} [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ) (k : κ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] ℝ :=
  (coordL k).comp (matVecCLM M).toLinearMap

@[simp]
private theorem matRowL_apply {κ ι : Type*} [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ)
    (k : κ) (v : EuclideanSpace ℝ ι) : matRowL M k v = matVec M v k := by
  simp [matRowL]

/-- When `Φ(y) = R y + r` is affine and `closedLeaderSet` is a convex polyhedron, the continuous
relaxed feasible region `relaxedSingleLevelSet` is a convex polyhedron. -/
theorem BilevelSPEProblem.isConvexPolyhedron_relaxedSingleLevelSet
    [Finite ιZ] [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (R : Matrix ιY ιY ℝ) (r : EuclideanSpace ℝ ιY)
    (hphi : P.phi = fun y ↦ matVec R y + r)
    (hpoly : TauCeti.IsConvexPolyhedron P.closedLeaderSet) :
    TauCeti.IsConvexPolyhedron P.relaxedSingleLevelSet := by
  let _ : Fintype ιZ := Fintype.ofFinite ιZ
  let V := SingleLevelSpace ιZ ιX ιEq1 ιY ιW
  let pZ : V →ₗ[ℝ] EuclideanSpace ℝ ιZ :=
    { toFun := fun q ↦ q.1.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let pX : V →ₗ[ℝ] EuclideanSpace ℝ ιX :=
    { toFun := fun q ↦ q.1.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let pY : V →ₗ[ℝ] EuclideanSpace ℝ ιY :=
    { toFun := fun q ↦ q.2.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let pW : V →ₗ[ℝ] EuclideanSpace ℝ ιW :=
    { toFun := fun q ↦ q.2.2.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let pPi0 : V →ₗ[ℝ] EuclideanSpace ℝ ιX :=
    { toFun := fun q ↦ q.2.2.2.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let pPi1 : V →ₗ[ℝ] EuclideanSpace ℝ ιEq1 :=
    { toFun := fun q ↦ q.2.2.2.2.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let pMuY : V →ₗ[ℝ] EuclideanSpace ℝ ιY :=
    { toFun := fun q ↦ q.2.2.2.2.2.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let pThY : V →ₗ[ℝ] EuclideanSpace ℝ ιY :=
    { toFun := fun q ↦ q.2.2.2.2.2.2.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let pMuW : V →ₗ[ℝ] EuclideanSpace ℝ ιW :=
    { toFun := fun q ↦ q.2.2.2.2.2.2.2.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let pThW : V →ₗ[ℝ] EuclideanSpace ℝ ιW :=
    { toFun := fun q ↦ q.2.2.2.2.2.2.2.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hpY : ∀ q : V, pY q = q.2.1 := fun _ ↦ rfl
  have hpW : ∀ q : V, pW q = q.2.2.1 := fun _ ↦ rfl
  have hpX : ∀ q : V, pX q = q.1.2 := fun _ ↦ rfl
  have hpPi0 : ∀ q : V, pPi0 q = q.2.2.2.1 := fun _ ↦ rfl
  have hpPi1 : ∀ q : V, pPi1 q = q.2.2.2.2.1 := fun _ ↦ rfl
  have hpMuY : ∀ q : V, pMuY q = q.2.2.2.2.2.1 := fun _ ↦ rfl
  have hpThY : ∀ q : V, pThY q = q.2.2.2.2.2.2.1 := fun _ ↦ rfl
  have hpMuW : ∀ q : V, pMuW q = q.2.2.2.2.2.2.2.1 := fun _ ↦ rfl
  have hpThW : ∀ q : V, pThW q = q.2.2.2.2.2.2.2.2 := fun _ ↦ rfl
  let projLead : V →ᴬ[ℝ] (EuclideanSpace ℝ ιZ × EuclideanSpace ℝ ιX) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ιZ × EuclideanSpace ℝ ιX) _).toContinuousAffineMap
  let S0 : Set V := projLead ⁻¹' P.closedLeaderSet
  have hS0 : TauCeti.IsConvexPolyhedron S0 := hpoly.preimage projLead
  let ιLe := (ιZ ⊕ ιZ) ⊕ (ιX ⊕ ιX) ⊕ (ιX ⊕ ιEq1) ⊕
    ((ιY ⊕ ιY) ⊕ (ιW ⊕ ιW)) ⊕ ((ιY ⊕ ιW) ⊕ (ιY ⊕ ιW))
  let LLe : ιLe → V →ₗ[ℝ] ℝ := Sum.elim
    (Sum.elim (fun i ↦ -(coordL i).comp pZ) (fun i ↦ (coordL i).comp pZ))
    (Sum.elim
      (Sum.elim (fun j ↦ -(coordL j).comp pX) (fun j ↦ (coordL j).comp pX))
      (Sum.elim
        (Sum.elim (fun j ↦ -(coordL j).comp pPi0) (fun k ↦ -(coordL k).comp pPi1))
        (Sum.elim
          (Sum.elim
            (Sum.elim (fun i ↦ -(coordL i).comp pY)
              (fun i ↦ (P.ybar i).recTopCoe 0 (fun _ ↦ (coordL i).comp pY)))
            (Sum.elim (fun j ↦ -(coordL j).comp pW)
              (fun j ↦ (P.wbar j).recTopCoe 0 (fun _ ↦ (coordL j).comp pW))))
          (Sum.elim
            (Sum.elim (fun i ↦ -(coordL i).comp pMuY) (fun j ↦ -(coordL j).comp pMuW))
            (Sum.elim (fun i ↦ -(coordL i).comp pThY) (fun j ↦ -(coordL j).comp pThW))))))
  let bLe : ιLe → ℝ := Sum.elim
    (Sum.elim (fun _ ↦ 0) (fun i ↦ P.zbar i))
    (Sum.elim
      (Sum.elim (fun _ ↦ 0) (fun j ↦ P.xbar j))
      (Sum.elim
        (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))
        (Sum.elim
          (Sum.elim
            (Sum.elim (fun _ ↦ 0) (fun i ↦ untopZero (P.ybar i)))
            (Sum.elim (fun _ ↦ 0) (fun j ↦ untopZero (P.wbar j))))
          (Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0)) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))))))
  let ιEq := (ιX ⊕ ιEq1) ⊕ (ιY ⊕ ιW) ⊕ (ιY ⊕ ιW)
  let LEq : ιEq → V →ₗ[ℝ] ℝ := Sum.elim
    (Sum.elim
      (fun j ↦ (matRowL P.G0 j).comp pY + (matRowL P.H0 j).comp pW - (coordL j).comp pX)
      (fun k ↦ (matRowL P.G1 k).comp pY + (matRowL P.H1 k).comp pW))
    (Sum.elim
      (Sum.elim
        (fun i ↦ (P.ybar i).recTopCoe ((coordL i).comp pThY) (fun _ ↦ 0))
        (fun j ↦ (P.wbar j).recTopCoe ((coordL j).comp pThW) (fun _ ↦ 0)))
      (Sum.elim
        (fun i ↦ (matRowL R i).comp pY + (matRowL P.G0ᵀ i).comp pPi0 +
          (matRowL P.G1ᵀ i).comp pPi1 + (coordL i).comp pThY - (coordL i).comp pMuY)
        (fun j ↦ (matRowL P.H0ᵀ j).comp pPi0 + (matRowL P.H1ᵀ j).comp pPi1 +
          (coordL j).comp pThW - (coordL j).comp pMuW)))
  let bEq : ιEq → ℝ := Sum.elim
    (Sum.elim (fun j ↦ P.h0 j) (fun k ↦ P.h1 k))
    (Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0)) (Sum.elim (fun i ↦ -r i) (fun _ ↦ 0)))
  have heq : P.relaxedSingleLevelSet =
      (S0 ∩ {q : V | ∀ k, LLe k q ≤ bLe k}) ∩ {q : V | ∀ k, LEq k q = bEq k} := by
    ext q
    simp only [P.mem_relaxedSingleLevelSet_iff, P.isRelaxedSingleLevelFeasible_iff,
      P.isLeaderRelaxedFeasible_iff, P.isFollowerRelaxedKKT_iff, P.mem_followerSet_iff,
      isFiniteBoundMultiplier_iff, hphi, Set.mem_inter_iff, S0, Set.mem_preimage]
    refine ⟨fun ⟨⟨hq0, hz, hx⟩, hπ0, hπ1, ⟨hf0, hf1, hy, hw⟩, hμy, hμw,
        ⟨hθy0, hθyT⟩, ⟨hθw0, hθwT⟩, hstY, hstW⟩ ↦ ⟨⟨hq0, fun k ↦ ?_⟩, fun k ↦ ?_⟩,
      fun ⟨⟨hq0, hle⟩, heq'⟩ ↦ ?_⟩
    · rcases k with (i | i) | (j | j) | (j | k) | ((i | i) | (j | j)) | ((i | j) | (i | j))
      · exact neg_nonpos.mpr (hz i).1
      · exact (hz i).2
      · exact neg_nonpos.mpr (hx j).1
      · exact (hx j).2
      · exact neg_nonpos.mpr (hπ0 j)
      · exact neg_nonpos.mpr (hπ1 k)
      · exact neg_nonpos.mpr (hy i).1
      · dsimp only [LLe, bLe, Sum.elim_inl, Sum.elim_inr]
        cases hbar : P.ybar i with
        | top => simp
        | coe u =>
          simp only [WithTop.recTopCoe_coe, untopZero_coe]
          exact WithTop.coe_le_coe.mp (hbar ▸ (hy i).2)
      · exact neg_nonpos.mpr (hw j).1
      · dsimp only [LLe, bLe, Sum.elim_inl, Sum.elim_inr]
        cases hbar : P.wbar j with
        | top => simp
        | coe u =>
          simp only [WithTop.recTopCoe_coe, untopZero_coe]
          exact WithTop.coe_le_coe.mp (hbar ▸ (hw j).2)
      · exact neg_nonpos.mpr (hμy i)
      · exact neg_nonpos.mpr (hμw j)
      · exact neg_nonpos.mpr (hθy0 i)
      · exact neg_nonpos.mpr (hθw0 j)
    · rcases k with (j | k) | (i | j) | (i | j)
      · have hj := congrArg (· j) hf0
        simp only [PiLp.sub_apply, PiLp.add_apply] at hj
        simp only [LEq, bEq, Sum.elim_inl, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.comp_apply, matRowL_apply, coordL_apply, hpY, hpW, hpX]
        exact hj
      · have hk := congrArg (· k) hf1
        simp only [PiLp.add_apply] at hk
        simp only [LEq, bEq, Sum.elim_inl, Sum.elim_inr, LinearMap.add_apply,
          LinearMap.comp_apply, matRowL_apply, hpY, hpW]
        exact hk
      · dsimp only [LEq, bEq, Sum.elim_inl, Sum.elim_inr]
        cases hbar : P.ybar i with
        | top => exact hθyT i hbar
        | coe _ => rfl
      · dsimp only [LEq, bEq, Sum.elim_inl, Sum.elim_inr]
        cases hbar : P.wbar j with
        | top => exact hθwT j hbar
        | coe _ => rfl
      · have hi := congrArg (· i) hstY
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply] at hi
        simp only [LEq, bEq, Sum.elim_inl, Sum.elim_inr, LinearMap.sub_apply,
          LinearMap.add_apply, LinearMap.comp_apply, matRowL_apply, coordL_apply, hpY, hpPi0,
          hpPi1, hpMuY, hpThY]
        linarith
      · have hj := congrArg (· j) hstW
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply] at hj
        simp only [LEq, bEq, Sum.elim_inr, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.comp_apply, matRowL_apply, coordL_apply, hpPi0, hpPi1, hpMuW, hpThW]
        linarith
    · refine ⟨⟨hq0, fun i ↦ ⟨neg_nonpos.mp (hle (Sum.inl (Sum.inl i))),
          hle (Sum.inl (Sum.inr i))⟩,
        fun j ↦ ⟨neg_nonpos.mp (hle (Sum.inr (Sum.inl (Sum.inl j)))),
          hle (Sum.inr (Sum.inl (Sum.inr j)))⟩⟩,
        fun j ↦ neg_nonpos.mp (hle (Sum.inr (Sum.inr (Sum.inl (Sum.inl j))))),
        fun k ↦ neg_nonpos.mp (hle (Sum.inr (Sum.inr (Sum.inl (Sum.inr k))))),
        ⟨?_, ?_, fun i ↦ ⟨neg_nonpos.mp
            (hle (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl i))))))), ?_⟩,
          fun j ↦ ⟨neg_nonpos.mp
            (hle (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl j))))))), ?_⟩⟩,
        fun i ↦ neg_nonpos.mp
          (hle (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl i))))))),
        fun j ↦ neg_nonpos.mp
          (hle (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr j))))))),
        ⟨fun i ↦ neg_nonpos.mp
            (hle (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))),
          fun i htop ↦ ?_⟩,
        ⟨fun j ↦ neg_nonpos.mp
            (hle (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))))),
          fun j htop ↦ ?_⟩,
        ?_, ?_⟩
      · ext j
        have hj := heq' (Sum.inl (Sum.inl j))
        simp only [LEq, bEq, Sum.elim_inl, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.comp_apply, matRowL_apply, coordL_apply, hpY, hpW, hpX] at hj
        exact hj
      · ext k
        have hk := heq' (Sum.inl (Sum.inr k))
        simp only [LEq, bEq, Sum.elim_inl, Sum.elim_inr, LinearMap.add_apply,
          LinearMap.comp_apply, matRowL_apply, hpY, hpW] at hk
        exact hk
      · have hi := hle (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr i))))))
        dsimp only [LLe, bLe, Sum.elim_inl, Sum.elim_inr] at hi
        cases hbar : P.ybar i with
        | top => exact le_top
        | coe u =>
          rw [hbar] at hi
          simp only [WithTop.recTopCoe_coe, untopZero_coe, LinearMap.comp_apply, coordL_apply,
            hpY] at hi
          exact WithTop.coe_le_coe.mpr hi
      · have hj := hle (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr j))))))
        dsimp only [LLe, bLe, Sum.elim_inl, Sum.elim_inr] at hj
        cases hbar : P.wbar j with
        | top => exact le_top
        | coe u =>
          rw [hbar] at hj
          simp only [WithTop.recTopCoe_coe, untopZero_coe, LinearMap.comp_apply, coordL_apply,
            hpW] at hj
          exact WithTop.coe_le_coe.mpr hj
      · have hi := heq' (Sum.inr (Sum.inl (Sum.inl i)))
        simpa [LEq, bEq, htop, coordL_apply, hpThY] using hi
      · have hj := heq' (Sum.inr (Sum.inl (Sum.inr j)))
        simpa [LEq, bEq, htop, coordL_apply, hpThW] using hj
      · ext i
        have hi := heq' (Sum.inr (Sum.inr (Sum.inl i)))
        simp only [LEq, bEq, Sum.elim_inl, Sum.elim_inr, LinearMap.sub_apply,
          LinearMap.add_apply, LinearMap.comp_apply, matRowL_apply, coordL_apply, hpY, hpPi0,
          hpPi1, hpMuY, hpThY] at hi
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply]
        linarith
      · ext j
        have hj := heq' (Sum.inr (Sum.inr (Sum.inr j)))
        simp only [LEq, bEq, Sum.elim_inr, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.comp_apply, matRowL_apply, coordL_apply, hpPi0, hpPi1, hpMuW, hpThW] at hj
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply]
        linarith
  rw [heq]
  exact (hS0.inter (isConvexPolyhedron_setOf_linear_le LLe bLe)).inter
    (isConvexPolyhedron_setOf_linear_eq LEq bEq)

/-- Canonical parametric bilevel program `Optimization.Bilevel.ParamProgram` associated with the
convex follower problem of `P`. -/
def BilevelSPEProblem.toParamProgram [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) :
    Optimization.Bilevel.ParamProgram
      (EuclideanSpace ℝ ιZ × EuclideanSpace ℝ ιX)
      (EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιW)
      ((ιY ⊕ ιW) ⊕ (ιY ⊕ ιW))
      (ιX ⊕ ιEq1) where
  upperSet := {zx | P.IsLeaderFeasible zx.1 zx.2}
  obj := fun yw ↦ radialPotentialPhi P.phi yw.1
  ineqCon := Sum.elim
    (Sum.elim (fun i yw ↦ -yw.1 i) (fun j yw ↦ -yw.2 j))
    (Sum.elim
      (fun i yw ↦ (P.ybar i).recTopCoe 0 (fun b ↦ yw.1 i - b))
      (fun j yw ↦ (P.wbar j).recTopCoe 0 (fun b ↦ yw.2 j - b)))
  eqCon := fun zx ↦ Sum.elim
    (fun i yw ↦ (matVec P.G0 yw.1 + matVec P.H0 yw.2 - zx.2 - P.h0) i)
    (fun k yw ↦ (matVec P.G1 yw.1 + matVec P.H1 yw.2 - P.h1) k)

/-- Agreement of `ParamProgram.followerFeasibleSet` with `BilevelSPEProblem.followerSet`. -/
@[simp]
theorem BilevelSPEProblem.toParamProgram_followerFeasibleSet [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (z : EuclideanSpace ℝ ιZ) (x : EuclideanSpace ℝ ιX) :
    P.toParamProgram.followerFeasibleSet (z, x) = P.followerSet x := by
  ext ⟨y, w⟩
  simp only [Optimization.Bilevel.ParamProgram.mem_followerFeasibleSet_iff,
    Optimization.Bilevel.ParamProgram.isFollowerFeasible_iff, P.mem_followerSet_iff,
    toParamProgram, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun ⟨⟨he0, he1⟩, ⟨hly, hlw⟩, huy, huw⟩ ↦ ⟨?_, ?_, fun i ↦ ⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩⟩,
    fun ⟨he0, he1, hy, hw⟩ ↦ ⟨⟨fun i ↦ ?_, fun k ↦ ?_⟩, ⟨fun i ↦ ?_, fun j ↦ ?_⟩,
      fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · ext i; have hi := he0 i; simp only [PiLp.sub_apply] at hi ⊢; linarith
  · ext k; have hk := he1 k; simp only [PiLp.sub_apply] at hk; linarith
  · linarith [hly i]
  · cases hbar : P.ybar i with
    | top => exact le_top
    | coe b =>
      have hi := huy i; simp only [hbar, WithTop.recTopCoe_coe] at hi
      exact WithTop.coe_le_coe.mpr (by linarith)
  · linarith [hlw j]
  · cases hbar : P.wbar j with
    | top => exact le_top
    | coe b =>
      have hj := huw j; simp only [hbar, WithTop.recTopCoe_coe] at hj
      exact WithTop.coe_le_coe.mpr (by linarith)
  · have hi := congrArg (· i) he0; simp only [PiLp.sub_apply] at hi ⊢; linarith
  · have hk := congrArg (· k) he1; simp only [PiLp.sub_apply]; linarith
  · linarith [(hy i).1]
  · linarith [(hw j).1]
  · cases hbar : P.ybar i with
    | top => simp
    | coe b =>
      simp only [WithTop.recTopCoe_coe]
      exact sub_nonpos.mpr (WithTop.coe_le_coe.mp (hbar ▸ (hy i).2))
  · cases hbar : P.wbar j with
    | top => simp
    | coe b =>
      simp only [WithTop.recTopCoe_coe]
      exact sub_nonpos.mpr (WithTop.coe_le_coe.mp (hbar ▸ (hw j).2))

/-- Agreement of `ParamProgram.followerOptVal` with `BilevelSPEProblem.followerPrimalVal`. -/
@[simp]
theorem BilevelSPEProblem.toParamProgram_followerOptVal [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (z : EuclideanSpace ℝ ιZ) (x : EuclideanSpace ℝ ιX) :
    P.toParamProgram.followerOptVal (z, x) = P.followerPrimalVal x := by
  rw [Optimization.Bilevel.ParamProgram.followerOptVal_def, P.toParamProgram_followerFeasibleSet,
    P.followerPrimalVal_def]
  rfl

/-- Agreement of `ParamProgram.lagrangian` with `BilevelSPEProblem.followerLagrangian` on
multipliers satisfying `IsFiniteBoundMultiplier`. -/
theorem BilevelSPEProblem.toParamProgram_lagrangian
    [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (z : EuclideanSpace ℝ ιZ) (x : EuclideanSpace ℝ ιX)
    (y : EuclideanSpace ℝ ιY) (w : EuclideanSpace ℝ ιW)
    (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW}
    (hθy : IsFiniteBoundMultiplier P.ybar θy) (hθw : IsFiniteBoundMultiplier P.wbar θw) :
    P.toParamProgram.lagrangian (z, x) (y, w)
      (Sum.elim (Sum.elim (fun i ↦ μy i) (fun j ↦ μw j))
        (Sum.elim (fun i ↦ θy i) (fun j ↦ θw j)))
      (Sum.elim (fun i ↦ π0 i) (fun k ↦ π1 k)) =
      P.followerLagrangian x y w π0 π1 μy θy μw θw := by
  rw [Optimization.Bilevel.ParamProgram.lagrangian_apply, P.followerLagrangian_def]
  simp only [toParamProgram, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have heq0 : ∑ i : ιX, π0 i * (matVec P.G0 y + matVec P.H0 w - x - P.h0) i =
      ⟪π0, matVec P.G0 y + matVec P.H0 w - x - P.h0⟫_ℝ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have heq1 : ∑ k : ιEq1, π1 k * (matVec P.G1 y + matVec P.H1 w - P.h1) k =
      ⟪π1, matVec P.G1 y + matVec P.H1 w - P.h1⟫_ℝ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hly : ∑ i : ιY, μy i * -y i = -⟪μy, y⟫_ℝ := by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; ring
  have hlw : ∑ j : ιW, μw j * -w j = -⟪μw, w⟫_ℝ := by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; ring
  have huy : ∑ i : ιY, θy i * (P.ybar i).recTopCoe 0 (fun b ↦ y i - b) =
      ∑ i : ιY, θy i * (y i - untopZero (P.ybar i)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      cases hbar : P.ybar i with
      | top => rw [(isFiniteBoundMultiplier_iff.mp hθy).2 i hbar, zero_mul, zero_mul]
      | coe b => simp
  have huw : ∑ j : ιW, θw j * (P.wbar j).recTopCoe 0 (fun b ↦ w j - b) =
      ∑ j : ιW, θw j * (w j - untopZero (P.wbar j)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      cases hbar : P.wbar j with
      | top => rw [(isFiniteBoundMultiplier_iff.mp hθw).2 j hbar, zero_mul, zero_mul]
      | coe b => simp
  rw [heq0, heq1, hly, hlw, huy, huw]
  ring

/-- Agreement of `ParamProgram.dualFun` with `BilevelSPEProblem.followerDualFun` on multipliers
satisfying `IsFiniteBoundMultiplier`. -/
theorem BilevelSPEProblem.toParamProgram_dualFun
    [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (z : EuclideanSpace ℝ ιZ) (x π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW}
    (hθy : IsFiniteBoundMultiplier P.ybar θy) (hθw : IsFiniteBoundMultiplier P.wbar θw) :
    P.toParamProgram.dualFun (z, x)
      (Sum.elim (Sum.elim (fun i ↦ μy i) (fun j ↦ μw j))
        (Sum.elim (fun i ↦ θy i) (fun j ↦ θw j)))
      (Sum.elim (fun i ↦ π0 i) (fun k ↦ π1 k)) =
      P.followerDualFun x π0 π1 μy θy μw θw := by
  rw [Optimization.Bilevel.ParamProgram.dualFun_def, P.followerDualFun_def]
  congr 1; ext r; simp only [Set.mem_range]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, ?_⟩, fun ⟨p, hp⟩ ↦ ⟨p, ?_⟩⟩
  · rwa [P.toParamProgram_lagrangian z x p.1 p.2 π0 π1 hθy hθw] at hp
  · rwa [P.toParamProgram_lagrangian z x p.1 p.2 π0 π1 hθy hθw]

end KKTReformulationAndBridge

end Papers.arxiv_2309_13502
