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

public import Papers.arxiv_2309_13502.FollowerKKT
public import Papers.arxiv_2309_13502.SingleLevelKKT

import Mathlib.Data.EReal.Operations

/-!
# Duality-Based Single-Level Reformulation and Relaxation Dominance (`arXiv:2309.13502v3`)

Closed-form follower Lagrangian dual (Lemma 1), exactness of the duality-based single-level
reformulation (Theorem 1), and dominance of its continuous relaxation over the KKT-based
continuous relaxation (Lemma 2) for Section 3.1 and Section 3.2 of Goyal and Richard
(`arXiv:2309.13502v3`).

## Main declarations

* `Papers.«arxiv-2309.13502».BilevelSPEProblem.followerClosedDualObj`,
  `followerDualFun_eq_bot_of_w_stationarity_ne_zero`, `followerDualFun_eq_closedDualObj`,
  `sSup_followerClosedDualObj_eq_followerPrimalVal`: closed-form follower dual (Lemma 1).
* `Papers.«arxiv-2309.13502».BilevelSPEProblem`
  (`leaderObj_eq_dualFormulationObj_of_isSingleLevelFeasible`, `singleLevelOptimalSet_eq`,
  `dualOptVal_eq_kktOptVal`, `dualOptVal_eq_bilevelOptVal`): exactness of the duality-based
  single-level reformulation (Theorem 1).
* `Papers.«arxiv-2309.13502».BilevelSPEProblem`
  (`dualFormulationObj_le_leaderObj_of_isRelaxedSingleLevelFeasible`,
  `dualRelaxOptVal_le_kktRelaxOptVal`): continuous relaxation dominance (Lemma 2).

## Source correspondence

* `sn-article_normal.tex:595-634` (`eq:LagrDual`, `eq:DualObj-Opt`) ->
  `followerClosedDualObj`, `followerDualFun_eq_bot_of_w_stationarity_ne_zero`,
  `isMinOn_lagrangianY_iff`, `existsUnique_isMinOn_lagrangianY`,
  `followerDualFun_eq_closedDualObj`, `followerDualFun_eq_closedDualObj_of_surjective`,
  `sSup_followerClosedDualObj_eq_followerPrimalVal`
* `sn-article_normal.tex:636-676` (`theorem:SL-Reform2`, `eq:SL-LagrDual`, `eq:LL-Duality`) ->
  `inner_pi0_x_eq_closedDual_of_isSingleLevelFeasible`,
  `leaderObj_eq_mpcc2Obj_of_isSingleLevelFeasible`,
  `leaderObj_eq_dualFormulationObj_of_isSingleLevelFeasible`, `singleLevelOptimalSet_eq`,
  `dualOptVal_eq_kktOptVal`, `dualOptVal_eq_bilevelOptVal`
* `sn-article_normal.tex:696-719` (`eq:LL-WeakDuality`) ->
  `closedDual_le_inner_pi0_x_of_isRelaxedSingleLevelFeasible`,
  `dualFormulationObj_le_leaderObj_of_isRelaxedSingleLevelFeasible`,
  `dualRelaxOptVal_le_kktRelaxOptVal`
-/

public section

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace BigOperators Matrix

namespace Papers.arxiv_2309_13502

/-! ### 4. Closed-Form Follower Dual, Dual Single-Level Reformulation, and Relaxation Bound -/

section DualReformulationAndRelaxation

variable {ιZ ιX ιEq1 ιY ιW : Type*} [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]

/-- Closed-form follower dual objective evaluated via `phiInv P.phi` at
`μ^y - θ^y - G₀ᵀ π₀ - G₁ᵀ π₁`. -/
def BilevelSPEProblem.followerClosedDualObj (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (μy θy : EuclideanSpace ℝ ιY) (θw : EuclideanSpace ℝ ιW) : ℝ :=
  let v := μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1
  let yInv := phiInv P.phi v
  radialPotentialPhi P.phi yInv - ⟪v, yInv⟫_ℝ
    - (∑ j, untopZero (P.wbar j) * θw j) - (∑ i, untopZero (P.ybar i) * θy i)
    - ⟪P.h0, π0⟫_ℝ - ⟪P.h1, π1⟫_ℝ - ⟪π0, x⟫_ℝ

theorem BilevelSPEProblem.followerClosedDualObj_def (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (μy θy : EuclideanSpace ℝ ιY) (θw : EuclideanSpace ℝ ιW) :
    P.followerClosedDualObj x π0 π1 μy θy θw =
      radialPotentialPhi P.phi (phiInv P.phi (μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1))
        - ⟪μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1,
            phiInv P.phi (μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1)⟫_ℝ
        - (∑ j, untopZero (P.wbar j) * θw j) - (∑ i, untopZero (P.ybar i) * θy i)
        - ⟪P.h0, π0⟫_ℝ - ⟪P.h1, π1⟫_ℝ - ⟪π0, x⟫_ℝ := by
  simp [followerClosedDualObj]

@[simp]
theorem BilevelSPEProblem.followerClosedDualObj_apply (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (μy θy : EuclideanSpace ℝ ιY) (θw : EuclideanSpace ℝ ιW) :
    P.followerClosedDualObj x π0 π1 μy θy θw =
      radialPotentialPhi P.phi (phiInv P.phi (μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1))
        - ⟪μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1,
            phiInv P.phi (μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1)⟫_ℝ
        - (∑ j, untopZero (P.wbar j) * θw j) - (∑ i, untopZero (P.ybar i) * θy i)
        - ⟪P.h0, π0⟫_ℝ - ⟪P.h1, π1⟫_ℝ - ⟪π0, x⟫_ℝ := by
  simp [followerClosedDualObj]

/-- When the `w`-stationarity vector `H₀ᵀ π₀ + H₁ᵀ π₁ + θ^w - μ^w` is nonzero, the follower dual
function equals `⊥` (`-∞`). -/
theorem BilevelSPEProblem.followerDualFun_eq_bot_of_w_stationarity_ne_zero
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x : EuclideanSpace ℝ ιX) {π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1}
    (μy θy : EuclideanSpace ℝ ιY) {μw θw : EuclideanSpace ℝ ιW}
    (hne : matVec P.H0ᵀ π0 + matVec P.H1ᵀ π1 + θw - μw ≠ 0) :
    P.followerDualFun x π0 π1 μy θy μw θw = ⊥ := by
  rw [P.followerDualFun_def, sInf_eq_bot]
  intro b hb
  let u := matVec P.H0ᵀ π0 + matVec P.H1ᵀ π1 + θw - μw
  have hu_pos : 0 < ⟪u, u⟫_ℝ :=
    lt_of_le_of_ne real_inner_self_nonneg
      (fun h ↦ hne ((inner_self_eq_zero (𝕜 := ℝ)).mp h.symm))
  cases b with
  | bot => exact absurd rfl hb.ne
  | top => exact ⟨_, Set.mem_range_self (0, 0), EReal.coe_lt_top _⟩
  | coe M =>
    let C := -(∑ j, untopZero (P.wbar j) * θw j) - (∑ i, untopZero (P.ybar i) * θy i)
      - ⟪P.h0, π0⟫_ℝ - ⟪P.h1, π1⟫_ℝ - ⟪π0, x⟫_ℝ
    let t := (M - 1 - C) / ⟪u, u⟫_ℝ
    refine ⟨_, Set.mem_range_self (0, t • u), EReal.coe_lt_coe_iff.mpr ?_⟩
    rw [P.followerLagrangian_eq_split x 0 (t • u), radialPotentialPhi_zero, inner_zero_right,
      add_zero, add_zero, real_inner_smul_right]
    have ht : t * ⟪u, u⟫_ℝ = M - 1 - C := div_mul_cancel₀ (M - 1 - C) hu_pos.ne'
    change C + t * ⟪u, u⟫_ℝ < M
    linarith

omit [Fintype ιW] in
/-- First-order optimality characterization for the `y`-component follower Lagrangian term under
`HasSymmetricJacobian` and `IsStrictlyMonotonePhi`. -/
theorem BilevelSPEProblem.isMinOn_lagrangianY_iff
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hsymm : HasSymmetricJacobian P.phi) (hstrict : IsStrictlyMonotonePhi P.phi)
    (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    (μy θy y : EuclideanSpace ℝ ιY) :
    IsMinOn (fun z ↦ radialPotentialPhi P.phi z +
      ⟪matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy, z⟫_ℝ) Set.univ y ↔
      P.phi y + matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy = 0 := by
  rw [isMinOn_univ_potential_add_inner_iff hsymm hstrict]
  exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [← h]; abel⟩

omit [Fintype ιW] in
/-- Unique global minimization of the `y`-component follower Lagrangian term at
`phiInv P.phi (μ^y - θ^y - G₀ᵀ π₀ - G₁ᵀ π₁)` whenever that vector lies in `Set.range P.phi`. -/
theorem BilevelSPEProblem.existsUnique_isMinOn_lagrangianY
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hsymm : HasSymmetricJacobian P.phi) (hstrict : IsStrictlyMonotonePhi P.phi)
    {π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1} {μy θy : EuclideanSpace ℝ ιY}
    (hrange : μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1 ∈ Set.range P.phi) :
    let yInv := phiInv P.phi (μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1)
    IsMinOn (fun z ↦ radialPotentialPhi P.phi z +
        ⟪matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy, z⟫_ℝ) Set.univ yInv ∧
      ∀ y, IsMinOn (fun z ↦ radialPotentialPhi P.phi z +
        ⟪matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy, z⟫_ℝ) Set.univ y → y = yInv := by
  intro yInv
  have hphi_yInv : P.phi yInv = μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1 :=
    apply_phiInv_of_mem_range hrange
  refine ⟨(P.isMinOn_lagrangianY_iff hsymm hstrict π0 π1 μy θy yInv).mpr
    (by rw [hphi_yInv]; abel), fun y hy ↦ hstrict.injective ?_⟩
  have hy0 := (P.isMinOn_lagrangianY_iff hsymm hstrict π0 π1 μy θy y).mp hy
  rw [hphi_yInv]
  calc P.phi y = (P.phi y + matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy) +
        (μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1) := by abel
    _ = μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1 := by rw [hy0, zero_add]

/-- Closed-form evaluation of `followerDualFun` when `w`-stationarity holds and
`μ^y - θ^y - G₀ᵀ π₀ - G₁ᵀ π₁ ∈ Set.range P.phi`. -/
theorem BilevelSPEProblem.followerDualFun_eq_closedDualObj
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hsymm : HasSymmetricJacobian P.phi) (hstrict : IsStrictlyMonotonePhi P.phi)
    (x : EuclideanSpace ℝ ιX)
    {π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1}
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW}
    (hw : matVec P.H0ᵀ π0 + matVec P.H1ᵀ π1 + θw - μw = 0)
    (hrange : μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1 ∈ Set.range P.phi) :
    P.followerDualFun x π0 π1 μy θy μw θw =
      (P.followerClosedDualObj x π0 π1 μy θy θw : EReal) := by
  let v := μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1
  let yInv := phiInv P.phi v
  have hmin := (P.existsUnique_isMinOn_lagrangianY hsymm hstrict hrange).1
  have hLag_yInv : P.followerLagrangian x yInv 0 π0 π1 μy θy μw θw =
      P.followerClosedDualObj x π0 π1 μy θy θw := by
    rw [P.followerLagrangian_eq_split x yInv 0, hw, inner_zero_left,
      P.followerClosedDualObj_apply]
    have hv_neg : matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy = -v := by simp only [v]; abel
    rw [hv_neg, inner_neg_left]
    change _ = radialPotentialPhi P.phi yInv - ⟪v, yInv⟫_ℝ - _ - _ - _ - _ - _
    ring
  rw [P.followerDualFun_def, ← hLag_yInv]
  refine le_antisymm (sInf_le (Set.mem_range_self (yInv, 0))) (le_sInf ?_)
  intro _ hmem
  rcases hmem with ⟨⟨y, w⟩, rfl⟩
  rw [EReal.coe_le_coe_iff, P.followerLagrangian_eq_split x yInv 0,
    P.followerLagrangian_eq_split x y w, hw, inner_zero_left, inner_zero_left]
  have hy_le : radialPotentialPhi P.phi yInv +
      ⟪matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy, yInv⟫_ℝ ≤
      radialPotentialPhi P.phi y +
      ⟪matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy, y⟫_ℝ :=
    isMinOn_iff.mp hmin y (Set.mem_univ y)
  linarith

/-- Specialization of `followerDualFun_eq_closedDualObj` when `Φ` is globally surjective. -/
theorem BilevelSPEProblem.followerDualFun_eq_closedDualObj_of_surjective
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hsymm : HasSymmetricJacobian P.phi) (hstrict : IsStrictlyMonotonePhi P.phi)
    (hsurj : Function.Surjective P.phi) (x : EuclideanSpace ℝ ιX)
    {π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1}
    (μy θy : EuclideanSpace ℝ ιY) {μw θw : EuclideanSpace ℝ ιW}
    (hw : matVec P.H0ᵀ π0 + matVec P.H1ᵀ π1 + θw - μw = 0) :
    P.followerDualFun x π0 π1 μy θy μw θw =
      (P.followerClosedDualObj x π0 π1 μy θy θw : EReal) :=
  P.followerDualFun_eq_closedDualObj hsymm hstrict x hw (hsurj _)

/-- Strong duality between the closed-form follower dual program and `followerPrimalVal x` at any
leader-feasible `(z, x)`. -/
theorem BilevelSPEProblem.sSup_followerClosedDualObj_eq_followerPrimalVal
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hsymm : HasSymmetricJacobian P.phi) (hstrict : IsStrictlyMonotonePhi P.phi)
    (hfeas : P.HasFollowerVISol) {z : EuclideanSpace ℝ ιZ} {x : EuclideanSpace ℝ ιX}
    (hzx : P.IsLeaderFeasible z x) :
    sSup {r : EReal | ∃ π0 π1 μy θy μw θw,
        matVec P.H0ᵀ π0 + matVec P.H1ᵀ π1 + θw - μw = 0 ∧
          (∀ i, 0 ≤ μy i) ∧ (∀ j, 0 ≤ μw j) ∧
          IsFiniteBoundMultiplier P.ybar θy ∧ IsFiniteBoundMultiplier P.wbar θw ∧
          μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1 ∈ Set.range P.phi ∧
          r = (P.followerClosedDualObj x π0 π1 μy θy θw : EReal)} = P.followerPrimalVal x := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨π0, π1, μy, θy, μw, θw, hw, hμy, hμw, hθy, hθw, hrange, rfl⟩
    rw [← P.followerDualFun_eq_closedDualObj hsymm hstrict x hw hrange]
    exact P.followerDualFun_le_followerPrimalVal x π0 π1 hμy hμw hθy hθw
  · obtain ⟨⟨y, w⟩, hmem⟩ := (P.hasFollowerVISol_iff.mp hfeas) z x hzx
    have hvi : P.IsFollowerVISol x y w := (P.mem_followerVISolSet_iff).mp hmem
    rcases (P.isFollowerVISol_iff_isMinOn hsymm hstrict).mp hvi with ⟨hyw, hmin⟩
    obtain ⟨π0, π1, μy, θy, μw, θw, hkkt⟩ := P.exists_isFollowerKKT_of_isMinOn hyw hmin hsymm
    rcases (P.isFollowerKKT_iff).mp hkkt with ⟨hrel, -, -, -, -⟩
    rcases (P.isFollowerRelaxedKKT_iff).mp hrel with ⟨-, hμy, hμw, hθy, hθw, hstatY, hstatW⟩
    have hrange : μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1 ∈ Set.range P.phi :=
      ⟨y, by calc P.phi y = (P.phi y + matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy) +
              (μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1) := by abel
        _ = μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1 := by rw [hstatY, zero_add]⟩
    have hprimal := P.followerPrimalVal_eq_coe_of_isMinOn hyw hmin
    have hdual := followerDualFun_eq_of_isFollowerKKT P hsymm hstrict hkkt
    rw [P.followerDualFun_eq_closedDualObj hsymm hstrict x hstatW hrange] at hdual
    rw [hprimal, ← hdual]
    exact le_sSup ⟨π0, π1, μy, θy, μw, θw, hstatW, hμy, hμw, hθy, hθw, hrange, rfl⟩

/-- Strong-duality identity for the bilinear leader revenue term `⟪π₀, x⟫_ℝ` at any exact
single-level feasible point under `HasSymmetricJacobian` and `IsStrictlyMonotonePhi`. -/
theorem BilevelSPEProblem.inner_pi0_x_eq_closedDual_of_isSingleLevelFeasible
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hsymm : HasSymmetricJacobian P.phi) (hstrict : IsStrictlyMonotonePhi P.phi)
    {z : EuclideanSpace ℝ ιZ} {x : EuclideanSpace ℝ ιX}
    {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW}
    {π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1}
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW}
    (hfeas : P.IsSingleLevelFeasible z x y w π0 π1 μy θy μw θw) :
    let v := μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1
    ⟪π0, x⟫_ℝ =
      radialPotentialPhi P.phi (phiInv P.phi v) - ⟪v, phiInv P.phi v⟫_ℝ
        - (∑ j, untopZero (P.wbar j) * θw j) - (∑ i, untopZero (P.ybar i) * θy i)
        - ⟪P.h0, π0⟫_ℝ - ⟪P.h1, π1⟫_ℝ - radialPotentialPhi P.phi y := by
  intro v
  rcases (P.isSingleLevelFeasible_iff).mp hfeas with ⟨-, -, -, hkkt⟩
  rcases (P.isFollowerKKT_iff).mp hkkt with ⟨hrel, -, -, -, -⟩
  rcases (P.isFollowerRelaxedKKT_iff).mp hrel with ⟨-, -, -, -, -, hstatY, hstatW⟩
  have hrange : v ∈ Set.range P.phi :=
    ⟨y, by simp only [v]; calc P.phi y = (P.phi y + matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy) +
            (μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1) := by abel
      _ = μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1 := by rw [hstatY, zero_add]⟩
  have h1 := followerDualFun_eq_of_isFollowerKKT P hsymm hstrict hkkt
  rw [P.followerDualFun_eq_closedDualObj hsymm hstrict x hstatW hrange] at h1
  have h2 : P.followerClosedDualObj x π0 π1 μy θy θw = radialPotentialPhi P.phi y :=
    EReal.coe_eq_coe_iff.mp h1
  rw [P.followerClosedDualObj_apply] at h2
  change radialPotentialPhi P.phi (phiInv P.phi v) - ⟪v, phiInv P.phi v⟫_ℝ - _ - _ - _ - _ - _ = _
    at h2
  linarith

/-- Intermediate strong-duality substitution for `leaderObj` prior to applying `y`-stationarity. -/
theorem BilevelSPEProblem.leaderObj_eq_mpcc2Obj_of_isSingleLevelFeasible
    [Fintype ιZ]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hsymm : HasSymmetricJacobian P.phi) (hstrict : IsStrictlyMonotonePhi P.phi)
    {z : EuclideanSpace ℝ ιZ} {x : EuclideanSpace ℝ ιX}
    {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW}
    {π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1}
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW}
    (hfeas : P.IsSingleLevelFeasible z x y w π0 π1 μy θy μw θw) :
    let v := μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1
    P.leaderObj z x π0 =
      radialPotentialPhi P.phi (phiInv P.phi v) - ⟪v, phiInv P.phi v⟫_ℝ
        - radialPotentialPhi P.phi y
        - (∑ j, untopZero (P.wbar j) * θw j) - (∑ i, untopZero (P.ybar i) * θy i)
        - ⟪P.h0, π0⟫_ℝ - ⟪P.h1, π1⟫_ℝ - ⟪P.cx, x⟫_ℝ - ⟪P.cz, z⟫_ℝ := by
  intro v
  have hpi := P.inner_pi0_x_eq_closedDual_of_isSingleLevelFeasible hsymm hstrict hfeas
  dsimp only at hpi
  rw [P.leaderObj_apply, hpi]
  ring

/-- Exact equality of `leaderObj` and `dualFormulationObj` at every single-level feasible point. -/
theorem BilevelSPEProblem.leaderObj_eq_dualFormulationObj_of_isSingleLevelFeasible
    [Fintype ιZ]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {z : EuclideanSpace ℝ ιZ} {x : EuclideanSpace ℝ ιX}
    {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW}
    {π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1}
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW}
    (hfeas : P.IsSingleLevelFeasible z x y w π0 π1 μy θy μw θw) :
    P.leaderObj z x π0 = P.dualFormulationObj z x y π0 π1 θy θw := by
  rcases (P.isSingleLevelFeasible_iff).mp hfeas with ⟨-, -, -, hkkt⟩
  rcases (P.isFollowerKKT_iff).mp hkkt with ⟨hrel, hcy, hcty, hcw, hctw⟩
  have hdiff := P.leaderObj_sub_dualFormulationObj_of_isFollowerRelaxedKKT z hrel
  rw [hcy, hcty, hcw, hctw] at hdiff
  linarith

/-- Identical global optimal solution sets of the KKT-based and duality-based single-level
formulations over their common feasible region `singleLevelSet`. -/
theorem BilevelSPEProblem.singleLevelOptimalSet_eq [Fintype ιZ]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) :
    {q ∈ P.singleLevelSet |
        IsMaxOn (fun q' : SingleLevelSpace ιZ ιX ιEq1 ιY ιW ↦
          P.leaderObj q'.1.1 q'.1.2 q'.2.2.2.1) P.singleLevelSet q} =
      {q ∈ P.singleLevelSet |
        IsMaxOn (fun q' : SingleLevelSpace ιZ ιX ιEq1 ιY ιW ↦
          P.dualFormulationObj q'.1.1 q'.1.2 q'.2.1 q'.2.2.2.1 q'.2.2.2.2.1
            q'.2.2.2.2.2.2.1 q'.2.2.2.2.2.2.2.2) P.singleLevelSet q} := by
  ext q
  simp only [Set.mem_sep_iff, isMaxOn_iff]
  refine and_congr_right fun hq ↦ forall₂_congr fun q' hq' ↦ ?_
  rw [P.leaderObj_eq_dualFormulationObj_of_isSingleLevelFeasible
      ((P.mem_singleLevelSet_iff).mp hq),
    P.leaderObj_eq_dualFormulationObj_of_isSingleLevelFeasible
      ((P.mem_singleLevelSet_iff).mp hq')]

/-- Exact optimal-value equivalence between the duality-based and KKT-based single-level
formulations: `dualOptVal = kktOptVal`. -/
theorem BilevelSPEProblem.dualOptVal_eq_kktOptVal [Fintype ιZ]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) :
    P.dualOptVal = P.kktOptVal := by
  rw [P.dualOptVal_def, P.kktOptVal_def]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun z ↦ exists_congr fun x ↦ exists_congr fun y ↦ exists_congr fun w ↦
    exists_congr fun π0 ↦ exists_congr fun π1 ↦ exists_congr fun μy ↦ exists_congr fun θy ↦
    exists_congr fun μw ↦ exists_congr fun θw ↦ and_congr_right fun hfeas ↦ ?_
  rw [P.leaderObj_eq_dualFormulationObj_of_isSingleLevelFeasible hfeas]

/-- Exact optimal-value equivalence between the duality-based single-level formulation and the
optimistic bilevel program under `HasSymmetricJacobian` and `IsStrictlyMonotonePhi`. -/
theorem BilevelSPEProblem.dualOptVal_eq_bilevelOptVal [Fintype ιZ]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hsymm : HasSymmetricJacobian P.phi) (hstrict : IsStrictlyMonotonePhi P.phi) :
    P.dualOptVal = P.bilevelOptVal :=
  P.dualOptVal_eq_kktOptVal.trans (P.kktOptVal_eq_bilevelOptVal hsymm hstrict)

/-- Weak-duality lower bound on the bilinear leader revenue term `⟪π₀, x⟫_ℝ` at any relaxed
single-level feasible point under `HasSymmetricJacobian` and `IsStrictlyMonotonePhi`. -/
theorem BilevelSPEProblem.closedDual_le_inner_pi0_x_of_isRelaxedSingleLevelFeasible
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hsymm : HasSymmetricJacobian P.phi) (hstrict : IsStrictlyMonotonePhi P.phi)
    {z : EuclideanSpace ℝ ιZ} {x : EuclideanSpace ℝ ιX}
    {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW}
    {π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1}
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW}
    (hfeas : P.IsRelaxedSingleLevelFeasible z x y w π0 π1 μy θy μw θw) :
    let v := μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1
    radialPotentialPhi P.phi (phiInv P.phi v) - ⟪v, phiInv P.phi v⟫_ℝ
        - (∑ j, untopZero (P.wbar j) * θw j) - (∑ i, untopZero (P.ybar i) * θy i)
        - ⟪P.h0, π0⟫_ℝ - ⟪P.h1, π1⟫_ℝ - radialPotentialPhi P.phi y ≤ ⟪π0, x⟫_ℝ := by
  intro v
  rcases (P.isRelaxedSingleLevelFeasible_iff).mp hfeas with ⟨-, -, -, hrel⟩
  rcases (P.isFollowerRelaxedKKT_iff).mp hrel with ⟨hyw, hμy, hμw, hθy, hθw, hstatY, hstatW⟩
  have hrange : v ∈ Set.range P.phi :=
    ⟨y, by simp only [v]; calc P.phi y = (P.phi y + matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy) +
            (μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1) := by abel
      _ = μy - θy - matVec P.G0ᵀ π0 - matVec P.G1ᵀ π1 := by rw [hstatY, zero_add]⟩
  have hwd := P.followerDualFun_le_of_mem_followerSet π0 π1 hyw hμy hμw hθy hθw
  rw [P.followerDualFun_eq_closedDualObj hsymm hstrict x hstatW hrange,
    EReal.coe_le_coe_iff, P.followerClosedDualObj_apply] at hwd
  change radialPotentialPhi P.phi (phiInv P.phi v) - ⟪v, phiInv P.phi v⟫_ℝ - _ - _ - _ - _ - _ ≤ _
    at hwd
  linarith

/-- Pointwise dominance of `leaderObj` over `dualFormulationObj` at every relaxed single-level
feasible point. -/
theorem BilevelSPEProblem.dualFormulationObj_le_leaderObj_of_isRelaxedSingleLevelFeasible
    [Fintype ιZ]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {z : EuclideanSpace ℝ ιZ} {x : EuclideanSpace ℝ ιX}
    {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW}
    {π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1}
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW}
    (hfeas : P.IsRelaxedSingleLevelFeasible z x y w π0 π1 μy θy μw θw) :
    P.dualFormulationObj z x y π0 π1 θy θw ≤ P.leaderObj z x π0 := by
  rcases (P.isRelaxedSingleLevelFeasible_iff).mp hfeas with ⟨-, -, -, hrel⟩
  have hdiff := P.leaderObj_sub_dualFormulationObj_of_isFollowerRelaxedKKT z hrel
  rcases P.slack_terms_nonneg_of_isFollowerRelaxedKKT hrel with ⟨hs1, hs2, hs3, hs4⟩
  linarith

/-- The duality-based continuous relaxation provides an upper bound no weaker than the KKT-based
continuous relaxation: `dualRelaxOptVal ≤ kktRelaxOptVal`. -/
theorem BilevelSPEProblem.dualRelaxOptVal_le_kktRelaxOptVal [Fintype ιZ]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW) :
    P.dualRelaxOptVal ≤ P.kktRelaxOptVal := by
  rw [P.dualRelaxOptVal_def, P.kktRelaxOptVal_def]
  refine sSup_le ?_
  rintro _ ⟨z, x, y, w, π0, π1, μy, θy, μw, θw, hfeas, rfl⟩
  refine le_trans (EReal.coe_le_coe_iff.mpr
    (P.dualFormulationObj_le_leaderObj_of_isRelaxedSingleLevelFeasible hfeas)) ?_
  exact le_sSup ⟨z, x, y, w, π0, π1, μy, θy, μw, θw, hfeas, rfl⟩

end DualReformulationAndRelaxation

end Papers.arxiv_2309_13502
