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

public import Papers.arxiv_2309_13502.Defs

import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Data.EReal.Operations
import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Follower Weak Duality and Polyhedral KKT Characterization (`arXiv:2309.13502v1`)

Follower Lagrangian weak duality, exact four-term complementarity slack decomposition, and
polyhedral Abadie–Farkas KKT necessity and sufficiency for the follower variational inequality and
Lagrangian dual optimality in Section 2 and Section 3 of Goyal and Richard (`arXiv:2309.13502v1`).

## Main declarations

* `Papers.«arxiv-2309.13502».BilevelSPEProblem.followerLagrangian_le_of_mem_followerSet`,
  `followerDualFun_le_of_mem_followerSet`, `followerDualFun_le_followerPrimalVal`,
  `leaderObj_sub_dualFormulationObj_of_isFollowerRelaxedKKT`: follower weak duality and slackness.
* `Papers.«arxiv-2309.13502».BilevelSPEProblem.exists_isFollowerKKT_of_isMinOn`,
  `isFollowerVISol_iff_exists_isFollowerKKT`, `isFollowerDualOptimal_iff_exists_isFollowerKKT`:
  polyhedral KKT necessity and sufficiency for the follower VI and dual optimality.

## Source correspondence

* `sn-article_normal.tex:531-555` (`eq:SL-MPCC`) ->
  `exists_isFollowerKKT_of_isMinOn`, `isFollowerVISol_iff_exists_isFollowerKKT`,
  `isFollowerDualOptimal_iff_exists_isFollowerKKT`
* `sn-article_normal.tex:595-676` (`eq:LagrDual`, `theorem:SL-Reform2`) ->
  `followerLagrangian_le_of_mem_followerSet`, `followerDualFun_le_followerPrimalVal`,
  `leaderObj_sub_dualFormulationObj_of_isFollowerRelaxedKKT`
-/

public section

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace BigOperators Matrix

namespace Papers.arxiv_2309_13502

/-! ### 1. Weak Duality and Objective Slack Identity -/

section WeakDualityAndSlack

variable {ιZ ιX ιEq1 ιY ιW : Type*}

/-- Nonnegativity of upper-bound complementarity slackness for a finite-bound multiplier. -/
theorem upperSlack_mul_nonneg {ι : Type*} {ubar : ι → WithTop ℝ}
    {θ : EuclideanSpace ℝ ι} {r : ℝ} {i : ι}
    (hr : (r : WithTop ℝ) ≤ ubar i) (hθ : IsFiniteBoundMultiplier ubar θ) :
    0 ≤ (untopZero (ubar i) - r) * θ i := by
  rcases isFiniteBoundMultiplier_iff.mp hθ with ⟨hθ_nn, hθ_top⟩
  by_cases htop : ubar i = ⊤
  · rw [hθ_top i htop, mul_zero]
  · exact mul_nonneg (sub_nonneg_of_le_withTop htop hr) (hθ_nn i)

private theorem mul_sub_untopZero_nonpos {ι : Type*} {ubar : ι → WithTop ℝ}
    {θ : EuclideanSpace ℝ ι} {r : ℝ} {i : ι}
    (hr : (r : WithTop ℝ) ≤ ubar i) (hθ : IsFiniteBoundMultiplier ubar θ) :
    θ i * (r - untopZero (ubar i)) ≤ 0 := by
  have h := upperSlack_mul_nonneg hr hθ
  linarith

private theorem inner_nonneg_of_coord_nonneg {ι : Type*} [Fintype ι]
    {u v : EuclideanSpace ℝ ι} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    0 ≤ ⟪u, v⟫_ℝ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (hu i)

/-- At any primal-feasible `(y, w) ∈ Y(x)` and nonnegative dual multipliers `(μ, θ)` vanishing on
infinite upper bounds, the follower Lagrangian lower-bounds `radialPotentialPhi`. -/
theorem BilevelSPEProblem.followerLagrangian_le_of_mem_followerSet
    [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {x : EuclideanSpace ℝ ιX} {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW}
    (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW}
    (hyw : (y, w) ∈ P.followerSet x)
    (hμy : ∀ i, 0 ≤ μy i) (hμw : ∀ j, 0 ≤ μw j)
    (hθy : IsFiniteBoundMultiplier P.ybar θy) (hθw : IsFiniteBoundMultiplier P.wbar θw) :
    P.followerLagrangian x y w π0 π1 μy θy μw θw ≤ radialPotentialPhi P.phi y := by
  rcases (P.mem_followerSet_iff).mp hyw with ⟨heq0, heq1, hy, hw⟩
  have h0 : matVec P.G0 y + matVec P.H0 w - x - P.h0 = 0 := sub_eq_zero.mpr heq0
  have h1 : matVec P.G1 y + matVec P.H1 w - P.h1 = 0 := sub_eq_zero.mpr heq1
  have hμy_y : 0 ≤ ⟪μy, y⟫_ℝ := inner_nonneg_of_coord_nonneg hμy (fun i ↦ (hy i).1)
  have hμw_w : 0 ≤ ⟪μw, w⟫_ℝ := inner_nonneg_of_coord_nonneg hμw (fun j ↦ (hw j).1)
  have hθy_sum : ∑ i, θy i * (y i - untopZero (P.ybar i)) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_sub_untopZero_nonpos (hy i).2 hθy
  have hθw_sum : ∑ j, θw j * (w j - untopZero (P.wbar j)) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_sub_untopZero_nonpos (hw j).2 hθw
  rw [P.followerLagrangian_def, h0, h1, inner_zero_right, inner_zero_right]
  linarith

/-- Pointwise follower weak duality: `followerDualFun` lower-bounds `radialPotentialPhi` at every
follower-feasible `(y, w) ∈ Y(x)`. -/
theorem BilevelSPEProblem.followerDualFun_le_of_mem_followerSet
    [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {x : EuclideanSpace ℝ ιX} {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW}
    (π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW}
    (hyw : (y, w) ∈ P.followerSet x)
    (hμy : ∀ i, 0 ≤ μy i) (hμw : ∀ j, 0 ≤ μw j)
    (hθy : IsFiniteBoundMultiplier P.ybar θy) (hθw : IsFiniteBoundMultiplier P.wbar θw) :
    P.followerDualFun x π0 π1 μy θy μw θw ≤ (radialPotentialPhi P.phi y : EReal) := by
  rw [P.followerDualFun_def]
  exact (sInf_le (Set.mem_range_self (y, w))).trans (EReal.coe_le_coe_iff.mpr
    (P.followerLagrangian_le_of_mem_followerSet π0 π1 hyw hμy hμw hθy hθw))

/-- Follower weak duality in `EReal`: `followerDualFun` never exceeds `followerPrimalVal`. -/
theorem BilevelSPEProblem.followerDualFun_le_followerPrimalVal
    [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (x π0 : EuclideanSpace ℝ ιX) (π1 : EuclideanSpace ℝ ιEq1)
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW}
    (hμy : ∀ i, 0 ≤ μy i) (hμw : ∀ j, 0 ≤ μw j)
    (hθy : IsFiniteBoundMultiplier P.ybar θy) (hθw : IsFiniteBoundMultiplier P.wbar θw) :
    P.followerDualFun x π0 π1 μy θy μw θw ≤ P.followerPrimalVal x := by
  rw [P.followerPrimalVal_def, le_sInf_iff]
  intro _ hmem
  rcases hmem with ⟨⟨y, w⟩, hyw, rfl⟩
  exact P.followerDualFun_le_of_mem_followerSet π0 π1 hyw hμy hμw hθy hθw

/-- At any tuple satisfying `IsFollowerRelaxedKKT`, the difference between `leaderObj` and
`dualFormulationObj` equals the sum of the four nonnegative complementarity slackness inner
products. -/
theorem BilevelSPEProblem.leaderObj_sub_dualFormulationObj_of_isFollowerRelaxedKKT
    [Fintype ιZ] [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (z : EuclideanSpace ℝ ιZ)
    {x : EuclideanSpace ℝ ιX} {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW}
    {π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1}
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW}
    (hkkt : P.IsFollowerRelaxedKKT x y w π0 π1 μy θy μw θw) :
    P.leaderObj z x π0 - P.dualFormulationObj z x y π0 π1 θy θw =
      ⟪y, μy⟫_ℝ + (∑ i, (untopZero (P.ybar i) - y i) * θy i) +
        ⟪w, μw⟫_ℝ + (∑ j, (untopZero (P.wbar j) - w j) * θw j) := by
  rcases (P.isFollowerRelaxedKKT_iff).mp hkkt with ⟨hyw, -, -, -, -, hstatY, hstatW⟩
  rcases (P.mem_followerSet_iff).mp hyw with ⟨heq0, heq1, -, -⟩
  have hx_eq : x = matVec P.G0 y + matVec P.H0 w - P.h0 := by rw [← heq0]; abel
  have hpi0 : ⟪π0, x⟫_ℝ + ⟪P.h0, π0⟫_ℝ =
      ⟪matVec P.G0ᵀ π0, y⟫_ℝ + ⟪matVec P.H0ᵀ π0, w⟫_ℝ := by
    rw [hx_eq, inner_sub_right, inner_add_right, inner_matVec_right, inner_matVec_right,
      real_inner_comm π0 P.h0]
    ring
  have hpi1 : ⟪P.h1, π1⟫_ℝ = ⟪matVec P.G1ᵀ π1, y⟫_ℝ + ⟪matVec P.H1ᵀ π1, w⟫_ℝ := by
    rw [← heq1, real_inner_comm π1, inner_add_right, inner_matVec_right, inner_matVec_right]
  have hy_st : ⟪P.phi y, y⟫_ℝ + ⟪matVec P.G0ᵀ π0, y⟫_ℝ + ⟪matVec P.G1ᵀ π1, y⟫_ℝ =
      ⟪y, μy⟫_ℝ - ⟪θy, y⟫_ℝ := by
    have h0 : ⟪P.phi y + matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy, y⟫_ℝ = 0 := by
      rw [hstatY, inner_zero_left]
    rw [inner_sub_left, inner_add_left, inner_add_left, inner_add_left,
      real_inner_comm y μy] at h0
    linarith
  have hw_st : ⟪matVec P.H0ᵀ π0, w⟫_ℝ + ⟪matVec P.H1ᵀ π1, w⟫_ℝ =
      ⟪w, μw⟫_ℝ - ⟪θw, w⟫_ℝ := by
    have h0 : ⟪matVec P.H0ᵀ π0 + matVec P.H1ᵀ π1 + θw - μw, w⟫_ℝ = 0 := by
      rw [hstatW, inner_zero_left]
    rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_comm w μw] at h0
    linarith
  have hy_sum : ∑ i, (untopZero (P.ybar i) - y i) * θy i =
      (∑ i, untopZero (P.ybar i) * θy i) - ⟪θy, y⟫_ℝ := by
    simp only [sub_mul, Finset.sum_sub_distrib, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hw_sum : ∑ j, (untopZero (P.wbar j) - w j) * θw j =
      (∑ j, untopZero (P.wbar j) * θw j) - ⟪θw, w⟫_ℝ := by
    simp only [sub_mul, Finset.sum_sub_distrib, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [P.leaderObj_apply, P.dualFormulationObj_apply, hy_sum, hw_sum]
  linarith

/-- Nonnegativity of each of the four complementarity slackness terms at any `IsFollowerRelaxedKKT`
point. -/
theorem BilevelSPEProblem.slack_terms_nonneg_of_isFollowerRelaxedKKT
    [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {x : EuclideanSpace ℝ ιX} {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW}
    {π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1}
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW}
    (hkkt : P.IsFollowerRelaxedKKT x y w π0 π1 μy θy μw θw) :
    0 ≤ ⟪y, μy⟫_ℝ ∧
      0 ≤ (∑ i, (untopZero (P.ybar i) - y i) * θy i) ∧
      0 ≤ ⟪w, μw⟫_ℝ ∧
      0 ≤ (∑ j, (untopZero (P.wbar j) - w j) * θw j) := by
  rcases (P.isFollowerRelaxedKKT_iff).mp hkkt with ⟨hyw, hμy, hμw, hθy, hθw, -, -⟩
  rcases (P.mem_followerSet_iff).mp hyw with ⟨-, -, hy, hw⟩
  exact ⟨inner_nonneg_of_coord_nonneg (fun i ↦ (hy i).1) hμy,
    Finset.sum_nonneg fun i _ ↦ upperSlack_mul_nonneg (hy i).2 hθy,
    inner_nonneg_of_coord_nonneg (fun j ↦ (hw j).1) hμw,
    Finset.sum_nonneg fun j _ ↦ upperSlack_mul_nonneg (hw j).2 hθw⟩

end WeakDualityAndSlack

/-! ### 2. Polyhedral KKT Necessity and Sufficiency, Primal Uniqueness, and Strong Duality -/

section PolyhedralKKTAndStrongDuality

variable {ιZ ιX ιEq1 ιY ιW : Type*} [Fintype ιX] [Fintype ιEq1] [Fintype ιY] [Fintype ιW]

private theorem inner_toLp_piSingle_one {ι : Type*} [DecidableEq ι] [Fintype ι]
    (i : ι) (v : EuclideanSpace ℝ ι) :
    ⟪WithLp.toLp 2 (Pi.single i (1 : ℝ)), v⟫_ℝ = v i := by
  rw [PiLp.inner_apply]; simp [Pi.single_apply]

private theorem eq_zero_of_forall_inner_sub_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (x₀ : E) (h : ∀ y ∈ (Set.univ : Set E), 0 ≤ ⟪u, y - x₀⟫_ℝ) :
    u = 0 := by
  have h0 := h (x₀ - u) (Set.mem_univ _)
  rw [sub_sub_cancel_left, inner_neg_right, Left.nonneg_neg_iff] at h0
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (le_antisymm h0 real_inner_self_nonneg)

/-- Polyhedral Abadie–Farkas KKT necessity for the follower optimization problem: every minimizer
`(y, w)` of `radialPotentialPhi` on `Y(x)` under `HasSymmetricJacobian` admits KKT multipliers. -/
theorem BilevelSPEProblem.exists_isFollowerKKT_of_isMinOn
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    {x : EuclideanSpace ℝ ιX} {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW}
    (hyw : (y, w) ∈ P.followerSet x)
    (hmin : IsMinOn (fun p : EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιW ↦
      radialPotentialPhi P.phi p.1) (P.followerSet x) (y, w))
    (hsymm : HasSymmetricJacobian P.phi) :
    ∃ π0 π1 μy θy μw θw, P.IsFollowerKKT x y w π0 π1 μy θy μw θw := by
  classical
  let E := WithLp 2 (EuclideanSpace ℝ ιY × EuclideanSpace ℝ ιW)
  have _ : FiniteDimensional ℝ E :=
    FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℝ _).toLinearMap
      (WithLp.linearEquiv 2 ℝ _).injective
  let eX : ιX → EuclideanSpace ℝ ιX := fun i ↦ WithLp.toLp 2 (Pi.single i 1)
  let e1 : ιEq1 → EuclideanSpace ℝ ιEq1 := fun k ↦ WithLp.toLp 2 (Pi.single k 1)
  let eY : ιY → EuclideanSpace ℝ ιY := fun i ↦ WithLp.toLp 2 (Pi.single i 1)
  let eW : ιW → EuclideanSpace ℝ ιW := fun j ↦ WithLp.toLp 2 (Pi.single j 1)
  let ιCon := (ιX ⊕ ιX) ⊕ (ιEq1 ⊕ ιEq1) ⊕ (ιY ⊕ ιW) ⊕ (ιY ⊕ ιW)
  let c0 : ιX → E := fun i ↦ WithLp.toLp 2 (matVec P.G0ᵀ (eX i), matVec P.H0ᵀ (eX i))
  let c1 : ιEq1 → E := fun k ↦ WithLp.toLp 2 (matVec P.G1ᵀ (e1 k), matVec P.H1ᵀ (e1 k))
  let cuY : ιY → E := fun i ↦ (P.ybar i).recTopCoe 0 (fun _ ↦ WithLp.toLp 2 (eY i, 0))
  let cuW : ιW → E := fun j ↦ (P.wbar j).recTopCoe 0 (fun _ ↦ WithLp.toLp 2 (0, eW j))
  let c : ιCon → E := Sum.elim (Sum.elim c0 (fun i ↦ -c0 i))
    (Sum.elim (Sum.elim c1 (fun k ↦ -c1 k))
      (Sum.elim (Sum.elim (fun i ↦ WithLp.toLp 2 (-eY i, 0)) (fun j ↦ WithLp.toLp 2 (0, -eW j)))
        (Sum.elim cuY cuW)))
  let d : ιCon → ℝ := Sum.elim (Sum.elim (fun i ↦ x i + P.h0 i) (fun i ↦ -(x i + P.h0 i)))
    (Sum.elim (Sum.elim (fun k ↦ P.h1 k) (fun k ↦ -P.h1 k))
      (Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))
        (Sum.elim (fun i ↦ untopZero (P.ybar i)) (fun j ↦ untopZero (P.wbar j)))))
  have hc0_inner : ∀ (i : ιX) (p : E), ⟪c0 i, p⟫_ℝ =
      (matVec P.G0 p.fst + matVec P.H0 p.snd) i := fun i p ↦ by
    rw [WithLp.prod_inner_apply]
    change ⟪matVec P.G0ᵀ (eX i), p.fst⟫_ℝ + ⟪matVec P.H0ᵀ (eX i), p.snd⟫_ℝ = _
    rw [← inner_matVec_right, ← inner_matVec_right, inner_toLp_piSingle_one,
      inner_toLp_piSingle_one, PiLp.add_apply]
  have hc1_inner : ∀ (k : ιEq1) (p : E), ⟪c1 k, p⟫_ℝ =
      (matVec P.G1 p.fst + matVec P.H1 p.snd) k := fun k p ↦ by
    rw [WithLp.prod_inner_apply]
    change ⟪matVec P.G1ᵀ (e1 k), p.fst⟫_ℝ + ⟪matVec P.H1ᵀ (e1 k), p.snd⟫_ℝ = _
    rw [← inner_matVec_right, ← inner_matVec_right, inner_toLp_piSingle_one,
      inner_toLp_piSingle_one, PiLp.add_apply]
  have hmem_iff : ∀ p : E, p ∈ (Set.univ : Set E) ∩ {q | ∀ k : ιCon, ⟪c k, q⟫_ℝ ≤ d k} ↔
      (p.fst, p.snd) ∈ P.followerSet x := fun p ↦ by
    simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_ofPred_eq, P.mem_followerSet_iff]
    refine ⟨fun hk ↦ ⟨?_, ?_, fun i ↦ ⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩⟩, fun ⟨h0, h1, hy, hw⟩ k ↦ ?_⟩
    · ext i
      have hle := hk (Sum.inl (Sum.inl i)); have hge := hk (Sum.inl (Sum.inr i))
      simp only [c, d, Sum.elim_inl, Sum.elim_inr, inner_neg_left, hc0_inner] at hle hge
      simp only [PiLp.sub_apply]; linarith
    · ext k
      have hle := hk (Sum.inr (Sum.inl (Sum.inl k)))
      have hge := hk (Sum.inr (Sum.inl (Sum.inr k)))
      simp only [c, d, Sum.elim_inl, Sum.elim_inr, inner_neg_left, hc1_inner] at hle hge; linarith
    · have hle := hk (Sum.inr (Sum.inr (Sum.inl (Sum.inl i))))
      simp only [c, d, Sum.elim_inl, Sum.elim_inr] at hle
      rw [WithLp.prod_inner_apply] at hle
      change ⟪-eY i, p.fst⟫_ℝ + ⟪(0 : EuclideanSpace ℝ ιW), p.snd⟫_ℝ ≤ 0 at hle
      rw [inner_neg_left, inner_toLp_piSingle_one, inner_zero_left, add_zero] at hle; linarith
    · have hle := hk (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
      simp only [c, d, Sum.elim_inl, Sum.elim_inr] at hle
      cases hbar : P.ybar i with
      | top => exact le_top
      | coe b =>
        simp only [cuY, hbar, WithTop.recTopCoe_coe, untopZero_coe] at hle
        rw [WithLp.prod_inner_apply] at hle
        change ⟪eY i, p.fst⟫_ℝ + ⟪(0 : EuclideanSpace ℝ ιW), p.snd⟫_ℝ ≤ b at hle
        rw [inner_toLp_piSingle_one, inner_zero_left, add_zero] at hle
        exact WithTop.coe_le_coe.mpr hle
    · have hle := hk (Sum.inr (Sum.inr (Sum.inl (Sum.inr j))))
      simp only [c, d, Sum.elim_inl, Sum.elim_inr] at hle
      rw [WithLp.prod_inner_apply] at hle
      change ⟪(0 : EuclideanSpace ℝ ιY), p.fst⟫_ℝ + ⟪-eW j, p.snd⟫_ℝ ≤ 0 at hle
      rw [inner_zero_left, zero_add, inner_neg_left, inner_toLp_piSingle_one] at hle; linarith
    · have hle := hk (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))
      simp only [c, d, Sum.elim_inr] at hle
      cases hbar : P.wbar j with
      | top => exact le_top
      | coe b =>
        simp only [cuW, hbar, WithTop.recTopCoe_coe, untopZero_coe] at hle
        rw [WithLp.prod_inner_apply] at hle
        change ⟪(0 : EuclideanSpace ℝ ιY), p.fst⟫_ℝ + ⟪eW j, p.snd⟫_ℝ ≤ b at hle
        rw [inner_zero_left, zero_add, inner_toLp_piSingle_one] at hle
        exact WithTop.coe_le_coe.mpr hle
    · rcases k with (i | i) | (k | k) | (i | j) | (i | j)
      · simp only [c, d, Sum.elim_inl, hc0_inner]
        have hi := congrArg (· i) h0; simp only [PiLp.sub_apply] at hi; linarith
      · simp only [c, d, Sum.elim_inl, Sum.elim_inr, inner_neg_left, hc0_inner]
        have hi := congrArg (· i) h0; simp only [PiLp.sub_apply] at hi; linarith
      · simp only [c, d, Sum.elim_inl, Sum.elim_inr, hc1_inner]
        have hk' := congrArg (· k) h1; linarith
      · simp only [c, d, Sum.elim_inl, Sum.elim_inr, inner_neg_left, hc1_inner]
        have hk' := congrArg (· k) h1; linarith
      · simp only [c, d, Sum.elim_inl, Sum.elim_inr]; rw [WithLp.prod_inner_apply]
        change ⟪-eY i, p.fst⟫_ℝ + ⟪(0 : EuclideanSpace ℝ ιW), p.snd⟫_ℝ ≤ 0
        rw [inner_neg_left, inner_toLp_piSingle_one, inner_zero_left, add_zero]
        linarith [(hy i).1]
      · simp only [c, d, Sum.elim_inl, Sum.elim_inr]; rw [WithLp.prod_inner_apply]
        change ⟪(0 : EuclideanSpace ℝ ιY), p.fst⟫_ℝ + ⟪-eW j, p.snd⟫_ℝ ≤ 0
        rw [inner_zero_left, zero_add, inner_neg_left, inner_toLp_piSingle_one]
        linarith [(hw j).1]
      · simp only [c, d, Sum.elim_inl, Sum.elim_inr]
        cases hbar : P.ybar i with
        | top => simp [cuY, hbar]
        | coe b =>
          simp only [cuY, hbar, WithTop.recTopCoe_coe, untopZero_coe]; rw [WithLp.prod_inner_apply]
          change ⟪eY i, p.fst⟫_ℝ + ⟪(0 : EuclideanSpace ℝ ιW), p.snd⟫_ℝ ≤ b
          rw [inner_toLp_piSingle_one, inner_zero_left, add_zero]
          exact WithTop.coe_le_coe.mp (hbar ▸ (hy i).2)
      · simp only [c, d, Sum.elim_inr]
        cases hbar : P.wbar j with
        | top => simp [cuW, hbar]
        | coe b =>
          simp only [cuW, hbar, WithTop.recTopCoe_coe, untopZero_coe]; rw [WithLp.prod_inner_apply]
          change ⟪(0 : EuclideanSpace ℝ ιY), p.fst⟫_ℝ + ⟪eW j, p.snd⟫_ℝ ≤ b
          rw [inner_zero_left, zero_add, inner_toLp_piSingle_one]
          exact WithTop.coe_le_coe.mp (hbar ▸ (hw j).2)
  let p0 : E := WithLp.toLp 2 (y, w)
  let g0 : E := WithLp.toLp 2 (P.phi y, 0)
  let F : E → ℝ := fun p ↦ radialPotentialPhi P.phi p.fst
  have hp0 : p0 ∈ (Set.univ : Set E) ∩ {q | ∀ k : ιCon, ⟪c k, q⟫_ℝ ≤ d k} :=
    (hmem_iff p0).mpr hyw
  have hminE : IsLocalMinOn F ((Set.univ : Set E) ∩ {q | ∀ k : ιCon, ⟪c k, q⟫_ℝ ≤ d k}) p0 :=
    IsMinOn.isLocalMinOn fun p hp ↦ isMinOn_iff.mp hmin (p.fst, p.snd) ((hmem_iff p).mp hp)
  have hgradE : HasGradientAt F g0 p0 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hf1 := (hasFDerivAt_radialPotentialPhi hsymm y).comp p0
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ ιY) (EuclideanSpace ℝ ιW)).hasFDerivAt
    refine hf1.congr_fderiv ?_
    ext v
    rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
    change ⟪P.phi y, v.fst⟫_ℝ = ⟪P.phi y, v.fst⟫_ℝ + ⟪(0 : EuclideanSpace ℝ ιW), v.snd⟫_ℝ
    rw [inner_zero_left, add_zero]
  obtain ⟨m, hm_nn, hm_comp, hm_vi, -⟩ :=
    VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron
      TauCeti.isConvexPolyhedron_univ c d hp0 hminE hgradE
  have hstatE : g0 + ∑ k : ιCon, m k • c k = 0 := eq_zero_of_forall_inner_sub_nonneg p0 hm_vi
  let π0 : EuclideanSpace ℝ ιX :=
    WithLp.toLp 2 (fun i ↦ m (Sum.inl (Sum.inl i)) - m (Sum.inl (Sum.inr i)))
  let π1 : EuclideanSpace ℝ ιEq1 :=
    WithLp.toLp 2 (fun k ↦ m (Sum.inr (Sum.inl (Sum.inl k))) - m (Sum.inr (Sum.inl (Sum.inr k))))
  let μy : EuclideanSpace ℝ ιY :=
    WithLp.toLp 2 (fun i ↦ m (Sum.inr (Sum.inr (Sum.inl (Sum.inl i)))))
  let μw : EuclideanSpace ℝ ιW :=
    WithLp.toLp 2 (fun j ↦ m (Sum.inr (Sum.inr (Sum.inl (Sum.inr j)))))
  let θy : EuclideanSpace ℝ ιY :=
    WithLp.toLp 2 (fun i ↦ (P.ybar i).recTopCoe 0
      (fun _ ↦ m (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))
  let θw : EuclideanSpace ℝ ιW :=
    WithLp.toLp 2 (fun j ↦ (P.wbar j).recTopCoe 0
      (fun _ ↦ m (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))))
  have hinner_zero : ∀ q : E, ⟪g0, q⟫_ℝ + ∑ k : ιCon, m k * ⟪c k, q⟫_ℝ = 0 := fun q ↦ by
    have h0 : ⟪g0 + ∑ k : ιCon, m k • c k, q⟫_ℝ = 0 := by rw [hstatE, inner_zero_left]
    rw [inner_add_left, sum_inner] at h0
    simpa only [real_inner_smul_left] using h0
  have hcuY : ∀ (i : ιY) (q : E),
      m (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) * ⟪cuY i, q⟫_ℝ = θy i * q.fst i := fun i q ↦ by
    cases hbar : P.ybar i with
    | top => simp [cuY, θy, hbar]
    | coe b =>
      simp only [cuY, θy, hbar, WithTop.recTopCoe_coe]; rw [WithLp.prod_inner_apply]
      change m _ * (⟪eY i, q.fst⟫_ℝ + ⟪(0 : EuclideanSpace ℝ ιW), q.snd⟫_ℝ) = m _ * q.fst i
      rw [inner_toLp_piSingle_one, inner_zero_left, add_zero]
  have hcuW : ∀ (j : ιW) (q : E),
      m (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) * ⟪cuW j, q⟫_ℝ = θw j * q.snd j := fun j q ↦ by
    cases hbar : P.wbar j with
    | top => simp [cuW, θw, hbar]
    | coe b =>
      simp only [cuW, θw, hbar, WithTop.recTopCoe_coe]; rw [WithLp.prod_inner_apply]
      change m _ * (⟪(0 : EuclideanSpace ℝ ιY), q.fst⟫_ℝ + ⟪eW j, q.snd⟫_ℝ) = m _ * q.snd j
      rw [inner_zero_left, zero_add, inner_toLp_piSingle_one]
  refine ⟨π0, π1, μy, θy, μw, θw, (P.isFollowerKKT_iff).mpr
    ⟨(P.isFollowerRelaxedKKT_iff).mpr ⟨hyw, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro i; exact hm_nn _
  · intro j; exact hm_nn _
  · refine isFiniteBoundMultiplier_iff.mpr ⟨fun i ↦ ?_, fun i htop ↦ ?_⟩
    · cases hbar : P.ybar i with
      | top => simp [θy, hbar]
      | coe _ => simp only [θy, hbar, WithTop.recTopCoe_coe]; exact hm_nn _
    · simp [θy, htop]
  · refine isFiniteBoundMultiplier_iff.mpr ⟨fun j ↦ ?_, fun j htop ↦ ?_⟩
    · cases hbar : P.wbar j with
      | top => simp [θw, hbar]
      | coe _ => simp only [θw, hbar, WithTop.recTopCoe_coe]; exact hm_nn _
    · simp [θw, htop]
  · refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    let u := P.phi y + matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy
    let qu : E := WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ ιW))
    have hq := hinner_zero qu
    dsimp only [ιCon] at hq
    simp only [Fintype.sum_sum_type, c, Sum.elim_inl, Sum.elim_inr, inner_neg_left,
      hc0_inner, hc1_inner, hcuY, hcuW] at hq
    have hqu_fst : qu.fst = u := rfl
    have hqu_snd : qu.snd = 0 := rfl
    have hg0_u : ⟪g0, qu⟫_ℝ = ⟪P.phi y, u⟫_ℝ := by
      rw [WithLp.prod_inner_apply]
      change ⟪P.phi y, u⟫_ℝ + ⟪(0 : EuclideanSpace ℝ ιW), 0⟫_ℝ = _
      rw [inner_zero_left, add_zero]
    have h0_u : (∑ i : ιX, m (Sum.inl (Sum.inl i)) * (matVec P.G0 qu.fst + matVec P.H0 qu.snd) i) +
        (∑ i : ιX, m (Sum.inl (Sum.inr i)) * -((matVec P.G0 qu.fst + matVec P.H0 qu.snd) i)) =
        ⟪matVec P.G0ᵀ π0, u⟫_ℝ := by
      rw [hqu_fst, hqu_snd, ← inner_matVec_right, PiLp.inner_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [matVec_zero, add_zero, RCLike.inner_apply, conj_trivial, π0]; ring
    have h1_u : (∑ k : ιEq1, m (Sum.inr (Sum.inl (Sum.inl k))) *
          (matVec P.G1 qu.fst + matVec P.H1 qu.snd) k) +
        (∑ k : ιEq1, m (Sum.inr (Sum.inl (Sum.inr k))) *
          -((matVec P.G1 qu.fst + matVec P.H1 qu.snd) k)) =
        ⟪matVec P.G1ᵀ π1, u⟫_ℝ := by
      rw [hqu_fst, hqu_snd, ← inner_matVec_right, PiLp.inner_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [matVec_zero, add_zero, RCLike.inner_apply, conj_trivial, π1]; ring
    have hμy_u : ∑ i : ιY, m (Sum.inr (Sum.inr (Sum.inl (Sum.inl i)))) *
        ⟪WithLp.toLp 2 (-eY i, (0 : EuclideanSpace ℝ ιW)), qu⟫_ℝ = -⟪μy, u⟫_ℝ := by
      rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [WithLp.prod_inner_apply]
      change m _ * (⟪-eY i, u⟫_ℝ + ⟪(0 : EuclideanSpace ℝ ιW), 0⟫_ℝ) = -(u i * μy i)
      rw [inner_neg_left, inner_toLp_piSingle_one, inner_zero_left, add_zero]; ring
    have hμw_u : ∑ j : ιW, m (Sum.inr (Sum.inr (Sum.inl (Sum.inr j)))) *
        ⟪WithLp.toLp 2 ((0 : EuclideanSpace ℝ ιY), -eW j), qu⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [WithLp.prod_inner_apply]
        change m _ * (⟪(0 : EuclideanSpace ℝ ιY), u⟫_ℝ + ⟪-eW j, 0⟫_ℝ) = 0
        rw [inner_zero_left, inner_zero_right, add_zero, mul_zero]
    have hθy_u : ∑ i : ιY, θy i * qu.fst i = ⟪θy, u⟫_ℝ := by
      rw [hqu_fst, PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hθw_u : ∑ j : ιW, θw j * qu.snd j = 0 := by
      rw [hqu_snd]; exact Finset.sum_eq_zero fun j _ ↦ mul_zero _
    rw [hg0_u, h0_u, h1_u, hμy_u, hμw_u, hθy_u, hθw_u] at hq
    have hu_exp : ⟪u, u⟫_ℝ = ⟪P.phi y, u⟫_ℝ + ⟪matVec P.G0ᵀ π0, u⟫_ℝ +
        ⟪matVec P.G1ᵀ π1, u⟫_ℝ + ⟪θy, u⟫_ℝ - ⟪μy, u⟫_ℝ := by
      change ⟪P.phi y + matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy, u⟫_ℝ = _
      rw [inner_sub_left, inner_add_left, inner_add_left, inner_add_left]
    linarith
  · refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    let v := matVec P.H0ᵀ π0 + matVec P.H1ᵀ π1 + θw - μw
    let qv : E := WithLp.toLp 2 ((0 : EuclideanSpace ℝ ιY), v)
    have hq := hinner_zero qv
    dsimp only [ιCon] at hq
    simp only [Fintype.sum_sum_type, c, Sum.elim_inl, Sum.elim_inr, inner_neg_left,
      hc0_inner, hc1_inner, hcuY, hcuW] at hq
    have hqv_fst : qv.fst = 0 := rfl
    have hqv_snd : qv.snd = v := rfl
    have hg0_v : ⟪g0, qv⟫_ℝ = 0 := by
      rw [WithLp.prod_inner_apply]
      change ⟪P.phi y, 0⟫_ℝ + ⟪(0 : EuclideanSpace ℝ ιW), v⟫_ℝ = 0
      rw [inner_zero_right, inner_zero_left, add_zero]
    have h0_v : (∑ i : ιX, m (Sum.inl (Sum.inl i)) * (matVec P.G0 qv.fst + matVec P.H0 qv.snd) i) +
        (∑ i : ιX, m (Sum.inl (Sum.inr i)) * -((matVec P.G0 qv.fst + matVec P.H0 qv.snd) i)) =
        ⟪matVec P.H0ᵀ π0, v⟫_ℝ := by
      rw [hqv_fst, hqv_snd, ← inner_matVec_right, PiLp.inner_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [matVec_zero, zero_add, RCLike.inner_apply, conj_trivial, π0]; ring
    have h1_v : (∑ k : ιEq1, m (Sum.inr (Sum.inl (Sum.inl k))) *
          (matVec P.G1 qv.fst + matVec P.H1 qv.snd) k) +
        (∑ k : ιEq1, m (Sum.inr (Sum.inl (Sum.inr k))) *
          -((matVec P.G1 qv.fst + matVec P.H1 qv.snd) k)) =
        ⟪matVec P.H1ᵀ π1, v⟫_ℝ := by
      rw [hqv_fst, hqv_snd, ← inner_matVec_right, PiLp.inner_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [matVec_zero, zero_add, RCLike.inner_apply, conj_trivial, π1]; ring
    have hμy_v : ∑ i : ιY, m (Sum.inr (Sum.inr (Sum.inl (Sum.inl i)))) *
        ⟪WithLp.toLp 2 (-eY i, (0 : EuclideanSpace ℝ ιW)), qv⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [WithLp.prod_inner_apply]
        change m _ * (⟪-eY i, 0⟫_ℝ + ⟪(0 : EuclideanSpace ℝ ιW), v⟫_ℝ) = 0
        rw [inner_zero_right, inner_zero_left, add_zero, mul_zero]
    have hμw_v : ∑ j : ιW, m (Sum.inr (Sum.inr (Sum.inl (Sum.inr j)))) *
        ⟪WithLp.toLp 2 ((0 : EuclideanSpace ℝ ιY), -eW j), qv⟫_ℝ = -⟪μw, v⟫_ℝ := by
      rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [WithLp.prod_inner_apply]
      change m _ * (⟪(0 : EuclideanSpace ℝ ιY), 0⟫_ℝ + ⟪-eW j, v⟫_ℝ) = -(v j * μw j)
      rw [inner_zero_left, zero_add, inner_neg_left, inner_toLp_piSingle_one]; ring
    have hθy_v : ∑ i : ιY, θy i * qv.fst i = 0 := by
      rw [hqv_fst]; exact Finset.sum_eq_zero fun i _ ↦ mul_zero _
    have hθw_v : ∑ j : ιW, θw j * qv.snd j = ⟪θw, v⟫_ℝ := by
      rw [hqv_snd, PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hg0_v, h0_v, h1_v, hμy_v, hμw_v, hθy_v, hθw_v] at hq
    have hv_exp : ⟪v, v⟫_ℝ = ⟪matVec P.H0ᵀ π0, v⟫_ℝ + ⟪matVec P.H1ᵀ π1, v⟫_ℝ +
        ⟪θw, v⟫_ℝ - ⟪μw, v⟫_ℝ := by
      change ⟪matVec P.H0ᵀ π0 + matVec P.H1ᵀ π1 + θw - μw, v⟫_ℝ = _
      rw [inner_sub_left, inner_add_left, inner_add_left]
    linarith
  · rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hc := hm_comp (Sum.inr (Sum.inr (Sum.inl (Sum.inl i))))
    simp only [c, d, Sum.elim_inl, Sum.elim_inr] at hc; rw [WithLp.prod_inner_apply] at hc
    change μy i * ((⟪-eY i, y⟫_ℝ + ⟪(0 : EuclideanSpace ℝ ιW), w⟫_ℝ) - 0) = 0 at hc
    rw [inner_neg_left, inner_toLp_piSingle_one, inner_zero_left, add_zero, sub_zero] at hc
    simp only [RCLike.inner_apply, conj_trivial]; linarith
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    cases hbar : P.ybar i with
    | top => simp [θy, hbar]
    | coe b =>
      have hc := hm_comp (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
      simp only [c, d, Sum.elim_inl, Sum.elim_inr, cuY, hbar, WithTop.recTopCoe_coe,
        untopZero_coe] at hc
      rw [WithLp.prod_inner_apply] at hc
      change m (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) *
          ((⟪eY i, y⟫_ℝ + ⟪(0 : EuclideanSpace ℝ ιW), w⟫_ℝ) - b) = 0 at hc
      rw [inner_toLp_piSingle_one, inner_zero_left, add_zero] at hc
      have hθ : θy i = m (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) := by simp [θy, hbar]
      rw [untopZero_coe, hθ]; linarith
  · rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hc := hm_comp (Sum.inr (Sum.inr (Sum.inl (Sum.inr j))))
    simp only [c, d, Sum.elim_inl, Sum.elim_inr] at hc; rw [WithLp.prod_inner_apply] at hc
    change μw j * ((⟪(0 : EuclideanSpace ℝ ιY), y⟫_ℝ + ⟪-eW j, w⟫_ℝ) - 0) = 0 at hc
    rw [inner_zero_left, zero_add, inner_neg_left, inner_toLp_piSingle_one, sub_zero] at hc
    simp only [RCLike.inner_apply, conj_trivial]; linarith
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    cases hbar : P.wbar j with
    | top => simp [θw, hbar]
    | coe b =>
      have hc := hm_comp (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))
      simp only [c, d, Sum.elim_inr, cuW, hbar, WithTop.recTopCoe_coe, untopZero_coe] at hc
      rw [WithLp.prod_inner_apply] at hc
      change m (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) *
          ((⟪(0 : EuclideanSpace ℝ ιY), y⟫_ℝ + ⟪eW j, w⟫_ℝ) - b) = 0 at hc
      rw [inner_zero_left, zero_add, inner_toLp_piSingle_one] at hc
      have hθ : θw j = m (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) := by simp [θw, hbar]
      rw [untopZero_coe, hθ]; linarith

omit [Fintype ιX] [Fintype ιEq1] [Fintype ιW] in
/-- Unconstrained minimization of `radialPotentialPhi Φ y + ⟪u, y⟫` equals `Φ y₀ + u = 0`. -/
theorem isMinOn_univ_potential_add_inner_iff
    {Φ : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιY}
    (hsymm : HasSymmetricJacobian Φ) (hstrict : IsStrictlyMonotonePhi Φ)
    (u y₀ : EuclideanSpace ℝ ιY) :
    IsMinOn (fun y ↦ radialPotentialPhi Φ y + ⟪u, y⟫_ℝ) Set.univ y₀ ↔ Φ y₀ + u = 0 := by
  have hconv : ConvexOn ℝ Set.univ (fun y ↦ radialPotentialPhi Φ y + ⟪u, y⟫_ℝ) :=
    (convexOn_radialPotentialPhi hsymm hstrict).add
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ιY) u).toLinearMap.convexOn convex_univ)
  have hgrad : HasGradientAt (fun y ↦ radialPotentialPhi Φ y + ⟪u, y⟫_ℝ) (Φ y₀ + u) y₀ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hasFDerivAt_radialPotentialPhi hsymm y₀).add
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ιY) u).hasFDerivAt
  rw [GameTheory.isMinOn_iff_isVariationalInequalitySol_of_convexOn (g := fun y ↦ Φ y + u)
    hconv (Set.mem_univ y₀) hgrad, GameTheory.isVariationalInequalitySol_iff]
  refine ⟨fun ⟨_, hvi⟩ ↦ eq_zero_of_forall_inner_sub_nonneg y₀ hvi,
    fun h0 ↦ ⟨Set.mem_univ y₀, fun y _ ↦ by rw [h0, inner_zero_left]⟩⟩

/-- At any follower KKT point, `followerDualFun` equals the primal potential value. -/
theorem followerDualFun_eq_of_isFollowerKKT
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hsymm : HasSymmetricJacobian P.phi) (hstrict : IsStrictlyMonotonePhi P.phi)
    {x : EuclideanSpace ℝ ιX} {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW}
    {π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1}
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW}
    (hkkt : P.IsFollowerKKT x y w π0 π1 μy θy μw θw) :
    P.followerDualFun x π0 π1 μy θy μw θw = (radialPotentialPhi P.phi y : EReal) := by
  rcases (P.isFollowerKKT_iff).mp hkkt with ⟨hrel, hcy, hcty, hcw, hctw⟩
  rcases (P.isFollowerRelaxedKKT_iff).mp hrel with ⟨hyw, hμy, hμw, hθy, hθw, hstatY, hstatW⟩
  rcases (P.mem_followerSet_iff).mp hyw with ⟨heq0, heq1, -, -⟩
  have hLag_eq : P.followerLagrangian x y w π0 π1 μy θy μw θw = radialPotentialPhi P.phi y := by
    have h0 : matVec P.G0 y + matVec P.H0 w - x - P.h0 = 0 := sub_eq_zero.mpr heq0
    have h1 : matVec P.G1 y + matVec P.H1 w - P.h1 = 0 := sub_eq_zero.mpr heq1
    have hty : ∑ i, θy i * (y i - untopZero (P.ybar i)) = 0 := by
      have : ∑ i, θy i * (y i - untopZero (P.ybar i)) =
          -(∑ i, (untopZero (P.ybar i) - y i) * θy i) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [this, hcty, neg_zero]
    have htw : ∑ j, θw j * (w j - untopZero (P.wbar j)) = 0 := by
      have : ∑ j, θw j * (w j - untopZero (P.wbar j)) =
          -(∑ j, (untopZero (P.wbar j) - w j) * θw j) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [this, hctw, neg_zero]
    rw [P.followerLagrangian_def, h0, h1, inner_zero_right, inner_zero_right,
      real_inner_comm y μy, hcy, real_inner_comm w μw, hcw, hty, htw]
    ring
  refine le_antisymm (P.followerDualFun_le_of_mem_followerSet π0 π1 hyw hμy hμw hθy hθw) ?_
  rw [P.followerDualFun_def, le_sInf_iff]
  intro _ hmem
  rcases hmem with ⟨⟨y', w'⟩, rfl⟩
  rw [EReal.coe_le_coe_iff, ← hLag_eq]
  have hminY : IsMinOn (fun z ↦ radialPotentialPhi P.phi z +
      ⟪matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy, z⟫_ℝ) Set.univ y :=
    (isMinOn_univ_potential_add_inner_iff hsymm hstrict _ y).mpr (by rw [← hstatY]; abel)
  have hy_le : radialPotentialPhi P.phi y +
      ⟪matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy, y⟫_ℝ ≤
      radialPotentialPhi P.phi y' +
      ⟪matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy, y'⟫_ℝ :=
    isMinOn_iff.mp hminY y' (Set.mem_univ y')
  rw [P.followerLagrangian_eq_split x y w, P.followerLagrangian_eq_split x y' w',
    hstatW, inner_zero_left, inner_zero_left]
  linarith

/-- Equivalence between solving the follower variational inequality `VI(Φ, Y(x))` and the
existence of KKT multipliers under `HasSymmetricJacobian` and `IsStrictlyMonotonePhi`. -/
theorem BilevelSPEProblem.isFollowerVISol_iff_exists_isFollowerKKT
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hsymm : HasSymmetricJacobian P.phi) (hstrict : IsStrictlyMonotonePhi P.phi)
    {x : EuclideanSpace ℝ ιX} {y : EuclideanSpace ℝ ιY} {w : EuclideanSpace ℝ ιW} :
    P.IsFollowerVISol x y w ↔
      ∃ π0 π1 μy θy μw θw, P.IsFollowerKKT x y w π0 π1 μy θy μw θw := by
  rw [P.isFollowerVISol_iff_isMinOn hsymm hstrict]
  refine ⟨fun ⟨hyw, hmin⟩ ↦ P.exists_isFollowerKKT_of_isMinOn hyw hmin hsymm, ?_⟩
  rintro ⟨π0, π1, μy, θy, μw, θw, hkkt⟩
  rcases (P.isFollowerKKT_iff).mp hkkt with ⟨hrel, -, -, -, -⟩
  rcases (P.isFollowerRelaxedKKT_iff).mp hrel with ⟨hyw, hμy, hμw, hθy, hθw, -, -⟩
  have hdual := followerDualFun_eq_of_isFollowerKKT P hsymm hstrict hkkt
  refine ⟨hyw, isMinOn_iff.mpr fun p hp ↦ EReal.coe_le_coe_iff.mp ?_⟩
  rw [← hdual]
  exact P.followerDualFun_le_of_mem_followerSet π0 π1 hp hμy hμw hθy hθw

/-- Equivalence between follower dual optimality of `(π₀, π₁, μ, θ)` and the existence of a primal
pair `(y, w)` satisfying the follower KKT system under `HasSymmetricJacobian` and
`IsStrictlyMonotonePhi`. -/
theorem BilevelSPEProblem.isFollowerDualOptimal_iff_exists_isFollowerKKT
    (P : BilevelSPEProblem ιZ ιX ιEq1 ιY ιW)
    (hsymm : HasSymmetricJacobian P.phi) (hstrict : IsStrictlyMonotonePhi P.phi)
    {x π0 : EuclideanSpace ℝ ιX} {π1 : EuclideanSpace ℝ ιEq1}
    {μy θy : EuclideanSpace ℝ ιY} {μw θw : EuclideanSpace ℝ ιW} :
    P.IsFollowerDualOptimal x π0 π1 μy θy μw θw ↔
      ∃ y w, P.IsFollowerKKT x y w π0 π1 μy θy μw θw := by
  rw [P.isFollowerDualOptimal_iff]
  refine ⟨fun ⟨hμy, hμw, hθy, hθw, y, w, hyw, _, hdual⟩ ↦ ⟨y, w, ?_⟩, ?_⟩
  · have hLag_ge : ∀ y' w',
        radialPotentialPhi P.phi y ≤
          P.followerLagrangian x y' w' π0 π1 μy θy μw θw := fun y' w' ↦ by
      refine EReal.coe_le_coe_iff.mp ?_
      rw [← hdual, P.followerDualFun_def]
      exact sInf_le (Set.mem_range_self (y', w'))
    have hLag_eq : P.followerLagrangian x y w π0 π1 μy θy μw θw = radialPotentialPhi P.phi y :=
      le_antisymm (P.followerLagrangian_le_of_mem_followerSet π0 π1 hyw hμy hμw hθy hθw)
        (hLag_ge y w)
    have hstatW : matVec P.H0ᵀ π0 + matVec P.H1ᵀ π1 + θw - μw = 0 := by
      refine eq_zero_of_forall_inner_sub_nonneg w fun w' _ ↦ ?_
      have hle : P.followerLagrangian x y w π0 π1 μy θy μw θw ≤
          P.followerLagrangian x y w' π0 π1 μy θy μw θw := hLag_eq.trans_le (hLag_ge y w')
      rw [P.followerLagrangian_eq_split x y w, P.followerLagrangian_eq_split x y w'] at hle
      rw [inner_sub_right]; linarith
    have hstatY : P.phi y + matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy = 0 := by
      have hminY : IsMinOn (fun y' ↦ radialPotentialPhi P.phi y' +
          ⟪matVec P.G0ᵀ π0 + matVec P.G1ᵀ π1 + θy - μy, y'⟫_ℝ) Set.univ y := by
        refine isMinOn_iff.mpr fun y' _ ↦ ?_
        have hle : P.followerLagrangian x y w π0 π1 μy θy μw θw ≤
            P.followerLagrangian x y' w π0 π1 μy θy μw θw := hLag_eq.trans_le (hLag_ge y' w)
        rw [P.followerLagrangian_eq_split x y w, P.followerLagrangian_eq_split x y' w] at hle
        change radialPotentialPhi P.phi y + _ ≤ radialPotentialPhi P.phi y' + _; linarith
      have h0 := (isMinOn_univ_potential_add_inner_iff hsymm hstrict _ y).mp hminY
      rw [← h0]; abel
    have hrel : P.IsFollowerRelaxedKKT x y w π0 π1 μy θy μw θw :=
      (P.isFollowerRelaxedKKT_iff).mpr ⟨hyw, hμy, hμw, hθy, hθw, hstatY, hstatW⟩
    rcases (P.mem_followerSet_iff).mp hyw with ⟨heq0, heq1, -, -⟩
    have h0 : matVec P.G0 y + matVec P.H0 w - x - P.h0 = 0 := sub_eq_zero.mpr heq0
    have h1 : matVec P.G1 y + matVec P.H1 w - P.h1 = 0 := sub_eq_zero.mpr heq1
    have hty : ∑ i, θy i * (y i - untopZero (P.ybar i)) =
        -(∑ i, (untopZero (P.ybar i) - y i) * θy i) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    have htw : ∑ j, θw j * (w j - untopZero (P.wbar j)) =
        -(∑ j, (untopZero (P.wbar j) - w j) * θw j) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [P.followerLagrangian_def, h0, h1, inner_zero_right, inner_zero_right,
      real_inner_comm y μy, real_inner_comm w μw, hty, htw] at hLag_eq
    rcases P.slack_terms_nonneg_of_isFollowerRelaxedKKT hrel with ⟨hs1, hs2, hs3, hs4⟩
    exact (P.isFollowerKKT_iff).mpr ⟨hrel, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨y, w, hkkt⟩
    rcases (P.isFollowerKKT_iff).mp hkkt with ⟨hrel, -, -, -, -⟩
    rcases (P.isFollowerRelaxedKKT_iff).mp hrel with ⟨hyw, hμy, hμw, hθy, hθw, -, -⟩
    have hvi : P.IsFollowerVISol x y w :=
      (P.isFollowerVISol_iff_exists_isFollowerKKT hsymm hstrict).mpr ⟨π0, π1, μy, θy, μw, θw, hkkt⟩
    have hmin := ((P.isFollowerVISol_iff_isMinOn hsymm hstrict).mp hvi).2
    exact ⟨hμy, hμw, hθy, hθw, y, w, hyw, hmin,
      followerDualFun_eq_of_isFollowerKKT P hsymm hstrict hkkt⟩


end PolyhedralKKTAndStrongDuality

end Papers.arxiv_2309_13502
