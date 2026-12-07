module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xintai Chen, Biqian Feng, Yongpeng Wu,
   Derrick Wing Kwan Ng, Robert Schober, "Joint Beamforming and Antenna Movement Design for
   Moveable Antenna Systems Based on Statistical CSI", arXiv:2308.06720 (v2),
   https://arxiv.org/abs/2308.06720v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Calculus

import PaperLib.Optimization.NonlinearProgramming.SlaterDuality
import PaperLib.Optimization.SuccessiveConvex.Basic

/-!
# Finite-Constraint Slater KKT Duality for Concave Subproblems

This module proves finite-constraint Slater Lagrange multiplier existence
(`exists_lagrange_multipliers_finite_concave_subproblem`), a uniform-slack multiplier sum bound
(`sum_mul_le_of_slater_lagrange`), and first-order KKT variational inequality stationarity
(`exists_kkt_multipliers_finite_concave_subproblem`) by reducing to
`Optimization.exists_isGeomLagrangeMultiplier_of_slater_isMinOn`
(`PaperLib.Optimization.NonlinearProgramming.SlaterDuality`) and
`Optimization.inner_gradient_nonpos_of_isMaxOn_convex`
(`PaperLib.Optimization.SuccessiveConvex.Basic`), used in the Problem (11) CSSCA convergence
proof (`Papers.arxiv_2308_06720.Problem11Convergence`, `arXiv:2308.06720v2`, Section IV-C).
-/

public section
namespace Papers.arxiv_2308_06720
open scoped InnerProductSpace
noncomputable section

section FiniteSlaterKKT

/-- **Finite-constraint Slater Lagrange multiplier theorem for concave subproblems**:
if `f₀` and `g j` (`[Fintype ι]`) are concave on a convex set `S`, `xHat ∈ S` maximizes `f₀` over
`{y ∈ S | ∀ j, 0 ≤ g j y}`, and there exists a Slater point `x_s ∈ S` with `∀ j, 0 < g j x_s`,
then there exists `lam : ι → ℝ` with `∀ j, 0 ≤ lam j`, complementary slackness
`∀ j, lam j * g j xHat = 0`, and global Lagrangian optimality
`∀ y ∈ S, f₀ y + ∑ j, lam j * g j y ≤ f₀ xHat + ∑ j, lam j * g j xHat`. -/
theorem exists_lagrange_multipliers_finite_concave_subproblem
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {S : Set E} (hS : Convex ℝ S)
    {f₀ : E → ℝ} {g : ι → E → ℝ}
    (hf₀ : ConcaveOn ℝ S f₀) (hg : ∀ j, ConcaveOn ℝ S (g j))
    {xHat x_s : E} (hxHat_mem : xHat ∈ S) (hxHat_feas : ∀ j, 0 ≤ g j xHat)
    (hxHat_max : ∀ y ∈ S, (∀ j, 0 ≤ g j y) → f₀ y ≤ f₀ xHat)
    (hx_s_mem : x_s ∈ S) (hx_s_pos : ∀ j, 0 < g j x_s) :
    ∃ lam : ι → ℝ, (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * g j xHat = 0) ∧
      (∀ y ∈ S, f₀ y + ∑ j, lam j * g j y ≤ f₀ xHat + ∑ j, lam j * g j xHat) := by
  have hslater : TauCeti.HasSlaterCondition S (fun j y ↦ -g j y) :=
    TauCeti.hasSlaterCondition_iff.mpr ⟨x_s, hx_s_mem, fun j ↦ neg_lt_zero.mpr (hx_s_pos j)⟩
  have hxHat_in : xHat ∈ TauCeti.ineqFeasibleSet S (fun j y ↦ -g j y) :=
    TauCeti.mem_ineqFeasibleSet_iff.mpr ⟨hxHat_mem, fun j ↦ neg_nonpos.mpr (hxHat_feas j)⟩
  have hmin : IsMinOn (-f₀) (TauCeti.ineqFeasibleSet S (fun j y ↦ -g j y)) xHat := by
    intro y hy
    rw [TauCeti.mem_ineqFeasibleSet_iff] at hy
    exact neg_le_neg (hxHat_max y hy.1 fun j ↦ neg_nonpos.mp (hy.2 j))
  obtain ⟨lam, hmult⟩ := Optimization.exists_isGeomLagrangeMultiplier_of_slater_isMinOn
    hS hf₀.neg (fun j ↦ (hg j).neg) hslater hxHat_in hmin
  obtain ⟨hlam_nn, hcomp, hlag⟩ :=
    (Optimization.isMinOn_and_isGeomLagrangeMultiplier_iff hxHat_in).mp ⟨hmin, hmult⟩
  refine ⟨lam, hlam_nn, fun j ↦ by linarith [hcomp j], fun y hy ↦ ?_⟩
  have hL := hlag y hy
  simp only [TauCeti.ineqLagrangian_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at hL
  linarith

/-- Uniform-slack bound on the Lagrange multiplier sum: if `0 ≤ lam`, `lam` satisfies
complementary slackness at `xHat` and global Lagrangian optimality on `S`, and `x_s ∈ S` has
strict constraint slack `0 < δ ≤ g j x_s` for all `j`, then `∑ j, lam j ≤ (f₀ xHat - f₀ x_s) / δ`.
-/
theorem sum_mul_le_of_slater_lagrange
    {E ι : Type*} [Fintype ι] {S : Set E} {f₀ : E → ℝ} {g : ι → E → ℝ} {lam : ι → ℝ}
    {xHat x_s : E} {δ : ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j)
    (hcomp : ∀ j, lam j * g j xHat = 0)
    (hlag : ∀ y ∈ S, f₀ y + ∑ j, lam j * g j y ≤ f₀ xHat + ∑ j, lam j * g j xHat)
    (hx_s_mem : x_s ∈ S) (hδ_pos : 0 < δ) (hδ_le : ∀ j, δ ≤ g j x_s) :
    ∑ j, lam j ≤ (f₀ xHat - f₀ x_s) / δ := by
  rw [le_div_iff₀ hδ_pos]
  have h1 := hlag x_s hx_s_mem
  have hcomp_sum : ∑ j, lam j * g j xHat = 0 := Finset.sum_eq_zero fun j _ ↦ hcomp j
  have hlow : (∑ j, lam j) * δ ≤ ∑ j, lam j * g j x_s := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hδ_le j) (hlam_nn j)
  linarith

private lemma hasGradientAt_add_sum_const_mul {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
    {f₀ : E → ℝ} {g : ι → E → ℝ} {x : E} (lam : ι → ℝ)
    (hf₀ : DifferentiableAt ℝ f₀ x) (hg : ∀ j, DifferentiableAt ℝ (g j) x) :
    HasGradientAt (fun y ↦ f₀ y + ∑ j, lam j * g j y)
      (gradient f₀ x + ∑ j, lam j • gradient (g j) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hf₀.hasGradientAt.hasFDerivAt.add (HasFDerivAt.fun_sum fun j _ ↦
    HasFDerivAt.const_smul (hg j).hasGradientAt.hasFDerivAt (lam j)) using 1
  simp only [map_add, map_sum, map_smul]

/-- **First-order KKT variational inequality for finitely many concave constraints**:
under the assumptions of `exists_lagrange_multipliers_finite_concave_subproblem`, if `f₀` and each
`g j` are differentiable at `xHat` in a real Hilbert space, then the Lagrange multipliers `lam ≥ 0`
additionally satisfy
`∀ y ∈ S, ⟪gradient f₀ xHat + ∑ j, lam j • gradient (g j) xHat, y - xHat⟫_ℝ ≤ 0`. -/
theorem exists_kkt_multipliers_finite_concave_subproblem
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
    {S : Set E} (hS : Convex ℝ S)
    {f₀ : E → ℝ} {g : ι → E → ℝ}
    (hf₀ : ConcaveOn ℝ S f₀) (hg : ∀ j, ConcaveOn ℝ S (g j))
    {xHat x_s : E} (hxHat_mem : xHat ∈ S) (hxHat_feas : ∀ j, 0 ≤ g j xHat)
    (hxHat_max : ∀ y ∈ S, (∀ j, 0 ≤ g j y) → f₀ y ≤ f₀ xHat)
    (hx_s_mem : x_s ∈ S) (hx_s_pos : ∀ j, 0 < g j x_s)
    (hf₀_diff : DifferentiableAt ℝ f₀ xHat) (hg_diff : ∀ j, DifferentiableAt ℝ (g j) xHat) :
    ∃ lam : ι → ℝ, (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * g j xHat = 0) ∧
      (∀ y ∈ S, f₀ y + ∑ j, lam j * g j y ≤ f₀ xHat + ∑ j, lam j * g j xHat) ∧
      (∀ y ∈ S, ⟪gradient f₀ xHat + ∑ j, lam j • gradient (g j) xHat, y - xHat⟫_ℝ ≤ 0) := by
  obtain ⟨lam, hlam_nonneg, hcomp, hlag⟩ :=
    exists_lagrange_multipliers_finite_concave_subproblem hS hf₀ hg hxHat_mem hxHat_feas
      hxHat_max hx_s_mem hx_s_pos
  have hL_grad := hasGradientAt_add_sum_const_mul lam hf₀_diff hg_diff
  refine ⟨lam, hlam_nonneg, hcomp, hlag, fun y hy ↦ ?_⟩
  have hvi := Optimization.inner_gradient_nonpos_of_isMaxOn_convex hS hxHat_mem
    (fun z hz ↦ hlag z hz) hL_grad.differentiableAt hy
  rwa [hL_grad.gradient] at hvi

end FiniteSlaterKKT

end
end Papers.arxiv_2308_06720
