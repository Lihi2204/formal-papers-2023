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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2309_13502.AffineRelaxations
public import Papers.arxiv_2309_13502.Defs
public import Papers.arxiv_2309_13502.Potential

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Errata Counterexamples and Nonnegative Price Infeasibility Witness (`arXiv:2309.13502v3`)

Genuine-carrier counterexamples and witnesses on `BilevelSPEProblem` under all standing assumptions
of Goyal and Richard (`arXiv:2309.13502v3`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2309.13502».literalCoordinatePotential`, `errata4Phi`, `errata4Problem`,
  `not_hasGradientAt_literalCoordinatePotential_errata4Phi`,
  `not_strictConvexOn_literalCoordinatePotential_errata4Phi`,
  `errata4Problem_not_isMinOn_literalCoordinatePotential_viSol`: counterexample to the literal
  coordinatewise integral formula `(4)`.
* `Papers.«arxiv-2309.13502».errataLemma3Problem`,
  `errataLemma3Problem_unamended_ray_hypotheses`, `errataLemma3Problem_kktRelaxOptVal_eq_zero`,
  `errataLemma3Problem_kktRelaxOptVal_ne_top`: counterexample to the unamended ray hypothesis in
  Lemma 3.
* `Papers.«arxiv-2309.13502».remark1Problem`, `remark1Problem_bilevelOptVal_eq_bot`,
  `remark1Problem_kktOptVal_eq_bot`, `remark1Problem_dualOptVal_eq_bot`: witness showing that the
  nonnegative equilibrium price constraint can render the bilevel problem infeasible.

## Source correspondence

* `sn-article_normal.tex:464-468` (Remark 1) -> `remark1Problem`,
  `remark1Problem_bilevelOptVal_eq_bot`, `remark1Problem_kktOptVal_eq_bot`,
  `remark1Problem_dualOptVal_eq_bot`
* `sn-article_normal.tex:482-496` (`eq:OPT-follower`, `remark:CvxFollower`) ->
  `literalCoordinatePotential`, `errata4Phi`, `errata4Problem`,
  `not_hasGradientAt_literalCoordinatePotential_errata4Phi`,
  `not_strictConvexOn_literalCoordinatePotential_errata4Phi`,
  `errata4Problem_not_isMinOn_literalCoordinatePotential_viSol`
* `sn-article_normal.tex:802-822` (`lemma:Unbd_ReformI`, `eq:SystemOfEqns_UnbdRay`) ->
  `BilevelSPEProblem.IsAffineUnboundedRay`, `errataLemma3Problem`,
  `errataLemma3Problem_unamended_ray_hypotheses`, `errataLemma3Problem_kktRelaxOptVal_eq_zero`,
  `errataLemma3Problem_kktRelaxOptVal_ne_top`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace BigOperators Matrix

namespace Papers.arxiv_2309_13502

/-! ### 0. Internal Helpers for Symmetric Positive-Definite Affine Operators -/

@[simp]
private theorem matVec_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℝ ι) :
    matVec (1 : Matrix ι ι ℝ) v = v := by ext i; simp [matVec_def]

private theorem hasSymmetricJacobian_affine {ιY : Type*} [Fintype ιY]
    (R : Matrix ιY ιY ℝ) (hR : Rᵀ = R) (r : EuclideanSpace ℝ ιY) :
    HasSymmetricJacobian (fun y ↦ matVec R y + r) := by
  rw [hasSymmetricJacobian_iff]
  refine ⟨?_, fun y u v ↦ ?_⟩
  · rw [show (fun y ↦ matVec R y + r) = fun y ↦ (matVecCLM R) y + r by funext y; simp]
    exact (matVecCLM R).contDiff.add contDiff_const
  · have hfd : HasFDerivAt (fun z ↦ matVec R z + r) (matVecCLM R + 0) y :=
      (hasFDerivAt_matVec R y).add (hasFDerivAt_const r y)
    rw [hfd.fderiv, add_zero, matVecCLM_apply, matVecCLM_apply, inner_matVec_left, hR]

private theorem isStrictlyMonotonePhi_affine {ιY : Type*} [Fintype ιY]
    (R : Matrix ιY ιY ℝ) (r : EuclideanSpace ℝ ιY)
    (hpos : ∀ d : EuclideanSpace ℝ ιY, d ≠ 0 → 0 < ⟪matVec R d, d⟫_ℝ) :
    IsStrictlyMonotonePhi (fun y ↦ matVec R y + r) := by
  rw [isStrictlyMonotonePhi_iff]; intro y₁ y₂ hne
  rw [add_sub_add_right_eq_sub, ← matVec_sub]; exact hpos (y₁ - y₂) (sub_ne_zero.mpr hne)

private theorem eq_zero_or_one_of_unit_int {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1)
    (hint : ∃ k : ℤ, v = (k : ℝ)) : v = 0 ∨ v = 1 := by
  rcases hint with ⟨k, rfl⟩
  have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast h0
  have hk1 : k ≤ 1 := by exact_mod_cast h1
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp

/-! ### 1. Counterexample to the Coordinatewise Sum Formula `(4)` (`sn-article_normal.tex:484`) -/

/-- Coordinatewise sum of one-dimensional integrals holding off-diagonal coordinates at their
endpoint values. -/
def literalCoordinatePotential {ιY : Type*} [Fintype ιY] [DecidableEq ιY]
    (Φ : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιY) (y : EuclideanSpace ℝ ιY) : ℝ :=
  ∑ i : ιY, ∫ u in (0 : ℝ)..y i, Φ (WithLp.toLp 2 (Function.update y.ofLp i u)) i

theorem literalCoordinatePotential_def {ιY : Type*} [Fintype ιY] [DecidableEq ιY]
    (Φ : EuclideanSpace ℝ ιY → EuclideanSpace ℝ ιY) (y : EuclideanSpace ℝ ιY) :
    literalCoordinatePotential Φ y =
      ∑ i : ιY, ∫ u in (0 : ℝ)..y i, Φ (WithLp.toLp 2 (Function.update y.ofLp i u)) i := by rfl

/-- Two-dimensional symmetric positive-definite affine operator with nonzero off-diagonal coupling
`Φ(y) = (2 y₀ - y₁, -y₀ + 2 y₁ + 1)`. -/
def errata4Phi (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * y 0 - y 1, -y 0 + 2 * y 1 + 1]

theorem errata4Phi_def (y : EuclideanSpace ℝ (Fin 2)) :
    errata4Phi y = WithLp.toLp 2 ![2 * y 0 - y 1, -y 0 + 2 * y 1 + 1] := by rfl

@[simp] theorem errata4Phi_apply_zero (y : EuclideanSpace ℝ (Fin 2)) :
    errata4Phi y 0 = 2 * y 0 - y 1 := by rfl

@[simp] theorem errata4Phi_apply_one (y : EuclideanSpace ℝ (Fin 2)) :
    errata4Phi y 1 = -y 0 + 2 * y 1 + 1 := by rfl

private def errata4R : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 2]

private theorem errata4Phi_eq_affine :
    errata4Phi = fun y ↦ matVec errata4R y + WithLp.toLp 2 ![0, 1] := by
  funext y; ext i; fin_cases i
  · simp [errata4R, matVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp [errata4R, matVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Concrete two-variable simplex follower problem paired with `errata4Phi`. -/
def errata4Problem : BilevelSPEProblem (Fin 1) (Fin 1) (Fin 0) (Fin 2) (Fin 0) where
  closedLeaderSet := Set.univ; isClosed_closedLeaderSet := isClosed_univ
  convex_closedLeaderSet := convex_univ; intZ := Set.univ; intX := Set.univ; cz := 0; cx := 0
  zbar := WithLp.toLp 2 ![1]; xbar := WithLp.toLp 2 ![1]
  G0 := !![1, 1]; G1 := 0; H0 := 0; H1 := 0; h0 := 0; h1 := 0
  ybar := fun _ ↦ ⊤; wbar := Fin.elim0; phi := errata4Phi

@[simp] theorem errata4Problem_phi : errata4Problem.phi = errata4Phi := by rfl

/-- Symmetry and continuous differentiability of `errata4Phi`. -/
theorem hasSymmetricJacobian_errata4Phi : HasSymmetricJacobian errata4Phi := by
  rw [errata4Phi_eq_affine]; refine hasSymmetricJacobian_affine errata4R ?_ _
  ext i j; fin_cases i <;> fin_cases j <;> simp [errata4R]

/-- Global strict monotonicity of `errata4Phi`. -/
theorem isStrictlyMonotonePhi_errata4Phi : IsStrictlyMonotonePhi errata4Phi := by
  rw [errata4Phi_eq_affine]; refine isStrictlyMonotonePhi_affine errata4R _ fun d hd ↦ ?_
  have hquad : ⟪matVec errata4R d, d⟫_ℝ = (d 0 - d 1) ^ 2 + d 0 ^ 2 + d 1 ^ 2 := by
    simp [errata4R, PiLp.inner_apply, Fin.sum_univ_two, matVec_apply, Matrix.mulVec, dotProduct]
    ring
  rw [hquad]
  have hne : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
    by_contra h; push Not at h; apply hd; ext i; fin_cases i <;> simp [h.1, h.2]
  rcases hne with h0 | h1 <;> [have := sq_pos_of_ne_zero h0; have := sq_pos_of_ne_zero h1] <;>
    positivity

/-- Leader feasibility of `(z, x) = (1, 1)` for `errata4Problem`. -/
theorem errata4Problem_isLeaderFeasible_ones :
    errata4Problem.IsLeaderFeasible (WithLp.toLp 2 ![1]) (WithLp.toLp 2 ![1]) :=
  errata4Problem.isLeaderFeasible_iff.mpr ⟨errata4Problem.isLeaderRelaxedFeasible_iff.mpr
    ⟨trivial, fun i ↦ by fin_cases i; simp [errata4Problem],
      fun j ↦ by fin_cases j; simp [errata4Problem]⟩,
    isMixedIntSet_iff.mpr fun i _ ↦ ⟨1, by fin_cases i; simp⟩,
    isMixedIntSet_iff.mpr fun j _ ↦ ⟨1, by fin_cases j; simp⟩⟩

/-- Unique primal follower variational inequality solution `(2/3, 1/3)` at `x = 1`. -/
def errata4VISol : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 3, 1 / 3]

theorem errata4VISol_def : errata4VISol = WithLp.toLp 2 ![2 / 3, 1 / 3] := by rfl

/-- Unique minimizer `(5/8, 3/8)` of the coordinatewise sum on the simplex follower set at
`x = 1`. -/
def errata4LiteralMin : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 8, 3 / 8]

theorem errata4LiteralMin_def : errata4LiteralMin = WithLp.toLp 2 ![5 / 8, 3 / 8] := by rfl

private theorem errata4Problem_mem_followerSet_iff {x : EuclideanSpace ℝ (Fin 1)}
    {y : EuclideanSpace ℝ (Fin 2)} {w : EuclideanSpace ℝ (Fin 0)} :
    (y, w) ∈ errata4Problem.followerSet x ↔ y 0 + y 1 = x 0 ∧ 0 ≤ y 0 ∧ 0 ≤ y 1 := by
  rw [BilevelSPEProblem.mem_followerSet_iff]
  refine ⟨fun ⟨heq, _, hy, _⟩ ↦ ?_, fun ⟨hsum, hy0, hy1⟩ ↦ ⟨?_, Subsingleton.elim _ _,
    fun i ↦ by fin_cases i <;> simp [errata4Problem, hy0, hy1], fun j ↦ Fin.elim0 j⟩⟩
  · have h0 := congrArg (· 0) heq
    simp [errata4Problem, matVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    exact ⟨by linarith, (hy 0).1, (hy 1).1⟩
  · ext k; fin_cases k
    simp [errata4Problem, matVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsum]

/-- Feasibility of `errata4VISol` as a follower variational inequality solution at `x = 1`. -/
theorem errata4Problem_isFollowerVISol_ones :
    errata4Problem.IsFollowerVISol (WithLp.toLp 2 ![1]) errata4VISol 0 := by
  rw [BilevelSPEProblem.isFollowerVISol_iff]
  refine ⟨errata4Problem_mem_followerSet_iff.mpr (by norm_num [errata4VISol_def]), fun y' hy' ↦ ?_⟩
  rcases errata4Problem.mem_followerProjY_iff.mp hy' with ⟨w', hw'⟩
  have hsum1 : y' 0 + y' 1 = 1 := by simpa using (errata4Problem_mem_followerSet_iff.mp hw').1
  have hinn : ⟪errata4Problem.phi errata4VISol, y' - errata4VISol⟫_ℝ = y' 0 + y' 1 - 1 := by
    simp [errata4Problem, errata4VISol_def, PiLp.inner_apply, Fin.sum_univ_two]; ring
  linarith

/-- Nonemptiness of the follower variational inequality solution set for every leader-feasible
point of `errata4Problem`. -/
theorem errata4Problem_hasFollowerVISol : errata4Problem.HasFollowerVISol := by
  rw [BilevelSPEProblem.hasFollowerVISol_iff]; intro z x hfeas
  rcases errata4Problem.isLeaderFeasible_iff.mp hfeas with ⟨hrel, _, hxint⟩
  obtain ⟨hx0, hx1⟩ := (errata4Problem.isLeaderRelaxedFeasible_iff.mp hrel).2.2 0
  simp only [errata4Problem, WithLp.ofLp_toLp, Matrix.cons_val_zero] at hx1
  rcases eq_zero_or_one_of_unit_int hx0 hx1 (isMixedIntSet_iff.mp hxint 0 (Set.mem_univ 0)) with
    hx_zero | hx_one
  · refine ⟨(0, 0), errata4Problem.mem_followerVISolSet_iff.mpr
      (errata4Problem.isFollowerVISol_iff.mpr
        ⟨errata4Problem_mem_followerSet_iff.mpr (by simp [hx_zero]), fun y' hy' ↦ ?_⟩)⟩
    rcases errata4Problem.mem_followerProjY_iff.mp hy' with ⟨w', hw'⟩
    obtain ⟨hsum, hy0, hy1⟩ := errata4Problem_mem_followerSet_iff.mp hw'
    simp [errata4Problem, PiLp.inner_apply, Fin.sum_univ_two,
      show y' 0 = 0 by linarith, show y' 1 = 0 by linarith]
  · rw [show x = WithLp.toLp 2 ![1] by ext j; fin_cases j; simpa using hx_one]
    exact ⟨(errata4VISol, 0),
      errata4Problem.mem_followerVISolSet_iff.mpr errata4Problem_isFollowerVISol_ones⟩

/-- Closed-form quadratic expression `(y₀ - y₁)² + y₁` for
`literalCoordinatePotential errata4Phi`. -/
theorem literalCoordinatePotential_errata4Phi (y : EuclideanSpace ℝ (Fin 2)) :
    literalCoordinatePotential errata4Phi y = (y 0 - y 1) ^ 2 + y 1 := by
  rw [literalCoordinatePotential_def, Fin.sum_univ_two]
  have hint0 : ∫ u in (0 : ℝ)..y 0,
      errata4Phi (WithLp.toLp 2 (Function.update y.ofLp 0 u)) 0 = y 0 ^ 2 - y 1 * y 0 := by
    rw [show (fun u : ℝ ↦ errata4Phi (WithLp.toLp 2 (Function.update y.ofLp 0 u)) 0) =
      fun u : ℝ ↦ 2 * u - y 1 by funext u; simp]
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ ((hasDerivAt_pow 2 u).sub ((hasDerivAt_id u).const_mul (y 1))).congr_deriv
        (by norm_num))
      (((continuous_const.mul continuous_id).sub continuous_const).intervalIntegrable 0 (y 0))
  have hint1 : ∫ u in (0 : ℝ)..y 1,
      errata4Phi (WithLp.toLp 2 (Function.update y.ofLp 1 u)) 1 =
        -y 0 * y 1 + y 1 ^ 2 + y 1 := by
    rw [show (fun u : ℝ ↦ errata4Phi (WithLp.toLp 2 (Function.update y.ofLp 1 u)) 1) =
      fun u : ℝ ↦ -y 0 + 2 * u + 1 by funext u; simp]
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ ((((hasDerivAt_id u).const_mul (-y 0)).add (hasDerivAt_pow 2 u)).add
        (hasDerivAt_id u)).congr_deriv (by norm_num))
      (((continuous_const.add (continuous_const.mul continuous_id)).add
        continuous_const).intervalIntegrable 0 (y 1))
  rw [hint0, hint1]; ring

/-- Closed-form expression `y₀² - y₀ y₁ + y₁² + y₁` for `radialPotentialPhi errata4Phi`. -/
theorem radialPotentialPhi_errata4Phi (y : EuclideanSpace ℝ (Fin 2)) :
    radialPotentialPhi errata4Phi y = y 0 ^ 2 - y 0 * y 1 + y 1 ^ 2 + y 1 := by
  rw [errata4Phi_eq_affine, radialPotentialPhi_affine]
  simp [errata4R, PiLp.inner_apply, Fin.sum_univ_two, matVec_apply, Matrix.mulVec, dotProduct]
  ring

/-- Failure of the gradient identity `∇ ϕ_p(y) = Φ(y)` for `literalCoordinatePotential errata4Phi`
at `(1, 1)`. -/
theorem not_hasGradientAt_literalCoordinatePotential_errata4Phi :
    ¬ HasGradientAt (literalCoordinatePotential errata4Phi)
        (errata4Phi (WithLp.toLp 2 ![1, 1])) (WithLp.toLp 2 ![1, 1]) := by
  intro hg
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ b₀ + t • e₀
  have hγ1 : γ 1 = WithLp.toLp 2 ![1, 1] := by ext i; fin_cases i <;> simp [γ, e₀, b₀]
  have hγ_deriv : HasDerivAt γ e₀ 1 := by
    simpa [γ] using ((hasDerivAt_id (1 : ℝ)).smul_const e₀).const_add b₀
  have hcomp : HasDerivAt (fun t : ℝ ↦ literalCoordinatePotential errata4Phi (γ t))
      ⟪errata4Phi (WithLp.toLp 2 ![1, 1]), e₀⟫_ℝ 1 := by
    have hf := hg.hasFDerivAt; rw [← hγ1] at hf
    have hc := hf.comp_hasDerivAt 1 hγ_deriv; rw [hγ1] at hc
    change HasDerivAt (fun t : ℝ ↦ literalCoordinatePotential errata4Phi (γ t))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (errata4Phi (WithLp.toLp 2 ![1, 1])) e₀) 1 at hc
    simpa [InnerProductSpace.toDual_apply_apply] using hc
  have hzero : HasDerivAt (fun t : ℝ ↦ literalCoordinatePotential errata4Phi (γ t)) 0 1 := by
    rw [show (fun t : ℝ ↦ literalCoordinatePotential errata4Phi (γ t)) = fun t ↦ (t - 1) ^ 2 + 1
      by funext t; rw [literalCoordinatePotential_errata4Phi]; simp [γ, e₀, b₀]]
    exact ((((hasDerivAt_id (1 : ℝ)).sub_const 1).pow 2).add_const 1).congr_deriv (by norm_num)
  have heq := hcomp.unique hzero
  have hinn : ⟪errata4Phi (WithLp.toLp 2 ![1, 1]), e₀⟫_ℝ = 1 := by
    simp [e₀, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  linarith

/-- Failure of global strict convexity for `literalCoordinatePotential errata4Phi` along the
diagonal `y₀ = y₁`. -/
theorem not_strictConvexOn_literalCoordinatePotential_errata4Phi :
    ¬ StrictConvexOn ℝ Set.univ (literalCoordinatePotential errata4Phi) := by
  intro hsc
  let y₁ : EuclideanSpace ℝ (Fin 2) := 0
  let y₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  have hne : y₁ ≠ y₂ := fun h ↦ by have h0 := congrArg (· 0) h; norm_num [y₁, y₂] at h0
  have hmid := hsc.2 (Set.mem_univ y₁) (Set.mem_univ y₂) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ = WithLp.toLp 2 ![1, 1] by
    ext i; fin_cases i <;> norm_num [y₁, y₂]] at hmid
  simp only [smul_eq_mul, literalCoordinatePotential_errata4Phi, y₁, y₂] at hmid; norm_num at hmid

/-- Characterization of `(errata4VISol, 0)` as the unique follower variational inequality solution
at `x = 1`. -/
theorem errata4Problem_isFollowerVISol_iff
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 0)) :
    errata4Problem.IsFollowerVISol (WithLp.toLp 2 ![1]) p.1 p.2 ↔ p = (errata4VISol, 0) :=
  ⟨fun hp ↦ Prod.ext (errata4Problem.eq_y_of_isFollowerVISol isStrictlyMonotonePhi_errata4Phi
    hp errata4Problem_isFollowerVISol_ones) (Subsingleton.elim _ _),
   fun hp ↦ by rw [hp]; exact errata4Problem_isFollowerVISol_ones⟩

/-- Characterization of `(errata4LiteralMin, 0)` as the unique minimizer of
`literalCoordinatePotential errata4Phi ∘ Prod.fst` on `errata4Problem.followerSet ![1]`. -/
theorem errata4Problem_isMinOn_literalCoordinatePotential_iff
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 0)) :
    (p ∈ errata4Problem.followerSet (WithLp.toLp 2 ![1]) ∧
      IsMinOn (literalCoordinatePotential errata4Phi ∘ Prod.fst)
        (errata4Problem.followerSet (WithLp.toLp 2 ![1])) p) ↔
      p = (errata4LiteralMin, 0) := by
  have hlit_mem : (errata4LiteralMin, (0 : EuclideanSpace ℝ (Fin 0))) ∈
      errata4Problem.followerSet (WithLp.toLp 2 ![1]) :=
    errata4Problem_mem_followerSet_iff.mpr (by norm_num [errata4LiteralMin_def])
  have hquad : ∀ q ∈ errata4Problem.followerSet (WithLp.toLp 2 ![1]),
      literalCoordinatePotential errata4Phi q.1 = 4 * (q.1 1 - 3 / 8) ^ 2 + 7 / 16 := fun q hq ↦ by
    have hsum := (errata4Problem_mem_followerSet_iff.mp hq).1
    have hsum1 : q.1 0 = 1 - q.1 1 := by simp at hsum; linarith
    rw [literalCoordinatePotential_errata4Phi, hsum1]; ring
  have hlit1 : errata4LiteralMin 1 = 3 / 8 := by simp [errata4LiteralMin_def]
  refine ⟨fun ⟨hp_mem, hp_min⟩ ↦ ?_, fun hp_eq ↦ ?_⟩
  · have hle := isMinOn_iff.mp hp_min (errata4LiteralMin, 0) hlit_mem
    simp only [Function.comp_apply] at hle
    rw [hquad p hp_mem, hquad (errata4LiteralMin, 0) hlit_mem, hlit1] at hle
    have hp1 : p.1 1 = 3 / 8 := by nlinarith [sq_nonneg (p.1 1 - 3 / 8)]
    have hsum := (errata4Problem_mem_followerSet_iff.mp hp_mem).1
    have hp0 : p.1 0 = 5 / 8 := by simp at hsum; linarith
    exact Prod.ext (by ext i; fin_cases i <;> simp [errata4LiteralMin_def, hp0, hp1])
      (Subsingleton.elim _ _)
  · rw [hp_eq]; refine ⟨hlit_mem, isMinOn_iff.mpr fun q hq ↦ ?_⟩
    simp only [Function.comp_apply]; rw [hquad (errata4LiteralMin, 0) hlit_mem, hquad q hq, hlit1]
    nlinarith [sq_nonneg (q.1 1 - 3 / 8)]

/-- Distinctness of the variational inequality solution `(2/3, 1/3)` and the coordinatewise-sum
minimizer `(5/8, 3/8)`. -/
theorem errata4VISol_ne_errata4LiteralMin : errata4VISol ≠ errata4LiteralMin := fun h ↦ by
  have h0 := congrArg (· 0) h; norm_num [errata4VISol_def, errata4LiteralMin_def] at h0

/-- The unique follower variational inequality solution `(errata4VISol, 0)` does not minimize
`literalCoordinatePotential errata4Phi ∘ Prod.fst` on `errata4Problem.followerSet ![1]`. -/
theorem errata4Problem_not_isMinOn_literalCoordinatePotential_viSol :
    ¬ IsMinOn (literalCoordinatePotential errata4Phi ∘ Prod.fst)
        (errata4Problem.followerSet (WithLp.toLp 2 ![1])) (errata4VISol, 0) := fun hmin ↦ by
  have hmem := (errata4Problem.isFollowerVISol_iff.mp errata4Problem_isFollowerVISol_ones).1
  exact errata4VISol_ne_errata4LiteralMin (congrArg Prod.fst
    ((errata4Problem_isMinOn_literalCoordinatePotential_iff (errata4VISol, 0)).mp ⟨hmem, hmin⟩))

/-! ### 2. Counterexample to Unamended Lemma 3 (`sn-article_normal.tex:802-822`) -/

/-- Four-variable affine bilevel problem witnessing that a ray with `⟪π̃₀, ẋ⟫ > 0` at a
leader-feasible `(ż, ẋ)` does not imply `kktRelaxOptVal = ⊤` when `(ż, ẋ)` admits no follower KKT
multiplier with `π ≥ 0`. -/
def errataLemma3Problem : BilevelSPEProblem (Fin 1) (Fin 2) (Fin 0) (Fin 4) (Fin 0) where
  closedLeaderSet := {p | p.2 0 = p.2 1}
  isClosed_closedLeaderSet := isClosed_eq ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)
    ((PiLp.continuous_apply 2 _ 1).comp continuous_snd)
  convex_closedLeaderSet := fun p₁ hp₁ p₂ hp₂ a b _ _ _ ↦ by
    change p₁.2 0 = p₁.2 1 at hp₁; change p₂.2 0 = p₂.2 1 at hp₂
    change (a • p₁ + b • p₂).2 0 = (a • p₁ + b • p₂).2 1; simp [hp₁, hp₂]
  intZ := Set.univ; intX := Set.univ; cz := 0; cx := 0
  zbar := WithLp.toLp 2 ![1]; xbar := WithLp.toLp 2 ![1, 1]
  G0 := Matrix.of ![![1, -1, 0, 0], ![0, 0, -1, -1]]
  G1 := 0; H0 := 0; H1 := 0; h0 := WithLp.toLp 2 ![0, -1]; h1 := 0
  ybar := fun _ ↦ ⊤; wbar := Fin.elim0
  phi := fun y ↦ matVec (1 : Matrix (Fin 4) (Fin 4) ℝ) y + WithLp.toLp 2 ![0, 0, -1, 0]

/-- Symmetry and continuous differentiability of `errataLemma3Problem.phi`. -/
theorem hasSymmetricJacobian_errataLemma3Problem :
    HasSymmetricJacobian errataLemma3Problem.phi :=
  hasSymmetricJacobian_affine 1 Matrix.transpose_one _

/-- Global strict monotonicity of `errataLemma3Problem.phi`. -/
theorem isStrictlyMonotonePhi_errataLemma3Problem :
    IsStrictlyMonotonePhi errataLemma3Problem.phi :=
  isStrictlyMonotonePhi_affine 1 _ fun d hd ↦ by rw [matVec_one]; exact real_inner_self_pos.mpr hd

private theorem radialPotentialPhi_errataLemma3Problem (y : EuclideanSpace ℝ (Fin 4)) :
    radialPotentialPhi errataLemma3Problem.phi y =
      (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2 + (y 2 - 1) ^ 2 + y 3 ^ 2) - 1 / 2 := by
  change radialPotentialPhi (fun v ↦ matVec (1 : Matrix (Fin 4) (Fin 4) ℝ) v +
    WithLp.toLp 2 ![0, 0, -1, 0]) y = _
  rw [radialPotentialPhi_affine, matVec_one]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem errataLemma3Problem_mem_followerSet_iff {x : EuclideanSpace ℝ (Fin 2)}
    {y : EuclideanSpace ℝ (Fin 4)} {w : EuclideanSpace ℝ (Fin 0)} :
    (y, w) ∈ errataLemma3Problem.followerSet x ↔
      y 0 - y 1 - x 0 = 0 ∧ -y 2 - y 3 - x 1 = -1 ∧ ∀ i, 0 ≤ y i := by
  rw [BilevelSPEProblem.mem_followerSet_iff]
  refine ⟨fun ⟨heq, _, hy, _⟩ ↦ ?_, fun ⟨hc0, hc1, hy⟩ ↦ ⟨?_, Subsingleton.elim _ _,
    fun i ↦ ⟨hy i, le_top⟩, fun j ↦ Fin.elim0 j⟩⟩
  · have h0 := congrArg (· 0) heq; have h1 := congrArg (· 1) heq
    simp [errataLemma3Problem, matVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1
    exact ⟨by linarith, by linarith, fun i ↦ (hy i).1⟩
  · ext k; fin_cases k <;>
      simp [errataLemma3Problem, matVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      linarith

/-- Explicit follower variational inequality solution `(x₀, 0, 1 - x₁, 0)` for every relaxed
leader-feasible `(z, x)` of `errataLemma3Problem`. -/
theorem errataLemma3Problem_isFollowerVISol_of_relaxed {z : EuclideanSpace ℝ (Fin 1)}
    {x : EuclideanSpace ℝ (Fin 2)} (hfeas : errataLemma3Problem.IsLeaderRelaxedFeasible z x) :
    errataLemma3Problem.IsFollowerVISol x (WithLp.toLp 2 ![x 0, 0, 1 - x 1, 0]) 0 := by
  rw [BilevelSPEProblem.isLeaderRelaxedFeasible_iff] at hfeas
  obtain ⟨hx0_lo, _⟩ := hfeas.2.2 0; obtain ⟨hx1_lo, hx1_hi⟩ := hfeas.2.2 1
  simp only [errataLemma3Problem, WithLp.ofLp_toLp, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hx1_hi
  rw [BilevelSPEProblem.isFollowerVISol_iff]
  refine ⟨errataLemma3Problem_mem_followerSet_iff.mpr ⟨by simp, by simp,
    fun i ↦ by fin_cases i <;> simp <;> linarith⟩, fun y' hy' ↦ ?_⟩
  rcases errataLemma3Problem.mem_followerProjY_iff.mp hy' with ⟨w', hw'⟩
  obtain ⟨hc0, hc1, hy'_nn⟩ := errataLemma3Problem_mem_followerSet_iff.mp hw'
  have hinn : ⟪errataLemma3Problem.phi (WithLp.toLp 2 ![x 0, 0, 1 - x 1, 0]),
      y' - WithLp.toLp 2 ![x 0, 0, 1 - x 1, 0]⟫_ℝ =
      x 0 * (y' 0 - x 0) + (-x 1) * (y' 2 - (1 - x 1)) := by
    simp [errataLemma3Problem, PiLp.inner_apply, Fin.sum_univ_four]; ring
  rw [hinn, show y' 0 - x 0 = y' 1 by linarith, show y' 2 - (1 - x 1) = -y' 3 by linarith]
  nlinarith [hy'_nn 1, hy'_nn 3]

/-- Follower variational inequality solvability for `errataLemma3Problem`. -/
theorem errataLemma3Problem_hasFollowerVISol : errataLemma3Problem.HasFollowerVISol :=
  BilevelSPEProblem.hasFollowerVISol_iff.mpr fun _ x hfeas ↦
    ⟨(WithLp.toLp 2 ![x 0, 0, 1 - x 1, 0], 0), errataLemma3Problem.mem_followerVISolSet_iff.mpr
      (errataLemma3Problem_isFollowerVISol_of_relaxed hfeas.toRelaxed)⟩

/-- Single-level KKT feasibility of `(z, x) = (0, 0)` with `y = (0, 0, 1, 0)` and zero dual
multipliers on `errataLemma3Problem`. -/
theorem errataLemma3Problem_isSingleLevelFeasible_zero :
    errataLemma3Problem.IsSingleLevelFeasible 0 0 (WithLp.toLp 2 ![0, 0, 1, 0]) 0 0 0 0 0 0 0 := by
  have hlead : errataLemma3Problem.IsLeaderFeasible 0 0 :=
    errataLemma3Problem.isLeaderFeasible_iff.mpr
      ⟨errataLemma3Problem.isLeaderRelaxedFeasible_iff.mpr
        ⟨by simp [errataLemma3Problem], fun i ↦ by fin_cases i; simp [errataLemma3Problem],
          fun j ↦ by fin_cases j <;> simp [errataLemma3Problem]⟩,
        isMixedIntSet_iff.mpr fun _ _ ↦ ⟨0, by simp⟩,
        isMixedIntSet_iff.mpr fun _ _ ↦ ⟨0, by simp⟩⟩
  refine errataLemma3Problem.isSingleLevelFeasible_iff.mpr ⟨hlead, fun _ ↦ le_rfl,
    fun j ↦ Fin.elim0 j, errataLemma3Problem.isFollowerKKT_iff.mpr
      ⟨errataLemma3Problem.isFollowerRelaxedKKT_iff.mpr
        ⟨errataLemma3Problem_mem_followerSet_iff.mpr ⟨by simp, by simp,
          fun i ↦ by fin_cases i <;> simp⟩, fun _ ↦ le_rfl, fun j ↦ Fin.elim0 j,
          by simp, by simp, ?_, Subsingleton.elim _ _⟩, by simp, by simp, by simp, by simp⟩⟩
  ext i; fin_cases i <;> simp [errataLemma3Problem]

/-- Optimistic bilevel feasibility of `(z, x, π₀, π₁) = (0, 0, 0, 0)` on `errataLemma3Problem`. -/
theorem errataLemma3Problem_isOptimisticBilevelFeasible_zero :
    errataLemma3Problem.IsOptimisticBilevelFeasible 0 0 0 0 := by
  have hsl := errataLemma3Problem.isSingleLevelFeasible_iff.mp
    errataLemma3Problem_isSingleLevelFeasible_zero
  rw [BilevelSPEProblem.isOptimisticBilevelFeasible_iff]
  refine ⟨hsl.1, hsl.2.1, hsl.2.2.1, 0, 0, 0, 0,
    errataLemma3Problem.isFollowerDualOptimal_iff.mpr ?_⟩
  let y₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 1, 0]
  have hvi : errataLemma3Problem.IsFollowerVISol 0 y₀ 0 := by
    simpa [y₀] using errataLemma3Problem_isFollowerVISol_of_relaxed hsl.1.toRelaxed
  obtain ⟨hmem, hmin⟩ := (errataLemma3Problem.isFollowerVISol_iff_isMinOn
    hasSymmetricJacobian_errataLemma3Problem isStrictlyMonotonePhi_errataLemma3Problem).mp hvi
  refine ⟨fun _ ↦ le_rfl, fun j ↦ Fin.elim0 j, by simp, by simp, y₀, 0, hmem, hmin, ?_⟩
  rw [BilevelSPEProblem.followerDualFun_def]
  have hlag : ∀ y w, errataLemma3Problem.followerLagrangian 0 y w 0 0 0 0 0 0 =
      radialPotentialPhi errataLemma3Problem.phi y := fun _ _ ↦ by
    simp [BilevelSPEProblem.followerLagrangian_def]
  refine le_antisymm (sInf_le ⟨(y₀, 0), by dsimp only; rw [hlag]⟩) (le_sInf ?_)
  rintro _ ⟨p, rfl⟩; dsimp only
  rw [hlag, EReal.coe_le_coe_iff, radialPotentialPhi_errataLemma3Problem y₀,
    radialPotentialPhi_errataLemma3Problem p.1]
  have hy₀ : y₀ 0 = 0 ∧ y₀ 1 = 0 ∧ y₀ 2 = 1 ∧ y₀ 3 = 0 := by simp [y₀]
  rw [hy₀.1, hy₀.2.1, hy₀.2.2.1, hy₀.2.2.2]
  nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1), sq_nonneg (p.1 2 - 1), sq_nonneg (p.1 3)]

/-- Satisfaction of all unamended ray hypotheses on `errataLemma3Problem` at
`(ż, ẋ) = (1, (1, 1))` with ray `ỹ = (1, 1, 0, 0)`, `π̃₀ = (1, 0)`, `μ̃^y = (2, 0, 0, 0)`. -/
theorem errataLemma3Problem_unamended_ray_hypotheses :
    errataLemma3Problem.IsLeaderFeasible (WithLp.toLp 2 ![1]) (WithLp.toLp 2 ![1, 1]) ∧
    errataLemma3Problem.IsAffineUnboundedRay 1
      (WithLp.toLp 2 ![1, 1, 0, 0]) 0 (WithLp.toLp 2 ![1, 0]) 0
      (WithLp.toLp 2 ![2, 0, 0, 0]) 0 0 0 ∧
    0 < ⟪(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
      WithLp.toLp 2 ![1, 1]⟫_ℝ := by
  refine ⟨errataLemma3Problem.isLeaderFeasible_iff.mpr
    ⟨errataLemma3Problem.isLeaderRelaxedFeasible_iff.mpr
      ⟨by simp [errataLemma3Problem], fun i ↦ by fin_cases i; simp [errataLemma3Problem],
        fun j ↦ by fin_cases j <;> simp [errataLemma3Problem]⟩,
      isMixedIntSet_iff.mpr fun i _ ↦ ⟨1, by fin_cases i; simp⟩,
      isMixedIntSet_iff.mpr fun j _ ↦ ⟨1, by fin_cases j <;> simp⟩⟩, ?_,
    by simp [PiLp.inner_apply, Fin.sum_univ_two]⟩
  rw [BilevelSPEProblem.isAffineUnboundedRay_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun j ↦ Fin.elim0 j,
    fun i ↦ by fin_cases i <;> norm_num, fun j ↦ Fin.elim0 j,
    fun i ↦ by fin_cases i <;> norm_num, fun j ↦ Fin.elim0 j,
    by simp, by simp, fun _ htop ↦ False.elim (htop rfl), fun j _ ↦ Fin.elim0 j,
    fun h ↦ by have h0 := congrArg (·.1 0) h; norm_num at h0,
    ?_, Subsingleton.elim _ _, ?_, Subsingleton.elim _ _⟩
  · ext k; fin_cases k <;>
      simp [errataLemma3Problem, matVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ext i; fin_cases i <;>
      norm_num [errataLemma3Problem, matVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem errataLemma3Problem_x_eq_zero_of_isRelaxedSingleLevelFeasible
    {z : EuclideanSpace ℝ (Fin 1)} {x π0 : EuclideanSpace ℝ (Fin 2)}
    {y μy θy : EuclideanSpace ℝ (Fin 4)} {w π1 μw θw : EuclideanSpace ℝ (Fin 0)}
    (hfeas : errataLemma3Problem.IsRelaxedSingleLevelFeasible z x y w π0 π1 μy θy μw θw) :
    x = 0 := by
  rcases errataLemma3Problem.isRelaxedSingleLevelFeasible_iff.mp hfeas with ⟨hlead, hπ0, _, hkkt⟩
  rcases errataLemma3Problem.isLeaderRelaxedFeasible_iff.mp hlead with ⟨hx_eq, _, hx_bounds⟩
  change x 0 = x 1 at hx_eq
  rcases errataLemma3Problem.isFollowerRelaxedKKT_iff.mp hkkt with
    ⟨hmem, hμy, _, hθy, _, hstat, _⟩
  obtain ⟨_, hc1, hy_nn⟩ := errataLemma3Problem_mem_followerSet_iff.mp hmem
  have hθy2 : θy 2 = 0 := (isFiniteBoundMultiplier_iff.mp hθy).2 2 rfl
  have hstat2 := congrArg (· 2) hstat
  simp [errataLemma3Problem, matVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hθy2]
    at hstat2
  have hx1_zero : x 1 = 0 := by linarith [(hx_bounds 1).1, hπ0 1, hy_nn 3, hμy 2]
  ext j; fin_cases j <;> simp [hx_eq, hx1_zero]

/-- The continuous KKT relaxation of `errataLemma3Problem` has finite optimal value `0`. -/
theorem errataLemma3Problem_kktRelaxOptVal_eq_zero :
    errataLemma3Problem.kktRelaxOptVal = (0 : EReal) := by
  rw [BilevelSPEProblem.kktRelaxOptVal_def]
  refine le_antisymm (sSup_le fun _ ⟨z, x, y, w, π0, π1, μy, θy, μw, θw, hfeas, hr⟩ ↦ ?_) ?_
  · subst hr; rw [errataLemma3Problem_x_eq_zero_of_isRelaxedSingleLevelFeasible hfeas]
    simp [errataLemma3Problem]
  · have hsl := errataLemma3Problem.isSingleLevelFeasible_iff.mp
      errataLemma3Problem_isSingleLevelFeasible_zero
    exact le_sSup ⟨0, 0, WithLp.toLp 2 ![0, 0, 1, 0], 0, 0, 0, 0, 0, 0, 0,
      errataLemma3Problem.isRelaxedSingleLevelFeasible_iff.mpr
        ⟨hsl.1.toRelaxed, hsl.2.1, hsl.2.2.1, (errataLemma3Problem.isFollowerKKT_iff.mp
          hsl.2.2.2).1⟩, by simp [errataLemma3Problem]⟩

/-- Refutation of `kktRelaxOptVal = ⊤` on `errataLemma3Problem` despite all unamended ray
hypotheses holding. -/
theorem errataLemma3Problem_kktRelaxOptVal_ne_top :
    errataLemma3Problem.kktRelaxOptVal ≠ ⊤ := by
  rw [errataLemma3Problem_kktRelaxOptVal_eq_zero]; exact EReal.coe_ne_top 0

/-- The exact single-level KKT formulation of `errataLemma3Problem` has optimal value `0`. -/
theorem errataLemma3Problem_kktOptVal_eq_zero :
    errataLemma3Problem.kktOptVal = (0 : EReal) := by
  rw [BilevelSPEProblem.kktOptVal_def]
  refine le_antisymm (sSup_le fun _ ⟨z, x, y, w, π0, π1, μy, θy, μw, θw, hsl, hr⟩ ↦ ?_)
    (le_sSup ⟨0, 0, WithLp.toLp 2 ![0, 0, 1, 0], 0, 0, 0, 0, 0, 0, 0,
      errataLemma3Problem_isSingleLevelFeasible_zero, by simp [errataLemma3Problem]⟩)
  subst hr; rcases errataLemma3Problem.isSingleLevelFeasible_iff.mp hsl with ⟨hl, hp0, hp1, hk⟩
  rw [errataLemma3Problem_x_eq_zero_of_isRelaxedSingleLevelFeasible
    (errataLemma3Problem.isRelaxedSingleLevelFeasible_iff.mpr
      ⟨hl.toRelaxed, hp0, hp1, (errataLemma3Problem.isFollowerKKT_iff.mp hk).1⟩)]
  simp [errataLemma3Problem]

/-- The optimistic bilevel problem `errataLemma3Problem` has finite optimal value `0`. -/
theorem errataLemma3Problem_bilevelOptVal_eq_zero :
    errataLemma3Problem.bilevelOptVal = (0 : EReal) := by
  rw [BilevelSPEProblem.bilevelOptVal_def]
  refine le_antisymm (sSup_le fun _ ⟨z, x, π0, π1, hfeas, hr⟩ ↦ ?_)
    (le_sSup ⟨0, 0, 0, 0, errataLemma3Problem_isOptimisticBilevelFeasible_zero,
      by simp [errataLemma3Problem]⟩)
  subst hr
  rcases errataLemma3Problem.isOptimisticBilevelFeasible_iff.mp hfeas with
    ⟨hlead, hπ0, _, μy, θy, μw, θw, hdual⟩
  rcases errataLemma3Problem.isLeaderFeasible_iff.mp hlead with ⟨hrel, _, hx_int⟩
  rcases errataLemma3Problem.isLeaderRelaxedFeasible_iff.mp hrel with ⟨hx_eq, _, hx_bd⟩
  change x 0 = x 1 at hx_eq; obtain ⟨hx1_lo, hx1_hi⟩ := hx_bd 1
  simp only [errataLemma3Problem, WithLp.ofLp_toLp, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hx1_hi
  rcases eq_zero_or_one_of_unit_int hx1_lo hx1_hi
    (isMixedIntSet_iff.mp hx_int 1 (Set.mem_univ 1)) with hx1 | hx1
  · rw [show x = 0 by ext j; fin_cases j <;> simp [hx_eq, hx1]]; simp [errataLemma3Problem]
  · exfalso
    rcases errataLemma3Problem.isFollowerDualOptimal_iff.mp hdual with
      ⟨hμy, _, hθy, _, y, w, hmem, _, hdval⟩
    obtain ⟨hc0, hc1, hy_nn⟩ := errataLemma3Problem_mem_followerSet_iff.mp hmem
    have hy2 : y 2 = 0 := by linarith [hy_nn 2, hy_nn 3]
    have hy3 : y 3 = 0 := by linarith [hy_nn 2, hy_nn 3]
    let yTest : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![y 0, y 1, 1, 0]
    have hle : (radialPotentialPhi errataLemma3Problem.phi y : EReal) ≤
        (errataLemma3Problem.followerLagrangian x yTest 0 π0 π1 μy θy μw θw : EReal) := by
      rw [← hdval, BilevelSPEProblem.followerDualFun_def]; exact sInf_le ⟨(yTest, 0), rfl⟩
    rw [Subsingleton.elim π1 0, Subsingleton.elim μw 0, Subsingleton.elim θw 0,
      EReal.coe_le_coe_iff] at hle
    have hθy0 : ∀ i, θy i = 0 := fun i ↦ (isFiniteBoundMultiplier_iff.mp hθy).2 i rfl
    have hpot_diff : radialPotentialPhi errataLemma3Problem.phi yTest =
        radialPotentialPhi errataLemma3Problem.phi y - 1 / 2 := by
      rw [radialPotentialPhi_errataLemma3Problem, radialPotentialPhi_errataLemma3Problem]
      simp [yTest, hy2, hy3]; ring
    have hlag_val : errataLemma3Problem.followerLagrangian x yTest 0 π0 0 μy θy 0 0 =
        radialPotentialPhi errataLemma3Problem.phi yTest - π0 1 -
          (μy 0 * y 0 + μy 1 * y 1 + μy 2) := by
      rw [BilevelSPEProblem.followerLagrangian_def]
      simp [errataLemma3Problem, yTest, hθy0, hx1, show y 0 = y 1 + x 0 by linarith [hc0],
        PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_four, matVec_apply, Matrix.mulVec,
        dotProduct]; ring
    rw [hlag_val, hpot_diff] at hle
    linarith [hπ0 1, hμy 2, mul_nonneg (hμy 0) (hy_nn 0), mul_nonneg (hμy 1) (hy_nn 1)]

/-! ### 3. Nonnegative Price Infeasibility Witness (`sn-article_normal.tex:464-468`) -/

/-- One-dimensional bilevel problem satisfying all standing assumptions whose follower equilibrium
price multiplier is strictly negative, rendering the nonnegative-price bilevel and single-level
formulations infeasible. -/
def remark1Problem : BilevelSPEProblem (Fin 1) (Fin 1) (Fin 0) (Fin 1) (Fin 0) where
  closedLeaderSet := Set.univ; isClosed_closedLeaderSet := isClosed_univ
  convex_closedLeaderSet := convex_univ
  intZ := Set.univ; intX := Set.univ; cz := 0; cx := 0; zbar := 0; xbar := 0
  G0 := !![(-1 : ℝ)]; G1 := 0; H0 := 0; H1 := 0; h0 := WithLp.toLp 2 ![-1]; h1 := 0
  ybar := fun _ ↦ ⊤; wbar := Fin.elim0
  phi := fun y ↦ matVec (1 : Matrix (Fin 1) (Fin 1) ℝ) y + WithLp.toLp 2 ![-2]

/-- Symmetry and continuous differentiability of `remark1Problem.phi`. -/
theorem hasSymmetricJacobian_remark1Problem : HasSymmetricJacobian remark1Problem.phi :=
  hasSymmetricJacobian_affine 1 Matrix.transpose_one _

/-- Global strict monotonicity of `remark1Problem.phi`. -/
theorem isStrictlyMonotonePhi_remark1Problem : IsStrictlyMonotonePhi remark1Problem.phi :=
  isStrictlyMonotonePhi_affine 1 _ fun d hd ↦ by rw [matVec_one]; exact real_inner_self_pos.mpr hd

private theorem radialPotentialPhi_remark1Problem (y : EuclideanSpace ℝ (Fin 1)) :
    radialPotentialPhi remark1Problem.phi y = (1 / 2 : ℝ) * y 0 ^ 2 - 2 * y 0 := by
  change radialPotentialPhi (fun v ↦ matVec (1 : Matrix (Fin 1) (Fin 1) ℝ) v +
    WithLp.toLp 2 ![-2]) y = _
  rw [radialPotentialPhi_affine, matVec_one]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
    Matrix.cons_val_zero]; ring

/-- Nonemptiness of the leader feasible set of `remark1Problem`. -/
theorem remark1Problem_leaderFeasible_nonempty :
    ∃ z x, remark1Problem.IsLeaderFeasible z x :=
  ⟨0, 0, remark1Problem.isLeaderFeasible_iff.mpr ⟨remark1Problem.isLeaderRelaxedFeasible_iff.mpr
    ⟨trivial, fun i ↦ by fin_cases i; simp [remark1Problem],
      fun j ↦ by fin_cases j; simp [remark1Problem]⟩,
    isMixedIntSet_iff.mpr fun _ _ ↦ ⟨0, by simp⟩, isMixedIntSet_iff.mpr fun _ _ ↦ ⟨0, by simp⟩⟩⟩

private theorem remark1Problem_x_eq_zero_of_relaxed {z x : EuclideanSpace ℝ (Fin 1)}
    (hfeas : remark1Problem.IsLeaderRelaxedFeasible z x) : x = 0 := by
  obtain ⟨hx0, hx1⟩ := (remark1Problem.isLeaderRelaxedFeasible_iff.mp hfeas).2.2 0
  simp only [remark1Problem, PiLp.zero_apply] at hx1; ext j; fin_cases j; simp; linarith

private theorem remark1Problem_mem_followerSet_zero_iff
    {y : EuclideanSpace ℝ (Fin 1)} {w : EuclideanSpace ℝ (Fin 0)} :
    (y, w) ∈ remark1Problem.followerSet 0 ↔ y = WithLp.toLp 2 ![1] := by
  rw [BilevelSPEProblem.mem_followerSet_iff]
  refine ⟨fun ⟨heq, _, _, _⟩ ↦ ?_, fun hy ↦ ?_⟩
  · have h0 := congrArg (· 0) heq
    simp [remark1Problem, matVec_apply, Matrix.mulVec, dotProduct] at h0
    ext i; fin_cases i; simp; linarith
  · subst hy
    exact ⟨by ext k; fin_cases k; simp [remark1Problem, matVec_apply, Matrix.mulVec, dotProduct],
      Subsingleton.elim _ _, fun i ↦ by fin_cases i; simp [remark1Problem],
      fun j ↦ Fin.elim0 j⟩

/-- Nonemptiness of the follower variational inequality solution set for every leader-feasible
point of `remark1Problem`. -/
theorem remark1Problem_hasFollowerVISol : remark1Problem.HasFollowerVISol := by
  rw [BilevelSPEProblem.hasFollowerVISol_iff]; intro z x hfeas
  rw [remark1Problem_x_eq_zero_of_relaxed hfeas.toRelaxed]
  refine ⟨(WithLp.toLp 2 ![1], 0), remark1Problem.mem_followerVISolSet_iff.mpr
    (remark1Problem.isFollowerVISol_iff.mpr
      ⟨remark1Problem_mem_followerSet_zero_iff.mpr rfl, fun y' hy' ↦ ?_⟩)⟩
  rcases remark1Problem.mem_followerProjY_iff.mp hy' with ⟨w', hw'⟩
  rw [remark1Problem_mem_followerSet_zero_iff.mp hw', sub_self, inner_zero_right]

/-- Existence of a follower dual-optimal multiplier vector at `x = 0` for `remark1Problem` (with
negative price `π₀ = -1`). -/
theorem remark1Problem_exists_followerDualOptimal :
    ∃ π0 π1 μy θy μw θw, remark1Problem.IsFollowerDualOptimal 0 π0 π1 μy θy μw θw := by
  let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let π0Star : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  refine ⟨π0Star, 0, 0, 0, 0, 0, remark1Problem.isFollowerDualOptimal_iff.mpr
    ⟨fun _ ↦ le_rfl, fun j ↦ Fin.elim0 j, by simp, by simp, yStar, 0,
      remark1Problem_mem_followerSet_zero_iff.mpr rfl,
      isMinOn_iff.mpr fun p hp ↦ by rw [remark1Problem_mem_followerSet_zero_iff.mp hp], ?_⟩⟩
  rw [BilevelSPEProblem.followerDualFun_def]
  have hlag : ∀ y w, remark1Problem.followerLagrangian 0 y w π0Star 0 0 0 0 0 =
      (1 / 2 : ℝ) * (y 0 - 1) ^ 2 - 3 / 2 := fun y w ↦ by
    rw [BilevelSPEProblem.followerLagrangian_def, radialPotentialPhi_remark1Problem]
    simp [remark1Problem, π0Star, PiLp.inner_apply, matVec_apply, Matrix.mulVec, dotProduct]; ring
  refine le_antisymm (sInf_le ⟨(yStar, 0), ?_⟩) (le_sInf ?_)
  · dsimp only; rw [hlag, radialPotentialPhi_remark1Problem]; norm_num [yStar]
  · rintro _ ⟨p, rfl⟩; dsimp only
    rw [hlag, radialPotentialPhi_remark1Problem, EReal.coe_le_coe_iff]
    have hyStar0 : yStar 0 = 1 := by simp [yStar]
    rw [hyStar0]; nlinarith [sq_nonneg (p.1 0 - 1)]

/-- Every relaxed follower KKT multiplier at `x = 0` for `remark1Problem` satisfies `π₀ 0 < 0`. -/
theorem remark1Problem_pi0_neg_of_isFollowerRelaxedKKT
    {y π0 μy θy : EuclideanSpace ℝ (Fin 1)} {w π1 μw θw : EuclideanSpace ℝ (Fin 0)}
    (hkkt : remark1Problem.IsFollowerRelaxedKKT 0 y w π0 π1 μy θy μw θw) :
    π0 0 < 0 := by
  rcases remark1Problem.isFollowerRelaxedKKT_iff.mp hkkt with ⟨hmem, hμy, _, hθy, _, hstat, _⟩
  have hy := remark1Problem_mem_followerSet_zero_iff.mp hmem
  have hθy0 : θy 0 = 0 := (isFiniteBoundMultiplier_iff.mp hθy).2 0 rfl
  have hstat0 := congrArg (· 0) hstat; subst hy
  simp [remark1Problem, matVec_apply, Matrix.mulVec, dotProduct, hθy0] at hstat0; linarith [hμy 0]

/-- Every follower dual-optimal multiplier at `x = 0` for `remark1Problem` satisfies `π₀ 0 < 0`. -/
theorem remark1Problem_pi0_neg_of_isFollowerDualOptimal
    {π0 μy θy : EuclideanSpace ℝ (Fin 1)} {π1 μw θw : EuclideanSpace ℝ (Fin 0)}
    (hdual : remark1Problem.IsFollowerDualOptimal 0 π0 π1 μy θy μw θw) :
    π0 0 < 0 := by
  rcases remark1Problem.isFollowerDualOptimal_iff.mp hdual with
    ⟨hμy, _, hθy, _, y, w, hmem, _, hdval⟩
  rw [remark1Problem_mem_followerSet_zero_iff.mp hmem] at hdval
  have hθy0 : ∀ i, θy i = 0 := fun i ↦ (isFiniteBoundMultiplier_iff.mp hθy).2 i rfl
  let yTest : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  have hle : (radialPotentialPhi remark1Problem.phi (WithLp.toLp 2 ![1]) : EReal) ≤
      (remark1Problem.followerLagrangian 0 yTest 0 π0 π1 μy θy μw θw : EReal) := by
    rw [← hdval, BilevelSPEProblem.followerDualFun_def]; exact sInf_le ⟨(yTest, 0), rfl⟩
  rw [Subsingleton.elim π1 0, Subsingleton.elim μw 0, Subsingleton.elim θw 0,
    EReal.coe_le_coe_iff, BilevelSPEProblem.followerLagrangian_def,
    radialPotentialPhi_remark1Problem, radialPotentialPhi_remark1Problem] at hle
  simp [remark1Problem, yTest, hθy0, PiLp.inner_apply, matVec_apply, Matrix.mulVec, dotProduct]
    at hle
  linarith [hμy 0]

private theorem not_isSingleLevelFeasible_remark1Problem
    {z x y π0 μy θy : EuclideanSpace ℝ (Fin 1)} {w π1 μw θw : EuclideanSpace ℝ (Fin 0)} :
    ¬ remark1Problem.IsSingleLevelFeasible z x y w π0 π1 μy θy μw θw := fun hsl ↦ by
  rcases remark1Problem.isSingleLevelFeasible_iff.mp hsl with ⟨hlead, hπ0, _, hkkt⟩
  rw [remark1Problem_x_eq_zero_of_relaxed hlead.toRelaxed] at hkkt
  exact not_lt_of_ge (hπ0 0)
    (remark1Problem_pi0_neg_of_isFollowerRelaxedKKT (remark1Problem.isFollowerKKT_iff.mp hkkt).1)

/-- Infeasibility (`bilevelOptVal = ⊥`) of the optimistic bilevel program for `remark1Problem`. -/
theorem remark1Problem_bilevelOptVal_eq_bot : remark1Problem.bilevelOptVal = ⊥ := by
  rw [BilevelSPEProblem.bilevelOptVal_def, sSup_eq_bot]
  rintro _ ⟨z, x, π0, π1, hfeas, _⟩
  rcases remark1Problem.isOptimisticBilevelFeasible_iff.mp hfeas with
    ⟨hlead, hπ0, _, _, _, _, _, hdual⟩
  rw [remark1Problem_x_eq_zero_of_relaxed hlead.toRelaxed] at hdual
  exact (not_lt_of_ge (hπ0 0) (remark1Problem_pi0_neg_of_isFollowerDualOptimal hdual)).elim

/-- Infeasibility (`kktOptVal = ⊥`) of the KKT single-level formulation for `remark1Problem`. -/
theorem remark1Problem_kktOptVal_eq_bot : remark1Problem.kktOptVal = ⊥ := by
  rw [BilevelSPEProblem.kktOptVal_def, sSup_eq_bot]
  rintro _ ⟨_, _, _, _, _, _, _, _, _, _, hsl, _⟩
  exact (not_isSingleLevelFeasible_remark1Problem hsl).elim

/-- Infeasibility (`dualOptVal = ⊥`) of the duality single-level formulation for
`remark1Problem`. -/
theorem remark1Problem_dualOptVal_eq_bot : remark1Problem.dualOptVal = ⊥ := by
  rw [BilevelSPEProblem.dualOptVal_def, sSup_eq_bot]
  rintro _ ⟨_, _, _, _, _, _, _, _, _, _, hsl, _⟩
  exact (not_isSingleLevelFeasible_remark1Problem hsl).elim

end Papers.arxiv_2309_13502
