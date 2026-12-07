module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. W. M. C. Bertens, M. J. H. Anthonissen,
   J. H. M. ten Thije Boonkkamp, W. L. IJzerman, "An Iterative Least-Squares Method for the
   Hyperbolic Monge–Ampère Equation with Transport Boundary Condition", arXiv:2303.15459,
   https://arxiv.org/abs/2303.15459, DOI: https://doi.org/10.1137/22m1543252. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15459.VariationalPDE
public import Papers.arxiv_2303_15459.TestProblemsBox
public import PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallDomain

import Papers.arxiv_2303_15459.POptimAlgebra
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Verifiable PDE Boundary-Condition Counterexample for `arXiv:2303.15459`

Formal counterexample on canonical shared carriers for the variational PDE boundary discrepancy
identified in `main.tex`:

* `erratum_variable_alpha_robin_bc_tangential`: omitted normal inner product `· n̂` on `α ∇ m₁`
  in the spatially weighted Robin boundary condition (`main.tex:612`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

open MeasureTheory Set Metric
open scoped Gradient InnerProductSpace Laplacian Matrix Matrix.Norms.Frobenius

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ

private def coordProj (i : Fin 2) : E2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma coordProj_apply (i : Fin 2) (v : E2) : coordProj i v = v i :=
  rfl

private lemma e2_ext {x y : E2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i <;> [exact h0; exact h1]

private lemma hasGradientAt_iff_coord {f : E2 → ℝ} {x : E2} {a b : ℝ} :
    HasGradientAt f (e2 a b) x ↔ HasFDerivAt f (a • coordProj 0 + b • coordProj 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hL : (InnerProductSpace.toDual ℝ E2) (e2 a b) = a • coordProj 0 + b • coordProj 1 := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, add_apply,
      smul_apply, smul_eq_mul, coordProj_apply, e2_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [star_trivial]
    ring
  rw [hL]

/-! ### Spatially Weighted Robin BC Omitting `· n̂` (`main.tex:612`) -/

private lemma gradient_saddle_xy (x : E2) :
    gradient (fun y : E2 ↦ y 0 * y 1) x = e2 (x 1) (x 0) := by
  refine (hasGradientAt_iff_coord.mpr ?_).gradient
  have h := (coordProj 0).hasFDerivAt (x := x) |>.mul ((coordProj 1).hasFDerivAt (x := x))
  refine h.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, coordProj_apply]
  ring

private lemma jacobianMatrix2_saddle_xy (x : E2) :
    jacobianMatrix2 (gradient (fun y : E2 ↦ y 0 * y 1)) x = symMat2 0 0 1 := by
  have hm0 : (fun y : E2 ↦ gradient (fun z : E2 ↦ z 0 * z 1) y 0) = coordProj 1 := by
    ext y
    rw [gradient_saddle_xy, e2_apply]
    rfl
  have hm1 : (fun y : E2 ↦ gradient (fun z : E2 ↦ z 0 * z 1) y 1) = coordProj 0 := by
    ext y
    rw [gradient_saddle_xy, e2_apply]
    rfl
  ext i j
  rw [jacobianMatrix2_apply]
  fin_cases i <;> fin_cases j <;> dsimp
  · rw [hm0, (coordProj 1).fderiv]; simp [coordProj_apply]
  · rw [hm0, (coordProj 1).fderiv]; simp [coordProj_apply]
  · rw [hm1, (coordProj 0).fderiv]; simp [coordProj_apply]
  · rw [hm1, (coordProj 0).fderiv]; simp [coordProj_apply]

/-- Counterexample for omitting `· n̂` on `α ∇ m₁` in the spatially weighted Robin boundary
condition at `main.tex:612`: on the unit disk `D = unitBallNeumannDomain 2` with the classical
hyperbolic Monge–Ampère solution `u(x) = x₁ x₂`, `m = ∇ u`, `P = Matrix.of ![![0, 1], ![1, 0]]`,
spatially varying weight `α(x) = 1 / 4 + x₁² / 4 ∈ (0, 1)`, `m` achieves
`weightedFunctionalJ D α m P b = 0` and satisfies `IsWeightedRobinSolution D α P b m`, yet at
`x₀ = (1, 0) ∈ ∂D` (with outward normal `n̂ = (1, 0)` and `α(x₀) = 1 / 2`) the gradient
`∇ m₁(x₀) = (0, 1)` has nonzero tangential component `∇ m₁(x₀) - ⟪∇ m₁(x₀), n̂⟫ n̂ = (0, 1) ≠ 0`,
so `(1 - α) m₁ n̂ + α ∇ m₁` is not any scalar multiple of `n̂` and cannot match
`((1 - α) b₁ + α ⟪p₁, n̂⟫) n̂`. -/
theorem erratum_variable_alpha_robin_bc_tangential :
    (let D : GaussGreenBundle 2 := TauCeti.PDE.unitBallNeumannDomain 2
    let α : E2 → ℝ := fun x ↦ (1 / 4 : ℝ) + (1 / 4 : ℝ) * x 0 ^ 2
    let u : E2 → ℝ := fun x ↦ x 0 * x 1
    let m : E2 → E2 := gradient u
    let P : E2 → M2 := fun _ ↦ Matrix.of ![![0, 1], ![1, 0]]
    let b : E2 → E2 := m
    let x₀ : E2 := e2 1 0
    TauCeti.PDE.IsSmoothNeumannDomain (1 / 2) D ∧
      IsHyperbolicMASolution D.interiorSet D.interiorSet (fun _ _ ↦ 1) u ∧
      (∀ x ∈ closure D.interiorSet, 0 < α x ∧ α x < 1) ∧
      weightedFunctionalJ D α m P b = 0 ∧
      IsWeightedRobinSolution D α P b m ∧
      x₀ ∈ D.boundarySet ∧
      D.outwardNormal x₀ = e2 1 0 ∧
      gradient (fun y ↦ m y 0) x₀ = e2 0 1 ∧
      (1 - α x₀) * m x₀ 0 + α x₀ * ⟪gradient (fun y ↦ m y 0) x₀, D.outwardNormal x₀⟫_ℝ =
        (1 - α x₀) * b x₀ 0 + α x₀ * ⟪matCol (P x₀) 0, D.outwardNormal x₀⟫_ℝ ∧
      gradient (fun y ↦ m y 0) x₀ -
        ⟪gradient (fun y ↦ m y 0) x₀, D.outwardNormal x₀⟫_ℝ • D.outwardNormal x₀ = e2 0 1 ∧
      gradient (fun y ↦ m y 0) x₀ -
        ⟪gradient (fun y ↦ m y 0) x₀, D.outwardNormal x₀⟫_ℝ • D.outwardNormal x₀ ≠ 0 ∧
      ∀ c : ℝ,
        ((1 - α x₀) * m x₀ 0) • D.outwardNormal x₀ + α x₀ • gradient (fun y ↦ m y 0) x₀ ≠
          c • D.outwardNormal x₀) := by
  intro D α u m P b x₀
  have hD : TauCeti.PDE.IsSmoothNeumannDomain (1 / 2) D :=
    TauCeti.PDE.isSmoothNeumannDomain_unitBallNeumannDomain
      (by norm_num) (by norm_num) (by norm_num)
  have hconn : IsConnected D.interiorSet := by
    rw [TauCeti.PDE.unitBallNeumannDomain_interiorSet]
    exact Metric.isConnected_ball zero_lt_one
  have hu_cd : ContDiff ℝ ⊤ u := (coordProj 0).contDiff.mul (coordProj 1).contDiff
  have hm_cd : ContDiff ℝ 2 m :=
    TauCeti.PDE.contDiff_gradient (k := 2) (hu_cd.of_le le_top)
  have hα_cd : ContDiff ℝ 1 α :=
    contDiff_const.add (contDiff_const.mul ((coordProj 0).contDiff.pow 2))
  have hm_eq : ∀ y, m y = e2 (y 1) (y 0) := gradient_saddle_xy
  have hnorm_m : ∀ y, ‖m y‖ = ‖y‖ := fun y ↦ by
    have hsq : ‖m y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [hm_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp [e2_apply]
      ring
    nlinarith [norm_nonneg (m y), norm_nonneg y]
  have hm_invol : ∀ y, m (m y) = y := fun y ↦ by
    rw [hm_eq, hm_eq]
    refine e2_ext ?_ ?_ <;> simp [e2_apply]
  have hMA : IsHyperbolicMASolution D.interiorSet D.interiorSet (fun _ _ ↦ 1) u := by
    rw [isHyperbolicMASolution_iff]
    refine ⟨hD.isOpen, hconn, hD.isOpen, hconn, (hu_cd.of_le le_top).contDiffOn,
      fun _ _ ↦ (hu_cd.of_le le_top).contDiffAt, fun _ _ ↦ one_ne_zero, fun x _ ↦ ?_, ?_⟩
    · rw [← det_jacobianMatrix2_gradient (hm_cd.differentiable (by norm_num) x)]
      change (jacobianMatrix2 m x).det + (1 : ℝ) ^ 2 = 0
      rw [jacobianMatrix2_saddle_xy, det_symMat2]
      norm_num
    · rw [TauCeti.PDE.unitBallNeumannDomain_interiorSet, frontier_ball (0 : E2) one_ne_zero]
      ext y
      simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hnorm_m x).trans hx,
        fun hy ↦ ⟨m y, (hnorm_m y).trans hy, hm_invol y⟩⟩
  have hα_bd : ∀ x ∈ closure D.interiorSet, 0 < α x ∧ α x < 1 := fun x hx ↦ by
    rw [TauCeti.PDE.unitBallNeumannDomain_interiorSet, closure_ball (0 : E2) one_ne_zero,
      Metric.mem_closedBall, dist_zero_right] at hx
    have hx0_sq : x 0 ^ 2 ≤ 1 := by
      have h1 : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg (x 1)]
      nlinarith [norm_nonneg x]
    dsimp [α]
    exact ⟨by nlinarith [sq_nonneg (x 0)], by nlinarith⟩
  have hP_sym : ∀ x, P x = symMat2 0 0 1 := fun _ ↦ by
    dsimp [P]
    rw [symMat2_def]
  have hJ0 : weightedFunctionalJ D α m P b = 0 := by
    rw [weightedFunctionalJ_apply]
    have hI : (∫ x in D.interiorSet, α x * ‖jacobianMatrix2 m x - P x‖ ^ 2) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
        rw [hP_sym x, ← jacobianMatrix2_saddle_xy x, sub_self, norm_zero, sq, mul_zero, mul_zero]
    have hB : (∫ x in D.boundarySet, (1 - α x) * ‖m x - b x‖ ^ 2 ∂D.boundaryMeasure) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by simp [b]
    rw [hI, hB]
    ring
  have hgm0 : ∀ x, gradient (fun y ↦ m y 0) x = e2 0 1 := fun x ↦ by
    refine (hasGradientAt_iff_coord.mpr ?_).gradient
    have hfn : (fun y : E2 ↦ m y 0) = coordProj 1 := by
      ext y
      rw [hm_eq, e2_apply]
      rfl
    rw [hfn]
    simpa [zero_smul, one_smul, zero_add] using (coordProj 1).hasFDerivAt (x := x)
  have hgm1 : ∀ x, gradient (fun y ↦ m y 1) x = e2 1 0 := fun x ↦ by
    refine (hasGradientAt_iff_coord.mpr ?_).gradient
    have hfn : (fun y : E2 ↦ m y 1) = coordProj 0 := by
      ext y
      rw [hm_eq, e2_apply]
      rfl
    rw [hfn]
    simpa [zero_smul, one_smul, add_zero] using (coordProj 0).hasFDerivAt (x := x)
  have hm_cd0 : ContDiff ℝ 2 (fun y ↦ m y 0) := by
    have hfn : (fun y : E2 ↦ m y 0) = coordProj 1 := by
      ext y; rw [hm_eq, e2_apply]; rfl
    rw [hfn]
    exact (coordProj 1).contDiff
  have hm_cd1 : ContDiff ℝ 2 (fun y ↦ m y 1) := by
    have hfn : (fun y : E2 ↦ m y 1) = coordProj 0 := by
      ext y; rw [hm_eq, e2_apply]; rfl
    rw [hfn]
    exact (coordProj 0).contDiff
  have hdiv_const : ∀ (v : E2) (x : E2), fderivDivergence (fun _ ↦ v) x = 0 := fun v x ↦ by
    rw [fderivDivergence_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp
  have hgm0_fn : gradient (fun y ↦ m y 0) = fun _ ↦ e2 0 1 := funext hgm0
  have hgm1_fn : gradient (fun y ↦ m y 1) = fun _ ↦ e2 1 0 := funext hgm1
  have hsol : IsWeightedRobinSolution D α P b m := by
    refine isWeightedRobinSolution_iff.mpr ⟨hD.isOpen, hD.isBounded, hconn, hD.isGaussGreen,
      hm_cd.contDiffOn, fun _ _ ↦ (hm_cd.of_le one_le_two).contDiffAt, contDiff_const.contDiffOn,
      continuousOn_const, fun x _ ↦ hP_sym x ▸ symMat2_isSymm 0 0 1, hα_cd.contDiffOn,
      hα_cd.continuous.continuousOn, hα_bd,
      (hm_cd.of_le one_le_two).continuous.continuousOn, fun k ↦ ?_⟩
    match k with
    | 0 =>
      have hp0_fn : (fun y ↦ matCol (P y) 0) = fun _ ↦ e2 0 1 := by
        funext y; ext i; fin_cases i <;> simp [P]
      have hp0 : ∀ x, matCol (P x) 0 = e2 0 1 := fun x ↦ congrFun hp0_fn x
      refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
      · have hlap : Δ (fun y ↦ m y 0) x = 0 := by
          rw [← TauCeti.PDE.fderivDivergence_gradient_eq_laplacian hm_cd0 x, hgm0_fn,
            hdiv_const (e2 0 1) x]
        have hdivp : fderivDivergence (fun y ↦ matCol (P y) 0) x = 0 := by
          rw [hp0_fn, hdiv_const (e2 0 1) x]
        rw [hlap, hdivp, hgm0 x, hp0 x, mul_zero, add_zero, add_zero]
        exact real_inner_comm (e2 0 1) (gradient α x)
      · simp only [b, hgm0, hp0]
    | 1 =>
      have hp1_fn : (fun y ↦ matCol (P y) 1) = fun _ ↦ e2 1 0 := by
        funext y; ext i; fin_cases i <;> simp [P]
      have hp1 : ∀ x, matCol (P x) 1 = e2 1 0 := fun x ↦ congrFun hp1_fn x
      refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
      · have hlap : Δ (fun y ↦ m y 1) x = 0 := by
          rw [← TauCeti.PDE.fderivDivergence_gradient_eq_laplacian hm_cd1 x, hgm1_fn,
            hdiv_const (e2 1 0) x]
        have hdivp : fderivDivergence (fun y ↦ matCol (P y) 1) x = 0 := by
          rw [hp1_fn, hdiv_const (e2 1 0) x]
        rw [hlap, hdivp, hgm1 x, hp1 x, mul_zero, add_zero, add_zero]
        exact real_inner_comm (e2 1 0) (gradient α x)
      · simp only [b, hgm1, hp1]
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x₀, e2_apply]
    nlinarith [norm_nonneg x₀]
  have hx₀_mem : x₀ ∈ D.boundarySet := by
    rw [TauCeti.PDE.unitBallNeumannDomain_boundarySet, Metric.mem_sphere, dist_zero_right]
    exact hx₀_norm
  have hnormal : D.outwardNormal x₀ = e2 1 0 := by
    rw [TauCeti.PDE.unitBallNeumannDomain_outwardNormal]
    dsimp
    rw [hx₀_norm, inv_one, one_smul]
  have hinner0 : ⟪gradient (fun y ↦ m y 0) x₀, D.outwardNormal x₀⟫_ℝ = 0 := by
    rw [hgm0, hnormal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [e2_apply]
  have htan_eq : gradient (fun y ↦ m y 0) x₀ -
      ⟪gradient (fun y ↦ m y 0) x₀, D.outwardNormal x₀⟫_ℝ • D.outwardNormal x₀ = e2 0 1 := by
    rw [hinner0, hgm0, zero_smul, sub_zero]
  have htan_ne : e2 0 1 ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : E2 ↦ v 1) h
    simp [e2_apply] at h1
  have hαx₀ : α x₀ = 1 / 2 := by
    dsimp [α, x₀]
    simp [e2_apply]
    norm_num
  have hmx₀ : m x₀ 0 = 0 := by
    rw [hm_eq]
    simp [x₀, e2_apply]
  refine ⟨hD, hMA, hα_bd, hJ0, hsol, hx₀_mem, hnormal, hgm0 x₀,
    hsol.boundary_bc 0 x₀ hx₀_mem, htan_eq, htan_eq ▸ htan_ne, fun c heq ↦ ?_⟩
  have h1 := congrArg (fun v : E2 ↦ v 1) heq
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
    hnormal, hgm0, hαx₀, hmx₀] at h1
  simp [e2_apply] at h1

end Papers.arxiv_2303_15459

end
