module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Santoshi Subhalaxmi Ray and Manideepa Saha, "Newton-GSOR method for solving large-scale
unconstrained optimization problems", arXiv:2311.05311 (staged source, 2023-11-09; no vN suffix),
https://arxiv.org/abs/2311.05311. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Strong
public import TauCeti.Analysis.Calculus.Morse.Linearization

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondOrderExpansion

/-!
# Unconstrained Convex Optimality, Second-Order Taylor Model, and Newton Iteration

Formalization of Sections 1 and 2 (`SubS23.tex`, `(1.1)`–`(1.5)`, Theorem 2.1, `(2.1)`–`(2.4)`,
and Algorithm 1) of:

* Santoshi Subhalaxmi Ray and Manideepa Saha,
  *"Newton-GSOR method for solving large-scale unconstrained optimization problems"*,
  `arXiv:2311.05311` (staged source dated 2023-11-09; no `vN` version suffix).

## Main declarations

* Optimality, line search, and matrix descent directions:
  `Papers.arxiv_2311_05311.fermat_optimality_iff_gradient_eq_zero`,
  `Papers.arxiv_2311_05311.fermat_optimality_iff_gradient_eq_zero_of_contDiff_two`,
  `Papers.arxiv_2311_05311.lineSearchStep`, `Papers.arxiv_2311_05311.matrixDescentDir`,
  `Papers.arxiv_2311_05311.inner_grad_matrixDescentDir_neg_of_posDef`,
  `Papers.arxiv_2311_05311.exists_lineSearchStep_lt_of_inner_neg`.
* Hessian matrix and second-order Taylor model:
  `Papers.arxiv_2311_05311.hessianMatrix`,
  `Papers.arxiv_2311_05311.isSymm_hessianMatrix_of_contDiffAt`,
  `Papers.arxiv_2311_05311.quadTaylorModel`,
  `Papers.arxiv_2311_05311.isLittleO_sub_quadTaylorModel_of_contDiffAt_two`,
  `Papers.arxiv_2311_05311.isBigO_sub_quadTaylorModel_of_contDiffAt_three`,
  `Papers.arxiv_2311_05311.isMinOn_quadTaylorModel_iff`.
* Exact Newton direction, step, and repaired outer iteration:
  `Papers.arxiv_2311_05311.newtonDir`, `Papers.arxiv_2311_05311.hessianMatrix_mulVec_newtonDir`,
  `Papers.arxiv_2311_05311.newtonDir_eq_iff`, `Papers.arxiv_2311_05311.newtonStep`,
  `Papers.arxiv_2311_05311.newtonStep_eq_self_iff`,
  `Papers.arxiv_2311_05311.inner_grad_newtonDir_neg_of_posDef`,
  `Papers.arxiv_2311_05311.exists_step_lt_of_posDef_newtonDir`,
  `Papers.arxiv_2311_05311.newtonAlgIter`,
  `Papers.arxiv_2311_05311.newtonAlgIter_fixed_of_newtonDir_eq_zero`,
  `Papers.arxiv_2311_05311.newtonStep_quadratic_eq_min`.
* Section 1–2 source discrepancy witnesses on genuine `EuclideanSpace` objectives:
  `Papers.arxiv_2311_05311.erratum_steepest_ascent_and_neg_hessian`,
  `Papers.arxiv_2311_05311.erratum_newton_step_increases_strictly_convex`,
  `Papers.arxiv_2311_05311.erratum_alg1_sign_and_update`.

## Source correspondence

From `SubS23.tex`:

* `\eqref{eq1}`–`\eqref{eqn2}` & Theorem 2.1 (`\label{thm1}`, lines 118–129, 152–155):
  `Papers.arxiv_2311_05311.fermat_optimality_iff_gradient_eq_zero`,
  `Papers.arxiv_2311_05311.fermat_optimality_iff_gradient_eq_zero_of_contDiff_two`.
* `\eqref{eqn3}`–`\eqref{eqn4}` (lines 131–138):
  `Papers.arxiv_2311_05311.lineSearchStep`, `Papers.arxiv_2311_05311.matrixDescentDir`,
  `Papers.arxiv_2311_05311.matrixDescentDir_one_left`,
  `Papers.arxiv_2311_05311.inner_grad_matrixDescentDir_neg_of_posDef`.
* `\eqref{eq2}` / `(2.1)` (lines 157–159):
  `Papers.arxiv_2311_05311.hessianMatrix`, `Papers.arxiv_2311_05311.quadTaylorModel`,
  `Papers.arxiv_2311_05311.isLittleO_sub_quadTaylorModel_of_contDiffAt_two`,
  `Papers.arxiv_2311_05311.isBigO_sub_quadTaylorModel_of_contDiffAt_three`,
  `Papers.arxiv_2311_05311.isMinOn_quadTaylorModel_iff`.
* `(2.2)`–`(2.4)` (`\label{eq3}`, lines 161–176) & Algorithm 1 (`\label{alg1}`,
  lines 178–191):
  `Papers.arxiv_2311_05311.newtonDir`, `Papers.arxiv_2311_05311.hessianMatrix_mulVec_newtonDir`,
  `Papers.arxiv_2311_05311.newtonStep`, `Papers.arxiv_2311_05311.newtonAlgIter`,
  `Papers.arxiv_2311_05311.newtonStep_quadratic_eq_min`.

## Formalization Notes

* Line 138 (`C_k = -I` / `-C_k = H`): under `d_k = -C_k ∇f(x^{(k)})`, setting `C_k = -I` or
  `-C_k = H` gives an ascent direction (`+∇f` or `+H∇f`); steepest descent uses `C_k = I` and Newton
  uses `C_k = H⁻¹` (`Papers.arxiv_2311_05311.erratum_steepest_ascent_and_neg_hessian`).
* Equation `(1.5)` (line 140): an undamped pure Newton step (`α_k = 1`) need not satisfy
  `f(x^{(k+1)}) < f(x^{(k)})`, even for a `C^∞` strictly convex function with everywhere positive
  definite Hessian (`Papers.arxiv_2311_05311.erratum_newton_step_increases_strictly_convex`).
* Algorithm 1 lines 185 and 187: line 185 writes `-H⁻¹ f̂` for `f̂ = -∇f`, which flips the Newton
  sign to `+H⁻¹ ∇f`, and line 187 writes `x^{(k+1)} := x^{(k)} + α_k x^{(k)}` rather than
  `x^{(k)} + α_k d_k` (`Papers.arxiv_2311_05311.erratum_alg1_sign_and_update`).
-/

@[expose] public section

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped Gradient Matrix RealInnerProductSpace

namespace Papers.arxiv_2311_05311

/-! ### 1. First-order optimality, line search step, and matrix descent directions -/

section FirstOrder

variable {n : ℕ}

/-- **Fermat optimality equivalence on `EuclideanSpace ℝ (Fin n)`**: for a convex differentiable
objective `f : EuclideanSpace ℝ (Fin n) → ℝ`, `x` is a global minimizer iff `∇ f x = 0`. -/
theorem fermat_optimality_iff_gradient_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f)
    (x : EuclideanSpace ℝ (Fin n)) : IsMinOn f univ x ↔ ∇ f x = 0 :=
  isMinOn_iff_gradient_eq_zero_of_convexOn hf_conv (fun y ↦ (hf_diff y).hasGradientAt) x

/-- Twice continuously differentiable specialization of Fermat optimality on
`EuclideanSpace ℝ (Fin n)` for convex `C²` objectives. -/
theorem fermat_optimality_iff_gradient_eq_zero_of_contDiff_two {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_c2 : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) : IsMinOn f univ x ↔ ∇ f x = 0 :=
  fermat_optimality_iff_gradient_eq_zero hf_conv (hf_c2.differentiable (by norm_num)) x

/-- Single line-search update `x + α • d` on `EuclideanSpace ℝ (Fin n)`. -/
def lineSearchStep (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) : EuclideanSpace ℝ (Fin n) :=
  x + α • d

/-- Definitional formula for `Papers.arxiv_2311_05311.lineSearchStep`. -/
theorem lineSearchStep_def (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    lineSearchStep x d α = x + α • d := rfl

@[simp, grind =] theorem lineSearchStep_apply (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) (i : Fin n) :
    lineSearchStep x d α i = x i + α * d i := rfl

@[simp, grind =] theorem lineSearchStep_zero_alpha (x d : EuclideanSpace ℝ (Fin n)) :
    lineSearchStep x d 0 = x := by
  simp [lineSearchStep_def]

@[simp, grind =] theorem lineSearchStep_zero_dir (x : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    lineSearchStep x 0 α = x := by
  simp [lineSearchStep_def]

@[simp, grind =] theorem lineSearchStep_one (x d : EuclideanSpace ℝ (Fin n)) :
    lineSearchStep x d 1 = x + d := by
  simp [lineSearchStep_def]

/-- Matrix-preconditioned search direction `-(Matrix.toEuclideanLin C (∇ f x))`, representing
`-C ∇f(x)`. -/
noncomputable def matrixDescentDir (C : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  -(Matrix.toEuclideanLin C (∇ f x))

/-- Definitional formula for `Papers.arxiv_2311_05311.matrixDescentDir`. -/
theorem matrixDescentDir_def (C : Matrix (Fin n) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matrixDescentDir C f x = -(Matrix.toEuclideanLin C (∇ f x)) := rfl

@[simp, grind =] theorem matrixDescentDir_apply (C : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    matrixDescentDir C f x i = -(C *ᵥ (∇ f x).ofLp) i := rfl

/-- Steepest descent corresponds to `C = 1`, giving `matrixDescentDir 1 f x = -∇ f x`. -/
@[simp, grind =] theorem matrixDescentDir_one_left (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : matrixDescentDir 1 f x = -∇ f x := by
  simp [matrixDescentDir_def]

/-- Choosing `C = -1` reverses the sign to steepest ascent `+∇ f x`. -/
@[simp, grind =] theorem matrixDescentDir_neg_one_left (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : matrixDescentDir (-1) f x = ∇ f x := by
  rw [matrixDescentDir_def, map_neg, Matrix.toLpLin_one, LinearMap.neg_apply,
    LinearMap.id_apply, neg_neg]

/-- When `C` is positive definite and `∇ f x ≠ 0`, `matrixDescentDir C f x` is a strict descent
direction: `⟪∇ f x, matrixDescentDir C f x⟫ < 0`. -/
theorem inner_grad_matrixDescentDir_neg_of_posDef {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hg : ∇ f x ≠ 0) :
    ⟪∇ f x, matrixDescentDir C f x⟫ < 0 := by
  have hof : (∇ f x).ofLp ≠ 0 := fun h ↦ hg (WithLp.ofLp_injective 2 h)
  have hpos := hC.dotProduct_mulVec_pos hof
  rw [matrixDescentDir_def, inner_neg_right, neg_lt_zero, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.ofLp_toLpLin, Matrix.toLin'_apply, dotProduct_comm]
  exact hpos

/-- Any direction `d` satisfying `⟪∇ f x, d⟫ < 0` at a differentiable point `x` yields strict
objective decrease `f (lineSearchStep x d α) < f x` for all sufficiently small `α > 0`. -/
theorem exists_lineSearchStep_lt_of_inner_neg {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hd : ⟪∇ f x, d⟫ < 0) :
    ∃ δ > 0, ∀ α ∈ Ioo (0 : ℝ) δ, f (lineSearchStep x d α) < f x := by
  have hpath : HasDerivAt (fun α : ℝ ↦ lineSearchStep x d α) d 0 := by
    simpa [lineSearchStep_def] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hf0 : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ f x))
      (lineSearchStep x d 0) := by
    simpa [lineSearchStep_zero_alpha] using hf.hasGradientAt.hasFDerivAt
  have hderiv : HasDerivAt (fun α : ℝ ↦ f (lineSearchStep x d α)) ⟪∇ f x, d⟫ 0 := by
    simpa [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hpath
  have hlim : Tendsto (fun α : ℝ ↦ (f (lineSearchStep x d α) - f x) / α) (𝓝[≠] 0)
      (𝓝 ⟪∇ f x, d⟫) := by
    have hs := hderiv.tendsto_slope_zero
    simpa [slope, lineSearchStep_zero_alpha, smul_eq_mul, div_eq_inv_mul] using hs
  have hmem : ∀ᶠ α in 𝓝[≠] (0 : ℝ), (f (lineSearchStep x d α) - f x) / α < 0 :=
    hlim.eventually (Iio_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hmem
  obtain ⟨δ, hδ_pos, hδ⟩ := hmem
  refine ⟨δ, hδ_pos, fun α hα ↦ ?_⟩
  have hlt := hδ α (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hα.1] using hα.2)
    hα.1.ne'
  have hsub : f (lineSearchStep x d α) - f x < 0 := (div_neg_iff.mp hlt).elim
    (fun h ↦ absurd h.2 hα.1.not_gt) (fun h ↦ h.1)
  linarith

end FirstOrder

/-! ### 2. Hessian matrix and second-order Taylor quadratic model -/

section TaylorAndHessian

variable {n : ℕ}

/-- The `n × n` real Hessian matrix `H(f)(x)` of `f : EuclideanSpace ℝ (Fin n) → ℝ` at `x`,
defined as the matrix representation of `TauCeti.hessianOperator f x` in the standard orthonormal
basis `EuclideanSpace.basisFun (Fin n) ℝ`. -/
noncomputable def hessianMatrix (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (TauCeti.hessianOperator f x).toLinearMap

/-- Definitional formula for `Papers.arxiv_2311_05311.hessianMatrix`. -/
theorem hessianMatrix_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix f x = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (TauCeti.hessianOperator f x).toLinearMap := rfl

/-- Identification of `hessianMatrix f x` with `Matrix.toEuclideanLin.symm`. -/
theorem hessianMatrix_eq_toEuclideanLin_symm (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix f x = Matrix.toEuclideanLin.symm (TauCeti.hessianOperator f x).toLinearMap :=
  rfl

/-- Applying `Matrix.toEuclideanLin` to `hessianMatrix f x` recovers
`TauCeti.hessianOperator f x`. -/
@[simp, grind =] theorem toEuclideanLin_hessianMatrix (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (hessianMatrix f x) = (TauCeti.hessianOperator f x).toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

/-- Entrywise second-partial formula for `hessianMatrix f x`. -/
@[simp, grind =] theorem hessianMatrix_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix f x i j =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin n) ℝ j)
        (EuclideanSpace.basisFun (Fin n) ℝ i) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_hessianOperator_apply f x i j

/-- Matrix-vector multiplication by `hessianMatrix f x` equals applying
`TauCeti.hessianOperator f x`. -/
@[simp, grind =] theorem toLp_hessianMatrix_mulVec (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (hessianMatrix f x *ᵥ v.ofLp) = TauCeti.hessianOperator f x v := by
  change Matrix.toEuclideanLin (hessianMatrix f x) v = (TauCeti.hessianOperator f x).toLinearMap v
  rw [toEuclideanLin_hessianMatrix]

/-- Bilinear pairing of `hessianMatrix f x` with vectors `v, w` equals the second Fréchet
derivative `fderiv ℝ (fderiv ℝ f) x w v`. -/
theorem star_dotProduct_hessianMatrix_mulVec (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin n)) :
    star v.ofLp ⬝ᵥ (hessianMatrix f x *ᵥ w.ofLp) = fderiv ℝ (fderiv ℝ f) x w v := by
  have h1 : star v.ofLp ⬝ᵥ (hessianMatrix f x *ᵥ w.ofLp) =
      ⟪WithLp.toLp 2 (hessianMatrix f x *ᵥ w.ofLp), v⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp]
    simp only [star_trivial]
  rw [h1, toLp_hessianMatrix_mulVec, TauCeti.inner_hessianOperator_left]

/-- At any `C²` point `x`, `hessianMatrix f x` is symmetric. -/
theorem isSymm_hessianMatrix_of_contDiffAt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) : (hessianMatrix f x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, hessianMatrix_apply, hessianMatrix_apply]
  exact hf.isSymmSndFDerivAt (by norm_num) _ _

/-- Second-order Taylor quadratic model of `f` centered at `x`:
`f x + ⟪∇ f x, y - x⟫ + ½ (y - x)ᵀ H(x) (y - x)`. -/
noncomputable def quadTaylorModel (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + ⟪∇ f x, y - x⟫ +
    (2⁻¹ : ℝ) * (star (y - x).ofLp ⬝ᵥ (hessianMatrix f x *ᵥ (y - x).ofLp))

/-- Definitional formula for `Papers.arxiv_2311_05311.quadTaylorModel`. -/
theorem quadTaylorModel_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    quadTaylorModel f x y = f x + ⟪∇ f x, y - x⟫ +
      (2⁻¹ : ℝ) * (star (y - x).ofLp ⬝ᵥ (hessianMatrix f x *ᵥ (y - x).ofLp)) := rfl

@[simp, grind =] theorem quadTaylorModel_self (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : quadTaylorModel f x x = f x := by
  simp [quadTaylorModel_def]

/-- Expression of `quadTaylorModel` in terms of `fderiv ℝ f x` and `fderiv ℝ (fderiv ℝ f) x`. -/
theorem quadTaylorModel_eq_fderiv (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    quadTaylorModel f x y = f x + fderiv ℝ f x (y - x) +
      (2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ f) x (y - x) (y - x) := by
  rw [quadTaylorModel_def, star_dotProduct_hessianMatrix_mulVec,
    ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)),
    toDual_gradient]

/-- **Second-order Taylor approximation with `o(‖y - x‖²)` remainder under exact `C²` regularity**:
if `f` is `C²` at `x`, then `f y - quadTaylorModel f x y = o(‖y - x‖²)`. -/
theorem isLittleO_sub_quadTaylorModel_of_contDiffAt_two {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    (fun y ↦ f y - quadTaylorModel f x y) =o[𝓝 x] fun y ↦ ‖y - x‖ ^ 2 := by
  simp_rw [quadTaylorModel_eq_fderiv]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ f) x
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero)
  have hdist_mem : ∀ᶠ y in 𝓝 x, dist (fderiv ℝ (fderiv ℝ f) y) S < c :=
    Metric.tendsto_nhds.mp hcont2.tendsto c hc
  have hnorm_mem : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ (fderiv ℝ f) y - S‖ ≤ c := by
    filter_upwards [hdist_mem] with y hy
    rw [← dist_eq_norm (fderiv ℝ (fderiv ℝ f) y) S]
    exact hy.le
  have hball_mem : ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ 2 f y ∧ ‖fderiv ℝ (fderiv ℝ f) y - S‖ ≤ c :=
    hev.and hnorm_mem
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp hball_mem
  have hsymm : ∀ v w, S v w = S w v := fun v w ↦ hf.isSymmSndFDerivAt (by norm_num) v w
  let h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun y ↦ fderiv ℝ f y - fderiv ℝ f x - S (y - x)
  have hh_bound : ∀ y ∈ Metric.ball x r, ‖h y‖ ≤ c * ‖y - x‖ := by
    intro y hy
    have hh' : ∀ z ∈ Metric.ball x r, HasFDerivWithinAt h (fderiv ℝ (fderiv ℝ f) z - S)
        (Metric.ball x r) z := by
      intro z hz
      have hz2 := (hr z (Metric.mem_ball.mp hz)).1
      have hD2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
        ((hz2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have hS_lin : HasFDerivAt (fun w ↦ S (w - x)) S z :=
        S.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
      exact ((hD2.sub_const (fderiv ℝ f x)).sub hS_lin).hasFDerivWithinAt
    have hmv := (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le hh'
      (fun z hz ↦ (hr z (Metric.mem_ball.mp hz)).2) (Metric.mem_ball_self hr_pos) hy
    simpa [h] using hmv
  filter_upwards [Metric.ball_mem_nhds x hr_pos] with y hy
  have hsub_ball : Metric.closedBall x ‖y - x‖ ⊆ Metric.ball x r := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball]
    exact hz.trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hy)
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ f z - f x - fderiv ℝ f x (z - x) - (2⁻¹ : ℝ) * S (z - x) (z - x)
  have hg' : ∀ z ∈ Metric.closedBall x ‖y - x‖,
      HasFDerivWithinAt g (h z) (Metric.closedBall x ‖y - x‖) z := by
    intro z hz
    have hz2 := (hr z (Metric.mem_ball.mp (hsub_ball hz))).1
    have hfz : HasFDerivAt f (fderiv ℝ f z) z :=
      (hz2.differentiableAt (by norm_num)).hasFDerivAt
    have hq : HasFDerivAt (fun w ↦ (2⁻¹ : ℝ) * S (w - x) (w - x)) (S (z - x)) z := by
      refine (((S.hasFDerivAt_apply_self (z - x)).comp z
        ((hasFDerivAt_id z).sub_const x)).const_smul (2⁻¹ : ℝ)).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        add_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.id_apply, hsymm v (z - x), smul_eq_mul]
      ring
    have hlin : HasFDerivAt (fun w ↦ fderiv ℝ f x (w - x)) (fderiv ℝ f x) z :=
      (fderiv ℝ f x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
    exact (((hfz.sub_const (f x)).sub hlin).sub hq).congr_fderiv
      (by ext v; simp [h]) |>.hasFDerivWithinAt
  have hbound_g : ∀ z ∈ Metric.closedBall x ‖y - x‖, ‖h z‖ ≤ c * ‖y - x‖ := by
    intro z hz
    have hzb := hsub_ball hz
    have hzn : ‖z - x‖ ≤ ‖y - x‖ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    exact (hh_bound z hzb).trans (mul_le_mul_of_nonneg_left hzn hc.le)
  have hmv2 := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hg'
    hbound_g (Metric.mem_closedBall_self (norm_nonneg _))
    (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]))
  have hg0 : g x = 0 := by simp [g]
  rw [hg0, sub_zero] at hmv2
  have hge : f y - (f x + fderiv ℝ f x (y - x) + (2⁻¹ : ℝ) * S (y - x) (y - x)) = g y := by
    simp only [g, S]; ring
  rw [hge, Real.norm_of_nonneg (sq_nonneg _)]
  exact hmv2.trans_eq (by ring)

/-- **Second-order Taylor approximation with `O(‖y - x‖³)` remainder under `C³` regularity**:
if `f` is `C³` at `x`, then `f y - quadTaylorModel f x y = O(‖y - x‖³)`. -/
theorem isBigO_sub_quadTaylorModel_of_contDiffAt_three {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 3 f x) :
    (fun y ↦ f y - quadTaylorModel f x y) =O[𝓝 x] fun y ↦ ‖y - x‖ ^ 3 := by
  have h3 := hf.isBigO_sub_taylor_two
  refine h3.congr_left fun y ↦ ?_
  rw [quadTaylorModel_eq_fderiv, smul_eq_mul]
  ring

end TaylorAndHessian

/-! ### 3. Newton direction, step, quadratic minimization, and repaired Algorithm 1 -/

section NewtonAndAlg1

variable {n : ℕ}

/-- The exact Newton search direction `-H(x)⁻¹ ∇f(x)`. -/
noncomputable def newtonDir (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  matrixDescentDir (hessianMatrix f x)⁻¹ f x

/-- Definitional formula for `Papers.arxiv_2311_05311.newtonDir`. -/
theorem newtonDir_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    newtonDir f x = matrixDescentDir (hessianMatrix f x)⁻¹ f x := rfl

@[simp, grind =] theorem newtonDir_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    newtonDir f x i = -((hessianMatrix f x)⁻¹ *ᵥ (∇ f x).ofLp) i := rfl

/-- When `H(x)` is invertible, `newtonDir f x` solves the Newton linear system
`H(x) *ᵥ d = -∇f(x)` (`H d = f̂` with `f̂ = -∇f(x)`). -/
theorem hessianMatrix_mulVec_newtonDir {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hH : IsUnit (hessianMatrix f x)) :
    hessianMatrix f x *ᵥ (newtonDir f x).ofLp = -(∇ f x).ofLp := by
  have hdet : IsUnit (hessianMatrix f x).det :=
    (hessianMatrix f x).isUnit_iff_isUnit_det.mp hH
  change hessianMatrix f x *ᵥ (-((hessianMatrix f x)⁻¹ *ᵥ (∇ f x).ofLp)) = -(∇ f x).ofLp
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Operator form of the Newton equation: `TauCeti.hessianOperator f x (newtonDir f x) = -∇ f x`. -/
theorem hessianOperator_newtonDir {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hH : IsUnit (hessianMatrix f x)) :
    TauCeti.hessianOperator f x (newtonDir f x) = -∇ f x := by
  apply WithLp.ofLp_injective 2
  rw [← toLp_hessianMatrix_mulVec]
  exact hessianMatrix_mulVec_newtonDir hH

/-- Uniqueness characterization of the Newton linear system `H(x) *ᵥ d = -∇f(x)`. -/
theorem newtonDir_eq_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {x d : EuclideanSpace ℝ (Fin n)}
    (hH : IsUnit (hessianMatrix f x)) :
    hessianMatrix f x *ᵥ d.ofLp = -(∇ f x).ofLp ↔ d = newtonDir f x := by
  refine ⟨fun hd ↦ ?_, fun h ↦ h ▸ hessianMatrix_mulVec_newtonDir hH⟩
  exact WithLp.ofLp_injective 2 ((Matrix.mulVec_injective_iff_isUnit.mpr hH)
    (hd.trans (hessianMatrix_mulVec_newtonDir hH).symm))

/-- Exact undamped Newton update `x + newtonDir f x` (`α = 1`). -/
noncomputable def newtonStep (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  lineSearchStep x (newtonDir f x) 1

/-- Definitional formula for `Papers.arxiv_2311_05311.newtonStep`. -/
theorem newtonStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    newtonStep f x = lineSearchStep x (newtonDir f x) 1 := rfl

theorem newtonStep_eq_add (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    newtonStep f x = x + newtonDir f x :=
  lineSearchStep_one x (newtonDir f x)

/-- Fixed points of `newtonStep f` coincide with critical points `∇ f x = 0` whenever `H(x)` is
invertible. -/
theorem newtonStep_eq_self_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hH : IsUnit (hessianMatrix f x)) : newtonStep f x = x ↔ ∇ f x = 0 := by
  rw [newtonStep_eq_add, add_eq_left]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := hessianMatrix_mulVec_newtonDir hH
    rw [h] at hmul
    simp only [WithLp.ofLp_zero, Matrix.mulVec_zero] at hmul
    exact WithLp.ofLp_injective 2 (neg_eq_zero.mp hmul.symm)
  · ext i
    simp [newtonDir_apply, h]

/-- When `H(x)` is positive definite and `∇ f x ≠ 0`, `newtonDir f x` is a strict descent
direction. -/
theorem inner_grad_newtonDir_neg_of_posDef {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hH : (hessianMatrix f x).PosDef) (hg : ∇ f x ≠ 0) :
    ⟪∇ f x, newtonDir f x⟫ < 0 :=
  inner_grad_matrixDescentDir_neg_of_posDef hH.inv hg

/-- When `f` is differentiable at `x`, `H(x).PosDef`, and `∇ f x ≠ 0`, damped Newton steps along
`newtonDir f x` strictly decrease `f` for all sufficiently small `α > 0`. -/
theorem exists_step_lt_of_posDef_newtonDir {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hH : (hessianMatrix f x).PosDef) (hg : ∇ f x ≠ 0) :
    ∃ δ > 0, ∀ α ∈ Ioo (0 : ℝ) δ, f (lineSearchStep x (newtonDir f x) α) < f x :=
  exists_lineSearchStep_lt_of_inner_neg hf (inner_grad_newtonDir_neg_of_posDef hH hg)

private lemma inner_toEuclideanLin_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin M u, v⟫ = star v.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]

/-- **Minimization of the second-order Taylor model**: when `H(x).PosDef`, `y` globally minimizes
`quadTaylorModel f x` iff `y = newtonStep f x` (connecting `(2.1)` to `(2.2)`–`(2.3)`). -/
theorem isMinOn_quadTaylorModel_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hH : (hessianMatrix f x).PosDef) :
    IsMinOn (quadTaylorModel f x) univ y ↔ y = newtonStep f x := by
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ quadTaylorModel f x z
  have hH_sym : (hessianMatrix f x).IsSymm := hH.isHermitian
  have hgrad_q : ∀ z, HasGradientAt q (∇ f x + Matrix.toEuclideanLin (hessianMatrix f x) (z - x))
      z := by
    intro z
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdiff_lin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ f x + ⟪∇ f x, w - x⟫)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ f x)) z := by
      have hid := (hasFDerivAt_id (𝕜 := ℝ) z).sub_const x
      have h1 := ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ f x)).hasFDerivAt.comp
        z hid).const_add (f x)
      simpa using h1
    let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      fderiv ℝ (fderiv ℝ f) x
    have hdiff_q : HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin n) ↦
          (2⁻¹ : ℝ) * (star (w - x).ofLp ⬝ᵥ (hessianMatrix f x *ᵥ (w - x).ofLp)))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (Matrix.toEuclideanLin (hessianMatrix f x) (z - x))) z := by
      have heq : (fun w : EuclideanSpace ℝ (Fin n) ↦
            (2⁻¹ : ℝ) * (star (w - x).ofLp ⬝ᵥ (hessianMatrix f x *ᵥ (w - x).ofLp))) =
          fun w ↦ (2⁻¹ : ℝ) • B (w - x) (w - x) := by
        ext w
        rw [star_dotProduct_hessianMatrix_mulVec, smul_eq_mul]
      rw [heq]
      have hB_sym : ∀ u v, B u v = B v u := fun u v ↦ by
        have h1 := star_dotProduct_hessianMatrix_mulVec f x v u
        have h2 := star_dotProduct_hessianMatrix_mulVec f x u v
        have h3 : star v.ofLp ⬝ᵥ (hessianMatrix f x *ᵥ u.ofLp) =
            star u.ofLp ⬝ᵥ (hessianMatrix f x *ᵥ v.ofLp) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH_sym.eq, dotProduct_comm]
          simp
        linarith
      refine (((B.hasFDerivAt_apply_self (z - x)).comp z
        ((hasFDerivAt_id z).sub_const x)).const_smul (2⁻¹ : ℝ)).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        add_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.id_apply, hB_sym v (z - x), smul_eq_mul,
        InnerProductSpace.toDual_apply_apply]
      have hB_eq : B (z - x) v = ⟪Matrix.toEuclideanLin (hessianMatrix f x) (z - x), v⟫ := by
        rw [inner_toEuclideanLin_real, star_dotProduct_hessianMatrix_mulVec]
      rw [hB_eq]
      ring
    rw [map_add]
    exact (hdiff_lin.add hdiff_q).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hconv_q : ConvexOn ℝ univ q := by
    rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ (fun z _ ↦ hgrad_q z)]
    intro a _ b _
    have hdiff_ab :
        (∇ f x + Matrix.toEuclideanLin (hessianMatrix f x) (b - x)) -
          (∇ f x + Matrix.toEuclideanLin (hessianMatrix f x) (a - x)) =
        Matrix.toEuclideanLin (hessianMatrix f x) (b - a) := by
      have hsub : (b - x) - (a - x) = b - a := by abel
      rw [add_sub_add_left_eq_sub, ← map_sub, hsub]
    rw [hdiff_ab, inner_toEuclideanLin_real]
    exact hH.posSemidef.dotProduct_mulVec_nonneg _
  rw [isMinOn_iff_gradient_eq_zero_of_convexOn hconv_q hgrad_q y]
  rw [add_eq_zero_iff_eq_neg']
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmv : hessianMatrix f x *ᵥ (y - x).ofLp = -(∇ f x).ofLp := by
      have h' := congrArg WithLp.ofLp h
      rwa [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_neg] at h'
    have hd : y - x = newtonDir f x := (newtonDir_eq_iff hH.isUnit).mp hmv
    rw [newtonStep_eq_add, ← hd]
    abel
  · rw [h, newtonStep_eq_add, add_sub_cancel_left]
    apply WithLp.ofLp_injective 2
    exact hessianMatrix_mulVec_newtonDir hH.isUnit

/-- Repaired Algorithm 1 outer Newton iterate: `x^{(k+1)} = x^{(k)} + d_k` (`α_k = 1`, with
`d_k = H(x_k)⁻¹ (-∇f(x_k))`), repeated `k` times from `x₀`. -/
noncomputable def newtonAlgIter (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (newtonStep f)^[k] x₀

/-- Definitional formula for `Papers.arxiv_2311_05311.newtonAlgIter`. -/
theorem newtonAlgIter_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) : newtonAlgIter f x₀ k = (newtonStep f)^[k] x₀ := rfl

@[simp, grind =] theorem newtonAlgIter_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : newtonAlgIter f x₀ 0 = x₀ := rfl

@[simp, grind =] theorem newtonAlgIter_succ (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    newtonAlgIter f x₀ (k + 1) = newtonStep f (newtonAlgIter f x₀ k) :=
  Function.iterate_succ_apply' (newtonStep f) k x₀

/-- Termination property for repaired Algorithm 1: if `newtonDir f x = 0`, then `newtonStep f x = x`
and `newtonAlgIter f x k = x` for all `k : ℕ`. -/
theorem newtonAlgIter_fixed_of_newtonDir_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hd : newtonDir f x = 0) (k : ℕ) :
    newtonAlgIter f x k = x := by
  have hstep : newtonStep f x = x := by rw [newtonStep_eq_add, hd, add_zero]
  induction k with
  | zero => rfl
  | succ k ih => rw [newtonAlgIter_succ, ih, hstep]

/-- **One-step exact convergence of repaired Algorithm 1 on SPD quadratics**: for any symmetric
positive definite `A : Matrix (Fin n) (Fin n) ℝ`, `b : EuclideanSpace ℝ (Fin n)`, and `c : ℝ`,
the quadratic objective `q(x) = ½ xᵀ A x - ⟪b, x⟫ + c` satisfies `newtonStep q x = A⁻¹ b`
(the unique global minimizer) for every starting point `x`. -/
theorem newtonStep_quadratic_eq_min {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    let q : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun z ↦ (2⁻¹ : ℝ) * (star z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)) - ⟪b, z⟫ + c
    let xStar : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin A⁻¹ b
    newtonStep q x = xStar ∧ IsMinOn q univ xStar := by
  intro q xStar
  have hAsym : A.IsSymm := hA.isHermitian
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.comp
      (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hL_apply : ∀ u v, L u v = ⟪Matrix.toEuclideanLin A u, v⟫ := fun _ _ ↦ rfl
  have hL_sym : ∀ u v, L u v = L v u := fun u v ↦ by
    rw [hL_apply, hL_apply, inner_toEuclideanLin_real, inner_toEuclideanLin_real,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsym.eq, dotProduct_comm]
    simp
  have hB : ∀ z : EuclideanSpace ℝ (Fin n),
      HasGradientAt q (Matrix.toEuclideanLin A z - b) z := by
    intro z
    rw [hasGradientAt_iff_hasFDerivAt]
    have hq_eq : q = fun w ↦ (2⁻¹ : ℝ) • L w w - ⟪b, w⟫ + c := by
      ext w
      simp only [q, hL_apply, inner_toEuclideanLin_real, smul_eq_mul]
    have hdiff1 : HasFDerivAt (fun w ↦ (2⁻¹ : ℝ) • L w w)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (Matrix.toEuclideanLin A z)) z := by
      refine ((L.hasFDerivAt_apply_self z).const_smul (2⁻¹ : ℝ)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, hL_sym v z,
        smul_eq_mul, InnerProductSpace.toDual_apply_apply, hL_apply]
      ring
    have hdiff2 : HasFDerivAt (fun w ↦ ⟪b, w⟫)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) b) z :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) b).hasFDerivAt
    rw [hq_eq, map_sub]
    exact (hdiff1.sub hdiff2).add_const c
  have hgrad_eq : ∇ q = fun z ↦ Matrix.toEuclideanLin A z - b :=
    funext fun z ↦ (hB z).gradient
  have hH_eq : hessianMatrix q x = A := by
    have hfgrad : fderiv ℝ (∇ q) x = (Matrix.toEuclideanLin A).toContinuousLinearMap := by
      rw [hgrad_eq]
      exact ((Matrix.toEuclideanLin A).toContinuousLinearMap.hasFDerivAt.sub_const b).fderiv
    have hop : TauCeti.hessianOperator q x = (Matrix.toEuclideanLin A).toContinuousLinearMap := by
      rw [← TauCeti.fderiv_gradient, hfgrad]
    rw [hessianMatrix_eq_toEuclideanLin_symm, hop]
    exact Matrix.toEuclideanLin.symm_apply_apply A
  have hstep : newtonStep q x = xStar := by
    rw [newtonStep_eq_add, newtonDir_def, matrixDescentDir_def, hH_eq, hgrad_eq]
    have hmul : Matrix.toEuclideanLin A⁻¹ (Matrix.toEuclideanLin A x - b) =
        x - Matrix.toEuclideanLin A⁻¹ b := by
      rw [map_sub, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA.isUnit),
        Matrix.toLpLin_one, LinearMap.id_apply]
    rw [hmul]
    simp only [xStar]
    abel
  have hconv : ConvexOn ℝ univ q := by
    rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ (fun z _ ↦ hB z)]
    intro u _ v _
    rw [show (Matrix.toEuclideanLin A v - b) - (Matrix.toEuclideanLin A u - b) =
        Matrix.toEuclideanLin A (v - u) by rw [sub_sub_sub_cancel_right, ← map_sub]]
    rw [inner_toEuclideanLin_real]
    exact hA.posSemidef.dotProduct_mulVec_nonneg _
  have hmin : IsMinOn q univ xStar := by
    rw [fermat_optimality_iff_gradient_eq_zero hconv (fun z ↦ (hB z).differentiableAt), hgrad_eq]
    simp only [xStar, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit),
      Matrix.toLpLin_one, LinearMap.id_apply, sub_self]
  exact ⟨hstep, hmin⟩

end NewtonAndAlg1

/-! ### 4. Compiled-source discrepancy counterexamples (Sections 1 and 2) -/

section ErrataWitnesses

private lemma grad_half_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ (2⁻¹ : ℝ) * ‖y‖ ^ 2) x = x := by
  have h := TauCeti.gradient_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin n)) 1 0 x
  simpa [one_div, add_zero, one_smul] using h

private lemma hessianMatrix_half_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin n) ↦ (2⁻¹ : ℝ) * ‖y‖ ^ 2) x = 1 := by
  have hg : ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ (2⁻¹ : ℝ) * ‖y‖ ^ 2) = id :=
    funext grad_half_norm_sq
  have hop : TauCeti.hessianOperator
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (2⁻¹ : ℝ) * ‖y‖ ^ 2) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← TauCeti.fderiv_gradient, hg, fderiv_id]
  rw [hessianMatrix_eq_toEuclideanLin_symm, hop]
  exact Matrix.toLpLin_symm_id 2

/-- **Source discrepancy witness (Section 1 line 138)**: on the smooth `1`-strongly convex
objective `f(x) = ½ ‖x‖²` over `EuclideanSpace ℝ (Fin 2)`, taking `C = -1` (or `-C = H(x)`) in
`d_k = -C ∇f(x)` yields `+x` — an ascent direction (`⟪∇f(x), d⟫ = ‖x‖² > 0` and
`f(x + d) > f(x)`) rather than steepest descent or Newton's direction. -/
theorem erratum_steepest_ascent_and_neg_hessian :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (2⁻¹ : ℝ) * ‖x‖ ^ 2
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    ContDiff ℝ ⊤ f ∧ StrongConvexOn univ 1 f ∧ ∇ f x = x ∧ hessianMatrix f x = 1 ∧
      matrixDescentDir (-1) f x = x ∧
      matrixDescentDir (-(hessianMatrix f x)) f x = x ∧
      0 < ⟪∇ f x, matrixDescentDir (-1) f x⟫ ∧
      f x < f (lineSearchStep x (matrixDescentDir (-1) f x) 1) := by
  intro f x
  have hf_cinfty : ContDiff ℝ ⊤ f := by
    have heq : f = fun y : EuclideanSpace ℝ (Fin 2) ↦
        (2⁻¹ : ℝ) * ((innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0) y) ^ 2 +
          (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1) y) ^ 2) := by
      ext y
      dsimp only [f]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [EuclideanSpace.basisFun_apply, PiLp.inner_apply, Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact contDiff_const.mul
      (((innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)).contDiff.pow 2).add
        ((innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1)).contDiff.pow 2))
  have hsc : StrongConvexOn univ 1 f := by
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun y _ ↦ ((hf_cinfty.differentiable (by simp)) y).hasGradientAt)]
    intro u _ v _
    rw [grad_half_norm_sq v, grad_half_norm_sq u, real_inner_self_eq_norm_sq, one_mul]
  have hx_grad : ∇ f x = x := grad_half_norm_sq x
  have hx_hess : hessianMatrix f x = 1 := hessianMatrix_half_norm_sq x
  have hd_neg1 : matrixDescentDir (-1) f x = x := by
    rw [matrixDescentDir_neg_one_left, hx_grad]
  have hd_negH : matrixDescentDir (-(hessianMatrix f x)) f x = x := by
    rw [hx_hess, hd_neg1]
  have hx_norm : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x, Fin.sum_univ_two]
  refine ⟨hf_cinfty, hsc, hx_grad, hx_hess, hd_neg1, hd_negH, ?_, ?_⟩
  · rw [hx_grad, hd_neg1, real_inner_self_eq_norm_sq, hx_norm]
    norm_num
  · rw [hd_neg1, lineSearchStep_one, ← two_smul ℝ x]
    simp only [f, norm_smul, Real.norm_of_nonneg zero_le_two, hx_norm]
    norm_num

/-- **Source discrepancy witness (Section 1 `(1.5)`, line 140)**: on the `C^∞` strictly convex
objective `f(x) = √(1 + (x 0)²)` over `EuclideanSpace ℝ (Fin 1)` (whose Hessian is positive definite
everywhere), the undamped pure Newton step from `x = !₂[2]` produces `newtonStep f x = !₂[-8]`,
strictly increasing `f` (`√5 < √65`). -/
theorem erratum_newton_step_increases_strictly_convex :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ √(1 + (x 0) ^ 2)
    let x : EuclideanSpace ℝ (Fin 1) := !₂[2]
    ContDiff ℝ ⊤ f ∧ StrictConvexOn ℝ univ f ∧ (∀ z, (hessianMatrix f z).PosDef) ∧
      ∇ f x ≠ 0 ∧ newtonStep f x = !₂[-8] ∧ f x < f (newtonStep f x) := by
  intro f x
  let g : ℝ → ℝ := fun t ↦ √(1 + t ^ 2)
  have hg_pos : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t ↦ by positivity
  have hg_cinfty : ContDiff ℝ ⊤ g :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun t ↦ (hg_pos t).ne')
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t / √(1 + t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_add 1)
    convert h1.sqrt (hg_pos t).ne' using 1
    ring
  have hg_deriv2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s / √(1 + s ^ 2))
      ((1 + t ^ 2) ^ (-(3 : ℝ) / 2)) t := by
    intro t
    have hsq : HasDerivAt (fun s : ℝ ↦ √(1 + s ^ 2)) (t / √(1 + t ^ 2)) t := hg_deriv t
    have hdiv := HasDerivAt.div (hasDerivAt_id t) hsq (Real.sqrt_pos.mpr (hg_pos t)).ne'
    refine hdiv.congr_deriv ?_
    have hrpos : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (hg_pos t)
    have hrpow : ((1 + t ^ 2) ^ (-(3 : ℝ) / 2)) = (1 + t ^ 2)⁻¹ * (√(1 + t ^ 2))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hg_pos t).le, ← Real.rpow_neg_one (1 + t ^ 2),
        ← Real.rpow_add (hg_pos t)]
      congr 1; norm_num
    rw [hrpow, id_eq]
    have hsq_sq : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (hg_pos t).le
    field_simp [hrpos.ne']
    nlinarith [hsq_sq]
  have hg_strict_conv : StrictConvexOn ℝ univ g := by
    refine strictConvexOn_univ_of_deriv2_pos hg_cinfty.continuous fun t ↦ ?_
    have hderiv_fun : deriv g = fun s : ℝ ↦ s / √(1 + s ^ 2) :=
      funext fun s ↦ (hg_deriv s).deriv
    rw [Function.iterate_succ_apply, Function.iterate_one, hderiv_fun, (hg_deriv2 t).deriv]
    exact Real.rpow_pos_of_pos (hg_pos t) _
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ e0
  have hproj_apply : ∀ z : EuclideanSpace ℝ (Fin 1), proj z = z 0 := by
    intro z
    simp [proj, e0, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
  have hproj_inj : Function.Injective proj := fun u v huv ↦ by
    ext i; fin_cases i; simpa [hproj_apply] using huv
  have hf_eq : f = g ∘ proj := by
    ext z; simp [f, g, hproj_apply]
  have hf_cinfty : ContDiff ℝ ⊤ f := hf_eq ▸ hg_cinfty.comp proj.contDiff
  have hf_strict_conv : StrictConvexOn ℝ univ f := by
    refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
    simpa [f, g, hproj_apply] using
      hg_strict_conv.2 (mem_univ _) (mem_univ _) (fun h ↦ huv (hproj_inj h)) ha hb hab
  have hf_grad : ∀ z : EuclideanSpace ℝ (Fin 1),
      ∇ f z = !₂[(z 0) / √(1 + (z 0) ^ 2)] := by
    intro z
    have hgrad : HasGradientAt f (!₂[(z 0) / √(1 + (z 0) ^ 2)]) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hfd : HasFDerivAt f (((z 0) / √(1 + (z 0) ^ 2)) • proj) z := by
        rw [hf_eq]
        exact ((hg_deriv (proj z)).hasFDerivAt.comp z proj.hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun w ↦ by simp [hproj_apply, smul_eq_mul, mul_comm])
      refine hfd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [smul_apply, hproj_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, Fin.isValue]
      simp [mul_comm]
    exact hgrad.gradient
  have hf_hess_entry : ∀ z : EuclideanSpace ℝ (Fin 1),
      hessianMatrix f z 0 0 = (1 + (z 0) ^ 2) ^ (-(3 : ℝ) / 2) := by
    intro z
    have hgrad_fun : ∇ f = fun w ↦ !₂[(w 0) / √(1 + (w 0) ^ 2)] := funext hf_grad
    have hfgrad : HasFDerivAt (∇ f)
        (ContinuousLinearMap.smulRight proj ((1 + (z 0) ^ 2) ^ (-(3 : ℝ) / 2) • e0)) z := by
      rw [hgrad_fun]
      have hscalar : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0 / √(1 + (w 0) ^ 2))
          (((1 + (z 0) ^ 2) ^ (-(3 : ℝ) / 2)) • proj) z := by
        have hcomp := (hg_deriv2 (proj z)).hasFDerivAt.comp z proj.hasFDerivAt
        exact (hcomp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
          simp [hproj_apply, smul_eq_mul, mul_comm])).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ by simp [hproj_apply])
      have heq_vec : (fun w : EuclideanSpace ℝ (Fin 1) ↦
            !₂[(w 0) / √(1 + (w 0) ^ 2)]) =
          fun w ↦ (w 0 / √(1 + (w 0) ^ 2)) • e0 := by
        ext w i; fin_cases i; simp [e0, EuclideanSpace.basisFun_apply]
      rw [heq_vec]
      exact (hscalar.smul_const e0).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp [ContinuousLinearMap.smulRight_apply, smul_smul, mul_comm])
    have hop : TauCeti.hessianOperator f z =
        ContinuousLinearMap.smulRight proj ((1 + (z 0) ^ 2) ^ (-(3 : ℝ) / 2) • e0) := by
      rw [← TauCeti.fderiv_gradient, hfgrad.fderiv]
    rw [hessianMatrix_apply, ← TauCeti.inner_hessianOperator_left, hop]
    simp [e0, EuclideanSpace.basisFun_apply, hproj_apply, inner_smul_left]
  have hf_pd : ∀ z : EuclideanSpace ℝ (Fin 1), (hessianMatrix f z).PosDef := by
    intro z
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (isSymm_hessianMatrix_of_contDiffAt (hf_cinfty.contDiffAt.of_le le_top)) fun v hv ↦ ?_
    have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
    have h00 : 0 < hessianMatrix f z 0 0 := by
      rw [hf_hess_entry]
      exact Real.rpow_pos_of_pos (hg_pos (z 0)) _
    have hq : star v ⬝ᵥ (hessianMatrix f z *ᵥ v) = hessianMatrix f z 0 0 * (v 0) ^ 2 := by
      simp [dotProduct, Matrix.mulVec]
      ring
    rw [hq]
    exact mul_pos h00 (sq_pos_of_ne_zero hv0)
  have hx_grad_ne : ∇ f x ≠ 0 := by
    intro h0
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h0
    rw [hf_grad] at hc
    simp only [x, Matrix.cons_val_zero, WithLp.ofLp_zero, Pi.zero_apply] at hc
    have hden : 0 < √(1 + (2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    have hnum : (2 : ℝ) = 0 := (div_eq_zero_iff.mp hc).resolve_right hden.ne'
    norm_num at hnum
  have hstep : newtonStep f x = !₂[-8] := by
    have hx0 : x 0 = 2 := rfl
    have h5 : (1 + (x 0) ^ 2 : ℝ) = 5 := by rw [hx0]; norm_num
    have hHinv : (hessianMatrix f x)⁻¹ 0 0 = 5 * √5 := by
      have hmul := Matrix.mul_nonsing_inv (hessianMatrix f x)
        ((hessianMatrix f x).isUnit_iff_isUnit_det.mp (hf_pd x).isUnit)
      have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hmul
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h00
      have h00_val : hessianMatrix f x 0 0 = (5 * √5)⁻¹ := by
        rw [hf_hess_entry, h5, Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by norm_num)
          (by norm_num : (1 : ℝ) + (1 / 2 : ℝ) ≠ 0), ← Real.rpow_neg (by norm_num)]
        congr 1; norm_num
      rw [h00_val] at h00
      have hne : (5 * √5 : ℝ) ≠ 0 := by positivity
      calc
        (hessianMatrix f x)⁻¹ 0 0 =
            ((5 * √5)⁻¹ * (hessianMatrix f x)⁻¹ 0 0) * (5 * √5) := by
          field_simp [hne]
        _ = 1 * (5 * √5) := by rw [h00]
        _ = 5 * √5 := one_mul _
    have hmv : ((hessianMatrix f x)⁻¹ *ᵥ (∇ f x).ofLp) 0 =
        (hessianMatrix f x)⁻¹ 0 0 * (∇ f x).ofLp 0 := by
      simp [Matrix.mulVec, dotProduct]
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [newtonStep_eq_add, PiLp.add_apply, newtonDir_apply, hmv, hHinv, hf_grad, hx0]
    simp only [Matrix.cons_val_zero]
    norm_num
    have h5_ne : (√5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h5_ne]
    ring
  have hinc : f x < f (newtonStep f x) := by
    rw [hstep]
    have hxval : f x = √5 := by simp [f, x]; norm_num
    have hnext : f (WithLp.toLp 2 ![-8]) = √65 := by simp [f]; norm_num
    rw [hxval, hnext]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hf_cinfty, hf_strict_conv, hf_pd, hx_grad_ne, hstep, hinc⟩

/-- **Source discrepancy witness (Section 2 Algorithm 1 lines 185 & 187)**: on `f(x) = ½ ‖x‖²`
over `EuclideanSpace ℝ (Fin 2)` with `f̂ = -∇f(x)`:
1. Line 185 (`-H⁻¹ f̂`) yields `+x`, an ascent direction (`⟪∇f(x), d⟫ > 0`), whereas repaired
   `newtonDir f x = -x`.
2. Line 187 (`x^{(k+1)} = x^{(k)} + α_k x^{(k)}` at `α_k = 1`) yields `x^{(k)} = 2^k • x^{(0)}`,
   diverging geometrically whenever `x^{(0)} ≠ 0`, whereas repaired `newtonStep f x^{(0)} = 0` in
   one step. -/
theorem erratum_alg1_sign_and_update :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (2⁻¹ : ℝ) * ‖x‖ ^ 2
    let faultyUpdate : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ lineSearchStep x x 1
    ∀ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0 →
      (WithLp.toLp 2 (-((hessianMatrix f x₀)⁻¹ *ᵥ (-∇ f x₀).ofLp)) = x₀ ∧
        0 < ⟪∇ f x₀, WithLp.toLp 2 (-((hessianMatrix f x₀)⁻¹ *ᵥ (-∇ f x₀).ofLp))⟫) ∧
      (∀ k : ℕ, ‖faultyUpdate^[k] x₀‖ = (2 : ℝ) ^ k * ‖x₀‖) ∧
      newtonStep f x₀ = 0 := by
  intro f faultyUpdate x₀ hx₀
  have hgrad := grad_half_norm_sq x₀
  have hhess := hessianMatrix_half_norm_sq x₀
  have hfaulty_dir : WithLp.toLp 2 (-((hessianMatrix f x₀)⁻¹ *ᵥ (-∇ f x₀).ofLp)) = x₀ := by
    rw [hhess, hgrad, inv_one, WithLp.ofLp_neg, Matrix.mulVec_neg, Matrix.one_mulVec, neg_neg]
  have hfaulty_asc : 0 < ⟪∇ f x₀, x₀⟫ := by
    rw [hgrad, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  have hfaulty_asc' : 0 <
      ⟪∇ f x₀, WithLp.toLp 2 (-((hessianMatrix f x₀)⁻¹ *ᵥ (-∇ f x₀).ofLp))⟫ := by
    rw [hfaulty_dir]
    exact hfaulty_asc
  have hstep_two : ∀ x : EuclideanSpace ℝ (Fin 2), faultyUpdate x = (2 : ℝ) • x := by
    intro x
    simp [faultyUpdate, lineSearchStep_one, two_smul]
  have hpow : ∀ k : ℕ, faultyUpdate^[k] x₀ = ((2 : ℝ) ^ k) • x₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hstep_two, smul_smul, pow_succ']
  have hnorm_pow : ∀ k : ℕ, ‖faultyUpdate^[k] x₀‖ = (2 : ℝ) ^ k * ‖x₀‖ := by
    intro k
    rw [hpow k, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hnewton_one : newtonStep f x₀ = 0 := by
    rw [newtonStep_eq_add, newtonDir_def, matrixDescentDir_def, hhess, hgrad, inv_one,
      Matrix.toLpLin_one, LinearMap.id_apply, add_neg_cancel]
  exact ⟨⟨hfaulty_dir, hfaulty_asc'⟩, hnorm_pow, hnewton_one⟩

end ErrataWitnesses

end Papers.arxiv_2311_05311
