module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthias J. Ehrhardt and Lindon Roberts, "Analyzing Inexact Hypergradients for Bilevel Learning",
arXiv:2301.04764 (revised2), https://arxiv.org/abs/2301.04764. Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Parametric Bilevel Optimization, Implicit Differentiation, and Hypergradient Algorithms

Formalization of Sections 1 and 2 of Matthias J. Ehrhardt and Lindon Roberts,
*Analyzing Inexact Hypergradients for Bilevel Learning* (`arXiv:2301.04764`, revised2).

## Main declarations

- **Differential operators and bilevel problem carriers (`Papers.«arxiv-2301.04764»`)**:
  - `gradY`, `hessYY`, `jacYTheta`, `jacYTheta_toEuclideanLin`, `jacYTheta_transpose_mulVec_inner`,
    `iftMatrix`, `lowerMin`, `exactHypergrad`, `bilevelObj`, `bilevelHypergrad`.
- **Regularity and smoothness assumptions (`Papers.«arxiv-2301.04764»`)**:
  - `LowerSmoothStrongConvex`, `ParametricLowerSmoothStrongConvex`,
    `LowerJacobianLipschitz`, `UpperGradLipschitz`.
- **Lower-level structural properties and IFT hypergradient calculus**:
  - `LowerSmoothStrongConvex.isSymm_hessYY`, `LowerSmoothStrongConvex.posDef_hessYY`,
    `LowerSmoothStrongConvex.isUnit_hessYY`, `LowerSmoothStrongConvex.l2_opNorm_hessYY_inv_le`,
    `LowerSmoothStrongConvex.l2_opNorm_hessYY_le`, `LowerSmoothStrongConvex.strongConvexOn`,
    `LowerSmoothStrongConvex.hasLipschitzGrad`, `LowerSmoothStrongConvex.existsUnique_isMinOn`,
    `LowerSmoothStrongConvex.isMinOn_lowerMin`, `LowerSmoothStrongConvex.gradY_lowerMin_eq_zero`,
    `LowerSmoothStrongConvex.eq_lowerMin_of_gradY_eq_zero`,
    `LowerSmoothStrongConvex.norm_sub_lowerMin_le_norm_gradY_div`.
  - `hasFDerivAt_lowerMin`, `contDiff_lowerMin`, `hasGradientAt_comp_lowerMin`,
    `hasGradientAt_bilevelObj`.
- **Hypergradient estimation and lower-level first-order algorithms**:
  - `iftEstimate` (IFT+CG and unified IFT),
  - `iadGdStep`, `iadGdState`, `iadGdEstimate` (IAD+GD),
  - `iadHbStep`, `iadHbState`, `iadHbEstimate`, `iadHbEstimate_zero_momentum` (IAD+HB),
  - `lowerGdStep`, `lowerGdIter`, `lowerHbStep`, `lowerHbState`, `lowerHbIter`,
  - `bilevel_quadratic_witness` (non-degenerate `Fin 2` witness).

## Source correspondence

From `main_arxiv_revised2.tex`, Sections 1 and 2:
- `\label{eq_general_problem}`, `\label{eq_upper_level}`, `\label{eq_x_theta}`,
  `\label{eq_desired_grad_calc}`: `bilevelObj`, `lowerMin`, `hasGradientAt_comp_lowerMin`.
- `\label{eq_hypergradient}`: `bilevelHypergrad`, `hasGradientAt_bilevelObj`.
- `\label{ass_smoothness}` (Assumption 1): `LowerSmoothStrongConvex`,
  `ParametricLowerSmoothStrongConvex`.
- `\label{eq_ift_basic}`, `\label{eq:bound:Ainverse}`, `\label{eq_ift}`:
  `iftMatrix`, `LowerSmoothStrongConvex.l2_opNorm_hessYY_inv_le`, `exactHypergrad`,
  `hasFDerivAt_lowerMin`, `hasGradientAt_comp_lowerMin`.
- `\label{ass_smoothness_extra}` (Assumption 2): `LowerJacobianLipschitz`.
- `\label{ass_smoothness_upper}` (Assumption 3): `UpperGradLipschitz`.
- `\label{alg:ift+cg}`, `\label{alg:ift}`: `iftEstimate`.
- `\label{eq_x_gd}`, `\label{eq_x_hb}`: `lowerGdStep`, `lowerGdIter`, `lowerHbStep`,
  `lowerHbState`, `lowerHbIter`.
- `\label{alg:iad+gd}`, `\label{eq_gd_inexact_ad}`: `iadGdStep`, `iadGdState`, `iadGdEstimate`.
- `\label{alg:iad+hb}`, `\label{eq_hb_inexact_ad}`: `iadHbStep`, `iadHbState`, `iadHbEstimate`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2301_04764

/-! ### Differential Operators and Bilevel Problem Carriers -/

section Operators

variable {d n : ℕ}

/-- Partial gradient $\partial_y g(y, \theta)$ of $g$ with respect to $y \in \mathbb{R}^d$
at fixed $\theta \in \mathbb{R}^n$. -/
def gradY (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  gradient (fun z ↦ g z θ) y

/-- Definitional formula for `gradY`. -/
theorem gradY_def (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) :
    gradY g θ y = gradient (fun z ↦ g z θ) y := rfl

/-- Lower-level Hessian matrix $A(y, \theta) := \partial_{yy} g(y, \theta)$ in
$\mathbb{R}^{d \times d}$ with respect to $y$. -/
def hessYY (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (fderiv ℝ (gradY g θ) y)

/-- Definitional formula for `hessYY`. -/
theorem hessYY_def (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) :
    hessYY g θ y =
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (fderiv ℝ (gradY g θ) y) := rfl

/-- The continuous linear map induced by `hessYY g θ y` equals `fderiv ℝ (gradY g θ) y`. -/
@[simp, grind =]
theorem hessYY_toEuclideanCLM (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessYY g θ y) = fderiv ℝ (gradY g θ) y := by
  rw [hessYY_def, StarAlgEquiv.apply_symm_apply]

/-- Action of `(hessYY g θ y).toEuclideanLin` equals `fderiv ℝ (gradY g θ) y`. -/
@[simp, grind =]
theorem hessYY_toEuclideanLin_apply (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y v : EuclideanSpace ℝ (Fin d)) :
    (hessYY g θ y).toEuclideanLin v = fderiv ℝ (gradY g θ) y v := by
  rw [← Matrix.toEuclideanCLM_apply, hessYY_toEuclideanCLM]

/-- Entrywise formula for `hessYY g θ y`. -/
theorem hessYY_apply (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    hessYY g θ y j k = (fderiv ℝ (gradY g θ) y (EuclideanSpace.single k 1)) j := by
  have h := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w j)
    (hessYY_toEuclideanLin_apply g θ y (EuclideanSpace.single k 1))
  simpa only [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single,
    Matrix.mulVec_single_one, Matrix.col_apply] using h

/-- Mixed partial Jacobian $B(y, \theta) := \partial_y \partial_\theta g(y, \theta) \in
\mathbb{R}^{d \times n}$, with $(j, k)$-entry $\frac{\partial^2 g}{\partial y_j \partial \theta_k}$.
-/
def jacYTheta (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun j k ↦ (fderiv ℝ (fun t ↦ gradY g t y) θ (EuclideanSpace.single k 1)) j

/-- Definitional formula for `jacYTheta`. -/
theorem jacYTheta_def (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) :
    jacYTheta g θ y =
      Matrix.of fun j k ↦ (fderiv ℝ (fun t ↦ gradY g t y) θ (EuclideanSpace.single k 1)) j := rfl

/-- Entrywise evaluation of `jacYTheta`. -/
@[simp, grind =]
theorem jacYTheta_apply (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (j : Fin d) (k : Fin n) :
    jacYTheta g θ y j k = (fderiv ℝ (fun t ↦ gradY g t y) θ (EuclideanSpace.single k 1)) j := rfl

/-- The Euclidean linear map of `jacYTheta g θ y` equals the Fréchet derivative of
`t ↦ gradY g t y` at `θ`. -/
theorem jacYTheta_toEuclideanLin (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) :
    (jacYTheta g θ y).toEuclideanLin = (fderiv ℝ (fun t ↦ gradY g t y) θ :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  ext v j
  have hv : v = ∑ k : Fin n, v k • EuclideanSpace.single k (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
  conv_rhs => rw [ContinuousLinearMap.coe_coe, hv, map_sum]
  change ((jacYTheta g θ y) *ᵥ v.ofLp) j = (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))
    (∑ k : Fin n, fderiv ℝ (fun t ↦ gradY g t y) θ (v k • EuclideanSpace.single k (1 : ℝ))) j
  rw [map_sum]
  simp only [Finset.sum_apply, WithLp.linearEquiv_apply, map_smul, Matrix.mulVec, dotProduct,
    jacYTheta_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Action of `(jacYTheta g θ y).toEuclideanLin` on `v` equals
`fderiv ℝ (fun t ↦ gradY g t y) θ v`. -/
@[simp, grind =]
theorem jacYTheta_toEuclideanLin_apply (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin n)) :
    (jacYTheta g θ y).toEuclideanLin v = fderiv ℝ (fun t ↦ gradY g t y) θ v :=
  LinearMap.congr_fun (jacYTheta_toEuclideanLin g θ y) v

/-- Continuous linear map identity `(jacYTheta g θ y).toEuclideanLin.toContinuousLinearMap =
fderiv ℝ (fun t ↦ gradY g t y) θ`. -/
theorem jacYTheta_toContinuousLinearMap
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) :
    (jacYTheta g θ y).toEuclideanLin.toContinuousLinearMap = fderiv ℝ (fun t ↦ gradY g t y) θ :=
  ContinuousLinearMap.ext fun v ↦ jacYTheta_toEuclideanLin_apply g θ y v

/-- Adjoint inner-product identity for the transposed Jacobian matrix `(jacYTheta g θ y)ᵀ`. -/
theorem jacYTheta_transpose_mulVec_inner
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪(jacYTheta g θ y)ᵀ.toEuclideanLin u, v⟫_ℝ = ⟪u, (jacYTheta g θ y).toEuclideanLin v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Adjoint inner-product identity relating `(jacYTheta g θ y)ᵀ` to
`fderiv ℝ (fun t ↦ gradY g t y) θ`. -/
theorem jacYTheta_transpose_mulVec_inner_fderiv
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪(jacYTheta g θ y)ᵀ.toEuclideanLin u, v⟫_ℝ = ⟪u, fderiv ℝ (fun t ↦ gradY g t y) θ v⟫_ℝ := by
  rw [jacYTheta_transpose_mulVec_inner, jacYTheta_toEuclideanLin_apply]

/-- Implicit function theorem matrix $D(y, \theta) := -B(y, \theta)^T A(y, \theta)^{-1} \in
\mathbb{R}^{n \times d}$. -/
def iftMatrix (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin d) ℝ :=
  -(jacYTheta g θ y)ᵀ * (hessYY g θ y)⁻¹

/-- Definitional formula for `iftMatrix`. -/
theorem iftMatrix_def (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) :
    iftMatrix g θ y = -(jacYTheta g θ y)ᵀ * (hessYY g θ y)⁻¹ := rfl

/-- Negated product form `iftMatrix g θ y = -((jacYTheta g θ y)ᵀ * (hessYY g θ y)⁻¹)`. -/
theorem iftMatrix_eq_neg_mul (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) :
    iftMatrix g θ y = -((jacYTheta g θ y)ᵀ * (hessYY g θ y)⁻¹) := by
  rw [iftMatrix_def, Matrix.neg_mul]

/-- Unique global minimizer $x^*(\theta) := \arg\min_{y \in \mathbb{R}^d} g(y, \theta)$ when it
exists uniquely, and `0` otherwise. -/
def lowerMin (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃! x, IsMinOn (fun y ↦ g y θ) Set.univ x then Classical.choose h.exists else 0

/-- Definitional formula for `lowerMin`. -/
theorem lowerMin_def (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) [Decidable (∃! x, IsMinOn (fun y ↦ g y θ) Set.univ x)] :
    lowerMin g θ =
      if h : ∃! x, IsMinOn (fun y ↦ g y θ) Set.univ x then Classical.choose h.exists else 0 := by
  unfold lowerMin; congr

/-- If `y ↦ g y θ` has a unique global minimizer, then `lowerMin g θ` attains that minimum. -/
theorem isMinOn_lowerMin_of_existsUnique
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (h : ∃! x, IsMinOn (fun y ↦ g y θ) Set.univ x) :
    IsMinOn (fun y ↦ g y θ) Set.univ (lowerMin g θ) := by
  classical
  rw [lowerMin_def]; split_ifs; exact Classical.choose_spec h.exists

/-- Any global minimizer equals `lowerMin g θ` whenever the global minimizer is unique. -/
theorem eq_lowerMin_of_isMinOn_of_existsUnique
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (h : ∃! x, IsMinOn (fun y ↦ g y θ) Set.univ x)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsMinOn (fun y ↦ g y θ) Set.univ x) :
    x = lowerMin g θ :=
  h.unique hx (isMinOn_lowerMin_of_existsUnique h)

/-- Exact single-task hypergradient $h^*(\theta) := D(x^*(\theta), \theta) \nabla f(x^*(\theta))$.
-/
def exactHypergrad (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (iftMatrix g θ (lowerMin g θ)).toEuclideanLin (gradient f (lowerMin g θ))

/-- Definitional formula for `exactHypergrad`. -/
theorem exactHypergrad_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    exactHypergrad f g θ =
      (iftMatrix g θ (lowerMin g θ)).toEuclideanLin (gradient f (lowerMin g θ)) := rfl

/-- Expanded operator form of `exactHypergrad`. -/
theorem exactHypergrad_eq_neg_jacYTheta_transpose_hessYY_inv (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    exactHypergrad f g θ = -((jacYTheta g θ (lowerMin g θ))ᵀ.toEuclideanLin
      ((hessYY g θ (lowerMin g θ))⁻¹.toEuclideanLin (gradient f (lowerMin g θ)))) := by
  rw [exactHypergrad_def, iftMatrix_eq_neg_mul, map_neg, Matrix.toLpLin_mul_same,
    LinearMap.neg_apply, LinearMap.comp_apply]

/-- Upper-level bilevel objective $F(\theta) := \frac{1}{m} \sum_{i=1}^m f_i(x_i^*(\theta)) +
r(\theta)$. -/
def bilevelObj {m : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (r : EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, f i (lowerMin (g i) θ) + r θ

/-- Definitional formula for `bilevelObj`. -/
theorem bilevelObj_def {m : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (r : EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    bilevelObj f g r θ = (m : ℝ)⁻¹ * ∑ i : Fin m, f i (lowerMin (g i) θ) + r θ := rfl

/-- At `m = 0`, `bilevelObj f g r θ` reduces to `r θ`. -/
@[simp, grind =]
theorem bilevelObj_zero (f : Fin 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin 0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (r : EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    bilevelObj f g r θ = r θ := by simp [bilevelObj_def]

/-- Exact bilevel hypergradient $\nabla F(\theta) = \frac{1}{m} \sum_{i=1}^m h_i^*(\theta) +
\nabla r(\theta)$. -/
def bilevelHypergrad {m : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (r : EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, exactHypergrad (f i) (g i) θ + gradient r θ

/-- Definitional formula for `bilevelHypergrad`. -/
theorem bilevelHypergrad_def {m : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (r : EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    bilevelHypergrad f g r θ =
      (m : ℝ)⁻¹ • ∑ i : Fin m, exactHypergrad (f i) (g i) θ + gradient r θ := rfl

/-- At `m = 0`, `bilevelHypergrad f g r θ` reduces to `gradient r θ`. -/
@[simp, grind =]
theorem bilevelHypergrad_zero (f : Fin 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin 0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (r : EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    bilevelHypergrad f g r θ = gradient r θ := by simp [bilevelHypergrad_def]

end Operators

/-! ### Smoothness and Strong Convexity Assumptions -/

section Assumptions

variable {d n : ℕ}

/-- Fixed-parameter lower-level smoothness and strong convexity at fixed $\theta$:
$0 < \mu \le L$, $y \mapsto g(y, \theta)$ is $C^2$, and $\mu I \preceq \partial_{yy} g(y, \theta)
\preceq L I$ everywhere. -/
def LowerSmoothStrongConvex (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (μ L : ℝ) : Prop :=
  0 < μ ∧ μ ≤ L ∧ ContDiff ℝ 2 (fun y ↦ g y θ) ∧
    ∀ y, μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessYY g θ y ∧
      hessYY g θ y ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional equality for `LowerSmoothStrongConvex`. -/
theorem lowerSmoothStrongConvex_def (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (μ L : ℝ) :
    LowerSmoothStrongConvex g θ μ L = (0 < μ ∧ μ ≤ L ∧ ContDiff ℝ 2 (fun y ↦ g y θ) ∧
      ∀ y, μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessYY g θ y ∧
        hessYY g θ y ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

/-- Equivalence characterization for `LowerSmoothStrongConvex`. -/
@[simp, grind =]
theorem lowerSmoothStrongConvex_iff {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} :
    LowerSmoothStrongConvex g θ μ L ↔ 0 < μ ∧ μ ≤ L ∧ ContDiff ℝ 2 (fun y ↦ g y θ) ∧
      ∀ y, μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessYY g θ y ∧
        hessYY g θ y ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ) := Iff.rfl

namespace LowerSmoothStrongConvex

/-- Strong convexity constant `μ` is strictly positive. -/
theorem mu_pos {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L) :
    0 < μ := h.1

/-- Strong convexity constant `μ` is at most the smoothness constant `L`. -/
theorem mu_le_L {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L) :
    μ ≤ L := h.2.1

/-- Smoothness constant `L` is strictly positive. -/
theorem L_pos {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L) :
    0 < L := h.mu_pos.trans_le h.mu_le_L

/-- `y ↦ g y θ` is twice continuously differentiable. -/
theorem contDiff {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L) :
    ContDiff ℝ 2 (fun y ↦ g y θ) := h.2.2.1

/-- Lower Loewner bound `μ • 1 ≤ hessYY g θ y`. -/
theorem hess_lower {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L)
    (y : EuclideanSpace ℝ (Fin d)) : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessYY g θ y :=
  (h.2.2.2 y).1

/-- Upper Loewner bound `hessYY g θ y ≤ L • 1`. -/
theorem hess_upper {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L)
    (y : EuclideanSpace ℝ (Fin d)) : hessYY g θ y ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  (h.2.2.2 y).2

/-- `y ↦ g y θ` is everywhere Fréchet differentiable. -/
theorem differentiable {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L) :
    Differentiable ℝ (fun y ↦ g y θ) := h.contDiff.differentiable two_ne_zero

/-- `y ↦ gradY g θ y` is everywhere Fréchet differentiable. -/
theorem differentiable_gradY {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L) :
    Differentiable ℝ (gradY g θ) :=
  (h.contDiff.gradient_right (m := 1) le_rfl).differentiable one_ne_zero

end LowerSmoothStrongConvex

/-- Parametric lower-level regularity with joint $C^1$ partial gradient:
$(\theta, y) \mapsto \partial_y g(y, \theta)$ is jointly $C^1$, and for every $\theta$,
`LowerSmoothStrongConvex g θ (μ θ) (L θ)` holds. -/
def ParametricLowerSmoothStrongConvex (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ L : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry
    (fun (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) ↦ gradY g θ y)) ∧
  ∀ θ, LowerSmoothStrongConvex g θ (μ θ) (L θ)

/-- Definitional equality for `ParametricLowerSmoothStrongConvex`. -/
theorem parametricLowerSmoothStrongConvex_def
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ L : EuclideanSpace ℝ (Fin n) → ℝ) :
    ParametricLowerSmoothStrongConvex g μ L = (ContDiff ℝ 1 (Function.uncurry
      (fun (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) ↦ gradY g θ y)) ∧
      ∀ θ, LowerSmoothStrongConvex g θ (μ θ) (L θ)) := rfl

/-- Equivalence characterization for `ParametricLowerSmoothStrongConvex`. -/
@[simp, grind =]
theorem parametricLowerSmoothStrongConvex_iff
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ L : EuclideanSpace ℝ (Fin n) → ℝ} :
    ParametricLowerSmoothStrongConvex g μ L ↔ ContDiff ℝ 1 (Function.uncurry
      (fun (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) ↦ gradY g θ y)) ∧
      ∀ θ, LowerSmoothStrongConvex g θ (μ θ) (L θ) := Iff.rfl

namespace ParametricLowerSmoothStrongConvex

/-- Joint $C^1$ regularity of `Function.uncurry (fun θ y ↦ gradY g θ y)`. -/
theorem contDiff_gradY {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ L : EuclideanSpace ℝ (Fin n) → ℝ} (h : ParametricLowerSmoothStrongConvex g μ L) :
    ContDiff ℝ 1 (Function.uncurry
      (fun (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) ↦ gradY g θ y)) := h.1

/-- Pointwise fixed-parameter `LowerSmoothStrongConvex` at every parameter `θ`. -/
theorem lower {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ L : EuclideanSpace ℝ (Fin n) → ℝ} (h : ParametricLowerSmoothStrongConvex g μ L)
    (θ : EuclideanSpace ℝ (Fin n)) : LowerSmoothStrongConvex g θ (μ θ) (L θ) := h.2 θ

/-- Partial differentiability of `t ↦ gradY g t y` at `θ`. -/
theorem differentiableAt_gradY_theta {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ L : EuclideanSpace ℝ (Fin n) → ℝ} (h : ParametricLowerSmoothStrongConvex g μ L)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun t ↦ gradY g t y) θ := by
  have h1 : DifferentiableAt ℝ
      (Function.uncurry fun (t : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin d)) ↦
        gradY g t z) (θ, y) := h.contDiff_gradY.differentiable one_ne_zero (θ, y)
  have h2 : DifferentiableAt ℝ (fun t : EuclideanSpace ℝ (Fin n) ↦ (t, y)) θ :=
    (differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const y)
  exact DifferentiableAt.comp
    (g := Function.uncurry fun (t : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin d)) ↦
      gradY g t z) θ h1 h2

end ParametricLowerSmoothStrongConvex

/-- Lipschitz continuity of $y \mapsto \partial_{yy} g(y, \theta)$ and
$y \mapsto \partial_y \partial_\theta g(y, \theta)$ at fixed $\theta$. -/
def LowerJacobianLipschitz (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (L_A L_B : ℝ) : Prop :=
  0 ≤ L_A ∧ 0 ≤ L_B ∧ (∀ y₁ y₂, ‖hessYY g θ y₁ - hessYY g θ y₂‖ ≤ L_A * ‖y₁ - y₂‖) ∧
    (∀ y₁ y₂, ‖jacYTheta g θ y₁ - jacYTheta g θ y₂‖ ≤ L_B * ‖y₁ - y₂‖)

/-- Definitional equality for `LowerJacobianLipschitz`. -/
theorem lowerJacobianLipschitz_def (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (L_A L_B : ℝ) :
    LowerJacobianLipschitz g θ L_A L_B = (0 ≤ L_A ∧ 0 ≤ L_B ∧
      (∀ y₁ y₂, ‖hessYY g θ y₁ - hessYY g θ y₂‖ ≤ L_A * ‖y₁ - y₂‖) ∧
      (∀ y₁ y₂, ‖jacYTheta g θ y₁ - jacYTheta g θ y₂‖ ≤ L_B * ‖y₁ - y₂‖)) := rfl

/-- Equivalence characterization for `LowerJacobianLipschitz`. -/
@[simp, grind =]
theorem lowerJacobianLipschitz_iff {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {L_A L_B : ℝ} :
    LowerJacobianLipschitz g θ L_A L_B ↔ 0 ≤ L_A ∧ 0 ≤ L_B ∧
      (∀ y₁ y₂, ‖hessYY g θ y₁ - hessYY g θ y₂‖ ≤ L_A * ‖y₁ - y₂‖) ∧
      (∀ y₁ y₂, ‖jacYTheta g θ y₁ - jacYTheta g θ y₂‖ ≤ L_B * ‖y₁ - y₂‖) := Iff.rfl

namespace LowerJacobianLipschitz

/-- Nonnegativity of `L_A`. -/
theorem nonneg_LA {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {L_A L_B : ℝ} (h : LowerJacobianLipschitz g θ L_A L_B) :
    0 ≤ L_A := h.1

/-- Nonnegativity of `L_B`. -/
theorem nonneg_LB {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {L_A L_B : ℝ} (h : LowerJacobianLipschitz g θ L_A L_B) :
    0 ≤ L_B := h.2.1

/-- `L_A`-Lipschitzness of `y ↦ hessYY g θ y` in the $\ell_2$ operator norm. -/
theorem hess_lipschitz {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {L_A L_B : ℝ} (h : LowerJacobianLipschitz g θ L_A L_B)
    (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    ‖hessYY g θ y₁ - hessYY g θ y₂‖ ≤ L_A * ‖y₁ - y₂‖ := h.2.2.1 y₁ y₂

/-- `L_B`-Lipschitzness of `y ↦ jacYTheta g θ y` in the $\ell_2$ operator norm. -/
theorem jac_lipschitz {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {L_A L_B : ℝ} (h : LowerJacobianLipschitz g θ L_A L_B)
    (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    ‖jacYTheta g θ y₁ - jacYTheta g θ y₂‖ ≤ L_B * ‖y₁ - y₂‖ := h.2.2.2 y₁ y₂

end LowerJacobianLipschitz

/-- Global Lipschitz continuity of $\nabla f$ on $\mathbb{R}^d$. -/
def UpperGradLipschitz (f : EuclideanSpace ℝ (Fin d) → ℝ) (L_gradf : ℝ) : Prop :=
  0 ≤ L_gradf ∧ Differentiable ℝ f ∧
    ∀ x₁ x₂, ‖gradient f x₁ - gradient f x₂‖ ≤ L_gradf * ‖x₁ - x₂‖

/-- Definitional equality for `UpperGradLipschitz`. -/
theorem upperGradLipschitz_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (L_gradf : ℝ) :
    UpperGradLipschitz f L_gradf = (0 ≤ L_gradf ∧ Differentiable ℝ f ∧
      ∀ x₁ x₂, ‖gradient f x₁ - gradient f x₂‖ ≤ L_gradf * ‖x₁ - x₂‖) := rfl

/-- Equivalence characterization for `UpperGradLipschitz`. -/
@[simp, grind =]
theorem upperGradLipschitz_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {L_gradf : ℝ} :
    UpperGradLipschitz f L_gradf ↔ 0 ≤ L_gradf ∧ Differentiable ℝ f ∧
      ∀ x₁ x₂, ‖gradient f x₁ - gradient f x₂‖ ≤ L_gradf * ‖x₁ - x₂‖ := Iff.rfl

namespace UpperGradLipschitz

/-- Nonnegativity of `L_gradf`. -/
theorem nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ} {L_gradf : ℝ}
    (h : UpperGradLipschitz f L_gradf) : 0 ≤ L_gradf := h.1

/-- Global Fréchet differentiability of `f`. -/
theorem differentiable {f : EuclideanSpace ℝ (Fin d) → ℝ} {L_gradf : ℝ}
    (h : UpperGradLipschitz f L_gradf) : Differentiable ℝ f := h.2.1

/-- Global `L_gradf`-Lipschitzness of `gradient f`. -/
theorem lipschitz {f : EuclideanSpace ℝ (Fin d) → ℝ} {L_gradf : ℝ}
    (h : UpperGradLipschitz f L_gradf) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x₁ - gradient f x₂‖ ≤ L_gradf * ‖x₁ - x₂‖ := h.2.2 x₁ x₂

/-- Bridge to `TauCeti.HasLipschitzGrad L_gradf f (gradient f)`. -/
theorem hasLipschitzGrad {f : EuclideanSpace ℝ (Fin d) → ℝ} {L_gradf : ℝ}
    (h : UpperGradLipschitz f L_gradf) : TauCeti.HasLipschitzGrad L_gradf f (gradient f) :=
  ⟨h.nonneg, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (h.differentiable x).hasGradientAt,
    h.lipschitz⟩

end UpperGradLipschitz

end Assumptions

/-! ### Core Lower-Level Properties and Implicit Function Theorem Hypergradient Formula -/

section CoreBackground

variable {d n : ℕ}

namespace LowerSmoothStrongConvex

private lemma isHermitian_smul_one (c : ℝ) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]

/-- The lower-level Hessian `hessYY g θ y` is symmetric for every `y`. -/
theorem isSymm_hessYY {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L)
    (y : EuclideanSpace ℝ (Fin d)) : (hessYY g θ y).IsSymm := by
  have hsym : ((fderiv ℝ (gradY g θ) y :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))).IsSymmetric := by
    have hgrad : gradY g θ = gradient (fun z ↦ g z θ) := funext fun z ↦ gradY_def g θ z
    rw [hgrad]
    exact TauCeti.isSymmetric_of_hasFDerivAt_gradient
      (Eventually.of_forall fun z ↦ h.differentiable z)
      ((h.contDiff.gradient_right (m := 1) le_rfl).differentiable one_ne_zero y).hasFDerivAt
  have hlin : (hessYY g θ y).toEuclideanLin =
      (fderiv ℝ (gradY g θ) y : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, hessYY_toEuclideanCLM]
  exact Matrix.isHermitian_iff_isSymm.mp (Matrix.isSymmetric_toEuclideanLin_iff.mp (hlin ▸ hsym))

/-- The lower-level Hessian `hessYY g θ y` is Hermitian for every `y`. -/
theorem isHermitian_hessYY {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L)
    (y : EuclideanSpace ℝ (Fin d)) : (hessYY g θ y).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (h.isSymm_hessYY y)

/-- The lower-level Hessian `hessYY g θ y` is positive definite for every `y`. -/
theorem posDef_hessYY {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L)
    (y : EuclideanSpace ℝ (Fin d)) : (hessYY g θ y).PosDef := by
  simpa only [add_sub_cancel] using
    (Matrix.PosDef.one.smul h.mu_pos).add_posSemidef (Matrix.le_iff.mp (h.hess_lower y))

/-- The lower-level Hessian `hessYY g θ y` is invertible for every `y`. -/
theorem isUnit_hessYY {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L)
    (y : EuclideanSpace ℝ (Fin d)) : IsUnit (hessYY g θ y) := (h.posDef_hessYY y).isUnit

/-- Spectral norm bound `‖(hessYY g θ y)⁻¹‖ ≤ μ⁻¹` valid for all `d : ℕ` (including `d = 0`). -/
theorem l2_opNorm_hessYY_inv_le {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L)
    (y : EuclideanSpace ℝ (Fin d)) : ‖(hessYY g θ y)⁻¹‖ ≤ μ⁻¹ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 h.mu_pos.le) fun v ↦ ?_
  set A := hessYY g θ y
  set q := A⁻¹.toEuclideanLin v
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (h.isUnit_hessYY y)
  have hAq : A.toEuclideanLin q = v := by
    simp only [q, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv A hdet, Matrix.toLpLin_one, LinearMap.id_apply]
  have hnn : 0 ≤ ⟪q, (A - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin q⟫_ℝ := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    simpa only [star_trivial] using
      (Matrix.le_iff.mp (h.hess_lower y)).dotProduct_mulVec_nonneg q.ofLp
  have h1q : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin q = q := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hAq, h1q,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hnn
  have hcs : μ * ‖q‖ ^ 2 ≤ ‖q‖ * ‖v‖ := by linarith [real_inner_le_norm q v]
  change ‖q‖ ≤ μ⁻¹ * ‖v‖
  rcases eq_or_lt_of_le (norm_nonneg q) with h0 | hpos
  · rw [← h0]; exact mul_nonneg (inv_nonneg.2 h.mu_pos.le) (norm_nonneg v)
  · have hle : μ * ‖q‖ ≤ ‖v‖ := le_of_mul_le_mul_right (by nlinarith) hpos
    rw [inv_mul_eq_div, le_div_iff₀ h.mu_pos]; linarith [mul_comm μ ‖q‖]

/-- Spectral norm bound `‖hessYY g θ y‖ ≤ L` valid for all `d : ℕ` (including `d = 0`). -/
theorem l2_opNorm_hessYY_le {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L)
    (y : EuclideanSpace ℝ (Fin d)) : ‖hessYY g θ y‖ ≤ L := by
  have hpd := h.posDef_hessYY y
  rw [hpd.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg h.L_pos.le).mpr fun i ↦ ?_
  rw [Real.norm_of_nonneg (hpd.posSemidef.eigenvalues_nonneg i)]
  let v := hpd.isHermitian.eigenvectorBasis i
  have hv : ⟪v, v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hpd.isHermitian.eigenvectorBasis.norm_eq_one i, one_pow]
  have hAv : (hessYY g θ y).toEuclideanLin v = hpd.isHermitian.eigenvalues i • v := by
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul] using
      hpd.isHermitian.mulVec_eigenvectorBasis i
  have hnn : 0 ≤ ⟪v, (L • (1 : Matrix (Fin d) (Fin d) ℝ) - hessYY g θ y).toEuclideanLin v⟫_ℝ := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    simpa only [star_trivial] using
      (Matrix.le_iff.mp (h.hess_upper y)).dotProduct_mulVec_nonneg v.ofLp
  have h1v : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hAv, h1v,
    inner_sub_right, real_inner_smul_right, hv] at hnn
  linarith

/-- Global `μ`-strong convexity of `y ↦ g y θ` on `Set.univ`. -/
theorem strongConvexOn {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L) :
    StrongConvexOn Set.univ μ (fun y ↦ g y θ) := by
  rw [strongConvexOn_iff_convex]
  set ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ g y θ - μ / 2 * ‖y‖ ^ 2
  have hgrad_ψ : ∀ z : EuclideanSpace ℝ (Fin d),
      HasFDerivAt ψ (innerSL ℝ (gradY g θ z - μ • z)) z := fun z ↦
    TauCeti.hasFDerivAt_sub_half_mul_norm_sq
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (h.differentiable z).hasGradientAt)
  have hgrad_eq : gradient ψ = fun z ↦ gradY g θ z - μ • z :=
    funext fun z ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hgrad_ψ z)).gradient
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (H := fun y ↦ fderiv ℝ (gradY g θ) y - μ • ContinuousLinearMap.id ℝ _)
    (fun y _ ↦ (hgrad_ψ y).differentiableAt) (fun y _ ↦ ?_) (fun y _ v ↦ ?_)
  · rw [hgrad_eq]
    exact (h.differentiable_gradY y).hasFDerivAt.sub ((hasFDerivAt_id y).const_smul μ)
  · have hnn : 0 ≤ ⟪v, (hessYY g θ y - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v⟫_ℝ := by
      rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
      simpa only [star_trivial] using
        (Matrix.le_iff.mp (h.hess_lower y)).dotProduct_mulVec_nonneg v.ofLp
    have h1v : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1v,
      hessYY_toEuclideanLin_apply, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hnn
    simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [real_inner_comm] at hnn
    linarith

/-- Global `L`-smoothness (`TauCeti.HasLipschitzGrad`) of `y ↦ g y θ` with gradient `gradY g θ`.
-/
theorem hasLipschitzGrad {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L) :
    TauCeti.HasLipschitzGrad L (fun y ↦ g y θ) (gradY g θ) := by
  refine ⟨h.L_pos.le, fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
  · exact hasGradientAt_iff_hasFDerivAt_innerSL.mp (h.differentiable y).hasGradientAt
  · refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ h.differentiable_gradY y) (fun y _ ↦ ?_) (mem_univ y₂) (mem_univ y₁)
    rw [← hessYY_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM]
    exact h.l2_opNorm_hessYY_le y

/-- Existence and uniqueness of the global minimizer of `y ↦ g y θ`. -/
theorem existsUnique_isMinOn {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L) :
    ∃! x, IsMinOn (fun y ↦ g y θ) Set.univ x :=
  existsUnique_isMinOn_of_strongConvexOn h.mu_pos h.strongConvexOn

/-- `lowerMin g θ` is the global minimizer of `y ↦ g y θ`. -/
theorem isMinOn_lowerMin {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L) :
    IsMinOn (fun y ↦ g y θ) Set.univ (lowerMin g θ) :=
  isMinOn_lowerMin_of_existsUnique h.existsUnique_isMinOn

/-- First-order stationarity at the lower-level minimizer: `gradY g θ (lowerMin g θ) = 0`. -/
theorem gradY_lowerMin_eq_zero {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L) :
    gradY g θ (lowerMin g θ) = 0 :=
  h.hasLipschitzGrad.grad_eq_zero_of_isMin h.isMinOn_lowerMin

/-- Uniqueness of stationary points: any `y` with `gradY g θ y = 0` equals `lowerMin g θ`. -/
theorem eq_lowerMin_of_gradY_eq_zero
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L)
    {y : EuclideanSpace ℝ (Fin d)} (hy : gradY g θ y = 0) : y = lowerMin g θ :=
  subsingleton_critical_of_strictConvexOn (h.strongConvexOn.strictConvexOn h.mu_pos)
    (fun z ↦ (h.differentiable z).hasGradientAt) hy h.gradY_lowerMin_eq_zero

/-- Strong convexity gradient error bound `‖y - lowerMin g θ‖ ≤ ‖gradY g θ y‖ / μ`. -/
theorem norm_sub_lowerMin_le_norm_gradY_div
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} {μ L : ℝ} (h : LowerSmoothStrongConvex g θ μ L)
    (y : EuclideanSpace ℝ (Fin d)) : ‖y - lowerMin g θ‖ ≤ ‖gradY g θ y‖ / μ :=
  norm_sub_le_div_of_strongConvexOn_of_isMinOn h.mu_pos h.strongConvexOn
    (fun z ↦ (h.differentiable z).hasGradientAt) h.isMinOn_lowerMin y

end LowerSmoothStrongConvex

private lemma gradY_implicit_aux
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ L : EuclideanSpace ℝ (Fin n) → ℝ} (h : ParametricLowerSmoothStrongConvex g μ L)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    let y₀ := lowerMin g θ₀
    let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      Function.uncurry (fun θ y ↦ gradY g θ y)
    let hΦ : ContDiffAt ℝ 1 Φ (θ₀, y₀) := h.contDiff_gradY.contDiffAt
    let D₂ := fderiv ℝ Φ (θ₀, y₀) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d))
    ∃ hi : D₂.IsInvertible,
      (fderiv ℝ Φ (θ₀, y₀) ∘L
          ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d)) =
        (jacYTheta g θ₀ y₀).toEuclideanLin.toContinuousLinearMap) ∧
      (D₂.inverse = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessYY g θ₀ y₀)⁻¹) ∧
      (hΦ.implicitFunction one_ne_zero hi =ᶠ[𝓝 θ₀] lowerMin g) := by
  intro y₀ Φ hΦ D₂
  have hΦ_diff : DifferentiableAt ℝ Φ (θ₀, y₀) := hΦ.differentiableAt one_ne_zero
  have hD₁ : fderiv ℝ Φ (θ₀, y₀) ∘L
      ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d)) =
      (jacYTheta g θ₀ y₀).toEuclideanLin.toContinuousLinearMap := by
    have hcomp := hΦ_diff.hasFDerivAt.comp (𝕜 := ℝ) θ₀ (hasFDerivAt_prodMk_left θ₀ y₀)
    rw [← hcomp.fderiv]
    exact (jacYTheta_toContinuousLinearMap g θ₀ y₀).symm
  have hD₂ : D₂ = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessYY g θ₀ y₀) := by
    have hcomp := hΦ_diff.hasFDerivAt.comp (𝕜 := ℝ) y₀ (hasFDerivAt_prodMk_right θ₀ y₀)
    dsimp only [D₂]
    rw [← hcomp.fderiv]
    exact (hessYY_toEuclideanCLM g θ₀ y₀).symm
  have hdet : IsUnit (hessYY g θ₀ y₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((h.lower θ₀).isUnit_hessYY y₀)
  have hright : D₂ ∘L Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessYY g θ₀ y₀)⁻¹ =
      ContinuousLinearMap.id ℝ _ := by
    rw [hD₂, ← ContinuousLinearMap.mul_def, ← map_mul, Matrix.mul_nonsing_inv _ hdet, map_one,
      ContinuousLinearMap.one_def]
  have hleft : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessYY g θ₀ y₀)⁻¹ ∘L D₂ =
      ContinuousLinearMap.id ℝ _ := by
    rw [hD₂, ← ContinuousLinearMap.mul_def, ← map_mul, Matrix.nonsing_inv_mul _ hdet, map_one,
      ContinuousLinearMap.one_def]
  have hi : D₂.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse hright hleft
  have hinv : D₂.inverse = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessYY g θ₀ y₀)⁻¹ :=
    ContinuousLinearMap.inverse_eq hright hleft
  have hev : hΦ.implicitFunction one_ne_zero hi =ᶠ[𝓝 θ₀] lowerMin g := by
    filter_upwards [hΦ.eventually_apply_implicitFunction one_ne_zero hi] with θ hθ
    have hzero : Φ (θ₀, y₀) = 0 := (h.lower θ₀).gradY_lowerMin_eq_zero
    rw [hzero] at hθ
    exact (h.lower θ).eq_lowerMin_of_gradY_eq_zero hθ
  exact ⟨hi, hD₁, hinv, hev⟩

/-- **Implicit Function Theorem derivative of the lower-level minimizer**:
under `ParametricLowerSmoothStrongConvex g μ L`, `lowerMin g` is Fréchet differentiable at `θ₀`
with derivative `-(hessYY g θ₀ (lowerMin g θ₀))⁻¹ ∘L jacYTheta g θ₀ (lowerMin g θ₀)`. -/
theorem hasFDerivAt_lowerMin {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ L : EuclideanSpace ℝ (Fin n) → ℝ} (h : ParametricLowerSmoothStrongConvex g μ L)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (lowerMin g)
      (-(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessYY g θ₀ (lowerMin g θ₀))⁻¹) ∘L
        (jacYTheta g θ₀ (lowerMin g θ₀)).toEuclideanLin.toContinuousLinearMap) θ₀ := by
  obtain ⟨hi, hD₁, hinv, hev⟩ := gradY_implicit_aux h θ₀
  have hfd :=
    (h.contDiff_gradY.contDiffAt.hasStrictFDerivAt_implicitFunction one_ne_zero hi).hasFDerivAt
  change HasFDerivAt _
    (-(fderiv ℝ (Function.uncurry fun θ y ↦ gradY g θ y) (θ₀, lowerMin g θ₀) ∘L
          ContinuousLinearMap.inr ℝ _ _).inverse ∘L
        (fderiv ℝ (Function.uncurry fun θ y ↦ gradY g θ y) (θ₀, lowerMin g θ₀) ∘L
          ContinuousLinearMap.inl ℝ _ _)) θ₀ at hfd
  rw [hD₁, hinv] at hfd
  exact (hfd.congr_of_eventuallyEq hev.symm).congr_fderiv (by ext v; simp)

/-- Continuous differentiability (`C^1`) of the lower-level minimizer map `θ ↦ lowerMin g θ`. -/
theorem contDiff_lowerMin {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ L : EuclideanSpace ℝ (Fin n) → ℝ} (h : ParametricLowerSmoothStrongConvex g μ L) :
    ContDiff ℝ 1 (lowerMin g) := by
  rw [contDiff_iff_contDiffAt]
  intro θ₀
  obtain ⟨hi, _, _, hev⟩ := gradY_implicit_aux h θ₀
  exact (h.contDiff_gradY.contDiffAt.contDiffAt_implicitFunction
    one_ne_zero hi).congr_of_eventuallyEq hev.symm

/-- Matrix-transpose form of `hasFDerivAt_lowerMin`: the derivative of `lowerMin g` at `θ₀` is
the operator of `(iftMatrix g θ₀ (lowerMin g θ₀))ᵀ`. -/
theorem hasFDerivAt_lowerMin_eq_iftMatrix_transpose
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ L : EuclideanSpace ℝ (Fin n) → ℝ} (h : ParametricLowerSmoothStrongConvex g μ L)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (lowerMin g)
      ((iftMatrix g θ₀ (lowerMin g θ₀))ᵀ.toEuclideanLin.toContinuousLinearMap) θ₀ := by
  refine (hasFDerivAt_lowerMin h θ₀).congr_fderiv ?_
  ext v
  simp only [LinearMap.coe_toContinuousLinearMap', iftMatrix_eq_neg_mul, Matrix.transpose_neg,
    Matrix.transpose_mul, Matrix.transpose_transpose,
    ((h.lower θ₀).isSymm_hessYY (lowerMin g θ₀)).inv.eq, ContinuousLinearMap.comp_apply,
    neg_apply, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply, map_neg]

/-- **Implicit Function Theorem hypergradient formula** for `θ ↦ f (lowerMin g θ)`. -/
theorem hasGradientAt_comp_lowerMin {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ L : EuclideanSpace ℝ (Fin n) → ℝ} (h : ParametricLowerSmoothStrongConvex g μ L)
    {θ₀ : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f (lowerMin g θ₀)) :
    HasGradientAt (fun θ ↦ f (lowerMin g θ)) (exactHypergrad f g θ₀) θ₀ := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hcomp := (hasGradientAt_iff_hasFDerivAt_innerSL.mp hf.hasGradientAt).comp θ₀
    (hasFDerivAt_lowerMin h θ₀)
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, neg_apply, innerSL_apply_apply,
    Matrix.toEuclideanCLM_apply, LinearMap.coe_toContinuousLinearMap', inner_neg_right,
    exactHypergrad_eq_neg_jacYTheta_transpose_hessYY_inv, inner_neg_left]
  congr 1
  have hsymmInv : ∀ u w : EuclideanSpace ℝ (Fin d),
      ⟪u, (hessYY g θ₀ (lowerMin g θ₀))⁻¹.toEuclideanLin w⟫_ℝ =
        ⟪(hessYY g θ₀ (lowerMin g θ₀))⁻¹.toEuclideanLin u, w⟫_ℝ := fun u w ↦ by
    have hinv_s := ((h.lower θ₀).isHermitian_hessYY (lowerMin g θ₀)).inv.isSymm.eq
    rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    conv_rhs => rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinv_s, dotProduct_comm]
  rw [hsymmInv, jacYTheta_transpose_mulVec_inner]

/-- **Full bilevel objective hypergradient formula** for
`bilevelObj f g r θ = m⁻¹ * ∑ i, f i (lowerMin (g i) θ) + r θ` (valid for all `m : ℕ`). -/
theorem hasGradientAt_bilevelObj {m : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ}
    {r : EuclideanSpace ℝ (Fin n) → ℝ} {μ L : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ i : Fin m, ParametricLowerSmoothStrongConvex (g i) (μ i) (L i))
    {θ₀ : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i : Fin m, DifferentiableAt ℝ (f i) (lowerMin (g i) θ₀))
    (hr : DifferentiableAt ℝ r θ₀) :
    HasGradientAt (bilevelObj f g r) (bilevelHypergrad f g r θ₀) θ₀ := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hterm : ∀ i : Fin m, HasFDerivAt (fun θ ↦ f i (lowerMin (g i) θ))
      (innerSL ℝ (exactHypergrad (f i) (g i) θ₀)) θ₀ :=
    fun i ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_comp_lowerMin (hg i) (hf i))
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have havg := (hsum.const_mul (m : ℝ)⁻¹).add
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp hr.hasGradientAt)
  refine havg.congr_fderiv ?_
  ext v
  simp only [bilevelHypergrad_def, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    innerSL_apply_apply, smul_eq_mul, inner_add_left, real_inner_smul_left, sum_inner]

end CoreBackground

/-! ### Hypergradient Estimation and Lower-Level First-Order Algorithms -/

section Algorithms

variable {d n : ℕ}

/-- **IFT hypergradient estimate**: given lower-level iterate `y` and linear
solver output `q` approximating $A(y, \theta)^{-1} \nabla f(y)$, returns $-B(y, \theta)^T q$. -/
def iftEstimate (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y q : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  -((jacYTheta g θ y)ᵀ.toEuclideanLin q)

/-- Definitional formula for `iftEstimate`. -/
theorem iftEstimate_def (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y q : EuclideanSpace ℝ (Fin d)) :
    iftEstimate g θ y q = -((jacYTheta g θ y)ᵀ.toEuclideanLin q) := rfl

/-- `iftEstimate` vanishes when `q = 0`. -/
@[simp, grind =]
theorem iftEstimate_zero_right (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) : iftEstimate g θ y 0 = 0 := by
  simp [iftEstimate_def]

/-- Exact linear solve `q = (hessYY g θ y)⁻¹.toEuclideanLin v` recovers `(iftMatrix g θ y) v`. -/
theorem iftEstimate_hessYY_inv_eq_iftMatrix
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y v : EuclideanSpace ℝ (Fin d)) :
    iftEstimate g θ y ((hessYY g θ y)⁻¹.toEuclideanLin v) = (iftMatrix g θ y).toEuclideanLin v := by
  rw [iftEstimate_def, iftMatrix_eq_neg_mul, map_neg, Matrix.toLpLin_mul_same,
    LinearMap.neg_apply, LinearMap.comp_apply]

/-- Evaluating `iftEstimate` at `lowerMin g θ` and exact linear solve recovers `exactHypergrad`.
-/
theorem iftEstimate_hessYY_inv_gradient_eq_exactHypergrad (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    iftEstimate g θ (lowerMin g θ)
        ((hessYY g θ (lowerMin g θ))⁻¹.toEuclideanLin (gradient f (lowerMin g θ))) =
      exactHypergrad f g θ := by
  rw [iftEstimate_hessYY_inv_eq_iftMatrix, exactHypergrad_def]

/-- Single step of **Inexact Automatic Differentiation with Gradient Descent (IAD+GD)**,
updating `(h⁽ᵏ⁾, x̃⁽ᵏ⁾)` to
`(h⁽ᵏ⁾ - α • B(y, θ)ᵀ *ᵥ x̃⁽ᵏ⁾, x̃⁽ᵏ⁾ - α • A(y, θ) *ᵥ x̃⁽ᵏ⁾)`. -/
def iadGdStep (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) :=
  (s.1 - α • (jacYTheta g θ y)ᵀ.toEuclideanLin s.2, s.2 - α • (hessYY g θ y).toEuclideanLin s.2)

/-- Definitional formula for `iadGdStep`. -/
theorem iadGdStep_def (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    iadGdStep g θ y α s = (s.1 - α • (jacYTheta g θ y)ᵀ.toEuclideanLin s.2,
      s.2 - α • (hessYY g θ y).toEuclideanLin s.2) := rfl

@[simp, grind =] theorem iadGdStep_fst
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    (iadGdStep g θ y α s).1 = s.1 - α • (jacYTheta g θ y)ᵀ.toEuclideanLin s.2 := rfl

@[simp, grind =] theorem iadGdStep_snd
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    (iadGdStep g θ y α s).2 = s.2 - α • (hessYY g θ y).toEuclideanLin s.2 := rfl

/-- State sequence `(h⁽ᵏ⁾, x̃⁽ᵏ⁾)` of **IAD+GD** initialized at `(0, ∇f(y))`. -/
def iadGdState (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)
  | 0 => (0, gradient f y)
  | k + 1 => iadGdStep g θ y α (iadGdState f g θ y α k)

@[simp, grind =] theorem iadGdState_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    iadGdState f g θ y α 0 = (0, gradient f y) := rfl

@[simp, grind =] theorem iadGdState_succ (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) (k : ℕ) :
    iadGdState f g θ y α (k + 1) = iadGdStep g θ y α (iadGdState f g θ y α k) := rfl

/-- Recursive characterization of `iadGdState`. -/
theorem iadGdState_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) (k : ℕ) :
    iadGdState f g θ y α k = Nat.casesOn k (0, gradient f y)
      (fun m ↦ iadGdStep g θ y α (iadGdState f g θ y α m)) := by cases k <;> rfl

/-- Hypergradient estimate $h^{(K)}$ returned after `K` steps of **IAD+GD**. -/
def iadGdEstimate (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (iadGdState f g θ y α k).1

/-- Definitional formula for `iadGdEstimate`. -/
theorem iadGdEstimate_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) (k : ℕ) :
    iadGdEstimate f g θ y α k = (iadGdState f g θ y α k).1 := rfl

@[simp, grind =] theorem iadGdEstimate_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    iadGdEstimate f g θ y α 0 = 0 := rfl

@[simp, grind =] theorem iadGdEstimate_succ (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) (k : ℕ) :
    iadGdEstimate f g θ y α (k + 1) = iadGdEstimate f g θ y α k -
      α • (jacYTheta g θ y)ᵀ.toEuclideanLin (iadGdState f g θ y α k).2 := rfl

/-- Single step of **Inexact Automatic Differentiation with Heavy Ball (IAD+HB)**,
advancing `(h⁽ᵏ⁾, x̃⁽ᵏ⁾, x̃⁽ᵏ⁻¹⁾)` to `(h⁽ᵏ⁺¹⁾, x̃⁽ᵏ⁺¹⁾, x̃⁽ᵏ⁾)`. -/
def iadHbStep (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (s.1 - α • (jacYTheta g θ y)ᵀ.toEuclideanLin s.2.1,
    s.2.1 - α • (hessYY g θ y).toEuclideanLin s.2.1 + β • (s.2.1 - s.2.2), s.2.1)

/-- Definitional formula for `iadHbStep`. -/
theorem iadHbStep_def (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    iadHbStep g θ y α β s = (s.1 - α • (jacYTheta g θ y)ᵀ.toEuclideanLin s.2.1,
      s.2.1 - α • (hessYY g θ y).toEuclideanLin s.2.1 + β • (s.2.1 - s.2.2), s.2.1) := rfl

@[simp, grind =] theorem iadHbStep_fst
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (iadHbStep g θ y α β s).1 = s.1 - α • (jacYTheta g θ y)ᵀ.toEuclideanLin s.2.1 := rfl

@[simp, grind =] theorem iadHbStep_snd_fst
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (iadHbStep g θ y α β s).2.1 =
      s.2.1 - α • (hessYY g θ y).toEuclideanLin s.2.1 + β • (s.2.1 - s.2.2) := rfl

@[simp, grind =] theorem iadHbStep_snd_snd
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ)
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (iadHbStep g θ y α β s).2.2 = s.2.1 := rfl

/-- State sequence `(h⁽ᵏ⁾, x̃⁽ᵏ⁾, x̃⁽ᵏ⁻¹⁾)` of **IAD+HB** initialized at
`h⁽⁰⁾ = 0`, `x̃⁽⁰⁾ = ∇f(y)`, and `x̃⁽⁻¹⁾ = 0`. -/
def iadHbState (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (0, gradient f y, 0)
  | k + 1 => iadHbStep g θ y α β (iadHbState f g θ y α β k)

@[simp, grind =] theorem iadHbState_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) :
    iadHbState f g θ y α β 0 = (0, gradient f y, 0) := rfl

@[simp, grind =] theorem iadHbState_succ (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) (k : ℕ) :
    iadHbState f g θ y α β (k + 1) = iadHbStep g θ y α β (iadHbState f g θ y α β k) := rfl

/-- Recursive characterization of `iadHbState`. -/
theorem iadHbState_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) (k : ℕ) :
    iadHbState f g θ y α β k = Nat.casesOn k (0, gradient f y, 0)
      (fun m ↦ iadHbStep g θ y α β (iadHbState f g θ y α β m)) := by cases k <;> rfl

/-- Hypergradient estimate $h^{(K)}$ returned after `K` steps of **IAD+HB**. -/
def iadHbEstimate (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (iadHbState f g θ y α β k).1

/-- Definitional formula for `iadHbEstimate`. -/
theorem iadHbEstimate_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) (k : ℕ) :
    iadHbEstimate f g θ y α β k = (iadHbState f g θ y α β k).1 := rfl

@[simp, grind =] theorem iadHbEstimate_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) :
    iadHbEstimate f g θ y α β 0 = 0 := rfl

@[simp, grind =] theorem iadHbEstimate_succ (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α β : ℝ) (k : ℕ) :
    iadHbEstimate f g θ y α β (k + 1) = iadHbEstimate f g θ y α β k -
      α • (jacYTheta g θ y)ᵀ.toEuclideanLin (iadHbState f g θ y α β k).2.1 := rfl

/-- With momentum `β = 0`, `iadHbEstimate` reduces to `iadGdEstimate`. -/
@[simp, grind =]
theorem iadHbEstimate_zero_momentum (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) (α : ℝ) (k : ℕ) :
    iadHbEstimate f g θ y α 0 k = iadGdEstimate f g θ y α k := by
  have hst : ∀ m, (iadHbState f g θ y α 0 m).1 = (iadGdState f g θ y α m).1 ∧
      (iadHbState f g θ y α 0 m).2.1 = (iadGdState f g θ y α m).2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => simp [ih.1, ih.2]
  exact (hst k).1

/-- Single lower-level gradient descent step $x \mapsto x - \alpha \partial_y g(x, \theta)$. -/
def lowerGdStep (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (α : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  y - α • gradY g θ y

/-- Definitional formula for `lowerGdStep`. -/
theorem lowerGdStep_def (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (α : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    lowerGdStep g θ α y = y - α • gradY g θ y := rfl

/-- Lower-level gradient descent iterate sequence $x^{(k)}$. -/
def lowerGdIter (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => y₀
  | k + 1 => lowerGdStep g θ α (lowerGdIter g θ α y₀ k)

@[simp, grind =] theorem lowerGdIter_zero
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) : lowerGdIter g θ α y₀ 0 = y₀ := rfl

@[simp, grind =] theorem lowerGdIter_succ
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    lowerGdIter g θ α y₀ (k + 1) = lowerGdStep g θ α (lowerGdIter g θ α y₀ k) := rfl

/-- Recursive characterization of `lowerGdIter`. -/
theorem lowerGdIter_def (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (α : ℝ) (y₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    lowerGdIter g θ α y₀ k =
      Nat.casesOn k y₀ (fun m ↦ lowerGdStep g θ α (lowerGdIter g θ α y₀ m)) := by
  cases k <;> rfl

/-- Single lower-level heavy-ball step on `(x⁽ᵏ⁾, x⁽ᵏ⁻¹⁾)`. -/
def lowerHbStep (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (α β : ℝ)
    (s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (s.1 - α • gradY g θ s.1 + β • (s.1 - s.2), s.1)

/-- Definitional formula for `lowerHbStep`. -/
theorem lowerHbStep_def (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (α β : ℝ)
    (s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    lowerHbStep g θ α β s = (s.1 - α • gradY g θ s.1 + β • (s.1 - s.2), s.1) := rfl

@[simp, grind =] theorem lowerHbStep_fst
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (α β : ℝ) (s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (lowerHbStep g θ α β s).1 = s.1 - α • gradY g θ s.1 + β • (s.1 - s.2) := rfl

@[simp, grind =] theorem lowerHbStep_snd
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (α β : ℝ) (s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (lowerHbStep g θ α β s).2 = s.1 := rfl

/-- Lower-level heavy-ball state sequence `(x⁽ᵏ⁾, x⁽ᵏ⁻¹⁾)`. -/
def lowerHbState (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (α β : ℝ) (y₀ yNeg1 : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (y₀, yNeg1)
  | k + 1 => lowerHbStep g θ α β (lowerHbState g θ α β y₀ yNeg1 k)

@[simp, grind =] theorem lowerHbState_zero
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (α β : ℝ) (y₀ yNeg1 : EuclideanSpace ℝ (Fin d)) :
    lowerHbState g θ α β y₀ yNeg1 0 = (y₀, yNeg1) := rfl

@[simp, grind =] theorem lowerHbState_succ
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (α β : ℝ) (y₀ yNeg1 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    lowerHbState g θ α β y₀ yNeg1 (k + 1) =
      lowerHbStep g θ α β (lowerHbState g θ α β y₀ yNeg1 k) := rfl

/-- Recursive characterization of `lowerHbState`. -/
theorem lowerHbState_def (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (α β : ℝ) (y₀ yNeg1 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    lowerHbState g θ α β y₀ yNeg1 k = Nat.casesOn k (y₀, yNeg1)
      (fun m ↦ lowerHbStep g θ α β (lowerHbState g θ α β y₀ yNeg1 m)) := by cases k <;> rfl

/-- Lower-level heavy-ball iterate sequence $x^{(k)}$. -/
def lowerHbIter (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (α β : ℝ) (y₀ yNeg1 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (lowerHbState g θ α β y₀ yNeg1 k).1

/-- Definitional formula for `lowerHbIter`. -/
theorem lowerHbIter_def (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (α β : ℝ) (y₀ yNeg1 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    lowerHbIter g θ α β y₀ yNeg1 k = (lowerHbState g θ α β y₀ yNeg1 k).1 := rfl

@[simp, grind =] theorem lowerHbIter_zero
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (α β : ℝ) (y₀ yNeg1 : EuclideanSpace ℝ (Fin d)) :
    lowerHbIter g θ α β y₀ yNeg1 0 = y₀ := rfl

@[simp, grind =] theorem lowerHbIter_succ
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (α β : ℝ) (y₀ yNeg1 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    lowerHbIter g θ α β y₀ yNeg1 (k + 1) =
      lowerHbIter g θ α β y₀ yNeg1 k - α • gradY g θ (lowerHbIter g θ α β y₀ yNeg1 k) +
        β • (lowerHbIter g θ α β y₀ yNeg1 k - (lowerHbState g θ α β y₀ yNeg1 k).2) := rfl

end Algorithms

/-! ### Non-Vacuity Witness on `Fin 2` -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the coupled quadratic bilevel
problem with `f(y) = ‖y‖ ^ 2 / 2` and `g(y, θ) = ‖y - θ‖ ^ 2 / 2` satisfies
`ParametricLowerSmoothStrongConvex`, `LowerJacobianLipschitz`, and `UpperGradLipschitz`, with
exact lower minimizer `lowerMin g θ = θ` and hypergradient `exactHypergrad f g θ = θ`. -/
theorem bilevel_quadratic_witness (θ : EuclideanSpace ℝ (Fin 2)) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun y t ↦ ‖y - t‖ ^ 2 / 2
    ParametricLowerSmoothStrongConvex g (fun _ ↦ 1) (fun _ ↦ 1) ∧
      LowerJacobianLipschitz g θ 0 0 ∧ UpperGradLipschitz f 1 ∧
      lowerMin g θ = θ ∧ exactHypergrad f g θ = θ := by
  intro f g
  have hgradY : ∀ t y : EuclideanSpace ℝ (Fin 2), gradY g t y = y - t := fun t y ↦ by
    have h1 := ((TauCeti.hasGradientAt_norm_sq_sub t y).hasFDerivAt.const_smul (2 : ℝ)⁻¹)
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - t‖ ^ 2 / 2)
        (innerSL ℝ (y - t)) y := by
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
      · simp [div_eq_inv_mul]
      · ext v
        simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
          real_inner_smul_left, innerSL_apply_apply]
        ring
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.mpr h2).gradient
  have hhess : ∀ t y : EuclideanSpace ℝ (Fin 2), hessYY g t y = 1 := fun t y ↦ by
    have hd : HasFDerivAt (gradY g t) (ContinuousLinearMap.id ℝ _) y := by
      rw [show gradY g t = fun z ↦ z - t from funext (hgradY t)]
      exact (hasFDerivAt_id y).sub_const t
    rw [hessYY_def, hd.fderiv, ← ContinuousLinearMap.one_def, ← map_one
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)), StarAlgEquiv.symm_apply_apply]
  have hjac : ∀ t y : EuclideanSpace ℝ (Fin 2), jacYTheta g t y = -1 := fun t y ↦ by
    have hd : HasFDerivAt (fun s ↦ gradY g s y) (-ContinuousLinearMap.id ℝ _) t := by
      rw [show (fun s ↦ gradY g s y) = fun s ↦ y - s from funext fun s ↦ hgradY s y]
      refine ((hasFDerivAt_const y t).sub (hasFDerivAt_id (𝕜 := ℝ) t)).congr_fderiv ?_
      ext v; simp
    ext j k
    rw [jacYTheta_apply, hd.fderiv, neg_apply, ContinuousLinearMap.id_apply,
      PiLp.neg_apply, Matrix.neg_apply, Matrix.one_apply]
    by_cases hjk : j = k
    · subst hjk; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hjk]
  have hparam : ParametricLowerSmoothStrongConvex g (fun _ ↦ 1) (fun _ ↦ 1) := by
    refine ⟨?_, fun t ↦ ⟨zero_lt_one, le_rfl, ?_, fun y ↦ ?_⟩⟩
    · have hfun : Function.uncurry
          (fun (t : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) ↦ gradY g t y) =
          fun p ↦ p.2 - p.1 := by ext ⟨t, y⟩ i; simp [Function.uncurry, hgradY t y]
      rw [hfun]; exact contDiff_snd.sub contDiff_fst
    · exact ((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const 2
    · rw [hhess t y, one_smul]; exact ⟨le_rfl, le_rfl⟩
  have hjacl : LowerJacobianLipschitz g θ 0 0 :=
    ⟨le_rfl, le_rfl, fun y₁ y₂ ↦ by simp [hhess], fun y₁ y₂ ↦ by simp [hjac]⟩
  have hsm : TauCeti.HasLipschitzGrad 1 f id := TauCeti.hasLipschitzGrad_half_norm_sq
  have hupper : UpperGradLipschitz f 1 := by
    refine ⟨zero_le_one, fun x ↦ (hsm.2.1 x).differentiableAt, fun x₁ x₂ ↦ ?_⟩
    have hg_eq : ∀ z, gradient f z = z :=
      fun z ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hsm.2.1 z)).gradient
    rw [hg_eq x₁, hg_eq x₂, one_mul]
  have hmin : lowerMin g θ = θ :=
    ((hparam.lower θ).eq_lowerMin_of_gradY_eq_zero (by rw [hgradY, sub_self])).symm
  have hhyp : exactHypergrad f g θ = θ := by
    have hgf : gradient f θ = θ := (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hsm.2.1 θ)).gradient
    rw [exactHypergrad_def, hmin, hgf, iftMatrix_def, hjac, hhess, inv_one,
      Matrix.transpose_neg, Matrix.transpose_one, neg_neg, Matrix.one_mul]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  exact ⟨hparam, hjacl, hupper, hmin, hhyp⟩

end Witness

end Papers.arxiv_2301_04764

end
