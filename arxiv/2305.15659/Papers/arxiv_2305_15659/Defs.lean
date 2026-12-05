module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ali Jadbabaie, Suvrit Sra,
   "How to escape sharp minima with random perturbations", arXiv:2305.15659 (v1),
   https://arxiv.org/abs/2305.15659v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Core Definitions for Escaping Sharp Minima with Random Perturbations

This module defines the normalized Hessian trace flatness measure, gradient-flow limit maps,
exact and approximate flat local minima, the local neighborhood regularity and Polyak--Łojasiewicz
assumptions, the empirical risk setting, and the Randomly Smoothed Perturbation and
Sharpness-Aware Perturbation algorithms on a finite-dimensional real inner product space.

## Main declarations

- `Papers.arxiv_2305_15659.normalizedHessianTrace`: dimension-normalized trace of the Hessian
  operator `tr(∇²f(x)) / d`.
- `Papers.arxiv_2305_15659.projPerp`: orthogonal projection onto the hyperplane orthogonal to a
  given vector.
- `Papers.arxiv_2305_15659.IsGradientFlowLimit`: characterization of `Φ(x) = lim_{t → ∞} x(t)`
  along the negative gradient flow starting at `x`.
- `Papers.arxiv_2305_15659.IsFlatLocalMin`: exact flat local minimum condition `x ∈ X⋆` and
  `∇(tr̄ ∘ Φ)(x) = 0`.
- `Papers.arxiv_2305_15659.IsApproxFlatLocalMin`: approximate `(ε, ε')`-flat local minimum
  condition `‖x - Φ(x)‖ ≤ ε` and `‖∇(tr̄ ∘ Φ)(Φ(x))‖ ≤ ε'`.
- `Papers.arxiv_2305_15659.LocalMinimaNeighborhood`: local `C⁴` smoothness, `C²` gradient-flow
  limit map, and local Polyak--Łojasiewicz inequality near `X⋆`.
- `Papers.arxiv_2305_15659.SmoothnessBounds`: uniform operator-norm bounds on higher
  derivatives of `f` and `Φ` in the `ζ`-neighborhood of `X⋆`.
- `Papers.arxiv_2305_15659.EmpiricalRiskLoss`: finite-sum empirical risk
  `f = (1/n) ∑ᵢ ℓ(pᵢ(·), yᵢ)` over interpolation minima `X⋆ = {x | ∀ i, pᵢ(x) = yᵢ}`.
- `Papers.arxiv_2305_15659.SampleSmoothnessBounds`: per-sample regularity and derivative
  operator-norm bounds for empirical risk objectives.
- `Papers.arxiv_2305_15659.rsStep`, `Papers.arxiv_2305_15659.rsIterate`,
  `Papers.arxiv_2305_15659.rsOutput`: Randomly Smoothed Perturbation algorithm.
- `Papers.arxiv_2305_15659.samStep`, `Papers.arxiv_2305_15659.samIterate`,
  `Papers.arxiv_2305_15659.samOutput`: Sharpness-Aware Perturbation algorithm.

## Source correspondence

- Normalized Hessian trace (`\ttr`): `main_ICML.tex` (Section 2.2).
- Gradient-flow limit point: `main_ICML.tex` (Definition 1).
- Flat local minima: `main_ICML.tex`
  (Definitions 2 and 3).
- Local neighborhood assumption: `main_ICML.tex` (Assumption 1).
- Projecting-out operator: `main_ICML.tex` (Definition 4).
- Randomly Smoothed Perturbation: `main_ICML.tex` (Algorithm 1).
- Empirical risk training loss: `main_ICML.tex` (Setting 1).
- Sharpness-Aware Perturbation: `main_ICML.tex` (Algorithm 2).
- Derivative operator-norm bounds (`L_T`): `main_ICML.tex` (Appendix A).

## Formalization Notes

None.
-/

open Filter MeasureTheory Metric Set Topology
open scoped Gradient RealInnerProductSpace

noncomputable section

public section

namespace Papers.arxiv_2305_15659

section Flatness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The dimension-normalized trace of the Hessian of `f` at `x`, defined as
`tr(∇²f(x)) / dim E`. -/
@[expose] def normalizedHessianTrace (f : E → ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E (TauCeti.hessianOperator f x).toLinearMap / (Module.finrank ℝ E : ℝ)

/-- Unfolding lemma for `normalizedHessianTrace`. -/
theorem normalizedHessianTrace_def (f : E → ℝ) (x : E) :
    normalizedHessianTrace f x =
      LinearMap.trace ℝ E (TauCeti.hessianOperator f x).toLinearMap / (Module.finrank ℝ E : ℝ) :=
  rfl

/-- Multiplication of `normalizedHessianTrace` by the ambient dimension recovers the unnormalized
Hessian trace when the space is nontrivial. -/
@[simp]
theorem finrank_mul_normalizedHessianTrace [Nontrivial E] (f : E → ℝ) (x : E) :
    (Module.finrank ℝ E : ℝ) * normalizedHessianTrace f x =
      LinearMap.trace ℝ E (TauCeti.hessianOperator f x).toLinearMap := by
  have hd : (Module.finrank ℝ E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := E)).ne'
  rw [normalizedHessianTrace_def, mul_div_cancel₀ _ hd]

end Flatness

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The projecting-out operator `Proj_u^⊥ v`, defined as the orthogonal projection of `v` onto the
orthogonal complement `(Submodule.span ℝ {u})ᗮ`. When `u ≠ 0` this equals
`v - (⟪u, v⟫ / ‖u‖^2) • u`, and when `u = 0` it equals `v`. -/
@[expose] def projPerp (u v : E) : E :=
  (Submodule.span ℝ {u})ᗮ.starProjection v

/-- Unfolding lemma for `projPerp`. -/
theorem projPerp_def (u v : E) :
    projPerp u v = (Submodule.span ℝ {u})ᗮ.starProjection v :=
  rfl

/-- Explicit subtraction formula for `projPerp u v`. -/
theorem projPerp_eq_sub (u v : E) :
    projPerp u v = v - (⟪u, v⟫ / ‖u‖ ^ 2) • u := by
  by_cases hu : u = 0
  · subst hu
    rw [projPerp_def]
    simp [Submodule.starProjection_eq_self_iff]
  · have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    have horth : v - (⟪u, v⟫ / ‖u‖ ^ 2) • u ∈ (Submodule.span ℝ {u})ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hnorm, real_inner_comm, sub_self]
    rw [projPerp_def]
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero horth
    intro w hw
    have hw' : ⟪u, w⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
    rw [sub_sub_cancel, inner_smul_left, RCLike.conj_to_real, hw', mul_zero]

/-- The output of `projPerp u v` is orthogonal to `u`. -/
@[simp]
theorem inner_projPerp_left (u v : E) : ⟪u, projPerp u v⟫ = 0 := by
  rw [projPerp_def]
  exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self u)
    (Submodule.starProjection_apply_mem _ v)

/-- The output of `projPerp u v` is orthogonal to `u` on the right. -/
@[simp]
theorem inner_projPerp_right (u v : E) : ⟪projPerp u v, u⟫ = 0 := by
  rw [real_inner_comm, inner_projPerp_left]

/-- Projecting out `u` from `u` yields `0`. -/
@[simp]
theorem projPerp_self (u : E) : projPerp u u = 0 := by
  by_cases hu : u = 0
  · subst hu
    simp [projPerp_def]
  · have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    rw [projPerp_eq_sub, real_inner_self_eq_norm_sq, div_self hnorm, one_smul, sub_self]

/-- Projecting out `0` acts as the identity. -/
@[simp]
theorem projPerp_zero_left (v : E) : projPerp (0 : E) v = v := by
  simp [projPerp_eq_sub]

/-- Projecting out `u` from `0` yields `0`. -/
@[simp]
theorem projPerp_zero_right (u : E) : projPerp u (0 : E) = 0 := by
  simp [projPerp_def]

/-- `projPerp u` is additive in its second argument. -/
@[simp]
theorem projPerp_add (u v w : E) : projPerp u (v + w) = projPerp u v + projPerp u w := by
  simp [projPerp_def]
  abel

/-- `projPerp u` is homogeneous in its second argument. -/
@[simp]
theorem projPerp_smul (u : E) (c : ℝ) (v : E) : projPerp u (c • v) = c • projPerp u v := by
  simp [projPerp_def]

/-- `projPerp u` respects subtraction in its second argument. -/
@[simp]
theorem projPerp_sub (u v w : E) : projPerp u (v - w) = projPerp u v - projPerp u w := by
  simp [projPerp_def]
  abel

/-- `projPerp u` does not increase norms. -/
theorem norm_projPerp_le (u v : E) : ‖projPerp u v‖ ≤ ‖v‖ := by
  rw [projPerp_def]
  exact Submodule.norm_starProjection_apply_le (Submodule.span ℝ {u})ᗮ v

end Projection

section GradientFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `xStar` is the limiting point `Φ(x) = lim_{t → ∞} x(t)` of a negative gradient trajectory
`x(0) = x`, `x'(t) = -∇f(x(t))` defined for all `t ≥ 0`. -/
@[expose] def IsGradientFlowLimit (f : E → ℝ) (x xStar : E) : Prop :=
  ∃ γ : ℝ → E,
    γ 0 = x ∧
    (∀ t ≥ 0, HasDerivAt γ (-gradient f (γ t)) t) ∧
    Tendsto γ atTop (𝓝 xStar)

/-- Unfolding lemma for `IsGradientFlowLimit`. -/
theorem isGradientFlowLimit_def (f : E → ℝ) (x xStar : E) :
    IsGradientFlowLimit f x xStar =
      (∃ γ : ℝ → E,
        γ 0 = x ∧
        (∀ t ≥ 0, HasDerivAt γ (-gradient f (γ t)) t) ∧
        Tendsto γ atTop (𝓝 xStar)) :=
  rfl

end GradientFlow

section Flatness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A point `x` is a flat local minimum of `f` relative to local minima `XStar` and gradient-flow
limit map `Φ` if `x ∈ XStar` and `∇(tr̄ ∘ Φ)(x) = 0`. -/
@[expose] def IsFlatLocalMin (f : E → ℝ) (Φ : E → E) (XStar : Set E) (x : E) : Prop :=
  x ∈ XStar ∧ gradient (normalizedHessianTrace f ∘ Φ) x = 0

/-- Characterization of `IsFlatLocalMin`. -/
@[simp]
theorem isFlatLocalMin_iff (f : E → ℝ) (Φ : E → E) (XStar : Set E) (x : E) :
    IsFlatLocalMin f Φ XStar x ↔ x ∈ XStar ∧ gradient (normalizedHessianTrace f ∘ Φ) x = 0 :=
  Iff.rfl

/-- Chain-rule form of the flatness stationarity condition: when `tr̄` is differentiable at `Φ(x)`
and `Φ` is differentiable at `x`, `∇(tr̄ ∘ Φ)(x) = (DΦ(x))^* ∇tr̄(Φ(x))`. -/
theorem gradient_normalizedHessianTrace_comp_eq_adjoint
    {f : E → ℝ} {Φ : E → E} {x : E}
    (htr : DifferentiableAt ℝ (normalizedHessianTrace f) (Φ x))
    (hΦ : DifferentiableAt ℝ Φ x) :
    gradient (normalizedHessianTrace f ∘ Φ) x =
      (fderiv ℝ Φ x).adjoint (gradient (normalizedHessianTrace f) (Φ x)) := by
  have hcomp : HasFDerivAt (normalizedHessianTrace f ∘ Φ)
      ((fderiv ℝ (normalizedHessianTrace f) (Φ x)).comp (fderiv ℝ Φ x)) x :=
    htr.hasFDerivAt.comp x hΦ.hasFDerivAt
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, inner_gradient_left]

/-- An isolated local minimum where `DΦ(x) = 0` automatically satisfies the flat local minimum
stationarity condition. -/
theorem isFlatLocalMin_of_fderiv_eq_zero
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {x : E}
    (hx : x ∈ XStar)
    (htr : DifferentiableAt ℝ (normalizedHessianTrace f) (Φ x))
    (hΦ : DifferentiableAt ℝ Φ x)
    (hiso : fderiv ℝ Φ x = 0) :
    IsFlatLocalMin f Φ XStar x := by
  refine ⟨hx, ?_⟩
  rw [gradient_normalizedHessianTrace_comp_eq_adjoint htr hΦ, hiso]
  simp

/-- A point `x` is an `(ε, ε')`-flat local minimum if `x⋆ = Φ(x)` satisfies `‖x - x⋆‖ ≤ ε` and
`‖∇(tr̄ ∘ Φ)(x⋆)‖ ≤ ε'`. -/
@[expose] def IsApproxFlatLocalMin (f : E → ℝ) (Φ : E → E) (eps eps' : ℝ) (x : E) : Prop :=
  ‖x - Φ x‖ ≤ eps ∧ ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖ ≤ eps'

/-- Characterization of `IsApproxFlatLocalMin`. -/
@[simp]
theorem isApproxFlatLocalMin_iff (f : E → ℝ) (Φ : E → E) (eps eps' : ℝ) (x : E) :
    IsApproxFlatLocalMin f Φ eps eps' x ↔
      ‖x - Φ x‖ ≤ eps ∧ ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖ ≤ eps' :=
  Iff.rfl

/-- A `(0, 0)`-flat local minimum at a point `x ∈ XStar` is an exact flat local minimum. -/
theorem isFlatLocalMin_of_isApproxFlatLocalMin_zero
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {x : E}
    (hx : x ∈ XStar) (h : IsApproxFlatLocalMin f Φ 0 0 x) :
    IsFlatLocalMin f Φ XStar x := by
  obtain ⟨hdist, hgrad⟩ := h
  have hfix : Φ x = x := by
    have h0 : ‖x - Φ x‖ = 0 := le_antisymm hdist (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  refine ⟨hx, ?_⟩
  rw [← hfix]
  exact norm_le_zero_iff.mp hgrad

/-- Equivalence between `(0, 0)`-flat local minima and exact flat local minima whenever
`Φ(x) ∈ XStar` and `Φ` fixes `XStar`. -/
theorem isApproxFlatLocalMin_zero_iff
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {x : E}
    (hPhi : Φ x ∈ XStar) (hfix : ∀ xStar ∈ XStar, Φ xStar = xStar) :
    IsApproxFlatLocalMin f Φ 0 0 x ↔ IsFlatLocalMin f Φ XStar x := by
  constructor
  · intro h
    have hx_eq : x = Φ x := sub_eq_zero.mp (norm_le_zero_iff.mp h.1)
    exact isFlatLocalMin_of_isApproxFlatLocalMin_zero (hx_eq ▸ hPhi) h
  · rintro ⟨hx, hgrad⟩
    rw [isApproxFlatLocalMin_iff, hfix x hx, sub_self, norm_zero, hgrad, norm_zero]
    exact ⟨le_rfl, le_rfl⟩

end Flatness

section Neighborhoods

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Local regularity, gradient-flow limit map, and local Polyak--Łojasiewicz inequality within
the `ζ`-neighborhood `Metric.thickening ζ XStar` of the set of local minima `XStar`. -/
@[ext]
structure LocalMinimaNeighborhood (f : E → ℝ) (Φ : E → E) (XStar : Set E) (ζ α : ℝ) : Prop where
  /-- Radius `ζ` of the neighborhood is strictly positive. -/
  zeta_pos : 0 < ζ
  /-- Local Polyak--Łojasiewicz constant `α` is strictly positive. -/
  alpha_pos : 0 < α
  /-- The set of local minima `XStar` is nonempty. -/
  xStar_nonempty : XStar.Nonempty
  /-- Every point of `XStar` is a critical point of `f`. -/
  gradient_eq_zero_of_mem : ∀ xStar ∈ XStar, gradient f xStar = 0
  /-- `f` is four times continuously differentiable on the `ζ`-neighborhood of `XStar`. -/
  contDiffOn_f : ContDiffOn ℝ 4 f (Metric.thickening ζ XStar)
  /-- `Φ` is twice continuously differentiable on the `ζ`-neighborhood of `XStar`. -/
  contDiffOn_Phi : ContDiffOn ℝ 2 Φ (Metric.thickening ζ XStar)
  /-- `Φ` maps the `ζ`-neighborhood into `XStar`. -/
  Phi_mem_xStar : ∀ x ∈ Metric.thickening ζ XStar, Φ x ∈ XStar
  /-- `Φ` is idempotent on the `ζ`-neighborhood of `XStar`. -/
  Phi_idem : ∀ x ∈ Metric.thickening ζ XStar, Φ (Φ x) = Φ x
  /-- `Φ` fixes points of `XStar`. -/
  Phi_eq_self_of_mem : ∀ xStar ∈ XStar, Φ xStar = xStar
  /-- For every `x` in the `ζ`-neighborhood, `Φ(x)` is the limit of a negative gradient flow
  starting at `x` whose trajectory remains inside `Metric.thickening ζ XStar`. -/
  gradientFlow_in_neighborhood :
    ∀ x ∈ Metric.thickening ζ XStar,
      ∃ γ : ℝ → E,
        γ 0 = x ∧
        (∀ t ≥ 0, HasDerivAt γ (-gradient f (γ t)) t) ∧
        (∀ t ≥ 0, γ t ∈ Metric.thickening ζ XStar) ∧
        Tendsto γ atTop (𝓝 (Φ x))
  /-- Local Polyak--Łojasiewicz inequality on `Metric.thickening ζ XStar`. -/
  local_pl :
    ∀ x ∈ Metric.thickening ζ XStar,
      f x - f (Φ x) ≤ (1 / (2 * α)) * ‖gradient f x‖ ^ 2

/-- For every point `x` in `Metric.thickening ζ XStar`, `Φ(x)` is a gradient-flow limit point of `f`
starting at `x`. -/
theorem LocalMinimaNeighborhood.isGradientFlowLimit
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    {x : E} (hx : x ∈ Metric.thickening ζ XStar) :
    IsGradientFlowLimit f x (Φ x) := by
  obtain ⟨γ, hγ0, hγderiv, _, hγlim⟩ := hnb.gradientFlow_in_neighborhood x hx
  exact ⟨γ, hγ0, hγderiv, hγlim⟩

/-- Uniform operator-norm bounds `L_T` on higher derivatives of `f` and `Φ` within the
`ζ`-neighborhood `Metric.thickening ζ XStar`. -/
@[ext]
structure SmoothnessBounds (f : E → ℝ) (Φ : E → E) (XStar : Set E) (ζ : ℝ) where
  /-- Gradient Lipschitz constant `β > 0` on `Metric.thickening ζ XStar`. -/
  beta : ℝ
  beta_pos : 0 < beta
  lipschitz_gradient :
    ∀ x ∈ Metric.thickening ζ XStar, ∀ y ∈ Metric.thickening ζ XStar,
      ‖gradient f x - gradient f y‖ ≤ beta * ‖x - y‖
  /-- Uniform bound `L_{∂Φ} > 0` on `‖DΦ(x)‖`. -/
  bound_dPhi : ℝ
  bound_dPhi_pos : 0 < bound_dPhi
  norm_fderiv_Phi_le :
    ∀ x ∈ Metric.thickening ζ XStar, ‖fderiv ℝ Φ x‖ ≤ bound_dPhi
  /-- Uniform Lipschitz / second-derivative bound `L_{∂²Φ} > 0` on `DΦ`. -/
  bound_d2Phi : ℝ
  bound_d2Phi_pos : 0 < bound_d2Phi
  lipschitz_fderiv_Phi :
    ∀ x ∈ Metric.thickening ζ XStar, ∀ y ∈ Metric.thickening ζ XStar,
      ‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ ≤ bound_d2Phi * ‖x - y‖
  /-- Uniform bound `L_{∇³f} > 0` on the second Fréchet derivative of `∇f`. -/
  bound_d3f : ℝ
  bound_d3f_pos : 0 < bound_d3f
  norm_fderiv2_gradient_le :
    ∀ x ∈ Metric.thickening ζ XStar, ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ ≤ bound_d3f
  /-- Uniform bound `L_{∇⁴f} > 0` on the third Fréchet derivative of `∇f`. -/
  bound_d4f : ℝ
  bound_d4f_pos : 0 < bound_d4f
  lipschitz_fderiv2_gradient :
    ∀ x ∈ Metric.thickening ζ XStar, ∀ y ∈ Metric.thickening ζ XStar,
      ‖fderiv ℝ (fderiv ℝ (gradient f)) x - fderiv ℝ (fderiv ℝ (gradient f)) y‖ ≤
        bound_d4f * ‖x - y‖

/-- Empirical risk training loss setting (`Setting 1`): finite average
`f(x) = (1/n) ∑ᵢ ℓ(pᵢ(x), yᵢ)` over interpolating global minima `XStar = {x | ∀ i, pᵢ(x) = yᵢ}`. -/
@[ext]
structure EmpiricalRiskLoss (n : ℕ) (p : Fin n → E → ℝ) (y : Fin n → ℝ)
    (ell : ℝ → ℝ → ℝ) (fi : Fin n → E → ℝ) (f : E → ℝ) (XStar : Set E) : Prop where
  /-- Number of training examples is positive. -/
  n_pos : 0 < n
  /-- Each sample loss `fᵢ` equals `x ↦ ℓ(pᵢ(x), yᵢ)`. -/
  fi_eq : ∀ i x, fi i x = ell (p i x) (y i)
  /-- Overall loss `f` is the empirical average of `fᵢ`. -/
  f_eq : ∀ x, f x = (1 / (n : ℝ)) * ∑ i : Fin n, fi i x
  /-- Scalar loss `ell(·, y₀)` is minimized at `y₀`. -/
  ell_min : ∀ y0 z, ell y0 y0 ≤ ell z y0
  /-- Scalar loss `ell(·, y₀)` has zero first derivative at `y₀`. -/
  ell_deriv_eq_zero : ∀ y0, deriv (fun z ↦ ell z y0) y0 = 0
  /-- Scalar loss `ell(·, y₀)` has strictly positive second derivative at `y₀`. -/
  ell_second_deriv_pos : ∀ y0, 0 < deriv (deriv (fun z ↦ ell z y0)) y0
  /-- The target minima set `XStar` is the interpolation locus `pᵢ(x) = yᵢ`. -/
  xStar_eq : XStar = {x : E | ∀ i : Fin n, p i x = y i}
  /-- Nonvanishing model prediction gradients on `XStar`. -/
  gradient_p_ne_zero : ∀ x ∈ XStar, ∀ i : Fin n, gradient (p i) x ≠ 0

/-- Uniform per-sample regularity and derivative operator-norm bounds on `Metric.thickening ζ XStar`
for an empirical risk objective `f = (1 / n) ∑ᵢ ℓ(pᵢ(·), yᵢ)`. -/
@[ext]
structure SampleSmoothnessBounds (n : ℕ) (p : Fin n → E → ℝ) (y : Fin n → ℝ)
    (ell : ℝ → ℝ → ℝ) (fi : Fin n → E → ℝ) {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (sb : SmoothnessBounds f Φ XStar ζ) where
  /-- Each sample loss `fᵢ` is four times continuously differentiable on the `ζ`-neighborhood. -/
  contDiffOn_fi : ∀ i : Fin n, ContDiffOn ℝ 4 (fi i) (Metric.thickening ζ XStar)
  /-- Each model prediction `pᵢ` is twice continuously differentiable on the `ζ`-neighborhood. -/
  contDiffOn_p : ∀ i : Fin n, ContDiffOn ℝ 2 (p i) (Metric.thickening ζ XStar)
  /-- For each label `yᵢ`, `z ↦ ℓ(z, yᵢ)` is twice continuously differentiable on `ℝ`. -/
  contDiff_ell : ∀ i : Fin n, ContDiff ℝ 2 (fun z ↦ ell z (y i))
  /-- Higher-derivative operator-norm bounds `L_T` for each sample loss `fᵢ`. -/
  sampleBounds : ∀ i : Fin n, SmoothnessBounds (fi i) Φ XStar ζ
  /-- Each sample loss `fᵢ` has gradient Lipschitz constant at most `β`. -/
  beta_sample_le : ∀ i : Fin n, (sampleBounds i).beta ≤ sb.beta
  /-- Uniform operator-norm bound `L₁ > 0` on `D(∇pᵢ / ‖∇pᵢ‖)` across
  `Metric.thickening ζ XStar`. -/
  bound_du : ℝ
  bound_du_pos : 0 < bound_du
  /-- Differentiability of `z ↦ ∇pᵢ(z) / ‖∇pᵢ(z)‖` on `Metric.thickening ζ XStar`. -/
  differentiableAt_unitGrad_p :
    ∀ (i : Fin n), ∀ x ∈ Metric.thickening ζ XStar,
      DifferentiableAt ℝ (fun z ↦ (‖gradient (p i) z‖⁻¹) • gradient (p i) z) x
  /-- Operator-norm bound `‖D(∇pᵢ / ‖∇pᵢ‖)(x)‖ ≤ L₁` on `Metric.thickening ζ XStar`. -/
  norm_fderiv_unitGrad_p_le :
    ∀ (i : Fin n), ∀ x ∈ Metric.thickening ζ XStar,
      ‖fderiv ℝ (fun z ↦ (‖gradient (p i) z‖⁻¹) • gradient (p i) z) x‖ ≤ bound_du

end Neighborhoods

section Algorithms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- One step of the Randomly Smoothed Perturbation algorithm (`Algorithm 1`): when
`‖∇f(x)‖ ≤ ε₀`, take `x - η (∇f(x) + Proj_{∇f(x)}^⊥ ∇f(x + ρ g))`; otherwise take a standard
gradient step `x - η' ∇f(x)`. -/
@[expose] def rsStep (f : E → ℝ) (η η' ρ eps0 : ℝ) (x : E) (g : Metric.sphere (0 : E) 1) : E :=
  if ‖gradient f x‖ ≤ eps0 then
    x - η • (gradient f x + projPerp (gradient f x) (gradient f (x + ρ • (g : E))))
  else
    x - η' • gradient f x

/-- Unfolding lemma for `rsStep`. -/
theorem rsStep_def (f : E → ℝ) (η η' ρ eps0 : ℝ) (x : E) (g : Metric.sphere (0 : E) 1) :
    rsStep f η η' ρ eps0 x g =
      if ‖gradient f x‖ ≤ eps0 then
        x - η • (gradient f x + projPerp (gradient f x) (gradient f (x + ρ • (g : E))))
      else
        x - η' • gradient f x :=
  rfl

/-- Evaluation of `rsStep` in the small-gradient regime `‖∇f(x)‖ ≤ ε₀`. -/
@[simp]
theorem rsStep_of_le {f : E → ℝ} {η η' ρ eps0 : ℝ} {x : E}
    (hx : ‖gradient f x‖ ≤ eps0) (g : Metric.sphere (0 : E) 1) :
    rsStep f η η' ρ eps0 x g =
      x - η • (gradient f x + projPerp (gradient f x) (gradient f (x + ρ • (g : E)))) := by
  simp [rsStep_def, hx]

/-- Evaluation of `rsStep` in the large-gradient regime `ε₀ < ‖∇f(x)‖`. -/
@[simp]
theorem rsStep_of_gt {f : E → ℝ} {η η' ρ eps0 : ℝ} {x : E}
    (hx : eps0 < ‖gradient f x‖) (g : Metric.sphere (0 : E) 1) :
    rsStep f η η' ρ eps0 x g = x - η' • gradient f x := by
  simp [rsStep_def, not_le.mpr hx]

/-- Iterate sequence `x₀, x₁, ..., x_T` generated by `T` steps of Randomly Smoothed Perturbation
along unit-sphere perturbations `gs : Fin T → Metric.sphere (0 : E) 1`. -/
@[expose] def rsIterate (f : E → ℝ) (η η' ρ eps0 : ℝ) (x0 : E) {T : ℕ}
    (gs : Fin T → Metric.sphere (0 : E) 1) : (t : ℕ) → t ≤ T → E
  | 0, _ => x0
  | t + 1, ht =>
      rsStep f η η' ρ eps0 (rsIterate f η η' ρ eps0 x0 gs t (Nat.le_of_succ_le ht))
        (gs ⟨t, Nat.lt_of_succ_le ht⟩)

/-- Base case of `rsIterate`. -/
@[simp]
theorem rsIterate_zero (f : E → ℝ) (η η' ρ eps0 : ℝ) (x0 : E) {T : ℕ}
    (gs : Fin T → Metric.sphere (0 : E) 1) (h0 : 0 ≤ T) :
    rsIterate f η η' ρ eps0 x0 gs 0 h0 = x0 :=
  rfl

/-- Step recurrence of `rsIterate`. -/
@[simp]
theorem rsIterate_succ (f : E → ℝ) (η η' ρ eps0 : ℝ) (x0 : E) {T : ℕ}
    (gs : Fin T → Metric.sphere (0 : E) 1) (t : ℕ) (ht : t + 1 ≤ T) :
    rsIterate f η η' ρ eps0 x0 gs (t + 1) ht =
      rsStep f η η' ρ eps0 (rsIterate f η η' ρ eps0 x0 gs t (Nat.le_of_succ_le ht))
        (gs ⟨t, Nat.lt_of_succ_le ht⟩) :=
  rfl

/-- Random output `x̂` returned uniformly from `{x₁, ..., x_T}` by `Algorithm 1`. -/
@[expose] def rsOutput (f : E → ℝ) (η η' ρ eps0 : ℝ) (x0 : E) (T : ℕ)
    (ω : (Fin T → Metric.sphere (0 : E) 1) × Fin T) : E :=
  rsIterate f η η' ρ eps0 x0 ω.1 (ω.2.val + 1) (Nat.succ_le_of_lt ω.2.isLt)

/-- Unfolding lemma for `rsOutput`. -/
theorem rsOutput_def (f : E → ℝ) (η η' ρ eps0 : ℝ) (x0 : E) (T : ℕ)
    (ω : (Fin T → Metric.sphere (0 : E) 1) × Fin T) :
    rsOutput f η η' ρ eps0 x0 T ω =
      rsIterate f η η' ρ eps0 x0 ω.1 (ω.2.val + 1) (Nat.succ_le_of_lt ω.2.isLt) :=
  rfl

/-- One step of the Sharpness-Aware Perturbation algorithm (`Algorithm 2`): when `‖∇f(x)‖ ≤ ε₀`,
sample `(i, σ)` and step along `∇f(x) + Proj_{∇f(x)}^⊥ ∇fᵢ(x + ρ σ ∇fᵢ(x)/‖∇fᵢ(x)‖)`;
otherwise take a standard gradient step `x - η' ∇f(x)`. -/
@[expose] def samStep {n : ℕ} (f : E → ℝ) (fi : Fin n → E → ℝ) (η η' ρ eps0 : ℝ)
    (x : E) (sample : Fin n × ℝ) : E :=
  if ‖gradient f x‖ ≤ eps0 then
    let gi := gradient (fi sample.1) x
    let dir := (‖gi‖⁻¹) • gi
    x - η • (gradient f x + projPerp (gradient f x)
      (gradient (fi sample.1) (x + (ρ * sample.2) • dir)))
  else
    x - η' • gradient f x

/-- Unfolding lemma for `samStep`. -/
theorem samStep_def {n : ℕ} (f : E → ℝ) (fi : Fin n → E → ℝ) (η η' ρ eps0 : ℝ)
    (x : E) (sample : Fin n × ℝ) :
    samStep f fi η η' ρ eps0 x sample =
      if ‖gradient f x‖ ≤ eps0 then
        let gi := gradient (fi sample.1) x
        let dir := (‖gi‖⁻¹) • gi
        x - η • (gradient f x + projPerp (gradient f x)
          (gradient (fi sample.1) (x + (ρ * sample.2) • dir)))
      else
        x - η' • gradient f x :=
  rfl

/-- Evaluation of `samStep` in the small-gradient regime `‖∇f(x)‖ ≤ ε₀`. -/
@[simp]
theorem samStep_of_le {n : ℕ} {f : E → ℝ} {fi : Fin n → E → ℝ} {η η' ρ eps0 : ℝ} {x : E}
    (hx : ‖gradient f x‖ ≤ eps0) (sample : Fin n × ℝ) :
    samStep f fi η η' ρ eps0 x sample =
      let gi := gradient (fi sample.1) x
      let dir := (‖gi‖⁻¹) • gi
      x - η • (gradient f x + projPerp (gradient f x)
        (gradient (fi sample.1) (x + (ρ * sample.2) • dir))) := by
  simp [samStep_def, hx]

/-- Evaluation of `samStep` in the large-gradient regime `ε₀ < ‖∇f(x)‖`. -/
@[simp]
theorem samStep_of_gt {n : ℕ} {f : E → ℝ} {fi : Fin n → E → ℝ} {η η' ρ eps0 : ℝ} {x : E}
    (hx : eps0 < ‖gradient f x‖) (sample : Fin n × ℝ) :
    samStep f fi η η' ρ eps0 x sample = x - η' • gradient f x := by
  simp [samStep_def, not_le.mpr hx]

/-- Single-step product measure `Unif(Fin n) × Rademacher` for `Algorithm 2`. -/
@[expose] def samStepMeasure (n : ℕ) : Measure (Fin n × ℝ) :=
  (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))).prod
    TauCeti.Probability.rademacherMeasure

/-- Unfolding lemma for `samStepMeasure`. -/
theorem samStepMeasure_def (n : ℕ) :
    samStepMeasure n =
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))).prod
        TauCeti.Probability.rademacherMeasure :=
  rfl

instance instIsProbabilityMeasure_samStepMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (samStepMeasure n) := by
  unfold samStepMeasure
  infer_instance

/-- Iterate sequence `x₀, x₁, ..., x_T` generated by `T` steps of Sharpness-Aware Perturbation
along samples `samples : Fin T → Fin n × ℝ`. -/
@[expose] def samIterate {n : ℕ} (f : E → ℝ) (fi : Fin n → E → ℝ) (η η' ρ eps0 : ℝ) (x0 : E)
    {T : ℕ} (samples : Fin T → Fin n × ℝ) : (t : ℕ) → t ≤ T → E
  | 0, _ => x0
  | t + 1, ht =>
      samStep f fi η η' ρ eps0 (samIterate f fi η η' ρ eps0 x0 samples t (Nat.le_of_succ_le ht))
        (samples ⟨t, Nat.lt_of_succ_le ht⟩)

/-- Base case of `samIterate`. -/
@[simp]
theorem samIterate_zero {n : ℕ} (f : E → ℝ) (fi : Fin n → E → ℝ) (η η' ρ eps0 : ℝ) (x0 : E)
    {T : ℕ} (samples : Fin T → Fin n × ℝ) (h0 : 0 ≤ T) :
    samIterate f fi η η' ρ eps0 x0 samples 0 h0 = x0 :=
  rfl

/-- Step recurrence of `samIterate`. -/
@[simp]
theorem samIterate_succ {n : ℕ} (f : E → ℝ) (fi : Fin n → E → ℝ) (η η' ρ eps0 : ℝ) (x0 : E)
    {T : ℕ} (samples : Fin T → Fin n × ℝ) (t : ℕ) (ht : t + 1 ≤ T) :
    samIterate f fi η η' ρ eps0 x0 samples (t + 1) ht =
      samStep f fi η η' ρ eps0 (samIterate f fi η η' ρ eps0 x0 samples t (Nat.le_of_succ_le ht))
        (samples ⟨t, Nat.lt_of_succ_le ht⟩) :=
  rfl

/-- Canonical sample space `(Fin T → Fin n × ℝ) × Fin T` for `T` steps of `Algorithm 2`
together with the uniformly chosen output index in `{1, ..., T}`. -/
abbrev SAMSampleSpace (n T : ℕ) : Type :=
  (Fin T → Fin n × ℝ) × Fin T

/-- Canonical probability measure on `SAMSampleSpace n T`. -/
@[expose] def samMeasure (n T : ℕ) : Measure (SAMSampleSpace n T) :=
  (Measure.pi fun _ : Fin T ↦ samStepMeasure n).prod
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin T)))

/-- Unfolding lemma for `samMeasure`. -/
theorem samMeasure_def (n T : ℕ) :
    samMeasure n T =
      (Measure.pi fun _ : Fin T ↦ samStepMeasure n).prod
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin T))) :=
  rfl

instance instIsProbabilityMeasure_samMeasure (n T : ℕ) [NeZero n] [NeZero T] :
    IsProbabilityMeasure (samMeasure n T) := by
  unfold samMeasure
  infer_instance

/-- Random output `x̂` returned uniformly from `{x₁, ..., x_T}` by `Algorithm 2`. -/
@[expose] def samOutput {n : ℕ} (f : E → ℝ) (fi : Fin n → E → ℝ) (η η' ρ eps0 : ℝ) (x0 : E)
    (T : ℕ) (ω : SAMSampleSpace n T) : E :=
  samIterate f fi η η' ρ eps0 x0 ω.1 (ω.2.val + 1) (Nat.succ_le_of_lt ω.2.isLt)

/-- Unfolding lemma for `samOutput`. -/
theorem samOutput_def {n : ℕ} (f : E → ℝ) (fi : Fin n → E → ℝ) (η η' ρ eps0 : ℝ) (x0 : E)
    (T : ℕ) (ω : SAMSampleSpace n T) :
    samOutput f fi η η' ρ eps0 x0 T ω =
      samIterate f fi η η' ρ eps0 x0 ω.1 (ω.2.val + 1) (Nat.succ_le_of_lt ω.2.isLt) :=
  rfl

end Algorithms

section SampleMeasures

variable (E : Type*) [NormedAddCommGroup E]

/-- Canonical sample space `(Fin T → sphere 0 1) × Fin T` for `T` steps of `Algorithm 1`
together with the uniformly chosen output index in `{1, ..., T}` (encoded as `Fin T` via
`k ↦ k.val + 1`). -/
abbrev RSSampleSpace (T : ℕ) : Type _ :=
  (Fin T → Metric.sphere (0 : E) 1) × Fin T

/-- Canonical probability measure on `RSSampleSpace E T`: i.i.d. uniform unit vectors on
`sphere (0 : E) 1` paired with an independent uniform output index in `Fin T`. -/
@[expose] def rsMeasure [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (T : ℕ) : Measure (RSSampleSpace E T) :=
  (Measure.pi fun _ : Fin T ↦ TauCeti.Probability.uniformSphereMeasure E).prod
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin T)))

/-- Unfolding lemma for `rsMeasure`. -/
theorem rsMeasure_def [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (T : ℕ) :
    rsMeasure E T =
      (Measure.pi fun _ : Fin T ↦ TauCeti.Probability.uniformSphereMeasure E).prod
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin T))) :=
  rfl

instance instIsProbabilityMeasure_rsMeasure [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (T : ℕ) [NeZero T] :
    IsProbabilityMeasure (rsMeasure E T) := by
  unfold rsMeasure
  infer_instance

end SampleMeasures

end Papers.arxiv_2305_15659
