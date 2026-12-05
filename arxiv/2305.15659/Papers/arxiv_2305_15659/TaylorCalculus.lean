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

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2305_15659.AuxiliaryGeometry
public import Papers.arxiv_2305_15659.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Higher-Order Taylor Expansion and Sphere Trace Identities

This module establishes the higher-order Fréchet Taylor remainder bound for smooth vector fields
and gradients, the third-derivative identity relating directional Hessian quadratic forms to the
second Fréchet derivative of the gradient, the first and second uniform unit-sphere moment
identities recovering the gradient of the normalized Hessian trace, the self-adjoint projection
property of `DΦ(x⋆)` on `X⋆`, nonnegativity and `β`-boundedness of `normalizedHessianTrace`, and
the Lipschitz bounds on `∇ tr̄(f)` and `(DΦ)^* ∇ tr̄(f)` within the `ζ`-neighborhood of `X⋆`.

## Main declarations

- `Papers.arxiv_2305_15659.fderiv_second_order_taylor_bound`: cubic remainder bound
  `(1 / 6) * M * ‖h‖ ^ 3` for the second-order Fréchet Taylor expansion along a line segment.
- `Papers.arxiv_2305_15659.gradient_taylor_second_order_bound`: second-order Fréchet Taylor
  expansion of `gradient f (x + h)` with remainder at most `(1 / 6) * sb.bound_d4f * ‖h‖ ^ 3`.
- `Papers.arxiv_2305_15659.gradient_inner_hessianOperator_self`: third-derivative identity
  `gradient (fun z ↦ ⟪u, TauCeti.hessianOperator f z u⟫) x = fderiv ℝ (fderiv ℝ (gradient f)) x u u`
  for `C³` functions.
- `Papers.arxiv_2305_15659.differentiableAt_normalizedHessianTrace`: differentiability of
  `normalizedHessianTrace f` at points where `f` is `C³`.
- `Papers.arxiv_2305_15659.gradient_normalizedHessianTrace_eq_sum_orthonormalBasis`:
  orthonormal-basis expansion of `gradient (normalizedHessianTrace f) x`.
- `Papers.arxiv_2305_15659.integral_fderiv_gradient_uniformSphereMeasure`: vanishing sphere mean
  of `g ↦ fderiv ℝ (gradient f) x g`.
- `Papers.arxiv_2305_15659.integral_fderiv2_gradient_uniformSphereMeasure`: sphere expectation
  identity `𝔼_g[D²(∇f)(x)(g, g)] = gradient (normalizedHessianTrace f) x`.
- `Papers.arxiv_2305_15659.norm_gradient_normalizedHessianTrace_le`: uniform bound
  `‖gradient (normalizedHessianTrace f) x‖ ≤ sb.bound_d3f` on `Metric.thickening ζ XStar`.
- `Papers.arxiv_2305_15659.lipschitz_gradient_normalizedHessianTrace`: Lipschitz bound with
  constant `sb.bound_d4f` for `gradient (normalizedHessianTrace f)` on `Metric.thickening ζ XStar`.
- `Papers.arxiv_2305_15659.lipschitz_adjoint_fderiv_Phi_gradient_normalizedHessianTrace`:
  Lipschitz bound with constant `sb.bound_d2Phi * sb.bound_d3f + sb.bound_dPhi * sb.bound_d4f` for
  `x ↦ (fderiv ℝ Φ x).adjoint (gradient (normalizedHessianTrace f) x)`.
- `Papers.arxiv_2305_15659.lipschitz_adjoint_fderiv_Phi_fderiv2_gradient`: directional
  third-derivative Lipschitz bound for `x ↦ (fderiv ℝ Φ x).adjoint (D²(∇f)(x)(u, u))`.
- `Papers.arxiv_2305_15659.isSelfAdjoint_fderiv_Phi_of_mem_xStar` and
  `Papers.arxiv_2305_15659.gradient_normalizedHessianTrace_comp_eq_fderiv_of_mem_xStar`:
  self-adjointness of `DΦ(x⋆)` as orthogonal projection onto `ker ∇²f(x⋆)` on `XStar`.
- `Papers.arxiv_2305_15659.normalizedHessianTrace_nonneg_of_mem_xStar`,
  `Papers.arxiv_2305_15659.abs_normalizedHessianTrace_le_beta_of_mem`, and
  `Papers.arxiv_2305_15659.normalizedHessianTrace_le_beta_of_mem`: range bounds
  `0 ≤ tr̄(x⋆) ≤ β` on `XStar` and `|tr̄(x)| ≤ β` on `Metric.thickening ζ XStar`.

## Source correspondence

- Lipschitz constant `L₀ = L_{∂²Φ} L_{∇³f} + L_{∂Φ} L_{∇⁴f}` of `∂Φ(x) ∇ tr̄(x)`:
  `main_ICML.tex` (Appendix B, lines 925--926, `arXiv:2305.15659v1`).
- Second-order Taylor expansion of `∇f(x + ρ g)`, third-derivative directional trace identity
  `∇³f(x)[u, u] = ∇ ⟪u, ∇²f(x) u⟫`, and uniform sphere second-moment trace identity:
  `main_ICML.tex` (Appendix D.4, lines 1260--1276, and
  Appendix D.6, lines 1330--1345, `arXiv:2305.15659v1`).

## Formalization Notes

None.
-/

open Filter MeasureTheory Metric Set Topology
open scoped Gradient RealInnerProductSpace

noncomputable section

public section

namespace Papers.arxiv_2305_15659

section SecondOrderTaylor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma add_smul_mem_segment {x h : E} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    x + t • h ∈ segment ℝ x (x + h) := by
  rw [segment_eq_image']
  exact ⟨t, ht, by simp⟩

/-- Second-order Fréchet Taylor remainder bound along a line segment: if `G : E → F` is
differentiable with differentiable Fréchet derivative along `segment ℝ x (x + h)` and
`fderiv ℝ (fderiv ℝ G)` satisfies a Lipschitz bound at `x` with constant `M` along the segment,
then the quadratic Taylor approximation error at `x + h` is at most `(1 / 6) * M * ‖h‖ ^ 3`. -/
theorem fderiv_second_order_taylor_bound
    {G : E → F} {x h : E} {M : ℝ}
    (hG : ∀ z ∈ segment ℝ x (x + h), DifferentiableAt ℝ G z)
    (hDG : ∀ z ∈ segment ℝ x (x + h), DifferentiableAt ℝ (fderiv ℝ G) z)
    (hlip : ∀ z ∈ segment ℝ x (x + h),
      ‖fderiv ℝ (fderiv ℝ G) z - fderiv ℝ (fderiv ℝ G) x‖ ≤ M * ‖z - x‖) :
    ‖G (x + h) - G x - fderiv ℝ G x h -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) x h h‖ ≤
      (1 / 6) * M * ‖h‖ ^ 3 := by
  have hray : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • h) h t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  let R₁ : ℝ → E →L[ℝ] F := fun t ↦
    fderiv ℝ G (x + t • h) - fderiv ℝ G x - t • fderiv ℝ (fderiv ℝ G) x h
  let R₁' : ℝ → E →L[ℝ] F := fun t ↦
    (fderiv ℝ (fderiv ℝ G) (x + t • h) - fderiv ℝ (fderiv ℝ G) x) h
  have hR₁_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt R₁ (R₁' t) t := by
    intro t ht
    have hz : x + t • h ∈ segment ℝ x (x + h) := add_smul_mem_segment ht
    have h₁ : HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (x + s • h))
        (fderiv ℝ (fderiv ℝ G) (x + t • h) h) t :=
      (hDG _ hz).hasFDerivAt.comp_hasDerivAt t (hray t)
    have h₂ : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ (fderiv ℝ G) x h)
        (fderiv ℝ (fderiv ℝ G) x h) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ (fderiv ℝ G) x h)
    exact (h₁.sub_const (fderiv ℝ G x)).fun_sub h₂
  let B₁ : ℝ → ℝ := fun t ↦ (1 / 2) * M * ‖h‖ ^ 2 * t ^ 2
  let B₁' : ℝ → ℝ := fun t ↦ M * ‖h‖ ^ 2 * t
  have hB₁_deriv : ∀ t : ℝ, HasDerivAt B₁ (B₁' t) t := fun t ↦ by
    convert (hasDerivAt_pow 2 t).const_mul ((1 / 2) * M * ‖h‖ ^ 2) using 1
    simp only [B₁']
    ring
  have hR₁_bound : ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → ‖R₁ t‖ ≤ B₁ t := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t ht ↦ (hR₁_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hR₁_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [R₁, B₁]) hB₁_deriv ?_
    intro t ht
    have hz : x + t • h ∈ segment ℝ x (x + h) := add_smul_mem_segment (Ico_subset_Icc_self ht)
    calc
      ‖R₁' t‖ ≤ ‖fderiv ℝ (fderiv ℝ G) (x + t • h) - fderiv ℝ (fderiv ℝ G) x‖ * ‖h‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * ‖x + t • h - x‖) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (hlip _ hz) (norm_nonneg h)
      _ = B₁' t := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        simp only [B₁']
        ring
  let R₂ : ℝ → F := fun t ↦
    G (x + t • h) - G x - t • fderiv ℝ G x h -
      ((1 / 2) * t ^ 2) • fderiv ℝ (fderiv ℝ G) x h h
  let R₂' : ℝ → F := fun t ↦ R₁ t h
  have hR₂_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt R₂ (R₂' t) t := by
    intro t ht
    have hz : x + t • h ∈ segment ℝ x (x + h) := add_smul_mem_segment ht
    have h₁ : HasDerivAt (fun s : ℝ ↦ G (x + s • h)) (fderiv ℝ G (x + t • h) h) t :=
      (hG _ hz).hasFDerivAt.comp_hasDerivAt t (hray t)
    have h₂ : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ G x h) (fderiv ℝ G x h) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ G x h)
    have hsq : HasDerivAt (fun s : ℝ ↦ (1 / 2) * s ^ 2) t t := by
      convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1
      ring
    have h₃ : HasDerivAt (fun s : ℝ ↦ ((1 / 2) * s ^ 2) • fderiv ℝ (fderiv ℝ G) x h h)
        (t • fderiv ℝ (fderiv ℝ G) x h h) t :=
      hsq.smul_const (fderiv ℝ (fderiv ℝ G) x h h)
    exact ((h₁.sub_const (G x)).fun_sub h₂).fun_sub h₃
  let B₂ : ℝ → ℝ := fun t ↦ (1 / 6) * M * ‖h‖ ^ 3 * t ^ 3
  let B₂' : ℝ → ℝ := fun t ↦ (1 / 2) * M * ‖h‖ ^ 3 * t ^ 2
  have hB₂_deriv : ∀ t : ℝ, HasDerivAt B₂ (B₂' t) t := fun t ↦ by
    convert (hasDerivAt_pow 3 t).const_mul ((1 / 6) * M * ‖h‖ ^ 3) using 1
    simp only [B₂']
    ring
  have hR₂_bound : ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → ‖R₂ t‖ ≤ B₂ t := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t ht ↦ (hR₂_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hR₂_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [R₂, B₂]) hB₂_deriv ?_
    intro t ht
    calc
      ‖R₂' t‖ = ‖R₁ t h‖ := rfl
      _ ≤ ‖R₁ t‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B₁ t * ‖h‖ :=
        mul_le_mul_of_nonneg_right (hR₁_bound (Ico_subset_Icc_self ht)) (norm_nonneg h)
      _ = B₂' t := by
        simp only [B₁, B₂']
        ring
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  simpa [R₂, B₂] using hR₂_bound h1

end SecondOrderTaylor

section GradientTaylorAndThirdDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Second-order Fréchet Taylor expansion of `gradient f (x + h)` around `x` within
`Metric.thickening ζ XStar`, with cubic remainder bounded by `(1 / 6) * sb.bound_d4f * ‖h‖ ^ 3`. -/
theorem gradient_taylor_second_order_bound
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (hf : ContDiffOn ℝ 4 f (Metric.thickening ζ XStar))
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x h : E} (hseg : segment ℝ x (x + h) ⊆ Metric.thickening ζ XStar) :
    ‖gradient f (x + h) - gradient f x - fderiv ℝ (gradient f) x h -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (gradient f)) x h h‖ ≤
      (1 / 6) * sb.bound_d4f * ‖h‖ ^ 3 := by
  have hx : x ∈ Metric.thickening ζ XStar := hseg (left_mem_segment ℝ x (x + h))
  refine fderiv_second_order_taylor_bound (G := gradient f) (M := sb.bound_d4f) ?_ ?_ ?_
  · intro z hz
    have hfz : ContDiffAt ℝ 4 f z := hf.contDiffAt (Metric.isOpen_thickening.mem_nhds (hseg hz))
    have hcg : ContDiffAt ℝ 1 (gradient f) z := by
      simpa using TauCeti.contDiffAt_iteratedGradientChain hfz 0 (m := 1) (by norm_num)
    exact hcg.differentiableAt one_ne_zero
  · intro z hz
    have hfz : ContDiffAt ℝ 4 f z := hf.contDiffAt (Metric.isOpen_thickening.mem_nhds (hseg hz))
    have hcdg : ContDiffAt ℝ 1 (fderiv ℝ (gradient f)) z := by
      simpa using TauCeti.contDiffAt_iteratedGradientChain hfz 1 (m := 1) (by norm_num)
    exact hcdg.differentiableAt one_ne_zero
  · intro z hz
    exact sb.lipschitz_fderiv2_gradient z (hseg hz) x hx

/-- For a function `f` that is three times continuously differentiable at `x` and any vector
`u : E`, the gradient of the quadratic Hessian directional form `z ↦ ⟪u, ∇²f(z) u⟫` at `x`
equals `D²(∇f)(x)(u, u)`. -/
theorem gradient_inner_hessianOperator_self
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (u : E) :
    gradient (fun z ↦ ⟪u, TauCeti.hessianOperator f z u⟫) x =
      fderiv ℝ (fderiv ℝ (gradient f)) x u u := by
  have hH : DifferentiableAt ℝ (TauCeti.hessianOperator f) x :=
    (hf.contDiffAt_hessianOperator (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hHu : DifferentiableAt ℝ (fun z ↦ TauCeti.hessianOperator f z u) x :=
    hH.clm_apply (differentiableAt_const u)
  have hgrad : ContDiffAt ℝ 2 (gradient f) x := by
    simpa using TauCeti.contDiffAt_iteratedGradientChain hf 0 (m := 2) (by norm_num)
  have hfu : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ f y u) x :=
    (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hself : IsSelfAdjoint (fderiv ℝ (fderiv ℝ (gradient f)) x u) := by
    rw [funext (TauCeti.fderiv_gradient f), hf.fderiv_hessianOperator_apply u]
    exact hfu.isSelfAdjoint_hessianOperator
  have hadj : (fderiv ℝ (fderiv ℝ (gradient f)) x u).adjoint =
      fderiv ℝ (fderiv ℝ (gradient f)) x u :=
    hself
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left]
  calc
    fderiv ℝ (fun z ↦ ⟪u, TauCeti.hessianOperator f z u⟫) x v =
        ⟪u, fderiv ℝ (TauCeti.hessianOperator f) x v u⟫ := by
      rw [fderiv_inner_apply ℝ (differentiableAt_const u) hHu,
        fderiv_clm_apply hH (differentiableAt_const u)]
      simp
    _ = ⟪u, fderiv ℝ (fderiv ℝ (gradient f)) x v u⟫ := by
      rw [← funext (TauCeti.fderiv_gradient f)]
    _ = ⟪u, fderiv ℝ (fderiv ℝ (gradient f)) x u v⟫ := by
      rw [hgrad.isSymmSndFDerivAt (by norm_num) v u]
    _ = ⟪(fderiv ℝ (fderiv ℝ (gradient f)) x u).adjoint u, v⟫ :=
      ((fderiv ℝ (fderiv ℝ (gradient f)) x u).adjoint_inner_left v u).symm
    _ = ⟪fderiv ℝ (fderiv ℝ (gradient f)) x u u, v⟫ := by
      rw [hadj]

end GradientTaylorAndThirdDeriv

section NormalizedHessianTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma trace_toLinearMap_eq_sum_orthonormalBasis
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E) :
    LinearMap.trace ℝ E T.toLinearMap = ∑ i, ⟪b i, T (b i)⟫ := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis T.toLinearMap, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis,
    b.coe_toBasis_repr_apply, b.repr_apply_apply]

private lemma normalizedHessianTrace_eq_sum_orthonormalBasis
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (f : E → ℝ) (z : E) :
    normalizedHessianTrace f z =
      (∑ i, ⟪b i, TauCeti.hessianOperator f z (b i)⟫) / (Module.finrank ℝ E : ℝ) := by
  rw [normalizedHessianTrace_def, trace_toLinearMap_eq_sum_orthonormalBasis b]

/-- If `f` is three times continuously differentiable at `x`, then `normalizedHessianTrace f`
is differentiable at `x`. -/
theorem differentiableAt_normalizedHessianTrace
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    DifferentiableAt ℝ (normalizedHessianTrace f) x := by
  let b := stdOrthonormalBasis ℝ E
  have hH : DifferentiableAt ℝ (TauCeti.hessianOperator f) x :=
    (hf.contDiffAt_hessianOperator (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hterm : ∀ i, DifferentiableAt ℝ (fun z ↦ ⟪b i, TauCeti.hessianOperator f z (b i)⟫) x :=
    fun i ↦ (differentiableAt_const (b i)).inner ℝ (hH.clm_apply (differentiableAt_const (b i)))
  rw [funext (normalizedHessianTrace_eq_sum_orthonormalBasis b f)]
  have hsum : HasFDerivAt (fun z ↦ ∑ i, ⟪b i, TauCeti.hessianOperator f z (b i)⟫)
      (∑ i, fderiv ℝ (fun z ↦ ⟪b i, TauCeti.hessianOperator f z (b i)⟫) x) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hterm i).hasFDerivAt
  simpa [div_eq_inv_mul] using (hsum.const_mul (Module.finrank ℝ E : ℝ)⁻¹).differentiableAt

/-- Orthonormal-basis expansion of `gradient (normalizedHessianTrace f) x` for `C³` functions:
`∇(normalizedHessianTrace f)(x) = (dim E)⁻¹ • ∑ᵢ D²(∇f)(x)(bᵢ, bᵢ)`. -/
theorem gradient_normalizedHessianTrace_eq_sum_orthonormalBasis
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    gradient (normalizedHessianTrace f) x =
      ((Module.finrank ℝ E : ℝ)⁻¹) • ∑ i, fderiv ℝ (fderiv ℝ (gradient f)) x (b i) (b i) := by
  have hH : DifferentiableAt ℝ (TauCeti.hessianOperator f) x :=
    (hf.contDiffAt_hessianOperator (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hterm : ∀ i : ι, DifferentiableAt ℝ (fun z ↦ ⟪b i, TauCeti.hessianOperator f z (b i)⟫) x :=
    fun i ↦ (differentiableAt_const (b i)).inner ℝ (hH.clm_apply (differentiableAt_const (b i)))
  have hfderiv : HasFDerivAt (normalizedHessianTrace f)
      ((Module.finrank ℝ E : ℝ)⁻¹ •
        ∑ i : ι, fderiv ℝ (fun z ↦ ⟪b i, TauCeti.hessianOperator f z (b i)⟫) x) x := by
    rw [funext (normalizedHessianTrace_eq_sum_orthonormalBasis b f)]
    have hsum : HasFDerivAt (fun z ↦ ∑ i : ι, ⟪b i, TauCeti.hessianOperator f z (b i)⟫)
        (∑ i : ι, fderiv ℝ (fun z ↦ ⟪b i, TauCeti.hessianOperator f z (b i)⟫) x) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (hterm i).hasFDerivAt
    simpa [div_eq_inv_mul] using hsum.const_mul (Module.finrank ℝ E : ℝ)⁻¹
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, hfderiv.fderiv, smul_apply,
    sum_apply, inner_smul_left, RCLike.conj_to_real, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← gradient_inner_hessianOperator_self hf (b i), inner_gradient_left]

end NormalizedHessianTrace

section SphereMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- First-moment vanishing for the linearized gradient along a uniform random unit vector:
`∫ g, D(∇f)(x) g ∂uniformSphereMeasure E = 0`. -/
theorem integral_fderiv_gradient_uniformSphereMeasure (f : E → ℝ) (x : E) :
    ∫ g : Metric.sphere (0 : E) 1, fderiv ℝ (gradient f) x (g : E)
      ∂TauCeti.Probability.uniformSphereMeasure E = 0 := by
  rw [(fderiv ℝ (gradient f) x).integral_comp_comm
    ((TauCeti.Probability.memLp_coe_uniformSphereMeasure 1).integrable le_rfl),
    TauCeti.Probability.integral_coe_uniformSphereMeasure, map_zero]

/-- Second-moment trace identity for the second Fréchet derivative of `∇f` along a uniform random
unit vector: when `f` is `C³` at `x`, the sphere expectation of `g ↦ D²(∇f)(x)(g, g)` equals
`gradient (normalizedHessianTrace f) x`. -/
theorem integral_fderiv2_gradient_uniformSphereMeasure
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    ∫ g : Metric.sphere (0 : E) 1, fderiv ℝ (fderiv ℝ (gradient f)) x (g : E) (g : E)
      ∂TauCeti.Probability.uniformSphereMeasure E =
      gradient (normalizedHessianTrace f) x := by
  let A := fderiv ℝ (fderiv ℝ (gradient f)) x
  let b := stdOrthonormalBasis ℝ E
  have hcont : Continuous fun g : Metric.sphere (0 : E) 1 ↦ A (g : E) (g : E) :=
    (A.continuous.comp continuous_subtype_val).clm_apply continuous_subtype_val
  have hint : Integrable (fun g : Metric.sphere (0 : E) 1 ↦ A (g : E) (g : E))
      (TauCeti.Probability.uniformSphereMeasure E) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable ‖A‖ (Eventually.of_forall fun g ↦ ?_)
    have hg : ‖(g : E)‖ = 1 := norm_eq_of_mem_sphere g
    calc
      ‖A (g : E) (g : E)‖ ≤ ‖A‖ * ‖(g : E)‖ * ‖(g : E)‖ := A.le_opNorm₂ (g : E) (g : E)
      _ = ‖A‖ := by simp [hg]
  apply ext_inner_left ℝ
  intro v
  rw [← integral_inner hint v]
  let Lv : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E v
  let B : E →L[ℝ] E →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ E E ℝ Lv).comp A
  have hB : ∀ u w : E, B u w = ⟪v, A u w⟫ := fun u w ↦ rfl
  have hInt : (∫ g : Metric.sphere (0 : E) 1, ⟪v, A (g : E) (g : E)⟫
      ∂TauCeti.Probability.uniformSphereMeasure E) =
      ∫ g : Metric.sphere (0 : E) 1, B (g : E) (g : E)
        ∂TauCeti.Probability.uniformSphereMeasure E := rfl
  rw [hInt, TauCeti.Probability.integral_bilinear_self_uniformSphereMeasure b B,
    gradient_normalizedHessianTrace_eq_sum_orthonormalBasis b hf,
    inner_smul_right, inner_sum]
  simp only [hB, A, div_eq_inv_mul]

end SphereMoments

section FlatnessLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma contDiffAt_three_of_mem_thickening
    {f : E → ℝ} {XStar : Set E} {ζ : ℝ}
    (hf : ContDiffOn ℝ 4 f (Metric.thickening ζ XStar))
    {x : E} (hx : x ∈ Metric.thickening ζ XStar) :
    ContDiffAt ℝ 3 f x :=
  (hf.contDiffAt (Metric.isOpen_thickening.mem_nhds hx)).of_le (by norm_num)

private lemma norm_adjoint_apply_sub_le
    {A₁ A₂ : E →L[ℝ] E} {u₁ u₂ : E} {LA MA Mu Lu d : ℝ}
    (hLA : ‖A₁ - A₂‖ ≤ LA * d) (hMA : ‖A₂‖ ≤ MA)
    (hMu : ‖u₁‖ ≤ Mu) (hLu : ‖u₁ - u₂‖ ≤ Lu * d)
    (hLA_nonneg : 0 ≤ LA * d) (hMA_nonneg : 0 ≤ MA) :
    ‖A₁.adjoint u₁ - A₂.adjoint u₂‖ ≤ (LA * Mu + MA * Lu) * d := by
  have hdecomp : A₁.adjoint u₁ - A₂.adjoint u₂ =
      (A₁.adjoint - A₂.adjoint) u₁ + A₂.adjoint (u₁ - u₂) := by
    simp [map_sub]
  have hadj_sub : ‖A₁.adjoint - A₂.adjoint‖ = ‖A₁ - A₂‖ := by
    rw [← map_sub]
    exact ContinuousLinearMap.adjoint.norm_map (A₁ - A₂)
  have hadj_norm : ‖A₂.adjoint‖ = ‖A₂‖ :=
    ContinuousLinearMap.adjoint.norm_map A₂
  rw [hdecomp]
  calc
    ‖(A₁.adjoint - A₂.adjoint) u₁ + A₂.adjoint (u₁ - u₂)‖ ≤
        ‖(A₁.adjoint - A₂.adjoint) u₁‖ + ‖A₂.adjoint (u₁ - u₂)‖ := norm_add_le _ _
    _ ≤ ‖A₁.adjoint - A₂.adjoint‖ * ‖u₁‖ + ‖A₂.adjoint‖ * ‖u₁ - u₂‖ :=
      add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ = ‖A₁ - A₂‖ * ‖u₁‖ + ‖A₂‖ * ‖u₁ - u₂‖ := by rw [hadj_sub, hadj_norm]
    _ ≤ (LA * d) * Mu + MA * (Lu * d) :=
      add_le_add (mul_le_mul hLA hMu (norm_nonneg _) hLA_nonneg)
        (mul_le_mul hMA hLu (norm_nonneg _) hMA_nonneg)
    _ = (LA * Mu + MA * Lu) * d := by ring

/-- Within `Metric.thickening ζ XStar`, the norm of `gradient (normalizedHessianTrace f) x` is at
most `sb.bound_d3f`. -/
theorem norm_gradient_normalizedHessianTrace_le
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (hf : ContDiffOn ℝ 4 f (Metric.thickening ζ XStar))
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x : E} (hx : x ∈ Metric.thickening ζ XStar) :
    ‖gradient (normalizedHessianTrace f) x‖ ≤ sb.bound_d3f := by
  let b := stdOrthonormalBasis ℝ E
  rw [gradient_normalizedHessianTrace_eq_sum_orthonormalBasis b
    (contDiffAt_three_of_mem_thickening hf hx)]
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hd | hd
  · simp [hd, sb.bound_d3f_pos.le]
  · have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hd
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos)]
    have hsum : ‖∑ i, fderiv ℝ (fderiv ℝ (gradient f)) x (b i) (b i)‖ ≤
        (Module.finrank ℝ E : ℝ) * sb.bound_d3f := by
      calc
        ‖∑ i, fderiv ℝ (fderiv ℝ (gradient f)) x (b i) (b i)‖ ≤
            ∑ i, ‖fderiv ℝ (fderiv ℝ (gradient f)) x (b i) (b i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin (Module.finrank ℝ E), sb.bound_d3f := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc
            ‖fderiv ℝ (fderiv ℝ (gradient f)) x (b i) (b i)‖ ≤
                ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ * ‖b i‖ * ‖b i‖ :=
              (fderiv ℝ (fderiv ℝ (gradient f)) x).le_opNorm₂ (b i) (b i)
            _ = ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ := by simp [b.orthonormal.norm_eq_one i]
            _ ≤ sb.bound_d3f := sb.norm_fderiv2_gradient_le x hx
        _ = (Module.finrank ℝ E : ℝ) * sb.bound_d3f := by simp
    calc
      (Module.finrank ℝ E : ℝ)⁻¹ * ‖∑ i, fderiv ℝ (fderiv ℝ (gradient f)) x (b i) (b i)‖ ≤
          (Module.finrank ℝ E : ℝ)⁻¹ * ((Module.finrank ℝ E : ℝ) * sb.bound_d3f) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hd_pos.le)
      _ = sb.bound_d3f := inv_mul_cancel_left₀ hd_pos.ne' sb.bound_d3f

/-- Within `Metric.thickening ζ XStar`, `gradient (normalizedHessianTrace f)` is Lipschitz with
constant `sb.bound_d4f`. -/
theorem lipschitz_gradient_normalizedHessianTrace
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (hf : ContDiffOn ℝ 4 f (Metric.thickening ζ XStar))
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x y : E} (hx : x ∈ Metric.thickening ζ XStar) (hy : y ∈ Metric.thickening ζ XStar) :
    ‖gradient (normalizedHessianTrace f) x - gradient (normalizedHessianTrace f) y‖ ≤
      sb.bound_d4f * ‖x - y‖ := by
  let b := stdOrthonormalBasis ℝ E
  rw [gradient_normalizedHessianTrace_eq_sum_orthonormalBasis b
      (contDiffAt_three_of_mem_thickening hf hx),
    gradient_normalizedHessianTrace_eq_sum_orthonormalBasis b
      (contDiffAt_three_of_mem_thickening hf hy),
    ← smul_sub, ← Finset.sum_sub_distrib]
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hd | hd
  · simp [hd, mul_nonneg sb.bound_d4f_pos.le (norm_nonneg (x - y))]
  · have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hd
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos)]
    let D := fderiv ℝ (fderiv ℝ (gradient f)) x - fderiv ℝ (fderiv ℝ (gradient f)) y
    have hsum : ‖∑ i, (fderiv ℝ (fderiv ℝ (gradient f)) x (b i) (b i) -
        fderiv ℝ (fderiv ℝ (gradient f)) y (b i) (b i))‖ ≤
        (Module.finrank ℝ E : ℝ) * (sb.bound_d4f * ‖x - y‖) := by
      calc
        ‖∑ i, (fderiv ℝ (fderiv ℝ (gradient f)) x (b i) (b i) -
            fderiv ℝ (fderiv ℝ (gradient f)) y (b i) (b i))‖ ≤
            ∑ i, ‖D (b i) (b i)‖ :=
          norm_sum_le Finset.univ fun i ↦ D (b i) (b i)
        _ ≤ ∑ _i : Fin (Module.finrank ℝ E), sb.bound_d4f * ‖x - y‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc
            ‖D (b i) (b i)‖ ≤ ‖D‖ * ‖b i‖ * ‖b i‖ := D.le_opNorm₂ (b i) (b i)
            _ = ‖D‖ := by simp [b.orthonormal.norm_eq_one i]
            _ ≤ sb.bound_d4f * ‖x - y‖ := sb.lipschitz_fderiv2_gradient x hx y hy
        _ = (Module.finrank ℝ E : ℝ) * (sb.bound_d4f * ‖x - y‖) := by simp
    calc
      (Module.finrank ℝ E : ℝ)⁻¹ * ‖∑ i, (fderiv ℝ (fderiv ℝ (gradient f)) x (b i) (b i) -
          fderiv ℝ (fderiv ℝ (gradient f)) y (b i) (b i))‖ ≤
          (Module.finrank ℝ E : ℝ)⁻¹ * ((Module.finrank ℝ E : ℝ) * (sb.bound_d4f * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hd_pos.le)
      _ = sb.bound_d4f * ‖x - y‖ := inv_mul_cancel_left₀ hd_pos.ne' _

/-- Within `Metric.thickening ζ XStar`, the map
`x ↦ (fderiv ℝ Φ x).adjoint (gradient (normalizedHessianTrace f) x)` is Lipschitz with constant
`sb.bound_d2Phi * sb.bound_d3f + sb.bound_dPhi * sb.bound_d4f`. -/
theorem lipschitz_adjoint_fderiv_Phi_gradient_normalizedHessianTrace
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (hf : ContDiffOn ℝ 4 f (Metric.thickening ζ XStar))
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x y : E} (hx : x ∈ Metric.thickening ζ XStar) (hy : y ∈ Metric.thickening ζ XStar) :
    ‖(fderiv ℝ Φ x).adjoint (gradient (normalizedHessianTrace f) x) -
        (fderiv ℝ Φ y).adjoint (gradient (normalizedHessianTrace f) y)‖ ≤
      (sb.bound_d2Phi * sb.bound_d3f + sb.bound_dPhi * sb.bound_d4f) * ‖x - y‖ :=
  norm_adjoint_apply_sub_le
    (sb.lipschitz_fderiv_Phi x hx y hy)
    (sb.norm_fderiv_Phi_le y hy)
    (norm_gradient_normalizedHessianTrace_le hf sb hx)
    (lipschitz_gradient_normalizedHessianTrace hf sb hx hy)
    (mul_nonneg sb.bound_d2Phi_pos.le (norm_nonneg (x - y)))
    sb.bound_dPhi_pos.le

/-- Within `Metric.thickening ζ XStar`, for any vector `u : E`, the directional third-derivative
field `x ↦ (fderiv ℝ Φ x).adjoint (fderiv ℝ (fderiv ℝ (gradient f)) x u u)` is Lipschitz with
constant `(sb.bound_d2Phi * sb.bound_d3f + sb.bound_dPhi * sb.bound_d4f) * ‖u‖ ^ 2`. -/
theorem lipschitz_adjoint_fderiv_Phi_fderiv2_gradient
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (sb : SmoothnessBounds f Φ XStar ζ) (u : E)
    {x y : E} (hx : x ∈ Metric.thickening ζ XStar) (hy : y ∈ Metric.thickening ζ XStar) :
    ‖(fderiv ℝ Φ x).adjoint (fderiv ℝ (fderiv ℝ (gradient f)) x u u) -
        (fderiv ℝ Φ y).adjoint (fderiv ℝ (fderiv ℝ (gradient f)) y u u)‖ ≤
      (sb.bound_d2Phi * sb.bound_d3f + sb.bound_dPhi * sb.bound_d4f) * ‖u‖ ^ 2 * ‖x - y‖ := by
  have hMu : ‖fderiv ℝ (fderiv ℝ (gradient f)) x u u‖ ≤ sb.bound_d3f * ‖u‖ ^ 2 := by
    calc
      ‖fderiv ℝ (fderiv ℝ (gradient f)) x u u‖ ≤
          ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ * ‖u‖ * ‖u‖ :=
        (fderiv ℝ (fderiv ℝ (gradient f)) x).le_opNorm₂ u u
      _ ≤ sb.bound_d3f * ‖u‖ * ‖u‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (sb.norm_fderiv2_gradient_le x hx) (norm_nonneg u))
          (norm_nonneg u)
      _ = sb.bound_d3f * ‖u‖ ^ 2 := by ring
  have hLu : ‖fderiv ℝ (fderiv ℝ (gradient f)) x u u -
      fderiv ℝ (fderiv ℝ (gradient f)) y u u‖ ≤ (sb.bound_d4f * ‖u‖ ^ 2) * ‖x - y‖ := by
    let D := fderiv ℝ (fderiv ℝ (gradient f)) x - fderiv ℝ (fderiv ℝ (gradient f)) y
    calc
      ‖fderiv ℝ (fderiv ℝ (gradient f)) x u u - fderiv ℝ (fderiv ℝ (gradient f)) y u u‖ =
          ‖D u u‖ := rfl
      _ ≤ ‖D‖ * ‖u‖ * ‖u‖ := D.le_opNorm₂ u u
      _ ≤ (sb.bound_d4f * ‖x - y‖) * ‖u‖ * ‖u‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (sb.lipschitz_fderiv2_gradient x hx y hy) (norm_nonneg u))
          (norm_nonneg u)
      _ = (sb.bound_d4f * ‖u‖ ^ 2) * ‖x - y‖ := by ring
  calc
    ‖(fderiv ℝ Φ x).adjoint (fderiv ℝ (fderiv ℝ (gradient f)) x u u) -
        (fderiv ℝ Φ y).adjoint (fderiv ℝ (fderiv ℝ (gradient f)) y u u)‖ ≤
        (sb.bound_d2Phi * (sb.bound_d3f * ‖u‖ ^ 2) +
          sb.bound_dPhi * (sb.bound_d4f * ‖u‖ ^ 2)) * ‖x - y‖ :=
      norm_adjoint_apply_sub_le
        (sb.lipschitz_fderiv_Phi x hx y hy)
        (sb.norm_fderiv_Phi_le y hy)
        hMu hLu
        (mul_nonneg sb.bound_d2Phi_pos.le (norm_nonneg (x - y)))
        sb.bound_dPhi_pos.le
    _ = (sb.bound_d2Phi * sb.bound_d3f + sb.bound_dPhi * sb.bound_d4f) * ‖u‖ ^ 2 * ‖x - y‖ := by
      ring

/-- At any local minimum `xStar ∈ XStar`, the Fréchet derivative `fderiv ℝ Φ xStar` coincides with
the orthogonal projection onto `ker (TauCeti.hessianOperator f xStar)` and is therefore
self-adjoint. -/
theorem isSelfAdjoint_fderiv_Phi_of_mem_xStar
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {xStar : E} (hxStar : xStar ∈ XStar) :
    IsSelfAdjoint (fderiv ℝ Φ xStar) := by
  let U := Metric.thickening ζ XStar
  have hx_mem : xStar ∈ U := Metric.self_subset_thickening hnb.zeta_pos XStar hxStar
  have hU_nhds : U ∈ 𝓝 xStar := Metric.isOpen_thickening.mem_nhds hx_mem
  have hc4_f : ContDiffAt ℝ 4 f xStar := hnb.contDiffOn_f.contDiffAt hU_nhds
  have hc2_Phi : ContDiffAt ℝ 2 Φ xStar := hnb.contDiffOn_Phi.contDiffAt hU_nhds
  have hd_Phi : DifferentiableAt ℝ Φ xStar := hc2_Phi.differentiableAt (by decide)
  have hfix : Φ xStar = xStar := hnb.Phi_eq_self_of_mem xStar hxStar
  let P : E →L[ℝ] E := fderiv ℝ Φ xStar
  let H : E →L[ℝ] E := TauCeti.hessianOperator f xStar
  have hP_idem : ∀ v : E, P (P v) = P v := by
    have hev : (Φ ∘ Φ) =ᶠ[𝓝 xStar] Φ := by
      filter_upwards [hU_nhds] with z hz
      exact hnb.Phi_idem z hz
    have hcomp : HasFDerivAt (Φ ∘ Φ) (P.comp P) xStar := by
      have h1 : HasFDerivAt Φ P (Φ xStar) := hfix.symm ▸ hd_Phi.hasFDerivAt
      exact h1.comp xStar hd_Phi.hasFDerivAt
    have heq : P.comp P = P := hcomp.unique (hd_Phi.hasFDerivAt.congr_of_eventuallyEq hev)
    exact fun v ↦ DFunLike.congr_fun heq v
  have hPH : ∀ v : E, P (H v) = 0 := by
    have hd_dPhi : DifferentiableAt ℝ (fderiv ℝ Φ) xStar :=
      (hc2_Phi.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd_grad : HasFDerivAt (gradient f) H xStar :=
      (hc4_f.of_le (by decide)).hasFDerivAt_gradient
    have hev0 : (fun z ↦ fderiv ℝ Φ z (gradient f z)) =ᶠ[𝓝 xStar] 0 := by
      filter_upwards [hU_nhds] with z hz
      exact fderiv_Phi_apply_gradient_eq_zero hnb hz
    have hf0 : fderiv ℝ (fun z ↦ fderiv ℝ Φ z (gradient f z)) xStar = 0 := by
      rw [hev0.fderiv_eq]
      simp
    intro v
    have happ := DFunLike.congr_fun hf0 v
    rw [fderiv_clm_apply hd_dPhi hd_grad.differentiableAt, add_apply,
      ContinuousLinearMap.comp_apply, hd_grad.fderiv,
      hnb.gradient_eq_zero_of_mem xStar hxStar, map_zero, zero_apply,
      add_zero] at happ
    exact happ
  have hHP : ∀ v : E, H (P v) = 0 := by
    have hev0 : (gradient f ∘ Φ) =ᶠ[𝓝 xStar] fun _ ↦ 0 := by
      filter_upwards [hU_nhds] with z hz
      exact hnb.gradient_eq_zero_of_mem (Φ z) (hnb.Phi_mem_xStar z hz)
    have hd_grad : HasFDerivAt (gradient f) H (Φ xStar) :=
      hfix.symm ▸ (hc4_f.of_le (by decide)).hasFDerivAt_gradient
    have hcomp : HasFDerivAt (gradient f ∘ Φ) (H.comp P) xStar :=
      hd_grad.comp xStar hd_Phi.hasFDerivAt
    have heq : H.comp P = 0 :=
      hcomp.unique ((hasFDerivAt_const (0 : E) xStar).congr_of_eventuallyEq hev0)
    exact fun v ↦ DFunLike.congr_fun heq v
  have hker_disj : ∀ v : E, P v = 0 → H v = 0 → v = 0 := by
    intro v hPv hHv
    let c : ℝ → E := fun t ↦ xStar + t • v
    have hc_deriv : ∀ t : ℝ, HasDerivAt c v t := fun t ↦ by
      simpa [c] using ((hasDerivAt_id t).smul_const v).const_add xStar
    have hc0 : c 0 = xStar := by simp [c]
    have hd_Phi_c : HasDerivAt (fun t ↦ Φ (c t)) (P v) 0 := by
      have h1 : HasFDerivAt Φ P (c 0) := hc0.symm ▸ hd_Phi.hasFDerivAt
      exact h1.comp_hasDerivAt 0 (hc_deriv 0)
    have hd1 : HasDerivAt (fun t ↦ c t - Φ (c t)) (v - P v) 0 :=
      (hc_deriv 0).sub hd_Phi_c
    have hd2 : HasDerivAt (fun t ↦ gradient f (c t)) (H v) 0 := by
      have h1 : HasFDerivAt (gradient f) H (c 0) :=
        hc0.symm ▸ (hc4_f.of_le (by decide)).hasFDerivAt_gradient
      exact h1.comp_hasDerivAt 0 (hc_deriv 0)
    rw [hPv, sub_zero] at hd1
    rw [hHv] at hd2
    have h0_1 : c 0 - Φ (c 0) = 0 := by simp [hc0, hfix]
    have h0_2 : gradient f (c 0) = 0 := by simp [hc0, hnb.gradient_eq_zero_of_mem xStar hxStar]
    have hsl1 : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (c t - Φ (c t))‖) (𝓝[≠] 0) (𝓝 ‖v‖) := by
      simpa [h0_1] using hd1.tendsto_slope_zero.norm
    have hsl2 : Tendsto (fun t : ℝ ↦ (1 / α) * ‖t⁻¹ • gradient f (c t)‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa [h0_2, norm_zero, mul_zero] using hd2.tendsto_slope_zero.norm.const_mul (1 / α)
    have hc_cont : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
    have hc_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, c t ∈ U :=
      nhdsWithin_le_nhds (hc_cont.continuousAt.preimage_mem_nhds (hc0.symm ▸ hU_nhds))
    have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ‖t⁻¹ • (c t - Φ (c t))‖ ≤ (1 / α) * ‖t⁻¹ • gradient f (c t)‖ := by
      filter_upwards [self_mem_nhdsWithin, hc_mem] with t ht hct
      have ht_pos : 0 < t := ht
      have hb3 := (local_pl_and_lipschitz_bounds hnb sb hct).2.2.1
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
      calc
        t⁻¹ * ‖c t - Φ (c t)‖ ≤ t⁻¹ * ((1 / α) * ‖gradient f (c t)‖) :=
          mul_le_mul_of_nonneg_left hb3 (inv_nonneg.mpr ht_pos.le)
        _ = (1 / α) * (t⁻¹ * ‖gradient f (c t)‖) := by ring
    have hsub_nhds : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
    have hv_le : ‖v‖ ≤ 0 :=
      le_of_tendsto_of_tendsto (hsl1.mono_left hsub_nhds) (hsl2.mono_left hsub_nhds) hle_ev
    exact norm_le_zero_iff.mp hv_le
  let K : Submodule ℝ E := LinearMap.ker H.toLinearMap
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  have : K.HasOrthogonalProjection := .ofCompleteSpace K
  have hH_sa : IsSelfAdjoint H := (hc4_f.of_le (by decide)).isSelfAdjoint_hessianOperator
  have hP_on_K : ∀ u ∈ K, P u = u := by
    intro u hu
    have hHu : H u = 0 := hu
    have h0 : u - P u = 0 :=
      hker_disj (u - P u) (by rw [map_sub, hP_idem, sub_self])
        (by rw [map_sub, hHu, hHP, sub_self])
    exact (sub_eq_zero.mp h0).symm
  have hKperp_le_range : Kᗮ ≤ LinearMap.range H.toLinearMap := by
    let R : Submodule ℝ E := LinearMap.range H.toLinearMap
    have : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
    have : R.HasOrthogonalProjection := .ofCompleteSpace R
    have hRperp_le_K : Rᗮ ≤ K := by
      intro z hz
      rw [LinearMap.mem_ker]
      apply ext_inner_left ℝ
      intro y
      have horth : ⟪H y, z⟫ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self H.toLinearMap y) hz
      have hsa_eq : ⟪H y, z⟫ = ⟪y, H z⟫ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hH_sa.adjoint_eq]
      rw [ContinuousLinearMap.coe_coe, inner_zero_right, ← hsa_eq, horth]
    calc
      Kᗮ ≤ Rᗮᗮ := Submodule.orthogonal_le hRperp_le_K
      _ = R := Submodule.orthogonal_orthogonal R
  have hP_on_Kperp : ∀ w ∈ Kᗮ, P w = 0 := by
    intro w hw
    rcases hKperp_le_range hw with ⟨y, hy⟩
    have hy' : H y = w := hy
    rw [← hy', hPH y]
  have hP_eq_proj : P = K.starProjection := by
    ext x
    have hxK : K.starProjection x ∈ K := K.starProjection_apply_mem x
    have hxKperp : x - K.starProjection x ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
    have hsplit : x = K.starProjection x + (x - K.starProjection x) := (add_sub_cancel _ _).symm
    conv_lhs => rw [hsplit]
    rw [map_add, hP_on_K _ hxK, hP_on_Kperp _ hxKperp, add_zero]
  change IsSelfAdjoint P
  rw [hP_eq_proj]
  exact isSelfAdjoint_starProjection K

/-- At any local minimum `xStar ∈ XStar`, `∇(tr̄ ∘ Φ)(xStar) = DΦ(xStar)(∇ tr̄(xStar))` by the chain
rule and self-adjointness of `DΦ(xStar)`. -/
theorem gradient_normalizedHessianTrace_comp_eq_fderiv_of_mem_xStar
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    (sb : SmoothnessBounds f Φ XStar ζ)
    {xStar : E} (hxStar : xStar ∈ XStar) :
    gradient (normalizedHessianTrace f ∘ Φ) xStar =
      fderiv ℝ Φ xStar (gradient (normalizedHessianTrace f) xStar) := by
  have hx_mem : xStar ∈ Metric.thickening ζ XStar :=
    Metric.self_subset_thickening hnb.zeta_pos XStar hxStar
  have hU_nhds : Metric.thickening ζ XStar ∈ 𝓝 xStar :=
    Metric.isOpen_thickening.mem_nhds hx_mem
  have hfix : Φ xStar = xStar := hnb.Phi_eq_self_of_mem xStar hxStar
  have htr : DifferentiableAt ℝ (normalizedHessianTrace f) (Φ xStar) := by
    rw [hfix]
    exact differentiableAt_normalizedHessianTrace
      (contDiffAt_three_of_mem_thickening hnb.contDiffOn_f hx_mem)
  have hΦ : DifferentiableAt ℝ Φ xStar :=
    (hnb.contDiffOn_Phi.contDiffAt hU_nhds).differentiableAt (by decide)
  rw [gradient_normalizedHessianTrace_comp_eq_adjoint htr hΦ, hfix,
    (isSelfAdjoint_fderiv_Phi_of_mem_xStar hnb sb hxStar).adjoint_eq]

/-- At every point `xStar ∈ XStar`, `normalizedHessianTrace f xStar` is nonnegative because `xStar`
is a local minimum of `f`, so every directional second derivative `⟪v, ∇²f(xStar) v⟫` is
nonnegative. -/
theorem normalizedHessianTrace_nonneg_of_mem_xStar
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α)
    {xStar : E} (hxStar : xStar ∈ XStar) :
    0 ≤ normalizedHessianTrace f xStar := by
  let U := Metric.thickening ζ XStar
  have hx_mem : xStar ∈ U := Metric.self_subset_thickening hnb.zeta_pos XStar hxStar
  have hU_nhds : U ∈ 𝓝 xStar := Metric.isOpen_thickening.mem_nhds hx_mem
  have hc4_0 : ContDiffAt ℝ 4 f xStar := hnb.contDiffOn_f.contDiffAt hU_nhds
  have hloc_min : IsLocalMin f xStar := isLocalMin_of_mem_xStar hnb hxStar
  have hquad_nn : ∀ v : E, 0 ≤ ⟪v, TauCeti.hessianOperator f xStar v⟫ := by
    intro v
    by_contra hlt_not
    have hneg : ⟪v, TauCeti.hessianOperator f xStar v⟫ < 0 := lt_of_not_ge hlt_not
    let c : ℝ → E := fun t ↦ xStar + t • v
    let g : ℝ → ℝ := fun t ↦ f (c t)
    let d1 : ℝ → ℝ := fun t ↦ ⟪v, gradient f (c t)⟫
    have hc_cont : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
    have hc0 : c 0 = xStar := by simp [c]
    have hc_deriv : ∀ t : ℝ, HasDerivAt c v t := fun t ↦ by
      simpa [c] using ((hasDerivAt_id t).smul_const v).const_add xStar
    have hg_deriv : ∀ {t : ℝ}, c t ∈ U → HasDerivAt g (d1 t) t := by
      intro t hct
      have hc4_t : ContDiffAt ℝ 4 f (c t) :=
        hnb.contDiffOn_f.contDiffAt (Metric.isOpen_thickening.mem_nhds hct)
      have hf_d : HasFDerivAt f (fderiv ℝ f (c t)) (c t) :=
        (hc4_t.differentiableAt (by decide)).hasFDerivAt
      refine (hf_d.comp_hasDerivAt t (hc_deriv t)).congr_deriv ?_
      rw [← inner_gradient_left, real_inner_comm]
    have hgrad_c0 : HasDerivAt (fun t ↦ gradient f (c t))
        (TauCeti.hessianOperator f xStar v) 0 := by
      have h1 : HasFDerivAt (gradient f) (TauCeti.hessianOperator f xStar) (c 0) :=
        hc0.symm ▸ (hc4_0.of_le (by decide)).hasFDerivAt_gradient
      exact h1.comp_hasDerivAt 0 (hc_deriv 0)
    have hd1_0 : HasDerivAt d1 ⟪v, TauCeti.hessianOperator f xStar v⟫ 0 := by
      change HasDerivAt (fun t ↦ (InnerProductSpace.toDual ℝ E v) (gradient f (c t)))
        ((InnerProductSpace.toDual ℝ E v) (TauCeti.hessianOperator f xStar v)) 0
      exact (InnerProductSpace.toDual ℝ E v).hasFDerivAt.comp_hasDerivAt 0 hgrad_c0
    have hd1_zero : d1 0 = 0 := by
      dsimp only [d1]
      rw [hc0, hnb.gradient_eq_zero_of_mem xStar hxStar, inner_zero_right]
    have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * d1 t) (𝓝[>] 0)
        (𝓝 ⟪v, TauCeti.hessianOperator f xStar v⟫) := by
      have hsub : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
      simpa [hd1_zero, smul_eq_mul] using hd1_0.tendsto_slope_zero.mono_left hsub
    have hev_neg : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * d1 t < 0 :=
      hsl.eventually (Iio_mem_nhds hneg)
    have hf_ev : ∀ᶠ y : E in 𝓝 (c 0), f (c 0) ≤ f y := hc0.symm ▸ hloc_min
    have hev_mem_min : ∀ᶠ t : ℝ in 𝓝 0, c t ∈ U ∧ g 0 ≤ g t :=
      Filter.Eventually.and (hc_cont.continuousAt.eventually_mem (hc0.symm ▸ hU_nhds))
        (hc_cont.continuousAt.eventually hf_ev)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff_ball.mp hev_mem_min
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.mp hev_neg
    let δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    let t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ_pos
    have hsub_ball₁ : ∀ s ∈ Icc 0 t, s ∈ Metric.ball (0 : ℝ) δ₁ := by
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      have ht_lt : t < δ₁ := by dsimp only [t, δ]; linarith [min_le_left δ₁ δ₂, hδ_pos]
      linarith [hs.2]
    have hcont_g : ContinuousOn g (Icc 0 t) :=
      fun s hs ↦ (hg_deriv (hδ₁ s (hsub_ball₁ s hs)).1).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope g d1 ht_pos hcont_g
      (fun s hs ↦ hg_deriv (hδ₁ s (hsub_ball₁ s ⟨hs.1.le, hs.2.le⟩)).1)
    have ht_min : g 0 ≤ g t := (hδ₁ t (hsub_ball₁ t ⟨ht_pos.le, le_rfl⟩)).2
    have hd1_ξ_nn : 0 ≤ d1 ξ := by
      rw [hξ_eq, sub_zero]
      exact div_nonneg (sub_nonneg.mpr ht_min) ht_pos.le
    have hξ_mem₂ : ξ ∈ Metric.ball (0 : ℝ) δ₂ ∩ Ioi 0 := by
      refine ⟨?_, hξ.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hξ.1]
      have ht_lt₂ : t < δ₂ := by dsimp only [t, δ]; linarith [min_le_right δ₁ δ₂, hδ_pos]
      linarith [hξ.2]
    have hξ_neg : ξ⁻¹ * d1 ξ < 0 := hδ₂ hξ_mem₂
    have : 0 ≤ ξ⁻¹ * d1 ξ := mul_nonneg (inv_nonneg.mpr hξ.1.le) hd1_ξ_nn
    linarith
  let b := stdOrthonormalBasis ℝ E
  rw [normalizedHessianTrace_eq_sum_orthonormalBasis b f xStar]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ hquad_nn (b i)) (Nat.cast_nonneg _)

/-- Within `Metric.thickening ζ XStar`, `|normalizedHessianTrace f x| ≤ sb.beta`. -/
theorem abs_normalizedHessianTrace_le_beta_of_mem
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (hf : ContDiffOn ℝ 4 f (Metric.thickening ζ XStar))
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x : E} (hx : x ∈ Metric.thickening ζ XStar) :
    |normalizedHessianTrace f x| ≤ sb.beta := by
  let U := Metric.thickening ζ XStar
  have hU_nhds : U ∈ 𝓝 x := Metric.isOpen_thickening.mem_nhds hx
  have hc4 : ContDiffAt ℝ 4 f x := hf.contDiffAt hU_nhds
  have hH_bound : ∀ v : E, ‖TauCeti.hessianOperator f x v‖ ≤ sb.beta * ‖v‖ := by
    intro v
    let c : ℝ → E := fun t ↦ x + t • v
    have hc_cont : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
    have hc0 : c 0 = x := by simp [c]
    have hc_deriv : HasDerivAt c v 0 := by
      simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hgrad_c0 : HasDerivAt (fun t ↦ gradient f (c t))
        (TauCeti.hessianOperator f x v) 0 := by
      have h1 : HasFDerivAt (gradient f) (TauCeti.hessianOperator f x) (c 0) :=
        hc0.symm ▸ (hc4.of_le (by decide)).hasFDerivAt_gradient
      exact h1.comp_hasDerivAt 0 hc_deriv
    have hsub : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
    have hsl : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (gradient f (c t) - gradient f x)‖) (𝓝[>] 0)
        (𝓝 ‖TauCeti.hessianOperator f x v‖) := by
      simpa [hc0] using (hgrad_c0.tendsto_slope_zero.mono_left hsub).norm
    have hc_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, c t ∈ U :=
      nhdsWithin_le_nhds (hc_cont.continuousAt.preimage_mem_nhds (hc0.symm ▸ hU_nhds))
    refine le_of_tendsto hsl ?_
    filter_upwards [self_mem_nhdsWithin, hc_mem] with t ht hct
    have ht_pos : 0 < t := ht
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    calc
      t⁻¹ * ‖gradient f (c t) - gradient f x‖
          ≤ t⁻¹ * (sb.beta * ‖c t - x‖) :=
        mul_le_mul_of_nonneg_left (sb.lipschitz_gradient (c t) hct x hx)
          (inv_nonneg.mpr ht_pos.le)
      _ = t⁻¹ * (sb.beta * (t * ‖v‖)) := by
        simp [c, norm_smul, Real.norm_of_nonneg ht_pos.le]
      _ = sb.beta * ‖v‖ := by field_simp [ht_pos.ne']
  let b := stdOrthonormalBasis ℝ E
  rw [normalizedHessianTrace_eq_sum_orthonormalBasis b f x]
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hd | hd
  · simp [hd, sb.beta_pos.le]
  · have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hd
    rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
    calc
      |∑ i, ⟪b i, TauCeti.hessianOperator f x (b i)⟫|
          ≤ ∑ i, |⟪b i, TauCeti.hessianOperator f x (b i)⟫| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (Module.finrank ℝ E), sb.beta := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc
          |⟪b i, TauCeti.hessianOperator f x (b i)⟫|
              ≤ ‖b i‖ * ‖TauCeti.hessianOperator f x (b i)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖b i‖ * (sb.beta * ‖b i‖) :=
            mul_le_mul_of_nonneg_left (hH_bound (b i)) (norm_nonneg _)
          _ = sb.beta := by simp [b.orthonormal.norm_eq_one i]
      _ = sb.beta * (Module.finrank ℝ E : ℝ) := by simp [mul_comm]

/-- Within `Metric.thickening ζ XStar`, `normalizedHessianTrace f x ≤ sb.beta`. -/
theorem normalizedHessianTrace_le_beta_of_mem
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (hf : ContDiffOn ℝ 4 f (Metric.thickening ζ XStar))
    (sb : SmoothnessBounds f Φ XStar ζ)
    {x : E} (hx : x ∈ Metric.thickening ζ XStar) :
    normalizedHessianTrace f x ≤ sb.beta :=
  (le_abs_self _).trans (abs_normalizedHessianTrace_le_beta_of_mem hf sb hx)

end FlatnessLipschitz

end Papers.arxiv_2305_15659
