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

public import Papers.arxiv_2303_15459.VariationalFunctionals
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Component Splitting and Gauss–Green Integration by Parts

Component splitting and integration-by-parts identities for Section 2.1 (`sec:LSS_approach`) and
Section 2.4 (`sec:crossing_grid_lines`) of `arXiv:2303.15459`, re-exporting
`Papers.arxiv_2303_15459.VariationalFunctionals`:

1. **Least-squares functionals** (`VariationalFunctionals`): `functionalJI`, `functionalJB`,
   `weightedFunctionalJ`, `functionalJ`, and `reconFunctional`.
2. **Component splitting & Gauss–Green integration by parts**: `matCol`, Frobenius-norm splitting
   for symmetric `P`, `integral_mul_fderivDivergence_add_inner_gradient`, and
   `integral_mul_laplacian_add_inner_gradient`.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

open MeasureTheory Set Metric
open scoped Gradient InnerProductSpace Laplacian Matrix Matrix.Norms.Frobenius

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ

/-! ### Component splitting and Gauss–Green integration by parts -/

section ComponentSplittingAndIBP

/-- Column vector `k` of a `2 × 2` real matrix `P` as a vector in `EuclideanSpace ℝ (Fin 2)`. -/
def matCol (P : M2) (k : Fin 2) : E2 :=
  WithLp.toLp 2 (fun j ↦ P j k)

/-- Function-level unfolding equality for `matCol`. -/
theorem matCol_def :
    matCol = fun (P : M2) (k : Fin 2) ↦ WithLp.toLp 2 (fun j ↦ P j k) := by
  funext P k
  rw [matCol]

/-- Coordinatewise evaluation of `matCol`. -/
@[simp, grind =]
theorem matCol_apply (P : M2) (k j : Fin 2) : matCol P k j = P j k := by
  rw [matCol]

private lemma gradient_apply_eq_fderiv {n : ℕ} (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradient v x i = fderiv ℝ v x (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]

private lemma fderivDivergence_gradient_eq_laplacian {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (gradient v) x = Δ v x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [fderivDivergence_apply,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoord : (fun y ↦ gradient v y j) =
      fun y ↦ fderiv ℝ v y (EuclideanSpace.basisFun (Fin n) ℝ j) := by
    funext y
    rw [EuclideanSpace.basisFun_apply, gradient_apply_eq_fderiv]
  rw [hcoord, EuclideanSpace.basisFun_apply]

private lemma fderivDivergence_smul_eq {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiff ℝ 1 φ) (hF : ContDiff ℝ 1 F) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ φ y • F y) x =
      ⟪gradient φ x, F x⟫_ℝ + φ x * fderivDivergence F x := by
  have hφd : DifferentiableAt ℝ φ x := hφ.differentiable one_ne_zero x
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun y ↦ (φ y • F y) j) x (EuclideanSpace.single j 1) =
        fderiv ℝ φ x (EuclideanSpace.single j 1) * F x j +
          φ x * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) := by
    intro j
    let qj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
      (qj.contDiff.comp hF).differentiable one_ne_zero x
    have hfun : (fun y ↦ (φ y • F y) j) =
        fun y ↦ ContinuousLinearMap.mul ℝ ℝ (φ y) (F y j) := rfl
    rw [hfun, (ContinuousLinearMap.mul ℝ ℝ).fderiv_of_bilinear hφd hFj]
    simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.mul_apply']
    ring
  rw [fderivDivergence_apply, fderivDivergence_apply]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_trivial]
  change fderiv ℝ φ x (EuclideanSpace.single j 1) * F x j = F x j * gradient φ x j
  rw [gradient_apply_eq_fderiv, mul_comm]

private lemma continuous_fderivDivergence_of_contDiff {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hV : ContDiff ℝ 1 V) :
    Continuous (fderivDivergence V) := by
  rw [fderivDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hV).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- When `P` is symmetric (`Pᵀ = P`), the squared Frobenius norm of `Dm(x) - P` splits into the
sum over components `k : Fin 2` of `‖∇ mₖ(x) - matCol P k‖²`. -/
theorem frobenius_norm_sq_jacobianMatrix2_sub_eq_sum (m : E2 → E2) (x : E2) {P : M2}
    (hP : P.IsSymm) :
    ‖jacobianMatrix2 m x - P‖ ^ 2 =
      ∑ k : Fin 2, ‖gradient (fun y ↦ m y k) x - matCol P k‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsymm : P k j = P j k := hP.apply j k
  simp only [Matrix.sub_apply, jacobianMatrix2_apply, PiLp.sub_apply, matCol_apply,
    gradient_apply_eq_fderiv, Real.norm_eq_abs, sq_abs, hsymm]

/-- Unconditionally, `‖Dm(x)‖_F² = ∑ k : Fin 2, ‖∇ mₖ(x)‖²`. -/
theorem frobenius_norm_sq_jacobianMatrix2_eq_sum (m : E2 → E2) (x : E2) :
    ‖jacobianMatrix2 m x‖ ^ 2 = ∑ k : Fin 2, ‖gradient (fun y ↦ m y k) x‖ ^ 2 := by
  have h := frobenius_norm_sq_jacobianMatrix2_sub_eq_sum m x (P := 0) Matrix.isSymm_zero
  have hz : ∀ k : Fin 2, matCol (0 : M2) k = 0 := fun _ ↦ rfl
  simpa only [sub_zero, hz] using h

/-- **Gauss–Green integration by parts (combined integral)**: for any `ContDiff ℝ 1` scalar
`f` and vector field `V` on an `IsGaussGreenBoundaryDomain Ω D`,
`∫_Ω (f * div V + ⟨∇ f, V⟩) dx = ∫_{∂Ω} f ⟨V, n̂⟩ ds`. -/
theorem integral_mul_fderivDivergence_add_inner_gradient
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hgg : IsGaussGreenBoundaryDomain Ω D)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (hV : ContDiff ℝ 1 V) :
    ∫ x in Ω, (f x * fderivDivergence V x + ⟪gradient f x, V x⟫_ℝ) =
      ∫ y in frontier Ω, f y * ⟪V y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure := by
  obtain ⟨-, -, -, -, -, -, -, hdiv⟩ := isGaussGreenBoundaryDomain_iff.mp hgg
  obtain ⟨-, -, hgreen⟩ := hdiv (fun y ↦ f y • V y) (hf.smul hV)
  have hlhs : (fun x ↦ f x * fderivDivergence V x + ⟪gradient f x, V x⟫_ℝ) =
      fderivDivergence (fun y ↦ f y • V y) := by
    ext x
    rw [fderivDivergence_smul_eq hf hV x]
    ring
  have hrhs : (fun y ↦ f y * ⟪V y, D.outwardNormal y⟫_ℝ) =
      fun y ↦ ⟪f y • V y, D.outwardNormal y⟫_ℝ := by
    ext y
    rw [real_inner_smul_left]
  rw [hlhs, hrhs]
  exact hgreen

/-- **Gauss–Green integration by parts (split integrals)** on a bounded
`IsGaussGreenBoundaryDomain Ω D`:
`(∫_Ω f * div V) + (∫_Ω ⟨∇ f, V⟩) = ∫_{∂Ω} f ⟨V, n̂⟩ ds`. -/
theorem integral_mul_fderivDivergence_add_integral_inner_gradient
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hbdd : Bornology.IsBounded Ω) (hgg : IsGaussGreenBoundaryDomain Ω D)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (hV : ContDiff ℝ 1 V) :
    (∫ x in Ω, f x * fderivDivergence V x) + ∫ x in Ω, ⟪gradient f x, V x⟫_ℝ =
      ∫ y in frontier Ω, f y * ⟪V y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure := by
  have hcl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hi1 : IntegrableOn (fun x ↦ f x * fderivDivergence V x) Ω volume :=
    ((hf.continuous.mul
      (continuous_fderivDivergence_of_contDiff hV)).continuousOn.integrableOn_compact
      hcl).mono_set subset_closure
  have hi2 : IntegrableOn (fun x ↦ ⟪gradient f x, V x⟫_ℝ) Ω volume :=
    (((hf.continuous_gradient one_ne_zero).inner (𝕜 := ℝ)
      hV.continuous).continuousOn.integrableOn_compact hcl).mono_set subset_closure
  rw [← integral_add hi1 hi2]
  exact integral_mul_fderivDivergence_add_inner_gradient hgg hf hV

/-- **Green's first identity (combined integral)**: for `f ∈ C¹` and `u ∈ C²` on an
`IsGaussGreenBoundaryDomain Ω D`,
`∫_Ω (f * Δ u + ⟨∇ f, ∇ u⟩) dx = ∫_{∂Ω} f ⟨∇ u, n̂⟩ ds`. -/
theorem integral_mul_laplacian_add_inner_gradient
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hgg : IsGaussGreenBoundaryDomain Ω D)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 2 u) :
    ∫ x in Ω, (f x * Δ u x + ⟪gradient f x, gradient u x⟫_ℝ) =
      ∫ y in frontier Ω, f y * ⟪gradient u y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure := by
  have h := integral_mul_fderivDivergence_add_inner_gradient hgg hf
    (hu.gradient_right (m := 1) le_rfl)
  simp_rw [fderivDivergence_gradient_eq_laplacian hu] at h
  exact h

/-- **Green's first identity (split integrals)** on a bounded `IsGaussGreenBoundaryDomain Ω D`:
`(∫_Ω f * Δ u) + (∫_Ω ⟨∇ f, ∇ u⟩) = ∫_{∂Ω} f ⟨∇ u, n̂⟩ ds`. -/
theorem integral_mul_laplacian_add_integral_inner_gradient
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hbdd : Bornology.IsBounded Ω) (hgg : IsGaussGreenBoundaryDomain Ω D)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 2 u) :
    (∫ x in Ω, f x * Δ u x) + ∫ x in Ω, ⟪gradient f x, gradient u x⟫_ℝ =
      ∫ y in frontier Ω, f y * ⟪gradient u y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure := by
  have h := integral_mul_fderivDivergence_add_integral_inner_gradient hbdd hgg hf
    (hu.gradient_right (m := 1) le_rfl)
  simp_rw [fderivDivergence_gradient_eq_laplacian hu] at h
  exact h

end ComponentSplittingAndIBP

end Papers.arxiv_2303_15459

end
