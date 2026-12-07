module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Marino, Doriano Brogioli,
   "Covariant Lyapunov vectors as global solutions of a partial differential equation on the
   phase space", arXiv:2301.12543v3, https://arxiv.org/abs/2301.12543, DOI:
   https://doi.org/10.1088/1751-8121/ae1f6d. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.Flow.Complete

import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.IntegralCurve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Riemannian Metric Lie-Derivative Calculus and Hilbert–Schmidt Bounds

This module develops the Riemannian metric Lie-derivative calculus, the basis-independent
Hilbert–Schmidt norm of continuous bilinear forms on finite-dimensional real inner product spaces,
its quadratic and Rayleigh-quotient bounds, global continuity of the metric Lie-derivative norm on
smooth Riemannian manifolds, and the flat Euclidean coordinate specializations for Section 6 of
Massimo Marino and Doriano Brogioli, `arXiv:2301.12543v3`
(`lyapunov.tex`).

## Main declarations

* `Papers.arxiv_2301_12543.hilbertSchmidtNorm`: basis-independent Hilbert–Schmidt norm of a
  continuous bilinear form `B : V →L[ℝ] V →L[ℝ] ℝ` on a finite-dimensional real inner product
  space `V`.
* `Papers.arxiv_2301_12543.hilbertSchmidtNorm_eq_sqrt_sum`,
  `Papers.arxiv_2301_12543.hilbertSchmidtNorm_sq_eq_sum`: Parseval expansion of
  `hilbertSchmidtNorm` in any finite orthonormal basis of `V`.
* `Papers.arxiv_2301_12543.continuous_hilbertSchmidtNorm`: continuity of `hilbertSchmidtNorm`.
* `Papers.arxiv_2301_12543.abs_apply_le_hilbertSchmidtNorm`,
  `Papers.arxiv_2301_12543.abs_apply_self_le_hilbertSchmidtNorm`: bilinear and quadratic bounds
  controlled by `hilbertSchmidtNorm`.
* `Papers.arxiv_2301_12543.metricLieDeriv`: Lie derivative `𝓛_F g` of the Riemannian metric
  tensor along a vector field `F` on `X`, packaged fibrewise as a continuous symmetric bilinear
  form on `TangentSpace I x`.
* `Papers.arxiv_2301_12543.metricLieDeriv_eq_leviCivita`,
  `Papers.arxiv_2301_12543.metricLieDeriv_symm`,
  `Papers.arxiv_2301_12543.metricLieDeriv_eq_mvfderiv_inner_sub`: Levi-Civita symmetrization and
  Lie-bracket identities for `metricLieDeriv`.
* `Papers.arxiv_2301_12543.hasDerivAt_inner_mfderiv_flowOf`,
  `Papers.arxiv_2301_12543.hasDerivAt_inner_mfderiv_flowOf_zero`,
  `Papers.arxiv_2301_12543.hasDerivAt_inner_mfderiv_flowOf_of_isComplete`,
  `Papers.arxiv_2301_12543.hasDerivAt_norm_sq_mfderiv_flowOf_of_isComplete`: time derivatives of
  inner products and squared norms of tangent vectors transported by
  `mfderiv I I (TauCeti.flowOf F s) x`.
* `Papers.arxiv_2301_12543.continuous_hilbertSchmidtNorm_metricLieDeriv`: global continuity of
  `x ↦ hilbertSchmidtNorm (metricLieDeriv I F x)` for smooth `F`.
* `Papers.arxiv_2301_12543.abs_metricLieDeriv_div_two_mul_norm_sq_le_of_ne_zero`,
  `Papers.arxiv_2301_12543.abs_metricLieDeriv_div_two_mul_norm_sq_le`,
  `Papers.arxiv_2301_12543.abs_half_metricLieDeriv_self_le`: pointwise Rayleigh-quotient and
  unit-vector bounds.
* `Papers.arxiv_2301_12543.norm_euclideanSpace_eq_sqrt_sum`,
  `Papers.arxiv_2301_12543.hilbertSchmidtNorm_euclideanSpace_eq_sqrt_sum`,
  `Papers.arxiv_2301_12543.metricLieDeriv_euclideanSpace_apply`,
  `Papers.arxiv_2301_12543.half_metricLieDeriv_euclideanSpace_self`,
  `Papers.arxiv_2301_12543.half_hilbertSchmidtNorm_metricLieDeriv_euclideanSpace`: Euclidean
  coordinate formulas on `EuclideanSpace ℝ (Fin n)`.

## Source correspondence

* Section 6 (metric-norm equation, lines 1150–1170 of `arXiv:2301.12543v3`):
  `metricLieDeriv`, `metricLieDeriv_eq_leviCivita`, `metricLieDeriv_eq_mvfderiv_inner_sub`,
  `hasDerivAt_inner_mfderiv_flowOf`, `hasDerivAt_inner_mfderiv_flowOf_zero`,
  `hasDerivAt_inner_mfderiv_flowOf_of_isComplete`,
  `hasDerivAt_norm_sq_mfderiv_flowOf_of_isComplete`.
* Section 6 (Hilbert–Schmidt norm bound, Eq. (51), lines 1246–1265 of
  `arXiv:2301.12543v3`): `hilbertSchmidtNorm`, `hilbertSchmidtNorm_eq_sqrt_sum`,
  `continuous_hilbertSchmidtNorm`, `abs_apply_self_le_hilbertSchmidtNorm`,
  `continuous_hilbertSchmidtNorm_metricLieDeriv`,
  `abs_metricLieDeriv_div_two_mul_norm_sq_le_of_ne_zero`,
  `abs_metricLieDeriv_div_two_mul_norm_sq_le`, `abs_half_metricLieDeriv_self_le`.
* Section 6 (Euclidean coordinate formulas, lines 1299–1336 of `arXiv:2301.12543v3`):
  `norm_euclideanSpace_eq_sqrt_sum`, `hilbertSchmidtNorm_euclideanSpace_eq_sqrt_sum`,
  `metricLieDeriv_euclideanSpace_apply`, `half_metricLieDeriv_euclideanSpace_self`,
  `half_hilbertSchmidtNorm_metricLieDeriv_euclideanSpace`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_12543

open Bundle CovariantDerivative Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### Hilbert–Schmidt norm of continuous bilinear forms -/

section HilbertSchmidt

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The basis-independent Hilbert–Schmidt norm of a continuous real bilinear form
`B : V →L[ℝ] V →L[ℝ] ℝ` on a finite-dimensional real inner product space `V`, defined as the
square root of `tr((B♯)† B♯)` where `B♯ : V →ₗ[ℝ] V` is the Riesz operator sending `u` to the
metric dual of `B u`. -/
noncomputable def hilbertSchmidtNorm (B : V →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  Real.sqrt (LinearMap.trace ℝ V
    (LinearMap.adjoint ((InnerProductSpace.toDual ℝ V).symm.toLinearMap ∘ₗ B.toLinearMap) ∘ₗ
      ((InnerProductSpace.toDual ℝ V).symm.toLinearMap ∘ₗ B.toLinearMap)))

theorem hilbertSchmidtNorm_def (B : V →L[ℝ] V →L[ℝ] ℝ) :
    hilbertSchmidtNorm B =
      Real.sqrt (LinearMap.trace ℝ V
        (LinearMap.adjoint ((InnerProductSpace.toDual ℝ V).symm.toLinearMap ∘ₗ B.toLinearMap) ∘ₗ
          ((InnerProductSpace.toDual ℝ V).symm.toLinearMap ∘ₗ B.toLinearMap))) := by
  rfl

/-- In any finite orthonormal basis `b` of `V`, the Hilbert–Schmidt norm of `B` equals the square
root of the sum of squared matrix entries `∑ i, ∑ j, (B (b i) (b j)) ^ 2`. -/
theorem hilbertSchmidtNorm_eq_sqrt_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (B : V →L[ℝ] V →L[ℝ] ℝ) :
    hilbertSchmidtNorm B = Real.sqrt (∑ i : ι, ∑ j : ι, (B (b i) (b j)) ^ 2) := by
  let sharp : V →ₗ[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toLinearMap ∘ₗ B.toLinearMap
  rw [hilbertSchmidtNorm_def]
  congr 1
  have htr := LinearMap.trace_adjoint_comp_self_eq_sum_norm_apply_sq sharp b
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [htr]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← b.sum_sq_norm_inner_right (sharp (b i))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : ⟪b j, sharp (b i)⟫ = B (b i) (b j) := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  rw [hinner, Real.norm_eq_abs, sq_abs]

/-- In any finite orthonormal basis `b` of `V`, the squared Hilbert–Schmidt norm of `B` equals the
sum of squared matrix entries `∑ i, ∑ j, (B (b i) (b j)) ^ 2`. -/
theorem hilbertSchmidtNorm_sq_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (B : V →L[ℝ] V →L[ℝ] ℝ) :
    hilbertSchmidtNorm B ^ 2 = ∑ i : ι, ∑ j : ι, (B (b i) (b j)) ^ 2 := by
  rw [hilbertSchmidtNorm_eq_sqrt_sum b B,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- The Hilbert–Schmidt norm of a continuous bilinear form is nonnegative. -/
theorem hilbertSchmidtNorm_nonneg (B : V →L[ℝ] V →L[ℝ] ℝ) : 0 ≤ hilbertSchmidtNorm B :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem hilbertSchmidtNorm_zero : hilbertSchmidtNorm (0 : V →L[ℝ] V →L[ℝ] ℝ) = 0 := by
  rw [hilbertSchmidtNorm_eq_sqrt_sum (stdOrthonormalBasis ℝ V)]
  simp

@[simp, grind =]
theorem hilbertSchmidtNorm_neg (B : V →L[ℝ] V →L[ℝ] ℝ) :
    hilbertSchmidtNorm (-B) = hilbertSchmidtNorm B := by
  rw [hilbertSchmidtNorm_eq_sqrt_sum (stdOrthonormalBasis ℝ V),
    hilbertSchmidtNorm_eq_sqrt_sum (stdOrthonormalBasis ℝ V)]
  simp

/-- Scalar homogeneity of the Hilbert–Schmidt norm: `‖c • B‖_HS = |c| * ‖B‖_HS`. -/
theorem hilbertSchmidtNorm_smul (c : ℝ) (B : V →L[ℝ] V →L[ℝ] ℝ) :
    hilbertSchmidtNorm (c • B) = |c| * hilbertSchmidtNorm B := by
  let b := stdOrthonormalBasis ℝ V
  rw [hilbertSchmidtNorm_eq_sqrt_sum b, hilbertSchmidtNorm_eq_sqrt_sum b]
  have hsum : (∑ i, ∑ j, ((c • B) (b i) (b j)) ^ 2) =
      c ^ 2 * ∑ i, ∑ j, (B (b i) (b j)) ^ 2 := by
    simp_rw [smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Transposing the arguments of a bilinear form preserves its Hilbert–Schmidt norm. -/
theorem hilbertSchmidtNorm_flip (B : V →L[ℝ] V →L[ℝ] ℝ) :
    hilbertSchmidtNorm B.flip = hilbertSchmidtNorm B := by
  let b := stdOrthonormalBasis ℝ V
  rw [hilbertSchmidtNorm_eq_sqrt_sum b, hilbertSchmidtNorm_eq_sqrt_sum b]
  congr 1
  simp_rw [ContinuousLinearMap.flip_apply]
  exact Finset.sum_comm

/-- The Hilbert–Schmidt norm is continuous on the space of continuous real bilinear forms. -/
theorem continuous_hilbertSchmidtNorm :
    Continuous (hilbertSchmidtNorm : (V →L[ℝ] V →L[ℝ] ℝ) → ℝ) := by
  let b := stdOrthonormalBasis ℝ V
  have heq : (hilbertSchmidtNorm : (V →L[ℝ] V →L[ℝ] ℝ) → ℝ) =
      fun B ↦ Real.sqrt (∑ i, ∑ j, (B (b i) (b j)) ^ 2) :=
    funext (hilbertSchmidtNorm_eq_sqrt_sum b)
  rw [heq]
  have heval (i j : Fin (Module.finrank ℝ V)) :
      Continuous (fun B : V →L[ℝ] V →L[ℝ] ℝ ↦ B (b i) (b j)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (b j)).comp
      (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) (b i))).continuous
  fun_prop

/-- Cauchy–Schwarz bound for a continuous bilinear form in terms of its Hilbert–Schmidt norm:
`|B u w| ≤ ‖B‖_HS * ‖u‖ * ‖w‖`. -/
theorem abs_apply_le_hilbertSchmidtNorm (B : V →L[ℝ] V →L[ℝ] ℝ) (u w : V) :
    |B u w| ≤ hilbertSchmidtNorm B * ‖u‖ * ‖w‖ := by
  let b := stdOrthonormalBasis ℝ V
  have hexp_w (x : V) : B x w = ∑ j, ⟪b j, w⟫ * B x (b j) := by
    conv_lhs => rw [← b.sum_repr' w]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hexp_u : B u w = ∑ i, ⟪b i, u⟫ * B (b i) w := by
    conv_lhs => rw [← b.sum_repr' u]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  have hnorm_u : ∑ i, ⟪b i, u⟫ ^ 2 = ‖u‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right u
  have hnorm_w : ∑ j, ⟪b j, w⟫ ^ 2 = ‖w‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right w
  have hcs_w (i : Fin (Module.finrank ℝ V)) :
      (B (b i) w) ^ 2 ≤ ‖w‖ ^ 2 * ∑ j, (B (b i) (b j)) ^ 2 := by
    rw [hexp_w (b i), ← hnorm_w]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ⟪b j, w⟫) (fun j ↦ B (b i) (b j))
  have hsq : (B u w) ^ 2 ≤ (hilbertSchmidtNorm B * ‖u‖ * ‖w‖) ^ 2 := by
    calc (B u w) ^ 2
        = (∑ i, ⟪b i, u⟫ * B (b i) w) ^ 2 := by rw [hexp_u]
      _ ≤ (∑ i, ⟪b i, u⟫ ^ 2) * ∑ i, (B (b i) w) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ⟪b i, u⟫) (fun i ↦ B (b i) w)
      _ ≤ ‖u‖ ^ 2 * ∑ i, (‖w‖ ^ 2 * ∑ j, (B (b i) (b j)) ^ 2) := by
          rw [hnorm_u]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcs_w i) (sq_nonneg _)
      _ = ‖u‖ ^ 2 * (‖w‖ ^ 2 * hilbertSchmidtNorm B ^ 2) := by
          rw [← Finset.mul_sum, hilbertSchmidtNorm_sq_eq_sum b B]
      _ = (hilbertSchmidtNorm B * ‖u‖ * ‖w‖) ^ 2 := by ring
  have hnn : 0 ≤ hilbertSchmidtNorm B * ‖u‖ * ‖w‖ :=
    mul_nonneg (mul_nonneg (hilbertSchmidtNorm_nonneg B) (norm_nonneg u)) (norm_nonneg w)
  rw [sq_le_sq, abs_of_nonneg hnn] at hsq
  exact hsq

/-- Quadratic bound for a continuous bilinear form in terms of its Hilbert–Schmidt norm:
`|B v v| ≤ ‖B‖_HS * ‖v‖ ^ 2`. -/
theorem abs_apply_self_le_hilbertSchmidtNorm (B : V →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    |B v v| ≤ hilbertSchmidtNorm B * ‖v‖ ^ 2 := by
  simpa only [mul_assoc, ← sq] using abs_apply_le_hilbertSchmidtNorm B v v

end HilbertSchmidt

/-! ### Lie derivative of the Riemannian metric tensor -/

section MetricLieDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [RiemannianBundle (TangentSpace I : X → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : X → Type _)]

variable (I) in
/-- The Lie derivative `𝓛_F g` of the Riemannian metric tensor on `X` along a vector field `F`,
at the point `x : X`, packaged as the continuous symmetric bilinear form
`(u, w) ↦ ⟪∇_u F, w⟫ + ⟪u, ∇_w F⟫` built from the Levi-Civita connection `∇`. -/
noncomputable def metricLieDeriv (F : (x : X) → TangentSpace I x) (x : X) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    (innerSL ℝ).comp (leviCivitaConnection I X F x)
  L + (L.flip : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

variable (I) in
theorem metricLieDeriv_def (F : (x : X) → TangentSpace I x) (x : X) :
    metricLieDeriv I F x =
      ((innerSL ℝ).comp (leviCivitaConnection I X F x) :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) +
      (((innerSL ℝ).comp (leviCivitaConnection I X F x) :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ).flip :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  rfl

variable (I) in
/-- Levi-Civita covariant-derivative formula for the Lie derivative of the Riemannian metric:
`(𝓛_F g)_x (u, w) = ⟪∇_u F, w⟫ + ⟪u, ∇_w F⟫`. -/
@[simp, grind =]
theorem metricLieDeriv_eq_leviCivita (F : (x : X) → TangentSpace I x) (x : X)
    (u w : TangentSpace I x) :
    metricLieDeriv I F x u w =
      inner ℝ (leviCivitaConnection I X F x u) w +
        inner ℝ u (leviCivitaConnection I X F x w) := by
  rw [metricLieDeriv_def]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    innerSL_apply_apply, real_inner_comm u]

variable (I) in
/-- Symmetry of the metric Lie derivative in its two tangent-vector slots. -/
theorem metricLieDeriv_symm (F : (x : X) → TangentSpace I x) (x : X)
    (u w : TangentSpace I x) :
    metricLieDeriv I F x u w = metricLieDeriv I F x w u := by
  rw [metricLieDeriv_eq_leviCivita, metricLieDeriv_eq_leviCivita, real_inner_comm u,
    real_inner_comm w, add_comm]

variable (I) in
/-- On the diagonal `(u, u)`, half the metric Lie derivative equals `⟪∇_u F, u⟫`. -/
theorem half_metricLieDeriv_self_eq_inner_leviCivita (F : (x : X) → TangentSpace I x) (x : X)
    (u : TangentSpace I x) :
    (1 / 2 : ℝ) * metricLieDeriv I F x u u = inner ℝ (leviCivitaConnection I X F x u) u := by
  rw [metricLieDeriv_eq_leviCivita, real_inner_comm u]
  ring

/-- Cartan Lie-bracket expression for the metric Lie derivative evaluated on vector fields
differentiable at `x`:
`(𝓛_F g)_x (Y_x, Z_x) = F_x ⟪Y, Z⟫ - ⟪[F, Y]_x, Z_x⟫ - ⟪Y_x, [F, Z]_x⟫`. -/
theorem metricLieDeriv_eq_mvfderiv_inner_sub {F Y Z : (x : X) → TangentSpace I x} {x : X}
    (hF : MDiffAt (T% F) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    metricLieDeriv I F x (Y x) (Z x) =
      mvfderiv I (fun y ↦ inner ℝ (Y y) (Z y)) x (F x) -
        inner ℝ (VectorField.mlieBracket I F Y x) (Z x) -
        inner ℝ (Y x) (VectorField.mlieBracket I F Z x) := by
  have hcompat := isMetricCompatible_leviCivitaConnection (M := X) I
  have htor := torsion_leviCivitaConnection_eq_zero (M := X) I
  have hLie := hcompat.mvfderiv_inner_sub_inner_mlieBracket htor hF hY hZ
  rw [metricLieDeriv_eq_leviCivita]
  linarith

/-- Global continuity of the pointwise Hilbert–Schmidt norm `x ↦ ‖(𝓛_F g)_x‖_HS` for a smooth
vector field `F` on `X`. -/
theorem continuous_hilbertSchmidtNorm_metricLieDeriv {F : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) :
    Continuous (fun x : X ↦ hilbertSchmidtNorm (metricLieDeriv I F x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let _ : IsManifold I (1 + 1) X := IsManifold.of_le (n := ∞) (by simp)
  have hbundle : ContMDiffVectorBundle 1 E (TangentSpace I : X → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨U, hUopen, hx₀, e, he, hortho⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E)
      (V := (TangentSpace I : X → Type _)) (n := (1 : ℕ∞ω)) x₀
  have hF₂ : CMDiff (1 + 1) (T% F) := hF.of_le (by simp)
  have hconn := (contMDiffOn_univ.mp
    (contMDiffOn_leviCivitaConnection (I := I) (M := X) (n := (1 : ℕ∞ω)) (m := ∞) (k := ∞)
      isOpen_univ (by simp) (by simp) hF₂.contMDiffOn)) x₀
  have hentry (i j : Fin (Module.finrank ℝ E)) :
      ContinuousAt (fun y : X ↦ metricLieDeriv I F y (e i y) (e j y)) x₀ := by
    have hei := he.contMDiffAt hUopen hx₀ i
    have hej := he.contMDiffAt hUopen hx₀ j
    have h1 : CMDiffAt 1 (fun y : X ↦ inner ℝ (leviCivitaConnection I X F y (e i y)) (e j y)) x₀ :=
      ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : X ↦ TangentSpace I y)
        (b := id) (hconn.clm_bundle_apply hei) hej
    have h2 : CMDiffAt 1 (fun y : X ↦ inner ℝ (e i y) (leviCivitaConnection I X F y (e j y))) x₀ :=
      ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : X ↦ TangentSpace I y)
        (b := id) hei (hconn.clm_bundle_apply hej)
    simp only [metricLieDeriv_eq_leviCivita]
    exact h1.continuousAt.fun_add h2.continuousAt
  have hcont : ContinuousAt
      (fun y : X ↦ Real.sqrt (∑ i, ∑ j, (metricLieDeriv I F y (e i y) (e j y)) ^ 2)) x₀ := by
    fun_prop
  refine hcont.congr_of_eventuallyEq ?_
  filter_upwards [hUopen.mem_nhds hx₀] with y hy
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y) :=
    OrthonormalBasis.mk (hortho y hy) (he.generating hy).ge
  simpa [b] using hilbertSchmidtNorm_eq_sqrt_sum b (metricLieDeriv I F y)

/-- Pointwise Rayleigh-quotient bound for a nonzero tangent vector `v`:
`|(𝓛_F g)_x(v, v) / (2 * ‖v‖ ^ 2)| ≤ (1 / 2) * ‖(𝓛_F g)_x‖_HS`. -/
theorem abs_metricLieDeriv_div_two_mul_norm_sq_le_of_ne_zero
    (F : (x : X) → TangentSpace I x) (x : X) {v : TangentSpace I x} (hv : v ≠ 0) :
    |metricLieDeriv I F x v v / (2 * ‖v‖ ^ 2)| ≤
      (1 / 2 : ℝ) * hilbertSchmidtNorm (metricLieDeriv I F x) := by
  have hpos : 0 < 2 * ‖v‖ ^ 2 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |metricLieDeriv I F x v v|
      ≤ hilbertSchmidtNorm (metricLieDeriv I F x) * ‖v‖ ^ 2 :=
        abs_apply_self_le_hilbertSchmidtNorm (metricLieDeriv I F x) v
    _ = (1 / 2 : ℝ) * hilbertSchmidtNorm (metricLieDeriv I F x) * (2 * ‖v‖ ^ 2) := by ring

/-- Pointwise Rayleigh-quotient bound valid for every tangent vector `v` (including `v = 0` under
division by zero): `|(𝓛_F g)_x(v, v) / (2 * ‖v‖ ^ 2)| ≤ (1 / 2) * ‖(𝓛_F g)_x‖_HS`. -/
theorem abs_metricLieDeriv_div_two_mul_norm_sq_le
    (F : (x : X) → TangentSpace I x) (x : X) (v : TangentSpace I x) :
    |metricLieDeriv I F x v v / (2 * ‖v‖ ^ 2)| ≤
      (1 / 2 : ℝ) * hilbertSchmidtNorm (metricLieDeriv I F x) := by
  by_cases hv : v = 0
  · subst hv
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      div_zero, abs_zero]
    exact mul_nonneg (by positivity) (hilbertSchmidtNorm_nonneg _)
  · exact abs_metricLieDeriv_div_two_mul_norm_sq_le_of_ne_zero F x hv

/-- For a unit tangent vector `‖w‖ = 1`, half the quadratic evaluation of `metricLieDeriv` is
bounded in absolute value by `(1 / 2) * ‖(𝓛_F g)_x‖_HS`. -/
theorem abs_half_metricLieDeriv_self_le
    (F : (x : X) → TangentSpace I x) (x : X) {w : TangentSpace I x} (hw : ‖w‖ = 1) :
    |(1 / 2 : ℝ) * metricLieDeriv I F x w w| ≤
      (1 / 2 : ℝ) * hilbertSchmidtNorm (metricLieDeriv I F x) := by
  have h := abs_apply_self_le_hilbertSchmidtNorm (metricLieDeriv I F x) w
  rw [hw, one_pow, mul_one] at h
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-! ### Flow pullback derivative identities -/

section Flow

variable [T2Space X] [BoundarylessManifold I X]

private theorem hasDerivAt_norm_sq_mfderiv_flowOf_curve {F : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) {c : ℝ → X} (hc : ContMDiffAt 𝓘(ℝ) I 2 c 0)
    {t : ℝ} (ht : (t, c 0) ∈ TauCeti.flowDomain F) :
    HasDerivAt
      (fun s : ℝ ↦ ‖mfderiv I I (TauCeti.flowOf F s) (c 0)
        (TauCeti.Manifold.curveVelocity I c 0)‖ ^ 2)
      (metricLieDeriv I F (TauCeti.flowOf F t (c 0))
        (mfderiv I I (TauCeti.flowOf F t) (c 0) (TauCeti.Manifold.curveVelocity I c 0))
        (mfderiv I I (TauCeti.flowOf F t) (c 0) (TauCeti.Manifold.curveVelocity I c 0))) t := by
  have hF₁ : CMDiff 1 (T% F) := hF.of_le (by simp)
  have hF₂ : CMDiff 2 (T% F) := hF.of_le (by simp)
  let Φ (q s : ℝ) : X := TauCeti.flowOf F s (c q)
  have hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ Φ z.1 z.2) (0, t) :=
    TauCeti.contMDiffAt_flowOf_comp (by norm_num) hF₂
      (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt
      (hc.comp (0, t) (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffAt) ht
  have hcurve : ∀ᶠ q in 𝓝 (0 : ℝ), TauCeti.Manifold.curveVelocity I (Φ q) t = F (Φ q t) := by
    have hdom : ∀ᶠ q in 𝓝 (0 : ℝ), (t, c q) ∈ TauCeti.flowDomain F :=
      (continuousAt_const.prodMk hc.continuousAt).preimage_mem_nhds
        ((TauCeti.isOpen_flowDomain hF₁).mem_nhds ht)
    filter_upwards [hdom] with q hq
    exact TauCeti.curveVelocity_flowOf hF₁ hq
  have hcompat := isMetricCompatible_leviCivitaConnection (M := X) I
  have htor := (isTorsionFree_iff_torsion_eq_zero _).2
    (torsion_leviCivitaConnection_eq_zero (M := X) I)
  have hp := hcompat.hasDerivAt_inner_curveVelocity_self_of_integralCurve htor hΦ
    (hF.mdifferentiableAt (by simp)) hcurve
  have hmap (s : ℝ) (hs : (s, c 0) ∈ TauCeti.flowDomain F) :
      TauCeti.Manifold.curveVelocity I (fun q ↦ Φ q s) 0 =
        mfderiv I I (TauCeti.flowOf F s) (c 0) (TauCeti.Manifold.curveVelocity I c 0) := by
    have hflow : MDifferentiableAt I I (TauCeti.flowOf F s) (c 0) :=
      (TauCeti.contMDiffAt_flowOf_comp le_rfl hF₁ contMDiffAt_const contMDiffAt_id
        hs).mdifferentiableAt one_ne_zero
    have hm := TauCeti.Manifold.curveVelocityWithin_map hflow uniqueDiffWithinAt_univ
      (hc.mdifferentiableAt (by norm_num)).mdifferentiableWithinAt
    simpa only [TauCeti.Manifold.curveVelocityWithin_univ, Function.comp_def, Φ] using hm
  have hev :
      (fun s : ℝ ↦ ‖mfderiv I I (TauCeti.flowOf F s) (c 0)
        (TauCeti.Manifold.curveVelocity I c 0)‖ ^ 2) =ᶠ[𝓝 t]
      fun s : ℝ ↦ inner ℝ (TauCeti.Manifold.curveVelocity I (fun q ↦ Φ q s) 0)
        (TauCeti.Manifold.curveVelocity I (fun q ↦ Φ q s) 0) := by
    have hsdom : ∀ᶠ s in 𝓝 t, (s, c 0) ∈ TauCeti.flowDomain F :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        ((TauCeti.isOpen_flowDomain hF₁).mem_nhds ht)
    filter_upwards [hsdom] with s hs
    exact (real_inner_self_eq_norm_sq _).symm.trans (by rw [hmap s hs])
  have hderiv_val :
      2 * inner ℝ (leviCivitaConnection I X F (Φ 0 t)
          (TauCeti.Manifold.curveVelocity I (fun q ↦ Φ q t) 0))
        (TauCeti.Manifold.curveVelocity I (fun q ↦ Φ q t) 0) =
      metricLieDeriv I F (TauCeti.flowOf F t (c 0))
        (mfderiv I I (TauCeti.flowOf F t) (c 0) (TauCeti.Manifold.curveVelocity I c 0))
        (mfderiv I I (TauCeti.flowOf F t) (c 0) (TauCeti.Manifold.curveVelocity I c 0)) := by
    change 2 * inner ℝ (leviCivitaConnection I X F (TauCeti.flowOf F t (c 0))
          (TauCeti.Manifold.curveVelocity I (fun q ↦ Φ q t) 0))
        (TauCeti.Manifold.curveVelocity I (fun q ↦ Φ q t) 0) = _
    rw [hmap t ht, metricLieDeriv_eq_leviCivita,
      real_inner_comm (mfderiv I I (TauCeti.flowOf F t) (c 0) _)]
    ring
  rw [← hderiv_val]
  exact hp.congr_of_eventuallyEq hev

/-- Along the maximal flow of a smooth vector field `F`, at any `(t, x) ∈ TauCeti.flowDomain F`,
the squared norm `s ↦ ‖d(φ_s)_x u‖ ^ 2` has time derivative
`(𝓛_F g)_{φ_t x}(d(φ_t)_x u, d(φ_t)_x u)`. -/
theorem hasDerivAt_norm_sq_mfderiv_flowOf {F : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) {x : X} {t : ℝ} (ht : (t, x) ∈ TauCeti.flowDomain F)
    (u : TangentSpace I x) :
    HasDerivAt (fun s : ℝ ↦ ‖mfderiv I I (TauCeti.flowOf F s) x u‖ ^ 2)
      (metricLieDeriv I F (TauCeti.flowOf F t x)
        (mfderiv I I (TauCeti.flowOf F t) x u)
        (mfderiv I I (TauCeti.flowOf F t) x u)) t := by
  obtain ⟨V, hV, hVx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hV₁ : CMDiff 1 (T% V) := hV.of_le (by simp)
  have hV₂ : CMDiff 2 (T% V) := hV.of_le (by simp)
  let c : ℝ → X := fun q ↦ TauCeti.flowOf V q x
  have hc0 : c 0 = x := TauCeti.flowOf_zero V x
  have hc : ContMDiffAt 𝓘(ℝ) I 2 c 0 :=
    TauCeti.contMDiffAt_flowOf_comp (by norm_num) hV₂ contMDiffAt_id contMDiffAt_const
      (TauCeti.mem_flowDomain_zero hV₁ x)
  have hvel : @Eq E (TauCeti.Manifold.curveVelocity I c 0) u := by
    have hv := TauCeti.curveVelocity_flowOf hV₁ (TauCeti.mem_flowDomain_zero hV₁ x)
    exact hv.trans (by rw [TauCeti.flowOf_zero, hVx])
  have hd := hasDerivAt_norm_sq_mfderiv_flowOf_curve hF hc (hc0.symm ▸ ht)
  let v₀ : E := TauCeti.Manifold.curveVelocity I c 0
  change HasDerivAt
    (fun s : ℝ ↦ ‖mfderiv I I (TauCeti.flowOf F s) (c 0) v₀‖ ^ 2)
    (metricLieDeriv I F (TauCeti.flowOf F t (c 0))
      (mfderiv I I (TauCeti.flowOf F t) (c 0) v₀)
      (mfderiv I I (TauCeti.flowOf F t) (c 0) v₀)) t at hd
  rw [hc0] at hd
  have hv₀ : v₀ = u := hvel
  rwa [hv₀] at hd

/-- Along the maximal flow of a smooth vector field `F`, at any `(t, x) ∈ TauCeti.flowDomain F`,
the inner product `s ↦ ⟪d(φ_s)_x u, d(φ_s)_x w⟫` has time derivative
`(𝓛_F g)_{φ_t x}(d(φ_t)_x u, d(φ_t)_x w)`. -/
theorem hasDerivAt_inner_mfderiv_flowOf {F : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) {x : X} {t : ℝ} (ht : (t, x) ∈ TauCeti.flowDomain F)
    (u w : TangentSpace I x) :
    HasDerivAt (fun s : ℝ ↦ inner ℝ (mfderiv I I (TauCeti.flowOf F s) x u)
        (mfderiv I I (TauCeti.flowOf F s) x w))
      (metricLieDeriv I F (TauCeti.flowOf F t x)
        (mfderiv I I (TauCeti.flowOf F t) x u)
        (mfderiv I I (TauCeti.flowOf F t) x w)) t := by
  have huw := hasDerivAt_norm_sq_mfderiv_flowOf hF ht (u + w)
  have hu := hasDerivAt_norm_sq_mfderiv_flowOf hF ht u
  have hw := hasDerivAt_norm_sq_mfderiv_flowOf hF ht w
  have hpol_fun : (fun s : ℝ ↦ inner ℝ (mfderiv I I (TauCeti.flowOf F s) x u)
        (mfderiv I I (TauCeti.flowOf F s) x w)) =
      fun s : ℝ ↦ (1 / 2 : ℝ) * (‖mfderiv I I (TauCeti.flowOf F s) x (u + w)‖ ^ 2 -
        ‖mfderiv I I (TauCeti.flowOf F s) x u‖ ^ 2 -
        ‖mfderiv I I (TauCeti.flowOf F s) x w‖ ^ 2) := by
    funext s
    rw [map_add, real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
    ring
  have hpol_val : metricLieDeriv I F (TauCeti.flowOf F t x)
        (mfderiv I I (TauCeti.flowOf F t) x u) (mfderiv I I (TauCeti.flowOf F t) x w) =
      (1 / 2 : ℝ) * (metricLieDeriv I F (TauCeti.flowOf F t x)
          (mfderiv I I (TauCeti.flowOf F t) x (u + w))
          (mfderiv I I (TauCeti.flowOf F t) x (u + w)) -
        metricLieDeriv I F (TauCeti.flowOf F t x)
          (mfderiv I I (TauCeti.flowOf F t) x u)
          (mfderiv I I (TauCeti.flowOf F t) x u) -
        metricLieDeriv I F (TauCeti.flowOf F t x)
          (mfderiv I I (TauCeti.flowOf F t) x w)
          (mfderiv I I (TauCeti.flowOf F t) x w)) := by
    rw [map_add]
    simp only [map_add, add_apply]
    rw [metricLieDeriv_symm I F (TauCeti.flowOf F t x)
      (mfderiv I I (TauCeti.flowOf F t) x w) (mfderiv I I (TauCeti.flowOf F t) x u)]
    ring
  rw [hpol_fun, hpol_val]
  exact ((huw.sub hu).sub hw).const_mul (1 / 2 : ℝ)

/-- Flow pullback derivative identity at `t = 0`: for a smooth vector field `F`,
`d/dt|_{t=0} ⟪d(φ_t)_x u, d(φ_t)_x w⟫ = (𝓛_F g)_x(u, w)`. -/
theorem hasDerivAt_inner_mfderiv_flowOf_zero {F : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (x : X) (u w : TangentSpace I x) :
    HasDerivAt (fun t : ℝ ↦ inner ℝ (mfderiv I I (TauCeti.flowOf F t) x u)
        (mfderiv I I (TauCeti.flowOf F t) x w))
      (metricLieDeriv I F x u w) 0 := by
  have h0 : ((0 : ℝ), x) ∈ TauCeti.flowDomain F :=
    TauCeti.mem_flowDomain_zero (hF.of_le (by simp)) x
  have hd := hasDerivAt_inner_mfderiv_flowOf hF h0 u w
  have hid : TauCeti.flowOf F 0 = id := funext (TauCeti.flowOf_zero F)
  have hval : metricLieDeriv I F (TauCeti.flowOf F 0 x)
        (mfderiv I I (TauCeti.flowOf F 0) x u) (mfderiv I I (TauCeti.flowOf F 0) x w) =
      metricLieDeriv I F x u w := by
    rw [hid]
    simp
  rwa [hval] at hd

/-- Squared-norm flow pullback derivative identity at `t = 0`: for a smooth vector field `F`,
`d/dt|_{t=0} ‖d(φ_t)_x u‖ ^ 2 = (𝓛_F g)_x(u, u)`. -/
theorem hasDerivAt_norm_sq_mfderiv_flowOf_zero {F : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (x : X) (u : TangentSpace I x) :
    HasDerivAt (fun t : ℝ ↦ ‖mfderiv I I (TauCeti.flowOf F t) x u‖ ^ 2)
      (metricLieDeriv I F x u u) 0 := by
  simpa only [real_inner_self_eq_norm_sq] using hasDerivAt_inner_mfderiv_flowOf_zero hF x u u

/-- Global-time flow pullback derivative identity for a complete smooth vector field `F`: at every
`t : ℝ`, `d/ds|_{s=t} ⟪d(φ_s)_x u, d(φ_s)_x w⟫ = (𝓛_F g)_{φ_t x}(d(φ_t)_x u, d(φ_t)_x w)`. -/
theorem hasDerivAt_inner_mfderiv_flowOf_of_isComplete {F : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F) (x : X)
    (u w : TangentSpace I x) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ inner ℝ (mfderiv I I (TauCeti.flowOf F s) x u)
        (mfderiv I I (TauCeti.flowOf F s) x w))
      (metricLieDeriv I F (TauCeti.flowOf F t x)
        (mfderiv I I (TauCeti.flowOf F t) x u)
        (mfderiv I I (TauCeti.flowOf F t) x w)) t :=
  hasDerivAt_inner_mfderiv_flowOf hF (hcomp.mem_flowDomain t x) u w

/-- Global-time squared-norm flow pullback derivative identity for a complete smooth vector field
`F`: at every `t : ℝ`, `d/ds|_{s=t} ‖d(φ_s)_x u‖ ^ 2 = (𝓛_F g)_{φ_t x}(d(φ_t)_x u, d(φ_t)_x u)`. -/
theorem hasDerivAt_norm_sq_mfderiv_flowOf_of_isComplete {F : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F) (x : X)
    (u : TangentSpace I x) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖mfderiv I I (TauCeti.flowOf F s) x u‖ ^ 2)
      (metricLieDeriv I F (TauCeti.flowOf F t x)
        (mfderiv I I (TauCeti.flowOf F t) x u)
        (mfderiv I I (TauCeti.flowOf F t) x u)) t :=
  hasDerivAt_norm_sq_mfderiv_flowOf hF (hcomp.mem_flowDomain t x) u

end Flow

end MetricLieDeriv

/-! ### Euclidean coordinate specializations -/

section EuclideanSpace

variable {n : ℕ}

/-- Euclidean norm of a vector in `EuclideanSpace ℝ (Fin n)` as the square root of the sum of its
squared coordinates. -/
theorem norm_euclideanSpace_eq_sqrt_sum (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ = Real.sqrt (∑ i : Fin n, (v i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp_rw [Real.norm_eq_abs, sq_abs]

/-- Hilbert–Schmidt norm of a continuous bilinear form on `EuclideanSpace ℝ (Fin n)` in terms of
its entries on the standard Kronecker basis `EuclideanSpace.single i 1`. -/
theorem hilbertSchmidtNorm_euclideanSpace_eq_sqrt_sum
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    hilbertSchmidtNorm B =
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
        (B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ^ 2) := by
  rw [hilbertSchmidtNorm_eq_sqrt_sum (EuclideanSpace.basisFun (Fin n) ℝ) B]
  simp [EuclideanSpace.basisFun_apply]

/-- On flat Euclidean space `EuclideanSpace ℝ (Fin n)`, the metric Lie derivative along a smooth
vector field `F` reduces to the symmetrized Jacobian bilinear form
`⟪DF_x u, w⟫ + ⟪u, DF_x w⟫`. -/
theorem metricLieDeriv_euclideanSpace_apply
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ ∞ F)
    (x u w : EuclideanSpace ℝ (Fin n)) :
    metricLieDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F x u w =
      inner ℝ (fderiv ℝ F x u) w + inner ℝ u (fderiv ℝ F x w) := by
  have hFd : DifferentiableAt ℝ F x := (hF.differentiable (by simp)).differentiableAt
  let F' : (y : EuclideanSpace ℝ (Fin n)) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y := F
  let u' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x := u
  let w' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x := w
  have hlc (v : EuclideanSpace ℝ (Fin n)) :
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) F' x v :
        EuclideanSpace ℝ (Fin n)) = fderiv ℝ F x v :=
    TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (V := F') hFd v
  exact (metricLieDeriv_eq_leviCivita 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F' x u' w').trans
    (congrArg₂ (· + ·) (congrArg (fun a ↦ inner ℝ a w) (hlc u))
      (congrArg (fun a ↦ inner ℝ u a) (hlc w)))

/-- On flat Euclidean space `EuclideanSpace ℝ (Fin n)`, half the diagonal evaluation of the metric
Lie derivative equals the quadratic form `⟪DF_x w, w⟫` of the Jacobian. -/
theorem half_metricLieDeriv_euclideanSpace_self
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ ∞ F)
    (x w : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * metricLieDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F x w w =
      inner ℝ (fderiv ℝ F x w) w := by
  rw [metricLieDeriv_euclideanSpace_apply hF, real_inner_comm w (fderiv ℝ F x w)]
  ring

/-- Coordinate Jacobian formula for half the Hilbert–Schmidt norm of the metric Lie derivative on
`EuclideanSpace ℝ (Fin n)`:
`(1/2) ‖(𝓛_F δ)_x‖_HS = √((1/2) ∑_i ∑_j ∂_i F^j (∂_i F^j + ∂_j F^i))`. -/
theorem half_hilbertSchmidtNorm_metricLieDeriv_euclideanSpace
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ ∞ F)
    (x : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * hilbertSchmidtNorm (metricLieDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F x) =
      Real.sqrt ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (fderiv ℝ F x (EuclideanSpace.single i 1) j) *
          (fderiv ℝ F x (EuclideanSpace.single i 1) j +
            fderiv ℝ F x (EuclideanSpace.single j 1) i)) := by
  let iso : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x :=
    { toLinearEquiv := (NormedSpace.fromTangentSpace x).symm.toLinearEquiv
      norm_map' := fun _ ↦ norm_tangentSpace_vectorSpace }
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).map iso
  have hentry (i j : Fin n) :
      metricLieDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F x (b i) (b j) =
        fderiv ℝ F x (EuclideanSpace.single i 1) j +
          fderiv ℝ F x (EuclideanSpace.single j 1) i := by
    have hb (k : Fin n) : @Eq (EuclideanSpace ℝ (Fin n)) (b k) (EuclideanSpace.single k 1) := by
      have hmap : b k = iso (EuclideanSpace.basisFun (Fin n) ℝ k) :=
        OrthonormalBasis.coe_map (EuclideanSpace.basisFun (Fin n) ℝ) iso ▸ rfl
      rw [hmap, EuclideanSpace.basisFun_apply]
      rfl
    exact (metricLieDeriv_euclideanSpace_apply hF x (b i) (b j)).trans (by
      rw [hb i, hb j]
      simp [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left])
  let A : Fin n → Fin n → ℝ := fun i j ↦ fderiv ℝ F x (EuclideanSpace.single i 1) j
  have hsum : (∑ i : Fin n, ∑ j : Fin n, (A i j + A j i) ^ 2) =
      2 * ∑ i : Fin n, ∑ j : Fin n, A i j * (A i j + A j i) := by
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, (A i j + A j i) ^ 2) =
        (∑ i : Fin n, ∑ j : Fin n, A i j * (A i j + A j i)) +
          (∑ i : Fin n, ∑ j : Fin n, A j i * (A i j + A j i)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hswap : (∑ i : Fin n, ∑ j : Fin n, A j i * (A i j + A j i)) =
        ∑ i : Fin n, ∑ j : Fin n, A i j * (A i j + A j i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hswap, two_mul]
  have hquarter : (1 / 2 : ℝ) = Real.sqrt (1 / 4 : ℝ) := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  conv_lhs => rw [hilbertSchmidtNorm_eq_sqrt_sum b, hquarter, ← Real.sqrt_mul (by norm_num)]
  congr 1
  simp_rw [hentry]
  change (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (A i j + A j i) ^ 2 =
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * (A i j + A j i)
  rw [hsum]
  ring

end EuclideanSpace

end Papers.arxiv_2301_12543
