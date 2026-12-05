module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congwen Liu, Heng Xu, "Lipschitz continuity
   of the solutions to the Dirichlet problems for the invariant Laplacians", arXiv:2304.07760 (v1),
   https://arxiv.org/abs/2304.07760v1, DOI: https://doi.org/10.1016/j.jmaa.2024.128447. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple

/-!
# Invariant Laplacians and Dirichlet Problem on the Unit Ball

This module formalizes the differential operators, boundary value problem predicate, special
cases, orthogonal invariance, and ground-state maximum principle infrastructure for the
Dirichlet problem of the Möbius-invariant Laplacians `Δ_ϑ` on the Euclidean unit ball `𝔹ⁿ`,
following Section 1 of Liu and Xu (`arXiv:2304.07760v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_07760.invLaplacian`: the Möbius-invariant Laplacian
  `Δ_ϑ u(x) = (1 - ‖x‖²) { ((1 - ‖x‖²) / 4) Δ u(x) + ϑ ⟨x, ∇u(x)⟩ + ϑ (n/2 - 1 - ϑ) u(x) }`.
* `Papers.arxiv_2304_07760.rescaledInvLaplacian`: the rescaled operator `(1 - ‖x‖²)⁻¹ Δ_ϑ`.
* `Papers.arxiv_2304_07760.hypLaplacian`: the hyperbolic Laplace-Beltrami operator
  `Δ_h u(x) = (1 - ‖x‖²)² Δ u(x) + 2(n - 2)(1 - ‖x‖²) ⟨x, ∇u(x)⟩` on `𝔹ⁿ`.
* `Papers.arxiv_2304_07760.IsInvHarmonicDirichletSol`: classical solution predicate for the
  Dirichlet problem `Δ_ϑ u = 0` in `𝔹ⁿ`, `u = φ` on `𝕊ⁿ⁻¹`, with `u ∈ C(𝔹̄ⁿ) ∩ C²(𝔹ⁿ)`.
* `Papers.arxiv_2304_07760.fderiv_apply_self_eq_sum`: coordinate representation
  `fderiv ℝ u x x = ∑ j, x_j ∂_{x_j} u(x)`.
* `Papers.arxiv_2304_07760.invLaplacian_zero`,
  `Papers.arxiv_2304_07760.invLaplacian_half_sub_one`:
  specializations to `((1 - ‖x‖²)² / 4) Δ` at `ϑ = 0` and `(1 / 4) Δ_h` at `ϑ = n / 2 - 1`.
* `Papers.arxiv_2304_07760.laplacianWithin_comp_linearIsometryEquiv`,
  `Papers.arxiv_2304_07760.invLaplacian_comp_linearIsometryEquiv`,
  `Papers.arxiv_2304_07760.isInvHarmonicDirichletSol_comp_linearIsometryEquiv`: orthogonal
  (`LinearIsometryEquiv`) invariance of the operators and the Dirichlet problem.
* `Papers.arxiv_2304_07760.quotient_drift_pde_of_invLaplacian_eq_zero`,
  `Papers.arxiv_2304_07760.eq_zero_of_isInvHarmonicDirichletSol_zero_of_pos_groundState`,
  `Papers.arxiv_2304_07760.isInvHarmonicDirichletSol_unique_of_pos_groundState`: ground-state
  gauge transformation to a pure drift-diffusion PDE and uniqueness via the elliptic maximum
  principle.

## Source correspondence

`main.tex` (Section 1, lines 153–214):
*  and  (lines 154–179): `hypLaplacian`,
  `invLaplacian_zero`, `invLaplacian_zero_eq_zero_iff`, `invLaplacian_half_sub_one`.
*  (lines 185–212): `invLaplacian`, `rescaledInvLaplacian`,
  `IsInvHarmonicDirichletSol`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_07760

open InnerProductSpace Laplacian Metric RealInnerProductSpace Topology
open scoped Gradient

/-! ### Coordinate representation of the radial Euler derivative and ball Laplacian -/

/-- Decomposes any directional Fréchet derivative `fderiv ℝ u x v` on `EuclideanSpace ℝ (Fin n)`
along the standard orthonormal coordinate basis `e_j = EuclideanSpace.single j 1`. -/
theorem fderiv_apply_eq_sum {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ u x v = ∑ j : Fin n, v j * fderiv ℝ u x (EuclideanSpace.single j 1) := by
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul]

/-- The coordinate-free radial Euler term `fderiv ℝ u x x` coincides with the coordinate sum
`∑ j : Fin n, x j * ∂_{x_j} u(x)`. -/
theorem fderiv_apply_self_eq_sum {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ u x x = ∑ j : Fin n, x j * fderiv ℝ u x (EuclideanSpace.single j 1) :=
  fderiv_apply_eq_sum u x x

/-- At any point of the open unit ball `Metric.ball 0 1`, `laplacianWithin` with respect to
`Metric.ball 0 1` agrees with the ambient Laplacian `Δ`. -/
theorem laplacianWithin_ball_eq_laplacian {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    InnerProductSpace.laplacianWithin u (Metric.ball 0 1) x = Δ u x := by
  rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_stdOrthonormalBasis u
      Metric.isOpen_ball.uniqueDiffOn hx,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis u) x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDerivWithin_of_isOpen 2 Metric.isOpen_ball hx]

private lemma one_sub_norm_sq_pos_of_mem_ball {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) : 0 < 1 - ‖x‖ ^ 2 := by
  have hnorm : ‖x‖ < 1 := by simpa using hx
  have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  linarith

/-! ### Invariant, rescaled, and hyperbolic Laplacians on the unit ball -/

/-- The Möbius-invariant Laplacian `Δ_ϑ` on `EuclideanSpace ℝ (Fin n)`, defined by
`Δ_ϑ u(x) = (1 - ‖x‖²) { ((1 - ‖x‖²) / 4) Δ u(x) + ϑ (fderiv ℝ u x x) + ϑ(n/2 - 1 - ϑ) u(x) }`. -/
noncomputable def invLaplacian {n : ℕ} (ϑ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - ‖x‖ ^ 2) *
    (((1 - ‖x‖ ^ 2) / 4) * InnerProductSpace.laplacianWithin u (Metric.ball 0 1) x +
      ϑ * (fderiv ℝ u x x) + ϑ * ((n : ℝ) / 2 - 1 - ϑ) * u x)

theorem invLaplacian_def {n : ℕ} (ϑ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    invLaplacian ϑ u = fun x ↦
      (1 - ‖x‖ ^ 2) *
        (((1 - ‖x‖ ^ 2) / 4) * InnerProductSpace.laplacianWithin u (Metric.ball 0 1) x +
          ϑ * (fderiv ℝ u x x) + ϑ * ((n : ℝ) / 2 - 1 - ϑ) * u x) := by
  rfl

@[simp]
theorem invLaplacian_apply {n : ℕ} (ϑ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    invLaplacian ϑ u x =
      (1 - ‖x‖ ^ 2) *
        (((1 - ‖x‖ ^ 2) / 4) * InnerProductSpace.laplacianWithin u (Metric.ball 0 1) x +
          ϑ * (fderiv ℝ u x x) + ϑ * ((n : ℝ) / 2 - 1 - ϑ) * u x) := by
  rfl

/-- The hyperbolic Laplace-Beltrami operator `Δ_h` on the unit ball `𝔹ⁿ`, defined by
`Δ_h u(x) = (1 - ‖x‖²)² Δ u(x) + 2(n - 2)(1 - ‖x‖²) (fderiv ℝ u x x)`. -/
noncomputable def hypLaplacian {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - ‖x‖ ^ 2) ^ 2 * InnerProductSpace.laplacianWithin u (Metric.ball 0 1) x +
    2 * ((n : ℝ) - 2) * (1 - ‖x‖ ^ 2) * (fderiv ℝ u x x)

theorem hypLaplacian_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    hypLaplacian u = fun x ↦
      (1 - ‖x‖ ^ 2) ^ 2 * InnerProductSpace.laplacianWithin u (Metric.ball 0 1) x +
        2 * ((n : ℝ) - 2) * (1 - ‖x‖ ^ 2) * (fderiv ℝ u x x) := by
  rfl

@[simp]
theorem hypLaplacian_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hypLaplacian u x =
      (1 - ‖x‖ ^ 2) ^ 2 * InnerProductSpace.laplacianWithin u (Metric.ball 0 1) x +
        2 * ((n : ℝ) - 2) * (1 - ‖x‖ ^ 2) * (fderiv ℝ u x x) := by
  rfl

/-- The rescaled invariant Laplacian `(1 - ‖x‖²)⁻¹ Δ_ϑ`, satisfying
`invLaplacian ϑ u x = (1 - ‖x‖²) * rescaledInvLaplacian ϑ u x`. -/
noncomputable def rescaledInvLaplacian {n : ℕ} (ϑ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((1 - ‖x‖ ^ 2) / 4) * InnerProductSpace.laplacianWithin u (Metric.ball 0 1) x +
    ϑ * (fderiv ℝ u x x) + ϑ * ((n : ℝ) / 2 - 1 - ϑ) * u x

theorem rescaledInvLaplacian_def {n : ℕ} (ϑ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    rescaledInvLaplacian ϑ u = fun x ↦
      ((1 - ‖x‖ ^ 2) / 4) * InnerProductSpace.laplacianWithin u (Metric.ball 0 1) x +
        ϑ * (fderiv ℝ u x x) + ϑ * ((n : ℝ) / 2 - 1 - ϑ) * u x := by
  rfl

@[simp]
theorem rescaledInvLaplacian_apply {n : ℕ} (ϑ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rescaledInvLaplacian ϑ u x =
      ((1 - ‖x‖ ^ 2) / 4) * InnerProductSpace.laplacianWithin u (Metric.ball 0 1) x +
        ϑ * (fderiv ℝ u x x) + ϑ * ((n : ℝ) / 2 - 1 - ϑ) * u x := by
  rfl

/-- Factorization `Δ_ϑ u(x) = (1 - ‖x‖²) · rescaledInvLaplacian ϑ u x`. -/
theorem invLaplacian_eq_mul_rescaledInvLaplacian {n : ℕ} (ϑ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    invLaplacian ϑ u x = (1 - ‖x‖ ^ 2) * rescaledInvLaplacian ϑ u x := by
  rfl

/-- On `Metric.ball 0 1`, `invLaplacian ϑ u x = 0` is equivalent to
`rescaledInvLaplacian ϑ u x = 0`. -/
theorem invLaplacian_eq_zero_iff_rescaledInvLaplacian {n : ℕ} (ϑ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) :
    invLaplacian ϑ u x = 0 ↔ rescaledInvLaplacian ϑ u x = 0 := by
  rw [invLaplacian_eq_mul_rescaledInvLaplacian, mul_eq_zero]
  exact or_iff_right (one_sub_norm_sq_pos_of_mem_ball hx).ne'

/-- Coordinate expression of `invLaplacian` matching the defining sum over `j : Fin n`. -/
theorem invLaplacian_eq_sum {n : ℕ} (ϑ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    invLaplacian ϑ u x =
      (1 - ‖x‖ ^ 2) *
        (((1 - ‖x‖ ^ 2) / 4) * InnerProductSpace.laplacianWithin u (Metric.ball 0 1) x +
          ϑ * (∑ j : Fin n, x j * fderiv ℝ u x (EuclideanSpace.single j 1)) +
          ϑ * ((n : ℝ) / 2 - 1 - ϑ) * u x) := by
  rw [invLaplacian_apply, fderiv_apply_self_eq_sum]

/-- Coordinate expression of `hypLaplacian` matching the defining sum over `j : Fin n`. -/
theorem hypLaplacian_eq_sum {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hypLaplacian u x =
      (1 - ‖x‖ ^ 2) ^ 2 * InnerProductSpace.laplacianWithin u (Metric.ball 0 1) x +
        2 * ((n : ℝ) - 2) * (1 - ‖x‖ ^ 2) *
          (∑ j : Fin n, x j * fderiv ℝ u x (EuclideanSpace.single j 1)) := by
  rw [hypLaplacian_apply, fderiv_apply_self_eq_sum]

/-- Ambient-Laplacian form of `invLaplacian` at interior points `x ∈ Metric.ball 0 1`. -/
theorem invLaplacian_eq_laplacian {n : ℕ} (ϑ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    invLaplacian ϑ u x =
      (1 - ‖x‖ ^ 2) *
        (((1 - ‖x‖ ^ 2) / 4) * Δ u x + ϑ * (fderiv ℝ u x x) +
          ϑ * ((n : ℝ) / 2 - 1 - ϑ) * u x) := by
  rw [invLaplacian_apply, laplacianWithin_ball_eq_laplacian u hx]

/-- Ambient-Laplacian form of `rescaledInvLaplacian` at interior points `x ∈ Metric.ball 0 1`. -/
theorem rescaledInvLaplacian_eq_laplacian {n : ℕ} (ϑ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    rescaledInvLaplacian ϑ u x =
      ((1 - ‖x‖ ^ 2) / 4) * Δ u x + ϑ * (fderiv ℝ u x x) +
        ϑ * ((n : ℝ) / 2 - 1 - ϑ) * u x := by
  rw [rescaledInvLaplacian_apply, laplacianWithin_ball_eq_laplacian u hx]

/-- Locality of `invLaplacian` with respect to equality on the open unit ball
`Metric.ball 0 1`. -/
theorem invLaplacian_congr_ball {n : ℕ} (ϑ : ℝ) {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : Set.EqOn u₁ u₂ (Metric.ball 0 1)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) :
    invLaplacian ϑ u₁ x = invLaplacian ϑ u₂ x := by
  have hev : u₁ =ᶠ[𝓝 x] u₂ := Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) h
  rw [invLaplacian_eq_laplacian ϑ u₁ hx, invLaplacian_eq_laplacian ϑ u₂ hx,
    (InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds, hev.fderiv_eq, h hx]

/-- The invariant Laplacian of the zero function vanishes identically. -/
theorem invLaplacian_zero_fun {n : ℕ} (ϑ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    invLaplacian ϑ (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
  have hlap : InnerProductSpace.laplacianWithin (0 : EuclideanSpace ℝ (Fin n) → ℝ)
      (Metric.ball 0 1) x = 0 := by
    rw [InnerProductSpace.laplacianWithin,
      InnerProductSpace.canonicalCovariantTensor_eq_sum _
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))),
      map_sum]
    simp [tensorIteratedFDerivWithinTwo, bilinearIteratedFDerivWithinTwo]
  simp [hlap]

/-- Negation commutes with `invLaplacian` on `Metric.ball 0 1`. -/
theorem invLaplacian_neg {n : ℕ} (ϑ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    invLaplacian ϑ (-u) x = -invLaplacian ϑ u x := by
  rw [invLaplacian_eq_laplacian ϑ (-u) hx, invLaplacian_eq_laplacian ϑ u hx,
    congrFun InnerProductSpace.laplacian_neg x, Pi.neg_apply, fderiv_neg,
    neg_apply, Pi.neg_apply]
  ring

/-- Addition commutes with `invLaplacian` for `C²` functions on `Metric.ball 0 1`. -/
theorem invLaplacian_add {n : ℕ} (ϑ : ℝ) {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu₁ : ContDiffAt ℝ 2 u₁ x) (hu₂ : ContDiffAt ℝ 2 u₂ x)
    (hx : x ∈ Metric.ball 0 1) :
    invLaplacian ϑ (u₁ + u₂) x = invLaplacian ϑ u₁ x + invLaplacian ϑ u₂ x := by
  have hd₁ : DifferentiableAt ℝ u₁ x := hu₁.differentiableAt two_ne_zero
  have hd₂ : DifferentiableAt ℝ u₂ x := hu₂.differentiableAt two_ne_zero
  rw [invLaplacian_eq_laplacian ϑ (u₁ + u₂) hx, invLaplacian_eq_laplacian ϑ u₁ hx,
    invLaplacian_eq_laplacian ϑ u₂ hx, hu₁.laplacian_add hu₂, fderiv_add hd₁ hd₂,
    add_apply, Pi.add_apply]
  ring

/-- Subtraction commutes with `invLaplacian` for `C²` functions on `Metric.ball 0 1`. -/
theorem invLaplacian_sub {n : ℕ} (ϑ : ℝ) {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu₁ : ContDiffAt ℝ 2 u₁ x) (hu₂ : ContDiffAt ℝ 2 u₂ x)
    (hx : x ∈ Metric.ball 0 1) :
    invLaplacian ϑ (u₁ - u₂) x = invLaplacian ϑ u₁ x - invLaplacian ϑ u₂ x := by
  have hd₁ : DifferentiableAt ℝ u₁ x := hu₁.differentiableAt two_ne_zero
  have hd₂ : DifferentiableAt ℝ u₂ x := hu₂.differentiableAt two_ne_zero
  rw [invLaplacian_eq_laplacian ϑ (u₁ - u₂) hx, invLaplacian_eq_laplacian ϑ u₁ hx,
    invLaplacian_eq_laplacian ϑ u₂ hx, hu₁.laplacian_sub hu₂, fderiv_sub hd₁ hd₂,
    sub_apply, Pi.sub_apply]
  ring

/-- Scalar multiplication commutes with `invLaplacian` for `C²` functions on `Metric.ball 0 1`. -/
theorem invLaplacian_const_smul {n : ℕ} (ϑ c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hx : x ∈ Metric.ball 0 1) :
    invLaplacian ϑ (c • u) x = c * invLaplacian ϑ u x := by
  rw [invLaplacian_eq_laplacian ϑ (c • u) hx, invLaplacian_eq_laplacian ϑ u hx,
    InnerProductSpace.laplacian_smul c hu, fderiv_const_smul (hu.differentiableAt two_ne_zero),
    smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-! ### Classical Dirichlet problem solution predicate -/

/-- Classical solution predicate for the Dirichlet problem `Δ_ϑ u = 0` in `𝔹ⁿ` with boundary
values `u = φ` on `𝕊ⁿ⁻¹` and regularity `u ∈ C(𝔹̄ⁿ) ∩ C²(𝔹ⁿ)`. -/
def IsInvHarmonicDirichletSol {n : ℕ} (ϑ : ℝ)
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContinuousOn u (Metric.closedBall 0 1) ∧
    ContDiffOn ℝ 2 u (Metric.ball 0 1) ∧
    (∀ x ∈ Metric.ball 0 1, invLaplacian ϑ u x = 0) ∧
    (∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ = φ ζ)

/-- Unapplied definitional unfolding of `IsInvHarmonicDirichletSol`. -/
theorem isInvHarmonicDirichletSol_def {n : ℕ} (ϑ : ℝ)
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    IsInvHarmonicDirichletSol ϑ φ = fun u ↦
      ContinuousOn u (Metric.closedBall 0 1) ∧
        ContDiffOn ℝ 2 u (Metric.ball 0 1) ∧
        (∀ x ∈ Metric.ball 0 1, invLaplacian ϑ u x = 0) ∧
        (∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ = φ ζ) := by
  rfl

/-- Equivalence unfolding `IsInvHarmonicDirichletSol ϑ φ u` into its four defining conditions. -/
@[simp]
theorem isInvHarmonicDirichletSol_iff {n : ℕ} (ϑ : ℝ)
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsInvHarmonicDirichletSol ϑ φ u ↔
      ContinuousOn u (Metric.closedBall 0 1) ∧
        ContDiffOn ℝ 2 u (Metric.ball 0 1) ∧
        (∀ x ∈ Metric.ball 0 1, invLaplacian ϑ u x = 0) ∧
        (∀ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ = φ ζ) := by
  rfl

/-- A Dirichlet solution is continuous on the closed unit ball `Metric.closedBall 0 1`. -/
theorem IsInvHarmonicDirichletSol.continuousOn {n : ℕ} {ϑ : ℝ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsInvHarmonicDirichletSol ϑ φ u) :
    ContinuousOn u (Metric.closedBall 0 1) :=
  hu.1

/-- A Dirichlet solution is `C²` on the open unit ball `Metric.ball 0 1`. -/
theorem IsInvHarmonicDirichletSol.contDiffOn {n : ℕ} {ϑ : ℝ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsInvHarmonicDirichletSol ϑ φ u) :
    ContDiffOn ℝ 2 u (Metric.ball 0 1) :=
  hu.2.1

/-- A Dirichlet solution satisfies `invLaplacian ϑ u x = 0` at every `x ∈ Metric.ball 0 1`. -/
theorem IsInvHarmonicDirichletSol.invLaplacian_eq_zero {n : ℕ} {ϑ : ℝ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsInvHarmonicDirichletSol ϑ φ u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    invLaplacian ϑ u x = 0 :=
  hu.2.2.1 x hx

/-- A Dirichlet solution agrees with the prescribed boundary data `φ` on `Metric.sphere 0 1`. -/
theorem IsInvHarmonicDirichletSol.eq_on_sphere {n : ℕ} {ϑ : ℝ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsInvHarmonicDirichletSol ϑ φ u)
    (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    u ζ = φ ζ :=
  hu.2.2.2 ζ

/-- The zero function solves the homogeneous `Δ_ϑ`-Dirichlet problem. -/
theorem isInvHarmonicDirichletSol_zero {n : ℕ} (ϑ : ℝ) :
    IsInvHarmonicDirichletSol ϑ (0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) 0 :=
  ⟨continuousOn_const, contDiffOn_const, fun x _ ↦ invLaplacian_zero_fun ϑ x, fun _ ↦ rfl⟩

/-- Negating a `Δ_ϑ`-Dirichlet solution negates its boundary data. -/
theorem IsInvHarmonicDirichletSol.neg {n : ℕ} {ϑ : ℝ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsInvHarmonicDirichletSol ϑ φ u) :
    IsInvHarmonicDirichletSol ϑ (-φ) (-u) :=
  ⟨hu.1.neg, hu.2.1.neg,
    fun x hx ↦ by rw [invLaplacian_neg ϑ u hx, hu.2.2.1 x hx, neg_zero],
    fun ζ ↦ congrArg Neg.neg (hu.2.2.2 ζ)⟩

/-- Subtracting two `Δ_ϑ`-Dirichlet solutions subtracts their boundary data. -/
theorem IsInvHarmonicDirichletSol.sub {n : ℕ} {ϑ : ℝ}
    {φ₁ φ₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : IsInvHarmonicDirichletSol ϑ φ₁ u₁) (hu₂ : IsInvHarmonicDirichletSol ϑ φ₂ u₂) :
    IsInvHarmonicDirichletSol ϑ (φ₁ - φ₂) (u₁ - u₂) :=
  ⟨hu₁.1.sub hu₂.1, hu₁.2.1.sub hu₂.2.1,
    fun x hx ↦ by
      have hc₁ := hu₁.2.1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
      have hc₂ := hu₂.2.1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
      rw [invLaplacian_sub ϑ hc₁ hc₂ hx, hu₁.2.2.1 x hx, hu₂.2.2.1 x hx, sub_zero],
    fun ζ ↦ by simp [hu₁.2.2.2 ζ, hu₂.2.2.2 ζ]⟩

/-! ### Special cases `ϑ = 0` (Euclidean Laplacian) and `ϑ = n / 2 - 1` (hyperbolic Laplacian) -/

/-- At `ϑ = 0`, the invariant Laplacian reduces to `((1 - ‖x‖²)² / 4) Δ`. -/
theorem invLaplacian_zero {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    invLaplacian 0 u x =
      ((1 - ‖x‖ ^ 2) ^ 2 / 4) * InnerProductSpace.laplacianWithin u (Metric.ball 0 1) x := by
  simp
  ring

/-- On the open unit ball `Metric.ball 0 1`, `Δ_0 u(x) = 0` is equivalent to `Δ u(x) = 0`. -/
theorem invLaplacian_zero_eq_zero_iff {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    invLaplacian 0 u x = 0 ↔ InnerProductSpace.laplacianWithin u (Metric.ball 0 1) x = 0 := by
  rw [invLaplacian_zero, mul_eq_zero]
  have hpos : 0 < (1 - ‖x‖ ^ 2) ^ 2 / 4 := by
    have h1 := one_sub_norm_sq_pos_of_mem_ball hx
    positivity
  exact or_iff_right hpos.ne'

/-- At `ϑ = n / 2 - 1`, the invariant Laplacian reduces to `(1 / 4) Δ_h`. -/
theorem invLaplacian_half_sub_one {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    invLaplacian ((n : ℝ) / 2 - 1) u x = (1 / 4 : ℝ) * hypLaplacian u x := by
  simp
  ring

/-- Vanishing of `Δ_{n/2 - 1} u` is equivalent to vanishing of the hyperbolic Laplacian
`Δ_h u`. -/
theorem invLaplacian_half_sub_one_eq_zero_iff {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    invLaplacian ((n : ℝ) / 2 - 1) u x = 0 ↔ hypLaplacian u x = 0 := by
  rw [invLaplacian_half_sub_one, mul_eq_zero]
  norm_num

/-! ### Orthogonal (`LinearIsometryEquiv`) invariance -/

/-- Orthogonal transformations commute with `laplacianWithin` on `Metric.ball 0 1`. -/
theorem laplacianWithin_comp_linearIsometryEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) :
    InnerProductSpace.laplacianWithin (u ∘ T) (Metric.ball 0 1) x =
      InnerProductSpace.laplacianWithin u (Metric.ball 0 1) (T x) := by
  have hTx : T x ∈ Metric.ball 0 1 := by simpa using hx
  rw [laplacianWithin_ball_eq_laplacian (u ∘ T) hx, laplacianWithin_ball_eq_laplacian u hTx]
  exact congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right T u) x

/-- Orthogonal transformations intertwine directional Fréchet derivatives. -/
theorem fderiv_comp_linearIsometryEquiv_apply {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (u ∘ T) x v = fderiv ℝ u (T x) (T v) := by
  have hcomp :
      fderiv ℝ (u ∘ T.toContinuousLinearEquiv) x =
        (fderiv ℝ u (T x)).comp T.toContinuousLinearEquiv.toContinuousLinearMap :=
    T.toContinuousLinearEquiv.comp_right_fderiv
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) hcomp

/-- Orthogonal invariance of the Möbius-invariant Laplacian `Δ_ϑ` on `Metric.ball 0 1`. -/
theorem invLaplacian_comp_linearIsometryEquiv {n : ℕ} (ϑ : ℝ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) :
    invLaplacian ϑ (u ∘ T) x = invLaplacian ϑ u (T x) := by
  simp only [invLaplacian_apply, Function.comp_apply, T.norm_map,
    laplacianWithin_comp_linearIsometryEquiv T u hx,
    fderiv_comp_linearIsometryEquiv_apply T u x x]

/-- Orthogonal invariance of the hyperbolic Laplacian `Δ_h` on `Metric.ball 0 1`. -/
theorem hypLaplacian_comp_linearIsometryEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) :
    hypLaplacian (u ∘ T) x = hypLaplacian u (T x) := by
  simp only [hypLaplacian_apply, T.norm_map, laplacianWithin_comp_linearIsometryEquiv T u hx,
    fderiv_comp_linearIsometryEquiv_apply T u x x]

private theorem isInvHarmonicDirichletSol_comp_of_sol {n : ℕ} (ϑ : ℝ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsInvHarmonicDirichletSol ϑ φ u) :
    IsInvHarmonicDirichletSol ϑ
      (φ ∘ Subtype.map T (fun y hy ↦ by simpa using hy)) (u ∘ T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hu.1.comp T.continuous.continuousOn fun x hx ↦ by simpa using hx
  · exact hu.2.1.comp T.contDiff.contDiffOn fun x hx ↦ by simpa using hx
  · intro x hx
    rw [invLaplacian_comp_linearIsometryEquiv ϑ T u hx]
    exact hu.2.2.1 (T x) (by simpa using hx)
  · intro ζ
    exact hu.2.2.2 ⟨T ζ, by simp⟩

/-- Orthogonal invariance of the Dirichlet boundary value problem for `Δ_ϑ`. -/
theorem isInvHarmonicDirichletSol_comp_linearIsometryEquiv {n : ℕ} (ϑ : ℝ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsInvHarmonicDirichletSol ϑ
        (φ ∘ Subtype.map T (fun y hy ↦ by simpa using hy)) (u ∘ T) ↔
      IsInvHarmonicDirichletSol ϑ φ u := by
  constructor
  · intro hcomp
    have hback := isInvHarmonicDirichletSol_comp_of_sol ϑ T.symm hcomp
    convert hback using 1
    · funext ζ
      simp [Subtype.map]
    · funext x
      simp
  · exact isInvHarmonicDirichletSol_comp_of_sol ϑ T

/-! ### Ground-state gauge transformation and elliptic maximum principle -/

/-- Product-rule gauge identity for `invLaplacian`: subtracting `v(x) Δ_ϑ h(x)` from
`Δ_ϑ (h · v)(x)` cancels the zeroth-order potential term identically, leaving a pure
second-order drift-diffusion operator on `v`. -/
theorem invLaplacian_mul_sub_mul_invLaplacian {n : ℕ} (ϑ : ℝ)
    {h v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hh : ContDiffAt ℝ 2 h x) (hv : ContDiffAt ℝ 2 v x) (hx : x ∈ Metric.ball 0 1) :
    invLaplacian ϑ (h * v) x - v x * invLaplacian ϑ h x =
      ((1 - ‖x‖ ^ 2) ^ 2 / 4) * h x * Δ v x +
        ((1 - ‖x‖ ^ 2) ^ 2 / 2) * fderiv ℝ v x (∇ h x) +
        (1 - ‖x‖ ^ 2) * ϑ * h x * fderiv ℝ v x x := by
  have hhd : DifferentiableAt ℝ h x := hh.differentiableAt two_ne_zero
  have hvd : DifferentiableAt ℝ v x := hv.differentiableAt two_ne_zero
  have hgrad : ⟪∇ h x, ∇ v x⟫_ℝ = fderiv ℝ v x (∇ h x) := by
    rw [real_inner_comm, inner_gradient_left]
  have hprod : h * v = fun y ↦ h y * v y := rfl
  rw [invLaplacian_eq_laplacian ϑ (h * v) hx, invLaplacian_eq_laplacian ϑ h hx,
    hprod, hh.laplacian_fun_mul hv, hgrad, fderiv_fun_mul hhd hvd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- **Quotient drift-PDE transformation**: if `h` and `w` are `C²` solutions of `Δ_ϑ u = 0` on
`Metric.ball 0 1` with `h(x) ≠ 0`, then `v = w / h` satisfies the pure drift-diffusion PDE
`Δ v(x) + fderiv ℝ v x ((2 / h x) • ∇ h x + (4 ϑ / (1 - ‖x‖²)) • x) = 0` on `Metric.ball 0 1`. -/
theorem quotient_drift_pde_of_invLaplacian_eq_zero {n : ℕ} (ϑ : ℝ)
    {h w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_cd : ContDiffOn ℝ 2 h (Metric.ball 0 1))
    (hh_ne : ∀ x ∈ Metric.ball 0 1, h x ≠ 0)
    (hh_sol : ∀ x ∈ Metric.ball 0 1, invLaplacian ϑ h x = 0)
    (hw_cd : ContDiffOn ℝ 2 w (Metric.ball 0 1))
    (hw_sol : ∀ x ∈ Metric.ball 0 1, invLaplacian ϑ w x = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    Δ (fun y ↦ w y / h y) x +
      fderiv ℝ (fun y ↦ w y / h y) x
        ((2 / h x) • ∇ h x + (4 * ϑ / (1 - ‖x‖ ^ 2)) • x) = 0 := by
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ w y / h y
  have hv_cd : ContDiffOn ℝ 2 v (Metric.ball 0 1) := hw_cd.div hh_cd hh_ne
  have hhx : ContDiffAt ℝ 2 h x := hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hvx : ContDiffAt ℝ 2 v x := hv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hmul_eq : Set.EqOn (h * v) w (Metric.ball 0 1) :=
    fun y hy ↦ mul_div_cancel₀ (w y) (hh_ne y hy)
  have hmul_sol : invLaplacian ϑ (h * v) x = 0 := by
    rw [invLaplacian_congr_ball ϑ hmul_eq hx]
    exact hw_sol x hx
  have hgauge := invLaplacian_mul_sub_mul_invLaplacian ϑ hhx hvx hx
  rw [hmul_sol, hh_sol x hx, mul_zero, sub_zero] at hgauge
  have h1 : 0 < 1 - ‖x‖ ^ 2 := one_sub_norm_sq_pos_of_mem_ball hx
  have h1ne : 1 - ‖x‖ ^ 2 ≠ 0 := h1.ne'
  have hhne : h x ≠ 0 := hh_ne x hx
  have hcoef_ne : ((1 - ‖x‖ ^ 2) ^ 2 / 4) * h x ≠ 0 :=
    mul_ne_zero (div_ne_zero (pow_ne_zero 2 h1ne) (by norm_num)) hhne
  apply mul_left_cancel₀ hcoef_ne
  rw [mul_zero, map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    smul_eq_mul, smul_eq_mul]
  have hcalc :
      ((1 - ‖x‖ ^ 2) ^ 2 / 4) * h x *
          (Δ v x + ((2 / h x) * fderiv ℝ v x (∇ h x) +
            (4 * ϑ / (1 - ‖x‖ ^ 2)) * fderiv ℝ v x x)) =
        ((1 - ‖x‖ ^ 2) ^ 2 / 4) * h x * Δ v x +
          ((1 - ‖x‖ ^ 2) ^ 2 / 2) * fderiv ℝ v x (∇ h x) +
          (1 - ‖x‖ ^ 2) * ϑ * h x * fderiv ℝ v x x := by
    field_simp
    ring
  rw [hcalc, ← hgauge]

/-- On every compact concentric ball `Metric.closedBall 0 r` (`0 < r < 1`), the quotient
`w / h` of two `Δ_ϑ`-harmonic functions (with `h > 0` on `Metric.ball 0 1`) attains its
maximum on the sphere `Metric.sphere 0 r`. -/
theorem div_le_sphere_of_invLaplacian_eq_zero {n : ℕ} (hn : 1 ≤ n) (ϑ : ℝ)
    {h w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_cd : ContDiffOn ℝ 2 h (Metric.ball 0 1))
    (hh_pos : ∀ x ∈ Metric.ball 0 1, 0 < h x)
    (hh_sol : ∀ x ∈ Metric.ball 0 1, invLaplacian ϑ h x = 0)
    (hw_cd : ContDiffOn ℝ 2 w (Metric.ball 0 1))
    (hw_sol : ∀ x ∈ Metric.ball 0 1, invLaplacian ϑ w x = 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ x ∈ Metric.closedBall 0 r, w x / h x ≤ w y / h y := by
  have hfin : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hh_ne : ∀ x ∈ Metric.ball 0 1, h x ≠ 0 := fun x hx ↦ (hh_pos x hx).ne'
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ w y / h y
  set b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (2 / h y) • ∇ h y + (4 * ϑ / (1 - ‖y‖ ^ 2)) • y
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball hr1
  have hv_cd : ContDiffOn ℝ 2 v (Metric.ball 0 1) := hw_cd.div hh_cd hh_ne
  have hfderiv_cont : ContinuousOn (fderiv ℝ h) (Metric.ball 0 1) :=
    (hh_cd.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by norm_num)).continuousOn
  have hgrad_cont : ContinuousOn (fun y ↦ ∇ h y) (Metric.ball 0 1) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      hfderiv_cont
  have hb_cont : ContinuousOn b (Metric.ball 0 1) := by
    have hden : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y‖ ^ 2) (Metric.ball 0 1) :=
      continuousOn_const.sub (continuous_norm.continuousOn.pow 2)
    refine ContinuousOn.add
      ((continuousOn_const.div hh_cd.continuousOn hh_ne).smul hgrad_cont) ?_
    exact ((continuousOn_const (c := 4 * ϑ)).div hden
      fun y hy ↦ (one_sub_norm_sq_pos_of_mem_ball hy).ne').smul continuousOn_id
  obtain ⟨β, hβ⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).exists_bound_of_continuousOn
      (hb_cont.mono hsub)
  obtain ⟨y, hy_fr, hy_max⟩ :=
    TauCeti.exists_mem_frontier_isMaxOn_of_laplacian_add_fderiv_nonneg
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
      ⟨0, Metric.mem_closedBall_self hr0.le⟩
      (hv_cd.continuousOn.mono hsub)
      (fun z hz ↦ hv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub (interior_subset hz))))
      (fun z hz ↦ hβ z (interior_subset hz))
      (fun z hz ↦ by
        have hz_ball : z ∈ Metric.ball 0 1 := hsub (interior_subset hz)
        rw [quotient_drift_pde_of_invLaplacian_eq_zero ϑ hh_cd hh_ne hh_sol hw_cd hw_sol hz_ball])
  rw [frontier_closedBall (0 : EuclideanSpace ℝ (Fin n)) hr0.ne'] at hy_fr
  exact ⟨y, hy_fr, fun x hx ↦ isMaxOn_iff.mp hy_max x hx⟩

/-- If `h` is a `C²` ground state of `Δ_ϑ` on `Metric.ball 0 1` bounded below by a positive
constant `c > 0`, then any Dirichlet solution `w` with zero boundary data vanishes identically
on `Metric.ball 0 1`. -/
theorem eq_zero_of_isInvHarmonicDirichletSol_zero_of_bddBelow_groundState {n : ℕ} (hn : 1 ≤ n)
    {ϑ : ℝ} {h w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_cd : ContDiffOn ℝ 2 h (Metric.ball 0 1))
    (hh_low : ∃ c > 0, ∀ x ∈ Metric.ball 0 1, c ≤ h x)
    (hh_sol : ∀ x ∈ Metric.ball 0 1, invLaplacian ϑ h x = 0)
    (hw : IsInvHarmonicDirichletSol ϑ 0 w) :
    ∀ x ∈ Metric.ball 0 1, w x = 0 := by
  obtain ⟨c, hc_pos, hc_le⟩ := hh_low
  have hh_pos : ∀ y ∈ Metric.ball 0 1, 0 < h y := fun y hy ↦ lt_of_lt_of_le hc_pos (hc_le y hy)
  have nonpos_of_sol : ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
      IsInvHarmonicDirichletSol ϑ 0 u → ∀ x ∈ Metric.ball 0 1, u x ≤ 0 := by
    intro u hu x hx
    have hx_pos : 0 < h x := hh_pos x hx
    suffices hdiv : u x / h x ≤ 0 from
      ((div_nonpos_iff.mp hdiv).resolve_left fun ⟨_, hh_nonpos⟩ ↦
        (not_lt_of_ge hh_nonpos) hx_pos).1
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hu_uc : UniformContinuousOn u (Metric.closedBall 0 1) :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).uniformContinuousOn_of_continuous
        hu.1
    rw [Metric.uniformContinuousOn_iff] at hu_uc
    obtain ⟨δ, hδ_pos, hδ⟩ := hu_uc (ε * c) (mul_pos hε hc_pos)
    have hx_norm : ‖x‖ < 1 := by simpa using hx
    set r : ℝ := (max ‖x‖ (1 - min (δ / 2) (1 / 2)) + 1) / 2 with hr_def
    have hr0 : 0 < r := by
      have hmin : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have h1 : (1 / 2 : ℝ) ≤ max ‖x‖ (1 - min (δ / 2) (1 / 2)) :=
        le_trans (by linarith) (le_max_right _ _)
      rw [hr_def]
      linarith
    have hr1 : r < 1 := by
      have hmax : max ‖x‖ (1 - min (δ / 2) (1 / 2)) < 1 :=
        max_lt hx_norm (by linarith [lt_min (half_pos hδ_pos) (by norm_num : (0 : ℝ) < 1 / 2)])
      rw [hr_def]
      linarith
    have hxr : x ∈ Metric.closedBall 0 r := by
      rw [Metric.mem_closedBall, dist_zero_right, hr_def]
      have hle : ‖x‖ ≤ max ‖x‖ (1 - min (δ / 2) (1 / 2)) := le_max_left _ _
      linarith
    have hr_dist : 1 - r < δ := by
      have hge : 1 - min (δ / 2) (1 / 2) ≤ max ‖x‖ (1 - min (δ / 2) (1 / 2)) := le_max_right _ _
      have hmin : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
      rw [hr_def]
      linarith
    obtain ⟨y, hy_sph, hy_max⟩ :=
      div_le_sphere_of_invLaplacian_eq_zero hn ϑ hh_cd hh_pos hh_sol hu.2.1 hu.2.2.1 hr0 hr1
    have hy_norm : ‖y‖ = r := by simpa using hy_sph
    set ζ : EuclideanSpace ℝ (Fin n) := r⁻¹ • y
    have hζ_sph : ζ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr0), hy_norm, inv_mul_cancel₀ hr0.ne']
    have hy_cb : y ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hy_norm]
      exact hr1.le
    have hζ_cb : ζ ∈ Metric.closedBall 0 1 := Metric.sphere_subset_closedBall hζ_sph
    have hdist_yζ : dist y ζ < δ := by
      have hsub_yζ : y - ζ = (1 - r⁻¹) • y := by
        simp [ζ, sub_smul]
      rw [dist_eq_norm, hsub_yζ, norm_smul, Real.norm_eq_abs, hy_norm]
      have hr_inv : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
      rw [abs_of_neg (by linarith), neg_sub, sub_mul, inv_mul_cancel₀ hr0.ne', one_mul]
      exact hr_dist
    have huy_lt : dist (u y) (u ζ) < ε * c := hδ y hy_cb ζ hζ_cb hdist_yζ
    have huζ : u ζ = 0 := hu.2.2.2 ⟨ζ, hζ_sph⟩
    rw [huζ, Real.dist_0_eq_abs] at huy_lt
    have huy_le : u y ≤ ε * c := le_trans (le_abs_self _) huy_lt.le
    have hy_ball : y ∈ Metric.ball 0 1 := by
      rw [Metric.mem_ball, dist_zero_right, hy_norm]
      exact hr1
    have hcy : c ≤ h y := hc_le y hy_ball
    calc u x / h x ≤ u y / h y := hy_max x hxr
      _ ≤ (ε * c) / h y := div_le_div_of_nonneg_right huy_le (hh_pos y hy_ball).le
      _ ≤ (ε * c) / c := div_le_div_of_nonneg_left (mul_pos hε hc_pos).le hc_pos hcy
      _ = ε := mul_div_cancel_right₀ ε hc_pos.ne'
  intro x hx
  have hle1 : w x ≤ 0 := nonpos_of_sol hw x hx
  have hw_neg : IsInvHarmonicDirichletSol ϑ 0 (-w) := by
    simpa using hw.neg
  have hle2 : (-w) x ≤ 0 := nonpos_of_sol hw_neg x hx
  simp only [Pi.neg_apply] at hle2
  linarith

/-- **Ground-state maximum principle for homogeneous Dirichlet solutions.** If `1 ≤ n` and `h` is
a strictly positive continuous ground state on `Metric.closedBall 0 1` solving `Δ_ϑ h = 0` on
`Metric.ball 0 1`, then any solution `w` of the homogeneous Dirichlet problem vanishes on
`Metric.ball 0 1`. -/
theorem eq_zero_of_isInvHarmonicDirichletSol_zero_of_pos_groundState {n : ℕ} (hn : 1 ≤ n)
    {ϑ : ℝ} {h w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_cont : ContinuousOn h (Metric.closedBall 0 1))
    (hh_cd : ContDiffOn ℝ 2 h (Metric.ball 0 1))
    (hh_pos : ∀ x ∈ Metric.closedBall 0 1, 0 < h x)
    (hh_sol : ∀ x ∈ Metric.ball 0 1, invLaplacian ϑ h x = 0)
    (hw : IsInvHarmonicDirichletSol ϑ 0 w) :
    ∀ x ∈ Metric.ball 0 1, w x = 0 := by
  obtain ⟨x₀, hx₀_cb, hx₀_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hh_cont
  refine eq_zero_of_isInvHarmonicDirichletSol_zero_of_bddBelow_groundState hn hh_cd
    ⟨h x₀, hh_pos x₀ hx₀_cb,
      fun x hx ↦ isMinOn_iff.mp hx₀_min x (Metric.ball_subset_closedBall hx)⟩
    hh_sol hw

/-- **Uniqueness of the `Δ_ϑ`-Dirichlet problem given a positive unit ground state.** If the
Dirichlet problem with constant boundary value `1` admits a solution `h` that is strictly
positive on `Metric.ball 0 1`, then any two solutions `u₁, u₂` with the same boundary data `φ`
agree everywhere on `Metric.closedBall 0 1`. -/
theorem isInvHarmonicDirichletSol_unique_of_pos_groundState {n : ℕ} (hn : 1 ≤ n)
    {ϑ : ℝ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : IsInvHarmonicDirichletSol ϑ (fun _ ↦ 1) h)
    (hh_pos : ∀ x ∈ Metric.ball 0 1, 0 < h x)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : IsInvHarmonicDirichletSol ϑ φ u₁) (hu₂ : IsInvHarmonicDirichletSol ϑ φ u₂) :
    ∀ x ∈ Metric.closedBall 0 1, u₁ x = u₂ x := by
  have hh_cb_pos : ∀ x ∈ Metric.closedBall 0 1, 0 < h x := by
    intro x hx
    rcases eq_or_lt_of_le (by simpa using hx : ‖x‖ ≤ 1) with hnorm | hnorm
    · have hsph : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simpa using hnorm
      rw [hh.eq_on_sphere ⟨x, hsph⟩]
      exact zero_lt_one
    · exact hh_pos x (by simpa using hnorm)
  have hsub : IsInvHarmonicDirichletSol ϑ 0 (u₁ - u₂) := by
    simpa [sub_self] using hu₁.sub hu₂
  have hzero_ball :=
    eq_zero_of_isInvHarmonicDirichletSol_zero_of_pos_groundState hn hh.1 hh.2.1 hh_cb_pos hh.2.2.1
      hsub
  intro x hx
  rcases eq_or_lt_of_le (by simpa using hx : ‖x‖ ≤ 1) with hnorm | hnorm
  · have hsph : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simpa using hnorm
    rw [hu₁.eq_on_sphere ⟨x, hsph⟩, hu₂.eq_on_sphere ⟨x, hsph⟩]
  · exact sub_eq_zero.mp (hzero_ball x (by simpa using hnorm))

end Papers.arxiv_2304_07760
