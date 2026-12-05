module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. Dowker, "Note on a numerical equality
   regarding the eta invariant on Berger spheres", arXiv:2307.03100 (v1),
   https://arxiv.org/abs/2307.03100. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import PaperLib.Geometry.Contact.SasakianSphere
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Riemannian and Sasakian Geometry of Berger Spheres

This module develops, under standard Lean axioms, the Riemannian and contact-metric geometry of
Berger deformations on smooth almost contact metric manifolds and odd-dimensional spheres, together
with the explicit Euler-angle coordinate representation on the squashed `3`-sphere.

Given a smooth almost contact metric structure `S = (φ, ξ, η, g)` on a Riemannian manifold `M` and
a real squashing parameter `ρ : ℝ`, the canonical Berger deformation rescales the metric along the
characteristic (Reeb) direction while preserving the metric on the horizontal contact distribution
`ker η`:
`g_ρ(u, v) = ⟪u, v⟫ + ρ η(u) η(v)`.
We establish:
- Symmetry, Reeb-fiber scaling `g_ρ(ξ, ξ) = 1 + ρ`, invariance on `ker η`, `ρ`-independence of
  `g_ρ(φ u, φ v) = ⟪u, v⟫ - η(u) η(v)`, and the orthogonal horizontal-vertical decomposition
  `g_ρ(u, u) = ‖u - η(u) ξ‖² + (1 + ρ) η(u)²`.
- Exact characterizations of positive-definiteness (`ρ > -1`), positive-semidefiniteness
  (`ρ ≥ -1`), sharp Rayleigh quotient bounds, and the extreme oblate adiabatic collapse at
  `ρ = -1`, where the radical of `g_{-1}` is precisely the Reeb line `ℝ ∙ ξ` while `g_{-1}`
  remains strictly positive-definite on `ker η`.
- Smoothness of `p ↦ g_ρ(U p, V p)` for smooth vector fields `U, V`, and the Gram determinant
  `1 + ρ` in any adapted `φ`-orthonormal frame on a `3`-dimensional almost contact metric manifold.
- Specialization to odd-dimensional Berger spheres `S^{2m+1} ⊂ ℝ^{2m+2}` (`m = n - 1` for
  `S^{2n-1}`, `n ≥ 1`) via `TauCeti.Manifold.stdSphereSasakianStructure`.
- Smoothness, global surjectivity, differential non-degeneracy (`sin θ ≠ 0`), Reeb `1`-form
  pullback, and the explicit `3`-dimensional Euler-angle line element
  `4 g_ρ(dF(dθ, dφ, dψ), dF(dθ, dφ, dψ)) = dθ² + sin² θ dφ² + (1 + ρ)(dψ + cos θ dφ)²`.

## Main declarations
- `Papers.«arxiv-2307.03100».bergerMetric`: canonical Reeb-squashed bilinear form on `T_p M`.
- `Papers.«arxiv-2307.03100».bergerMetric_self_eq`,
  `Papers.«arxiv-2307.03100».bergerMetric_pos_def_iff`,
  `Papers.«arxiv-2307.03100».bergerMetric_nonneg_iff`: horizontal-vertical splitting and exact
  Riemannian squashing range `ρ > -1` (`ρ ≥ -1` for semidefiniteness).
- `Papers.«arxiv-2307.03100».bergerMetric_neg_one_self`,
  `Papers.«arxiv-2307.03100».bergerMetric_neg_one_self_eq_zero_iff`,
  `Papers.«arxiv-2307.03100».bergerMetric_neg_one_radical_iff`: extreme oblate collapse at `ρ = -1`.
- `Papers.«arxiv-2307.03100».contMDiff_bergerMetric_apply`: smoothness on smooth vector fields.
- `Papers.«arxiv-2307.03100».bergerSphereMetric`,
  `Papers.«arxiv-2307.03100».bergerSphereMetric_apply_ambient`: Berger metric on odd spheres
  `S^{2m+1} ⊂ ℝ^{2m+2}` and its ambient Euclidean evaluation formula.
- `Papers.«arxiv-2307.03100».eulerSphere3Map`,
  `Papers.«arxiv-2307.03100».contMDiff_eulerSphere3Map`,
  `Papers.«arxiv-2307.03100».stdSphereSasakianStructure_η_mfderiv_eulerSphere3Map`,
  `Papers.«arxiv-2307.03100».four_mul_bergerSphereMetric_eulerSphere3Map_pullback`,
  `Papers.«arxiv-2307.03100».four_mul_bergerSphereMetric_eulerSphere3Map_self`,
  `Papers.«arxiv-2307.03100».bijective_mfderiv_eulerSphere3Map_iff`: smooth Euler-angle
  parametrization of `S³ ⊂ ℝ⁴`, Reeb pullback, `3`-dimensional Berger line element, and chart
  regularity characterization.

## Source correspondence
- `main.tex` (arXiv:2307.03100v1):
  - Section 2, lines 2390–2396, equation `\eql{met3}`: squashing parameter `ρ ≥ -1`, `l₃² = 1 + ρ`,
    and the `3`-dimensional Berger sphere metric `ds² = dθ² + sin² θ dφ² + l₃²(dψ + cos θ dφ)²`
    (with the standard radius-`2` Hopf normalization corresponding to `4 g_ρ` on the unit sphere
    `S³ ⊂ ℝ⁴`).
  - Section 2, line 2401 and Section 4, lines 2448–2451: extreme oblate / adiabatic collapse along
    the Hopf/Reeb circle fibers as `ρ → -1`.
-/

public section

open Bundle Metric Module
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2307_03100

/-! ### 1. Canonical Reeb-Squashed Berger Deformation on Almost Contact Metric Manifolds -/

section AlmostContactBerger

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The canonical Reeb-squashed Berger metric bilinear form on the tangent space `T_p M` of an
almost contact metric manifold `(M, φ, ξ, η, g)` with squashing parameter `ρ : ℝ`, defined by
`g_ρ(u, v) = ⟪u, v⟫ + ρ * (η_p(u) * η_p(v))`. -/
def bergerMetric (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (ρ : ℝ) (p : M) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] ℝ :=
  innerₗ (TangentSpace I p) + ρ • (S.η p).smulRight (S.η p)

/-- Unfolding lemma for `bergerMetric` as a sum of bilinear forms on `TangentSpace I p`. -/
theorem bergerMetric_def (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (ρ : ℝ) (p : M) :
    bergerMetric S ρ p = innerₗ (TangentSpace I p) + ρ • (S.η p).smulRight (S.η p) := by
  rfl

/-- Pointwise evaluation formula `g_ρ(u, v) = ⟪u, v⟫ + ρ * (η_p u * η_p v)`. -/
@[simp, grind =]
theorem bergerMetric_apply (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (ρ : ℝ) (p : M)
    (u v : TangentSpace I p) :
    bergerMetric S ρ p u v = inner ℝ u v + ρ * (S.η p u * S.η p v) := by
  rfl

/-- Symmetry of the Berger bilinear form: `g_ρ(u, v) = g_ρ(v, u)`. -/
theorem bergerMetric_symm (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (ρ : ℝ) (p : M)
    (u v : TangentSpace I p) :
    bergerMetric S ρ p u v = bergerMetric S ρ p v u := by
  rw [bergerMetric_apply, bergerMetric_apply, real_inner_comm, mul_comm (S.η p u)]

/-- The Berger bilinear form `bergerMetric S ρ p` is symmetric as a `LinearMap.BilinForm`. -/
theorem bergerMetric_isSymm (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (ρ : ℝ)
    (p : M) : (bergerMetric S ρ p).IsSymm :=
  ⟨bergerMetric_symm S ρ p⟩

/-- At squashing parameter `ρ = 0`, `bergerMetric` coincides with the underlying Riemannian inner
product `innerₗ (TangentSpace I p)`. -/
@[simp, grind =]
theorem bergerMetric_zero_rho (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (p : M) :
    bergerMetric S 0 p = innerₗ (TangentSpace I p) := by
  ext u v
  simp

/-- Pointwise evaluation of `bergerMetric` at `ρ = 0` recovers `⟪u, v⟫`. -/
@[grind =]
theorem bergerMetric_zero_rho_apply (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (p : M)
    (u v : TangentSpace I p) :
    bergerMetric S 0 p u v = inner ℝ u v := by
  simp

/-- Affine dependence of `bergerMetric` on the squashing parameter `ρ`. -/
theorem bergerMetric_add_rho (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (ρ₁ ρ₂ : ℝ)
    (p : M) (u v : TangentSpace I p) :
    bergerMetric S (ρ₁ + ρ₂) p u v =
      bergerMetric S ρ₁ p u v + ρ₂ * (S.η p u * S.η p v) := by
  simp only [bergerMetric_apply]
  ring

/-- Evaluating `bergerMetric` on the Reeb vector `ξ_p` in the left slot scales `η_p(v)` by
`1 + ρ`. -/
theorem bergerMetric_ξ_left (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (ρ : ℝ) (p : M)
    (v : TangentSpace I p) :
    bergerMetric S ρ p (S.ξ p) v = (1 + ρ) * S.η p v := by
  rw [bergerMetric_apply, S.inner_ξ_left, S.η_ξ]
  ring

/-- Evaluating `bergerMetric` on the Reeb vector `ξ_p` in the right slot scales `η_p(u)` by
`1 + ρ`. -/
theorem bergerMetric_ξ_right (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (ρ : ℝ) (p : M)
    (u : TangentSpace I p) :
    bergerMetric S ρ p u (S.ξ p) = (1 + ρ) * S.η p u := by
  rw [bergerMetric_symm, bergerMetric_ξ_left]

/-- Squared Berger length of the characteristic Reeb vector: `g_ρ(ξ_p, ξ_p) = 1 + ρ`. -/
@[grind =]
theorem bergerMetric_ξ_self (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (ρ : ℝ)
    (p : M) : bergerMetric S ρ p (S.ξ p) (S.ξ p) = 1 + ρ := by
  rw [bergerMetric_ξ_left, S.η_ξ, mul_one]

/-- When the left vector lies in the contact hyperplane `ker η_p`, the Berger metric agrees
unaltered with the ambient Riemannian inner product `⟪u, v⟫`. -/
theorem bergerMetric_of_mem_ker_left (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (ρ : ℝ) (p : M) {u : TangentSpace I p} (hu : u ∈ LinearMap.ker (S.η p))
    (v : TangentSpace I p) :
    bergerMetric S ρ p u v = inner ℝ u v := by
  rw [bergerMetric_apply, LinearMap.mem_ker.mp hu, zero_mul, mul_zero, add_zero]

/-- When the right vector lies in the contact hyperplane `ker η_p`, the Berger metric agrees
unaltered with the ambient Riemannian inner product `⟪u, v⟫`. -/
theorem bergerMetric_of_mem_ker_right (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (ρ : ℝ) (p : M) (u : TangentSpace I p) {v : TangentSpace I p}
    (hv : v ∈ LinearMap.ker (S.η p)) :
    bergerMetric S ρ p u v = inner ℝ u v := by
  rw [bergerMetric_symm, bergerMetric_of_mem_ker_left S ρ p hv u, real_inner_comm]

/-- The contact hyperplane `ker η_p` and the Reeb vector `ξ_p` remain `bergerMetric`-orthogonal
for every squashing parameter `ρ : ℝ`. -/
theorem bergerMetric_ξ_right_of_mem_ker (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (ρ : ℝ) (p : M) {u : TangentSpace I p} (hu : u ∈ LinearMap.ker (S.η p)) :
    bergerMetric S ρ p u (S.ξ p) = 0 := by
  rw [bergerMetric_ξ_right, LinearMap.mem_ker.mp hu, mul_zero]

/-- Evaluating `bergerMetric` on `φ_p u` on the left reduces to `⟪φ_p u, v⟫`, independent of `ρ`. -/
theorem bergerMetric_φ_left (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (ρ : ℝ) (p : M)
    (u v : TangentSpace I p) :
    bergerMetric S ρ p (S.φ p u) v = inner ℝ (S.φ p u) v := by
  rw [bergerMetric_apply, S.η_φ, zero_mul, mul_zero, add_zero]

/-- Evaluating `bergerMetric` on `φ_p v` on the right reduces to `⟪u, φ_p v⟫`, independent of
`ρ`. -/
theorem bergerMetric_φ_right (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (ρ : ℝ) (p : M)
    (u v : TangentSpace I p) :
    bergerMetric S ρ p u (S.φ p v) = inner ℝ u (S.φ p v) := by
  rw [bergerMetric_apply, S.η_φ, mul_zero, mul_zero, add_zero]

/-- The endomorphism `φ_p` is skew-symmetric with respect to `bergerMetric S ρ p` for all `ρ`. -/
theorem bergerMetric_φ_skew (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (ρ : ℝ) (p : M)
    (u v : TangentSpace I p) :
    bergerMetric S ρ p (S.φ p u) v = -bergerMetric S ρ p u (S.φ p v) := by
  rw [bergerMetric_φ_left, bergerMetric_φ_right, S.inner_φ_left]

/-- Evaluating `bergerMetric` on `(φ_p u, φ_p v)` yields `⟪u, v⟫ - η_p u * η_p v`, completely
independent of the squashing parameter `ρ`. -/
theorem bergerMetric_φ_φ (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (ρ : ℝ) (p : M)
    (u v : TangentSpace I p) :
    bergerMetric S ρ p (S.φ p u) (S.φ p v) = inner ℝ u v - S.η p u * S.η p v := by
  rw [bergerMetric_φ_left, S.inner_φ_φ']

/-- Deformed almost-contact compatibility identity:
`g_ρ(φ u, φ v) = g_ρ(u, v) - (1 + ρ) * (η u * η v)`. -/
theorem bergerMetric_φ_φ_eq_sub (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (ρ : ℝ)
    (p : M) (u v : TangentSpace I p) :
    bergerMetric S ρ p (S.φ p u) (S.φ p v) =
      bergerMetric S ρ p u v - (1 + ρ) * (S.η p u * S.η p v) := by
  rw [bergerMetric_φ_φ, bergerMetric_apply]
  ring

/-- Pythagorean norm identity for the horizontal projection `u - η_p(u) • ξ_p`:
`‖u - η_p(u) • ξ_p‖² = ‖u‖² - η_p(u)²`. -/
theorem norm_sub_η_smul_ξ_sq (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (p : M)
    (u : TangentSpace I p) :
    ‖u - S.η p u • S.ξ p‖ ^ 2 = ‖u‖ ^ 2 - (S.η p u) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, S.inner_ξ_right, S.inner_ξ_left, S.inner_ξ_ξ]
  ring

/-- The horizontal component `u - η_p(u) • ξ_p` and `φ_p u` have equal Riemannian norm. -/
theorem norm_sub_η_smul_ξ_eq_norm_φ (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (p : M)
    (u : TangentSpace I p) :
    ‖u - S.η p u • S.ξ p‖ = ‖S.φ p u‖ := by
  have hsq : ‖u - S.η p u • S.ξ p‖ ^ 2 = ‖S.φ p u‖ ^ 2 := by
    rw [norm_sub_η_smul_ξ_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      S.inner_φ_φ']
    ring
  nlinarith [norm_nonneg (u - S.η p u • S.ξ p), norm_nonneg (S.φ p u)]

/-- Orthogonal horizontal-vertical splitting of the Berger quadratic form:
`g_ρ(u, u) = ‖u - η_p(u) • ξ_p‖² + (1 + ρ) * η_p(u)²`. -/
theorem bergerMetric_self_eq (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (ρ : ℝ) (p : M)
    (u : TangentSpace I p) :
    bergerMetric S ρ p u u = ‖u - S.η p u • S.ξ p‖ ^ 2 + (1 + ρ) * (S.η p u) ^ 2 := by
  rw [norm_sub_η_smul_ξ_sq, ← real_inner_self_eq_norm_sq, bergerMetric_apply]
  ring

/-- Equivalent horizontal-vertical splitting of `g_ρ(u, u)` in terms of `‖φ_p u‖²`:
`g_ρ(u, u) = ‖φ_p u‖² + (1 + ρ) * η_p(u)²`. -/
theorem bergerMetric_self_eq_norm_φ_sq_add (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (ρ : ℝ) (p : M) (u : TangentSpace I p) :
    bergerMetric S ρ p u u = ‖S.φ p u‖ ^ 2 + (1 + ρ) * (S.η p u) ^ 2 := by
  rw [← norm_sub_η_smul_ξ_eq_norm_φ, bergerMetric_self_eq]

/-- Sharp lower Rayleigh bound comparing the Berger quadratic form to the Riemannian norm:
`min 1 (1 + ρ) * ‖u‖² ≤ g_ρ(u, u)`. -/
theorem min_mul_norm_sq_le_bergerMetric_self (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (ρ : ℝ) (p : M) (u : TangentSpace I p) :
    min 1 (1 + ρ) * ‖u‖ ^ 2 ≤ bergerMetric S ρ p u u := by
  have hnorm : ‖u‖ ^ 2 = ‖u - S.η p u • S.ξ p‖ ^ 2 + (S.η p u) ^ 2 := by
    linarith [norm_sub_η_smul_ξ_sq S p u]
  have h1 : min 1 (1 + ρ) * ‖u - S.η p u • S.ξ p‖ ^ 2 ≤ 1 * ‖u - S.η p u • S.ξ p‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min 1 (1 + ρ) * (S.η p u) ^ 2 ≤ (1 + ρ) * (S.η p u) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  rw [hnorm, bergerMetric_self_eq]
  linarith

/-- Sharp upper Rayleigh bound comparing the Berger quadratic form to the Riemannian norm:
`g_ρ(u, u) ≤ max 1 (1 + ρ) * ‖u‖²`. -/
theorem bergerMetric_self_le_max_mul_norm_sq (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (ρ : ℝ) (p : M) (u : TangentSpace I p) :
    bergerMetric S ρ p u u ≤ max 1 (1 + ρ) * ‖u‖ ^ 2 := by
  have hnorm : ‖u‖ ^ 2 = ‖u - S.η p u • S.ξ p‖ ^ 2 + (S.η p u) ^ 2 := by
    linarith [norm_sub_η_smul_ξ_sq S p u]
  have h1 : 1 * ‖u - S.η p u • S.ξ p‖ ^ 2 ≤ max 1 (1 + ρ) * ‖u - S.η p u • S.ξ p‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have h2 : (1 + ρ) * (S.η p u) ^ 2 ≤ max 1 (1 + ρ) * (S.η p u) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  rw [hnorm, bergerMetric_self_eq]
  linarith

/-- In the oblate regime `ρ ≤ 0`, the Berger quadratic form is bounded above by the round/ambient
norm squared `‖u‖²`. -/
theorem bergerMetric_self_le_norm_sq_of_nonpos
    (S : TauCeti.Manifold.AlmostContactMetricStructure I M) {ρ : ℝ} (hρ : ρ ≤ 0) (p : M)
    (u : TangentSpace I p) :
    bergerMetric S ρ p u u ≤ ‖u‖ ^ 2 := by
  have hmax : max 1 (1 + ρ) = 1 := max_eq_left (by linarith)
  simpa [hmax] using bergerMetric_self_le_max_mul_norm_sq S ρ p u

/-- Positive-definiteness characterization: `bergerMetric S ρ p` is strictly positive on all
nonzero tangent vectors at `p` if and only if `-1 < ρ`. -/
theorem bergerMetric_pos_def_iff (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (ρ : ℝ)
    (p : M) :
    (∀ u : TangentSpace I p, u ≠ 0 → 0 < bergerMetric S ρ p u u) ↔ -1 < ρ := by
  refine ⟨fun h ↦ ?_, fun hρ u hu ↦ ?_⟩
  · have hξ : S.ξ p ≠ 0 := (S.toAlmostContact p).ξ_ne_zero
    have hpos := h (S.ξ p) hξ
    rw [bergerMetric_ξ_self] at hpos
    linarith
  · rw [bergerMetric_self_eq]
    by_cases hη : S.η p u = 0
    · have hsub : u - S.η p u • S.ξ p ≠ 0 := by simpa [hη] using hu
      have hpos : 0 < ‖u - S.η p u • S.ξ p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsub)
      have hnonneg : 0 ≤ (1 + ρ) * (S.η p u) ^ 2 := by simp [hη]
      linarith
    · have hpos : 0 < (1 + ρ) * (S.η p u) ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_ne_zero hη)
      have hnonneg : 0 ≤ ‖u - S.η p u • S.ξ p‖ ^ 2 := sq_nonneg _
      linarith

/-- Positive-semidefiniteness characterization: `bergerMetric S ρ p` is nonnegative on all tangent
vectors at `p` if and only if `-1 ≤ ρ`. -/
theorem bergerMetric_nonneg_iff (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (ρ : ℝ)
    (p : M) :
    (∀ u : TangentSpace I p, 0 ≤ bergerMetric S ρ p u u) ↔ -1 ≤ ρ := by
  refine ⟨fun h ↦ ?_, fun hρ u ↦ ?_⟩
  · have hnn := h (S.ξ p)
    rw [bergerMetric_ξ_self] at hnn
    linarith
  · rw [bergerMetric_self_eq]
    have h1 : 0 ≤ 1 + ρ := by linarith
    positivity

/-- For `-1 < ρ`, `bergerMetric S ρ p` endows `TangentSpace I p` with an `InnerProductSpace.Core`
over `ℝ`. -/
@[implicit_reducible]
def bergerMetricInnerProductCore (S : TauCeti.Manifold.AlmostContactMetricStructure I M) {ρ : ℝ}
    (hρ : -1 < ρ) (p : M) : InnerProductSpace.Core ℝ (TangentSpace I p) where
  inner u v := bergerMetric S ρ p u v
  conj_inner_symm u v := by simpa [RCLike.conj_to_real] using bergerMetric_symm S ρ p v u
  re_inner_nonneg u := by simpa using (bergerMetric_nonneg_iff S ρ p).mpr hρ.le u
  add_left u v w := by simp
  smul_left u v r := by simp
  definite u hu := by
    by_contra hne
    exact ((bergerMetric_pos_def_iff S ρ p).mpr hρ u hne).ne' hu

/-- Evaluation of the inner product in `bergerMetricInnerProductCore`. -/
theorem bergerMetricInnerProductCore_inner
    (S : TauCeti.Manifold.AlmostContactMetricStructure I M) {ρ : ℝ} (hρ : -1 < ρ) (p : M)
    (u v : TangentSpace I p) :
    @Inner.inner ℝ _ (bergerMetricInnerProductCore S hρ p).toInner u v =
      bergerMetric S ρ p u v := by
  rfl

/-! #### Extreme Oblate / Adiabatic Collapse at `ρ = -1` -/

/-- At the extreme oblate limit `ρ = -1`, `bergerMetric` equals the horizontal pullback
`⟪φ_p u, φ_p v⟫`. -/
theorem bergerMetric_neg_one_apply_eq_inner_φ
    (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (p : M) (u v : TangentSpace I p) :
    bergerMetric S (-1) p u v = inner ℝ (S.φ p u) (S.φ p v) := by
  rw [S.inner_φ_φ', bergerMetric_apply]
  ring

/-- At `ρ = -1`, the quadratic form `g_{-1}(u, u)` collapses the Reeb component and equals
`‖u - η_p(u) • ξ_p‖²`. -/
theorem bergerMetric_neg_one_self (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (p : M)
    (u : TangentSpace I p) :
    bergerMetric S (-1) p u u = ‖u - S.η p u • S.ξ p‖ ^ 2 := by
  rw [bergerMetric_self_eq]
  ring

/-- Null-cone characterization at `ρ = -1`: a tangent vector `u` has zero `g_{-1}`-length if and
only if `u` lies in the Reeb line `ℝ ∙ ξ_p`. -/
theorem bergerMetric_neg_one_self_eq_zero_iff
    (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (p : M) (u : TangentSpace I p) :
    bergerMetric S (-1) p u u = 0 ↔ u ∈ Submodule.span ℝ {S.ξ p} := by
  rw [bergerMetric_neg_one_apply_eq_inner_φ, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
    norm_eq_zero, ← LinearMap.mem_ker, S.φ_def, S.ξ_def, (S.toAlmostContact p).ker_φ]

/-- Radical characterization at `ρ = -1`: a tangent vector `u` lies in the radical of the
symmetric form `bergerMetric S (-1) p` if and only if `u ∈ ℝ ∙ ξ_p`. -/
theorem bergerMetric_neg_one_radical_iff
    (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (p : M) (u : TangentSpace I p) :
    (∀ v : TangentSpace I p, bergerMetric S (-1) p u v = 0) ↔ u ∈ Submodule.span ℝ {S.ξ p} := by
  refine ⟨fun h ↦ (bergerMetric_neg_one_self_eq_zero_iff S p u).mp (h u), fun hu v ↦ ?_⟩
  rw [Submodule.mem_span_singleton] at hu
  rcases hu with ⟨c, rfl⟩
  rw [bergerMetric_neg_one_apply_eq_inner_φ, map_smul, S.φ_ξ, smul_zero, inner_zero_left]

/-- At the adiabatic collapse point `ρ = -1`, `bergerMetric` remains strictly positive-definite on
the horizontal contact hyperplane `ker η_p`. -/
theorem bergerMetric_neg_one_pos_of_mem_ker
    (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (p : M) {u : TangentSpace I p}
    (hu : u ∈ LinearMap.ker (S.η p)) (hne : u ≠ 0) :
    0 < bergerMetric S (-1) p u u := by
  rw [bergerMetric_of_mem_ker_left S (-1) p hu u]
  exact real_inner_self_pos.mpr hne

/-! #### Smoothness and `3`-Dimensional Adapted-Frame Gram Determinant -/

/-- For any two smooth vector fields `U, V` on a smooth Riemannian almost contact manifold, the
scalar function `p ↦ bergerMetric S ρ p (U p) (V p)` is smooth (`C^∞`). -/
theorem contMDiff_bergerMetric_apply
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (ρ : ℝ)
    {U V : Π p : M, TangentSpace I p} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun p ↦ bergerMetric S ρ p (U p) (V p)) := by
  have hinner : ContMDiff I 𝓘(ℝ) ∞ (fun p ↦ inner ℝ (U p) (V p)) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hU hV
  have hηU : ContMDiff I 𝓘(ℝ) ∞ (fun p ↦ S.η p (U p)) := S.contMDiff_η_apply hU
  have hηV : ContMDiff I 𝓘(ℝ) ∞ (fun p ↦ S.η p (V p)) := S.contMDiff_η_apply hV
  exact hinner.add (contMDiff_const.mul (hηU.mul hηV))

/-- On any `3`-dimensional almost contact metric manifold, each tangent space admits an adapted
`g`-orthonormal basis `{b₀, b₁, b₂}` with `b₂ = ξ_p` in which the Gram matrix of
`bergerMetric S ρ p` is `diag(1, 1, 1 + ρ)` and has determinant `1 + ρ`. -/
theorem exists_phiOrthonormalBasis_det_bergerMetric [FiniteDimensional ℝ E]
    (S : TauCeti.Manifold.AlmostContactMetricStructure I M) (hdim : Module.finrank ℝ E = 3)
    (ρ : ℝ) (p : M) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I p),
      b 2 = S.ξ p ∧
      (∀ i j : Fin 3,
        bergerMetric S ρ p (b i) (b j) =
          if i = j then (if i = 2 then 1 + ρ else 1) else 0) ∧
      Matrix.det (Matrix.of fun i j : Fin 3 ↦ bergerMetric S ρ p (b i) (b j)) = 1 + ρ := by
  obtain ⟨b, hb2, hb0, hb1, _⟩ := S.exists_phiOrthonormalBasis hdim p
  have hη0 : S.η p (b 0) = 0 := by
    have h : b 0 = -S.φ p (b 1) := by rw [hb1, neg_neg]
    rw [h, map_neg, S.η_φ, neg_zero]
  have hη1 : S.η p (b 1) = 0 := by
    rw [← hb0, S.η_φ]
  have hgram : ∀ i j : Fin 3,
      bergerMetric S ρ p (b i) (b j) =
        if i = j then (if i = 2 then 1 + ρ else 1) else 0 := by
    have horth := b.orthonormal
    rw [orthonormal_iff_ite] at horth
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [bergerMetric_apply, horth, hb2, hη0, hη1]
  refine ⟨b, hb2, hgram, ?_⟩
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, hgram]
  norm_num

end AlmostContactBerger

/-! ### 2. Odd-Dimensional Berger Spheres `S^{2m+1} ⊂ ℝ^{2m+2}` -/

section OddBergerSphere

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- The canonical Reeb-squashed Berger metric on the model odd-dimensional unit sphere
`S^{2m+1} ⊂ ℝ^{2m+2}` (modeling `S^{2n-1}` via `m = n - 1` for every `n ≥ 1`), defined as the
Berger deformation of `TauCeti.Manifold.stdSphereSasakianStructure m`. -/
def bergerSphereMetric (m : ℕ) (ρ : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1) :
    TangentSpace (𝓡 (2 * m + 1)) p →ₗ[ℝ] TangentSpace (𝓡 (2 * m + 1)) p →ₗ[ℝ] ℝ :=
  bergerMetric (TauCeti.Manifold.stdSphereSasakianStructure m) ρ p

/-- Unfolding lemma for `bergerSphereMetric`. -/
theorem bergerSphereMetric_def (m : ℕ) (ρ : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1) :
    bergerSphereMetric m ρ p =
      bergerMetric (TauCeti.Manifold.stdSphereSasakianStructure m) ρ p := by
  rfl

/-- Pointwise evaluation formula for `bergerSphereMetric` in terms of the round inner product and
the standard Sasakian contact `1`-form `η`. -/
@[simp, grind =]
theorem bergerSphereMetric_apply (m : ℕ) (ρ : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1)
    (u v : TangentSpace (𝓡 (2 * m + 1)) p) :
    bergerSphereMetric m ρ p u v =
      inner ℝ u v +
        ρ * ((TauCeti.Manifold.stdSphereSasakianStructure m).η p u *
          (TauCeti.Manifold.stdSphereSasakianStructure m).η p v) := by
  rfl

/-- Symmetry of `bergerSphereMetric`. -/
theorem bergerSphereMetric_symm (m : ℕ) (ρ : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1)
    (u v : TangentSpace (𝓡 (2 * m + 1)) p) :
    bergerSphereMetric m ρ p u v = bergerSphereMetric m ρ p v u :=
  bergerMetric_symm (TauCeti.Manifold.stdSphereSasakianStructure m) ρ p u v

/-- At `ρ = 0`, `bergerSphereMetric` recovers the round metric on `S^{2m+1}`. -/
@[simp, grind =]
theorem bergerSphereMetric_zero_rho (m : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1) :
    bergerSphereMetric m 0 p = innerₗ (TangentSpace (𝓡 (2 * m + 1)) p) :=
  bergerMetric_zero_rho (TauCeti.Manifold.stdSphereSasakianStructure m) p

/-- Pointwise evaluation of `bergerSphereMetric` at `ρ = 0` recovers `⟪u, v⟫`. -/
@[grind =]
theorem bergerSphereMetric_zero_rho_apply (m : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1)
    (u v : TangentSpace (𝓡 (2 * m + 1)) p) :
    bergerSphereMetric m 0 p u v = inner ℝ u v :=
  bergerMetric_zero_rho_apply (TauCeti.Manifold.stdSphereSasakianStructure m) p u v

/-- Squared Berger length of the Hopf/Reeb vector field on `S^{2m+1}` equals `1 + ρ`. -/
@[grind =]
theorem bergerSphereMetric_ξ_self (m : ℕ) (ρ : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1) :
    bergerSphereMetric m ρ p
        ((TauCeti.Manifold.stdSphereSasakianStructure m).ξ p)
        ((TauCeti.Manifold.stdSphereSasakianStructure m).ξ p) =
      1 + ρ :=
  bergerMetric_ξ_self (TauCeti.Manifold.stdSphereSasakianStructure m) ρ p

/-- Explicit ambient evaluation formula for `bergerSphereMetric` on `S^{2m+1} ⊂ ℝ^{2m+2}` in terms
of the differential `mvfderiv` of the sphere inclusion and the ambient complex structure
`TauCeti.Manifold.standardComplexStructure m`. -/
theorem bergerSphereMetric_apply_ambient (m : ℕ) (ρ : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1)
    (u v : TangentSpace (𝓡 (2 * m + 1)) p) :
    let dι := mvfderiv (𝓡 (2 * m + 1))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1 →
        EuclideanSpace ℝ (Fin (2 * m + 2))) p
    let J₀ := TauCeti.Manifold.standardComplexStructure m
    bergerSphereMetric m ρ p u v =
      inner ℝ (dι u) (dι v) +
        ρ * (inner ℝ (J₀ (dι u)) (p : EuclideanSpace ℝ (Fin (2 * m + 2))) *
          inner ℝ (J₀ (dι v)) (p : EuclideanSpace ℝ (Fin (2 * m + 2)))) := by
  dsimp only
  rw [bergerSphereMetric_apply, TauCeti.inner_tangentSpace_sphere,
    TauCeti.Manifold.stdSphereSasakianStructure_def,
    TauCeti.Manifold.sphereSasakianStructure_η_apply,
    TauCeti.Manifold.sphereSasakianStructure_η_apply]

/-- Positive-definiteness of `bergerSphereMetric` on `S^{2m+1}` holds if and only if `-1 < ρ`. -/
theorem bergerSphereMetric_pos_def_iff (m : ℕ) (ρ : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1) :
    (∀ u : TangentSpace (𝓡 (2 * m + 1)) p, u ≠ 0 → 0 < bergerSphereMetric m ρ p u u) ↔ -1 < ρ :=
  bergerMetric_pos_def_iff (TauCeti.Manifold.stdSphereSasakianStructure m) ρ p

/-- Nonnegativity of `bergerSphereMetric` on `S^{2m+1}` holds if and only if `-1 ≤ ρ`. -/
theorem bergerSphereMetric_nonneg_iff (m : ℕ) (ρ : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1) :
    (∀ u : TangentSpace (𝓡 (2 * m + 1)) p, 0 ≤ bergerSphereMetric m ρ p u u) ↔ -1 ≤ ρ :=
  bergerMetric_nonneg_iff (TauCeti.Manifold.stdSphereSasakianStructure m) ρ p

/-- At `ρ = -1`, the radical of `bergerSphereMetric` at `p ∈ S^{2m+1}` is precisely the
`1`-dimensional Hopf fiber tangent line spanned by `(stdSphereSasakianStructure m).ξ p`. -/
theorem bergerSphereMetric_neg_one_radical_iff (m : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1)
    (u : TangentSpace (𝓡 (2 * m + 1)) p) :
    (∀ v : TangentSpace (𝓡 (2 * m + 1)) p, bergerSphereMetric m (-1) p u v = 0) ↔
      u ∈ Submodule.span ℝ {(TauCeti.Manifold.stdSphereSasakianStructure m).ξ p} :=
  bergerMetric_neg_one_radical_iff (TauCeti.Manifold.stdSphereSasakianStructure m) p u

/-- Null-vector characterization of `bergerSphereMetric` at `ρ = -1` on `S^{2m+1}`. -/
theorem bergerSphereMetric_neg_one_self_eq_zero_iff (m : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1)
    (u : TangentSpace (𝓡 (2 * m + 1)) p) :
    bergerSphereMetric m (-1) p u u = 0 ↔
      u ∈ Submodule.span ℝ {(TauCeti.Manifold.stdSphereSasakianStructure m).ξ p} :=
  bergerMetric_neg_one_self_eq_zero_iff (TauCeti.Manifold.stdSphereSasakianStructure m) p u

/-- Smoothness of `bergerSphereMetric m ρ` evaluated on smooth vector fields on `S^{2m+1}`. -/
theorem contMDiff_bergerSphereMetric_apply (m : ℕ) (ρ : ℝ)
    {U V : Π p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1,
      TangentSpace (𝓡 (2 * m + 1)) p}
    (hU : ContMDiff (𝓡 (2 * m + 1)) (𝓡 (2 * m + 1)).tangent ∞ (T% U))
    (hV : ContMDiff (𝓡 (2 * m + 1)) (𝓡 (2 * m + 1)).tangent ∞ (T% V)) :
    ContMDiff (𝓡 (2 * m + 1)) 𝓘(ℝ) ∞ (fun p ↦ bergerSphereMetric m ρ p (U p) (V p)) :=
  contMDiff_bergerMetric_apply (TauCeti.Manifold.stdSphereSasakianStructure m) ρ hU hV

end OddBergerSphere

/-! ### 3. Explicit `3`-Dimensional Euler-Angle Parametrization and Line Element -/

section EulerSphere3

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private abbrev R3 := ℝ × ℝ × ℝ
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private def eulerAlphaCLM : R3 →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

private def eulerBetaCLM : R3 →L[ℝ] ℝ :=
  (1 / 2 : ℝ) •
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

private def eulerGammaCLM : R3 →L[ℝ] ℝ :=
  (1 / 2 : ℝ) •
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

private theorem eulerAlphaCLM_apply (q : R3) : eulerAlphaCLM q = q.1 / 2 := by
  simp only [eulerAlphaCLM, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
  ring

private theorem eulerBetaCLM_apply (q : R3) : eulerBetaCLM q = (q.2.2 + q.2.1) / 2 := by
  simp only [eulerBetaCLM, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]
  ring

private theorem eulerGammaCLM_apply (q : R3) : eulerGammaCLM q = (q.2.2 - q.2.1) / 2 := by
  simp only [eulerGammaCLM, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]
  ring

/-- Ambient Euler/Hopf map `ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4)` sending `(θ, φ, ψ)` to
`(cos(θ/2) cos((ψ+φ)/2), cos(θ/2) sin((ψ+φ)/2), sin(θ/2) cos((ψ-φ)/2), sin(θ/2) sin((ψ-φ)/2))`. -/
def eulerSphere3Ambient (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    Real.cos (q.1 / 2) * Real.cos ((q.2.2 + q.2.1) / 2),
    Real.cos (q.1 / 2) * Real.sin ((q.2.2 + q.2.1) / 2),
    Real.sin (q.1 / 2) * Real.cos ((q.2.2 - q.2.1) / 2),
    Real.sin (q.1 / 2) * Real.sin ((q.2.2 - q.2.1) / 2)]

/-- Unfolding lemma for `eulerSphere3Ambient`. -/
theorem eulerSphere3Ambient_def (q : ℝ × ℝ × ℝ) :
    eulerSphere3Ambient q =
      WithLp.toLp 2 ![
        Real.cos (q.1 / 2) * Real.cos ((q.2.2 + q.2.1) / 2),
        Real.cos (q.1 / 2) * Real.sin ((q.2.2 + q.2.1) / 2),
        Real.sin (q.1 / 2) * Real.cos ((q.2.2 - q.2.1) / 2),
        Real.sin (q.1 / 2) * Real.sin ((q.2.2 - q.2.1) / 2)] := by
  rfl

private theorem eulerSphere3Ambient_eq_sum_single (q : R3) :
    eulerSphere3Ambient q =
      (Real.cos (eulerAlphaCLM q) * Real.cos (eulerBetaCLM q)) • EuclideanSpace.single 0 1 +
        (Real.cos (eulerAlphaCLM q) * Real.sin (eulerBetaCLM q)) • EuclideanSpace.single 1 1 +
        (Real.sin (eulerAlphaCLM q) * Real.cos (eulerGammaCLM q)) • EuclideanSpace.single 2 1 +
        (Real.sin (eulerAlphaCLM q) * Real.sin (eulerGammaCLM q)) • EuclideanSpace.single 3 1 := by
  ext i
  rw [eulerAlphaCLM_apply, eulerBetaCLM_apply, eulerGammaCLM_apply]
  fin_cases i <;> simp [eulerSphere3Ambient]

/-- Every image point `eulerSphere3Ambient q` lies on the unit `3`-sphere in `ℝ⁴`. -/
theorem eulerSphere3Ambient_mem_sphere (q : ℝ × ℝ × ℝ) :
    eulerSphere3Ambient q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖eulerSphere3Ambient q‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_four, eulerSphere3Ambient, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    linear_combination
      Real.cos (q.1 / 2) ^ 2 * Real.sin_sq_add_cos_sq ((q.2.2 + q.2.1) / 2) +
        Real.sin (q.1 / 2) ^ 2 * Real.sin_sq_add_cos_sq ((q.2.2 - q.2.1) / 2) +
        Real.sin_sq_add_cos_sq (q.1 / 2)
  nlinarith [norm_nonneg (eulerSphere3Ambient q)]

/-- The Euler/Hopf parametrization `(θ, φ, ψ) ↦ eulerSphere3Map (θ, φ, ψ)` of the unit `3`-sphere
`S³ ⊂ ℝ⁴`. -/
def eulerSphere3Map (q : ℝ × ℝ × ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Set.codRestrict eulerSphere3Ambient (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    eulerSphere3Ambient_mem_sphere q

/-- Unfolding lemma for `eulerSphere3Map`. -/
theorem eulerSphere3Map_def (q : ℝ × ℝ × ℝ) :
    eulerSphere3Map q =
      ⟨eulerSphere3Ambient q, eulerSphere3Ambient_mem_sphere q⟩ := by
  rfl

/-- Coercing `eulerSphere3Map q` to the ambient space `ℝ⁴` yields `eulerSphere3Ambient q`. -/
@[simp, grind =]
theorem coe_eulerSphere3Map (q : ℝ × ℝ × ℝ) :
    (eulerSphere3Map q : EuclideanSpace ℝ (Fin 4)) = eulerSphere3Ambient q := by
  rfl

/-- The ambient Euler map `eulerSphere3Ambient` is smooth (`C^∞`). -/
theorem contDiff_eulerSphere3Ambient : ContDiff ℝ ∞ eulerSphere3Ambient := by
  rw [funext eulerSphere3Ambient_eq_sum_single]
  fun_prop

/-- The Euler/Hopf parametrization `eulerSphere3Map : ℝ × ℝ × ℝ → S³` is smooth (`C^∞`). -/
theorem contMDiff_eulerSphere3Map :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ eulerSphere3Map :=
  contDiff_eulerSphere3Ambient.contMDiff.codRestrict_sphere eulerSphere3Ambient_mem_sphere

/-- The Euler/Hopf parametrization `eulerSphere3Map` is globally surjective onto `S³`. -/
theorem eulerSphere3Map_surjective : Function.Surjective eulerSphere3Map := by
  intro p
  set x : E4 := p.1
  have hx_norm : ∑ i : Fin 4, x i ^ 2 = 1 := by
    have h1 : ‖x‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere p, one_pow]
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using h1
  simp only [Fin.sum_univ_four] at hx_norm
  set z₁ : ℂ := ⟨x 0, x 1⟩
  set z₂ : ℂ := ⟨x 2, x 3⟩
  set r₁ : ℝ := ‖z₁‖
  set r₂ : ℝ := ‖z₂‖
  have hr₁_sq : r₁ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    simpa [r₁, z₁, Complex.normSq_apply, sq] using Complex.sq_norm z₁
  have hr₂_sq : r₂ ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
    simpa [r₂, z₂, Complex.normSq_apply, sq] using Complex.sq_norm z₂
  have hr_sum : r₁ ^ 2 + r₂ ^ 2 = 1 := by linarith
  set w : ℂ := ⟨r₁, r₂⟩
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = r₁ ^ 2 + r₂ ^ 2 := by
      simpa [w, Complex.normSq_apply, sq] using Complex.sq_norm w
    nlinarith [norm_nonneg w]
  set α : ℝ := Complex.arg w
  have hcos_α : Real.cos α = r₁ := by
    have hc := Complex.norm_mul_cos_arg w
    simpa [hw_norm, α, w] using hc
  have hsin_α : Real.sin α = r₂ := by
    have hs := Complex.norm_mul_sin_arg w
    simpa [hw_norm, α, w] using hs
  set β : ℝ := Complex.arg z₁
  set γ : ℝ := Complex.arg z₂
  have hz₁_re : r₁ * Real.cos β = x 0 := Complex.norm_mul_cos_arg z₁
  have hz₁_im : r₁ * Real.sin β = x 1 := Complex.norm_mul_sin_arg z₁
  have hz₂_re : r₂ * Real.cos γ = x 2 := Complex.norm_mul_cos_arg z₂
  have hz₂_im : r₂ * Real.sin γ = x 3 := Complex.norm_mul_sin_arg z₂
  refine ⟨(2 * α, β - γ, β + γ), ?_⟩
  ext i
  have hα : (2 * α) / 2 = α := by ring
  fin_cases i <;>
    simp [eulerSphere3Map, eulerSphere3Ambient, x, hα, hcos_α, hsin_α,
      hz₁_re, hz₁_im, hz₂_re, hz₂_im]

/-! #### Explicit Fréchet and Manifold Differentials of `eulerSphere3Map` -/

private def eulerDeriv0 (q : R3) : R3 →L[ℝ] ℝ :=
  (-Real.sin (eulerAlphaCLM q) * Real.cos (eulerBetaCLM q)) • eulerAlphaCLM +
    (-Real.cos (eulerAlphaCLM q) * Real.sin (eulerBetaCLM q)) • eulerBetaCLM

private def eulerDeriv1 (q : R3) : R3 →L[ℝ] ℝ :=
  (-Real.sin (eulerAlphaCLM q) * Real.sin (eulerBetaCLM q)) • eulerAlphaCLM +
    (Real.cos (eulerAlphaCLM q) * Real.cos (eulerBetaCLM q)) • eulerBetaCLM

private def eulerDeriv2 (q : R3) : R3 →L[ℝ] ℝ :=
  (Real.cos (eulerAlphaCLM q) * Real.cos (eulerGammaCLM q)) • eulerAlphaCLM +
    (-Real.sin (eulerAlphaCLM q) * Real.sin (eulerGammaCLM q)) • eulerGammaCLM

private def eulerDeriv3 (q : R3) : R3 →L[ℝ] ℝ :=
  (Real.cos (eulerAlphaCLM q) * Real.sin (eulerGammaCLM q)) • eulerAlphaCLM +
    (Real.sin (eulerAlphaCLM q) * Real.cos (eulerGammaCLM q)) • eulerGammaCLM

private theorem hasFDerivAt_cos_clm (A : R3 →L[ℝ] ℝ) (q : R3) :
    HasFDerivAt (fun r ↦ Real.cos (A r)) ((-Real.sin (A q)) • A) q :=
  (Real.hasDerivAt_cos (A q)).comp_hasFDerivAt q A.hasFDerivAt

private theorem hasFDerivAt_sin_clm (A : R3 →L[ℝ] ℝ) (q : R3) :
    HasFDerivAt (fun r ↦ Real.sin (A r)) (Real.cos (A q) • A) q :=
  (Real.hasDerivAt_sin (A q)).comp_hasFDerivAt q A.hasFDerivAt

private theorem hasFDerivAt_eulerSphere3Ambient (q : R3) :
    HasFDerivAt eulerSphere3Ambient
      ((eulerDeriv0 q).smulRight (EuclideanSpace.single 0 1) +
        (eulerDeriv1 q).smulRight (EuclideanSpace.single 1 1) +
        (eulerDeriv2 q).smulRight (EuclideanSpace.single 2 1) +
        (eulerDeriv3 q).smulRight (EuclideanSpace.single 3 1)) q := by
  have hc0 : HasFDerivAt (fun r ↦ Real.cos (eulerAlphaCLM r) * Real.cos (eulerBetaCLM r))
      (eulerDeriv0 q) q := by
    convert (hasFDerivAt_cos_clm eulerAlphaCLM q).mul (hasFDerivAt_cos_clm eulerBetaCLM q) using 1
    exact ContinuousLinearMap.ext fun v ↦ by
      simp only [eulerDeriv0, add_apply, smul_apply, smul_eq_mul]
      ring
  have hc1 : HasFDerivAt (fun r ↦ Real.cos (eulerAlphaCLM r) * Real.sin (eulerBetaCLM r))
      (eulerDeriv1 q) q := by
    convert (hasFDerivAt_cos_clm eulerAlphaCLM q).mul (hasFDerivAt_sin_clm eulerBetaCLM q) using 1
    exact ContinuousLinearMap.ext fun v ↦ by
      simp only [eulerDeriv1, add_apply, smul_apply, smul_eq_mul]
      ring
  have hc2 : HasFDerivAt (fun r ↦ Real.sin (eulerAlphaCLM r) * Real.cos (eulerGammaCLM r))
      (eulerDeriv2 q) q := by
    convert (hasFDerivAt_sin_clm eulerAlphaCLM q).mul (hasFDerivAt_cos_clm eulerGammaCLM q) using 1
    exact ContinuousLinearMap.ext fun v ↦ by
      simp only [eulerDeriv2, add_apply, smul_apply, smul_eq_mul]
      ring
  have hc3 : HasFDerivAt (fun r ↦ Real.sin (eulerAlphaCLM r) * Real.sin (eulerGammaCLM r))
      (eulerDeriv3 q) q := by
    convert (hasFDerivAt_sin_clm eulerAlphaCLM q).mul (hasFDerivAt_sin_clm eulerGammaCLM q) using 1
    exact ContinuousLinearMap.ext fun v ↦ by
      simp only [eulerDeriv3, add_apply, smul_apply, smul_eq_mul]
      ring
  rw [funext eulerSphere3Ambient_eq_sum_single]
  exact (((hc0.smul_const (EuclideanSpace.single 0 1)).add
    (hc1.smul_const (EuclideanSpace.single 1 1))).add
    (hc2.smul_const (EuclideanSpace.single 2 1))).add
    (hc3.smul_const (EuclideanSpace.single 3 1))

private theorem mvfderiv_coe_mfderiv_eulerSphere3Map (q v : R3) :
    mvfderiv (𝓡 3) ((↑) : S3 → E4) (eulerSphere3Map q)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) eulerSphere3Map q v) =
      fderiv ℝ eulerSphere3Ambient q v := by
  let v' : TangentSpace 𝓘(ℝ, R3) q := v
  have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (eulerSphere3Map q) :=
    (contMDiff_coe_sphere (m := 1) (eulerSphere3Map q)).mdifferentiableAt one_ne_zero
  have hF : MDifferentiableAt 𝓘(ℝ, R3) (𝓡 3) eulerSphere3Map q :=
    (contMDiff_eulerSphere3Map q).mdifferentiableAt (by simp)
  exact (mvfderiv_comp_apply q hι hF v').symm.trans
    (TauCeti.mvfderiv_eq_fderiv_apply eulerSphere3Ambient q v')

private theorem fderiv_eulerSphere3Ambient_coords (θ φ ψ dθ dφ dψ : ℝ) :
    let w := fderiv ℝ eulerSphere3Ambient (θ, φ, ψ) (dθ, dφ, dψ)
    w 0 = -(1 / 2) * Real.sin (θ / 2) * Real.cos ((ψ + φ) / 2) * dθ -
        (1 / 2) * Real.cos (θ / 2) * Real.sin ((ψ + φ) / 2) * (dψ + dφ) ∧
    w 1 = -(1 / 2) * Real.sin (θ / 2) * Real.sin ((ψ + φ) / 2) * dθ +
        (1 / 2) * Real.cos (θ / 2) * Real.cos ((ψ + φ) / 2) * (dψ + dφ) ∧
    w 2 = (1 / 2) * Real.cos (θ / 2) * Real.cos ((ψ - φ) / 2) * dθ -
        (1 / 2) * Real.sin (θ / 2) * Real.sin ((ψ - φ) / 2) * (dψ - dφ) ∧
    w 3 = (1 / 2) * Real.cos (θ / 2) * Real.sin ((ψ - φ) / 2) * dθ +
        (1 / 2) * Real.sin (θ / 2) * Real.cos ((ψ - φ) / 2) * (dψ - dφ) := by
  dsimp only
  rw [(hasFDerivAt_eulerSphere3Ambient (θ, φ, ψ)).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    eulerDeriv0, eulerDeriv1, eulerDeriv2, eulerDeriv3, smul_apply,
    eulerAlphaCLM_apply, eulerBetaCLM_apply, eulerGammaCLM_apply, smul_eq_mul,
    PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply]
  norm_num
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem inner_standardComplexStructure_one (u v : E4) :
    inner ℝ (TauCeti.Manifold.standardComplexStructure 1 u) v =
      -u 1 * v 0 + u 0 * v 1 - u 3 * v 2 + u 2 * v 3 := by
  have h0 : TauCeti.Manifold.standardComplexStructure 1 u (0 : Fin (2 * 1 + 2)) = -u 1 := by
    rw [TauCeti.Manifold.standardComplexStructure_apply,
      dite_eq_left_of_eq_true (eq_true (by simp))]
    exact neg_inj.mpr (congrArg u (Fin.ext (by simp)))
  have h1 : TauCeti.Manifold.standardComplexStructure 1 u (1 : Fin (2 * 1 + 2)) = u 0 := by
    rw [TauCeti.Manifold.standardComplexStructure_apply,
      dite_eq_right_of_eq_false (eq_false (by simp))]
    exact congrArg u (Fin.ext (by simp))
  have h2 : TauCeti.Manifold.standardComplexStructure 1 u (2 : Fin (2 * 1 + 2)) = -u 3 := by
    rw [TauCeti.Manifold.standardComplexStructure_apply,
      dite_eq_left_of_eq_true (eq_true (by simp))]
    exact neg_inj.mpr (congrArg u (Fin.ext (by simp)))
  have h3 : TauCeti.Manifold.standardComplexStructure 1 u (3 : Fin (2 * 1 + 2)) = u 2 := by
    rw [TauCeti.Manifold.standardComplexStructure_apply,
      dite_eq_right_of_eq_false (eq_false (by simp))]
    exact congrArg u (Fin.ext (by simp))
  let J1u : E4 := TauCeti.Manifold.standardComplexStructure 1 u
  change inner ℝ J1u v = -u 1 * v 0 + u 0 * v 1 - u 3 * v 2 + u 2 * v 3
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four, star_trivial]
  change v 0 * TauCeti.Manifold.standardComplexStructure 1 u (0 : Fin (2 * 1 + 2)) +
      v 1 * TauCeti.Manifold.standardComplexStructure 1 u (1 : Fin (2 * 1 + 2)) +
      v 2 * TauCeti.Manifold.standardComplexStructure 1 u (2 : Fin (2 * 1 + 2)) +
      v 3 * TauCeti.Manifold.standardComplexStructure 1 u (3 : Fin (2 * 1 + 2)) = _
  rw [h0, h1, h2, h3]
  ring

/-- Pullback of the standard Sasakian contact `1`-form `η` on `S³ ⊂ ℝ⁴` along the Euler-angle
parametrization `eulerSphere3Map`:
`η(dF(dθ, dφ, dψ)) = -(dψ + cos θ * dφ) / 2`. -/
theorem stdSphereSasakianStructure_η_mfderiv_eulerSphere3Map (θ φ ψ dθ dφ dψ : ℝ) :
    (TauCeti.Manifold.stdSphereSasakianStructure 1).η (eulerSphere3Map (θ, φ, ψ))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) eulerSphere3Map (θ, φ, ψ) (dθ, dφ, dψ)) =
      -(dψ + Real.cos θ * dφ) / 2 := by
  rw [TauCeti.Manifold.stdSphereSasakianStructure_def,
    TauCeti.Manifold.sphereSasakianStructure_η_apply,
    mvfderiv_coe_mfderiv_eulerSphere3Map (θ, φ, ψ) (dθ, dφ, dψ),
    coe_eulerSphere3Map,
    inner_standardComplexStructure_one]
  obtain ⟨hw0, hw1, hw2, hw3⟩ := fderiv_eulerSphere3Ambient_coords θ φ ψ dθ dφ dψ
  rw [hw0, hw1, hw2, hw3]
  simp only [eulerSphere3Ambient, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hcos_θ : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hcos_θ]
  linear_combination
    -(1 / 2) * Real.cos (θ / 2) ^ 2 * (dψ + dφ) * Real.sin_sq_add_cos_sq ((ψ + φ) / 2) -
      (1 / 2) * Real.sin (θ / 2) ^ 2 * (dψ - dφ) * Real.sin_sq_add_cos_sq ((ψ - φ) / 2) -
      (1 / 2) * dψ * Real.sin_sq_add_cos_sq (θ / 2)

/-- Pullback of `4` times the round Riemannian inner product on `S³ ⊂ ℝ⁴` along `eulerSphere3Map`
evaluated on two Euler tangent vectors `(dθ₁, dφ₁, dψ₁)` and `(dθ₂, dφ₂, dψ₂)`. -/
theorem four_mul_inner_mfderiv_eulerSphere3Map (θ φ ψ dθ₁ dφ₁ dψ₁ dθ₂ dφ₂ dψ₂ : ℝ) :
    let dF := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) eulerSphere3Map (θ, φ, ψ)
    4 * inner ℝ (dF (dθ₁, dφ₁, dψ₁)) (dF (dθ₂, dφ₂, dψ₂)) =
      dθ₁ * dθ₂ + Real.sin θ ^ 2 * (dφ₁ * dφ₂) +
        (dψ₁ + Real.cos θ * dφ₁) * (dψ₂ + Real.cos θ * dφ₂) := by
  dsimp only
  rw [TauCeti.inner_tangentSpace_sphere,
    mvfderiv_coe_mfderiv_eulerSphere3Map (θ, φ, ψ) (dθ₁, dφ₁, dψ₁),
    mvfderiv_coe_mfderiv_eulerSphere3Map (θ, φ, ψ) (dθ₂, dφ₂, dψ₂)]
  obtain ⟨hu0, hu1, hu2, hu3⟩ := fderiv_eulerSphere3Ambient_coords θ φ ψ dθ₁ dφ₁ dψ₁
  obtain ⟨hv0, hv1, hv2, hv3⟩ := fderiv_eulerSphere3Ambient_coords θ φ ψ dθ₂ dφ₂ dψ₂
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four, star_trivial]
  rw [hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3]
  have hcos_θ : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [hsin_sq, hcos_θ]
  linear_combination
    (Real.sin (θ / 2) ^ 2 * dθ₁ * dθ₂ +
        Real.cos (θ / 2) ^ 2 * (dψ₁ + dφ₁) * (dψ₂ + dφ₂)) *
      Real.sin_sq_add_cos_sq ((ψ + φ) / 2) +
    (Real.cos (θ / 2) ^ 2 * dθ₁ * dθ₂ +
        Real.sin (θ / 2) ^ 2 * (dψ₁ - dφ₁) * (dψ₂ - dφ₂)) *
      Real.sin_sq_add_cos_sq ((ψ - φ) / 2) +
    (dθ₁ * dθ₂ + dψ₁ * dψ₂ + dφ₁ * dφ₂) * Real.sin_sq_add_cos_sq (θ / 2)

/-- Pushing forward `(0, 0, -2) = -2 ∂/∂ψ` under `eulerSphere3Map` yields the unit Sasakian Reeb
vector field `ξ` everywhere on `S³`. -/
theorem mfderiv_eulerSphere3Map_reeb (θ φ ψ : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) eulerSphere3Map (θ, φ, ψ) (0, 0, -2) =
      (TauCeti.Manifold.stdSphereSasakianStructure 1).ξ (eulerSphere3Map (θ, φ, ψ)) := by
  let p : S3 := eulerSphere3Map (θ, φ, ψ)
  let u : TangentSpace (𝓡 3) p :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) eulerSphere3Map (θ, φ, ψ) (0, 0, -2)
  let ξ : TangentSpace (𝓡 3) p := (TauCeti.Manifold.stdSphereSasakianStructure 1).ξ p
  have huu : inner ℝ u u = 1 := by
    have h4 := four_mul_inner_mfderiv_eulerSphere3Map θ φ ψ 0 0 (-2) 0 0 (-2)
    dsimp only at h4
    linarith
  have huξ : inner ℝ u ξ = 1 := by
    change inner ℝ u ((TauCeti.Manifold.stdSphereSasakianStructure 1).ξ p) = 1
    rw [(TauCeti.Manifold.stdSphereSasakianStructure 1).inner_ξ_right]
    have hη := stdSphereSasakianStructure_η_mfderiv_eulerSphere3Map θ φ ψ 0 0 (-2)
    linarith
  have hξu : inner ℝ ξ u = 1 := by rw [real_inner_comm, huξ]
  have hξξ : inner ℝ ξ ξ = 1 :=
    (TauCeti.Manifold.stdSphereSasakianStructure 1).inner_ξ_ξ p
  have hdiff : ‖u - ξ‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      huu, huξ, hξu, hξξ]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))

/-- Bilinear Euler-angle pullback formula for the `3`-dimensional Berger metric on `S³ ⊂ ℝ⁴`
(normalized by the Hopf radius factor `4`). -/
theorem four_mul_bergerSphereMetric_eulerSphere3Map_pullback
    (ρ θ φ ψ dθ₁ dφ₁ dψ₁ dθ₂ dφ₂ dψ₂ : ℝ) :
    let dF := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) eulerSphere3Map (θ, φ, ψ)
    4 * bergerSphereMetric 1 ρ (eulerSphere3Map (θ, φ, ψ)) (dF (dθ₁, dφ₁, dψ₁))
        (dF (dθ₂, dφ₂, dψ₂)) =
      dθ₁ * dθ₂ + Real.sin θ ^ 2 * (dφ₁ * dφ₂) +
        (1 + ρ) * ((dψ₁ + Real.cos θ * dφ₁) * (dψ₂ + Real.cos θ * dφ₂)) := by
  dsimp only
  have hround := four_mul_inner_mfderiv_eulerSphere3Map θ φ ψ dθ₁ dφ₁ dψ₁ dθ₂ dφ₂ dψ₂
  dsimp only at hround
  rw [bergerSphereMetric_apply, mul_add, hround,
    stdSphereSasakianStructure_η_mfderiv_eulerSphere3Map,
    stdSphereSasakianStructure_η_mfderiv_eulerSphere3Map]
  ring

/-- Quadratic Euler-angle line-element formula for the `3`-dimensional Berger sphere `S³ ⊂ ℝ⁴`:
`4 * g_ρ(dF(dθ, dφ, dψ), dF(dθ, dφ, dψ)) = dθ² + sin² θ * dφ² + (1 + ρ) * (dψ + cos θ * dφ)²`. -/
theorem four_mul_bergerSphereMetric_eulerSphere3Map_self (ρ θ φ ψ dθ dφ dψ : ℝ) :
    let dF := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) eulerSphere3Map (θ, φ, ψ)
    4 * bergerSphereMetric 1 ρ (eulerSphere3Map (θ, φ, ψ)) (dF (dθ, dφ, dψ)) (dF (dθ, dφ, dψ)) =
      dθ ^ 2 + Real.sin θ ^ 2 * dφ ^ 2 + (1 + ρ) * (dψ + Real.cos θ * dφ) ^ 2 := by
  dsimp only
  have h := four_mul_bergerSphereMetric_eulerSphere3Map_pullback ρ θ φ ψ dθ dφ dψ dθ dφ dψ
  dsimp only at h
  rw [h]
  ring

/-- Euler-angle line-element formula written directly in terms of the Reeb scale factor `l₃`
satisfying `l₃² = 1 + ρ`:
`4 * g_ρ(dF(dθ, dφ, dψ), dF(dθ, dφ, dψ)) = dθ² + sin² θ * dφ² + l₃² * (dψ + cos θ * dφ)²`. -/
theorem four_mul_bergerSphereMetric_eulerSphere3Map_self_of_sq_eq {ρ l₃ : ℝ}
    (hl₃ : l₃ ^ 2 = 1 + ρ) (θ φ ψ dθ dφ dψ : ℝ) :
    let dF := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) eulerSphere3Map (θ, φ, ψ)
    4 * bergerSphereMetric 1 ρ (eulerSphere3Map (θ, φ, ψ)) (dF (dθ, dφ, dψ)) (dF (dθ, dφ, dψ)) =
      dθ ^ 2 + Real.sin θ ^ 2 * dφ ^ 2 + l₃ ^ 2 * (dψ + Real.cos θ * dφ) ^ 2 := by
  dsimp only
  rw [four_mul_bergerSphereMetric_eulerSphere3Map_self, hl₃]

/-! #### Local Coordinate Regularity of `eulerSphere3Map` -/

/-- Exact characterization of when the differential `mfderiv ... eulerSphere3Map (θ, φ, ψ)` is
injective: it is injective if and only if `sin θ ≠ 0`. -/
theorem injective_mfderiv_eulerSphere3Map_iff (θ φ ψ : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) eulerSphere3Map (θ, φ, ψ)) ↔
      Real.sin θ ≠ 0 := by
  set dF := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) eulerSphere3Map (θ, φ, ψ)
  refine ⟨fun hinj hsin ↦ ?_, fun hsin ↦ ?_⟩
  · let v : TangentSpace 𝓘(ℝ, R3) (θ, φ, ψ) := ((0 : ℝ), (1 : ℝ), -Real.cos θ)
    have hv_zero : dF v = 0 := by
      have h4 := four_mul_bergerSphereMetric_eulerSphere3Map_self 0 θ φ ψ 0 1 (-Real.cos θ)
      dsimp only at h4
      rw [bergerSphereMetric_zero_rho_apply, real_inner_self_eq_norm_sq, hsin] at h4
      have hsq : ‖dF v‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hv_eq : v = 0 := hinj (hv_zero.trans dF.map_zero.symm)
    have h10 : (1 : ℝ) = 0 := congrArg (fun x : R3 ↦ x.2.1) hv_eq
    exact one_ne_zero h10
  · intro u₁ u₂ hu
    let w : TangentSpace 𝓘(ℝ, R3) (θ, φ, ψ) := u₁ - u₂
    let dθ : ℝ := w.1
    let dφ : ℝ := w.2.1
    let dψ : ℝ := w.2.2
    have hsub : dF (dθ, dφ, dψ) = 0 := by
      change dF (u₁ - u₂) = 0
      rw [map_sub, hu, sub_self]
    have h4 := four_mul_bergerSphereMetric_eulerSphere3Map_self 0 θ φ ψ dθ dφ dψ
    dsimp only at h4
    rw [hsub, map_zero, mul_zero] at h4
    have hdθ_sq : dθ ^ 2 = 0 := by
      nlinarith [sq_nonneg dθ, sq_nonneg (Real.sin θ * dφ), sq_nonneg (dψ + Real.cos θ * dφ)]
    have hdθ : dθ = 0 := sq_eq_zero_iff.mp hdθ_sq
    have hsin_dφ_sq : (Real.sin θ * dφ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.sin θ * dφ), sq_nonneg (dψ + Real.cos θ * dφ)]
    have hdφ : dφ = 0 :=
      (mul_eq_zero.mp (sq_eq_zero_iff.mp hsin_dφ_sq)).resolve_left hsin
    have hdψ_sq : (dψ + Real.cos θ * dφ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (dψ + Real.cos θ * dφ)]
    have hdψ : dψ = 0 := by
      have h := sq_eq_zero_iff.mp hdψ_sq
      rw [hdφ, mul_zero, add_zero] at h
      exact h
    have hw0 : u₁ - u₂ = 0 := by
      change (dθ, dφ, dψ) = ((0 : ℝ), (0 : ℝ), (0 : ℝ))
      rw [hdθ, hdφ, hdψ]
    exact sub_eq_zero.mp hw0

/-- Exact characterization of when the differential `mfderiv ... eulerSphere3Map (θ, φ, ψ)` is a
linear bijection onto `T_{F(θ, φ, ψ)} S³`: it is bijective if and only if `sin θ ≠ 0`. -/
theorem bijective_mfderiv_eulerSphere3Map_iff (θ φ ψ : ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) eulerSphere3Map (θ, φ, ψ)) ↔
      Real.sin θ ≠ 0 := by
  set dF := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) eulerSphere3Map (θ, φ, ψ)
  have hfin_dom : Module.finrank ℝ (TangentSpace 𝓘(ℝ, R3) (θ, φ, ψ)) = 3 := by
    change Module.finrank ℝ (ℝ × ℝ × ℝ) = 3
    simp [Module.finrank_prod]
  have hfin_cod :
      Module.finrank ℝ (TangentSpace (𝓡 3) (eulerSphere3Map (θ, φ, ψ))) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    simp
  have hbij_iff_inj : Function.Bijective dF ↔ Function.Injective dF := by
    refine ⟨fun h ↦ h.1, fun hinj ↦ ⟨hinj, ?_⟩⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfin_dom.trans hfin_cod.symm)).mp hinj
  rw [hbij_iff_inj, injective_mfderiv_eulerSphere3Map_iff]

/-- On the open Euler coordinate slab `θ ∈ (0, π)`, the differential of `eulerSphere3Map` is
injective. -/
theorem injective_mfderiv_eulerSphere3Map_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (φ ψ : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) eulerSphere3Map (θ, φ, ψ)) :=
  (injective_mfderiv_eulerSphere3Map_iff θ φ ψ).mpr
    (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'

/-- On the open Euler coordinate slab `θ ∈ (0, π)`, the differential of `eulerSphere3Map` is a
bijection onto the tangent space of `S³`, confirming `(θ, φ, ψ)` forms genuine local coordinates
on the Berger `3`-sphere. -/
theorem bijective_mfderiv_eulerSphere3Map_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (φ ψ : ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) eulerSphere3Map (θ, φ, ψ)) :=
  (bijective_mfderiv_eulerSphere3Map_iff θ φ ψ).mpr
    (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'

end EulerSphere3

end Papers.arxiv_2307_03100
