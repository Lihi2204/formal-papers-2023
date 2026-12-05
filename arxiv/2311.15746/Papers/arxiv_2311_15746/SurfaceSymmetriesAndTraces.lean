module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Basalaev, Sergei Agapov, "Dynamics
   in the Kepler problem on the Heisenberg group", arXiv:2311.15746,
   https://arxiv.org/abs/2311.15746, DOI: https://doi.org/10.1007/s13324-024-00921-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15746.SurfaceTopologySphere

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Surface Symmetries, Planar Traces, and Horizontal Transversality

Formalization of the symmetries, `z = 0` conic traces, and horizontal transversality of invariant
surfaces of the Heisenberg Kepler problem:
- **Symmetries**: Reflections in `z = 0`, `θ = θ₀`, `θ = θ₀ + π / 2`, and full `SO(2)` invariance
  for `J = 0` (`H = -k^2 / (2 F₃)`).
- **Planar traces (`z = 0`)**: Rotated ellipse (`H < 0`), parallel lines (`H = 0`) at distance
  `√(F₃ / (2 k))` (with counterexample refuting `√(F₃ / k)`), and rotated hyperbola (`H > 0`).
- **Horizontal transversality**: `dim (ker(dΦ_p) ∩ ker(τ_p)) = 1 ↔ (X Φ(p), Y Φ(p)) ≠ (0, 0)` (and
  `2` at characteristic points), instantiated on the minimum-energy ellipsoid away from its poles.

## Main declarations

- **Symmetries**: `mem_invariantSurfaceCart_neg_z`, `mem_invariantSurfaceCartBounded_neg_z`,
  `mem_invariantSurfaceCyl_neg_z`, `reflAcrossAngle`, `reflAcrossAngle_mem_invariantSurfaceCart`,
  `reflAcrossAngle_perp_mem_invariantSurfaceCart`,
  `reflAcrossAngle_mem_invariantSurfaceCartBounded`,
  `reflAcrossAngle_perp_mem_invariantSurfaceCartBounded`, `mem_invariantSurfaceCyl_refl_theta0`,
  `mem_invariantSurfaceCyl_refl_perp`, `symmRot_mem_invariantSurfaceCart_of_min_energy`,
  `symmRot_mem_invariantSurfaceCartBounded_of_min_energy`, `symmRot_mem_ellipsoid`.
- **Planar traces (`z = 0`)**: `zZero_trace_ellipse_of_neg_energy`,
  `zZero_trace_lines_of_zero_energy`, `zZero_trace_dist_of_zero_energy`,
  `not_zZero_trace_dist_sqrt_F3_div_k`, `zZero_trace_hyperbola_of_pos_energy`.
- **Horizontal transversality**: `finrank_ker_fderiv_inf_ker_tauForm_eq_one_iff`,
  `finrank_ker_fderiv_inf_ker_tauForm_eq_two_of_horiz_zero`, `ellipsoidDefiningFun`,
  `differentiableAt_ellipsoidDefiningFun`, `fderiv_ellipsoidDefiningFun_ne_zero`,
  `ellipsoid_characteristic_points_iff`, `ellipsoid_horizontal_transversal_iff`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 3):
- `\label{ThSurfaceGeometry}` (2): `mem_invariantSurfaceCart_neg_z`,
  `reflAcrossAngle_mem_invariantSurfaceCart`, `reflAcrossAngle_perp_mem_invariantSurfaceCart`,
  `symmRot_mem_invariantSurfaceCartBounded_of_min_energy`, `symmRot_mem_ellipsoid`.
- `\label{ThSurfaceGeometry}` (3): `zZero_trace_ellipse_of_neg_energy`,
  `zZero_trace_lines_of_zero_energy`, `zZero_trace_dist_of_zero_energy`,
  `not_zZero_trace_dist_sqrt_F3_div_k`, `zZero_trace_hyperbola_of_pos_energy`.
- Horizontal transversality (lines 902–906): `finrank_ker_fderiv_inf_ker_tauForm_eq_one_iff`,
  `finrank_ker_fderiv_inf_ker_tauForm_eq_two_of_horiz_zero`,
  `ellipsoid_horizontal_transversal_iff`.

## Formalization Notes

In `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 3):
- Item 3(b) of `\label{ThSurfaceGeometry}` (`H = 0`) states distance `√(F₃ / k)` from the origin;
  the exact Euclidean distance is `√(F₃ / (2 k))` (`zZero_trace_dist_of_zero_energy`,
  `not_zZero_trace_dist_sqrt_F3_div_k`).
-/

@[expose] public section

namespace Papers.arxiv_2311_15746

open Set
open scoped Topology

namespace HeisenbergKepler

/-! ### 1. Symmetries and Planar Traces (`z = 0`) -/

section SymmetriesAndTraces

/-- Reflection in the plane `z = 0` preserves `invariantSurfaceCart k H F₃ θ₀`. -/
theorem mem_invariantSurfaceCart_neg_z (k H F₃ θ₀ x y z : ℝ) :
    (x, y, -z) ∈ invariantSurfaceCart k H F₃ θ₀ ↔ (x, y, z) ∈ invariantSurfaceCart k H F₃ θ₀ := by
  simp only [mem_invariantSurfaceCart_iff, neg_sq]

/-- Reflection in the plane `z = 0` preserves `invariantSurfaceCartBounded k H F₃ θ₀`. -/
theorem mem_invariantSurfaceCartBounded_neg_z (k H F₃ θ₀ x y z : ℝ) :
    (x, y, -z) ∈ invariantSurfaceCartBounded k H F₃ θ₀ ↔
      (x, y, z) ∈ invariantSurfaceCartBounded k H F₃ θ₀ := by
  simp only [mem_invariantSurfaceCartBounded_iff, mem_invariantSurfaceCart_neg_z, rhoSq_def, neg_sq]

/-- Reflection in `z = 0` preserves `invariantSurfaceCyl k H F₃ θ₀`. -/
theorem mem_invariantSurfaceCyl_neg_z (k H F₃ θ₀ r θ z : ℝ) :
    (r, θ, -z) ∈ invariantSurfaceCyl k H F₃ θ₀ ↔ (r, θ, z) ∈ invariantSurfaceCyl k H F₃ θ₀ := by
  simp only [mem_invariantSurfaceCyl_iff, neg_sq]

/-- Reflection across the vertical plane `θ = θ₀` in Cartesian coordinates `ℝ × ℝ × ℝ`:
`(x, y, z) ↦ (x cos(2θ₀) + y sin(2θ₀), x sin(2θ₀) - y cos(2θ₀), z)`. -/
noncomputable def reflAcrossAngle (θ₀ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 * Real.cos (2 * θ₀) + p.2.1 * Real.sin (2 * θ₀),
    p.1 * Real.sin (2 * θ₀) - p.2.1 * Real.cos (2 * θ₀), p.2.2)

lemma reflAcrossAngle_def (θ₀ : ℝ) (p : ℝ × ℝ × ℝ) :
    reflAcrossAngle θ₀ p = (p.1 * Real.cos (2 * θ₀) + p.2.1 * Real.sin (2 * θ₀),
      p.1 * Real.sin (2 * θ₀) - p.2.1 * Real.cos (2 * θ₀), p.2.2) := rfl

private lemma reflAcrossAngle_preserves (θ₀ : ℝ) (p : ℝ × ℝ × ℝ) :
    (reflAcrossAngle θ₀ p).1 ^ 2 + (reflAcrossAngle θ₀ p).2.1 ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 ∧
      rotQuad θ₀ (reflAcrossAngle θ₀ p).1 (reflAcrossAngle θ₀ p).2.1 = rotQuad θ₀ p.1 p.2.1 ∧
      rhoSq (reflAcrossAngle θ₀ p) = rhoSq p := by
  have hcs := Real.cos_sq_add_sin_sq (2 * θ₀)
  have hsum : (reflAcrossAngle θ₀ p).1 ^ 2 + (reflAcrossAngle θ₀ p).2.1 ^ 2 =
      p.1 ^ 2 + p.2.1 ^ 2 := by
    rw [reflAcrossAngle_def]; dsimp only; linear_combination (p.1 ^ 2 + p.2.1 ^ 2) * hcs
  have hrho : rhoSq (reflAcrossAngle θ₀ p) = rhoSq p := by
    rw [rhoSq_def, rhoSq_def]
    have h22 : (reflAcrossAngle θ₀ p).2.2 = p.2.2 := rfl
    rw [hsum, h22]
  refine ⟨hsum, ?_, hrho⟩
  rw [reflAcrossAngle_def, rotQuad_def, rotQuad_def]; dsimp only
  have hid1 : (Real.cos (2 * θ₀) ^ 2 + Real.sin (2 * θ₀) ^ 2) *
      (Real.cos (2 * θ₀) * (p.1 ^ 2 - p.2.1 ^ 2) + 2 * Real.sin (2 * θ₀) * p.1 * p.2.1) =
      Real.cos (2 * θ₀) * ((p.1 * Real.cos (2 * θ₀) + p.2.1 * Real.sin (2 * θ₀)) ^ 2 -
        (p.1 * Real.sin (2 * θ₀) - p.2.1 * Real.cos (2 * θ₀)) ^ 2) +
      2 * Real.sin (2 * θ₀) * (p.1 * Real.cos (2 * θ₀) + p.2.1 * Real.sin (2 * θ₀)) *
        (p.1 * Real.sin (2 * θ₀) - p.2.1 * Real.cos (2 * θ₀)) := by ring
  rw [← hid1, hcs, one_mul]

/-- Reflection across the vertical plane `θ = θ₀` preserves `invariantSurfaceCart k H F₃ θ₀`. -/
theorem reflAcrossAngle_mem_invariantSurfaceCart (k H F₃ θ₀ : ℝ) (p : ℝ × ℝ × ℝ) :
    reflAcrossAngle θ₀ p ∈ invariantSurfaceCart k H F₃ θ₀ ↔
      p ∈ invariantSurfaceCart k H F₃ θ₀ := by
  obtain ⟨hsum, hquad, _⟩ := reflAcrossAngle_preserves θ₀ p
  rw [rotQuad_def, rotQuad_def] at hquad
  rcases p with ⟨x, y, z⟩
  rw [reflAcrossAngle_def] at hsum hquad ⊢; dsimp only at hsum hquad ⊢
  rw [mem_invariantSurfaceCart_iff, mem_invariantSurfaceCart_iff, hsum, hquad]

/-- Reflection across the vertical plane `θ = θ₀ + π / 2` preserves
`invariantSurfaceCart k H F₃ θ₀`. -/
theorem reflAcrossAngle_perp_mem_invariantSurfaceCart (k H F₃ θ₀ : ℝ) (p : ℝ × ℝ × ℝ) :
    reflAcrossAngle (θ₀ + Real.pi / 2) p ∈ invariantSurfaceCart k H F₃ θ₀ ↔
      p ∈ invariantSurfaceCart k H F₃ θ₀ := by
  have heq : reflAcrossAngle (θ₀ + Real.pi / 2) p =
      (-((reflAcrossAngle θ₀ p).1), -((reflAcrossAngle θ₀ p).2.1), p.2.2) := by
    rw [reflAcrossAngle_def, reflAcrossAngle_def,
      show 2 * (θ₀ + Real.pi / 2) = 2 * θ₀ + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi]
    ext <;> simp <;> ring
  rw [heq]
  rcases hp : reflAcrossAngle θ₀ p with ⟨x', y', z'⟩
  have hz' : z' = p.2.2 := by
    simpa [reflAcrossAngle_def] using (congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.2) hp).symm
  refine (Iff.trans ?_ (reflAcrossAngle_mem_invariantSurfaceCart k H F₃ θ₀ p))
  rw [hp, mem_invariantSurfaceCart_iff, mem_invariantSurfaceCart_iff, hz']
  simp only [neg_sq, neg_mul, mul_neg, neg_neg]

/-- Reflection across `θ = θ₀` preserves `invariantSurfaceCartBounded k H F₃ θ₀`. -/
theorem reflAcrossAngle_mem_invariantSurfaceCartBounded (k H F₃ θ₀ : ℝ) (p : ℝ × ℝ × ℝ) :
    reflAcrossAngle θ₀ p ∈ invariantSurfaceCartBounded k H F₃ θ₀ ↔
      p ∈ invariantSurfaceCartBounded k H F₃ θ₀ := by
  have hrho := (reflAcrossAngle_preserves θ₀ p).2.2
  rcases hq : reflAcrossAngle θ₀ p with ⟨x', y', z'⟩
  rcases p with ⟨x, y, z⟩
  rw [mem_invariantSurfaceCartBounded_iff, mem_invariantSurfaceCartBounded_iff,
    ← hq, reflAcrossAngle_mem_invariantSurfaceCart, hrho]

/-- Reflection across `θ = θ₀ + π / 2` preserves `invariantSurfaceCartBounded k H F₃ θ₀`. -/
theorem reflAcrossAngle_perp_mem_invariantSurfaceCartBounded (k H F₃ θ₀ : ℝ) (p : ℝ × ℝ × ℝ) :
    reflAcrossAngle (θ₀ + Real.pi / 2) p ∈ invariantSurfaceCartBounded k H F₃ θ₀ ↔
      p ∈ invariantSurfaceCartBounded k H F₃ θ₀ := by
  have hrho := (reflAcrossAngle_preserves (θ₀ + Real.pi / 2) p).2.2
  rcases hq : reflAcrossAngle (θ₀ + Real.pi / 2) p with ⟨x', y', z'⟩
  rcases p with ⟨x, y, z⟩
  rw [mem_invariantSurfaceCartBounded_iff, mem_invariantSurfaceCartBounded_iff,
    ← hq, reflAcrossAngle_perp_mem_invariantSurfaceCart, hrho]

/-- Cylindrical reflection symmetry `(r, θ, z) ↦ (r, 2θ₀ - θ, z)` in `θ = θ₀`. -/
theorem mem_invariantSurfaceCyl_refl_theta0 (k H F₃ θ₀ r θ z : ℝ) :
    (r, 2 * θ₀ - θ, z) ∈ invariantSurfaceCyl k H F₃ θ₀ ↔
      (r, θ, z) ∈ invariantSurfaceCyl k H F₃ θ₀ := by
  rw [mem_invariantSurfaceCyl_iff, mem_invariantSurfaceCyl_iff,
    show 2 * (2 * θ₀ - θ - θ₀) = -(2 * (θ - θ₀)) by ring, Real.cos_neg]

/-- Cylindrical reflection symmetry `(r, θ, z) ↦ (r, 2θ₀ + π - θ, z)` in `θ = θ₀ + π / 2`. -/
theorem mem_invariantSurfaceCyl_refl_perp (k H F₃ θ₀ r θ z : ℝ) :
    (r, 2 * θ₀ + Real.pi - θ, z) ∈ invariantSurfaceCyl k H F₃ θ₀ ↔
      (r, θ, z) ∈ invariantSurfaceCyl k H F₃ θ₀ := by
  rw [mem_invariantSurfaceCyl_iff, mem_invariantSurfaceCyl_iff,
    show 2 * (2 * θ₀ + Real.pi - θ - θ₀) = -(2 * (θ - θ₀)) + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_neg]

/-- Full `SO(2)` rotational symmetry around `r = 0` when `k^2 + 2 H F₃ = 0` (`J = 0`). -/
theorem symmRot_mem_invariantSurfaceCart_of_min_energy {k H F₃ : ℝ}
    (hJ : k ^ 2 + 2 * H * F₃ = 0) (θ₀ φ : ℝ) (p : ℝ × ℝ × ℝ) :
    Heisenberg.symmRot φ p ∈ invariantSurfaceCart k H F₃ θ₀ ↔
      p ∈ invariantSurfaceCart k H F₃ θ₀ := by
  rw [Heisenberg.symmRot_def]; rcases p with ⟨x, y, z⟩; dsimp only
  rw [mem_invariantSurfaceCart_iff, mem_invariantSurfaceCart_iff, hJ, Real.sqrt_zero]
  have hxy : (Real.cos φ * x - Real.sin φ * y) ^ 2 +
      (Real.sin φ * x + Real.cos φ * y) ^ 2 = x ^ 2 + y ^ 2 := by
    linear_combination (x ^ 2 + y ^ 2) * Real.cos_sq_add_sin_sq φ
  simp only [zero_mul, sub_zero, hxy]

/-- Full `SO(2)` rotational symmetry of `invariantSurfaceCartBounded` at minimum energy
`H = -k^2 / (2 F₃)`. -/
theorem symmRot_mem_invariantSurfaceCartBounded_of_min_energy {k F₃ : ℝ} (hF3 : F₃ ≠ 0)
    (θ₀ φ : ℝ) (p : ℝ × ℝ × ℝ) :
    Heisenberg.symmRot φ p ∈ invariantSurfaceCartBounded k (-k ^ 2 / (2 * F₃)) F₃ θ₀ ↔
      p ∈ invariantSurfaceCartBounded k (-k ^ 2 / (2 * F₃)) F₃ θ₀ := by
  have hJ : k ^ 2 + 2 * (-k ^ 2 / (2 * F₃)) * F₃ = 0 := by field_simp [hF3]; ring
  rcases p with ⟨x, y, z⟩; rcases hq : Heisenberg.symmRot φ (x, y, z) with ⟨x', y', z'⟩
  rw [mem_invariantSurfaceCartBounded_iff, mem_invariantSurfaceCartBounded_iff,
    ← hq, symmRot_mem_invariantSurfaceCart_of_min_energy hJ, rhoSq_symmRot]

/-- Full `SO(2)` rotational symmetry of the minimum-energy ellipsoid
`4 k^2 z^2 + k F₃ (x^2 + y^2) = F₃^2`. -/
theorem symmRot_mem_ellipsoid (k F₃ φ : ℝ) (p : ℝ × ℝ × ℝ) :
    4 * k ^ 2 * (Heisenberg.symmRot φ p).2.2 ^ 2 +
        k * F₃ * ((Heisenberg.symmRot φ p).1 ^ 2 + (Heisenberg.symmRot φ p).2.1 ^ 2) = F₃ ^ 2 ↔
      4 * k ^ 2 * p.2.2 ^ 2 + k * F₃ * (p.1 ^ 2 + p.2.1 ^ 2) = F₃ ^ 2 := by
  rw [Heisenberg.symmRot_fst, Heisenberg.symmRot_snd_fst, Heisenberg.symmRot_snd_snd]
  rw [show (Real.cos φ * p.1 - Real.sin φ * p.2.1) ^ 2 +
    (Real.sin φ * p.1 + Real.cos φ * p.2.1) ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 by
      linear_combination (p.1 ^ 2 + p.2.1 ^ 2) * Real.cos_sq_add_sin_sq φ]

private lemma zZero_mem_invariantSurfaceCart_iff (k H F₃ θ₀ x y : ℝ) :
    (x, y, 0) ∈ invariantSurfaceCart k H F₃ θ₀ ↔
      (k - √(k ^ 2 + 2 * H * F₃)) * (x * Real.cos θ₀ + y * Real.sin θ₀) ^ 2 +
        (k + √(k ^ 2 + 2 * H * F₃)) * (-x * Real.sin θ₀ + y * Real.cos θ₀) ^ 2 = F₃ := by
  rw [mem_invariantSurfaceCart_iff]
  have hrad : √((x ^ 2 + y ^ 2) ^ 2 + 16 * (0 : ℝ) ^ 2) = x ^ 2 + y ^ 2 := by
    rw [show (x ^ 2 + y ^ 2) ^ 2 + 16 * (0 : ℝ) ^ 2 = (x ^ 2 + y ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hsum : (x * Real.cos θ₀ + y * Real.sin θ₀) ^ 2 +
      (-x * Real.sin θ₀ + y * Real.cos θ₀) ^ 2 = x ^ 2 + y ^ 2 := by
    linear_combination (x ^ 2 + y ^ 2) * Real.cos_sq_add_sin_sq θ₀
  have hquad : (x * Real.cos θ₀ + y * Real.sin θ₀) ^ 2 -
      (-x * Real.sin θ₀ + y * Real.cos θ₀) ^ 2 =
      Real.cos (2 * θ₀) * (x ^ 2 - y ^ 2) + 2 * Real.sin (2 * θ₀) * x * y := by
    rw [Real.cos_two_mul', Real.sin_two_mul]; ring
  rw [hrad]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [mul_zero, zero_mul, zero_add, ← hsum, ← hquad]
  constructor <;> intro h <;> linarith

/-- For `H < 0` (`0 < k`, `0 < F₃`, `-k^2 / (2 F₃) ≤ H`), the `z = 0` trace of
`invariantSurfaceCart` (equivalently `invariantSurfaceCartBounded`) is the rotated ellipse
`u^2 / (F₃ / (k - J)) + v^2 / (F₃ / (k + J)) = 1` with semiaxes `√(F₃ / (k - J))` and
`√(F₃ / (k + J))`. -/
theorem zZero_trace_ellipse_of_neg_energy {k H F₃ θ₀ x y : ℝ}
    (hk : 0 < k) (hF3 : 0 < F₃) (hH : H < 0) (hH_le : -k ^ 2 / (2 * F₃) ≤ H) :
    let J := √(k ^ 2 + 2 * H * F₃)
    let u := x * Real.cos θ₀ + y * Real.sin θ₀
    let v := -x * Real.sin θ₀ + y * Real.cos θ₀
    ((x, y, 0) ∈ invariantSurfaceCartBounded k H F₃ θ₀ ↔
        (x, y, 0) ∈ invariantSurfaceCart k H F₃ θ₀) ∧
      ((x, y, 0) ∈ invariantSurfaceCart k H F₃ θ₀ ↔
        u ^ 2 / (F₃ / (k - J)) + v ^ 2 / (F₃ / (k + J)) = 1) := by
  intro J u v
  obtain ⟨_, hJsq', hkJ_sub, hkJ_add⟩ := neg_energy_bounds hk hF3 hH hH_le
  have hJsq : J ^ 2 = k ^ 2 + 2 * H * F₃ := hJsq'
  have habsH : |H| = -H := abs_of_neg hH
  have hposH : 0 < |H| := abs_pos.mpr hH.ne
  have hbase := zZero_mem_invariantSurfaceCart_iff k H F₃ θ₀ x y
  have hsum : u ^ 2 + v ^ 2 = x ^ 2 + y ^ 2 := by
    dsimp [u, v]; linear_combination (x ^ 2 + y ^ 2) * Real.cos_sq_add_sin_sq θ₀
  have hbdd_equiv : (x, y, 0) ∈ invariantSurfaceCartBounded k H F₃ θ₀ ↔
      (x, y, 0) ∈ invariantSurfaceCart k H F₃ θ₀ := by
    rw [mem_invariantSurfaceCartBounded_iff]
    refine ⟨And.left, fun hmem ↦ ⟨hmem, ?_⟩⟩
    have hell := hbase.mp hmem
    have h1 : (k - J) * (x ^ 2 + y ^ 2) ≤ F₃ := by
      have hJ_v : 0 ≤ J * v ^ 2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg v)
      have hu_eq : (k - J) * u ^ 2 + (k + J) * v ^ 2 = F₃ := hell
      rw [← hsum, mul_add]; linarith
    have h2HF : 2 * |H| * F₃ = (k - J) * (k + J) := by rw [habsH]; linarith [hJsq, sq_sub_sq k J]
    have hle_k : |H| * (x ^ 2 + y ^ 2) ≤ k := by
      nlinarith [show 2 * F₃ * (|H| * (x ^ 2 + y ^ 2)) ≤ F₃ * (k + J) by nlinarith]
    rw [rhoSq_def]; dsimp only
    rw [show (x ^ 2 + y ^ 2) ^ 2 + 16 * (0 : ℝ) ^ 2 = (x ^ 2 + y ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    exact (le_div_iff₀ hposH).mpr (by linarith)
  refine ⟨hbdd_equiv, hbase.trans ?_⟩
  rw [show u ^ 2 / (F₃ / (k - J)) + v ^ 2 / (F₃ / (k + J)) =
      ((k - J) * u ^ 2 + (k + J) * v ^ 2) / F₃ by field_simp [hF3.ne', hkJ_sub.ne', hkJ_add.ne'],
    div_eq_one_iff_eq hF3.ne']

/-- For `H = 0` (`0 < k`, `0 < F₃`), the `z = 0` trace of `invariantSurfaceCart k 0 F₃ θ₀`
consists of the two parallel lines `-x sin θ₀ + y cos θ₀ = ± √(F₃ / (2 k))`. -/
theorem zZero_trace_lines_of_zero_energy {k F₃ θ₀ x y : ℝ} (hk : 0 < k) (hF3 : 0 < F₃) :
    (x, y, 0) ∈ invariantSurfaceCart k 0 F₃ θ₀ ↔
      -x * Real.sin θ₀ + y * Real.cos θ₀ = √(F₃ / (2 * k)) ∨
        -x * Real.sin θ₀ + y * Real.cos θ₀ = -√(F₃ / (2 * k)) := by
  have hJ : √(k ^ 2 + 2 * 0 * F₃) = k := by rw [mul_zero, zero_mul, add_zero, Real.sqrt_sq hk.le]
  rw [zZero_mem_invariantSurfaceCart_iff, hJ, sub_self, zero_mul, zero_add]
  refine Iff.trans ?_ sq_eq_sq_iff_eq_or_eq_neg
  rw [Real.sq_sqrt (by positivity)]
  constructor <;> intro h <;> · field_simp [hk.ne'] at h ⊢; linarith

/-- For `0 < k` and `0 < F₃`, every point `(x, y, 0) ∈ invariantSurfaceCart k 0 F₃ θ₀` satisfies
`√(F₃ / (2 k)) ≤ √(x^2 + y^2)`, with equality on both parallel lines, so the Euclidean `infDist`
from the origin to the `z = 0` trace is `√(F₃ / (2 k))`. -/
theorem zZero_trace_dist_of_zero_energy {k F₃ : ℝ} (hk : 0 < k) (hF3 : 0 < F₃) (θ₀ : ℝ) :
    (∀ x y : ℝ, (x, y, 0) ∈ invariantSurfaceCart k 0 F₃ θ₀ →
        √(F₃ / (2 * k)) ≤ √(x ^ 2 + y ^ 2)) ∧
      ((-√(F₃ / (2 * k)) * Real.sin θ₀, √(F₃ / (2 * k)) * Real.cos θ₀, 0) ∈
          invariantSurfaceCart k 0 F₃ θ₀ ∧
        √((-√(F₃ / (2 * k)) * Real.sin θ₀) ^ 2 + (√(F₃ / (2 * k)) * Real.cos θ₀) ^ 2) =
          √(F₃ / (2 * k))) ∧
      Metric.infDist (0 : EuclideanSpace ℝ (Fin 2))
        {q | (q 0, q 1, 0) ∈ invariantSurfaceCart k 0 F₃ θ₀} = √(F₃ / (2 * k)) := by
  set d := √(F₃ / (2 * k))
  have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
  have hlb : ∀ x y : ℝ, (x, y, 0) ∈ invariantSurfaceCart k 0 F₃ θ₀ → d ≤ √(x ^ 2 + y ^ 2) := by
    intro x y hmem
    have hv_abs : (-x * Real.sin θ₀ + y * Real.cos θ₀) ^ 2 = d ^ 2 := by
      rcases (zZero_trace_lines_of_zero_energy hk hF3).mp hmem with h | h
      · rw [h]
      · rw [h, neg_sq]
    have hsum : (x * Real.cos θ₀ + y * Real.sin θ₀) ^ 2 +
        (-x * Real.sin θ₀ + y * Real.cos θ₀) ^ 2 = x ^ 2 + y ^ 2 := by
      linear_combination (x ^ 2 + y ^ 2) * Real.cos_sq_add_sin_sq θ₀
    rw [← Real.sqrt_sq hd_nn]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x * Real.cos θ₀ + y * Real.sin θ₀)])
  have hpt_mem : (-d * Real.sin θ₀, d * Real.cos θ₀, 0) ∈ invariantSurfaceCart k 0 F₃ θ₀ := by
    rw [zZero_trace_lines_of_zero_energy hk hF3]; left
    linear_combination d * Real.cos_sq_add_sin_sq θ₀
  have hpt_norm : √((-d * Real.sin θ₀) ^ 2 + (d * Real.cos θ₀) ^ 2) = d := by
    rw [show (-d * Real.sin θ₀) ^ 2 + (d * Real.cos θ₀) ^ 2 = d ^ 2 by
      linear_combination d ^ 2 * Real.cos_sq_add_sin_sq θ₀, Real.sqrt_sq hd_nn]
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {q | (q 0, q 1, 0) ∈ invariantSurfaceCart k 0 F₃ θ₀}
  let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-d * Real.sin θ₀, d * Real.cos θ₀]
  have hq₀_mem : q₀ ∈ S := hpt_mem
  have hdist_q0 : dist (0 : EuclideanSpace ℝ (Fin 2)) q₀ = d := by
    rw [dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hq0 : q₀ 0 = -d * Real.sin θ₀ := rfl; have hq1 : q₀ 1 = d * Real.cos θ₀ := rfl
    rw [hq0, hq1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; exact hpt_norm
  have hinf : Metric.infDist (0 : EuclideanSpace ℝ (Fin 2)) S = d := by
    refine le_antisymm ((Metric.infDist_le_dist_of_mem hq₀_mem).trans_eq hdist_q0)
      ((Metric.le_infDist ⟨q₀, hq₀_mem⟩).mpr fun q hq ↦ ?_)
    rw [dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simpa [Real.norm_eq_abs, sq_abs] using hlb (q 0) (q 1) hq
  exact ⟨hlb, ⟨hpt_mem, hpt_norm⟩, hinf⟩

/-- At `k = 1`, `F₃ = 2`, `H = 0`, `θ₀ = 0`, the point `(0, √(2 / 1), 0)` at distance `√(F₃ / k)`
from the origin does not lie on `invariantSurfaceCart 1 0 2 0`, whereas `(0, 1, 0)` at distance
`1 = √(F₃ / (2 k))` does, and the `infDist` from the origin to the `z = 0` trace differs from
`√(2 / 1)`. -/
theorem not_zZero_trace_dist_sqrt_F3_div_k :
    (0, √(2 / 1), 0) ∉ invariantSurfaceCart 1 0 2 0 ∧
      (0, 1, 0) ∈ invariantSurfaceCart 1 0 2 0 ∧
      √((0 : ℝ) ^ 2 + 1 ^ 2) = 1 ∧
      1 < √(2 / 1) ∧
      Metric.infDist (0 : EuclideanSpace ℝ (Fin 2))
        {q | (q 0, q 1, 0) ∈ invariantSurfaceCart 1 0 2 0} ≠ √(2 / 1) := by
  have hlt : (1 : ℝ) < √(2 / 1) := by
    rw [div_one, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hlt2 : (1 : ℝ) < √2 := by simpa using hlt
  have hnot : (0, √(2 / 1), 0) ∉ invariantSurfaceCart 1 0 2 0 := by
    rw [zZero_trace_lines_of_zero_energy (k := 1) (F₃ := 2) zero_lt_one (by norm_num)]
    rintro (h1 | h2)
    · rw [Real.sin_zero, Real.cos_zero] at h1; norm_num at h1
    · rw [Real.sin_zero, Real.cos_zero] at h2; norm_num at h2; linarith
  have hmem : (0, 1, 0) ∈ invariantSurfaceCart 1 0 2 0 := by
    rw [zZero_trace_lines_of_zero_energy (k := 1) (F₃ := 2) zero_lt_one (by norm_num)]; norm_num
  have hinf := (zZero_trace_dist_of_zero_energy (k := 1) (F₃ := 2) zero_lt_one (by norm_num) 0).2.2
  have hne : Metric.infDist (0 : EuclideanSpace ℝ (Fin 2))
      {q | (q 0, q 1, 0) ∈ invariantSurfaceCart 1 0 2 0} ≠ √(2 / 1) := by
    rw [hinf]; norm_num at hlt ⊢; linarith
  exact ⟨hnot, hmem, by norm_num, hlt, hne⟩

/-- For `H > 0` (`0 < k`, `0 < F₃`), the `z = 0` trace of `invariantSurfaceCart k H F₃ θ₀` is the
rotated hyperbola `v^2 / (F₃ / (k + J)) - u^2 / (F₃ / (J - k)) = 1` with transverse semiaxis
`√(F₃ / (k + J))`. -/
theorem zZero_trace_hyperbola_of_pos_energy {k H F₃ θ₀ x y : ℝ}
    (hk : 0 < k) (hF3 : 0 < F₃) (hH : 0 < H) :
    let J := √(k ^ 2 + 2 * H * F₃)
    let u := x * Real.cos θ₀ + y * Real.sin θ₀
    let v := -x * Real.sin θ₀ + y * Real.cos θ₀
    (x, y, 0) ∈ invariantSurfaceCart k H F₃ θ₀ ↔
      v ^ 2 / (F₃ / (k + J)) - u ^ 2 / (F₃ / (J - k)) = 1 := by
  intro J u v
  have hk_lt_J : k < J := by
    rw [← Real.sqrt_sq hk.le]; exact Real.sqrt_lt_sqrt (sq_nonneg k) (by linarith [mul_pos hH hF3])
  rw [zZero_mem_invariantSurfaceCart_iff, show v ^ 2 / (F₃ / (k + J)) - u ^ 2 / (F₃ / (J - k)) =
      ((k - J) * u ^ 2 + (k + J) * v ^ 2) / F₃ by
    field_simp [hF3.ne', (show 0 < J - k by linarith).ne', (show 0 < k + J by linarith).ne']; ring,
    div_eq_one_iff_eq hF3.ne']

end SymmetriesAndTraces

/-! ### 2. Horizontal Transversality -/

section HorizontalTransversality

private noncomputable def horizEmbed (p : ℝ × ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun v := v.1 • Heisenberg.vecX p + v.2 • Heisenberg.vecY p
  map_add' _ _ := by ext <;> simp [Heisenberg.vecX_def, Heisenberg.vecY_def]; ring
  map_smul' _ _ := by ext <;> simp [Heisenberg.vecX_def, Heisenberg.vecY_def]; ring

private lemma horizEmbed_injective (p : ℝ × ℝ × ℝ) : Function.Injective (horizEmbed p) := by
  intro v w hvw
  have h1 := congrArg Prod.fst hvw
  have h2 := congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.1) hvw
  simp only [horizEmbed, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Heisenberg.vecX_def, Heisenberg.vecY_def, smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add] at h1 h2
  exact Prod.ext h1 h2

private lemma range_horizEmbed (p : ℝ × ℝ × ℝ) :
    LinearMap.range (horizEmbed p) = LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) := by
  ext v
  rw [LinearMap.mem_range, mem_ker_tauForm_iff]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w.1, w.2, hw.symm⟩, fun ⟨a, b, hab⟩ ↦ ⟨(a, b), hab.symm⟩⟩

private noncomputable def horizPairMap (Φ : (ℝ × ℝ × ℝ) → ℝ) (p : ℝ × ℝ × ℝ) :
    (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun v := v.1 * Heisenberg.derivX Φ p + v.2 * Heisenberg.derivY Φ p
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' _ _ := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

private lemma finrank_inter_ker_eq_ker_horizPair (Φ : (ℝ × ℝ × ℝ) → ℝ) (p : ℝ × ℝ × ℝ) :
    Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ Φ p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) :
        Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
        LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) =
      Module.finrank ℝ (LinearMap.ker (horizPairMap Φ p)) := by
  let K : Submodule ℝ (ℝ × ℝ × ℝ) :=
    (LinearMap.ker (fderiv ℝ Φ p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) : Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
      LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)
  have hL_eq : ∀ v : ℝ × ℝ, fderiv ℝ Φ p (horizEmbed p v) = horizPairMap Φ p v := fun v ↦ by
    simp only [horizEmbed, horizPairMap, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      smul_eq_mul, Heisenberg.derivX_def, Heisenberg.derivY_def]
  let e : (LinearMap.ker (horizPairMap Φ p)) ≃ₗ[ℝ] K :=
    { toFun := fun v ↦ ⟨horizEmbed p v.1, Submodule.mem_inf.mpr ⟨by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hL_eq]; exact LinearMap.mem_ker.mp v.2,
        by rw [← range_horizEmbed p]; exact LinearMap.mem_range_self _ v.1⟩⟩
      invFun := fun q ↦ ⟨Classical.choose (LinearMap.mem_range.mp
          (range_horizEmbed p ▸ (Submodule.mem_inf.mp q.2).2)), by
        rw [LinearMap.mem_ker, ← hL_eq, Classical.choose_spec (LinearMap.mem_range.mp
          (range_horizEmbed p ▸ (Submodule.mem_inf.mp q.2).2))]
        exact LinearMap.mem_ker.mp (Submodule.mem_inf.mp q.2).1⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul])
      left_inv := fun v ↦ Subtype.ext (horizEmbed_injective p (Classical.choose_spec
        (LinearMap.mem_range.mp (LinearMap.mem_range_self (horizEmbed p) v.1))))
      right_inv := fun q ↦ Subtype.ext (Classical.choose_spec
        (LinearMap.mem_range.mp (range_horizEmbed p ▸ (Submodule.mem_inf.mp q.2).2))) }
  exact e.finrank_eq.symm

/-- Horizontal transversality criterion: at any point `p : ℝ × ℝ × ℝ`, the subspace
`ker(dΦ_p) ∩ ker(τ_p)` is 1-dimensional iff the horizontal gradient `(X Φ(p), Y Φ(p))` does not
vanish. -/
theorem finrank_ker_fderiv_inf_ker_tauForm_eq_one_iff (Φ : (ℝ × ℝ × ℝ) → ℝ) (p : ℝ × ℝ × ℝ) :
    Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ Φ p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) :
        Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
        LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) = 1 ↔
      (Heisenberg.derivX Φ p, Heisenberg.derivY Φ p) ≠ (0, 0) := by
  rw [finrank_inter_ker_eq_ker_horizPair Φ p]
  have hrk := (horizPairMap Φ p).finrank_range_add_finrank_ker
  have hfin2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hfin2] at hrk
  refine ⟨fun h1 hzero ↦ ?_, fun hne ↦ ?_⟩
  · have hX : Heisenberg.derivX Φ p = 0 := congrArg Prod.fst hzero
    have hY : Heisenberg.derivY Φ p = 0 := congrArg Prod.snd hzero
    have hL0 : horizPairMap Φ p = 0 := LinearMap.ext fun v ↦ by
      change v.1 * Heisenberg.derivX Φ p + v.2 * Heisenberg.derivY Φ p = 0; rw [hX, hY]; ring
    rw [hL0, LinearMap.ker_zero, finrank_top, hfin2] at h1; omega
  · have hLne : horizPairMap Φ p ≠ 0 := fun h0 ↦ hne (Prod.ext
      (by simpa [horizPairMap] using LinearMap.congr_fun h0 (1, 0))
      (by simpa [horizPairMap] using LinearMap.congr_fun h0 (0, 1)))
    have hrng : LinearMap.range (horizPairMap Φ p) = ⊤ := by
      obtain ⟨v, hv⟩ : ∃ v, horizPairMap Φ p v ≠ 0 := by
        by_contra hall; push Not at hall; exact hLne (LinearMap.ext hall)
      rw [Submodule.eq_top_iff']; intro r; rw [LinearMap.mem_range]
      exact ⟨(r / horizPairMap Φ p v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ r hv]⟩
    rw [hrng, finrank_top, Module.finrank_self] at hrk; omega

/-- At a characteristic point where `(X Φ(p), Y Φ(p)) = (0, 0)`, the intersection
`ker(dΦ_p) ∩ ker(τ_p)` is 2-dimensional (the horizontal plane lies inside `ker(dΦ_p)`). -/
theorem finrank_ker_fderiv_inf_ker_tauForm_eq_two_of_horiz_zero {Φ : (ℝ × ℝ × ℝ) → ℝ}
    {p : ℝ × ℝ × ℝ} (hzero : (Heisenberg.derivX Φ p, Heisenberg.derivY Φ p) = (0, 0)) :
    Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ Φ p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) :
        Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
        LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) = 2 := by
  rw [finrank_inter_ker_eq_ker_horizPair Φ p]
  have hX : Heisenberg.derivX Φ p = 0 := congrArg Prod.fst hzero
  have hY : Heisenberg.derivY Φ p = 0 := congrArg Prod.snd hzero
  have hL0 : horizPairMap Φ p = 0 := LinearMap.ext fun v ↦ by
    change v.1 * Heisenberg.derivX Φ p + v.2 * Heisenberg.derivY Φ p = 0; rw [hX, hY]; ring
  rw [hL0, LinearMap.ker_zero, finrank_top]; simp

/-- Defining polynomial `Φ(x, y, z) = 4 k^2 z^2 + k F₃ (x^2 + y^2) - F₃^2` for the
minimum-energy ellipsoid of revolution. -/
def ellipsoidDefiningFun (k F₃ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  4 * k ^ 2 * p.2.2 ^ 2 + k * F₃ * (p.1 ^ 2 + p.2.1 ^ 2) - F₃ ^ 2

lemma ellipsoidDefiningFun_def (k F₃ : ℝ) (p : ℝ × ℝ × ℝ) :
    ellipsoidDefiningFun k F₃ p =
      4 * k ^ 2 * p.2.2 ^ 2 + k * F₃ * (p.1 ^ 2 + p.2.1 ^ 2) - F₃ ^ 2 := rfl

/-- Differentiability of `ellipsoidDefiningFun k F₃` at every point `p : ℝ × ℝ × ℝ`. -/
theorem differentiableAt_ellipsoidDefiningFun (k F₃ : ℝ) (p : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ (ellipsoidDefiningFun k F₃) p := by
  rw [show ellipsoidDefiningFun k F₃ = fun q : ℝ × ℝ × ℝ ↦
    4 * k ^ 2 * q.2.2 ^ 2 + k * F₃ * (q.1 ^ 2 + q.2.1 ^ 2) - F₃ ^ 2 from
    funext fun q ↦ ellipsoidDefiningFun_def k F₃ q]; fun_prop

private lemma fderiv_ellipsoidDefiningFun_apply (k F₃ : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (ellipsoidDefiningFun k F₃) p v =
      2 * k * F₃ * p.1 * v.1 + 2 * k * F₃ * p.2.1 * v.2.1 + 8 * k ^ 2 * p.2.2 * v.2.2 := by
  let xL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let yL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let zL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hx := xL.hasFDerivAt (x := p); have hy := yL.hasFDerivAt (x := p)
  have hz := zL.hasFDerivAt (x := p)
  have heq : ellipsoidDefiningFun k F₃ =
      fun q ↦ 4 * k ^ 2 * (zL q * zL q) + k * F₃ * (xL q * xL q + yL q * yL q) - F₃ ^ 2 :=
    funext fun q ↦ by
      rw [ellipsoidDefiningFun_def]
      simp only [xL, yL, zL, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.coe_comp, Function.comp_apply]; ring
  have hfd := ((((hz.fun_mul hz).const_mul (4 * k ^ 2)).fun_add
    (((hx.fun_mul hx).fun_add (hy.fun_mul hy)).const_mul (k * F₃))).fun_sub
    (hasFDerivAt_const (F₃ ^ 2) p))
  rw [heq, hfd.fderiv]
  simp only [sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, xL, yL, zL,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp,
    Function.comp_apply]; ring

/-- Non-degeneracy of the gradient of `ellipsoidDefiningFun k F₃` everywhere on the ellipsoid
`{p | ellipsoidDefiningFun k F₃ p = 0}` for `0 < k` and `0 < F₃`. -/
theorem fderiv_ellipsoidDefiningFun_ne_zero {k F₃ : ℝ} (hk : 0 < k) (hF3 : 0 < F₃)
    {p : ℝ × ℝ × ℝ} (hp : ellipsoidDefiningFun k F₃ p = 0) :
    fderiv ℝ (ellipsoidDefiningFun k F₃) p ≠ 0 := by
  intro hzero
  have he1 := DFunLike.congr_fun hzero (1, 0, 0)
  have he2 := DFunLike.congr_fun hzero (0, 1, 0)
  have he3 := DFunLike.congr_fun hzero (0, 0, 1)
  rw [fderiv_ellipsoidDefiningFun_apply] at he1 he2 he3
  simp only [zero_apply, mul_one, mul_zero, add_zero, zero_add] at he1 he2 he3
  rw [ellipsoidDefiningFun_def,
    (mul_eq_zero.mp (by linarith : 2 * k * F₃ * p.1 = 0)).resolve_left (by positivity),
    (mul_eq_zero.mp (by linarith : 2 * k * F₃ * p.2.1 = 0)).resolve_left (by positivity),
    (mul_eq_zero.mp (by linarith : 8 * k ^ 2 * p.2.2 = 0)).resolve_left (by positivity)] at hp
  norm_num at hp; exact hF3.ne' hp

/-- Characteristic points of the minimum-energy ellipsoid: on
`{p | ellipsoidDefiningFun k F₃ p = 0}` with `0 < k` and `0 < F₃`, `(X Φ(p), Y Φ(p)) = (0, 0)` iff
`p` is one of the two poles `(0, 0, ± F₃ / (2 k))`. -/
theorem ellipsoid_characteristic_points_iff {k F₃ : ℝ} (hk : 0 < k) (hF3 : 0 < F₃)
    {p : ℝ × ℝ × ℝ} (hp : ellipsoidDefiningFun k F₃ p = 0) :
    (Heisenberg.derivX (ellipsoidDefiningFun k F₃) p,
        Heisenberg.derivY (ellipsoidDefiningFun k F₃) p) = (0, 0) ↔
      p = (0, 0, F₃ / (2 * k)) ∨ p = (0, 0, -(F₃ / (2 * k))) := by
  rw [Prod.ext_iff, Heisenberg.derivX_def, Heisenberg.derivY_def,
    fderiv_ellipsoidDefiningFun_apply, fderiv_ellipsoidDefiningFun_apply, Heisenberg.vecX_def,
    Heisenberg.vecY_def]; dsimp only
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> exact ⟨by ring, by ring⟩⟩
  have hsum0 : 2 * k * F₃ * (p.1 ^ 2 + p.2.1 ^ 2) = 0 := by linear_combination p.1 * h1 + p.2.1 * h2
  have hxy0 : p.1 ^ 2 + p.2.1 ^ 2 = 0 := (mul_eq_zero.mp hsum0).resolve_left (by positivity)
  have hx0 : p.1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.2.1])
  have hy0 : p.2.1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1])
  rw [ellipsoidDefiningFun_def, hx0, hy0] at hp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (show p.2.2 ^ 2 = (F₃ / (2 * k)) ^ 2 by field_simp [hk.ne']; linarith) with hz | hz
  · exact Or.inl (Prod.ext hx0 (Prod.ext hy0 hz))
  · exact Or.inr (Prod.ext hx0 (Prod.ext hy0 hz))

/-- Horizontal transversality on the minimum-energy ellipsoid: for `0 < k` and `0 < F₃`, at any
point `p` of the ellipsoid `{p | ellipsoidDefiningFun k F₃ p = 0}`, `ellipsoidDefiningFun k F₃` is
differentiable with nonzero derivative, and the tangent-horizontal intersection
`ker(dΦ_p) ∩ ker(τ_p)` is 1-dimensional iff `p ≠ (0, 0, ± F₃ / (2 k))`. -/
theorem ellipsoid_horizontal_transversal_iff {k F₃ : ℝ} (hk : 0 < k) (hF3 : 0 < F₃)
    {p : ℝ × ℝ × ℝ} (hp : ellipsoidDefiningFun k F₃ p = 0) :
    DifferentiableAt ℝ (ellipsoidDefiningFun k F₃) p ∧
      fderiv ℝ (ellipsoidDefiningFun k F₃) p ≠ 0 ∧
      (Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ (ellipsoidDefiningFun k F₃) p :
          (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) : Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
          LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) = 1 ↔
        p ≠ (0, 0, F₃ / (2 * k)) ∧ p ≠ (0, 0, -(F₃ / (2 * k)))) := by
  refine ⟨differentiableAt_ellipsoidDefiningFun k F₃ p,
    fderiv_ellipsoidDefiningFun_ne_zero hk hF3 hp, ?_⟩
  rw [finrank_ker_fderiv_inf_ker_tauForm_eq_one_iff, ne_eq,
    ellipsoid_characteristic_points_iff hk hF3 hp]
  push Not; rfl

end HorizontalTransversality

end HeisenbergKepler

end Papers.arxiv_2311_15746
