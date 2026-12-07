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

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2311_15746.SurfaceTopologySphere

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Surface Symmetries, Planar Traces, and Horizontal Transversality

Formalization of the symmetries, `z = 0` conic traces, and horizontal transversality of invariant
surfaces of the Heisenberg Kepler problem and general smooth surfaces in $\mathbb{H}^1$:
- **Symmetries**: Reflections in `z = 0`, `θ = θ₀`, `θ = θ₀ + π / 2`, and full `SO(2)` invariance
  for `J = 0` (`H = -k^2 / (2 F₃)`).
- **Planar traces (`z = 0`)**: Rotated ellipse (`H < 0`), parallel lines (`H = 0`) at distance
  `√(F₃ / (2 k))` (with counterexample refuting `√(F₃ / k)`), and rotated hyperbola (`H > 0`).
- **Horizontal transversality**: Pointwise rank criterion
  `dim (ker(dΦ_p) ∩ ker(τ_p)) = 1 ↔ (X Φ(p), Y Φ(p)) ≠ (0, 0)` (and `2` at characteristic
  points), a.e. horizontal transversality for arbitrary $C^2$ graph surfaces and regular $C^2$
  level surfaces (`μH[2]`-a.e. `dim (ker(dΦ_p) ∩ ker(τ_p)) = 1`), and specialization to the
  minimum-energy ellipsoid away from its poles.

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
  `finrank_ker_fderiv_inf_ker_tauForm_eq_two_of_horiz_zero`,
  `volume_characteristicSet_graph_eq_zero`, `hausdorffMeasure_characteristicSet_graph_eq_zero`,
  `hausdorffMeasure_characteristicSet_eq_zero`, `ae_horizontal_transversal_of_regularSurface`,
  `ellipsoidDefiningFun`, `differentiableAt_ellipsoidDefiningFun`,
  `fderiv_ellipsoidDefiningFun_ne_zero`, `ellipsoid_characteristic_points_iff`,
  `ellipsoid_horizontal_transversal_iff`, `hausdorffMeasure_ellipsoid_characteristic_eq_zero`,
  `ae_ellipsoid_horizontal_transversal`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 3):
- Corollary 3.6 (2): `mem_invariantSurfaceCart_neg_z`,
  `reflAcrossAngle_mem_invariantSurfaceCart`, `reflAcrossAngle_perp_mem_invariantSurfaceCart`,
  `symmRot_mem_invariantSurfaceCartBounded_of_min_energy`, `symmRot_mem_ellipsoid`.
- Corollary 3.6 (3): `zZero_trace_ellipse_of_neg_energy`,
  `zZero_trace_lines_of_zero_energy`, `zZero_trace_dist_of_zero_energy`,
  `not_zZero_trace_dist_sqrt_F3_div_k`, `zZero_trace_hyperbola_of_pos_energy`.
- Horizontal transversality (lines 902–906): `finrank_ker_fderiv_inf_ker_tauForm_eq_one_iff`,
  `finrank_ker_fderiv_inf_ker_tauForm_eq_two_of_horiz_zero`,
  `volume_characteristicSet_graph_eq_zero`, `hausdorffMeasure_characteristicSet_graph_eq_zero`,
  `hausdorffMeasure_characteristicSet_eq_zero`, `ae_horizontal_transversal_of_regularSurface`,
  `ellipsoid_horizontal_transversal_iff`, `hausdorffMeasure_ellipsoid_characteristic_eq_zero`,
  `ae_ellipsoid_horizontal_transversal`.

## Formalization Notes

In `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 3):
- Item 3(b) of Corollary 3.6 (`H = 0`) states distance `√(F₃ / k)` from the origin;
  the exact Euclidean distance is `√(F₃ / (2 k))` (`zZero_trace_dist_of_zero_energy`,
  `not_zZero_trace_dist_sqrt_F3_div_k`).
-/

public section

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
      p.1 * Real.sin (2 * θ₀) - p.2.1 * Real.cos (2 * θ₀), p.2.2) := by rfl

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
      4 * k ^ 2 * p.2.2 ^ 2 + k * F₃ * (p.1 ^ 2 + p.2.1 ^ 2) - F₃ ^ 2 := by rfl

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
    ellipsoid_characteristic_points_iff hk hF3 hp, not_or]
private lemma hasDerivAt_eq_zero_of_frequently_eq_zero {φ : ℝ → ℝ} {a d : ℝ}
    (hφ : HasDerivAt φ d a) (hzero : φ a = 0)
    (hfreq : ∃ᶠ x in 𝓝[≠] a, φ x = 0) : d = 0 := by
  have ht : Filter.Tendsto (slope φ a) (𝓝[≠] a) (𝓝 d) :=
    hasDerivAt_iff_tendsto_slope.mp hφ
  have hfreq' : ∃ᶠ x in 𝓝[≠] a, slope φ a x = 0 :=
    hfreq.mono fun x hx ↦ by simp [slope_def_field, hx, hzero]
  exact tendsto_nhds_unique_of_frequently_eq ht tendsto_const_nhds hfreq'

private lemma volume_compact_iso_x_eq_zero {C : Set (ℝ × ℝ)} (hC : IsCompact C) :
    MeasureTheory.volume {p ∈ C | ¬ ∃ᶠ x in 𝓝[≠] p.1, (x, p.2) ∈ C} = 0 := by
  let A (q₁ q₂ : ℚ) : Set (ℝ × ℝ) :=
    {p ∈ C | p.1 ∈ Set.Icc (q₁ : ℝ) q₂ ∧
      ∀ x' ∈ Set.Icc (q₁ : ℝ) q₂, (x', p.2) ∈ C → x' = p.1}
  let I : Type := {q : ℚ × ℚ // q.1 < q.2}
  have hcover : {p ∈ C | ¬ ∃ᶠ x in 𝓝[≠] p.1, (x, p.2) ∈ C} ⊆ ⋃ q : I, A q.1.1 q.1.2 := by
    rintro ⟨x, y⟩ ⟨hxyC, hiso⟩
    have hev : ∀ᶠ x' in 𝓝[≠] x, (x', y) ∉ C := Filter.not_frequently.mp hiso
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    obtain ⟨q₁, hq₁l, hq₁r⟩ := exists_rat_btwn (sub_lt_self x hε)
    obtain ⟨q₂, hq₂l, hq₂r⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
    refine Set.mem_iUnion.mpr ⟨⟨(q₁, q₂), by exact_mod_cast hq₁r.trans hq₂l⟩, hxyC,
      ⟨hq₁r.le, hq₂l.le⟩, fun x' hx' hx'C ↦ ?_⟩
    by_contra hne
    have hdist : dist x' x < ε := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    exact hball hdist hne hx'C
  have hnull : ∀ q : I, MeasureTheory.volume (A q.1.1 q.1.2) = 0 := by
    rintro ⟨⟨q₁, q₂⟩, _⟩
    let J : Type := {r : ℚ × ℚ // q₁ ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ q₂}
    let D (r₁ r₂ : ℚ) : Set ℝ :=
      (Prod.snd '' (C ∩ (Set.Icc (q₁ : ℝ) r₁ ×ˢ Set.univ))) ∩
        (Prod.snd '' (C ∩ (Set.Icc (r₂ : ℝ) q₂ ×ˢ Set.univ)))
    let B : Set ℝ := ⋃ r : J, D r.1.1 r.1.2
    have hD_closed : ∀ r₁ r₂ : ℚ, IsClosed (D r₁ r₂) := fun r₁ r₂ ↦
      ((hC.inter_right (isClosed_Icc.prod isClosed_univ)).image continuous_snd).isClosed.inter
        ((hC.inter_right (isClosed_Icc.prod isClosed_univ)).image continuous_snd).isClosed
    have hB_meas : MeasurableSet B :=
      MeasurableSet.iUnion fun r ↦ (hD_closed r.1.1 r.1.2).measurableSet
    have hA_eq : A q₁ q₂ = C ∩ (Set.Icc (q₁ : ℝ) q₂ ×ˢ Bᶜ) := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨hxyC, hxI, huniq⟩
        refine ⟨hxyC, hxI, fun hyB ↦ ?_⟩
        rw [Set.mem_iUnion] at hyB
        rcases hyB with ⟨⟨⟨r₁, r₂⟩, hqr₁, hrr, hrq₂⟩, ⟨⟨⟨x₁, y₁⟩, ⟨hx₁C, hx₁I, -⟩, hy₁⟩,
          ⟨⟨x₂, y₂⟩, ⟨hx₂C, hx₂I, -⟩, hy₂⟩⟩⟩
        dsimp only at hy₁ hy₂
        subst hy₁; subst hy₂
        have hqr₁' : (q₁ : ℝ) ≤ r₁ := by exact_mod_cast hqr₁
        have hrr' : (r₁ : ℝ) < r₂ := by exact_mod_cast hrr
        have hrq₂' : (r₂ : ℝ) ≤ q₂ := by exact_mod_cast hrq₂
        have heq1 := huniq x₁ ⟨hx₁I.1, hx₁I.2.trans (hrr'.le.trans hrq₂')⟩ hx₁C
        have heq2 := huniq x₂ ⟨hqr₁'.trans (hrr'.le.trans hx₂I.1), hx₂I.2⟩ hx₂C
        linarith [hx₁I.2, hx₂I.1]
      · rintro ⟨hxyC, hxI, hyB⟩
        refine ⟨hxyC, hxI, fun x' hx' hx'C ↦ ?_⟩
        by_contra hne
        apply hyB
        rw [Set.mem_iUnion]
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · obtain ⟨r₁, hr₁l, hr₁r⟩ := exists_rat_btwn hlt
          obtain ⟨r₂, hr₂l, hr₂r⟩ := exists_rat_btwn (show (r₁ : ℝ) < x by exact hr₁r)
          have hqr₁ : q₁ ≤ r₁ := by exact_mod_cast hx'.1.trans hr₁l.le
          have hrr : r₁ < r₂ := by exact_mod_cast hr₂l
          have hrq₂ : r₂ ≤ q₂ := by exact_mod_cast hr₂r.le.trans hxI.2
          exact ⟨⟨(r₁, r₂), hqr₁, hrr, hrq₂⟩,
            ⟨⟨(x', y), ⟨hx'C, ⟨hx'.1, hr₁l.le⟩, trivial⟩, rfl⟩,
             ⟨(x, y), ⟨hxyC, ⟨hr₂r.le, hxI.2⟩, trivial⟩, rfl⟩⟩⟩
        · obtain ⟨r₁, hr₁l, hr₁r⟩ := exists_rat_btwn hlt
          obtain ⟨r₂, hr₂l, hr₂r⟩ := exists_rat_btwn (show (r₁ : ℝ) < x' by exact hr₁r)
          have hqr₁ : q₁ ≤ r₁ := by exact_mod_cast hxI.1.trans hr₁l.le
          have hrr : r₁ < r₂ := by exact_mod_cast hr₂l
          have hrq₂ : r₂ ≤ q₂ := by exact_mod_cast hr₂r.le.trans hx'.2
          exact ⟨⟨(r₁, r₂), hqr₁, hrr, hrq₂⟩,
            ⟨⟨(x, y), ⟨hxyC, ⟨hxI.1, hr₁l.le⟩, trivial⟩, rfl⟩,
             ⟨(x', y), ⟨hx'C, ⟨hr₂r.le, hx'.2⟩, trivial⟩, rfl⟩⟩⟩
    have hA_meas : MeasurableSet (A q₁ q₂) := by
      rw [hA_eq]
      exact hC.isClosed.measurableSet.inter (isClosed_Icc.measurableSet.prod hB_meas.compl)
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply_symm hA_meas]
    rw [MeasureTheory.lintegral_eq_zero_iff
      (measurable_measure_prodMk_right (μ := MeasureTheory.volume) hA_meas)]
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have hsub : Set.Subsingleton {x | (x, y) ∈ A q₁ q₂} := fun x₁ hx₁ x₂ hx₂ ↦
      hx₂.2.2 x₁ hx₁.2.1 hx₁.1
    exact hsub.countable.measure_zero _
  exact MeasureTheory.measure_mono_null hcover (MeasureTheory.measure_iUnion_null hnull)

private lemma volume_graph_charSet_eq_zero {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    {g : (ℝ × ℝ) → ℝ} (hg : ContDiffOn ℝ 2 g V) :
    MeasureTheory.volume
      {p ∈ V | fderiv ℝ g p (1, 0) = -p.2 / 2 ∧ fderiv ℝ g p (0, 1) = p.1 / 2} = 0 := by
  let E : Set (ℝ × ℝ) :=
    {p ∈ V | fderiv ℝ g p (1, 0) = -p.2 / 2 ∧ fderiv ℝ g p (0, 1) = p.1 / 2}
  have hE_iso : ∀ p ∈ E,
      (¬ ∃ᶠ x in 𝓝[≠] p.1, (x, p.2) ∈ E) ∨ (¬ ∃ᶠ y in 𝓝[≠] p.2, (p.1, y) ∈ E) := by
    rintro ⟨x₀, y₀⟩ ⟨hpV, hx_eq, hy_eq⟩
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hfx, hfy⟩
    have hg_at : ContDiffAt ℝ 2 g (x₀, y₀) := hg.contDiffAt (hV.mem_nhds hpV)
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ g) (x₀, y₀) :=
      (hg_at.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    let φ₁ : ℝ → ℝ := fun x ↦ fderiv ℝ g (x, y₀) (0, 1) - x / 2
    have hφ₁ : HasDerivAt φ₁ (fderiv ℝ (fderiv ℝ g) (x₀, y₀) (1, 0) (0, 1) - 1 / 2) x₀ := by
      have hx_path : HasDerivAt (fun x : ℝ ↦ (x, y₀)) (1, 0) x₀ :=
        (hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ y₀)
      have hfd_path : HasDerivAt (fun x : ℝ ↦ fderiv ℝ g (x, y₀))
          (fderiv ℝ (fderiv ℝ g) (x₀, y₀) (1, 0)) x₀ :=
        hfd_diff.hasFDerivAt.comp_hasDerivAt x₀ hx_path
      have heval : HasDerivAt (fun x : ℝ ↦ fderiv ℝ g (x, y₀) (0, 1))
          (fderiv ℝ (fderiv ℝ g) (x₀, y₀) (1, 0) (0, 1)) x₀ := by
        simpa using hfd_path.clm_apply (hasDerivAt_const x₀ (0, 1))
      exact heval.fun_sub ((hasDerivAt_id x₀).div_const 2)
    have hd1 : fderiv ℝ (fderiv ℝ g) (x₀, y₀) (1, 0) (0, 1) - 1 / 2 = 0 :=
      hasDerivAt_eq_zero_of_frequently_eq_zero hφ₁ (sub_eq_zero.mpr hy_eq)
        (hfx.mono fun x hx ↦ sub_eq_zero.mpr hx.2.2)
    let φ₂ : ℝ → ℝ := fun y ↦ fderiv ℝ g (x₀, y) (1, 0) + y / 2
    have hφ₂ : HasDerivAt φ₂ (fderiv ℝ (fderiv ℝ g) (x₀, y₀) (0, 1) (1, 0) + 1 / 2) y₀ := by
      have hy_path : HasDerivAt (fun y : ℝ ↦ (x₀, y)) (0, 1) y₀ :=
        (hasDerivAt_const y₀ x₀).prodMk (hasDerivAt_id y₀)
      have hfd_path : HasDerivAt (fun y : ℝ ↦ fderiv ℝ g (x₀, y))
          (fderiv ℝ (fderiv ℝ g) (x₀, y₀) (0, 1)) y₀ :=
        hfd_diff.hasFDerivAt.comp_hasDerivAt y₀ hy_path
      have heval : HasDerivAt (fun y : ℝ ↦ fderiv ℝ g (x₀, y) (1, 0))
          (fderiv ℝ (fderiv ℝ g) (x₀, y₀) (0, 1) (1, 0)) y₀ := by
        simpa using hfd_path.clm_apply (hasDerivAt_const y₀ (1, 0))
      exact heval.fun_add ((hasDerivAt_id y₀).div_const 2)
    have hd2 : fderiv ℝ (fderiv ℝ g) (x₀, y₀) (0, 1) (1, 0) + 1 / 2 = 0 :=
      hasDerivAt_eq_zero_of_frequently_eq_zero hφ₂ (by dsimp [φ₂]; linarith)
        (hfy.mono fun y hy ↦ by dsimp [φ₂]; linarith [hy.2.1])
    have hsym : fderiv ℝ (fderiv ℝ g) (x₀, y₀) (1, 0) (0, 1) =
        fderiv ℝ (fderiv ℝ g) (x₀, y₀) (0, 1) (1, 0) :=
      (hg_at.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
    linarith
  let B (q : (ℚ × ℚ) × ℚ) : Set (ℝ × ℝ) :=
    Metric.closedBall ((q.1.1 : ℝ), (q.1.2 : ℝ)) (q.2 : ℝ)
  let I : Type := {q : (ℚ × ℚ) × ℚ // B q ⊆ V}
  have hcover : E ⊆ ⋃ q : I, E ∩ B q.1 := by
    intro p hpE
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV p hpE.1
    obtain ⟨a₁, ha₁l, ha₁r⟩ := exists_rat_btwn (show p.1 - ε / 4 < p.1 + ε / 4 by linarith)
    obtain ⟨a₂, ha₂l, ha₂r⟩ := exists_rat_btwn (show p.2 - ε / 4 < p.2 + ε / 4 by linarith)
    obtain ⟨r, hrl, hrr⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
    have hdp : dist p ((a₁ : ℝ), (a₂ : ℝ)) < ε / 4 := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor <;> rw [Real.dist_eq, abs_lt] <;> constructor <;> linarith
    have hsub : B ((a₁, a₂), r) ⊆ V := fun x hx ↦ hball <| by
      rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]
      linarith [dist_triangle x ((a₁ : ℝ), (a₂ : ℝ)) p, dist_comm ((a₁ : ℝ), (a₂ : ℝ)) p]
    refine Set.mem_iUnion.mpr ⟨⟨((a₁, a₂), r), hsub⟩, hpE, ?_⟩
    dsimp only [B]; rw [Metric.mem_closedBall]; exact hdp.le.trans hrl.le
  have hpiece : ∀ q : I, MeasureTheory.volume (E ∩ B q.1) = 0 := by
    rintro ⟨q, hqV⟩
    have hfd_cont : ContinuousOn (fderiv ℝ g) V := hg.continuousOn_fderiv_of_isOpen hV (by decide)
    let F : (ℝ × ℝ) → (ℝ × ℝ) := fun p ↦
      (fderiv ℝ g p (1, 0) + p.2 / 2, fderiv ℝ g p (0, 1) - p.1 / 2)
    have hF_cont : ContinuousOn F (B q) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ g p (1, 0)) (B q) :=
        (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp_continuousOn (hfd_cont.mono hqV)
      have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ g p (0, 1)) (B q) :=
        (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp_continuousOn (hfd_cont.mono hqV)
      exact (h1.add (continuousOn_snd.div_const 2)).prodMk
        (h2.sub (continuousOn_fst.div_const 2))
    have hC_eq : E ∩ B q = B q ∩ F ⁻¹' {(0, 0)} := by
      ext ⟨x, y⟩
      simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_singleton_iff, Prod.ext_iff, F]
      constructor
      · rintro ⟨⟨_, h1, h2⟩, hB⟩
        exact ⟨hB, by linarith, by linarith⟩
      · rintro ⟨hB, h1, h2⟩
        exact ⟨⟨hqV hB, by linarith, by linarith⟩, hB⟩
    have hC_closed : IsClosed (E ∩ B q) := by
      rw [hC_eq]
      exact hF_cont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton
    have hC_compact : IsCompact (E ∩ B q) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall _ _) hC_closed Set.inter_subset_right
    let C : Set (ℝ × ℝ) := E ∩ B q
    let Cx : Set (ℝ × ℝ) := {p ∈ C | ¬ ∃ᶠ x in 𝓝[≠] p.1, (x, p.2) ∈ C}
    let Cy : Set (ℝ × ℝ) := {p ∈ C | ¬ ∃ᶠ y in 𝓝[≠] p.2, (p.1, y) ∈ C}
    have hC_sub : C ⊆ Cx ∪ Cy := by
      intro p hpC
      rcases hE_iso p hpC.1 with hx | hy
      · exact Or.inl ⟨hpC, fun hfreq ↦ hx (hfreq.mono fun x hxC ↦ hxC.1)⟩
      · exact Or.inr ⟨hpC, fun hfreq ↦ hy (hfreq.mono fun y hyC ↦ hyC.1)⟩
    have hCx0 : MeasureTheory.volume Cx = 0 := volume_compact_iso_x_eq_zero hC_compact
    have hCy0 : MeasureTheory.volume Cy = 0 := by
      let C' : Set (ℝ × ℝ) := Prod.swap '' C
      have hC'_compact : IsCompact C' := hC_compact.image continuous_swap
      have hC'_iso0 :
          MeasureTheory.volume {p ∈ C' | ¬ ∃ᶠ x in 𝓝[≠] p.1, (x, p.2) ∈ C'} = 0 :=
        volume_compact_iso_x_eq_zero hC'_compact
      have hswap_pre : Cy = Prod.swap ⁻¹' {p ∈ C' | ¬ ∃ᶠ x in 𝓝[≠] p.1, (x, p.2) ∈ C'} := by
        ext ⟨x, y⟩
        constructor
        · rintro ⟨hCxy, hnot⟩
          refine ⟨⟨(x, y), hCxy, rfl⟩, fun hfreq ↦ hnot ?_⟩
          refine hfreq.mono fun z hz ↦ ?_
          rcases hz with ⟨⟨a, b⟩, habC, hab_eq⟩
          rcases Prod.ext_iff.mp hab_eq with ⟨rfl, rfl⟩
          exact habC
        · rintro ⟨⟨⟨a, b⟩, habC, hab_eq⟩, hnot⟩
          rcases Prod.ext_iff.mp hab_eq with ⟨rfl, rfl⟩
          refine ⟨habC, fun hfreq ↦ hnot ?_⟩
          exact hfreq.mono fun z hz ↦ ⟨(a, z), hz, rfl⟩
      rw [hswap_pre]
      have hmp : MeasureTheory.MeasurePreserving Prod.swap
          (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ))
          (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) := by
        rw [MeasureTheory.Measure.volume_eq_prod]
        exact MeasureTheory.Measure.measurePreserving_swap
      exact hmp.quasiMeasurePreserving.preimage_null hC'_iso0
    exact MeasureTheory.measure_mono_null hC_sub
      (MeasureTheory.measure_union_null hCx0 hCy0)
  exact MeasureTheory.measure_mono_null hcover (MeasureTheory.measure_iUnion_null hpiece)

private lemma hausdorffMeasure_graph_image_eq_zero {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    {g : (ℝ × ℝ) → ℝ} (hg : ContDiffOn ℝ 2 g V) {E : Set (ℝ × ℝ)} (hEV : E ⊆ V)
    (hE0 : MeasureTheory.volume E = 0) :
    MeasureTheory.Measure.hausdorffMeasure 2 ((fun p : ℝ × ℝ ↦ (p.1, p.2, g p)) '' E) = 0 := by
  let graph : (ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun p ↦ (p.1, p.2, g p)
  have hgraph_cont : ContDiffOn ℝ 2 graph V :=
    contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.prodMk hg)
  have hgraph_fd : ContinuousOn (fderiv ℝ graph) V :=
    hgraph_cont.continuousOn_fderiv_of_isOpen hV (by decide)
  let B (q : (ℚ × ℚ) × ℚ) : Set (ℝ × ℝ) :=
    Metric.closedBall ((q.1.1 : ℝ), (q.1.2 : ℝ)) (q.2 : ℝ)
  let I : Type := {q : (ℚ × ℚ) × ℚ // B q ⊆ V}
  have hcover : E ⊆ ⋃ q : I, E ∩ B q.1 := by
    intro p hpE
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV p (hEV hpE)
    obtain ⟨a₁, ha₁l, ha₁r⟩ := exists_rat_btwn
      (show p.1 - ε / 4 < p.1 + ε / 4 by linarith)
    obtain ⟨a₂, ha₂l, ha₂r⟩ := exists_rat_btwn
      (show p.2 - ε / 4 < p.2 + ε / 4 by linarith)
    obtain ⟨r, hrl, hrr⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
    have hdp : dist p ((a₁ : ℝ), (a₂ : ℝ)) < ε / 4 := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor <;> rw [Real.dist_eq, abs_lt] <;> constructor <;> linarith
    have hsub : B ((a₁, a₂), r) ⊆ V := fun x hx ↦ hball <| by
      rw [Metric.mem_closedBall] at hx
      rw [Metric.mem_ball]
      linarith [dist_triangle x ((a₁ : ℝ), (a₂ : ℝ)) p, dist_comm ((a₁ : ℝ), (a₂ : ℝ)) p]
    refine Set.mem_iUnion.mpr ⟨⟨((a₁, a₂), r), hsub⟩, hpE, ?_⟩
    dsimp only [B]
    rw [Metric.mem_closedBall]
    exact hdp.le.trans hrl.le
  have hpiece : ∀ q : I,
      MeasureTheory.Measure.hausdorffMeasure 2 (graph '' (E ∩ B q.1)) = 0 := by
    rintro ⟨q, hqV⟩
    obtain ⟨C, hC⟩ := (isCompact_closedBall ((q.1.1 : ℝ), (q.1.2 : ℝ))
      (q.2 : ℝ)).exists_bound_of_continuousOn (hgraph_fd.mono hqV)
    let K : NNReal := ⟨max C 0, le_max_right C 0⟩
    have hlip : LipschitzOnWith K graph (B q) := by
      refine (convex_closedBall _ _).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · exact (hgraph_cont.differentiableOn (by decide) x (hqV hx)).differentiableAt
          (hV.mem_nhds (hqV hx))
      · change ‖fderiv ℝ graph x‖ ≤ (K : ℝ)
        exact (hC x hx).trans (le_max_left C 0)
    have hle := (hlip.mono (Set.inter_subset_right (s := E))).hausdorffMeasure_image_le
      (by norm_num : (0 : ℝ) ≤ 2)
    have hE_h0 : MeasureTheory.Measure.hausdorffMeasure 2 (E ∩ B q) = 0 := by
      rw [MeasureTheory.hausdorffMeasure_prod_real]
      exact MeasureTheory.measure_mono_null Set.inter_subset_left hE0
    rw [hE_h0, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  refine nonpos_iff_eq_zero.mp ?_
  calc MeasureTheory.Measure.hausdorffMeasure 2 (graph '' E)
      ≤ MeasureTheory.Measure.hausdorffMeasure 2 (⋃ q : I, graph '' (E ∩ B q.1)) := by
        refine MeasureTheory.measure_mono ?_
        rintro _ ⟨p, hpE, rfl⟩
        obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hcover hpE)
        exact Set.mem_iUnion.mpr ⟨q, ⟨p, hq, rfl⟩⟩
    _ = 0 := MeasureTheory.measure_iUnion_null hpiece

/-- For any open set `V ⊆ ℝ × ℝ` and $C^2$ function `g : (ℝ × ℝ) → ℝ` on `V`, the characteristic
points of the graph surface `z = g(x, y)` (where `dim (ker dΦ_p ∩ ker τ_p) ≠ 1` for
`Φ(x, y, z) = z - g(x, y)`) form a set of 2-dimensional Lebesgue measure zero in `V`. -/
theorem volume_characteristicSet_graph_eq_zero {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    {g : (ℝ × ℝ) → ℝ} (hg : ContDiffOn ℝ 2 g V) :
    let Φ : (ℝ × ℝ × ℝ) → ℝ := fun p ↦ p.2.2 - g (p.1, p.2.1)
    MeasureTheory.volume {xy ∈ V |
      Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ Φ (xy.1, xy.2, g xy) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) :
          Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
          LinearMap.ker (tauForm (xy.1, xy.2, g xy) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) ≠ 1} = 0 := by
  intro Φ
  have heq : {xy ∈ V |
      Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ Φ (xy.1, xy.2, g xy) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) :
          Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
          LinearMap.ker (tauForm (xy.1, xy.2, g xy) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) ≠ 1} =
      {p ∈ V | fderiv ℝ g p (1, 0) = -p.2 / 2 ∧ fderiv ℝ g p (0, 1) = p.1 / 2} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, ne_eq, finrank_ker_fderiv_inf_ker_tauForm_eq_one_iff, not_not,
      Prod.ext_iff]
    refine and_congr_right fun hxy ↦ ?_
    have hg_at : DifferentiableAt ℝ g (x, y) :=
      (hg.differentiableOn (by decide) (x, y) hxy).differentiableAt (hV.mem_nhds hxy)
    let projXY : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    let projZ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hΦ_fd : HasFDerivAt Φ (projZ - (fderiv ℝ g (x, y)).comp projXY) (x, y, g (x, y)) :=
      projZ.hasFDerivAt.sub (hg_at.hasFDerivAt.comp (x, y, g (x, y)) projXY.hasFDerivAt)
    have hX : Heisenberg.derivX Φ (x, y, g (x, y)) = -y / 2 - fderiv ℝ g (x, y) (1, 0) := by
      rw [Heisenberg.derivX_def, hΦ_fd.fderiv, Heisenberg.vecX_def]
      simp [projZ, projXY]
    have hY : Heisenberg.derivY Φ (x, y, g (x, y)) = x / 2 - fderiv ℝ g (x, y) (0, 1) := by
      rw [Heisenberg.derivY_def, hΦ_fd.fderiv, Heisenberg.vecY_def]
      simp [projZ, projXY]
    rw [hX, hY]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [heq]
  exact volume_graph_charSet_eq_zero hV hg

/-- For any open set `V ⊆ ℝ × ℝ` and $C^2$ function `g : (ℝ × ℝ) → ℝ` on `V`, the characteristic
points on the graph `{(x, y, g(x, y)) | (x, y) ∈ V}` have 2-dimensional Hausdorff measure zero, so
the graph is horizontally transversal `μH[2]`-almost everywhere. -/
theorem hausdorffMeasure_characteristicSet_graph_eq_zero {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    {g : (ℝ × ℝ) → ℝ} (hg : ContDiffOn ℝ 2 g V) :
    let Φ : (ℝ × ℝ × ℝ) → ℝ := fun p ↦ p.2.2 - g (p.1, p.2.1)
    let G : Set (ℝ × ℝ × ℝ) := (fun xy : ℝ × ℝ ↦ (xy.1, xy.2, g xy)) '' V
    MeasureTheory.Measure.hausdorffMeasure 2 {p ∈ G |
      Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ Φ p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) :
          Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
          LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) ≠ 1} = 0 := by
  intro Φ G
  let E := {xy ∈ V |
    Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ Φ (xy.1, xy.2, g xy) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) :
        Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
        LinearMap.ker (tauForm (xy.1, xy.2, g xy) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) ≠ 1}
  have hsub : {p ∈ G |
      Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ Φ p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) :
          Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
          LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) ≠ 1} ⊆
      (fun xy : ℝ × ℝ ↦ (xy.1, xy.2, g xy)) '' E := by
    rintro p ⟨⟨xy, hxyV, rfl⟩, hp⟩
    exact ⟨xy, ⟨hxyV, hp⟩, rfl⟩
  exact MeasureTheory.measure_mono_null hsub
    (hausdorffMeasure_graph_image_eq_zero hV hg (Set.sep_subset _ _)
      (volume_characteristicSet_graph_eq_zero hV hg))

/-- General horizontal transversality of smooth surfaces in $\mathbb{H}^1$ (lines 902–906): for
any $C^2$ regular level surface `S = {p ∈ U | Φ p = 0}` (`U` open, `∀ p ∈ S, fderiv ℝ Φ p ≠ 0`),
the characteristic set `{p ∈ S | dim (ker dΦ_p ∩ ker τ_p) ≠ 1}` has 2-dimensional Hausdorff
measure zero. -/
theorem hausdorffMeasure_characteristicSet_eq_zero {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {Φ : (ℝ × ℝ × ℝ) → ℝ} (hΦ : ContDiffOn ℝ 2 Φ U)
    (hreg : ∀ p ∈ U, Φ p = 0 → fderiv ℝ Φ p ≠ 0) :
    let S : Set (ℝ × ℝ × ℝ) := {p ∈ U | Φ p = 0}
    MeasureTheory.Measure.hausdorffMeasure 2 {p ∈ S |
      Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ Φ p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) :
          Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
          LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) ≠ 1} = 0 := by
  intro S
  let charSet : Set (ℝ × ℝ × ℝ) := {p ∈ S |
    Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ Φ p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) :
        Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
        LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) ≠ 1}
  change MeasureTheory.Measure.hausdorffMeasure 2 charSet = 0
  have hloc : ∀ p ∈ charSet, ∃ W : Set (ℝ × ℝ × ℝ),
      IsOpen W ∧ p ∈ W ∧ MeasureTheory.Measure.hausdorffMeasure 2 (charSet ∩ W) = 0 := by
    intro p ⟨⟨hpU, hp0⟩, hp_char⟩
    rw [ne_eq, finrank_ker_fderiv_inf_ker_tauForm_eq_one_iff, not_not] at hp_char
    have hX0 : Heisenberg.derivX Φ p = 0 := congrArg Prod.fst hp_char
    have hY0 : Heisenberg.derivY Φ p = 0 := congrArg Prod.snd hp_char
    have hne_z : fderiv ℝ Φ p (0, 0, 1) ≠ 0 := by
      intro hz0
      apply hreg p hpU hp0
      apply ContinuousLinearMap.ext
      intro v
      have hv : v = v.1 • Heisenberg.vecX p + v.2.1 • Heisenberg.vecY p +
          (v.2.2 + (p.2.1 * v.1 - p.1 * v.2.1) / 2) • (0, 0, 1) := by
        ext <;> simp [Heisenberg.vecX_def, Heisenberg.vecY_def]; ring
      conv_lhs => rw [hv]
      simp only [map_add, map_smul, smul_eq_mul, zero_apply]
      rw [← Heisenberg.derivX_def, ← Heisenberg.derivY_def, hX0, hY0, hz0]
      simp
    let assoc : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
      { toFun := fun q ↦ (q.1.1, q.1.2, q.2)
        invFun := fun q ↦ ((q.1, q.2.1), q.2.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let Φ' : ((ℝ × ℝ) × ℝ) → ℝ := fun q ↦ Φ (assoc q)
    have hΦ_at : ContDiffAt ℝ 2 Φ p := hΦ.contDiffAt (hU.mem_nhds hpU)
    have hΦ'_at : ContDiffAt ℝ 2 Φ' (assoc.symm p) := by
      change ContDiffAt ℝ 2 (Φ ∘ assoc) (assoc.symm p)
      exact hΦ_at.comp (assoc.symm p) assoc.contDiff.contDiffAt
    let L : ℝ →L[ℝ] ℝ := fderiv ℝ Φ' (assoc.symm p) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
    have hL1 : L 1 = fderiv ℝ Φ p (0, 0, 1) := by
      have hfd' : HasFDerivAt Φ' ((fderiv ℝ Φ p).comp (assoc : ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)))
          (assoc.symm p) :=
        (hΦ_at.differentiableAt (by decide)).hasFDerivAt.comp (assoc.symm p) assoc.hasFDerivAt
      simp [L, hfd'.fderiv, assoc]
    have hL_inv : L.IsInvertible := by
      let eL : ℝ ≃L[ℝ] ℝ :=
        { toFun := L
          invFun := fun r ↦ r / L 1
          left_inv := fun r ↦ by
            have hLr : L r = r * L 1 := by simpa [smul_eq_mul] using L.map_smul r 1
            dsimp only
            rw [hLr, mul_div_cancel_right₀ r (by rwa [hL1])]
          right_inv := fun r ↦ by
            have hLr : L (r / L 1) = (r / L 1) * L 1 := by
              simpa [smul_eq_mul] using L.map_smul (r / L 1) 1
            dsimp only
            rw [hLr, div_mul_cancel₀ r (by rwa [hL1])]
          map_add' := L.map_add
          map_smul' := L.map_smul
          continuous_toFun := L.continuous
          continuous_invFun := continuous_id.div_const (L 1) }
      exact ⟨eL, by ext; simp [eL]⟩
    let g := hΦ'_at.implicitFunction (by decide) hL_inv
    have hg_at : ContDiffAt ℝ 2 g (p.1, p.2.1) :=
      hΦ'_at.contDiffAt_implicitFunction (by decide) hL_inv
    obtain ⟨V₁, hV₁_mem, hgV₁⟩ := hg_at.contDiffOn (m := 2) (by simp) (by simp)
    have hev_impl : ∀ᶠ xy in 𝓝 (p.1, p.2.1), Φ (xy.1, xy.2, g xy) = 0 := by
      have h := hΦ'_at.eventually_apply_implicitFunction (by decide) hL_inv
      change ∀ᶠ xy in 𝓝 (p.1, p.2.1), Φ (xy.1, xy.2, g xy) = Φ p at h
      simpa [hp0] using h
    have hev_iff : ∀ᶠ q in 𝓝 p, Φ q = 0 ↔ g (q.1, q.2.1) = q.2.2 := by
      have h := assoc.continuous_invFun.continuousAt.eventually
        (hΦ'_at.eventually_apply_eq_iff_implicitFunction (by decide) hL_inv)
      change ∀ᶠ q in 𝓝 p, Φ q = Φ p ↔ g (q.1, q.2.1) = q.2.2 at h
      simpa [hp0] using h
    have hcont_fd : ContinuousOn (fderiv ℝ Φ) U :=
      hΦ.continuousOn_fderiv_of_isOpen hU (by decide)
    have hfd_ne_nhds : ∀ᶠ q in 𝓝 p, fderiv ℝ Φ q (0, 0, 1) ≠ 0 :=
      ((hcont_fd.continuousAt (hU.mem_nhds hpU)).clm_apply continuousAt_const).eventually_ne
        hne_z
    have hg_cont : ContinuousAt g (p.1, p.2.1) := hg_at.continuousAt
    have hg_self : g (p.1, p.2.1) = p.2.2 :=
      hΦ'_at.implicitFunction_apply_self (by decide) hL_inv
    have hgraph_U : ∀ᶠ xy in 𝓝 (p.1, p.2.1), (xy.1, xy.2, g xy) ∈ U := by
      have hmap : ContinuousAt (fun xy : ℝ × ℝ ↦ (xy.1, xy.2, g xy)) (p.1, p.2.1) :=
        continuousAt_fst.prodMk (continuousAt_snd.prodMk hg_cont)
      exact hmap.preimage_mem_nhds (by simpa [hg_self] using hU.mem_nhds hpU)
    have hV_ev : ∀ᶠ xy in 𝓝 (p.1, p.2.1),
        xy ∈ V₁ ∧ Φ (xy.1, xy.2, g xy) = 0 ∧ (xy.1, xy.2, g xy) ∈ U :=
      Filter.inter_mem hV₁_mem (hev_impl.and hgraph_U)
    obtain ⟨V, hV_sub, hV_open, hpV⟩ := mem_nhds_iff.mp hV_ev
    have hgV : ContDiffOn ℝ 2 g V := hgV₁.mono fun _ hx ↦ (hV_sub hx).1
    have hW_ev : ∀ᶠ q in 𝓝 p,
        q ∈ U ∧ (q.1, q.2.1) ∈ V ∧ fderiv ℝ Φ q (0, 0, 1) ≠ 0 ∧
          (Φ q = 0 ↔ g (q.1, q.2.1) = q.2.2) :=
      Filter.inter_mem (hU.mem_nhds hpU)
        (Filter.inter_mem
          ((continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)).preimage_mem_nhds
            (hV_open.mem_nhds hpV))
          (hfd_ne_nhds.and hev_iff))
    obtain ⟨W, hW_sub, hW_open, hpW⟩ := mem_nhds_iff.mp hW_ev
    refine ⟨W, hW_open, hpW, ?_⟩
    let E_g := {xy ∈ V | fderiv ℝ g xy (1, 0) = -xy.2 / 2 ∧ fderiv ℝ g xy (0, 1) = xy.1 / 2}
    have hsub_char : charSet ∩ W ⊆ (fun xy : ℝ × ℝ ↦ (xy.1, xy.2, g xy)) '' E_g := by
      rintro q ⟨⟨⟨hqU, hq0⟩, hq_char⟩, hqW⟩
      obtain ⟨_, hqV, hqz_ne, hq_iff⟩ := hW_sub hqW
      have hqg : g (q.1, q.2.1) = q.2.2 := hq_iff.mp hq0
      have hq_eq : (q.1, q.2.1, g (q.1, q.2.1)) = q := Prod.ext rfl (Prod.ext rfl hqg)
      rw [ne_eq, finrank_ker_fderiv_inf_ker_tauForm_eq_one_iff, not_not, Prod.ext_iff] at hq_char
      dsimp only at hq_char
      have hconst0 : (fun xy : ℝ × ℝ ↦ Φ (xy.1, xy.2, g xy)) =ᶠ[𝓝 (q.1, q.2.1)] fun _ ↦ 0 :=
        Filter.eventually_of_mem (hV_open.mem_nhds hqV) fun xy hxy ↦ (hV_sub hxy).2.1
      have hg_diff : DifferentiableAt ℝ g (q.1, q.2.1) :=
        (hgV.differentiableOn (by decide) (q.1, q.2.1) hqV).differentiableAt
          (hV_open.mem_nhds hqV)
      have hΦ_diff : DifferentiableAt ℝ Φ q :=
        (hΦ.differentiableOn (by decide) q hqU).differentiableAt (hU.mem_nhds hqU)
      let lift : (ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun xy ↦ (xy.1, xy.2, g xy)
      have hlift_fd : HasFDerivAt lift
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ g (q.1, q.2.1))))
          (q.1, q.2.1) :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk hg_diff.hasFDerivAt)
      have hcomp_fd : HasFDerivAt (fun xy ↦ Φ (lift xy))
          ((fderiv ℝ Φ q).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ g (q.1, q.2.1)))))
          (q.1, q.2.1) := by
        have hΦ_diff' : DifferentiableAt ℝ Φ (lift (q.1, q.2.1)) := hq_eq.symm ▸ hΦ_diff
        have hc := hΦ_diff'.hasFDerivAt.comp (q.1, q.2.1) hlift_fd
        dsimp only [lift] at hc
        rw [hq_eq] at hc
        exact hc
      have hfd_zero : fderiv ℝ (fun xy ↦ Φ (lift xy)) (q.1, q.2.1) = 0 := by
        rw [hconst0.fderiv_eq]; simp
      rw [hcomp_fd.fderiv] at hfd_zero
      have hv1 : fderiv ℝ Φ q (1, 0, fderiv ℝ g (q.1, q.2.1) (1, 0)) = 0 := by
        simpa using DFunLike.congr_fun hfd_zero (1, 0)
      have hv2 : fderiv ℝ Φ q (0, 1, fderiv ℝ g (q.1, q.2.1) (0, 1)) = 0 := by
        simpa using DFunLike.congr_fun hfd_zero (0, 1)
      have hdec1 : ((1 : ℝ), (0 : ℝ), fderiv ℝ g (q.1, q.2.1) (1, 0)) =
          Heisenberg.vecX q + (fderiv ℝ g (q.1, q.2.1) (1, 0) + q.2.1 / 2) • (0, 0, 1) := by
        ext <;> simp [Heisenberg.vecX_def]; ring
      have hdec2 : ((0 : ℝ), (1 : ℝ), fderiv ℝ g (q.1, q.2.1) (0, 1)) =
          Heisenberg.vecY q + (fderiv ℝ g (q.1, q.2.1) (0, 1) - q.1 / 2) • (0, 0, 1) := by
        ext <;> simp [Heisenberg.vecY_def]
      rw [hdec1, map_add, map_smul, smul_eq_mul, ← Heisenberg.derivX_def, hq_char.1,
        zero_add, mul_eq_zero] at hv1
      rw [hdec2, map_add, map_smul, smul_eq_mul, ← Heisenberg.derivY_def, hq_char.2,
        zero_add, mul_eq_zero] at hv2
      have hgx : fderiv ℝ g (q.1, q.2.1) (1, 0) = -q.2.1 / 2 := by
        linarith [hv1.resolve_right hqz_ne]
      have hgy : fderiv ℝ g (q.1, q.2.1) (0, 1) = q.1 / 2 := by
        linarith [hv2.resolve_right hqz_ne]
      exact ⟨(q.1, q.2.1), ⟨hqV, hgx, hgy⟩, hq_eq⟩
    exact MeasureTheory.measure_mono_null hsub_char
      (hausdorffMeasure_graph_image_eq_zero hV_open hgV (Set.sep_subset _ _)
        (volume_graph_charSet_eq_zero hV_open hgV))
  choose W hW_open hpW hW_zero using fun p : charSet ↦ hloc p.1 p.2
  obtain ⟨T, hTc, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable W hW_open
  have hcov : charSet ⊆ ⋃ p ∈ T, charSet ∩ W p := by
    intro x hx
    have hxU : x ∈ ⋃ p : charSet, W p := Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hpW ⟨x, hx⟩⟩
    rw [← hT_cov] at hxU
    obtain ⟨p, hpT, hpW'⟩ := Set.mem_iUnion₂.mp hxU
    exact Set.mem_iUnion₂.mpr ⟨p, hpT, hx, hpW'⟩
  refine MeasureTheory.measure_mono_null hcov ?_
  have : Countable T := hTc.to_subtype
  rw [Set.biUnion_eq_iUnion]
  exact MeasureTheory.measure_iUnion_null fun p ↦ hW_zero p.1

/-- Almost-everywhere horizontal transversality of smooth surfaces in $\mathbb{H}^1$
(lines 902–906): for any $C^2$ regular level surface `S = {p ∈ U | Φ p = 0}`,
`dim (ker dΦ_p ∩ ker τ_p) = 1` holds for `μH[2]`-almost every `p ∈ S`. -/
theorem ae_horizontal_transversal_of_regularSurface {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {Φ : (ℝ × ℝ × ℝ) → ℝ} (hΦ : ContDiffOn ℝ 2 Φ U)
    (hreg : ∀ p ∈ U, Φ p = 0 → fderiv ℝ Φ p ≠ 0) :
    let S : Set (ℝ × ℝ × ℝ) := {p ∈ U | Φ p = 0}
    ∀ᵐ p ∂(MeasureTheory.Measure.hausdorffMeasure 2 |>.restrict S),
      Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ Φ p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) :
          Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
          LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) = 1 := by
  intro S
  have hS_meas : MeasurableSet S := by
    have hopen : IsOpen {p ∈ U | Φ p ≠ 0} := by
      rw [isOpen_iff_mem_nhds]
      intro p ⟨hpU, hpne⟩
      have hnhds : {q | Φ q ≠ 0} ∈ 𝓝 p :=
        (hΦ.continuousOn.continuousAt (hU.mem_nhds hpU)).preimage_mem_nhds
          (isOpen_ne.mem_nhds hpne)
      exact Filter.inter_mem (hU.mem_nhds hpU) hnhds
    rw [show S = U \ {p ∈ U | Φ p ≠ 0} by ext p; simp [S]]
    exact hU.measurableSet.diff hopen.measurableSet
  rw [MeasureTheory.ae_iff, MeasureTheory.Measure.restrict_apply' hS_meas]
  have heq : {p | ¬Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ Φ p :
      (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) : Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
      LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) = 1} ∩ S =
      {p ∈ S | Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ Φ p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) :
        Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
        LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) ≠ 1} := by
    ext p; simp [and_comm]
  rw [heq]
  exact hausdorffMeasure_characteristicSet_eq_zero hU hΦ hreg

/-- On the minimum-energy ellipsoid `S = {p | ellipsoidDefiningFun k F₃ p = 0}` (`0 < k`,
`0 < F₃`), the characteristic set `{p ∈ S | dim (ker dΦ_p ∩ ker τ_p) ≠ 1}` has 2-dimensional
Hausdorff measure zero. -/
theorem hausdorffMeasure_ellipsoid_characteristic_eq_zero {k F₃ : ℝ} (hk : 0 < k) (hF3 : 0 < F₃) :
    let S : Set (ℝ × ℝ × ℝ) := {p | ellipsoidDefiningFun k F₃ p = 0}
    MeasureTheory.Measure.hausdorffMeasure 2 {p ∈ S |
      Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ (ellipsoidDefiningFun k F₃) p :
          (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) : Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
          LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) ≠ 1} = 0 := by
  intro S
  have hsub : {p ∈ S |
      Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ (ellipsoidDefiningFun k F₃) p :
          (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) : Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
          LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) ≠ 1} ⊆
      ({(0, 0, F₃ / (2 * k)), (0, 0, -(F₃ / (2 * k)))} : Set (ℝ × ℝ × ℝ)) := by
    intro p ⟨hp, hne⟩
    have hnot := (ellipsoid_horizontal_transversal_iff hk hF3 hp).2.2
    by_contra hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
    exact hne (hnot.mpr hmem)
  have := MeasureTheory.Measure.nullSingletonClass_hausdorff (ℝ × ℝ × ℝ)
    (by norm_num : (0 : ℝ) < 2)
  exact MeasureTheory.measure_mono_null hsub ((Set.toFinite _).measure_zero _)

/-- The minimum-energy ellipsoid is horizontally transversal `μH[2]`-almost everywhere. -/
theorem ae_ellipsoid_horizontal_transversal {k F₃ : ℝ} (hk : 0 < k) (hF3 : 0 < F₃) :
    let S : Set (ℝ × ℝ × ℝ) := {p | ellipsoidDefiningFun k F₃ p = 0}
    ∀ᵐ p ∂(MeasureTheory.Measure.hausdorffMeasure 2 |>.restrict S),
      Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ (ellipsoidDefiningFun k F₃) p :
          (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) : Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
          LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) = 1 := by
  intro S
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (ellipsoidDefiningFun k F₃) := by
      rw [show ellipsoidDefiningFun k F₃ = fun q : ℝ × ℝ × ℝ ↦
        4 * k ^ 2 * q.2.2 ^ 2 + k * F₃ * (q.1 ^ 2 + q.2.1 ^ 2) - F₃ ^ 2 from
        funext fun q ↦ ellipsoidDefiningFun_def k F₃ q]
      fun_prop
    exact (isClosed_singleton.preimage hcont).measurableSet
  rw [MeasureTheory.ae_iff, MeasureTheory.Measure.restrict_apply' hS_meas]
  have heq : {p | ¬Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ
      (ellipsoidDefiningFun k F₃) p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) :
      Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
      LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) = 1} ∩ S =
      {p ∈ S | Module.finrank ℝ ↥((LinearMap.ker (fderiv ℝ (ellipsoidDefiningFun k F₃) p :
        (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) : Submodule ℝ (ℝ × ℝ × ℝ)) ⊓
        LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)) ≠ 1} := by
    ext p; simp [and_comm]
  rw [heq]
  exact hausdorffMeasure_ellipsoid_characteristic_eq_zero hk hF3

end HorizontalTransversality

end HeisenbergKepler

end Papers.arxiv_2311_15746
