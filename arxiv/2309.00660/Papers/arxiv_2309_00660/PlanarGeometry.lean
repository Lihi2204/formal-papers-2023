module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Giovanni Mascali,
   "Forest fire spreading: a nonlinear stochastic model continuous in space and time",
   arXiv:2309.00660 (v1), https://arxiv.org/abs/2309.00660. Original paper copyright (c) 2023
   Roberto Beneduci, Giovanni Mascali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Planar Geometry and Wind-Slope Laws for Forest Fire Spreading

Formalization in Lean 4 (under standard Lean axioms) of the planar Euclidean wildland geometry
and Rothermel/Trunfio empirical wind and slope effect laws from Section 3 of
Roberto Beneduci and Giovanni Mascali, *Forest fire spreading: a nonlinear stochastic model
continuous in space and time* (`arXiv:2309.00660v1`).

## Main declarations

- `Papers.arxiv_2309_00660.fireDistance`: Euclidean distance $\|\mathbf{x} - \mathbf{y}\|$ on
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2309_00660.planarUnitVector`,
  `Papers.arxiv_2309_00660.planarOrthogonalUnit`: orthonormal wind-aligned frame.
- `Papers.arxiv_2309_00660.planarAngle`, `Papers.arxiv_2309_00660.displacementAngle`: polar
  angles in $(-\pi, \pi]$ via `Complex.arg`.
- `Papers.arxiv_2309_00660.resultantWindSlopeVector`: resultant wind-slope vector
  $\mathbf{v} = \mathbf{v}_w + \mathbf{v}_s$.
- `Papers.arxiv_2309_00660.windEffectModulus`,
  `Papers.arxiv_2309_00660.slopeEffectModulus`: empirical Rothermel/Trunfio wind and terrain
  slope moduli.

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex`, Section 3 (`\label{numsim}`, lines 481–496):
  distance $\rho := |\mathbf{x} - \mathbf{y}|$, displacement angle $\varphi$, resultant vector
  $\mathbf{v} = \mathbf{v}_w + \mathbf{v}_s$, wind effect $|\mathbf{v}_w|$, and slope effect
  $|\mathbf{v}_s|$.

## Formalization Notes

- On line 491, the manuscript prints `(\beta/\beta_{op}^{-E})` with `-E` inside the parentheses
  on `\beta_{op}`; formalized here as $(\beta / \beta_{\mathrm{op}})^{-E}$ matching
  Rothermel/Trunfio (see `Papers/arxiv_2309_00660/Errata.lean` and
  `README.md#formalization-notes`).
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2309_00660

/-! ### Planar Euclidean Distance and Polar Frames -/

/-- Euclidean distance $\rho(\mathbf{x}, \mathbf{y}) = \|\mathbf{x} - \mathbf{y}\|$ between two
points in the planar wildland domain `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fireDistance (x y : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x - y‖

/-- Definitional unfolding of `fireDistance`. -/
theorem fireDistance_def (x y : EuclideanSpace ℝ (Fin 2)) : fireDistance x y = ‖x - y‖ := by rfl

/-- `fireDistance` agrees with the metric space distance on `EuclideanSpace ℝ (Fin 2)`. -/
theorem fireDistance_eq_dist (x y : EuclideanSpace ℝ (Fin 2)) : fireDistance x y = dist x y := by
  exact (dist_eq_norm x y).symm

@[simp, grind =]
theorem fireDistance_self (x : EuclideanSpace ℝ (Fin 2)) : fireDistance x x = 0 := by
  simp [fireDistance]

/-- Symmetry of the planar Euclidean distance `fireDistance`. -/
theorem fireDistance_comm (x y : EuclideanSpace ℝ (Fin 2)) :
    fireDistance x y = fireDistance y x := by
  rw [fireDistance_eq_dist, fireDistance_eq_dist, dist_comm]

@[simp]
theorem fireDistance_nonneg (x y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ fireDistance x y := by
  exact norm_nonneg (x - y)

@[simp, grind =]
theorem fireDistance_eq_zero {x y : EuclideanSpace ℝ (Fin 2)} :
    fireDistance x y = 0 ↔ x = y := by
  exact norm_sub_eq_zero_iff

/-- Strict positivity of `fireDistance x y` holds if and only if `x ≠ y`. -/
theorem fireDistance_pos_iff {x y : EuclideanSpace ℝ (Fin 2)} :
    0 < fireDistance x y ↔ x ≠ y := by
  exact norm_sub_pos_iff

/-- Triangle inequality for `fireDistance`. -/
theorem fireDistance_triangle (x y z : EuclideanSpace ℝ (Fin 2)) :
    fireDistance x z ≤ fireDistance x y + fireDistance y z := by
  simpa only [fireDistance_eq_dist] using dist_triangle x y z

/-- Unit vector $(\cos \theta, \sin \theta)$ in `EuclideanSpace ℝ (Fin 2)` at polar angle $\theta$
with the positive $x$-axis. -/
noncomputable def planarUnitVector (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Definitional unfolding of `planarUnitVector`. -/
theorem planarUnitVector_def (θ : ℝ) :
    planarUnitVector θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl

@[simp, grind =]
theorem planarUnitVector_apply_zero (θ : ℝ) : planarUnitVector θ 0 = Real.cos θ := by rfl

@[simp, grind =]
theorem planarUnitVector_apply_one (θ : ℝ) : planarUnitVector θ 1 = Real.sin θ := by rfl

/-- `planarUnitVector θ` has Euclidean norm equal to $1$. -/
@[simp]
theorem norm_planarUnitVector (θ : ℝ) : ‖planarUnitVector θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- Unit vector $(-\sin \theta, \cos \theta)$ in `EuclideanSpace ℝ (Fin 2)` orthogonal to
`planarUnitVector θ`. -/
noncomputable def planarOrthogonalUnit (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

/-- Definitional unfolding of `planarOrthogonalUnit`. -/
theorem planarOrthogonalUnit_def (θ : ℝ) :
    planarOrthogonalUnit θ = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] := by rfl

@[simp, grind =]
theorem planarOrthogonalUnit_apply_zero (θ : ℝ) : planarOrthogonalUnit θ 0 = -Real.sin θ := by
  rfl

@[simp, grind =]
theorem planarOrthogonalUnit_apply_one (θ : ℝ) : planarOrthogonalUnit θ 1 = Real.cos θ := by rfl

/-- `planarOrthogonalUnit θ` has Euclidean norm equal to $1$. -/
@[simp]
theorem norm_planarOrthogonalUnit (θ : ℝ) : ‖planarOrthogonalUnit θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have h : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  simp [Fin.sum_univ_two, h]

/-- `planarUnitVector θ` and `planarOrthogonalUnit θ` are orthogonal in
`EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem inner_planarUnitVector_planarOrthogonalUnit (θ : ℝ) :
    ⟪planarUnitVector θ, planarOrthogonalUnit θ⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, planarUnitVector_apply_zero, planarOrthogonalUnit_apply_zero,
    planarUnitVector_apply_one, planarOrthogonalUnit_apply_one, RCLike.inner_apply, conj_trivial]
  ring

@[simp]
theorem inner_planarOrthogonalUnit_planarUnitVector (θ : ℝ) :
    ⟪planarOrthogonalUnit θ, planarUnitVector θ⟫ = 0 := by
  rw [real_inner_comm, inner_planarUnitVector_planarOrthogonalUnit]

/-- Polar angle in $(-\pi, \pi]$ that a planar vector $u \in \mathrm{EuclideanSpace}\ \mathbb{R}\
(\mathrm{Fin}\ 2)$ makes with the positive $x$-axis, defined via `Complex.arg`. -/
noncomputable def planarAngle (u : EuclideanSpace ℝ (Fin 2)) : ℝ := Complex.arg ⟨u 0, u 1⟩

/-- Definitional unfolding of `planarAngle`. -/
theorem planarAngle_def (u : EuclideanSpace ℝ (Fin 2)) :
    planarAngle u = Complex.arg ⟨u 0, u 1⟩ := by rfl

private lemma norm_complex_mk_eq_norm_plane (u : EuclideanSpace ℝ (Fin 2)) :
    ‖(⟨u 0, u 1⟩ : ℂ)‖ = ‖u‖ := by
  rw [Complex.norm_def, Complex.normSq_mk, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, sq]

private lemma complex_mk_ne_zero_of_ne_zero {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    (⟨u 0, u 1⟩ : ℂ) ≠ 0 := by
  intro hc
  apply hu
  ext i
  fin_cases i
  · exact congr_arg Complex.re hc
  · exact congr_arg Complex.im hc

/-- For any nonzero planar vector $u$, $\cos(\mathrm{planarAngle}(u)) = u_0 / \|u\|$. -/
theorem cos_planarAngle {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    Real.cos (planarAngle u) = u 0 / ‖u‖ := by
  rw [planarAngle, Complex.cos_arg (complex_mk_ne_zero_of_ne_zero hu),
    norm_complex_mk_eq_norm_plane]

/-- For any planar vector $u$, $\sin(\mathrm{planarAngle}(u)) = u_1 / \|u\|$. -/
theorem sin_planarAngle (u : EuclideanSpace ℝ (Fin 2)) :
    Real.sin (planarAngle u) = u 1 / ‖u‖ := by
  rw [planarAngle, Complex.sin_arg, norm_complex_mk_eq_norm_plane]

/-- Scaling `planarUnitVector θ` by $r > 0$ preserves $\cos(\varphi - \bar\varphi)$. -/
theorem cos_planarAngle_sub_of_pos_smul {r : ℝ} (hr : 0 < r) (θ φBar : ℝ) :
    Real.cos (planarAngle (r • planarUnitVector θ) - φBar) = Real.cos (θ - φBar) := by
  have hnorm : ‖r • planarUnitVector θ‖ = r := by
    rw [norm_smul, norm_planarUnitVector, mul_one, Real.norm_of_nonneg hr.le]
  have hne : r • planarUnitVector θ ≠ 0 := by
    intro h0
    have hnorm0 : ‖r • planarUnitVector θ‖ = 0 := by simp [h0]
    linarith
  rw [Real.cos_sub, Real.cos_sub, cos_planarAngle hne, sin_planarAngle, hnorm]
  simp [mul_div_cancel_left₀ _ hr.ne']

/-- A vector $(-r, 0)$ with $r > 0$ pointing along the negative $x$-axis has polar angle $\pi$. -/
theorem planarAngle_neg_xaxis {r : ℝ} (hr : 0 < r) :
    planarAngle (WithLp.toLp 2 ![-r, 0]) = Real.pi := by
  rw [planarAngle_def]
  change Complex.arg ((-r : ℝ) : ℂ) = Real.pi
  exact Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hr)

/-- Angle $\varphi(\mathbf{x}, \mathbf{y})$ that the displacement vector $\mathbf{x} - \mathbf{y}$
makes with the positive $x$-axis. -/
noncomputable def displacementAngle (x y : EuclideanSpace ℝ (Fin 2)) : ℝ := planarAngle (x - y)

/-- Definitional unfolding of `displacementAngle`. -/
theorem displacementAngle_def (x y : EuclideanSpace ℝ (Fin 2)) :
    displacementAngle x y = planarAngle (x - y) := by rfl

/-- Displacing $\mathbf{y}$ by $r \cdot \mathrm{planarUnitVector}\ \theta$ with $r > 0$ realizes
$\cos(\varphi - \bar\varphi) = \cos(\theta - \bar\varphi)$. -/
theorem cos_displacementAngle_add_smul {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin 2)) (θ φBar : ℝ) :
    Real.cos (displacementAngle (y + r • planarUnitVector θ) y - φBar) =
      Real.cos (θ - φBar) := by
  rw [displacementAngle, add_sub_cancel_left]
  exact cos_planarAngle_sub_of_pos_smul hr θ φBar

/-! ### Resultant Wind-Slope Vector and Empirical Rothermel/Trunfio Moduli -/

/-- Resultant wind-slope vector $\mathbf{v} = \mathbf{v}_w + \mathbf{v}_s$ combining the wind
component $\mathbf{v}_w$ and the maximum-slope component $\mathbf{v}_s$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def resultantWindSlopeVector (vw vs : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vw + vs

/-- Definitional unfolding of `resultantWindSlopeVector`. -/
theorem resultantWindSlopeVector_def (vw vs : EuclideanSpace ℝ (Fin 2)) :
    resultantWindSlopeVector vw vs = vw + vs := by rfl

@[simp, grind =]
theorem resultantWindSlopeVector_apply (vw vs : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    resultantWindSlopeVector vw vs i = vw i + vs i := by rfl

@[simp, grind =]
theorem resultantWindSlopeVector_zero_right (vw : EuclideanSpace ℝ (Fin 2)) :
    resultantWindSlopeVector vw 0 = vw := by exact add_zero vw

@[simp, grind =]
theorem resultantWindSlopeVector_zero_left (vs : EuclideanSpace ℝ (Fin 2)) :
    resultantWindSlopeVector 0 vs = vs := by exact zero_add vs

/-- Empirical Rothermel/Trunfio wind effect modulus
$C (3.281\,\nu)^B (\beta / \beta_{\mathrm{op}})^{-E}$, where $\nu$ is the wind speed, $\beta$ is
the fuel-bed packing ratio, $\beta_{\mathrm{op}}$ is the optimum packing ratio, and $C, B, E$ are
fuel-particle size coefficients. -/
noncomputable def windEffectModulus (C B E ν β βop : ℝ) : ℝ :=
  C * (3.281 * ν) ^ B * (β / βop) ^ (-E)

/-- Definitional unfolding of `windEffectModulus`. -/
theorem windEffectModulus_def (C B E ν β βop : ℝ) :
    windEffectModulus C B E ν β βop = C * (3.281 * ν) ^ B * (β / βop) ^ (-E) := by rfl

/-- Non-negativity of `windEffectModulus` for non-negative $C, \nu, \beta$ and positive optimum
packing ratio $\beta_{\mathrm{op}} > 0$. -/
theorem windEffectModulus_nonneg {C B E ν β βop : ℝ}
    (hC : 0 ≤ C) (hν : 0 ≤ ν) (hβ : 0 ≤ β) (hβop : 0 < βop) :
    0 ≤ windEffectModulus C B E ν β βop := by
  rw [windEffectModulus_def]
  have h1 : 0 ≤ (3.281 * ν) ^ B := Real.rpow_nonneg (by positivity) B
  have h2 : 0 ≤ (β / βop) ^ (-E) := Real.rpow_nonneg (div_nonneg hβ hβop.le) (-E)
  exact mul_nonneg (mul_nonneg hC h1) h2

/-- Strict positivity of `windEffectModulus` when $C > 0$, $\nu > 0$, $\beta > 0$, and
$\beta_{\mathrm{op}} > 0$. -/
theorem windEffectModulus_pos {C B E ν β βop : ℝ}
    (hC : 0 < C) (hν : 0 < ν) (hβ : 0 < β) (hβop : 0 < βop) :
    0 < windEffectModulus C B E ν β βop := by
  rw [windEffectModulus_def]
  have h1 : 0 < (3.281 * ν) ^ B := Real.rpow_pos_of_pos (by positivity) B
  have h2 : 0 < (β / βop) ^ (-E) := Real.rpow_pos_of_pos (div_pos hβ hβop) (-E)
  exact mul_pos (mul_pos hC h1) h2

/-- Empirical Rothermel/Trunfio terrain-slope effect modulus
$5.275\,\beta^{-0.3} (\tan \omega)^2$, where $\beta$ is the fuel-bed packing ratio and $\omega$ is
the terrain slope angle in radians. -/
noncomputable def slopeEffectModulus (β ω : ℝ) : ℝ := 5.275 * β ^ (-0.3 : ℝ) * (Real.tan ω) ^ 2

/-- Definitional unfolding of `slopeEffectModulus`. -/
theorem slopeEffectModulus_def (β ω : ℝ) :
    slopeEffectModulus β ω = 5.275 * β ^ (-0.3 : ℝ) * (Real.tan ω) ^ 2 := by rfl

/-- Non-negativity of `slopeEffectModulus` for positive packing ratio $\beta > 0$. -/
theorem slopeEffectModulus_nonneg {β : ℝ} (hβ : 0 < β) (ω : ℝ) :
    0 ≤ slopeEffectModulus β ω := by
  rw [slopeEffectModulus_def]
  have h1 : 0 ≤ β ^ (-0.3 : ℝ) := Real.rpow_nonneg hβ.le (-0.3 : ℝ)
  have h2 : 0 ≤ (Real.tan ω) ^ 2 := sq_nonneg (Real.tan ω)
  positivity

/-- At flat terrain ($\omega = 0$), the slope effect modulus vanishes identically. -/
@[simp, grind =]
theorem slopeEffectModulus_zero_right (β : ℝ) : slopeEffectModulus β 0 = 0 := by
  simp [slopeEffectModulus]

/-- Strict positivity of `slopeEffectModulus` when $\beta > 0$ and $\tan \omega \ne 0$. -/
theorem slopeEffectModulus_pos {β ω : ℝ} (hβ : 0 < β) (hω : Real.tan ω ≠ 0) :
    0 < slopeEffectModulus β ω := by
  rw [slopeEffectModulus_def]
  have h1 : 0 < β ^ (-0.3 : ℝ) := Real.rpow_pos_of_pos hβ (-0.3 : ℝ)
  have h2 : 0 < (Real.tan ω) ^ 2 := sq_pos_of_ne_zero hω
  positivity

end Papers.arxiv_2309_00660

end
