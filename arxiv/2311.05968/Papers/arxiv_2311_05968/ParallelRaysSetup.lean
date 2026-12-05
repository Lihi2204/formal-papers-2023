module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Charitos, Ioannis
   Papadoperakis, Georgios Tsapogas, "Geometries on Polygons in the unit disc",
   arXiv:2311.05968, https://arxiv.org/abs/2311.05968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_05968/README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2311_05968.CurveModels
public import Papers.arxiv_2311_05968.PrescribedGeodesicMetric

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Compactness.Compact

/-!
# Uniform Directional Bounds and Parallel Rays Along a Polygon Side

Formalizes the Claim of Section 5 of Charalampos Charitos, Ioannis
Papadoperakis, and Georgios Tsapogas, *Geometries on Polygons in the unit disc*
(`arXiv:2311.05968`), together with the companion same-limit vanishing theorem needed for
Theorem `\ref{nonisometric}`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_05968.det2`,
  `Papers.arxiv_2311_05968.sin_half_sub_cwArcLen_eq_det2`,
  `Papers.arxiv_2311_05968.sin_half_arcLenAvoiding_eq_abs_det2`,
  `Papers.arxiv_2311_05968.sin_half_arcLenAvoiding_projPt`:
  the planar determinant and inscribed-angle identities on $\partial\mathbb{D}^2$ and for
  Euclidean boundary projections `euclideanCurveSystem.projPt`.
- `Papers.arxiv_2311_05968.sideUnitDir`,
  `Papers.arxiv_2311_05968.exists_extreme_side_endpoints`,
  `Papers.arxiv_2311_05968.exists_inward_unit_normal`:
  maximal side-segment endpoints and inward unit normal along any side of a Euclidean convex
  polygon in $\mathbb{D}^2$.
- `Papers.arxiv_2311_05968.continuousAt_thetaPseudoDist_of_mem_openSegment`:
  joint continuity of $d_\theta$ at boundary points on an open polygon side away from the
  supporting side-line endpoints.
- `Papers.arxiv_2311_05968.exists_bound_thetaPseudoDist_same_height`:
  uniform directional pseudometric bound $d_\theta(x_n, y_n) \le M$ across all
  $\theta \in \partial\mathbb{D}^2$ and all $n \in \mathbb{N}$ for matching-height sequences
  approaching the interior of a polygon side.
- `Papers.arxiv_2311_05968.polyDist_bounded_of_same_height`,
  `Papers.arxiv_2311_05968.parallel_rays_polyDist_bounded`,
  `Papers.arxiv_2311_05968.isBounded_parallel_rays_polyDist`:
  Section 5 Claim, showing that matching-height sequences along Euclidean
  parallel rays approaching an open side stay at uniformly bounded `polyDist` distance.
- `Papers.arxiv_2311_05968.tendsto_polyDist_zero_of_same_height_same_limit`:
  dominated-convergence vanishing $d(x_n, y_n) \to 0$ when matching-height sequences converge to
  the same interior point of a polygon side.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace unitInterval

namespace Papers.arxiv_2311_05968

/-! ### 1. Planar Determinant and Inscribed-Angle Identities -/

/-- Oriented 2D determinant $\det(z, w) = \mathrm{Im}(\bar{z} w) = z_x w_y - z_y w_x$ on
$\mathbb{C} \cong \mathbb{R}^2$. -/
def det2 (z w : ℂ) : ℝ :=
  (star z * w).im

theorem det2_def (z w : ℂ) : det2 z w = (star z * w).im := by rfl

theorem det2_eq_re_im (z w : ℂ) : det2 z w = z.re * w.im - z.im * w.re := by
  rw [det2_def]
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

@[simp]
theorem det2_self (z : ℂ) : det2 z z = 0 := by rw [det2_eq_re_im]; ring

theorem det2_anticomm (z w : ℂ) : det2 z w = -det2 w z := by rw [det2_eq_re_im, det2_eq_re_im]; ring

theorem det2_smul_left (a : ℝ) (z w : ℂ) : det2 (a • z) w = a * det2 z w := by
  rw [det2_eq_re_im, det2_eq_re_im]
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem det2_smul_right (a : ℝ) (z w : ℂ) : det2 z (a • w) = a * det2 z w := by
  rw [det2_anticomm, det2_smul_left, det2_anticomm]; ring

private lemma det2_add_left (z₁ z₂ w : ℂ) : det2 (z₁ + z₂) w = det2 z₁ w + det2 z₂ w := by
  rw [det2_eq_re_im, det2_eq_re_im, det2_eq_re_im]; simp only [Complex.add_re, Complex.add_im]; ring

private lemma det2_add_right (z w₁ w₂ : ℂ) : det2 z (w₁ + w₂) = det2 z w₁ + det2 z w₂ := by
  rw [det2_anticomm, det2_add_left, det2_anticomm w₁, det2_anticomm w₂]; ring

theorem arcLenAvoiding_eq_abs_sub_cwArcLen {θ p q : CirclePt} (hp : p ≠ θ) (hq : q ≠ θ) :
    arcLenAvoiding p q θ = |cwArcLen θ p - cwArcLen θ q| := by
  have haux : ∀ {a b : CirclePt}, a ≠ θ → b ≠ θ → cwArcLen θ a ≤ cwArcLen θ b →
      arcLenAvoiding a b θ = cwArcLen θ b - cwArcLen θ a := by
    intro a b ha _ hle
    by_cases hab : a = b
    · subst hab; simp
    · have hnot : θ ∉ cwArc a b := by
        rw [mem_cwArc_iff_le, not_le]
        linarith [cwArcLen_add_of_le hle, cwArcLen_add_symm ha.symm, cwArcLen_lt_two_pi θ b]
      rw [arcLenAvoiding_def, ite_eq_right hnot]; linarith [cwArcLen_add_of_le hle]
  rcases le_total (cwArcLen θ p) (cwArcLen θ q) with hle | hle
  · rw [haux hp hq hle, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  · by_cases hpq : p = q
    · subst hpq; simp
    · rw [arcLenAvoiding_symm hpq hp.symm hq.symm, haux hq hp hle,
        abs_of_nonneg (sub_nonneg.mpr hle)]

private lemma circlePt_sub_eq_sin_mul_unit {θ p : CirclePt} (hp : p ≠ θ) :
    let φ := cwArcLen θ p
    p.1 - θ.1 = (2 * Real.sin (φ / 2)) •
      (-Complex.I * θ.1 * Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ)))) ∧
      ‖p.1 - θ.1‖ = 2 * Real.sin (φ / 2) := by
  intro φ
  have hsin_pos : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi
    (half_pos (cwArcLen_pos_iff.mpr hp.symm)) (by linarith [cwArcLen_lt_two_pi θ p])
  have hp_eq : p.1 = θ.1 * Complex.exp (-(Complex.I * (φ : ℂ))) := by
    rw [Complex.exp_neg, exp_I_mul_cwArcLen θ p, inv_div, mul_div_cancel₀ _ (circlePt_ne_zero θ)]
  have h1 : Complex.exp (-(Complex.I * (φ : ℂ))) - 1 =
      Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ))) *
        (Complex.exp ((-(φ / 2) : ℝ) * Complex.I) -
          Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have ha : -(Complex.I * ((φ / 2 : ℝ) : ℂ)) + (-(φ / 2) : ℝ) * Complex.I =
        -(Complex.I * (φ : ℂ)) := by push_cast; ring
    have hb : -(Complex.I * ((φ / 2 : ℝ) : ℂ)) + ((φ / 2 : ℝ) : ℂ) * Complex.I = 0 := by ring
    rw [ha, hb, Complex.exp_zero]
  have h2 : Complex.exp ((-(φ / 2) : ℝ) * Complex.I) -
      Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) =
      -2 * Complex.I * ((Real.sin (φ / 2) : ℝ) : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]; push_cast
    rw [Complex.cos_neg, Complex.sin_neg]; ring
  have hvec : p.1 - θ.1 = (2 * Real.sin (φ / 2)) •
      (-Complex.I * θ.1 * Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ)))) := by
    rw [show p.1 - θ.1 = θ.1 * (Complex.exp (-(Complex.I * (φ : ℂ))) - 1) by rw [hp_eq]; ring,
      h1, h2, Complex.real_smul]; push_cast; ring
  have hunit : ‖-Complex.I * θ.1 * Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ)))‖ = 1 := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, circlePt_norm, one_mul, one_mul,
      show -(Complex.I * ((φ / 2 : ℝ) : ℂ)) = ((-(φ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  exact ⟨hvec, by rw [hvec, norm_smul, hunit, mul_one, Real.norm_of_nonneg (by linarith)]⟩

/-- Signed inscribed-angle identity on the unit circle: for $p, q \ne \theta \in \partial
\mathbb{D}^2$, $\sin((\mathrm{cwArcLen}(\theta, p) - \mathrm{cwArcLen}(\theta, q))/2)$ equals
the normalized planar determinant $\det(p - \theta, q - \theta) / (\|p - \theta\|\|q - \theta\|)$.
-/
theorem sin_half_sub_cwArcLen_eq_det2 {θ p q : CirclePt} (hp : p ≠ θ) (hq : q ≠ θ) :
    Real.sin ((cwArcLen θ p - cwArcLen θ q) / 2) =
      det2 (p.1 - θ.1) (q.1 - θ.1) / (‖p.1 - θ.1‖ * ‖q.1 - θ.1‖) := by
  set φ := cwArcLen θ p
  set ψ := cwArcLen θ q
  obtain ⟨hp_vec, hp_norm⟩ := circlePt_sub_eq_sin_mul_unit hp
  obtain ⟨hq_vec, hq_norm⟩ := circlePt_sub_eq_sin_mul_unit hq
  have hp_pos : 0 < ‖p.1 - θ.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hp))
  have hq_pos : 0 < ‖q.1 - θ.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hq))
  set u_p : ℂ := -Complex.I * θ.1 * Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ)))
  set u_q : ℂ := -Complex.I * θ.1 * Complex.exp (-(Complex.I * ((ψ / 2 : ℝ) : ℂ)))
  have hdet_u : det2 u_p u_q = Real.sin ((φ - ψ) / 2) := by
    have hθ : star θ.1 * θ.1 = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.sq_norm, circlePt_norm]; simp
    have hexp_star : star (Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ)))) =
        Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1
      simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_ofNat]
    have hstar : star u_p * u_q = Complex.exp ((((φ - ψ) / 2 : ℝ) : ℂ) * Complex.I) := by
      dsimp only [u_p, u_q]
      rw [star_mul, star_mul, star_neg, hexp_star, Complex.star_def, Complex.conj_I,
        show Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) * ((starRingEnd ℂ) θ.1 * -(-Complex.I)) *
            (-Complex.I * θ.1 * Complex.exp (-(Complex.I * ((ψ / 2 : ℝ) : ℂ)))) =
            (Complex.I * (-Complex.I)) * (star θ.1 * θ.1) *
            (Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
              Complex.exp (-(Complex.I * ((ψ / 2 : ℝ) : ℂ)))) by rw [Complex.star_def]; ring,
        hθ, show Complex.I * (-Complex.I) = 1 by simp [Complex.I_mul_I], one_mul, one_mul,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [det2_def, hstar, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]; ring
  have hdet_pq : det2 (p.1 - θ.1) (q.1 - θ.1) =
      ‖p.1 - θ.1‖ * ‖q.1 - θ.1‖ * Real.sin ((φ - ψ) / 2) := by
    rw [hp_norm, hq_norm, hp_vec, hq_vec, det2_smul_left, det2_smul_right, hdet_u]; ring
  rw [hdet_pq]; field_simp [hp_pos.ne', hq_pos.ne']

/-- Unsigned inscribed-angle identity on $\partial\mathbb{D}^2$: for $p, q \ne \theta$,
$\sin(\mathrm{arcLenAvoiding}(p, q, \theta) / 2) =
|\det(p - \theta, q - \theta)| / (\|p - \theta\|\|q - \theta\|)$. -/
theorem sin_half_arcLenAvoiding_eq_abs_det2 {θ p q : CirclePt} (hp : p ≠ θ) (hq : q ≠ θ) :
    Real.sin (arcLenAvoiding p q θ / 2) =
      |det2 (p.1 - θ.1) (q.1 - θ.1)| / (‖p.1 - θ.1‖ * ‖q.1 - θ.1‖) := by
  have hdiff_lt : |cwArcLen θ p - cwArcLen θ q| < 2 * Real.pi := abs_lt.mpr
    ⟨by linarith [cwArcLen_nonneg θ p, cwArcLen_lt_two_pi θ q],
      by linarith [cwArcLen_nonneg θ q, cwArcLen_lt_two_pi θ p]⟩
  have hsin_abs : Real.sin (|cwArcLen θ p - cwArcLen θ q| / 2) =
      |Real.sin ((cwArcLen θ p - cwArcLen θ q) / 2)| := by
    rcases le_or_gt 0 (cwArcLen θ p - cwArcLen θ q) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg h]))]
    · have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (x := -((cwArcLen θ p - cwArcLen θ q) / 2))
        (by linarith) (by linarith [abs_of_neg h])
      rw [Real.sin_neg] at hpos
      rw [abs_of_neg h, neg_div, Real.sin_neg, abs_of_nonpos (by linarith)]
  rw [arcLenAvoiding_eq_abs_sub_cwArcLen hp hq, hsin_abs, sin_half_sub_cwArcLen_eq_det2 hp hq,
    abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- Signed inscribed-angle identity for Euclidean boundary projections `x_θ` and `y_θ`. -/
theorem sin_half_sub_cwArcLen_projPt (x y : DiskPt) (θ : CirclePt) :
    Real.sin ((cwArcLen θ (euclideanCurveSystem.projPt x θ) -
        cwArcLen θ (euclideanCurveSystem.projPt y θ)) / 2) =
      det2 (x.1 - θ.1) (y.1 - θ.1) / (‖x.1 - θ.1‖ * ‖y.1 - θ.1‖) := by
  obtain ⟨s₁, hs₁, hpx⟩ := euclideanCurveSystem_projPt_collinear x θ
  obtain ⟨s₂, hs₂, hpy⟩ := euclideanCurveSystem_projPt_collinear y θ
  rw [sin_half_sub_cwArcLen_eq_det2 (euclideanCurveSystem.projPt_ne_self x θ)
      (euclideanCurveSystem.projPt_ne_self y θ),
    show (euclideanCurveSystem.projPt x θ).1 - θ.1 = s₁ • (x.1 - θ.1) by rw [hpx]; abel,
    show (euclideanCurveSystem.projPt y θ).1 - θ.1 = s₂ • (y.1 - θ.1) by rw [hpy]; abel,
    det2_smul_left, det2_smul_right, norm_smul, norm_smul,
    Real.norm_of_nonneg (by linarith : 0 ≤ s₁), Real.norm_of_nonneg (by linarith : 0 ≤ s₂)]
  field_simp [(by linarith : s₁ ≠ 0), (by linarith : s₂ ≠ 0)]

/-- Unsigned inscribed-angle identity for Euclidean boundary projections `x_θ` and `y_θ`:
$\sin(\mathrm{arcLenAvoiding}(x_\theta, y_\theta, \theta) / 2) =
|\det(x - \theta, y - \theta)| / (\|x - \theta\|\|y - \theta\|)$. -/
theorem sin_half_arcLenAvoiding_projPt (x y : DiskPt) (θ : CirclePt) :
    Real.sin (arcLenAvoiding (euclideanCurveSystem.projPt x θ)
        (euclideanCurveSystem.projPt y θ) θ / 2) =
      |det2 (x.1 - θ.1) (y.1 - θ.1)| / (‖x.1 - θ.1‖ * ‖y.1 - θ.1‖) := by
  obtain ⟨s₁, hs₁, hpx⟩ := euclideanCurveSystem_projPt_collinear x θ
  obtain ⟨s₂, hs₂, hpy⟩ := euclideanCurveSystem_projPt_collinear y θ
  rw [sin_half_arcLenAvoiding_eq_abs_det2 (euclideanCurveSystem.projPt_ne_self x θ)
      (euclideanCurveSystem.projPt_ne_self y θ),
    show (euclideanCurveSystem.projPt x θ).1 - θ.1 = s₁ • (x.1 - θ.1) by rw [hpx]; abel,
    show (euclideanCurveSystem.projPt y θ).1 - θ.1 = s₂ • (y.1 - θ.1) by rw [hpy]; abel,
    det2_smul_left, det2_smul_right, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < s₁),
    abs_of_pos (by linarith : 0 < s₂), norm_smul, norm_smul,
    Real.norm_of_nonneg (by linarith : 0 ≤ s₁), Real.norm_of_nonneg (by linarith : 0 ≤ s₂)]
  field_simp [(by linarith : s₁ ≠ 0), (by linarith : s₂ ≠ 0)]

theorem diskPt_sub_circlePt_norm_pos (x : DiskPt) (θ : CirclePt) : 0 < ‖x.1 - θ.1‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    linarith [mem_ball_zero_iff.mp x.2, h ▸ circlePt_norm θ])

theorem cwArcLen_projPt_le_iff_det2_nonneg (x y : DiskPt) (θ : CirclePt) :
    cwArcLen θ (euclideanCurveSystem.projPt y θ) ≤
      cwArcLen θ (euclideanCurveSystem.projPt x θ) ↔
    0 ≤ det2 (x.1 - θ.1) (y.1 - θ.1) := by
  set φ := cwArcLen θ (euclideanCurveSystem.projPt x θ)
  set ψ := cwArcLen θ (euclideanCurveSystem.projPt y θ)
  have hφ : 0 < φ ∧ φ < 2 * Real.pi :=
    ⟨cwArcLen_pos_iff.mpr (euclideanCurveSystem.projPt_ne_self x θ).symm, cwArcLen_lt_two_pi _ _⟩
  have hψ : 0 < ψ ∧ ψ < 2 * Real.pi :=
    ⟨cwArcLen_pos_iff.mpr (euclideanCurveSystem.projPt_ne_self y θ).symm, cwArcLen_lt_two_pi _ _⟩
  have hsin := sin_half_sub_cwArcLen_projPt x y θ
  have hden : 0 < ‖x.1 - θ.1‖ * ‖y.1 - θ.1‖ :=
    mul_pos (diskPt_sub_circlePt_norm_pos x θ) (diskPt_sub_circlePt_norm_pos y θ)
  refine ⟨fun hle ↦ ?_, fun hdet ↦ ?_⟩
  · have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := (φ - ψ) / 2) (by linarith) (by linarith)
    rw [hsin] at hnn; exact (div_nonneg_iff.mp hnn).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  · by_contra hlt; push Not at hlt
    have hpos := Real.sin_pos_of_pos_of_lt_pi (x := (ψ - φ) / 2) (by linarith) (by linarith)
    have hnn : 0 ≤ Real.sin ((φ - ψ) / 2) := hsin ▸ div_nonneg hdet hden.le
    rw [show (φ - ψ) / 2 = -((ψ - φ) / 2) by ring, Real.sin_neg] at hnn; linarith

/-! ### 2. Side-Line Orthonormal Coordinates, Extreme Endpoints, and Inward Normal -/

/-- The unit direction vector $(v - u) / \|v - u\|$ along the segment $[u, v]$. -/
noncomputable def sideUnitDir (u v : DiskPt) : ℂ :=
  (‖v.1 - u.1‖⁻¹ : ℝ) • (v.1 - u.1)

theorem sideUnitDir_def (u v : DiskPt) :
    sideUnitDir u v = (‖v.1 - u.1‖⁻¹ : ℝ) • (v.1 - u.1) := by rfl

theorem norm_sideUnitDir {u v : DiskPt} (huv : u ≠ v) : ‖sideUnitDir u v‖ = 1 := by
  have hpos : 0 < ‖v.1 - u.1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr huv.symm))
  rw [sideUnitDir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

theorem sideUnitDir_symm (u v : DiskPt) : sideUnitDir v u = -sideUnitDir u v := by
  rw [sideUnitDir_def, sideUnitDir_def, norm_sub_rev, ← neg_sub v.1 u.1, smul_neg]

theorem sub_eq_norm_smul_sideUnitDir {u v : DiskPt} (huv : u ≠ v) :
    v.1 - u.1 = ‖v.1 - u.1‖ • sideUnitDir u v := by
  have hL : 0 < ‖v.1 - u.1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr huv.symm))
  rw [sideUnitDir_def, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]

private lemma euclideanCurveSystem_image_eq_chord {c : ProperDiskCurve}
    (hc : euclideanCurveSystem.Represents c) :
    c.image = (euclideanChord c.startPt c.endPt c.startPt_ne_endPt).image := by
  set ξ := c.startPt; set η := c.endPt; set hξη := c.startPt_ne_endPt
  have himg_line : c.image = (euclideanCurveSystem.line hξη).image :=
    euclideanCurveSystem.unique_of_circle' hc (euclideanCurveSystem.line_represents hξη) hξη
      c.endpoints_def (euclideanCurveSystem.line_endpoints hξη)
  have htr_eq : c.diskTrace = (euclideanChord ξ η hξη).diskTrace := by
    ext z; constructor
    · intro hz
      have hproj : euclideanCurveSystem.projPt ⟨z, hz.2⟩ ξ = η :=
        (mem_diskTrace_line_iff_projPt_eq euclideanCurveSystem hξη ⟨z, hz.2⟩).mp
          (by rw [ProperDiskCurve.diskTrace_def, ← himg_line]; exact hz)
      obtain ⟨s, hs, hcol⟩ := euclideanCurveSystem_projPt_collinear ⟨z, hz.2⟩ ξ
      rw [hproj] at hcol
      refine ⟨⟨⟨1 / s, by positivity, (div_le_one (by linarith)).mpr hs.le⟩, ?_⟩, hz.2⟩
      rw [euclideanChord_apply, hcol, smul_add, smul_smul,
        one_div_mul_cancel (by linarith : s ≠ 0), one_smul]; module
    · rintro ⟨⟨t, ht⟩, hzD⟩
      have ht_pos : (0 : ℝ) < t :=
        (((euclideanChord ξ η hξη).toFun_mem_disk_iff t).mp (ht ▸ hzD)).1
      obtain ⟨s, hs, hcol⟩ := euclideanCurveSystem_projPt_collinear ⟨z, hzD⟩ ξ
      have haff : (euclideanCurveSystem.projPt ⟨z, hzD⟩ ξ).1 =
          (1 - s * (t : ℝ)) • ξ.1 + (s * (t : ℝ)) • η.1 := by
        rw [hcol, show z - ξ.1 = (t : ℝ) • (η.1 - ξ.1) by
          rw [← ht, euclideanChord_apply]; module]; module
      have hsq : ‖(1 - s * (t : ℝ)) • ξ.1 + (s * (t : ℝ)) • η.1‖ ^ 2 = 1 := by
        rw [← haff, circlePt_norm, one_pow]
      rw [norm_sq_affineCombo_circlePt] at hsq
      have hξη_pos : 0 < ‖η.1 - ξ.1‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hξη.symm)))
      have hst1 : s * (t : ℝ) = 1 :=
        (mul_eq_zero.mp (by nlinarith : s * (t : ℝ) * (s * (t : ℝ) - 1) = 0)).elim
          (fun h0 ↦ absurd h0 (mul_pos (by linarith) ht_pos).ne') sub_eq_zero.mp
      have hproj : euclideanCurveSystem.projPt ⟨z, hzD⟩ ξ = η :=
        Subtype.ext (by rw [haff, hst1]; simp)
      have hz_line :=
        (mem_diskTrace_line_iff_projPt_eq euclideanCurveSystem hξη ⟨z, hzD⟩).mpr hproj
      rw [ProperDiskCurve.diskTrace_def, himg_line]; exact hz_line
  have hsplit : ∀ (d : ProperDiskCurve) (z : ℂ),
      z ∈ d.image ↔ z ∈ d.diskTrace ∨ z = d.startPt.1 ∨ z = d.endPt.1 := fun d z ↦
    ⟨by rintro ⟨t, rfl⟩
        by_cases h0 : t = 0
        · exact Or.inr (Or.inl (by rw [h0]; rfl))
        · by_cases h1 : t = 1
          · exact Or.inr (Or.inr (by rw [h1]; rfl))
          · exact Or.inl ⟨⟨t, rfl⟩, d.interior_mem_disk t h0 h1⟩,
     by rintro (hz | rfl | rfl)
        · exact hz.1
        · exact d.startPt_mem_image
        · exact d.endPt_mem_image⟩
  ext z
  rw [hsplit c z, hsplit (euclideanChord ξ η hξη) z, htr_eq, euclideanChord_startPt,
    euclideanChord_endPt]

private lemma euclideanCurveSystem_represents_chord (ξ η : CirclePt) (h : ξ ≠ η) :
    euclideanCurveSystem.Represents (euclideanChord ξ η h) := by
  have hline := euclideanCurveSystem.line_represents h
  have himg := euclideanCurveSystem_image_eq_chord hline
  have hch : (euclideanChord (euclideanCurveSystem.line h).startPt
      (euclideanCurveSystem.line h).endPt (euclideanCurveSystem.line h).startPt_ne_endPt).image =
      (euclideanChord ξ η h).image := by
    ext z; simp only [ProperDiskCurve.image_def, mem_range, euclideanChord_apply,
      euclideanCurveSystem.line_startPt h, euclideanCurveSystem.line_endPt h]
  rw [hch] at himg
  obtain ⟨d, hd, hdi⟩ := hline; exact ⟨d, hd, himg.symm.trans hdi⟩

private lemma euclideanCurveSystem_seg_eq_segment (x y : DiskPt) :
    euclideanCurveSystem.seg x y = segment ℝ x.1 y.1 := by
  by_cases hxy : x = y
  · subst hxy; simp [segment_same]
  · set c := euclideanCurveSystem.curveThrough hxy
    set ξ := c.startPt; set η := c.endPt; set hξη := c.startPt_ne_endPt
    have himg :=
      euclideanCurveSystem_image_eq_chord (euclideanCurveSystem.curveThrough_represents hxy)
    obtain ⟨tx, htx⟩ := himg ▸ euclideanCurveSystem.left_mem_curveThrough hxy
    obtain ⟨ty, hty⟩ := himg ▸ euclideanCurveSystem.right_mem_curveThrough hxy
    rw [euclideanCurveSystem.seg_eq_subsegment_of_represents
        (euclideanCurveSystem_represents_chord ξ η hξη) htx hty, ProperDiskCurve.subsegment_def]
    have haff : ∀ r : ℝ,
        (1 - ((1 - r) * (tx : ℝ) + r * (ty : ℝ))) • ξ.1 +
          ((1 - r) * (tx : ℝ) + r * (ty : ℝ)) • η.1 = x.1 + r • (y.1 - x.1) := fun r ↦ by
      rw [← htx, ← hty]; simp only [euclideanChord_apply]; module
    have htxy : (tx : ℝ) ≠ (ty : ℝ) := fun e ↦
      hxy (Subtype.ext (htx.symm.trans ((congrArg _ (Subtype.ext e)).trans hty)))
    ext z; simp only [mem_image, mem_uIcc, euclideanChord_apply, segment_eq_image']; constructor
    · rintro ⟨u, hu, rfl⟩
      let r : ℝ := ((u : ℝ) - (tx : ℝ)) / ((ty : ℝ) - (tx : ℝ))
      have hr : r ∈ Icc (0 : ℝ) 1 := by
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · change (tx : ℝ) ≤ u at h1; change (u : ℝ) ≤ ty at h2
          have hp : 0 < (ty : ℝ) - (tx : ℝ) :=
            sub_pos.mpr (lt_of_le_of_ne (le_trans h1 h2) htxy)
          exact ⟨div_nonneg (sub_nonneg.mpr h1) hp.le, (div_le_one hp).mpr (sub_le_sub_right h2 _)⟩
        · change (ty : ℝ) ≤ u at h1; change (u : ℝ) ≤ tx at h2
          have hn : (ty : ℝ) - (tx : ℝ) < 0 :=
            sub_neg.mpr (lt_of_le_of_ne (le_trans h1 h2) htxy.symm)
          exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr h2) hn.le,
            (div_le_one_of_neg hn).mpr (sub_le_sub_right h1 _)⟩
      refine ⟨r, hr, ?_⟩
      rw [← haff r, show (1 - r) * (tx : ℝ) + r * (ty : ℝ) = (u : ℝ) by
        dsimp only [r]; field_simp [sub_ne_zero.mpr htxy.symm]; ring]
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
      let uv : ℝ := (1 - r) * (tx : ℝ) + r * (ty : ℝ)
      refine ⟨⟨uv, by nlinarith [tx.2.1, ty.2.1], by nlinarith [tx.2.2, ty.2.2]⟩, ?_, haff r⟩
      rcases le_total (tx : ℝ) (ty : ℝ) with hle | hle
      · exact Or.inl ⟨show (tx : ℝ) ≤ uv by dsimp only [uv]; nlinarith,
          show uv ≤ (ty : ℝ) by dsimp only [uv]; nlinarith⟩
      · exact Or.inr ⟨show (ty : ℝ) ≤ uv by dsimp only [uv]; nlinarith,
          show uv ≤ (tx : ℝ) by dsimp only [uv]; nlinarith⟩

private lemma convex_carrier_euclidean (P : ConvexPolygonInDisk euclideanCurveSystem) :
    Convex ℝ P.carrier := fun x hx y hy a b ha hb hab ↦ by
  have hseg := P.isConvex.2 ⟨x, P.subset_disk hx⟩ ⟨y, P.subset_disk hy⟩ hx hy
  rw [euclideanCurveSystem_seg_eq_segment] at hseg
  exact hseg ⟨a, b, ha, hb, hab, rfl⟩

/-- Every side line $\sigma_i$ of a Euclidean convex polygon $P \subset \mathbb{D}^2$ meets
$\overline{P}$ in a non-degenerate closed Euclidean segment $[u, v] \subseteq \mathbb{D}^2$
containing the $i$-th side segment $[v_i, v_{i+1}]$. -/
theorem exists_extreme_side_endpoints (P : ConvexPolygonInDisk euclideanCurveSystem)
    (i : Fin P.numSides) :
    ∃ u v : DiskPt, u ≠ v ∧
      closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u.1 v.1 ∧
      P.sideSeg i ⊆ segment ℝ u.1 v.1 := by
  set c := P.sideLine i; set ξ := c.startPt; set η := c.endPt; set hξη := c.startPt_ne_endPt
  have himg := euclideanCurveSystem_image_eq_chord (P.sideLine_represents i)
  have htr : c.diskTrace = (euclideanChord ξ η hξη).diskTrace := by
    rw [ProperDiskCurve.diskTrace_def, ProperDiskCurve.diskTrace_def, himg]
  let f : ℝ → ℂ := fun t ↦ (1 - t) • ξ.1 + t • η.1
  have hf_inj : Function.Injective f := fun s t hst ↦ sub_eq_zero.mp <|
    (smul_eq_zero.mp (show (s - t) • (η.1 - ξ.1) = 0 by
      have : f s - f t = 0 := sub_eq_zero.mpr hst
      convert this using 1; dsimp only [f]; module)).resolve_right
    (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hξη.symm))
  let T : Set ℝ := f ⁻¹' closure P.carrier
  have hT_sub_Ioo : T ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ by
    have hsq : ‖f t‖ ^ 2 < 1 := by
      nlinarith [mem_ball_zero_iff.mp (P.closure_subset_disk ht), norm_nonneg (f t)]
    rw [norm_sq_affineCombo_circlePt] at hsq
    have hne : 0 < ‖η.1 - ξ.1‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hξη.symm)))
    have hneg : t * (t - 1) < 0 := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hT_compact : IsCompact T := isCompact_Icc.of_isClosed_subset
    (isClosed_closure.preimage
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)))
    (hT_sub_Ioo.trans Ioo_subset_Icc_self)
  have hT_convex : Convex ℝ T := fun s hs t ht a b ha hb hab ↦ by
    change f (a * s + b * t) ∈ closure P.carrier
    rw [show f (a * s + b * t) = a • f s + b • f t by
      dsimp only [f]
      rw [show 1 - (a * s + b * t) = a * (1 - s) + b * (1 - t) by nlinarith]; module]
    exact (convex_carrier_euclidean P).closure hs ht ha hb hab
  have hv1_img : (P.verts i).1 ∈ (euclideanChord ξ η hξη).image := by
    rw [← himg, P.sideLine_def]
    exact euclideanCurveSystem.left_mem_curveThrough (P.verts_ne_next i)
  have hv2_img : (P.verts (P.nextIdx i)).1 ∈ (euclideanChord ξ η hξη).image := by
    rw [← himg, P.sideLine_def, P.nextIdx_def]
    exact euclideanCurveSystem.right_mem_curveThrough (P.verts_ne_next i)
  have ⟨t₁, ht₁⟩ := hv1_img; have ⟨t₂, ht₂⟩ := hv2_img
  rw [euclideanChord_apply] at ht₁ ht₂
  have ht₁_mem : (t₁ : ℝ) ∈ T := by
    simp only [T, mem_preimage, f]; rw [ht₁]; exact P.vert_mem_closure i
  have ht₂_mem : (t₂ : ℝ) ∈ T := by
    simp only [T, mem_preimage, f]; rw [ht₂]; exact P.vert_mem_closure (P.nextIdx i)
  obtain ⟨a, haT, ha_min⟩ := hT_compact.exists_isMinOn ⟨t₁, ht₁_mem⟩ continuousOn_id
  obtain ⟨b, hbT, hb_max⟩ := hT_compact.exists_isMaxOn ⟨t₁, ht₁_mem⟩ continuousOn_id
  have hT_eq : T = Icc a b := Set.ext fun t ↦
    ⟨fun ht ↦ ⟨ha_min ht, hb_max ht⟩,
      fun ht ↦ (convex_iff_ordConnected.mp hT_convex).out haT hbT ht⟩
  have hab_lt : a < b := by
    have ht12 : (t₁ : ℝ) ≠ (t₂ : ℝ) := fun e ↦ P.verts_ne_next i (Subtype.ext <| by
      rw [← P.nextIdx_def, ← ht₁, ← ht₂, e])
    have ha1 : a ≤ (t₁ : ℝ) := ha_min ht₁_mem
    have hb1 : (t₁ : ℝ) ≤ b := hb_max ht₁_mem
    have ha2 : a ≤ (t₂ : ℝ) := ha_min ht₂_mem
    have hb2 : (t₂ : ℝ) ≤ b := hb_max ht₂_mem
    rcases lt_or_gt_of_ne ht12 with hlt | hgt <;> linarith
  let u : DiskPt := ⟨f a, P.closure_subset_disk haT⟩
  let v : DiskPt := ⟨f b, P.closure_subset_disk hbT⟩
  have hf_image_Icc : f '' Icc a b = segment ℝ u.1 v.1 := by
    have hlin : ∀ r : ℝ, f ((1 - r) * a + r * b) = u.1 + r • (v.1 - u.1) := fun r ↦ by
      dsimp only [u, v, f]; module
    ext z; simp only [mem_image, mem_Icc, segment_eq_image']; constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      refine ⟨(t - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      rw [← hlin]; congr 1; field_simp [(sub_pos.mpr hab_lt).ne']; ring
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
      exact ⟨(1 - r) * a + r * b, ⟨by nlinarith, by nlinarith⟩, hlin r⟩
  have hface : closure P.carrier ∩ c.diskTrace = segment ℝ u.1 v.1 := by
    rw [htr, ← hf_image_Icc, ← hT_eq]
    ext z; simp only [mem_inter_iff, ProperDiskCurve.diskTrace_def, ProperDiskCurve.image_def,
      mem_range, mem_image, T, mem_preimage, euclideanChord_apply]; constructor
    · rintro ⟨hzcl, ⟨t, rfl⟩, _⟩; exact ⟨t, hzcl, rfl⟩
    · rintro ⟨t, htT, rfl⟩
      exact ⟨htT, ⟨⟨t, (hT_sub_Ioo htT).1.le, (hT_sub_Ioo htT).2.le⟩, rfl⟩,
        P.closure_subset_disk htT⟩
  refine ⟨u, v, fun e ↦ hab_lt.ne (hf_inj (congrArg Subtype.val e)), hface, ?_⟩
  rw [P.sideSeg_def, euclideanCurveSystem_seg_eq_segment]
  exact (convex_segment u.1 v.1).segment_subset
    (hface ▸ ⟨P.vert_mem_closure i, htr ▸ ⟨hv1_img, (P.verts i).2⟩⟩)
    (hface ▸ ⟨P.vert_mem_closure (P.nextIdx i), htr ▸ ⟨hv2_img, (P.verts _).2⟩⟩)

private lemma inner_eq_re_star_mul (z w : ℂ) : inner ℝ z w = (star z * w).re := by
  rw [Complex.inner, Complex.star_def, mul_comm]

private lemma inner_eq_re_mul_star (z w : ℂ) : inner ℝ z w = (z * star w).re := by
  rw [real_inner_comm, inner_eq_re_star_mul, mul_comm]

private lemma inner_orth_I {e : ℂ} (he : ‖e‖ = 1) : inner ℝ e (Complex.I * e) = 0 := by
  rw [inner_eq_re_star_mul, show star e * (Complex.I * e) = Complex.I * (star e * e) by ring,
    Complex.star_def, mul_comm ((starRingEnd ℂ) e) e, Complex.mul_conj, ← Complex.sq_norm, he]
  simp

private lemma inner_I_mul_eq_det2 (e w : ℂ) : inner ℝ w (Complex.I * e) = det2 e w := by
  rw [inner_eq_re_mul_star, det2_eq_re_im]
  simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    neg_zero]; ring

theorem orth_decomp {e n : ℂ} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (horth : inner ℝ e n = 0) :
    (n = Complex.I * e ∨ n = -(Complex.I * e)) ∧ (det2 e n = 1 ∨ det2 e n = -1) ∧
    ∀ z : ℂ, z = (inner ℝ z e) • e + (inner ℝ z n) • n := by
  have hmul_re : (star e * n).re = 0 := by rw [← inner_eq_re_star_mul, horth]
  have him_sq : (star e * n).im ^ 2 = 1 := by
    have h1 := Complex.sq_norm (star e * n)
    rw [norm_mul, norm_star, he, hn, one_mul, one_pow, Complex.normSq_apply, hmul_re] at h1
    nlinarith
  have him_pm : (star e * n).im = 1 ∨ (star e * n).im = -1 := sq_eq_one_iff.mp him_sq
  have he_mul : e * star e = 1 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, he]; simp
  have hn_pm : n = Complex.I * e ∨ n = -(Complex.I * e) := by
    rcases him_pm with h1 | h1
    · left; have hEq : star e * n = Complex.I := Complex.ext hmul_re h1
      calc n = e * (star e * n) := by rw [← mul_assoc, he_mul, one_mul]
        _ = Complex.I * e := by rw [hEq]; ring
    · right; have hEq : star e * n = -Complex.I :=
        Complex.ext (by simpa using hmul_re) (by simpa using h1)
      calc n = e * (star e * n) := by rw [← mul_assoc, he_mul, one_mul]
        _ = -(Complex.I * e) := by rw [hEq]; ring
  refine ⟨hn_pm, him_pm, fun z ↦ ?_⟩
  rw [inner_eq_re_mul_star z e, inner_eq_re_mul_star z n, Complex.real_smul, Complex.real_smul]
  have hz_eq : z = ((z * star e).re + (z * star e).im * Complex.I) * e := by
    rw [Complex.re_add_im, mul_assoc, mul_comm (star e) e, he_mul, mul_one]
  rcases hn_pm with rfl | rfl
  · rw [show (z * star (Complex.I * e)).re = (z * star e).im by
      rw [star_mul, Complex.star_def, Complex.conj_I,
        show z * ((starRingEnd ℂ) e * -Complex.I) =
          -Complex.I * (z * (starRingEnd ℂ) e) by ring]
      simp [Complex.mul_re]]
    conv_lhs => rw [hz_eq]
    ring
  · rw [show (z * star (-(Complex.I * e))).re = -(z * star e).im by
      rw [star_neg, star_mul, Complex.star_def, Complex.conj_I,
        show z * -((starRingEnd ℂ) e * -Complex.I) =
          Complex.I * (z * (starRingEnd ℂ) e) by ring]
      simp [Complex.mul_re]]
    conv_lhs => rw [hz_eq]
    push_cast; ring

theorem dist_foot_eq {u : DiskPt} {e n : ℂ} (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (horth : inner ℝ e n = 0) {z w : DiskPt} (hz : 0 ≤ inner ℝ (z.1 - u.1) n)
    (hw : w.1 = u.1 + inner ℝ (z.1 - u.1) e • e) : dist z w = inner ℝ (z.1 - u.1) n := by
  have hsub : z.1 - w.1 = inner ℝ (z.1 - u.1) n • n := by
    have h1 := sub_eq_of_eq_add' ((orth_decomp he hn horth).2.2 (z.1 - u.1))
    rw [hw, ← h1]; abel
  rw [Subtype.dist_eq, dist_eq_norm, hsub, norm_smul, hn, mul_one, Real.norm_of_nonneg hz]

theorem det2_in_orth_coords {e n : ℂ} (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (horth : inner ℝ e n = 0) (u z₁ z₂ θ : ℂ) :
    det2 (z₁ - θ) (z₂ - θ) = det2 e n *
      ((inner ℝ (z₁ - u) e - inner ℝ (θ - u) e) * (inner ℝ (z₂ - u) n - inner ℝ (θ - u) n) -
       (inner ℝ (z₁ - u) n - inner ℝ (θ - u) n) * (inner ℝ (z₂ - u) e - inner ℝ (θ - u) e)) := by
  have hdec := (orth_decomp he hn horth).2.2
  have hsub : ∀ z v : ℂ, inner ℝ (z - θ) v = inner ℝ (z - u) v - inner ℝ (θ - u) v := fun z v ↦ by
    rw [show z - θ = (z - u) - (θ - u) by abel, inner_sub_left]
  rw [show z₁ - θ = (inner ℝ (z₁ - u) e - inner ℝ (θ - u) e) • e +
        (inner ℝ (z₁ - u) n - inner ℝ (θ - u) n) • n by simpa only [hsub] using hdec (z₁ - θ),
      show z₂ - θ = (inner ℝ (z₂ - u) e - inner ℝ (θ - u) e) • e +
        (inner ℝ (z₂ - u) n - inner ℝ (θ - u) n) • n by simpa only [hsub] using hdec (z₂ - θ),
      det2_add_left, det2_add_right, det2_add_right, det2_smul_left, det2_smul_right,
      det2_smul_left, det2_smul_right, det2_smul_left, det2_smul_right, det2_smul_left,
      det2_smul_right, det2_self, det2_self, det2_anticomm n e]
  ring

theorem euclidean_chord_endpoints_coords {c : ProperDiskCurve}
    (hc : euclideanCurveSystem.Represents c) {u v : DiskPt} (huv : u ≠ v)
    (hu : u.1 ∈ c.diskTrace) (hv : v.1 ∈ c.diskTrace) :
    ∃ (θ_pos θ_neg : CirclePt) (R_pos R_neg : ℝ),
      ‖v.1 - u.1‖ < R_pos ∧ 0 < R_neg ∧ c.endpoints = {θ_pos, θ_neg} ∧
      θ_pos.1 = u.1 + R_pos • sideUnitDir u v ∧ θ_neg.1 = u.1 - R_neg • sideUnitDir u v ∧
      (∀ z : ℂ, z ∈ Disk2D → (z ∈ c.diskTrace ↔ det2 (sideUnitDir u v) (z - u.1) = 0)) := by
  set ξ := c.startPt; set η := c.endPt; set hξη := c.startPt_ne_endPt
  have htr : c.diskTrace = (euclideanChord ξ η hξη).diskTrace := by
    rw [ProperDiskCurve.diskTrace_def, ProperDiskCurve.diskTrace_def,
      euclideanCurveSystem_image_eq_chord hc]
  rw [htr] at hu hv
  obtain ⟨tu, htu⟩ := hu.1; obtain ⟨tv, htv⟩ := hv.1
  have htu_ioo := ((euclideanChord ξ η hξη).toFun_mem_disk_iff tu).mp (htu ▸ u.2)
  have htv_ioo := ((euclideanChord ξ η hξη).toFun_mem_disk_iff tv).mp (htv ▸ v.2)
  have hdiff_vu : v.1 - u.1 = ((tv : ℝ) - (tu : ℝ)) • (η.1 - ξ.1) := by
    rw [← htu, ← htv]; simp only [euclideanChord_apply]; module
  have hξη_pos : 0 < ‖η.1 - ξ.1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hξη.symm))
  have htu_ne_tv : (tu : ℝ) ≠ (tv : ℝ) := fun e ↦
    huv (Subtype.ext (htu.symm.trans ((congrArg _ (Subtype.ext e)).trans htv)))
  have hL_pos : 0 < ‖v.1 - u.1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr huv.symm))
  have hdet_iff : ∀ z : ℂ, z ∈ Disk2D →
      (z ∈ c.diskTrace ↔ det2 (sideUnitDir u v) (z - u.1) = 0) := by
    intro z hzD; rw [htr]
    have hdir : sideUnitDir u v = (((tv : ℝ) - (tu : ℝ)) / ‖v.1 - u.1‖) • (η.1 - ξ.1) := by
      rw [sideUnitDir_def, hdiff_vu, smul_smul, div_eq_inv_mul]
    constructor
    · rintro ⟨⟨tz, htz⟩, _⟩
      rw [hdir, show z - u.1 = ((tz : ℝ) - (tu : ℝ)) • (η.1 - ξ.1) by
        rw [← htz, ← htu]; simp only [euclideanChord_apply]; module,
        det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
    · intro hdet0
      rw [hdir, det2_smul_left] at hdet0
      have hdet1 : det2 (η.1 - ξ.1) (z - u.1) = 0 := (mul_eq_zero.mp hdet0).resolve_left
        (div_ne_zero (sub_ne_zero.mpr htu_ne_tv.symm) hL_pos.ne')
      set e' : ℂ := (‖η.1 - ξ.1‖⁻¹ : ℝ) • (η.1 - ξ.1)
      have he'_norm : ‖e'‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξη_pos.le), inv_mul_cancel₀ hξη_pos.ne']
      have hdec := (orth_decomp he'_norm (by rw [norm_mul, Complex.norm_I, he'_norm, one_mul])
        (inner_orth_I he'_norm)).2.2 (z - u.1)
      rw [inner_I_mul_eq_det2, show det2 e' (z - u.1) = 0 by
        dsimp only [e']; rw [det2_smul_left, hdet1, mul_zero], zero_smul, add_zero] at hdec
      dsimp only [e'] at hdec; rw [smul_smul, ← div_eq_mul_inv] at hdec
      let tz : ℝ := (tu : ℝ) + inner ℝ (z - u.1) e' / ‖η.1 - ξ.1‖
      have hz_eq : (1 - tz) • ξ.1 + tz • η.1 = z := by
        rw [show (1 - tz) • ξ.1 + tz • η.1 = u.1 + (tz - (tu : ℝ)) • (η.1 - ξ.1) by
          rw [← htu, euclideanChord_apply]; module,
          show tz - (tu : ℝ) = inner ℝ (z - u.1) e' / ‖η.1 - ξ.1‖ by dsimp only [tz]; ring,
          ← hdec]; abel
      have htz_ioo : tz ∈ Ioo (0 : ℝ) 1 := by
        have hsq : ‖(1 - tz) • ξ.1 + tz • η.1‖ ^ 2 < 1 := by
          rw [hz_eq]; nlinarith [mem_ball_zero_iff.mp hzD, norm_nonneg z]
        rw [norm_sq_affineCombo_circlePt] at hsq
        have hneg : tz * (tz - 1) < 0 := by nlinarith [sq_pos_of_pos hξη_pos]
        exact ⟨by nlinarith, by nlinarith⟩
      exact ⟨⟨⟨tz, htz_ioo.1.le, htz_ioo.2.le⟩, by simpa [euclideanChord_apply] using hz_eq⟩, hzD⟩
  have htu0 : (0 : ℝ) < tu := htu_ioo.1; have htu1 : (tu : ℝ) < 1 := htu_ioo.2
  have htv0 : (0 : ℝ) < tv := htv_ioo.1; have htv1 : (tv : ℝ) < 1 := htv_ioo.2
  rcases lt_or_gt_of_ne htu_ne_tv with hlt | hgt
  · have hpos : 0 < (tv : ℝ) - (tu : ℝ) := sub_pos.mpr hlt
    have hL_eq : ‖v.1 - u.1‖ = ((tv : ℝ) - (tu : ℝ)) * ‖η.1 - ξ.1‖ := by
      rw [hdiff_vu, norm_smul, Real.norm_of_nonneg hpos.le]
    have he_eq : sideUnitDir u v = (‖η.1 - ξ.1‖⁻¹ : ℝ) • (η.1 - ξ.1) := by
      rw [sideUnitDir_def, hL_eq, hdiff_vu, smul_smul, mul_inv, mul_comm _ (‖η.1 - ξ.1‖⁻¹),
        mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
    refine ⟨η, ξ, (1 - (tu : ℝ)) * ‖η.1 - ξ.1‖, (tu : ℝ) * ‖η.1 - ξ.1‖,
      by rw [hL_eq]; exact mul_lt_mul_of_pos_right (by linarith) hξη_pos, mul_pos htu0 hξη_pos,
      by rw [c.endpoints_def, pair_comm], ?_, ?_, hdet_iff⟩ <;>
      · rw [he_eq, smul_smul, mul_assoc, mul_inv_cancel₀ hξη_pos.ne', mul_one, ← htu,
          euclideanChord_apply]; module
  · have hpos : 0 < (tu : ℝ) - (tv : ℝ) := sub_pos.mpr hgt
    have hL_eq : ‖v.1 - u.1‖ = ((tu : ℝ) - (tv : ℝ)) * ‖η.1 - ξ.1‖ := by
      rw [hdiff_vu, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith : (tv : ℝ) - (tu : ℝ) < 0),
        neg_sub]
    have he_eq : sideUnitDir u v = -((‖η.1 - ξ.1‖⁻¹ : ℝ) • (η.1 - ξ.1)) := by
      rw [sideUnitDir_def, hL_eq, hdiff_vu, smul_smul, ← neg_smul]
      congr 1; field_simp [hpos.ne', hξη_pos.ne']; ring
    refine ⟨ξ, η, (tu : ℝ) * ‖η.1 - ξ.1‖, (1 - (tu : ℝ)) * ‖η.1 - ξ.1‖,
      by rw [hL_eq]; exact mul_lt_mul_of_pos_right (by linarith) hξη_pos,
      mul_pos (sub_pos.mpr htu1) hξη_pos, c.endpoints_def, ?_, ?_, hdet_iff⟩ <;>
      · rw [he_eq, smul_neg, smul_smul, mul_assoc, mul_inv_cancel₀ hξη_pos.ne', mul_one, ← htu,
          euclideanChord_apply]; module

/-- Existence of an inward unit normal $n_{\mathrm{in}}$ orthogonal to the side segment $[u, v]$
such that the open polygon interior $P$ lies strictly in the half-plane
$\{z \mid 0 < \langle z - u, n_{\mathrm{in}} \rangle_{\mathbb{R}}\}$. -/
theorem exists_inward_unit_normal (P : ConvexPolygonInDisk euclideanCurveSystem)
    (i : Fin P.numSides) {u v : DiskPt} (huv : u ≠ v)
    (hface : closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u.1 v.1) :
    ∃ n_in : ℂ, ‖n_in‖ = 1 ∧ inner ℝ (sideUnitDir u v) n_in = 0 ∧
      ∀ z ∈ P.carrier, 0 < inner ℝ (z - u.1) n_in := by
  have hu_tr : u.1 ∈ (P.sideLine i).diskTrace := (hface.symm ▸ left_mem_segment ℝ u.1 v.1).2
  have hv_tr : v.1 ∈ (P.sideLine i).diskTrace := (hface.symm ▸ right_mem_segment ℝ u.1 v.1).2
  obtain ⟨_, _, _, _, _, _, _, _, _, hdet_iff⟩ :=
    euclidean_chord_endpoints_coords (P.sideLine_represents i) huv hu_tr hv_tr
  set e := sideUnitDir u v
  have he : ‖e‖ = 1 := norm_sideUnitDir huv
  let n₀ : ℂ := Complex.I * e
  have hn₀ : ‖n₀‖ = 1 := by dsimp only [n₀]; rw [norm_mul, Complex.norm_I, he, one_mul]
  have horth₀ : inner ℝ e n₀ = 0 := inner_orth_I he
  have hne0 : ∀ z ∈ P.carrier, inner ℝ (z - u.1) n₀ ≠ 0 := fun z hz h0 ↦
    disjoint_left.mp (P.sideLine_disjoint_carrier i)
      ((hdet_iff z (P.subset_disk hz)).mpr (inner_I_mul_eq_det2 e (z - u.1) ▸ h0)).1 hz
  have hcont : Continuous (fun z : ℂ ↦ inner ℝ (z - u.1) n₀) :=
    (continuous_id.sub continuous_const).inner continuous_const
  rcases P.isConnected_carrier.isPreconnected.subset_or_subset
      (isOpen_Ioi.preimage hcont) (isOpen_Iio.preimage hcont)
      (disjoint_left.mpr fun z h1 h2 ↦ by
        change (0 : ℝ) < _ at h1; change _ < (0 : ℝ) at h2; linarith)
      (fun z hz ↦ (lt_or_gt_of_ne (hne0 z hz)).symm) with hpos | hneg
  · exact ⟨n₀, hn₀, horth₀, fun z hz ↦ hpos hz⟩
  · exact ⟨-n₀, by rw [norm_neg, hn₀], by rw [inner_neg_right, horth₀, neg_zero],
      fun z hz ↦ by rw [inner_neg_right, neg_pos]; exact hneg hz⟩

/-! ### 3. Continuity of `thetaPseudoDist` on Open Side Segments Away from Endpoints -/

theorem continuous_projPt_pair :
    Continuous (fun p : CirclePt × DiskPt ↦ euclideanCurveSystem.projPt p.2 p.1) :=
  ((continuous_projMap euclideanCurveSystem).comp (continuous_snd.prodMk continuous_fst)).congr
    (fun p ↦ projMap_apply euclideanCurveSystem (p.2, p.1))

theorem mem_openSegment_coords {u v : DiskPt} (huv : u ≠ v) {z : ℂ} :
    z ∈ openSegment ℝ u.1 v.1 ↔
      ∃ t ∈ Ioo (0 : ℝ) 1, z = u.1 + (t * ‖v.1 - u.1‖) • sideUnitDir u v := by
  have hve := sub_eq_norm_smul_sideUnitDir huv
  rw [openSegment_eq_image']
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by rw [← h, mul_smul, ← hve]⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by rw [h, mul_smul, ← hve]⟩⟩

theorem eq_of_cwArcLen_eq {θ p q : CirclePt} (h : cwArcLen θ p = cwArcLen θ q) : p = q :=
  cwArcLen_eq_zero_iff.mp (by have := cwArcLen_add_of_le h.le; linarith)

private lemma projPt_eq_of_det2_zero {a b : DiskPt} {θ : CirclePt}
    (h : det2 (a.1 - θ.1) (b.1 - θ.1) = 0) :
    euclideanCurveSystem.projPt a θ = euclideanCurveSystem.projPt b θ :=
  eq_of_cwArcLen_eq (le_antisymm
    ((cwArcLen_projPt_le_iff_det2_nonneg b a θ).mpr (by rw [det2_anticomm, h, neg_zero]))
    ((cwArcLen_projPt_le_iff_det2_nonneg a b θ).mpr h.ge))

private lemma projPt_mem_openCwArc_supports_of_mem_openSegment
    (P : ConvexPolygonInDisk euclideanCurveSystem) (i : Fin P.numSides)
    {u v : DiskPt} (huv : u ≠ v)
    (hface : closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u.1 v.1)
    {θ : CirclePt} (hθ : θ ∉ (P.sideLine i).endpoints)
    {z : DiskPt} (hz : z.1 ∈ openSegment ℝ u.1 v.1) :
    euclideanCurveSystem.projPt z θ ∈ openCwArc (P.supportRight θ) (P.supportLeft θ) ∧
      θ ∉ cwArc (P.supportRight θ) (P.supportLeft θ) := by
  have hz_cl : z.1 ∈ closure P.carrier := (hface.symm ▸ openSegment_subset_segment ℝ u.1 v.1 hz).1
  have hu_cl : u.1 ∈ closure P.carrier := (hface.symm ▸ left_mem_segment ℝ u.1 v.1).1
  have hv_cl : v.1 ∈ closure P.carrier := (hface.symm ▸ right_mem_segment ℝ u.1 v.1).1
  have hu_tr : u.1 ∈ (P.sideLine i).diskTrace := (hface.symm ▸ left_mem_segment ℝ u.1 v.1).2
  have hv_tr : v.1 ∈ (P.sideLine i).diskTrace := (hface.symm ▸ right_mem_segment ℝ u.1 v.1).2
  obtain ⟨p₀, hp₀⟩ := P.nonempty
  obtain ⟨hηξ, _, hθ_arc⟩ := (strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp
    (P.strictCyclicOrder4_support_projPt θ (x := ⟨p₀, P.subset_disk hp₀⟩) hp₀).rotate
  have hθ_not : θ ∉ cwArc (P.supportRight θ) (P.supportLeft θ) :=
    (not_mem_cwArc_iff hηξ (openCwArc.ne_right hθ_arc) (openCwArc.ne_left hθ_arc)).mpr hθ_arc.1
  have hle₁ := P.cwArcLen_supportRight_le_of_mem_closure θ hz_cl
  have hle₂ := P.le_cwArcLen_supportLeft_of_mem_closure θ hz_cl
  obtain ⟨a, b, ha, hb, hab, hzab⟩ := hz
  have hsub_comb : z.1 - θ.1 = a • (u.1 - θ.1) + b • (v.1 - θ.1) := by
    rw [← hzab, smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
  have hcol_kill : ∀ w : DiskPt,
      (∀ q : DiskPt, q.1 ∈ closure P.carrier → 0 ≤ det2 (q.1 - θ.1) (w.1 - θ.1)) ∨
      (∀ q : DiskPt, q.1 ∈ closure P.carrier → det2 (q.1 - θ.1) (w.1 - θ.1) ≤ 0) →
      euclideanCurveSystem.projPt z θ ≠ euclideanCurveSystem.projPt w θ := by
    intro w hsign heq
    have hdet_z : det2 (z.1 - θ.1) (w.1 - θ.1) = 0 := by
      have h := sin_half_sub_cwArcLen_projPt z w θ
      rw [heq, sub_self, zero_div, Real.sin_zero] at h
      exact (div_eq_zero_iff.mp h.symm).resolve_right
        (mul_pos (diskPt_sub_circlePt_norm_pos z θ) (diskPt_sub_circlePt_norm_pos w θ)).ne'
    rw [hsub_comb, det2_add_left, det2_smul_left, det2_smul_left] at hdet_z
    have hduv : det2 (u.1 - θ.1) (w.1 - θ.1) = 0 ∧ det2 (v.1 - θ.1) (w.1 - θ.1) = 0 := by
      rcases hsign with hpos | hneg
      · have := hpos u hu_cl; have := hpos v hv_cl; exact ⟨by nlinarith, by nlinarith⟩
      · have := hneg u hu_cl; have := hneg v hv_cl; exact ⟨by nlinarith, by nlinarith⟩
    have hproj_uv := (projPt_eq_of_det2_zero hduv.1).trans (projPt_eq_of_det2_zero hduv.2).symm
    rcases (ConvexPolygonInDisk.projPt_eq_iff_eq_or_mem_endpoints
        euclideanCurveSystem θ u v).mp hproj_uv with rfl | ⟨_, hθ_uv⟩
    · exact huv rfl
    · have himg_eq := euclideanCurveSystem.unique_of_disk'
        (euclideanCurveSystem.curveThrough_represents huv) (P.sideLine_represents i)
        u.2 v.2 (Subtype.coe_ne_coe.mpr huv) (euclideanCurveSystem.left_mem_curveThrough huv)
        (euclideanCurveSystem.right_mem_curveThrough huv) hu_tr.1 hv_tr.1
      exact hθ (ProperDiskCurve.endpoints_eq_of_image_eq himg_eq ▸ hθ_uv)
  have hne_right : euclideanCurveSystem.projPt z θ ≠ P.supportRight θ := by
    obtain ⟨j, hj⟩ := P.exists_vert_supportRight θ
    rw [hj]; refine hcol_kill (P.verts j) (Or.inl fun q hq ↦ ?_)
    exact (cwArcLen_projPt_le_iff_det2_nonneg q (P.verts j) θ).mp
      (hj ▸ P.cwArcLen_supportRight_le_of_mem_closure θ hq)
  have hne_left : euclideanCurveSystem.projPt z θ ≠ P.supportLeft θ := by
    obtain ⟨j, hj⟩ := P.exists_vert_supportLeft θ
    rw [hj]; refine hcol_kill (P.verts j) (Or.inr fun q hq ↦ ?_)
    have h := (cwArcLen_projPt_le_iff_det2_nonneg (P.verts j) q θ).mp
      (hj ▸ P.le_cwArcLen_supportLeft_of_mem_closure θ hq)
    rw [det2_anticomm] at h; linarith
  have hlt' : cwArcLen θ (euclideanCurveSystem.projPt z θ) < cwArcLen θ (P.supportLeft θ) :=
    lt_of_le_of_ne hle₂ fun e ↦ hne_left (eq_of_cwArcLen_eq e)
  exact ⟨mem_openCwArc_iff.mpr ⟨cwArcLen_pos_iff.mpr hne_right.symm,
    by linarith [cwArcLen_add_of_le hle₁, cwArcLen_add_of_le (hle₁.trans hle₂)]⟩, hθ_not⟩

/-- Joint continuity of $(\theta, x, y) \mapsto d_\theta(x, y)$ at points
$(\theta, z_1, z_2)$ where $z_1, z_2$ lie in the open side segment $(u, v)$ and $\theta$ is not
an endpoint of the supporting side line $\sigma_i$. -/
theorem continuousAt_thetaPseudoDist_of_mem_openSegment
    (P : ConvexPolygonInDisk euclideanCurveSystem) (i : Fin P.numSides)
    {u v : DiskPt} (huv : u ≠ v)
    (hface : closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u.1 v.1)
    {θ : CirclePt} (hθ : θ ∉ (P.sideLine i).endpoints)
    {z₁ z₂ : DiskPt} (hz₁ : z₁.1 ∈ openSegment ℝ u.1 v.1)
    (hz₂ : z₂.1 ∈ openSegment ℝ u.1 v.1) :
    ContinuousAt (fun p : CirclePt × DiskPt × DiskPt ↦ P.thetaPseudoDist p.1 p.2.1 p.2.2)
      (θ, z₁, z₂) := by
  obtain ⟨hz₁_arc, hθ_not⟩ :=
    projPt_mem_openCwArc_supports_of_mem_openSegment P i huv hface hθ hz₁
  obtain ⟨hz₂_arc, _⟩ :=
    projPt_mem_openCwArc_supports_of_mem_openSegment P i huv hface hθ hz₂
  let F : CirclePt × DiskPt × DiskPt →
      CirclePt × CirclePt × CirclePt × CirclePt × CirclePt := fun p ↦
    (p.1, P.supportLeft p.1, P.supportRight p.1,
      euclideanCurveSystem.projPt p.2.1 p.1, euclideanCurveSystem.projPt p.2.2 p.1)
  have hF_cont : Continuous F :=
    continuous_fst.prodMk ((P.continuous_supportLeft.comp continuous_fst).prodMk
      ((P.continuous_supportRight.comp continuous_fst).prodMk
        ((continuous_projPt_pair.comp
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_projPt_pair.comp
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))))
  have hc : ContinuousAt (fun p : CirclePt × DiskPt × DiskPt ↦
      arcCrossRatioDist (F p).1 (F p).2.1 (F p).2.2.1 (F p).2.2.2.1 (F p).2.2.2.2) (θ, z₁, z₂) :=
    ContinuousAt.comp (g := fun q : CirclePt × CirclePt × CirclePt × CirclePt × CirclePt ↦
        arcCrossRatioDist q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) (f := F)
      (continuousAt_arcCrossRatioDist hz₁_arc hz₂_arc hθ_not) hF_cont.continuousAt
  exact hc.congr (Filter.Eventually.of_forall fun p ↦ (P.thetaPseudoDist_def p.1 p.2.1 p.2.2).symm)


end Papers.arxiv_2311_05968
