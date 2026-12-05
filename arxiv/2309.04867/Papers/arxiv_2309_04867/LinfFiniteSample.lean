module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mi Zhou, "Finite-sample analysis of
   rotation operator under $l_2$ norm and $l_\infty$ norm", arXiv:2309.04867 (v1),
   https://arxiv.org/abs/2309.04867. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_04867/README.md.
-/

public import Papers.arxiv_2309_04867.LinfRates

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Strict Sub-Unit Contraction and Non-Exceptional $\ell_\infty$ Finite-Sample Bounds

This module establishes strict sub-unit pseudo-period contraction `linfBetaU θ < 1` for every
acute rotation angle $\theta \in (0, \pi / 2)$ at step size $\alpha = 1 / 2$ and proves the
resulting finite-sample convergence bounds for all non-exceptional angles
$\theta \in (0, \pi) \setminus \{\pi / 2\}$:

- Strict sub-unit contraction `linfBetaU_lt_one` for $\theta \in (0, \pi / 2)$, proved
  constructively across the regimes $[\pi / 3, \pi / 2)$, $[\pi / 4, \pi / 3)$, and
  $(0, \pi / 4)$.
- Finite-sample $\ell_\infty$ bounds for acute angles (`linf_finite_sample_bound_acute`) and
  obtuse angles (`linf_finite_sample_bound_obtuse`).
- Unified non-exceptional finite-sample bounds (`linf_finite_sample_bound_not_mem_Theta` and
  `linf_finite_sample_bound_rat_mul_pi`) relative to the fixed point $x^*$.
- Joint intended-domain non-vacuity witness `exists_nontrivial_linf_rates_witness`.

## Main declarations

- `linfBetaU_lt_one`
- `linf_finite_sample_bound_acute`, `linf_finite_sample_bound_obtuse`,
  `linf_finite_sample_bound_not_mem_Theta`, `linf_finite_sample_bound_rat_mul_pi`,
  `exists_nontrivial_linf_rates_witness`

## Source correspondence

Anchored to Section 2.3 (`\label{sec:problem}`, and
`\label{eqn:infpiover4}`) of Mi Zhou, *"Finite-sample analysis of rotation operator under
$l_2$ norm and $l_\infty$ norm"* (`arXiv:2309.04867v1`):
- Strict sub-unit bound $\beta_u < 1$ for $\theta \in (0, \pi / 2)$: `linfBetaU_lt_one`.
- Finite-sample bounds for $\theta \notin \{\pi / 2, \pi\}$: `linf_finite_sample_bound_acute`,
  `linf_finite_sample_bound_obtuse`, `linf_finite_sample_bound_not_mem_Theta` (generalizing to
  all real angles $\theta \in (0, \pi) \setminus \{\pi / 2\}$), and
  `linf_finite_sample_bound_rat_mul_pi` (for rational multiples $\theta = \frac{p}{q}\pi$).
-/

public section

namespace Papers.arxiv_2309_04867

noncomputable section

/-! ### Strict Sub-Unit Contraction `linfBetaU θ < 1` for $\theta \in (0, \pi / 2)$ -/

section AcuteContraction

private lemma mkLinf2_zero (x y : ℝ) : mkLinf2 x y 0 = x :=
  rfl

private lemma mkLinf2_one (x y : ℝ) : mkLinf2 x y 1 = y :=
  rfl

private lemma abs_sin_lt_cos_of_mem_Ioo_fs {t : ℝ} (ht_lo : -(Real.pi / 4) < t)
    (ht_hi : t < Real.pi / 4) : |Real.sin t| < Real.cos t := by
  have hcos_abs : Real.cos t = Real.cos |t| := (Real.cos_abs t).symm
  have hsin_abs : |Real.sin t| = Real.sin |t| := by
    rcases le_or_gt 0 t with hnn | hneg
    · rw [abs_of_nonneg hnn, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [Real.pi_pos])
    · have hsin_neg : Real.sin t < 0 := by
        have hpos : 0 < Real.sin (-t) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
        rw [Real.sin_neg] at hpos
        linarith
      rw [abs_of_neg hsin_neg, ← Real.sin_neg, abs_of_neg hneg]
  have habs_lt : |t| < Real.pi / 4 := abs_lt.mpr ⟨ht_lo, ht_hi⟩
  rw [hsin_abs, hcos_abs, ← Real.cos_pi_div_two_sub]
  exact Real.strictAntiOn_cos
    ⟨abs_nonneg _, habs_lt.le.trans (by linarith [Real.pi_pos])⟩
    ⟨by linarith [Real.pi_pos], by linarith [abs_nonneg t, Real.pi_pos]⟩
    (by linarith)

private def faceAngle (θ u : ℝ) : ℝ :=
  Real.arctan ((Real.tan u + Real.tan (u + θ)) / 2)

private lemma tan_faceAngle (θ u : ℝ) :
    Real.tan (faceAngle θ u) = (Real.tan u + Real.tan (u + θ)) / 2 :=
  Real.tan_arctan _

private lemma lt_faceAngle_of_tan_lt {a θ u : ℝ} (ha_lo : -(Real.pi / 2) < a)
    (ha_hi : a < Real.pi / 2) (h : Real.tan a < (Real.tan u + Real.tan (u + θ)) / 2) :
    a < faceAngle θ u := by
  rw [faceAngle, ← Real.arctan_tan ha_lo ha_hi]
  exact Real.arctan_strictMono h

private lemma le_faceAngle_of_tan_le {a θ u : ℝ} (ha_lo : -(Real.pi / 2) < a)
    (ha_hi : a < Real.pi / 2) (h : Real.tan a ≤ (Real.tan u + Real.tan (u + θ)) / 2) :
    a ≤ faceAngle θ u := by
  rw [faceAngle, ← Real.arctan_tan ha_lo ha_hi]
  exact Real.arctan_mono h

private lemma faceAngle_lt_of_tan_lt {b θ u : ℝ} (hb_lo : -(Real.pi / 2) < b)
    (hb_hi : b < Real.pi / 2) (h : (Real.tan u + Real.tan (u + θ)) / 2 < Real.tan b) :
    faceAngle θ u < b := by
  rw [faceAngle, ← Real.arctan_tan hb_lo hb_hi]
  exact Real.arctan_strictMono h

private lemma kmLinfStep_faceAngle {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {u : ℝ} (hu_lo : -(Real.pi / 4) ≤ u) (hu_hi : u ≤ Real.pi / 4 - θ) :
    kmLinfStep θ (1 / 2) (mkLinf2 1 (Real.tan u)) =
        mkLinf2 1 (Real.tan (faceAngle θ u)) ∧
      -(Real.pi / 4) ≤ faceAngle θ u ∧ faceAngle θ u < Real.pi / 4 := by
  have hu_lt_pi4 : u < Real.pi / 4 := by linarith [hθ.1]
  have hcos_u : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨hrx0, hrx1⟩ := rotLinf_lateral_coords θ u hcos_u.ne'
  have hcos_ut : 0 < Real.cos (u + θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_le : |Real.sin (u + θ)| ≤ Real.cos (u + θ) :=
    abs_sin_le_cos_of_mem_Icc (by linarith [hθ.1]) (by linarith)
  have hrot_norm : ‖rotLinf θ (mkLinf2 1 (Real.tan u))‖ = Real.cos (u + θ) / Real.cos u := by
    rw [norm_linf2_eq, hrx0, hrx1, abs_div, abs_div, abs_of_pos hcos_u, abs_of_pos hcos_ut,
      max_eq_left (div_le_div_of_nonneg_right hsin_le hcos_u.le)]
  have htan_u_lt : Real.tan u < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu_lt_pi4
  have htan_u_ge : -1 ≤ Real.tan u := by
    rw [← Real.tan_pi_div_four, ← Real.tan_neg]
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu_lo
  have htan_ut_le : Real.tan (u + θ) ≤ 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
  have htan_ut_ge : -1 ≤ Real.tan (u + θ) := by
    rw [← Real.tan_pi_div_four, ← Real.tan_neg]
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hθ.1])
  have hx_norm : ‖mkLinf2 1 (Real.tan u)‖ = 1 := by
    rw [norm_linf2_eq, mkLinf2_zero, mkLinf2_one, abs_one]
    exact max_eq_left (abs_le.mpr ⟨htan_u_ge, htan_u_lt.le⟩)
  have hγ : gammaLinf θ (mkLinf2 1 (Real.tan u)) = Real.cos u / Real.cos (u + θ) := by
    rw [gammaLinf_def, hx_norm, hrot_norm, one_div, inv_div]
  have hstep : kmLinfStep θ (1 / 2) (mkLinf2 1 (Real.tan u)) =
      mkLinf2 1 (Real.tan (faceAngle θ u)) := by
    apply linf2_ext
    · simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        rotLinfNormed_apply]
      rw [mkLinf2_zero, mkLinf2_zero, hγ, hrx0]
      field_simp [hcos_u.ne', hcos_ut.ne']
      ring
    · simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        rotLinfNormed_apply]
      rw [mkLinf2_one, mkLinf2_one, hγ, hrx1, tan_faceAngle, Real.tan_eq_sin_div_cos,
        Real.tan_eq_sin_div_cos]
      field_simp [hcos_u.ne', hcos_ut.ne']
      ring
  refine ⟨hstep, ?_, ?_⟩
  · rw [faceAngle, ← Real.arctan_one, ← Real.arctan_neg]
    exact Real.arctan_mono (by linarith)
  · rw [faceAngle, ← Real.arctan_one]
    exact Real.arctan_strictMono (by linarith)

private lemma norm_kmLinfStep_cross_lt_one {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {u : ℝ} (hu_lo : Real.pi / 4 - θ < u) (hu_hi : u < Real.pi / 4) :
    ‖kmLinfStep θ (1 / 2) (mkLinf2 1 (Real.tan u))‖ < 1 := by
  have hu_ge_neg : -(Real.pi / 4) < u := by linarith [hθ.2]
  have hcos_u : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨hrx0, hrx1⟩ := rotLinf_lateral_coords θ u hcos_u.ne'
  have hshift_lo : -(Real.pi / 4) < u + θ - Real.pi / 2 := by linarith
  have hshift_hi : u + θ - Real.pi / 2 < Real.pi / 4 := by linarith [hθ.2]
  have hsin_eq : Real.sin (u + θ) = Real.cos (u + θ - Real.pi / 2) :=
    (Real.cos_sub_pi_div_two (u + θ)).symm
  have hcos_eq : Real.cos (u + θ) = -Real.sin (u + θ - Real.pi / 2) := by
    rw [Real.sin_sub_pi_div_two]
    ring
  have hsin_pt : 0 < Real.sin (u + θ) := by
    rw [hsin_eq]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_lt : |Real.cos (u + θ)| < Real.sin (u + θ) := by
    rw [hcos_eq, abs_neg, hsin_eq]
    exact abs_sin_lt_cos_of_mem_Ioo_fs hshift_lo hshift_hi
  have hrot_norm : ‖rotLinf θ (mkLinf2 1 (Real.tan u))‖ = Real.sin (u + θ) / Real.cos u := by
    rw [norm_linf2_eq, hrx0, hrx1, abs_div, abs_div, abs_of_pos hcos_u, abs_of_pos hsin_pt,
      max_eq_right (div_le_div_of_nonneg_right hcos_lt.le hcos_u.le)]
  have htan_u_lt : Real.tan u < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu_hi
  have htan_u_gt : -1 < Real.tan u := by
    rw [← Real.tan_pi_div_four, ← Real.tan_neg]
    exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu_ge_neg
  have hx_norm : ‖mkLinf2 1 (Real.tan u)‖ = 1 := by
    rw [norm_linf2_eq, mkLinf2_zero, mkLinf2_one, abs_one]
    exact max_eq_left (abs_le.mpr ⟨htan_u_gt.le, htan_u_lt.le⟩)
  have hγ : gammaLinf θ (mkLinf2 1 (Real.tan u)) = Real.cos u / Real.sin (u + θ) := by
    rw [gammaLinf_def, hx_norm, hrot_norm, one_div, inv_div]
  have hstep0 : kmLinfStep θ (1 / 2) (mkLinf2 1 (Real.tan u)) 0 =
      (1 + Real.cos (u + θ) / Real.sin (u + θ)) / 2 := by
    simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rotLinfNormed_apply]
    rw [mkLinf2_zero, hγ, hrx0]
    field_simp [hcos_u.ne', hsin_pt.ne']
    ring
  have hstep1 : kmLinfStep θ (1 / 2) (mkLinf2 1 (Real.tan u)) 1 = (Real.tan u + 1) / 2 := by
    simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rotLinfNormed_apply]
    rw [mkLinf2_one, hγ, hrx1]
    field_simp [hcos_u.ne', hsin_pt.ne']
    ring
  have hratio_abs : |Real.cos (u + θ) / Real.sin (u + θ)| < 1 := by
    rw [abs_div, abs_of_pos hsin_pt, div_lt_one hsin_pt]
    exact hcos_lt
  obtain ⟨hr_lo, hr_hi⟩ := abs_lt.mp hratio_abs
  have hb0 : |kmLinfStep θ (1 / 2) (mkLinf2 1 (Real.tan u)) 0| < 1 := by
    rw [hstep0, abs_lt]
    constructor <;> linarith
  have hb1 : |kmLinfStep θ (1 / 2) (mkLinf2 1 (Real.tan u)) 1| < 1 := by
    rw [hstep1, abs_lt]
    constructor <;> linarith
  rw [norm_linf2_eq]
  exact max_lt hb0 hb1

private lemma faceAngle_mono {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {u₁ u₂ : ℝ}
    (h1 : -(Real.pi / 4) ≤ u₁) (h12 : u₁ ≤ u₂) (h2 : u₂ ≤ Real.pi / 4 - θ) :
    faceAngle θ u₁ ≤ faceAngle θ u₂ := by
  have htan1 : Real.tan u₁ ≤ Real.tan u₂ :=
    Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [hθ.1, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [hθ.1, Real.pi_pos]⟩ h12
  have htan2 : Real.tan (u₁ + θ) ≤ Real.tan (u₂ + θ) :=
    Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
  rw [faceAngle, faceAngle]
  exact Real.arctan_mono (by linarith)

private lemma cos_add_cos_two_mul_eq (m d : ℝ) :
    Real.cos (2 * d) + Real.cos (2 * m) = 2 * (Real.cos (m - d) * Real.cos (m + d)) := by
  rw [Real.cos_sub, Real.cos_add, Real.cos_two_mul, Real.cos_two_mul]
  rw [show (Real.cos m * Real.cos d + Real.sin m * Real.sin d) *
      (Real.cos m * Real.cos d - Real.sin m * Real.sin d) =
      Real.cos m ^ 2 * Real.cos d ^ 2 - Real.sin m ^ 2 * Real.sin d ^ 2 by ring,
    Real.sin_sq m, Real.sin_sq d]
  ring

private lemma tan_sub_add_tan_add_eq {m d : ℝ} (hcos1 : Real.cos (m - d) ≠ 0)
    (hcos2 : Real.cos (m + d) ≠ 0) :
    (Real.tan (m - d) + Real.tan (m + d)) / 2 =
      Real.sin (2 * m) / (Real.cos (2 * d) + Real.cos (2 * m)) := by
  have hcos_prod := cos_add_cos_two_mul_eq m d
  have hsin_sum :
      Real.sin (m - d) * Real.cos (m + d) + Real.cos (m - d) * Real.sin (m + d) =
        Real.sin (2 * m) := by
    rw [← Real.sin_add (m - d) (m + d)]
    ring_nf
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_add_div _ _ hcos1 hcos2]
  rw [div_div, mul_comm _ 2, ← hcos_prod, hsin_sum]

private lemma tan_step_diff_identity {θ u : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (hu_lo : -(Real.pi / 4) ≤ u) (hu_hi : u ≤ Real.pi / 4 - θ) :
    Real.tan (u + θ / 2) - (Real.tan u + Real.tan (u + θ)) / 2 =
      2 * (-Real.tan (u + θ / 2)) * Real.sin (θ / 2) ^ 2 /
        (Real.cos θ + Real.cos (2 * (u + θ / 2))) := by
  set m : ℝ := u + θ / 2 with hm
  set d : ℝ := θ / 2 with hd
  have hcos_u : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hθ.1, Real.pi_pos]⟩
  have hcos_ut : 0 < Real.cos (u + θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_m : 0 < Real.cos m :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.1, Real.pi_pos]⟩
  have hu_eq : m - d = u := by rw [hm, hd]; ring
  have hut_eq : m + d = u + θ := by rw [hm, hd]; ring
  have h2d_eq : 2 * d = θ := by rw [hd]; ring
  have hcos_prod :
      Real.cos θ + Real.cos (2 * m) = 2 * (Real.cos u * Real.cos (u + θ)) := by
    rw [← hut_eq, ← hu_eq, ← h2d_eq]
    exact cos_add_cos_two_mul_eq m d
  have hden_pos : 0 < Real.cos θ + Real.cos (2 * m) := by
    rw [hcos_prod]
    exact mul_pos two_pos (mul_pos hcos_u hcos_ut)
  have havg := tan_sub_add_tan_add_eq (m := m) (d := d)
    (by rw [hu_eq]; exact hcos_u.ne') (by rw [hut_eq]; exact hcos_ut.ne')
  rw [hu_eq, hut_eq, h2d_eq] at havg
  rw [havg, Real.tan_eq_sin_div_cos, Real.sin_two_mul]
  field_simp [hcos_m.ne', hden_pos.ne']
  rw [← h2d_eq, Real.cos_two_mul d, Real.cos_two_mul m, Real.sin_sq d]
  ring

private lemma cos_add_cos_two_mul_ge_one {θ u : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 4))
    (hu_lo : -(Real.pi / 4) ≤ u) (hm_neg : u + θ / 2 < 0) :
    1 ≤ Real.cos θ + Real.cos (2 * (u + θ / 2)) := by
  have h2m_pos : 0 < -2 * (u + θ / 2) := by linarith
  have h2m_le : -2 * (u + θ / 2) ≤ Real.pi / 2 - θ := by linarith
  have hcos_ge_sin : Real.sin θ ≤ Real.cos (2 * (u + θ / 2)) := by
    rw [← Real.cos_pi_div_two_sub θ, ← Real.cos_neg (2 * (u + θ / 2)), show -(2 * (u + θ / 2)) =
      -2 * (u + θ / 2) by ring]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨h2m_pos.le, h2m_le.trans (by linarith [hθ.1, Real.pi_pos])⟩
      ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1, Real.pi_pos]⟩
      (by linarith)
  have hcos_θ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hsin_θ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hsq : (1 : ℝ) ^ 2 ≤ (Real.cos θ + Real.sin θ) ^ 2 := by
    have hid : (Real.cos θ + Real.sin θ) ^ 2 = 1 + 2 * Real.cos θ * Real.sin θ := by
      linear_combination Real.cos_sq_add_sin_sq θ
    rw [hid]
    nlinarith [mul_pos hcos_θ hsin_θ]
  have h1_le : 1 ≤ Real.cos θ + Real.sin θ := by
    nlinarith [add_pos hcos_θ hsin_θ]
  linarith

private def errFn (θ z : ℝ) : ℝ :=
  (8 / 11 : ℝ) * θ * ((Real.pi / 4) ^ 2 - (min z 0) ^ 2)

private lemma pi_sq_lt_ten : Real.pi ^ 2 < 10 := by
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

private lemma faceAngle_diff_bound {θ u : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 4))
    (hu_lo : -(Real.pi / 4) ≤ u) (hu_hi : u ≤ Real.pi / 4 - θ) (hm_neg : u + θ / 2 < 0) :
    u < faceAngle θ u ∧ faceAngle θ u < u + θ / 2 ∧
      (u + θ / 2) - faceAngle θ u < (-2 * (u + θ / 2)) * (θ ^ 2 / 4) := by
  set m : ℝ := u + θ / 2 with hm
  set u' : ℝ := faceAngle θ u with hu'
  have hm_lo : -(Real.pi / 4) < m := by rw [hm]; linarith [hθ.1]
  have hid := tan_step_diff_identity ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩ hu_lo hu_hi
  rw [← hm, ← tan_faceAngle θ u, ← hu'] at hid
  have htan_m_neg : Real.tan m < 0 := by
    rw [← Real.tan_zero]
    exact Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hm_neg
  have hden_ge_one : 1 ≤ Real.cos θ + Real.cos (2 * m) := by
    rw [hm]
    exact cos_add_cos_two_mul_ge_one hθ hu_lo (by rw [← hm]; exact hm_neg)
  have hsin_half_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hdiff_pos : 0 < Real.tan m - Real.tan u' := by
    rw [hid]
    exact div_pos
      (mul_pos (mul_pos two_pos (neg_pos.mpr htan_m_neg)) (sq_pos_of_pos hsin_half_pos))
      (by linarith)
  have htan_u_lt : Real.tan u < Real.tan (u + θ) :=
    Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos], by linarith [hθ.1, Real.pi_pos]⟩
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hθ.1])
  have hu_lt_u' : u < u' := by
    rw [hu']
    exact lt_faceAngle_of_tan_lt (by linarith [Real.pi_pos]) (by linarith [hθ.1, Real.pi_pos])
      (by linarith)
  have hu'_lt_m : u' < m := by
    rw [hu']
    exact faceAngle_lt_of_tan_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by rw [← tan_faceAngle θ u, ← hu']; linarith)
  set d : ℝ := m - u' with hd
  have hd_pos : 0 < d := by linarith
  have hd_lt : d < θ / 2 := by rw [hd, hm]; linarith
  have hd_lt_pi2 : d < Real.pi / 2 := by linarith [hθ.2]
  have hcos_m : 0 < Real.cos m :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_u' : 0 < Real.cos u' :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_d : 0 < Real.cos d :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd_lt_pi2⟩
  have hsin_m_neg : Real.sin m < 0 := by
    have hpos : 0 < Real.sin (-m) :=
      Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hm_neg) (by linarith [Real.pi_pos])
    rw [Real.sin_neg] at hpos
    linarith
  have hsin_d_pos : 0 < Real.sin d :=
    Real.sin_pos_of_pos_of_lt_pi hd_pos (by linarith [Real.pi_pos])
  have hcos_u'_lt : Real.cos u' < Real.cos m * Real.cos d := by
    rw [show u' = m - d by rw [hd]; ring, Real.cos_sub]
    nlinarith [mul_neg_of_neg_of_pos hsin_m_neg hsin_d_pos]
  have htan_diff_eq : Real.tan m - Real.tan u' = Real.sin d / (Real.cos m * Real.cos u') := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_sub_div _ _ hcos_m.ne' hcos_u'.ne',
      show Real.sin m * Real.cos u' - Real.cos m * Real.sin u' = Real.sin d by
        rw [hd, Real.sin_sub]]
  have htan_d_le : Real.tan d ≤ Real.cos m ^ 2 * (Real.tan m - Real.tan u') := by
    rw [htan_diff_eq, Real.tan_eq_sin_div_cos]
    calc Real.sin d / Real.cos d
        = Real.cos m ^ 2 * (Real.sin d / (Real.cos m ^ 2 * Real.cos d)) := by
          field_simp [hcos_m.ne', hcos_d.ne']
      _ ≤ Real.cos m ^ 2 * (Real.sin d / (Real.cos m * Real.cos u')) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hcos_m) hcos_d) (mul_pos hcos_m hcos_u')]
          nlinarith [mul_pos hsin_d_pos hcos_m, hcos_u'_lt]
  have hd_lt_rhs :
      d < Real.sin (-2 * m) * Real.sin (θ / 2) ^ 2 / (Real.cos θ + Real.cos (2 * m)) := by
    have hd_lt_tan : d < Real.tan d := Real.lt_tan hd_pos hd_lt_pi2
    have hrhs_eq :
        Real.cos m ^ 2 * (2 * (-Real.tan m) * Real.sin (θ / 2) ^ 2 /
            (Real.cos θ + Real.cos (2 * m))) =
          Real.sin (-2 * m) * Real.sin (θ / 2) ^ 2 / (Real.cos θ + Real.cos (2 * m)) := by
      rw [Real.tan_eq_sin_div_cos, neg_mul, Real.sin_neg, Real.sin_two_mul]
      field_simp [hcos_m.ne']
    calc d < Real.tan d := hd_lt_tan
      _ ≤ Real.cos m ^ 2 * (Real.tan m - Real.tan u') := htan_d_le
      _ = Real.sin (-2 * m) * Real.sin (θ / 2) ^ 2 / (Real.cos θ + Real.cos (2 * m)) := by
          rw [hid, hrhs_eq]
  have hsin_2m : Real.sin (-2 * m) ≤ -2 * m := Real.sin_le (by linarith)
  have hsin_half : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith [hθ.1])
  have hnum_le : Real.sin (-2 * m) * Real.sin (θ / 2) ^ 2 ≤ (-2 * m) * (θ ^ 2 / 4) := by
    have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      nlinarith [hsin_half_pos, hsin_half]
    have h1 : Real.sin (-2 * m) * Real.sin (θ / 2) ^ 2 ≤ (-2 * m) * Real.sin (θ / 2) ^ 2 :=
      mul_le_mul_of_nonneg_right hsin_2m (sq_nonneg _)
    have h2 : (-2 * m) * Real.sin (θ / 2) ^ 2 ≤ (-2 * m) * (θ / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by linarith)
    linarith
  have hd_bound : d < (-2 * m) * (θ ^ 2 / 4) := by
    calc d < Real.sin (-2 * m) * Real.sin (θ / 2) ^ 2 / (Real.cos θ + Real.cos (2 * m)) :=
          hd_lt_rhs
      _ ≤ Real.sin (-2 * m) * Real.sin (θ / 2) ^ 2 / 1 := by
          refine div_le_div_of_nonneg_left ?_ zero_lt_one hden_ge_one
          exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
            (sq_nonneg _)
      _ = Real.sin (-2 * m) * Real.sin (θ / 2) ^ 2 := div_one _
      _ ≤ (-2 * m) * (θ ^ 2 / 4) := hnum_le
  exact ⟨hu_lt_u', hu'_lt_m, hd_bound⟩

private lemma faceAngle_small_step_neg {θ u u' : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 4))
    (hu_lo : -(Real.pi / 4) ≤ u) (hm_neg : u + θ / 2 < 0)
    (hu_lt_u' : u < u') (hu'_lt_m : u' < u + θ / 2)
    (hd_bound : (u + θ / 2) - u' < (-2 * (u + θ / 2)) * (θ ^ 2 / 4)) :
    u' - u ≥ θ / 2 - (errFn θ u' - errFn θ u) := by
  set m : ℝ := u + θ / 2 with hm
  set d : ℝ := m - u' with hd
  have hprod_le : (-2 * m) * θ ≤ (Real.pi / 4) ^ 2 := by
    have hm_neg_le : -2 * m ≤ Real.pi / 2 - θ := by rw [hm]; linarith
    have h1 : (-2 * m) * θ ≤ (Real.pi / 2 - θ) * θ :=
      mul_le_mul_of_nonneg_right hm_neg_le hθ.1.le
    have h2_id : (Real.pi / 2 - θ) * θ = (Real.pi / 4) ^ 2 - (θ - Real.pi / 4) ^ 2 := by ring
    have h2 : (Real.pi / 2 - θ) * θ ≤ (Real.pi / 4) ^ 2 := by
      rw [h2_id]
      linarith [sq_nonneg (θ - Real.pi / 4)]
    linarith
  have hpi_sq : Real.pi ^ 2 < 10 := pi_sq_lt_ten
  have hd_step : d < (5 / 32 : ℝ) * θ := by
    have hpi4_sq : (Real.pi / 4) ^ 2 < 5 / 8 := by linarith only [hpi_sq]
    have h1 : (-2 * m) * (θ ^ 2 / 4) = ((-2 * m) * θ) * (θ / 4) := by ring
    have h2 : ((-2 * m) * θ) * (θ / 4) < (5 / 8 : ℝ) * (θ / 4) :=
      mul_lt_mul_of_pos_right (hprod_le.trans_lt hpi4_sq) (by linarith only [hθ.1])
    linarith only [hd_bound, hd, hm, h1, h2]
  have hstep_lb : (11 / 32 : ℝ) * θ < u' - u := by
    rw [hd, hm] at hd_step
    linarith only [hd_step]
  have hsum_neg : -2 * m < -(u + u') := by linarith only [hu'_lt_m, hm, hθ.1]
  have hsq_diff : (11 / 32 : ℝ) * θ * (-2 * m) < u ^ 2 - u' ^ 2 := by
    have hmul : (11 / 32 : ℝ) * θ * (-2 * m) < (u' - u) * (-(u + u')) :=
      mul_lt_mul hstep_lb hsum_neg.le (by linarith only [hm_neg, hm])
        (by linarith only [hstep_lb, hθ.1])
    linarith only [hmul]
  have hd_err : d < (8 / 11 : ℝ) * θ * (u ^ 2 - u' ^ 2) := by
    have hdiv : (-2 * m) * θ < (32 / 11 : ℝ) * (u ^ 2 - u' ^ 2) := by linarith only [hsq_diff]
    have h1 : (-2 * m) * (θ ^ 2 / 4) = ((-2 * m) * θ) * (θ / 4) := by ring
    have h2 : ((-2 * m) * θ) * (θ / 4) < ((32 / 11 : ℝ) * (u ^ 2 - u' ^ 2)) * (θ / 4) :=
      mul_lt_mul_of_pos_right hdiv (by linarith only [hθ.1])
    linarith only [hd_bound, hd, hm, h1, h2]
  have herr_eq : errFn θ u' - errFn θ u = (8 / 11 : ℝ) * θ * (u ^ 2 - u' ^ 2) := by
    have hu_le : u ≤ 0 := by linarith only [hu_lt_u', hu'_lt_m, hm_neg]
    have hu'_le : u' ≤ 0 := by linarith only [hu'_lt_m, hm_neg]
    dsimp only [errFn]
    rw [min_eq_left hu_le, min_eq_left hu'_le]
    ring
  rw [hd, hm] at hd_err
  linarith only [hd_err, herr_eq]

private lemma faceAngle_small_step {θ u : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 4))
    (hu_lo : -(Real.pi / 4) ≤ u) (hu_hi : u ≤ Real.pi / 4 - θ) :
    -(Real.pi / 4) ≤ faceAngle θ u ∧
      faceAngle θ u - u ≥ θ / 2 - (errFn θ (faceAngle θ u) - errFn θ u) := by
  set m : ℝ := u + θ / 2 with hm
  set u' : ℝ := faceAngle θ u with hu'
  have hm_lo : -(Real.pi / 4) < m := by rw [hm]; linarith [hθ.1]
  have hm_hi : m ≤ Real.pi / 4 - θ / 2 := by rw [hm]; linarith
  have hm_lt_pi4 : m < Real.pi / 4 := by linarith [hθ.1]
  have hu'_ge_neg : -(Real.pi / 4) ≤ u' := by
    have hu_ge_tan : -1 ≤ Real.tan u := by
      rw [← Real.tan_pi_div_four, ← Real.tan_neg]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [hθ.1, Real.pi_pos]⟩ hu_lo
    have hut_ge_tan : -1 ≤ Real.tan (u + θ) := by
      rw [← Real.tan_pi_div_four, ← Real.tan_neg]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hθ.1])
    rw [hu', faceAngle, ← Real.arctan_one, ← Real.arctan_neg]
    exact Real.arctan_mono (by linarith)
  refine ⟨hu'_ge_neg, ?_⟩
  by_cases hm_nonneg : 0 ≤ m
  · have hid := tan_step_diff_identity ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩ hu_lo hu_hi
    rw [← hm, ← tan_faceAngle θ u, ← hu'] at hid
    have htan_m_nonneg : 0 ≤ Real.tan m := by
      rw [← Real.tan_zero]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hm_nonneg
    have hden_ge : 0 < Real.cos θ + Real.cos (2 * m) := by
      have hcos_sum : Real.cos θ + Real.cos (2 * m) = 2 * (Real.cos u * Real.cos (u + θ)) := by
        rw [show θ = 2 * (θ / 2) by ring, show u = m - θ / 2 by rw [hm]; ring,
          show m - θ / 2 + 2 * (θ / 2) = m + θ / 2 by ring]
        exact cos_add_cos_two_mul_eq m (θ / 2)
      have hcu : 0 < Real.cos u :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hθ.1, Real.pi_pos]⟩
      have hcut : 0 < Real.cos (u + θ) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [Real.pi_pos]⟩
      linarith [mul_pos hcu hcut]
    have hdiff_le : Real.tan m - Real.tan u' ≤ 0 := by
      rw [hid]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos zero_le_two (neg_nonpos.mpr htan_m_nonneg))
          (sq_nonneg _))
        hden_ge.le
    have hm_le_u' : m ≤ u' := by
      rw [hu']
      exact le_faceAngle_of_tan_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (by rw [← tan_faceAngle θ u, ← hu']; linarith)
    have herr_mono : errFn θ u ≤ errFn θ u' := by
      dsimp only [errFn]
      have hmin_le : min u 0 ≤ min u' 0 :=
        min_le_min (by rw [hm] at hm_le_u'; linarith [hθ.1]) le_rfl
      have hmin_nonpos : min u' 0 ≤ 0 := min_le_right _ _
      have hsq : (min u' 0) ^ 2 ≤ (min u 0) ^ 2 := by
        nlinarith [min_le_right u 0]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity [hθ.1.le])
    linarith
  · have hm_neg : u + θ / 2 < 0 := by rw [← hm]; exact lt_of_not_ge hm_nonneg
    obtain ⟨hu_lt_u', hu'_lt_m, hd_bound⟩ :=
      faceAngle_diff_bound hθ hu_lo hu_hi hm_neg
    exact faceAngle_small_step_neg hθ hu_lo hm_neg hu_lt_u' hu'_lt_m hd_bound

private lemma half_lt_one_div_sqrt_three : (1 / 2 : ℝ) < 1 / Real.sqrt 3 := by
  have hsqrt3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact (lt_div_iff₀ hpos).mpr (by linarith)

private lemma exists_faceAngle_gt_cross {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ k : ℕ, k < pseudoPeriod θ ∧
      Real.pi / 4 - θ < (faceAngle θ)^[k] (-(Real.pi / 4)) := by
  let uOrb : ℕ → ℝ := fun k ↦ (faceAngle θ)^[k] (-(Real.pi / 4))
  by_contra! hnot
  rcases le_or_gt (Real.pi / 3) θ with hge_pi3 | hlt_pi3
  · have hT : pseudoPeriod θ = 3 := pseudoPeriod_eq_of_bounds (n := 3) (by norm_num)
      (by
        have hlt : ((2 : ℕ) : ℝ) < Real.pi / θ :=
          (lt_div_iff₀ hθ.1).mpr (by norm_num; linarith [hθ.2])
        simpa using hlt)
      ((div_le_iff₀ hθ.1).mpr (by norm_num; linarith [hge_pi3]))
    have h1le : uOrb 1 ≤ Real.pi / 4 - θ := hnot 1 (by omega)
    have h2le : uOrb 2 ≤ Real.pi / 4 - θ := hnot 2 (by omega)
    have hu0 : uOrb 0 = -(Real.pi / 4) := rfl
    have htan_ut0 : 0 < Real.tan (-(Real.pi / 4) + θ) := by
      rw [← Real.tan_zero]
      exact Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
        (by linarith [hge_pi3, Real.pi_pos])
    have hu1_gt : -(Real.pi / 6) < uOrb 1 := by
      have hu1 : uOrb 1 = faceAngle θ (-(Real.pi / 4)) := rfl
      rw [hu1]
      refine lt_faceAngle_of_tan_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ?_
      rw [Real.tan_neg, Real.tan_pi_div_six, Real.tan_neg, Real.tan_pi_div_four]
      linarith [half_lt_one_div_sqrt_three]
    have htan_ut1 : (1 / 2 : ℝ) < Real.tan (uOrb 1 + θ) := by
      have hlt : Real.tan (Real.pi / 6) < Real.tan (uOrb 1 + θ) :=
        Real.strictMonoOn_tan
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [h1le, Real.pi_pos]⟩ (by linarith)
      rw [Real.tan_pi_div_six] at hlt
      exact half_lt_one_div_sqrt_three.trans hlt
    have hu2_gt : 0 < uOrb 2 := by
      have hu2 : uOrb 2 = faceAngle θ (uOrb 1) := by
        change (faceAngle θ)^[2] (-(Real.pi / 4)) = faceAngle θ ((faceAngle θ)^[1] (-(Real.pi / 4)))
        rw [Function.iterate_succ_apply']
      rw [hu2]
      refine lt_faceAngle_of_tan_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ?_
      rw [Real.tan_zero]
      have htan_u1 : -(1 / 2 : ℝ) < Real.tan (uOrb 1) := by
        have hu1 : uOrb 1 = faceAngle θ (-(Real.pi / 4)) := rfl
        rw [hu1, tan_faceAngle, Real.tan_neg, Real.tan_pi_div_four]
        linarith
      linarith
    linarith
  · rcases le_or_gt (Real.pi / 4) θ with hge_pi4 | hlt_pi4
    · have hT : pseudoPeriod θ = 4 := pseudoPeriod_eq_of_bounds (n := 4) (by norm_num)
        (by
          have hlt : ((3 : ℕ) : ℝ) < Real.pi / θ :=
            (lt_div_iff₀ hθ.1).mpr (by norm_num; linarith [hlt_pi3])
          simpa using hlt)
        ((div_le_iff₀ hθ.1).mpr (by norm_num; linarith [hge_pi4]))
      have h1le : uOrb 1 ≤ Real.pi / 4 - θ := hnot 1 (by omega)
      have h2le : uOrb 2 ≤ Real.pi / 4 - θ := hnot 2 (by omega)
      have h3le : uOrb 3 ≤ Real.pi / 4 - θ := hnot 3 (by omega)
      have htan_ut0 : 0 ≤ Real.tan (-(Real.pi / 4) + θ) := by
        rw [← Real.tan_zero]
        exact Real.strictMonoOn_tan.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
          (by linarith [hge_pi4])
      have hu1_gt : -(Real.pi / 6) < uOrb 1 := by
        have hu1 : uOrb 1 = faceAngle θ (-(Real.pi / 4)) := rfl
        rw [hu1]
        refine lt_faceAngle_of_tan_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ?_
        rw [Real.tan_neg, Real.tan_pi_div_six, Real.tan_neg, Real.tan_pi_div_four]
        linarith [half_lt_one_div_sqrt_three]
      have htan_pi12_gt : (1 / 4 : ℝ) < Real.tan (Real.pi / 12) := by
        have h1 : (1 / 4 : ℝ) < Real.pi / 12 := by linarith [Real.pi_gt_three]
        have h2 : Real.pi / 12 < Real.tan (Real.pi / 12) :=
          Real.lt_tan (by positivity) (by linarith [Real.pi_pos])
        exact h1.trans h2
      have htan_ut1 : (1 / 4 : ℝ) < Real.tan (uOrb 1 + θ) := by
        have hlt : Real.tan (Real.pi / 12) < Real.tan (uOrb 1 + θ) :=
          Real.strictMonoOn_tan
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [h1le, Real.pi_pos]⟩ (by linarith)
        exact htan_pi12_gt.trans hlt
      have htan_u1 : -(1 / 2 : ℝ) ≤ Real.tan (uOrb 1) := by
        have hu1 : uOrb 1 = faceAngle θ (-(Real.pi / 4)) := rfl
        rw [hu1, tan_faceAngle, Real.tan_neg, Real.tan_pi_div_four]
        linarith
      have hu2_gt : -(Real.pi / 12) < uOrb 2 := by
        have hu2 : uOrb 2 = faceAngle θ (uOrb 1) := by
          change (faceAngle θ)^[2] (-(Real.pi / 4)) =
            faceAngle θ ((faceAngle θ)^[1] (-(Real.pi / 4)))
          rw [Function.iterate_succ_apply']
        rw [hu2]
        refine lt_faceAngle_of_tan_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ?_
        rw [Real.tan_neg]
        linarith
      have htan_ut2 : (1 / 2 : ℝ) < Real.tan (uOrb 2 + θ) := by
        have hlt : Real.tan (Real.pi / 6) < Real.tan (uOrb 2 + θ) :=
          Real.strictMonoOn_tan
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [h2le, Real.pi_pos]⟩ (by linarith)
        rw [Real.tan_pi_div_six] at hlt
        exact half_lt_one_div_sqrt_three.trans hlt
      have htan_u2 : -(1 / 8 : ℝ) < Real.tan (uOrb 2) := by
        have hu2 : uOrb 2 = faceAngle θ (uOrb 1) := by
          change (faceAngle θ)^[2] (-(Real.pi / 4)) =
            faceAngle θ ((faceAngle θ)^[1] (-(Real.pi / 4)))
          rw [Function.iterate_succ_apply']
        rw [hu2, tan_faceAngle]
        linarith
      have hu3_gt : 0 < uOrb 3 := by
        have hu3 : uOrb 3 = faceAngle θ (uOrb 2) := by
          change (faceAngle θ)^[3] (-(Real.pi / 4)) =
            faceAngle θ ((faceAngle θ)^[2] (-(Real.pi / 4)))
          rw [Function.iterate_succ_apply']
        rw [hu3]
        refine lt_faceAngle_of_tan_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ?_
        rw [Real.tan_zero]
        linarith
      linarith
    · have hT_pos : 0 < pseudoPeriod θ := pseudoPeriod_pos hθ.1
      have hinv : ∀ n : ℕ, n ≤ pseudoPeriod θ - 1 →
          -(Real.pi / 4) ≤ uOrb n ∧
            (n : ℝ) * (θ / 2) - errFn θ (uOrb n) ≤ uOrb n + Real.pi / 4 := by
        intro n hn
        induction n with
        | zero =>
          have herr0 : errFn θ (uOrb 0) = 0 := by
            dsimp only [errFn, uOrb]
            simp only [Function.iterate_zero_apply]
            rw [min_eq_left (by linarith [Real.pi_pos] : -(Real.pi / 4) ≤ 0)]
            ring
          rw [herr0]
          change -(Real.pi / 4) ≤ -(Real.pi / 4) ∧
            ((0 : ℕ) : ℝ) * (θ / 2) - 0 ≤ -(Real.pi / 4) + Real.pi / 4
          norm_num
        | succ k ih =>
          obtain ⟨hk_lo, hk_inv⟩ := ih (by omega)
          have hk_hi : uOrb k ≤ Real.pi / 4 - θ := hnot k (by omega)
          obtain ⟨hsucc_lo, hstep⟩ :=
            faceAngle_small_step ⟨hθ.1, hlt_pi4⟩ hk_lo hk_hi
          have hu_succ : uOrb (k + 1) = faceAngle θ (uOrb k) :=
            Function.iterate_succ_apply' _ _ _
          rw [← hu_succ] at hsucc_lo hstep
          refine ⟨hsucc_lo, ?_⟩
          push_cast
          linarith
      have hlast := (hinv (pseudoPeriod θ - 1) le_rfl).2
      have hpi_le : Real.pi ≤ (pseudoPeriod θ : ℝ) * θ := pi_le_pseudoPeriod_mul hθ.1
      have hmain : Real.pi / 2 - θ / 2 ≤ ((pseudoPeriod θ - 1 : ℕ) : ℝ) * (θ / 2) := by
        rw [Nat.cast_sub hT_pos, Nat.cast_one]
        linarith
      have herr_lt : errFn θ (uOrb (pseudoPeriod θ - 1)) < θ / 2 := by
        dsimp only [errFn]
        have hpi_sq : Real.pi ^ 2 < 10 := pi_sq_lt_ten
        have hbound :
            (8 / 11 : ℝ) * ((Real.pi / 4) ^ 2 - (min (uOrb (pseudoPeriod θ - 1)) 0) ^ 2) ≤
              (8 / 11 : ℝ) * (Real.pi / 4) ^ 2 := by
          nlinarith [sq_nonneg (min (uOrb (pseudoPeriod θ - 1)) 0)]
        have hlt : (8 / 11 : ℝ) * (Real.pi / 4) ^ 2 < 1 / 2 := by linarith
        nlinarith [hθ.1]
      have hlast_le := hnot (pseudoPeriod θ - 1) (Nat.sub_lt hT_pos Nat.one_pos)
      linarith

private lemma norm_iterate_pseudoPeriod_lt_one_of_lateral {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {y : Linf2} (hy : y ∈ lateralLinf2) :
    ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ] y‖ < 1 := by
  have hred : ∀ z ∈ lateralLinf2, z 1 < 1 →
      ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ] z‖ < 1 := by
    intro z hz hz1
    set u₀ : ℝ := Real.arctan (z 1)
    have hu₀_lo : -(Real.pi / 4) ≤ u₀ := by
      rw [← Real.arctan_one, ← Real.arctan_neg]
      exact Real.arctan_mono (abs_le.mp hz.2).1
    have hu₀_hi : u₀ < Real.pi / 4 := by
      rw [← Real.arctan_one]
      exact Real.arctan_strictMono hz1
    have hz_eq : z = mkLinf2 1 (Real.tan u₀) :=
      linf2_ext (by rw [mkLinf2_zero, hz.1]) (by rw [mkLinf2_one, Real.tan_arctan])
    let base : ℕ → ℝ := fun k ↦ (faceAngle θ)^[k] (-(Real.pi / 4))
    have hbase_succ : ∀ m : ℕ, base (m + 1) = faceAngle θ (base m) :=
      fun m ↦ Function.iterate_succ_apply' _ _ _
    have hstep_inv : ∀ n : ℕ,
        ‖(kmLinfStep θ (1 / 2))^[n] z‖ < 1 ∨
          (∃ v : ℝ, (kmLinfStep θ (1 / 2))^[n] z = mkLinf2 1 (Real.tan v) ∧
            -(Real.pi / 4) ≤ base n ∧ base n ≤ v ∧ v < Real.pi / 4) := by
      intro n
      induction n with
      | zero => exact Or.inr ⟨u₀, hz_eq, le_rfl, hu₀_lo, hu₀_hi⟩
      | succ m ih =>
        rcases ih with hlt | ⟨v, hv_eq, hbase_lo, hv_lo, hv_hi⟩
        · rw [Function.iterate_succ_apply']
          exact Or.inl ((norm_kmLinfStep_le θ ⟨by norm_num, by norm_num⟩ _).trans_lt hlt)
        · rw [Function.iterate_succ_apply', hv_eq]
          by_cases hcross : Real.pi / 4 - θ < v
          · exact Or.inl (norm_kmLinfStep_cross_lt_one hθ hcross hv_hi)
          · have hv_le : v ≤ Real.pi / 4 - θ := le_of_not_gt hcross
            have hbase_le : base m ≤ Real.pi / 4 - θ := hv_lo.trans hv_le
            have hbase_succ_lo : -(Real.pi / 4) ≤ base (m + 1) := by
              rw [hbase_succ m]
              exact (kmLinfStep_faceAngle hθ hbase_lo hbase_le).2.1
            obtain ⟨hkm_eq, _, hfa_hi⟩ :=
              kmLinfStep_faceAngle hθ (hbase_lo.trans hv_lo) hv_le
            refine Or.inr ⟨faceAngle θ v, hkm_eq, hbase_succ_lo, ?_, hfa_hi⟩
            rw [hbase_succ m]
            exact faceAngle_mono hθ hbase_lo hv_lo hv_le
    obtain ⟨k, hk_lt, hk_cross⟩ := exists_faceAngle_gt_cross hθ
    have hk_le : k + 1 ≤ pseudoPeriod θ := hk_lt
    have hlt_k1 : ‖(kmLinfStep θ (1 / 2))^[k + 1] z‖ < 1 := by
      rcases hstep_inv k with hlt | ⟨v, hv_eq, _, hv_lo, hv_hi⟩
      · rw [Function.iterate_succ_apply']
        exact (norm_kmLinfStep_le θ ⟨by norm_num, by norm_num⟩ _).trans_lt hlt
      · rw [Function.iterate_succ_apply', hv_eq]
        exact norm_kmLinfStep_cross_lt_one hθ (lt_of_lt_of_le hk_cross hv_lo) hv_hi
    have hant :
        ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ] z‖ ≤
          ‖(kmLinfStep θ (1 / 2))^[k + 1] z‖ := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk_le
      rw [hd, add_comm (k + 1) d, Function.iterate_add_apply]
      clear hk_lt hk_le hlt_k1 hstep_inv hd
      induction d with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact (norm_kmLinfStep_le θ ⟨by norm_num, by norm_num⟩ _).trans ih
    exact hant.trans_lt hlt_k1
  by_cases hy1 : y 1 < 1
  · exact hred y hy hy1
  · have hy1_eq : y 1 = 1 := le_antisymm (abs_le.mp hy.2).2 (not_lt.mp hy1)
    have hneg_lat : mkLinf2 1 (-1) ∈ lateralLinf2 :=
      mem_lateralLinf2_iff.mpr ⟨mkLinf2_zero 1 (-1), by rw [mkLinf2_one, abs_neg, abs_one]⟩
    have hy_rot : y = rotQuarterLinf (mkLinf2 1 (-1)) := by
      apply linf2_ext
      · rw [hy.1, rotQuarterLinf_apply, mkLinf2_zero, mkLinf2_one]
        ring
      · rw [hy1_eq, rotQuarterLinf_apply, mkLinf2_one, mkLinf2_zero]
    have hlt_neg : ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ] (mkLinf2 1 (-1))‖ < 1 :=
      hred (mkLinf2 1 (-1)) hneg_lat (by rw [mkLinf2_one]; norm_num)
    have hcomm :
        ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ] y‖ =
          ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ] (mkLinf2 1 (-1))‖ := by
      rw [hy_rot, ← Function.iterate_one (rotQuarterLinf : Linf2 → Linf2),
        iterate_kmLinfStep_rotQuarterLinf, Function.iterate_one, norm_rotQuarterLinf]
    rwa [hcomm]

/-- Strict sub-unit pseudo-period contraction factor $\beta_u(\theta) < 1$ for every acute angle
$\theta \in (0, \pi / 2)$. -/
theorem linfBetaU_lt_one {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    linfBetaU θ < 1 := by
  obtain ⟨y, hy_mem, hy_eq⟩ := exists_mem_lateralLinf2_norm_iterate_eq_linfBetaU θ
  rw [← hy_eq]
  exact norm_iterate_pseudoPeriod_lt_one_of_lateral hθ hy_mem

end AcuteContraction

/-! ### Finite-Sample Bounds for $\theta \in (0, \pi) \setminus \{\pi / 2\}$ -/

section FiniteSampleBounds

/-- Finite-sample $\ell_\infty$ convergence bound for acute angles $\theta \in (0, \pi / 2)$ at step
size $\alpha = 1 / 2$:
$\|x_k - 0\|_\infty \le \beta_u(\theta)^{\lfloor (k - 1) / T(\theta) \rfloor}
\mathrm{dist}(x_1, 0)$ for all $k \ge 1$. -/
theorem linf_finite_sample_bound_acute {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (x₁ : Linf2) {k : ℕ} (hk : 1 ≤ k) :
    ‖kmLinfSeq θ (1 / 2) x₁ k - 0‖ ≤
      linfBetaU θ ^ ((k - 1) / pseudoPeriod θ) * dist x₁ 0 := by
  have hβ_pos : 0 < linfBetaU θ := linfBetaU_pos hθ
  have hpow : ∀ q : ℕ, ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ * q] x₁‖ ≤
      linfBetaU θ ^ q * ‖x₁‖ := by
    intro q
    induction q with
    | zero => simp
    | succ j ih =>
      rw [show pseudoPeriod θ * (j + 1) = pseudoPeriod θ + pseudoPeriod θ * j by ring,
        Function.iterate_add_apply]
      calc ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ]
              ((kmLinfStep θ (1 / 2))^[pseudoPeriod θ * j] x₁)‖
          ≤ linfBetaU θ * ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ * j] x₁‖ :=
            norm_iterate_pseudoPeriod_le_linfBetaU θ _
        _ ≤ linfBetaU θ * (linfBetaU θ ^ j * ‖x₁‖) :=
            mul_le_mul_of_nonneg_left ih hβ_pos.le
        _ = linfBetaU θ ^ (j + 1) * ‖x₁‖ := by rw [pow_succ']; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hr : ∀ r : ℕ, ‖(kmLinfStep θ (1 / 2))^[r]
      ((kmLinfStep θ (1 / 2))^[pseudoPeriod θ * (m / pseudoPeriod θ)] x₁)‖ ≤
      ‖(kmLinfStep θ (1 / 2))^[pseudoPeriod θ * (m / pseudoPeriod θ)] x₁‖ := by
    intro r
    induction r with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (norm_kmLinfStep_le θ ⟨by norm_num, by norm_num⟩ _).trans ih
  have hdecomp : m = m % pseudoPeriod θ + pseudoPeriod θ * (m / pseudoPeriod θ) := by
    rw [add_comm, Nat.div_add_mod]
  rw [Nat.add_sub_cancel, sub_zero, kmLinfSeq_const_eq_iterate, Nat.add_sub_cancel, dist_zero_right]
  nth_rw 1 [hdecomp]
  rw [Function.iterate_add_apply]
  exact (hr (m % pseudoPeriod θ)).trans (hpow (m / pseudoPeriod θ))

/-- Finite-sample $\ell_\infty$ convergence bound for obtuse angles $\theta \in (\pi / 2, \pi)$ at
step size $\alpha = 1 / 2$:
$\|x_k - 0\|_\infty \le \left(\frac{1 + \tan(3\pi / 4 - \theta)}{2}\right)^{k - 1}
\mathrm{dist}(x_1, 0)$ for all $k \ge 1$. -/
theorem linf_finite_sample_bound_obtuse {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 2) Real.pi)
    (x₁ : Linf2) {k : ℕ} (hk : 1 ≤ k) :
    ‖kmLinfSeq θ (1 / 2) x₁ k - 0‖ ≤ linfObtuseFactor θ ^ (k - 1) * dist x₁ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  rw [sub_zero, Nat.add_sub_cancel, dist_zero_right]
  induction m with
  | zero => simp
  | succ j ih =>
    rw [show j + 1 + 1 = (j + 1) + 1 from rfl, pow_succ']
    calc ‖kmLinfSeq θ (1 / 2) x₁ ((j + 1) + 1)‖
        ≤ linfObtuseFactor θ * ‖kmLinfSeq θ (1 / 2) x₁ (j + 1)‖ :=
          norm_kmLinfSeq_succ_obtuse_le hθ x₁ (by omega)
      _ ≤ linfObtuseFactor θ * (linfObtuseFactor θ ^ j * ‖x₁‖) :=
          mul_le_mul_of_nonneg_left ih (linfObtuseFactor_pos hθ).le
      _ = (linfObtuseFactor θ * linfObtuseFactor θ ^ j) * ‖x₁‖ := by ring

/-- Unified finite-sample $\ell_\infty$ bound relative to the fixed point $x^*$ for every
non-exceptional angle $\theta \in (0, \pi) \setminus \{\pi / 2\}$ at step size $\alpha = 1 / 2$. -/
theorem linf_finite_sample_bound_not_mem_Theta {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hθ_ne : θ ≠ Real.pi / 2) (x₁ : Linf2) {xStar : Linf2}
    (hxStar : xStar ∈ Function.fixedPoints (rotLinf θ)) {k : ℕ} (hk : 1 ≤ k) :
    ‖kmLinfSeq θ (1 / 2) x₁ k - xStar‖ ≤
      (if θ < Real.pi / 2 then
          linfBetaU θ ^ ((k - 1) / pseudoPeriod θ)
        else
          ((1 + Real.tan (3 * Real.pi / 4 - θ)) / 2) ^ (k - 1)) * dist x₁ xStar := by
  have hθ_full : θ ∈ Set.Ioo 0 (2 * Real.pi) := ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  rw [fixedPoints_rotLinf_eq_zero hθ_full, Set.mem_singleton_iff] at hxStar
  subst hxStar
  split_ifs with hlt
  · exact linf_finite_sample_bound_acute ⟨hθ.1, hlt⟩ x₁ hk
  · have hgt : Real.pi / 2 < θ := lt_of_le_of_ne (not_lt.mp hlt) hθ_ne.symm
    simpa only [linfObtuseFactor_def] using
      linf_finite_sample_bound_obtuse ⟨hgt, hθ.2⟩ x₁ hk

/-- Finite-sample $\ell_\infty$ convergence bound for rational multiples of $\pi$,
$\theta = \frac{p}{q} \pi$ with integers $p, q$ satisfying $0 < (p : \mathbb{R}) / q < 1$ and
$(p : \mathbb{R}) / q \ne 1 / 2$, at step size $\alpha = 1 / 2$, matching the pseudo-period
$T = \lceil 1 / ((p : \mathbb{R}) / q) \rceil_+$ and asserting $\beta_u(\theta) < 1$ when
$\theta \in (0, \pi / 2)$. -/
theorem linf_finite_sample_bound_rat_mul_pi {p q : ℤ}
    (hpq_pos : 0 < (p : ℝ) / q) (hpq_lt : (p : ℝ) / q < 1) (hpq_ne : (p : ℝ) / q ≠ 1 / 2)
    (x₁ : Linf2) {xStar : Linf2}
    (hxStar : xStar ∈ Function.fixedPoints (rotLinf (((p : ℝ) / q) * Real.pi)))
    {k : ℕ} (hk : 1 ≤ k) :
    let θ : ℝ := ((p : ℝ) / q) * Real.pi
    let T : ℕ := Nat.ceil (1 / ((p : ℝ) / q))
    (θ < Real.pi / 2 → linfBetaU θ < 1) ∧
      ‖kmLinfSeq θ (1 / 2) x₁ k - xStar‖ ≤
        (if θ < Real.pi / 2 then
            linfBetaU θ ^ ((k - 1) / T)
          else
            ((1 + Real.tan (3 * Real.pi / 4 - θ)) / 2) ^ (k - 1)) * dist x₁ xStar := by
  intro θ T
  have hθ : θ ∈ Set.Ioo 0 Real.pi := by
    refine ⟨mul_pos hpq_pos Real.pi_pos, ?_⟩
    simpa [θ] using mul_lt_of_lt_one_left Real.pi_pos hpq_lt
  have hθ_ne : θ ≠ Real.pi / 2 := by
    intro h
    apply hpq_ne
    have hmul : ((p : ℝ) / q) * Real.pi = (1 / 2 : ℝ) * Real.pi := by
      dsimp [θ] at h
      rw [h]
      ring
    exact mul_right_cancel₀ Real.pi_pos.ne' hmul
  have hT : T = pseudoPeriod θ := (pseudoPeriod_rat_mul_pi).symm
  refine ⟨fun hlt ↦ linfBetaU_lt_one ⟨hθ.1, hlt⟩, ?_⟩
  rw [hT]
  exact linf_finite_sample_bound_not_mem_Theta hθ hθ_ne x₁ hxStar hk

/-- Joint intended-domain non-vacuity witness for the acute-angle $\ell_\infty$ rate theorem:
exhibiting $\theta = \pi / 3$, $x_1 = (1, 0)^\top \ne 0$, $x^* = 0 \in \mathrm{Fix}(R(\theta))$,
$0 < \beta_u(\theta) < 1$, and simultaneous satisfaction of the finite-sample rate inequality for
all $k \ge 1$. -/
theorem exists_nontrivial_linf_rates_witness :
    ∃ (θ : ℝ) (x₁ xStar : Linf2),
      θ ∈ Set.Ioo 0 (Real.pi / 2) ∧
      x₁ ≠ 0 ∧
      xStar ∈ Function.fixedPoints (rotLinf θ) ∧
      0 < linfBetaU θ ∧
      linfBetaU θ < 1 ∧
      ∀ k ≥ 1, ‖kmLinfSeq θ (1 / 2) x₁ k - xStar‖ ≤
        linfBetaU θ ^ ((k - 1) / pseudoPeriod θ) * dist x₁ xStar := by
  have hθ : Real.pi / 3 ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hθ' : Real.pi / 3 ∈ Set.Ioo 0 (2 * Real.pi) :=
    ⟨hθ.1, by linarith [Real.pi_pos]⟩
  have hx1_ne : mkLinf2 1 0 ≠ 0 := by
    intro h
    have h0 : mkLinf2 1 0 0 = (0 : Linf2) 0 := congr_arg (fun v ↦ v 0) h
    simp at h0
  refine ⟨Real.pi / 3, mkLinf2 1 0, 0, hθ, hx1_ne, ?_, linfBetaU_pos hθ, linfBetaU_lt_one hθ,
    fun k hk ↦ ?_⟩
  · rw [fixedPoints_rotLinf_eq_zero hθ', Set.mem_singleton_iff]
  · simpa only [sub_zero, dist_zero_right] using
      linf_finite_sample_bound_acute hθ (mkLinf2 1 0) hk

end FiniteSampleBounds

end

end Papers.arxiv_2309_04867
