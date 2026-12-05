module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import Papers.arxiv_2301_02015.LRNDBase

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2301_02015.RadialIntegrability

/-!
# Long-Range Negative Dependence: Slice Integrals and Rescaled Dirichlet Setup

Provides Fubini slice integrability bounds, generalized-invariant slice integral identities,
rescaled domain measure transport on $\Pi^2$, and uniform Dirichlet kernel bounds for the five
covariance regimes in Theorem 3 (`\label{thmGaussLRND}`) of Donatas Surgailis, *Scaling
transition for singular linear random fields on $\mathbb{Z}^2$: spectral approach*
(`arXiv:2301.02015`).

## Main declarations
- `integrable_slice_bound_left`, `integrable_slice_bound_right`: two-dimensional dominating bounds
  for Fubini-slice dominated convergence.
- `integral_L_div_rho_slice_u1`, `integral_L_div_rho_slice_u2`: scaling identities for one-variable
  slices of $L(\mathbf{u}) / \rho(\mathbf{u})$.
- `rescaleD1`, `rescaleD2`, `rescaleBox`, `rescaleG`, `aestronglyMeasurable_rescaleG`,
  `scaledCov_eq_integral_rescaleG`: rescaled covariance integral representation.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: Theorem 3 (`\label{thmGaussLRND}`),
  `\eqref{kappaLRND1}`.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate

section SliceIntegralsAndBounds

theorem integrable_slice_bound_left {v₁ v₂ mu : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hmu₀ : 0 < mu) (hmu₁ : mu < 1) (hup : 1 < anisoOrder v₁ v₂)
    (hcond : 1 < v₁ + mu * v₁ / v₂) :
    Integrable (fun u : ℝ × ℝ ↦
      (1 + u.2 ^ 2)⁻¹ * |u.2| ^ mu * (anisoRadial v₁ v₂ u) ^ (-(1 + mu / v₂))) volume := by
  let w : ℝ := 1 + mu / v₂
  let F : ℝ × ℝ → ℝ := fun u ↦ (1 + u.2 ^ 2)⁻¹ * |u.2| ^ mu * (anisoRadial v₁ v₂ u) ^ (-w)
  let h_slice : ℝ → ℝ := fun z ↦ (1 / (|z| ^ v₁ + 1) ^ (1 / v₂)) ^ mu / (|z| ^ v₁ + 1)
  have h_slice_int : Integrable h_slice volume :=
    integrable_inv_anisoRadial_slice_mu hv₁ hv₂ hmu₀ hmu₁ hcond
  have h_slice_eq : ∀ z : ℝ, h_slice z = (|z| ^ v₁ + 1) ^ (-w) := fun z ↦ by
    have hb : 0 < |z| ^ v₁ + 1 := by
      have := Real.rpow_nonneg (abs_nonneg z) v₁; linarith
    dsimp only [h_slice, w]
    rw [one_div, ← Real.rpow_neg hb.le, ← Real.rpow_mul hb.le, div_eq_mul_inv,
      ← Real.rpow_neg_one, ← Real.rpow_add hb]
    congr 1; ring
  have hF_meas : Measurable F := by
    have hrho_m : Measurable (anisoRadial v₁ v₂) :=
      ((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hv₁.le).add
        ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hv₂.le)
        |>.measurable
    exact ((measurable_const.add (measurable_snd.pow_const 2)).inv.mul
      ((continuous_abs.measurable.comp measurable_snd).pow_const mu)).mul
      (hrho_m.pow_const (-w))
  rw [Measure.volume_eq_prod, integrable_prod_iff' hF_meas.aestronglyMeasurable]
  have hslice_all : ∀ {u₂ : ℝ}, u₂ ≠ 0 →
      (fun u₁ : ℝ ↦ F (u₁, u₂)) = fun u₁ : ℝ ↦
        ((1 + u₂ ^ 2)⁻¹ * |u₂| ^ (-v₂)) * h_slice (|u₂| ^ (-v₂ / v₁) * u₁) := fun {u₂} hu2 ↦ by
    ext u₁
    have ha2 : 0 < |u₂| := abs_pos.mpr hu2
    have h1_eq : |u₂| ^ (-v₂) * |u₂| ^ v₂ = 1 := by
      rw [← Real.rpow_add ha2, neg_add_cancel, Real.rpow_zero]
    have h_abs : |(|u₂| ^ (-v₂ / v₁) * u₁)| ^ v₁ + 1 =
        |u₂| ^ (-v₂) * (|u₁| ^ v₁ + |u₂| ^ v₂) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ha2 _), Real.mul_rpow (by positivity)
        (abs_nonneg _), ← Real.rpow_mul ha2.le,
        show (-v₂ / v₁) * v₁ = -v₂ by field_simp [hv₁.ne'], ← h1_eq, ← mul_add]
    have hrho_pos : 0 < |u₁| ^ v₁ + |u₂| ^ v₂ := by positivity
    have hpow_mu' : |u₂| ^ (-v₂) * |u₂| ^ (v₂ + mu) = |u₂| ^ mu := by
      rw [← Real.rpow_add ha2]; congr 1; ring
    dsimp only [F]
    rw [h_slice_eq, h_abs, anisoRadial_def, Real.mul_rpow (by positivity) hrho_pos.le,
      ← Real.rpow_mul ha2.le, show -v₂ * -w = v₂ + mu by dsimp [w]; field_simp [hv₂.ne'],
      ← hpow_mu']
    ring
  have h_outer_exp1 : -1 < v₂ / v₁ - v₂ := by
    rw [anisoOrder_def, one_div, one_div] at hup
    have := mul_lt_mul_of_pos_left hup hv₂
    rw [mul_one, mul_add, mul_inv_cancel₀ hv₂.ne'] at this
    linarith [show v₂ * v₁⁻¹ = v₂ / v₁ by ring]
  have h_outer_exp2 : v₂ / v₁ - v₂ < 1 := by
    have h1 : v₂ / v₁ - v₂ < mu := by
      have := mul_lt_mul_of_pos_right hcond (div_pos hv₂ hv₁)
      have heq : (v₁ + mu * v₁ / v₂) * (v₂ / v₁) = v₂ + mu := by
        field_simp [hv₁.ne', hv₂.ne']
      linarith
    exact h1.trans hmu₁
  have h_outer_int := integrable_rpow_mul_one_add_sq_inv h_outer_exp1 h_outer_exp2
  refine ⟨?_, ?_⟩
  · filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u₂ hu2
    rw [hslice_all hu2]
    exact (h_slice_int.comp_mul_left' (Real.rpow_pos_of_pos (abs_pos.mpr hu2) _).ne').const_mul _
  · refine (h_outer_int.const_mul (∫ z : ℝ, h_slice z)).congr ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u₂ hu2
    have ha2 : 0 < |u₂| := abs_pos.mpr hu2
    have hcon : (fun u₁ : ℝ ↦ ‖F (u₁, u₂)‖) = fun u₁ : ℝ ↦
        ((1 + u₂ ^ 2)⁻¹ * |u₂| ^ (-v₂)) * h_slice (|u₂| ^ (-v₂ / v₁) * u₁) := by
      ext u₁
      have hnn : 0 ≤ F (u₁, u₂) := by
        dsimp only [F]
        exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _))
          (Real.rpow_nonneg (anisoRadial_nonneg v₁ v₂ _) _)
      rw [Real.norm_of_nonneg hnn]
      exact congrFun (hslice_all hu2) u₁
    have h_pow : |u₂| ^ (-v₂) * |u₂| ^ (v₂ / v₁) = |u₂| ^ (v₂ / v₁ - v₂) := by
      rw [← Real.rpow_add ha2, add_comm, sub_eq_add_neg]
    rw [hcon, integral_const_mul,
      Measure.integral_comp_mul_left h_slice (|u₂| ^ (-v₂ / v₁)), smul_eq_mul,
      ← Real.rpow_neg ha2.le, neg_div, neg_neg, abs_of_pos (Real.rpow_pos_of_pos ha2 _),
      ← h_pow]
    ring

theorem integrable_slice_bound_right {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 1 < v₂)
    (hup : 1 < anisoOrder v₁ v₂) :
    Integrable (fun u : ℝ × ℝ ↦ (1 + u.1 ^ 2)⁻¹ * (anisoRadial v₁ v₂ u)⁻¹) volume := by
  have hv₂_pos : 0 < v₂ := lt_trans zero_lt_one hv₂
  let h_slice : ℝ → ℝ := fun z ↦ (1 + |z| ^ v₂)⁻¹
  have h_slice_int : Integrable h_slice volume := integrable_inv_one_add_rpow_of_gt hv₂
  have hF_meas : Measurable (fun u : ℝ × ℝ ↦ (1 + u.1 ^ 2)⁻¹ * (anisoRadial v₁ v₂ u)⁻¹) := by
    have hrho_m : Measurable (anisoRadial v₁ v₂) :=
      ((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hv₁.le).add
        ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hv₂_pos.le)
        |>.measurable
    exact (measurable_const.add (measurable_fst.pow_const 2)).inv.mul hrho_m.inv
  rw [Measure.volume_eq_prod, integrable_prod_iff hF_meas.aestronglyMeasurable]
  have hslice_all : ∀ {u₁ : ℝ}, u₁ ≠ 0 →
      (fun u₂ : ℝ ↦ (1 + u₁ ^ 2)⁻¹ * (anisoRadial v₁ v₂ (u₁, u₂))⁻¹) = fun u₂ : ℝ ↦
        ((1 + u₁ ^ 2)⁻¹ * |u₁| ^ (-v₁)) * h_slice (|u₁| ^ (-v₁ / v₂) * u₂) := fun {u₁} hu1 ↦ by
    ext u₂
    have ha1 : 0 < |u₁| := abs_pos.mpr hu1
    have h1_eq : |u₁| ^ (-v₁) * |u₁| ^ v₁ = 1 := by
      rw [← Real.rpow_add ha1, neg_add_cancel, Real.rpow_zero]
    have h_abs : 1 + |(|u₁| ^ (-v₁ / v₂) * u₂)| ^ v₂ =
        |u₁| ^ (-v₁) * (|u₁| ^ v₁ + |u₂| ^ v₂) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ha1 _), Real.mul_rpow (by positivity)
        (abs_nonneg _), ← Real.rpow_mul ha1.le,
        show (-v₁ / v₂) * v₂ = -v₁ by field_simp [hv₂_pos.ne'], ← h1_eq, ← mul_add]
    dsimp only [h_slice]
    rw [h_abs, anisoRadial_def, mul_inv, ← Real.rpow_neg ha1.le, neg_neg,
      ← mul_assoc, mul_assoc _ (|u₁| ^ (-v₁)), ← Real.rpow_add ha1, neg_add_cancel,
      Real.rpow_zero, mul_one]
  have h_outer_exp1 : -1 < v₁ / v₂ - v₁ := by
    rw [anisoOrder_def, one_div, one_div] at hup
    have := mul_lt_mul_of_pos_left hup hv₁
    rw [mul_one, mul_add, mul_inv_cancel₀ hv₁.ne'] at this
    linarith [show v₁ * v₂⁻¹ = v₁ / v₂ by ring]
  have h_outer_exp2 : v₁ / v₂ - v₁ < 1 := by
    have : v₁ / v₂ < v₁ := div_lt_self hv₁ hv₂
    linarith
  have h_outer_int := integrable_rpow_mul_one_add_sq_inv h_outer_exp1 h_outer_exp2
  refine ⟨?_, ?_⟩
  · filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u₁ hu1
    rw [hslice_all hu1]
    exact (h_slice_int.comp_mul_left' (Real.rpow_pos_of_pos (abs_pos.mpr hu1) _).ne').const_mul _
  · refine (h_outer_int.const_mul (∫ z : ℝ, h_slice z)).congr ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u₁ hu1
    have ha1 : 0 < |u₁| := abs_pos.mpr hu1
    have hcon : (fun u₂ : ℝ ↦ ‖(1 + u₁ ^ 2)⁻¹ * (anisoRadial v₁ v₂ (u₁, u₂))⁻¹‖) = fun u₂ : ℝ ↦
        ((1 + u₁ ^ 2)⁻¹ * |u₁| ^ (-v₁)) * h_slice (|u₁| ^ (-v₁ / v₂) * u₂) := by
      ext u₂
      have hnn : 0 ≤ (1 + u₁ ^ 2)⁻¹ * (anisoRadial v₁ v₂ (u₁, u₂))⁻¹ :=
        mul_nonneg (by positivity) (inv_nonneg.mpr (anisoRadial_nonneg v₁ v₂ _))
      rw [Real.norm_of_nonneg hnn]
      exact congrFun (hslice_all hu1) u₂
    have h_pow : |u₁| ^ (-v₁) * |u₁| ^ (v₁ / v₂) = |u₁| ^ (v₁ / v₂ - v₁) := by
      rw [← Real.rpow_add ha1, add_comm, sub_eq_add_neg]
    rw [hcon, integral_const_mul,
      Measure.integral_comp_mul_left h_slice (|u₁| ^ (-v₁ / v₂)), smul_eq_mul,
      ← Real.rpow_neg ha1.le, neg_div, neg_neg, abs_of_pos (Real.rpow_pos_of_pos ha1 _),
      ← h_pow]
    ring

theorem integral_L_div_rho_slice_u1 {v₁ v₂ mu ell : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f) {u₂ : ℝ} (hu2 : u₂ ≠ 0) :
    ∫ u₁ : ℝ, L (u₁, u₂) / anisoRadial v₁ v₂ (u₁, u₂) =
      |u₂| ^ (v₂ / v₁ - v₂) * ∫ w : ℝ, L (w, 1) / (|w| ^ v₁ + 1) := by
  have ha2 : 0 < |u₂| := abs_pos.mpr hu2
  have hc_pos : 0 < |u₂| ^ (v₂ / v₁) := Real.rpow_pos_of_pos ha2 _
  have hcomp : (fun w : ℝ ↦ L (|u₂| ^ (v₂ / v₁) * w, u₂) /
        anisoRadial v₁ v₂ (|u₂| ^ (v₂ / v₁) * w, u₂)) =
      fun w : ℝ ↦ |u₂| ^ (-v₂) * (L (w, if 0 < u₂ then (1 : ℝ) else -1) / (|w| ^ v₁ + 1)) := by
    ext w
    have hL_eq : L (|u₂| ^ (v₂ / v₁) * w, u₂) = L (w, if 0 < u₂ then (1 : ℝ) else -1) := by
      have hsc := hF.inv_L (|u₂| ^ (-v₂)) (Real.rpow_pos_of_pos ha2 _)
        (|u₂| ^ (v₂ / v₁) * w, u₂) (fun h0 ↦ hu2 (congrArg Prod.snd h0))
      have h1 : (|u₂| ^ (-v₂)) ^ (1 / v₁) * (|u₂| ^ (v₂ / v₁) * w) = w := by
        rw [← Real.rpow_mul ha2.le, ← mul_assoc, ← Real.rpow_add ha2,
          show -v₂ * (1 / v₁) + v₂ / v₁ = 0 by ring, Real.rpow_zero, one_mul]
      have h2 : (|u₂| ^ (-v₂)) ^ (1 / v₂) * u₂ = if 0 < u₂ then (1 : ℝ) else -1 := by
        rw [← Real.rpow_mul ha2.le, neg_mul, one_div, mul_inv_cancel₀ hF.v₂_pos.ne',
          Real.rpow_neg_one]
        rcases lt_or_gt_of_ne hu2 with hn | hp
        · simp only [hn.not_gt, ↓reduceIte]; rw [abs_of_neg hn]; field_simp [hu2]
        · simp only [hp, ↓reduceIte]; rw [abs_of_pos hp]; field_simp [hu2]
      rw [← hsc, h1, h2]
    have hrho_eq : anisoRadial v₁ v₂ (|u₂| ^ (v₂ / v₁) * w, u₂) = |u₂| ^ v₂ * (|w| ^ v₁ + 1) := by
      rw [anisoRadial_def, abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg _),
        ← Real.rpow_mul ha2.le, show (v₂ / v₁) * v₁ = v₂ by field_simp [hF.v₁_pos.ne']]
      ring
    rw [hL_eq, hrho_eq, div_mul_eq_div_div, Real.rpow_neg ha2.le]
    ring
  have h_sub := Measure.integral_comp_mul_left
    (fun u₁ : ℝ ↦ L (u₁, u₂) / anisoRadial v₁ v₂ (u₁, u₂)) (|u₂| ^ (v₂ / v₁))
  rw [smul_eq_mul, abs_inv, abs_of_pos hc_pos, eq_comm, mul_comm,
    ← eq_div_iff (inv_ne_zero hc_pos.ne'), div_inv_eq_mul] at h_sub
  have h_pow : |u₂| ^ (-v₂) * |u₂| ^ (v₂ / v₁) = |u₂| ^ (v₂ / v₁ - v₂) := by
    rw [← Real.rpow_add ha2, add_comm, sub_eq_add_neg]
  rw [h_sub, hcomp, integral_const_mul, mul_right_comm, h_pow]
  congr 1
  rcases lt_or_gt_of_ne hu2 with hn | hp
  · simp only [hn.not_gt, ↓reduceIte]
    have hev : (fun w : ℝ ↦ L (w, -1) / (|w| ^ v₁ + 1)) =
        fun w : ℝ ↦ L (-1 * w, 1) / (|-1 * w| ^ v₁ + 1) := by
      ext w
      have := hF.even_L (w, -1)
      simp only [neg_neg] at this
      rw [← this, show -1 * w = -w by ring, abs_neg]
    rw [hev, Measure.integral_comp_mul_left (fun w : ℝ ↦ L (w, 1) / (|w| ^ v₁ + 1)) (-1 : ℝ)]
    simp
  · simp only [hp, ↓reduceIte]

theorem integral_L_div_rho_slice_u2 {v₁ v₂ mu ell : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f) {u₁ : ℝ} (hu1 : u₁ ≠ 0) :
    ∫ u₂ : ℝ, L (u₁, u₂) / anisoRadial v₁ v₂ (u₁, u₂) =
      |u₁| ^ (v₁ / v₂ - v₁) * ∫ w : ℝ, L (1, w) / (1 + |w| ^ v₂) := by
  have ha1 : 0 < |u₁| := abs_pos.mpr hu1
  have hc_pos : 0 < |u₁| ^ (v₁ / v₂) := Real.rpow_pos_of_pos ha1 _
  have hcomp : (fun w : ℝ ↦ L (u₁, |u₁| ^ (v₁ / v₂) * w) /
        anisoRadial v₁ v₂ (u₁, |u₁| ^ (v₁ / v₂) * w)) =
      fun w : ℝ ↦ |u₁| ^ (-v₁) * (L (if 0 < u₁ then (1 : ℝ) else -1, w) / (1 + |w| ^ v₂)) := by
    ext w
    have hL_eq : L (u₁, |u₁| ^ (v₁ / v₂) * w) = L (if 0 < u₁ then (1 : ℝ) else -1, w) := by
      have hsc := hF.inv_L (|u₁| ^ (-v₁)) (Real.rpow_pos_of_pos ha1 _)
        (u₁, |u₁| ^ (v₁ / v₂) * w) (fun h0 ↦ hu1 (congrArg Prod.fst h0))
      have h1 : (|u₁| ^ (-v₁)) ^ (1 / v₁) * u₁ = if 0 < u₁ then (1 : ℝ) else -1 := by
        rw [← Real.rpow_mul ha1.le, neg_mul, one_div, mul_inv_cancel₀ hF.v₁_pos.ne',
          Real.rpow_neg_one]
        rcases lt_or_gt_of_ne hu1 with hn | hp
        · simp only [hn.not_gt, ↓reduceIte]; rw [abs_of_neg hn]; field_simp [hu1]
        · simp only [hp, ↓reduceIte]; rw [abs_of_pos hp]; field_simp [hu1]
      have h2 : (|u₁| ^ (-v₁)) ^ (1 / v₂) * (|u₁| ^ (v₁ / v₂) * w) = w := by
        rw [← Real.rpow_mul ha1.le, ← mul_assoc, ← Real.rpow_add ha1,
          show -v₁ * (1 / v₂) + v₁ / v₂ = 0 by ring, Real.rpow_zero, one_mul]
      rw [← hsc, h1, h2]
    have hrho_eq : anisoRadial v₁ v₂ (u₁, |u₁| ^ (v₁ / v₂) * w) = |u₁| ^ v₁ * (1 + |w| ^ v₂) := by
      rw [anisoRadial_def, abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg _),
        ← Real.rpow_mul ha1.le, show (v₁ / v₂) * v₂ = v₁ by field_simp [hF.v₂_pos.ne']]
      ring
    rw [hL_eq, hrho_eq, div_mul_eq_div_div, Real.rpow_neg ha1.le]
    ring
  have h_sub := Measure.integral_comp_mul_left
    (fun u₂ : ℝ ↦ L (u₁, u₂) / anisoRadial v₁ v₂ (u₁, u₂)) (|u₁| ^ (v₁ / v₂))
  rw [smul_eq_mul, abs_inv, abs_of_pos hc_pos, eq_comm, mul_comm,
    ← eq_div_iff (inv_ne_zero hc_pos.ne'), div_inv_eq_mul] at h_sub
  have h_pow : |u₁| ^ (-v₁) * |u₁| ^ (v₁ / v₂) = |u₁| ^ (v₁ / v₂ - v₁) := by
    rw [← Real.rpow_add ha1, add_comm, sub_eq_add_neg]
  rw [h_sub, hcomp, integral_const_mul, mul_right_comm, h_pow]
  congr 1
  rcases lt_or_gt_of_ne hu1 with hn | hp
  · simp only [hn.not_gt, ↓reduceIte]
    have hev : (fun w : ℝ ↦ L (-1, w) / (1 + |w| ^ v₂)) =
        fun w : ℝ ↦ L (1, -1 * w) / (1 + |-1 * w| ^ v₂) := by
      ext w
      have := hF.even_L (-1, w)
      simp only [neg_neg] at this
      rw [← this, show -1 * w = -w by ring, abs_neg]
    rw [hev, Measure.integral_comp_mul_left (fun w : ℝ ↦ L (1, w) / (1 + |w| ^ v₂)) (-1 : ℝ)]
    simp
  · simp only [hp, ↓reduceIte]

end SliceIntegralsAndBounds

section RescaleSetup

theorem map_rescale_piBox {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    Measure.map (fun u : ℝ × ℝ ↦ (u.1 / s₁, u.2 / s₂))
      (volume.restrict (Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ
        Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi))) =
      ENNReal.ofReal (s₁ * s₂) • (volume.restrict piBox) := by
  let S : Set (ℝ × ℝ) :=
    Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi)
  let T : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun u ↦ (u.1 / s₁, u.2 / s₂)
      invFun := fun v ↦ (s₁ * v.1, s₂ * v.2)
      left_inv := fun u ↦ Prod.ext (div_mul_cancel₀ u.1 hs₁.ne' |>.symm ▸ by ring)
        (div_mul_cancel₀ u.2 hs₂.ne' |>.symm ▸ by ring)
      right_inv := fun v ↦ Prod.ext (mul_div_cancel_left₀ v.1 hs₁.ne')
        (mul_div_cancel_left₀ v.2 hs₂.ne')
      measurable_toFun := (measurable_fst.div_const s₁).prodMk (measurable_snd.div_const s₂)
      measurable_invFun := (measurable_const.mul measurable_fst).prodMk
        (measurable_const.mul measurable_snd) }
  have hT_map : Measure.map T (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (s₁ * s₂) • (volume : Measure (ℝ × ℝ)) := by
    have h1 : Measure.map (fun u₁ : ℝ ↦ u₁ / s₁) (volume : Measure ℝ) =
        ENNReal.ofReal s₁ • (volume : Measure ℝ) := by
      simpa [div_eq_inv_mul, smul_eq_mul, abs_of_pos hs₁] using
        Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hs₁.ne')
    have h2 : Measure.map (fun u₂ : ℝ ↦ u₂ / s₂) (volume : Measure ℝ) =
        ENNReal.ofReal s₂ • (volume : Measure ℝ) := by
      simpa [div_eq_inv_mul, smul_eq_mul, abs_of_pos hs₂] using
        Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hs₂.ne')
    have hm₁ : Measurable fun u₁ : ℝ ↦ u₁ / s₁ := measurable_id.div_const s₁
    have hm₂ : Measurable fun u₂ : ℝ ↦ u₂ / s₂ := measurable_id.div_const s₂
    have hmp : (Prod.map (fun u₁ : ℝ ↦ u₁ / s₁) (fun u₂ : ℝ ↦ u₂ / s₂) :
        ℝ × ℝ → ℝ × ℝ) = T := rfl
    rw [Measure.volume_eq_prod, ← hmp, ← Measure.map_prod_map volume volume hm₁ hm₂,
      h1, h2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul hs₁.le]
  have hT_pre : T ⁻¹' piBox = S := by
    ext u
    change (u.1 / s₁, u.2 / s₂) ∈ piBox ↔ u ∈ S
    simp only [S, piBox_def, Set.mem_prod, Set.mem_Icc, le_div_iff₀ hs₁, div_le_iff₀ hs₁,
      le_div_iff₀ hs₂, div_le_iff₀ hs₂]
    constructor <;> rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hpi_meas : MeasurableSet piBox := measurableSet_Icc.prod measurableSet_Icc
  change Measure.map T (volume.restrict S) = ENNReal.ofReal (s₁ * s₂) • (volume.restrict piBox)
  ext U hU
  rw [Measure.map_apply T.measurable hU, Measure.restrict_apply (T.measurable hU),
    ← hT_pre, ← Set.preimage_inter, ← Measure.map_apply T.measurable (hU.inter hpi_meas),
    hT_map, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.restrict_apply hU]

theorem quasiMeasurePreserving_rescale_piBox {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    QuasiMeasurePreserving (fun u : ℝ × ℝ ↦ (u.1 / s₁, u.2 / s₂))
      (volume.restrict (Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ
        Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi)))
      (volume.restrict piBox) := by
  refine ⟨((measurable_fst.div_const s₁).prodMk (measurable_snd.div_const s₂)).aemeasurable, ?_⟩
  change Measure.map (fun u : ℝ × ℝ ↦ (u.1 / s₁, u.2 / s₂))
      (volume.restrict (Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ
        Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi))) ≪ volume.restrict piBox
  rw [map_rescale_piBox hs₁ hs₂]
  exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _

theorem integrableOn_rescale_piBox {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g piBox volume) :
    IntegrableOn (fun u : ℝ × ℝ ↦ g (u.1 / s₁, u.2 / s₂))
      (Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ
        Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi)) volume := by
  have hm : Measurable (fun u : ℝ × ℝ ↦ (u.1 / s₁, u.2 / s₂)) :=
    (measurable_fst.div_const s₁).prodMk (measurable_snd.div_const s₂)
  have hg_smul : Integrable g (ENNReal.ofReal (s₁ * s₂) • volume.restrict piBox) :=
    hg.smul_measure ENNReal.ofReal_ne_top
  rw [← map_rescale_piBox hs₁ hs₂] at hg_smul
  exact (integrable_map_measure hg_smul.aestronglyMeasurable hm.aemeasurable).mp hg_smul

theorem dirichlet_pair_bound_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ C > 0, ∀ {beta lam u : ℝ}, 0 < beta →
      max (max 1 (2 / x)) (max 1 (2 / y)) ≤ lam ^ beta → |u| ≤ lam ^ beta * Real.pi →
      ‖((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta) *
        starRingEnd ℂ
          (((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta))‖ ≤
        C * (1 + u ^ 2)⁻¹ := by
  obtain ⟨Cx, _, hbx⟩ := norm_dirichlet_pair_le hx
  obtain ⟨Cy, _, hby⟩ := norm_dirichlet_pair_le hy
  refine ⟨(Cx + Cy) / 2, by positivity, fun {beta lam u} hb hlam hu ↦ ?_⟩
  have h1 := hbx hb (le_trans (le_max_left _ _) hlam) hu
  have h2 := hby hb (le_trans (le_max_right _ _) hlam) hu
  rw [norm_mul, RCLike.norm_conj]
  set A := ‖((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta)‖
  set B := ‖((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta)‖
  have ham : A * B ≤ (A ^ 2 + B ^ 2) / 2 := by nlinarith [sq_nonneg (A - B)]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at ham
  calc A * B ≤ (Cx / (1 + u ^ 2) + Cy / (1 + u ^ 2)) / 2 :=
        ham.trans (div_le_div_of_nonneg_right (add_le_add h1 h2) zero_le_two)
    _ = ((Cx + Cy) / 2) * (1 + u ^ 2)⁻¹ := by ring

/-- Rescaled Dirichlet kernel factor in the first coordinate at scale $\lambda^{\alpha_1}$. -/
noncomputable def rescaleD1 (x y : PosQuad) (alpha₁ lam u₁ : ℝ) : ℂ :=
  (lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u₁ / lam ^ alpha₁) *
    starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u₁ / lam ^ alpha₁))

theorem rescaleD1_def (x y : PosQuad) (alpha₁ lam u₁ : ℝ) :
    rescaleD1 x y alpha₁ lam u₁ =
      (lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u₁ / lam ^ alpha₁) *
        starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u₁ / lam ^ alpha₁)) := by
  unfold rescaleD1; rfl

/-- Rescaled Dirichlet kernel factor in the second coordinate at scale $\lambda^{\alpha_2}$. -/
noncomputable def rescaleD2 (x y : PosQuad) (gamma alpha₂ lam u₂ : ℝ) : ℂ :=
  ((lam ^ gamma : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u₂ / lam ^ alpha₂) *
    starRingEnd ℂ
      (((lam ^ gamma : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u₂ / lam ^ alpha₂))

theorem rescaleD2_def (x y : PosQuad) (gamma alpha₂ lam u₂ : ℝ) :
    rescaleD2 x y gamma alpha₂ lam u₂ =
      ((lam ^ gamma : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u₂ / lam ^ alpha₂) *
        starRingEnd ℂ
          (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u₂ / lam ^ alpha₂)) := by
  unfold rescaleD2; rfl

/-- Rescaled spectral integration rectangle $[-\lambda^{\alpha_1}\pi, \lambda^{\alpha_1}\pi]
\times [-\lambda^{\alpha_2}\pi, \lambda^{\alpha_2}\pi]$. -/
noncomputable def rescaleBox (alpha₁ alpha₂ lam : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (-lam ^ alpha₁ * Real.pi) (lam ^ alpha₁ * Real.pi) ×ˢ
    Set.Icc (-lam ^ alpha₂ * Real.pi) (lam ^ alpha₂ * Real.pi)

theorem rescaleBox_def (alpha₁ alpha₂ lam : ℝ) :
    rescaleBox alpha₁ alpha₂ lam =
      Set.Icc (-lam ^ alpha₁ * Real.pi) (lam ^ alpha₁ * Real.pi) ×ˢ
        Set.Icc (-lam ^ alpha₂ * Real.pi) (lam ^ alpha₂ * Real.pi) := by
  unfold rescaleBox; rfl

/-- Rescaled covariance integrand on `rescaleBox alpha₁ alpha₂ lam` with spectral weight
exponent `q`. -/
noncomputable def rescaleG (f : ℝ × ℝ → ℝ) (x y : PosQuad)
    (gamma alpha₁ alpha₂ q lam : ℝ) (u : ℝ × ℝ) : ℝ :=
  (rescaleBox alpha₁ alpha₂ lam).indicator
    (fun u ↦ (rescaleD1 x y alpha₁ lam u.1 * rescaleD2 x y gamma alpha₂ lam u.2).re *
      (lam ^ q * f (u.1 / lam ^ alpha₁, u.2 / lam ^ alpha₂))) u

theorem rescaleG_def (f : ℝ × ℝ → ℝ) (x y : PosQuad)
    (gamma alpha₁ alpha₂ q lam : ℝ) (u : ℝ × ℝ) :
    rescaleG f x y gamma alpha₁ alpha₂ q lam u =
      (rescaleBox alpha₁ alpha₂ lam).indicator
        (fun u ↦ (rescaleD1 x y alpha₁ lam u.1 * rescaleD2 x y gamma alpha₂ lam u.2).re *
          (lam ^ q * f (u.1 / lam ^ alpha₁, u.2 / lam ^ alpha₂))) u := by
  unfold rescaleG; rfl

theorem aestronglyMeasurable_rescaleG {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f piBox volume)
    (x y : PosQuad) (gamma alpha₁ alpha₂ q : ℝ) :
    ∀ᶠ lam in atTop, AEStronglyMeasurable (rescaleG f x y gamma alpha₁ alpha₂ q lam) volume := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hf_int := integrableOn_rescale_piBox (Real.rpow_pos_of_pos hlam alpha₁)
    (Real.rpow_pos_of_pos hlam alpha₂) hf
  have hind_meas : AEStronglyMeasurable
      ((rescaleBox alpha₁ alpha₂ lam).indicator (fun u : ℝ × ℝ ↦
        lam ^ q * f (u.1 / lam ^ alpha₁, u.2 / lam ^ alpha₂))) volume :=
    (IntegrableOn.integrable_indicator (hf_int.const_mul _)
      (measurableSet_Icc.prod measurableSet_Icc)).aestronglyMeasurable
  have hD1_meas : Measurable (rescaleD1 x y alpha₁ lam) := by
    let m1 : ℕ → ℝ → ℂ := fun n u₁ ↦ ∑ t ∈ Finset.Icc (1 : ℤ) n,
      Complex.exp (Complex.I * (t : ℂ) * ((u₁ / lam ^ alpha₁ : ℝ) : ℂ))
    have hm1 : ∀ n, Measurable (m1 n) := fun n ↦
      Finset.measurable_sum _ fun t _ ↦ (Complex.continuous_exp.comp (by fun_prop)).measurable
    have hD1_eq : rescaleD1 x y alpha₁ lam = fun u₁ ↦ (lam : ℂ)⁻¹ * m1 ⌊lam * x.1.1⌋.toNat u₁ *
        starRingEnd ℂ ((lam : ℂ)⁻¹ * m1 ⌊lam * y.1.1⌋.toNat u₁) := by
      ext u₁; simp only [rescaleD1, m1, dirichletSum_def]
    rw [hD1_eq]
    exact (measurable_const.mul (hm1 _)).mul
      (Complex.continuous_conj.measurable.comp (measurable_const.mul (hm1 _)))
  have hD2_meas : Measurable (rescaleD2 x y gamma alpha₂ lam) := by
    let m2 : ℕ → ℝ → ℂ := fun n u₂ ↦ ∑ t ∈ Finset.Icc (1 : ℤ) n,
      Complex.exp (Complex.I * (t : ℂ) * ((u₂ / lam ^ alpha₂ : ℝ) : ℂ))
    have hm2 : ∀ n, Measurable (m2 n) := fun n ↦
      Finset.measurable_sum _ fun t _ ↦ (Complex.continuous_exp.comp (by fun_prop)).measurable
    have hD2_eq : rescaleD2 x y gamma alpha₂ lam = fun u₂ ↦
        ((lam ^ gamma : ℝ) : ℂ)⁻¹ * m2 ⌊lam ^ gamma * x.1.2⌋.toNat u₂ *
          starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ * m2 ⌊lam ^ gamma * y.1.2⌋.toNat u₂) := by
      ext u₂; simp only [rescaleD2, m2, dirichletSum_def]
    rw [hD2_eq]
    exact (measurable_const.mul (hm2 _)).mul
      (Complex.continuous_conj.measurable.comp (measurable_const.mul (hm2 _)))
  have hprod_meas : Measurable (fun u : ℝ × ℝ ↦
      (rescaleD1 x y alpha₁ lam u.1 * rescaleD2 x y gamma alpha₂ lam u.2).re) :=
    Complex.continuous_re.measurable.comp
      ((hD1_meas.comp measurable_fst).mul (hD2_meas.comp measurable_snd))
  refine (hprod_meas.aestronglyMeasurable.mul hind_meas).congr (.of_forall fun u ↦ ?_)
  dsimp only [Pi.mul_apply, rescaleG]
  by_cases hu : u ∈ rescaleBox alpha₁ alpha₂ lam
  · simp only [Set.indicator_of_mem hu]
  · simp only [Set.indicator_of_notMem hu, mul_zero]

theorem scaledCov_eq_integral_rescaleG {f : ℝ × ℝ → ℝ} (d : ℝ → ℝ → ℝ)
    {gamma H alpha₁ alpha₂ q : ℝ} (hd : ∀ lam > 0, d lam gamma = lam ^ H)
    (hq : q = 2 + 2 * gamma - 2 * H - alpha₁ - alpha₂) (x y : PosQuad) :
    (fun lam ↦ scaledCov f d lam gamma x y) =ᶠ[atTop]
      fun lam ↦ ∫ u : ℝ × ℝ, rescaleG f x y gamma alpha₁ alpha₂ q lam u := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hs1 : 0 < lam ^ alpha₁ := Real.rpow_pos_of_pos hlam alpha₁
  have hs2 : 0 < lam ^ alpha₂ := Real.rpow_pos_of_pos hlam alpha₂
  have hresc := integral_piBox_rescale hs1 hs2 fun v : ℝ × ℝ ↦
    (dirichletSum ⌊lam * x.1.1⌋.toNat v.1 *
      starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat v.1) *
      dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat v.2 *
      starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat v.2) *
      (f v : ℂ)).re
  rw [scaledCov_def, hd lam hlam]
  have hfac : (lam ^ H) ^ (-2 : ℤ) * (lam ^ alpha₁ * lam ^ alpha₂)⁻¹ =
      lam ^ (-2 : ℝ) * lam ^ (-(2 * gamma)) * lam ^ q := by
    have h1 : (lam ^ H) ^ (-2 : ℤ) = lam ^ (-(2 * H)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul hlam.le]
      congr 1; push_cast; ring
    have h2 : (lam ^ alpha₁ * lam ^ alpha₂)⁻¹ = lam ^ (-alpha₁ - alpha₂) := by
      rw [← Real.rpow_add hlam, ← Real.rpow_neg hlam.le]
      congr 1; ring
    rw [h1, h2, ← Real.rpow_add hlam, ← Real.rpow_add hlam, ← Real.rpow_add hlam, hq]
    congr 1; ring
  have hint_eq : ∫ v in piBox,
        (dirichletSum ⌊lam * x.1.1⌋.toNat v.1 *
          starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat v.1) *
          dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat v.2 *
          starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat v.2) *
          (f v : ℂ)).re =
      (lam ^ alpha₁ * lam ^ alpha₂)⁻¹ * ∫ u in rescaleBox alpha₁ alpha₂ lam,
        (dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam ^ alpha₁) *
          starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam ^ alpha₁)) *
          dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ alpha₂) *
          starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ alpha₂)) *
          (f (u.1 / lam ^ alpha₁, u.2 / lam ^ alpha₂) : ℂ)).re :=
    (eq_inv_mul_iff_mul_eq₀ (mul_pos hs1 hs2).ne').mpr hresc
  rw [hint_eq, ← mul_assoc, hfac, ← integral_const_mul, rescaleBox_def,
    ← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only [rescaleG]
  by_cases huS : u ∈ rescaleBox alpha₁ alpha₂ lam
  · have huS' : u ∈ Set.Icc (-lam ^ alpha₁ * Real.pi) (lam ^ alpha₁ * Real.pi) ×ˢ
        Set.Icc (-lam ^ alpha₂ * Real.pi) (lam ^ alpha₂ * Real.pi) := huS
    rw [Set.indicator_of_mem huS', Set.indicator_of_mem huS]
    have hlamC1 : (((lam ^ (-2 : ℝ) : ℝ) : ℂ)) = (lam : ℂ)⁻¹ * (lam : ℂ)⁻¹ := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_cast, Real.rpow_intCast, zpow_neg, zpow_two,
        Complex.ofReal_inv, Complex.ofReal_mul, mul_inv]
    have hlamC2 : (((lam ^ (-(2 * gamma)) : ℝ) : ℂ)) =
        ((lam ^ gamma : ℝ) : ℂ)⁻¹ * ((lam ^ gamma : ℝ) : ℂ)⁻¹ := by
      rw [show -(2 * gamma) = gamma * (-2 : ℝ) by ring, Real.rpow_mul hlam.le,
        show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_cast, Real.rpow_intCast, zpow_neg, zpow_two,
        Complex.ofReal_inv, Complex.ofReal_mul, mul_inv]
    have hre_core : (lam ^ (-2 : ℝ) * lam ^ (-(2 * gamma))) *
        (dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam ^ alpha₁) *
          starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam ^ alpha₁)) *
          dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ alpha₂) *
          starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ alpha₂)) *
          (f (u.1 / lam ^ alpha₁, u.2 / lam ^ alpha₂) : ℂ)).re =
        (rescaleD1 x y alpha₁ lam u.1 * rescaleD2 x y gamma alpha₂ lam u.2).re *
          f (u.1 / lam ^ alpha₁, u.2 / lam ^ alpha₂) := by
      rw [← Complex.re_ofReal_mul]
      have hmulC : ((lam ^ (-2 : ℝ) * lam ^ (-(2 * gamma)) : ℝ) : ℂ) *
          (dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam ^ alpha₁) *
            starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam ^ alpha₁)) *
            dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ alpha₂) *
            starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ alpha₂)) *
            (f (u.1 / lam ^ alpha₁, u.2 / lam ^ alpha₂) : ℂ)) =
          rescaleD1 x y alpha₁ lam u.1 * rescaleD2 x y gamma alpha₂ lam u.2 *
            (f (u.1 / lam ^ alpha₁, u.2 / lam ^ alpha₂) : ℂ) := by
        rw [Complex.ofReal_mul, hlamC1, hlamC2]
        dsimp only [rescaleD1, rescaleD2]
        rw [map_mul, map_mul, map_inv₀, map_inv₀, Complex.conj_ofReal, Complex.conj_ofReal]
        ring
      rw [hmulC, mul_comm (rescaleD1 x y alpha₁ lam u.1 * rescaleD2 x y gamma alpha₂ lam u.2),
        Complex.re_ofReal_mul, mul_comm]
    calc lam ^ (-2 : ℝ) * lam ^ (-(2 * gamma)) * lam ^ q *
          (dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam ^ alpha₁) *
            starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam ^ alpha₁)) *
            dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ alpha₂) *
            starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ alpha₂)) *
            (f (u.1 / lam ^ alpha₁, u.2 / lam ^ alpha₂) : ℂ)).re
        = lam ^ q * ((lam ^ (-2 : ℝ) * lam ^ (-(2 * gamma))) *
            (dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam ^ alpha₁) *
              starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam ^ alpha₁)) *
              dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ alpha₂) *
              starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ alpha₂)) *
              (f (u.1 / lam ^ alpha₁, u.2 / lam ^ alpha₂) : ℂ)).re) := by ring
      _ = lam ^ q * ((rescaleD1 x y alpha₁ lam u.1 * rescaleD2 x y gamma alpha₂ lam u.2).re *
            f (u.1 / lam ^ alpha₁, u.2 / lam ^ alpha₂)) := by rw [hre_core]
      _ = (rescaleD1 x y alpha₁ lam u.1 * rescaleD2 x y gamma alpha₂ lam u.2).re *
            (lam ^ q * f (u.1 / lam ^ alpha₁, u.2 / lam ^ alpha₂)) := by ring
  · have huS' : u ∉ Set.Icc (-lam ^ alpha₁ * Real.pi) (lam ^ alpha₁ * Real.pi) ×ˢ
        Set.Icc (-lam ^ alpha₂ * Real.pi) (lam ^ alpha₂ * Real.pi) := huS
    rw [Set.indicator_of_notMem huS', Set.indicator_of_notMem huS]

theorem eventually_mem_rescaleBox {alpha₁ alpha₂ : ℝ} (h1 : 0 < alpha₁) (h2 : 0 < alpha₂)
    (u : ℝ × ℝ) : ∀ᶠ lam in atTop, u ∈ rescaleBox alpha₁ alpha₂ lam := by
  have ha := (tendsto_rpow_atTop h1).eventually (eventually_gt_atTop (|u.1| / Real.pi))
  have hb := (tendsto_rpow_atTop h2).eventually (eventually_gt_atTop (|u.2| / Real.pi))
  filter_upwards [ha, hb] with lam hla hlb
  have h1' : |u.1| ≤ lam ^ alpha₁ * Real.pi := by
    have := (div_lt_iff₀ Real.pi_pos).mp hla; linarith
  have h2' : |u.2| ≤ lam ^ alpha₂ * Real.pi := by
    have := (div_lt_iff₀ Real.pi_pos).mp hlb; linarith
  rw [rescaleBox_def]
  exact ⟨⟨by linarith [(abs_le.mp h1').1], by linarith [(abs_le.mp h1').2]⟩,
    ⟨by linarith [(abs_le.mp h2').1], by linarith [(abs_le.mp h2').2]⟩⟩

theorem fbsKernel1D_one (x y : ℝ) : fbsKernel1D 1 x y = x * y := by
  rw [fbsKernel1D_of_ne_zero one_ne_zero]
  simp only [mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  ring

end RescaleSetup

end Papers.arxiv_2301_02015
