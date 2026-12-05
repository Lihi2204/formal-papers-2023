module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Yannick
   Sire, "Nonlocal degenerate Isaacs operators: H&ouml;lder regularity", arXiv:2310.11111,
   https://arxiv.org/abs/2310.11111, DOI: https://doi.org/10.4310/mrl.260112002107. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11111.Defs
public import Papers.arxiv_2310_11111.InteriorSignIntegral

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Radial Concavity and Nonlocal Ishii–Lions Variable Doubling

This module proves the concave radial second-difference inequality and the
nonlocal Ishii–Lions variable-doubling contradiction argument (`\label{eq12}`–`\label{eq27}`,
parametric in the localization weight $L \ge 0$ so that both interior regularity with $L > 0$ and
global Dirichlet regularity with $L = 0$ share the same core engine) for viscosity solutions of
$\mathcal{I} u = f$ in $\Omega$ when $s \in (s_0, 1)$, under standard Lean axioms.

## Main declarations

* **Radial concavity bound**: `secondDiff_radial_sq_le_of_concaveOn`,
  `secondDiff_norm_rpow_le_orth`.
* **Nonlocal Ishii–Lions variable doubling**: `ishiiLionsThresholdM`, `ishiiLionsThresholdM_def`,
  `ishiiLionsThresholdM_pos`, `two_mul_div_rpow_le_ishiiLionsThresholdM`,
  `ishiiLions_large_cond_of_le`, `not_ishii_lions_doubling_max`.

## Source correspondence

Read against `main.tex`:

* `\label{lem0}`, `\label{2eq1}`: `secondDiff_radial_sq_le_of_concaveOn`,
  `secondDiff_norm_rpow_le_orth`.
* `\label{eq12}`–`\label{eq27}`: `ishiiLionsThresholdM`, `not_ishii_lions_doubling_max`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2310_11111

open scoped NNReal InnerProductSpace RealInnerProductSpace

/-! ### 1. Concave radial second-difference inequality -/

/-- For a concave function `g : ℝ → ℝ` on `[0, ∞)` and any fixed center `y`, the centered second
difference of `z ↦ g (‖z - y‖ ^ 2)` at `x` along `τ • ξ` (`τ ≥ 0`, `‖ξ‖ = 1`) is maximized when
the unit direction is orthogonal to `x - y`. -/
theorem secondDiff_radial_sq_le_of_concaveOn {N : ℕ} {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Set.Ici 0) g) (y x : EuclideanSpace ℝ (Fin N))
    {ξ ξ_perp : EuclideanSpace ℝ (Fin N)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (hξ_perp : ξ_perp ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (horth : ⟪x - y, ξ_perp⟫_ℝ = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    secondDiff (fun z ↦ g (‖z - y‖ ^ 2)) x (τ • ξ) ≤
      secondDiff (fun z ↦ g (‖z - y‖ ^ 2)) x (τ • ξ_perp) := by
  have hξ_norm : ‖ξ‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hξ
  have hξp_norm : ‖ξ_perp‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hξ_perp
  set v : EuclideanSpace ℝ (Fin N) := x - y
  set a : ℝ := ‖v‖ ^ 2 + τ ^ 2
  set b : ℝ := 2 * τ * |⟪v, ξ⟫_ℝ|
  have hb_nonneg : 0 ≤ b := by positivity
  have hcs : |⟪v, ξ⟫_ℝ| ≤ ‖v‖ := by
    have h := abs_real_inner_le_norm v ξ
    rwa [hξ_norm, mul_one] at h
  have hab_nonneg : 0 ≤ a - b := by
    have hmul : b ≤ 2 * τ * ‖v‖ := mul_le_mul_of_nonneg_left hcs (by positivity)
    have hsq : 0 ≤ (‖v‖ - τ) ^ 2 := sq_nonneg (‖v‖ - τ)
    dsimp only [a, b] at hmul ⊢
    nlinarith
  have hconc := hg.2 (Set.mem_Ici.mpr (by linarith : 0 ≤ a + b)) (Set.mem_Ici.mpr hab_nonneg)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  rw [show (1 / 2 : ℝ) * (a + b) + (1 / 2 : ℝ) * (a - b) = a by ring] at hconc
  have hnorm_add : ∀ w : EuclideanSpace ℝ (Fin N), ‖w‖ = 1 →
      ‖x + τ • w - y‖ ^ 2 = ‖v‖ ^ 2 + τ ^ 2 + 2 * τ * ⟪v, w⟫_ℝ := fun w hw ↦ by
    rw [show x + τ • w - y = v + τ • w by dsimp only [v]; abel, norm_add_sq_real,
      inner_smul_right, norm_smul, Real.norm_of_nonneg hτ, hw, mul_one]
    ring
  have hnorm_sub : ∀ w : EuclideanSpace ℝ (Fin N), ‖w‖ = 1 →
      ‖x - τ • w - y‖ ^ 2 = ‖v‖ ^ 2 + τ ^ 2 - 2 * τ * ⟪v, w⟫_ℝ := fun w hw ↦ by
    rw [show x - τ • w - y = v - τ • w by dsimp only [v]; abel, norm_sub_sq_real,
      inner_smul_right, norm_smul, Real.norm_of_nonneg hτ, hw, mul_one]
    ring
  have hξ_sum : g (‖x + τ • ξ - y‖ ^ 2) + g (‖x - τ • ξ - y‖ ^ 2) = g (a + b) + g (a - b) := by
    rw [hnorm_add ξ hξ_norm, hnorm_sub ξ hξ_norm]
    rcases le_total 0 ⟪v, ξ⟫_ℝ with hpos | hneg
    · have hb_eq : b = 2 * τ * ⟪v, ξ⟫_ℝ := by dsimp only [b]; rw [abs_of_nonneg hpos]
      rw [← hb_eq]
    · have hb_eq : b = -(2 * τ * ⟪v, ξ⟫_ℝ) := by dsimp only [b]; rw [abs_of_nonpos hneg]; ring
      rw [show ‖v‖ ^ 2 + τ ^ 2 + 2 * τ * ⟪v, ξ⟫_ℝ = a - b by dsimp only [a]; linarith,
        show ‖v‖ ^ 2 + τ ^ 2 - 2 * τ * ⟪v, ξ⟫_ℝ = a + b by dsimp only [a]; linarith, add_comm]
  have hξp_sum : g (‖x + τ • ξ_perp - y‖ ^ 2) + g (‖x - τ • ξ_perp - y‖ ^ 2) = 2 * g a := by
    rw [hnorm_add ξ_perp hξp_norm, hnorm_sub ξ_perp hξp_norm, horth]
    rw [show ‖v‖ ^ 2 + τ ^ 2 + 2 * τ * 0 = a by dsimp only [a]; ring,
      show ‖v‖ ^ 2 + τ ^ 2 - 2 * τ * 0 = a by dsimp only [a]; ring]
    ring
  rw [secondDiff_apply, secondDiff_apply]
  linarith

/-- Power specialization of `secondDiff_radial_sq_le_of_concaveOn`: for `α ∈ [0, 2]`, the second
difference of `z ↦ ‖z - y‖ ^ α` at `x` along `τ • ξ` (`τ ≥ 0`, `‖ξ‖ = 1`) is bounded above by the
second difference along any unit vector `ξ_perp` orthogonal to `x - y`. -/
theorem secondDiff_norm_rpow_le_orth {N : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₂ : α ≤ 2)
    (y x : EuclideanSpace ℝ (Fin N)) {ξ ξ_perp : EuclideanSpace ℝ (Fin N)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (hξ_perp : ξ_perp ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (horth : ⟪x - y, ξ_perp⟫_ℝ = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    secondDiff (fun z ↦ ‖z - y‖ ^ α) x (τ • ξ) ≤
      secondDiff (fun z ↦ ‖z - y‖ ^ α) x (τ • ξ_perp) := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z - y‖ ^ α) =
      fun z ↦ (‖z - y‖ ^ 2) ^ (α / 2) := funext fun z ↦ by
    rw [← Real.rpow_natCast ‖z - y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  rw [hfun]
  exact secondDiff_radial_sq_le_of_concaveOn
    (Real.concaveOn_rpow (by linarith) (by linarith)) y x hξ hξ_perp horth hτ

/-! ### 2. Nonlocal Ishii–Lions variable-doubling contradiction -/

section IshiiLionsHelpers

private lemma contDiffOn_norm_sub_rpow {N : ℕ} (y₀ : EuclideanSpace ℝ (Fin N)) (α : ℝ) :
    ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - y₀‖ ^ α) {y₀}ᶜ := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - y₀‖ ^ α) =
      fun x ↦ (‖x - y₀‖ ^ 2) ^ (α / 2) := funext fun x ↦ by
    rw [← Real.rpow_natCast ‖x - y₀‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  rw [hfun]
  intro x (hx : x ≠ y₀)
  have hpos : 0 < ‖x - y₀‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hx)
  have hsq : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z - y₀‖ ^ 2) x :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
  exact ((Real.contDiffAt_rpow_const_of_ne hpos.ne').comp x hsq).contDiffWithinAt

private lemma contDiff_norm_sub_sq {N : ℕ} (z₀ : EuclideanSpace ℝ (Fin N)) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - z₀‖ ^ 2) :=
  (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)

private lemma secondDiff_norm_sub_sq {N : ℕ} (z₀ x w : EuclideanSpace ℝ (Fin N)) :
    secondDiff (fun z ↦ ‖z - z₀‖ ^ 2) x w = 2 * ‖w‖ ^ 2 := by
  have h1 : ‖x + w - z₀‖ ^ 2 = ‖(x - z₀) + w‖ ^ 2 := by congr 2; abel
  have h2 : ‖x - w - z₀‖ ^ 2 = ‖(x - z₀) - w‖ ^ 2 := by congr 2; abel
  rw [secondDiff_apply, h1, h2, norm_add_sq_real (x - z₀) w, norm_sub_sq_real (x - z₀) w]
  ring

private lemma secondDiff_norm_sub_rpow_orth {N : ℕ} {α : ℝ}
    {x y ξ_perp : EuclideanSpace ℝ (Fin N)} (hξp : ‖ξ_perp‖ = 1)
    (horth : ⟪x - y, ξ_perp⟫_ℝ = 0) (hne : x ≠ y) {τ : ℝ} (hτ : 0 ≤ τ) :
    secondDiff (fun z ↦ ‖z - y‖ ^ α) x (τ • ξ_perp) =
      2 * ‖x - y‖ ^ α * ((1 + (τ / ‖x - y‖) ^ 2) ^ (α / 2) - 1) := by
  set d := ‖x - y‖
  have hd : 0 < d := norm_sub_pos_iff.mpr hne
  have hsq_pos : ‖x + τ • ξ_perp - y‖ ^ 2 = d ^ 2 * (1 + (τ / d) ^ 2) := by
    rw [show x + τ • ξ_perp - y = (x - y) + τ • ξ_perp by abel, norm_add_sq_real,
      inner_smul_right, horth, mul_zero, mul_zero, add_zero, norm_smul, hξp, mul_one,
      Real.norm_of_nonneg hτ, show ‖x - y‖ = d from rfl]
    field_simp [hd.ne']
  have hsq_neg : ‖x - τ • ξ_perp - y‖ ^ 2 = d ^ 2 * (1 + (τ / d) ^ 2) := by
    rw [show x - τ • ξ_perp - y = (x - y) - τ • ξ_perp by abel, norm_sub_sq_real,
      inner_smul_right, horth, mul_zero, mul_zero, sub_zero, norm_smul, hξp, mul_one,
      Real.norm_of_nonneg hτ, show ‖x - y‖ = d from rfl]
    field_simp [hd.ne']
  have hrw : ∀ z : EuclideanSpace ℝ (Fin N), ‖z - y‖ ^ α = (‖z - y‖ ^ 2) ^ (α / 2) := fun z ↦ by
    rw [← Real.rpow_natCast ‖z - y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  simp only [secondDiff_apply, hrw]
  rw [hsq_pos, hsq_neg, Real.mul_rpow (sq_nonneg d) (by positivity),
    ← Real.rpow_natCast d 2, ← Real.rpow_mul hd.le,
    show ((2 : ℕ) : ℝ) * (α / 2) = α by push_cast; ring]
  ring

private lemma closedBall_half_dist_subset_compl {N : ℕ} {x_bar y_bar : EuclideanSpace ℝ (Fin N)}
    (hne : x_bar ≠ y_bar) :
    Metric.closedBall x_bar (‖x_bar - y_bar‖ / 2) ⊆
      ({y_bar}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := by
  intro z hz (hzy : z = y_bar)
  rw [hzy, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hz
  linarith [norm_sub_pos_iff.mpr hne]

private lemma secondDiff_patchTest_eq_of_gt {N : ℕ} {x₀ ξ : EuclideanSpace ℝ (Fin N)}
    {r τ : ℝ} {φ u : EuclideanSpace ℝ (Fin N) → ℝ} (hr : 0 < r)
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (hφ_self : φ x₀ = u x₀)
    (hτ : r < τ) :
    secondDiff (patchTest x₀ r φ u) x₀ (τ • ξ) = secondDiff u x₀ (τ • ξ) := by
  have hξn : ‖ξ‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hξ
  have hp : x₀ + τ • ξ ∉ Metric.closedBall x₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hr.trans hτ).le, hξn, mul_one]
    exact not_le.mpr hτ
  have hm : x₀ - τ • ξ ∉ Metric.closedBall x₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (hr.trans hτ).le, hξn, mul_one]
    exact not_le.mpr hτ
  simp only [secondDiff_apply, patchTest_of_notMem_closedBall hp,
    patchTest_of_notMem_closedBall hm, patchTest_self hr.le, hφ_self]

private lemma integrableOn_comp_div_Ioo {d c s : ℝ} {g : ℝ → ℝ} (hd : 0 < d) (hc : 0 < c)
    (hg : IntegrableOn (fun t : ℝ ↦ g t / t ^ (1 + 2 * s)) (Set.Ioo 0 c)) :
    IntegrableOn (fun τ : ℝ ↦ g (τ / d) / τ ^ (1 + 2 * s)) (Set.Ioo 0 (c * d)) ∧
      ∫ τ in Set.Ioo 0 (c * d), g (τ / d) / τ ^ (1 + 2 * s) =
        d ^ (-2 * s) * ∫ t in Set.Ioo 0 c, g t / t ^ (1 + 2 * s) := by
  have hrew : EqOn (fun τ : ℝ ↦ g (τ / d) / τ ^ (1 + 2 * s))
      (fun τ : ℝ ↦ d ^ (-1 - 2 * s) * (g (τ / d) / (τ / d) ^ (1 + 2 * s)))
      (Set.Ioo 0 (c * d)) := fun τ hτ ↦ by
    dsimp only
    have hτd : 0 < τ / d := div_pos hτ.1 hd
    rw [div_eq_mul_inv (g (τ / d)), div_eq_mul_inv (g (τ / d)),
      ← Real.rpow_neg hτ.1.le, ← Real.rpow_neg hτd.le,
      show τ / d = τ * d⁻¹ by rw [div_eq_mul_inv],
      Real.mul_rpow hτ.1.le (inv_nonneg.mpr hd.le),
      Real.inv_rpow hd.le, ← Real.rpow_neg hd.le, neg_neg]
    have hd_pow : d ^ (1 + 2 * s) * d ^ (-1 - 2 * s) = 1 := by
      rw [← Real.rpow_add hd, show (1 + 2 * s) + (-1 - 2 * s) = 0 by ring, Real.rpow_zero]
    calc g (τ / d) * τ ^ (-(1 + 2 * s))
        = g (τ / d) * τ ^ (-(1 + 2 * s)) * (d ^ (1 + 2 * s) * d ^ (-1 - 2 * s)) := by
          rw [hd_pow, mul_one]
      _ = d ^ (-1 - 2 * s) * (g (τ / d) * (τ ^ (-(1 + 2 * s)) * d ^ (1 + 2 * s))) := by ring
  have hii : IntervalIntegrable (fun t : ℝ ↦ g t / t ^ (1 + 2 * s)) volume 0 c :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le).mpr hg
  have hii_comp : IntervalIntegrable
      (fun τ : ℝ ↦ g (τ / d) / (τ / d) ^ (1 + 2 * s)) volume 0 (c * d) := by
    have h := hii.comp_mul_right (c := d⁻¹)
    rw [zero_div, div_inv_eq_mul] at h
    simpa only [← div_eq_mul_inv] using h
  have hint_raw : IntegrableOn
      (fun τ : ℝ ↦ d ^ (-1 - 2 * s) * (g (τ / d) / (τ / d) ^ (1 + 2 * s)))
      (Set.Ioo 0 (c * d)) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (mul_pos hc hd).le).mp hii_comp).const_mul _
  refine ⟨hint_raw.congr_fun (fun τ hτ ↦ (hrew hτ).symm) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hrew, MeasureTheory.integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (mul_pos hc hd).le]
  have hval := intervalIntegral.integral_comp_div (fun t : ℝ ↦ g t / t ^ (1 + 2 * s)) hd.ne'
    (a := 0) (b := c * d)
  rw [zero_div, mul_div_cancel_right₀ c hd.ne', smul_eq_mul,
    intervalIntegral.integral_of_le hc.le, integral_Ioc_eq_integral_Ioo] at hval
  rw [hval, ← mul_assoc]
  congr 1
  calc d ^ (-1 - 2 * s) * d
      = d ^ (-1 - 2 * s) * d ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = d ^ (-2 * s) := by rw [← Real.rpow_add hd]; congr 1; ring

private lemma integral_Ioo_zero_sq_div_rpow {b s : ℝ} (hb : 0 < b) (hs₁ : s < 1) :
    IntegrableOn (fun τ : ℝ ↦ 2 * τ ^ 2 / τ ^ (1 + 2 * s)) (Set.Ioo 0 b) ∧
      ∫ τ in Set.Ioo 0 b, 2 * τ ^ 2 / τ ^ (1 + 2 * s) = b ^ (2 - 2 * s) / (1 - s) := by
  have hrew : EqOn (fun τ : ℝ ↦ 2 * τ ^ 2 / τ ^ (1 + 2 * s))
      (fun τ : ℝ ↦ 2 * τ ^ (1 - 2 * s)) (Set.Ioo 0 b) := fun τ hτ ↦ by
    dsimp only; rw [mul_div_assoc, ← Real.rpow_two τ, ← Real.rpow_sub hτ.1]; congr 2; ring
  have hii := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b)
    (by linarith : -1 < 1 - 2 * s)).const_mul 2
  have hint : IntegrableOn (fun τ : ℝ ↦ 2 * τ ^ (1 - 2 * s)) (Set.Ioo 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp hii
  refine ⟨hint.congr_fun (fun τ hτ ↦ (hrew hτ).symm) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hrew, MeasureTheory.integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le,
    integral_rpow (Or.inl (by linarith : -1 < 1 - 2 * s)),
    show 1 - 2 * s + 1 = 2 - 2 * s by ring,
    Real.zero_rpow (by linarith : (2 - 2 * s : ℝ) ≠ 0), sub_zero]
  field_simp [(by linarith : (1 - s : ℝ) ≠ 0), (by linarith : (2 - 2 * s : ℝ) ≠ 0)]

private lemma integral_Ioo_sq_div_rpow_of_lt {a b s : ℝ} (ha : 0 < a) (hab : a < b)
    (hs₁ : s < 1) :
    IntegrableOn (fun τ : ℝ ↦ 2 * τ ^ 2 / τ ^ (1 + 2 * s)) (Set.Ioo a b) ∧
      ∫ τ in Set.Ioo a b, 2 * τ ^ 2 / τ ^ (1 + 2 * s) =
        (b ^ (2 - 2 * s) - a ^ (2 - 2 * s)) / (1 - s) := by
  have hrew : EqOn (fun τ : ℝ ↦ 2 * τ ^ 2 / τ ^ (1 + 2 * s)) (fun τ : ℝ ↦ 2 * τ ^ (1 - 2 * s))
      (Set.Ioo a b) := fun τ hτ ↦ by
    dsimp only; rw [mul_div_assoc, ← Real.rpow_two τ, ← Real.rpow_sub (ha.trans hτ.1)]
    congr 2; ring
  have hii := (intervalIntegral.intervalIntegrable_rpow' (a := a) (b := b)
    (by linarith : -1 < 1 - 2 * s)).const_mul 2
  have hint : IntegrableOn (fun τ : ℝ ↦ 2 * τ ^ (1 - 2 * s)) (Set.Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hii
  refine ⟨hint.congr_fun (fun τ hτ ↦ (hrew hτ).symm) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hrew, MeasureTheory.integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    integral_rpow (Or.inl (by linarith : -1 < 1 - 2 * s)),
    show 1 - 2 * s + 1 = 2 - 2 * s by ring]
  field_simp [(by linarith : (1 - s : ℝ) ≠ 0), (by linarith : (2 - 2 * s : ℝ) ≠ 0)]

private lemma integrableOn_tail_secondDiff {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x ξ : EuclideanSpace ℝ (Fin N)} {U_norm δ s : ℝ} (hu_meas : Measurable u)
    (hU : ∀ z, |u z| ≤ U_norm) (hδ : 0 < δ) (hs₀ : 0 < s) :
    IntegrableOn (fun τ : ℝ ↦ secondDiff u x (τ • ξ) / τ ^ (1 + 2 * s)) (Set.Ioi δ) ∧
      |∫ τ in Set.Ioi δ, secondDiff u x (τ • ξ) / τ ^ (1 + 2 * s)| ≤
        (2 / s) * U_norm * δ ^ (-2 * s) := by
  have hdom : IntegrableOn (fun τ : ℝ ↦ 4 * U_norm * τ ^ (-(1 + 2 * s))) (Set.Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + 2 * s) < -1) hδ).const_mul (4 * U_norm)
  have hmeas : Measurable (fun τ : ℝ ↦ secondDiff u x (τ • ξ) / τ ^ (1 + 2 * s)) := by
    simp only [secondDiff_apply]
    have hm1 : Measurable (fun τ : ℝ ↦ u (x + τ • ξ)) := hu_meas.comp (by fun_prop)
    have hm2 : Measurable (fun τ : ℝ ↦ u (x - τ • ξ)) := hu_meas.comp (by fun_prop)
    exact ((hm1.add hm2).sub measurable_const).div (by fun_prop)
  have hpt : ∀ τ ∈ Set.Ioi δ,
      ‖secondDiff u x (τ • ξ) / τ ^ (1 + 2 * s)‖ ≤ 4 * U_norm * τ ^ (-(1 + 2 * s)) := by
    intro τ (hτ : δ < τ)
    have hτ₀ : 0 < τ := hδ.trans hτ
    have habs : |secondDiff u x (τ • ξ)| ≤ 4 * U_norm := by
      rw [secondDiff_apply]
      calc |u (x + τ • ξ) + u (x - τ • ξ) - 2 * u x|
          ≤ |u (x + τ • ξ) + u (x - τ • ξ)| + |2 * u x| := abs_sub _ _
        _ ≤ (|u (x + τ • ξ)| + |u (x - τ • ξ)|) + 2 * |u x| := by
            rw [abs_mul, abs_two]; gcongr; exact abs_add_le _ _
        _ ≤ (U_norm + U_norm) + 2 * U_norm := by
            linarith [hU (x + τ • ξ), hU (x - τ • ξ), hU x]
        _ = 4 * U_norm := by ring
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ₀ _)]
    calc |secondDiff u x (τ • ξ)| / τ ^ (1 + 2 * s)
        ≤ 4 * U_norm / τ ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_right habs (Real.rpow_pos_of_pos hτ₀ _).le
      _ = 4 * U_norm * τ ^ (-(1 + 2 * s)) := by rw [div_eq_mul_inv, ← Real.rpow_neg hτ₀.le]
  have hint : IntegrableOn (fun τ : ℝ ↦ secondDiff u x (τ • ξ) / τ ^ (1 + 2 * s)) (Set.Ioi δ) := by
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ using hpt τ hτ
  refine ⟨hint, ?_⟩
  have hval : ∫ τ in Set.Ioi δ, 4 * U_norm * τ ^ (-(1 + 2 * s)) =
      (2 / s) * U_norm * δ ^ (-2 * s) := by
    rw [MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith : -(1 + 2 * s) < -1) hδ,
      show -(1 + 2 * s) + 1 = -2 * s by ring]
    field_simp [hs₀.ne']; ring
  rw [← Real.norm_eq_abs, ← hval]
  refine norm_integral_le_of_norm_le hdom ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ using hpt τ hτ

private lemma exists_orth_unit_of_two_le {N : ℕ} (hN : 2 ≤ N)
    (v : EuclideanSpace ℝ (Fin N)) :
    ∃ ξ_perp ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪v, ξ_perp⟫_ℝ = 0 := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i₁ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₀₁_orth : ⟪e₀, e₁⟫_ℝ = 0 := by
    dsimp only [e₀, e₁]
    rw [EuclideanSpace.inner_single_right]
    simp [i₀, i₁]
  by_cases hv₀ : ⟪v, e₀⟫_ℝ = 0
  · exact ⟨e₀, by simpa only [mem_sphere_zero_iff_norm] using he₀_norm, hv₀⟩
  · set a₀ : ℝ := ⟪v, e₀⟫_ℝ
    set a₁ : ℝ := ⟪v, e₁⟫_ℝ
    set w : EuclideanSpace ℝ (Fin N) := a₁ • e₀ - a₀ • e₁
    have hvw : ⟪v, w⟫_ℝ = 0 := by
      simp only [w, inner_sub_right, inner_smul_right, a₀, a₁]; ring
    have hw_sq : ‖w‖ ^ 2 = a₁ ^ 2 + a₀ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, he₀_norm, he₁_norm, mul_one, mul_one,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, he₀₁_orth,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have hw_pos : 0 < ‖w‖ := by
      have hsq_pos : 0 < ‖w‖ ^ 2 := by rw [hw_sq]; positivity
      nlinarith [norm_nonneg w]
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
        inv_mul_cancel₀ hw_pos.ne']
    · rw [inner_smul_right, hvw, mul_zero]

private lemma sphere_fin_one_eq_or_neg {ξ ξ₀ : EuclideanSpace ℝ (Fin 1)}
    (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (hξ₀ : ξ₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    ξ = ξ₀ ∨ ξ = -ξ₀ := by
  have h1 : ‖ξ‖ ^ 2 = 1 := by
    have h : ‖ξ‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hξ
    rw [h, one_pow]
  have h2 : ‖ξ₀‖ ^ 2 = 1 := by
    have h : ‖ξ₀‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hξ₀
    rw [h, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h1 h2
  simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at h1 h2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h1.trans h2.symm) with heq | hneg
  · left; ext i; rw [Fin.eq_zero i]; exact heq
  · right; ext i; rw [Fin.eq_zero i]; exact hneg

private lemma directionalFracOp_neg_dir {N : ℕ} (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (w : EuclideanSpace ℝ (Fin N) → ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    directionalFracOp s (-ξ) w z = directionalFracOp s ξ w z := by
  rw [directionalFracOp_apply, directionalFracOp_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  simp only [secondDiff_apply, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

private lemma patchTest_le_of_le {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    {φ u : EuclideanSpace ℝ (Fin N) → ℝ} (hle : ∀ x, u x ≤ φ x) (x : EuclideanSpace ℝ (Fin N)) :
    patchTest x₀ r φ u x ≤ φ x := by
  by_cases hx : x ∈ Metric.closedBall x₀ r
  · rw [patchTest_of_mem_closedBall hx]
  · rw [patchTest_of_notMem_closedBall hx]; exact hle x

private lemma le_patchTest_of_le {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    {φ u : EuclideanSpace ℝ (Fin N) → ℝ} (hle : ∀ x, φ x ≤ u x) (x : EuclideanSpace ℝ (Fin N)) :
    φ x ≤ patchTest x₀ r φ u x := by
  by_cases hx : x ∈ Metric.closedBall x₀ r
  · rw [patchTest_of_mem_closedBall hx]
  · rw [patchTest_of_notMem_closedBall hx]; exact hle x

private noncomputable def ishiiPhi1 {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (α M L : ℝ) (z₀ x_bar y_bar x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  u x_bar + M * (‖x - y_bar‖ ^ α - ‖x_bar - y_bar‖ ^ α) +
    L * (‖x - z₀‖ ^ 2 - ‖x_bar - z₀‖ ^ 2)

private lemma ishiiPhi1_apply {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (α M L : ℝ) (z₀ x_bar y_bar x : EuclideanSpace ℝ (Fin N)) :
    ishiiPhi1 u α M L z₀ x_bar y_bar x =
      u x_bar + M * (‖x - y_bar‖ ^ α - ‖x_bar - y_bar‖ ^ α) +
        L * (‖x - z₀‖ ^ 2 - ‖x_bar - z₀‖ ^ 2) := rfl

private lemma ishiiPhi1_self {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (α M L : ℝ) (z₀ x_bar y_bar : EuclideanSpace ℝ (Fin N)) :
    ishiiPhi1 u α M L z₀ x_bar y_bar x_bar = u x_bar := by
  rw [ishiiPhi1_apply]; ring

private lemma contDiffOn_ishiiPhi1 {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (α M L : ℝ) (z₀ x_bar y_bar : EuclideanSpace ℝ (Fin N)) :
    ContDiffOn ℝ 2 (ishiiPhi1 u α M L z₀ x_bar y_bar) {y_bar}ᶜ :=
  (contDiffOn_const.add (contDiffOn_const.mul
    ((contDiffOn_norm_sub_rpow y_bar α).sub contDiffOn_const))).add
    (contDiffOn_const.mul ((contDiff_norm_sub_sq z₀).contDiffOn.sub contDiffOn_const))

private noncomputable def ishiiPhi2 {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (α M : ℝ) (x_bar y_bar y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  u y_bar + M * (‖x_bar - y_bar‖ ^ α - ‖x_bar - y‖ ^ α)

private lemma ishiiPhi2_apply {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (α M : ℝ) (x_bar y_bar y : EuclideanSpace ℝ (Fin N)) :
    ishiiPhi2 u α M x_bar y_bar y =
      u y_bar + M * (‖x_bar - y_bar‖ ^ α - ‖x_bar - y‖ ^ α) := rfl

private lemma ishiiPhi2_self {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (α M : ℝ) (x_bar y_bar : EuclideanSpace ℝ (Fin N)) :
    ishiiPhi2 u α M x_bar y_bar y_bar = u y_bar := by
  rw [ishiiPhi2_apply]; ring

private lemma contDiffOn_ishiiPhi2 {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (α M : ℝ) (x_bar y_bar : EuclideanSpace ℝ (Fin N)) :
    ContDiffOn ℝ 2 (ishiiPhi2 u α M x_bar y_bar) {x_bar}ᶜ := by
  have hfun : ishiiPhi2 u α M x_bar y_bar =
      fun y ↦ u y_bar + M * (‖x_bar - y_bar‖ ^ α - ‖y - x_bar‖ ^ α) :=
    funext fun y ↦ by rw [ishiiPhi2_apply, norm_sub_rev x_bar y]
  rw [hfun]
  exact contDiffOn_const.add
    (contDiffOn_const.mul (contDiffOn_const.sub (contDiffOn_norm_sub_rpow x_bar α)))

private lemma le_ishiiPhi1_of_max {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {α M L : ℝ} {z₀ x_bar y_bar : EuclideanSpace ℝ (Fin N)}
    (hmax : ∀ x y : EuclideanSpace ℝ (Fin N),
      u x - u y - M * ‖x - y‖ ^ α - L * ‖x - z₀‖ ^ 2 ≤
        u x_bar - u y_bar - M * ‖x_bar - y_bar‖ ^ α - L * ‖x_bar - z₀‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin N)) :
    u x ≤ ishiiPhi1 u α M L z₀ x_bar y_bar x := by
  have h := hmax x y_bar
  rw [ishiiPhi1_apply]; linarith

private lemma ishiiPhi2_le_of_max {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {α M L : ℝ} {z₀ x_bar y_bar : EuclideanSpace ℝ (Fin N)}
    (hmax : ∀ x y : EuclideanSpace ℝ (Fin N),
      u x - u y - M * ‖x - y‖ ^ α - L * ‖x - z₀‖ ^ 2 ≤
        u x_bar - u y_bar - M * ‖x_bar - y_bar‖ ^ α - L * ‖x_bar - z₀‖ ^ 2)
    (y : EuclideanSpace ℝ (Fin N)) :
    ishiiPhi2 u α M x_bar y_bar y ≤ u y := by
  have h := hmax x_bar y
  rw [ishiiPhi2_apply]; linarith

private lemma ishii_near_integral_ξbar {N : ℕ} {s c α M L : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hc : 0 < c) (hα : 0 < α)
    (u : EuclideanSpace ℝ (Fin N) → ℝ)
    {z₀ x_bar y_bar : EuclideanSpace ℝ (Fin N)} (hne : x_bar ≠ y_bar) :
    let d_xy := ‖x_bar - y_bar‖
    let ξ_bar := d_xy⁻¹ • (x_bar - y_bar)
    let φ₁ := ishiiPhi1 u α M L z₀ x_bar y_bar
    let φ₂ := ishiiPhi2 u α M x_bar y_bar
    let A_int := ∫ t in Set.Ioo 0 c, (|1 + t| ^ α + |1 - t| ^ α - 2) / t ^ (1 + 2 * s)
    IntegrableOn (fun τ : ℝ ↦ secondDiff φ₁ x_bar (τ • ξ_bar) / τ ^ (1 + 2 * s))
        (Set.Ioo 0 (c * d_xy)) ∧
      (∫ τ in Set.Ioo 0 (c * d_xy), secondDiff φ₁ x_bar (τ • ξ_bar) / τ ^ (1 + 2 * s) =
        M * d_xy ^ (α - 2 * s) * A_int + (L / (1 - s)) * (c * d_xy) ^ (2 - 2 * s)) ∧
      IntegrableOn (fun τ : ℝ ↦ secondDiff φ₂ y_bar (τ • ξ_bar) / τ ^ (1 + 2 * s))
        (Set.Ioo 0 (c * d_xy)) ∧
      (∫ τ in Set.Ioo 0 (c * d_xy), secondDiff φ₂ y_bar (τ • ξ_bar) / τ ^ (1 + 2 * s) =
        -(M * d_xy ^ (α - 2 * s) * A_int)) := by
  set d_xy : ℝ := ‖x_bar - y_bar‖
  have hd_pos : 0 < d_xy := norm_sub_pos_iff.mpr hne
  set ξ_bar : EuclideanSpace ℝ (Fin N) := d_xy⁻¹ • (x_bar - y_bar)
  have hξ_bar_norm : ‖ξ_bar‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
  set φ₁ := ishiiPhi1 u α M L z₀ x_bar y_bar
  set φ₂ := ishiiPhi2 u α M x_bar y_bar
  set A_int : ℝ := ∫ t in Set.Ioo 0 c, (|1 + t| ^ α + |1 - t| ^ α - 2) / t ^ (1 + 2 * s)
  have hsd_φ₁ : ∀ τ : ℝ, secondDiff φ₁ x_bar (τ • ξ_bar) =
      M * d_xy ^ α * (|1 + τ / d_xy| ^ α + |1 - τ / d_xy| ^ α - 2) + 2 * L * τ ^ 2 := by
    intro τ
    have h1 : x_bar + τ • ξ_bar - y_bar = (1 + τ / d_xy) • (x_bar - y_bar) := by
      rw [show x_bar + τ • ξ_bar - y_bar = (x_bar - y_bar) + τ • ξ_bar by abel,
        smul_smul, add_smul, one_smul, div_eq_mul_inv]
    have h2 : x_bar - τ • ξ_bar - y_bar = (1 - τ / d_xy) • (x_bar - y_bar) := by
      rw [show x_bar - τ • ξ_bar - y_bar = (x_bar - y_bar) - τ • ξ_bar by abel,
        smul_smul, sub_smul, one_smul, div_eq_mul_inv]
    have hn1 : ‖x_bar + τ • ξ_bar - y_bar‖ ^ α = d_xy ^ α * |1 + τ / d_xy| ^ α := by
      rw [h1, norm_smul, Real.norm_eq_abs, mul_comm, Real.mul_rpow hd_pos.le (abs_nonneg _)]
    have hn2 : ‖x_bar - τ • ξ_bar - y_bar‖ ^ α = d_xy ^ α * |1 - τ / d_xy| ^ α := by
      rw [h2, norm_smul, Real.norm_eq_abs, mul_comm, Real.mul_rpow hd_pos.le (abs_nonneg _)]
    calc secondDiff φ₁ x_bar (τ • ξ_bar)
        = M * (‖x_bar + τ • ξ_bar - y_bar‖ ^ α + ‖x_bar - τ • ξ_bar - y_bar‖ ^ α - 2 * d_xy ^ α) +
            L * secondDiff (fun x ↦ ‖x - z₀‖ ^ 2) x_bar (τ • ξ_bar) := by
          simp only [secondDiff_apply, φ₁, ishiiPhi1_apply, show ‖x_bar - y_bar‖ = d_xy from rfl]
          ring
      _ = M * d_xy ^ α * (|1 + τ / d_xy| ^ α + |1 - τ / d_xy| ^ α - 2) + 2 * L * τ ^ 2 := by
          rw [hn1, hn2, secondDiff_norm_sub_sq, norm_smul, hξ_bar_norm, mul_one,
            Real.norm_eq_abs, sq_abs]
          ring
  have hsd_φ₂ : ∀ τ : ℝ, secondDiff φ₂ y_bar (τ • ξ_bar) =
      -(M * d_xy ^ α * (|1 + τ / d_xy| ^ α + |1 - τ / d_xy| ^ α - 2)) := by
    intro τ
    have h1 : x_bar - (y_bar + τ • ξ_bar) = (1 - τ / d_xy) • (x_bar - y_bar) := by
      rw [show x_bar - (y_bar + τ • ξ_bar) = (x_bar - y_bar) - τ • ξ_bar by abel,
        smul_smul, sub_smul, one_smul, div_eq_mul_inv]
    have h2 : x_bar - (y_bar - τ • ξ_bar) = (1 + τ / d_xy) • (x_bar - y_bar) := by
      rw [show x_bar - (y_bar - τ • ξ_bar) = (x_bar - y_bar) + τ • ξ_bar by abel,
        smul_smul, add_smul, one_smul, div_eq_mul_inv]
    have hn1 : ‖x_bar - (y_bar + τ • ξ_bar)‖ ^ α = d_xy ^ α * |1 - τ / d_xy| ^ α := by
      rw [h1, norm_smul, Real.norm_eq_abs, mul_comm, Real.mul_rpow hd_pos.le (abs_nonneg _)]
    have hn2 : ‖x_bar - (y_bar - τ • ξ_bar)‖ ^ α = d_xy ^ α * |1 + τ / d_xy| ^ α := by
      rw [h2, norm_smul, Real.norm_eq_abs, mul_comm, Real.mul_rpow hd_pos.le (abs_nonneg _)]
    simp only [secondDiff_apply, φ₂, ishiiPhi2_apply]
    rw [hn1, hn2, show ‖x_bar - y_bar‖ = d_xy from rfl]; ring
  have hcd_pos : 0 < c * d_xy := mul_pos hc hd_pos
  obtain ⟨hA_scaled_int, hA_scaled_val⟩ := integrableOn_comp_div_Ioo hd_pos hc
    (integrableOn_interiorSignFunc_first hs₀ hs₁ hc hα)
  obtain ⟨hquad_cd_int, hquad_cd_val⟩ := integral_Ioo_zero_sq_div_rpow hcd_pos hs₁
  have hpow_dα : d_xy ^ α * d_xy ^ (-2 * s) = d_xy ^ (α - 2 * s) := by
    rw [← Real.rpow_add hd_pos]; congr 1; ring
  have hrew₁ : EqOn (fun τ : ℝ ↦ secondDiff φ₁ x_bar (τ • ξ_bar) / τ ^ (1 + 2 * s))
      (fun τ : ℝ ↦ M * d_xy ^ α * ((|1 + τ / d_xy| ^ α + |1 - τ / d_xy| ^ α - 2) /
        τ ^ (1 + 2 * s)) + L * (2 * τ ^ 2 / τ ^ (1 + 2 * s))) (Set.Ioo 0 (c * d_xy)) :=
    fun τ _ ↦ by dsimp only; rw [hsd_φ₁]; ring
  have hrew₂ : EqOn (fun τ : ℝ ↦ secondDiff φ₂ y_bar (τ • ξ_bar) / τ ^ (1 + 2 * s))
      (fun τ : ℝ ↦ -(M * d_xy ^ α) * ((|1 + τ / d_xy| ^ α + |1 - τ / d_xy| ^ α - 2) /
        τ ^ (1 + 2 * s))) (Set.Ioo 0 (c * d_xy)) :=
    fun τ _ ↦ by dsimp only; rw [hsd_φ₂]; ring
  have hφ₁_int : IntegrableOn
      (fun τ : ℝ ↦ secondDiff φ₁ x_bar (τ • ξ_bar) / τ ^ (1 + 2 * s))
      (Set.Ioo 0 (c * d_xy)) :=
    IntegrableOn.congr_fun
      ((hA_scaled_int.const_mul (M * d_xy ^ α)).add (hquad_cd_int.const_mul L))
      (fun τ hτ ↦ (hrew₁ hτ).symm) measurableSet_Ioo
  have hφ₂_int : IntegrableOn
      (fun τ : ℝ ↦ secondDiff φ₂ y_bar (τ • ξ_bar) / τ ^ (1 + 2 * s))
      (Set.Ioo 0 (c * d_xy)) :=
    IntegrableOn.congr_fun (hA_scaled_int.const_mul (-(M * d_xy ^ α)))
      (fun τ hτ ↦ (hrew₂ hτ).symm) measurableSet_Ioo
  refine ⟨hφ₁_int, ?_, hφ₂_int, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioo hrew₁,
      integral_add (hA_scaled_int.const_mul _) (hquad_cd_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      hA_scaled_val, hquad_cd_val,
      show M * d_xy ^ α * (d_xy ^ (-2 * s) * A_int) =
        M * (d_xy ^ α * d_xy ^ (-2 * s)) * A_int by ring, hpow_dα]
    ring
  · rw [setIntegral_congr_fun measurableSet_Ioo hrew₂, MeasureTheory.integral_const_mul,
      hA_scaled_val, show -(M * d_xy ^ α) * (d_xy ^ (-2 * s) * A_int) =
        -(M * (d_xy ^ α * d_xy ^ (-2 * s)) * A_int) by ring, hpow_dα]

private lemma ishii_radial_diff_le {N : ℕ} {s α U_norm L M : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : 0 < α) (hL : 0 ≤ L)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_meas : Measurable u) (hU : ∀ x, |u x| ≤ U_norm)
    {z₀ x_bar y_bar : EuclideanSpace ℝ (Fin N)} (hne : x_bar ≠ y_bar)
    (hd_lt_one : ‖x_bar - y_bar‖ < 1)
    (hmax : ∀ x y : EuclideanSpace ℝ (Fin N),
      u x - u y - M * ‖x - y‖ ^ α - L * ‖x - z₀‖ ^ 2 ≤
        u x_bar - u y_bar - M * ‖x_bar - y_bar‖ ^ α - L * ‖x_bar - z₀‖ ^ 2)
    (hψ₁_int : IntegrableOn
      (fun τ : ℝ ↦
        secondDiff (patchTest x_bar (‖x_bar - y_bar‖ / 2)
          (ishiiPhi1 u α M L z₀ x_bar y_bar) u)
          x_bar (τ • (‖x_bar - y_bar‖⁻¹ • (x_bar - y_bar))) / τ ^ (1 + 2 * s))
      (Set.Ioi 0))
    (hψ₂_int : IntegrableOn
      (fun τ : ℝ ↦
        secondDiff (patchTest y_bar (‖x_bar - y_bar‖ / 2)
          (ishiiPhi2 u α M x_bar y_bar) u)
          y_bar (τ • (‖x_bar - y_bar‖⁻¹ • (x_bar - y_bar))) / τ ^ (1 + 2 * s))
      (Set.Ioi 0)) :
    directionalFracOp s (‖x_bar - y_bar‖⁻¹ • (x_bar - y_bar))
        (patchTest x_bar (‖x_bar - y_bar‖ / 2) (ishiiPhi1 u α M L z₀ x_bar y_bar) u) x_bar -
      directionalFracOp s (‖x_bar - y_bar‖⁻¹ • (x_bar - y_bar))
        (patchTest y_bar (‖x_bar - y_bar‖ / 2) (ishiiPhi2 u α M x_bar y_bar) u) y_bar ≤
      Real.fracLaplacianConst (2 * s) *
        ((2 * L) / (1 - s) + (4 / s) * U_norm +
          2 * M * ‖x_bar - y_bar‖ ^ (α - 2 * s) *
            ∫ t in Set.Ioo 0 (Real.sqrt 2),
              (|1 + t| ^ α + |1 - t| ^ α - 2) / t ^ (1 + 2 * s)) := by
  have hU_nonneg : 0 ≤ U_norm := (abs_nonneg (u x_bar)).trans (hU x_bar)
  have h1s_pos : 0 < 1 - s := by linarith
  have hCs_pos : 0 < Real.fracLaplacianConst (2 * s) :=
    Real.fracLaplacianConst_pos (by linarith) (by linarith)
  set c : ℝ := Real.sqrt 2
  have hc_gt_one : 1 < c := by
    dsimp only [c]; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt_one
  set d_xy : ℝ := ‖x_bar - y_bar‖
  have hd_pos : 0 < d_xy := norm_sub_pos_iff.mpr hne
  set r₀ : ℝ := d_xy / 2
  have hr₀_pos : 0 < r₀ := half_pos hd_pos
  have hr₀_lt_cd : r₀ < c * d_xy := by
    dsimp only [r₀]; linarith [mul_lt_mul_of_pos_right hc_gt_one hd_pos]
  set ξ_bar : EuclideanSpace ℝ (Fin N) := d_xy⁻¹ • (x_bar - y_bar)
  have hξ_bar_norm : ‖ξ_bar‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
  have hξ_bar : ξ_bar ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    simpa only [mem_sphere_zero_iff_norm] using hξ_bar_norm
  set φ₁ := ishiiPhi1 u α M L z₀ x_bar y_bar
  set φ₂ := ishiiPhi2 u α M x_bar y_bar
  set ψ₁ := patchTest x_bar r₀ φ₁ u
  set ψ₂ := patchTest y_bar r₀ φ₂ u
  set A_int : ℝ := ∫ t in Set.Ioo 0 c, (|1 + t| ^ α + |1 - t| ^ α - 2) / t ^ (1 + 2 * s)
  have hφ₁_self : φ₁ x_bar = u x_bar := ishiiPhi1_self u α M L z₀ x_bar y_bar
  have hφ₂_self : φ₂ y_bar = u y_bar := ishiiPhi2_self u α M x_bar y_bar
  have hψ₁_center : ψ₁ x_bar = u x_bar := (patchTest_self hr₀_pos.le).trans hφ₁_self
  have hψ₂_center : ψ₂ y_bar = u y_bar := (patchTest_self hr₀_pos.le).trans hφ₂_self
  have hψ₁_le_φ₁ : ∀ x, ψ₁ x ≤ φ₁ x := patchTest_le_of_le (le_ishiiPhi1_of_max hmax)
  have hφ₂_le_ψ₂ : ∀ y, φ₂ y ≤ ψ₂ y := le_patchTest_of_le (ishiiPhi2_le_of_max hmax)
  have hcd_pos : 0 < c * d_xy := mul_pos hc_pos hd_pos
  obtain ⟨hφ₁_cd_int, hφ₁_cd_val, hφ₂_cd_int, hφ₂_cd_val⟩ :=
    ishii_near_integral_ξbar (M := M) (L := L) (z₀ := z₀) hs₀ hs₁ hc_pos hα u hne
  have hnear₁ : ∫ τ in Set.Ioo 0 (c * d_xy),
      secondDiff ψ₁ x_bar (τ • ξ_bar) / τ ^ (1 + 2 * s) ≤
      M * d_xy ^ (α - 2 * s) * A_int + (L / (1 - s)) * (c * d_xy) ^ (2 - 2 * s) := by
    rw [← hφ₁_cd_val]
    refine setIntegral_mono_on (hψ₁_int.mono_set Set.Ioo_subset_Ioi_self)
      hφ₁_cd_int measurableSet_Ioo fun τ hτ ↦ ?_
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hτ.1 _).le
    simp only [secondDiff_apply, hψ₁_center]
    linarith [hψ₁_le_φ₁ (x_bar + τ • ξ_bar), hψ₁_le_φ₁ (x_bar - τ • ξ_bar), hφ₁_self]
  have hnear₂ : -(M * d_xy ^ (α - 2 * s) * A_int) ≤
      ∫ τ in Set.Ioo 0 (c * d_xy), secondDiff ψ₂ y_bar (τ • ξ_bar) / τ ^ (1 + 2 * s) := by
    rw [← hφ₂_cd_val]
    refine setIntegral_mono_on hφ₂_cd_int
      (hψ₂_int.mono_set Set.Ioo_subset_Ioi_self) measurableSet_Ioo fun τ hτ ↦ ?_
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hτ.1 _).le
    simp only [secondDiff_apply, hψ₂_center]
    linarith [hφ₂_le_ψ₂ (y_bar + τ • ξ_bar), hφ₂_le_ψ₂ (y_bar - τ • ξ_bar), hφ₂_self]
  have htail₁_eq : ∫ τ in Set.Ioi (c * d_xy),
      secondDiff ψ₁ x_bar (τ • ξ_bar) / τ ^ (1 + 2 * s) =
      ∫ τ in Set.Ioi (c * d_xy), secondDiff u x_bar (τ • ξ_bar) / τ ^ (1 + 2 * s) :=
    setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : c * d_xy < τ) ↦ by
      rw [secondDiff_patchTest_eq_of_gt hr₀_pos hξ_bar hφ₁_self (hr₀_lt_cd.trans hτ)]
  have htail₂_eq : ∫ τ in Set.Ioi (c * d_xy),
      secondDiff ψ₂ y_bar (τ • ξ_bar) / τ ^ (1 + 2 * s) =
      ∫ τ in Set.Ioi (c * d_xy), secondDiff u y_bar (τ • ξ_bar) / τ ^ (1 + 2 * s) :=
    setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : c * d_xy < τ) ↦ by
      rw [secondDiff_patchTest_eq_of_gt hr₀_pos hξ_bar hφ₂_self (hr₀_lt_cd.trans hτ)]
  obtain ⟨hu_tail₁_int, _⟩ := integrableOn_tail_secondDiff (x := x_bar) (ξ := ξ_bar)
    hu_meas hU hcd_pos hs₀
  obtain ⟨hu_tail₂_int, _⟩ := integrableOn_tail_secondDiff (x := y_bar) (ξ := ξ_bar)
    hu_meas hU hcd_pos hs₀
  have hcd_lt_c : c * d_xy < c := mul_lt_of_lt_one_right hc_pos hd_lt_one
  have hdiff_int : IntegrableOn
      (fun τ : ℝ ↦ secondDiff u x_bar (τ • ξ_bar) / τ ^ (1 + 2 * s) -
        secondDiff u y_bar (τ • ξ_bar) / τ ^ (1 + 2 * s))
      (Set.Ioi (c * d_xy)) := hu_tail₁_int.sub hu_tail₂_int
  have hdiff_split : ∫ τ in Set.Ioi (c * d_xy),
      (secondDiff u x_bar (τ • ξ_bar) / τ ^ (1 + 2 * s) -
        secondDiff u y_bar (τ • ξ_bar) / τ ^ (1 + 2 * s)) =
      (∫ τ in Set.Ioo (c * d_xy) c,
        (secondDiff u x_bar (τ • ξ_bar) / τ ^ (1 + 2 * s) -
          secondDiff u y_bar (τ • ξ_bar) / τ ^ (1 + 2 * s))) +
      ∫ τ in Set.Ioi c,
        (secondDiff u x_bar (τ • ξ_bar) / τ ^ (1 + 2 * s) -
          secondDiff u y_bar (τ • ξ_bar) / τ ^ (1 + 2 * s)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hcd_lt_c.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hdiff_int.mono_set Set.Ioc_subset_Ioi_self)
        (hdiff_int.mono_set (Set.Ioi_subset_Ioi hcd_lt_c.le)),
      integral_Ioc_eq_integral_Ioo]
  obtain ⟨hmid_quad_int, hmid_quad_val⟩ := integral_Ioo_sq_div_rpow_of_lt hcd_pos hcd_lt_c hs₁
  have hmid_le : ∫ τ in Set.Ioo (c * d_xy) c,
      (secondDiff u x_bar (τ • ξ_bar) / τ ^ (1 + 2 * s) -
        secondDiff u y_bar (τ • ξ_bar) / τ ^ (1 + 2 * s)) ≤
      (L / (1 - s)) * (c ^ (2 - 2 * s) - (c * d_xy) ^ (2 - 2 * s)) := by
    have hdom_val : ∫ τ in Set.Ioo (c * d_xy) c, L * (2 * τ ^ 2 / τ ^ (1 + 2 * s)) =
        (L / (1 - s)) * (c ^ (2 - 2 * s) - (c * d_xy) ^ (2 - 2 * s)) := by
      rw [MeasureTheory.integral_const_mul, hmid_quad_val]; ring
    rw [← hdom_val]
    refine setIntegral_mono_on (hdiff_int.mono_set Set.Ioo_subset_Ioi_self)
      (hmid_quad_int.const_mul L) measurableSet_Ioo fun τ hτ ↦ ?_
    have hτ₀ : 0 < τ := hcd_pos.trans hτ.1
    have hp := hmax (x_bar + τ • ξ_bar) (y_bar + τ • ξ_bar)
    have hm := hmax (x_bar - τ • ξ_bar) (y_bar - τ • ξ_bar)
    rw [show (x_bar + τ • ξ_bar) - (y_bar + τ • ξ_bar) = x_bar - y_bar by abel] at hp
    rw [show (x_bar - τ • ξ_bar) - (y_bar - τ • ξ_bar) = x_bar - y_bar by abel] at hm
    have hq := secondDiff_norm_sub_sq z₀ x_bar (τ • ξ_bar)
    rw [secondDiff_apply, norm_smul, hξ_bar_norm, mul_one, Real.norm_eq_abs, sq_abs] at hq
    have hqL : L * ‖x_bar + τ • ξ_bar - z₀‖ ^ 2 + L * ‖x_bar - τ • ξ_bar - z₀‖ ^ 2 -
        2 * (L * ‖x_bar - z₀‖ ^ 2) = 2 * L * τ ^ 2 := by
      calc L * ‖x_bar + τ • ξ_bar - z₀‖ ^ 2 + L * ‖x_bar - τ • ξ_bar - z₀‖ ^ 2 -
            2 * (L * ‖x_bar - z₀‖ ^ 2)
          = L * (‖x_bar + τ • ξ_bar - z₀‖ ^ 2 + ‖x_bar - τ • ξ_bar - z₀‖ ^ 2 -
              2 * ‖x_bar - z₀‖ ^ 2) := by ring
        _ = 2 * L * τ ^ 2 := by rw [hq]; ring
    have hnum : secondDiff u x_bar (τ • ξ_bar) - secondDiff u y_bar (τ • ξ_bar) ≤
        2 * L * τ ^ 2 := by
      simp only [secondDiff_apply]; linarith [hp, hm, hqL]
    rw [← sub_div, show L * (2 * τ ^ 2 / τ ^ (1 + 2 * s)) =
      (2 * L * τ ^ 2) / τ ^ (1 + 2 * s) by ring]
    exact div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hτ₀ _).le
  obtain ⟨hu_c₁_int, hu_c₁_le⟩ := integrableOn_tail_secondDiff (x := x_bar) (ξ := ξ_bar)
    hu_meas hU hc_pos hs₀
  obtain ⟨hu_c₂_int, hu_c₂_le⟩ := integrableOn_tail_secondDiff (x := y_bar) (ξ := ξ_bar)
    hu_meas hU hc_pos hs₀
  have hc_pow_le_one : c ^ (-2 * s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hc_gt_one.le (by linarith)
  have hfar_le : ∫ τ in Set.Ioi c,
      (secondDiff u x_bar (τ • ξ_bar) / τ ^ (1 + 2 * s) -
        secondDiff u y_bar (τ • ξ_bar) / τ ^ (1 + 2 * s)) ≤ (4 / s) * U_norm := by
    rw [integral_sub hu_c₁_int hu_c₂_int]
    have h1 := (le_abs_self _).trans hu_c₁_le
    have h2 := (neg_le_abs _).trans hu_c₂_le
    have hprod : (2 / s) * U_norm * c ^ (-2 * s) ≤ (2 / s) * U_norm :=
      mul_le_of_le_one_right (by positivity) hc_pow_le_one
    have h24 : (2 / s) * U_norm + (2 / s) * U_norm = (4 / s) * U_norm := by ring
    linarith
  have hc_2s_le_two : c ^ (2 - 2 * s) ≤ 2 := by
    dsimp only [c]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (1 / 2 : ℝ) * (2 - 2 * s) = 1 - s by ring]
    calc (2 : ℝ) ^ (1 - s) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 2 := Real.rpow_one 2
  have hL_c_le : (L / (1 - s)) * c ^ (2 - 2 * s) ≤ (2 * L) / (1 - s) := by
    calc (L / (1 - s)) * c ^ (2 - 2 * s) ≤ (L / (1 - s)) * 2 :=
          mul_le_mul_of_nonneg_left hc_2s_le_two (div_nonneg hL h1s_pos.le)
      _ = (2 * L) / (1 - s) := by ring
  rw [directionalFracOp_eq_split hcd_pos hψ₁_int, directionalFracOp_eq_split hcd_pos hψ₂_int,
    htail₁_eq, htail₂_eq, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ hCs_pos.le
  have hsub_tails := (integral_sub hu_tail₁_int hu_tail₂_int).symm
  have hmid_expand : (L / (1 - s)) * (c ^ (2 - 2 * s) - (c * d_xy) ^ (2 - 2 * s)) =
      (L / (1 - s)) * c ^ (2 - 2 * s) - (L / (1 - s)) * (c * d_xy) ^ (2 - 2 * s) := by ring
  linarith [hnear₁, hnear₂, hsub_tails, hdiff_split, hmid_le, hmid_expand, hfar_le, hL_c_le]

private lemma ishii_orth_sup_sub_inf_le {N : ℕ} (hN2 : 2 ≤ N) {s α U_norm L M : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : 0 < α) (hα_lt_s : α < s) (hM_pos : 0 < M)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_meas : Measurable u) (hU : ∀ x, |u x| ≤ U_norm)
    {z₀ x_bar y_bar : EuclideanSpace ℝ (Fin N)} (hne : x_bar ≠ y_bar)
    (hd_lt_one : ‖x_bar - y_bar‖ < 1)
    (hle₁ : ∀ x, u x ≤ ishiiPhi1 u α M L z₀ x_bar y_bar x)
    (hle₂ : ∀ y, ishiiPhi2 u α M x_bar y_bar y ≤ u y)
    (hψ₁_int : ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      IntegrableOn (fun τ : ℝ ↦
        secondDiff (patchTest x_bar (‖x_bar - y_bar‖ / 2)
          (ishiiPhi1 u α M L z₀ x_bar y_bar) u) x_bar (τ • ξ) / τ ^ (1 + 2 * s))
        (Set.Ioi 0))
    (hψ₂_int : ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      IntegrableOn (fun τ : ℝ ↦
        secondDiff (patchTest y_bar (‖x_bar - y_bar‖ / 2)
          (ishiiPhi2 u α M x_bar y_bar) u) y_bar (τ • ξ) / τ ^ (1 + 2 * s))
        (Set.Ioi 0)) :
    let ψ₁ := patchTest x_bar (‖x_bar - y_bar‖ / 2) (ishiiPhi1 u α M L z₀ x_bar y_bar) u
    let ψ₂ := patchTest y_bar (‖x_bar - y_bar‖ / 2) (ishiiPhi2 u α M x_bar y_bar) u
    sSup ((fun ξ ↦ directionalFracOp s ξ ψ₁ x_bar) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) -
      sInf ((fun ξ ↦ directionalFracOp s ξ ψ₂ y_bar) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) ≤
      Real.fracLaplacianConst (2 * s) *
        (L / (1 - s) + (4 / s) * U_norm +
          4 * M * ‖x_bar - y_bar‖ ^ (α - 2 * s) *
            ∫ t in Set.Ioi (0 : ℝ), ((1 + t ^ 2) ^ (α / 2) - 1) / t ^ (1 + 2 * s)) := by
  have hα_le_two : α ≤ 2 := by linarith
  have hCs_pos : 0 < Real.fracLaplacianConst (2 * s) :=
    Real.fracLaplacianConst_pos (by linarith) (by linarith)
  set C_s : ℝ := Real.fracLaplacianConst (2 * s)
  set d_xy : ℝ := ‖x_bar - y_bar‖
  have hd_pos : 0 < d_xy := norm_sub_pos_iff.mpr hne
  set r₀ : ℝ := d_xy / 2
  have hr₀_pos : 0 < r₀ := half_pos hd_pos
  have hr₀_lt_one : r₀ < 1 := by dsimp only [r₀]; linarith
  set φ₁ := ishiiPhi1 u α M L z₀ x_bar y_bar
  set φ₂ := ishiiPhi2 u α M x_bar y_bar
  set ψ₁ := patchTest x_bar r₀ φ₁ u
  set ψ₂ := patchTest y_bar r₀ φ₂ u
  set B_int : ℝ := ∫ t in Set.Ioi (0 : ℝ), ((1 + t ^ 2) ^ (α / 2) - 1) / t ^ (1 + 2 * s)
  have hφ₁_self : φ₁ x_bar = u x_bar := ishiiPhi1_self u α M L z₀ x_bar y_bar
  have hφ₂_self : φ₂ y_bar = u y_bar := ishiiPhi2_self u α M x_bar y_bar
  have hψ₁_center : ψ₁ x_bar = u x_bar := (patchTest_self hr₀_pos.le).trans hφ₁_self
  have hψ₂_center : ψ₂ y_bar = u y_bar := (patchTest_self hr₀_pos.le).trans hφ₂_self
  have hψ₁_le_φ₁ : ∀ x, ψ₁ x ≤ φ₁ x := patchTest_le_of_le hle₁
  have hφ₂_le_ψ₂ : ∀ y, φ₂ y ≤ ψ₂ y := le_patchTest_of_le hle₂
  obtain ⟨ξ_perp, hξ_perp, horth⟩ := exists_orth_unit_of_two_le hN2 (x_bar - y_bar)
  have hξp_norm : ‖ξ_perp‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hξ_perp
  have horth₂ : ⟪y_bar - x_bar, ξ_perp⟫_ℝ = 0 := by
    rw [show y_bar - x_bar = -(x_bar - y_bar) by abel, inner_neg_left, horth, neg_zero]
  have hB_full_int := integrableOn_interiorSignFunc_second hs₀ hs₁ hα (by linarith)
  obtain ⟨hB_scaled_int, hB_scaled_val⟩ := integrableOn_comp_div_Ioo hd_pos
    (div_pos one_pos hd_pos) (hB_full_int.mono_set Set.Ioo_subset_Ioi_self)
  rw [div_mul_cancel₀ 1 hd_pos.ne'] at hB_scaled_int hB_scaled_val
  have hB_trunc_le : ∫ t in Set.Ioo 0 (1 / d_xy),
      ((1 + t ^ 2) ^ (α / 2) - 1) / t ^ (1 + 2 * s) ≤ B_int := by
    refine setIntegral_mono_set hB_full_int ?_
      (Filter.Eventually.of_forall fun _ ht ↦ Set.Ioo_subset_Ioi_self ht)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by nlinarith) (by linarith)))
      (Real.rpow_pos_of_pos ht _).le
  obtain ⟨hquad01_int, hquad01_val⟩ := integral_Ioo_zero_sq_div_rpow one_pos hs₁
  rw [Real.one_rpow] at hquad01_val
  have hpow_dα : d_xy ^ α * d_xy ^ (-2 * s) = d_xy ^ (α - 2 * s) := by
    rw [← Real.rpow_add hd_pos]; congr 1; ring
  have hB_scale_le : 2 * M * d_xy ^ α *
      (d_xy ^ (-2 * s) * ∫ t in Set.Ioo 0 (1 / d_xy),
        ((1 + t ^ 2) ^ (α / 2) - 1) / t ^ (1 + 2 * s)) ≤
      2 * M * d_xy ^ (α - 2 * s) * B_int := by
    rw [show 2 * M * d_xy ^ α *
        (d_xy ^ (-2 * s) * ∫ t in Set.Ioo 0 (1 / d_xy),
          ((1 + t ^ 2) ^ (α / 2) - 1) / t ^ (1 + 2 * s)) =
      2 * M * (d_xy ^ α * d_xy ^ (-2 * s)) * ∫ t in Set.Ioo 0 (1 / d_xy),
        ((1 + t ^ 2) ^ (α / 2) - 1) / t ^ (1 + 2 * s) by ring, hpow_dα]
    exact mul_le_mul_of_nonneg_left hB_trunc_le
      (mul_nonneg (mul_nonneg two_pos.le hM_pos.le) (Real.rpow_pos_of_pos hd_pos _).le)
  have hsup₁_le : sSup ((fun ξ ↦ directionalFracOp s ξ ψ₁ x_bar) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) ≤
      C_s * ((2 / s) * U_norm + L / (1 - s) + 2 * M * d_xy ^ (α - 2 * s) * B_int) := by
    refine csSup_le ⟨_, ⟨ξ_perp, hξ_perp, rfl⟩⟩ ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    dsimp only
    rw [directionalFracOp_eq_split one_pos (hψ₁_int ξ hξ)]
    refine mul_le_mul_of_nonneg_left ?_ hCs_pos.le
    have htail_eq : ∫ τ in Set.Ioi (1 : ℝ), secondDiff ψ₁ x_bar (τ • ξ) / τ ^ (1 + 2 * s) =
        ∫ τ in Set.Ioi (1 : ℝ), secondDiff u x_bar (τ • ξ) / τ ^ (1 + 2 * s) :=
      setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 1 < τ) ↦ by
        rw [secondDiff_patchTest_eq_of_gt hr₀_pos hξ hφ₁_self (hr₀_lt_one.trans hτ)]
    obtain ⟨_, htail_le⟩ := integrableOn_tail_secondDiff (x := x_bar) (ξ := ξ)
      hu_meas hU one_pos hs₀
    rw [Real.one_rpow, mul_one] at htail_le
    have htail_ub : ∫ τ in Set.Ioi (1 : ℝ),
        secondDiff ψ₁ x_bar (τ • ξ) / τ ^ (1 + 2 * s) ≤ (2 / s) * U_norm := by
      rw [htail_eq]; exact (le_abs_self _).trans htail_le
    have hstep1 : ∫ τ in Set.Ioo (0 : ℝ) 1,
        secondDiff ψ₁ x_bar (τ • ξ) / τ ^ (1 + 2 * s) ≤
        ∫ τ in Set.Ioo (0 : ℝ) 1,
          (2 * M * d_xy ^ α * (((1 + (τ / d_xy) ^ 2) ^ (α / 2) - 1) / τ ^ (1 + 2 * s)) +
            L * (2 * τ ^ 2 / τ ^ (1 + 2 * s))) := by
      refine setIntegral_mono_on ((hψ₁_int ξ hξ).mono_set Set.Ioo_subset_Ioi_self)
        ((hB_scaled_int.const_mul (2 * M * d_xy ^ α)).add (hquad01_int.const_mul L))
        measurableSet_Ioo fun τ hτ ↦ ?_
      have hξn : ‖ξ‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hξ
      have hle_φ₁ : secondDiff ψ₁ x_bar (τ • ξ) ≤ secondDiff φ₁ x_bar (τ • ξ) := by
        simp only [secondDiff_apply]
        linarith [hψ₁_center, hφ₁_self, hψ₁_le_φ₁ (x_bar + τ • ξ), hψ₁_le_φ₁ (x_bar - τ • ξ)]
      have hφ₁_decomp : secondDiff φ₁ x_bar (τ • ξ) =
          M * secondDiff (fun x ↦ ‖x - y_bar‖ ^ α) x_bar (τ • ξ) + 2 * L * τ ^ 2 := by
        calc secondDiff φ₁ x_bar (τ • ξ)
            = M * secondDiff (fun x ↦ ‖x - y_bar‖ ^ α) x_bar (τ • ξ) +
                L * secondDiff (fun x ↦ ‖x - z₀‖ ^ 2) x_bar (τ • ξ) := by
              simp only [secondDiff_apply, φ₁, ishiiPhi1_apply]; ring
          _ = M * secondDiff (fun x ↦ ‖x - y_bar‖ ^ α) x_bar (τ • ξ) + 2 * L * τ ^ 2 := by
              rw [secondDiff_norm_sub_sq, norm_smul, hξn, mul_one, Real.norm_eq_abs, sq_abs]
              ring
      have hconc : M * secondDiff (fun x ↦ ‖x - y_bar‖ ^ α) x_bar (τ • ξ) ≤
          2 * M * d_xy ^ α * ((1 + (τ / d_xy) ^ 2) ^ (α / 2) - 1) := by
        have h := mul_le_mul_of_nonneg_left
          (secondDiff_norm_rpow_le_orth hα.le hα_le_two y_bar x_bar hξ hξ_perp horth hτ.1.le)
          hM_pos.le
        rw [secondDiff_norm_sub_rpow_orth hξp_norm horth hne hτ.1.le,
          show ‖x_bar - y_bar‖ = d_xy from rfl] at h
        linarith [show M * (2 * d_xy ^ α * ((1 + (τ / d_xy) ^ 2) ^ (α / 2) - 1)) =
          2 * M * d_xy ^ α * ((1 + (τ / d_xy) ^ 2) ^ (α / 2) - 1) by ring]
      rw [show 2 * M * d_xy ^ α * (((1 + (τ / d_xy) ^ 2) ^ (α / 2) - 1) /
          τ ^ (1 + 2 * s)) + L * (2 * τ ^ 2 / τ ^ (1 + 2 * s)) =
        (2 * M * d_xy ^ α * ((1 + (τ / d_xy) ^ 2) ^ (α / 2) - 1) + 2 * L * τ ^ 2) /
          τ ^ (1 + 2 * s) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hτ.1 _).le
    rw [integral_add (hB_scaled_int.const_mul _) (hquad01_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      hB_scaled_val, hquad01_val, mul_one_div L (1 - s)] at hstep1
    linarith [htail_ub, hstep1, hB_scale_le]
  have hinf₂_ge : -(C_s * ((2 / s) * U_norm + 2 * M * d_xy ^ (α - 2 * s) * B_int)) ≤
      sInf ((fun ξ ↦ directionalFracOp s ξ ψ₂ y_bar) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) := by
    refine le_csInf ⟨_, ⟨ξ_perp, hξ_perp, rfl⟩⟩ ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    dsimp only
    rw [directionalFracOp_eq_split one_pos (hψ₂_int ξ hξ), ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ hCs_pos.le
    have htail_eq : ∫ τ in Set.Ioi (1 : ℝ), secondDiff ψ₂ y_bar (τ • ξ) / τ ^ (1 + 2 * s) =
        ∫ τ in Set.Ioi (1 : ℝ), secondDiff u y_bar (τ • ξ) / τ ^ (1 + 2 * s) :=
      setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 1 < τ) ↦ by
        rw [secondDiff_patchTest_eq_of_gt hr₀_pos hξ hφ₂_self (hr₀_lt_one.trans hτ)]
    obtain ⟨_, htail_le⟩ := integrableOn_tail_secondDiff (x := y_bar) (ξ := ξ)
      hu_meas hU one_pos hs₀
    rw [Real.one_rpow, mul_one] at htail_le
    have htail_lb : -((2 / s) * U_norm) ≤
        ∫ τ in Set.Ioi (1 : ℝ), secondDiff ψ₂ y_bar (τ • ξ) / τ ^ (1 + 2 * s) := by
      rw [htail_eq]; exact (abs_le.mp htail_le).1
    have hstep1 : ∫ τ in Set.Ioo (0 : ℝ) 1,
        -(2 * M * d_xy ^ α) * (((1 + (τ / d_xy) ^ 2) ^ (α / 2) - 1) / τ ^ (1 + 2 * s)) ≤
        ∫ τ in Set.Ioo (0 : ℝ) 1, secondDiff ψ₂ y_bar (τ • ξ) / τ ^ (1 + 2 * s) := by
      refine setIntegral_mono_on (hB_scaled_int.const_mul _)
        ((hψ₂_int ξ hξ).mono_set Set.Ioo_subset_Ioi_self) measurableSet_Ioo fun τ hτ ↦ ?_
      have hge_φ₂ : secondDiff φ₂ y_bar (τ • ξ) ≤ secondDiff ψ₂ y_bar (τ • ξ) := by
        simp only [secondDiff_apply]
        linarith [hψ₂_center, hφ₂_self, hφ₂_le_ψ₂ (y_bar + τ • ξ), hφ₂_le_ψ₂ (y_bar - τ • ξ)]
      have hφ₂_decomp : secondDiff φ₂ y_bar (τ • ξ) =
          -M * secondDiff (fun y ↦ ‖y - x_bar‖ ^ α) y_bar (τ • ξ) := by
        simp only [secondDiff_apply, φ₂, ishiiPhi2_apply, norm_sub_rev x_bar]; ring
      have hconc : -(2 * M * d_xy ^ α * ((1 + (τ / d_xy) ^ 2) ^ (α / 2) - 1)) ≤
          -M * secondDiff (fun y ↦ ‖y - x_bar‖ ^ α) y_bar (τ • ξ) := by
        have h := mul_le_mul_of_nonneg_left
          (secondDiff_norm_rpow_le_orth hα.le hα_le_two x_bar y_bar hξ hξ_perp horth₂ hτ.1.le)
          hM_pos.le
        rw [secondDiff_norm_sub_rpow_orth hξp_norm horth₂ hne.symm hτ.1.le,
          norm_sub_rev y_bar x_bar, show ‖x_bar - y_bar‖ = d_xy from rfl] at h
        linarith [show M * (2 * d_xy ^ α * ((1 + (τ / d_xy) ^ 2) ^ (α / 2) - 1)) =
          2 * M * d_xy ^ α * ((1 + (τ / d_xy) ^ 2) ^ (α / 2) - 1) by ring]
      rw [show -(2 * M * d_xy ^ α) *
          (((1 + (τ / d_xy) ^ 2) ^ (α / 2) - 1) / τ ^ (1 + 2 * s)) =
        (-(2 * M * d_xy ^ α * ((1 + (τ / d_xy) ^ 2) ^ (α / 2) - 1))) /
          τ ^ (1 + 2 * s) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hτ.1 _).le
    rw [MeasureTheory.integral_const_mul, hB_scaled_val, neg_mul] at hstep1
    linarith [htail_lb, hstep1, hB_scale_le]
  have hsum_eq :
      C_s * ((2 / s) * U_norm + L / (1 - s) + 2 * M * d_xy ^ (α - 2 * s) * B_int) +
        C_s * ((2 / s) * U_norm + 2 * M * d_xy ^ (α - 2 * s) * B_int) =
      C_s * (L / (1 - s) + (4 / s) * U_norm + 4 * M * d_xy ^ (α - 2 * s) * B_int) := by ring
  linarith [hsup₁_le, hinf₂_ge, hsum_eq]

private lemma ishii_algebraic_contradiction {s U_norm F_norm ε₀ L M d_xy : ℝ}
    (hs₀ : thresholdS0 < s) (hs₁ : s < 1)
    (hU_nonneg : 0 ≤ U_norm) (hF_nonneg : 0 ≤ F_norm)
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / Real.sqrt (1 + 2 * F_norm))
    (hL_le : L ≤ 2 * U_norm / ε₀ ^ 2) (hM_pos : 0 < M)
    (hM_large : Real.fracLaplacianConst (2 * s) *
      ((8 / (1 - s) + 8 / s) * U_norm +
        2 * M * ε₀ ^ (holderExpOf s + 2 * (1 - s)) *
          interiorSignFunc s (Real.sqrt 2) (holderExpOf s)) ≤ -1)
    (hd_pos : 0 < d_xy) (hdist : d_xy < ε₀)
    (hf_le : -2 * F_norm ≤ Real.fracLaplacianConst (2 * s) *
      ((4 * L) / (1 - s) + (8 / s) * U_norm +
        2 * M * d_xy ^ (holderExpOf s - 2 * s) *
          interiorSignFunc s (Real.sqrt 2) (holderExpOf s))) :
    False := by
  have hs_half : 1 / 2 < s := thresholdS0_mem_Ioo.1.trans hs₀
  have hs_pos : 0 < s := by linarith
  have h1s_pos : 0 < 1 - s := by linarith
  set α : ℝ := holderExpOf s
  have hα_lt_s : α < s := holderExpOf_lt_s hs₀ hs₁
  set C_s : ℝ := Real.fracLaplacianConst (2 * s)
  have hCs_pos : 0 < C_s := Real.fracLaplacianConst_pos (by linarith) (by linarith)
  set c : ℝ := Real.sqrt 2
  have hg_neg : interiorSignFunc s c α < 0 := interiorSignFunc_holderExpOf_neg hs₀ hs₁
  have hsqrt_ge_one : 1 ≤ Real.sqrt (1 + 2 * F_norm) := Real.one_le_sqrt.mpr (by linarith)
  have hε₀_le_one : ε₀ ≤ 1 :=
    hε₀_le.trans (div_le_one_of_le₀ hsqrt_ge_one (zero_le_one.trans hsqrt_ge_one))
  have hd_pow_ge : ε₀ ^ (α - 2 * s) ≤ d_xy ^ (α - 2 * s) :=
    Real.rpow_le_rpow_of_nonpos hd_pos hdist.le (by linarith)
  have hM_mono : 2 * M * d_xy ^ (α - 2 * s) * interiorSignFunc s c α ≤
      2 * M * ε₀ ^ (α - 2 * s) * interiorSignFunc s c α :=
    mul_le_mul_of_nonpos_right
      (mul_le_mul_of_nonneg_left hd_pow_ge (by positivity : 0 ≤ 2 * M)) hg_neg.le
  have hε₀_sq_pos : 0 < ε₀ ^ 2 := sq_pos_of_pos hε₀_pos
  have hε₀_sq_le_one : ε₀ ^ 2 ≤ 1 := by nlinarith [hε₀_pos, hε₀_le_one]
  have hinv_ge_one : 1 ≤ 1 / ε₀ ^ 2 := (one_le_div hε₀_sq_pos).mpr hε₀_sq_le_one
  have hL_term : (4 * L) / (1 - s) ≤ (1 / ε₀ ^ 2) * ((8 / (1 - s)) * U_norm) := by
    calc (4 * L) / (1 - s) ≤ (4 * (2 * U_norm / ε₀ ^ 2)) / (1 - s) :=
          div_le_div_of_nonneg_right (by linarith [hL_le]) h1s_pos.le
      _ = (1 / ε₀ ^ 2) * ((8 / (1 - s)) * U_norm) := by ring
  have hU_term : (8 / s) * U_norm ≤ (1 / ε₀ ^ 2) * ((8 / s) * U_norm) :=
    le_mul_of_one_le_left (by positivity) hinv_ge_one
  have hpow_split : ε₀ ^ (α - 2 * s) = (1 / ε₀ ^ 2) * ε₀ ^ (α + 2 * (1 - s)) := by
    rw [show α - 2 * s = (-2 : ℝ) + (α + 2 * (1 - s)) by ring, Real.rpow_add hε₀_pos,
      Real.rpow_neg hε₀_pos.le, Real.rpow_two, one_div]
  have hM_scaled : 2 * M * d_xy ^ (α - 2 * s) * interiorSignFunc s c α ≤
      (1 / ε₀ ^ 2) * (2 * M * ε₀ ^ (α + 2 * (1 - s)) * interiorSignFunc s c α) := by
    calc 2 * M * d_xy ^ (α - 2 * s) * interiorSignFunc s c α
        ≤ 2 * M * ε₀ ^ (α - 2 * s) * interiorSignFunc s c α := hM_mono
      _ = (1 / ε₀ ^ 2) * (2 * M * ε₀ ^ (α + 2 * (1 - s)) * interiorSignFunc s c α) := by
          rw [hpow_split]; ring
  have hinner_le : (4 * L) / (1 - s) + (8 / s) * U_norm +
        2 * M * d_xy ^ (α - 2 * s) * interiorSignFunc s c α ≤
      (1 / ε₀ ^ 2) * ((8 / (1 - s) + 8 / s) * U_norm +
        2 * M * ε₀ ^ (α + 2 * (1 - s)) * interiorSignFunc s c α) := by
    have hsum_rhs : (1 / ε₀ ^ 2) * ((8 / (1 - s)) * U_norm) +
          (1 / ε₀ ^ 2) * ((8 / s) * U_norm) +
          (1 / ε₀ ^ 2) * (2 * M * ε₀ ^ (α + 2 * (1 - s)) * interiorSignFunc s c α) =
        (1 / ε₀ ^ 2) * ((8 / (1 - s) + 8 / s) * U_norm +
          2 * M * ε₀ ^ (α + 2 * (1 - s)) * interiorSignFunc s c α) := by ring
    linarith [hL_term, hU_term, hM_scaled, hsum_rhs]
  have hscale : C_s * ((4 * L) / (1 - s) + (8 / s) * U_norm +
        2 * M * d_xy ^ (α - 2 * s) * interiorSignFunc s c α) ≤ -(1 / ε₀ ^ 2) := by
    calc C_s * ((4 * L) / (1 - s) + (8 / s) * U_norm +
          2 * M * d_xy ^ (α - 2 * s) * interiorSignFunc s c α)
        ≤ C_s * ((1 / ε₀ ^ 2) * ((8 / (1 - s) + 8 / s) * U_norm +
            2 * M * ε₀ ^ (α + 2 * (1 - s)) * interiorSignFunc s c α)) :=
          mul_le_mul_of_nonneg_left hinner_le hCs_pos.le
      _ = (1 / ε₀ ^ 2) * (C_s * ((8 / (1 - s) + 8 / s) * U_norm +
            2 * M * ε₀ ^ (α + 2 * (1 - s)) * interiorSignFunc s c α)) := by ring
      _ ≤ (1 / ε₀ ^ 2) * (-1) :=
          mul_le_mul_of_nonneg_left hM_large (one_div_nonneg.mpr hε₀_sq_pos.le)
      _ = -(1 / ε₀ ^ 2) := by ring
  have hf_ineq : -2 * F_norm ≤ -(1 / ε₀ ^ 2) := hf_le.trans hscale
  have hmul_sq : 1 ≤ 2 * F_norm * ε₀ ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hf_ineq hε₀_sq_pos.le
    have hrhs : -(1 / ε₀ ^ 2) * ε₀ ^ 2 = -1 := by field_simp [hε₀_sq_pos.ne']
    linarith
  have hε₀_sqrt : ε₀ * Real.sqrt (1 + 2 * F_norm) ≤ 1 :=
    (le_div_iff₀ (zero_lt_one.trans_le hsqrt_ge_one)).mp hε₀_le
  have hε₀_sq_bound : ε₀ ^ 2 * (1 + 2 * F_norm) ≤ 1 := by
    have hsq : (ε₀ * Real.sqrt (1 + 2 * F_norm)) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hε₀_sqrt 2
    rwa [mul_pow, Real.sq_sqrt (by positivity), one_pow] at hsq
  have hε₀_sq_expand : ε₀ ^ 2 + 2 * F_norm * ε₀ ^ 2 ≤ 1 := by
    calc ε₀ ^ 2 + 2 * F_norm * ε₀ ^ 2 = ε₀ ^ 2 * (1 + 2 * F_norm) := by ring
      _ ≤ 1 := hε₀_sq_bound
  linarith [hε₀_sq_pos, hmul_sq, hε₀_sq_expand]

end IshiiLionsHelpers

/-- Explicit threshold constant `M(s, ε₀, U)` ensuring both the short-range localization condition
`2 * U / ε₀ ^ α ≤ M` and the nonlocal Ishii–Lions contradiction inequality at scale `ε₀`. -/
noncomputable def ishiiLionsThresholdM (s ε₀ U : ℝ) : ℝ :=
  let α := holderExpOf s
  let C_s := Real.fracLaplacianConst (2 * s)
  let g_val := interiorSignFunc s (Real.sqrt 2) α
  max (2 * max U 0 / max ε₀ 0 ^ α + 1)
    ((1 + C_s * (8 / (1 - s) + 8 / s) * max U 0) /
      (2 * C_s * max ε₀ 0 ^ (α + 2 * (1 - s)) * (-g_val)))

/-- Definitional formula for `ishiiLionsThresholdM`. -/
theorem ishiiLionsThresholdM_def (s ε₀ U : ℝ) :
    ishiiLionsThresholdM s ε₀ U =
      max (2 * max U 0 / max ε₀ 0 ^ holderExpOf s + 1)
        ((1 + Real.fracLaplacianConst (2 * s) * (8 / (1 - s) + 8 / s) * max U 0) /
          (2 * Real.fracLaplacianConst (2 * s) *
            max ε₀ 0 ^ (holderExpOf s + 2 * (1 - s)) *
              (-interiorSignFunc s (Real.sqrt 2) (holderExpOf s)))) := by
  rfl

/-- `ishiiLionsThresholdM s ε₀ U` is strictly positive for all real parameters `s`, `ε₀`, `U`. -/
theorem ishiiLionsThresholdM_pos (s ε₀ U : ℝ) : 0 < ishiiLionsThresholdM s ε₀ U := by
  rw [ishiiLionsThresholdM_def]
  have h0 : 0 ≤ 2 * max U 0 / max ε₀ 0 ^ holderExpOf s :=
    div_nonneg (mul_nonneg two_pos.le (le_max_right _ _))
      (Real.rpow_nonneg (le_max_right _ _) _)
  exact (by linarith : 0 < 2 * max U 0 / max ε₀ 0 ^ holderExpOf s + 1).trans_le (le_max_left _ _)

/-- When `0 < ε₀` and `0 ≤ U`, `2 * U / ε₀ ^ holderExpOf s ≤ ishiiLionsThresholdM s ε₀ U`. -/
theorem two_mul_div_rpow_le_ishiiLionsThresholdM {s ε₀ U : ℝ} (hε₀ : 0 < ε₀) (hU : 0 ≤ U) :
    2 * U / ε₀ ^ holderExpOf s ≤ ishiiLionsThresholdM s ε₀ U := by
  rw [ishiiLionsThresholdM_def, max_eq_left hU, max_eq_left hε₀.le]
  exact (by linarith : 2 * U / ε₀ ^ holderExpOf s ≤ 2 * U / ε₀ ^ holderExpOf s + 1).trans
    (le_max_left _ _)

/-- For `s ∈ (thresholdS0, 1)`, `0 < ε₀`, `0 ≤ U`, and any `M ≥ ishiiLionsThresholdM s ε₀ U`, the
normalized nonlocal Ishii–Lions sign expression is bounded above by `-1`. -/
theorem ishiiLions_large_cond_of_le {s ε₀ U M : ℝ} (hs₀ : thresholdS0 < s) (hs₁ : s < 1)
    (hε₀ : 0 < ε₀) (hU : 0 ≤ U) (hM : ishiiLionsThresholdM s ε₀ U ≤ M) :
    Real.fracLaplacianConst (2 * s) *
        ((8 / (1 - s) + 8 / s) * U +
          2 * M * ε₀ ^ (holderExpOf s + 2 * (1 - s)) *
            interiorSignFunc s (Real.sqrt 2) (holderExpOf s)) ≤ -1 := by
  have hs_pos : 0 < s := (by linarith [thresholdS0_mem_Ioo.1] : 0 < thresholdS0).trans hs₀
  have hCs : 0 < Real.fracLaplacianConst (2 * s) :=
    Real.fracLaplacianConst_pos (by linarith) (by linarith)
  have hg : interiorSignFunc s (Real.sqrt 2) (holderExpOf s) < 0 :=
    interiorSignFunc_holderExpOf_neg hs₀ hs₁
  set α := holderExpOf s
  set C_s := Real.fracLaplacianConst (2 * s)
  set g_val := interiorSignFunc s (Real.sqrt 2) α
  have hden : 0 < 2 * C_s * ε₀ ^ (α + 2 * (1 - s)) * (-g_val) :=
    mul_pos (mul_pos (mul_pos two_pos hCs) (Real.rpow_pos_of_pos hε₀ _)) (neg_pos.mpr hg)
  have hM₂ : (1 + C_s * (8 / (1 - s) + 8 / s) * U) /
      (2 * C_s * ε₀ ^ (α + 2 * (1 - s)) * (-g_val)) ≤ M := by
    have h := (le_max_right _ _).trans hM
    rwa [max_eq_left hU, max_eq_left hε₀.le] at h
  have hmul := (div_le_iff₀ hden).mp hM₂
  nlinarith

/-- Reusable nonlocal Ishii–Lions variable-doubling contradiction lemma: for `s ∈ (thresholdS0, 1)`
and a viscosity solution `u` of $\mathcal{I} u = f$ in `Ω` bounded by `U_norm`, the penalized
doubling function `(x, y) ↦ u x - u y - M * ‖x - y‖ ^ α - L * ‖x - z₀‖ ^ 2` (`0 ≤ L ≤ 2 * U_norm /
ε₀ ^ 2`) cannot attain a global maximum at an off-diagonal interior pair `(x_bar, y_bar) ∈ Ω × Ω`
with `‖x_bar - y_bar‖ < ε₀` once `M` satisfies the large-coupling threshold condition. -/
theorem not_ishii_lions_doubling_max {N : ℕ} {s : ℝ} (hs₀ : thresholdS0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsViscositySolution s Ω f u) {U_norm F_norm ε₀ L M : ℝ}
    (hU_nonneg : 0 ≤ U_norm) (hU : ∀ x, |u x| ≤ U_norm)
    (hF_nonneg : 0 ≤ F_norm) (hε₀_pos : 0 < ε₀)
    (hε₀_le : ε₀ ≤ 1 / Real.sqrt (1 + 2 * F_norm))
    (hL : 0 ≤ L) (hL_le : L ≤ 2 * U_norm / ε₀ ^ 2) (hM_pos : 0 < M)
    (hM_large : Real.fracLaplacianConst (2 * s) *
      ((8 / (1 - s) + 8 / s) * U_norm +
        2 * M * ε₀ ^ (holderExpOf s + 2 * (1 - s)) *
          interiorSignFunc s (Real.sqrt 2) (holderExpOf s)) ≤ -1)
    {z₀ x_bar y_bar : EuclideanSpace ℝ (Fin N)} (hx_bar : x_bar ∈ Ω) (hy_bar : y_bar ∈ Ω)
    (hfx : |f x_bar| ≤ F_norm) (hfy : |f y_bar| ≤ F_norm)
    (hne : x_bar ≠ y_bar) (hdist : ‖x_bar - y_bar‖ < ε₀)
    (hmax : ∀ x y : EuclideanSpace ℝ (Fin N),
      u x - u y - M * ‖x - y‖ ^ holderExpOf s - L * ‖x - z₀‖ ^ 2 ≤
        u x_bar - u y_bar - M * ‖x_bar - y_bar‖ ^ holderExpOf s - L * ‖x_bar - z₀‖ ^ 2) :
    False := by
  have hs_half : 1 / 2 < s := thresholdS0_mem_Ioo.1.trans hs₀
  have hs_pos : 0 < s := by linarith
  have h1s_pos : 0 < 1 - s := by linarith
  set α : ℝ := holderExpOf s
  have hα_pos : 0 < α := holderExpOf_pos hs₀ hs₁
  have hα_lt_s : α < s := holderExpOf_lt_s hs₀ hs₁
  set C_s : ℝ := Real.fracLaplacianConst (2 * s)
  have hCs_pos : 0 < C_s := Real.fracLaplacianConst_pos (by linarith) (by linarith)
  set c : ℝ := Real.sqrt 2
  set d_xy : ℝ := ‖x_bar - y_bar‖
  have hd_pos : 0 < d_xy := norm_sub_pos_iff.mpr hne
  have hsqrt_ge_one : 1 ≤ Real.sqrt (1 + 2 * F_norm) := Real.one_le_sqrt.mpr (by linarith)
  have hd_lt_one : d_xy < 1 :=
    hdist.trans_le (hε₀_le.trans (div_le_one_of_le₀ hsqrt_ge_one (zero_le_one.trans hsqrt_ge_one)))
  set r₀ : ℝ := d_xy / 2
  have hr₀_pos : 0 < r₀ := half_pos hd_pos
  obtain ⟨hu_sub, hu_sup⟩ := (isViscositySolution_iff s Ω f u).mp hu
  obtain ⟨_, hu_meas, hu_sub_test⟩ := (isViscositySubsolution_iff s Ω f u).mp hu_sub
  obtain ⟨_, _, hu_sup_test⟩ := (isViscositySupersolution_iff s Ω f u).mp hu_sup
  have hu_bdd : Bornology.IsBounded (Set.range u) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    exact ⟨U_norm, by rintro _ ⟨x, rfl⟩; simpa only [Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs] using hU x⟩
  let φ₁ := ishiiPhi1 u α M L z₀ x_bar y_bar
  let φ₂ := ishiiPhi2 u α M x_bar y_bar
  have hφ₁_c2 : ContDiffOn ℝ 2 φ₁ {y_bar}ᶜ := contDiffOn_ishiiPhi1 u α M L z₀ x_bar y_bar
  have hφ₂_c2 : ContDiffOn ℝ 2 φ₂ {x_bar}ᶜ := contDiffOn_ishiiPhi2 u α M x_bar y_bar
  have hle₁ : ∀ x, u x ≤ φ₁ x := le_ishiiPhi1_of_max hmax
  have hle₂ : ∀ y, φ₂ y ≤ u y := ishiiPhi2_le_of_max hmax
  have hsub_ball₁ : Metric.closedBall x_bar r₀ ⊆ {y_bar}ᶜ :=
    closedBall_half_dist_subset_compl hne
  have hsub_ball₂ : Metric.closedBall y_bar r₀ ⊆ {x_bar}ᶜ := by
    have h := closedBall_half_dist_subset_compl hne.symm
    rwa [norm_sub_rev] at h
  let ψ₁ := patchTest x_bar r₀ φ₁ u
  let ψ₂ := patchTest y_bar r₀ φ₂ u
  have hvisc₁ : f x_bar ≤ isaacsOp s ψ₁ x_bar :=
    hu_sub_test x_bar hx_bar r₀ hr₀_pos {y_bar}ᶜ isOpen_compl_singleton hsub_ball₁ φ₁ hφ₁_c2
      (ishiiPhi1_self u α M L z₀ x_bar y_bar) (fun x _ ↦ hle₁ x)
  have hvisc₂ : isaacsOp s ψ₂ y_bar ≤ f y_bar :=
    hu_sup_test y_bar hy_bar r₀ hr₀_pos {x_bar}ᶜ isOpen_compl_singleton hsub_ball₂ φ₂ hφ₂_c2
      (ishiiPhi2_self u α M x_bar y_bar) (fun y _ ↦ hle₂ y)
  have hψ₁_meas : Measurable ψ₁ :=
    measurable_patchTest (hφ₁_c2.continuousOn.mono hsub_ball₁) hu_meas
  have hψ₂_meas : Measurable ψ₂ :=
    measurable_patchTest (hφ₂_c2.continuousOn.mono hsub_ball₂) hu_meas
  have hψ₁_bdd : ∃ B : ℝ, ∀ x, |ψ₁ x| ≤ B := by
    obtain ⟨B, hB⟩ := (isBounded_range_patchTest (hφ₁_c2.continuousOn.mono hsub_ball₁)
      hu_bdd).subset_closedBall 0
    exact ⟨B, fun x ↦ by
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hB ⟨x, rfl⟩⟩
  have hψ₂_bdd : ∃ B : ℝ, ∀ x, |ψ₂ x| ≤ B := by
    obtain ⟨B, hB⟩ := (isBounded_range_patchTest (hφ₂_c2.continuousOn.mono hsub_ball₂)
      hu_bdd).subset_closedBall 0
    exact ⟨B, fun x ↦ by
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hB ⟨x, rfl⟩⟩
  have hψ₁_int : ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      IntegrableOn (fun τ : ℝ ↦ secondDiff ψ₁ x_bar (τ • ξ) / τ ^ (1 + 2 * s)) (Set.Ioi 0) :=
    fun _ hξ ↦ integrableOn_secondDiff_div_rpow_of_c2_near hs_pos hs₁ hψ₁_meas hψ₁_bdd
      isOpen_compl_singleton hr₀_pos hsub_ball₁ hφ₁_c2 (fun _ hx ↦ patchTest_of_mem_closedBall hx)
      hξ
  have hψ₂_int : ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      IntegrableOn (fun τ : ℝ ↦ secondDiff ψ₂ y_bar (τ • ξ) / τ ^ (1 + 2 * s)) (Set.Ioi 0) :=
    fun _ hξ ↦ integrableOn_secondDiff_div_rpow_of_c2_near hs_pos hs₁ hψ₂_meas hψ₂_bdd
      isOpen_compl_singleton hr₀_pos hsub_ball₂ hφ₂_c2 (fun _ hx ↦ patchTest_of_mem_closedBall hx)
      hξ
  have hψ₁_bddBelow := bddBelow_directionalFracOp_of_c2_near hs_pos hs₁ hψ₁_bdd
    isOpen_compl_singleton hr₀_pos hsub_ball₁ hφ₁_c2 (fun _ hx ↦ patchTest_of_mem_closedBall hx)
  have hψ₂_bddAbove := bddAbove_directionalFracOp_of_c2_near hs_pos hs₁ hψ₂_bdd
    isOpen_compl_singleton hr₀_pos hsub_ball₂ hφ₂_c2 (fun _ hx ↦ patchTest_of_mem_closedBall hx)
  set ξ_bar : EuclideanSpace ℝ (Fin N) := d_xy⁻¹ • (x_bar - y_bar)
  have hξ_bar : ξ_bar ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
      inv_mul_cancel₀ hd_pos.ne']
  set A_int : ℝ := ∫ t in Set.Ioo 0 c, (|1 + t| ^ α + |1 - t| ^ α - 2) / t ^ (1 + 2 * s)
  set B_int : ℝ := ∫ t in Set.Ioi (0 : ℝ), ((1 + t ^ 2) ^ (α / 2) - 1) / t ^ (1 + 2 * s)
  have hI₁_bound : directionalFracOp s ξ_bar ψ₁ x_bar - directionalFracOp s ξ_bar ψ₂ y_bar ≤
      C_s * ((2 * L) / (1 - s) + (4 / s) * U_norm + 2 * M * d_xy ^ (α - 2 * s) * A_int) :=
    ishii_radial_diff_le hs_pos hs₁ hα_pos hL hu_meas hU hne hd_lt_one hmax
      (hψ₁_int ξ_bar hξ_bar) (hψ₂_int ξ_bar hξ_bar)
  have hN_pos : 0 < N := by
    by_contra hN0
    have h0 : N = 0 := Nat.eq_zero_of_not_pos hN0
    subst h0
    exact hne (Subsingleton.elim x_bar y_bar)
  have htotal_bound :
      isaacsOp s ψ₁ x_bar - isaacsOp s ψ₂ y_bar ≤
        C_s * ((4 * L) / (1 - s) + (8 / s) * U_norm +
          2 * M * d_xy ^ (α - 2 * s) * interiorSignFunc s c α) := by
    rcases lt_or_ge N 2 with hN1 | hN2
    · have hN_eq : N = 1 := by omega
      subst hN_eq
      have himg : ∀ w z, (fun ξ ↦ directionalFracOp s ξ w z) ''
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 =
          {directionalFracOp s ξ_bar w z} := by
        intro w z; ext val
        simp only [mem_image, mem_singleton_iff]
        refine ⟨?_, fun hval ↦ ⟨ξ_bar, hξ_bar, hval.symm⟩⟩
        rintro ⟨ξ, hξ, rfl⟩
        rcases sphere_fin_one_eq_or_neg hξ hξ_bar with rfl | rfl
        · rfl
        · exact directionalFracOp_neg_dir s ξ_bar w z
      rw [isaacsOp_apply, isaacsOp_apply, himg ψ₁ x_bar, himg ψ₂ y_bar,
        csInf_singleton, csSup_singleton, csInf_singleton, csSup_singleton]
      have hB_pos : 0 < B_int :=
        integral_interiorSignFunc_second_pos hs_pos hs₁ hα_pos (by linarith)
      have hg_eq : interiorSignFunc s c α = A_int + 2 * B_int := interiorSignFunc_def s c α
      have hg_neg : interiorSignFunc s c α < 0 := interiorSignFunc_holderExpOf_neg hs₀ hs₁
      have h2A_le : 2 * A_int ≤ interiorSignFunc s c α := by linarith
      have hM_nonneg : 0 ≤ 2 * M * d_xy ^ (α - 2 * s) :=
        mul_nonneg (mul_nonneg two_pos.le hM_pos.le) (Real.rpow_pos_of_pos hd_pos _).le
      have hM_term : (2 * M * d_xy ^ (α - 2 * s)) * (2 * A_int) ≤
          2 * M * d_xy ^ (α - 2 * s) * interiorSignFunc s c α :=
        mul_le_mul_of_nonneg_left h2A_le hM_nonneg
      calc (directionalFracOp s ξ_bar ψ₁ x_bar + directionalFracOp s ξ_bar ψ₁ x_bar) -
            (directionalFracOp s ξ_bar ψ₂ y_bar + directionalFracOp s ξ_bar ψ₂ y_bar)
          = 2 * (directionalFracOp s ξ_bar ψ₁ x_bar - directionalFracOp s ξ_bar ψ₂ y_bar) := by ring
        _ ≤ 2 * (C_s * ((2 * L) / (1 - s) + (4 / s) * U_norm +
              2 * M * d_xy ^ (α - 2 * s) * A_int)) :=
            mul_le_mul_of_nonneg_left hI₁_bound two_pos.le
        _ = C_s * ((4 * L) / (1 - s) + (8 / s) * U_norm +
              (2 * M * d_xy ^ (α - 2 * s)) * (2 * A_int)) := by ring
        _ ≤ C_s * ((4 * L) / (1 - s) + (8 / s) * U_norm +
              2 * M * d_xy ^ (α - 2 * s) * interiorSignFunc s c α) :=
            mul_le_mul_of_nonneg_left (by linarith [hM_term]) hCs_pos.le
    · have hinf_sub_sup :
          sInf ((fun ξ ↦ directionalFracOp s ξ ψ₁ x_bar) ''
              Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) -
            sSup ((fun ξ ↦ directionalFracOp s ξ ψ₂ y_bar) ''
              Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) ≤
          C_s * ((2 * L) / (1 - s) + (4 / s) * U_norm + 2 * M * d_xy ^ (α - 2 * s) * A_int) := by
        have h1 := csInf_le hψ₁_bddBelow ⟨ξ_bar, hξ_bar, rfl⟩
        have h2 := le_csSup hψ₂_bddAbove ⟨ξ_bar, hξ_bar, rfl⟩
        linarith
      have hsup_sub_inf := ishii_orth_sup_sub_inf_le hN2 hs_pos hs₁ hα_pos hα_lt_s hM_pos
        hu_meas hU hne hd_lt_one hle₁ hle₂ hψ₁_int hψ₂_int
      rw [isaacsOp_apply, isaacsOp_apply]
      have hg_eq : interiorSignFunc s c α = A_int + 2 * B_int := interiorSignFunc_def s c α
      have hL_nonneg : 0 ≤ L / (1 - s) := div_nonneg hL h1s_pos.le
      calc (sInf ((fun ξ ↦ directionalFracOp s ξ ψ₁ x_bar) '' Metric.sphere 0 1) +
            sSup ((fun ξ ↦ directionalFracOp s ξ ψ₁ x_bar) '' Metric.sphere 0 1)) -
          (sInf ((fun ξ ↦ directionalFracOp s ξ ψ₂ y_bar) '' Metric.sphere 0 1) +
            sSup ((fun ξ ↦ directionalFracOp s ξ ψ₂ y_bar) '' Metric.sphere 0 1))
          = (sInf ((fun ξ ↦ directionalFracOp s ξ ψ₁ x_bar) '' Metric.sphere 0 1) -
              sSup ((fun ξ ↦ directionalFracOp s ξ ψ₂ y_bar) '' Metric.sphere 0 1)) +
            (sSup ((fun ξ ↦ directionalFracOp s ξ ψ₁ x_bar) '' Metric.sphere 0 1) -
              sInf ((fun ξ ↦ directionalFracOp s ξ ψ₂ y_bar) '' Metric.sphere 0 1)) := by ring
        _ ≤ C_s * ((2 * L) / (1 - s) + (4 / s) * U_norm + 2 * M * d_xy ^ (α - 2 * s) * A_int) +
              C_s * (L / (1 - s) + (4 / s) * U_norm + 4 * M * d_xy ^ (α - 2 * s) * B_int) :=
            add_le_add hinf_sub_sup hsup_sub_inf
        _ = C_s * (3 * (L / (1 - s)) + (8 / s) * U_norm +
              2 * M * d_xy ^ (α - 2 * s) * (A_int + 2 * B_int)) := by ring
        _ ≤ C_s * ((4 * L) / (1 - s) + (8 / s) * U_norm +
              2 * M * d_xy ^ (α - 2 * s) * interiorSignFunc s c α) := by
            rw [← hg_eq, show (4 * L) / (1 - s) = 4 * (L / (1 - s)) by ring]
            exact mul_le_mul_of_nonneg_left (by linarith) hCs_pos.le
  have hf_le : -2 * F_norm ≤
      C_s * ((4 * L) / (1 - s) + (8 / s) * U_norm +
        2 * M * d_xy ^ (α - 2 * s) * interiorSignFunc s c α) := by
    linarith [hvisc₁, hvisc₂, (abs_le.mp hfx).1, (abs_le.mp hfy).2, htotal_bound]
  exact ishii_algebraic_contradiction hs₀ hs₁ hU_nonneg hF_nonneg hε₀_pos hε₀_le hL_le hM_pos
    hM_large hd_pos hdist hf_le


end Papers.arxiv_2310_11111
