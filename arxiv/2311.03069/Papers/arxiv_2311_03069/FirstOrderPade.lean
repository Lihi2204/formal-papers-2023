module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas L. P. Lundström, Gunnar J.
   Söderbacka, "Analytical approximations of Lotka-Volterra integrals", arXiv:2311.03069,
   https://arxiv.org/abs/2311.03069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_03069/README.md.
-/

public import Papers.arxiv_2311_03069.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# First-order Padé bounds for Lotka-Volterra integrals

This module formalizes the first-order Padé rational approximants to $\ln z$ and the resulting
two-sided analytical bounds $1 < z_1 < z < z_2 < z_0 < e$ from Section 2 of Niklas L. P. Lundström
and Gunnar J. Söderbacka, "Analytical approximations of Lotka-Volterra integrals"
(arXiv:2311.03069, CC0 1.0).

## Main declarations

* `Papers.arxiv_2311_03069.padeC₀`, `Papers.arxiv_2311_03069.padeC₁`,
  `Papers.arxiv_2311_03069.padeC₂`, `Papers.arxiv_2311_03069.padeD₀`,
  `Papers.arxiv_2311_03069.padeD₁`, `Papers.arxiv_2311_03069.padeD₂`: Padé coefficients.
* `Papers.arxiv_2311_03069.padeApprox₀`, `Papers.arxiv_2311_03069.padeApprox₁`,
  `Papers.arxiv_2311_03069.padeApprox₂`, `Papers.arxiv_2311_03069.padeApprox_ineq_Ioo`,
  `Papers.arxiv_2311_03069.padeApprox_ineq_Ioo_zero_one`: rational approximants and two-sided
  logarithmic inequalities on $(1, e)$ and $(0, 1)$.
* `Papers.arxiv_2311_03069.padeLinearBound`, `Papers.arxiv_2311_03069.padeLowerBound`,
  `Papers.arxiv_2311_03069.padeUpperBound`, `Papers.arxiv_2311_03069.invIntegralFactor_bounds`:
  explicit bounds $1 < z_1 < z < z_2 < z_0 < e$.

## Source correspondence

* `LV_2024_05.tex` lines 311–337, 414–468: `Papers.arxiv_2311_03069.padeC₀`,
  `Papers.arxiv_2311_03069.padeC₀_def`, `Papers.arxiv_2311_03069.padeC₁`,
  `Papers.arxiv_2311_03069.padeC₁_def`, `Papers.arxiv_2311_03069.padeC₂`,
  `Papers.arxiv_2311_03069.padeC₂_def`,
  `Papers.arxiv_2311_03069.padeD₀`, `Papers.arxiv_2311_03069.padeD₀_def`,
  `Papers.arxiv_2311_03069.padeD₀_eq`, `Papers.arxiv_2311_03069.padeD₁`,
  `Papers.arxiv_2311_03069.padeD₁_def`, `Papers.arxiv_2311_03069.padeD₁_eq`,
  `Papers.arxiv_2311_03069.padeD₂`, `Papers.arxiv_2311_03069.padeD₂_def`,
  `Papers.arxiv_2311_03069.padeD₂_eq`,
  `Papers.arxiv_2311_03069.padeC₀_mul_add_padeD₀_pos`, `Papers.arxiv_2311_03069.padeApprox₀`,
  `Papers.arxiv_2311_03069.padeApprox₀_def`, `Papers.arxiv_2311_03069.padeApprox₁`,
  `Papers.arxiv_2311_03069.padeApprox₁_def`, `Papers.arxiv_2311_03069.padeApprox₂`,
  `Papers.arxiv_2311_03069.padeApprox₂_def`, `Papers.arxiv_2311_03069.padeApprox_ineq_Ioo`,
  `Papers.arxiv_2311_03069.invIntegralFactor_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_03069

open Filter Set Topology

/-! ### First-order Padé constants, rational approximants, and bounds on `ln z` -/

/-- Padé denominator coefficient $c_0 = 0$. -/
def padeC₀ : ℝ := 0
/-- Padé denominator coefficient $c_1 = \frac{e - 2}{e - 1}$. -/
noncomputable def padeC₁ : ℝ := (Real.exp 1 - 2) / (Real.exp 1 - 1)
/-- Padé denominator coefficient $c_2 = e^{-1}$. -/
noncomputable def padeC₂ : ℝ := (Real.exp 1)⁻¹
/-- Padé constant coefficient $d_0 = e - 1 - c_0 e$. -/
noncomputable def padeD₀ : ℝ := Real.exp 1 - 1 - padeC₀ * Real.exp 1
/-- Padé constant coefficient $d_1 = e - 1 - c_1 e$. -/
noncomputable def padeD₁ : ℝ := Real.exp 1 - 1 - padeC₁ * Real.exp 1
/-- Padé constant coefficient $d_2 = e - 1 - c_2 e$. -/
noncomputable def padeD₂ : ℝ := Real.exp 1 - 1 - padeC₂ * Real.exp 1

/-- Definitional unfolding of `padeC₀`. -/
theorem padeC₀_def : padeC₀ = 0 := by rfl
/-- Definitional unfolding of `padeC₁`. -/
theorem padeC₁_def : padeC₁ = (Real.exp 1 - 2) / (Real.exp 1 - 1) := by rfl
/-- Definitional unfolding of `padeC₂`. -/
theorem padeC₂_def : padeC₂ = (Real.exp 1)⁻¹ := by rfl
/-- Definitional unfolding of `padeD₀`. -/
theorem padeD₀_def : padeD₀ = Real.exp 1 - 1 - padeC₀ * Real.exp 1 := by rfl
/-- Definitional unfolding of `padeD₁`. -/
theorem padeD₁_def : padeD₁ = Real.exp 1 - 1 - padeC₁ * Real.exp 1 := by rfl
/-- Definitional unfolding of `padeD₂`. -/
theorem padeD₂_def : padeD₂ = Real.exp 1 - 1 - padeC₂ * Real.exp 1 := by rfl

private lemma exp_sub_two_pos : 0 < Real.exp 1 - 2 := sub_pos.mpr Real.exp_one_gt_two
private lemma exp_sub_one_pos : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_two]
private lemma exp_sq_sub_three_exp_add_one_pos : 0 < Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1 := by
  nlinarith [Real.exp_one_gt_d9]
private lemma exp_mul_exp_sub_two_sq_gt_one : 1 < Real.exp 1 * (Real.exp 1 - 2) ^ 2 := by
  nlinarith [Real.exp_one_gt_d9]
private lemma exp_sub_two_sq_lt_one : (Real.exp 1 - 2) ^ 2 < 1 := by
  have h1 := exp_sub_two_pos; have h2 : Real.exp 1 - 2 < 1 := by linarith [Real.exp_one_lt_three]
  nlinarith

/-- Simplified formula $d_0 = e - 1$. -/
theorem padeD₀_eq : padeD₀ = Real.exp 1 - 1 := by rw [padeD₀_def, padeC₀_def]; ring
/-- Simplified formula $d_1 = 1 / (e - 1)$. -/
theorem padeD₁_eq : padeD₁ = 1 / (Real.exp 1 - 1) := by
  rw [padeD₁_def, padeC₁_def]; field_simp [exp_sub_one_pos.ne']; ring
/-- Simplified formula $d_2 = e - 2$. -/
theorem padeD₂_eq : padeD₂ = Real.exp 1 - 2 := by
  rw [padeD₂_def, padeC₂_def]; field_simp [(Real.exp_pos 1).ne']; ring

/-- Positivity of $c_1$. -/
theorem padeC₁_pos : 0 < padeC₁ := padeC₁_def ▸ div_pos exp_sub_two_pos exp_sub_one_pos
/-- Positivity of $c_2$. -/
theorem padeC₂_pos : 0 < padeC₂ := padeC₂_def ▸ inv_pos.mpr (Real.exp_pos 1)
/-- Positivity of $d_0$. -/
theorem padeD₀_pos : 0 < padeD₀ := padeD₀_eq ▸ exp_sub_one_pos
/-- Positivity of $d_1$. -/
theorem padeD₁_pos : 0 < padeD₁ := padeD₁_eq ▸ one_div_pos.mpr exp_sub_one_pos
/-- Positivity of $d_2$. -/
theorem padeD₂_pos : 0 < padeD₂ := padeD₂_eq ▸ exp_sub_two_pos

/-- Positivity of $c_0 z + d_0$ for all $z \in \mathbb{R}$. -/
theorem padeC₀_mul_add_padeD₀_pos (z : ℝ) : 0 < padeC₀ * z + padeD₀ := by
  rw [padeC₀_def, zero_mul, zero_add]; exact padeD₀_pos
/-- Positivity of $c_1 z + d_1$ for $z > 0$. -/
theorem padeC₁_mul_add_padeD₁_pos {z : ℝ} (hz : 0 < z) : 0 < padeC₁ * z + padeD₁ :=
  add_pos_of_nonneg_of_pos (mul_nonneg padeC₁_pos.le hz.le) padeD₁_pos
/-- Positivity of $c_2 z + d_2$ for $z > 0$. -/
theorem padeC₂_mul_add_padeD₂_pos {z : ℝ} (hz : 0 < z) : 0 < padeC₂ * z + padeD₂ :=
  add_pos_of_nonneg_of_pos (mul_nonneg padeC₂_pos.le hz.le) padeD₂_pos

/-- Linear Padé approximant $f_0(z) = (z - 1) / (c_0 z + d_0)$. -/
noncomputable def padeApprox₀ (z : ℝ) : ℝ := (z - 1) / (padeC₀ * z + padeD₀)
/-- Lower-bound Padé approximant $f_1(z) = (z - 1) / (c_1 z + d_1)$. -/
noncomputable def padeApprox₁ (z : ℝ) : ℝ := (z - 1) / (padeC₁ * z + padeD₁)
/-- Upper-bound Padé approximant $f_2(z) = (z - 1) / (c_2 z + d_2)$. -/
noncomputable def padeApprox₂ (z : ℝ) : ℝ := (z - 1) / (padeC₂ * z + padeD₂)

/-- Definitional unfolding of `padeApprox₀`. -/
theorem padeApprox₀_def : padeApprox₀ = fun z ↦ (z - 1) / (padeC₀ * z + padeD₀) := by rfl
@[simp, grind =] theorem padeApprox₀_apply (z : ℝ) :
    padeApprox₀ z = (z - 1) / (padeC₀ * z + padeD₀) := by rfl
/-- Definitional unfolding of `padeApprox₁`. -/
theorem padeApprox₁_def : padeApprox₁ = fun z ↦ (z - 1) / (padeC₁ * z + padeD₁) := by rfl
@[simp, grind =] theorem padeApprox₁_apply (z : ℝ) :
    padeApprox₁ z = (z - 1) / (padeC₁ * z + padeD₁) := by rfl
/-- Definitional unfolding of `padeApprox₂`. -/
theorem padeApprox₂_def : padeApprox₂ = fun z ↦ (z - 1) / (padeC₂ * z + padeD₂) := by rfl
@[simp, grind =] theorem padeApprox₂_apply (z : ℝ) :
    padeApprox₂ z = (z - 1) / (padeC₂ * z + padeD₂) := by rfl

private lemma hasDerivAt_log_sub_rat {c d z : ℝ} (hz : 0 < z) (hc : 0 ≤ c) (hd : 0 < d) :
    HasDerivAt (fun t ↦ Real.log t - (t - 1) / (c * t + d))
      ((c ^ 2 * z ^ 2 + (2 * d * c - c - d) * z + d ^ 2) / (z * (c * z + d) ^ 2)) z := by
  have hcd : c * z + d ≠ 0 := (add_pos_of_nonneg_of_pos (mul_nonneg hc hz.le) hd).ne'
  have hrat : HasDerivAt (fun t ↦ (t - 1) / (c * t + d)) ((c + d) / (c * z + d) ^ 2) z := by
    have hnum : HasDerivAt (fun t : ℝ ↦ t - 1) 1 z := (hasDerivAt_id z).sub_const 1
    have hden : HasDerivAt (fun t : ℝ ↦ c * t + d) c z := by
      simpa using ((hasDerivAt_id z).const_mul c).add_const d
    refine (hnum.div hden hcd).congr_deriv ?_; ring
  refine ((Real.hasDerivAt_log hz.ne').sub hrat).congr_deriv ?_
  field_simp [hz.ne', hcd]; ring

private lemma continuousOn_log_sub_rat {c d a b : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hd : 0 < d) :
    ContinuousOn (fun t ↦ Real.log t - (t - 1) / (c * t + d)) (Set.Icc a b) := by
  refine (Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc a b) ↦
    (ha.trans_le ht.1).ne').sub ?_
  exact (continuousOn_id.sub continuousOn_const).div
    ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
    fun t (ht : t ∈ Set.Icc a b) ↦
      (add_pos_of_nonneg_of_pos (mul_nonneg hc (ha.trans_le ht.1).le) hd).ne'

private lemma neg_Ioo_of_deriv_sign_change {g g' : ℝ → ℝ} {r : ℝ}
    (hr1 : 1 < r) (hre : r < Real.exp 1)
    (hcont : ContinuousOn g (Set.Icc 1 (Real.exp 1)))
    (hderiv : ∀ z ∈ Set.Ioo 1 (Real.exp 1), HasDerivAt g (g' z) z)
    (hg1 : g 1 = 0) (hge : g (Real.exp 1) = 0)
    (hneg : ∀ z ∈ Set.Ioo 1 r, g' z < 0) (hpos : ∀ z ∈ Set.Ioo r (Real.exp 1), 0 < g' z) :
    ∀ z ∈ Set.Ioo 1 (Real.exp 1), g z < 0 := by
  have hanti : StrictAntiOn g (Set.Icc 1 r) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 1 r)
      (hcont.mono (Set.Icc_subset_Icc_right hre.le)) fun z hz ↦ ?_
    rw [interior_Icc] at hz
    rw [(hderiv z ⟨hz.1, hz.2.trans hre⟩).deriv]; exact hneg z hz
  have hmono : StrictMonoOn g (Set.Icc r (Real.exp 1)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc r (Real.exp 1))
      (hcont.mono (Set.Icc_subset_Icc_left hr1.le)) fun z hz ↦ ?_
    rw [interior_Icc] at hz
    rw [(hderiv z ⟨hr1.trans hz.1, hz.2⟩).deriv]; exact hpos z hz
  intro z hz
  rcases le_or_gt z r with hzr | hzr
  · exact (hanti ⟨le_rfl, hr1.le⟩ ⟨hz.1.le, hzr⟩ hz.1).trans_eq hg1
  · exact (hmono ⟨hzr.le, hz.2.le⟩ ⟨hre.le, le_rfl⟩ hz.2).trans_eq hge

private lemma pos_Ioo_of_deriv_sign_change {g g' : ℝ → ℝ} {r : ℝ}
    (hr1 : 1 < r) (hre : r < Real.exp 1)
    (hcont : ContinuousOn g (Set.Icc 1 (Real.exp 1)))
    (hderiv : ∀ z ∈ Set.Ioo 1 (Real.exp 1), HasDerivAt g (g' z) z)
    (hg1 : g 1 = 0) (hge : g (Real.exp 1) = 0)
    (hpos : ∀ z ∈ Set.Ioo 1 r, 0 < g' z) (hneg : ∀ z ∈ Set.Ioo r (Real.exp 1), g' z < 0) :
    ∀ z ∈ Set.Ioo 1 (Real.exp 1), 0 < g z := by
  have h := neg_Ioo_of_deriv_sign_change hr1 hre hcont.neg
    (fun z hz ↦ (hderiv z hz).neg) (by simp [hg1]) (by simp [hge])
    (fun z hz ↦ neg_lt_zero.mpr (hpos z hz)) (fun z hz ↦ neg_pos.mpr (hneg z hz))
  intro z hz
  have hgz : -g z < 0 := h z hz
  exact neg_lt_zero.mp hgz

private lemma padeC₁_add_padeD₁ : padeC₁ + padeD₁ = 1 := by
  rw [padeC₁_def, padeD₁_eq]; field_simp [exp_sub_one_pos.ne']; ring

private lemma pade_denom_order {z : ℝ} (hz0 : 0 < z) (hze : z < Real.exp 1) :
    0 < padeC₁ * z + padeD₁ ∧
    padeC₁ * z + padeD₁ < padeC₂ * z + padeD₂ ∧
    padeC₂ * z + padeD₂ < padeC₀ * z + padeD₀ := by
  have hc02 : padeC₀ < padeC₂ := padeC₀_def ▸ padeC₂_pos
  have hc21 : padeC₂ < padeC₁ := by
    rw [padeC₂_def, padeC₁_def, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 1) exp_sub_one_pos]
    linarith [exp_sq_sub_three_exp_add_one_pos]
  have hez : 0 < Real.exp 1 - z := sub_pos.mpr hze
  have h1 : padeC₁ * z + padeD₁ = (Real.exp 1 - 1) - padeC₁ * (Real.exp 1 - z) := by
    rw [padeD₁_def]; ring
  have h2 : padeC₂ * z + padeD₂ = (Real.exp 1 - 1) - padeC₂ * (Real.exp 1 - z) := by
    rw [padeD₂_def]; ring
  have h0 : padeC₀ * z + padeD₀ = (Real.exp 1 - 1) - padeC₀ * (Real.exp 1 - z) := by
    rw [padeD₀_def]; ring
  refine ⟨padeC₁_mul_add_padeD₁_pos hz0, ?_, ?_⟩ <;> [rw [h1, h2]; rw [h2, h0]] <;> nlinarith

private lemma padeApprox₁_gt_log_Ioo {z : ℝ} (hz1 : 1 < z) (hze : z < Real.exp 1) :
    Real.log z < padeApprox₁ z := by
  set r₁ : ℝ := (Real.exp 1 - 2)⁻¹ ^ 2
  have hr₁_gt : 1 < r₁ := by
    dsimp only [r₁]; rw [inv_pow]
    exact one_lt_inv_iff₀.mpr ⟨sq_pos_of_pos exp_sub_two_pos, exp_sub_two_sq_lt_one⟩
  have hr₁_lt : r₁ < Real.exp 1 := by
    dsimp only [r₁]; rw [inv_pow, inv_lt_iff_one_lt_mul₀ (sq_pos_of_pos exp_sub_two_pos)]
    linarith [exp_mul_exp_sub_two_sq_gt_one]
  have hc1_sq : padeD₁ ^ 2 = padeC₁ ^ 2 * r₁ := by
    dsimp only [r₁]; rw [padeC₁_def, padeD₁_eq]
    field_simp [exp_sub_one_pos.ne', exp_sub_two_pos.ne']
  have hpoly : ∀ t : ℝ,
      padeC₁ ^ 2 * t ^ 2 + (2 * padeD₁ * padeC₁ - padeC₁ - padeD₁) * t + padeD₁ ^ 2 =
        padeC₁ ^ 2 * (t - 1) * (t - r₁) := fun t ↦ by
    linear_combination (t * (padeC₁ + padeD₁)) * padeC₁_add_padeD₁ + (1 - t) * hc1_sq
  have hge : Real.log (Real.exp 1) - padeApprox₁ (Real.exp 1) = 0 := by
    rw [Real.log_exp, padeApprox₁_apply, padeD₁_def]
    have hden : padeC₁ * Real.exp 1 + (Real.exp 1 - 1 - padeC₁ * Real.exp 1) = Real.exp 1 - 1 := by
      ring
    rw [hden, div_self exp_sub_one_pos.ne', sub_self]
  have hg_neg := neg_Ioo_of_deriv_sign_change hr₁_gt hr₁_lt
    (continuousOn_log_sub_rat zero_lt_one padeC₁_pos.le padeD₁_pos)
    (fun t ht ↦ hasDerivAt_log_sub_rat (zero_lt_one.trans ht.1) padeC₁_pos.le padeD₁_pos)
    (by simp) hge
    (fun t ht ↦ by
      rw [hpoly t]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos padeC₁_pos) (sub_pos.mpr ht.1))
          (sub_neg.mpr ht.2))
        (mul_pos (zero_lt_one.trans ht.1)
          (sq_pos_of_pos (padeC₁_mul_add_padeD₁_pos (zero_lt_one.trans ht.1)))))
    (fun t ht ↦ by
      rw [hpoly t]
      exact div_pos
        (mul_pos (mul_pos (sq_pos_of_pos padeC₁_pos) (sub_pos.mpr (hr₁_gt.trans ht.1)))
          (sub_pos.mpr ht.1))
        (mul_pos (zero_lt_one.trans (hr₁_gt.trans ht.1))
          (sq_pos_of_pos (padeC₁_mul_add_padeD₁_pos (zero_lt_one.trans (hr₁_gt.trans ht.1))))))
  exact sub_neg.mp (hg_neg z ⟨hz1, hze⟩)

private lemma padeApprox₂_lt_log_Ioo {z : ℝ} (hz1 : 1 < z) (hze : z < Real.exp 1) :
    padeApprox₂ z < Real.log z := by
  set r₂ : ℝ := Real.exp 1 * (Real.exp 1 - 2) ^ 2
  have hr₂_gt : 1 < r₂ := exp_mul_exp_sub_two_sq_gt_one
  have hr₂_lt : r₂ < Real.exp 1 := by
    dsimp only [r₂]; nlinarith [Real.exp_pos 1, exp_sub_two_sq_lt_one]
  have hpoly : ∀ t : ℝ,
      padeC₂ ^ 2 * t ^ 2 + (2 * padeD₂ * padeC₂ - padeC₂ - padeD₂) * t + padeD₂ ^ 2 =
        padeC₂ ^ 2 * (t - Real.exp 1) * (t - r₂) := fun t ↦ by
    dsimp only [r₂]; rw [padeC₂_def, padeD₂_eq]; field_simp [(Real.exp_pos 1).ne']; ring
  have hge : Real.log (Real.exp 1) - padeApprox₂ (Real.exp 1) = 0 := by
    rw [Real.log_exp, padeApprox₂_apply, padeD₂_def]
    have hden : padeC₂ * Real.exp 1 + (Real.exp 1 - 1 - padeC₂ * Real.exp 1) = Real.exp 1 - 1 := by
      ring
    rw [hden, div_self exp_sub_one_pos.ne', sub_self]
  have hg_pos := pos_Ioo_of_deriv_sign_change hr₂_gt hr₂_lt
    (continuousOn_log_sub_rat zero_lt_one padeC₂_pos.le padeD₂_pos)
    (fun t ht ↦ hasDerivAt_log_sub_rat (zero_lt_one.trans ht.1) padeC₂_pos.le padeD₂_pos)
    (by simp) hge
    (fun t ht ↦ by
      rw [hpoly t]
      exact div_pos
        (mul_pos_of_neg_of_neg
          (mul_neg_of_pos_of_neg (sq_pos_of_pos padeC₂_pos) (sub_neg.mpr (ht.2.trans hr₂_lt)))
          (sub_neg.mpr ht.2))
        (mul_pos (zero_lt_one.trans ht.1)
          (sq_pos_of_pos (padeC₂_mul_add_padeD₂_pos (zero_lt_one.trans ht.1)))))
    (fun t ht ↦ by
      rw [hpoly t]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (sq_pos_of_pos padeC₂_pos) (sub_neg.mpr ht.2))
          (sub_pos.mpr ht.1))
        (mul_pos (zero_lt_one.trans (hr₂_gt.trans ht.1))
          (sq_pos_of_pos (padeC₂_mul_add_padeD₂_pos (zero_lt_one.trans (hr₂_gt.trans ht.1))))))
  exact sub_pos.mp (hg_pos z ⟨hz1, hze⟩)

/-- Fundamental Padé inequalities for $1 < z < e$: $f_0(z) < f_2(z) < \ln z < f_1(z)$. -/
theorem padeApprox_ineq_Ioo {z : ℝ} (hz1 : 1 < z) (hze : z < Real.exp 1) :
    padeApprox₀ z < padeApprox₂ z ∧ padeApprox₂ z < Real.log z ∧ Real.log z < padeApprox₁ z := by
  have hz0 : 0 < z := zero_lt_one.trans hz1
  rcases pade_denom_order hz0 hze with ⟨_, _, h20⟩
  have hf02 : padeApprox₀ z < padeApprox₂ z := by
    rw [padeApprox₀_apply, padeApprox₂_apply]
    exact mul_lt_mul_of_pos_left
      ((inv_lt_inv₀ (padeC₀_mul_add_padeD₀_pos z) (padeC₂_mul_add_padeD₂_pos hz0)).mpr h20)
      (sub_pos.mpr hz1)
  exact ⟨hf02, padeApprox₂_lt_log_Ioo hz1 hze, padeApprox₁_gt_log_Ioo hz1 hze⟩

/-- Fundamental Padé inequalities for $0 < z < 1$: $\ln z < f_1(z) < f_2(z) < f_0(z)$. -/
theorem padeApprox_ineq_Ioo_zero_one {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    Real.log z < padeApprox₁ z ∧ padeApprox₁ z < padeApprox₂ z ∧ padeApprox₂ z < padeApprox₀ z := by
  have hc1d1 : padeC₁ < padeD₁ := by
    rw [padeC₁_def, padeD₁_eq]
    exact div_lt_div_of_pos_right (by linarith [Real.exp_one_lt_three]) exp_sub_one_pos
  have hg1_mono : StrictMonoOn (fun t ↦ Real.log t - padeApprox₁ t) (Set.Ioc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1) ?_ fun t ht ↦ ?_
    · refine (Real.continuousOn_log.mono fun t (ht : t ∈ Set.Ioc 0 1) ↦ ht.1.ne').sub ?_
      exact (continuousOn_id.sub continuousOn_const).div
        ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
        fun t (ht : t ∈ Set.Ioc 0 1) ↦ (padeC₁_mul_add_padeD₁_pos ht.1).ne'
    · rw [interior_Ioc] at ht
      have hd : HasDerivAt (fun s ↦ Real.log s - padeApprox₁ s)
          ((padeC₁ ^ 2 * t ^ 2 + (2 * padeD₁ * padeC₁ - padeC₁ - padeD₁) * t + padeD₁ ^ 2) /
            (t * (padeC₁ * t + padeD₁) ^ 2)) t := by
        simpa only [padeApprox₁_def] using hasDerivAt_log_sub_rat ht.1 padeC₁_pos.le padeD₁_pos
      rw [hd.deriv]
      have hpoly :
          padeC₁ ^ 2 * t ^ 2 + (2 * padeD₁ * padeC₁ - padeC₁ - padeD₁) * t + padeD₁ ^ 2 =
            (t - 1) * (padeC₁ ^ 2 * t - padeD₁ ^ 2) := by
        linear_combination (t * (padeC₁ + padeD₁)) * padeC₁_add_padeD₁
      have hfac : padeC₁ ^ 2 * t - padeD₁ ^ 2 < 0 := by
        have hlt : padeC₁ ^ 2 * t < padeC₁ ^ 2 * 1 :=
          mul_lt_mul_of_pos_left ht.2 (sq_pos_of_pos padeC₁_pos)
        nlinarith [padeC₁_pos, hc1d1]
      rw [hpoly]
      exact div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr ht.2) hfac)
        (mul_pos ht.1 (sq_pos_of_pos (padeC₁_mul_add_padeD₁_pos ht.1)))
  have hlog : Real.log z < padeApprox₁ z := by
    have hlt := hg1_mono ⟨hz0, hz1.le⟩ ⟨zero_lt_one, le_rfl⟩ hz1
    have h1 : Real.log 1 - padeApprox₁ 1 = 0 := by simp [padeApprox₁_apply]
    linarith
  rcases pade_denom_order hz0 (hz1.trans (one_lt_two.trans Real.exp_one_gt_two)) with
    ⟨h1pos, h12, h20⟩
  have hf12 : padeApprox₁ z < padeApprox₂ z := by
    rw [padeApprox₁_apply, padeApprox₂_apply, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_neg_left ((inv_lt_inv₀ (padeC₂_mul_add_padeD₂_pos hz0) h1pos).mpr h12)
      (sub_neg.mpr hz1)
  have hf20 : padeApprox₂ z < padeApprox₀ z := by
    rw [padeApprox₂_apply, padeApprox₀_apply, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_neg_left
      ((inv_lt_inv₀ (padeC₀_mul_add_padeD₀_pos z) (padeC₂_mul_add_padeD₂_pos hz0)).mpr h20)
      (sub_neg.mpr hz1)
  exact ⟨hlog, hf12, hf20⟩

private lemma hasDerivAt_rat_div_id {c d z : ℝ} (hz : 0 < z) (hc : 0 ≤ c) (hd : 0 < d) :
    HasDerivAt (fun t ↦ ((t - 1) / (c * t + d)) / t)
      ((-c * z ^ 2 + 2 * c * z + d) / (z * (c * z + d)) ^ 2) z := by
  have hcd : c * z + d ≠ 0 := (add_pos_of_nonneg_of_pos (mul_nonneg hc hz.le) hd).ne'
  have hden : z * (c * z + d) ≠ 0 := mul_ne_zero hz.ne' hcd
  have hden_d : HasDerivAt (fun t : ℝ ↦ t * (c * t + d)) (2 * c * z + d) z := by
    refine ((hasDerivAt_id z).mul (((hasDerivAt_id z).const_mul c).add_const d)).congr_deriv ?_
    simp only [id_eq]; ring
  have hdiv : HasDerivAt (fun t ↦ (t - 1) / (t * (c * t + d)))
      ((-c * z ^ 2 + 2 * c * z + d) / (z * (c * z + d)) ^ 2) z := by
    refine (((hasDerivAt_id z).sub_const 1).div hden_d hden).congr_deriv ?_
    simp only [id_eq]; ring
  exact hdiv.congr_of_eventuallyEq (.of_forall fun t ↦ by dsimp only; rw [div_div, mul_comm t])

private lemma continuousOn_rat_div_id {c d b : ℝ} (hc : 0 ≤ c) (hd : 0 < d) :
    ContinuousOn (fun t ↦ ((t - 1) / (c * t + d)) / t) (Set.Ioc 0 b) :=
  ((continuousOn_id.sub continuousOn_const).div
    ((continuousOn_const.mul continuousOn_id).add continuousOn_const) fun t (ht : t ∈ Set.Ioc 0 b) ↦
      (add_pos_of_nonneg_of_pos (mul_nonneg hc ht.1.le) hd).ne').div
    continuousOn_id fun _ (ht : _ ∈ Set.Ioc 0 b) ↦ ht.1.ne'

/-- $z \mapsto f_0(z) / z$ is strictly increasing on $(0, e]$. -/
theorem padeApprox₀_div_z_strictMonoOn :
    StrictMonoOn (fun z ↦ padeApprox₀ z / z) (Set.Ioc 0 (Real.exp 1)) := by
  simp_rw [padeApprox₀_def]
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (Real.exp 1))
    (continuousOn_rat_div_id (by rw [padeC₀_def]) padeD₀_pos) fun z hz ↦ ?_
  rw [interior_Ioc] at hz
  rw [(hasDerivAt_rat_div_id hz.1 (by rw [padeC₀_def]) padeD₀_pos).deriv]
  have hnum : 0 < -padeC₀ * z ^ 2 + 2 * padeC₀ * z + padeD₀ := by
    rw [padeC₀_def]; linarith [padeD₀_pos]
  exact div_pos hnum (sq_pos_of_pos (mul_pos hz.1 (padeC₀_mul_add_padeD₀_pos z)))

/-- $z \mapsto f_1(z) / z$ is strictly increasing on $(0, 1 + 1 / \sqrt{c_1}]$. -/
theorem padeApprox₁_div_z_strictMonoOn :
    StrictMonoOn (fun z ↦ padeApprox₁ z / z) (Set.Ioc 0 (1 + (Real.sqrt padeC₁)⁻¹)) := by
  simp_rw [padeApprox₁_def]
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (1 + (Real.sqrt padeC₁)⁻¹))
    (continuousOn_rat_div_id padeC₁_pos.le padeD₁_pos) fun z hz ↦ ?_
  rw [interior_Ioc] at hz
  rw [(hasDerivAt_rat_div_id hz.1 padeC₁_pos.le padeD₁_pos).deriv]
  have hsqrt_lt : Real.sqrt padeC₁ < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, padeC₁_def, one_pow, div_lt_one exp_sub_one_pos]; linarith
  have hinv_gt : 1 < (Real.sqrt padeC₁)⁻¹ :=
    (one_lt_inv₀ (Real.sqrt_pos.mpr padeC₁_pos)).mpr hsqrt_lt
  have habs : |z - 1| < (Real.sqrt padeC₁)⁻¹ := abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hsq : (z - 1) ^ 2 < padeC₁⁻¹ := by
    have h1 : (z - 1) ^ 2 < ((Real.sqrt padeC₁)⁻¹) ^ 2 := by
      simpa [sq_abs] using sq_lt_sq' (abs_lt.mp habs).1 (abs_lt.mp habs).2
    rwa [inv_pow, Real.sq_sqrt padeC₁_pos.le] at h1
  have hnum : 0 < -padeC₁ * z ^ 2 + 2 * padeC₁ * z + padeD₁ := by
    have h1 : padeC₁ * (z - 1) ^ 2 < 1 := by
      have h2 := mul_lt_mul_of_pos_left hsq padeC₁_pos
      rwa [mul_inv_cancel₀ padeC₁_pos.ne'] at h2
    linarith [padeC₁_add_padeD₁, show -padeC₁ * z ^ 2 + 2 * padeC₁ * z + padeD₁ =
      (padeC₁ + padeD₁) - padeC₁ * (z - 1) ^ 2 by ring]
  exact div_pos hnum (sq_pos_of_pos (mul_pos hz.1 (padeC₁_mul_add_padeD₁_pos hz.1)))

/-- $z \mapsto f_2(z) / z$ is strictly increasing on $(0, e]$. -/
theorem padeApprox₂_div_z_strictMonoOn :
    StrictMonoOn (fun z ↦ padeApprox₂ z / z) (Set.Ioc 0 (Real.exp 1)) := by
  simp_rw [padeApprox₂_def]
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (Real.exp 1))
    (continuousOn_rat_div_id padeC₂_pos.le padeD₂_pos) fun z hz ↦ ?_
  rw [interior_Ioc] at hz
  rw [(hasDerivAt_rat_div_id hz.1 padeC₂_pos.le padeD₂_pos).deriv]
  have hfac : -padeC₂ * z ^ 2 + 2 * padeC₂ * z + padeD₂ =
      padeC₂ * (Real.exp 1 - z) * (Real.exp 1 + z - 2) := by
    rw [padeC₂_def, padeD₂_eq]; field_simp [(Real.exp_pos 1).ne']; ring
  have hnum : 0 < -padeC₂ * z ^ 2 + 2 * padeC₂ * z + padeD₂ := by
    rw [hfac]
    exact mul_pos (mul_pos padeC₂_pos (sub_pos.mpr hz.2)) (by linarith [Real.exp_one_gt_two, hz.1])
  exact div_pos hnum (sq_pos_of_pos (mul_pos hz.1 (padeC₂_mul_add_padeD₂_pos hz.1)))

/-! ### Explicit Padé bounds `z₀`, `z₁`, `z₂` and proof of main bounds -/

/-- Explicit linear upper bound $z_0(Y) = \frac{1}{1 - (e - 1) Y}$. -/
noncomputable def padeLinearBound (Y : ℝ) : ℝ := 1 / (1 - (Real.exp 1 - 1) * Y)

/-- Explicit lower bound $z_1(Y) = \frac{1 - d_1 Y - \sqrt{(1 - d_1 Y)^2 - 4 c_1 Y}}{2 c_1 Y}$. -/
noncomputable def padeLowerBound (Y : ℝ) : ℝ :=
  (1 - padeD₁ * Y - Real.sqrt ((1 - padeD₁ * Y) ^ 2 - 4 * padeC₁ * Y)) / (2 * padeC₁ * Y)

/-- Explicit upper bound $z_2(Y) = \frac{1 - d_2 Y - \sqrt{(1 - d_2 Y)^2 - 4 c_2 Y}}{2 c_2 Y}$. -/
noncomputable def padeUpperBound (Y : ℝ) : ℝ :=
  (1 - padeD₂ * Y - Real.sqrt ((1 - padeD₂ * Y) ^ 2 - 4 * padeC₂ * Y)) / (2 * padeC₂ * Y)

/-- Definitional unfolding of `padeLinearBound`. -/
theorem padeLinearBound_def :
    padeLinearBound = fun Y ↦ 1 / (1 - (Real.exp 1 - 1) * Y) := by rfl
@[simp, grind =] theorem padeLinearBound_apply (Y : ℝ) :
    padeLinearBound Y = 1 / (1 - (Real.exp 1 - 1) * Y) := by rfl
/-- Definitional unfolding of `padeLowerBound`. -/
theorem padeLowerBound_def : padeLowerBound = fun Y ↦
    (1 - padeD₁ * Y - Real.sqrt ((1 - padeD₁ * Y) ^ 2 - 4 * padeC₁ * Y)) /
      (2 * padeC₁ * Y) := by rfl
@[simp, grind =] theorem padeLowerBound_apply (Y : ℝ) : padeLowerBound Y =
    (1 - padeD₁ * Y - Real.sqrt ((1 - padeD₁ * Y) ^ 2 - 4 * padeC₁ * Y)) /
      (2 * padeC₁ * Y) := by rfl
/-- Definitional unfolding of `padeUpperBound`. -/
theorem padeUpperBound_def : padeUpperBound = fun Y ↦
    (1 - padeD₂ * Y - Real.sqrt ((1 - padeD₂ * Y) ^ 2 - 4 * padeC₂ * Y)) /
      (2 * padeC₂ * Y) := by rfl
@[simp, grind =] theorem padeUpperBound_apply (Y : ℝ) : padeUpperBound Y =
    (1 - padeD₂ * Y - Real.sqrt ((1 - padeD₂ * Y) ^ 2 - 4 * padeC₂ * Y)) /
      (2 * padeC₂ * Y) := by rfl

private lemma one_sub_padeD₁_mul_exp_neg_one :
    1 - padeD₁ * Real.exp (-1) =
      (Real.exp 1 ^ 2 - Real.exp 1 - 1) / (Real.exp 1 * (Real.exp 1 - 1)) := by
  rw [padeD₁_eq, Real.exp_neg]; field_simp [(Real.exp_pos 1).ne', exp_sub_one_pos.ne']

private lemma one_sub_padeD₁_mul_exp_neg_one_pos : 0 < 1 - padeD₁ * Real.exp (-1) := by
  rw [one_sub_padeD₁_mul_exp_neg_one]
  exact div_pos (by nlinarith [Real.exp_one_gt_two]) (mul_pos (Real.exp_pos 1) exp_sub_one_pos)

private lemma one_sub_padeD₁_mul_pos {Y : ℝ} (hYe : Y < Real.exp (-1)) : 0 < 1 - padeD₁ * Y := by
  linarith [one_sub_padeD₁_mul_exp_neg_one_pos, mul_lt_mul_of_pos_left hYe padeD₁_pos]

private lemma one_sub_padeD₂_mul_pos {Y : ℝ} (hYe : Y < Real.exp (-1)) : 0 < 1 - padeD₂ * Y := by
  have h1 : padeD₂ * Y < padeD₂ * Real.exp (-1) := mul_lt_mul_of_pos_left hYe padeD₂_pos
  have h2 : padeD₂ * Real.exp (-1) = 1 - 2 * Real.exp (-1) := by
    rw [padeD₂_eq, Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']
  linarith [Real.exp_pos (-1)]

private lemma padeLowerBound_disc_gt_at_exp {Y : ℝ} (hYe : Y < Real.exp (-1)) :
    ((Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) / (Real.exp 1 * (Real.exp 1 - 1))) ^ 2 <
      (1 - padeD₁ * Y) ^ 2 - 4 * padeC₁ * Y := by
  have hat_e : (1 - padeD₁ * Real.exp (-1)) ^ 2 - 4 * padeC₁ * Real.exp (-1) =
      ((Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) / (Real.exp 1 * (Real.exp 1 - 1))) ^ 2 := by
    rw [padeC₁_def, padeD₁_eq, Real.exp_neg]
    field_simp [(Real.exp_pos 1).ne', exp_sub_one_pos.ne']; ring
  have h1dY_pos := one_sub_padeD₁_mul_exp_neg_one_pos
  have h1dY_lt : 1 - padeD₁ * Real.exp (-1) < 1 - padeD₁ * Y := by
    linarith [mul_lt_mul_of_pos_left hYe padeD₁_pos]
  have hsq : (1 - padeD₁ * Real.exp (-1)) ^ 2 < (1 - padeD₁ * Y) ^ 2 := by nlinarith
  have hlin : 4 * padeC₁ * Y < 4 * padeC₁ * Real.exp (-1) := by
    linarith [mul_lt_mul_of_pos_left hYe padeC₁_pos]
  rw [← hat_e]; exact sub_lt_sub hsq hlin

/-- Positivity of the discriminant in `padeLowerBound` for $Y < e^{-1}$. -/
theorem padeLowerBound_disc_pos {Y : ℝ} (hYe : Y < Real.exp (-1)) :
    0 < (1 - padeD₁ * Y) ^ 2 - 4 * padeC₁ * Y :=
  lt_of_le_of_lt (sq_nonneg _) (padeLowerBound_disc_gt_at_exp hYe)

/-- Positivity of the discriminant in `padeUpperBound` for $Y < e^{-1}$. -/
theorem padeUpperBound_disc_pos {Y : ℝ} (hYe : Y < Real.exp (-1)) :
    0 < (1 - padeD₂ * Y) ^ 2 - 4 * padeC₂ * Y := by
  have hfac : (1 - padeD₂ * Y) ^ 2 - 4 * padeC₂ * Y =
      (1 - Real.exp 1 * Y) * (1 - padeD₂ ^ 2 / Real.exp 1 * Y) := by
    rw [padeC₂_def, padeD₂_eq]; field_simp [(Real.exp_pos 1).ne']; ring
  have heY : 0 < 1 - Real.exp 1 * Y := by
    have h1 := mul_lt_mul_of_pos_left hYe (Real.exp_pos 1)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1; linarith
  have hdY : 0 < 1 - padeD₂ ^ 2 / Real.exp 1 * Y := by
    have hbound : padeD₂ ^ 2 / Real.exp 1 * Real.exp (-1) ≤ 1 := by
      rw [padeD₂_eq, Real.exp_neg]
      have hid : (Real.exp 1 - 2) ^ 2 / Real.exp 1 * (Real.exp 1)⁻¹ =
          (Real.exp 1 - 2) ^ 2 / Real.exp 1 ^ 2 := by field_simp [(Real.exp_pos 1).ne']
      rw [hid, div_le_one (sq_pos_of_pos (Real.exp_pos 1))]
      nlinarith [Real.exp_one_gt_two, exp_sub_two_sq_lt_one]
    linarith [mul_lt_mul_of_pos_left hYe (div_pos (sq_pos_of_pos padeD₂_pos) (Real.exp_pos 1))]
  rw [hfac]; exact mul_pos heY hdY

private lemma quad_root_rat {c d Y : ℝ} (hc : 0 < c) (hY : Y ≠ 0)
    (hΔ : 0 ≤ (1 - d * Y) ^ 2 - 4 * c * Y) (hpos : 0 < 1 - d * Y) :
    (1 - d * Y - Real.sqrt ((1 - d * Y) ^ 2 - 4 * c * Y)) / (2 * c * Y) =
      2 / (1 - d * Y + Real.sqrt ((1 - d * Y) ^ 2 - 4 * c * Y)) := by
  set Δ := (1 - d * Y) ^ 2 - 4 * c * Y
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hc.ne') hY)
    (by linarith [Real.sqrt_nonneg Δ])]
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
  linear_combination -hsq

private lemma one_lt_quad_root {c d Y : ℝ} (hc : 0 < c) (hd : 0 < d) (hY : 0 < Y)
    (hΔ : 0 ≤ (1 - d * Y) ^ 2 - 4 * c * Y) (hpos : 0 < 1 - d * Y) :
    1 < (1 - d * Y - Real.sqrt ((1 - d * Y) ^ 2 - 4 * c * Y)) / (2 * c * Y) := by
  rw [quad_root_rat hc hY.ne' hΔ hpos,
    one_lt_div (by linarith [Real.sqrt_nonneg ((1 - d * Y) ^ 2 - 4 * c * Y)])]
  have hsqrt : Real.sqrt ((1 - d * Y) ^ 2 - 4 * c * Y) < 1 + d * Y := by
    rw [Real.sqrt_lt' (by positivity)]
    have hdiff : (1 + d * Y) ^ 2 - ((1 - d * Y) ^ 2 - 4 * c * Y) = 4 * (c + d) * Y := by ring
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (add_pos hc hd)) hY]
  linarith

private lemma quad_root_rat_eq {c d Y : ℝ} (hc : 0 < c) (hd : 0 < d) (hY : 0 < Y)
    (hΔ : 0 ≤ (1 - d * Y) ^ 2 - 4 * c * Y) (hpos : 0 < 1 - d * Y) :
    let z := (1 - d * Y - Real.sqrt ((1 - d * Y) ^ 2 - 4 * c * Y)) / (2 * c * Y)
    ((z - 1) / (c * z + d)) / z = Y := by
  intro z
  have hz0 : 0 < z := zero_lt_one.trans (one_lt_quad_root hc hd hY hΔ hpos)
  have hlin : 1 - d * Y - 2 * c * Y * z = Real.sqrt ((1 - d * Y) ^ 2 - 4 * c * Y) := by
    dsimp only [z]; field_simp [hc.ne', hY.ne']; ring
  have hsq : (1 - d * Y - 2 * c * Y * z) ^ 2 = (1 - d * Y) ^ 2 - 4 * c * Y := by
    rw [hlin, Real.sq_sqrt hΔ]
  have hquad : 4 * c * Y * (c * Y * z ^ 2 - (1 - d * Y) * z + 1) = 0 := by linarith
  have hpoly : c * Y * z ^ 2 - (1 - d * Y) * z + 1 = 0 :=
    (mul_eq_zero.mp hquad).resolve_left (by positivity)
  have hid : z - 1 = Y * (z * (c * z + d)) := by linarith
  rw [hid]; field_simp [hz0.ne', (add_pos (mul_pos hc hz0) hd).ne']

/-- Strict lower bound `1 < padeLowerBound Y` for $0 < Y < e^{-1}$. -/
theorem one_lt_padeLowerBound {Y : ℝ} (hY0 : 0 < Y) (hYe : Y < Real.exp (-1)) :
    1 < padeLowerBound Y :=
  padeLowerBound_apply Y ▸ one_lt_quad_root padeC₁_pos padeD₁_pos hY0
    (padeLowerBound_disc_pos hYe).le (one_sub_padeD₁_mul_pos hYe)

/-- Strict upper bound `padeLowerBound Y < Real.exp 1` for $0 < Y < e^{-1}$. -/
theorem padeLowerBound_lt_exp {Y : ℝ} (hY0 : 0 < Y) (hYe : Y < Real.exp (-1)) :
    padeLowerBound Y < Real.exp 1 := by
  rw [padeLowerBound_apply, quad_root_rat padeC₁_pos hY0.ne'
    (padeLowerBound_disc_pos hYe).le (one_sub_padeD₁_mul_pos hYe)]
  set Δ := (1 - padeD₁ * Y) ^ 2 - 4 * padeC₁ * Y
  have h1dY_gt : (Real.exp 1 ^ 2 - Real.exp 1 - 1) / (Real.exp 1 * (Real.exp 1 - 1)) <
      1 - padeD₁ * Y := by
    rw [← one_sub_padeD₁_mul_exp_neg_one]; linarith [mul_lt_mul_of_pos_left hYe padeD₁_pos]
  have hsqrt_gt : (Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) / (Real.exp 1 * (Real.exp 1 - 1)) <
      Real.sqrt Δ := Real.lt_sqrt_of_sq_lt (padeLowerBound_disc_gt_at_exp hYe)
  have hsum_gt : 2 * (Real.exp 1 - 2) / (Real.exp 1 - 1) < 1 - padeD₁ * Y + Real.sqrt Δ := by
    have hid : 2 * (Real.exp 1 - 2) / (Real.exp 1 - 1) =
        (Real.exp 1 ^ 2 - Real.exp 1 - 1) / (Real.exp 1 * (Real.exp 1 - 1)) +
        (Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) / (Real.exp 1 * (Real.exp 1 - 1)) := by
      field_simp [(Real.exp_pos 1).ne', exp_sub_one_pos.ne']; ring
    linarith
  have hratio_lt : 2 / (1 - padeD₁ * Y + Real.sqrt Δ) < (Real.exp 1 - 1) / (Real.exp 1 - 2) := by
    have hnum_pos : 0 < 2 * (Real.exp 1 - 2) / (Real.exp 1 - 1) :=
      div_pos (mul_pos two_pos exp_sub_two_pos) exp_sub_one_pos
    have heq : (Real.exp 1 - 1) / (Real.exp 1 - 2) =
        2 / (2 * (Real.exp 1 - 2) / (Real.exp 1 - 1)) := by
      field_simp [exp_sub_one_pos.ne', exp_sub_two_pos.ne']
    rw [heq]; exact div_lt_div_of_pos_left two_pos hnum_pos hsum_gt
  refine hratio_lt.trans ?_
  rw [div_lt_iff₀ exp_sub_two_pos]; linarith [exp_sq_sub_three_exp_add_one_pos]

/-- Strict lower bound `1 < padeUpperBound Y` for $0 < Y < e^{-1}$. -/
theorem one_lt_padeUpperBound {Y : ℝ} (hY0 : 0 < Y) (hYe : Y < Real.exp (-1)) :
    1 < padeUpperBound Y :=
  padeUpperBound_apply Y ▸ one_lt_quad_root padeC₂_pos padeD₂_pos hY0
    (padeUpperBound_disc_pos hYe).le (one_sub_padeD₂_mul_pos hYe)

/-- Strict upper bound `padeUpperBound Y < Real.exp 1` for $0 < Y < e^{-1}$. -/
theorem padeUpperBound_lt_exp {Y : ℝ} (hY0 : 0 < Y) (hYe : Y < Real.exp (-1)) :
    padeUpperBound Y < Real.exp 1 := by
  rw [padeUpperBound_apply, quad_root_rat padeC₂_pos hY0.ne'
    (padeUpperBound_disc_pos hYe).le (one_sub_padeD₂_mul_pos hYe)]
  set Δ := (1 - padeD₂ * Y) ^ 2 - 4 * padeC₂ * Y
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr (padeUpperBound_disc_pos hYe)
  have h1dY_gt : 2 * Real.exp (-1) < 1 - padeD₂ * Y := by
    have h1 := mul_lt_mul_of_pos_left hYe padeD₂_pos
    have h2 : padeD₂ * Real.exp (-1) = 1 - 2 * Real.exp (-1) := by
      rw [padeD₂_eq, Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']
    linarith
  have hden_gt : 2 * Real.exp (-1) < 1 - padeD₂ * Y + Real.sqrt Δ := by linarith
  conv_rhs => rw [show Real.exp 1 = 2 / (2 * Real.exp (-1)) by
    rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']]
  exact div_lt_div_of_pos_left two_pos (mul_pos two_pos (Real.exp_pos (-1))) hden_gt

/-- Strict lower bound `1 < padeLinearBound Y` for $0 < Y < e^{-1}$. -/
theorem one_lt_padeLinearBound {Y : ℝ} (hY0 : 0 < Y) (hYe : Y < Real.exp (-1)) :
    1 < padeLinearBound Y := by
  rw [padeLinearBound_apply, one_lt_div]
  · linarith [mul_pos exp_sub_one_pos hY0]
  · have h1 := mul_lt_mul_of_pos_left hYe exp_sub_one_pos
    have h2 : (Real.exp 1 - 1) * Real.exp (-1) = 1 - Real.exp (-1) := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']
    linarith [Real.exp_pos (-1)]

/-- Strict upper bound `padeLinearBound Y < Real.exp 1` for $Y < e^{-1}$. -/
theorem padeLinearBound_lt_exp {Y : ℝ} (hYe : Y < Real.exp (-1)) :
    padeLinearBound Y < Real.exp 1 := by
  rw [padeLinearBound_apply]
  have h1 := mul_lt_mul_of_pos_left hYe exp_sub_one_pos
  have h2 : (Real.exp 1 - 1) * Real.exp (-1) = 1 - Real.exp (-1) := by
    rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']
  have hden_gt : Real.exp (-1) < 1 - (Real.exp 1 - 1) * Y := by linarith
  conv_rhs => rw [show Real.exp 1 = 1 / Real.exp (-1) by rw [Real.exp_neg, one_div, inv_inv]]
  exact div_lt_div_of_pos_left zero_lt_one (Real.exp_pos (-1)) hden_gt

/-- Padé equation $f_0(z_0(Y)) / z_0(Y) = Y$ for $0 < Y < e^{-1}$. -/
theorem padeApprox₀_padeLinearBound_div {Y : ℝ} (hY0 : 0 < Y) (hYe : Y < Real.exp (-1)) :
    padeApprox₀ (padeLinearBound Y) / padeLinearBound Y = Y := by
  have hz0 : 0 < padeLinearBound Y := zero_lt_one.trans (one_lt_padeLinearBound hY0 hYe)
  have h1 : (padeLinearBound Y)⁻¹ = 1 - (Real.exp 1 - 1) * Y := by
    rw [padeLinearBound_apply, one_div, inv_inv]
  rw [padeApprox₀_apply, padeC₀_def, zero_mul, zero_add, padeD₀_eq]
  have hid : (padeLinearBound Y - 1) / (Real.exp 1 - 1) / padeLinearBound Y =
      (1 - (padeLinearBound Y)⁻¹) / (Real.exp 1 - 1) := by
    field_simp [hz0.ne', exp_sub_one_pos.ne']
  rw [hid, h1]; field_simp [exp_sub_one_pos.ne']; ring

/-- Padé equation $f_1(z_1(Y)) / z_1(Y) = Y$ for $0 < Y < e^{-1}$. -/
theorem padeApprox₁_padeLowerBound_div {Y : ℝ} (hY0 : 0 < Y) (hYe : Y < Real.exp (-1)) :
    padeApprox₁ (padeLowerBound Y) / padeLowerBound Y = Y := by
  rw [padeApprox₁_def, padeLowerBound_apply]
  exact quad_root_rat_eq padeC₁_pos padeD₁_pos hY0
    (padeLowerBound_disc_pos hYe).le (one_sub_padeD₁_mul_pos hYe)

/-- Padé equation $f_2(z_2(Y)) / z_2(Y) = Y$ for $0 < Y < e^{-1}$. -/
theorem padeApprox₂_padeUpperBound_div {Y : ℝ} (hY0 : 0 < Y) (hYe : Y < Real.exp (-1)) :
    padeApprox₂ (padeUpperBound Y) / padeUpperBound Y = Y := by
  rw [padeApprox₂_def, padeUpperBound_apply]
  exact quad_root_rat_eq padeC₂_pos padeD₂_pos hY0
    (padeUpperBound_disc_pos hYe).le (one_sub_padeD₂_mul_pos hYe)

/-- Strict inequality $z_1(y e^{-y}) < z(y)$ for $y > 1$. -/
theorem padeLowerBound_lt_invIntegralFactor {y : ℝ} (hy : 1 < y) :
    padeLowerBound (y * Real.exp (-y)) < invIntegralFactor y := by
  set Y := y * Real.exp (-y)
  have hY0 := mul_exp_neg_pos hy
  have hYe := mul_exp_neg_lt_exp_neg_one hy
  have hz₁1 := one_lt_padeLowerBound hY0 hYe
  have hz₁e := padeLowerBound_lt_exp hY0 hYe
  have hZ_lt : logSubFn (padeLowerBound Y) < logSubFn (invIntegralFactor y) := by
    rw [logSubFn_invIntegralFactor hy, logSubFn_apply]
    have hlt := div_lt_div_of_pos_right (padeApprox_ineq_Ioo hz₁1 hz₁e).2.2 (zero_lt_one.trans hz₁1)
    rwa [padeApprox₁_padeLowerBound_div hY0 hYe] at hlt
  exact (strictMonoOn_logSubFn.lt_iff_lt ⟨hz₁1.le, hz₁e.le⟩
    ⟨(one_lt_invIntegralFactor hy).le, (invIntegralFactor_lt_exp hy).le⟩).mp hZ_lt

/-- Strict inequality $z(y) < z_2(y e^{-y})$ for $y > 1$. -/
theorem invIntegralFactor_lt_padeUpperBound {y : ℝ} (hy : 1 < y) :
    invIntegralFactor y < padeUpperBound (y * Real.exp (-y)) := by
  set Y := y * Real.exp (-y)
  have hY0 := mul_exp_neg_pos hy
  have hYe := mul_exp_neg_lt_exp_neg_one hy
  have hz₂1 := one_lt_padeUpperBound hY0 hYe
  have hz₂e := padeUpperBound_lt_exp hY0 hYe
  have hZ_lt : logSubFn (invIntegralFactor y) < logSubFn (padeUpperBound Y) := by
    rw [logSubFn_invIntegralFactor hy, logSubFn_apply]
    have hlt := div_lt_div_of_pos_right (padeApprox_ineq_Ioo hz₂1 hz₂e).2.1 (zero_lt_one.trans hz₂1)
    rwa [padeApprox₂_padeUpperBound_div hY0 hYe] at hlt
  exact (strictMonoOn_logSubFn.lt_iff_lt
    ⟨(one_lt_invIntegralFactor hy).le, (invIntegralFactor_lt_exp hy).le⟩
    ⟨hz₂1.le, hz₂e.le⟩).mp hZ_lt

/-- Strict inequality $z_2(Y) < z_0(Y)$ for $0 < Y < e^{-1}$. -/
theorem padeUpperBound_lt_padeLinearBound {Y : ℝ} (hY0 : 0 < Y) (hYe : Y < Real.exp (-1)) :
    padeUpperBound Y < padeLinearBound Y := by
  have hz₂1 := one_lt_padeUpperBound hY0 hYe
  have hz₂e := padeUpperBound_lt_exp hY0 hYe
  have hz₀1 := one_lt_padeLinearBound hY0 hYe
  have hz₀e := padeLinearBound_lt_exp hYe
  have hq_lt : padeApprox₀ (padeUpperBound Y) / padeUpperBound Y <
      padeApprox₀ (padeLinearBound Y) / padeLinearBound Y := by
    have hlt := div_lt_div_of_pos_right (padeApprox_ineq_Ioo hz₂1 hz₂e).1 (zero_lt_one.trans hz₂1)
    have h2 := padeApprox₂_padeUpperBound_div hY0 hYe
    have h0 := padeApprox₀_padeLinearBound_div hY0 hYe
    linarith
  exact (padeApprox₀_div_z_strictMonoOn.lt_iff_lt
    ⟨zero_lt_one.trans hz₂1, hz₂e.le⟩ ⟨zero_lt_one.trans hz₀1, hz₀e.le⟩).mp hq_lt

/-- Main two-sided Padé bounds for the Lotka-Volterra integral factor:
for $y > 1$ and $Y = y e^{-y}$, $1 < z_1(Y) < z(y) < z_2(Y) < z_0(Y) < e$. -/
theorem invIntegralFactor_bounds {y : ℝ} (hy : 1 < y) :
    let Y := y * Real.exp (-y)
    1 < padeLowerBound Y ∧ padeLowerBound Y < invIntegralFactor y ∧
    invIntegralFactor y < padeUpperBound Y ∧ padeUpperBound Y < padeLinearBound Y ∧
    padeLinearBound Y < Real.exp 1 := by
  intro Y
  have hY0 := mul_exp_neg_pos hy; have hYe := mul_exp_neg_lt_exp_neg_one hy
  exact ⟨one_lt_padeLowerBound hY0 hYe, padeLowerBound_lt_invIntegralFactor hy,
    invIntegralFactor_lt_padeUpperBound hy, padeUpperBound_lt_padeLinearBound hY0 hYe,
    padeLinearBound_lt_exp hYe⟩


end Papers.arxiv_2311_03069

end
