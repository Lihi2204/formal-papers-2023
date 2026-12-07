module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirong Chen, Yi C. Huang, Shaozhen Xu, "On
   the bilinear estimate of Ozawa and Rogers for the one-dimensional Klein-Gordon equation and
   some related lower Jacobian estimates", arXiv:2305.12339, https://arxiv.org/abs/2305.12339v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SelbergIntegral.ChordalMetric
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2305_12339.JacobianEstimates

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Bounded
import Papers.arxiv_2305_12339.ElementaryInequalities

/-!
# Remarks on Lower Jacobian Estimates and Complex Extensions

This module formalizes Remarks 6.2–6.5 in Section 6 of Chen, Huang, and Xu
(`arXiv:2305.12339`):
1. Remark 6.2: non-sharpness of the constant $2^{\alpha - 1}$ in  for all
   interior exponents $\alpha \in (1, 2)$, demonstrated explicitly at $\alpha = 3/2$ where
   $\sigma_{3/2}(\xi_1, \xi_2) \leq J(\xi_1, \xi_2)$ on $\mathbb{R}$ and $\mathbb{R}^*$, and
   extended via interpolation to all $\alpha \in (1, 2)$ with constant
   $\max(1, 2^{2\alpha - 3}) < 2^{\alpha - 1}$.
2. Remark 6.3: extension of the $\alpha = 2$ estimate $\sigma_2(z_1, z_2) \leq 2 J(z_1, z_2)$
   to $\mathbb{C}$ and to $\widehat{\mathbb{C}} = \mathrm{OnePoint}\,\mathbb{C}$ via
   `Complex.onePointChordalDist` (including radial, directional, and `cobounded ℂ` bounds at
   $\infty$).
3. Remark 6.4: sharpness of the constants $1$ at $\alpha = 1$ (as $\xi \to 0^+$) and $2$ at
   $\alpha = 2$ (along $(\xi_1, \xi_2) = (R, R^2)$ as $R \to +\infty$).
4. Remark 6.5: divergence of $\sigma_\alpha(\xi_1, \xi_2) / J(\xi_1, \xi_2) \to +\infty$ as
   $\xi_2 \to \xi_1$ for every $\xi_1 \in \mathbb{R}$ and $\alpha < 1$, showing necessity of
   $\alpha \geq 1$.

## Main declarations

* `Papers.arxiv_2305_12339.kgJacobianComplex`,
  `Papers.arxiv_2305_12339.kgJacobianComplex_ofReal`:
  complex radial Jacobian difference $J_{\mathbb{C}}(z_1, z_2)$ and its restriction to $\mathbb{R}$.
* `Papers.arxiv_2305_12339.deformedChordalDistReal_three_halves_le`,
  `Papers.arxiv_2305_12339.deformedChordalDistEReal_three_halves_le`,
  `Papers.arxiv_2305_12339.lower_jacobian_constant_not_sharp_three_halves`,
  `Papers.arxiv_2305_12339.deformedChordalDistEReal_le_of_mem_Ioo`,
  `Papers.arxiv_2305_12339.lower_jacobian_constant_not_sharp_of_mem_Ioo`: Remark 6.2
  sharpening at $\alpha = 3/2$ and non-sharpness of $2^{\alpha - 1}$ for all $\alpha \in (1, 2)$.
* `Papers.arxiv_2305_12339.lower_jacobian_alpha_two_complex`,
  `Papers.arxiv_2305_12339.lower_jacobian_alpha_two_onePoint_infty_radial`,
  `Papers.arxiv_2305_12339.lower_jacobian_alpha_two_onePoint_infty_dir`,
  `Papers.arxiv_2305_12339.tendsto_chordalDistComplex_cobounded`,
  `Papers.arxiv_2305_12339.lower_jacobian_alpha_two_onePoint_infty`,
  `Papers.arxiv_2305_12339.onePointUnitVec`,
  `Papers.arxiv_2305_12339.kgJacobianOnePoint`,
  `Papers.arxiv_2305_12339.lower_jacobian_alpha_two_onePoint`: Remark 6.3 extension to
  $\mathbb{C}$ and $\widehat{\mathbb{C}}$ using `Complex.onePointChordalDist`.
* `Papers.arxiv_2305_12339.lower_jacobian_sharp_alpha_one`,
  `Papers.arxiv_2305_12339.lower_jacobian_sharp_alpha_two`,
  `Papers.arxiv_2305_12339.lower_jacobian_sharp_alpha_two_lt`: Remark 6.4 sharpness limits and
  existential sharpness of constant $2$.
* `Papers.arxiv_2305_12339.tendsto_deformedChordalDistReal_div_kgJacobianReal_nhdsGT_zero`,
  `Papers.arxiv_2305_12339.tendsto_deformedChordalDistReal_div_kgJacobianReal_nhdsNE`,
  `Papers.arxiv_2305_12339.lower_jacobian_fails_lt_one`: Remark 6.5 necessity of $\alpha \geq 1$.

## Source correspondence

* `main.tex` (`arXiv:2305.12339`, Section 6 ):
  * Remark 6.2: `deformedChordalDistReal_three_halves_le`,
    `deformedChordalDistEReal_three_halves_le`, `lower_jacobian_constant_not_sharp_three_halves`,
    `deformedChordalDistEReal_le_of_mem_Ioo`, `lower_jacobian_constant_not_sharp_of_mem_Ioo`
  * Remark 6.3: `kgJacobianComplex`, `kgJacobianComplex_ofReal`, `lower_jacobian_alpha_two_complex`,
    `lower_jacobian_alpha_two_onePoint_infty_radial`,
    `lower_jacobian_alpha_two_onePoint_infty_dir`, `tendsto_chordalDistComplex_cobounded`,
    `lower_jacobian_alpha_two_onePoint_infty`, `onePointUnitVec`, `kgJacobianOnePoint`,
    `lower_jacobian_alpha_two_onePoint`
  * Remark 6.4: `lower_jacobian_sharp_alpha_one`, `lower_jacobian_sharp_alpha_two`,
    `lower_jacobian_sharp_alpha_two_lt`
  * Remark 6.5: `tendsto_deformedChordalDistReal_div_kgJacobianReal_nhdsGT_zero`,
    `tendsto_deformedChordalDistReal_div_kgJacobianReal_nhdsNE`, `lower_jacobian_fails_lt_one`
-/

@[expose] public section

noncomputable section

open Real Filter Topology Set Bornology
open scoped OnePoint

namespace Papers.arxiv_2305_12339

/-- The complex radial Jacobian difference
$J_{\mathbb{C}}(z_1, z_2) = \|z_1 / \sqrt{1 + \|z_1\|^2} - z_2 / \sqrt{1 + \|z_2\|^2}\|$. -/
def kgJacobianComplex (z₁ z₂ : ℂ) : ℝ :=
  ‖(1 / Real.sqrt (1 + ‖z₁‖ ^ 2) : ℝ) • z₁ - (1 / Real.sqrt (1 + ‖z₂‖ ^ 2) : ℝ) • z₂‖

/-- Definitional unfolding of `kgJacobianComplex`. -/
theorem kgJacobianComplex_def (z₁ z₂ : ℂ) :
    kgJacobianComplex z₁ z₂ =
      ‖(1 / Real.sqrt (1 + ‖z₁‖ ^ 2) : ℝ) • z₁ -
        (1 / Real.sqrt (1 + ‖z₂‖ ^ 2) : ℝ) • z₂‖ := rfl

/-- Restriction of `kgJacobianComplex` to real frequencies agrees with `kgJacobianReal`. -/
@[simp]
theorem kgJacobianComplex_ofReal (ξ₁ ξ₂ : ℝ) :
    kgJacobianComplex (ξ₁ : ℂ) (ξ₂ : ℂ) = kgJacobianReal ξ₁ ξ₂ := by
  rw [kgJacobianComplex_def, kgJacobianReal_def, unitSlope_def, unitSlope_def]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.real_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, one_div_mul_eq_div]

/-- **Remark 6.2 (Interior sharpening at $\alpha = 3/2$ on $\mathbb{R}$)**:
$\sigma_{3/2}(\xi_1, \xi_2) \leq J(\xi_1, \xi_2)$ for all $\xi_1, \xi_2 \in \mathbb{R}$. -/
theorem deformedChordalDistReal_three_halves_le (ξ₁ ξ₂ : ℝ) :
    deformedChordalDistReal ((3 : ℝ) / 2) ξ₁ ξ₂ ≤ kgJacobianReal ξ₁ ξ₂ := by
  by_cases heq : ξ₁ = ξ₂
  · subst heq
    simp [deformedChordalDistReal_self]
  rcases le_total (ξ₁ * ξ₂) 0 with hopp | hsame
  · rw [deformedChordalDistReal_interpolation (by norm_num) (by norm_num)]
    have h1 : deformedChordalDistReal 1 ξ₁ ξ₂ ^ (2 - (3 : ℝ) / 2) ≤
        kgJacobianReal ξ₁ ξ₂ ^ (2 - (3 : ℝ) / 2) :=
      Real.rpow_le_rpow (deformedChordalDistReal_nonneg 1 ξ₁ ξ₂)
        (deformedChordalDistReal_one_le ξ₁ ξ₂) (by norm_num)
    have h2 : deformedChordalDistReal 2 ξ₁ ξ₂ ^ ((3 : ℝ) / 2 - 1) ≤
        kgJacobianReal ξ₁ ξ₂ ^ ((3 : ℝ) / 2 - 1) :=
      Real.rpow_le_rpow (deformedChordalDistReal_nonneg 2 ξ₁ ξ₂)
        (deformedChordalDistReal_two_le_of_opp_sign hopp) (by norm_num)
    have hJ : 0 ≤ kgJacobianReal ξ₁ ξ₂ := kgJacobianReal_nonneg ξ₁ ξ₂
    calc
      deformedChordalDistReal 1 ξ₁ ξ₂ ^ (2 - (3 : ℝ) / 2) *
          deformedChordalDistReal 2 ξ₁ ξ₂ ^ ((3 : ℝ) / 2 - 1)
        ≤ kgJacobianReal ξ₁ ξ₂ ^ (2 - (3 : ℝ) / 2) *
            kgJacobianReal ξ₁ ξ₂ ^ ((3 : ℝ) / 2 - 1) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg (deformedChordalDistReal_nonneg 2 ξ₁ ξ₂) _)
            (Real.rpow_nonneg hJ _)
      _ = kgJacobianReal ξ₁ ξ₂ ^ ((2 - (3 : ℝ) / 2) + ((3 : ℝ) / 2 - 1)) := by
          rw [← Real.rpow_add_of_nonneg hJ (by norm_num) (by norm_num)]
      _ = kgJacobianReal ξ₁ ξ₂ := by norm_num
  · set u := Real.sqrt (1 + ξ₁ ^ 2)
    set v := Real.sqrt (1 + ξ₂ ^ 2)
    set p := u * v
    have hu_pos : 0 < u := sqrt_one_add_sq_pos ξ₁
    have hv_pos : 0 < v := sqrt_one_add_sq_pos ξ₂
    have hp_pos : 0 < p := mul_pos hu_pos hv_pos
    have hu_sq : u ^ 2 = 1 + ξ₁ ^ 2 := Real.sq_sqrt (one_add_sq_pos ξ₁).le
    have hv_sq : v ^ 2 = 1 + ξ₂ ^ 2 := Real.sq_sqrt (one_add_sq_pos ξ₂).le
    have hp_sq : p ^ 2 = (1 + ξ₁ ^ 2) * (1 + ξ₂ ^ 2) := by rw [mul_pow, hu_sq, hv_sq]
    have hp_sub_sq : p ^ 2 - (1 + ξ₁ * ξ₂) ^ 2 = (ξ₁ - ξ₂) ^ 2 := by
      linear_combination hp_sq
    have hdiff_pos : 0 < (ξ₁ - ξ₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr heq)
    have h1xy_lt_p : 1 + ξ₁ * ξ₂ < p := by
      have hsq : (1 + ξ₁ * ξ₂) ^ 2 < p ^ 2 := by linarith
      exact (abs_lt_of_sq_lt_sq' hsq hp_pos.le).2
    set a := p - 1 - ξ₁ * ξ₂
    set b := p + 1 + ξ₁ * ξ₂
    set c := p + 1 - ξ₁ * ξ₂
    have ha_pos : 0 < a := by dsimp [a]; linarith
    have hb_le : b ≤ 2 * p := by dsimp [b]; linarith
    have hb_nonneg : 0 ≤ b := by dsimp [b]; linarith
    have hc_nonneg : 0 ≤ c := by dsimp [c]; linarith
    have hdiff_fac : (ξ₁ - ξ₂) ^ 2 = a * b := by
      dsimp [a, b]
      linear_combination -hp_sub_sq
    have hjac_fac : (ξ₁ * v - ξ₂ * u) ^ 2 = a * c := by
      dsimp [a, c, p]
      linear_combination ξ₁ ^ 2 * hv_sq + ξ₂ ^ 2 * hu_sq - hp_sq
    have hsig_pow4 : deformedChordalDistReal ((3 : ℝ) / 2) ξ₁ ξ₂ ^ 4 =
        ((ξ₁ - ξ₂) ^ 2) ^ 3 / p ^ 7 := by
      rw [deformedChordalDistReal_def, div_pow, ← Real.rpow_mul_natCast (abs_nonneg _), mul_pow]
      have hnum : |ξ₁ - ξ₂| ^ (((3 : ℝ) / 2) * (4 : ℕ)) = ((ξ₁ - ξ₂) ^ 2) ^ 3 := by
        rw [show ((3 : ℝ) / 2) * (4 : ℕ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs]
      have hden1 : ((1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 + ((3 : ℝ) / 2) / 4)) ^ (4 : ℕ) = u ^ 7 := by
        rw [← hu_sq, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le,
          ← Real.rpow_mul_natCast hu_pos.le,
          show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2 + ((3 : ℝ) / 2) / 4) * (4 : ℕ) = ((7 : ℕ) : ℝ) by
            norm_num,
          Real.rpow_natCast]
      have hden2 : ((1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 2 + ((3 : ℝ) / 2) / 4)) ^ (4 : ℕ) = v ^ 7 := by
        rw [← hv_sq, ← Real.rpow_natCast v 2, ← Real.rpow_mul hv_pos.le,
          ← Real.rpow_mul_natCast hv_pos.le,
          show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2 + ((3 : ℝ) / 2) / 4) * (4 : ℕ) = ((7 : ℕ) : ℝ) by
            norm_num,
          Real.rpow_natCast]
      rw [hnum, hden1, hden2, ← mul_pow]
    have hjac_pow4 : kgJacobianReal ξ₁ ξ₂ ^ 4 = ((ξ₁ * v - ξ₂ * u) ^ 2) ^ 2 / p ^ 4 := by
      rw [kgJacobianReal_def, unitSlope_def, unitSlope_def]
      change |ξ₁ / u - ξ₂ / v| ^ 4 = ((ξ₁ * v - ξ₂ * u) ^ 2) ^ 2 / p ^ 4
      rw [div_sub_div _ _ hu_pos.ne' hv_pos.ne', mul_comm u ξ₂, abs_div, abs_of_pos hp_pos,
        div_pow, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs]
    have hquad : 8 * a ≤ c ^ 2 := by
      dsimp [a, c]
      nlinarith [sq_nonneg (p - ξ₁ * ξ₂ - 3)]
    have hb3 : b ^ 3 ≤ 8 * p ^ 3 := by
      calc
        b ^ 3 ≤ (2 * p) ^ 3 := pow_le_pow_left₀ hb_nonneg hb_le 3
        _ = 8 * p ^ 3 := by ring
    have hpow4_le : deformedChordalDistReal ((3 : ℝ) / 2) ξ₁ ξ₂ ^ 4 ≤
        kgJacobianReal ξ₁ ξ₂ ^ 4 := by
      rw [hsig_pow4, hjac_pow4, hdiff_fac, hjac_fac,
        div_le_div_iff₀ (pow_pos hp_pos 7) (pow_pos hp_pos 4)]
      calc
        ((a * b) ^ 3) * p ^ 4 = (a ^ 3 * b ^ 3) * p ^ 4 := by ring
        _ ≤ (a ^ 3 * (8 * p ^ 3)) * p ^ 4 := by gcongr
        _ = a ^ 2 * (8 * a) * p ^ 7 := by ring
        _ ≤ a ^ 2 * c ^ 2 * p ^ 7 := by gcongr
        _ = ((a * c) ^ 2) * p ^ 7 := by ring
    exact (pow_le_pow_iff_left₀ (deformedChordalDistReal_nonneg _ _ _)
      (kgJacobianReal_nonneg _ _) (by norm_num : 4 ≠ 0)).mp hpow4_le

/-- **Remark 6.2 (Interior sharpening at $\alpha = 3/2$ on $\mathbb{R}^*$)**:
$\sigma_{3/2}(\xi_1, \xi_2) \leq J(\xi_1, \xi_2)$ for all $\xi_1, \xi_2 \in \mathbb{R}^*$. -/
theorem deformedChordalDistEReal_three_halves_le (ξ₁ ξ₂ : EReal) :
    deformedChordalDistEReal ((3 : ℝ) / 2) ξ₁ ξ₂ ≤ kgJacobianEReal ξ₁ ξ₂ := by
  have hexp : (1 : ℝ) - ((3 : ℝ) / 2) / 2 ≠ 0 := by norm_num
  have hzero : ∀ a b : EReal, unitCosEReal a = 0 ∨ unitCosEReal b = 0 →
      deformedChordalDistEReal ((3 : ℝ) / 2) a b ≤ kgJacobianEReal a b := by
    intro a b hab
    have hprod : unitCosEReal a * unitCosEReal b = 0 := by
      rcases hab with ha | hb
      · simp [ha]
      · simp [hb]
    rw [deformedChordalDistEReal_def, hprod, Real.zero_rpow hexp, mul_zero]
    exact abs_nonneg _
  induction ξ₁ using EReal.rec <;> induction ξ₂ using EReal.rec
  · exact hzero _ _ (Or.inl unitCosEReal_bot)
  · exact hzero _ _ (Or.inl unitCosEReal_bot)
  · exact hzero _ _ (Or.inl unitCosEReal_bot)
  · exact hzero _ _ (Or.inr unitCosEReal_bot)
  · rw [deformedChordalDistEReal_coe, kgJacobianEReal_coe]
    exact deformedChordalDistReal_three_halves_le _ _
  · exact hzero _ _ (Or.inr unitCosEReal_top)
  · exact hzero _ _ (Or.inl unitCosEReal_top)
  · exact hzero _ _ (Or.inl unitCosEReal_top)
  · exact hzero _ _ (Or.inl unitCosEReal_top)

/-- **Remark 6.2 (Non-sharpness of $2^{\alpha - 1}$ for $\alpha = 3/2$)**:
There exists $C < 2^{3/2 - 1}$ (namely $C = 1$) such that
$\sigma_{3/2}(\xi_1, \xi_2) \leq C J(\xi_1, \xi_2)$ for all $\xi_1, \xi_2 \in \mathbb{R}^*$. -/
theorem lower_jacobian_constant_not_sharp_three_halves :
    ∃ C : ℝ, C < 2 ^ ((3 : ℝ) / 2 - 1) ∧
      ∀ ξ₁ ξ₂ : EReal,
        deformedChordalDistEReal ((3 : ℝ) / 2) ξ₁ ξ₂ ≤ C * kgJacobianEReal ξ₁ ξ₂ := by
  refine ⟨1, Real.one_lt_rpow (by norm_num) (by norm_num), fun ξ₁ ξ₂ ↦ ?_⟩
  rw [one_mul]
  exact deformedChordalDistEReal_three_halves_le ξ₁ ξ₂

/-- **Remark 6.2 (Sharpened interior bound on $\mathbb{R}^*$)**:
For every $\alpha \in (1, 2)$ and $\xi_1, \xi_2 \in \mathbb{R}^*$,
$\sigma_\alpha(\xi_1, \xi_2) \leq \max(1, 2^{2\alpha - 3}) J(\xi_1, \xi_2)$. -/
theorem deformedChordalDistEReal_le_of_mem_Ioo {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (ξ₁ ξ₂ : EReal) :
    deformedChordalDistEReal α ξ₁ ξ₂ ≤ max 1 (2 ^ (2 * α - 3)) * kgJacobianEReal ξ₁ ξ₂ := by
  have hχ : 0 ≤ chordalDistEReal ξ₁ ξ₂ := chordalDistEReal_nonneg ξ₁ ξ₂
  have hcos_nonneg : ∀ ξ : EReal, 0 ≤ unitCosEReal ξ := fun ξ ↦ by
    induction ξ using EReal.rec <;> simp
  have hcos : 0 ≤ unitCosEReal ξ₁ * unitCosEReal ξ₂ :=
    mul_nonneg (hcos_nonneg ξ₁) (hcos_nonneg ξ₂)
  have hJ : 0 ≤ kgJacobianEReal ξ₁ ξ₂ := kgJacobianEReal_nonneg ξ₁ ξ₂
  have h1 : deformedChordalDistEReal 1 ξ₁ ξ₂ ≤ kgJacobianEReal ξ₁ ξ₂ := by
    simpa using ozawa_rogers_lower_jacobian_ereal le_rfl (by norm_num) ξ₁ ξ₂
  have h32 : deformedChordalDistEReal ((3 : ℝ) / 2) ξ₁ ξ₂ ≤ kgJacobianEReal ξ₁ ξ₂ :=
    deformedChordalDistEReal_three_halves_le ξ₁ ξ₂
  have h2 : deformedChordalDistEReal 2 ξ₁ ξ₂ ≤ 2 * kgJacobianEReal ξ₁ ξ₂ := by
    have h := ozawa_rogers_lower_jacobian_ereal (by norm_num) le_rfl ξ₁ ξ₂
    norm_num at h
    exact h
  rcases le_total α ((3 : ℝ) / 2) with hle | hge
  · have hinterp : deformedChordalDistEReal α ξ₁ ξ₂ =
        deformedChordalDistEReal 1 ξ₁ ξ₂ ^ (3 - 2 * α) *
          deformedChordalDistEReal ((3 : ℝ) / 2) ξ₁ ξ₂ ^ (2 * α - 2) := by
      rw [deformedChordalDistEReal_def, deformedChordalDistEReal_def, deformedChordalDistEReal_def,
        Real.mul_rpow (Real.rpow_nonneg hχ _) (Real.rpow_nonneg hcos _),
        Real.mul_rpow (Real.rpow_nonneg hχ _) (Real.rpow_nonneg hcos _),
        ← Real.rpow_mul hχ, ← Real.rpow_mul hcos, ← Real.rpow_mul hχ, ← Real.rpow_mul hcos,
        show chordalDistEReal ξ₁ ξ₂ ^ (1 * (3 - 2 * α)) *
              (unitCosEReal ξ₁ * unitCosEReal ξ₂) ^ ((1 - 1 / 2) * (3 - 2 * α)) *
              (chordalDistEReal ξ₁ ξ₂ ^ ((3 : ℝ) / 2 * (2 * α - 2)) *
                (unitCosEReal ξ₁ * unitCosEReal ξ₂) ^ ((1 - 3 / 2 / 2) * (2 * α - 2))) =
            (chordalDistEReal ξ₁ ξ₂ ^ (1 * (3 - 2 * α)) *
                chordalDistEReal ξ₁ ξ₂ ^ ((3 : ℝ) / 2 * (2 * α - 2))) *
              ((unitCosEReal ξ₁ * unitCosEReal ξ₂) ^ ((1 - 1 / 2) * (3 - 2 * α)) *
                (unitCosEReal ξ₁ * unitCosEReal ξ₂) ^ ((1 - 3 / 2 / 2) * (2 * α - 2))) by
          ring,
        ← Real.rpow_add_of_nonneg hχ (by linarith) (by linarith),
        ← Real.rpow_add_of_nonneg hcos (by linarith) (by linarith),
        show 1 * (3 - 2 * α) + (3 : ℝ) / 2 * (2 * α - 2) = α by ring,
        show (1 - 1 / 2) * (3 - 2 * α) + (1 - 3 / 2 / 2) * (2 * α - 2) = 1 - α / 2 by ring]
    have hbound : deformedChordalDistEReal α ξ₁ ξ₂ ≤ kgJacobianEReal ξ₁ ξ₂ := by
      rw [hinterp]
      calc deformedChordalDistEReal 1 ξ₁ ξ₂ ^ (3 - 2 * α) *
            deformedChordalDistEReal ((3 : ℝ) / 2) ξ₁ ξ₂ ^ (2 * α - 2)
          ≤ kgJacobianEReal ξ₁ ξ₂ ^ (3 - 2 * α) * kgJacobianEReal ξ₁ ξ₂ ^ (2 * α - 2) :=
            mul_le_mul
              (Real.rpow_le_rpow (deformedChordalDistEReal_nonneg _ _ _) h1 (by linarith))
              (Real.rpow_le_rpow (deformedChordalDistEReal_nonneg _ _ _) h32 (by linarith))
              (Real.rpow_nonneg (deformedChordalDistEReal_nonneg _ _ _) _)
              (Real.rpow_nonneg hJ _)
        _ = kgJacobianEReal ξ₁ ξ₂ ^ ((3 - 2 * α) + (2 * α - 2)) := by
            rw [← Real.rpow_add_of_nonneg hJ (by linarith) (by linarith)]
        _ = kgJacobianEReal ξ₁ ξ₂ := by
            rw [show (3 - 2 * α) + (2 * α - 2) = 1 by ring, Real.rpow_one]
    exact hbound.trans (le_mul_of_one_le_left hJ (le_max_left _ _))
  · have hinterp : deformedChordalDistEReal α ξ₁ ξ₂ =
        deformedChordalDistEReal ((3 : ℝ) / 2) ξ₁ ξ₂ ^ (4 - 2 * α) *
          deformedChordalDistEReal 2 ξ₁ ξ₂ ^ (2 * α - 3) := by
      rw [deformedChordalDistEReal_def, deformedChordalDistEReal_def, deformedChordalDistEReal_def,
        Real.mul_rpow (Real.rpow_nonneg hχ _) (Real.rpow_nonneg hcos _),
        Real.mul_rpow (Real.rpow_nonneg hχ _) (Real.rpow_nonneg hcos _),
        ← Real.rpow_mul hχ, ← Real.rpow_mul hcos, ← Real.rpow_mul hχ, ← Real.rpow_mul hcos,
        show chordalDistEReal ξ₁ ξ₂ ^ ((3 : ℝ) / 2 * (4 - 2 * α)) *
              (unitCosEReal ξ₁ * unitCosEReal ξ₂) ^ ((1 - 3 / 2 / 2) * (4 - 2 * α)) *
              (chordalDistEReal ξ₁ ξ₂ ^ (2 * (2 * α - 3)) *
                (unitCosEReal ξ₁ * unitCosEReal ξ₂) ^ ((1 - 2 / 2) * (2 * α - 3))) =
            (chordalDistEReal ξ₁ ξ₂ ^ ((3 : ℝ) / 2 * (4 - 2 * α)) *
                chordalDistEReal ξ₁ ξ₂ ^ (2 * (2 * α - 3))) *
              ((unitCosEReal ξ₁ * unitCosEReal ξ₂) ^ ((1 - 3 / 2 / 2) * (4 - 2 * α)) *
                (unitCosEReal ξ₁ * unitCosEReal ξ₂) ^ ((1 - 2 / 2) * (2 * α - 3))) by
          ring,
        ← Real.rpow_add_of_nonneg hχ (by linarith) (by linarith),
        ← Real.rpow_add_of_nonneg hcos (by linarith) (by linarith),
        show (3 : ℝ) / 2 * (4 - 2 * α) + 2 * (2 * α - 3) = α by ring,
        show (1 - 3 / 2 / 2) * (4 - 2 * α) + (1 - 2 / 2) * (2 * α - 3) = 1 - α / 2 by ring]
    have hbound : deformedChordalDistEReal α ξ₁ ξ₂ ≤ 2 ^ (2 * α - 3) * kgJacobianEReal ξ₁ ξ₂ := by
      rw [hinterp]
      calc deformedChordalDistEReal ((3 : ℝ) / 2) ξ₁ ξ₂ ^ (4 - 2 * α) *
            deformedChordalDistEReal 2 ξ₁ ξ₂ ^ (2 * α - 3)
          ≤ kgJacobianEReal ξ₁ ξ₂ ^ (4 - 2 * α) * (2 * kgJacobianEReal ξ₁ ξ₂) ^ (2 * α - 3) :=
            mul_le_mul
              (Real.rpow_le_rpow (deformedChordalDistEReal_nonneg _ _ _) h32 (by linarith))
              (Real.rpow_le_rpow (deformedChordalDistEReal_nonneg _ _ _) h2 (by linarith))
              (Real.rpow_nonneg (deformedChordalDistEReal_nonneg _ _ _) _)
              (Real.rpow_nonneg hJ _)
        _ = 2 ^ (2 * α - 3) *
              (kgJacobianEReal ξ₁ ξ₂ ^ (4 - 2 * α) * kgJacobianEReal ξ₁ ξ₂ ^ (2 * α - 3)) := by
            rw [Real.mul_rpow two_pos.le hJ]; ring
        _ = 2 ^ (2 * α - 3) * kgJacobianEReal ξ₁ ξ₂ ^ ((4 - 2 * α) + (2 * α - 3)) := by
            rw [← Real.rpow_add_of_nonneg hJ (by linarith) (by linarith)]
        _ = 2 ^ (2 * α - 3) * kgJacobianEReal ξ₁ ξ₂ := by
            rw [show (4 - 2 * α) + (2 * α - 3) = 1 by ring, Real.rpow_one]
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hJ)

/-- **Remark 6.2 (Full interior non-sharpness of $2^{\alpha - 1}$ for $\alpha \in (1, 2)$)**:
For every $\alpha \in (1, 2)$, there exists $C < 2^{\alpha - 1}$ such that
$\sigma_\alpha(\xi_1, \xi_2) \leq C J(\xi_1, \xi_2)$ for all $\xi_1, \xi_2 \in \mathbb{R}^*$. -/
theorem lower_jacobian_constant_not_sharp_of_mem_Ioo {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    ∃ C : ℝ, C < 2 ^ (α - 1) ∧
      ∀ ξ₁ ξ₂ : EReal, deformedChordalDistEReal α ξ₁ ξ₂ ≤ C * kgJacobianEReal ξ₁ ξ₂ := by
  refine ⟨max 1 (2 ^ (2 * α - 3)), max_lt (Real.one_lt_rpow (by norm_num) (by linarith)) ?_,
    deformedChordalDistEReal_le_of_mem_Ioo hα₁ hα₂⟩
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

/-- **Remark 6.3**: extension of the $\alpha = 2$ estimate $\sigma_2(z_1, z_2) \leq 2 J(z_1, z_2)$
from $\mathbb{R}$ to $\mathbb{C}$. -/
theorem lower_jacobian_alpha_two_complex (z₁ z₂ : ℂ) :
    Complex.onePointChordalDist (z₁ : OnePoint ℂ) (z₂ : OnePoint ℂ) ^ 2 ≤
      2 * kgJacobianComplex z₁ z₂ := by
  have hJ_nonneg : 0 ≤ kgJacobianComplex z₁ z₂ := norm_nonneg _
  rw [← sq_le_sq₀ (sq_nonneg _) (mul_nonneg two_pos.le hJ_nonneg)]
  set a := ‖z₁‖
  set b := ‖z₂‖
  set s₁ := Real.sqrt (1 + a ^ 2)
  set s₂ := Real.sqrt (1 + b ^ 2)
  have hs₁ : 0 < s₁ := sqrt_one_add_sq_pos a
  have hs₂ : 0 < s₂ := sqrt_one_add_sq_pos b
  have hsq₂ : s₂ ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (one_add_sq_pos b).le
  have hchi_sq : Complex.onePointChordalDist (z₁ : OnePoint ℂ) (z₂ : OnePoint ℂ) ^ 2 =
      ‖z₁ - z₂‖ ^ 2 / (s₁ ^ 2 * s₂ ^ 2) := by
    rw [Complex.chordalDist_coe_coe, div_pow, mul_pow]
  have hJ_sq : kgJacobianComplex z₁ z₂ ^ 2 =
      (a ^ 2 * s₂ ^ 2 + b ^ 2 * s₁ ^ 2 - 2 * s₁ * s₂ * Complex.re (z₁ * starRingEnd ℂ z₂)) /
        (s₁ ^ 2 * s₂ ^ 2) := by
    unfold kgJacobianComplex
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    have hn1 : Complex.normSq ((1 / s₁ : ℝ) • z₁) = a ^ 2 / s₁ ^ 2 := by
      dsimp only [a]
      rw [Complex.normSq_eq_norm_sq, norm_smul, Real.norm_of_nonneg (by positivity),
        one_div, inv_mul_eq_div, div_pow]
    have hn2 : Complex.normSq ((1 / s₂ : ℝ) • z₂) = b ^ 2 / s₂ ^ 2 := by
      dsimp only [b]
      rw [Complex.normSq_eq_norm_sq, norm_smul, Real.norm_of_nonneg (by positivity),
        one_div, inv_mul_eq_div, div_pow]
    have hre_cross : (((1 / s₁ : ℝ) • z₁) * starRingEnd ℂ ((1 / s₂ : ℝ) • z₂)).re =
        Complex.re (z₁ * starRingEnd ℂ z₂) / (s₁ * s₂) := by
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.conj_re, Complex.conj_im]
      field_simp [hs₁.ne', hs₂.ne']
    rw [hn1, hn2, hre_cross]
    field_simp [hs₁.ne', hs₂.ne']
  have hnorm_sub : ‖z₁ - z₂‖ ^ 2 =
      a ^ 2 + b ^ 2 - 2 * Complex.re (z₁ * starRingEnd ℂ z₂) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
  set t := Complex.re (z₁ * starRingEnd ℂ z₂)
  have ht_le : t ≤ a * b := by
    calc
      t ≤ ‖z₁ * starRingEnd ℂ z₂‖ := Complex.re_le_norm _
      _ = a * b := by rw [norm_mul, Complex.norm_conj]
  have ht_ge : -(a * b) ≤ t := by
    have h := Complex.re_le_norm (-(z₁ * starRingEnd ℂ z₂))
    rw [Complex.neg_re, norm_neg, norm_mul, Complex.norm_conj] at h
    linarith
  have hP : ∀ u : ℝ,
      (a - u) ^ 4 ≤ 4 * (a ^ 2 * (1 + u ^ 2) + u ^ 2 * s₁ ^ 2 -
        2 * s₁ * Real.sqrt (1 + u ^ 2) * (a * u)) * (s₁ ^ 2 * (1 + u ^ 2)) := fun u ↦ by
    have hu : chordalDistReal a u ^ 2 ≤ 2 * kgJacobianReal a u := by
      rw [← deformedChordalDistReal_two]
      exact deformedChordalDistReal_two_le a u
    set su := Real.sqrt (1 + u ^ 2)
    have hsu : 0 < su := sqrt_one_add_sq_pos u
    have husq : su ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (one_add_sq_pos u).le
    have hsq := pow_le_pow_left₀ (sq_nonneg _) hu 2
    rw [chordalDistReal_def, kgJacobianReal_def, unitSlope_def, unitSlope_def] at hsq
    change ((|a - u| / (s₁ * su)) ^ 2) ^ 2 ≤ (2 * |a / s₁ - u / su|) ^ 2 at hsq
    rw [div_pow, sq_abs, mul_pow, div_sub_div _ _ hs₁.ne' hsu.ne', abs_div,
      abs_of_pos (mul_pos hs₁ hsu), mul_pow, div_pow, div_pow, sq_abs] at hsq
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (pow_pos (mul_pos hs₁ hsu) 2)] at hsq
    have hsq' : (a - u) ^ 4 * (s₁ ^ 2 * su ^ 2) ≤
        (4 * (a ^ 2 * su ^ 2 + u ^ 2 * s₁ ^ 2 - 2 * s₁ * su * (a * u)) * (s₁ ^ 2 * su ^ 2)) *
          (s₁ ^ 2 * su ^ 2) := by linear_combination hsq
    simpa only [husq] using le_of_mul_le_mul_right hsq' (mul_pos (pow_pos hs₁ 2) (pow_pos hsu 2))
  have hP1 : (a - b) ^ 4 ≤ 4 * (a ^ 2 * s₂ ^ 2 + b ^ 2 * s₁ ^ 2 - 2 * s₁ * s₂ * (a * b)) *
      (s₁ ^ 2 * s₂ ^ 2) := by
    simpa only [hsq₂] using hP b
  have hP2 : (a + b) ^ 4 ≤ 4 * (a ^ 2 * s₂ ^ 2 + b ^ 2 * s₁ ^ 2 - 2 * s₁ * s₂ * (-(a * b))) *
      (s₁ ^ 2 * s₂ ^ 2) := by
    simpa only [sub_neg_eq_add, neg_sq, mul_neg, hsq₂] using hP (-b)
  rw [hchi_sq, hnorm_sub, div_pow]
  conv_rhs => rw [mul_pow, hJ_sq]
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (mul_pos (pow_pos hs₁ 2) (pow_pos hs₂ 2))]
  have hs_prod_pos : 0 < s₁ ^ 2 * s₂ ^ 2 := by positivity
  have hgoal_red : (a ^ 2 + b ^ 2 - 2 * t) ^ 2 ≤
      4 * (a ^ 2 * s₂ ^ 2 + b ^ 2 * s₁ ^ 2 - 2 * s₁ * s₂ * t) * (s₁ ^ 2 * s₂ ^ 2) := by
    by_cases hab : a * b = 0
    · have ht0 : t = 0 := by linarith
      rw [ht0]
      rw [hab] at hP1
      have hsimp : (a - b) ^ 4 = (a ^ 2 + b ^ 2 - 2 * 0) ^ 2 := by
        rcases mul_eq_zero.mp hab with h0 | h0 <;> rw [h0] <;> ring
      linarith
    · have hab_pos : 0 < a * b :=
        lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hab)
      have hconv1 : 0 ≤ a * b + t := by linarith
      have hconv2 : 0 ≤ a * b - t := by linarith
      have hconc : (a * b + t) * (a - b) ^ 4 + (a * b - t) * (a + b) ^ 4 -
          2 * (a * b) * (a ^ 2 + b ^ 2 - 2 * t) ^ 2 =
          8 * (a * b) * (a * b - t) * (a * b + t) := by ring
      have hlin_rhs : (a * b + t) * (4 * (a ^ 2 * s₂ ^ 2 + b ^ 2 * s₁ ^ 2 - 2 * s₁ * s₂ * (a * b)) *
            (s₁ ^ 2 * s₂ ^ 2)) +
          (a * b - t) * (4 * (a ^ 2 * s₂ ^ 2 + b ^ 2 * s₁ ^ 2 - 2 * s₁ * s₂ * (-(a * b))) *
            (s₁ ^ 2 * s₂ ^ 2)) =
          2 * (a * b) * (4 * (a ^ 2 * s₂ ^ 2 + b ^ 2 * s₁ ^ 2 - 2 * s₁ * s₂ * t) *
            (s₁ ^ 2 * s₂ ^ 2)) := by ring
      have hcomb : (a * b + t) * (a - b) ^ 4 + (a * b - t) * (a + b) ^ 4 ≤
          2 * (a * b) * (4 * (a ^ 2 * s₂ ^ 2 + b ^ 2 * s₁ ^ 2 - 2 * s₁ * s₂ * t) *
            (s₁ ^ 2 * s₂ ^ 2)) := by
        rw [← hlin_rhs]
        exact add_le_add
          (mul_le_mul_of_nonneg_left hP1 hconv1) (mul_le_mul_of_nonneg_left hP2 hconv2)
      have hdiff_nonneg : 0 ≤ 8 * (a * b) * (a * b - t) * (a * b + t) := by positivity
      nlinarith
  have hmul := mul_le_mul_of_nonneg_right hgoal_red hs_prod_pos.le
  nlinarith

/-- **Remark 6.3 (Radial bound at $\infty \in \widehat{\mathbb{C}}$)**:
For every $z \in \mathbb{C}$,
$\chi(z, \infty)^2 \leq 2 (1 - \|z\| / \sqrt{1 + \|z\|^2})$. -/
theorem lower_jacobian_alpha_two_onePoint_infty_radial (z : ℂ) :
    Complex.onePointChordalDist (z : OnePoint ℂ) ∞ ^ 2 ≤
      2 * (1 - ‖z‖ / Real.sqrt (1 + ‖z‖ ^ 2)) := by
  have hs : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := sqrt_one_add_sq_pos ‖z‖
  have hsq : Real.sqrt (1 + ‖z‖ ^ 2) ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (one_add_sq_pos ‖z‖).le
  have hlt : ‖z‖ < Real.sqrt (1 + ‖z‖ ^ 2) :=
    lt_of_le_of_lt (le_abs_self _) (abs_lt_sqrt_one_add_sq ‖z‖)
  have h1 : 0 < Real.sqrt (1 + ‖z‖ ^ 2) - ‖z‖ := by linarith
  have h2 : Real.sqrt (1 + ‖z‖ ^ 2) + ‖z‖ < 2 * Real.sqrt (1 + ‖z‖ ^ 2) := by linarith
  have hprod : (Real.sqrt (1 + ‖z‖ ^ 2) - ‖z‖) * (Real.sqrt (1 + ‖z‖ ^ 2) + ‖z‖) = 1 := by
    linear_combination hsq
  have hmul : 1 < 2 * (1 - ‖z‖ / Real.sqrt (1 + ‖z‖ ^ 2)) * (1 + ‖z‖ ^ 2) := by
    have hrew : 2 * (1 - ‖z‖ / Real.sqrt (1 + ‖z‖ ^ 2)) * (1 + ‖z‖ ^ 2) =
        (Real.sqrt (1 + ‖z‖ ^ 2) - ‖z‖) * (2 * Real.sqrt (1 + ‖z‖ ^ 2)) := by
      field_simp [hs.ne']
      nlinarith [hsq]
    calc
      (1 : ℝ) = (Real.sqrt (1 + ‖z‖ ^ 2) - ‖z‖) * (Real.sqrt (1 + ‖z‖ ^ 2) + ‖z‖) := hprod.symm
      _ < (Real.sqrt (1 + ‖z‖ ^ 2) - ‖z‖) * (2 * Real.sqrt (1 + ‖z‖ ^ 2)) :=
          mul_lt_mul_of_pos_left h2 h1
      _ = 2 * (1 - ‖z‖ / Real.sqrt (1 + ‖z‖ ^ 2)) * (1 + ‖z‖ ^ 2) := hrew.symm
  rw [Complex.chordalDist_coe_infty, div_pow, one_pow, hsq, div_le_iff₀ (one_add_sq_pos ‖z‖)]
  exact hmul.le

/-- **Remark 6.3 (Directional bound at $\infty \in \widehat{\mathbb{C}}$)**:
For every $z \in \mathbb{C}$ and unit direction $u \in \mathbb{C}$ ($\|u\| = 1$),
$\chi(z, \infty)^2 \leq 2 \|z / \sqrt{1 + \|z\|^2} - u\|$. -/
theorem lower_jacobian_alpha_two_onePoint_infty_dir (z u : ℂ) (hu : ‖u‖ = 1) :
    Complex.onePointChordalDist (z : OnePoint ℂ) ∞ ^ 2 ≤
      2 * ‖(1 / Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) • z - u‖ := by
  have hs : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := sqrt_one_add_sq_pos ‖z‖
  have hrad := lower_jacobian_alpha_two_onePoint_infty_radial z
  have hnorm : ‖(1 / Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) • z‖ = ‖z‖ / Real.sqrt (1 + ‖z‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
  have htri : 1 - ‖z‖ / Real.sqrt (1 + ‖z‖ ^ 2) ≤
      ‖(1 / Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) • z - u‖ := by
    calc
      1 - ‖z‖ / Real.sqrt (1 + ‖z‖ ^ 2)
        = ‖u‖ - ‖(1 / Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) • z‖ := by rw [hu, hnorm]
      _ ≤ ‖u - (1 / Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) • z‖ := norm_sub_norm_le _ _
      _ = ‖(1 / Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) • z - u‖ := norm_sub_rev _ _
  linarith

private theorem tendsto_norm_cobounded_atTop :
    Tendsto (fun w : ℂ ↦ ‖w‖) (cobounded ℂ) atTop := by
  simpa [dist_zero_right] using Metric.tendsto_dist_right_cobounded_atTop (0 : ℂ)

/-- Limit consistency of `Complex.onePointChordalDist z w` as $w \to \infty$ in `cobounded ℂ`. -/
theorem tendsto_chordalDistComplex_cobounded (z : ℂ) :
    Tendsto (fun w : ℂ ↦ Complex.onePointChordalDist (z : OnePoint ℂ) (w : OnePoint ℂ))
      (cobounded ℂ) (𝓝 (Complex.onePointChordalDist (z : OnePoint ℂ) ∞)) := by
  have hinv_norm : Tendsto (fun w : ℂ ↦ ‖w‖⁻¹) (cobounded ℂ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
  have hev : ∀ᶠ w : ℂ in cobounded ℂ, 0 < ‖w‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (0 : ℝ))
  have hratio_num : Tendsto (fun w : ℂ ↦ ‖z - w‖ / ‖w‖) (cobounded ℂ) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun w : ℂ ↦ 1 - ‖z‖ * ‖w‖⁻¹) (h := fun w : ℂ ↦ 1 + ‖z‖ * ‖w‖⁻¹)
      (by simpa using tendsto_const_nhds.sub (hinv_norm.const_mul ‖z‖))
      (by simpa using tendsto_const_nhds.add (hinv_norm.const_mul ‖z‖)) ?_ ?_
    · filter_upwards [hev] with w hw
      have hsub : ‖w‖ - ‖z‖ ≤ ‖z - w‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le w z
      rw [← div_eq_mul_inv, ← div_self hw.ne', ← sub_div]
      exact div_le_div_of_nonneg_right hsub hw.le
    · filter_upwards [hev] with w hw
      have hadd : ‖z - w‖ ≤ ‖w‖ + ‖z‖ := by rw [add_comm]; exact norm_sub_le z w
      rw [← div_eq_mul_inv, ← div_self hw.ne', ← add_div]
      exact div_le_div_of_nonneg_right hadd hw.le
  have hratio_den : Tendsto (fun w : ℂ ↦ Real.sqrt (1 + ‖w‖ ^ 2) / ‖w‖) (cobounded ℂ) (𝓝 1) := by
    refine (by simpa using ((hinv_norm.pow 2).add_const 1).sqrt :
        Tendsto (fun w : ℂ ↦ Real.sqrt (‖w‖⁻¹ ^ 2 + 1)) (cobounded ℂ) (𝓝 1)).congr' ?_
    filter_upwards [hev] with w hw
    have hrew : 1 + ‖w‖ ^ 2 = ‖w‖ ^ 2 * (‖w‖⁻¹ ^ 2 + 1) := by field_simp [hw.ne']
    rw [hrew, Real.sqrt_mul (sq_nonneg ‖w‖), Real.sqrt_sq hw.le, mul_div_cancel_left₀ _ hw.ne']
  have hprod : Tendsto (fun w : ℂ ↦
      (1 / Real.sqrt (1 + ‖z‖ ^ 2)) * ((‖z - w‖ / ‖w‖) / (Real.sqrt (1 + ‖w‖ ^ 2) / ‖w‖)))
      (cobounded ℂ) (𝓝 (1 / Real.sqrt (1 + ‖z‖ ^ 2))) := by
    simpa using tendsto_const_nhds.mul (hratio_num.div hratio_den one_ne_zero)
  rw [Complex.chordalDist_coe_infty]
  refine hprod.congr' ?_
  filter_upwards [hev] with w hw
  have hsz : Real.sqrt (1 + ‖z‖ ^ 2) ≠ 0 := (sqrt_one_add_sq_pos ‖z‖).ne'
  rw [Complex.chordalDist_coe_coe]
  field_simp [hsz, hw.ne']

/-- **Remark 6.3 (Asymptotic bound at $\infty \in \widehat{\mathbb{C}}$)**:
For every $z \in \mathbb{C}$, `Complex.onePointChordalDist z ∞ ^ 2 ≤ 2 * kgJacobianComplex z w`
for all sufficiently large $w$ (`cobounded ℂ`). -/
theorem lower_jacobian_alpha_two_onePoint_infty (z : ℂ) :
    ∀ᶠ w in cobounded ℂ,
      Complex.onePointChordalDist (z : OnePoint ℂ) ∞ ^ 2 ≤ 2 * kgJacobianComplex z w := by
  have hs : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := sqrt_one_add_sq_pos ‖z‖
  have hsq : Real.sqrt (1 + ‖z‖ ^ 2) ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (one_add_sq_pos ‖z‖).le
  have hlt : ‖z‖ < Real.sqrt (1 + ‖z‖ ^ 2) :=
    lt_of_le_of_lt (le_abs_self _) (abs_lt_sqrt_one_add_sq ‖z‖)
  have h1 : 0 < Real.sqrt (1 + ‖z‖ ^ 2) - ‖z‖ := by linarith
  have h2 : Real.sqrt (1 + ‖z‖ ^ 2) + ‖z‖ < 2 * Real.sqrt (1 + ‖z‖ ^ 2) := by linarith
  have hprod : (Real.sqrt (1 + ‖z‖ ^ 2) - ‖z‖) * (Real.sqrt (1 + ‖z‖ ^ 2) + ‖z‖) = 1 := by
    linear_combination hsq
  have hstrict_mul : 1 < 2 * (1 - unitSlope ‖z‖) * (1 + ‖z‖ ^ 2) := by
    have hrew : 2 * (1 - unitSlope ‖z‖) * (1 + ‖z‖ ^ 2) =
        (Real.sqrt (1 + ‖z‖ ^ 2) - ‖z‖) * (2 * Real.sqrt (1 + ‖z‖ ^ 2)) := by
      rw [unitSlope_def]; field_simp [hs.ne']; nlinarith [hsq]
    calc
      (1 : ℝ) = (Real.sqrt (1 + ‖z‖ ^ 2) - ‖z‖) * (Real.sqrt (1 + ‖z‖ ^ 2) + ‖z‖) := hprod.symm
      _ < (Real.sqrt (1 + ‖z‖ ^ 2) - ‖z‖) * (2 * Real.sqrt (1 + ‖z‖ ^ 2)) :=
          mul_lt_mul_of_pos_left h2 h1
      _ = 2 * (1 - unitSlope ‖z‖) * (1 + ‖z‖ ^ 2) := hrew.symm
  have hstrict_div : 1 / (1 + ‖z‖ ^ 2) < 2 * (1 - unitSlope ‖z‖) := by
    rwa [div_lt_iff₀ (one_add_sq_pos ‖z‖)]
  have hJ_lim : Tendsto (fun w : ℂ ↦ 2 * (unitSlope ‖w‖ - unitSlope ‖z‖)) (cobounded ℂ)
      (𝓝 (2 * (1 - unitSlope ‖z‖))) :=
    ((tendsto_unitSlope_atTop.comp tendsto_norm_cobounded_atTop).sub tendsto_const_nhds).const_mul 2
  filter_upwards [hJ_lim.eventually (lt_mem_nhds hstrict_div)] with w hw
  have hlower : unitSlope ‖w‖ - unitSlope ‖z‖ ≤ kgJacobianComplex z w := by
    have hnw : ‖(1 / Real.sqrt (1 + ‖w‖ ^ 2) : ℝ) • w‖ = unitSlope ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), unitSlope_def, one_div_mul_eq_div]
    have hnz : ‖(1 / Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) • z‖ = unitSlope ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), unitSlope_def, one_div_mul_eq_div]
    calc
      unitSlope ‖w‖ - unitSlope ‖z‖
        = ‖(1 / Real.sqrt (1 + ‖w‖ ^ 2) : ℝ) • w‖ - ‖(1 / Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) • z‖ := by
            rw [hnw, hnz]
      _ ≤ ‖(1 / Real.sqrt (1 + ‖w‖ ^ 2) : ℝ) • w - (1 / Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) • z‖ :=
            norm_sub_norm_le _ _
      _ = kgJacobianComplex z w := norm_sub_rev _ _
  have hchi_sq : Complex.onePointChordalDist (z : OnePoint ℂ) ∞ ^ 2 = 1 / (1 + ‖z‖ ^ 2) := by
    rw [Complex.chordalDist_coe_infty, one_div, inv_pow, hsq, one_div]
  linarith

/-- Unit-sphere map on $\widehat{\mathbb{C}} = \mathrm{OnePoint}\,\mathbb{C}$ sending finite
$z \in \mathbb{C}$ to $z / \sqrt{1 + \|z\|^2}$ and $\infty$ to $u \in \mathbb{C}$. -/
def onePointUnitVec (u : ℂ) : OnePoint ℂ → ℂ
  | (z : ℂ) => (1 / Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) • z
  | ∞ => u

/-- Complex Jacobian difference on $\widehat{\mathbb{C}} = \mathrm{OnePoint}\,\mathbb{C}$ with
limit direction $u \in \mathbb{C}$ at $\infty$. -/
def kgJacobianOnePoint (u : ℂ) (w₁ w₂ : OnePoint ℂ) : ℝ :=
  ‖onePointUnitVec u w₁ - onePointUnitVec u w₂‖

@[simp]
theorem kgJacobianOnePoint_coe_coe (u z₁ z₂ : ℂ) :
    kgJacobianOnePoint u (z₁ : OnePoint ℂ) (z₂ : OnePoint ℂ) = kgJacobianComplex z₁ z₂ := rfl

@[simp]
theorem kgJacobianOnePoint_coe_infty (u z : ℂ) :
    kgJacobianOnePoint u (z : OnePoint ℂ) ∞ =
      ‖(1 / Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) • z - u‖ := rfl

@[simp]
theorem kgJacobianOnePoint_infty_coe (u z : ℂ) :
    kgJacobianOnePoint u ∞ (z : OnePoint ℂ) =
      ‖u - (1 / Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) • z‖ := rfl

@[simp]
theorem kgJacobianOnePoint_infty_infty (u : ℂ) :
    kgJacobianOnePoint u ∞ ∞ = 0 := by
  simp [kgJacobianOnePoint, onePointUnitVec]

/-- **Remark 6.3 (Global $\widehat{\mathbb{C}}$ extension for $\alpha = 2$)**:
For every unit direction $u \in \mathbb{C}$ ($\|u\| = 1$) at $\infty$ and all
$w_1, w_2 \in \widehat{\mathbb{C}} = \mathrm{OnePoint}\,\mathbb{C}$,
$\chi(w_1, w_2)^2 \leq 2 J_{\widehat{\mathbb{C}}, u}(w_1, w_2)$. -/
theorem lower_jacobian_alpha_two_onePoint (u : ℂ) (hu : ‖u‖ = 1) (w₁ w₂ : OnePoint ℂ) :
    Complex.onePointChordalDist w₁ w₂ ^ 2 ≤ 2 * kgJacobianOnePoint u w₁ w₂ := by
  induction w₁ using OnePoint.rec <;> induction w₂ using OnePoint.rec
  · simp [Complex.onePointChordalDist_self]
  · rw [Complex.onePointChordalDist_comm, kgJacobianOnePoint_infty_coe, norm_sub_rev]
    exact lower_jacobian_alpha_two_onePoint_infty_dir _ u hu
  · rw [kgJacobianOnePoint_coe_infty]
    exact lower_jacobian_alpha_two_onePoint_infty_dir _ u hu
  · rw [kgJacobianOnePoint_coe_coe]
    exact lower_jacobian_alpha_two_complex _ _

/-- **Remark 6.4 (Sharpness for $\alpha = 1$)**:
$\lim_{\xi \to 0^+} \sigma_1(0, \xi) / J(0, \xi) = 1$, so the constant $2^{1-1} = 1$ in
Lemma `lem:elem` is sharp. -/
theorem lower_jacobian_sharp_alpha_one :
    Tendsto (fun ξ : ℝ ↦ deformedChordalDistReal 1 0 ξ / kgJacobianReal 0 ξ) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-((1 : ℝ) / 4))) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun ξ : ℝ ↦ (1 + ξ ^ 2) ^ (-((1 : ℝ) / 4))) :=
      Continuous.rpow_const (by fun_prop) (fun ξ ↦ Or.inl (one_add_sq_pos ξ).ne')
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ (hξ : 0 < ξ)
  have hp : 0 < 1 + ξ ^ 2 := one_add_sq_pos ξ
  have hs : 0 < Real.sqrt (1 + ξ ^ 2) := sqrt_one_add_sq_pos ξ
  rw [deformedChordalDistReal_one, kgJacobianReal_def, unitSlope_def, unitSlope_def]
  simp only [zero_sub, abs_neg, abs_of_pos hξ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.sqrt_one, Real.one_rpow, zero_div, abs_div, abs_of_pos hs]
  have h34 : (1 + ξ ^ 2) ^ ((3 : ℝ) / 4) =
      Real.sqrt (1 + ξ ^ 2) * (1 + ξ ^ 2) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp]; norm_num
  rw [h34, Real.rpow_neg hp.le]
  have hp14 : (1 + ξ ^ 2) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  field_simp [hξ.ne', hs.ne', hp14]

/-- **Remark 6.4 (Sharpness for $\alpha = 2$)**:
Taking $\xi_1 = R$ and $\xi_2 = R^2$ as $R \to +\infty$,
$\lim_{R \to +\infty} \sigma_2(R, R^2) / J(R, R^2) = 2$, so the constant $2^{2-1} = 2$ in
Lemma `lem:elem` is sharp. -/
theorem lower_jacobian_sharp_alpha_two :
    Tendsto (fun R : ℝ ↦ deformedChordalDistReal 2 R (R ^ 2) / kgJacobianReal R (R ^ 2))
      atTop (𝓝 2) := by
  have hfac : Tendsto (fun R : ℝ ↦ (R - 1) / (R + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun R : ℝ ↦ (1 - R⁻¹) / (1 + R⁻¹)) atTop (𝓝 ((1 - 0) / (1 + 0))) :=
      (tendsto_const_nhds.sub tendsto_inv_atTop_zero).div
        (tendsto_const_nhds.add tendsto_inv_atTop_zero) (by norm_num)
    refine (by simpa using h1 : Tendsto (fun R : ℝ ↦ (1 - R⁻¹) / (1 + R⁻¹)) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp [hR.ne']
  have hprod : Tendsto (fun R : ℝ ↦ ((R - 1) / (R + 1)) * (unitSlope R + unitSlope (R ^ 2)))
      atTop (𝓝 2) := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hfac.mul
      (tendsto_unitSlope_atTop.add (tendsto_unitSlope_atTop.comp (tendsto_pow_atTop (by norm_num))))
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  have hR_pos : 0 < R := by linarith
  have hR2_gt : 1 < R ^ 2 := by nlinarith
  have hne1 : R ≠ R ^ 2 := by nlinarith
  have hne2 : R ≠ -(R ^ 2) := by nlinarith
  have hs1 : 0 < Real.sqrt (1 + R ^ 2) := sqrt_one_add_sq_pos R
  have hs2 : 0 < Real.sqrt (1 + (R ^ 2) ^ 2) := sqrt_one_add_sq_pos (R ^ 2)
  rw [deformedChordalDistReal_two, kgJacobianReal_eq_div hne1 hne2, chordalDistReal_def]
  have hplus_pos : 0 < R * Real.sqrt (1 + (R ^ 2) ^ 2) + R ^ 2 * Real.sqrt (1 + R ^ 2) := by
    positivity
  rw [abs_of_pos hplus_pos, abs_of_neg (show R - R ^ 2 < 0 by nlinarith), neg_sub,
    abs_of_neg (show R ^ 2 - (R ^ 2) ^ 2 < 0 by nlinarith), neg_sub,
    div_pow, mul_pow, Real.sq_sqrt (one_add_sq_pos R).le,
    Real.sq_sqrt (one_add_sq_pos (R ^ 2)).le,
    show R ^ 2 - R = R * (R - 1) by ring,
    show (R ^ 2) ^ 2 - R ^ 2 = R * (R - 1) * (R * (R + 1)) by ring]
  simp only [unitSlope_def]
  have hR1 : R - 1 ≠ 0 := by linarith
  have hRp1 : R + 1 ≠ 0 := by linarith
  field_simp [hR_pos.ne', hR1, hRp1, hs1.ne', hs2.ne']
  rw [Real.sq_sqrt (one_add_sq_pos R).le, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + R ^ 4)]

/-- **Remark 6.4 (Existential sharpness of constant `2` for $\alpha = 2$)**:
For every $C < 2$, there exist positive frequencies $0 < \xi_1 < \xi_2$ (in the same-sign
regime ) with $C J(\xi_1, \xi_2) < \sigma_2(\xi_1, \xi_2)$. -/
theorem lower_jacobian_sharp_alpha_two_lt {C : ℝ} (hC : C < 2) :
    ∃ ξ₁ ξ₂ : ℝ, 0 < ξ₁ ∧ ξ₁ < ξ₂ ∧
      C * kgJacobianReal ξ₁ ξ₂ < deformedChordalDistReal 2 ξ₁ ξ₂ := by
  have hmem : ∀ᶠ R : ℝ in atTop,
      1 < R ∧ C < deformedChordalDistReal 2 R (R ^ 2) / kgJacobianReal R (R ^ 2) :=
    (eventually_gt_atTop 1).and (lower_jacobian_sharp_alpha_two.eventually (lt_mem_nhds hC))
  obtain ⟨R, hR, hlt⟩ := hmem.exists
  have hJ_pos : 0 < kgJacobianReal R (R ^ 2) := kgJacobianReal_pos_iff.mpr (by nlinarith)
  refine ⟨R, R ^ 2, by linarith, by nlinarith, ?_⟩
  rwa [lt_div_iff₀ hJ_pos] at hlt

/-- **Remark 6.5 (Divergence of $\sigma_\alpha(0, \xi) / J(0, \xi)$ for $\alpha < 1$)**:
For every $\alpha < 1$, $\sigma_\alpha(0, \xi) / J(0, \xi) \to +\infty$ as $\xi \to 0^+$. -/
theorem tendsto_deformedChordalDistReal_div_kgJacobianReal_nhdsGT_zero {α : ℝ} (hα : α < 1) :
    Tendsto (fun ξ : ℝ ↦ deformedChordalDistReal α 0 ξ / kgJacobianReal 0 ξ) (𝓝[>] 0) atTop := by
  have hlim : Tendsto (fun t : ℝ ↦ t ^ (α - 1) * (1 + t ^ 2) ^ (-(α / 4))) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun t : ℝ ↦ t ^ (α - 1)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hα)
    have h2 : Tendsto (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(α / 4))) (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(α / 4))) :=
        Continuous.rpow_const (by fun_prop) (fun t ↦ Or.inl (one_add_sq_pos t).ne')
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hhalf : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 : ℝ) / 2 < (1 + t ^ 2) ^ (-(α / 4)) :=
      h2.eventually (lt_mem_nhds (by norm_num))
    refine Filter.tendsto_atTop_mono' _ ?_ (h1.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [self_mem_nhdsWithin, hhalf] with t (ht_pos : 0 < t) ht_gt
    exact mul_le_mul_of_nonneg_left ht_gt.le (Real.rpow_nonneg ht_pos.le _)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht_pos : 0 < t)
  have hp : 0 < 1 + t ^ 2 := one_add_sq_pos t
  have hs : 0 < Real.sqrt (1 + t ^ 2) := sqrt_one_add_sq_pos t
  have hJ : kgJacobianReal 0 t = t / Real.sqrt (1 + t ^ 2) := by
    rw [kgJacobianReal_def, unitSlope_def, unitSlope_def]
    simp only [zero_div, zero_sub, abs_neg, abs_div, abs_of_pos ht_pos, abs_of_pos hs]
  have hsig : deformedChordalDistReal α 0 t = t ^ α / (1 + t ^ 2) ^ ((1 : ℝ) / 2 + α / 4) := by
    rw [deformedChordalDistReal_def]
    simp [abs_of_pos ht_pos]
  have hpow_split : t ^ α = t * t ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add ht_pos, Real.rpow_one]
  have hden_split : (1 + t ^ 2) ^ ((1 : ℝ) / 2 + α / 4) =
      Real.sqrt (1 + t ^ 2) * (1 + t ^ 2) ^ (α / 4) := by
    rw [Real.rpow_add hp, Real.sqrt_eq_rpow]
  have hp4 : (1 + t ^ 2) ^ (α / 4) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  rw [hJ, hsig, hpow_split, hden_split, Real.rpow_neg hp.le]
  field_simp [ht_pos.ne', hs.ne', hp4]

/-- **Remark 6.5 (General-basepoint divergence of $\sigma_\alpha(\xi_1, \xi_2) / J(\xi_1, \xi_2)$
for $\alpha < 1$)**: for every $\alpha < 1$ and every basepoint $\xi_1 \in \mathbb{R}$,
$\sigma_\alpha(\xi_1, \xi_2) / J(\xi_1, \xi_2) \to +\infty$ as $\xi_2 \to \xi_1$. -/
theorem tendsto_deformedChordalDistReal_div_kgJacobianReal_nhdsNE {α : ℝ} (hα : α < 1) (ξ₁ : ℝ) :
    Tendsto (fun ξ₂ : ℝ ↦ deformedChordalDistReal α ξ₁ ξ₂ / kgJacobianReal ξ₁ ξ₂)
      (𝓝[≠] ξ₁) atTop := by
  have hdiff : Tendsto (fun ξ₂ : ℝ ↦ |ξ₁ - ξ₂|) (𝓝[≠] ξ₁) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun ξ₂ : ℝ ↦ |ξ₁ - ξ₂|) := by fun_prop
      simpa using (hcont.tendsto ξ₁).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ξ₂ (hξ₂ : ξ₂ ≠ ξ₁)
      exact abs_pos.mpr (sub_ne_zero.mpr hξ₂.symm)
  have hrpow : Tendsto (fun ξ₂ : ℝ ↦ |ξ₁ - ξ₂| ^ (α - 1)) (𝓝[≠] ξ₁) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hα)).comp hdiff
  have hslope : Tendsto (fun ξ₂ : ℝ ↦ |unitSlope ξ₂ - unitSlope ξ₁| / |ξ₂ - ξ₁|)
      (𝓝[≠] ξ₁) (𝓝 (1 / (1 + ξ₁ ^ 2) ^ ((3 : ℝ) / 2))) := by
    have hs : Tendsto (slope unitSlope ξ₁) (𝓝[≠] ξ₁) (𝓝 (1 / (1 + ξ₁ ^ 2) ^ ((3 : ℝ) / 2))) :=
      hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_unitSlope ξ₁)
    have hp1 : 0 ≤ 1 / (1 + ξ₁ ^ 2) ^ ((3 : ℝ) / 2) := by positivity
    simpa only [slope_def_field, abs_div, abs_of_nonneg hp1] using hs.abs
  have hderiv_pos : 0 < 1 / (1 + ξ₁ ^ 2) ^ ((3 : ℝ) / 2) := by positivity
  have hinv_slope : Tendsto (fun ξ₂ : ℝ ↦ (|unitSlope ξ₂ - unitSlope ξ₁| / |ξ₂ - ξ₁|)⁻¹)
      (𝓝[≠] ξ₁) (𝓝 ((1 / (1 + ξ₁ ^ 2) ^ ((3 : ℝ) / 2))⁻¹)) :=
    hslope.inv₀ hderiv_pos.ne'
  have hden_cont : Continuous (fun ξ₂ : ℝ ↦
      (1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 + α / 4) * (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 2 + α / 4)) := by
    refine Continuous.mul continuous_const ?_
    exact Continuous.rpow_const (by fun_prop) (fun x ↦ Or.inl (one_add_sq_pos x).ne')
  have hden_pos :
      0 < (1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 + α / 4) * (1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 + α / 4) := by
    positivity
  have hinv_den : Tendsto (fun ξ₂ : ℝ ↦
      ((1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 + α / 4) * (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 2 + α / 4))⁻¹)
      (𝓝[≠] ξ₁)
      (𝓝 (((1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 + α / 4) * (1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 + α / 4))⁻¹)) :=
    ((hden_cont.tendsto ξ₁).mono_left nhdsWithin_le_nhds).inv₀ hden_pos.ne'
  have htail : Tendsto (fun ξ₂ : ℝ ↦
      (|unitSlope ξ₂ - unitSlope ξ₁| / |ξ₂ - ξ₁|)⁻¹ *
        ((1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 + α / 4) * (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 2 + α / 4))⁻¹)
      (𝓝[≠] ξ₁)
      (𝓝 ((1 / (1 + ξ₁ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ *
        ((1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 + α / 4) * (1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 + α / 4))⁻¹)) :=
    hinv_slope.mul hinv_den
  have hprod : Tendsto (fun ξ₂ : ℝ ↦
      |ξ₁ - ξ₂| ^ (α - 1) *
        ((|unitSlope ξ₂ - unitSlope ξ₁| / |ξ₂ - ξ₁|)⁻¹ *
          ((1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 + α / 4) * (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 2 + α / 4))⁻¹))
      (𝓝[≠] ξ₁) atTop :=
    hrpow.atTop_mul_pos (mul_pos (inv_pos.mpr hderiv_pos) (inv_pos.mpr hden_pos)) htail
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ₂ (hξ₂ : ξ₂ ≠ ξ₁)
  have hd_pos : 0 < |ξ₁ - ξ₂| := abs_pos.mpr (sub_ne_zero.mpr hξ₂.symm)
  have hj_pos : 0 < |unitSlope ξ₂ - unitSlope ξ₁| :=
    abs_pos.mpr (sub_ne_zero.mpr (strictMono_unitSlope.injective.ne hξ₂))
  have hpow_split : |ξ₁ - ξ₂| ^ α = |ξ₁ - ξ₂| * |ξ₁ - ξ₂| ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add hd_pos, Real.rpow_one]
  have hden_ne :
      (1 + ξ₁ ^ 2) ^ ((1 : ℝ) / 2 + α / 4) * (1 + ξ₂ ^ 2) ^ ((1 : ℝ) / 2 + α / 4) ≠ 0 := by
    positivity
  rw [deformedChordalDistReal_def, kgJacobianReal_def, abs_sub_comm (unitSlope ξ₁) (unitSlope ξ₂),
    abs_sub_comm ξ₂ ξ₁, hpow_split]
  field_simp [hd_pos.ne', hj_pos.ne', hden_ne]

/-- **Remark 6.5 (Necessity of $\alpha \geq 1$)**:
For any $\alpha < 1$, any constant $C \in \mathbb{R}$, and any $\delta > 0$, there exist
$\xi_1 \neq \xi_2$ with $|\xi_1 - \xi_2| < \delta$ such that
$\sigma_\alpha(\xi_1, \xi_2) > C J(\xi_1, \xi_2)$. -/
theorem lower_jacobian_fails_lt_one {α : ℝ} (hα : α < 1) (C : ℝ) :
    ∀ δ : ℝ, 0 < δ → ∃ ξ₁ ξ₂ : ℝ, ξ₁ ≠ ξ₂ ∧ |ξ₁ - ξ₂| < δ ∧
      C * kgJacobianReal ξ₁ ξ₂ < deformedChordalDistReal α ξ₁ ξ₂ := by
  intro δ hδ
  have hlim := tendsto_deformedChordalDistReal_div_kgJacobianReal_nhdsGT_zero hα
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t ∈ Ioo 0 δ ∧ C < deformedChordalDistReal α 0 t / kgJacobianReal 0 t :=
    Filter.Eventually.and (Ioo_mem_nhdsGT hδ) (hlim.eventually (eventually_gt_atTop C))
  obtain ⟨t, ⟨ht0, htδ⟩, ht_gt⟩ := hmem.exists
  have hJ_pos : 0 < kgJacobianReal 0 t := kgJacobianReal_pos_iff.mpr ht0.ne
  have hlt : C * kgJacobianReal 0 t < deformedChordalDistReal α 0 t := by
    rwa [lt_div_iff₀ hJ_pos] at ht_gt
  refine ⟨0, t, ht0.ne, ?_, hlt⟩
  simpa [abs_of_pos ht0] using htδ

end Papers.arxiv_2305_12339
