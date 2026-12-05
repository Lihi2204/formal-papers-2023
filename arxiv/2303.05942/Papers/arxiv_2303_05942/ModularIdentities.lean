module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paavo Salminen, Christophe Vignat,
   "Probabilistic aspects of Jacobi theta functions", arXiv:2303.05942,
   https://arxiv.org/abs/2303.05942, DOI: https://doi.org/10.7146/math.scand.a-148416. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05942.ThetaDefs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Modular Identities for Jacobi Theta Functions

Analytic proofs of Jacobi's imaginary transformation formulas for $\theta_1, \theta_2, \theta_3,
\theta_4$ in lattice coordinates $(z \mid \tau)$ with $\mathrm{Im}\,\tau > 0$, their
positive-imaginary-axis trigonometric, hyperbolic, and shifted-Gaussian series forms at
$\tau = i t$ ($t > 0$), the $z$-derivative modular transformation of $\theta_1'(z \mid \tau)$ and
$\theta_1'(0 \mid \tau)$, the complex substitution deriving the fourth identity from the second,
and the zero-argument and rescaled lattice specializations, proved under standard Lean axioms via
`jacobiTheta₂_functional_equation`.

## Main declarations

* `Papers.«arxiv-2303.05942».theta1Tau_modular`, `theta2Tau_modular`, `theta3Tau_modular`,
  `theta4Tau_modular`: lattice-parameter modular identities for $\theta_1$–$\theta_4$.
* `Papers.«arxiv-2303.05942».theta1DerivTau_modular`, `theta1DerivTau_zero_modular`: modular
  transformation of $\theta_1'(z \mid \tau)$ and $\theta_1'(0 \mid \tau)$.
* `Papers.«arxiv-2303.05942».sinh_I_mul_eq`, `theta2_eq_tsum_cos`: hyperbolic-trigonometric bridge
  and two-sided cosine-series representation of $\theta_2(z, q)$.
* `Papers.«arxiv-2303.05942».first_modular_identity`, `second_modular_identity_eq1`,
  `second_modular_identity_eq2`, `third_modular_identity_eq1`, `third_modular_identity_eq2`,
  `fourth_modular_identity_eq1`, `fourth_modular_identity_eq2` (and `_complex` forms):
  imaginary-axis trigonometric, hyperbolic, and shifted-Gaussian identities.
* `Papers.«arxiv-2303.05942».fourth_modular_identity_from_second`: derivation of the fourth
  modular identity at $(x, s)$ from the complex second modular identity at $(i x / s, 1 / s)$.
* `Papers.«arxiv-2303.05942».theta2_zero_modular_real`, `theta3_zero_modular_real`,
  `theta4_zero_modular_real`, `modular_shifted_lattice_biane`, `modular_shifted_lattice`:
  zero-argument specializations and rescaled shifted-Gaussian lattice identities.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.05942`, Section 1 equation
`INTRO1`, Section 2 lines 243–321 (`eq:theta1 modular`–`eq:theta4 modular`, `eq:1`, `eq:21`,
`eq:31`, `eq:41`), Section 4 Remarks (`243`, `eq:42`, `eq:32`, `lh10`, `r44`), Section 6 Remark
`conn` (`new111`, lines 755–775), and Section 7.3 (`lh100`, line 1263)).
-/

public section

noncomputable section

open Complex Real
open scoped Real

namespace Papers.arxiv_2303_05942

/-! ### 1. Lattice-Parameter Modular Identities (`eq:theta1 modular`–`eq:theta4 modular`) -/

private lemma tau_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : τ ≠ 0 := by
  intro h; simp [h] at hτ

private lemma neg_I_mul_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : -Complex.I * τ ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (tau_ne_zero hτ)

private lemma im_neg_one_div_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hnorm : 0 < Complex.normSq τ := Complex.normSq_pos.mpr (tau_ne_zero hτ)
  have him : (-1 / τ).im = τ.im / Complex.normSq τ := by
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im]
    ring
  rw [him]
  exact div_pos hτ hnorm

private lemma cpow_half_mul_jacobiTheta₂ (w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    (-Complex.I * τ) ^ (1 / 2 : ℂ) * jacobiTheta₂ w τ =
      Complex.exp (-Real.pi * Complex.I * w ^ 2 / τ) * jacobiTheta₂ (w / τ) (-1 / τ) := by
  have hne : (-Complex.I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [ne_eq, Complex.cpow_eq_zero_iff]
    exact fun h ↦ neg_I_mul_ne_zero hτ h.1
  rw [jacobiTheta₂_functional_equation w τ, ← mul_assoc, ← mul_assoc,
    mul_one_div_cancel hne, one_mul]

private lemma exp_neg_pi_div_two_mul_I :
    Complex.exp (-(Real.pi : ℂ) * Complex.I / 2) = -Complex.I := by
  rw [show -(Real.pi : ℂ) * Complex.I / 2 = -((Real.pi / 2 : ℂ) * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]

/-- First modular identity in lattice coordinates: for $\mathrm{Im}\,\tau > 0$ and
$\tau' = -1/\tau$, $(-i\tau)^{1/2}\theta_1(z \mid \tau) =
-i \exp(i\tau' z^2/\pi)\theta_1(z\tau' \mid \tau')$. -/
theorem theta1Tau_modular (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    (-Complex.I * τ) ^ (1 / 2 : ℂ) * theta1Tau z τ =
      -Complex.I * Complex.exp (Complex.I * (-1 / τ) * z ^ 2 / Real.pi) *
        theta1Tau (z * (-1 / τ)) (-1 / τ) := by
  have hτ0 := tau_ne_zero hτ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [theta1Tau_eq_jacobiTheta₂ z τ, theta1Tau_eq_jacobiTheta₂ (z * (-1 / τ)) (-1 / τ)]
  have hmul :
      (-Complex.I * τ) ^ (1 / 2 : ℂ) *
          (-Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4 + Complex.I * z) *
            jacobiTheta₂ (z / Real.pi + τ / 2 + 1 / 2) τ) =
        -Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4 + Complex.I * z) *
          ((-Complex.I * τ) ^ (1 / 2 : ℂ) *
            jacobiTheta₂ (z / Real.pi + τ / 2 + 1 / 2) τ) := by ring
  rw [hmul, cpow_half_mul_jacobiTheta₂ _ hτ]
  have harg :
      jacobiTheta₂ ((z / Real.pi + τ / 2 + 1 / 2) / τ) (-1 / τ) =
        jacobiTheta₂ (z * (-1 / τ) / Real.pi + (-1 / τ) / 2 + 1 / 2) (-1 / τ) := by
    rw [← jacobiTheta₂_neg_left, ← jacobiTheta₂_add_left]
    congr 1; field_simp [hτ0, hpi]; ring
  rw [harg]
  have hexp_eq :
      Real.pi * Complex.I * τ / 4 + Complex.I * z +
          (-Real.pi * Complex.I * (z / Real.pi + τ / 2 + 1 / 2) ^ 2 / τ) =
        (-(Real.pi : ℂ) * Complex.I / 2) +
          (Complex.I * (-1 / τ) * z ^ 2 / Real.pi +
            (Real.pi * Complex.I * (-1 / τ) / 4 + Complex.I * (z * (-1 / τ)))) := by
    field_simp [hτ0, hpi]; ring
  have hexp_prod :
      Complex.exp (Real.pi * Complex.I * τ / 4 + Complex.I * z) *
          Complex.exp (-Real.pi * Complex.I * (z / Real.pi + τ / 2 + 1 / 2) ^ 2 / τ) =
        -Complex.I * Complex.exp (Complex.I * (-1 / τ) * z ^ 2 / Real.pi) *
          Complex.exp (Real.pi * Complex.I * (-1 / τ) / 4 + Complex.I * (z * (-1 / τ))) := by
    rw [← Complex.exp_add, hexp_eq, Complex.exp_add, Complex.exp_add, exp_neg_pi_div_two_mul_I]
    ring
  linear_combination
    -Complex.I * jacobiTheta₂ (z * (-1 / τ) / Real.pi + (-1 / τ) / 2 + 1 / 2) (-1 / τ) *
      hexp_prod

/-- Second modular identity in lattice coordinates: for $\mathrm{Im}\,\tau > 0$ and
$\tau' = -1/\tau$, $(-i\tau)^{1/2}\theta_2(z \mid \tau) =
\exp(i\tau' z^2/\pi)\theta_4(z\tau' \mid \tau')$. -/
theorem theta2Tau_modular (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    (-Complex.I * τ) ^ (1 / 2 : ℂ) * theta2Tau z τ =
      Complex.exp (Complex.I * (-1 / τ) * z ^ 2 / Real.pi) *
        theta4Tau (z * (-1 / τ)) (-1 / τ) := by
  have hτ0 := tau_ne_zero hτ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [theta2Tau_eq_jacobiTheta₂ z τ, theta4Tau_eq_jacobiTheta₂ (z * (-1 / τ)) (-1 / τ),
    mul_left_comm ((-Complex.I * τ) ^ (1 / 2 : ℂ)), cpow_half_mul_jacobiTheta₂ _ hτ,
    ← mul_assoc, ← Complex.exp_add]
  congr 1
  · congr 1; field_simp [hτ0, hpi]; ring
  · rw [← jacobiTheta₂_neg_left, ← jacobiTheta₂_add_left]
    congr 1; field_simp [hτ0, hpi]; ring

/-- Third modular identity in lattice coordinates: for $\mathrm{Im}\,\tau > 0$ and
$\tau' = -1/\tau$, $(-i\tau)^{1/2}\theta_3(z \mid \tau) =
\exp(i\tau' z^2/\pi)\theta_3(z\tau' \mid \tau')$. -/
theorem theta3Tau_modular (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    (-Complex.I * τ) ^ (1 / 2 : ℂ) * theta3Tau z τ =
      Complex.exp (Complex.I * (-1 / τ) * z ^ 2 / Real.pi) *
        theta3Tau (z * (-1 / τ)) (-1 / τ) := by
  have hτ0 := tau_ne_zero hτ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [theta3Tau_eq_jacobiTheta₂ z τ, theta3Tau_eq_jacobiTheta₂ (z * (-1 / τ)) (-1 / τ),
    cpow_half_mul_jacobiTheta₂ _ hτ]
  congr 1
  · congr 1; field_simp [hτ0, hpi]
  · rw [← jacobiTheta₂_neg_left]; congr 1; field_simp [hτ0, hpi]

/-- Fourth modular identity in lattice coordinates: for $\mathrm{Im}\,\tau > 0$ and
$\tau' = -1/\tau$, $(-i\tau)^{1/2}\theta_4(z \mid \tau) =
\exp(i\tau' z^2/\pi)\theta_2(z\tau' \mid \tau')$. -/
theorem theta4Tau_modular (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    (-Complex.I * τ) ^ (1 / 2 : ℂ) * theta4Tau z τ =
      Complex.exp (Complex.I * (-1 / τ) * z ^ 2 / Real.pi) *
        theta2Tau (z * (-1 / τ)) (-1 / τ) := by
  have hτ0 := tau_ne_zero hτ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [theta4Tau_eq_jacobiTheta₂ z τ, theta2Tau_eq_jacobiTheta₂ (z * (-1 / τ)) (-1 / τ),
    cpow_half_mul_jacobiTheta₂ _ hτ, ← mul_assoc, ← Complex.exp_add]
  congr 1
  · congr 1; field_simp [hτ0, hpi]; ring
  · rw [← jacobiTheta₂_neg_left]; congr 1; field_simp [hτ0, hpi]; ring

/-! ### 2. $z$-Derivative Modular Transformation (`new111`) -/

private lemma hasDerivAt_theta1Tau_eq_theta1DerivTau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (fun w : ℂ ↦ theta1Tau w τ) (theta1DerivTau z τ) z := by
  rw [theta1DerivTau_apply]
  exact (hasDerivAt_theta1Tau z hτ).differentiableAt.hasDerivAt

/-- Differentiated first modular identity with respect to $z$: for $\mathrm{Im}\,\tau > 0$ and
$\tau' = -1/\tau$, $(-i\tau)^{1/2}\theta_1'(z \mid \tau) = -i \exp(i\tau' z^2/\pi)
(i\tau' \frac{2z}{\pi}\theta_1(z\tau' \mid \tau') + \tau'\theta_1'(z\tau' \mid \tau'))$. -/
theorem theta1DerivTau_modular (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    (-Complex.I * τ) ^ (1 / 2 : ℂ) * theta1DerivTau z τ =
      -Complex.I * Complex.exp (Complex.I * (-1 / τ) * z ^ 2 / Real.pi) *
        (Complex.I * (-1 / τ) * (2 * z / Real.pi) * theta1Tau (z * (-1 / τ)) (-1 / τ) +
          (-1 / τ) * theta1DerivTau (z * (-1 / τ)) (-1 / τ)) := by
  set τ' : ℂ := -1 / τ
  have hτ' : 0 < τ'.im := im_neg_one_div_pos hτ
  have hlhs :
      HasDerivAt (fun w : ℂ ↦ (-Complex.I * τ) ^ (1 / 2 : ℂ) * theta1Tau w τ)
        ((-Complex.I * τ) ^ (1 / 2 : ℂ) * theta1DerivTau z τ) z :=
    (hasDerivAt_theta1Tau_eq_theta1DerivTau z hτ).const_mul ((-Complex.I * τ) ^ (1 / 2 : ℂ))
  have hquad :
      HasDerivAt (fun w : ℂ ↦ Complex.I * τ' * w ^ 2 / Real.pi)
        (Complex.I * τ' * (2 * z) / Real.pi) z := by
    have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
      simpa [pow_one] using hasDerivAt_pow 2 z
    simpa [mul_assoc] using (hsq.const_mul (Complex.I * τ')).div_const (Real.pi : ℂ)
  have hexp := hquad.cexp.const_mul (-Complex.I)
  have hcomp :
      HasDerivAt (fun w : ℂ ↦ theta1Tau (w * τ') τ') (theta1DerivTau (z * τ') τ' * τ') z := by
    have hlin : HasDerivAt (fun w : ℂ ↦ w * τ') τ' z := by
      simpa using (hasDerivAt_id z).mul_const τ'
    exact (hasDerivAt_theta1Tau_eq_theta1DerivTau (z * τ') hτ').comp z hlin
  have hrhs := hexp.mul hcomp
  have hfun :
      (fun w : ℂ ↦ (-Complex.I * τ) ^ (1 / 2 : ℂ) * theta1Tau w τ) =
        fun w : ℂ ↦ -Complex.I * Complex.exp (Complex.I * τ' * w ^ 2 / Real.pi) *
          theta1Tau (w * τ') τ' := funext fun w ↦ theta1Tau_modular w hτ
  rw [hfun] at hlhs
  linear_combination hlhs.unique hrhs

/-- Modular transformation of $\theta_1'(0 \mid \tau)$: for $\mathrm{Im}\,\tau > 0$,
$(-i\tau)^{3/2}\theta_1'(0 \mid \tau) = \theta_1'(0 \mid -1/\tau)$. -/
theorem theta1DerivTau_zero_modular {τ : ℂ} (hτ : 0 < τ.im) :
    (-Complex.I * τ) ^ (3 / 2 : ℂ) * theta1DerivTau 0 τ = theta1DerivTau 0 (-1 / τ) := by
  have hτ0 := tau_ne_zero hτ
  have hw0 := neg_I_mul_ne_zero hτ
  have h0 := theta1DerivTau_modular 0 hτ
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    zero_div, zero_add, Complex.exp_zero, mul_one] at h0
  rw [show (3 / 2 : ℂ) = (1 : ℂ) + 1 / 2 by norm_num, Complex.cpow_add _ _ hw0,
    Complex.cpow_one, mul_assoc, h0]
  have hinv : (-Complex.I * τ) * (-Complex.I * (-1 / τ)) = 1 := by
    field_simp [hτ0]; rw [Complex.I_sq]; ring
  linear_combination theta1DerivTau 0 (-1 / τ) * hinv

/-! ### 3. Imaginary-Axis Modular Identities (`eq:1`, `eq:21`, `eq:31`, `eq:41`, `r44`) -/

/-- Hyperbolic-trigonometric bridge $\sinh(i w) = i \sin w$ for $w \in \mathbb{C}$. -/
theorem sinh_I_mul_eq (w : ℂ) : Complex.sinh (Complex.I * w) = Complex.I * Complex.sin w := by
  rw [mul_comm Complex.I w, Complex.sinh_mul_I, mul_comm]

/-- Two-sided cosine-series representation of $\theta_2(z, q)$ for $\|q\| < 1$:
$\theta_2(z, q) = \sum_{n \in \mathbb{Z}} q^{(n + 1/2)^2} \cos((2n+1)z)$. -/
theorem theta2_eq_tsum_cos (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    theta2 z q =
      ∑' n : ℤ, q ^ (((n : ℂ) + 1 / 2) ^ 2) * Complex.cos ((2 * (n : ℂ) + 1) * z) := by
  have hs1 := summable_theta2_term z hq
  have hs2 := summable_theta2_term (-z) hq
  have hhalf : theta2 z q = (theta2 z q + theta2 (-z) q) / 2 := by rw [theta2_neg]; ring
  rw [hhalf, theta2_apply, theta2_apply, ← hs1.tsum_add hs2, ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.cos]; ring_nf

private lemma im_I_mul_ofReal_pos {t : ℝ} (ht : 0 < t) : 0 < (Complex.I * (t : ℂ)).im := by
  simpa using ht

private lemma cpow_half_neg_I_mul_I_ofReal {t : ℝ} (ht : 0 < t) :
    (-Complex.I * (Complex.I * (t : ℂ))) ^ (1 / 2 : ℂ) = (Real.sqrt t : ℂ) := by
  have ht' : -Complex.I * (Complex.I * (t : ℂ)) = (t : ℂ) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rw [ht', Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.le]
  push_cast; rfl

private lemma neg_one_div_I_mul_ofReal {t : ℝ} (ht : 0 < t) :
    -1 / (Complex.I * (t : ℂ)) = Complex.I * ((1 / t : ℝ) : ℂ) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  push_cast
  field_simp [ht0, Complex.I_ne_zero]
  rw [Complex.I_sq]

private lemma exp_pi_I_mul_I_ofReal (t : ℝ) :
    Complex.exp (Real.pi * Complex.I * (Complex.I * (t : ℂ))) =
      (Real.exp (-Real.pi * t) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1; push_cast
  rw [show (Real.pi : ℂ) * Complex.I * (Complex.I * (t : ℂ)) =
      (Real.pi : ℂ) * (Complex.I * Complex.I) * (t : ℂ) by ring, Complex.I_mul_I]
  ring

private lemma norm_exp_neg_pi_mul_lt_one {t : ℝ} (ht : 0 < t) :
    ‖(Real.exp (-Real.pi * t) : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

private lemma ofReal_exp_cpow_eq (a : ℝ) (w : ℂ) :
    ((Real.exp a : ℂ)) ^ w = Complex.exp ((a : ℂ) * w) := by
  have hpos : 0 < Real.exp a := Real.exp_pos a
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le, Real.log_exp]

private lemma ofReal_exp_pow_natAbs_sq (a : ℝ) (n : ℤ) :
    ((Real.exp a : ℂ)) ^ (n ^ 2).natAbs = Complex.exp ((a : ℂ) * (n : ℂ) ^ 2) := by
  rw [Complex.ofReal_exp, ← Complex.exp_nat_mul]
  congr 1
  have hnat : ((n ^ 2).natAbs : ℂ) = (n : ℂ) ^ 2 := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (sq_nonneg n), Int.cast_pow]
  rw [hnat]; ring

/-- Complex first modular identity along $\tau = i t$ ($t > 0$):
$\sqrt{t}\sum_{n=0}^\infty (-1)^n e^{-\pi t (n+1/2)^2}\sin((2n+1)z) =
e^{-z^2/(\pi t)}\sum_{n=0}^\infty (-1)^n e^{-(\pi/t)(n+1/2)^2}\sinh((2n+1)z/t)$. -/
theorem first_modular_identity_complex (z : ℂ) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t : ℂ) *
        (∑' n : ℕ, (-1 : ℂ) ^ n *
          Complex.exp (-(Real.pi : ℂ) * t * ((n : ℂ) + 1 / 2) ^ 2) *
          Complex.sin ((2 * (n : ℂ) + 1) * z)) =
      Complex.exp (-z ^ 2 / ((Real.pi : ℂ) * t)) *
        ∑' n : ℕ, (-1 : ℂ) ^ n *
          Complex.exp (-(Real.pi : ℂ) / t * ((n : ℂ) + 1 / 2) ^ 2) *
          Complex.sinh ((2 * (n : ℂ) + 1) * z / t) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinv : 0 < 1 / t := one_div_pos.mpr ht
  have hmod := theta1Tau_modular z (im_I_mul_ofReal_pos ht)
  rw [cpow_half_neg_I_mul_I_ofReal ht, neg_one_div_I_mul_ofReal ht,
    theta1Tau_eq_theta1 z (by simp) (by simp), theta1Tau_eq_theta1 _ (by simp) (by simp),
    exp_pi_I_mul_I_ofReal t, exp_pi_I_mul_I_ofReal (1 / t),
    theta1_eq_two_tsum_sin z (norm_exp_neg_pi_mul_lt_one ht),
    theta1_eq_two_tsum_sin _ (norm_exp_neg_pi_mul_lt_one hinv)] at hmod
  have hlhs :
      (∑' n : ℕ, (-1 : ℂ) ^ n * ((Real.exp (-Real.pi * t) : ℂ)) ^ (((n : ℂ) + 1 / 2) ^ 2) *
          Complex.sin (((2 * n + 1 : ℕ) : ℂ) * z)) =
        ∑' n : ℕ, (-1 : ℂ) ^ n * Complex.exp (-(Real.pi : ℂ) * t * ((n : ℂ) + 1 / 2) ^ 2) *
          Complex.sin ((2 * (n : ℂ) + 1) * z) := by
    refine tsum_congr fun n ↦ ?_
    rw [ofReal_exp_cpow_eq]; push_cast; ring_nf
  have hrhs :
      -Complex.I *
          (∑' n : ℕ, (-1 : ℂ) ^ n *
            ((Real.exp (-Real.pi * (1 / t)) : ℂ)) ^ (((n : ℂ) + 1 / 2) ^ 2) *
            Complex.sin (((2 * n + 1 : ℕ) : ℂ) * (z * (Complex.I * ((1 / t : ℝ) : ℂ))))) =
        ∑' n : ℕ, (-1 : ℂ) ^ n * Complex.exp (-(Real.pi : ℂ) / t * ((n : ℂ) + 1 / 2) ^ 2) *
          Complex.sinh ((2 * (n : ℂ) + 1) * z / t) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [ofReal_exp_cpow_eq]
    have hsin :
        -Complex.I * Complex.sin (((2 * n + 1 : ℕ) : ℂ) * (z * (Complex.I * ((1 / t : ℝ) : ℂ)))) =
          Complex.sinh ((2 * (n : ℂ) + 1) * z / t) := by
      have harg : ((2 * n + 1 : ℕ) : ℂ) * (z * (Complex.I * ((1 / t : ℝ) : ℂ))) =
          -(-Complex.I * ((2 * (n : ℂ) + 1) * z / t)) := by push_cast; ring
      have hsh := sinh_I_mul_eq (-Complex.I * ((2 * (n : ℂ) + 1) * z / t))
      have hI : Complex.I * (-Complex.I * ((2 * (n : ℂ) + 1) * z / t)) =
          (2 * (n : ℂ) + 1) * z / t := by
        rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      rw [hI] at hsh
      rw [harg, Complex.sin_neg]
      linear_combination -hsh
    have hexp :
        ((-Real.pi * (1 / t) : ℝ) : ℂ) * ((n : ℂ) + 1 / 2) ^ 2 =
          -(Real.pi : ℂ) / t * ((n : ℂ) + 1 / 2) ^ 2 := by push_cast; ring
    rw [hexp, ← hsin]; ring
  have hgauss :
      Complex.I * (Complex.I * ((1 / t : ℝ) : ℂ)) * z ^ 2 / Real.pi =
        -z ^ 2 / ((Real.pi : ℂ) * t) := by
    push_cast; field_simp [ht0, hpi]; rw [Complex.I_sq]; ring
  rw [hlhs, hgauss] at hmod
  have hmod2 :
      2 * ((Real.sqrt t : ℂ) *
          ∑' n : ℕ, (-1 : ℂ) ^ n * Complex.exp (-(Real.pi : ℂ) * t * ((n : ℂ) + 1 / 2) ^ 2) *
            Complex.sin ((2 * (n : ℂ) + 1) * z)) =
        2 * (Complex.exp (-z ^ 2 / ((Real.pi : ℂ) * t)) *
          (-Complex.I * ∑' n : ℕ, (-1 : ℂ) ^ n *
            ((Real.exp (-Real.pi * (1 / t)) : ℂ)) ^ (((n : ℂ) + 1 / 2) ^ 2) *
            Complex.sin (((2 * n + 1 : ℕ) : ℂ) * (z * (Complex.I * ((1 / t : ℝ) : ℂ)))))) := by
    linear_combination hmod
  rw [hrhs] at hmod2
  exact mul_left_cancel₀ two_ne_zero hmod2

/-- Real first modular identity for $z \in \mathbb{R}$ and $t > 0$:
$\sqrt{t}\sum_{n=0}^\infty (-1)^n e^{-\pi t (n+1/2)^2}\sin((2n+1)z) =
e^{-z^2/(\pi t)}\sum_{n=0}^\infty (-1)^n e^{-(\pi/t)(n+1/2)^2}\sinh((2n+1)z/t)$. -/
theorem first_modular_identity (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.sqrt t *
        (∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) *
          Real.sin ((2 * (n : ℝ) + 1) * z)) =
      Real.exp (-z ^ 2 / (Real.pi * t)) *
        ∑' n : ℕ, (-1 : ℝ) ^ n * Real.exp (-Real.pi / t * ((n : ℝ) + 1 / 2) ^ 2) *
          Real.sinh ((2 * (n : ℝ) + 1) * z / t) := by
  apply Complex.ofReal_injective
  push_cast [Complex.ofReal_tsum]
  exact first_modular_identity_complex (z : ℂ) ht

/-- Complex second modular identity (trigonometric-to-hyperbolic form) for $t > 0$:
$\sqrt{t}\sum_{n \in \mathbb{Z}} e^{-\pi t (n+1/2)^2}\cos((2n+1)z) =
e^{-z^2/(\pi t)}\sum_{n \in \mathbb{Z}} (-1)^n e^{-\pi n^2 / t}\cosh(2nz/t)$. -/
theorem second_modular_identity_eq1_complex (z : ℂ) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t : ℂ) *
        (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * t * ((n : ℂ) + 1 / 2) ^ 2) *
          Complex.cos ((2 * (n : ℂ) + 1) * z)) =
      Complex.exp (-z ^ 2 / ((Real.pi : ℂ) * t)) *
        ∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / t) *
          Complex.cosh (2 * (n : ℂ) * z / t) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinv : 0 < 1 / t := one_div_pos.mpr ht
  have hmod := theta2Tau_modular z (im_I_mul_ofReal_pos ht)
  rw [cpow_half_neg_I_mul_I_ofReal ht, neg_one_div_I_mul_ofReal ht,
    theta2Tau_eq_theta2 z (by simp) (by simp), theta4Tau_apply,
    exp_pi_I_mul_I_ofReal t, exp_pi_I_mul_I_ofReal (1 / t),
    theta2_eq_tsum_cos z (norm_exp_neg_pi_mul_lt_one ht),
    theta4_eq_tsum_cos _ (norm_exp_neg_pi_mul_lt_one hinv)] at hmod
  have hlhs :
      (∑' n : ℤ, ((Real.exp (-Real.pi * t) : ℂ)) ^ (((n : ℂ) + 1 / 2) ^ 2) *
          Complex.cos ((2 * (n : ℂ) + 1) * z)) =
        ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * t * ((n : ℂ) + 1 / 2) ^ 2) *
          Complex.cos ((2 * (n : ℂ) + 1) * z) := by
    refine tsum_congr fun n ↦ ?_
    rw [ofReal_exp_cpow_eq]; push_cast; ring_nf
  have hgauss :
      Complex.I * (Complex.I * ((1 / t : ℝ) : ℂ)) * z ^ 2 / Real.pi =
        -z ^ 2 / ((Real.pi : ℂ) * t) := by
    push_cast; field_simp [ht0, hpi]; rw [Complex.I_sq]; ring
  have hrhs :
      (∑' n : ℤ, (-1 : ℂ) ^ n * ((Real.exp (-Real.pi * (1 / t)) : ℂ)) ^ (n ^ 2).natAbs *
          Complex.cos (2 * (n : ℂ) * (z * (Complex.I * ((1 / t : ℝ) : ℂ))))) =
        ∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / t) *
          Complex.cosh (2 * (n : ℂ) * z / t) := by
    refine tsum_congr fun n ↦ ?_
    rw [ofReal_exp_pow_natAbs_sq,
      show 2 * (n : ℂ) * (z * (Complex.I * ((1 / t : ℝ) : ℂ))) =
        (2 * (n : ℂ) * z / t) * Complex.I by push_cast; ring,
      Complex.cos_mul_I]
    congr 2; congr 1; push_cast; ring
  rwa [hlhs, hgauss, hrhs] at hmod

/-- Complex hyperbolic-to-shifted-Gaussian identity for the second modular transformation:
$e^{-z^2/(\pi t)}\sum_{n \in \mathbb{Z}} (-1)^n e^{-\pi n^2/t}\cosh(2nz/t) =
\sum_{n \in \mathbb{Z}} (-1)^n e^{-(z + \pi n)^2/(\pi t)}$ for $t > 0$. -/
theorem second_modular_identity_cosh_eq_complex (z : ℂ) {t : ℝ} (ht : 0 < t) :
    Complex.exp (-z ^ 2 / ((Real.pi : ℂ) * t)) *
        (∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / t) *
          Complex.cosh (2 * (n : ℂ) * z / t)) =
      ∑' n : ℤ,
        (-1 : ℂ) ^ n * Complex.exp (-(z + (Real.pi : ℂ) * n) ^ 2 / ((Real.pi : ℂ) * t)) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinv : 0 < 1 / t := one_div_pos.mpr ht
  have h4 := theta4_eq_tsum_cos (Complex.I * z / t) (norm_exp_neg_pi_mul_lt_one hinv)
  have hlhs :
      (∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / t) *
          Complex.cosh (2 * (n : ℂ) * z / t)) =
        theta4 (Complex.I * z / t) (Real.exp (-Real.pi * (1 / t))) := by
    rw [h4]
    refine tsum_congr fun n ↦ ?_
    rw [ofReal_exp_pow_natAbs_sq,
      show 2 * (n : ℂ) * (Complex.I * z / t) = (2 * (n : ℂ) * z / t) * Complex.I by ring,
      Complex.cos_mul_I]
    congr 2; congr 1; push_cast; ring
  rw [hlhs, theta4_apply, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [ofReal_exp_pow_natAbs_sq]
  have hexp :
      Complex.exp (-z ^ 2 / ((Real.pi : ℂ) * t)) *
          ((-1 : ℂ) ^ n * Complex.exp (((-Real.pi * (1 / t) : ℝ) : ℂ) * (n : ℂ) ^ 2) *
            Complex.exp (2 * Complex.I * (n : ℂ) * (Complex.I * z / t))) =
        (-1 : ℂ) ^ n * Complex.exp (-z ^ 2 / ((Real.pi : ℂ) * t) +
          (((-Real.pi * (1 / t) : ℝ) : ℂ) * (n : ℂ) ^ 2 +
            2 * Complex.I * (n : ℂ) * (Complex.I * z / t))) := by
    rw [Complex.exp_add, Complex.exp_add]; ring
  rw [hexp]
  congr 1; congr 1
  push_cast; field_simp [ht0, hpi]; rw [Complex.I_sq]; ring

/-- Complex second modular identity (shifted-Gaussian lattice form) for $t > 0$:
$\sqrt{t}\sum_{n \in \mathbb{Z}} e^{-\pi t (n+1/2)^2}\cos((2n+1)z) =
\sum_{n \in \mathbb{Z}} (-1)^n e^{-(z + \pi n)^2/(\pi t)}$. -/
theorem second_modular_identity_eq2_complex (z : ℂ) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t : ℂ) *
        (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * t * ((n : ℂ) + 1 / 2) ^ 2) *
          Complex.cos ((2 * (n : ℂ) + 1) * z)) =
      ∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (-(z + (Real.pi : ℂ) * n) ^ 2 / ((Real.pi : ℂ) * t)) :=
  (second_modular_identity_eq1_complex z ht).trans (second_modular_identity_cosh_eq_complex z ht)

/-- Real second modular identity (trigonometric-to-hyperbolic form) for $z \in \mathbb{R}$,
$t > 0$. -/
theorem second_modular_identity_eq1 (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * (∑' n : ℤ, Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) *
        Real.cos ((2 * (n : ℝ) + 1) * z)) =
      Real.exp (-z ^ 2 / (Real.pi * t)) * ∑' n : ℤ, (-1 : ℝ) ^ n *
        Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) * Real.cosh (2 * (n : ℝ) * z / t) := by
  apply Complex.ofReal_injective; push_cast [Complex.ofReal_tsum]
  exact second_modular_identity_eq1_complex (z : ℂ) ht

/-- Real hyperbolic-to-shifted-Gaussian identity for the second modular transformation. -/
theorem second_modular_identity_cosh_eq (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-z ^ 2 / (Real.pi * t)) * (∑' n : ℤ, (-1 : ℝ) ^ n *
        Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) * Real.cosh (2 * (n : ℝ) * z / t)) =
      ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-(z + Real.pi * n) ^ 2 / (Real.pi * t)) := by
  apply Complex.ofReal_injective; push_cast [Complex.ofReal_tsum]
  exact second_modular_identity_cosh_eq_complex (z : ℂ) ht

/-- Real second modular identity (shifted-Gaussian form) for $z \in \mathbb{R}$, $t > 0$. -/
theorem second_modular_identity_eq2 (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * (∑' n : ℤ, Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) *
        Real.cos ((2 * (n : ℝ) + 1) * z)) =
      ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-(z + Real.pi * n) ^ 2 / (Real.pi * t)) :=
  (second_modular_identity_eq1 z ht).trans (second_modular_identity_cosh_eq z ht)

/-- Complex third modular identity (trigonometric-to-hyperbolic form) for $t > 0$:
$\sqrt{t}\sum_{n \in \mathbb{Z}} e^{-\pi n^2 t}\cos(2nz) =
e^{-z^2/(\pi t)}\sum_{n \in \mathbb{Z}} e^{-\pi n^2/t}\cosh(2nz/t)$. -/
theorem third_modular_identity_eq1_complex (z : ℂ) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t : ℂ) * (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 * t) *
        Complex.cos (2 * (n : ℂ) * z)) =
      Complex.exp (-z ^ 2 / ((Real.pi : ℂ) * t)) *
        ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / t) *
          Complex.cosh (2 * (n : ℂ) * z / t) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinv : 0 < 1 / t := one_div_pos.mpr ht
  have hmod := theta3Tau_modular z (im_I_mul_ofReal_pos ht)
  rw [cpow_half_neg_I_mul_I_ofReal ht, neg_one_div_I_mul_ofReal ht,
    theta3Tau_apply, theta3Tau_apply,
    exp_pi_I_mul_I_ofReal t, exp_pi_I_mul_I_ofReal (1 / t),
    theta3_eq_tsum_cos z (norm_exp_neg_pi_mul_lt_one ht),
    theta3_eq_tsum_cos _ (norm_exp_neg_pi_mul_lt_one hinv)] at hmod
  have hlhs : (∑' n : ℤ, ((Real.exp (-Real.pi * t) : ℂ)) ^ (n ^ 2).natAbs *
        Complex.cos (2 * (n : ℂ) * z)) =
      ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 * t) *
        Complex.cos (2 * (n : ℂ) * z) := by
    refine tsum_congr fun n ↦ ?_
    rw [ofReal_exp_pow_natAbs_sq]; congr 1; congr 1; push_cast; ring
  have hgauss : Complex.I * (Complex.I * ((1 / t : ℝ) : ℂ)) * z ^ 2 / Real.pi =
      -z ^ 2 / ((Real.pi : ℂ) * t) := by
    push_cast; field_simp [ht0, hpi]; rw [Complex.I_sq]; ring
  have hrhs : (∑' n : ℤ, ((Real.exp (-Real.pi * (1 / t)) : ℂ)) ^ (n ^ 2).natAbs *
        Complex.cos (2 * (n : ℂ) * (z * (Complex.I * ((1 / t : ℝ) : ℂ))))) =
      ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / t) *
        Complex.cosh (2 * (n : ℂ) * z / t) := by
    refine tsum_congr fun n ↦ ?_
    rw [ofReal_exp_pow_natAbs_sq, show 2 * (n : ℂ) * (z * (Complex.I * ((1 / t : ℝ) : ℂ))) =
        (2 * (n : ℂ) * z / t) * Complex.I by push_cast; ring, Complex.cos_mul_I]
    congr 1; congr 1; push_cast; ring
  rwa [hlhs, hgauss, hrhs] at hmod

/-- Complex hyperbolic-to-shifted-Gaussian identity for the third modular transformation:
$e^{-z^2/(\pi t)}\sum_{n \in \mathbb{Z}} e^{-\pi n^2/t}\cosh(2nz/t) =
\sum_{n \in \mathbb{Z}} e^{-(z + \pi n)^2/(\pi t)}$ for $t > 0$. -/
theorem third_modular_identity_cosh_eq_complex (z : ℂ) {t : ℝ} (ht : 0 < t) :
    Complex.exp (-z ^ 2 / ((Real.pi : ℂ) * t)) *
        (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / t) *
          Complex.cosh (2 * (n : ℂ) * z / t)) =
      ∑' n : ℤ, Complex.exp (-(z + (Real.pi : ℂ) * n) ^ 2 / ((Real.pi : ℂ) * t)) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinv : 0 < 1 / t := one_div_pos.mpr ht
  have h3 := theta3_eq_tsum_cos (Complex.I * z / t) (norm_exp_neg_pi_mul_lt_one hinv)
  have hlhs : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / t) *
        Complex.cosh (2 * (n : ℂ) * z / t)) =
      theta3 (Complex.I * z / t) (Real.exp (-Real.pi * (1 / t))) := by
    rw [h3]
    refine tsum_congr fun n ↦ ?_
    rw [ofReal_exp_pow_natAbs_sq,
      show 2 * (n : ℂ) * (Complex.I * z / t) = (2 * (n : ℂ) * z / t) * Complex.I by ring,
      Complex.cos_mul_I]
    congr 1; congr 1; push_cast; ring
  rw [hlhs, theta3_apply, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [ofReal_exp_pow_natAbs_sq, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; field_simp [ht0, hpi]; rw [Complex.I_sq]; ring

/-- Complex third modular identity (shifted-Gaussian lattice form) for $t > 0$:
$\sqrt{t}\sum_{n \in \mathbb{Z}} e^{-\pi n^2 t}\cos(2nz) =
\sum_{n \in \mathbb{Z}} e^{-(z + \pi n)^2/(\pi t)}$. -/
theorem third_modular_identity_eq2_complex (z : ℂ) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t : ℂ) * (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 * t) *
        Complex.cos (2 * (n : ℂ) * z)) =
      ∑' n : ℤ, Complex.exp (-(z + (Real.pi : ℂ) * n) ^ 2 / ((Real.pi : ℂ) * t)) :=
  (third_modular_identity_eq1_complex z ht).trans (third_modular_identity_cosh_eq_complex z ht)

/-- Real third modular identity (trigonometric-to-hyperbolic) for $z \in \mathbb{R}$, $t > 0$. -/
theorem third_modular_identity_eq1 (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * (∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) * Real.cos (2 * (n : ℝ) * z)) =
      Real.exp (-z ^ 2 / (Real.pi * t)) *
        ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) * Real.cosh (2 * (n : ℝ) * z / t) := by
  apply Complex.ofReal_injective; push_cast [Complex.ofReal_tsum]
  exact third_modular_identity_eq1_complex (z : ℂ) ht

/-- Real hyperbolic-to-shifted-Gaussian identity for the third modular transformation. -/
theorem third_modular_identity_cosh_eq (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-z ^ 2 / (Real.pi * t)) *
        (∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) * Real.cosh (2 * (n : ℝ) * z / t)) =
      ∑' n : ℤ, Real.exp (-(z + Real.pi * n) ^ 2 / (Real.pi * t)) := by
  apply Complex.ofReal_injective; push_cast [Complex.ofReal_tsum]
  exact third_modular_identity_cosh_eq_complex (z : ℂ) ht

/-- Real third modular identity (shifted-Gaussian form) for $z \in \mathbb{R}$, $t > 0$. -/
theorem third_modular_identity_eq2 (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * (∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) * Real.cos (2 * (n : ℝ) * z)) =
      ∑' n : ℤ, Real.exp (-(z + Real.pi * n) ^ 2 / (Real.pi * t)) :=
  (third_modular_identity_eq1 z ht).trans (third_modular_identity_cosh_eq z ht)

/-- Complex fourth modular identity (trigonometric-to-hyperbolic form) for $t > 0$:
$\sqrt{t}\sum_{n \in \mathbb{Z}} (-1)^n e^{-\pi n^2 t}\cos(2nz) =
e^{-z^2/(\pi t)}\sum_{n \in \mathbb{Z}} e^{-(\pi/t)(n+1/2)^2}\cosh((2n+1)z/t)$. -/
theorem fourth_modular_identity_eq1_complex (z : ℂ) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t : ℂ) * (∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 * t) *
        Complex.cos (2 * (n : ℂ) * z)) =
      Complex.exp (-z ^ 2 / ((Real.pi : ℂ) * t)) *
        ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / t * ((n : ℂ) + 1 / 2) ^ 2) *
          Complex.cosh ((2 * (n : ℂ) + 1) * z / t) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinv : 0 < 1 / t := one_div_pos.mpr ht
  have hmod := theta4Tau_modular z (im_I_mul_ofReal_pos ht)
  rw [cpow_half_neg_I_mul_I_ofReal ht, neg_one_div_I_mul_ofReal ht,
    theta4Tau_apply, theta2Tau_eq_theta2 _ (by simp) (by simp),
    exp_pi_I_mul_I_ofReal t, exp_pi_I_mul_I_ofReal (1 / t),
    theta4_eq_tsum_cos z (norm_exp_neg_pi_mul_lt_one ht),
    theta2_eq_tsum_cos _ (norm_exp_neg_pi_mul_lt_one hinv)] at hmod
  have hlhs : (∑' n : ℤ, (-1 : ℂ) ^ n * ((Real.exp (-Real.pi * t) : ℂ)) ^ (n ^ 2).natAbs *
        Complex.cos (2 * (n : ℂ) * z)) =
      ∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 * t) *
        Complex.cos (2 * (n : ℂ) * z) := by
    refine tsum_congr fun n ↦ ?_
    rw [ofReal_exp_pow_natAbs_sq]; congr 2; congr 1; push_cast; ring
  have hgauss : Complex.I * (Complex.I * ((1 / t : ℝ) : ℂ)) * z ^ 2 / Real.pi =
      -z ^ 2 / ((Real.pi : ℂ) * t) := by
    push_cast; field_simp [ht0, hpi]; rw [Complex.I_sq]; ring
  have hrhs : (∑' n : ℤ, ((Real.exp (-Real.pi * (1 / t)) : ℂ)) ^ (((n : ℂ) + 1 / 2) ^ 2) *
        Complex.cos ((2 * (n : ℂ) + 1) * (z * (Complex.I * ((1 / t : ℝ) : ℂ))))) =
      ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / t * ((n : ℂ) + 1 / 2) ^ 2) *
        Complex.cosh ((2 * (n : ℂ) + 1) * z / t) := by
    refine tsum_congr fun n ↦ ?_
    rw [ofReal_exp_cpow_eq, show (2 * (n : ℂ) + 1) * (z * (Complex.I * ((1 / t : ℝ) : ℂ))) =
        ((2 * (n : ℂ) + 1) * z / t) * Complex.I by push_cast; ring, Complex.cos_mul_I]
    congr 1; congr 1; push_cast; ring
  rwa [hlhs, hgauss, hrhs] at hmod

/-- Complex hyperbolic-to-shifted-Gaussian identity for the fourth modular transformation:
$e^{-z^2/(\pi t)}\sum_{n \in \mathbb{Z}} e^{-(\pi/t)(n+1/2)^2}\cosh((2n+1)z/t) =
\sum_{n \in \mathbb{Z}} e^{-(z + \pi(n+1/2))^2/(\pi t)}$ for $t > 0$. -/
theorem fourth_modular_identity_cosh_eq_complex (z : ℂ) {t : ℝ} (ht : 0 < t) :
    Complex.exp (-z ^ 2 / ((Real.pi : ℂ) * t)) *
        (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / t * ((n : ℂ) + 1 / 2) ^ 2) *
          Complex.cosh ((2 * (n : ℂ) + 1) * z / t)) =
      ∑' n : ℤ,
        Complex.exp (-(z + (Real.pi : ℂ) * ((n : ℂ) + 1 / 2)) ^ 2 / ((Real.pi : ℂ) * t)) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinv : 0 < 1 / t := one_div_pos.mpr ht
  have h2 := theta2_eq_tsum_cos (Complex.I * z / t) (norm_exp_neg_pi_mul_lt_one hinv)
  have hlhs : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / t * ((n : ℂ) + 1 / 2) ^ 2) *
        Complex.cosh ((2 * (n : ℂ) + 1) * z / t)) =
      theta2 (Complex.I * z / t) (Real.exp (-Real.pi * (1 / t))) := by
    rw [h2]
    refine tsum_congr fun n ↦ ?_
    rw [ofReal_exp_cpow_eq, show (2 * (n : ℂ) + 1) * (Complex.I * z / t) =
        ((2 * (n : ℂ) + 1) * z / t) * Complex.I by ring, Complex.cos_mul_I]
    congr 1; congr 1; push_cast; ring
  rw [hlhs, theta2_apply, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [ofReal_exp_cpow_eq, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; field_simp [ht0, hpi]; rw [Complex.I_sq]; ring

/-- Complex fourth modular identity (shifted-Gaussian lattice form) for $t > 0$:
$\sqrt{t}\sum_{n \in \mathbb{Z}} (-1)^n e^{-\pi n^2 t}\cos(2nz) =
\sum_{n \in \mathbb{Z}} e^{-(z + \pi(n+1/2))^2/(\pi t)}$. -/
theorem fourth_modular_identity_eq2_complex (z : ℂ) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t : ℂ) * (∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 * t) *
        Complex.cos (2 * (n : ℂ) * z)) =
      ∑' n : ℤ,
        Complex.exp (-(z + (Real.pi : ℂ) * ((n : ℂ) + 1 / 2)) ^ 2 / ((Real.pi : ℂ) * t)) :=
  (fourth_modular_identity_eq1_complex z ht).trans (fourth_modular_identity_cosh_eq_complex z ht)

/-- Real fourth modular identity (trigonometric-to-hyperbolic) for $z \in \mathbb{R}$, $t > 0$. -/
theorem fourth_modular_identity_eq1 (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) *
        Real.cos (2 * (n : ℝ) * z)) =
      Real.exp (-z ^ 2 / (Real.pi * t)) * ∑' n : ℤ,
        Real.exp (-Real.pi / t * ((n : ℝ) + 1 / 2) ^ 2) *
          Real.cosh ((2 * (n : ℝ) + 1) * z / t) := by
  apply Complex.ofReal_injective; push_cast [Complex.ofReal_tsum]
  exact fourth_modular_identity_eq1_complex (z : ℂ) ht

/-- Real hyperbolic-to-shifted-Gaussian identity for the fourth modular transformation. -/
theorem fourth_modular_identity_cosh_eq (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-z ^ 2 / (Real.pi * t)) * (∑' n : ℤ,
        Real.exp (-Real.pi / t * ((n : ℝ) + 1 / 2) ^ 2) * Real.cosh ((2 * (n : ℝ) + 1) * z / t)) =
      ∑' n : ℤ, Real.exp (-(z + Real.pi * ((n : ℝ) + 1 / 2)) ^ 2 / (Real.pi * t)) := by
  apply Complex.ofReal_injective; push_cast [Complex.ofReal_tsum]
  exact fourth_modular_identity_cosh_eq_complex (z : ℂ) ht

/-- Real fourth modular identity (shifted-Gaussian form) for $z \in \mathbb{R}$, $t > 0$. -/
theorem fourth_modular_identity_eq2 (z : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) *
        Real.cos (2 * (n : ℝ) * z)) =
      ∑' n : ℤ, Real.exp (-(z + Real.pi * ((n : ℝ) + 1 / 2)) ^ 2 / (Real.pi * t)) :=
  (fourth_modular_identity_eq1 z ht).trans (fourth_modular_identity_cosh_eq z ht)

/-- Direct derivation of the complex fourth modular identity at $(x, s)$ from the complex second
modular identity evaluated at $z = i x / s$ and $t = 1 / s$ ($s > 0$). -/
theorem fourth_modular_identity_from_second_complex (x : ℂ) {s : ℝ} (hs : 0 < s) :
    (Real.sqrt s : ℂ) * (∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 * s) *
        Complex.cos (2 * (n : ℂ) * x)) =
      Complex.exp (-x ^ 2 / ((Real.pi : ℂ) * s)) *
        ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / s * ((n : ℂ) + 1 / 2) ^ 2) *
          Complex.cosh ((2 * (n : ℂ) + 1) * x / s) := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 := second_modular_identity_eq1_complex (Complex.I * x / s) (one_div_pos.mpr hs)
  have hlhs :
      (Real.sqrt (1 / s) : ℂ) *
          (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * ((1 / s : ℝ) : ℂ) * ((n : ℂ) + 1 / 2) ^ 2) *
            Complex.cos ((2 * (n : ℂ) + 1) * (Complex.I * x / s))) =
        (1 / (Real.sqrt s : ℂ)) *
          ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / s * ((n : ℂ) + 1 / 2) ^ 2) *
            Complex.cosh ((2 * (n : ℂ) + 1) * x / s) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; push_cast; congr 1
    refine tsum_congr fun n ↦ ?_
    rw [show (2 * (n : ℂ) + 1) * (Complex.I * x / s) =
        ((2 * (n : ℂ) + 1) * x / s) * Complex.I by ring, Complex.cos_mul_I]
    congr 1; congr 1; ring
  have hrhs :
      Complex.exp (-(Complex.I * x / s) ^ 2 / ((Real.pi : ℂ) * ((1 / s : ℝ) : ℂ))) *
          (∑' n : ℤ, (-1 : ℂ) ^ n *
            Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 / ((1 / s : ℝ) : ℂ)) *
            Complex.cosh (2 * (n : ℂ) * (Complex.I * x / s) / ((1 / s : ℝ) : ℂ))) =
        Complex.exp (x ^ 2 / ((Real.pi : ℂ) * s)) *
          ∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 * s) *
            Complex.cos (2 * (n : ℂ) * x) := by
    congr 1
    · congr 1; push_cast; field_simp [hs0, hpi]; rw [Complex.I_sq]; ring
    · refine tsum_congr fun n ↦ ?_
      have hcosh :
          Complex.cosh (2 * (n : ℂ) * (Complex.I * x / s) / ((1 / s : ℝ) : ℂ)) =
            Complex.cos (2 * (n : ℂ) * x) := by
        rw [show 2 * (n : ℂ) * (Complex.I * x / s) / ((1 / s : ℝ) : ℂ) =
            (2 * (n : ℂ) * x) * Complex.I by push_cast; field_simp [hs0], Complex.cosh_mul_I]
      rw [hcosh]; congr 2; congr 1; push_cast; field_simp [hs0]
  rw [hlhs, hrhs] at h2
  have hsqrt : (Real.sqrt s : ℂ) * (1 / (Real.sqrt s : ℂ)) = 1 :=
    mul_one_div_cancel (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne')
  have hexp :
      Complex.exp (-x ^ 2 / ((Real.pi : ℂ) * s)) *
          Complex.exp (x ^ 2 / ((Real.pi : ℂ) * s)) = 1 := by
    rw [← Complex.exp_add, show -x ^ 2 / ((Real.pi : ℂ) * s) + x ^ 2 / ((Real.pi : ℂ) * s) = 0
      by ring, Complex.exp_zero]
  set A := ∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2 * s) *
    Complex.cos (2 * (n : ℂ) * x)
  set B := ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / s * ((n : ℂ) + 1 / 2) ^ 2) *
    Complex.cosh ((2 * (n : ℂ) + 1) * x / s)
  linear_combination
    -(Real.sqrt s : ℂ) * Complex.exp (-x ^ 2 / ((Real.pi : ℂ) * s)) * h2 -
      (Real.sqrt s : ℂ) * A * hexp +
      Complex.exp (-x ^ 2 / ((Real.pi : ℂ) * s)) * B * hsqrt

/-- Direct derivation of the real fourth modular identity at $(x, s)$ from the complex second
modular identity evaluated at $z = i x / s$ and $t = 1 / s$ ($s > 0$). -/
theorem fourth_modular_identity_from_second (x : ℝ) {s : ℝ} (hs : 0 < s) :
    Real.sqrt s *
        (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * s) *
          Real.cos (2 * (n : ℝ) * x)) =
      Real.exp (-x ^ 2 / (Real.pi * s)) *
        ∑' n : ℤ, Real.exp (-Real.pi / s * ((n : ℝ) + 1 / 2) ^ 2) *
          Real.cosh ((2 * (n : ℝ) + 1) * x / s) := by
  apply Complex.ofReal_injective; push_cast [Complex.ofReal_tsum]
  exact fourth_modular_identity_from_second_complex (x : ℂ) hs

/-! ### 4. Zero-Argument and Shifted-Lattice Specializations (`243`, `eq:42`, `eq:32`, `lh10`,
`lh100`) -/

/-- Zero-argument series identity for $\theta_2$ and $\theta_4$ ($t > 0$):
$\sqrt{t}\sum_{n \in \mathbb{Z}} e^{-\pi t (n+1/2)^2} =
\sum_{n \in \mathbb{Z}} (-1)^n e^{-\pi n^2 / t}$. -/
theorem theta2_zero_modular_tsum {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * (∑' n : ℤ, Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2)) =
      ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) := by
  simpa [mul_zero, zero_div, Real.cos_zero, Real.cosh_zero, Real.exp_zero] using
    second_modular_identity_eq1 0 ht

/-- Zero-argument modular identity $\sqrt{t}\,\theta_2(0, e^{-\pi t}) = \theta_4(0, e^{-\pi/t})$
in real coordinates (`theta2Real` and `theta4Real`) for $t > 0$. -/
theorem theta2_zero_modular_real {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * theta2Real t = theta4Real (1 / t) := by
  rw [theta2Real_apply, theta4Real_apply, Real.jacobiTheta₄_def]
  have hlhs : (∑' n : ℤ, Real.exp (-t * Real.pi * ((n : ℝ) + 1 / 2) ^ 2)) =
      ∑' n : ℤ, Real.exp (-Real.pi * t * ((n : ℝ) + 1 / 2) ^ 2) :=
    tsum_congr fun n ↦ by congr 1; ring
  have hrhs : (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * (1 / t))) =
      ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) :=
    tsum_congr fun n ↦ by congr 1; congr 1; ring
  rw [hlhs, hrhs]
  exact theta2_zero_modular_tsum ht

/-- Zero-argument modular identity $\sqrt{t}\,\theta_4(0, e^{-\pi t}) = \theta_2(0, e^{-\pi/t})$
in real coordinates (`theta4Real` and `theta2Real`) for $t > 0$, obtained by $t \mapsto 1/t$. -/
theorem theta4_zero_modular_real {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * theta4Real t = theta2Real (1 / t) := by
  have h := theta2_zero_modular_real (one_div_pos.mpr ht)
  rw [one_div_one_div, Real.sqrt_div zero_le_one, Real.sqrt_one] at h
  rw [← h, ← mul_assoc, mul_one_div_cancel (Real.sqrt_pos.mpr ht).ne', one_mul]

/-- Zero-argument series identity for $\theta_4$ and $\theta_2$ ($t > 0$):
$\sqrt{t}\sum_{n \in \mathbb{Z}} (-1)^n e^{-\pi n^2 t} =
\sum_{n \in \mathbb{Z}} e^{-(\pi/t)(n+1/2)^2}$. -/
theorem theta4_zero_modular_tsum {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)) =
      ∑' n : ℤ, Real.exp (-Real.pi / t * ((n : ℝ) + 1 / 2) ^ 2) := by
  have h := theta4_zero_modular_real ht
  rw [theta4Real_apply, Real.jacobiTheta₄_def, theta2Real_apply] at h
  have hrhs : (∑' n : ℤ, Real.exp (-(1 / t) * Real.pi * ((n : ℝ) + 1 / 2) ^ 2)) =
      ∑' n : ℤ, Real.exp (-Real.pi / t * ((n : ℝ) + 1 / 2) ^ 2) :=
    tsum_congr fun n ↦ by congr 1; ring
  rwa [hrhs] at h

/-- Zero-argument series identity for $\theta_3$ ($t > 0$):
$\sqrt{t}\sum_{n \in \mathbb{Z}} e^{-\pi n^2 t} = \sum_{n \in \mathbb{Z}} e^{-\pi n^2 / t}$. -/
theorem theta3_zero_modular_tsum {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * (∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)) =
      ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 / t) := by
  simpa [mul_zero, zero_div, Real.cos_zero, Real.cosh_zero, Real.exp_zero] using
    third_modular_identity_eq1 0 ht

/-- Zero-argument modular identity $\sqrt{t}\,\theta_3(0, e^{-\pi t}) = \theta_3(0, e^{-\pi/t})$
in real coordinates (`theta3Real`) for $t > 0$. -/
theorem theta3_zero_modular_real {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * theta3Real t = theta3Real (1 / t) := by
  rw [theta3Real_apply, theta3Real_apply, Real.jacobiTheta₃_inv ht]

/-- Rescaled shifted-Gaussian lattice identity for $v > 0$ and $r \in \mathbb{R}$:
$\frac{1}{\sqrt{\pi v}}\sum_{n \in \mathbb{Z}} e^{-(r+n)^2/v} =
\sum_{n \in \mathbb{Z}} e^{-n^2 \pi^2 v}\cos(2n\pi r)$. -/
theorem modular_shifted_lattice_biane (r : ℝ) {v : ℝ} (hv : 0 < v) :
    1 / Real.sqrt (Real.pi * v) * (∑' n : ℤ, Real.exp (-(r + (n : ℝ)) ^ 2 / v)) =
      ∑' n : ℤ, Real.exp (-(n : ℝ) ^ 2 * Real.pi ^ 2 * v) *
        Real.cos (2 * (n : ℝ) * Real.pi * r) := by
  have hpv : 0 < Real.pi * v := mul_pos Real.pi_pos hv
  have h := third_modular_identity_eq2 (Real.pi * r) hpv
  have hlhs :
      (∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * (Real.pi * v)) *
          Real.cos (2 * (n : ℝ) * (Real.pi * r))) =
        ∑' n : ℤ, Real.exp (-(n : ℝ) ^ 2 * Real.pi ^ 2 * v) *
          Real.cos (2 * (n : ℝ) * Real.pi * r) :=
    tsum_congr fun n ↦ by congr 1 <;> (congr 1; ring)
  have hrhs :
      (∑' n : ℤ, Real.exp (-(Real.pi * r + Real.pi * (n : ℝ)) ^ 2 / (Real.pi * (Real.pi * v)))) =
        ∑' n : ℤ, Real.exp (-(r + (n : ℝ)) ^ 2 / v) :=
    tsum_congr fun n ↦ by congr 1; field_simp [Real.pi_ne_zero, hv.ne']
  rw [hlhs, hrhs] at h
  rw [← h, ← mul_assoc, one_div_mul_cancel (Real.sqrt_pos.mpr hpv).ne', one_mul]

/-- Duality-normalized shifted-Gaussian lattice identity for $c > 0$ and $r \in \mathbb{R}$:
$\frac{1}{\sqrt{c}}\sum_{n \in \mathbb{Z}} e^{-\pi (r+n)^2/c} =
\sum_{n \in \mathbb{Z}} e^{-c \pi n^2}\cos(2n\pi r)$. -/
theorem modular_shifted_lattice (r : ℝ) {c : ℝ} (hc : 0 < c) :
    1 / Real.sqrt c * (∑' n : ℤ, Real.exp (-Real.pi * (r + (n : ℝ)) ^ 2 / c)) =
      ∑' n : ℤ, Real.exp (-c * Real.pi * (n : ℝ) ^ 2) *
        Real.cos (2 * (n : ℝ) * Real.pi * r) := by
  have h := modular_shifted_lattice_biane r (div_pos hc Real.pi_pos)
  have hpic : Real.pi * (c / Real.pi) = c := mul_div_cancel₀ c Real.pi_ne_zero
  have hlhs : (∑' n : ℤ, Real.exp (-(r + (n : ℝ)) ^ 2 / (c / Real.pi))) =
      ∑' n : ℤ, Real.exp (-Real.pi * (r + (n : ℝ)) ^ 2 / c) :=
    tsum_congr fun n ↦ by congr 1; field_simp [Real.pi_ne_zero, hc.ne']
  have hrhs :
      (∑' n : ℤ, Real.exp (-(n : ℝ) ^ 2 * Real.pi ^ 2 * (c / Real.pi)) *
          Real.cos (2 * (n : ℝ) * Real.pi * r)) =
        ∑' n : ℤ, Real.exp (-c * Real.pi * (n : ℝ) ^ 2) *
          Real.cos (2 * (n : ℝ) * Real.pi * r) :=
    tsum_congr fun n ↦ by congr 1; congr 1; field_simp [Real.pi_ne_zero]
  rwa [hpic, hlhs, hrhs] at h

end Papers.arxiv_2303_05942
