module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "About
   optimization of methods for mixed derivatives of bivariate functions", arXiv:2309.09710,
   https://arxiv.org/abs/2309.09710v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_09710/README.md.
-/

public import Papers.arxiv_2309_09710.Operators

import Mathlib.Analysis.PSeries

/-!
# Section 2 Thresholds and Elementary Hölder Remainder Bounds in $L_2(Q)$

Defines the critical hyperbolic-cross anisotropy parameters `γL2₁`, `γL2₂`, `γL2₃`, and `γL2p`
from Section 2 of Y. V. Semenova and S. G. Solodky,
*About optimization of methods for mixed derivatives of bivariate functions*
(`main.tex`, `arXiv:2309.09710v1`, lines 387–792), together with
the squared-remainder tail, band, and outer-complement estimates in $L_2(Q)$.

## Main declarations

* **Critical exponents in $L_2(Q)$**: `γL2₁`, `γL2₁_def`, `γL2₂`, `γL2₂_def`, `γL2₃`, `γL2₃_def`,
  `γL2p`, `γL2p_def`, `gammaCritL2_ordered`, `one_lt_γL2p`.
* **Squared-remainder tail, band, and outer-complement bounds**: `coeffPowWeight`,
  `inner_sq_tail_le`, `inner_sq_band_lt_le`, `inner_sq_band_eq_le`, `inner_sq_band_gt_le`,
  `outer_complement_sq_bound`.

## Source correspondence

* `main.tex`, Section 2 (lines 429–792).

## Formalization notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_09710

/-! ### 1. Critical Hyperbolic-Cross Exponents and Shared Coefficient Estimates -/

/-- First critical hyperbolic-cross exponent $\gamma_{L_2, 1} =
\frac{\mu - 2r_2 + 1/s - 1/2}{\mu - 2r_1 + 1/s + 1/2}$ in $L_2(Q)$ for $r_2 < r_1$. -/
def γL2₁ (r₁ r₂ : ℕ) (s μ : ℝ) : ℝ :=
  (μ - 2 * (r₂ : ℝ) + 1 / s - 1 / 2) / (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2)

theorem γL2₁_def (r₁ r₂ : ℕ) (s μ : ℝ) :
    γL2₁ r₁ r₂ s μ =
      (μ - 2 * (r₂ : ℝ) + 1 / s - 1 / 2) / (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) := by
  rfl

/-- Second critical hyperbolic-cross exponent $\gamma_{L_2, 2} =
\frac{\mu - 2r_2 + 1/s + 1/2}{\mu - 2r_1 + 1/s + 1/2}$ in $L_2(Q)$ for $r_2 \le r_1$. -/
def γL2₂ (r₁ r₂ : ℕ) (s μ : ℝ) : ℝ :=
  (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) / (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2)

theorem γL2₂_def (r₁ r₂ : ℕ) (s μ : ℝ) :
    γL2₂ r₁ r₂ s μ =
      (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) / (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) := by
  rfl

/-- Third critical hyperbolic-cross exponent $\gamma_{L_2, 3} =
\frac{\mu - 2r_2 + 1/s - 1/2}{\mu - 2r_1 + 1/s - 1/2}$ in $L_2(Q)$ for $r_2 \le r_1$. -/
def γL2₃ (r₁ r₂ : ℕ) (s μ : ℝ) : ℝ :=
  (μ - 2 * (r₂ : ℝ) + 1 / s - 1 / 2) / (μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2)

theorem γL2₃_def (r₁ r₂ : ℕ) (s μ : ℝ) :
    γL2₃ r₁ r₂ s μ =
      (μ - 2 * (r₂ : ℝ) + 1 / s - 1 / 2) / (μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2) := by
  rfl

/-- Critical perturbation exponent $\gamma_{L_2, p} =
\frac{2r_1 - 1/2 + (1 - 1/p)}{2r_1 - 3/2 + (1 - 1/p)}$ in $L_2(Q)$ when $r_1 = r_2$. -/
def γL2p (r₁ : ℕ) (p : ENNReal) : ℝ :=
  (2 * (r₁ : ℝ) - 1 / 2 + (1 - (p⁻¹).toReal)) / (2 * (r₁ : ℝ) - 3 / 2 + (1 - (p⁻¹).toReal))

theorem γL2p_def (r₁ : ℕ) (p : ENNReal) :
    γL2p r₁ p =
      (2 * (r₁ : ℝ) - 1 / 2 + (1 - (p⁻¹).toReal)) /
        (2 * (r₁ : ℝ) - 3 / 2 + (1 - (p⁻¹).toReal)) := by
  rfl

/-- Strict ordering $1 < \gamma_{L_2, 1} < \gamma_{L_2, 2} < \gamma_{L_2, 3}$ of the three
critical hyperbolic-cross anisotropy parameters in $L_2(Q)$ whenever $r_2 < r_1$ and
$\mu > 2 r_1 - 1/s + 1/2$. -/
theorem gammaCritL2_ordered {r₁ r₂ : ℕ} {s μ : ℝ} (hr : r₂ < r₁)
    (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ) :
    1 < γL2₁ r₁ r₂ s μ ∧ γL2₁ r₁ r₂ s μ < γL2₂ r₁ r₂ s μ ∧
      γL2₂ r₁ r₂ s μ < γL2₃ r₁ r₂ s μ := by
  have hr_diff : (1 : ℝ) ≤ (r₁ : ℝ) - (r₂ : ℝ) := by
    linarith [show (r₂ : ℝ) + 1 ≤ (r₁ : ℝ) by exact_mod_cast (show r₂ + 1 ≤ r₁ from hr)]
  set X : ℝ := μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2
  set d : ℝ := 2 * ((r₁ : ℝ) - (r₂ : ℝ))
  have hX : 0 < X := by dsimp [X]; linarith
  have hd : 2 ≤ d := by dsimp [d]; linarith
  rw [γL2₁_def, γL2₂_def, γL2₃_def,
    show μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2 = X + 1 by dsimp [X]; ring,
    show μ - 2 * (r₂ : ℝ) + 1 / s - 1 / 2 = X + d by dsimp [X, d]; ring,
    show μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2 = X + d + 1 by dsimp [X, d]; ring]
  exact ⟨(one_lt_div (by linarith)).mpr (by linarith),
    div_lt_div_of_pos_right (by linarith) (by linarith),
    (div_lt_div_iff₀ (by linarith) hX).mpr (by nlinarith)⟩

private lemma toReal_inv_le_one_of_one_le {p : ENNReal} (hp : 1 ≤ p) :
    (p⁻¹).toReal ≤ 1 := by
  by_cases htop : p = ⊤
  · subst htop; simp
  · have hinv : p⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hp
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hinv

/-- Strict inequality $1 < \gamma_{L_2, p}$ for $1 \le p \le \infty$ and $1 \le r_1$. -/
theorem one_lt_γL2p {r₁ : ℕ} {p : ENNReal} (hp : 1 ≤ p) (hr₁ : 1 ≤ r₁) :
    1 < γL2p r₁ p := by
  have hinv : (p⁻¹).toReal ≤ 1 := toReal_inv_le_one_of_one_le hp
  have hr_cast : (1 : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr₁
  rw [γL2p_def, one_lt_div (by linarith)]; linarith

lemma half_le_log_of_two_le {n : ℝ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ≤ Real.log n := by
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr two_pos)
  rw [Real.log_inv] at h1
  exact (by linarith : (1 / 2 : ℝ) ≤ Real.log 2).trans (Real.log_le_log two_pos hn)

lemma log_rpow_le_log_rpow_of_le {n e₁ e₂ : ℝ} (hn : 2 ≤ n) (he : e₁ ≤ e₂) :
    (Real.log n) ^ e₁ ≤ (2 : ℝ) ^ (e₂ - e₁) * (Real.log n) ^ e₂ := by
  have hlog : (1 / 2 : ℝ) ≤ Real.log n := half_le_log_of_two_le hn
  have hlog_pos : 0 < Real.log n := by linarith
  have hpow : (1 : ℝ) ≤ (2 * Real.log n) ^ (e₂ - e₁) :=
    Real.one_le_rpow (by linarith) (by linarith)
  rw [Real.mul_rpow zero_le_two hlog_pos.le] at hpow
  calc (Real.log n) ^ e₁
      ≤ ((2 : ℝ) ^ (e₂ - e₁) * (Real.log n) ^ (e₂ - e₁)) * (Real.log n) ^ e₁ :=
        le_mul_of_one_le_left (Real.rpow_nonneg hlog_pos.le _) hpow
    _ = (2 : ℝ) ^ (e₂ - e₁) * ((Real.log n) ^ (e₂ - e₁) * (Real.log n) ^ e₁) := by ring
    _ = (2 : ℝ) ^ (e₂ - e₁) * (Real.log n) ^ e₂ := by
        rw [← Real.rpow_add hlog_pos, sub_add_cancel]

lemma sq_le_const_mul_log_rpow {E C n α β : ℝ} (hC : 0 ≤ C) (hn : 2 ≤ n)
    (hsq : E ^ 2 ≤ C * n ^ (2 * α) * (Real.log n) ^ (2 * β)) :
    E ≤ Real.sqrt C * n ^ α * (Real.log n) ^ β := by
  have hn_pos : 0 < n := by linarith
  have hlog_pos : 0 < Real.log n := by linarith [half_le_log_of_two_le hn]
  have hrhs : C * n ^ (2 * α) * (Real.log n) ^ (2 * β) =
      (Real.sqrt C * n ^ α * (Real.log n) ^ β) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hC, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hlog_pos.le,
      show α * (2 : ℕ) = 2 * α by push_cast; ring, show β * (2 : ℕ) = 2 * β by push_cast; ring]
  rw [hrhs] at hsq
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

lemma fourierLegendreCoeff_basisDerivL2_le_ite {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (k j l m : ℕ) :
    fourierLegendreCoeff (basisDerivL2 r₁ r₂ k j) l m ≤
      if l + r₁ ≤ k ∧ m + r₂ ≤ j then
        (2 : ℝ) ^ (r₁ + r₂ + 1) * Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
          (k : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (j : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
      else 0 := by
  rw [fourierLegendreCoeff_basisDerivL2 hr₁ hr₂ k j l m]
  split_ifs with hle
  · have huni : ∀ {r p q : ℕ}, 1 ≤ r → q + r ≤ p →
        Real.sqrt ((p : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r p q ≤
          Real.sqrt 2 * (p : ℝ) ^ (2 * (r : ℝ) - 3 / 2) := by
      intro r p q hr hpq
      have hp1 : 1 ≤ p := by omega
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp1
      have hsqrt : Real.sqrt ((p : ℝ) + 1 / 2) ≤ Real.sqrt 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by
        calc Real.sqrt ((p : ℝ) + 1 / 2)
            ≤ Real.sqrt (2 * (p : ℝ)) :=
              Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ p by exact_mod_cast hp1])
          _ = Real.sqrt 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by
              rw [Real.sqrt_mul zero_le_two, ← Real.sqrt_eq_rpow]
      have hpow : Polynomial.legendreDerivCoeff r p q ≤ (p : ℝ) ^ (2 * (r : ℝ) - 2) :=
        (Polynomial.legendreDerivCoeff_le_pow hr p q).trans_eq (by
          rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_ofNat, Nat.cast_one]
          congr 1; ring)
      calc Real.sqrt ((p : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r p q
          ≤ (Real.sqrt 2 * (p : ℝ) ^ (1 / 2 : ℝ)) * (p : ℝ) ^ (2 * (r : ℝ) - 2) :=
            mul_le_mul hsqrt hpow (Polynomial.legendreDerivCoeff_nonneg r p q) (by positivity)
        _ = Real.sqrt 2 * ((p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (2 * (r : ℝ) - 2)) := by ring
        _ = Real.sqrt 2 * (p : ℝ) ^ (2 * (r : ℝ) - 3 / 2) := by
            rw [← Real.rpow_add hp_pos]; congr 2; ring
    have hmul := mul_le_mul (huni hr₁ hle.1) (huni hr₂ hle.2)
      (mul_nonneg (Real.sqrt_nonneg _) (Polynomial.legendreDerivCoeff_nonneg r₂ j m))
      (by positivity)
    calc (2 : ℝ) ^ (r₁ + r₂) * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
          Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
          Polynomial.legendreDerivCoeff r₁ k l * Polynomial.legendreDerivCoeff r₂ j m
        = (2 : ℝ) ^ (r₁ + r₂) * Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
            ((Real.sqrt ((k : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l) *
              (Real.sqrt ((j : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₂ j m)) := by ring
      _ ≤ (2 : ℝ) ^ (r₁ + r₂) * Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
            ((Real.sqrt 2 * (k : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2)) *
              (Real.sqrt 2 * (j : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2))) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (2 : ℝ) ^ (r₁ + r₂) * (Real.sqrt 2 * Real.sqrt 2) *
            Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
            (k : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (j : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2) := by ring
      _ = _ := by rw [Real.mul_self_sqrt zero_le_two, pow_succ]
  · rw [not_and_or, not_le, not_le] at hle
    rcases hle with hl | hm
    · rw [Polynomial.legendreDerivCoeff_eq_zero_of_lt hl]; linarith
    · rw [Polynomial.legendreDerivCoeff_eq_zero_of_lt hm]; linarith

/-! ### 2. Inner Hölder and Double-Sum Helpers for Approximation Error -/

/-- Weighted coefficient magnitude $|c_{k, j}| k^{2r_1 - 3/2} j^{2r_2 - 3/2}$ appearing in
derivative remainder estimates. -/
def coeffPowWeight (r₁ r₂ : ℕ) (c : ℕ × ℕ → ℝ) (ij : ℕ × ℕ) : ℝ :=
  |c ij| * (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)

theorem coeffPowWeight_def (r₁ r₂ : ℕ) (c : ℕ × ℕ → ℝ) (ij : ℕ × ℕ) :
    coeffPowWeight r₁ r₂ c ij =
      |c ij| * (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2) := by
  rfl

lemma coeffPowWeight_nonneg (r₁ r₂ : ℕ) (c : ℕ × ℕ → ℝ) (ij : ℕ × ℕ) :
    0 ≤ coeffPowWeight r₁ r₂ c ij := by
  dsimp [coeffPowWeight]; positivity

private lemma summable_and_sq_tsum_ite_coeff_le_of_eq_one {r₁ r₂ : ℕ} {μ : ℝ}
    (P : ℕ × ℕ → Prop) [DecidablePred P] (hP : ∀ ij, P ij → 1 ≤ ij.1 ∧ 1 ≤ ij.2)
    (M : ℝ) (hM : 0 ≤ M)
    (hbd : ∀ ij, P ij →
      (ij.1 : ℝ) ^ (-(μ - 2 * (r₁ : ℝ) + 3 / 2)) *
        (ij.2 : ℝ) ^ (-(μ - 2 * (r₂ : ℝ) + 3 / 2)) ≤ M)
    {f : L2Square} (hf : MemMixedSmoothSpace 1 μ f) :
    Summable (fun ij : ℕ × ℕ ↦
      if P ij then coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ∧
    (∑' ij : ℕ × ℕ,
      if P ij then coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2 ≤
      (mixedSmoothNorm 1 μ f) ^ 2 * M ^ 2 := by
  let a : ℕ × ℕ → ℝ := fun ij ↦ (mixedWeight ij.1 ij.2) ^ μ * |fourierLegendreCoeff f ij.1 ij.2|
  let b : ℕ × ℕ → ℝ := fun ij ↦
    if P ij then (ij.1 : ℝ) ^ (-(μ - 2 * (r₁ : ℝ) + 3 / 2)) *
      (ij.2 : ℝ) ^ (-(μ - 2 * (r₂ : ℝ) + 3 / 2)) else 0
  have ha_nn : ∀ ij, 0 ≤ a ij := fun ij ↦
    mul_nonneg (Real.rpow_nonneg (mixedWeight_pos ij.1 ij.2).le _) (abs_nonneg _)
  have ha : Summable (fun ij ↦ |a ij|) := ((memMixedSmoothSpace_def 1 μ f).mp hf).congr fun ij ↦ by
    dsimp only [a]; rw [one_mul, Real.rpow_one, abs_of_nonneg (ha_nn ij)]
  obtain ⟨hsum_ab, hle_ab⟩ := Real.tsum_mul_le_tsum_mul_of_le a b ha hM fun ij ↦ by
    dsimp only [b]; split_ifs with hij
    · rw [abs_of_nonneg (by positivity)]; exact hbd ij hij
    · rw [abs_zero]; exact hM
  have heq : (fun ij : ℕ × ℕ ↦ |a ij * b ij|) = fun ij ↦
      if P ij then coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0 := by
    ext ij; dsimp only [a, b, coeffPowWeight]; split_ifs with hij
    · rcases hP ij hij with ⟨hk, hj⟩
      have hk_pos : (0 : ℝ) < ij.1 := Nat.cast_pos.mpr hk
      have hj_pos : (0 : ℝ) < ij.2 := Nat.cast_pos.mpr hj
      rw [mixedWeight_eq_mul hk hj, Real.mul_rpow hk_pos.le hj_pos.le,
        abs_of_nonneg (by positivity)]
      calc (ij.1 : ℝ) ^ μ * (ij.2 : ℝ) ^ μ * |fourierLegendreCoeff f ij.1 ij.2| *
            ((ij.1 : ℝ) ^ (-(μ - 2 * (r₁ : ℝ) + 3 / 2)) *
              (ij.2 : ℝ) ^ (-(μ - 2 * (r₂ : ℝ) + 3 / 2)))
          = |fourierLegendreCoeff f ij.1 ij.2| *
              ((ij.1 : ℝ) ^ μ * (ij.1 : ℝ) ^ (-(μ - 2 * (r₁ : ℝ) + 3 / 2))) *
              ((ij.2 : ℝ) ^ μ * (ij.2 : ℝ) ^ (-(μ - 2 * (r₂ : ℝ) + 3 / 2))) := by ring
        _ = _ := by
            rw [← Real.rpow_add hk_pos, ← Real.rpow_add hj_pos,
              show μ + -(μ - 2 * (r₁ : ℝ) + 3 / 2) = 2 * (r₁ : ℝ) - 3 / 2 by ring,
              show μ + -(μ - 2 * (r₂ : ℝ) + 3 / 2) = 2 * (r₂ : ℝ) - 3 / 2 by ring]
    · simp
  have hnorm_eq : ∑' ij, |a ij| = mixedSmoothNorm 1 μ f := by
    have h1 := mixedSmoothNorm_rpow_eq_tsum zero_lt_one μ f
    rw [Real.rpow_one] at h1; rw [h1]; refine tsum_congr fun ij ↦ ?_
    dsimp only [a]; rw [one_mul, Real.rpow_one, abs_of_nonneg (ha_nn ij)]
  rw [heq] at hsum_ab hle_ab; rw [hnorm_eq] at hle_ab
  exact ⟨hsum_ab, (pow_le_pow_left₀
    (tsum_nonneg fun _ ↦ by split_ifs <;> [exact coeffPowWeight_nonneg _ _ _ _; exact le_rfl])
    hle_ab 2).trans_eq (mul_pow _ _ 2)⟩

private lemma summable_and_sq_tsum_ite_coeff_le_of_one_lt {r₁ r₂ : ℕ} {s μ : ℝ}
    (hs : 1 < s) (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ)
    (P : ℕ × ℕ → Prop) [DecidablePred P] (hP : ∀ ij, P ij → 1 ≤ ij.1 ∧ 1 ≤ ij.2)
    {f : L2Square} (hf : MemMixedSmoothSpace s μ f) :
    Summable (fun ij : ℕ × ℕ ↦
      if P ij then coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ∧
    (∑' ij : ℕ × ℕ,
      if P ij then coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2 ≤
      (mixedSmoothNorm s μ f) ^ 2 *
        (∑' ij : ℕ × ℕ,
          if P ij then
            (ij.1 : ℝ) ^ (-(μ - 2 * (r₁ : ℝ) + 3 / 2) * (s / (s - 1))) *
              (ij.2 : ℝ) ^ (-(μ - 2 * (r₂ : ℝ) + 3 / 2) * (s / (s - 1)))
          else 0) ^ (2 * (s - 1) / s) := by
  set β₁ : ℝ := μ - 2 * (r₁ : ℝ) + 3 / 2
  set β₂ : ℝ := μ - 2 * (r₂ : ℝ) + 3 / 2
  set q : ℝ := s / (s - 1)
  have hs_pos : 0 < s := by linarith
  have hsm1_pos : 0 < s - 1 := by linarith
  have hq_pos : 0 < q := div_pos hs_pos hsm1_pos
  have hq1 : -β₁ * q < -1 := by
    have h1 : -β₁ < -(s - 1) / s := by
      have : -(s - 1) / s = -(1 - 1 / s) := by field_simp [hs_pos.ne']
      dsimp [β₁]; linarith
    calc -β₁ * q < (-(s - 1) / s) * (s / (s - 1)) := mul_lt_mul_of_pos_right h1 hq_pos
      _ = -1 := by field_simp [hs_pos.ne', hsm1_pos.ne']
  have hq2 : -β₂ * q < -1 :=
    (mul_le_mul_of_nonneg_right
      (by dsimp [β₁, β₂]; linarith [show (r₂ : ℝ) ≤ r₁ by exact_mod_cast hr])
      hq_pos.le).trans_lt hq1
  let a : ℕ × ℕ → ℝ := fun ij ↦ (mixedWeight ij.1 ij.2) ^ μ * |fourierLegendreCoeff f ij.1 ij.2|
  let b : ℕ × ℕ → ℝ := fun ij ↦ if P ij then (ij.1 : ℝ) ^ (-β₁) * (ij.2 : ℝ) ^ (-β₂) else 0
  have ha : Summable (fun ij ↦ |a ij| ^ s) :=
    ((memMixedSmoothSpace_def s μ f).mp hf).congr fun ij ↦ by
      dsimp only [a]
      rw [abs_of_nonneg
        (mul_nonneg (Real.rpow_nonneg (mixedWeight_pos ij.1 ij.2).le _) (abs_nonneg _)),
      Real.mul_rpow (Real.rpow_nonneg (mixedWeight_pos ij.1 ij.2).le _) (abs_nonneg _),
      ← Real.rpow_mul (mixedWeight_pos ij.1 ij.2).le, mul_comm μ s]
  have hb_eq : (fun ij : ℕ × ℕ ↦ |b ij| ^ q) =
      fun ij ↦ if P ij then (ij.1 : ℝ) ^ (-β₁ * q) * (ij.2 : ℝ) ^ (-β₂ * q) else 0 := by
    ext ij; dsimp only [b]; split_ifs with hij
    · rw [abs_of_nonneg (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
    · rw [abs_zero, Real.zero_rpow hq_pos.ne']
  have hb : Summable (fun ij ↦ |b ij| ^ q) := by
    rw [hb_eq]
    exact Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> first | exact le_rfl | positivity)
      ((Real.summable_nat_rpow.mpr hq1).mul_of_nonneg (Real.summable_nat_rpow.mpr hq2)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity))
  obtain ⟨hsum_ab, hle_ab⟩ := Real.tsum_mul_le_rpow_mul_rpow a b hs ha hb
  have heq : (fun ij : ℕ × ℕ ↦ |a ij * b ij|) = fun ij ↦
      if P ij then coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0 := by
    ext ij; dsimp only [a, b, coeffPowWeight]; split_ifs with hij
    · rcases hP ij hij with ⟨hk, hj⟩
      have hk_pos : (0 : ℝ) < ij.1 := Nat.cast_pos.mpr hk
      have hj_pos : (0 : ℝ) < ij.2 := Nat.cast_pos.mpr hj
      rw [mixedWeight_eq_mul hk hj, Real.mul_rpow hk_pos.le hj_pos.le,
        abs_of_nonneg (by positivity)]
      calc (ij.1 : ℝ) ^ μ * (ij.2 : ℝ) ^ μ * |fourierLegendreCoeff f ij.1 ij.2| *
            ((ij.1 : ℝ) ^ (-β₁) * (ij.2 : ℝ) ^ (-β₂))
          = |fourierLegendreCoeff f ij.1 ij.2| * ((ij.1 : ℝ) ^ μ * (ij.1 : ℝ) ^ (-β₁)) *
              ((ij.2 : ℝ) ^ μ * (ij.2 : ℝ) ^ (-β₂)) := by ring
        _ = _ := by
            rw [← Real.rpow_add hk_pos, ← Real.rpow_add hj_pos,
              show μ + -β₁ = 2 * (r₁ : ℝ) - 3 / 2 by dsimp [β₁]; ring,
              show μ + -β₂ = 2 * (r₂ : ℝ) - 3 / 2 by dsimp [β₂]; ring]
    · simp
  have ha_norm : (∑' ij, |a ij| ^ s) ^ (1 / s) = mixedSmoothNorm s μ f := by
    rw [mixedSmoothNorm_def]; congr 1; refine tsum_congr fun ij ↦ ?_; dsimp only [a]
    rw [abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (mixedWeight_pos ij.1 ij.2).le _) (abs_nonneg _)),
      Real.mul_rpow (Real.rpow_nonneg (mixedWeight_pos ij.1 ij.2).le _) (abs_nonneg _),
      ← Real.rpow_mul (mixedWeight_pos ij.1 ij.2).le, mul_comm μ s]
  rw [heq] at hsum_ab hle_ab; rw [ha_norm, hb_eq] at hle_ab
  refine ⟨hsum_ab, (pow_le_pow_left₀
    (tsum_nonneg fun _ ↦ by split_ifs <;> [exact coeffPowWeight_nonneg _ _ _ _; exact le_rfl])
    hle_ab 2).trans_eq ?_⟩
  rw [mul_pow, ← Real.rpow_natCast (_ ^ ((s - 1) / s)) 2,
    ← Real.rpow_mul (tsum_nonneg fun _ ↦ by split_ifs <;> positivity),
    show (s - 1) / s * (2 : ℕ) = 2 * (s - 1) / s by push_cast; ring]

private lemma tsum_ite_mem_finset_fst {S : Finset ℕ} {g : ℕ → ℕ → ℝ}
    (hg : ∀ k ∈ S, Summable (g k)) :
    Summable (fun ij : ℕ × ℕ ↦ if ij.1 ∈ S then g ij.1 ij.2 else 0) ∧
      (∑' ij : ℕ × ℕ, if ij.1 ∈ S then g ij.1 ij.2 else 0) =
        ∑ k ∈ S, ∑' j : ℕ, g k j := by
  have hsingle : ∀ k ∈ S,
      HasSum (fun ij : ℕ × ℕ ↦ if ij.1 = k then g k ij.2 else 0) (∑' j : ℕ, g k j) := by
    intro k hk
    let ι : ℕ → ℕ × ℕ := fun j ↦ (k, j)
    have hinj : Function.Injective ι := fun _ _ h ↦ (Prod.mk.inj h).2
    have hzero : ∀ ij : ℕ × ℕ, ij ∉ Set.range ι →
        (if ij.1 = k then g k ij.2 else 0) = 0 := fun ij hij ↦
      ite_eq_right_iff.mpr fun heq ↦ False.elim (hij ⟨ij.2, Prod.ext heq.symm rfl⟩)
    have hcomp : ((fun ij : ℕ × ℕ ↦ if ij.1 = k then g k ij.2 else 0) ∘ ι) = g k := by
      ext j; simp [ι]
    exact (hinj.hasSum_iff hzero).mp (hcomp.symm ▸ (hg k hk).hasSum)
  have hsum := hasSum_sum hsingle
  have heq : (fun ij : ℕ × ℕ ↦ ∑ k ∈ S, if ij.1 = k then g k ij.2 else 0) =
      fun ij : ℕ × ℕ ↦ if ij.1 ∈ S then g ij.1 ij.2 else 0 := by ext ij; simp
  rw [heq] at hsum; exact ⟨hsum.summable, hsum.tsum_eq⟩

lemma inner_sq_tail_le {r₁ r₂ : ℕ} {s μ : ℝ} (hs : 1 ≤ s) (hr : r₂ ≤ r₁)
    (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ) :
    ∃ C > 0, ∀ (A₁ A₂ : ℝ), 1 ≤ A₁ → 1 ≤ A₂ → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      Summable (fun ij : ℕ × ℕ ↦
        if (A₁ ≤ (ij.1 : ℝ) ∧ A₂ ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ∧
      (∑' ij : ℕ × ℕ,
        if (A₁ ≤ (ij.1 : ℝ) ∧ A₂ ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2 ≤
      C * (mixedSmoothNorm s μ f) ^ 2 *
        A₁ ^ (-2 * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2)) *
        A₂ ^ (-2 * (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2)) := by
  set α₁ := μ - 2 * (r₁ : ℝ) + 3 / 2
  set α₂ := μ - 2 * (r₂ : ℝ) + 3 / 2
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
  rcases eq_or_lt_of_le hs with rfl | hs1
  · refine ⟨1, zero_lt_one, fun A₁ A₂ hA₁ hA₂ f hf ↦ ?_⟩
    have hα₁_pos : 0 < α₁ := by dsimp [α₁]; linarith [show (1 / (1 : ℝ)) = 1 by norm_num]
    have hα₂_pos : 0 < α₂ := by dsimp [α₂]; linarith [show (1 / (1 : ℝ)) = 1 by norm_num]
    obtain ⟨hsum, hbd⟩ := summable_and_sq_tsum_ite_coeff_le_of_eq_one
      (fun ij ↦ (A₁ ≤ (ij.1 : ℝ) ∧ A₂ ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2)
      (fun _ h ↦ h.2) (A₁ ^ (-α₁) * A₂ ^ (-α₂)) (by positivity)
      (fun ij hij ↦ mul_le_mul
        (Real.rpow_le_rpow_of_nonpos (by linarith) hij.1.1 (by linarith))
        (Real.rpow_le_rpow_of_nonpos (by linarith) hij.1.2 (by linarith))
        (by positivity) (by positivity)) hf
    refine ⟨hsum, hbd.trans_eq ?_⟩
    rw [mul_pow, ← Real.rpow_natCast (A₁ ^ (-α₁)) 2, ← Real.rpow_natCast (A₂ ^ (-α₂)) 2,
      ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith),
      show -α₁ * (2 : ℕ) = -2 * β₁ by dsimp [α₁, β₁]; norm_num; ring,
      show -α₂ * (2 : ℕ) = -2 * β₂ by dsimp [α₂, β₂]; norm_num; ring]; ring
  · set q := s / (s - 1)
    have hs_pos : 0 < s := by linarith
    have hsm1 : 0 < s - 1 := by linarith
    have hq_pos : 0 < q := div_pos hs_pos hsm1
    have hα1_q : -α₁ * q < -1 := by
      have h1 : -α₁ < -(s - 1) / s := by
        have : -(s - 1) / s = -(1 - 1 / s) := by field_simp [hs_pos.ne']
        dsimp [α₁]; linarith
      calc -α₁ * q < (-(s - 1) / s) * (s / (s - 1)) := mul_lt_mul_of_pos_right h1 hq_pos
        _ = -1 := by field_simp [hs_pos.ne', hsm1.ne']
    have hα2_q : -α₂ * q < -1 :=
      (mul_le_mul_of_nonneg_right (by dsimp [α₁, α₂]; linarith) hq_pos.le).trans_lt hα1_q
    obtain ⟨C₁, hC₁, ht1⟩ := Real.tsum_ite_le_rpow_le_of_lt_neg_one hα1_q
    obtain ⟨C₂, hC₂, ht2⟩ := Real.tsum_ite_le_rpow_le_of_lt_neg_one hα2_q
    refine ⟨(C₁ * C₂) ^ (2 * (s - 1) / s), by positivity, fun A₁ A₂ hA₁ hA₂ f hf ↦ ?_⟩
    obtain ⟨hsum, hbd⟩ := summable_and_sq_tsum_ite_coeff_le_of_one_lt hs1 hr hμ
      (fun ij ↦ (A₁ ≤ (ij.1 : ℝ) ∧ A₂ ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2)
      (fun _ h ↦ h.2) hf
    refine ⟨hsum, ?_⟩
    let g₁ : ℕ → ℝ := fun k ↦ if A₁ ≤ (k : ℝ) then (k : ℝ) ^ (-α₁ * q) else 0
    let g₂ : ℕ → ℝ := fun j ↦ if A₂ ≤ (j : ℝ) then (j : ℝ) ^ (-α₂ * q) else 0
    have hg₁ : Summable g₁ := Summable.of_nonneg_of_le
      (fun _ ↦ by dsimp [g₁]; split_ifs <;> positivity)
      (fun _ ↦ by dsimp [g₁]; split_ifs <;> [exact le_rfl; positivity])
      (Real.summable_nat_rpow.mpr hα1_q)
    have hg₂ : Summable g₂ := Summable.of_nonneg_of_le
      (fun _ ↦ by dsimp [g₂]; split_ifs <;> positivity)
      (fun _ ↦ by dsimp [g₂]; split_ifs <;> [exact le_rfl; positivity])
      (Real.summable_nat_rpow.mpr hα2_q)
    have hgp := hg₁.mul_of_nonneg hg₂ (fun _ ↦ by dsimp [g₁]; split_ifs <;> positivity)
      (fun _ ↦ by dsimp [g₂]; split_ifs <;> positivity)
    have hpt : ∀ ij : ℕ × ℕ,
        (if (A₁ ≤ (ij.1 : ℝ) ∧ A₂ ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q) else 0) ≤ g₁ ij.1 * g₂ ij.2 := by
      intro ij; dsimp [g₁, g₂]
      by_cases h1 : (A₁ ≤ (ij.1 : ℝ) ∧ A₂ ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2
      · simp [h1]
      · simp only [h1, ↓reduceIte]; split_ifs <;> positivity
    have hprod_sum : (∑' ij : ℕ × ℕ,
        if (A₁ ≤ (ij.1 : ℝ) ∧ A₂ ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q) else 0) ≤
        (C₁ * C₂) * A₁ ^ (-α₁ * q + 1) * A₂ ^ (-α₂ * q + 1) := by
      calc _ ≤ ∑' ij : ℕ × ℕ, g₁ ij.1 * g₂ ij.2 :=
            (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hpt hgp).tsum_le_tsum
              hpt hgp
        _ = (∑' k, g₁ k) * (∑' j, g₂ j) := (hg₁.tsum_mul_tsum hg₂ hgp).symm
        _ ≤ (C₁ * A₁ ^ (-α₁ * q + 1)) * (C₂ * A₂ ^ (-α₂ * q + 1)) :=
            mul_le_mul (ht1 A₁ hA₁) (ht2 A₂ hA₂)
              (tsum_nonneg fun _ ↦ by dsimp [g₂]; split_ifs <;> positivity) (by positivity)
        _ = (C₁ * C₂) * A₁ ^ (-α₁ * q + 1) * A₂ ^ (-α₂ * q + 1) := by ring
    have hpow_bd : (∑' ij : ℕ × ℕ,
          if (A₁ ≤ (ij.1 : ℝ) ∧ A₂ ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
            (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q) else 0) ^ (2 * (s - 1) / s) ≤
        (C₁ * C₂) ^ (2 * (s - 1) / s) * A₁ ^ (-2 * β₁) * A₂ ^ (-2 * β₂) := by
      calc _ ≤ ((C₁ * C₂) * A₁ ^ (-α₁ * q + 1) * A₂ ^ (-α₂ * q + 1)) ^ (2 * (s - 1) / s) :=
            Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by split_ifs <;> positivity) hprod_sum
              (by positivity)
        _ = (C₁ * C₂) ^ (2 * (s - 1) / s) * A₁ ^ (-2 * β₁) * A₂ ^ (-2 * β₂) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith),
              show (-α₁ * q + 1) * (2 * (s - 1) / s) = -2 * β₁ by
                dsimp [α₁, β₁, q]; field_simp [hs_pos.ne', hsm1.ne']; ring,
              show (-α₂ * q + 1) * (2 * (s - 1) / s) = -2 * β₂ by
                dsimp [α₂, β₂, q]; field_simp [hs_pos.ne', hsm1.ne']; ring]
    exact hbd.trans ((mul_le_mul_of_nonneg_left hpow_bd (sq_nonneg _)).trans_eq (by ring))

private lemma inner_sq_band_holder_core {r₁ r₂ : ℕ} {s μ γ : ℝ} (hs : 1 < s) (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ) (hγ : 0 < γ) :
    let q := s / (s - 1)
    let α₁ := μ - 2 * (r₁ : ℝ) + 3 / 2
    let β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
    ∃ C_j > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (l m : ℕ) {f : L2Square}, MemMixedSmoothSpace s μ f →
      (∑' ij : ℕ × ℕ,
        if (ij.1 ∈ Finset.Icc (l + r₁) ⌊n / ((m + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
            (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2 ≤
      C_j ^ (2 * (s - 1) / s) * (mixedSmoothNorm s μ f) ^ 2 *
        (∑ k ∈ Finset.Icc (l + r₁) ⌊n / ((m + r₂ : ℕ) : ℝ) ^ γ⌋₊,
          (k : ℝ) ^ (-α₁ * q + β₂ * q / γ)) ^ (2 * (s - 1) / s) *
        n ^ (-2 * β₂ / γ) := by
  intro q α₁ β₂
  set α₂ := μ - 2 * (r₂ : ℝ) + 3 / 2
  have hs_pos : 0 < s := by linarith
  have hsm1 : 0 < s - 1 := by linarith
  have hq_pos : 0 < q := div_pos hs_pos hsm1
  have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
  have hα2_q : -α₂ * q < -1 := by
    have hlt : -α₂ < -(s - 1) / s := by
      have : -(s - 1) / s = -(1 - 1 / s) := by field_simp [hs_pos.ne']
      dsimp [α₂]; linarith
    calc -α₂ * q < (-(s - 1) / s) * (s / (s - 1)) := mul_lt_mul_of_pos_right hlt hq_pos
      _ = -1 := by field_simp [hs_pos.ne', hsm1.ne']
  obtain ⟨C_j, hC_j, htj⟩ := Real.tsum_ite_lt_rpow_le_of_lt_neg_one hα2_q
  refine ⟨C_j, hC_j, fun n hn l m f hf ↦ ?_⟩
  have hn_pos : 0 < n := by linarith
  let S := Finset.Icc (l + r₁) ⌊n / ((m + r₂ : ℕ) : ℝ) ^ γ⌋₊
  obtain ⟨_, hbd⟩ := summable_and_sq_tsum_ite_coeff_le_of_one_lt hs hr hμ
    (fun ij ↦ (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2)
    (fun _ h ↦ h.2) hf
  let g : ℕ → ℕ → ℝ := fun k j ↦
    if (n / (k : ℝ)) ^ (1 / γ) < (j : ℝ) then
      (k : ℝ) ^ (-α₁ * q) * (j : ℝ) ^ (-α₂ * q)
    else
      0
  have hg_sum : ∀ k ∈ S, Summable (g k) := fun k _ ↦
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp [g]; split_ifs <;> positivity)
      (fun _ ↦ by dsimp [g]; split_ifs <;> [exact le_rfl; positivity])
      ((Real.summable_nat_rpow.mpr hα2_q).mul_left ((k : ℝ) ^ (-α₁ * q)))
  obtain ⟨hS_sum, hS_eq⟩ := tsum_ite_mem_finset_fst hg_sum
  have hpt : ∀ ij : ℕ × ℕ,
      (if (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
        (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q) else 0) ≤
        if ij.1 ∈ S then g ij.1 ij.2 else 0 := by
    intro ij; dsimp [g]
    by_cases h1 : (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2
    · simp [h1]
    · simp only [h1, ↓reduceIte]; split_ifs <;> positivity
  have hsub : (∑' ij : ℕ × ℕ,
      if (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
        (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q) else 0) ≤ ∑ k ∈ S, ∑' j : ℕ, g k j := by
    rw [← hS_eq]
    exact (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      hpt hS_sum).tsum_le_tsum hpt hS_sum
  have hinner_k : ∀ k ∈ S, (∑' j : ℕ, g k j) ≤
      C_j * n ^ (-β₂ * q / γ) * (k : ℝ) ^ (-α₁ * q + β₂ * q / γ) := by
    intro k hk
    have hk1 : 1 ≤ k := hr₁.trans ((Nat.le_add_left r₁ l).trans (Finset.mem_Icc.mp hk).1)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hk_div : (k : ℝ) ≤ n / ((m + r₂ : ℕ) : ℝ) ^ γ :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (by positivity))
    have hM_nk : 1 ≤ (n / (k : ℝ)) ^ (1 / γ) := by
      have hM1 : (1 : ℝ) ≤ ((m + r₂ : ℕ) : ℝ) ^ γ :=
        Real.one_le_rpow (by exact_mod_cast hr₂.trans (Nat.le_add_left r₂ m)) hγ.le
      exact Real.one_le_rpow
        ((one_le_div hk_pos).mpr (by nlinarith [(le_div_iff₀ (by positivity)).mp hk_div]))
        (one_div_nonneg.mpr hγ.le)
    have hg_fact : (∑' j : ℕ, g k j) = (k : ℝ) ^ (-α₁ * q) *
        ∑' j : ℕ, if (n / (k : ℝ)) ^ (1 / γ) < (j : ℝ) then (j : ℝ) ^ (-α₂ * q) else 0 := by
      rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_; dsimp [g]; split_ifs <;> ring
    rw [hg_fact]
    calc (k : ℝ) ^ (-α₁ * q) * _
        ≤ (k : ℝ) ^ (-α₁ * q) * (C_j * ((n / (k : ℝ)) ^ (1 / γ)) ^ (-α₂ * q + 1)) :=
          mul_le_mul_of_nonneg_left (htj ((n / (k : ℝ)) ^ (1 / γ)) hM_nk) (by positivity)
      _ = C_j * n ^ (-β₂ * q / γ) * ((k : ℝ) ^ (-α₁ * q) * (k : ℝ) ^ (β₂ * q / γ)) := by
          rw [show -α₂ * q + 1 = -β₂ * q by
              dsimp [α₂, β₂, q]; field_simp [hs_pos.ne', hsm1.ne']; ring,
            ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
            Real.div_rpow hn_pos.le hk_pos.le, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le,
            show -(-β₂ * q / γ) = β₂ * q / γ by ring]; ring
      _ = C_j * n ^ (-β₂ * q / γ) * (k : ℝ) ^ (-α₁ * q + β₂ * q / γ) := by
          rw [← Real.rpow_add hk_pos]
  have hsum_k : ∑ k ∈ S, ∑' j : ℕ, g k j ≤
      C_j * n ^ (-β₂ * q / γ) * ∑ k ∈ S, (k : ℝ) ^ (-α₁ * q + β₂ * q / γ) :=
    (Finset.sum_le_sum hinner_k).trans_eq (Finset.mul_sum _ _ _).symm
  have hpow_bd : (∑' ij : ℕ × ℕ,
        if (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q) else 0) ^ (2 * (s - 1) / s) ≤
      C_j ^ (2 * (s - 1) / s) *
        (∑ k ∈ S, (k : ℝ) ^ (-α₁ * q + β₂ * q / γ)) ^ (2 * (s - 1) / s) *
        n ^ (-2 * β₂ / γ) := by
    calc _ ≤ (C_j * n ^ (-β₂ * q / γ) *
            ∑ k ∈ S, (k : ℝ) ^ (-α₁ * q + β₂ * q / γ)) ^ (2 * (s - 1) / s) :=
          Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)
            (hsub.trans hsum_k) (by positivity)
      _ = C_j ^ (2 * (s - 1) / s) *
            (∑ k ∈ S, (k : ℝ) ^ (-α₁ * q + β₂ * q / γ)) ^ (2 * (s - 1) / s) *
            n ^ (-2 * β₂ / γ) := by
          rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity),
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
            show -β₂ * q / γ * (2 * (s - 1) / s) = -2 * β₂ / γ by
              dsimp [q]; field_simp [hs_pos.ne', hsm1.ne', hγ.ne']]; ring
  exact hbd.trans ((mul_le_mul_of_nonneg_left hpow_bd (sq_nonneg _)).trans_eq (by ring))

private lemma beta1_pos_of_cond {r₁ : ℕ} {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ) :
    0 < μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2 := by
  have : 1 / s ≤ 1 := div_le_one_of_le₀ hs (by linarith)
  linarith

private lemma rpow_band_base_le {n γ β₁ β₂ : ℝ} (hn_pos : 0 < n)
    (hβ₂_pos : 0 < β₂) {k j : ℝ} (hk_pos : 0 < k) (hj_lt : (n / k) ^ (1 / γ) < j) :
    k ^ (-β₁) * j ^ (-β₂) ≤ n ^ (-β₂ / γ) * k ^ (β₂ / γ - β₁) := by
  calc k ^ (-β₁) * j ^ (-β₂)
      ≤ k ^ (-β₁) * ((n / k) ^ (1 / γ)) ^ (-β₂) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hj_lt.le (by linarith))
          (by positivity)
    _ = n ^ (-β₂ / γ) * k ^ (β₂ / γ - β₁) := by
        rw [← Real.rpow_mul (by positivity), Real.div_rpow hn_pos.le hk_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg hk_pos.le,
          show 1 / γ * -β₂ = -β₂ / γ by ring, show -(-β₂ / γ) = β₂ / γ by ring,
          ← mul_assoc, mul_comm _ (n ^ (-β₂ / γ)), mul_assoc, ← Real.rpow_add hk_pos,
          show -β₁ + β₂ / γ = β₂ / γ - β₁ by ring]

private lemma band_holder_rpow_step {lhs A S B p D : ℝ}
    (hSB : S ≤ B) (hcore : lhs ≤ A * S ^ p * D)
    (hS_nn : 0 ≤ S) (hA : 0 ≤ A) (hp : 0 ≤ p) (hD : 0 ≤ D) :
    lhs ≤ A * B ^ p * D :=
  hcore.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hS_nn hSB hp) hA) hD)

lemma inner_sq_band_lt_le {r₁ r₂ : ℕ} {s μ γ : ℝ} (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ)
    (hγ : 1 ≤ γ) (hγ_lt : γ < γL2₂ r₁ r₂ s μ) :
    ∃ C > 0, ∀ (n : ℝ), 2 ≤ n → ∀ l m : ℕ,
      (l, m) ∈ Real.hyperbolicCrossShift r₁ r₂ n γ →
      ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      (∑' ij : ℕ × ℕ,
        if (ij.1 ∈ Finset.Icc (l + r₁) ⌊n / ((m + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
            (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2 ≤
      C * (mixedSmoothNorm s μ f) ^ 2 *
        n ^ (-2 * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2)) *
        ((m + r₂ : ℕ) : ℝ) ^
          (2 * (γ * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) - (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2))) := by
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  have hβ₁_pos : 0 < β₁ := beta1_pos_of_cond hs hμ
  have hγ_pos : 0 < γ := by linarith
  have hdiff_pos : 0 < β₂ / γ - β₁ := by
    rw [γL2₂_def] at hγ_lt
    have hlt : γ * β₁ < β₂ := (lt_div_iff₀ hβ₁_pos).mp hγ_lt
    linarith [(lt_div_iff₀ hγ_pos).mpr (by linarith : β₁ * γ < β₂)]
  rcases eq_or_lt_of_le hs with rfl | hs1
  · refine ⟨1, zero_lt_one, fun n hn l m _ f hf ↦ ?_⟩
    set M := ((m + r₂ : ℕ) : ℝ)
    have hn_pos : 0 < n := by linarith
    have hM_pos : 0 < M := by dsimp [M]; exact Nat.cast_pos.mpr (by omega)
    obtain ⟨_, hbd⟩ := summable_and_sq_tsum_ite_coeff_le_of_eq_one (r₁ := r₁) (r₂ := r₂)
      (fun ij ↦ (ij.1 ∈ Finset.Icc (l + r₁) ⌊n / M ^ γ⌋₊ ∧
        (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2)
      (fun _ h ↦ h.2) (n ^ (-β₁) * M ^ (γ * β₁ - β₂)) (by positivity)
      (fun ij hij ↦ by
        have hk_pos : (0 : ℝ) < ij.1 := Nat.cast_pos.mpr hij.2.1
        have hk_le : (ij.1 : ℝ) ≤ n / M ^ γ :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hij.1.1).2).trans (Nat.floor_le (by positivity))
        rw [show μ - 2 * (r₁ : ℝ) + 3 / 2 = β₁ by dsimp [β₁]; norm_num; ring,
          show μ - 2 * (r₂ : ℝ) + 3 / 2 = β₂ by dsimp [β₂]; norm_num; ring]
        have hβ₂_pos : 0 < β₂ := by
          have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
          dsimp [β₂]; linarith [show (1 / (1 : ℝ)) = 1 by norm_num]
        calc (ij.1 : ℝ) ^ (-β₁) * (ij.2 : ℝ) ^ (-β₂)
            ≤ n ^ (-β₂ / γ) * (ij.1 : ℝ) ^ (β₂ / γ - β₁) :=
              rpow_band_base_le hn_pos hβ₂_pos hk_pos hij.1.2
          _ ≤ n ^ (-β₂ / γ) * (n / M ^ γ) ^ (β₂ / γ - β₁) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk_pos.le hk_le hdiff_pos.le)
                (by positivity)
          _ = n ^ (-β₁) * M ^ (γ * β₁ - β₂) := by
              rw [Real.div_rpow hn_pos.le (by positivity), div_eq_mul_inv (n ^ (β₂ / γ - β₁)),
                ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity),
                ← mul_assoc, ← Real.rpow_add hn_pos, show -β₂ / γ + (β₂ / γ - β₁) = -β₁ by ring,
                show γ * -(β₂ / γ - β₁) = γ * β₁ - β₂ by field_simp [hγ_pos.ne']; ring]) hf
    refine hbd.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (n ^ (-β₁)) 2, ← Real.rpow_natCast (M ^ (γ * β₁ - β₂)) 2,
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hM_pos.le,
      show -β₁ * (2 : ℕ) = -2 * β₁ by push_cast; ring,
      show (γ * β₁ - β₂) * (2 : ℕ) = 2 * (γ * β₁ - β₂) by push_cast; ring]
    ring
  · set q := s / (s - 1)
    have hs_pos : 0 < s := by linarith
    have hsm1 : 0 < s - 1 := by linarith
    have hq_pos : 0 < q := div_pos hs_pos hsm1
    have hκ : -1 < (β₂ / γ - β₁) * q - 1 := by nlinarith [mul_pos hdiff_pos hq_pos]
    obtain ⟨C_k, hC_k, htk⟩ := Real.sum_rpow_Icc_le_of_neg_one_lt hκ
    obtain ⟨C_j, hC_j, hcore⟩ := inner_sq_band_holder_core hs1 hr₁ hr₂ hr hμ hγ_pos
    refine ⟨(C_j * C_k) ^ (2 * (s - 1) / s), by positivity, fun n hn l m hlm f hf ↦ ?_⟩
    set M := ((m + r₂ : ℕ) : ℝ)
    have hM_pos : 0 < M := by dsimp [M]; exact Nat.cast_pos.mpr (by omega)
    have hn_pos : 0 < n := by linarith
    have hfl_le : l + r₁ ≤ ⌊n / M ^ γ⌋₊ :=
      Nat.le_floor ((le_div_iff₀ (by positivity)).mpr
        ((Real.mem_hyperbolicCrossShift_iff hr₁ hr₂ hγ).mp hlm))
    have hsum_k : ∑ k ∈ Finset.Icc (l + r₁) ⌊n / M ^ γ⌋₊,
        (k : ℝ) ^ (-(μ - 2 * (r₁ : ℝ) + 3 / 2) * q + β₂ * q / γ) ≤
        C_k * (n / M ^ γ) ^ ((β₂ / γ - β₁) * q) := by
      simp_rw [show -(μ - 2 * (r₁ : ℝ) + 3 / 2) * q + β₂ * q / γ = (β₂ / γ - β₁) * q - 1 by
        dsimp [β₁, q]; field_simp [hs_pos.ne', hsm1.ne', hγ_pos.ne']; ring]
      refine (htk (l + r₁) ⌊n / M ^ γ⌋₊ (by omega) hfl_le).trans ?_
      rw [sub_add_cancel]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity))
          (mul_pos hdiff_pos hq_pos).le) hC_k.le
    refine (band_holder_rpow_step hsum_k (hcore n hn l m hf)
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity) (by positivity)
      (by positivity)).trans_eq ?_
    rw [Real.mul_rpow hC_k.le (by positivity), Real.mul_rpow hC_j.le hC_k.le,
      ← Real.rpow_mul (by positivity), Real.div_rpow hn_pos.le (by positivity),
      ← Real.rpow_mul hM_pos.le, div_eq_mul_inv (n ^ _), ← Real.rpow_neg hM_pos.le,
      show -(γ * ((β₂ / γ - β₁) * q * (2 * (s - 1) / s))) = 2 * (γ * β₁ - β₂) by
        dsimp [q]; field_simp [hs_pos.ne', hsm1.ne', hγ_pos.ne']; ring]
    calc C_j ^ (2 * (s - 1) / s) * mixedSmoothNorm s μ f ^ 2 *
          (C_k ^ (2 * (s - 1) / s) *
            (n ^ ((β₂ / γ - β₁) * q * (2 * (s - 1) / s)) * M ^ (2 * (γ * β₁ - β₂)))) *
          n ^ (-2 * β₂ / γ)
        = (C_j ^ (2 * (s - 1) / s) * C_k ^ (2 * (s - 1) / s)) * mixedSmoothNorm s μ f ^ 2 *
            (n ^ (-2 * β₂ / γ) * n ^ ((β₂ / γ - β₁) * q * (2 * (s - 1) / s))) *
            M ^ (2 * (γ * β₁ - β₂)) := by ring
      _ = _ := by
          rw [← Real.rpow_add hn_pos,
            show -2 * β₂ / γ + (β₂ / γ - β₁) * q * (2 * (s - 1) / s) = -2 * β₁ by
              dsimp [q]; field_simp [hs_pos.ne', hsm1.ne', hγ_pos.ne']; ring]

lemma inner_sq_band_eq_le {r₁ r₂ : ℕ} {s μ γ : ℝ} (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ)
    (hγ : 1 ≤ γ) (hγ_eq : γ = γL2₂ r₁ r₂ s μ) :
    ∃ C > 0, ∀ (n : ℝ), 2 ≤ n → ∀ l m : ℕ,
      (l, m) ∈ Real.hyperbolicCrossShift r₁ r₂ n γ →
      ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      (∑' ij : ℕ × ℕ,
        if (ij.1 ∈ Finset.Icc (l + r₁) ⌊n / ((m + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
            (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2 ≤
      C * (mixedSmoothNorm s μ f) ^ 2 *
        n ^ (-2 * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2)) *
        (Real.log n) ^ (2 * (1 - 1 / s)) := by
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  have hβ₁_pos : 0 < β₁ := beta1_pos_of_cond hs hμ
  have hγ_pos : 0 < γ := by linarith
  have hβ₂_pos : 0 < β₂ := by
    have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
    dsimp [β₁, β₂] at hβ₁_pos ⊢; linarith
  have hratio : β₂ / γ = β₁ := by
    rw [hγ_eq, γL2₂_def]; change β₂ / (β₂ / β₁) = β₁; field_simp [hβ₁_pos.ne', hβ₂_pos.ne']
  rcases eq_or_lt_of_le hs with rfl | hs1
  · refine ⟨1, zero_lt_one, fun n hn l m _ f hf ↦ ?_⟩
    set M := ((m + r₂ : ℕ) : ℝ)
    have hn_pos : 0 < n := by linarith
    obtain ⟨_, hbd⟩ := summable_and_sq_tsum_ite_coeff_le_of_eq_one (r₁ := r₁) (r₂ := r₂)
      (fun ij ↦ (ij.1 ∈ Finset.Icc (l + r₁) ⌊n / M ^ γ⌋₊ ∧
        (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2)
      (fun _ h ↦ h.2) (n ^ (-β₁)) (by positivity) (fun ij hij ↦ by
        have hk_pos : (0 : ℝ) < ij.1 := Nat.cast_pos.mpr hij.2.1
        rw [show μ - 2 * (r₁ : ℝ) + 3 / 2 = β₁ by dsimp [β₁]; norm_num; ring,
          show μ - 2 * (r₂ : ℝ) + 3 / 2 = β₂ by dsimp [β₂]; norm_num; ring]
        calc (ij.1 : ℝ) ^ (-β₁) * (ij.2 : ℝ) ^ (-β₂)
            ≤ n ^ (-β₂ / γ) * (ij.1 : ℝ) ^ (β₂ / γ - β₁) :=
              rpow_band_base_le hn_pos hβ₂_pos hk_pos hij.1.2
          _ = n ^ (-β₁) := by
              rw [show -β₂ / γ = -β₁ by rw [neg_div, hratio], hratio,
                show β₁ - β₁ = 0 by ring, Real.rpow_zero,
                mul_one]) hf
    refine hbd.trans_eq ?_
    rw [← Real.rpow_natCast (n ^ (-β₁)) 2, ← Real.rpow_mul hn_pos.le,
      show -β₁ * (2 : ℕ) = -2 * β₁ by push_cast; ring]
    simp
  · set q := s / (s - 1)
    have hs_pos : 0 < s := by linarith
    have hsm1 : 0 < s - 1 := by linarith
    obtain ⟨C_j, hC_j, hcore⟩ := inner_sq_band_holder_core hs1 hr₁ hr₂ hr hμ hγ_pos
    refine ⟨(3 * C_j) ^ (2 * (s - 1) / s), by positivity, fun n hn l m _ f hf ↦ ?_⟩
    set M := ((m + r₂ : ℕ) : ℝ)
    have hMγ_one : 1 ≤ M ^ γ :=
      Real.one_le_rpow (by dsimp [M]; exact_mod_cast hr₂.trans (Nat.le_add_left r₂ m)) hγ_pos.le
    have hn_pos : 0 < n := by linarith
    have hlog_nn : 0 ≤ Real.log n := (half_le_log_of_two_le hn).trans' (by norm_num)
    have hS_sub : Finset.Icc (l + r₁) ⌊n / M ^ γ⌋₊ ⊆
        (Finset.Icc 1 ⌊n⌋₊).filter (fun k : ℕ ↦ (1 : ℝ) ≤ (k : ℝ)) := by
      intro k hk; rw [Finset.mem_Icc] at hk
      have hk1 : 1 ≤ k := hr₁.trans ((Nat.le_add_left r₁ l).trans hk.1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk.2.trans
        (Nat.floor_mono (div_le_self hn_pos.le hMγ_one))⟩, by exact_mod_cast hk1⟩
    have hsum_k : ∑ k ∈ Finset.Icc (l + r₁) ⌊n / M ^ γ⌋₊,
        (k : ℝ) ^ (-(μ - 2 * (r₁ : ℝ) + 3 / 2) * q + β₂ * q / γ) ≤ 3 * Real.log n := by
      simp_rw [show -(μ - 2 * (r₁ : ℝ) + 3 / 2) * q + β₂ * q / γ = -1 by
        rw [show β₂ * q / γ = β₁ * q by rw [← hratio]; ring]
        dsimp [β₁, q]; field_simp [hs_pos.ne', hsm1.ne']; ring]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity).trans
        (Real.sum_rpow_neg_one_filter_le le_rfl hn)
    refine (band_holder_rpow_step hsum_k (hcore n hn l m hf)
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity) (by positivity)
      (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hlog_nn, Real.mul_rpow (by positivity) (by positivity),
      show -2 * β₂ / γ = -2 * β₁ by rw [← hratio]; ring,
      show 2 * (s - 1) / s = 2 * (1 - 1 / s) by field_simp [hs_pos.ne']]
    ring

lemma inner_sq_band_gt_le {r₁ r₂ : ℕ} {s μ γ : ℝ} (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ)
    (hγ : 1 ≤ γ) (hγ_gt : γL2₂ r₁ r₂ s μ < γ) :
    ∃ C > 0, ∀ (n : ℝ), 2 ≤ n → ∀ l m : ℕ,
      (l, m) ∈ Real.hyperbolicCrossShift r₁ r₂ n γ →
      ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      (∑' ij : ℕ × ℕ,
        if (ij.1 ∈ Finset.Icc (l + r₁) ⌊n / ((m + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
            (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          coeffPowWeight r₁ r₂ (fun p ↦ fourierLegendreCoeff f p.1 p.2) ij else 0) ^ 2 ≤
      C * (mixedSmoothNorm s μ f) ^ 2 *
        n ^ (-2 * (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) / γ) *
        ((l + r₁ : ℕ) : ℝ) ^
          (2 * ((μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) / γ - (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2))) := by
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  have hβ₁_pos : 0 < β₁ := beta1_pos_of_cond hs hμ
  have hγ_pos : 0 < γ := by linarith
  have hdiff_neg : β₂ / γ - β₁ < 0 := by
    rw [γL2₂_def] at hγ_gt
    have hgt : β₂ < γ * β₁ := (div_lt_iff₀ hβ₁_pos).mp hγ_gt
    linarith [(div_lt_iff₀ hγ_pos).mpr (by linarith : β₂ < β₁ * γ)]
  rcases eq_or_lt_of_le hs with rfl | hs1
  · refine ⟨1, zero_lt_one, fun n hn l m _ f hf ↦ ?_⟩
    set L := ((l + r₁ : ℕ) : ℝ)
    set M := ((m + r₂ : ℕ) : ℝ)
    have hL_pos : 0 < L := by dsimp [L]; exact Nat.cast_pos.mpr (by omega)
    have hn_pos : 0 < n := by linarith
    obtain ⟨_, hbd⟩ := summable_and_sq_tsum_ite_coeff_le_of_eq_one (r₁ := r₁) (r₂ := r₂)
      (fun ij ↦ (ij.1 ∈ Finset.Icc (l + r₁) ⌊n / M ^ γ⌋₊ ∧
        (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2)
      (fun _ h ↦ h.2) (n ^ (-β₂ / γ) * L ^ (β₂ / γ - β₁)) (by positivity)
      (fun ij hij ↦ by
        have hk_pos : (0 : ℝ) < ij.1 := Nat.cast_pos.mpr hij.2.1
        have hk_ge : L ≤ (ij.1 : ℝ) := by dsimp [L]; exact_mod_cast (Finset.mem_Icc.mp hij.1.1).1
        rw [show μ - 2 * (r₁ : ℝ) + 3 / 2 = β₁ by dsimp [β₁]; norm_num; ring,
          show μ - 2 * (r₂ : ℝ) + 3 / 2 = β₂ by dsimp [β₂]; norm_num; ring]
        have hβ₂_pos : 0 < β₂ := by
          have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
          dsimp [β₂]; linarith [show (1 / (1 : ℝ)) = 1 by norm_num]
        calc (ij.1 : ℝ) ^ (-β₁) * (ij.2 : ℝ) ^ (-β₂)
            ≤ n ^ (-β₂ / γ) * (ij.1 : ℝ) ^ (β₂ / γ - β₁) :=
              rpow_band_base_le hn_pos hβ₂_pos hk_pos hij.1.2
          _ ≤ n ^ (-β₂ / γ) * L ^ (β₂ / γ - β₁) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hL_pos hk_ge hdiff_neg.le)
                (by positivity)) hf
    refine hbd.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (n ^ (-β₂ / γ)) 2,
      ← Real.rpow_natCast (L ^ (β₂ / γ - β₁)) 2,
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hL_pos.le,
      show (-β₂ / γ) * (2 : ℕ) = -2 * β₂ / γ by push_cast; ring,
      show (β₂ / γ - β₁) * (2 : ℕ) = 2 * (β₂ / γ - β₁) by push_cast; ring]
    ring
  · set q := s / (s - 1)
    have hs_pos : 0 < s := by linarith
    have hsm1 : 0 < s - 1 := by linarith
    have hq_pos : 0 < q := div_pos hs_pos hsm1
    have hκ : (β₂ / γ - β₁) * q - 1 < -1 := by nlinarith [mul_neg_of_neg_of_pos hdiff_neg hq_pos]
    obtain ⟨C_k, hC_k, htk⟩ := Real.sum_rpow_filter_le_of_lt_neg_one hκ
    obtain ⟨C_j, hC_j, hcore⟩ := inner_sq_band_holder_core hs1 hr₁ hr₂ hr hμ hγ_pos
    refine ⟨(C_j * C_k) ^ (2 * (s - 1) / s), by positivity, fun n hn l m _ f hf ↦ ?_⟩
    set L := ((l + r₁ : ℕ) : ℝ)
    set M := ((m + r₂ : ℕ) : ℝ)
    have hL_one : 1 ≤ L := by dsimp [L]; exact_mod_cast hr₁.trans (Nat.le_add_left r₁ l)
    have hL_pos : 0 < L := by linarith
    have hS_sub : Finset.Icc (l + r₁) ⌊n / M ^ γ⌋₊ ⊆
        (Finset.Icc 1 ⌊n / M ^ γ⌋₊).filter (fun k : ℕ ↦ L ≤ (k : ℝ)) := by
      intro k hk; rw [Finset.mem_Icc] at hk
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr₁.trans ((Nat.le_add_left r₁ l).trans hk.1), hk.2⟩,
          by dsimp [L]; exact_mod_cast hk.1⟩
    have hsum_k : ∑ k ∈ Finset.Icc (l + r₁) ⌊n / M ^ γ⌋₊,
        (k : ℝ) ^ (-(μ - 2 * (r₁ : ℝ) + 3 / 2) * q + β₂ * q / γ) ≤
        C_k * L ^ ((β₂ / γ - β₁) * q) := by
      simp_rw [show -(μ - 2 * (r₁ : ℝ) + 3 / 2) * q + β₂ * q / γ = (β₂ / γ - β₁) * q - 1 by
        dsimp [β₁, q]; field_simp [hs_pos.ne', hsm1.ne', hγ_pos.ne']; ring]
      have h1 := htk L (n / M ^ γ) hL_one
      rw [sub_add_cancel] at h1
      exact (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity).trans h1
    refine (band_holder_rpow_step hsum_k (hcore n hn l m hf)
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity) (by positivity)
      (by positivity)).trans_eq ?_
    rw [Real.mul_rpow hC_k.le (by positivity), ← Real.rpow_mul hL_pos.le,
      show (β₂ / γ - β₁) * q * (2 * (s - 1) / s) = 2 * (β₂ / γ - β₁) by
        dsimp [q]; field_simp [hs_pos.ne', hsm1.ne'],
      Real.mul_rpow hC_j.le hC_k.le]; ring

lemma outer_complement_sq_bound {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {γ a₁ a₂ : ℝ} (hγ : 1 ≤ γ) (ha₁ : 2 < a₁) (ha₂ : 2 < a₂)
    (hθ : -1 ≤ 1 - a₁ + (a₂ - 2) / γ) :
    ∃ C > 0, ∀ n : ℝ, 2 ≤ n →
      Summable (fun lm : ℕ × ℕ ↦
        if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
          ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            ((lm.1 + r₁ : ℕ) : ℝ) ^ (-a₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-a₂) else 0) ∧
      (∑' lm : ℕ × ℕ,
        if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
          ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            ((lm.1 + r₁ : ℕ) : ℝ) ^ (-a₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-a₂) else 0) ≤
        C * n ^ (2 - a₁) *
          (if 1 - a₁ + (a₂ - 2) / γ = -1 then Real.log n else 1) := by
  have hγ_pos : 0 < γ := by linarith
  have hs1 := Real.summable_nat_add_rpow_of_lt_neg_one (by linarith : 1 - a₁ < -1) r₁ hr₁
  have hs2 := Real.summable_nat_add_rpow_of_lt_neg_one (by linarith : 1 - a₂ < -1) r₂ hr₂
  have hC2_pos : 0 < ∑' m : ℕ, ((m + r₂ : ℕ) : ℝ) ^ (1 - a₂) :=
    (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < 0 + r₂)) _).trans_le
      (hs2.le_tsum 0 fun _ _ ↦ by positivity)
  obtain ⟨C_tail, hC_tail, htail⟩ :=
    Real.tsum_ite_lt_rpow_le_of_lt_neg_one (by linarith : 1 - a₁ < -1)
  have hmaj : Summable (fun lm : ℕ × ℕ ↦
      ((lm.1 + r₁ : ℕ) : ℝ) ^ (1 - a₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (1 - a₂)) :=
    hs1.mul_of_nonneg hs2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hpt_maj : ∀ lm : ℕ × ℕ,
      ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
        ((lm.1 + r₁ : ℕ) : ℝ) ^ (-a₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-a₂) ≤
        ((lm.1 + r₁ : ℕ) : ℝ) ^ (1 - a₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (1 - a₂) := by
    rintro ⟨l, m⟩
    have hl_pos : (0 : ℝ) < ((l + r₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < ((m + r₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hl_le : (l : ℝ) + 1 / 2 ≤ ((l + r₁ : ℕ) : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ r₁ by exact_mod_cast hr₁]
    have hm_le : (m : ℝ) + 1 / 2 ≤ ((m + r₂ : ℕ) : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ r₂ by exact_mod_cast hr₂]
    calc ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          ((l + r₁ : ℕ) : ℝ) ^ (-a₁) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂)
        = (((l : ℝ) + 1 / 2) * ((l + r₁ : ℕ) : ℝ) ^ (-a₁)) *
            (((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂)) := by ring
      _ ≤ (((l + r₁ : ℕ) : ℝ) * ((l + r₁ : ℕ) : ℝ) ^ (-a₁)) *
            (((m + r₂ : ℕ) : ℝ) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hl_le (by positivity))
            (mul_le_mul_of_nonneg_right hm_le (by positivity)) (by positivity) (by positivity)
      _ = ((l + r₁ : ℕ) : ℝ) ^ (1 - a₁) * ((m + r₂ : ℕ) : ℝ) ^ (1 - a₂) := by
          conv_lhs => lhs; lhs; rw [← Real.rpow_one (((l + r₁ : ℕ) : ℝ))]
          conv_lhs => rhs; lhs; rw [← Real.rpow_one (((m + r₂ : ℕ) : ℝ))]
          rw [← Real.rpow_add hl_pos, ← Real.rpow_add hm_pos, ← sub_eq_add_neg, ← sub_eq_add_neg]
  have hpart1 : ∃ C₁ > 0, ∀ n : ℝ, 2 ≤ n →
      ∑ l ∈ Finset.Icc 0 ⌊n⌋₊, ((l : ℝ) + 1 / 2) * ((l + r₁ : ℕ) : ℝ) ^ (-a₁) *
        (∑' m : ℕ, if n < ((l + r₁ : ℕ) : ℝ) * ((m + r₂ : ℕ) : ℝ) ^ γ
          then ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂) else 0) ≤
        C₁ * n ^ (2 - a₁) * (if 1 - a₁ + (a₂ - 2) / γ = -1 then Real.log n else 1) := by
    rcases eq_or_lt_of_le hθ with hcrit | hreg
    · obtain ⟨C₁, hC₁, hbd⟩ :=
        Real.sum_Icc_mul_tsum_ite_hyperbolic_le_log hr₁ hr₂ hγ_pos ha₂ hcrit.symm
      exact ⟨C₁, hC₁, fun n hn ↦ by simpa [hcrit.symm] using hbd n hn⟩
    · obtain ⟨C₁, hC₁, hbd⟩ :=
        Real.sum_Icc_mul_tsum_ite_hyperbolic_le hr₁ hr₂ hγ_pos ha₂ hreg
      exact ⟨C₁, hC₁, fun n hn ↦ by simpa [hreg.ne'] using hbd n hn⟩
  obtain ⟨C₁, hC₁, hbd1⟩ := hpart1
  refine ⟨C₁ + 2 * C_tail * ∑' m : ℕ, ((m + r₂ : ℕ) : ℝ) ^ (1 - a₂), by positivity, fun n hn ↦ ?_⟩
  have hlog : 1 / 2 ≤ Real.log n := half_le_log_of_two_le hn
  let F : ℕ × ℕ → ℝ := fun lm ↦
    if lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ then
      ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
        ((lm.1 + r₁ : ℕ) : ℝ) ^ (-a₁) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (-a₂) else 0
  have hF_nn : ∀ lm, 0 ≤ F lm := fun lm ↦ by
    dsimp [F]; by_cases h : lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ
    · rw [ite_eq_left_iff.mpr fun h1 ↦ absurd h h1]; positivity
    · rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h]
  have hF_sum : Summable F := Summable.of_nonneg_of_le hF_nn (fun lm ↦ by
    dsimp [F]; by_cases h : lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ
    · rw [ite_eq_left_iff.mpr fun h1 ↦ absurd h h1]; exact hpt_maj lm
    · rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h]; positivity) hmaj
  refine ⟨hF_sum, ?_⟩
  let F₁ : ℕ × ℕ → ℝ := fun lm ↦ if lm.1 ∈ Finset.Icc 0 ⌊n⌋₊ then F lm else 0
  let F₂ : ℕ × ℕ → ℝ := fun lm ↦ if lm.1 ∉ Finset.Icc 0 ⌊n⌋₊ then F lm else 0
  have hF₁_sum : Summable F₁ := Summable.of_nonneg_of_le
    (fun lm ↦ by dsimp [F₁]; by_cases h : lm.1 ∈ Finset.Icc 0 ⌊n⌋₊ <;> simp [h, hF_nn lm])
    (fun lm ↦ by dsimp [F₁]; by_cases h : lm.1 ∈ Finset.Icc 0 ⌊n⌋₊ <;> simp [h, hF_nn lm]) hF_sum
  have hF₂_sum : Summable F₂ := Summable.of_nonneg_of_le
    (fun lm ↦ by dsimp [F₂]; by_cases h : lm.1 ∈ Finset.Icc 0 ⌊n⌋₊ <;> simp [h, hF_nn lm])
    (fun lm ↦ by dsimp [F₂]; by_cases h : lm.1 ∈ Finset.Icc 0 ⌊n⌋₊ <;> simp [h, hF_nn lm]) hF_sum
  have hsplit : ∑' lm, F lm = (∑' lm, F₁ lm) + ∑' lm, F₂ lm := by
    rw [← hF₁_sum.tsum_add hF₂_sum]; refine tsum_congr fun lm ↦ ?_
    dsimp [F₁, F₂]; by_cases h : lm.1 ∈ Finset.Icc 0 ⌊n⌋₊ <;> simp [h]
  have hsum1 : ∑' lm, F₁ lm ≤
      C₁ * n ^ (2 - a₁) * (if 1 - a₁ + (a₂ - 2) / γ = -1 then Real.log n else 1) := by
    let g : ℕ → ℕ → ℝ := fun l m ↦
      ((l : ℝ) + 1 / 2) * ((l + r₁ : ℕ) : ℝ) ^ (-a₁) *
        (if n < ((l + r₁ : ℕ) : ℝ) * ((m + r₂ : ℕ) : ℝ) ^ γ
          then ((m : ℝ) + 1 / 2) * ((m + r₂ : ℕ) : ℝ) ^ (-a₂) else 0)
    have hg_sum : ∀ l ∈ Finset.Icc 0 ⌊n⌋₊, Summable (g l) := fun l _ ↦
      Summable.of_nonneg_of_le (fun _ ↦ by dsimp [g]; split_ifs <;> positivity)
        (fun m ↦ by
          dsimp [g]; split_ifs with hlt
          · exact (hpt_maj (l, m)).trans_eq' (by ring)
          · rw [mul_zero]; positivity)
        (hs2.mul_left (((l + r₁ : ℕ) : ℝ) ^ (1 - a₁)))
    obtain ⟨hS_sum, hS_eq⟩ := tsum_ite_mem_finset_fst hg_sum
    have hF₁_le : ∑' lm : ℕ × ℕ, F₁ lm ≤
        ∑' lm : ℕ × ℕ, if lm.1 ∈ Finset.Icc 0 ⌊n⌋₊ then g lm.1 lm.2 else 0 := by
      refine hF₁_sum.tsum_le_tsum (fun ⟨l, m⟩ ↦ ?_) hS_sum
      dsimp [F₁, F, g]; by_cases hl : l ∈ Finset.Icc 0 ⌊n⌋₊
      · simp only [hl, ↓reduceIte]; by_cases hS : (l, m) ∉ Real.hyperbolicCrossShift r₁ r₂ n γ
        · have hgt : n < ((l + r₁ : ℕ) : ℝ) * ((m + r₂ : ℕ) : ℝ) ^ γ := by
            by_contra hle; push Not at hle
            exact hS ((Real.mem_hyperbolicCrossShift_iff hr₁ hr₂ hγ).mpr hle)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hS h, ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
          exact le_of_eq (by ring)
        · simp only [hS, ↓reduceIte]; split_ifs <;> positivity
      · simp [hl]
    rw [hS_eq] at hF₁_le; simp_rw [g, tsum_mul_left] at hF₁_le; exact hF₁_le.trans (hbd1 n hn)
  have hsum2 : ∑' lm, F₂ lm ≤
      2 * C_tail * (∑' m : ℕ, ((m + r₂ : ℕ) : ℝ) ^ (1 - a₂)) * n ^ (2 - a₁) *
        (if 1 - a₁ + (a₂ - 2) / γ = -1 then Real.log n else 1) := by
    let g1 : ℕ → ℝ := fun l ↦ if n < ((l + r₁ : ℕ) : ℝ) then ((l + r₁ : ℕ) : ℝ) ^ (1 - a₁) else 0
    have hG1 : Summable g1 := Summable.of_nonneg_of_le
      (fun l ↦ by dsimp [g1]; split_ifs <;> positivity)
      (fun l ↦ by dsimp [g1]; split_ifs <;> [exact le_rfl; positivity]) hs1
    have hG_sum : Summable (fun lm : ℕ × ℕ ↦ g1 lm.1 * ((lm.2 + r₂ : ℕ) : ℝ) ^ (1 - a₂)) :=
      hG1.mul_of_nonneg hs2 (fun l ↦ by dsimp [g1]; split_ifs <;> positivity)
        (fun _ ↦ by positivity)
    have hF₂_le : ∑' lm, F₂ lm ≤
        ∑' lm : ℕ × ℕ, g1 lm.1 * ((lm.2 + r₂ : ℕ) : ℝ) ^ (1 - a₂) := by
      refine hF₂_sum.tsum_le_tsum (fun ⟨l, m⟩ ↦ ?_) hG_sum
      dsimp [F₂, F, g1]; by_cases hl : l ∉ Finset.Icc 0 ⌊n⌋₊
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]
        have hlt : ⌊n⌋₊ < l := by
          by_contra hle; exact hl (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
        have hgt : n < ((l + r₁ : ℕ) : ℝ) :=
          (Nat.lt_floor_add_one n).trans_le (by exact_mod_cast (by omega : ⌊n⌋₊ + 1 ≤ l + r₁))
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
        by_cases hS : (l, m) ∉ Real.hyperbolicCrossShift r₁ r₂ n γ
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hS h]; exact hpt_maj (l, m)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS]; positivity
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl]; split_ifs <;> positivity
    have htail_l : ∑' l : ℕ, g1 l ≤ C_tail * n ^ (2 - a₁) := by
      let f_l : ℕ → ℝ := fun k ↦ if n < (k : ℝ) then (k : ℝ) ^ (1 - a₁) else 0
      have hfl_sum : Summable f_l := Summable.of_nonneg_of_le
        (fun _ ↦ by dsimp [f_l]; split_ifs <;> positivity)
        (fun k ↦ by dsimp [f_l]; split_ifs <;> [exact le_rfl; positivity])
        (Real.summable_nat_rpow.mpr (by linarith : 1 - a₁ < -1))
      have hsub_l : ∑' l : ℕ, f_l (l + r₁) ≤ ∑' k : ℕ, f_l k := by
        have := hfl_sum.sum_add_tsum_nat_add r₁
        linarith [Finset.sum_nonneg (s := Finset.range r₁) (f := f_l) fun _ _ ↦
          by dsimp only [f_l]; split_ifs <;> positivity]
      calc ∑' l : ℕ, g1 l = ∑' l : ℕ, f_l (l + r₁) := rfl
        _ ≤ C_tail * n ^ (1 - a₁ + 1) := hsub_l.trans (htail n (by linarith))
        _ = C_tail * n ^ (2 - a₁) := by congr 2; ring
    have hlog_ge : (1 : ℝ) ≤ 2 * (if 1 - a₁ + (a₂ - 2) / γ = -1 then Real.log n else 1) := by
      split_ifs <;> linarith
    calc ∑' lm, F₂ lm ≤ ∑' lm : ℕ × ℕ, g1 lm.1 * ((lm.2 + r₂ : ℕ) : ℝ) ^ (1 - a₂) := hF₂_le
      _ = (∑' l, g1 l) * ∑' m, ((m + r₂ : ℕ) : ℝ) ^ (1 - a₂) :=
          (hG1.tsum_mul_tsum hs2 hG_sum).symm
      _ ≤ (C_tail * n ^ (2 - a₁)) * ∑' m, ((m + r₂ : ℕ) : ℝ) ^ (1 - a₂) :=
          mul_le_mul_of_nonneg_right htail_l hC2_pos.le
      _ ≤ (C_tail * n ^ (2 - a₁) * ∑' m, ((m + r₂ : ℕ) : ℝ) ^ (1 - a₂)) *
            (2 * (if 1 - a₁ + (a₂ - 2) / γ = -1 then Real.log n else 1)) :=
          le_mul_of_one_le_right (by positivity) hlog_ge
      _ = _ := by ring
  rw [hsplit]; linarith


end Papers.arxiv_2309_09710
