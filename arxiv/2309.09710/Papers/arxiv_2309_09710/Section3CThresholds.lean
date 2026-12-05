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
# Section 3 Thresholds and Elementary Hölder Remainder Bounds in $C(Q)$

Defines the critical hyperbolic-cross anisotropy parameters `γC₁`, `γC₂`, `γC₃`, `γC₁₂`, `γC₁₃`,
and `γCp` from Section 3 of Y. V. Semenova and S. G. Solodky,
*About optimization of methods for mixed derivatives of bivariate functions*
(`main.tex`, `arXiv:2309.09710v1`, lines 832–1185), together with
the Hölder remainder tail and subcritical band estimates.

## Main declarations

* **Critical exponents in $C(Q)$**: `γC₁`, `γC₁_def`, `γC₂`, `γC₂_def`, `γC₃`, `γC₃_def`, `γC₁₂`,
  `γC₁₂_def`, `γC₁₃`, `γC₁₃_def`, `γCp`, `γCp_def`, `γC_succ_eq`, `γC₁₂_lt_γC₁₃`,
  `γC₁_lt_γC₂_lt_γC₃`, `one_lt_γCp`.
* **Remainder tail and subcritical band bounds**: `sqrt_mul_basisDerivL2_coeff_le`,
  `tsum_ite_mem_finset_fst`, `holder_tsum_rem`, `inner_rem_tail_le`, `inner_rem_band_lt_le`.

## Source correspondence

* `main.tex`, Section 3 (lines 839–1175).

## Formalization notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_09710


/-! ### 1. Hyperbolic-Cross Anisotropy Thresholds and Elementary Estimates -/

/-- First critical hyperbolic-cross exponent $\gamma_{C, 1} =
\frac{\mu - 2r_2 + 1/s - 3/2}{\mu - 2r_1 + 1/s + 1/2}$ in $C(Q)$ for $r_2 < r_1$. -/
def γC₁ (r₁ r₂ : ℕ) (s μ : ℝ) : ℝ :=
  (μ - 2 * (r₂ : ℝ) + 1 / s - 3 / 2) / (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2)

theorem γC₁_def (r₁ r₂ : ℕ) (s μ : ℝ) :
    γC₁ r₁ r₂ s μ =
      (μ - 2 * (r₂ : ℝ) + 1 / s - 3 / 2) / (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) := by
  rfl

/-- Second critical hyperbolic-cross exponent $\gamma_{C, 2} =
\frac{\mu - 2r_2 + 1/s + 1/2}{\mu - 2r_1 + 1/s + 1/2}$ in $C(Q)$ for $r_2 \le r_1$. -/
def γC₂ (r₁ r₂ : ℕ) (s μ : ℝ) : ℝ :=
  (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) / (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2)

theorem γC₂_def (r₁ r₂ : ℕ) (s μ : ℝ) :
    γC₂ r₁ r₂ s μ =
      (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2) / (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) := by
  rfl

/-- Third critical hyperbolic-cross exponent $\gamma_{C, 3} =
\frac{\mu - 2r_2 + 1/s - 3/2}{\mu - 2r_1 + 1/s - 3/2}$ in $C(Q)$ for $r_2 \le r_1$. -/
def γC₃ (r₁ r₂ : ℕ) (s μ : ℝ) : ℝ :=
  (μ - 2 * (r₂ : ℝ) + 1 / s - 3 / 2) / (μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2)

theorem γC₃_def (r₁ r₂ : ℕ) (s μ : ℝ) :
    γC₃ r₁ r₂ s μ =
      (μ - 2 * (r₂ : ℝ) + 1 / s - 3 / 2) / (μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) := by
  rfl

/-- Lower critical exponent $\gamma_{C, 12} =
\frac{\mu - 2r_1 + 1/s + 5/2}{\mu - 2r_1 + 1/s + 1/2}$ in $C(Q)$ when $r_1 = r_2 + 1$. -/
def γC₁₂ (r₁ : ℕ) (s μ : ℝ) : ℝ :=
  (μ - 2 * (r₁ : ℝ) + 1 / s + 5 / 2) / (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2)

theorem γC₁₂_def (r₁ : ℕ) (s μ : ℝ) :
    γC₁₂ r₁ s μ =
      (μ - 2 * (r₁ : ℝ) + 1 / s + 5 / 2) / (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) := by
  rfl

/-- Upper critical exponent $\gamma_{C, 13} =
\frac{\mu - 2r_1 + 1/s + 1/2}{\mu - 2r_1 + 1/s - 3/2}$ in $C(Q)$ when $r_1 = r_2 + 1$. -/
def γC₁₃ (r₁ : ℕ) (s μ : ℝ) : ℝ :=
  (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) / (μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2)

theorem γC₁₃_def (r₁ : ℕ) (s μ : ℝ) :
    γC₁₃ r₁ s μ =
      (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) / (μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2) := by
  rfl

/-- Critical perturbation exponent $\gamma_{C, p} =
\frac{2r_1 + 1/2 + (1 - 1/p)}{2r_1 - 3/2 + (1 - 1/p)}$ in $C(Q)$ when $r_1 = r_2$. -/
def γCp (r₁ : ℕ) (p : ENNReal) : ℝ :=
  (2 * (r₁ : ℝ) + 1 / 2 + (1 - (p⁻¹).toReal)) / (2 * (r₁ : ℝ) - 3 / 2 + (1 - (p⁻¹).toReal))

theorem γCp_def (r₁ : ℕ) (p : ENNReal) :
    γCp r₁ p =
      (2 * (r₁ : ℝ) + 1 / 2 + (1 - (p⁻¹).toReal)) /
        (2 * (r₁ : ℝ) - 3 / 2 + (1 - (p⁻¹).toReal)) := by
  rfl

/-- When $r_1 = r_2 + 1$ and $\mu > 2r_1 - 1/s + 3/2$, the general threshold `γC₁` equals $1$,
while `γC₂` and `γC₃` specialize to `γC₁₂` and `γC₁₃`. -/
theorem γC_succ_eq {r₁ r₂ : ℕ} {s μ : ℝ} (hr : r₁ = r₂ + 1)
    (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) :
    γC₁ r₁ r₂ s μ = 1 ∧ γC₂ r₁ r₂ s μ = γC₁₂ r₁ s μ ∧ γC₃ r₁ r₂ s μ = γC₁₃ r₁ s μ := by
  have hr_cast : (r₁ : ℝ) = (r₂ : ℝ) + 1 := by exact_mod_cast hr
  have hden : 0 < μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [γC₁_def]
    have hnum : μ - 2 * (r₂ : ℝ) + 1 / s - 3 / 2 = μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2 := by
      linarith
    rw [hnum, div_self hden.ne']
  · rw [γC₂_def, γC₁₂_def]
    congr 1
    linarith
  · rw [γC₃_def, γC₁₃_def]
    congr 1
    linarith

/-- Strict ordering $1 < \gamma_{C, 12} < \gamma_{C, 13}$ under $\mu > 2r_1 - 1/s + 3/2$. -/
theorem γC₁₂_lt_γC₁₃ {r₁ : ℕ} {s μ : ℝ} (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) :
    1 < γC₁₂ r₁ s μ ∧ γC₁₂ r₁ s μ < γC₁₃ r₁ s μ := by
  set d := μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hd2 : 0 < d + 2 := by linarith
  rw [γC₁₂_def, γC₁₃_def]
  have heq1 : μ - 2 * (r₁ : ℝ) + 1 / s + 5 / 2 = d + 4 := by dsimp [d]; ring
  have heq2 : μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2 = d + 2 := by dsimp [d]; ring
  have heq3 : μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2 = d := rfl
  rw [heq1, heq2, heq3]
  exact ⟨(one_lt_div hd2).mpr (by linarith), (div_lt_div_iff₀ hd2 hd).mpr (by nlinarith)⟩

/-- Strict ordering $1 < \gamma_{C, 1} < \gamma_{C, 2} < \gamma_{C, 3}$ when $r_2 + 1 < r_1$
and $\mu > 2r_1 - 1/s + 3/2$. -/
theorem γC₁_lt_γC₂_lt_γC₃ {r₁ r₂ : ℕ} {s μ : ℝ} (hr : r₂ + 1 < r₁)
    (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) :
    1 < γC₁ r₁ r₂ s μ ∧ γC₁ r₁ r₂ s μ < γC₂ r₁ r₂ s μ ∧ γC₂ r₁ r₂ s μ < γC₃ r₁ r₂ s μ := by
  have hr_diff : (4 : ℝ) ≤ 2 * ((r₁ : ℝ) - (r₂ : ℝ)) := by
    have hnat : r₂ + 2 ≤ r₁ := by omega
    have hcast : (r₂ : ℝ) + 2 ≤ (r₁ : ℝ) := by exact_mod_cast hnat
    linarith
  set d := μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2
  set Δ := 2 * ((r₁ : ℝ) - (r₂ : ℝ))
  have hd : 0 < d := by dsimp [d]; linarith
  have hd2 : 0 < d + 2 := by linarith
  rw [γC₁_def, γC₂_def, γC₃_def]
  have hn1 : μ - 2 * (r₂ : ℝ) + 1 / s - 3 / 2 = d + Δ := by dsimp [d, Δ]; ring
  have hn2 : μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2 = d + Δ + 2 := by dsimp [d, Δ]; ring
  have hd_eq : μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2 = d + 2 := by dsimp [d]; ring
  have hd3_eq : μ - 2 * (r₁ : ℝ) + 1 / s - 3 / 2 = d := rfl
  rw [hn1, hn2, hd_eq, hd3_eq]
  refine ⟨(one_lt_div hd2).mpr (by linarith),
    (div_lt_div_iff_of_pos_right hd2).mpr (by linarith),
    (div_lt_div_iff₀ hd2 hd).mpr (by nlinarith)⟩

private lemma toReal_inv_le_one_of_one_le {p : ENNReal} (hp : 1 ≤ p) :
    (p⁻¹).toReal ≤ 1 := by
  by_cases htop : p = ⊤
  · subst htop; simp
  · have hp0 : p ≠ 0 := by
      intro h0
      rw [h0] at hp
      exact not_le_of_gt zero_lt_one hp
    have hinv : p⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hp
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hinv

/-- Strict inequality $1 < \gamma_{C, p}$ for $1 \le p \le \infty$ and $1 \le r_1$. -/
theorem one_lt_γCp {r₁ : ℕ} {p : ENNReal} (hp : 1 ≤ p) (hr₁ : 1 ≤ r₁) :
    1 < γCp r₁ p := by
  have hinv : (p⁻¹).toReal ≤ 1 := toReal_inv_le_one_of_one_le hp
  have hr_cast : (1 : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr₁
  have hden : 0 < 2 * (r₁ : ℝ) - 3 / 2 + (1 - (p⁻¹).toReal) := by linarith
  rw [γCp_def, one_lt_div hden]
  linarith

private lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos one_lt_two

lemma rpow_log_le_of_le {β α : ℝ} (hβα : β ≤ α) {x : ℝ} (hx : 2 ≤ x) :
    (Real.log x) ^ β ≤ (Real.log 2) ^ (β - α) * (Real.log x) ^ α := by
  have hlog2 : 0 < Real.log 2 := log_two_pos
  have hlog_le : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  have hlogx : 0 < Real.log x := hlog2.trans_le hlog_le
  have hpow : (Real.log x) ^ (β - α) ≤ (Real.log 2) ^ (β - α) :=
    Real.rpow_le_rpow_of_nonpos hlog2 hlog_le (by linarith)
  calc (Real.log x) ^ β
      = (Real.log x) ^ (β - α) * (Real.log x) ^ α := by
        rw [← Real.rpow_add hlogx, sub_add_cancel]
    _ ≤ (Real.log 2) ^ (β - α) * (Real.log x) ^ α :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hlogx.le _)

lemma sqrt_mul_basisDerivL2_coeff_le {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (k j l m : ℕ) :
    Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
        fourierLegendreCoeff (basisDerivL2 r₁ r₂ k j) l m ≤
      if l + r₁ ≤ k ∧ m + r₂ ≤ j then
        (2 : ℝ) ^ (r₁ + r₂ + 1) * ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (k : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (j : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
      else 0 := by
  rw [fourierLegendreCoeff_basisDerivL2 hr₁ hr₂ k j l m]
  split_ifs with hle
  · rcases hle with ⟨hk, hj⟩
    have hk1 : 1 ≤ k := by omega
    have hj1 : 1 ≤ j := by omega
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
    have hsqrt_k : Real.sqrt ((k : ℝ) + 1 / 2) ≤ Real.sqrt 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
      have hle_k : (k : ℝ) + 1 / 2 ≤ 2 * (k : ℝ) := by
        linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1]
      calc Real.sqrt ((k : ℝ) + 1 / 2)
          ≤ Real.sqrt (2 * (k : ℝ)) := Real.sqrt_le_sqrt hle_k
        _ = Real.sqrt 2 * Real.sqrt (k : ℝ) := Real.sqrt_mul zero_le_two _
        _ = Real.sqrt 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]
    have hsqrt_j : Real.sqrt ((j : ℝ) + 1 / 2) ≤ Real.sqrt 2 * (j : ℝ) ^ (1 / 2 : ℝ) := by
      have hle_j : (j : ℝ) + 1 / 2 ≤ 2 * (j : ℝ) := by
        linarith [show (1 : ℝ) ≤ j by exact_mod_cast hj1]
      calc Real.sqrt ((j : ℝ) + 1 / 2)
          ≤ Real.sqrt (2 * (j : ℝ)) := Real.sqrt_le_sqrt hle_j
        _ = Real.sqrt 2 * Real.sqrt (j : ℝ) := Real.sqrt_mul zero_le_two _
        _ = Real.sqrt 2 * (j : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]
    have hc_k : (k : ℝ) ^ (1 / 2 : ℝ) * Polynomial.legendreDerivCoeff r₁ k l ≤
        (k : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) := by
      calc (k : ℝ) ^ (1 / 2 : ℝ) * Polynomial.legendreDerivCoeff r₁ k l
          ≤ (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (2 * (r₁ - 1)) :=
            mul_le_mul_of_nonneg_left (Polynomial.legendreDerivCoeff_le_pow hr₁ k l)
              (by positivity)
        _ = (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ ((2 * (r₁ - 1) : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]
        _ = (k : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) := by
            rw [← Real.rpow_add hk_pos]
            congr 1
            rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hr₁, Nat.cast_one]
            ring
    have hc_j : (j : ℝ) ^ (1 / 2 : ℝ) * Polynomial.legendreDerivCoeff r₂ j m ≤
        (j : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2) := by
      calc (j : ℝ) ^ (1 / 2 : ℝ) * Polynomial.legendreDerivCoeff r₂ j m
          ≤ (j : ℝ) ^ (1 / 2 : ℝ) * (j : ℝ) ^ (2 * (r₂ - 1)) :=
            mul_le_mul_of_nonneg_left (Polynomial.legendreDerivCoeff_le_pow hr₂ j m)
              (by positivity)
        _ = (j : ℝ) ^ (1 / 2 : ℝ) * (j : ℝ) ^ ((2 * (r₂ - 1) : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]
        _ = (j : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2) := by
            rw [← Real.rpow_add hj_pos]
            congr 1
            rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hr₂, Nat.cast_one]
            ring
    have hl_sq : Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) =
        (l : ℝ) + 1 / 2 := Real.mul_self_sqrt (by positivity)
    have hm_sq : Real.sqrt ((m : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) =
        (m : ℝ) + 1 / 2 := Real.mul_self_sqrt (by positivity)
    have h2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hfactor1 :
        Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
          ((2 : ℝ) ^ (r₁ + r₂) * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
            Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
            Polynomial.legendreDerivCoeff r₁ k l * Polynomial.legendreDerivCoeff r₂ j m) =
        (2 : ℝ) ^ (r₁ + r₂) * ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (Real.sqrt ((k : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l) *
          (Real.sqrt ((j : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₂ j m) := by
      linear_combination
        (2 : ℝ) ^ (r₁ + r₂) * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
          Polynomial.legendreDerivCoeff r₁ k l * Polynomial.legendreDerivCoeff r₂ j m *
          (((m : ℝ) + 1 / 2) * hl_sq +
            Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) * hm_sq)
    rw [hfactor1]
    have hbk : Real.sqrt ((k : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l ≤
        Real.sqrt 2 * (k : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) := by
      calc Real.sqrt ((k : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l
          ≤ (Real.sqrt 2 * (k : ℝ) ^ (1 / 2 : ℝ)) * Polynomial.legendreDerivCoeff r₁ k l :=
            mul_le_mul_of_nonneg_right hsqrt_k (Polynomial.legendreDerivCoeff_nonneg r₁ k l)
        _ = Real.sqrt 2 * ((k : ℝ) ^ (1 / 2 : ℝ) * Polynomial.legendreDerivCoeff r₁ k l) := by
            ring
        _ ≤ Real.sqrt 2 * (k : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) :=
            mul_le_mul_of_nonneg_left hc_k (by positivity)
    have hbj : Real.sqrt ((j : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₂ j m ≤
        Real.sqrt 2 * (j : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2) := by
      calc Real.sqrt ((j : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₂ j m
          ≤ (Real.sqrt 2 * (j : ℝ) ^ (1 / 2 : ℝ)) * Polynomial.legendreDerivCoeff r₂ j m :=
            mul_le_mul_of_nonneg_right hsqrt_j (Polynomial.legendreDerivCoeff_nonneg r₂ j m)
        _ = Real.sqrt 2 * ((j : ℝ) ^ (1 / 2 : ℝ) * Polynomial.legendreDerivCoeff r₂ j m) := by
            ring
        _ ≤ Real.sqrt 2 * (j : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2) :=
            mul_le_mul_of_nonneg_left hc_j (by positivity)
    calc (2 : ℝ) ^ (r₁ + r₂) * ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (Real.sqrt ((k : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₁ k l) *
          (Real.sqrt ((j : ℝ) + 1 / 2) * Polynomial.legendreDerivCoeff r₂ j m)
        ≤ (2 : ℝ) ^ (r₁ + r₂) * ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            ((Real.sqrt 2 * (k : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2)) *
              (Real.sqrt 2 * (j : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2))) := by
          rw [mul_assoc ((2 : ℝ) ^ (r₁ + r₂) * ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2))]
          refine mul_le_mul_of_nonneg_left (mul_le_mul hbk hbj ?_ (by positivity)) (by positivity)
          exact mul_nonneg (by positivity) (Polynomial.legendreDerivCoeff_nonneg r₂ j m)
      _ = (2 : ℝ) ^ (r₁ + r₂) * (Real.sqrt 2 * Real.sqrt 2) * ((l : ℝ) + 1 / 2) *
            ((m : ℝ) + 1 / 2) * (k : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) *
            (j : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2) := by ring
      _ = (2 : ℝ) ^ (r₁ + r₂ + 1) * ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            (k : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (j : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2) := by
          rw [h2_sq, pow_succ]
  · rw [not_and_or] at hle
    rcases hle with hk | hj
    · rw [Polynomial.legendreDerivCoeff_eq_zero_of_lt (not_le.mp hk)]
      exact le_of_eq (by ring)
    · rw [Polynomial.legendreDerivCoeff_eq_zero_of_lt (not_le.mp hj)]
      exact le_of_eq (by ring)

/-! ### 2. Approximation Error of Hyperbolic-Cross Truncation in $C(Q)$ (Lemma 3.1) -/

lemma tsum_ite_mem_finset_fst {S : Finset ℕ} {g : ℕ → ℕ → ℝ}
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
        (if ij.1 = k then g k ij.2 else 0) = 0 := by
      intro ij hij
      refine ite_eq_right_iff.mpr fun heq ↦ False.elim (hij ⟨ij.2, ?_⟩)
      exact Prod.ext heq.symm rfl
    have hcomp : ((fun ij : ℕ × ℕ ↦ if ij.1 = k then g k ij.2 else 0) ∘ ι) = g k := by
      ext j; simp [ι]
    exact (hinj.hasSum_iff hzero).mp (hcomp.symm ▸ (hg k hk).hasSum)
  have hsum := hasSum_sum hsingle
  have heq : (fun ij : ℕ × ℕ ↦ ∑ k ∈ S, if ij.1 = k then g k ij.2 else 0) =
      fun ij : ℕ × ℕ ↦ if ij.1 ∈ S then g ij.1 ij.2 else 0 := by
    ext ij
    simp
  rw [heq] at hsum
  exact ⟨hsum.summable, hsum.tsum_eq⟩

lemma holder_tsum_rem {r₁ r₂ : ℕ} {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) (hr : r₂ ≤ r₁) {f : L2Square}
    (hf : MemMixedSmoothSpace s μ f) (Q : ℕ × ℕ → Prop) [DecidablePred Q] :
    Summable (fun ij : ℕ × ℕ ↦
      if Q ij ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
        |fourierLegendreCoeff f ij.1 ij.2| *
          (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
      else 0) ∧
    (s = 1 → ∀ B : ℝ, 0 ≤ B →
      (∀ ij : ℕ × ℕ, Q ij → 1 ≤ ij.1 → 1 ≤ ij.2 →
        (ij.1 : ℝ) ^ (-(μ - 2 * (r₁ : ℝ) + 3 / 2)) *
          (ij.2 : ℝ) ^ (-(μ - 2 * (r₂ : ℝ) + 3 / 2)) ≤ B) →
      (∑' ij : ℕ × ℕ,
        if Q ij ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          |fourierLegendreCoeff f ij.1 ij.2| *
            (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
        else 0) ≤ mixedSmoothNorm s μ f * B) ∧
    (1 < s →
      (∑' ij : ℕ × ℕ,
        if Q ij ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          |fourierLegendreCoeff f ij.1 ij.2| *
            (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
        else 0) ≤
      mixedSmoothNorm s μ f *
        (∑' ij : ℕ × ℕ,
          if Q ij ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
            (ij.1 : ℝ) ^ (-(μ - 2 * (r₁ : ℝ) + 3 / 2) * (s / (s - 1))) *
              (ij.2 : ℝ) ^ (-(μ - 2 * (r₂ : ℝ) + 3 / 2) * (s / (s - 1)))
          else 0) ^ (1 - 1 / s)) := by
  set α₁ := μ - 2 * (r₁ : ℝ) + 3 / 2
  set α₂ := μ - 2 * (r₂ : ℝ) + 3 / 2
  have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
  let a : ℕ × ℕ → ℝ := fun ij ↦ (mixedWeight ij.1 ij.2) ^ μ * |fourierLegendreCoeff f ij.1 ij.2|
  let b : ℕ × ℕ → ℝ := fun ij ↦
    if Q ij ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then (ij.1 : ℝ) ^ (-α₁) * (ij.2 : ℝ) ^ (-α₂) else 0
  have hprod_eq : ∀ ij : ℕ × ℕ,
      |a ij * b ij| =
        if Q ij ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          |fourierLegendreCoeff f ij.1 ij.2| *
            (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
        else 0 := by
    intro ij
    dsimp only [a, b]
    split_ifs with hij
    · rcases hij with ⟨_, hk, hj⟩
      have hk_pos : (0 : ℝ) < ij.1 := Nat.cast_pos.mpr hk
      have hj_pos : (0 : ℝ) < ij.2 := Nat.cast_pos.mpr hj
      have hnn : 0 ≤ (mixedWeight ij.1 ij.2) ^ μ * |fourierLegendreCoeff f ij.1 ij.2| *
          ((ij.1 : ℝ) ^ (-α₁) * (ij.2 : ℝ) ^ (-α₂)) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (mixedWeight_pos ij.1 ij.2).le _)
          (abs_nonneg _)) (by positivity)
      rw [abs_of_nonneg hnn, mixedWeight_eq_mul hk hj, Real.mul_rpow hk_pos.le hj_pos.le]
      calc (ij.1 : ℝ) ^ μ * (ij.2 : ℝ) ^ μ * |fourierLegendreCoeff f ij.1 ij.2| *
            ((ij.1 : ℝ) ^ (-α₁) * (ij.2 : ℝ) ^ (-α₂))
          = |fourierLegendreCoeff f ij.1 ij.2| *
              ((ij.1 : ℝ) ^ μ * (ij.1 : ℝ) ^ (-α₁)) *
              ((ij.2 : ℝ) ^ μ * (ij.2 : ℝ) ^ (-α₂)) := by ring
        _ = |fourierLegendreCoeff f ij.1 ij.2| *
              (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) *
              (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2) := by
            rw [← Real.rpow_add hk_pos, ← Real.rpow_add hj_pos,
              show μ + -α₁ = 2 * (r₁ : ℝ) - 3 / 2 by dsimp [α₁]; ring,
              show μ + -α₂ = 2 * (r₂ : ℝ) - 3 / 2 by dsimp [α₂]; ring]
    · simp
  have ha_pow : ∀ ij : ℕ × ℕ,
      |a ij| ^ s = (mixedWeight ij.1 ij.2) ^ (s * μ) * |fourierLegendreCoeff f ij.1 ij.2| ^ s := by
    intro ij
    dsimp only [a]
    have hnn : 0 ≤ (mixedWeight ij.1 ij.2) ^ μ * |fourierLegendreCoeff f ij.1 ij.2| :=
      mul_nonneg (Real.rpow_nonneg (mixedWeight_pos ij.1 ij.2).le _) (abs_nonneg _)
    rw [abs_of_nonneg hnn, Real.mul_rpow (Real.rpow_nonneg (mixedWeight_pos ij.1 ij.2).le _)
      (abs_nonneg _), ← Real.rpow_mul (mixedWeight_pos ij.1 ij.2).le, mul_comm μ s]
  have ha_sum : Summable (fun ij ↦ |a ij| ^ s) := by
    rw [memMixedSmoothSpace_def] at hf
    exact hf.congr fun ij ↦ (ha_pow ij).symm
  have ha_norm : (∑' ij : ℕ × ℕ, |a ij| ^ s) ^ (1 / s) = mixedSmoothNorm s μ f := by
    rw [mixedSmoothNorm_def]
    congr 1
    exact tsum_congr ha_pow
  rcases eq_or_lt_of_le hs with rfl | hs1
  · have ha1 : Summable (fun ij ↦ |a ij|) := by
      simpa using ha_sum
    have hb_le1 : ∀ ij, |b ij| ≤ 1 := by
      intro ij
      dsimp only [b]
      split_ifs with hij
      · rcases hij with ⟨_, hk, hj⟩
        have hnn : 0 ≤ (ij.1 : ℝ) ^ (-α₁) * (ij.2 : ℝ) ^ (-α₂) := by positivity
        rw [abs_of_nonneg hnn]
        have h1 : (ij.1 : ℝ) ^ (-α₁) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk)
            (by dsimp [α₁]; linarith [show (1 / (1 : ℝ)) = 1 by norm_num])
        have h2 : (ij.2 : ℝ) ^ (-α₂) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hj)
            (by dsimp [α₂]; linarith [show (1 / (1 : ℝ)) = 1 by norm_num])
        nlinarith [show (0 : ℝ) ≤ (ij.2 : ℝ) ^ (-α₂) by positivity]
      · simp
    have hsum1 := (Real.tsum_mul_le_tsum_mul_of_le a b ha1 zero_le_one hb_le1).1.congr hprod_eq
    refine ⟨hsum1, fun _ B hB hB_bd ↦ ?_, fun hlt ↦ absurd hlt (lt_irrefl 1)⟩
    have hb_B : ∀ ij, |b ij| ≤ B := by
      intro ij
      dsimp only [b]
      split_ifs with hij
      · rw [abs_of_nonneg (by positivity)]
        exact hB_bd ij hij.1 hij.2.1 hij.2.2
      · simpa using hB
    have hbd := (Real.tsum_mul_le_tsum_mul_of_le a b ha1 hB hb_B).2
    have htsum_a : ∑' ij : ℕ × ℕ, |a ij| = mixedSmoothNorm 1 μ f := by
      simpa using ha_norm
    rw [← tsum_congr hprod_eq, ← htsum_a]
    exact hbd
  · set q := s / (s - 1)
    have hs_pos : 0 < s := by linarith
    have hsm1 : 0 < s - 1 := by linarith
    have hq_pos : 0 < q := div_pos hs_pos hsm1
    have hα1_q : -α₁ * q < -1 := by
      have hdiv : (s - 1) / s = 1 - 1 / s := by field_simp [hs_pos.ne']
      have hlt : -α₁ < -(s - 1) / s := by
        have : -(s - 1) / s = -(1 - 1 / s) := by rw [← hdiv]; ring
        dsimp [α₁]; linarith
      calc -α₁ * q < (-(s - 1) / s) * (s / (s - 1)) := mul_lt_mul_of_pos_right hlt hq_pos
        _ = -1 := by field_simp [hs_pos.ne', hsm1.ne']
    have hα2_q : -α₂ * q < -1 :=
      (mul_le_mul_of_nonneg_right (by dsimp [α₁, α₂]; linarith) hq_pos.le).trans_lt hα1_q
    have hb_maj : Summable (fun ij : ℕ × ℕ ↦
        (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q)) :=
      (Real.summable_nat_rpow.mpr hα1_q).mul_of_nonneg (Real.summable_nat_rpow.mpr hα2_q)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    have hb_pow : ∀ ij : ℕ × ℕ, |b ij| ^ q =
        if Q ij ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q)
        else 0 := by
      intro ij
      dsimp only [b]
      split_ifs
      · rw [abs_of_nonneg (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
      · rw [abs_zero, Real.zero_rpow hq_pos.ne']
    have hb_sum : Summable (fun ij ↦ |b ij| ^ q) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ij ↦ ?_) hb_maj
      rw [hb_pow ij]
      split_ifs <;> [exact le_rfl; positivity]
    obtain ⟨hab_sum, hab_bd⟩ := Real.tsum_mul_le_rpow_mul_rpow a b hs1 ha_sum hb_sum
    refine ⟨hab_sum.congr hprod_eq, fun heq ↦ absurd heq hs1.ne', fun _ ↦ ?_⟩
    have hexp : (s - 1) / s = 1 - 1 / s := by field_simp [hs_pos.ne']
    rw [← tsum_congr hprod_eq, ← ha_norm, ← hexp, ← tsum_congr hb_pow]
    exact hab_bd

lemma inner_rem_tail_le {r₁ r₂ : ℕ} {s μ : ℝ} (hs : 1 ≤ s) (_hr₂ : 1 ≤ r₂)
    (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ) :
    ∃ C > 0, ∀ (A₁ A₂ : ℝ), 1 ≤ A₁ → 1 ≤ A₂ → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      (∑' ij : ℕ × ℕ,
        if (A₁ ≤ (ij.1 : ℝ) ∧ A₂ ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          |fourierLegendreCoeff f ij.1 ij.2| *
            (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
        else 0) ≤
      C * mixedSmoothNorm s μ f *
        A₁ ^ (-(μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2)) *
        A₂ ^ (-(μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2)) := by
  set α₁ := μ - 2 * (r₁ : ℝ) + 3 / 2
  set α₂ := μ - 2 * (r₂ : ℝ) + 3 / 2
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
  rcases eq_or_lt_of_le hs with rfl | hs1
  · refine ⟨1, zero_lt_one, fun A₁ A₂ hA₁ hA₂ f hf ↦ ?_⟩
    have hα₁_pos : 0 < α₁ := by dsimp [α₁]; linarith [show (1 / (1 : ℝ)) = 1 by norm_num]
    have hα₂_pos : 0 < α₂ := by dsimp [α₂]; linarith [show (1 / (1 : ℝ)) = 1 by norm_num]
    have hhold := (holder_tsum_rem (le_refl 1) hμ hr hf
      (fun ij ↦ A₁ ≤ (ij.1 : ℝ) ∧ A₂ ≤ (ij.2 : ℝ))).2.1 rfl
      (A₁ ^ (-α₁) * A₂ ^ (-α₂)) (by positivity) fun ij hij _ _ ↦
        mul_le_mul (Real.rpow_le_rpow_of_nonpos (by linarith) hij.1 (by linarith))
          (Real.rpow_le_rpow_of_nonpos (by linarith) hij.2 (by linarith))
          (by positivity) (by positivity)
    have hb1 : -α₁ = -β₁ := by dsimp [α₁, β₁]; norm_num; ring
    have hb2 : -α₂ = -β₂ := by dsimp [α₂, β₂]; norm_num; ring
    rw [hb1, hb2] at hhold
    linarith
  · set q := s / (s - 1)
    have hs_pos : 0 < s := by linarith
    have hsm1 : 0 < s - 1 := by linarith
    have hq_pos : 0 < q := div_pos hs_pos hsm1
    have hα1_q : -α₁ * q < -1 := by
      have hlt : -α₁ < -(s - 1) / s := by
        have : -(s - 1) / s = -(1 - 1 / s) := by field_simp [hs_pos.ne']
        dsimp [α₁]; linarith
      calc -α₁ * q < (-(s - 1) / s) * (s / (s - 1)) := mul_lt_mul_of_pos_right hlt hq_pos
        _ = -1 := by field_simp [hs_pos.ne', hsm1.ne']
    have hα2_q : -α₂ * q < -1 :=
      (mul_le_mul_of_nonneg_right (by dsimp [α₁, α₂]; linarith) hq_pos.le).trans_lt hα1_q
    obtain ⟨C₁, hC₁, ht1⟩ := Real.tsum_ite_le_rpow_le_of_lt_neg_one hα1_q
    obtain ⟨C₂, hC₂, ht2⟩ := Real.tsum_ite_le_rpow_le_of_lt_neg_one hα2_q
    refine ⟨(C₁ * C₂) ^ (1 - 1 / s), by positivity, fun A₁ A₂ hA₁ hA₂ f hf ↦ ?_⟩
    have hhold := (holder_tsum_rem hs hμ hr hf
      (fun ij ↦ A₁ ≤ (ij.1 : ℝ) ∧ A₂ ≤ (ij.2 : ℝ))).2.2 hs1
    let g₁ : ℕ → ℝ := fun k ↦ if A₁ ≤ (k : ℝ) then (k : ℝ) ^ (-α₁ * q) else 0
    let g₂ : ℕ → ℝ := fun j ↦ if A₂ ≤ (j : ℝ) then (j : ℝ) ^ (-α₂ * q) else 0
    have hg₁_sum : Summable g₁ :=
      Summable.of_nonneg_of_le (fun _ ↦ by dsimp [g₁]; split_ifs <;> positivity)
        (fun _ ↦ by dsimp [g₁]; split_ifs <;> [exact le_rfl; positivity])
        (Real.summable_nat_rpow.mpr hα1_q)
    have hg₂_sum : Summable g₂ :=
      Summable.of_nonneg_of_le (fun _ ↦ by dsimp [g₂]; split_ifs <;> positivity)
        (fun _ ↦ by dsimp [g₂]; split_ifs <;> [exact le_rfl; positivity])
        (Real.summable_nat_rpow.mpr hα2_q)
    have hg_prod_sum : Summable (fun ij : ℕ × ℕ ↦ g₁ ij.1 * g₂ ij.2) :=
      hg₁_sum.mul_of_nonneg hg₂_sum (fun _ ↦ by dsimp [g₁]; split_ifs <;> positivity)
        (fun _ ↦ by dsimp [g₂]; split_ifs <;> positivity)
    have hprod_sum : (∑' ij : ℕ × ℕ,
        if (A₁ ≤ (ij.1 : ℝ) ∧ A₂ ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q)
        else 0) ≤ (∑' k : ℕ, g₁ k) * (∑' j : ℕ, g₂ j) := by
      have hmul_eq : (∑' ij : ℕ × ℕ, g₁ ij.1 * g₂ ij.2) =
          (∑' k : ℕ, g₁ k) * (∑' j : ℕ, g₂ j) :=
        (hg₁_sum.tsum_mul_tsum hg₂_sum hg_prod_sum).symm
      rw [← hmul_eq]
      have hpt : ∀ ij : ℕ × ℕ,
          (if (A₁ ≤ (ij.1 : ℝ) ∧ A₂ ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
            (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q)
          else 0) ≤ g₁ ij.1 * g₂ ij.2 := by
        intro ij
        dsimp [g₁, g₂]
        by_cases h1 : (A₁ ≤ (ij.1 : ℝ) ∧ A₂ ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2
        · simp [h1]
        · simp only [h1, ↓reduceIte]; split_ifs <;> positivity
      have hsub_sum : Summable (fun ij : ℕ × ℕ ↦
          if (A₁ ≤ (ij.1 : ℝ) ∧ A₂ ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
            (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q)
          else 0) :=
        Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hpt hg_prod_sum
      exact hsub_sum.tsum_le_tsum hpt hg_prod_sum
    have hq_bd : (∑' k : ℕ, g₁ k) * (∑' j : ℕ, g₂ j) ≤
        (C₁ * C₂) * A₁ ^ (-α₁ * q + 1) * A₂ ^ (-α₂ * q + 1) := by
      have h1 := ht1 A₁ hA₁
      have h2 := ht2 A₂ hA₂
      calc (∑' k : ℕ, g₁ k) * (∑' j : ℕ, g₂ j)
          ≤ (C₁ * A₁ ^ (-α₁ * q + 1)) * (C₂ * A₂ ^ (-α₂ * q + 1)) :=
            mul_le_mul h1 h2 (tsum_nonneg fun _ ↦ by dsimp [g₂]; split_ifs <;> positivity)
              (by positivity)
        _ = (C₁ * C₂) * A₁ ^ (-α₁ * q + 1) * A₂ ^ (-α₂ * q + 1) := by ring
    have hexp_pos : 0 ≤ 1 - 1 / s := by
      have : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs_pos.le
      linarith
    have hpow_bd : (∑' ij : ℕ × ℕ,
          if (A₁ ≤ (ij.1 : ℝ) ∧ A₂ ≤ (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
            (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q)
          else 0) ^ (1 - 1 / s) ≤
        (C₁ * C₂) ^ (1 - 1 / s) * A₁ ^ (-β₁) * A₂ ^ (-β₂) := by
      calc _ ≤ ((C₁ * C₂) * A₁ ^ (-α₁ * q + 1) * A₂ ^ (-α₂ * q + 1)) ^ (1 - 1 / s) :=
            Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)
              (hprod_sum.trans hq_bd) hexp_pos
        _ = (C₁ * C₂) ^ (1 - 1 / s) * (A₁ ^ (-α₁ * q + 1)) ^ (1 - 1 / s) *
              (A₂ ^ (-α₂ * q + 1)) ^ (1 - 1 / s) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
        _ = (C₁ * C₂) ^ (1 - 1 / s) * A₁ ^ (-β₁) * A₂ ^ (-β₂) := by
            rw [← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith)]
            have he1 : (-α₁ * q + 1) * (1 - 1 / s) = -β₁ := by
              dsimp [α₁, β₁, q]; field_simp [hs_pos.ne', hsm1.ne']; ring
            have he2 : (-α₂ * q + 1) * (1 - 1 / s) = -β₂ := by
              dsimp [α₂, β₂, q]; field_simp [hs_pos.ne', hsm1.ne']; ring
            rw [he1, he2]
    calc _ ≤ mixedSmoothNorm s μ f * _ := hhold
      _ ≤ mixedSmoothNorm s μ f * ((C₁ * C₂) ^ (1 - 1 / s) * A₁ ^ (-β₁) * A₂ ^ (-β₂)) :=
          mul_le_mul_of_nonneg_left hpow_bd (mixedSmoothNorm_nonneg s μ f)
      _ = (C₁ * C₂) ^ (1 - 1 / s) * mixedSmoothNorm s μ f * A₁ ^ (-β₁) * A₂ ^ (-β₂) := by ring

lemma inner_rem_band_lt_le {r₁ r₂ : ℕ} {s μ γ : ℝ} (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 3 / 2 < μ)
    (hγ : 1 ≤ γ) (hγ_lt : γ < γC₂ r₁ r₂ s μ) :
    ∃ C > 0, ∀ (n : ℝ), 2 ≤ n → ∀ l m : ℕ,
      (l, m) ∈ Real.hyperbolicCrossShift r₁ r₂ n γ →
      ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      (∑' ij : ℕ × ℕ,
        if (ij.1 ∈ Finset.Icc (l + r₁) ⌊n / ((m + r₂ : ℕ) : ℝ) ^ γ⌋₊ ∧
            (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          |fourierLegendreCoeff f ij.1 ij.2| *
            (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
        else 0) ≤
      C * mixedSmoothNorm s μ f *
        n ^ (-(μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2)) *
        ((m + r₂ : ℕ) : ℝ) ^
          (γ * (μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2) - (μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2)) := by
  set α₁ := μ - 2 * (r₁ : ℝ) + 3 / 2
  set α₂ := μ - 2 * (r₂ : ℝ) + 3 / 2
  set β₁ := μ - 2 * (r₁ : ℝ) + 1 / s + 1 / 2
  set β₂ := μ - 2 * (r₂ : ℝ) + 1 / s + 1 / 2
  have hβ₁_pos : 0 < β₁ := by
    have : 1 / s ≤ 1 := div_le_one_of_le₀ hs (by linarith)
    dsimp [β₁]; linarith
  have hγ_pos : 0 < γ := by linarith
  have hdiff_pos : 0 < β₂ / γ - β₁ := by
    rw [γC₂_def] at hγ_lt
    have hlt : γ * β₁ < β₂ := (lt_div_iff₀ hβ₁_pos).mp hγ_lt
    have : β₁ < β₂ / γ := (lt_div_iff₀ hγ_pos).mpr (by linarith)
    linarith
  rcases eq_or_lt_of_le hs with rfl | hs1
  · refine ⟨1, zero_lt_one, fun n hn l m hlm f hf ↦ ?_⟩
    set M := ((m + r₂ : ℕ) : ℝ)
    have hM_one : 1 ≤ M := by dsimp [M]; exact_mod_cast hr₂.trans (Nat.le_add_left r₂ m)
    have hn_pos : 0 < n := by linarith
    have hhold := (holder_tsum_rem (le_refl 1) hμ hr hf
      (fun ij ↦ ij.1 ∈ Finset.Icc (l + r₁) ⌊n / M ^ γ⌋₊ ∧
        (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ))).2.1 rfl
      (n ^ (-β₁) * M ^ (γ * β₁ - β₂)) (by positivity) fun ij hij hk1 _ ↦ ?_
    · linarith
    · have hk_pos : (0 : ℝ) < ij.1 := Nat.cast_pos.mpr hk1
      have hk_le : (ij.1 : ℝ) ≤ n / M ^ γ :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hij.1).2).trans (Nat.floor_le (by positivity))
      have hb1 : μ - 2 * (r₁ : ℝ) + 3 / 2 = β₁ := by dsimp [β₁]; norm_num; ring
      have hb2 : μ - 2 * (r₂ : ℝ) + 3 / 2 = β₂ := by dsimp [β₂]; norm_num; ring
      rw [hb1, hb2]
      have hβ₂_pos : 0 < β₂ := by
        have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
        dsimp [β₂]; linarith [show (1 / (1 : ℝ)) = 1 by norm_num]
      have hj_le : (ij.2 : ℝ) ^ (-β₂) ≤ ((n / (ij.1 : ℝ)) ^ (1 / γ)) ^ (-β₂) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hij.2.le (by linarith)
      calc (ij.1 : ℝ) ^ (-β₁) * (ij.2 : ℝ) ^ (-β₂)
          ≤ (ij.1 : ℝ) ^ (-β₁) * ((n / (ij.1 : ℝ)) ^ (1 / γ)) ^ (-β₂) :=
            mul_le_mul_of_nonneg_left hj_le (by positivity)
        _ = n ^ (-β₂ / γ) * ((ij.1 : ℝ) ^ (-β₁) * (ij.1 : ℝ) ^ (β₂ / γ)) := by
            rw [← Real.rpow_mul (by positivity), Real.div_rpow hn_pos.le hk_pos.le,
              div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]
            have he1 : 1 / γ * -β₂ = -β₂ / γ := by ring
            have he2 : -(-β₂ / γ) = β₂ / γ := by ring
            rw [he1, he2]; ring
        _ = n ^ (-β₂ / γ) * (ij.1 : ℝ) ^ (β₂ / γ - β₁) := by
            rw [← Real.rpow_add hk_pos, show -β₁ + β₂ / γ = β₂ / γ - β₁ by ring]
        _ ≤ n ^ (-β₂ / γ) * (n / M ^ γ) ^ (β₂ / γ - β₁) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk_pos.le hk_le hdiff_pos.le)
              (by positivity)
        _ = n ^ (-β₁) * M ^ (γ * β₁ - β₂) := by
            rw [Real.div_rpow hn_pos.le (by positivity),
              div_eq_mul_inv (n ^ (β₂ / γ - β₁)),
              ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity),
              ← mul_assoc, ← Real.rpow_add hn_pos,
              show -β₂ / γ + (β₂ / γ - β₁) = -β₁ by ring,
              show γ * -(β₂ / γ - β₁) = γ * β₁ - β₂ by
                field_simp [hγ_pos.ne']; ring]
  · set q := s / (s - 1)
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
    have hκ : -1 < (β₂ / γ - β₁) * q - 1 := by nlinarith [mul_pos hdiff_pos hq_pos]
    obtain ⟨C_j, hC_j, htj⟩ := Real.tsum_ite_lt_rpow_le_of_lt_neg_one hα2_q
    obtain ⟨C_k, hC_k, htk⟩ := Real.sum_rpow_Icc_le_of_neg_one_lt hκ
    refine ⟨(C_j * C_k) ^ (1 - 1 / s), by positivity, fun n hn l m hlm f hf ↦ ?_⟩
    set L := ((l + r₁ : ℕ) : ℝ)
    set M := ((m + r₂ : ℕ) : ℝ)
    have hM_pos : 0 < M := by dsimp [M]; exact Nat.cast_pos.mpr (by omega)
    have hn_pos : 0 < n := by linarith
    have hLM : L * M ^ γ ≤ n := (Real.mem_hyperbolicCrossShift_iff hr₁ hr₂ hγ).mp hlm
    have hL_le : L ≤ n / M ^ γ := (le_div_iff₀ (by positivity)).mpr hLM
    have hfl_le : l + r₁ ≤ ⌊n / M ^ γ⌋₊ := Nat.le_floor hL_le
    let S := Finset.Icc (l + r₁) ⌊n / M ^ γ⌋₊
    have hhold := (holder_tsum_rem hs hμ hr hf
      (fun ij ↦ ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ))).2.2 hs1
    let g : ℕ → ℕ → ℝ := fun k j ↦
      if (n / (k : ℝ)) ^ (1 / γ) < (j : ℝ) then
        (k : ℝ) ^ (-α₁ * q) * (j : ℝ) ^ (-α₂ * q)
      else 0
    have hg_sum : ∀ k ∈ S, Summable (g k) := by
      intro k _
      refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp [g]; split_ifs <;> positivity)
        (fun j ↦ by
          dsimp [g]; split_ifs <;>
            [exact le_rfl; exact mul_nonneg (by positivity) (by positivity)])
        ((Real.summable_nat_rpow.mpr hα2_q).mul_left ((k : ℝ) ^ (-α₁ * q)))
    obtain ⟨hS_sum, hS_eq⟩ := tsum_ite_mem_finset_fst hg_sum
    have hsub : (∑' ij : ℕ × ℕ,
        if (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
          (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q)
        else 0) ≤ ∑ k ∈ S, ∑' j : ℕ, g k j := by
      rw [← hS_eq]
      have hpt : ∀ ij : ℕ × ℕ,
          (if (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
            (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q)
          else 0) ≤ if ij.1 ∈ S then g ij.1 ij.2 else 0 := by
        intro ij
        dsimp [g]
        by_cases h1 : (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2
        · simp [h1]
        · simp only [h1, ↓reduceIte]; split_ifs <;> positivity
      have hs_lhs : Summable (fun ij : ℕ × ℕ ↦
          if (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
            (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q)
          else 0) :=
        Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hpt hS_sum
      exact hs_lhs.tsum_le_tsum hpt hS_sum
    have hinner_k : ∀ k ∈ S, (∑' j : ℕ, g k j) ≤
        C_j * n ^ (-β₂ * q / γ) * (k : ℝ) ^ ((β₂ / γ - β₁) * q - 1) := by
      intro k hk
      have hk1 : 1 ≤ k := hr₁.trans ((Nat.le_add_left r₁ l).trans (Finset.mem_Icc.mp hk).1)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk_div : (k : ℝ) ≤ n / M ^ γ :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (by positivity))
      have hM_nk : 1 ≤ (n / (k : ℝ)) ^ (1 / γ) := by
        have h1 : 1 ≤ n / (k : ℝ) := by
          have hM1 : (1 : ℝ) ≤ M ^ γ :=
            Real.one_le_rpow
              (by dsimp [M]; exact_mod_cast hr₂.trans (Nat.le_add_left r₂ m)) hγ_pos.le
          exact (one_le_div hk_pos).mpr (by nlinarith [ (le_div_iff₀ (by positivity)).mp hk_div ])
        exact Real.one_le_rpow h1 (one_div_nonneg.mpr hγ_pos.le)
      have hg_fact : (∑' j : ℕ, g k j) = (k : ℝ) ^ (-α₁ * q) *
          ∑' j : ℕ, if (n / (k : ℝ)) ^ (1 / γ) < (j : ℝ) then (j : ℝ) ^ (-α₂ * q) else 0 := by
        rw [← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        dsimp [g]; split_ifs <;> ring
      rw [hg_fact]
      have hj_bd := htj ((n / (k : ℝ)) ^ (1 / γ)) hM_nk
      have hexp2 : -α₂ * q + 1 = -β₂ * q := by
        dsimp [α₂, β₂, q]; field_simp [hs_pos.ne', hsm1.ne']; ring
      have hexp1 : -α₁ * q + β₂ * q / γ = (β₂ / γ - β₁) * q - 1 := by
        dsimp [α₁, β₁, q]; field_simp [hs_pos.ne', hsm1.ne', hγ_pos.ne']; ring
      calc (k : ℝ) ^ (-α₁ * q) *
            ∑' j : ℕ, (if (n / (k : ℝ)) ^ (1 / γ) < (j : ℝ) then (j : ℝ) ^ (-α₂ * q) else 0)
          ≤ (k : ℝ) ^ (-α₁ * q) * (C_j * ((n / (k : ℝ)) ^ (1 / γ)) ^ (-α₂ * q + 1)) :=
            mul_le_mul_of_nonneg_left hj_bd (by positivity)
        _ = C_j * n ^ (-β₂ * q / γ) * ((k : ℝ) ^ (-α₁ * q) * (k : ℝ) ^ (β₂ * q / γ)) := by
            rw [hexp2, ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
              Real.div_rpow hn_pos.le hk_pos.le, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le,
              show -(-β₂ * q / γ) = β₂ * q / γ by ring]
            ring
        _ = C_j * n ^ (-β₂ * q / γ) * (k : ℝ) ^ ((β₂ / γ - β₁) * q - 1) := by
            rw [← Real.rpow_add hk_pos, hexp1]
    have hsum_k : ∑ k ∈ S, ∑' j : ℕ, g k j ≤
        (C_j * C_k) * n ^ (-β₁ * q) * M ^ ((γ * β₁ - β₂) * q) := by
      have hk_bd := htk (l + r₁) ⌊n / M ^ γ⌋₊ (by omega) hfl_le
      have hfl_pow : (⌊n / M ^ γ⌋₊ : ℝ) ^ ((β₂ / γ - β₁) * q - 1 + 1) ≤
          (n / M ^ γ) ^ ((β₂ / γ - β₁) * q) := by
        rw [sub_add_cancel]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity))
          (mul_pos hdiff_pos hq_pos).le
      calc ∑ k ∈ S, ∑' j : ℕ, g k j
          ≤ ∑ k ∈ S, C_j * n ^ (-β₂ * q / γ) * (k : ℝ) ^ ((β₂ / γ - β₁) * q - 1) :=
            Finset.sum_le_sum hinner_k
        _ = C_j * n ^ (-β₂ * q / γ) * ∑ k ∈ S, (k : ℝ) ^ ((β₂ / γ - β₁) * q - 1) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C_j * n ^ (-β₂ * q / γ) * (C_k * (n / M ^ γ) ^ ((β₂ / γ - β₁) * q)) :=
            mul_le_mul_of_nonneg_left (hk_bd.trans (mul_le_mul_of_nonneg_left hfl_pow hC_k.le))
              (by positivity)
        _ = (C_j * C_k) * (n ^ (-β₂ * q / γ) * n ^ ((β₂ / γ - β₁) * q)) *
              ((M ^ γ) ^ ((β₂ / γ - β₁) * q))⁻¹ := by
            rw [Real.div_rpow hn_pos.le (by positivity), div_eq_mul_inv]; ring
        _ = (C_j * C_k) * n ^ (-β₁ * q) * M ^ ((γ * β₁ - β₂) * q) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_neg (by positivity),
              ← Real.rpow_mul hM_pos.le,
              show -β₂ * q / γ + (β₂ / γ - β₁) * q = -β₁ * q by
                field_simp [hγ_pos.ne']; ring,
              show γ * -((β₂ / γ - β₁) * q) = (γ * β₁ - β₂) * q by
                field_simp [hγ_pos.ne']; ring]
    have hexp_pos : 0 ≤ 1 - 1 / s := by
      have : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs_pos.le
      linarith
    have hq_inv : q * (1 - 1 / s) = 1 := by
      dsimp [q]; field_simp [hs_pos.ne', hsm1.ne']
    have hpow_bd : (∑' ij : ℕ × ℕ,
          if (ij.1 ∈ S ∧ (n / (ij.1 : ℝ)) ^ (1 / γ) < (ij.2 : ℝ)) ∧ 1 ≤ ij.1 ∧ 1 ≤ ij.2 then
            (ij.1 : ℝ) ^ (-α₁ * q) * (ij.2 : ℝ) ^ (-α₂ * q)
          else 0) ^ (1 - 1 / s) ≤
        (C_j * C_k) ^ (1 - 1 / s) * n ^ (-β₁) * M ^ (γ * β₁ - β₂) := by
      calc _ ≤ ((C_j * C_k) * n ^ (-β₁ * q) * M ^ ((γ * β₁ - β₂) * q)) ^ (1 - 1 / s) :=
            Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)
              (hsub.trans hsum_k) hexp_pos
        _ = (C_j * C_k) ^ (1 - 1 / s) * (n ^ (-β₁ * q)) ^ (1 - 1 / s) *
              (M ^ ((γ * β₁ - β₂) * q)) ^ (1 - 1 / s) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
        _ = (C_j * C_k) ^ (1 - 1 / s) * n ^ (-β₁) * M ^ (γ * β₁ - β₂) := by
            rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hM_pos.le,
              mul_assoc (-β₁), mul_assoc (γ * β₁ - β₂), hq_inv, mul_one, mul_one]
    calc _ ≤ mixedSmoothNorm s μ f * _ := hhold
      _ ≤ mixedSmoothNorm s μ f * ((C_j * C_k) ^ (1 - 1 / s) * n ^ (-β₁) * M ^ (γ * β₁ - β₂)) :=
          mul_le_mul_of_nonneg_left hpow_bd (mixedSmoothNorm_nonneg s μ f)
      _ = (C_j * C_k) ^ (1 - 1 / s) * mixedSmoothNorm s μ f * n ^ (-β₁) * M ^ (γ * β₁ - β₂) := by
          ring


end Papers.arxiv_2309_09710
