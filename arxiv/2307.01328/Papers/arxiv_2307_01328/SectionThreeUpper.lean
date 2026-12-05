module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Alvarez, Cristine Pinto, "A maximal
   inequality for local empirical processes under weak dependence", arXiv:2307.01328 (v1),
   https://arxiv.org/abs/2307.01328. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01328.Defs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 3 Algebraic Covering-Number Upper Bound

Formalizes the standalone Section 3 algebraic covering-number upper bound for the complexity
penalty functional `thmPsiTerm` at $q = 2$ under polynomial uniform covering numbers, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_01328.thmPsiTerm_two_le_of_poly_covering`
- `Papers.arxiv_2307_01328.thmPsiTerm_two_le_of_poly_covering_thmRange`

## Source correspondence

- `document.tex` (`\label{sec_app}`, lines 134–143):
  `thmPsiTerm_two_le_of_poly_covering`, `thmPsiTerm_two_le_of_poly_covering_thmRange`.

## Formalization Notes

None.
-/

public section

open Real

namespace Papers.arxiv_2307_01328

private lemma one_lt_log_of_four_le {n : ℕ} (hn : 4 ≤ n) : (1 : ℝ) < Real.log (n : ℝ) := by
  have hexp : Real.exp 1 < (4 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1) (hexp.trans_le hn4)

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp 1 < (4 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have h1 : (1 : ℝ) < Real.log (4 : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  linarith

private lemma l_add_one_lt_log_sub_mul_log {C v δ : ℝ} {l : ℕ} (hv : 0 < v) (hδ0 : 0 < δ)
    (hδexp : δ < Real.exp ((Real.log C - ((l : ℝ) + 1)) / v)) :
    (l : ℝ) + 1 < Real.log C - v * Real.log δ := by
  have hlogδ : Real.log δ < (Real.log C - ((l : ℝ) + 1)) / v :=
    Real.log_lt_iff_lt_exp hδ0 |>.mpr hδexp
  have hmul : Real.log δ * v < Real.log C - ((l : ℝ) + 1) := (lt_div_iff₀ hv).mp hlogδ
  linarith

private lemma ent_le_log_sub_mul_log {C v δ : ℝ} {l : ℕ} {ω : ℝ → ℝ}
    (hC : 0 < C) (hv : 0 < v) (hδ0 : 0 < δ)
    (hδexp : δ < Real.exp ((Real.log C - ((l : ℝ) + 1)) / v))
    (hω0 : 0 ≤ ω δ) (hωle : ω δ ≤ C * (1 / δ) ^ v) :
    max ((l : ℝ) + 1) (Real.log (ω δ)) ≤ Real.log C - v * Real.log δ := by
  have hl_lt : (l : ℝ) + 1 < Real.log C - v * Real.log δ :=
    l_add_one_lt_log_sub_mul_log hv hδ0 hδexp
  refine max_le hl_lt.le ?_
  rcases eq_or_lt_of_le hω0 with hω_eq | hω_pos
  · rw [← hω_eq, Real.log_zero]
    linarith [show (0 : ℝ) ≤ (l : ℝ) + 1 by positivity]
  · have h1δ : 0 < 1 / δ := one_div_pos.mpr hδ0
    have hlogω : Real.log (ω δ) ≤ Real.log (C * (1 / δ) ^ v) := Real.log_le_log hω_pos hωle
    have hlog_rhs : Real.log (C * (1 / δ) ^ v) = Real.log C - v * Real.log δ := by
      rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos h1δ v).ne', Real.log_rpow h1δ, one_div,
        Real.log_inv]
      ring
    exact hlogω.trans_eq hlog_rhs

private lemma two_pow_lt_two_mul_of_le_upperLevel {n l : ℕ} (hn : 1 ≤ n) (hl1 : 1 ≤ l)
    (hl_up : l ≤ upperLevel n) : (2 : ℝ) ^ l < 2 * (n : ℝ) := by
  have hup : upperLevel n = ⌈Real.logb 2 (n : ℝ)⌉₊ := rfl
  rw [hup] at hl_up
  have hl1_lt : ((l - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hceil : ⌈Real.logb 2 (n : ℝ)⌉₊ ≤ l - 1 := Nat.ceil_le.mpr hle
    have : l ≤ l - 1 := hl_up.trans hceil
    omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : ((l - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (n : ℝ) := by
    have h1 := (mul_lt_mul_iff_left₀ hlog2).mpr hl1_lt
    rwa [Real.logb, div_mul_cancel₀ _ hlog2.ne'] at h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_lt : (2 : ℝ) ^ (l - 1) < (n : ℝ) := by
    refine (Real.log_lt_log_iff (by positivity) hn_pos).mp ?_
    rwa [Real.log_pow]
  have hl_eq : l = (l - 1) + 1 := by omega
  calc
    (2 : ℝ) ^ l = (2 : ℝ) ^ ((l - 1) + 1) := by rw [← hl_eq]
    _ = 2 * (2 : ℝ) ^ (l - 1) := by rw [pow_succ']
    _ < 2 * (n : ℝ) := mul_lt_mul_of_pos_left hpow_lt (by norm_num)

private lemma l_add_one_lt_four_mul_log {n l : ℕ} (hn : 4 ≤ n) (hl_up : l ≤ upperLevel n) :
    (l : ℝ) + 1 < 4 * Real.log (n : ℝ) := by
  have h1log : (1 : ℝ) < Real.log (n : ℝ) := one_lt_log_of_four_le hn
  have hhalf : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have hup : upperLevel n = ⌈Real.logb 2 (n : ℝ)⌉₊ := rfl
  rw [hup] at hl_up
  have hlogb_nn : 0 ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb]
    exact div_nonneg (by linarith) (Real.log_nonneg (by norm_num))
  have hl_lt : (l : ℝ) < Real.logb 2 (n : ℝ) + 1 := by
    have h1 : (l : ℝ) ≤ (⌈Real.logb 2 (n : ℝ)⌉₊ : ℝ) := by exact_mod_cast hl_up
    exact h1.trans_lt (Nat.ceil_lt_add_one hlogb_nn)
  have hlogb_lt : Real.logb 2 (n : ℝ) < 2 * Real.log (n : ℝ) := by
    rw [Real.logb]
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    calc
      Real.log (n : ℝ) / Real.log 2 < Real.log (n : ℝ) / (1 / 2) :=
        div_lt_div_of_pos_left hlog_pos (by norm_num) hhalf
      _ = 2 * Real.log (n : ℝ) := by ring
  linarith

private lemma sqrt_max_ln_div_pow_le {n l : ℕ} (hn : 1 ≤ n) (hl1 : 1 ≤ l)
    (hl_up : l ≤ upperLevel n) :
    Real.sqrt (max ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) 1) ≤
      Real.sqrt 2 * Real.sqrt ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) := by
  have h2l_lt : (2 : ℝ) ^ l < 2 * (n : ℝ) :=
    two_pow_lt_two_mul_of_le_upperLevel hn hl1 hl_up
  have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have h1_le : (1 : ℝ) ≤ 2 * ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) := by
    have h_mul : (n : ℝ) ≤ (l : ℝ) * (n : ℝ) := by nlinarith
    have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
    rw [← mul_div_assoc, le_div_iff₀ h2l_pos]
    linarith [h2l_lt, h_mul]
  have hmain_nn : 0 ≤ (l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l := by positivity
  have hmax : max ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) 1 ≤
      2 * ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) :=
    max_le (by linarith) h1_le
  calc
    Real.sqrt (max ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) 1)
        ≤ Real.sqrt (2 * ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l)) := Real.sqrt_le_sqrt hmax
    _ = Real.sqrt 2 * Real.sqrt ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) :=
        Real.sqrt_mul (by norm_num) _

private lemma third_factor_le_of_poly_covering {n l : ℕ} (hn : 4 ≤ n) (hl1 : 1 ≤ l)
    (hl_up : l ≤ upperLevel n) :
    ((n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 2 * ((l : ℝ) + 1) +
        Real.sqrt (max ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) (((n : ℝ) ^ 2)⁻¹)) *
          Real.sqrt ((l : ℝ) + 1)) ^ (((2 : ℝ) - 1) / (2 : ℝ)) +
      ((2 : ℝ) ^ ((((2 : ℝ) - 1) / (2 : ℝ)) * ((l : ℝ) + 1)))⁻¹ ≤
      9 * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) /
        (2 : ℝ) ^ ((1 / 2 : ℝ) * ((l : ℝ) + 1))) := by
  have hexp_half : (((2 : ℝ) - 1) / (2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
  rw [hexp_half]
  set D : ℝ := (2 : ℝ) ^ ((1 / 2 : ℝ) * ((l : ℝ) + 1))
  have hD_pos : 0 < D := Real.rpow_pos_of_pos (by norm_num) _
  have hD_sq : D ^ 2 = (2 : ℝ) ^ (l + 1) := by
    dsimp only [D]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 / 2 : ℝ) * ((l : ℝ) + 1))) 2,
      ← Real.rpow_mul (by norm_num)]
    have hmul : (1 / 2 : ℝ) * ((l : ℝ) + 1) * ((2 : ℕ) : ℝ) = ((l + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hmul, Real.rpow_natCast]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_gt1 : (1 : ℝ) < Real.log (n : ℝ) := one_lt_log_of_four_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hl_bound : (l : ℝ) + 1 < 4 * Real.log (n : ℝ) := l_add_one_lt_four_mul_log hn hl_up
  have h2l_lt : (2 : ℝ) ^ l < 2 * (n : ℝ) :=
    two_pow_lt_two_mul_of_le_upperLevel (by omega) hl1 hl_up
  have h2l1_lt : (2 : ℝ) ^ (l + 1) < 4 * (n : ℝ) := by
    rw [pow_succ']
    linarith
  set A : ℝ := (n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 2 * ((l : ℝ) + 1)
  set B : ℝ :=
    Real.sqrt (max ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) (((n : ℝ) ^ 2)⁻¹)) *
      Real.sqrt ((l : ℝ) + 1)
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hrhs_sq : (4 * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / D)) ^ 2 =
      16 * (Real.log (n : ℝ)) ^ 3 / (2 : ℝ) ^ (l + 1) := by
    rw [mul_pow, div_pow, hD_sq]
    have hlog3 : ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2 = (Real.log (n : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog_pos.le]
      norm_num
    rw [hlog3]
    ring
  have hsqrtA : Real.sqrt A ≤ 4 * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / D) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [hrhs_sq]
    have hn_inv : (n : ℝ)⁻¹ < 4 / (2 : ℝ) ^ (l + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      calc
        (n : ℝ)⁻¹ * (2 : ℝ) ^ (l + 1) < (n : ℝ)⁻¹ * (4 * (n : ℝ)) :=
          mul_lt_mul_of_pos_left h2l1_lt (inv_pos.mpr hn_pos)
        _ = 4 := by field_simp
    calc
      A ≤ (n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 2 * (4 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hl_bound.le (by positivity)
      _ = 4 * (Real.log (n : ℝ)) ^ 3 * (n : ℝ)⁻¹ := by ring
      _ ≤ 4 * (Real.log (n : ℝ)) ^ 3 * (4 / (2 : ℝ) ^ (l + 1)) :=
        mul_le_mul_of_nonneg_left hn_inv.le (by positivity)
      _ = 16 * (Real.log (n : ℝ)) ^ 3 / (2 : ℝ) ^ (l + 1) := by ring
  have hsqrtB : Real.sqrt B ≤ 4 * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / D) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [hrhs_sq]
    have hmax_eq :
        max ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) (((n : ℝ) ^ 2)⁻¹) =
          (l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ)) := by
      refine max_eq_left ?_
      have h2l_le_ln : (2 : ℝ) ^ l ≤ (l : ℝ) * (n : ℝ) := by
        rcases eq_or_lt_of_le hl1 with rfl | hl2
        · have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          norm_num
          linarith
        · have hl2' : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
          calc
            (2 : ℝ) ^ l ≤ 2 * (n : ℝ) := h2l_lt.le
            _ ≤ (l : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hl2' hn_pos.le
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hB_le : B ≤ ((l : ℝ) + 1) / Real.sqrt ((2 : ℝ) ^ l * (n : ℝ)) := by
      dsimp only [B]
      rw [hmax_eq]
      have h1 : Real.sqrt ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) ≤
          Real.sqrt ((l : ℝ) + 1) / Real.sqrt ((2 : ℝ) ^ l * (n : ℝ)) := by
        rw [← Real.sqrt_div (by positivity)]
        exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (by positivity))
      calc
        Real.sqrt ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) * Real.sqrt ((l : ℝ) + 1)
            ≤ (Real.sqrt ((l : ℝ) + 1) / Real.sqrt ((2 : ℝ) ^ l * (n : ℝ))) *
              Real.sqrt ((l : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ = (Real.sqrt ((l : ℝ) + 1) * Real.sqrt ((l : ℝ) + 1)) /
              Real.sqrt ((2 : ℝ) ^ l * (n : ℝ)) := by ring
        _ = ((l : ℝ) + 1) / Real.sqrt ((2 : ℝ) ^ l * (n : ℝ)) := by
          rw [Real.mul_self_sqrt (by positivity)]
    have hpow_le_sqrt : (2 : ℝ) ^ (l + 1) ≤ 4 * Real.sqrt ((2 : ℝ) ^ l * (n : ℝ)) := by
      have hsq : ((2 : ℝ) ^ (l + 1)) ^ 2 ≤ (4 * Real.sqrt ((2 : ℝ) ^ l * (n : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hsq2 : ((2 : ℝ) ^ (l + 1)) ^ 2 = 4 * (2 : ℝ) ^ l * (2 : ℝ) ^ l := by
          rw [pow_succ']; ring
        rw [hsq2]
        have h2l_nn : (0 : ℝ) ≤ (2 : ℝ) ^ l := by positivity
        have hstep : 4 * (2 : ℝ) ^ l * (2 : ℝ) ^ l ≤ 4 * (2 : ℝ) ^ l * (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h2l_lt.le (by positivity)
        have h8 : 4 * (2 : ℝ) ^ l * (2 * (n : ℝ)) ≤ 4 ^ 2 * ((2 : ℝ) ^ l * (n : ℝ)) := by
          nlinarith [hn_pos]
        exact hstep.trans h8
      nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ l * (n : ℝ)),
        show (0 : ℝ) ≤ (2 : ℝ) ^ (l + 1) by positivity]
    have hinv_sqrt : (Real.sqrt ((2 : ℝ) ^ l * (n : ℝ)))⁻¹ ≤ 4 / (2 : ℝ) ^ (l + 1) := by
      have hsqrt_pos : 0 < Real.sqrt ((2 : ℝ) ^ l * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      rw [inv_eq_one_div, div_le_div_iff₀ hsqrt_pos (by positivity)]
      linarith
    have hlog_le_cube : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
      have hsq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      calc
        Real.log (n : ℝ) = Real.log (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hlog_pos.le
        _ = (Real.log (n : ℝ)) ^ 3 := by ring
    calc
      B ≤ ((l : ℝ) + 1) * (Real.sqrt ((2 : ℝ) ^ l * (n : ℝ)))⁻¹ := by
        rw [div_eq_mul_inv] at hB_le
        exact hB_le
      _ ≤ (4 * (Real.log (n : ℝ)) ^ 3) * (4 / (2 : ℝ) ^ (l + 1)) :=
        mul_le_mul (by linarith) hinv_sqrt (by positivity) (by positivity)
      _ = 16 * (Real.log (n : ℝ)) ^ 3 / (2 : ℝ) ^ (l + 1) := by ring
  have hD_inv : D⁻¹ ≤ (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / D := by
    have h1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) :=
      Real.one_le_rpow hlog_gt1.le (by norm_num)
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right h1 hD_pos.le
  have hrpow_sqrt : (A + B) ^ (1 / 2 : ℝ) = Real.sqrt (A + B) := by
    rw [Real.sqrt_eq_rpow, one_div]
  have hsqrt_add : Real.sqrt (A + B) ≤ Real.sqrt A + Real.sqrt B := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
    nlinarith [Real.sqrt_nonneg A, Real.sqrt_nonneg B]
  calc
    (A + B) ^ (1 / 2 : ℝ) + D⁻¹ = Real.sqrt (A + B) + D⁻¹ := by rw [hrpow_sqrt]
    _ ≤ (Real.sqrt A + Real.sqrt B) + D⁻¹ := add_le_add hsqrt_add le_rfl
    _ ≤ 4 * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / D) +
          4 * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / D) +
          ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / D) := by
        linarith
    _ = 9 * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) / D) := by ring

private lemma one_le_of_thmLowerLevel_le {Mg bn : ℝ} {l : ℕ} (hMg : 0 < Mg) (hbn : 0 < bn)
    (hMgbn : Mg * bn < 1) (hl₀ : thmLowerLevel Mg bn ≤ (l : ℤ)) : 1 ≤ l := by
  have hlow : thmLowerLevel Mg bn = ⌈-Real.logb 2 (Mg * bn)⌉ := rfl
  rw [hlow] at hl₀
  have hprod_pos : 0 < Mg * bn := mul_pos hMg hbn
  have hlog_neg : Real.log (Mg * bn) < 0 := Real.log_neg hprod_pos hMgbn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_neg : Real.logb 2 (Mg * bn) < 0 := div_neg_of_neg_of_pos hlog_neg hlog2
  have hneg_pos : ((0 : ℤ) : ℝ) < -Real.logb 2 (Mg * bn) := by
    simpa using neg_pos.mpr hlogb_neg
  have hceil_pos : (0 : ℤ) < ⌈-Real.logb 2 (Mg * bn)⌉ := Int.lt_ceil.mpr hneg_pos
  have hl_pos : (0 : ℤ) < (l : ℤ) := hceil_pos.trans_le hl₀
  exact_mod_cast hl_pos

/-- Standalone Section 3 algebraic upper bound (`\label{eq_upper}`, line 141) on `thmPsiTerm`
at $q = 2$ for function classes with polynomial uniform $L^2$ covering numbers. -/
theorem thmPsiTerm_two_le_of_poly_covering :
    ∃ G : ℝ, 0 < G ∧
      ∀ {n l : ℕ} {C v : ℝ} {ω : ℝ → ℝ} {δ : ℝ},
        4 ≤ n → 1 ≤ l → l ≤ upperLevel n →
        0 < C → 0 < v →
        0 < δ → δ ≤ 1 →
        δ < Real.exp ((Real.log C - ((l : ℝ) + 1)) / v) →
        0 ≤ ω δ → ω δ ≤ C * (1 / δ) ^ v →
        thmPsiTerm n l 2 ω δ ≤
          G * (Real.log (n : ℝ)) ^ 2 * (Real.log C - v * Real.log δ) +
            G * Real.sqrt ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) *
              Real.sqrt (Real.log C - v * Real.log δ) +
            G * (n : ℝ) * δ * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) /
              (2 : ℝ) ^ ((1 / 2 : ℝ) * ((l : ℝ) + 1))) := by
  refine ⟨9, by norm_num, ?_⟩
  intro n l C v ω δ hn hl1 hl_up hC hv hδ0 _hδ1 hδexp hω0 hωle
  have hent_le : max ((l : ℝ) + 1) (Real.log (ω δ)) ≤ Real.log C - v * Real.log δ :=
    ent_le_log_sub_mul_log hC hv hδ0 hδexp hω0 hωle
  have hent_nn : 0 ≤ max ((l : ℝ) + 1) (Real.log (ω δ)) := by
    exact le_trans (by positivity) (le_max_left _ _)
  have hsqrt_ent :
      Real.sqrt (max ((l : ℝ) + 1) (Real.log (ω δ))) ≤ Real.sqrt (Real.log C - v * Real.log δ) :=
    Real.sqrt_le_sqrt hent_le
  have hsqrt_max :
      Real.sqrt (max ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) 1) ≤
        Real.sqrt 2 * Real.sqrt ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) :=
    sqrt_max_ln_div_pow_le (by omega) hl1 hl_up
  have hthird :
      ((n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 2 * ((l : ℝ) + 1) +
          Real.sqrt (max ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) (((n : ℝ) ^ 2)⁻¹)) *
            Real.sqrt ((l : ℝ) + 1)) ^ (((2 : ℝ) - 1) / (2 : ℝ)) +
        ((2 : ℝ) ^ ((((2 : ℝ) - 1) / (2 : ℝ)) * ((l : ℝ) + 1)))⁻¹ ≤
        9 * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) /
          (2 : ℝ) ^ ((1 / 2 : ℝ) * ((l : ℝ) + 1))) :=
    third_factor_le_of_poly_covering hn hl1 hl_up
  have hterm1 :
      (Real.log (n : ℝ)) ^ 2 * max ((l : ℝ) + 1) (Real.log (ω δ)) ≤
        9 * (Real.log (n : ℝ)) ^ 2 * (Real.log C - v * Real.log δ) := by
    have hlog_sq_nn : 0 ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
    have h1 : (Real.log (n : ℝ)) ^ 2 * max ((l : ℝ) + 1) (Real.log (ω δ)) ≤
        (Real.log (n : ℝ)) ^ 2 * (Real.log C - v * Real.log δ) :=
      mul_le_mul_of_nonneg_left hent_le hlog_sq_nn
    have hlogC_nn : 0 ≤ Real.log C - v * Real.log δ := hent_nn.trans hent_le
    nlinarith [mul_nonneg hlog_sq_nn hlogC_nn]
  have hterm2 :
      Real.sqrt (max ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) 1) *
          Real.sqrt (max ((l : ℝ) + 1) (Real.log (ω δ))) ≤
        9 * Real.sqrt ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) *
          Real.sqrt (Real.log C - v * Real.log δ) := by
    have hsqrt2_le : Real.sqrt 2 ≤ 9 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hprod1 :
        Real.sqrt (max ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) 1) *
            Real.sqrt (max ((l : ℝ) + 1) (Real.log (ω δ))) ≤
          (Real.sqrt 2 * Real.sqrt ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l)) *
            Real.sqrt (Real.log C - v * Real.log δ) :=
      mul_le_mul hsqrt_max hsqrt_ent (Real.sqrt_nonneg _) (by positivity)
    have hprod2 :
        (Real.sqrt 2 * Real.sqrt ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l)) *
            Real.sqrt (Real.log C - v * Real.log δ) ≤
          9 * Real.sqrt ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) *
            Real.sqrt (Real.log C - v * Real.log δ) := by
      have hnn : 0 ≤ Real.sqrt ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) *
          Real.sqrt (Real.log C - v * Real.log δ) := by positivity
      calc
        (Real.sqrt 2 * Real.sqrt ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l)) *
            Real.sqrt (Real.log C - v * Real.log δ)
            = Real.sqrt 2 * (Real.sqrt ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) *
                Real.sqrt (Real.log C - v * Real.log δ)) := by ring
        _ ≤ 9 * (Real.sqrt ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) *
              Real.sqrt (Real.log C - v * Real.log δ)) :=
            mul_le_mul_of_nonneg_right hsqrt2_le hnn
        _ = 9 * Real.sqrt ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) *
              Real.sqrt (Real.log C - v * Real.log δ) := by ring
    exact hprod1.trans hprod2
  have hterm3 :
      (n : ℝ) * δ *
          (((n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 2 * ((l : ℝ) + 1) +
              Real.sqrt (max ((l : ℝ) / ((2 : ℝ) ^ l * (n : ℝ))) (((n : ℝ) ^ 2)⁻¹)) *
                Real.sqrt ((l : ℝ) + 1)) ^ (((2 : ℝ) - 1) / (2 : ℝ)) +
            ((2 : ℝ) ^ ((((2 : ℝ) - 1) / (2 : ℝ)) * ((l : ℝ) + 1)))⁻¹) ≤
        9 * (n : ℝ) * δ * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) /
          (2 : ℝ) ^ ((1 / 2 : ℝ) * ((l : ℝ) + 1))) := by
    have hnδ_nn : 0 ≤ (n : ℝ) * δ := by positivity
    calc
      (n : ℝ) * δ * _ ≤ (n : ℝ) * δ * (9 * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) /
          (2 : ℝ) ^ ((1 / 2 : ℝ) * ((l : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left hthird hnδ_nn
      _ = 9 * (n : ℝ) * δ * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) /
            (2 : ℝ) ^ ((1 / 2 : ℝ) * ((l : ℝ) + 1))) := by ring
  rw [thmPsiTerm_def]
  dsimp only
  linarith

/-- Theorem-range wrapper for `thmPsiTerm_two_le_of_poly_covering`, deducing $1 \le l$ from
`thmLowerLevel Mg bn ≤ (l : ℤ)` and $M_g b_n < 1$ (`\label{eq_upper}`, line 141). -/
theorem thmPsiTerm_two_le_of_poly_covering_thmRange :
    ∃ G : ℝ, 0 < G ∧
      ∀ {n l : ℕ} {Mg bn C v : ℝ} {ω : ℝ → ℝ} {δ : ℝ},
        4 ≤ n →
        0 < Mg → 0 < bn → Mg * bn < 1 →
        thmLowerLevel Mg bn ≤ (l : ℤ) → l ≤ upperLevel n →
        0 < C → 0 < v →
        0 < δ → δ ≤ 1 →
        δ < Real.exp ((Real.log C - ((l : ℝ) + 1)) / v) →
        0 ≤ ω δ → ω δ ≤ C * (1 / δ) ^ v →
        thmPsiTerm n l 2 ω δ ≤
          G * (Real.log (n : ℝ)) ^ 2 * (Real.log C - v * Real.log δ) +
            G * Real.sqrt ((l : ℝ) * (n : ℝ) / (2 : ℝ) ^ l) *
              Real.sqrt (Real.log C - v * Real.log δ) +
            G * (n : ℝ) * δ * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) /
              (2 : ℝ) ^ ((1 / 2 : ℝ) * ((l : ℝ) + 1))) := by
  obtain ⟨G, hG, hbound⟩ := thmPsiTerm_two_le_of_poly_covering
  refine ⟨G, hG, fun {n l Mg bn C v ω δ} hn hMg hbn hMgbn hl₀ hl_up hC hv hδ0 hδ1
      hδexp hω0 hωle ↦ ?_⟩
  exact hbound hn (one_le_of_thmLowerLevel_le hMg hbn hMgbn hl₀) hl_up hC hv hδ0 hδ1
    hδexp hω0 hωle

end Papers.arxiv_2307_01328
