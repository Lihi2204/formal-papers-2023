module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, "Logarithmic integrals with
   applications to BBP and Euler-type sums", arXiv:2302.06640 (v1),
   https://arxiv.org/abs/2302.06640. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Papers.arxiv_2302_06640.ParametricLogIntegrals

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Gauss Hypergeometric and Radchenko--Zagier Herglotz Integral Identities

This module formalizes under standard Lean axioms the two identities from Section 5 (Concluding
Remarks, Remarks 5.4 and 5.5) of Necdet Batir, *Logarithmic integrals with applications to BBP and
Euler-type sums* (`arXiv:2302.06640v1`):
1. The Gauss hypergeometric ${}_2F_1\bigl(\frac{1}{q}, 1 - \frac{1}{q}; \frac{1}{2}; x\bigr)$
   integral representations on $[0, 1/2]$ and $[0, 3/4]$ for the Gamma-factorial series of
   Theorem 1 and Corollary 3 (`1 < q`), together with counterexamples proving non-integrability of
   the unsubtracted integrand ${}_2F_1(\dots; x) / x$ near $x = 0$.
2. The Radchenko--Zagier Herglotz function identity expressing
   $\int_0^1 \frac{\log(x^q + 1)}{x + 1}\,dx$ for every $0 < q$ in terms of
   $F(q) = \sum_{n=1}^{\infty} \frac{\psi(q n) - \log(q n)}{n}$.

## Main declarations

* `not_intervalIntegrable_twoFOne_div_self_half`,
  `not_intervalIntegrable_twoFOne_div_self_three_fourths`.
* `intervalIntegrable_twoFOne_sub_one_div_self_half`,
  `intervalIntegrable_twoFOne_sub_one_div_self_three_fourths`,
  `tsum_two_pow_mul_Gamma_eq_integral_twoFOne`,
  `tsum_three_pow_mul_Gamma_eq_integral_twoFOne`.
* `herglotzF`, `herglotzF_def`, `summable_herglotzF_term`,
  `intervalIntegrable_log_rpow_add_one_div_add_one`,
  `integral_unit_log_rpow_add_one_div_add_one_eq_herglotzF`,
  `integral_unit_log_rpow_add_one_div_add_one_eq_herglotzF_zeta`.

## Source correspondence

* Section 5, Remark 4 (`main.tex:1150-1159`):
  `not_intervalIntegrable_twoFOne_div_self_half`,
  `not_intervalIntegrable_twoFOne_div_self_three_fourths`,
  `intervalIntegrable_twoFOne_sub_one_div_self_half`,
  `intervalIntegrable_twoFOne_sub_one_div_self_three_fourths`,
  `tsum_two_pow_mul_Gamma_eq_integral_twoFOne`,
  `tsum_three_pow_mul_Gamma_eq_integral_twoFOne`.
* Section 5, Remark 5 (`main.tex:1160-1173`):
  `herglotzF`, `herglotzF_def`, `summable_herglotzF_term`,
  `intervalIntegrable_log_rpow_add_one_div_add_one`,
  `integral_unit_log_rpow_add_one_div_add_one_eq_herglotzF`,
  `integral_unit_log_rpow_add_one_div_add_one_eq_herglotzF_zeta`.

## Formalization Notes

In Section 5, Remark 4 (`main.tex:1150-1159`, `arXiv:2302.06640v1`), the series on the left-hand
sides start at $k = 1$, whereas ${}_2F_1\bigl(\frac{1}{q}, 1 - \frac{1}{q}; \frac{1}{2}; 0\bigr)
= 1$ includes the $k = 0$ constant term $1$. Consequently the printed integrands
${}_2F_1(\dots; x) / x$ satisfy ${}_2F_1(\dots; x) / x \ge 1 / x$ on $(0, 1)$ and fail to be
integrable on $[0, 1/2]$ and $[0, 3/4]$ (`not_intervalIntegrable_twoFOne_div_self_half`,
`not_intervalIntegrable_twoFOne_div_self_three_fourths`). Subtracting the $k = 0$ term yields the
integrable kernel $({}_2F_1(\dots; x) - 1) / x$ and the exact identities
`tsum_two_pow_mul_Gamma_eq_integral_twoFOne` and `tsum_three_pow_mul_Gamma_eq_integral_twoFOne`.
-/

public section

namespace Papers.arxiv_2302_06640

open Filter Finset MeasureTheory Real Set
open scoped Nat Topology

/-! ### Remark 5.4: Gauss hypergeometric `${}_2F_1` series-integral identities -/

private lemma ascPochhammer_eval_eq_Gamma_div {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (ascPochhammer ℝ n).eval a = Gamma (a + (n : ℝ)) / Gamma a := by
  induction n with
  | zero => simp [div_self (Gamma_pos_of_pos ha).ne']
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Gamma_add_one (by positivity : a + (n : ℝ) ≠ 0)]
    ring

private lemma pow_four_mul_sq_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    (4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 ≤ 2 * (n : ℝ) * ((2 * n).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => norm_num
  | succ k ih =>
    have ih' := ih (by omega)
    rw [Nat.cast_add, Nat.cast_one] at ih'
    have h2fac : (2 * (k + 1 + 1)).factorial =
        (2 * (k + 1) + 2) * ((2 * (k + 1) + 1) * (2 * (k + 1)).factorial) := by
      rw [show 2 * (k + 1 + 1) = (2 * (k + 1) + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
    rw [pow_succ' (4 : ℝ) (k + 1), Nat.factorial_succ (k + 1), h2fac]
    push_cast
    set m : ℝ := (k : ℝ) + 1
    have h1 := mul_le_mul_of_nonneg_left ih' (show 0 ≤ 4 * (m + 1) ^ 2 by positivity)
    have h2 : 4 * (m + 1) ^ 2 * (2 * m) ≤
        2 * (m + 1) * ((2 * m + 2) * (2 * m + 1)) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2
      (show (0 : ℝ) ≤ ((2 * (k + 1)).factorial : ℝ) by positivity)
    linarith [show (4 : ℝ) * 4 ^ (k + 1) * ((m + 1) * ((k + 1).factorial : ℝ)) ^ 2 =
        4 * (m + 1) ^ 2 * (4 ^ (k + 1) * ((k + 1).factorial : ℝ) ^ 2) by ring,
      show 4 * (m + 1) ^ 2 * (2 * m * ((2 * (k + 1)).factorial : ℝ)) =
        4 * (m + 1) ^ 2 * (2 * m) * ((2 * (k + 1)).factorial : ℝ) by ring,
      show 2 * (m + 1) * ((2 * m + 2) * ((2 * m + 1) * ((2 * (k + 1)).factorial : ℝ))) =
        2 * (m + 1) * ((2 * m + 2) * (2 * m + 1)) * ((2 * (k + 1)).factorial : ℝ) by ring]

private noncomputable def batirHypergeomCoeff (q : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / q) *
    (ascPochhammer ℝ n).eval (1 - 1 / q) * ((ascPochhammer ℝ n).eval (1 / 2))⁻¹

private lemma batirHypergeomCoeff_eq_and_bounds {q : ℝ} (hq : 1 < q) (n : ℕ) :
    batirHypergeomCoeff q n =
      sin (π / q) / π *
        ((4 : ℝ) ^ n * Gamma ((n : ℝ) + 1 / q) * Gamma ((n : ℝ) + 1 - 1 / q) /
          ((2 * n).factorial : ℝ)) ∧
      0 < batirHypergeomCoeff q n ∧ batirHypergeomCoeff q n ≤ 2 := by
  have ha : 0 < 1 / q := by positivity
  have hb : 0 < 1 - 1 / q := sub_pos.mpr (div_lt_one (by linarith) |>.mpr hq)
  have hsin_pos : 0 < sin (π / q) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos hq)
  have hrefl : Gamma (1 / q) * Gamma (1 - 1 / q) = π / sin (π / q) := by
    rw [Gamma_mul_Gamma_one_sub (1 / q), show π * (1 / q) = π / q by ring]
  have hc_half : (ascPochhammer ℝ n).eval (1 / 2 : ℝ) =
      ((2 * n).factorial : ℝ) / (4 ^ n * (n.factorial : ℝ)) := by
    rw [ascPochhammer_eval_eq_Gamma_div (by norm_num) n, add_comm (1 / 2 : ℝ) (n : ℝ),
      Gamma_nat_add_one_half n, Gamma_one_half_eq]
    field_simp [(sqrt_pos.mpr pi_pos).ne']
  have heq : batirHypergeomCoeff q n =
      sin (π / q) / π *
        ((4 : ℝ) ^ n * Gamma ((n : ℝ) + 1 / q) * Gamma ((n : ℝ) + 1 - 1 / q) /
          ((2 * n).factorial : ℝ)) := by
    dsimp [batirHypergeomCoeff]
    rw [ascPochhammer_eval_eq_Gamma_div ha n, ascPochhammer_eval_eq_Gamma_div hb n, hc_half,
      add_comm (1 / q) (n : ℝ), show 1 - 1 / q + (n : ℝ) = (n : ℝ) + 1 - 1 / q by ring]
    have hGa : Gamma (1 / q) ≠ 0 := (Gamma_pos_of_pos ha).ne'
    have hGb : Gamma (1 - 1 / q) ≠ 0 := (Gamma_pos_of_pos hb).ne'
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have h2fac : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
    calc (n.factorial : ℝ)⁻¹ * (Gamma ((n : ℝ) + 1 / q) / Gamma (1 / q)) *
          (Gamma ((n : ℝ) + 1 - 1 / q) / Gamma (1 - 1 / q)) *
          (((2 * n).factorial : ℝ) / (4 ^ n * (n.factorial : ℝ)))⁻¹
        = (Gamma (1 / q) * Gamma (1 - 1 / q))⁻¹ *
            ((4 : ℝ) ^ n * Gamma ((n : ℝ) + 1 / q) * Gamma ((n : ℝ) + 1 - 1 / q) /
              ((2 * n).factorial : ℝ)) := by
            field_simp [hGa, hGb, hfac, h2fac]
      _ = sin (π / q) / π *
            ((4 : ℝ) ^ n * Gamma ((n : ℝ) + 1 / q) * Gamma ((n : ℝ) + 1 - 1 / q) /
              ((2 * n).factorial : ℝ)) := by
            rw [hrefl, inv_div]
  have hpos : 0 < batirHypergeomCoeff q n := by
    rw [heq]
    have h1 : 0 < (n : ℝ) + 1 / q := by positivity
    have h2 : 0 < (n : ℝ) + 1 - 1 / q := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact mul_pos (div_pos hsin_pos pi_pos)
      (div_pos (mul_pos (mul_pos (by positivity) (Gamma_pos_of_pos h1)) (Gamma_pos_of_pos h2))
        (Nat.cast_pos.mpr (2 * n).factorial_pos))
  refine ⟨heq, hpos, ?_⟩
  rcases n with _ | k
  · simp [batirHypergeomCoeff]
  · rw [heq]
    set m : ℕ := k + 1
    have hm_pos : (0 : ℝ) < m := by dsimp [m]; positivity
    have hG_m : Gamma (m : ℝ) = (k.factorial : ℝ) := by
      dsimp [m]; rw [Nat.cast_add, Nat.cast_one, Gamma_nat_eq_factorial]
    have hGm_pos : 0 < Gamma (m : ℝ) := Gamma_pos_of_pos hm_pos
    have hle_a : Gamma ((m : ℝ) + 1 / q) ≤ (m : ℝ) ^ (1 / q) * Gamma (m : ℝ) :=
      (div_le_iff₀ hGm_pos).mp
        (Gamma_add_div_Gamma_le_rpow hm_pos ⟨ha.le, by linarith⟩)
    have hle_b : Gamma ((m : ℝ) + 1 - 1 / q) ≤ (m : ℝ) ^ (1 - 1 / q) * Gamma (m : ℝ) := by
      rw [show (m : ℝ) + 1 - 1 / q = (m : ℝ) + (1 - 1 / q) by ring]
      exact (div_le_iff₀ hGm_pos).mp
        (Gamma_add_div_Gamma_le_rpow hm_pos ⟨hb.le, by linarith⟩)
    have hprod_G : Gamma ((m : ℝ) + 1 / q) * Gamma ((m : ℝ) + 1 - 1 / q) ≤
        (m.factorial : ℝ) ^ 2 / (m : ℝ) := by
      have hm_pow : (m : ℝ) ^ (1 / q) * (m : ℝ) ^ (1 - 1 / q) = (m : ℝ) := by
        rw [← rpow_add hm_pos, show 1 / q + (1 - 1 / q) = 1 by ring, rpow_one]
      have hm_fac : (m.factorial : ℝ) = (m : ℝ) * (k.factorial : ℝ) := by
        dsimp [m]; rw [Nat.factorial_succ, Nat.cast_mul]
      calc Gamma ((m : ℝ) + 1 / q) * Gamma ((m : ℝ) + 1 - 1 / q)
          ≤ ((m : ℝ) ^ (1 / q) * Gamma (m : ℝ)) * ((m : ℝ) ^ (1 - 1 / q) * Gamma (m : ℝ)) :=
            mul_le_mul hle_a hle_b (Gamma_pos_of_pos (by linarith)).le (by positivity)
        _ = Gamma (m : ℝ) ^ 2 * ((m : ℝ) ^ (1 / q) * (m : ℝ) ^ (1 - 1 / q)) := by ring
        _ = (k.factorial : ℝ) ^ 2 * (m : ℝ) := by rw [hG_m, hm_pow]
        _ = (m.factorial : ℝ) ^ 2 / (m : ℝ) := by rw [hm_fac]; field_simp [hm_pos.ne']
    have hsin_div : sin (π / q) / π ≤ 1 := by
      have h1 : 1 ≤ π / 2 := sin_pi_div_two ▸ Real.sin_le (by positivity)
      exact (div_le_one pi_pos).mpr ((sin_le_one _).trans (by linarith))
    have hfrac_le : (4 : ℝ) ^ m * Gamma ((m : ℝ) + 1 / q) * Gamma ((m : ℝ) + 1 - 1 / q) /
        ((2 * m).factorial : ℝ) ≤ 2 := by
      have h2fac_pos : (0 : ℝ) < ((2 * m).factorial : ℝ) :=
        Nat.cast_pos.mpr (2 * m).factorial_pos
      rw [div_le_iff₀ h2fac_pos]
      have h4 := pow_four_mul_sq_factorial_le (n := m) (by dsimp [m]; omega)
      have hmul := mul_le_mul_of_nonneg_left hprod_G (show (0 : ℝ) ≤ 4 ^ m by positivity)
      have hdiv_eq : (4 : ℝ) ^ m * ((m.factorial : ℝ) ^ 2 / (m : ℝ)) =
          (4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 / (m : ℝ) := by ring
      rw [hdiv_eq, le_div_iff₀ hm_pos] at hmul
      have hfin : (4 : ℝ) ^ m * (Gamma ((m : ℝ) + 1 / q) * Gamma ((m : ℝ) + 1 - 1 / q)) *
          (m : ℝ) ≤ 2 * ((2 * m).factorial : ℝ) * (m : ℝ) := by linarith
      exact le_of_mul_le_mul_right (by linarith) hm_pos
    nlinarith [div_pos hsin_pos pi_pos]

private lemma twoFOne_eq_one_add_tsum {q x : ℝ} (hq : 1 < q) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ₂F₁ (1 / q) (1 - 1 / q) (1 / 2) x =
      1 + ∑' k : ℕ, batirHypergeomCoeff q (k + 1) * x ^ (k + 1) := by
  have hsum : Summable fun n : ℕ ↦ batirHypergeomCoeff q n * x ^ n := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (batirHypergeomCoeff_eq_and_bounds hq n).2.1.le (pow_nonneg hx0 n))
      (fun n ↦ mul_le_mul_of_nonneg_right (batirHypergeomCoeff_eq_and_bounds hq n).2.2
        (pow_nonneg hx0 n))
      ((summable_geometric_of_lt_one hx0 hx1).mul_left 2)
  rw [ordinaryHypergeometric_eq_tsum]; dsimp only
  have hcongr : (∑' n : ℕ,
      (((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / q) *
        (ascPochhammer ℝ n).eval (1 - 1 / q) * ((ascPochhammer ℝ n).eval (1 / 2))⁻¹) • x ^ n)) =
      ∑' n : ℕ, batirHypergeomCoeff q n * x ^ n :=
    tsum_congr fun n ↦ by simp [batirHypergeomCoeff, smul_eq_mul]
  rw [hcongr, hsum.tsum_eq_zero_add]
  simp [batirHypergeomCoeff]

private lemma not_intervalIntegrable_twoFOne_div_self {q r : ℝ} (hq : 1 < q) (hr0 : 0 < r)
    (hr1 : r < 1) :
    ¬ IntervalIntegrable (fun x : ℝ ↦ ₂F₁ (1 / q) (1 - 1 / q) (1 / 2) x / x) volume 0 r := by
  intro hint
  have hint_Ioo : IntegrableOn
      (fun x : ℝ ↦ ₂F₁ (1 / q) (1 - 1 / q) (1 / 2) x / x) (Ioo 0 r) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hr0.le).mp hint
  have hinv_Ioo : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo 0 r) := by
    refine hint_Ioo.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hge1 : 1 ≤ ₂F₁ (1 / q) (1 - 1 / q) (1 / 2) x := by
      rw [twoFOne_eq_one_add_tsum hq hx.1.le (hx.2.trans hr1)]
      have hnn : 0 ≤ ∑' k : ℕ, batirHypergeomCoeff q (k + 1) * x ^ (k + 1) :=
        tsum_nonneg fun k ↦ mul_nonneg (batirHypergeomCoeff_eq_and_bounds hq (k + 1)).2.1.le
          (pow_nonneg hx.1.le _)
      linarith
    have hx_pos : 0 < x := hx.1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), ← one_div]
    exact div_le_div_of_nonneg_right hge1 hx_pos.le
  have hinv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hr0.le).mpr hinv_Ioo
  rw [intervalIntegrable_inv_iff] at hinv
  rcases hinv with h0r | hnotmem
  · linarith
  · exact hnotmem (left_mem_uIcc)

/-- Non-integrability of the unsubtracted Gauss hypergeometric quotient
`₂F₁ (1 / q) (1 - 1 / q) (1 / 2) x / x` on `[0, 1 / 2]` for `1 < q`. -/
theorem not_intervalIntegrable_twoFOne_div_self_half {q : ℝ} (hq : 1 < q) :
    ¬ IntervalIntegrable
        (fun x : ℝ ↦ ₂F₁ (1 / q) (1 - 1 / q) (1 / 2) x / x) volume 0 (1 / 2) :=
  not_intervalIntegrable_twoFOne_div_self hq (by norm_num) (by norm_num)

/-- Non-integrability of the unsubtracted Gauss hypergeometric quotient
`₂F₁ (1 / q) (1 - 1 / q) (1 / 2) x / x` on `[0, 3 / 4]` for `1 < q`. -/
theorem not_intervalIntegrable_twoFOne_div_self_three_fourths {q : ℝ} (hq : 1 < q) :
    ¬ IntervalIntegrable
        (fun x : ℝ ↦ ₂F₁ (1 / q) (1 - 1 / q) (1 / 2) x / x) volume 0 (3 / 4) :=
  not_intervalIntegrable_twoFOne_div_self hq (by norm_num) (by norm_num)

private lemma intervalIntegrable_and_integral_twoFOne_sub_one_div {q r : ℝ} (hq : 1 < q)
    (hr0 : 0 < r) (hr1 : r < 1) :
    IntervalIntegrable
        (fun x : ℝ ↦ (₂F₁ (1 / q) (1 - 1 / q) (1 / 2) x - 1) / x) volume 0 r ∧
      π / sin (π / q) *
          (∫ x in (0 : ℝ)..r, (₂F₁ (1 / q) (1 - 1 / q) (1 / 2) x - 1) / x) =
        ∑' k : ℕ,
          (4 * r) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
            (Gamma ((k + 1 : ℝ) + 1 / q) * Gamma ((k + 1 : ℝ) + 1 - 1 / q) /
              ((2 * (k + 1)).factorial : ℝ)) := by
  let μ := volume.restrict (Ioo (0 : ℝ) r)
  let F : ℕ → ℝ → ℝ := fun k x ↦ batirHypergeomCoeff q (k + 1) * x ^ k
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hr0.le).mp
      ((continuous_pow k).intervalIntegrable 0 r |>.const_mul _)
  have hF_eval : ∀ k : ℕ, ∫ x, F k x ∂μ =
      batirHypergeomCoeff q (k + 1) * (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := fun k ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr0.le]
    dsimp [F]
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
    push_cast; rfl
  have hF_norm_eval : ∀ k : ℕ, ∫ x, ‖F k x‖ ∂μ =
      batirHypergeomCoeff q (k + 1) * (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := fun k ↦ by
    rw [← hF_eval k]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    dsimp [F]
    exact abs_of_nonneg (mul_nonneg (batirHypergeomCoeff_eq_and_bounds hq (k + 1)).2.1.le
      (pow_nonneg hx.1.le k))
  have hF_norm_sum : Summable fun k : ℕ ↦ ∫ x, ‖F k x‖ ∂μ := by
    simp_rw [hF_norm_eval]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (batirHypergeomCoeff_eq_and_bounds hq (k + 1)).2.1.le (by positivity))
      (fun k ↦ ?_) ((summable_geometric_of_lt_one hr0.le hr1).mul_left (2 * r))
    calc batirHypergeomCoeff q (k + 1) * (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
        ≤ 2 * r ^ (k + 1) := mul_le_mul (batirHypergeomCoeff_eq_and_bounds hq (k + 1)).2.2
            (div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ k + 1)))
            (by positivity) zero_le_two
      _ = 2 * r * r ^ k := by rw [pow_succ']; ring
  have hpw_eq : ∀ x ∈ Ioo (0 : ℝ) r,
      (₂F₁ (1 / q) (1 - 1 / q) (1 / 2) x - 1) / x = ∑' k : ℕ, F k x := fun x hx ↦ by
    rw [twoFOne_eq_one_add_tsum hq hx.1.le (hx.2.trans hr1), add_sub_cancel_left]
    have hmul : (∑' k : ℕ, batirHypergeomCoeff q (k + 1) * x ^ (k + 1)) =
        x * ∑' k : ℕ, F k x := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ by dsimp [F]; rw [pow_succ]; ring
    rw [hmul, mul_div_cancel_left₀ _ hx.1.ne']
  have htsum_int_Ioo : IntegrableOn (fun x : ℝ ↦ ∑' k : ℕ, F k x) (Ioo 0 r) := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ ∑' k : ℕ, (2 : ℝ) * r ^ k) (Ioo 0 r) :=
      integrableOn_const (by simp)
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ∑' k : ℕ, F k x) μ :=
      aestronglyMeasurable_iff_aemeasurable.mpr
        (aemeasurable_of_tendsto_metrizable_ae atTop
          (fun N ↦ Measurable.aemeasurable
            (by fun_prop : Measurable fun x ↦ ∑ k ∈ Finset.range N, F k x))
          ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
            have hs : Summable fun k : ℕ ↦ F k x :=
              Summable.of_nonneg_of_le
                (fun k ↦ mul_nonneg (batirHypergeomCoeff_eq_and_bounds hq (k + 1)).2.1.le
                  (pow_nonneg hx.1.le k))
                (fun k ↦ mul_le_mul (batirHypergeomCoeff_eq_and_bounds hq (k + 1)).2.2
                  (pow_le_pow_left₀ hx.1.le hx.2.le k) (pow_nonneg hx.1.le k) zero_le_two)
                ((summable_geometric_of_lt_one hr0.le hr1).mul_left 2)
            exact hs.hasSum.tendsto_sum_nat))
    refine hconst.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hs_x : Summable fun k : ℕ ↦ F k x :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (batirHypergeomCoeff_eq_and_bounds hq (k + 1)).2.1.le
          (pow_nonneg hx.1.le k))
        (fun k ↦ mul_le_mul (batirHypergeomCoeff_eq_and_bounds hq (k + 1)).2.2
          (pow_le_pow_left₀ hx.1.le hx.2.le k) (pow_nonneg hx.1.le k) zero_le_two)
        ((summable_geometric_of_lt_one hr0.le hr1).mul_left 2)
    have hnn : 0 ≤ ∑' k : ℕ, F k x :=
      tsum_nonneg fun k ↦ mul_nonneg (batirHypergeomCoeff_eq_and_bounds hq (k + 1)).2.1.le
        (pow_nonneg hx.1.le k)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact Summable.tsum_le_tsum
      (fun k ↦ mul_le_mul (batirHypergeomCoeff_eq_and_bounds hq (k + 1)).2.2
        (pow_le_pow_left₀ hx.1.le hx.2.le k) (pow_nonneg hx.1.le k) zero_le_two)
      hs_x ((summable_geometric_of_lt_one hr0.le hr1).mul_left 2)
  have hint_sub : IntervalIntegrable
      (fun x : ℝ ↦ (₂F₁ (1 / q) (1 - 1 / q) (1 / 2) x - 1) / x) volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hr0.le).mpr
      (htsum_int_Ioo.congr_fun (fun x hx ↦ (hpw_eq x hx).symm) measurableSet_Ioo)
  refine ⟨hint_sub, ?_⟩
  rw [intervalIntegral.integral_of_le hr0.le, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hpw_eq,
    ← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [hF_eval k, (batirHypergeomCoeff_eq_and_bounds hq (k + 1)).1]
  have hsin_ne : sin (π / q) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos hq)).ne'
  have h4r : (4 * r) ^ (k + 1) = (4 : ℝ) ^ (k + 1) * r ^ (k + 1) := mul_pow 4 r (k + 1)
  rw [h4r, Nat.cast_add, Nat.cast_one]
  field_simp [hsin_ne, pi_pos.ne', show (k : ℝ) + 1 ≠ 0 by positivity,
    (Nat.cast_ne_zero.mpr (2 * (k + 1)).factorial_ne_zero :
      ((2 * (k + 1)).factorial : ℝ) ≠ 0)]

/-- Interval integrability of `(₂F₁ (1 / q) (1 - 1 / q) (1 / 2) x - 1) / x` on `[0, 1 / 2]` for
`1 < q`. -/
theorem intervalIntegrable_twoFOne_sub_one_div_self_half {q : ℝ} (hq : 1 < q) :
    IntervalIntegrable
      (fun x : ℝ ↦ (₂F₁ (1 / q) (1 - 1 / q) (1 / 2) x - 1) / x) volume 0 (1 / 2) :=
  (intervalIntegrable_and_integral_twoFOne_sub_one_div hq (by norm_num) (by norm_num)).1

/-- Interval integrability of `(₂F₁ (1 / q) (1 - 1 / q) (1 / 2) x - 1) / x` on `[0, 3 / 4]` for
`1 < q`. -/
theorem intervalIntegrable_twoFOne_sub_one_div_self_three_fourths {q : ℝ} (hq : 1 < q) :
    IntervalIntegrable
      (fun x : ℝ ↦ (₂F₁ (1 / q) (1 - 1 / q) (1 / 2) x - 1) / x) volume 0 (3 / 4) :=
  (intervalIntegrable_and_integral_twoFOne_sub_one_div hq (by norm_num) (by norm_num)).1

/-- Gauss hypergeometric integral representation on `[0, 1 / 2]` for the `2 ^ (k + 1)` Gamma
series when `1 < q`. -/
theorem tsum_two_pow_mul_Gamma_eq_integral_twoFOne {q : ℝ} (hq : 1 < q) :
    (∑' k : ℕ,
      (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
        (Gamma ((k + 1 : ℝ) + 1 / q) * Gamma ((k + 1 : ℝ) + 1 - 1 / q) /
          ((2 * (k + 1)).factorial : ℝ))) =
      π / sin (π / q) *
        ∫ x in (0 : ℝ)..(1 / 2), (₂F₁ (1 / q) (1 - 1 / q) (1 / 2) x - 1) / x := by
  have h := (intervalIntegrable_and_integral_twoFOne_sub_one_div (r := 1 / 2) hq
    (by norm_num) (by norm_num)).2
  rw [show (4 : ℝ) * (1 / 2) = 2 by norm_num] at h
  exact h.symm

/-- Gauss hypergeometric integral representation on `[0, 3 / 4]` for the `3 ^ (k + 1)` Gamma
series when `1 < q`. -/
theorem tsum_three_pow_mul_Gamma_eq_integral_twoFOne {q : ℝ} (hq : 1 < q) :
    (∑' k : ℕ,
      (3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
        (Gamma ((k + 1 : ℝ) + 1 / q) * Gamma ((k + 1 : ℝ) + 1 - 1 / q) /
          ((2 * (k + 1)).factorial : ℝ))) =
      π / sin (π / q) *
        ∫ x in (0 : ℝ)..(3 / 4), (₂F₁ (1 / q) (1 - 1 / q) (1 / 2) x - 1) / x := by
  have h := (intervalIntegrable_and_integral_twoFOne_sub_one_div (r := 3 / 4) hq
    (by norm_num) (by norm_num)).2
  rw [show (4 : ℝ) * (3 / 4) = 3 by norm_num] at h
  exact h.symm

/-! ### Remark 5.5: Radchenko--Zagier Herglotz function identity -/

/-- The Radchenko--Zagier Herglotz function
$F(q) = \sum_{n=1}^{\infty} \frac{\psi(q n) - \log(q n)}{n}$ on $\mathbb{R}$. -/
noncomputable def herglotzF (q : ℝ) : ℝ :=
  ∑' n : ℕ,
    (digamma (q * ((n + 1 : ℕ) : ℝ)) - log (q * ((n + 1 : ℕ) : ℝ))) / ((n + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `herglotzF`. -/
theorem herglotzF_def (q : ℝ) :
    herglotzF q =
      ∑' n : ℕ,
        (digamma (q * ((n + 1 : ℕ) : ℝ)) - log (q * ((n + 1 : ℕ) : ℝ))) /
          ((n + 1 : ℕ) : ℝ) := by
  rfl

private lemma binet_kernel_bounds {t : ℝ} (ht : 0 < t) :
    0 ≤ 1 / (1 - exp (-t)) - 1 / t ∧ 1 / (1 - exp (-t)) - 1 / t ≤ 1 := by
  have hden : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hle1 : 1 - exp (-t) ≤ t := by linarith [add_one_le_exp (-t)]
  have hle2 : t * exp (-t) ≤ 1 - exp (-t) := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp t) (exp_nonneg (-t))
    rw [← exp_add, add_neg_cancel, exp_zero, add_mul, one_mul] at h; linarith
  refine ⟨sub_nonneg.mpr (one_div_le_one_div_of_le hden hle1), ?_⟩
  rw [div_sub_div _ _ hden.ne' ht.ne', one_mul, mul_one, div_le_one (mul_pos hden ht)]
  nlinarith

private lemma integrableOn_and_integral_exp_neg_mul {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ exp (-y * t)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), exp (-y * t)) = 1 / y := by
  have heq : ∀ t : ℝ, exp (-(y * t)) = exp (-y * t) := fun t ↦ by ring_nf
  have hint : IntegrableOn (fun t : ℝ ↦ exp (-y * t)) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hy).congr_fun
      (fun t _ ↦ by simp [heq t]) measurableSet_Ioi
  have hval : (∫ t in Ioi (0 : ℝ), exp (-y * t)) = 1 / y := by
    have h0 := integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hy
    simp only [sub_self, rpow_zero, one_mul, rpow_one, Gamma_one, mul_one] at h0
    rwa [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (heq t).symm]
  exact ⟨hint, hval⟩

private lemma integrableOn_binet_kernel_mul_exp {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ (1 / (1 - exp (-t)) - 1 / t) * exp (-y * t)) (Ioi 0) := by
  refine (integrableOn_and_integral_exp_neg_mul hy).1.mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  obtain ⟨hk0, hk1⟩ := binet_kernel_bounds ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk0 (exp_nonneg _))]
  exact mul_le_of_le_one_left (exp_nonneg _) hk1

private lemma digamma_sub_log_eq_neg_integral {y : ℝ} (hy : 0 < y) :
    digamma y - log y =
      -∫ t in Ioi (0 : ℝ), (1 / (1 - exp (-t)) - 1 / t) * exp (-y * t) := by
  have hfrul_int : IntegrableOn (fun t : ℝ ↦ t⁻¹ • (exp (-(1 * t)) - exp (-(y * t)))) (Ioi 0) :=
    ((integrableOn_gauss_digamma_Ioi hy).add (integrableOn_binet_kernel_mul_exp hy)).congr_fun
      (fun t _ ↦ by dsimp [smul_eq_mul]; ring_nf) measurableSet_Ioi
  have hfrul := Frullani.integral_Ioi_eq (f := fun t : ℝ ↦ exp (-t))
    ((by fun_prop : Continuous fun t : ℝ ↦ exp (-t)).continuousOn.locallyIntegrableOn
      measurableSet_Ioi)
    zero_lt_one hy
    (((by fun_prop : Continuous fun t : ℝ ↦ exp (-t)).tendsto' 0 1 (by simp)).mono_left
      nhdsWithin_le_nhds)
    tendsto_exp_neg_atTop_nhds_zero hfrul_int
  rw [div_one, sub_zero, smul_eq_mul, mul_one] at hfrul
  rw [digamma_eq_integral_Ioi hy, ← hfrul,
    ← integral_sub (integrableOn_gauss_digamma_Ioi hy) hfrul_int,
    ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  dsimp [smul_eq_mul]; ring_nf

/-- Summability of the defining series of `herglotzF q` for every `0 < q`. -/
theorem summable_herglotzF_term {q : ℝ} (hq : 0 < q) :
    Summable fun n : ℕ ↦
      (digamma (q * ((n + 1 : ℕ) : ℝ)) - log (q * ((n + 1 : ℕ) : ℝ))) /
        ((n + 1 : ℕ) : ℝ) := by
  refine Summable.of_norm ?_
  have hshift : Summable fun n : ℕ ↦ (1 / q) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).mpr hasSum_zeta_two.summable).mul_left (1 / q)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hshift
  set y : ℝ := q * ((n + 1 : ℕ) : ℝ)
  have hy : 0 < y := by dsimp [y]; positivity
  rw [digamma_sub_log_eq_neg_integral hy, neg_div, norm_neg]
  have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), (1 / (1 - exp (-t)) - 1 / t) * exp (-y * t) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (binet_kernel_bounds ht).1 (exp_nonneg _)
  have hle : (∫ t in Ioi (0 : ℝ), (1 / (1 - exp (-t)) - 1 / t) * exp (-y * t)) ≤ 1 / y := by
    rw [← (integrableOn_and_integral_exp_neg_mul hy).2]
    exact setIntegral_mono_on (integrableOn_binet_kernel_mul_exp hy)
      (integrableOn_and_integral_exp_neg_mul hy).1 measurableSet_Ioi fun t ht ↦
        mul_le_of_le_one_left (exp_nonneg _) (binet_kernel_bounds ht).2
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn (by positivity))]
  calc (∫ t in Ioi (0 : ℝ), (1 / (1 - exp (-t)) - 1 / t) * exp (-y * t)) / ((n + 1 : ℕ) : ℝ)
      ≤ (1 / y) / ((n + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hle (by positivity)
    _ = (1 / q) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
        dsimp [y]; field_simp [hq.ne', (show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity)]

private lemma hasSum_exp_diff_eq_log_one_add {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    HasSum (fun n : ℕ ↦
      (exp (-r * ((n + 1 : ℕ) : ℝ) * t) - exp (-2 * r * ((n + 1 : ℕ) : ℝ) * t)) /
        ((n + 1 : ℕ) : ℝ))
      (log (1 + exp (-r * t))) := by
  set z : ℝ := exp (-r * t)
  have hz0 : 0 < z := exp_pos _
  have hz1 : z < 1 := exp_lt_one_iff.mpr (by nlinarith)
  have hs1 := Real.hasSum_pow_div_log_of_abs_lt_one (x := z) (by rwa [abs_of_pos hz0])
  have hs2 := Real.hasSum_pow_div_log_of_abs_lt_one (x := z ^ 2)
    (by rw [abs_of_pos (sq_pos_of_pos hz0)]; nlinarith)
  have hdiff := hs1.sub hs2
  have hlog : -log (1 - z) - -log (1 - z ^ 2) = log (1 + z) := by
    have h1z : 0 < 1 - z := sub_pos.mpr hz1
    have hfact : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    rw [sub_neg_eq_add, hfact, log_mul h1z.ne' (by positivity)]; ring
  rw [hlog] at hdiff
  refine hdiff.congr_fun fun n ↦ ?_
  have hp1 : z ^ (n + 1) = exp (-r * ((n + 1 : ℕ) : ℝ) * t) := by
    dsimp [z]; rw [← exp_nat_mul]; congr 1; ring
  have hp2 : (z ^ 2) ^ (n + 1) = exp (-2 * r * ((n + 1 : ℕ) : ℝ) * t) := by
    dsimp [z]; rw [← pow_mul, ← exp_nat_mul]; congr 1; push_cast; ring
  rw [hp1, hp2, Nat.cast_add, Nat.cast_one, sub_div]

private lemma herglotzF_two_mul_sub_eq_integral {r : ℝ} (hr : 0 < r) :
    herglotzF (2 * r) - herglotzF r =
      ∫ t in Ioi (0 : ℝ), (1 / (1 - exp (-t)) - 1 / t) * log (1 + exp (-r * t)) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun n t ↦
    (1 / (1 - exp (-t)) - 1 / t) *
      ((exp (-r * ((n + 1 : ℕ) : ℝ) * t) - exp (-2 * r * ((n + 1 : ℕ) : ℝ) * t)) /
        ((n + 1 : ℕ) : ℝ))
  have hF_nn : ∀ (n : ℕ) {t : ℝ}, 0 < t → 0 ≤ F n t := fun n {t} ht ↦ by
    dsimp [F]
    have hpos : 0 < r * ((n + 1 : ℕ) : ℝ) * t := by positivity
    have hexp_le : exp (-2 * r * ((n + 1 : ℕ) : ℝ) * t) ≤
        exp (-r * ((n + 1 : ℕ) : ℝ) * t) := exp_le_exp.mpr (by linarith)
    exact mul_nonneg (binet_kernel_bounds ht).1
      (div_nonneg (sub_nonneg.mpr hexp_le) (by positivity))
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦ by
    have h1 := integrableOn_binet_kernel_mul_exp (y := r * ((n + 1 : ℕ) : ℝ)) (by positivity)
    have h2 := integrableOn_binet_kernel_mul_exp (y := 2 * r * ((n + 1 : ℕ) : ℝ)) (by positivity)
    refine ((h1.sub h2).div_const ((n + 1 : ℕ) : ℝ)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp [F]; ring_nf
  have hF_eval : ∀ n : ℕ, ∫ t, F n t ∂μ =
      (digamma (2 * r * ((n + 1 : ℕ) : ℝ)) - log (2 * r * ((n + 1 : ℕ) : ℝ))) /
          ((n + 1 : ℕ) : ℝ) -
        (digamma (r * ((n + 1 : ℕ) : ℝ)) - log (r * ((n + 1 : ℕ) : ℝ))) /
          ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    have h1 := integrableOn_binet_kernel_mul_exp (y := r * ((n + 1 : ℕ) : ℝ)) (by positivity)
    have h2 := integrableOn_binet_kernel_mul_exp (y := 2 * r * ((n + 1 : ℕ) : ℝ)) (by positivity)
    rw [digamma_sub_log_eq_neg_integral (by positivity : 0 < 2 * r * ((n + 1 : ℕ) : ℝ)),
      digamma_sub_log_eq_neg_integral (by positivity : 0 < r * ((n + 1 : ℕ) : ℝ))]
    have hsub : ∫ t, F n t ∂μ =
        ((∫ t in Ioi (0 : ℝ),
            (1 / (1 - exp (-t)) - 1 / t) * exp (-(r * ((n + 1 : ℕ) : ℝ)) * t)) -
          ∫ t in Ioi (0 : ℝ),
            (1 / (1 - exp (-t)) - 1 / t) * exp (-(2 * r * ((n + 1 : ℕ) : ℝ)) * t)) /
          ((n + 1 : ℕ) : ℝ) := by
      rw [← integral_sub h1 h2, ← integral_div]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [F]; ring_nf
    rw [hsub]; ring
  have hF_norm_sum : Summable fun n : ℕ ↦ ∫ t, ‖F n t‖ ∂μ := by
    have hcongr : ∀ n : ℕ, ∫ t, ‖F n t‖ ∂μ = ∫ t, F n t ∂μ := fun n ↦
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ abs_of_nonneg (hF_nn n ht)
    simp_rw [hcongr, hF_eval]
    exact (summable_herglotzF_term (by positivity : 0 < 2 * r)).sub (summable_herglotzF_term hr)
  rw [herglotzF_def, herglotzF_def,
    ← (summable_herglotzF_term (by positivity : 0 < 2 * r)).tsum_sub (summable_herglotzF_term hr)]
  simp_rw [← hF_eval]
  rw [integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  dsimp [F]
  rw [tsum_mul_left, (hasSum_exp_diff_eq_log_one_add hr ht).tsum_eq]

private lemma integrableOn_and_integral_log_one_add_exp {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun u : ℝ ↦ log (1 + exp (-q * u))) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), log (1 + exp (-q * u))) = π ^ 2 / (12 * q) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hint : IntegrableOn (fun u : ℝ ↦ log (1 + exp (-q * u))) (Ioi 0) := by
    refine (integrableOn_and_integral_exp_neg_mul hq).1.mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    have hnn : 0 ≤ log (1 + exp (-q * u)) := log_nonneg (by linarith [exp_pos (-q * u)])
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact log_le_sub_one_of_pos (by positivity) |>.trans (by linarith)
  refine ⟨hint, ?_⟩
  let G : ℕ → ℝ → ℝ := fun n u ↦
    (exp (-q * ((n + 1 : ℕ) : ℝ) * u) - exp (-2 * q * ((n + 1 : ℕ) : ℝ) * u)) /
      ((n + 1 : ℕ) : ℝ)
  have hG_nn : ∀ (n : ℕ) {u : ℝ}, 0 < u → 0 ≤ G n u := fun n {u} hu ↦ by
    have hpos : 0 < q * ((n + 1 : ℕ) : ℝ) * u := by positivity
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by positivity)
  have hG_int : ∀ n : ℕ, Integrable (G n) μ := fun n ↦ by
    have h1 := (integrableOn_and_integral_exp_neg_mul (y := q * ((n + 1 : ℕ) : ℝ))
      (by positivity)).1
    have h2 := (integrableOn_and_integral_exp_neg_mul (y := 2 * q * ((n + 1 : ℕ) : ℝ))
      (by positivity)).1
    refine ((h1.sub h2).div_const ((n + 1 : ℕ) : ℝ)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    dsimp [G]; ring_nf
  have hG_eval : ∀ n : ℕ, ∫ u, G n u ∂μ = 1 / (2 * q) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := fun n ↦ by
    obtain ⟨h1i, h1v⟩ := integrableOn_and_integral_exp_neg_mul (y := q * ((n + 1 : ℕ) : ℝ))
      (by positivity)
    obtain ⟨h2i, h2v⟩ := integrableOn_and_integral_exp_neg_mul (y := 2 * q * ((n + 1 : ℕ) : ℝ))
      (by positivity)
    have hcongr : ∫ u, G n u ∂μ =
        ((∫ u in Ioi (0 : ℝ), exp (-(q * ((n + 1 : ℕ) : ℝ)) * u)) -
          ∫ u in Ioi (0 : ℝ), exp (-(2 * q * ((n + 1 : ℕ) : ℝ)) * u)) / ((n + 1 : ℕ) : ℝ) := by
      rw [← integral_sub h1i h2i, ← integral_div]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp [G]; ring_nf
    rw [hcongr, h1v, h2v]
    field_simp [hq.ne', (show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity)]
    ring
  have hzeta_shift : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 6) := by
    have hz := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using hz
  have hG_norm_sum : Summable fun n : ℕ ↦ ∫ u, ‖G n u‖ ∂μ := by
    have hcongr : ∀ n : ℕ, ∫ u, ‖G n u‖ ∂μ = ∫ u, G n u ∂μ := fun n ↦
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ abs_of_nonneg (hG_nn n hu)
    simp_rw [hcongr, hG_eval]
    exact hzeta_shift.summable.mul_left (1 / (2 * q))
  have hpw : ∀ u ∈ Ioi (0 : ℝ), log (1 + exp (-q * u)) = ∑' n : ℕ, G n u := fun u hu ↦
    (hasSum_exp_diff_eq_log_one_add hq hu).tsum_eq.symm
  rw [setIntegral_congr_fun measurableSet_Ioi hpw,
    ← integral_tsum_of_summable_integral_norm hG_int hG_norm_sum]
  simp_rw [hG_eval]
  rw [tsum_mul_left, hzeta_shift.tsum_eq]
  ring

/-- Interval integrability of `log (x ^ q + 1) / (x + 1)` on `[0, 1]` for `0 ≤ q`. -/
theorem intervalIntegrable_log_rpow_add_one_div_add_one {q : ℝ} (hq : 0 ≤ q) :
    IntervalIntegrable (fun x : ℝ ↦ log (x ^ q + 1) / (x + 1)) volume 0 1 :=
  (continuousOn_log_rpow_add_one_div hq zero_le_one).intervalIntegrable.congr fun x _ ↦ by
    rw [rpow_one]

/-- Radchenko--Zagier evaluation of `∫ x in 0..1, log (x ^ q + 1) / (x + 1)` in terms of
`herglotzF` and `π ^ 2 / (12 * q)` for `0 < q`. -/
theorem integral_unit_log_rpow_add_one_div_add_one_eq_herglotzF {q : ℝ} (hq : 0 < q) :
    (∫ x in (0 : ℝ)..1, log (x ^ q + 1) / (x + 1)) =
      herglotzF (2 * q) - 2 * herglotzF q + herglotzF (q / 2) + π ^ 2 / (12 * q) := by
  have h1 := herglotzF_two_mul_sub_eq_integral hq
  have h2 := herglotzF_two_mul_sub_eq_integral (by positivity : 0 < q / 2)
  rw [show 2 * (q / 2) = q by ring] at h2
  -- Rescale `t = 2 * u` in `h2`.
  have hscale : (∫ t in Ioi (0 : ℝ),
      (1 / (1 - exp (-t)) - 1 / t) * log (1 + exp (-(q / 2) * t))) =
      ∫ u in Ioi (0 : ℝ),
        2 * (1 / (1 - exp (-(2 * u))) - 1 / (2 * u)) * log (1 + exp (-q * u)) := by
    have hcomp := integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ (1 / (1 - exp (-t)) - 1 / t) * log (1 + exp (-(q / 2) * t))) 0 zero_lt_two
    rw [mul_zero, smul_eq_mul] at hcomp
    have hmul := congrArg ((2 : ℝ) * ·) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul, ← integral_const_mul] at hmul
    rw [← hmul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [show -(q / 2) * (2 * u) = -q * u by ring]
    ring
  rw [hscale] at h2
  obtain ⟨hlog_int, hlog_val⟩ := integrableOn_and_integral_log_one_add_exp hq
  have hint_a : IntegrableOn
      (fun u : ℝ ↦ (1 / (1 - exp (-u)) - 1 / u) * log (1 + exp (-q * u))) (Ioi 0) := by
    refine hlog_int.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    obtain ⟨hk0, hk1⟩ := binet_kernel_bounds hu
    have hln : 0 ≤ log (1 + exp (-q * u)) := log_nonneg (by linarith [exp_pos (-q * u)])
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk0 hln)]
    exact mul_le_of_le_one_left hln hk1
  have hint_b : IntegrableOn
      (fun u : ℝ ↦ 2 * (1 / (1 - exp (-(2 * u))) - 1 / (2 * u)) * log (1 + exp (-q * u)))
      (Ioi 0) := by
    refine (hlog_int.const_mul 2).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    obtain ⟨hk0, hk1⟩ := binet_kernel_bounds (mul_pos zero_lt_two hu)
    have hln : 0 ≤ log (1 + exp (-q * u)) := log_nonneg (by linarith [exp_pos (-q * u)])
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hk0) hln)]
    nlinarith
  have hcomb : herglotzF (2 * q) - 2 * herglotzF q + herglotzF (q / 2) =
      ∫ u in Ioi (0 : ℝ), (exp (-u) / (1 + exp (-u)) - 1) * log (1 + exp (-q * u)) := by
    have hlin : herglotzF (2 * q) - 2 * herglotzF q + herglotzF (q / 2) =
        (herglotzF (2 * q) - herglotzF q) - (herglotzF q - herglotzF (q / 2)) := by ring
    rw [hlin, h1, h2, ← integral_sub hint_a hint_b]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    set z : ℝ := exp (-u)
    have hz_pos : 0 < z := exp_pos (-u)
    have h1z : 1 - z ≠ 0 := (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))).ne'
    have h1z2 : 1 - z ^ 2 ≠ 0 := by
      rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
      exact mul_ne_zero h1z (by positivity)
    have hexp2 : exp (-(2 * u)) = z ^ 2 := by
      dsimp [z]; rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp2]
    have halg : (1 / (1 - z) - 1 / u) - 2 * (1 / (1 - z ^ 2) - 1 / (2 * u)) =
        z / (1 + z) - 1 := by
      have h1 : (1 / (1 - z) - 1 / u) - 2 * (1 / (1 - z ^ 2) - 1 / (2 * u)) =
          1 / (1 - z) - 2 / (1 - z ^ 2) := by field_simp [hu.ne', h1z, h1z2]; ring
      rw [h1, show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
      field_simp [h1z, show 1 + z ≠ 0 by positivity]
      ring
    linear_combination log (1 + exp (-q * u)) * halg
  have hint_prod : IntegrableOn
      (fun u : ℝ ↦ exp (-u) / (1 + exp (-u)) * log (1 + exp (-q * u))) (Ioi 0) := by
    refine hlog_int.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    have hln : 0 ≤ log (1 + exp (-q * u)) := log_nonneg (by linarith [exp_pos (-q * u)])
    have hfr0 : 0 ≤ exp (-u) / (1 + exp (-u)) := by positivity
    have hfr1 : exp (-u) / (1 + exp (-u)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hfr0 hln)]
    exact mul_le_of_le_one_left hln hfr1
  have hsplit : (∫ u in Ioi (0 : ℝ),
      (exp (-u) / (1 + exp (-u)) - 1) * log (1 + exp (-q * u))) =
      (∫ u in Ioi (0 : ℝ), exp (-u) / (1 + exp (-u)) * log (1 + exp (-q * u))) -
        π ^ 2 / (12 * q) := by
    rw [← hlog_val, ← integral_sub hint_prod hlog_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
  -- Change variables `x = exp (-u)` on `Ioi 0 → Ioo 0 1`.
  have himage : (fun u : ℝ ↦ exp (-u)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    refine ⟨?_, fun ⟨hx0, hx1⟩ ↦ ⟨-log x, neg_pos.mpr (log_neg hx0 hx1), by simp [exp_log hx0]⟩⟩
    rintro ⟨u, hu, rfl⟩
    exact ⟨exp_pos (-u), exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ exp (-u)) (-exp (-u)) (Ioi 0) u := fun u _ ↦
    ((hasDerivAt_neg u).exp.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ exp (-u)) (Ioi 0) :=
    (exp_injective.comp neg_injective).injOn
  have hchg : (∫ x in (0 : ℝ)..1, log (x ^ q + 1) / (x + 1)) =
      ∫ u in Ioi (0 : ℝ), exp (-u) / (1 + exp (-u)) * log (1 + exp (-q * u)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← himage,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hrpow : (exp (-u)) ^ q = exp (-q * u) := by rw [← exp_mul]; congr 1; ring
    rw [smul_eq_mul, abs_neg, abs_of_pos (exp_pos (-u)), hrpow,
      add_comm (exp (-q * u)) 1, add_comm (exp (-u)) 1]
    ring
  rw [hchg, hcomb, hsplit]
  ring

/-- Radchenko--Zagier evaluation of `∫ x in 0..1, log (x ^ q + 1) / (x + 1)` in terms of
`herglotzF` and `1 / (2 * q) * (riemannZeta 2).re` for `0 < q`. -/
theorem integral_unit_log_rpow_add_one_div_add_one_eq_herglotzF_zeta {q : ℝ} (hq : 0 < q) :
    (∫ x in (0 : ℝ)..1, log (x ^ q + 1) / (x + 1)) =
      herglotzF (2 * q) - 2 * herglotzF q + herglotzF (q / 2) +
        1 / (2 * q) * (riemannZeta 2).re := by
  have hzeta : (riemannZeta 2).re = π ^ 2 / 6 := by
    rw [riemannZeta_two]
    norm_cast
  rw [integral_unit_log_rpow_add_one_div_add_one_eq_herglotzF hq, hzeta]
  ring

end Papers.arxiv_2302_06640
