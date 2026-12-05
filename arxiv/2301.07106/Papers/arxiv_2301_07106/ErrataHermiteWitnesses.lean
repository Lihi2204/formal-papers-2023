module

/- Source paper attribution (adapted work): Tristram de Piro, "Non Oscillatory Functions and A
Fourier Inversion Theorem for Some Functions of Very Moderate Decrease", arXiv:2301.07106
(https://arxiv.org/abs/2301.07106), Copyright © 2023 Tristram de Piro, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5);
this Lean 4 formalization is an AI-generated adaptation without endorsement by the author. -/

public import Papers.arxiv_2301_07106.Defs
public import Papers.arxiv_2301_07106.HermiteQuintic
public import Papers.arxiv_2301_07106.HermiteSeptic

import Papers.arxiv_2301_07106.Sequences
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Errata Witnesses: Approximating Sequences and Hermite Transition Obstructions

This module provides compiling counterexamples on genuine canonical carriers satisfying every
standing assumption for the approximating-sequence and Hermite transition discrepancies in
`main.tex` (`arXiv:2301.07106`).

## Main declarations

* `erratum_approx_literal_empty`: `(1 + x²)⁻¹ ∈ C³(ℝ)` has bounded derivatives up to order `3`
  (and is of very moderate decrease), yet admits no literal approximating sequence under
  `IsApproxSeqLiteral` (`\label{approx}` item `(iv)`).
* `erratum_polynomial2_obstructed`: for any `m > 0` and `(a₀, a₁, a₂) = (1, 0, 0)`, every
  `h : Polynomial ℝ` matching `(1, 0, 0)` at `m` and `(0, 0, 0)` at `m + 1 / m` satisfies
  `2 m² ≤ ∫_m^{m + 1 / m} |h'''|` and changes sign on `[m, m + 1 / m]`,
  jointly instantiated on `hermiteQuinticPoly m 1 0 0` for `m ≥ 1`.
* `erratum_differentialequation_obstructed`, `erratum_differentialequation_septic_witness`: for any
  `m > 0`, every `h ∈ C³(ℝ)` matching `(1, 0, 0)` at `m` and `(0, 0, 0)` at `m + 1 / m` satisfies
  `2 m² ≤ ∫_m^{m + 1 / m} |h'''|` and fails to be sign-definite on `[m, m + 1 / m]`, jointly
  witnessed on `hermiteSeptic m 1 0 0 1` (with `a₃ = 1` and third derivative `0` at
  `m + 1 / m`).
* `erratum_approx1_counterexample`: the constant function `f = 1` satisfies all literal
  hypotheses of `\label{approx1}` (`C³(ℝ)` with bounded derivatives up to order `3`), yet no
  approximating sequence `seq` of `f` satisfies `‖bochnerFourier (seq m) k‖ ≤ C * m / |k|³` for
  large `m` and `|k| > 1`.

## Source correspondence

* `main.tex` (`arXiv:2301.07106`):
  * `\label{approx}` (iv), lines 221--222: `erratum_approx_literal_empty`.
  * `\label{polynomial2}`, lines 265--279: `erratum_polynomial2_obstructed`,
    `erratum_polynomial2_quintic_witness`.
  * `\label{differentialequation}`, lines 374--388: `erratum_differentialequation_obstructed`,
    `erratum_differentialequation_septic_witness`.
  * `\label{approx1}`, lines 645--649: `erratum_approx1_counterexample`.
-/

public section
noncomputable section

open MeasureTheory Filter Polynomial
open scoped Topology

namespace Papers.arxiv_2301_07106

/-! ### Counterexample for `\label{approx}` item `(iv)` -/

/-- The smooth rational function `x ↦ (1 + x²)⁻¹` is `C³`, of very moderate decrease, and has
bounded derivatives up to order `3`, yet admits no literal approximating sequence satisfying
`IsApproxSeqLiteral` (`\label{approx}` item `(iv)`). -/
theorem erratum_approx_literal_empty :
    let f : ℝ → ℝ := fun x ↦ (1 + x ^ 2)⁻¹
    ContDiff ℝ 3 f ∧ IsVeryModerateDecrease f ∧
      (∃ B₀ : ℝ, ∀ x : ℝ, |f x| ≤ B₀) ∧
      (∃ B₁ : ℝ, ∀ x : ℝ, |iteratedDeriv 1 f x| ≤ B₁) ∧
      (∃ B₂ : ℝ, ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ B₂) ∧
      (∃ B₃ : ℝ, ∀ x : ℝ, |iteratedDeriv 3 f x| ≤ B₃) ∧
      ¬ ∃ seq : ℕ → ℝ → ℝ, IsApproxSeqLiteral f seq := by
  let f : ℝ → ℝ := fun x ↦ (1 + x ^ 2)⁻¹
  let f₁ : ℝ → ℝ := fun x ↦ -2 * x / (1 + x ^ 2) ^ 2
  let f₂ : ℝ → ℝ := fun x ↦ (6 * x ^ 2 - 2) / (1 + x ^ 2) ^ 3
  let f₃ : ℝ → ℝ := fun x ↦ (24 * x - 24 * x ^ 3) / (1 + x ^ 2) ^ 4
  have hden : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x ↦ by positivity
  have hden_ne : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x ↦ (hden x).ne'
  have h1_le : ∀ x : ℝ, 1 ≤ 1 + x ^ 2 := fun x ↦ by linarith [sq_nonneg x]
  have hcd_top : ContDiff ℝ ⊤ f :=
    (contDiff_const.add (contDiff_id.pow 2)).inv hden_ne
  have hcd3 : ContDiff ℝ 3 f := hcd_top.of_le (by norm_num)
  have hd1 : ∀ x : ℝ, HasDerivAt f (f₁ x) x := by
    intro x
    have hbase : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)
      convert h using 1
      ring
    convert hbase.inv (hden_ne x) using 1
    dsimp [f₁]; ring
  have hd2 : ∀ x : ℝ, HasDerivAt f₁ (f₂ x) x := by
    intro x
    have hnum : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
    have hden_d : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ 2) (4 * x * (1 + x ^ 2)) x := by
      have hbase : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)
        convert h using 1
        ring
      convert hbase.pow 2 using 1
      ring
    have hq := hnum.div hden_d (pow_ne_zero 2 (hden_ne x))
    convert hq using 1
    dsimp [f₂]
    field_simp [hden_ne x]
    ring
  have hd3 : ∀ x : ℝ, HasDerivAt f₂ (f₃ x) x := by
    intro x
    have hnum : HasDerivAt (fun t : ℝ ↦ 6 * t ^ 2 - 2) (12 * x) x := by
      have h := ((hasDerivAt_pow 2 x).const_mul (6 : ℝ)).sub (hasDerivAt_const x (2 : ℝ))
      convert h using 1
      ring
    have hden_d : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ 3) (6 * x * (1 + x ^ 2) ^ 2) x := by
      have hbase : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)
        convert h using 1
        ring
      convert hbase.pow 3 using 1
      ring
    have hq := hnum.div hden_d (pow_ne_zero 3 (hden_ne x))
    convert hq using 1
    dsimp [f₃]
    field_simp [hden_ne x]
    ring
  have hid1 : iteratedDeriv 1 f = f₁ := by
    ext x; rw [iteratedDeriv_one]; exact (hd1 x).deriv
  have hid2 : iteratedDeriv 2 f = f₂ := by
    ext x; rw [iteratedDeriv_succ, hid1]; exact (hd2 x).deriv
  have hid3 : iteratedDeriv 3 f = f₃ := by
    ext x; rw [iteratedDeriv_succ, hid2]; exact (hd3 x).deriv
  have hvmd : IsVeryModerateDecrease f := by
    refine ⟨hcd3.continuous, 1, zero_lt_one, fun x hx ↦ ?_⟩
    have hx_pos : 0 < |x| := zero_lt_one.trans hx
    have hle : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x]
    rw [abs_of_pos (inv_pos.mpr (hden x))]
    calc (1 + x ^ 2)⁻¹ = 1 / (1 + x ^ 2) := (one_div _).symm
      _ ≤ 1 / |x| := div_le_div_of_nonneg_left zero_le_one hx_pos hle
  have hb0 : ∃ B₀ : ℝ, ∀ x : ℝ, |f x| ≤ B₀ :=
    ⟨1, fun x ↦ by
      rw [abs_of_pos (inv_pos.mpr (hden x))]
      exact inv_le_one_of_one_le₀ (h1_le x)⟩
  have h_abs_le : ∀ x : ℝ, |x| ≤ 1 + x ^ 2 := fun x ↦ by nlinarith [sq_abs x]
  have h_sq_le : ∀ x : ℝ, x ^ 2 ≤ 1 + x ^ 2 := fun x ↦ by linarith
  have hb1 : ∃ B₁ : ℝ, ∀ x : ℝ, |iteratedDeriv 1 f x| ≤ B₁ := by
    refine ⟨2, fun x ↦ ?_⟩
    rw [hid1]
    dsimp [f₁]
    rw [abs_div, abs_pow, abs_of_pos (hden x), abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
    have hden_sq : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by nlinarith [h1_le x]
    calc 2 * |x| / (1 + x ^ 2) ^ 2 ≤ 2 * (1 + x ^ 2) / (1 + x ^ 2) :=
          div_le_div₀ (by positivity) (by gcongr; exact h_abs_le x) (hden x) hden_sq
      _ = 2 := by field_simp [hden_ne x]
  have hb2 : ∃ B₂ : ℝ, ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ B₂ := by
    refine ⟨8, fun x ↦ ?_⟩
    rw [hid2]
    dsimp [f₂]
    rw [abs_div, abs_pow, abs_of_pos (hden x)]
    have hnum : |6 * x ^ 2 - 2| ≤ 8 * (1 + x ^ 2) := by
      calc |6 * x ^ 2 - 2| ≤ |6 * x ^ 2| + |2| := abs_sub _ _
        _ = 6 * x ^ 2 + 2 := by
          rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg x),
            abs_of_nonneg (by norm_num)]
        _ ≤ 6 * (1 + x ^ 2) + 2 * (1 + x ^ 2) := by nlinarith [h1_le x]
        _ = 8 * (1 + x ^ 2) := by ring
    have hden_cb : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 3 := by
      have h1 := h1_le x
      nlinarith [sq_nonneg (1 + x ^ 2)]
    calc |6 * x ^ 2 - 2| / (1 + x ^ 2) ^ 3 ≤ 8 * (1 + x ^ 2) / (1 + x ^ 2) :=
          div_le_div₀ (by positivity) hnum (hden x) hden_cb
      _ = 8 := by field_simp [hden_ne x]
  have hb3 : ∃ B₃ : ℝ, ∀ x : ℝ, |iteratedDeriv 3 f x| ≤ B₃ := by
    refine ⟨48, fun x ↦ ?_⟩
    rw [hid3]
    dsimp [f₃]
    rw [abs_div, abs_pow, abs_of_pos (hden x)]
    have hcube : |x| ^ 3 ≤ (1 + x ^ 2) ^ 2 := by
      have ha := h_abs_le x
      have hs := h_sq_le x
      calc |x| ^ 3 = |x| * x ^ 2 := by rw [pow_succ', sq_abs]
        _ ≤ (1 + x ^ 2) * (1 + x ^ 2) := mul_le_mul ha hs (sq_nonneg x) (by positivity)
        _ = (1 + x ^ 2) ^ 2 := (sq _).symm
    have hnum : |24 * x - 24 * x ^ 3| ≤ 48 * (1 + x ^ 2) ^ 2 := by
      calc |24 * x - 24 * x ^ 3| ≤ |24 * x| + |24 * x ^ 3| := abs_sub _ _
        _ = 24 * |x| + 24 * |x| ^ 3 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_pow]
        _ ≤ 24 * (1 + x ^ 2) ^ 2 + 24 * (1 + x ^ 2) ^ 2 := by
          have ha1 : |x| ≤ (1 + x ^ 2) ^ 2 := (h_abs_le x).trans (by nlinarith [h1_le x])
          linarith
        _ = 48 * (1 + x ^ 2) ^ 2 := by ring
    have hden4 : (1 + x ^ 2) ^ 2 ≤ (1 + x ^ 2) ^ 4 := by
      have h1 : 1 ≤ (1 + x ^ 2) ^ 2 := by nlinarith [h1_le x]
      nlinarith [sq_nonneg (1 + x ^ 2)]
    calc |24 * x - 24 * x ^ 3| / (1 + x ^ 2) ^ 4 ≤ 48 * (1 + x ^ 2) ^ 2 / (1 + x ^ 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum (pow_pos (hden x) 2) hden4
      _ = 48 := by field_simp [hden_ne x]
  refine ⟨hcd3, hvmd, hb0, hb1, hb2, hb3, ?_⟩
  rintro ⟨seq, hcont, hagree, _, ⟨D, _, _, _, hstrip⟩⟩
  let m : ℕ := Nat.ceil (2 * D) + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hDm : D / (m : ℝ) < 1 / 2 := by
    have hm_gt : 2 * D < (m : ℝ) := by
      have hc : 2 * D ≤ (Nat.ceil (2 * D) : ℝ) := Nat.le_ceil _
      have hm_eq : (m : ℝ) = (Nat.ceil (2 * D) : ℝ) + 1 := by exact_mod_cast rfl
      linarith
    rw [div_lt_div_iff₀ hm_pos zero_lt_two]
    linarith
  have hupper := (hstrip m hm).1
  have hint_seq : IntervalIntegrable (fun x : ℝ ↦ |seq m x|) volume
      (-(m : ℝ) - 1 / (m : ℝ)) (m : ℝ) :=
    (hcont m hm).continuous.abs.intervalIntegrable _ _
  have hlo : -(m : ℝ) - 1 / (m : ℝ) ≤ (0 : ℝ) := by
    have : 0 ≤ 1 / (m : ℝ) := by positivity
    linarith
  have hhi : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmono_int : ∫ x in (0 : ℝ)..1, |seq m x| ≤
      ∫ x in (-(m : ℝ) - 1 / (m : ℝ))..(m : ℝ), |seq m x| :=
    intervalIntegral.integral_mono_interval hlo zero_le_one hhi
      (.of_forall fun _ ↦ abs_nonneg _) hint_seq
  have hcongr_01 : ∫ x in (0 : ℝ)..1, |seq m x| = ∫ x in (0 : ℝ)..1, (1 + x ^ 2)⁻¹ := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hx_Icc : x ∈ Set.Icc (-(m : ℝ)) (m : ℝ) :=
      ⟨by linarith [hx.1], hx.2.trans hhi⟩
    rw [hagree m hm x hx_Icc, abs_of_pos (inv_pos.mpr (hden x))]
  have hlow_01 : (1 / 2 : ℝ) ≤ ∫ x in (0 : ℝ)..1, (1 + x ^ 2)⁻¹ := by
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume 0 1 :=
      intervalIntegrable_const
    have hint_f : IntervalIntegrable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) volume 0 1 :=
      hcd3.continuous.intervalIntegrable 0 1
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ (1 + x ^ 2)⁻¹ := by
      intro x hx
      rw [one_div]
      exact inv_anti₀ (hden x) (by nlinarith [hx.1, hx.2])
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_c hint_f hpt
    simpa using hmono
  linarith [hlow_01, hcongr_01, hmono_int, hupper, hDm]

/-! ### Counterexamples for `\label{polynomial2}` and `\label{differentialequation}` -/

private lemma polynomial_contDiff (p : Polynomial ℝ) :
    ContDiff ℝ 3 (fun x : ℝ ↦ p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add] using hp.add hq
  | monomial n a =>
    have hmul : ContDiff ℝ 3 (fun x : ℝ ↦ a * x ^ n) :=
      (contDiff_const (c := a)).mul (contDiff_id.pow n)
    simpa only [eval_monomial] using hmul

private lemma hermite_match_l1_obstruction {m : ℝ} (hm : 0 < m) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 3 h) (hm0 : h m = 1) (hm1 : deriv h m = 0)
    (hm2 : iteratedDeriv 2 h m = 0) (hr0 : h (m + 1 / m) = 0)
    (hr1 : deriv h (m + 1 / m) = 0) (hr2 : iteratedDeriv 2 h (m + 1 / m) = 0) :
    2 * m ^ 2 ≤ ∫ x in m..(m + 1 / m), |iteratedDeriv 3 h x| ∧
      ¬ (∀ x ∈ Set.Icc m (m + 1 / m), 0 ≤ iteratedDeriv 3 h x) ∧
      ¬ (∀ x ∈ Set.Icc m (m + 1 / m), iteratedDeriv 3 h x ≤ 0) := by
  let b : ℝ := m + 1 / m
  have hle : m ≤ b := by dsimp [b]; linarith [show 0 ≤ 1 / m by positivity]
  let u : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (b - x) ^ 2
  let u₁ : ℝ → ℝ := fun x ↦ -(b - x)
  have hsub_d : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ b - t) (-1) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ b - t) (0 - 1) x :=
      (hasDerivAt_const x b).sub (hasDerivAt_id x)
    convert h1 using 1
    ring
  have hu : ∀ x ∈ Set.uIcc m b, HasDerivAt u (u₁ x) x := fun x _ ↦ by
    convert ((hsub_d x).pow 2).const_mul (1 / 2 : ℝ) using 1
    dsimp [u₁]; ring
  have hu₁ : ∀ x ∈ Set.uIcc m b, HasDerivAt u₁ 1 x := fun x _ ↦ by
    convert (hsub_d x).neg using 1
    ring
  have hd_h : ∀ x ∈ Set.uIcc m b, HasDerivAt h (deriv h x) x := fun x _ ↦
    (hh.differentiable (by norm_num) x).hasDerivAt
  have hd_h1 : ∀ x ∈ Set.uIcc m b, HasDerivAt (deriv h) (iteratedDeriv 2 h x) x := fun x _ ↦ by
    have h1 := (hh.differentiable_iteratedDeriv 1 (by norm_num) x).hasDerivAt
    rw [← iteratedDeriv_succ] at h1
    simpa [iteratedDeriv_one] using h1
  have hd_h2 : ∀ x ∈ Set.uIcc m b, HasDerivAt (iteratedDeriv 2 h) (iteratedDeriv 3 h x) x :=
    fun x _ ↦ by
      have h2 := (hh.differentiable_iteratedDeriv 2 (by norm_num) x).hasDerivAt
      rwa [← iteratedDeriv_succ] at h2
  have hc1 : Continuous (deriv h) := hh.continuous_deriv (by norm_num)
  have hc2 : Continuous (iteratedDeriv 2 h) := hh.continuous_iteratedDeriv 2 (by norm_num)
  have hc3 : Continuous (iteratedDeriv 3 h) := hh.continuous_iteratedDeriv 3 (by norm_num)
  have hc_u : Continuous u := by fun_prop
  have hc_u₁ : Continuous u₁ := by fun_prop
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hd_h2
    (hc_u₁.intervalIntegrable m b) (hc3.intervalIntegrable m b)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu₁ hd_h1
    intervalIntegrable_const (hc2.intervalIntegrable m b)
  have hftc0 : ∫ x in m..b, deriv h x = h b - h m :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd_h (hc1.intervalIntegrable m b)
  have h_eq : ∫ x in m..b, u x * iteratedDeriv 3 h x = -1 := by
    have h1 : ∫ x in m..b, u₁ x * iteratedDeriv 2 h x = 1 := by
      have hsub1 : ∫ x in m..b, (1 : ℝ) * deriv h x = ∫ x in m..b, deriv h x := by
        simp
      rw [hibp2, hm1, hr1, mul_zero, mul_zero, sub_zero, hsub1, hftc0, hr0, hm0]
      ring
    rw [hibp1, hm2, hr2, mul_zero, mul_zero, sub_zero, h1]
    ring
  have hu_bd : ∀ x ∈ Set.Icc m b, 0 ≤ u x ∧ u x ≤ 1 / (2 * m ^ 2) := by
    intro x hx
    have h0 : 0 ≤ b - x := by linarith [hx.2]
    have h1 : b - x ≤ 1 / m := by dsimp [b]; linarith [hx.1]
    refine ⟨by dsimp [u]; positivity, ?_⟩
    calc u x = (1 / 2 : ℝ) * (b - x) ^ 2 := rfl
      _ ≤ (1 / 2 : ℝ) * (1 / m) ^ 2 := by gcongr
      _ = 1 / (2 * m ^ 2) := by ring
  have hL1 : 2 * m ^ 2 ≤ ∫ x in m..b, |iteratedDeriv 3 h x| := by
    have hint_lhs : IntervalIntegrable (fun x : ℝ ↦ u x * iteratedDeriv 3 h x) volume m b :=
      (hc_u.mul hc3).intervalIntegrable m b
    have hint_rhs : IntervalIntegrable (fun x : ℝ ↦ (1 / (2 * m ^ 2)) * |iteratedDeriv 3 h x|)
        volume m b :=
      (hc3.abs.const_mul _).intervalIntegrable m b
    have hnorm : |∫ x in m..b, u x * iteratedDeriv 3 h x| ≤
        ∫ x in m..b, (1 / (2 * m ^ 2)) * |iteratedDeriv 3 h x| := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun x : ℝ ↦ u x * iteratedDeriv 3 h x) hle
      refine h1.trans (intervalIntegral.integral_mono_on hle hint_lhs.norm hint_rhs fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu_bd x hx).1]
      exact mul_le_mul_of_nonneg_right (hu_bd x hx).2 (abs_nonneg _)
    rw [h_eq, abs_neg, abs_one, intervalIntegral.integral_const_mul] at hnorm
    have hm2_pos : 0 < 2 * m ^ 2 := by positivity
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hm2_pos] at hnorm
    linarith
  refine ⟨hL1, ?_, ?_⟩
  · intro hnonneg
    have h0 : 0 ≤ ∫ x in m..b, u x * iteratedDeriv 3 h x :=
      intervalIntegral.integral_nonneg hle fun x hx ↦
        mul_nonneg (hu_bd x hx).1 (hnonneg x hx)
    linarith [h_eq]
  · intro hnonpos
    have hftc2 : ∫ x in m..b, iteratedDeriv 3 h x = iteratedDeriv 2 h b - iteratedDeriv 2 h m :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd_h2 (hc3.intervalIntegrable m b)
    have hzero2 : ∫ x in m..b, (-iteratedDeriv 3 h x) = 0 := by
      rw [intervalIntegral.integral_neg, hftc2, hr2, hm2, sub_self, neg_zero]
    have hle_neg : ∫ x in m..b, u x * (-iteratedDeriv 3 h x) ≤
        ∫ x in m..b, (1 / (2 * m ^ 2)) * (-iteratedDeriv 3 h x) := by
      refine intervalIntegral.integral_mono_on hle
        ((hc_u.mul hc3.neg).intervalIntegrable m b)
        ((hc3.neg.const_mul _).intervalIntegrable m b) fun x hx ↦ ?_
      have hneg_nn : 0 ≤ -iteratedDeriv 3 h x := neg_nonneg.mpr (hnonpos x hx)
      exact mul_le_mul_of_nonneg_right (hu_bd x hx).2 hneg_nn
    have hlhs : ∫ x in m..b, u x * (-iteratedDeriv 3 h x) = 1 := by
      have heq : (fun x : ℝ ↦ u x * (-iteratedDeriv 3 h x)) =
          fun x : ℝ ↦ -(u x * iteratedDeriv 3 h x) := by ext x; ring
      rw [heq, intervalIntegral.integral_neg, h_eq, neg_neg]
    rw [intervalIntegral.integral_const_mul, hzero2, mul_zero, hlhs] at hle_neg
    linarith

/-- Counterexample for `\label{polynomial2}` (`main.tex`, lines
265--279): for any `m > 0` and `(a₀, a₁, a₂) = (1, 0, 0)`, every polynomial `h : Polynomial ℝ`
matching `(1, 0, 0)` at `m` and `(0, 0, 0)` at `m + 1 / m` satisfies
`2 m² ≤ ∫_m^{m + 1 / m} |h'''|` (so the integral cannot equal `|a₂| = 0`), and `h'''` cannot stay
nonnegative or nonpositive on `[m, m + 1 / m]`. -/
theorem erratum_polynomial2_obstructed {m : ℝ} (hm : 0 < m) (h : Polynomial ℝ)
    (hm0 : h.eval m = 1) (hm1 : (derivative h).eval m = 0)
    (hm2 : (derivative (derivative h)).eval m = 0)
    (hr0 : h.eval (m + 1 / m) = 0) (hr1 : (derivative h).eval (m + 1 / m) = 0)
    (hr2 : (derivative (derivative h)).eval (m + 1 / m) = 0) :
    2 * m ^ 2 ≤ ∫ x in m..(m + 1 / m), |(derivative (derivative (derivative h))).eval x| ∧
      (∫ x in m..(m + 1 / m), |(derivative (derivative (derivative h))).eval x| ≠ |(0 : ℝ)|) ∧
      ¬ (∀ x ∈ Set.Icc m (m + 1 / m), 0 ≤ (derivative (derivative (derivative h))).eval x) ∧
      ¬ (∀ x ∈ Set.Icc m (m + 1 / m), (derivative (derivative (derivative h))).eval x ≤ 0) := by
  let g : ℝ → ℝ := fun x ↦ h.eval x
  have hg_cd : ContDiff ℝ 3 g := polynomial_contDiff h
  have hd1 : deriv g = fun x ↦ (derivative h).eval x := funext fun x ↦ (h.hasDerivAt x).deriv
  have hd2 : iteratedDeriv 2 g = fun x ↦ (derivative (derivative h)).eval x := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact ((derivative h).hasDerivAt x).deriv
  have hd3 : iteratedDeriv 3 g = fun x ↦ (derivative (derivative (derivative h))).eval x := by
    ext x
    rw [iteratedDeriv_succ, hd2]
    exact ((derivative (derivative h)).hasDerivAt x).deriv
  have hobs := hermite_match_l1_obstruction hm hg_cd hm0
    (by rw [hd1]; exact hm1) (by rw [hd2]; exact hm2)
    hr0 (by rw [hd1]; exact hr1) (by rw [hd2]; exact hr2)
  rw [hd3] at hobs
  have hm2_pos : 0 < 2 * m ^ 2 := by positivity
  refine ⟨hobs.1, ?_, hobs.2.1, hobs.2.2⟩
  rw [abs_zero]
  linarith [hobs.1]

/-- Joint satisfiability witness for `erratum_polynomial2_obstructed`: for any `m ≥ 1`,
`hermiteQuinticPoly m 1 0 0` matches `(1, 0, 0)` at `m` and `(0, 0, 0)` at `m + 1 / m` and hence
exhibits the obstruction `2 m² ≤ ∫_m^{m + 1 / m} |h'''|` and sign change of `h'''`. -/
theorem erratum_polynomial2_quintic_witness {m : ℝ} (hm : 1 ≤ m) :
    let h := hermiteQuinticPoly m 1 0 0
    h.eval m = 1 ∧ (derivative h).eval m = 0 ∧ (derivative (derivative h)).eval m = 0 ∧
      h.eval (m + 1 / m) = 0 ∧ (derivative h).eval (m + 1 / m) = 0 ∧
      (derivative (derivative h)).eval (m + 1 / m) = 0 ∧
      2 * m ^ 2 ≤ ∫ x in m..(m + 1 / m), |(derivative (derivative (derivative h))).eval x| ∧
      (∫ x in m..(m + 1 / m), |(derivative (derivative (derivative h))).eval x| ≠ |(0 : ℝ)|) ∧
      ¬ (∀ x ∈ Set.Icc m (m + 1 / m), 0 ≤ (derivative (derivative (derivative h))).eval x) ∧
      ¬ (∀ x ∈ Set.Icc m (m + 1 / m), (derivative (derivative (derivative h))).eval x ≤ 0) := by
  obtain ⟨_, hm0, hm1, hm2, hr0, hr1, hr2, _, _⟩ := polynomial2 hm 1 0 0
  have hobs := erratum_polynomial2_obstructed (by linarith) (hermiteQuinticPoly m 1 0 0)
    hm0 hm1 hm2 hr0 hr1 hr2
  exact ⟨hm0, hm1, hm2, hr0, hr1, hr2, hobs⟩

/-- Counterexample for `\label{differentialequation}` (`main.tex`,
lines 374--388): for any `m > 0`, every `h ∈ C³(ℝ)` matching `(1, 0, 0)` at `m` and `(0, 0, 0)` at
`m + 1 / m` satisfies `2 m² ≤ ∫_m^{m + 1 / m} |h'''|` (so the integral cannot equal `|a₂| = 0`),
and `h'''` fails to stay nonnegative or nonpositive on `[m, m + 1 / m]`. -/
theorem erratum_differentialequation_obstructed {m : ℝ} (hm : 0 < m) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 3 h) (hm0 : h m = 1) (hm1 : deriv h m = 0)
    (hm2 : iteratedDeriv 2 h m = 0) (hr0 : h (m + 1 / m) = 0) (hr1 : deriv h (m + 1 / m) = 0)
    (hr2 : iteratedDeriv 2 h (m + 1 / m) = 0) :
    2 * m ^ 2 ≤ ∫ x in m..(m + 1 / m), |iteratedDeriv 3 h x| ∧
      (∫ x in m..(m + 1 / m), |iteratedDeriv 3 h x| ≠ |(0 : ℝ)|) ∧
      ¬ (∀ x ∈ Set.Icc m (m + 1 / m), 0 ≤ iteratedDeriv 3 h x) ∧
      ¬ (∀ x ∈ Set.Icc m (m + 1 / m), iteratedDeriv 3 h x ≤ 0) := by
  have hobs := hermite_match_l1_obstruction hm hh hm0 hm1 hm2 hr0 hr1 hr2
  have hm2_pos : 0 < 2 * m ^ 2 := by positivity
  refine ⟨hobs.1, ?_, hobs.2.1, hobs.2.2⟩
  rw [abs_zero]
  linarith [hobs.1]

/-- Joint satisfiability witness for `\label{differentialequation}`
(`(a₀, a₁, a₂, a₃) = (1, 0, 0, 1)`): for any `m ≥ 1`, `hermiteSeptic m 1 0 0 1` belongs to `C³(ℝ)`,
matches `(1, 0, 0, 1)` at `m` and `(0, 0, 0, 0)` at `m + 1 / m`, and exhibits the obstruction
`2 m² ≤ ∫_m^{m + 1 / m} |h'''| > 0` and sign change of `h'''` on `[m, m + 1 / m]`. -/
theorem erratum_differentialequation_septic_witness {m : ℝ} (hm : 1 ≤ m) :
    let h := hermiteSeptic m 1 0 0 1
    ContDiff ℝ 3 h ∧
      h m = 1 ∧ iteratedDeriv 1 h m = 0 ∧ iteratedDeriv 2 h m = 0 ∧ iteratedDeriv 3 h m = 1 ∧
      h (m + 1 / m) = 0 ∧ iteratedDeriv 1 h (m + 1 / m) = 0 ∧
      iteratedDeriv 2 h (m + 1 / m) = 0 ∧ iteratedDeriv 3 h (m + 1 / m) = 0 ∧
      2 * m ^ 2 ≤ ∫ x in m..(m + 1 / m), |iteratedDeriv 3 h x| ∧
      (∫ x in m..(m + 1 / m), |iteratedDeriv 3 h x| ≠ |(0 : ℝ)|) ∧
      ¬ (∀ x ∈ Set.Icc m (m + 1 / m), 0 ≤ iteratedDeriv 3 h x) ∧
      ¬ (∀ x ∈ Set.Icc m (m + 1 / m), iteratedDeriv 3 h x ≤ 0) := by
  obtain ⟨hcd, hm0, hm1, hm2, hm3, _, hr0, hr1, hr2, hr3, _, _⟩ :=
    differentialequation hm 1 0 0 1
  have hm1' : deriv (hermiteSeptic m 1 0 0 1) m = 0 := by
    rwa [← iteratedDeriv_one]
  have hr1' : deriv (hermiteSeptic m 1 0 0 1) (m + 1 / m) = 0 := by
    rwa [← iteratedDeriv_one]
  have hobs := erratum_differentialequation_obstructed (by linarith) hcd hm0 hm1' hm2 hr0 hr1' hr2
  exact ⟨hcd, hm0, hm1, hm2, hm3, hr0, hr1, hr2, hr3, hobs⟩

/-! ### Counterexample for `\label{approx1}` -/

/-- Counterexample for `\label{approx1}` (`main.tex`, lines
645--649): the constant function `f = 1` satisfies every hypothesis of Definition `\label{approx}`
(`C³(ℝ)` with bounded derivatives up to order `3`), yet no approximating sequence `seq` of `f`
satisfies `‖bochnerFourier (seq m) k‖ ≤ C * m / |k|³` for large `m` and `|k| > 1`. -/
theorem erratum_approx1_counterexample :
    let f : ℝ → ℝ := fun _ ↦ 1
    ContDiff ℝ 3 f ∧
      (∃ B₀ : ℝ, ∀ x : ℝ, |f x| ≤ B₀) ∧
      (∃ B₁ : ℝ, ∀ x : ℝ, |iteratedDeriv 1 f x| ≤ B₁) ∧
      (∃ B₂ : ℝ, ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ B₂) ∧
      (∃ B₃ : ℝ, ∀ x : ℝ, |iteratedDeriv 3 f x| ≤ B₃) ∧
      ∀ seq : ℕ → ℝ → ℝ, IsApproxSeq f seq →
        ¬ ∃ C > 0, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ k : ℝ, 1 < |k| →
          ‖MeasureTheory.bochnerFourier (fun x ↦ (seq m x : ℂ)) k‖ ≤ C * (m : ℝ) / |k| ^ 3 := by
  let f : ℝ → ℝ := fun _ ↦ 1
  refine ⟨contDiff_const, ⟨1, fun _ ↦ by simp⟩,
    ⟨0, fun x ↦ by simp⟩,
    ⟨0, fun x ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]; simp⟩,
    ⟨0, fun x ↦ by rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]; simp⟩, ?_⟩
  intro seq hseq ⟨C, hC, M₀, hbound⟩
  obtain ⟨K, _, happrox_bd⟩ := bochnerFourier_sub_symmTruncFourier_norm_le hseq
  let c₀ : ℝ := (2 * Real.pi) ^ (-(1 / 2 : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  let n : ℕ := max (max M₀ 1) (Nat.ceil ((10 * K + C) / c₀) + 1)
  have hn1 : 1 ≤ n := (le_max_right M₀ 1).trans (le_max_left _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt : (10 * K + C) / c₀ < (n : ℝ) := by
    have h1 : (Nat.ceil ((10 * K + C) / c₀) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast le_max_right _ _
    have h2 : (10 * K + C) / c₀ ≤ (Nat.ceil ((10 * K + C) / c₀) : ℝ) := Nat.le_ceil _
    linarith
  let m : ℕ := n ^ 4
  have hm1 : 1 ≤ m := one_le_pow₀ hn1
  have hm_ge : M₀ ≤ m := by
    have hM : M₀ ≤ n := (le_max_left M₀ 1).trans (le_max_left _ _)
    calc M₀ ≤ n := hM
      _ ≤ n * n ^ 3 := Nat.le_mul_of_pos_right n (pow_pos (by omega) 3)
      _ = n ^ 4 := by ring
  let k : ℝ := (2 * Real.pi * (n : ℝ) ^ 7 + Real.pi / 2) / (n : ℝ) ^ 4
  have hk_pos : 0 < k := by positivity
  have hk_ne : k ≠ 0 := hk_pos.ne'
  have hpi_gt_two : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hk_low : 2 * (n : ℝ) ^ 3 ≤ k := by
    have hnum : 2 * (n : ℝ) ^ 7 ≤ 2 * Real.pi * (n : ℝ) ^ 7 + Real.pi / 2 := by
      have h1 : 2 * (n : ℝ) ^ 7 ≤ 2 * Real.pi * (n : ℝ) ^ 7 := by nlinarith [pow_pos hn_pos 7]
      linarith [Real.pi_pos]
    calc 2 * (n : ℝ) ^ 3 = (2 * (n : ℝ) ^ 7) / (n : ℝ) ^ 4 := by
          field_simp [hn_pos.ne']
      _ ≤ k := div_le_div_of_nonneg_right hnum (by positivity)
  have hk_gt_one : 1 < |k| := by
    rw [abs_of_pos hk_pos]
    have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn1)
    linarith
  have hk_high : k ≤ 10 * (n : ℝ) ^ 3 := by
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hn7_ge : (1 : ℝ) ≤ (n : ℝ) ^ 7 := one_le_pow₀ (by exact_mod_cast hn1)
    have hnum : 2 * Real.pi * (n : ℝ) ^ 7 + Real.pi / 2 ≤ 10 * (n : ℝ) ^ 7 := by
      nlinarith
    calc k = (2 * Real.pi * (n : ℝ) ^ 7 + Real.pi / 2) / (n : ℝ) ^ 4 := rfl
      _ ≤ (10 * (n : ℝ) ^ 7) / (n : ℝ) ^ 4 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 10 * (n : ℝ) ^ 3 := by field_simp [hn_pos.ne']
  have hsymm_val : ‖symmTruncFourier (fun x : ℝ ↦ (f x : ℂ)) (m : ℝ) k‖ = 2 * c₀ / k := by
    rw [symmTruncFourier_def]
    let F : ℝ → ℂ := fun y ↦ (Complex.I / (k : ℂ)) * Complex.exp (-(y * k : ℂ) * Complex.I)
    have hderiv : ∀ y ∈ Set.uIcc (-(m : ℝ)) (m : ℝ),
        HasDerivAt F (Complex.exp (-(y * k : ℂ) * Complex.I) * (f y : ℂ)) y := by
      intro y _
      have h1 : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) * (k : ℂ)) * Complex.I)
          (-(1 : ℂ) * (k : ℂ) * Complex.I) y := by
        have hid := Complex.ofRealCLM.hasDerivAt (x := y)
        simpa [Complex.ofRealCLM_apply] using ((hid.mul_const (k : ℂ)).neg).mul_const Complex.I
      have h2 := h1.cexp.const_mul (Complex.I / (k : ℂ))
      convert h2 using 1
      have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_ne
      simp only [f, Complex.ofReal_one, mul_one]
      calc Complex.exp (-(y * k : ℂ) * Complex.I)
            = Complex.exp (-(y * k : ℂ) * Complex.I) * (-(Complex.I * Complex.I)) := by simp
        _ = (Complex.I / (k : ℂ)) * (Complex.exp (-(y * k : ℂ) * Complex.I) *
            (-(1 : ℂ) * (k : ℂ) * Complex.I)) := by field_simp [hkc]
    have hcont : Continuous (fun y : ℝ ↦ Complex.exp (-(y * k : ℂ) * Complex.I) * (f y : ℂ)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hmk : (m : ℝ) * k = 2 * Real.pi * (n : ℝ) ^ 7 + Real.pi / 2 := by
      dsimp [m, k]
      push_cast
      field_simp [hn_pos.ne']
    have hmkc : ((m : ℂ) * (k : ℂ)) =
        2 * (Real.pi : ℂ) * (n : ℂ) ^ 7 + (Real.pi : ℂ) / 2 := by
      have hmk' : (m : ℝ) * k = 2 * Real.pi * (n : ℝ) ^ 7 + Real.pi / 2 := hmk
      exact_mod_cast hmk'
    have hexp_pos : Complex.exp (-((m : ℂ) * (k : ℂ)) * Complex.I) = -Complex.I := by
      have harg : -((m : ℂ) * (k : ℂ)) * Complex.I =
          -(Real.pi / 2 * Complex.I) - ((n ^ 7 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hmkc]; push_cast; ring
      rw [harg, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    have hexp_neg : Complex.exp (-((-(m : ℂ)) * (k : ℂ)) * Complex.I) = Complex.I := by
      have harg : -((-(m : ℂ)) * (k : ℂ)) * Complex.I =
          (Real.pi / 2 * Complex.I) + ((n ^ 7 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        linear_combination hmkc * Complex.I
      rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one,
        Complex.exp_pi_div_two_mul_I]
    have hdiff : F (m : ℝ) - F (-(m : ℝ)) = (2 : ℂ) / (k : ℂ) := by
      dsimp [F]
      push_cast
      rw [hexp_pos, hexp_neg]
      have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_ne
      field_simp [hkc]
      simp [Complex.I_sq]
      norm_num
    have hpi_c0 : (0 : ℝ) ≤ (2 * Real.pi) ^ (-(1 / 2 : ℝ)) := by positivity
    rw [hdiff, norm_smul, Real.norm_of_nonneg hpi_c0, norm_div, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk_pos]
    change c₀ * (2 / k) = 2 * c₀ / k
    ring
  have hdiff_bd := happrox_bd m hm1 k
  have hlow_boch : 2 * c₀ / k - K / (m : ℝ) ≤
      ‖MeasureTheory.bochnerFourier (fun x ↦ (seq m x : ℂ)) k‖ := by
    have htri := norm_sub_norm_le
      (symmTruncFourier (fun x : ℝ ↦ (f x : ℂ)) (m : ℝ) k)
      (MeasureTheory.bochnerFourier (fun x ↦ (seq m x : ℂ)) k)
    rw [hsymm_val, norm_sub_rev] at htri
    linarith
  have hup_boch := hbound m hm_ge k hk_gt_one
  rw [abs_of_pos hk_pos] at hup_boch
  have hcomb : 2 * c₀ / k ≤ K / (m : ℝ) + C * (m : ℝ) / k ^ 3 := by linarith
  have hmul : 2 * c₀ ≤ K * k / (m : ℝ) + C * (m : ℝ) / k ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hcomb hk_pos.le
    calc 2 * c₀ = (2 * c₀ / k) * k := by field_simp [hk_ne]
      _ ≤ (K / (m : ℝ) + C * (m : ℝ) / k ^ 3) * k := h1
      _ = K * k / (m : ℝ) + C * (m : ℝ) / k ^ 2 := by
        have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        field_simp [hk_ne, hm_ne]
  have hterm1 : K * k / (m : ℝ) ≤ 10 * K / (n : ℝ) := by
    have hm_eq : (m : ℝ) = (n : ℝ) ^ 4 := by exact_mod_cast rfl
    rw [hm_eq]
    calc K * k / (n : ℝ) ^ 4 ≤ K * (10 * (n : ℝ) ^ 3) / (n : ℝ) ^ 4 := by gcongr
      _ = 10 * K / (n : ℝ) := by field_simp [hn_pos.ne']
  have hterm2 : C * (m : ℝ) / k ^ 2 ≤ C / (n : ℝ) := by
    have hm_eq : (m : ℝ) = (n : ℝ) ^ 4 := by exact_mod_cast rfl
    have hk2 : 4 * (n : ℝ) ^ 6 ≤ k ^ 2 := by
      have : 2 * (n : ℝ) ^ 3 ≤ k := hk_low
      nlinarith [pow_pos hn_pos 3]
    have h1 : C * (m : ℝ) / k ^ 2 ≤ C * (n : ℝ) ^ 4 / (4 * (n : ℝ) ^ 6) := by
      rw [hm_eq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hk2
    have h2 : C * (n : ℝ) ^ 4 / (4 * (n : ℝ) ^ 6) ≤ C / (n : ℝ) := by
      have h4n : (n : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith
      calc C * (n : ℝ) ^ 4 / (4 * (n : ℝ) ^ 6) = C / (4 * (n : ℝ) ^ 2) := by
            field_simp [hn_pos.ne']
        _ ≤ C / (n : ℝ) := div_le_div_of_nonneg_left hC.le hn_pos h4n
    exact h1.trans h2
  have hfinal : 2 * c₀ ≤ (10 * K + C) / (n : ℝ) := by
    calc 2 * c₀ ≤ K * k / (m : ℝ) + C * (m : ℝ) / k ^ 2 := hmul
      _ ≤ 10 * K / (n : ℝ) + C / (n : ℝ) := add_le_add hterm1 hterm2
      _ = (10 * K + C) / (n : ℝ) := by ring
  have hcontr : (10 * K + C) / (n : ℝ) < c₀ := by
    rw [div_lt_iff₀ hn_pos]
    have hlt := (div_lt_iff₀ hc₀_pos).mp hn_gt
    linarith
  linarith

end Papers.arxiv_2301_07106
