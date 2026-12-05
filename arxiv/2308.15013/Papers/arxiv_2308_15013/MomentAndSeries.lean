module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   on degenerate harmonic and degenerate higher-order harmonic numbers", arXiv:2308.15013,
   https://arxiv.org/abs/2308.15013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2308_15013.Defs
public import Papers.arxiv_2308_15013.Section1

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Polylogarithm Moments and Theorems 1–3

Formalizes Section 2 equations (17)–(30) and Theorems 1–3 of Kim and Kim (`arXiv:2308.15013`,
`main.tex:139-245`), all proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- `polylogMoment_eq_tsum`: series representation of $I_\lambda(r, p)$ (`eq. (17)`).
- `polylogMoment_recurrence`, `polylogMoment_eq_zeta_sum_add`: recurrence (`eq. (18)`) and
  unrolled zeta expansion (`eq. (19)`).
- `integral_pow_mul_one_sub_rpow`, `polylogMoment_one_eq_factorial_sum`, `polylogMoment_one`:
  base evaluation of $I_\lambda(r, 1)$ (`eqs. (20)-(22)`).
- `theorem_1`: closed-form formula for $I_\lambda(r, p)$ (`eq. (23)`, Theorem 1).
- `theorem_2_general`, `theorem_2_factorial`, `theorem_2_two`: higher-order degenerate harmonic
  series identities (`eqs. (25)-(27)`, Theorem 2).
- `series_moment_identity`, `theorem_3`: degenerate coefficient series identities
  (`eqs. (28)-(30)`, Theorem 3).
- `theorem_1_3_zeta_diverges_at_neg_two`: convergence erratum counterexample showing convergence
  of the LHS of Theorems 1 and 3 at $\lambda = -2, p = 3, r = 1$ while the RHS $\zeta_{-2}(2)$
  series diverges.

## Source correspondence

- `main.tex:144-161`: `polylogMoment_eq_tsum`,
  `polylogMoment_recurrence`, `polylogMoment_eq_zeta_sum_add`.
- `main.tex:162-190` (`\label{20}`--`\label{23}`, Theorem 1): `polylogMoment_one`, `theorem_1`.
- `main.tex:195-222` (`\label{25}`--`\label{27}`, Theorem 2): `theorem_2_general`,
  `theorem_2_factorial`, `theorem_2_two`.
- `main.tex:223-245` (`\label{28}`--`\label{30}`, Theorem 3): `series_moment_identity`,
  `theorem_3`.
-/

public section

namespace Papers.arxiv_2308_15013

open Finset Filter MeasureTheory
open scoped Topology

/-! ### Shared measure-theory and series helpers -/

private lemma ae_mem_Ioo_of_uIoc :
    ∀ᵐ x : ℝ ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 → x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with x hx hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩

private lemma ae_restrict_mem_Ioo :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.uIoc (0 : ℝ) 1), x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  exact ae_mem_Ioo_of_uIoc

private lemma intervalIntegrable_tsum_of_summable_integral_norm {f : ℕ → ℝ → ℝ}
    (hf_int : ∀ k : ℕ, IntervalIntegrable (f k) volume 0 1)
    (hf_sum : Summable fun k : ℕ => ∫ x in (0 : ℝ)..1, ‖f k x‖) :
    IntervalIntegrable (fun x : ℝ => ∑' k : ℕ, f k x) volume 0 1 := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h01]
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hint : ∀ k : ℕ, Integrable (f k) μ := fun k =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).mp (hf_int k)
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ∑' k : ℕ, f k x) μ :=
    AEStronglyMeasurable.tsum fun k => (hint k).1
  have hen : (∑' k : ℕ, ∫⁻ x, ‖f k x‖ₑ ∂μ) ≠ ⊤ := by
    have hnn : ∀ k : ℕ, 0 ≤ ∫ x in (0 : ℝ)..1, ‖f k x‖ := fun k =>
      intervalIntegral.integral_nonneg h01 fun x _ => norm_nonneg (f k x)
    have heq : ∀ k : ℕ, ∫⁻ x, ‖f k x‖ₑ ∂μ = ENNReal.ofReal (∫ x in (0 : ℝ)..1, ‖f k x‖) := by
      intro k
      rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hint k),
        ← intervalIntegral.integral_of_le h01]
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hf_sum]
    exact ENNReal.ofReal_ne_top
  have hfin : HasFiniteIntegral (fun x : ℝ => ∑' k : ℕ, f k x) μ := by
    dsimp [HasFiniteIntegral]
    calc ∫⁻ x, ‖∑' k : ℕ, f k x‖ₑ ∂μ
        ≤ ∫⁻ x, ∑' k : ℕ, ‖f k x‖ₑ ∂μ := lintegral_mono fun x => eNorm_tsum_le_tsum_eNorm
      _ = ∑' k : ℕ, ∫⁻ x, ‖f k x‖ₑ ∂μ := lintegral_tsum fun k => (hint k).1.eNorm
      _ < ⊤ := lt_top_iff_ne_top.mpr hen
  exact ⟨hmeas, hfin⟩

private lemma summable_inv_nat_add_one_rpow {s : ℝ} (hs : 1 < s) :
    Summable fun n : ℕ => ((n + 1 : ℝ) ^ s)⁻¹ := by
  have h := Real.summable_nat_rpow_inv.mpr hs
  refine (h.comp_injective Nat.succ_injective).congr fun n => ?_
  simp [Nat.succ_eq_add_one]

private lemma intervalIntegrable_one_sub_rpow {b : ℝ} (hb : -1 < b) :
    IntervalIntegrable (fun x : ℝ => (1 - x) ^ b) volume 0 1 := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hb).comp_sub_left 1
  norm_num at h
  exact h.symm

/-! ### Series expansion and recurrence for `polylogMoment` (`eqs. (17)-(19)`) -/

/-- Convergence of the `polylogMoment` series for `-1 < lam`, `lam ≠ 0`, `1 ≤ p`. -/
theorem summable_degenCoeff_div_pow_mul_add {lam : ℝ} (hlam : lam ≠ 0) (hlam1 : -1 < lam)
    (r p : ℕ) (hp : 1 ≤ p) :
    Summable fun n : ℕ => degenCoeff lam n / ((n + 1 : ℝ) ^ p * (n + 1 + r : ℝ)) := by
  refine Summable.of_norm ?_
  obtain ⟨C, hC, hbd⟩ := degenCoeff_abs_le hlam
  have hbase : Summable fun n : ℕ => C * ((n + 1 : ℝ) ^ (lam + (p : ℝ) + 1))⁻¹ :=
    (summable_inv_nat_add_one_rpow (by linarith [show (1 : ℝ) ≤ p by exact_mod_cast hp])).mul_left
      C
  refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  have hpos : 0 < (n + 1 : ℝ) ^ p * (n + 1 + r : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  have hden : (n + 1 : ℝ) ^ (p + 1) ≤ (n + 1 : ℝ) ^ p * (n + 1 + r : ℝ) := by
    rw [pow_succ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hdiv : |degenCoeff lam n| / ((n + 1 : ℝ) ^ p * (n + 1 + r : ℝ)) ≤
      |degenCoeff lam n| / (n + 1 : ℝ) ^ (p + 1) :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
  have hexp : (n + 1 : ℝ) ^ (-lam) / (n + 1 : ℝ) ^ (p + 1) =
      ((n + 1 : ℝ) ^ (lam + (p : ℝ) + 1))⁻¹ := by
    rw [← Real.rpow_natCast (n + 1 : ℝ) (p + 1), ← Real.rpow_sub (by positivity),
      ← Real.rpow_neg (by positivity)]
    push_cast
    ring_nf
  calc |degenCoeff lam n| / ((n + 1 : ℝ) ^ p * (n + 1 + r : ℝ))
      ≤ |degenCoeff lam n| / (n + 1 : ℝ) ^ (p + 1) := hdiv
    _ ≤ (C * (n + 1 : ℝ) ^ (-lam)) / (n + 1 : ℝ) ^ (p + 1) :=
        div_le_div_of_nonneg_right (hbd n) (by positivity)
    _ = C * ((n + 1 : ℝ) ^ (-lam) / (n + 1 : ℝ) ^ (p + 1)) := by ring
    _ = C * ((n + 1 : ℝ) ^ (lam + (p : ℝ) + 1))⁻¹ := by rw [hexp]

private lemma intervalIntegrable_pow_mul_degenPolylog {lam : ℝ} (hlam : lam ≠ 0)
    (hlam1 : -1 < lam) (r p : ℕ) (hp : 1 ≤ p) :
    IntervalIntegrable (fun x : ℝ => x ^ r * degenPolylog (p : ℤ) lam x) volume 0 1 := by
  let f : ℕ → ℝ → ℝ := fun n x => degenCoeff lam n / (n + 1 : ℝ) ^ p * x ^ (n + 1 + r)
  have hf_int : ∀ n : ℕ, IntervalIntegrable (f n) volume 0 1 := fun n =>
    (continuous_const.mul (continuous_pow (n + 1 + r))).intervalIntegrable 0 1
  have hf_norm : ∀ n : ℕ, ∫ x in (0 : ℝ)..1, ‖f n x‖ =
      |degenCoeff lam n| / ((n + 1 : ℝ) ^ p * (n + 1 + ((r + 1 : ℕ) : ℝ))) := by
    intro n
    have hcongr : Set.EqOn (fun x : ℝ => ‖f n x‖)
        (fun x : ℝ => |degenCoeff lam n| / (n + 1 : ℝ) ^ p * x ^ (n + 1 + r))
        (Set.Icc (0 : ℝ) 1) := by
      intro x hx
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : 0 < (n + 1 : ℝ) ^ p),
        abs_pow, abs_of_nonneg hx.1]
    rw [intervalIntegral.integral_congr (by rw [Set.uIcc_of_le zero_le_one]; exact hcongr)]
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (by omega : n + 1 + r + 1 ≠ 0), sub_zero]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hnr : (n + 1 + ((r + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    push_cast
    field_simp [hn1, hnr]
    ring
  have hf_sum : Summable fun n : ℕ => ∫ x in (0 : ℝ)..1, ‖f n x‖ := by
    simp_rw [hf_norm]
    have h := (summable_degenCoeff_div_pow_mul_add hlam hlam1 (r + 1) p hp).norm
    refine h.congr fun n => ?_
    have hden_pos : 0 < (n + 1 : ℝ) ^ p * (n + 1 + ((r + 1 : ℕ) : ℝ)) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  have htsum_int := intervalIntegrable_tsum_of_summable_integral_norm hf_int hf_sum
  refine htsum_int.congr_ae ?_
  filter_upwards [ae_restrict_mem_Ioo] with x hx
  have hxt : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  rw [degenPolylog_def, ← (summable_degenPolylog_of_abs_lt_one hlam (p : ℤ) hxt).tsum_mul_left]
  refine tsum_congr fun n => ?_
  dsimp only [f]
  rw [zpow_natCast, pow_add, pow_add, pow_one]
  ring

/-- Series expansion of the integral moment (`eq. (17)`, `main.tex:145-148`). -/
theorem polylogMoment_eq_tsum {lam : ℝ} (hlam : lam ≠ 0) (hlam1 : -1 < lam)
    {r p : ℕ} (hr : 1 ≤ r) (hp : 1 ≤ p) :
    polylogMoment lam r p =
      ∑' n : ℕ, degenCoeff lam n / ((n + 1 : ℝ) ^ p * (n + 1 + r : ℝ)) := by
  rw [polylogMoment_def]
  let f : ℕ → ℝ → ℝ := fun n x => degenCoeff lam n / (n + 1 : ℝ) ^ p * x ^ (n + r)
  have hf_int : ∀ n : ℕ, IntervalIntegrable (f n) volume 0 1 := fun n =>
    (continuous_const.mul (continuous_pow (n + r))).intervalIntegrable 0 1
  have hf_norm : ∀ n : ℕ, ∫ x in (0 : ℝ)..1, ‖f n x‖ =
      |degenCoeff lam n| / ((n + 1 : ℝ) ^ p * (n + 1 + r : ℝ)) := by
    intro n
    have hcongr : Set.EqOn (fun x : ℝ => ‖f n x‖)
        (fun x : ℝ => |degenCoeff lam n| / (n + 1 : ℝ) ^ p * x ^ (n + r))
        (Set.Icc (0 : ℝ) 1) := by
      intro x hx
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : 0 < (n + 1 : ℝ) ^ p),
        abs_pow, abs_of_nonneg hx.1]
    rw [intervalIntegral.integral_congr (by rw [Set.uIcc_of_le zero_le_one]; exact hcongr)]
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (by omega : n + r + 1 ≠ 0), sub_zero]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hnr : (n + 1 + r : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hn1, hnr]
    ring
  have hf_sum : Summable fun n : ℕ => ∫ x in (0 : ℝ)..1, ‖f n x‖ := by
    simp_rw [hf_norm]
    have h := (summable_degenCoeff_div_pow_mul_add hlam hlam1 r p hp).norm
    refine h.congr fun n => ?_
    have hden_pos : 0 < (n + 1 : ℝ) ^ p * (n + 1 + r : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  have hinter := intervalIntegral_tsum_of_summable_integral_norm hf_int hf_sum
  have hcongr : ∫ x in (0 : ℝ)..1, x ^ (r - 1) * degenPolylog (p : ℤ) lam x =
      ∫ x in (0 : ℝ)..1, ∑' n : ℕ, f n x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_uIoc] with x hx hmem
    have hxoo := hx hmem
    have hxt : |x| < 1 := abs_lt.mpr ⟨by linarith [hxoo.1], hxoo.2⟩
    rw [degenPolylog_def, ← (summable_degenPolylog_of_abs_lt_one hlam (p : ℤ) hxt).tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hexp : r - 1 + (n + 1) = n + r := by omega
    rw [zpow_natCast, show f n x = (degenCoeff lam n / (n + 1 : ℝ) ^ p) * x ^ (n + r) from rfl,
      ← hexp, pow_add]
    ring
  rw [hcongr, hinter]
  refine tsum_congr fun n => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero (n + r)), sub_zero]
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hnr : (n + 1 + r : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hn1, hnr]
  ring

/-- Recurrence relation for `polylogMoment` (`eq. (18)`, `main.tex:150-154`). -/
theorem polylogMoment_recurrence {lam : ℝ} (hlam : lam ≠ 0) (hlam1 : -1 < lam)
    {r p : ℕ} (hr : 1 ≤ r) (hp : 2 ≤ p) :
    polylogMoment lam r p =
      (1 / (r : ℝ)) * (degenZeta lam (p : ℂ)).re -
        (1 / (r : ℝ)) * polylogMoment lam r (p - 1) := by
  rw [polylogMoment_eq_tsum hlam hlam1 hr (by omega : 1 ≤ p),
    polylogMoment_eq_tsum hlam hlam1 hr (by omega : 1 ≤ p - 1),
    degenZeta_natCast hlam (by linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp]),
    Complex.ofReal_re]
  have hsum1_rpow : Summable fun n : ℕ => degenCoeff lam n / ((n + 1 : ℝ) ^ (p : ℝ)) :=
    summable_degenCoeff_div_rpow hlam (by linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp])
  have hsum1 : Summable fun n : ℕ => degenCoeff lam n / ((n + 1 : ℝ) ^ p) :=
    hsum1_rpow.congr fun n => by rw [Real.rpow_natCast]
  have hsum2 : Summable fun n : ℕ => degenCoeff lam n / ((n + 1 : ℝ) ^ (p - 1) * (n + 1 + r : ℝ)) :=
    summable_degenCoeff_div_pow_mul_add hlam hlam1 r (p - 1) (by omega)
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hsum1.mul_left _).tsum_sub (hsum2.mul_left _)]
  refine tsum_congr fun n => ?_
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hnr : (n + 1 + r : ℝ) ≠ 0 := by positivity
  have hp1 : (n + 1 : ℝ) ^ p = (n + 1 : ℝ) ^ (p - 1) * (n + 1 : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  rw [hp1]
  field_simp [hr0, hn1, hnr]
  ring

private lemma ofReal_re_degenZeta {lam : ℝ} (hlam : lam ≠ 0) {k : ℕ}
    (hk : 1 - lam < (k : ℝ)) :
    (((degenZeta lam (k : ℂ)).re : ℝ) : ℂ) = degenZeta lam (k : ℂ) := by
  rw [degenZeta_natCast hlam hk, Complex.ofReal_re]

/-- Unrolled zeta expansion in terms of `I_λ(r, 1)` (`eq. (19)`, `main.tex:155-161`). -/
theorem polylogMoment_eq_zeta_sum_add {lam : ℝ} (hlam : lam ≠ 0) (hlam1 : -1 < lam)
    {r p : ℕ} (hr : 1 ≤ r) (hp : 1 < p) :
    (polylogMoment lam r p : ℂ) =
      (∑ k ∈ Finset.Icc 1 (p - 1),
        ((-1 : ℂ) ^ (k - 1) / (r : ℂ) ^ k) * degenZeta lam ((p - k + 1 : ℕ) : ℂ)) +
        ((-1 : ℂ) ^ (p - 1) / (r : ℂ) ^ (p - 1)) * (polylogMoment lam r 1 : ℂ) := by
  induction p, hp using Nat.le_induction with
  | base =>
    have hrec := polylogMoment_recurrence hlam hlam1 hr (le_refl 2)
    have hcast := congrArg (Complex.ofReal) hrec
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast,
      ofReal_re_degenZeta hlam (show 1 - lam < ((2 : ℕ) : ℝ) by norm_num; linarith)] at hcast
    rw [hcast]
    simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero,
      pow_one]
    norm_num
    ring
  | succ p hp ih =>
    have hrec := polylogMoment_recurrence hlam hlam1 hr (by omega : 2 ≤ p + 1)
    have hcast := congrArg (Complex.ofReal) hrec
    have hk : 1 - lam < ((p + 1 : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p + 1)
      linarith
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast, ofReal_re_degenZeta hlam hk] at hcast
    rw [hcast, show p + 1 - 1 = p by omega, ih]
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hIcc : ∑ k ∈ Finset.Icc 1 p,
        ((-1 : ℂ) ^ (k - 1) / (r : ℂ) ^ k) * degenZeta lam ((p + 1 - k + 1 : ℕ) : ℂ) =
        (1 / (r : ℂ)) * degenZeta lam ((p + 1 : ℕ) : ℂ) +
          ∑ k ∈ Finset.Icc 2 p,
            ((-1 : ℂ) ^ (k - 1) / (r : ℂ) ^ k) * degenZeta lam ((p + 1 - k + 1 : ℕ) : ℂ) := by
      rw [← Finset.insert_Icc_succ_left_eq_Icc (by omega : 1 ≤ p), Finset.sum_insert (by simp)]
      simp
    have hshift :
        ∑ k ∈ Finset.Icc 2 p,
          ((-1 : ℂ) ^ (k - 1) / (r : ℂ) ^ k) * degenZeta lam ((p + 1 - k + 1 : ℕ) : ℂ) =
          -(1 / (r : ℂ)) * ∑ k ∈ Finset.Icc 1 (p - 1),
            ((-1 : ℂ) ^ (k - 1) / (r : ℂ) ^ k) * degenZeta lam ((p - k + 1 : ℕ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hksub : k - 1 - 1 + 1 = k - 1 := by omega
        have hkpow : (-1 : ℂ) ^ (k - 1) = -((-1 : ℂ) ^ (k - 1 - 1)) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k - 1), pow_succ]
          ring
        have hrpow : (r : ℂ) ^ k = (r : ℂ) * (r : ℂ) ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
        have harg : p + 1 - k + 1 = p - (k - 1) + 1 := by omega
        rw [hkpow, hrpow, harg]
        field_simp [hr0]
    have hlast : -(1 / (r : ℂ)) *
        (((-1 : ℂ) ^ (p - 1) / (r : ℂ) ^ (p - 1)) * (polylogMoment lam r 1 : ℂ)) =
        ((-1 : ℂ) ^ p / (r : ℂ) ^ p) * (polylogMoment lam r 1 : ℂ) := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_rhs => rw [hp1, pow_succ, pow_succ]
      field_simp [hr0]
    rw [hIcc, hshift, ← hlast]
    ring

/-! ### Base evaluation `I_λ(r, 1)` and Theorem 1 (`eqs. (20)-(23)`) -/

/-- Beta-type integral $\int_0^1 x^i (1 - x)^b\,dx = \frac{i!}{\prod_{j=0}^i (b + j + 1)}$ for
$-1 < b$ (`eq. (21)`, `main.tex:169-174`). -/
theorem integral_pow_mul_one_sub_rpow (i : ℕ) {b : ℝ} (hb : -1 < b) :
    ∫ x in (0 : ℝ)..1, x ^ i * (1 - x) ^ b =
      (i.factorial : ℝ) / ∏ j ∈ Finset.range (i + 1), (b + j + 1 : ℝ) := by
  induction i generalizing b with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add,
      Finset.prod_range_one, Nat.cast_zero, add_zero]
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ b) 1, sub_self, sub_zero,
      integral_rpow (Or.inl hb), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, one_div]
  | succ i ih =>
    have hb1 : -1 < b + 1 := by linarith
    have hb0 : (b + 1 : ℝ) ≠ 0 := by linarith
    have hu_cont : ContinuousOn (fun x : ℝ => x ^ (i + 1)) (Set.uIcc (0 : ℝ) 1) :=
      (continuous_pow (i + 1)).continuousOn
    have hv_cont :
        ContinuousOn (fun x : ℝ => -((1 - x) ^ (b + 1) / (b + 1))) (Set.uIcc (0 : ℝ) 1) :=
      (((continuous_const.sub continuous_id).continuousOn.rpow_const
        fun _ _ => Or.inr (by linarith : 0 ≤ b + 1)).div_const _).neg
    have hu : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
        HasDerivAt (fun t : ℝ => t ^ (i + 1)) (((i + 1 : ℕ) : ℝ) * x ^ i) x :=
      fun x _ => hasDerivAt_pow (i + 1) x
    have hv : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
        HasDerivAt (fun t : ℝ => -((1 - t) ^ (b + 1) / (b + 1))) ((1 - x) ^ b) x := by
      intro x hx
      have hx1 : 1 - x ≠ 0 := by
        simp only [min_eq_left zero_le_one, max_eq_right zero_le_one, Set.mem_Ioo] at hx
        linarith [hx.2]
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
      have h2 : HasDerivAt (fun u : ℝ => u ^ (b + 1)) ((b + 1) * (1 - x) ^ (b + 1 - 1)) (1 - x) :=
        Real.hasDerivAt_rpow_const (Or.inl hx1)
      have h3 := ((h2.comp x h1).div_const (b + 1)).neg
      refine h3.congr_deriv ?_
      simp only [add_sub_cancel_right]
      field_simp [hb0]
    have hu_int : IntervalIntegrable (fun x : ℝ => ((i + 1 : ℕ) : ℝ) * x ^ i) volume 0 1 :=
      (continuous_const.mul (continuous_pow i)).intervalIntegrable 0 1
    have hv_int : IntervalIntegrable (fun x : ℝ => (1 - x) ^ b) volume 0 1 :=
      intervalIntegrable_one_sub_rpow hb
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu hv hu_int hv_int
    have hbdry : (1 : ℝ) ^ (i + 1) * -((1 - 1 : ℝ) ^ (b + 1) / (b + 1)) -
        (0 : ℝ) ^ (i + 1) * -((1 - 0 : ℝ) ^ (b + 1) / (b + 1)) = 0 := by
      simp [sub_self, Real.zero_rpow hb0, zero_pow (Nat.succ_ne_zero i)]
    have hrhs : ∫ x in (0 : ℝ)..1, (((i + 1 : ℕ) : ℝ) * x ^ i) *
          -((1 - x) ^ (b + 1) / (b + 1)) =
        -(((i + 1 : ℝ) / (b + 1)) * ∫ x in (0 : ℝ)..1, x ^ i * (1 - x) ^ (b + 1)) := by
      have hfun : (fun x : ℝ => (((i + 1 : ℕ) : ℝ) * x ^ i) * -((1 - x) ^ (b + 1) / (b + 1))) =
          fun x : ℝ => -(((i + 1 : ℝ) / (b + 1)) * (x ^ i * (1 - x) ^ (b + 1))) := by
        ext x
        push_cast
        ring
      rw [hfun, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    rw [hbdry, hrhs, zero_sub, neg_neg] at hibp
    rw [hibp, ih hb1]
    have hprod : ∏ j ∈ Finset.range (i + 2), (b + j + 1 : ℝ) =
        (b + 1 : ℝ) * ∏ j ∈ Finset.range (i + 1), (b + 1 + j + 1 : ℝ) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [hprod, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hp : (∏ j ∈ Finset.range (i + 1), (b + 1 + j + 1 : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j]
    field_simp [hb0, hp]

/-- Algebraic identification $\frac{i!}{\prod_{j=0}^i (b + j + 1)} =
\frac{1}{\binom{b+i}{i}(b+i+1)}$ (`eq. (21)`, `main.tex:173`). -/
theorem factorial_div_prod_eq_inv_ringChoose_mul {b : ℝ} (hb : -1 < b) (i : ℕ) :
    (i.factorial : ℝ) / ∏ j ∈ Finset.range (i + 1), (b + j + 1 : ℝ) =
      (Ring.choose (b + (i : ℝ)) i * (b + (i : ℝ) + 1))⁻¹ := by
  have hchoose : Ring.choose (b + (i : ℝ)) i =
      (∏ j ∈ Finset.range i, (b + j + 1 : ℝ)) / (i.factorial : ℝ) := by
    rw [← degenBinom_one_eq_ringChoose, degenBinom_def, degenerateDescFactorial_def]
    congr 1
    rw [← Finset.prod_range_reflect (fun j => b + (i : ℝ) - (j : ℝ) * 1) i]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj_lt : j < i := Finset.mem_range.mp hj
    have hsub : ((i - 1 - j : ℕ) : ℝ) = (i : ℝ) - 1 - (j : ℝ) := by
      have : j ≤ i - 1 := Nat.le_pred_of_lt hj_lt
      rw [Nat.cast_sub this, Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
    rw [mul_one, hsub]
    ring
  rw [hchoose, Finset.prod_range_succ]
  have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hprod : (∏ j ∈ Finset.range i, (b + j + 1 : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hlast : b + (i : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  field_simp [hfac, hprod, hlast]

/-- Factorial-product evaluation of $I_\lambda(r, 1)$ (`eqs. (20)-(21)`, `main.tex:164-174`). -/
theorem polylogMoment_one_eq_factorial_sum {lam : ℝ} (hlam : lam ≠ 0) (hlam1 : -1 < lam)
    {r : ℕ} (hr : 1 ≤ r) :
    polylogMoment lam r 1 =
      (1 / (r : ℝ)) * ∑ i ∈ Finset.range r,
        (i.factorial : ℝ) / ∏ j ∈ Finset.range (i + 1), (lam + j + 1 : ℝ) := by
  let G : ℝ → ℝ := fun x =>
    (1 / (r : ℝ)) * (∑ i ∈ Finset.range r, x ^ i) * (((1 - x) ^ (lam + 1) - (1 - x)) / lam)
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_const.mul
        (continuous_finsetSum _ fun i _ => continuous_pow i).continuousOn
    · refine ContinuousOn.div_const ?_ _
      exact ((continuous_const.sub continuous_id).continuousOn.rpow_const
        fun _ _ => Or.inr (by linarith : 0 ≤ lam + 1)).sub
        (continuous_const.sub continuous_id).continuousOn
  let G' : ℝ → ℝ := fun x =>
    -(x ^ (r - 1) * degenLog lam (1 - x)) -
      (1 / (r : ℝ)) * ∑ i ∈ Finset.range r, x ^ i * (1 - x) ^ lam
  have hG_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (G' x) x := by
    intro x hx
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    let H : ℝ → ℝ := fun t => ((1 - t ^ r) / (r : ℝ)) * degenLog lam (1 - t)
    have hHeq : G =ᶠ[𝓝 x] H := by
      refine Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun t ht => ?_
      have ht1 : 0 < 1 - t := by linarith [ht.2]
      have hgeom : (∑ i ∈ Finset.range r, t ^ i) * (1 - t) = 1 - t ^ r := by
        simpa [mul_comm] using geom_sum_mul_neg t r
      have hrpow : (1 - t) ^ (lam + 1) = (1 - t) ^ lam * (1 - t) := Real.rpow_add_one ht1.ne' lam
      simp only [G, H, degenLog_def, hrpow]
      calc (1 / (r : ℝ)) * (∑ i ∈ Finset.range r, t ^ i) *
            (((1 - t) ^ lam * (1 - t) - (1 - t)) / lam)
          = (1 / (r : ℝ)) * ((∑ i ∈ Finset.range r, t ^ i) * (1 - t)) *
              (((1 - t) ^ lam - 1) / lam) := by ring
        _ = ((1 - t ^ r) / (r : ℝ)) * (((1 - t) ^ lam - 1) / lam) := by rw [hgeom]; ring
    have hu : HasDerivAt (fun t : ℝ => (1 - t ^ r) / (r : ℝ)) (-(x ^ (r - 1))) x := by
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hp := ((hasDerivAt_pow r x).const_sub 1).div_const (r : ℝ)
      refine hp.congr_deriv ?_
      field_simp [hr0]
    have hv : HasDerivAt (fun t : ℝ => degenLog lam (1 - t)) (-((1 - x) ^ (lam - 1))) x := by
      have hfn : (fun t : ℝ => degenLog lam (1 - t)) =
          fun t : ℝ => ((1 - t) ^ lam - 1) / lam := by
        ext t
        exact degenLog_def lam (1 - t)
      rw [hfn]
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
      have h2 : HasDerivAt (fun u : ℝ => u ^ lam) (lam * (1 - x) ^ (lam - 1)) (1 - x) :=
        Real.hasDerivAt_rpow_const (Or.inl hx1.ne')
      have h3 := (((h2.comp x h1).sub_const 1).div_const lam)
      refine h3.congr_deriv ?_
      field_simp [hlam]
    have hH := hu.mul hv
    refine (hH.congr_of_eventuallyEq hHeq).congr_deriv ?_
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hgeom : (∑ i ∈ Finset.range r, x ^ i) * (1 - x) = 1 - x ^ r := by
      simpa [mul_comm] using geom_sum_mul_neg x r
    have hrpow : (1 - x) * (1 - x) ^ (lam - 1) = (1 - x) ^ lam := by
      rw [← Real.rpow_one_add' hx1.le (by intro h; apply hlam; linarith : 1 + (lam - 1) ≠ 0)]
      ring_nf
    calc -(x ^ (r - 1)) * degenLog lam (1 - x) +
          (1 - x ^ r) / (r : ℝ) * -((1 - x) ^ (lam - 1))
        = -(x ^ (r - 1) * degenLog lam (1 - x)) -
            (1 / (r : ℝ)) *
              ((∑ i ∈ Finset.range r, x ^ i) * ((1 - x) * (1 - x) ^ (lam - 1))) := by
          rw [← hgeom]; ring
      _ = G' x := by simp only [G', hrpow, Finset.sum_mul]
  have hint_log :
      IntervalIntegrable (fun x : ℝ => -(x ^ (r - 1) * degenLog lam (1 - x))) volume 0 1 := by
    have hb : IntervalIntegrable (fun x : ℝ => (1 - x) ^ lam - 1) volume 0 1 :=
      (intervalIntegrable_one_sub_rpow hlam1).sub intervalIntegrable_const
    have hc : ContinuousOn (fun x : ℝ => -(x ^ (r - 1) / lam)) (Set.uIcc (0 : ℝ) 1) :=
      ((continuous_pow (r - 1)).div_const _).neg.continuousOn
    refine (hb.continuousOn_mul hc).congr fun x _ => ?_
    simp only [degenLog_def]
    ring
  have hint_sum : IntervalIntegrable
      (fun x : ℝ => (1 / (r : ℝ)) * ∑ i ∈ Finset.range r, x ^ i * (1 - x) ^ lam) volume 0 1 := by
    refine IntervalIntegrable.const_mul ?_ _
    rw [show (fun x : ℝ => ∑ i ∈ Finset.range r, x ^ i * (1 - x) ^ lam) =
        ∑ i ∈ Finset.range r, fun x : ℝ => x ^ i * (1 - x) ^ lam by ext x; simp]
    exact IntervalIntegrable.sum _ fun i _ =>
      (intervalIntegrable_one_sub_rpow hlam1).continuousOn_mul (continuous_pow i).continuousOn
  have hG'_int : IntervalIntegrable G' volume 0 1 := hint_log.sub hint_sum
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hG_cont hG_deriv
    hG'_int
  have hG1 : G 1 = 0 := by
    simp [G, sub_self, Real.zero_rpow (by linarith : lam + 1 ≠ 0)]
  have hG0 : G 0 = 0 := by
    simp [G, sub_zero, Real.one_rpow]
  rw [hG1, hG0, sub_zero] at hftc
  rw [intervalIntegral.integral_sub hint_log hint_sum] at hftc
  have hpoly : polylogMoment lam r 1 =
      ∫ x in (0 : ℝ)..1, -(x ^ (r - 1) * degenLog lam (1 - x)) := by
    rw [polylogMoment_def]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_uIoc] with x hx hmem
    have hxoo := hx hmem
    have hxt : |x| < 1 := abs_lt.mpr ⟨by linarith [hxoo.1], hxoo.2⟩
    rw [Nat.cast_one, degenPolylog_one_eq_neg_degenLog hlam hxt]
    ring
  have hsum_int : ∫ x in (0 : ℝ)..1,
        (1 / (r : ℝ)) * ∑ i ∈ Finset.range r, x ^ i * (1 - x) ^ lam =
      (1 / (r : ℝ)) * ∑ i ∈ Finset.range r, ∫ x in (0 : ℝ)..1, x ^ i * (1 - x) ^ lam := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    intro i _
    exact (intervalIntegrable_one_sub_rpow hlam1).continuousOn_mul (continuous_pow i).continuousOn
  have heq_int : polylogMoment lam r 1 =
      (1 / (r : ℝ)) * ∑ i ∈ Finset.range r, ∫ x in (0 : ℝ)..1, x ^ i * (1 - x) ^ lam := by
    linarith [hftc, hpoly, hsum_int]
  rw [heq_int]
  congr 1
  refine Finset.sum_congr rfl fun i _ => integral_pow_mul_one_sub_rpow i hlam1

/-- Combinatorial evaluation of $I_\lambda(r, 1)$ (`eq. (22)`, `main.tex:175-178`). -/
theorem polylogMoment_one {lam : ℝ} (hlam : lam ≠ 0) (hlam1 : -1 < lam)
    {r : ℕ} (hr : 1 ≤ r) :
    polylogMoment lam r 1 =
      (1 / (r : ℝ)) * ∑ i ∈ Finset.range r,
        (Ring.choose (lam + (i : ℝ)) i * (lam + (i : ℝ) + 1))⁻¹ := by
  rw [polylogMoment_one_eq_factorial_sum hlam hlam1 hr]
  congr 1
  refine Finset.sum_congr rfl fun i _ => factorial_div_prod_eq_inv_ringChoose_mul hlam1 i

/-- **Theorem 1** (`main.tex:184-190`, `eq. (23)`): closed-form formula for
$I_\lambda(r, p)$ when $p > 1$, $r \ge 1$, $-1 < \lambda$, and $\lambda \ne 0$. -/
theorem theorem_1 {lam : ℝ} (hlam : lam ≠ 0) (hlam1 : -1 < lam)
    {r p : ℕ} (hr : 1 ≤ r) (hp : 1 < p) :
    (polylogMoment lam r p : ℂ) =
      (∑ k ∈ Finset.Icc 1 (p - 1),
        ((-1 : ℂ) ^ (k - 1) / (r : ℂ) ^ k) * degenZeta lam ((p - k + 1 : ℕ) : ℂ)) +
        ((-1 : ℂ) ^ (p - 1) / (r : ℂ) ^ p) *
          ∑ i ∈ Finset.range r,
            ((Ring.choose (lam + (i : ℝ)) i * (lam + (i : ℝ) + 1) : ℝ) : ℂ)⁻¹ := by
  rw [polylogMoment_eq_zeta_sum_add hlam hlam1 hr hp, polylogMoment_one hlam hlam1 hr]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    Complex.ofReal_sum, Complex.ofReal_inv]
  have hrpow : (r : ℂ) ^ p = (r : ℂ) ^ (p - 1) * (r : ℂ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hrpow]
  congr 1
  field_simp [hr0]

/-! ### Higher-order harmonic series and Theorem 2 (`eqs. (25)-(27)`) -/

private lemma choose_add_ge_add_one (k n : ℕ) (hn : 1 ≤ n) :
    k + 1 ≤ Nat.choose (k + n) n := by
  have h1 : Nat.choose (k + 1) k = k + 1 := by
    rw [← Nat.choose_symm (by omega : k ≤ k + 1), Nat.add_sub_cancel_left, Nat.choose_one_right]
  have h2 : Nat.choose (k + 1) k ≤ Nat.choose (k + n) k :=
    Nat.choose_le_choose k (by omega : k + 1 ≤ k + n)
  rw [← Nat.choose_symm (by omega : k ≤ k + n), Nat.add_sub_cancel_left] at h2
  omega

/-- Convergence of the higher-order harmonic series in Theorem 2 (`eq. (26)`). -/
theorem summable_degenHigherHarmonic_div_choose_mul {lam : ℝ} (hlam : lam ≠ 0)
    (hlam1 : -1 < lam) (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    Summable fun k : ℕ =>
      degenHigherHarmonic (k + 1) p lam / ((Nat.choose (k + n) n : ℝ) * (k + 1 + n : ℝ)) := by
  refine Summable.of_norm ?_
  obtain ⟨a, ha0, ha1, C, hC, hbd⟩ := degenHigherHarmonic_abs_le_rpow hlam hlam1
  have hbase : Summable fun k : ℕ => C * ((k + 1 : ℝ) ^ (2 - a))⁻¹ :=
    (summable_inv_nat_add_one_rpow (by linarith : 1 < 2 - a)).mul_left C
  refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  have hch_pos : 0 < Nat.choose (k + n) n := Nat.choose_pos (by omega)
  have hpos : 0 < (Nat.choose (k + n) n : ℝ) * (k + 1 + n : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  have hch : (k + 1 : ℝ) ≤ (Nat.choose (k + n) n : ℝ) := by
    exact_mod_cast choose_add_ge_add_one k n hn
  have hden : (k + 1 : ℝ) ^ 2 ≤ (Nat.choose (k + n) n : ℝ) * (k + 1 + n : ℝ) := by
    rw [sq]
    exact mul_le_mul hch (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity) (by positivity)
  have hdiv : |degenHigherHarmonic (k + 1) p lam| / ((Nat.choose (k + n) n : ℝ) * (k + 1 + n : ℝ)) ≤
      |degenHigherHarmonic (k + 1) p lam| / (k + 1 : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
  have hexp : ((k + 1 : ℕ) : ℝ) ^ a / (k + 1 : ℝ) ^ 2 = ((k + 1 : ℝ) ^ (2 - a))⁻¹ := by
    push_cast
    rw [← Real.rpow_two (k + 1 : ℝ), ← Real.rpow_sub (by positivity),
      ← Real.rpow_neg (by positivity)]
    ring_nf
  calc |degenHigherHarmonic (k + 1) p lam| / ((Nat.choose (k + n) n : ℝ) * (k + 1 + n : ℝ))
      ≤ |degenHigherHarmonic (k + 1) p lam| / (k + 1 : ℝ) ^ 2 := hdiv
    _ ≤ (C * ((k + 1 : ℕ) : ℝ) ^ a) / (k + 1 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (hbd p hp (k + 1)) (by positivity)
    _ = C * (((k + 1 : ℕ) : ℝ) ^ a / (k + 1 : ℝ) ^ 2) := by ring
    _ = C * ((k + 1 : ℝ) ^ (2 - a))⁻¹ := by rw [hexp]

private lemma intervalIntegrable_degenPolylog_div_id {lam : ℝ} (hlam : lam ≠ 0)
    (hlam1 : -1 < lam) (p : ℕ) (hp : 1 ≤ p) :
    IntervalIntegrable (fun t : ℝ => degenPolylog (p : ℤ) lam t / t) volume 0 1 := by
  let g : ℕ → ℝ → ℝ := fun m t => degenCoeff lam m / (m + 1 : ℝ) ^ p * t ^ m
  have hg_int : ∀ m : ℕ, IntervalIntegrable (g m) volume 0 1 := fun m =>
    (continuous_const.mul (continuous_pow m)).intervalIntegrable 0 1
  have hg_norm : ∀ m : ℕ, ∫ t in (0 : ℝ)..1, ‖g m t‖ =
      |degenCoeff lam m| / ((m + 1 : ℝ) ^ p * (m + 1 + 0 : ℝ)) := by
    intro m
    have hcongr : Set.EqOn (fun t : ℝ => ‖g m t‖)
        (fun t : ℝ => |degenCoeff lam m| / (m + 1 : ℝ) ^ p * t ^ m) (Set.Icc (0 : ℝ) 1) := by
      intro t ht
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : 0 < (m + 1 : ℝ) ^ p),
        abs_pow, abs_of_nonneg ht.1]
    rw [intervalIntegral.integral_congr (by rw [Set.uIcc_of_le zero_le_one]; exact hcongr)]
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero m), sub_zero]
    have hm : (m + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hm]
    ring
  have hg_sum : Summable fun m : ℕ => ∫ t in (0 : ℝ)..1, ‖g m t‖ := by
    simp_rw [hg_norm]
    have h := (summable_degenCoeff_div_pow_mul_add hlam hlam1 0 p hp).norm
    refine h.congr fun m => ?_
    have hden_pos : 0 < (m + 1 : ℝ) ^ p * (m + 1 + ((0 : ℕ) : ℝ)) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, Nat.cast_zero]
  have htsum_int := intervalIntegrable_tsum_of_summable_integral_norm hg_int hg_sum
  refine htsum_int.congr_ae ?_
  filter_upwards [ae_restrict_mem_Ioo] with t ht
  have hxt : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
  rw [degenPolylog_def, ← tsum_div_const]
  refine tsum_congr fun m => ?_
  dsimp only [g]
  rw [zpow_natCast, pow_succ]
  have ht0 : t ≠ 0 := ht.1.ne'
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  field_simp [ht0, hm]

private lemma integral_degenPolylog_mul_one_sub_pow {lam : ℝ} (hlam : lam ≠ 0)
    (hlam1 : -1 < lam) (m q : ℕ) (hq : 1 ≤ q) :
    ∫ t in (0 : ℝ)..1, degenPolylog (q : ℤ) lam t * (1 - t) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * (-1 : ℝ) ^ j * polylogMoment lam (j + 1) q := by
  have hexp : (fun t : ℝ => degenPolylog (q : ℤ) lam t * (1 - t) ^ m) =
      fun t : ℝ => ∑ j ∈ Finset.range (m + 1),
        ((Nat.choose m j : ℝ) * (-1 : ℝ) ^ j) * (t ^ j * degenPolylog (q : ℤ) lam t) := by
    ext t
    rw [show (1 - t : ℝ) = -t + 1 by ring, add_pow]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, show (-t) ^ j = (-1 : ℝ) ^ j * t ^ j by rw [← mul_pow]; ring_nf]
    ring
  rw [hexp, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, polylogMoment_def, Nat.add_sub_cancel]
  · intro j _
    exact (intervalIntegrable_pow_mul_degenPolylog hlam hlam1 j q hq).const_mul _

/-- **Theorem 2** (general case, `main.tex:218-221`, `eq. (26)`): higher-order degenerate harmonic
series identity for `n ≥ 2` and `p ≥ 1`. -/
theorem theorem_2_general {lam : ℝ} (hlam : lam ≠ 0) (hlam1 : -1 < lam)
    {n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p) :
    ∑' k : ℕ,
        degenHigherHarmonic (k + 1) p lam /
          ((Nat.choose (k + n) n : ℝ) * (k + 1 + n : ℝ)) =
      ((n : ℝ) - 1) * ∑ j ∈ Finset.range (n - 1),
        (Nat.choose (n - 2) j : ℝ) * (-1 : ℝ) ^ j * polylogMoment lam (j + 1) (p + 1) := by
  let f : ℕ → ℝ → ℝ := fun k t => degenHigherHarmonic (k + 1) p lam * t ^ k * (1 - t) ^ n
  have hf_int : ∀ k : ℕ, IntervalIntegrable (f k) volume 0 1 := fun k =>
    ((continuous_const.mul (continuous_pow k)).mul
      ((continuous_const.sub continuous_id).pow n)).intervalIntegrable 0 1
  have hf_norm : ∀ k : ℕ, ∫ t in (0 : ℝ)..1, ‖f k t‖ =
      |degenHigherHarmonic (k + 1) p lam| / ((Nat.choose (k + n) n : ℝ) * (k + 1 + n : ℝ)) := by
    intro k
    have hcongr : Set.EqOn (fun t : ℝ => ‖f k t‖)
        (fun t : ℝ => |degenHigherHarmonic (k + 1) p lam| * (t ^ k * (1 - t) ^ n))
        (Set.Icc (0 : ℝ) 1) := by
      intro t ht
      dsimp only [f]
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_mul, abs_pow, abs_pow,
        abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    rw [intervalIntegral.integral_congr (by rw [Set.uIcc_of_le zero_le_one]; exact hcongr)]
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow_eq_choose k n]
    ring
  have hf_sum : Summable fun k : ℕ => ∫ t in (0 : ℝ)..1, ‖f k t‖ := by
    simp_rw [hf_norm]
    have h := (summable_degenHigherHarmonic_div_choose_mul hlam hlam1 n p (by omega) hp).norm
    refine h.congr fun k => ?_
    have hch : 0 < Nat.choose (k + n) n := Nat.choose_pos (by omega)
    have hden_pos : 0 < (Nat.choose (k + n) n : ℝ) * (k + 1 + n : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  have hinter := intervalIntegral_tsum_of_summable_integral_norm hf_int hf_sum
  have hlhs : ∑' k : ℕ, degenHigherHarmonic (k + 1) p lam /
        ((Nat.choose (k + n) n : ℝ) * (k + 1 + n : ℝ)) =
      ∑' k : ℕ, ∫ t in (0 : ℝ)..1, f k t := by
    refine tsum_congr fun k => ?_
    have hfun : f k = fun t : ℝ => degenHigherHarmonic (k + 1) p lam * (t ^ k * (1 - t) ^ n) := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow_eq_choose k n]
    ring
  have hcongr_tsum : ∫ t in (0 : ℝ)..1, (∑' k : ℕ, f k t) =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 1) * (degenPolylog (p : ℤ) lam t / t) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_uIoc] with t hx hmem
    have htoo := hx hmem
    have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [htoo.1], htoo.2⟩
    have ht0 : t ≠ 0 := htoo.1.ne'
    have h1t0 : 1 - t ≠ 0 := by linarith [htoo.2]
    have hgf := degenPolylog_div_one_sub_eq_tsum hlam p ht_abs
    have hsum_m := summable_degenHigherHarmonic_mul_pow hlam p ht_abs
    rw [hsum_m.tsum_eq_zero_add, degenHigherHarmonic_zero, zero_mul, zero_add] at hgf
    have hsum_shift : Summable fun k : ℕ => degenHigherHarmonic (k + 1) p lam * t ^ (k + 1) :=
      (summable_nat_add_iff 1).mpr hsum_m
    have hsum_k : Summable fun k : ℕ => degenHigherHarmonic (k + 1) p lam * t ^ k := by
      refine (hsum_shift.mul_right t⁻¹).congr fun k => ?_
      rw [pow_succ']
      field_simp [ht0]
    have hgf' : degenPolylog (p : ℤ) lam t / (1 - t) / t =
        ∑' k : ℕ, degenHigherHarmonic (k + 1) p lam * t ^ k := by
      rw [hgf, ← tsum_div_const]
      refine tsum_congr fun k => ?_
      rw [pow_succ']
      field_simp [ht0]
    have hmul : ∑' k : ℕ, f k t =
        (∑' k : ℕ, degenHigherHarmonic (k + 1) p lam * t ^ k) * (1 - t) ^ n :=
      (hsum_k.hasSum.mul_right ((1 - t) ^ n)).tsum_eq
    have hpow_sub : (1 - t) ^ n = (1 - t) ^ (n - 1) * (1 - t) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [hmul, ← hgf', hpow_sub]
    field_simp [h1t0, ht0]
  have hu_cont : ContinuousOn (fun t : ℝ => (1 - t) ^ (n - 1)) (Set.uIcc (0 : ℝ) 1) :=
    ((continuous_const.sub continuous_id).pow (n - 1)).continuousOn
  have hv_cont :
      ContinuousOn (degenPolylog ((p + 1 : ℕ) : ℤ) lam) (Set.uIcc (0 : ℝ) 1) := by
    have hsub : Set.uIcc (0 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc (by norm_num) le_rfl
    have hlt : 1 - lam < ((p + 1 : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p + 1)
      linarith
    exact (continuousOn_degenPolylog_Icc hlam hlt).mono hsub
  have hu : ∀ t ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt (fun x : ℝ => (1 - x) ^ (n - 1))
        (-(((n : ℝ) - 1) * (1 - t) ^ (n - 2))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
    have h2 := (hasDerivAt_pow (n - 1) (1 - t)).comp t h1
    refine h2.congr_deriv ?_
    have hexp : n - 1 - 1 = n - 2 := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hexp, hcast]
    ring
  have hv : ∀ t ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt (degenPolylog ((p + 1 : ℕ) : ℤ) lam) (degenPolylog (p : ℤ) lam t / t) t := by
    intro t ht
    simp only [min_eq_left zero_le_one, max_eq_right zero_le_one, Set.mem_Ioo] at ht
    have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
    have hd := hasDerivAt_degenPolylog_of_ne_zero hlam ((p + 1 : ℕ) : ℤ) ht_abs ht.1.ne'
    simpa [Nat.cast_add, Nat.cast_one] using hd
  have hu_int :
      IntervalIntegrable (fun t : ℝ => -(((n : ℝ) - 1) * (1 - t) ^ (n - 2))) volume 0 1 := by
    have hc : Continuous fun t : ℝ => -(((n : ℝ) - 1) * (1 - t) ^ (n - 2)) :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow (n - 2))).neg
    exact hc.intervalIntegrable 0 1
  have hv_int : IntervalIntegrable (fun t : ℝ => degenPolylog (p : ℤ) lam t / t) volume 0 1 :=
    intervalIntegrable_degenPolylog_div_id hlam hlam1 p hp
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu hv hu_int hv_int
  have hbdry : (1 - 1 : ℝ) ^ (n - 1) * degenPolylog ((p + 1 : ℕ) : ℤ) lam 1 -
      (1 - 0 : ℝ) ^ (n - 1) * degenPolylog ((p + 1 : ℕ) : ℤ) lam 0 = 0 := by
    simp [sub_self, zero_pow (by omega : n - 1 ≠ 0), degenPolylog_apply_zero]
  have hrhs_ibp : ∫ t in (0 : ℝ)..1,
        -(((n : ℝ) - 1) * (1 - t) ^ (n - 2)) * degenPolylog ((p + 1 : ℕ) : ℤ) lam t =
      -(((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1,
        degenPolylog ((p + 1 : ℕ) : ℤ) lam t * (1 - t) ^ (n - 2)) := by
    have hfun : (fun t : ℝ =>
        -(((n : ℝ) - 1) * (1 - t) ^ (n - 2)) * degenPolylog ((p + 1 : ℕ) : ℤ) lam t) =
        fun t : ℝ => -(((n : ℝ) - 1) *
          (degenPolylog ((p + 1 : ℕ) : ℤ) lam t * (1 - t) ^ (n - 2))) := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  rw [hbdry, hrhs_ibp, zero_sub, neg_neg] at hibp
  rw [hlhs, ← hinter, hcongr_tsum, hibp,
    integral_degenPolylog_mul_one_sub_pow hlam hlam1 (n - 2) (p + 1) (by omega),
    show n - 2 + 1 = n - 1 by omega]

/-- Factorial-product form of Theorem 2 (`eq. (26)`, `main.tex:206`). -/
theorem theorem_2_factorial {lam : ℝ} (hlam : lam ≠ 0) (hlam1 : -1 < lam)
    {n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p) :
    ∑' k : ℕ,
        (n.factorial : ℝ) * degenHigherHarmonic (k + 1) p lam /
          ∏ j ∈ Finset.range (n + 1), (k + 1 + j : ℝ) =
      ((n : ℝ) - 1) * ∑ j ∈ Finset.range (n - 1),
        (Nat.choose (n - 2) j : ℝ) * (-1 : ℝ) ^ j * polylogMoment lam (j + 1) (p + 1) := by
  rw [← theorem_2_general hlam hlam1 hn hp]
  refine tsum_congr fun k => ?_
  have hbeta := integral_pow_mul_one_sub_pow_eq_choose k n
  rw [integral_pow_mul_one_sub_pow k n] at hbeta
  have hbeta' : ((n.factorial : ℝ) / ∏ j ∈ Finset.range (n + 1), (k + 1 + j : ℝ)) =
      ((Nat.choose (k + n) n : ℝ) * (k + 1 + n : ℝ))⁻¹ := by
    rw [hbeta]
    congr 2
    ring
  rw [mul_comm (n.factorial : ℝ), mul_div_assoc, hbeta', div_eq_mul_inv]

/-- **Theorem 2** ($n = 2$ specialization, `main.tex:208-217`, `eq. (27)`): closed-form series
evaluation for $\sum_{k=1}^\infty \frac{H_{k,\lambda}^{(p)}}{k(k+1)(k+2)}$. -/
theorem theorem_2_two {lam : ℝ} (hlam : lam ≠ 0) (hlam1 : -1 < lam)
    {p : ℕ} (hp : 1 ≤ p) :
    ((∑' k : ℕ,
        degenHigherHarmonic (k + 1) p lam /
          ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ)) : ℝ) : ℂ) =
      (1 / 2 : ℂ) *
        ((∑ k ∈ Finset.Icc 1 p,
          (-1 : ℂ) ^ (k - 1) * degenZeta lam ((p + 2 - k : ℕ) : ℂ)) +
          (-1 : ℂ) ^ p / ((lam : ℂ) + 1)) := by
  have hgen := theorem_2_general hlam hlam1 (le_refl 2) hp
  simp only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, one_mul,
    show 2 - 1 = 1 by rfl, Finset.range_one, Finset.sum_singleton, show 2 - 2 = 0 by rfl,
    Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, zero_add] at hgen
  have hchoose : ∀ k : ℕ, (Nat.choose (k + 2) 2 : ℝ) * (k + 1 + 2 : ℝ) =
      ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ)) / 2 := by
    intro k
    have hnat : 2 * Nat.choose (k + 2) 2 = (k + 2) * (k + 1) := by
      rw [Nat.choose_two_right, show k + 2 - 1 = k + 1 by omega]
      have hdiv : 2 ∣ (k + 2) * (k + 1) := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
        · exact ⟨(2 * m + 3) * (m + 1), by ring⟩
      exact Nat.mul_div_cancel' hdiv
    have hreal : (2 : ℝ) * (Nat.choose (k + 2) 2 : ℝ) = (k + 2 : ℝ) * (k + 1 : ℝ) := by
      exact_mod_cast hnat
    rw [show (Nat.choose (k + 2) 2 : ℝ) = (k + 2 : ℝ) * (k + 1 : ℝ) / 2 by linarith]
    ring
  have hreal_eq : ∑' k : ℕ, degenHigherHarmonic (k + 1) p lam /
        ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ)) =
      (1 / 2 : ℝ) * polylogMoment lam 1 (p + 1) := by
    have hterm : (fun k : ℕ => degenHigherHarmonic (k + 1) p lam /
          ((Nat.choose (k + 2) 2 : ℝ) * (k + 1 + 2 : ℝ))) =
        fun k : ℕ => 2 * (degenHigherHarmonic (k + 1) p lam /
          ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ))) := by
      ext k
      rw [hchoose k]
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
      have hk3 : (k + 3 : ℝ) ≠ 0 := by positivity
      field_simp [hk1, hk2, hk3]
    rw [hterm, tsum_mul_left] at hgen
    linarith
  have hcast := congrArg (Complex.ofReal) hreal_eq
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    at hcast
  rw [hcast, theorem_1 hlam hlam1 (le_refl 1) (by omega : 1 < p + 1)]
  simp only [Nat.add_sub_cancel, Finset.range_one, Finset.sum_singleton,
    Nat.cast_zero, add_zero, Ring.choose_zero_right, one_mul,
    Complex.ofReal_add, Complex.ofReal_one]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have harg : p + 1 - k + 1 = p + 2 - k := by omega
    rw [harg]
    simp [Nat.cast_one]
  · simp [Nat.cast_one, div_eq_mul_inv]

/-! ### Degenerate coefficient series identity and Theorem 3 (`eqs. (28)-(30)`) -/

/-- Convergence of the `degenCoeff` series in `eq. (29)`. -/
theorem summable_degenCoeff_div_pow_mul_prod {lam : ℝ} (hlam : lam ≠ 0) (hlam1 : -1 < lam)
    {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    Summable fun k : ℕ =>
      degenCoeff lam k / ((k + 1 : ℝ) ^ p * ∏ j ∈ Finset.Icc 2 (n + 1), (k + j : ℝ)) := by
  refine (summable_degenCoeff_div_pow_mul_add hlam hlam1 1 p hp).norm.of_norm_bounded fun k => ?_
  have h2mem : 2 ∈ Finset.Icc 2 (n + 1) := Finset.mem_Icc.mpr ⟨le_refl 2, by omega⟩
  have hprod_ge : (k + 2 : ℝ) ≤ ∏ j ∈ Finset.Icc 2 (n + 1), (k + j : ℝ) := by
    have hsplit := Finset.mul_prod_erase (Finset.Icc 2 (n + 1)) (fun j => (k + j : ℝ)) h2mem
    have hge1 : 1 ≤ ∏ j ∈ (Finset.Icc 2 (n + 1)).erase 2, (k + j : ℝ) := by
      refine Finset.one_le_prod₀ fun j hj => ?_
      have hj2 := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).1
      have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [← hsplit]
    calc (k + 2 : ℝ) = (k + 2 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (k + 2 : ℝ) * ∏ j ∈ (Finset.Icc 2 (n + 1)).erase 2, (k + j : ℝ) :=
          mul_le_mul_of_nonneg_left hge1 (by positivity)
  have hpos_prod : 0 < ∏ j ∈ Finset.Icc 2 (n + 1), (k + j : ℝ) :=
    Finset.prod_pos fun j hj => by
      have := (Finset.mem_Icc.mp hj).1
      positivity
  have hden : (k + 1 : ℝ) ^ p * (k + 1 + 1 : ℝ) ≤
      (k + 1 : ℝ) ^ p * ∏ j ∈ Finset.Icc 2 (n + 1), (k + j : ℝ) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [hprod_ge]
  have hpos1 : 0 < (k + 1 : ℝ) ^ p * ∏ j ∈ Finset.Icc 2 (n + 1), (k + j : ℝ) := by positivity
  have hpos2 : 0 < (k + 1 : ℝ) ^ p * (k + 1 + ((1 : ℕ) : ℝ)) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hpos1, abs_of_pos hpos2]
  refine div_le_div_of_nonneg_left (abs_nonneg _) hpos2 ?_
  simpa only [Nat.cast_one] using hden

/-- Integral moment identity for degenerate coefficients (`eq. (29)`, `main.tex:232`). -/
theorem series_moment_identity {lam : ℝ} (hlam : lam ≠ 0) (hlam1 : -1 < lam)
    {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    ((n - 1).factorial : ℝ) *
        ∑' k : ℕ,
          degenCoeff lam k / ((k + 1 : ℝ) ^ p * ∏ j ∈ Finset.Icc 2 (n + 1), (k + j : ℝ)) =
      ∑ j ∈ Finset.range n,
        (Nat.choose (n - 1) j : ℝ) * (-1 : ℝ) ^ j * polylogMoment lam (j + 1) p := by
  let f : ℕ → ℝ → ℝ := fun k t =>
    (degenCoeff lam k / (k + 1 : ℝ) ^ p) * t ^ (k + 1) * (1 - t) ^ (n - 1)
  have hf_int : ∀ k : ℕ, IntervalIntegrable (f k) volume 0 1 := fun k =>
    ((continuous_const.mul (continuous_pow (k + 1))).mul
      ((continuous_const.sub continuous_id).pow (n - 1))).intervalIntegrable 0 1
  have hprod_eq : ∀ k : ℕ, ∏ j ∈ Finset.range ((n - 1) + 1), (k + 1 + 1 + j : ℝ) =
      ∏ j ∈ Finset.Icc 2 (n + 1), (k + j : ℝ) := by
    intro k
    rw [show n - 1 + 1 = n by omega]
    refine Finset.prod_bij (fun j _ => j + 2) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j₁ _ j₂ _ heq; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      push_cast
      ring
  have hf_beta : ∀ k : ℕ, ∫ t in (0 : ℝ)..1, t ^ (k + 1) * (1 - t) ^ (n - 1) =
      ((n - 1).factorial : ℝ) / ∏ j ∈ Finset.Icc 2 (n + 1), (k + j : ℝ) := by
    intro k
    rw [integral_pow_mul_one_sub_pow (k + 1) (n - 1)]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [hprod_eq]
  have hf_norm : ∀ k : ℕ, ∫ t in (0 : ℝ)..1, ‖f k t‖ =
      ((n - 1).factorial : ℝ) *
        (|degenCoeff lam k| / ((k + 1 : ℝ) ^ p * ∏ j ∈ Finset.Icc 2 (n + 1), (k + j : ℝ))) := by
    intro k
    have hcongr : Set.EqOn (fun t : ℝ => ‖f k t‖)
        (fun t : ℝ => (|degenCoeff lam k| / (k + 1 : ℝ) ^ p) * (t ^ (k + 1) * (1 - t) ^ (n - 1)))
        (Set.Icc (0 : ℝ) 1) := by
      intro t ht
      dsimp only [f]
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_div,
        abs_of_pos (by positivity : 0 < (k + 1 : ℝ) ^ p), abs_mul, abs_pow, abs_pow,
        abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    rw [intervalIntegral.integral_congr (by rw [Set.uIcc_of_le zero_le_one]; exact hcongr)]
    rw [intervalIntegral.integral_const_mul, hf_beta]
    ring
  have hf_sum : Summable fun k : ℕ => ∫ t in (0 : ℝ)..1, ‖f k t‖ := by
    simp_rw [hf_norm]
    have h := (summable_degenCoeff_div_pow_mul_prod hlam hlam1 hn hp).norm.mul_left
      ((n - 1).factorial : ℝ)
    refine h.congr fun k => ?_
    have hpos_prod : 0 < ∏ j ∈ Finset.Icc 2 (n + 1), (k + j : ℝ) :=
      Finset.prod_pos fun j hj => by
        have := (Finset.mem_Icc.mp hj).1
        positivity
    have hpos_den : 0 < (k + 1 : ℝ) ^ p * ∏ j ∈ Finset.Icc 2 (n + 1), (k + j : ℝ) := by
      positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos_den]
  have hinter := intervalIntegral_tsum_of_summable_integral_norm hf_int hf_sum
  have hlhs : ((n - 1).factorial : ℝ) *
        ∑' k : ℕ,
          degenCoeff lam k / ((k + 1 : ℝ) ^ p * ∏ j ∈ Finset.Icc 2 (n + 1), (k + j : ℝ)) =
      ∑' k : ℕ, ∫ t in (0 : ℝ)..1, f k t := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hfun : f k = fun t : ℝ =>
        (degenCoeff lam k / (k + 1 : ℝ) ^ p) * (t ^ (k + 1) * (1 - t) ^ (n - 1)) := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_const_mul, hf_beta]
    ring
  have hcongr_tsum : ∫ t in (0 : ℝ)..1, (∑' k : ℕ, f k t) =
      ∫ t in (0 : ℝ)..1, degenPolylog (p : ℤ) lam t * (1 - t) ^ (n - 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_uIoc] with t hx hmem
    have htoo := hx hmem
    have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [htoo.1], htoo.2⟩
    have hsum_poly := summable_degenPolylog_of_abs_lt_one hlam (p : ℤ) ht_abs
    rw [degenPolylog_def, ← (hsum_poly.hasSum.mul_right ((1 - t) ^ (n - 1))).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [zpow_natCast]
  rw [hlhs, ← hinter, hcongr_tsum,
    integral_degenPolylog_mul_one_sub_pow hlam hlam1 (n - 1) p hp,
    show n - 1 + 1 = n by omega]

/-- **Theorem 3** (`main.tex:240-245`, `eq. (30)`): series evaluation at $n = 1$ for $p \ge 2$,
$-1 < \lambda$, $\lambda \ne 0$. -/
theorem theorem_3 {lam : ℝ} (hlam : lam ≠ 0) (hlam1 : -1 < lam) {p : ℕ} (hp : 2 ≤ p) :
    ((∑' k : ℕ, degenCoeff lam k / ((k + 1 : ℝ) ^ p * (k + 2 : ℝ)) : ℝ) : ℂ) =
      (∑ k ∈ Finset.Icc 1 (p - 1),
        (-1 : ℂ) ^ (k - 1) * degenZeta lam ((p - k + 1 : ℕ) : ℂ)) +
        (-1 : ℂ) ^ (p - 1) / ((lam : ℂ) + 1) := by
  have hid := series_moment_identity hlam hlam1 (le_refl 1) (by omega : 1 ≤ p)
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, Finset.Icc_self,
    Finset.prod_singleton, Nat.cast_ofNat, Finset.range_one, Finset.sum_singleton,
    Nat.choose_zero_right, pow_zero, mul_one, zero_add] at hid
  have hcast := congrArg Complex.ofReal hid
  rw [hcast, theorem_1 hlam hlam1 (le_refl 1) (by omega : 1 < p)]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero,
    Ring.choose_zero_right, one_mul, Complex.ofReal_add, Complex.ofReal_one]
  simp [Nat.cast_one, div_eq_mul_inv]

/-! ### Convergence errata counterexample at `λ = -2` (`main.tex:184-190, 240-245`) -/

/-- Convergence erratum counterexample for Theorems 1 and 3 (`main.tex:184-190`,
`main.tex:240-245`): at `lam = -2` (`lam ≠ 0`, `lam + 1 ≠ 0`), `p = 3`, and `r = 1`, the LHS
integrand of Theorem 1 is `IntervalIntegrable` on `[0, 1]` and the LHS series of Theorem 3 is
`Summable`, while the `degenZeta (-2) 2` defining series on the RHS diverges. -/
theorem theorem_1_3_zeta_diverges_at_neg_two :
    (-2 : ℝ) ≠ 0 ∧ (-2 : ℝ) + 1 ≠ 0 ∧
      IntervalIntegrable (fun x : ℝ => x ^ (1 - 1) * degenPolylog (3 : ℤ) (-2) x) volume 0 1 ∧
      (Summable fun k : ℕ => degenCoeff (-2) k / ((k + 1 : ℝ) ^ 3 * (k + 2 : ℝ))) ∧
      ¬ Summable fun n : ℕ => (degenCoeff (-2) n : ℂ) / ((n + 1 : ℂ) ^ (2 : ℂ)) := by
  have hinv2 : Summable fun k : ℕ => ((k + 1 : ℝ) ^ 2)⁻¹ := by
    have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    refine (h.comp_injective Nat.succ_injective).congr fun k => ?_
    simp [Nat.succ_eq_add_one, one_div]
  have hsum_lhs : Summable fun k : ℕ => degenCoeff (-2) k / ((k + 1 : ℝ) ^ 3 * (k + 2 : ℝ)) := by
    refine (hinv2.mul_left (1 / 2 : ℝ)).congr fun k => ?_
    rw [degenCoeff_neg_two k]
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
    field_simp [hk1, hk2]
  have hint_lhs :
      IntervalIntegrable (fun x : ℝ => x ^ (1 - 1) * degenPolylog (3 : ℤ) (-2) x) volume 0 1 := by
    let f : ℕ → ℝ → ℝ := fun n x => degenCoeff (-2) n / (n + 1 : ℝ) ^ 3 * x ^ (n + 1)
    have hf_int : ∀ n : ℕ, IntervalIntegrable (f n) volume 0 1 := fun n =>
      (continuous_const.mul (continuous_pow (n + 1))).intervalIntegrable 0 1
    have hf_norm : ∀ n : ℕ, ∫ x in (0 : ℝ)..1, ‖f n x‖ =
        degenCoeff (-2) n / ((n + 1 : ℝ) ^ 3 * (n + 2 : ℝ)) := by
      intro n
      have hc : 0 ≤ degenCoeff (-2) n := by
        rw [degenCoeff_neg_two n]
        positivity
      have hcongr : Set.EqOn (fun x : ℝ => ‖f n x‖)
          (fun x : ℝ => (degenCoeff (-2) n / (n + 1 : ℝ) ^ 3) * x ^ (n + 1))
          (Set.Icc (0 : ℝ) 1) := by
        intro x hx
        dsimp only [f]
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hc,
          abs_of_pos (by positivity : 0 < (n + 1 : ℝ) ^ 3), abs_pow, abs_of_nonneg hx.1]
      rw [intervalIntegral.integral_congr (by rw [Set.uIcc_of_le zero_le_one]; exact hcongr)]
      rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
        zero_pow (Nat.succ_ne_zero (n + 1)), sub_zero]
      push_cast
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
      field_simp [hn1, hn2]
      ring
    have hf_sum : Summable fun n : ℕ => ∫ x in (0 : ℝ)..1, ‖f n x‖ := by
      simp_rw [hf_norm]
      exact hsum_lhs
    have htsum_int := intervalIntegrable_tsum_of_summable_integral_norm hf_int hf_sum
    refine htsum_int.congr_ae ?_
    filter_upwards [ae_restrict_mem_Ioo] with x hx
    have hxt : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    rw [Nat.sub_self, pow_zero, one_mul, degenPolylog_def]
    refine tsum_congr fun n => ?_
    dsimp only [f]
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
  exact ⟨by norm_num, by norm_num, hint_lhs, hsum_lhs, degenZeta_diverges_at_neg_two.2.2⟩

end Papers.arxiv_2308_15013
