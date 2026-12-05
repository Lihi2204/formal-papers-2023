module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "On numerical realizations of Shannon's sampling theorem", arXiv:2306.17594,
   https://arxiv.org/abs/2306.17594, DOI: https://doi.org/10.1007/s43670-024-00087-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17594.ClassicalShannon
public import Mathlib.NumberTheory.Harmonic.Defs

import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Basic.Real.Sign
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Operator Norm Growth, Perturbation Bounds, and Stochastic Analysis for `S_T`

Formalization of Sections 2.2–2.3 of Kircheis, Potts, and Tasche,
*On numerical realizations of Shannon's sampling theorem* (`arXiv:2306.17594`), under standard
Lean axioms:

* Sharp logarithmic upper and lower bounds for `‖S_T‖` and the
  asymptotic limit `lim_{T → ∞} (‖S_T‖ - (2/π) ln T) = (4/π) ln 2 + 2γ/π`.
* Divergence of `S_T f` on `C₀(ℝ, ℂ)` via the Banach–Steinhaus theorem.
* Worst-case sample perturbation bounds, including the repaired universal upper bound for all `1
  ≤ T`, the
  validity of the paper's stated bound for `1 ≤ T ≤ 19433`, and an explicit counterexample at
  `T = 60000` where `(4/π) ln 2 + 2γ/π > 5/4` violates `\label{eq:upper_bound}`.
* Stochastic average-case expectation and variance bounds.

## Main declarations

* `shannonKernelAbsSum_half_inv_L`, `norm_shannonSamplingOp_sum_bounds`,
  `sum_odd_inv_eq_harmonic`, `harmonic_sub_log_sub_eulerMascheroni_bounds`,
  `norm_shannonSamplingOp_log_bounds`, `tendsto_norm_shannonSamplingOp_sub_log`
* `exists_zeroAtInfty_not_tendsto_shannonSamplingOp`
* `shannon_perturbation_repaired_upper_bound`, `shannon_perturbation_paper_upper_bound_of_le`,
  `shannon_perturbation_lower_bound`, `counterexample_thm_errordata_upper_bound`,
  `perturbedShannonSum_hasSum_eq`, `tsum_perturbedSample_sub_eq`,
  `shannon_perturbation_repaired_upper_bound_tsum`,
  `shannon_perturbation_paper_upper_bound_of_le_tsum`,
  `shannon_perturbation_lower_bound_tsum`, `counterexample_thm_errordata_upper_bound_tsum`
* `stochastic_shannon_error_expectation_and_variance`

## Source correspondence (`Shannonsampl.tex`)

* `\label{eq:sT(1/(2L))}`: `shannonKernelAbsSum_half_inv_L`
* `\label{eq:est1normST}`: `norm_shannonSamplingOp_sum_bounds`
* `\label{eq:H2T-1/2HT}`, `\label{eq:estHT}`: `sum_odd_inv_eq_harmonic`,
  `harmonic_sub_log_sub_eulerMascheroni_bounds`
* `\label{Lemma:estnormST}`, `\label{eq:estnormSTbylnT}`: `norm_shannonSamplingOp_log_bounds`,
  `tendsto_norm_shannonSamplingOp_sub_log`
* `\label{sec:Shannon}` Remark (lines 523–537): `exists_zeroAtInfty_not_tendsto_shannonSamplingOp`
* `\label{Thm:errordata}`, `\label{eq:lower_bound}`:
  `perturbedShannonSum_hasSum_eq`, `tsum_perturbedSample_sub_eq`,
  `shannon_perturbation_repaired_upper_bound`, `shannon_perturbation_paper_upper_bound_of_le`,
  `shannon_perturbation_lower_bound`, `counterexample_thm_errordata_upper_bound`,
  `shannon_perturbation_repaired_upper_bound_tsum`,
  `shannon_perturbation_paper_upper_bound_of_le_tsum`,
  `shannon_perturbation_lower_bound_tsum`, `counterexample_thm_errordata_upper_bound_tsum`
* `\label{Rem:average case}`: `stochastic_shannon_error_expectation_and_variance`

## Formalization Notes

In `\label{Thm:errordata}`, the paper states
`‖f̃ - f‖_{C₀(ℝ)} < ε ((2/π) ln T + 5/4 + 1/(2T))` for arbitrary `T ∈ ℕ`, asserting
`(4/π) ln 2 + 2γ/π + (T + 2)/(π T(T + 1)) ≤ 5/4 + 1/(2T)`. Because
`(4/π) ln 2 + 2γ/π ≈ 1.2500093 > 5/4`, this holds for `1 ≤ T ≤ 19522` (proved here for
`1 ≤ T ≤ 19433` via `shannon_perturbation_paper_upper_bound_of_le`) but the proof step fails
for all `T ≥ 19523` (and `\label{eq:upper_bound}` fails for `T ≥ 19526`), as witnessed at
`T = 60000` by `counterexample_thm_errordata_upper_bound`.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2306_17594

private lemma sign_mul_self (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

private lemma shannonKernelAbsSum_nonneg (L : ℝ) (T : ℕ) (t : ℝ) :
    0 ≤ shannonKernelAbsSum L T t := by
  rw [shannonKernelAbsSum_apply]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma shannonKernelAbsSum_le_opNorm {L : ℝ} (hL : 0 < L) (T : ℕ) (t : ℝ) :
    shannonKernelAbsSum L T t ≤ ‖shannonSamplingOp L hL T‖ := by
  obtain ⟨hnorm, t₀, ht₀⟩ := norm_shannonSamplingOp hL T
  have hmax : ∀ s : ℝ, shannonKernelAbsSum L T s ≤ shannonKernelAbsSum L T t₀ := by
    intro s
    have hbdd : BddAbove (range (shannonKernelAbsSum L T)) := by
      refine ⟨2 * (T : ℝ) + 1, ?_⟩
      rintro _ ⟨u, rfl⟩
      rw [shannonKernelAbsSum_apply]
      calc ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), |Real.sinc (L * Real.pi * u - (k : ℝ) * Real.pi)|
          ≤ ∑ _k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ Real.abs_sinc_le_one _
        _ = 2 * (T : ℝ) + 1 := by
            rw [Finset.sum_const, Int.card_Icc, sub_neg_eq_add, nsmul_eq_mul, mul_one]
            have hcard : (T : ℤ) + 1 + (T : ℤ) = ((2 * T + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [hcard, Int.toNat_natCast]; push_cast; ring
    have hle := le_csSup hbdd (mem_range_self (f := shannonKernelAbsSum L T) s)
    linarith [hnorm, ht₀]
  linarith [hmax t]

/-! ### 3. Sharp Logarithmic Bounds on `‖S_T‖` -/

section NormBoundsHelpers

private lemma abs_sinc_pi_div_two_sub_int_mul_pi (k : ℤ) :
    |Real.sinc (Real.pi / 2 - (k : ℝ) * Real.pi)| = 2 / (Real.pi * |(2 * (k : ℝ) - 1)|) := by
  have hk_ne : (2 * (k : ℝ) - 1) ≠ 0 := by
    intro h0; have : (2 * k - 1 : ℤ) = 0 := by exact_mod_cast h0
    omega
  have hne : Real.pi / 2 - (k : ℝ) * Real.pi ≠ 0 := by
    intro h0; have : (2 * (k : ℝ) - 1) * Real.pi = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact hk_ne h
    · exact Real.pi_ne_zero h
  rw [Real.sinc_of_ne_zero hne, abs_div, Real.sin_pi_div_two_sub, Real.cos_int_mul_pi,
    abs_zpow, abs_neg, abs_one, one_zpow]
  have habs : |Real.pi / 2 - (k : ℝ) * Real.pi| = |(2 * (k : ℝ) - 1)| * (Real.pi / 2) := by
    have hrew : Real.pi / 2 - (k : ℝ) * Real.pi = -(2 * (k : ℝ) - 1) * (Real.pi / 2) := by ring
    rw [hrew, abs_mul, abs_neg, abs_of_pos (half_pos Real.pi_pos)]
  rw [habs]; field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hk_ne]

private lemma sum_Icc_int_insert_left {α : Type*} [AddCommMonoid α] {a b : ℤ} (hab : a ≤ b)
    (f : ℤ → α) : ∑ k ∈ Finset.Icc a b, f k = f a + ∑ k ∈ Finset.Icc (a + 1) b, f k := by
  have heq : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [heq, Finset.sum_insert (by simp)]

private lemma sum_Icc_int_insert_right {α : Type*} [AddCommMonoid α] {a b : ℤ} (hab : a ≤ b)
    (f : ℤ → α) : ∑ k ∈ Finset.Icc a b, f k = (∑ k ∈ Finset.Icc a (b - 1), f k) + f b := by
  have heq : Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
    ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [heq, Finset.sum_insert (by simp), add_comm]

private lemma sum_Icc_int_succ {α : Type*} [AddCommGroup α] (T : ℕ) (f : ℤ → α) :
    ∑ k ∈ Finset.Icc (-((T + 1 : ℕ) : ℤ)) ((T + 1 : ℕ) : ℤ), f k =
      f (-((T + 1 : ℕ) : ℤ)) + (∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), f k) +
        f ((T + 1 : ℕ) : ℤ) := by
  have hT : (0 : ℤ) ≤ (T : ℤ) := Nat.cast_nonneg T
  rw [sum_Icc_int_insert_right (by push_cast; omega),
    show ((T + 1 : ℕ) : ℤ) - 1 = (T : ℤ) by push_cast; omega,
    sum_Icc_int_insert_left (by push_cast; omega),
    show -((T + 1 : ℕ) : ℤ) + 1 = -(T : ℤ) by push_cast; omega]

private lemma quarter_sin_pi_mul_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 / 4) * Real.sin (Real.pi * x) ≤ x * (1 - x) := by
  rcases le_or_gt x (1 / 5) with hx_small | hx_mid
  · have hsin := Real.sin_le (mul_nonneg Real.pi_pos.le hx0)
    have hpi : Real.pi < 16 / 5 := by linarith [Real.pi_lt_d6]
    nlinarith
  · set u : ℝ := 1 / 2 - x; have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu3 : u ≤ 3 / 10 := by dsimp [u]; linarith
    let f : ℝ → ℝ := fun t ↦ 1 / 4 - t ^ 2 - (1 / 4) * Real.cos (Real.pi * t)
    have hderiv : ∀ t : ℝ, HasDerivAt f ((Real.pi / 4) * Real.sin (Real.pi * t) - 2 * t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) - s ^ 2) (0 - 2 * t) t := by
        simpa using (hasDerivAt_const t (1 / 4 : ℝ)).fun_sub (hasDerivAt_pow 2 t)
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * Real.cos (Real.pi * s))
          ((1 / 4 : ℝ) * (-Real.sin (Real.pi * t) * Real.pi)) t :=
        ((Real.hasDerivAt_cos (Real.pi * t)).comp t
          (by simpa using (hasDerivAt_id t).const_mul Real.pi)).const_mul (1 / 4 : ℝ)
      convert h1.sub h2 using 1; ring
    have hmono : MonotoneOn f (Icc 0 (3 / 10)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (3 / 10))
        (by dsimp [f]; fun_prop) (fun t _ ↦ (hderiv t).hasDerivWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht; have ht0 : 0 ≤ t := ht.1.le; have ht3 : t ≤ 3 / 10 := ht.2.le
      have hsin := Real.sin_ge_sub_cube (mul_nonneg Real.pi_pos.le ht0)
      have hpi_gt : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
      have hpi_lt : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d6]
      have hpit0 : 0 ≤ Real.pi * t := mul_nonneg Real.pi_pos.le ht0
      have hpit3 : Real.pi * t ≤ (31416 / 10000 : ℝ) * (3 / 10) := by nlinarith
      have hcube : (Real.pi * t) ^ 3 ≤ Real.pi * t * ((31416 / 10000 : ℝ) * (3 / 10)) ^ 2 := by
        rw [show (Real.pi * t) ^ 3 = (Real.pi * t) * (Real.pi * t) ^ 2 by ring]; gcongr
      have hpit_lb : (31415 / 10000 : ℝ) * t ≤ Real.pi * t := by nlinarith
      nlinarith
    have hfu : 0 ≤ f u := by
      have hf0 : f 0 = 0 := by simp [f]
      linarith [hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu3⟩ hu0]
    have hsin : Real.sin (Real.pi * x) = Real.cos (Real.pi * u) := by
      rw [show Real.pi * x = Real.pi / 2 - Real.pi * u by dsimp [u]; ring, Real.sin_pi_div_two_sub]
    have hsq : x * (1 - x) = 1 / 4 - u ^ 2 := by dsimp [u]; ring
    dsimp [f] at hfu; linarith

private lemma quarter_sin_pi_mul_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 / 4) * Real.sin (Real.pi * x) ≤ x * (1 - x) := by
  rcases le_or_gt x (1 / 2) with hx | hx
  · exact quarter_sin_pi_mul_le_half hx0 hx
  · have hsin : Real.sin (Real.pi * x) = Real.sin (Real.pi * (1 - x)) := by
      rw [show Real.pi * x = Real.pi - Real.pi * (1 - x) by ring, Real.sin_pi_sub]
    rw [hsin, show x * (1 - x) = (1 - x) * (1 - (1 - x)) by ring]
    exact quarter_sin_pi_mul_le_half (by linarith) (by linarith)

private lemma shannonKernelAbsSum_even (L : ℝ) (T : ℕ) (t : ℝ) :
    shannonKernelAbsSum L T (-t) = shannonKernelAbsSum L T t := by
  rw [shannonKernelAbsSum_apply, shannonKernelAbsSum_apply]
  refine Finset.sum_bij (fun k _ ↦ -k)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hk).2],
      by linarith [(Finset.mem_Icc.mp hk).1]⟩)
    (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun k hk ↦ ⟨-k, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hk).2],
      by linarith [(Finset.mem_Icc.mp hk).1]⟩, neg_neg k⟩)
    fun k _ ↦ ?_
  rw [show L * Real.pi * -t - (k : ℝ) * Real.pi = -(L * Real.pi * t - ((-k : ℤ) : ℝ) * Real.pi) by
    push_cast; ring, Real.sinc_neg]

private lemma abs_sinc_pi_mul_add_int_mul_pi {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (m : ℤ) :
    |Real.sinc (Real.pi * x + (m : ℝ) * Real.pi)| =
      Real.sin (Real.pi * x) / (Real.pi * |x + (m : ℝ)|) := by
  have hxm_ne : x + (m : ℝ) ≠ 0 := by
    intro h0
    have hm1 : (-1 : ℤ) < m := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
    have hm0 : m < (0 : ℤ) := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
    omega
  have hne : Real.pi * x + (m : ℝ) * Real.pi ≠ 0 := by
    rw [show Real.pi * x + (m : ℝ) * Real.pi = Real.pi * (x + (m : ℝ)) by ring]
    exact mul_ne_zero Real.pi_ne_zero hxm_ne
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0)
      (mul_lt_of_lt_one_right Real.pi_pos hx1)
  rw [Real.sinc_of_ne_zero hne, abs_div, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg,
    abs_one, one_zpow, one_mul, abs_of_pos hsin_pos,
    show |Real.pi * x + (m : ℝ) * Real.pi| = Real.pi * |x + (m : ℝ)| by
      rw [show Real.pi * x + (m : ℝ) * Real.pi = Real.pi * (x + (m : ℝ)) by ring,
        abs_mul, abs_of_pos Real.pi_pos]]

private lemma shannonKernelAbsSum_shift_le {L : ℝ} (hL : 0 < L) {T : ℕ} (hT : 1 ≤ T)
    (n : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / L) :
    shannonKernelAbsSum L T ((n : ℝ) / L + t) ≤ shannonKernelAbsSum L T t := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine le_trans ?_ ih
    rw [shannonKernelAbsSum_apply, shannonKernelAbsSum_apply]
    set x : ℝ := L * t
    have hx0 : 0 < x := mul_pos hL ht0
    have hx1 : x < 1 := by
      have := mul_lt_mul_of_pos_left ht1 hL; rwa [mul_one_div_cancel hL.ne'] at this
    have hsin_pos : 0 < Real.sin (Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0)
        (mul_lt_of_lt_one_right Real.pi_pos hx1)
    have hterm : ∀ (m : ℕ) (k : ℤ),
        |Real.sinc (L * Real.pi * ((m : ℝ) / L + t) - (k : ℝ) * Real.pi)| =
          (Real.sin (Real.pi * x) / Real.pi) * (1 / |x + (m : ℝ) - (k : ℝ)|) := by
      intro m k
      have harg : L * Real.pi * ((m : ℝ) / L + t) - (k : ℝ) * Real.pi =
          Real.pi * x + ((m : ℤ) - k : ℤ) * Real.pi := by
        dsimp [x]; push_cast; field_simp [hL.ne']; ring
      rw [harg, abs_sinc_pi_mul_add_int_mul_pi hx0 hx1]
      push_cast; field_simp [Real.pi_ne_zero]; congr 2; ring
    simp_rw [hterm]; rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hsin_pos.le Real.pi_pos.le)
    have hT' : (1 : ℤ) ≤ (T : ℤ) := Nat.one_le_cast.mpr hT
    have hshift :
        ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), (1 / |x + ((n + 1 : ℕ) : ℝ) - (k : ℝ)|) =
          ∑ k ∈ Finset.Icc (-(T : ℤ) - 1) ((T : ℤ) - 1), (1 / |x + (n : ℝ) - (k : ℝ)|) :=
      Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hk).1],
          by linarith [(Finset.mem_Icc.mp hk).2]⟩)
        (fun _ _ _ _ h ↦ sub_left_inj.mp h)
        (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hk).1],
          by linarith [(Finset.mem_Icc.mp hk).2]⟩, by ring⟩)
        fun k _ ↦ by congr 2; push_cast; ring
    rw [hshift]
    have hleft := sum_Icc_int_insert_right (by omega : -(T : ℤ) - 1 ≤ (T : ℤ))
      (fun k : ℤ ↦ 1 / |x + (n : ℝ) - (k : ℝ)|)
    have hright := sum_Icc_int_insert_left (by omega : -(T : ℤ) - 1 ≤ (T : ℤ))
      (fun k : ℤ ↦ 1 / |x + (n : ℝ) - (k : ℝ)|)
    rw [show -(T : ℤ) - 1 + 1 = -(T : ℤ) by ring] at hright
    push_cast at hleft hright
    have hdiff :
        1 / |x + (n : ℝ) - ((-(T : ℤ) - 1 : ℤ) : ℝ)| ≤ 1 / |x + (n : ℝ) - (T : ℝ)| := by
      refine one_div_le_one_div_of_le ?_ ?_
      · rw [abs_pos]; intro h0
        have hn1 : (T : ℤ) - 1 < (n : ℤ) := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
        have hn2 : (n : ℤ) < (T : ℤ) := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
        omega
      · push_cast
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
        have hrhs : |x + (n : ℝ) - (-(T : ℝ) - 1)| = x + (n : ℝ) + (T : ℝ) + 1 := by
          rw [show x + (n : ℝ) - (-(T : ℝ) - 1) = x + (n : ℝ) + (T : ℝ) + 1 by ring,
            abs_of_pos (by linarith)]
        rw [hrhs, abs_le]; exact ⟨by linarith, by linarith⟩
    push_cast at hdiff; linarith

private lemma shannonKernelAbsSum_unit_interval_decomp {L : ℝ} (hL : 0 < L) {T : ℕ} (hT : 1 ≤ T)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / L) :
    shannonKernelAbsSum L T t =
      (∑ k ∈ Finset.Icc 1 T, ((2 * (k : ℝ) - 1) / Real.pi) *
        (Real.sin (Real.pi * (L * t)) / (((k : ℝ) - 1) * (k : ℝ) + (L * t) * (1 - L * t)))) +
      Real.sin (Real.pi * (L * t)) / (Real.pi * ((T : ℝ) + L * t)) := by
  set x : ℝ := L * t; have hx0 : 0 < x := mul_pos hL ht0
  have hx1 : x < 1 := by
    have := mul_lt_mul_of_pos_left ht1 hL; rwa [mul_one_div_cancel hL.ne'] at this
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsinc_pos_idx : ∀ k : ℕ, 1 ≤ k →
      |Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi)| =
        Real.sin (Real.pi * x) / (Real.pi * ((k : ℝ) - x)) := by
    intro k hk; have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    rw [show L * Real.pi * t - (k : ℝ) * Real.pi = Real.pi * x + (-(k : ℤ) : ℤ) * Real.pi by
        dsimp [x]; push_cast; ring, abs_sinc_pi_mul_add_int_mul_pi hx0 hx1]
    push_cast; rw [show x + -(k : ℝ) = -((k : ℝ) - x) by ring, abs_neg, abs_of_pos (by linarith)]
  have hsinc_nonpos_idx : ∀ k : ℕ,
      |Real.sinc (L * Real.pi * t + (k : ℝ) * Real.pi)| =
        Real.sin (Real.pi * x) / (Real.pi * ((k : ℝ) + x)) := by
    intro k; have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [show L * Real.pi * t + (k : ℝ) * Real.pi = Real.pi * x + (k : ℤ) * Real.pi by
        dsimp [x]; push_cast; ring, abs_sinc_pi_mul_add_int_mul_pi hx0 hx1]
    push_cast; rw [add_comm x, abs_of_pos (by linarith)]
  induction T, hT using Nat.le_induction with
  | base =>
    rw [shannonKernelAbsSum_apply, sum_Icc_int_succ 0]
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, zero_add,
      Nat.cast_one, Int.cast_neg, Int.cast_one, neg_mul, sub_neg_eq_add, Int.cast_zero]
    rw [show L * Real.pi * t - 1 * Real.pi = L * Real.pi * t - ((1 : ℕ) : ℝ) * Real.pi by simp,
      hsinc_pos_idx 1 le_rfl,
      show L * Real.pi * t + 1 * Real.pi = L * Real.pi * t + ((1 : ℕ) : ℝ) * Real.pi by simp,
      hsinc_nonpos_idx 1,
      show L * Real.pi * t - 0 * Real.pi = L * Real.pi * t + ((0 : ℕ) : ℝ) * Real.pi by simp,
      hsinc_nonpos_idx 0]
    simp only [Nat.cast_one, Nat.cast_zero, zero_add]
    field_simp [hpi, hx0.ne', (by linarith : 1 - x ≠ 0)]; ring
  | succ T hT ih =>
    rw [shannonKernelAbsSum_apply, sum_Icc_int_succ T, ← shannonKernelAbsSum_apply, ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 T)]
    simp only [Int.cast_neg, Int.cast_natCast, neg_mul, sub_neg_eq_add]
    rw [hsinc_pos_idx (T + 1) (by omega), hsinc_nonpos_idx (T + 1)]
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
    rw [show ((T + 1 : ℕ) : ℝ) = (T : ℝ) + 1 by push_cast; ring,
      show ((T : ℝ) + 1 - 1) * ((T : ℝ) + 1) + x * (1 - x) =
        (T : ℝ) * ((T : ℝ) + 1) + x * (1 - x) by ring]
    field_simp [hpi, (by linarith : (T : ℝ) + x ≠ 0), (by linarith : (T : ℝ) + 1 - x ≠ 0),
      (by linarith : (T : ℝ) + 1 + x ≠ 0),
      (by nlinarith : (T : ℝ) * ((T : ℝ) + 1) + x * (1 - x) ≠ 0)]; ring

end NormBoundsHelpers

/-- **Midpoint evaluation `s_T(1 / (2L))`**: for `0 < L` and `1 ≤ T`,
`s_T(1 / (2L)) = (4 / π) ∑_{k = 1}^{T} 1 / (2k - 1) + 2 / (π (2T + 1))`. -/
theorem shannonKernelAbsSum_half_inv_L {L : ℝ} (hL : 0 < L) {T : ℕ} (hT : 1 ≤ T) :
    shannonKernelAbsSum L T (1 / (2 * L)) =
      (4 / Real.pi) * (∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / (2 * (k : ℝ) - 1)) +
        2 / (Real.pi * (2 * (T : ℝ) + 1)) := by
  have harg : ∀ k : ℤ,
      L * Real.pi * (1 / (2 * L)) - (k : ℝ) * Real.pi = Real.pi / 2 - (k : ℝ) * Real.pi := by
    intro k; field_simp [hL.ne']
  induction T, hT using Nat.le_induction with
  | base =>
    rw [shannonKernelAbsSum_apply, sum_Icc_int_succ 0]
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, zero_add,
      Nat.cast_one]
    simp_rw [harg, abs_sinc_pi_div_two_sub_int_mul_pi]; norm_num; field_simp [Real.pi_ne_zero]; ring
  | succ T hT ih =>
    rw [shannonKernelAbsSum_apply, sum_Icc_int_succ T]
    simp_rw [harg, abs_sinc_pi_div_two_sub_int_mul_pi]
    have ih' :
        ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), 2 / (Real.pi * |2 * (k : ℝ) - 1|) =
          (4 / Real.pi) * (∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / (2 * (k : ℝ) - 1)) +
            2 / (Real.pi * (2 * (T : ℝ) + 1)) := by
      simpa only [shannonKernelAbsSum_apply, harg, abs_sinc_pi_div_two_sub_int_mul_pi] using ih
    rw [ih', Finset.sum_Icc_succ_top (Nat.le_add_left 1 T)]; push_cast
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
    rw [show 2 * (-((T : ℝ) + 1)) - 1 = -(2 * (T : ℝ) + 3) by ring, abs_neg,
      abs_of_pos (by linarith), show 2 * ((T : ℝ) + 1) - 1 = 2 * (T : ℝ) + 1 by ring,
      abs_of_pos (by linarith)]
    field_simp [Real.pi_ne_zero, (by linarith : 2 * (T : ℝ) + 1 ≠ 0),
      (by linarith : 2 * (T : ℝ) + 3 ≠ 0)]; ring

/-- **Sharp odd-harmonic bounds on `‖S_T‖`**: for `0 < L` and `1 ≤ T`,
`(4 / π) ∑_{k = 1}^{T} 1 / (2k - 1) < ‖S_T‖ < (4 / π) ∑_{k = 1}^{T} 1 / (2k - 1) + 1 / (π T)`. -/
theorem norm_shannonSamplingOp_sum_bounds {L : ℝ} (hL : 0 < L) {T : ℕ} (hT : 1 ≤ T) :
    (4 / Real.pi) * (∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / (2 * (k : ℝ) - 1)) <
      ‖shannonSamplingOp L hL T‖ ∧
    ‖shannonSamplingOp L hL T‖ <
      (4 / Real.pi) * (∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / (2 * (k : ℝ) - 1)) +
        1 / (Real.pi * (T : ℝ)) := by
  obtain ⟨_, t₀, ht₀_eq⟩ := norm_shannonSamplingOp hL T
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  refine ⟨?_, ?_⟩
  · have hhalf := shannonKernelAbsSum_half_inv_L hL hT
    have hle := shannonKernelAbsSum_le_opNorm hL T (1 / (2 * L))
    have hpos : 0 < 2 / (Real.pi * (2 * (T : ℝ) + 1)) := by positivity
    linarith
  · rw [ht₀_eq]
    suffices hnonneg : ∀ t : ℝ, 0 ≤ t →
        shannonKernelAbsSum L T t <
          (4 / Real.pi) * (∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / (2 * (k : ℝ) - 1)) +
            1 / (Real.pi * (T : ℝ)) by
      rcases le_or_gt 0 t₀ with ht₀_pos | ht₀_neg
      · exact hnonneg t₀ ht₀_pos
      · rw [← shannonKernelAbsSum_even L T t₀]; exact hnonneg (-t₀) (by linarith)
    intro t ht0; set n : ℕ := ⌊L * t⌋₊; set s : ℝ := t - (n : ℝ) / L
    have hs0 : 0 ≤ s := by
      dsimp [s]; rw [sub_nonneg, div_le_iff₀ hL, mul_comm]
      exact Nat.floor_le (mul_nonneg hL.le ht0)
    have hs1 : s < 1 / L := by
      dsimp [s]; rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hL, mul_comm]
      have := Nat.lt_floor_add_one (L * t); dsimp [n]; linarith
    rw [show t = (n : ℝ) / L + s by dsimp [s]; ring]
    rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
    · rw [← hs_zero, add_zero]
      have hgrid : shannonKernelAbsSum L T ((n : ℝ) / L) ≤ 1 := by
        rw [shannonKernelAbsSum_apply]
        calc ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
                |Real.sinc (L * Real.pi * ((n : ℝ) / L) - (k : ℝ) * Real.pi)|
            ≤ ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), (if k = (n : ℤ) then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [show L * Real.pi * ((n : ℝ) / L) - (k : ℝ) * Real.pi =
                (((n : ℤ) - k : ℤ) : ℝ) * Real.pi by push_cast; field_simp [hL.ne']]
              split_ifs with hkn
              · subst hkn; simp
              · have hne : (((n : ℤ) - k : ℤ) : ℝ) * Real.pi ≠ 0 :=
                  mul_ne_zero (by exact_mod_cast sub_ne_zero.mpr (Ne.symm hkn)) Real.pi_ne_zero
                rw [Real.sinc_of_ne_zero hne, Real.sin_int_mul_pi]; simp
          _ ≤ 1 := by simp [Finset.sum_ite_eq']; split_ifs <;> norm_num
      have hsum_ge : (1 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / (2 * (k : ℝ) - 1) := by
        calc (1 : ℝ) = (1 : ℝ) / (2 * ((1 : ℕ) : ℝ) - 1) := by norm_num
          _ ≤ ∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / (2 * (k : ℝ) - 1) :=
            Finset.single_le_sum (f := fun k : ℕ ↦ (1 : ℝ) / (2 * (k : ℝ) - 1))
              (fun k hk ↦ div_nonneg zero_le_one
                (by have := Nat.one_le_cast (α := ℝ).mpr (Finset.mem_Icc.mp hk).1; linarith))
              (Finset.left_mem_Icc.mpr hT)
      have hfour_pi : (1 : ℝ) < 4 / Real.pi := (one_lt_div Real.pi_pos).mpr Real.pi_lt_four
      have hrem : 0 < 1 / (Real.pi * (T : ℝ)) := by positivity
      nlinarith
    · refine (shannonKernelAbsSum_shift_le hL hT n hs_pos hs1).trans_lt ?_
      rw [shannonKernelAbsSum_unit_interval_decomp hL hT hs_pos hs1]
      set x : ℝ := L * s; have hx0 : 0 < x := mul_pos hL hs_pos
      have hx1 : x < 1 := by
        have := mul_lt_mul_of_pos_left hs1 hL; rwa [mul_one_div_cancel hL.ne'] at this
      have hsum_bound :
          ∑ k ∈ Finset.Icc 1 T, ((2 * (k : ℝ) - 1) / Real.pi) *
            (Real.sin (Real.pi * x) / (((k : ℝ) - 1) * (k : ℝ) + x * (1 - x))) ≤
            (4 / Real.pi) * (∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / (2 * (k : ℝ) - 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
        have hk0 : 0 ≤ ((k : ℝ) - 1) * (k : ℝ) := by positivity
        have hsin_le := quarter_sin_pi_mul_le hx0.le hx1.le
        have hsin_le1 := Real.sin_le_one (Real.pi * x)
        have hden1 : 0 < ((k : ℝ) - 1) * (k : ℝ) + x * (1 - x) := by nlinarith
        have hden2 : 0 < ((k : ℝ) - 1) * (k : ℝ) + 1 / 4 := by nlinarith
        have hfrac : Real.sin (Real.pi * x) / (((k : ℝ) - 1) * (k : ℝ) + x * (1 - x)) ≤
            1 / (((k : ℝ) - 1) * (k : ℝ) + 1 / 4) := by
          rw [div_le_div_iff₀ hden1 hden2, one_mul]; nlinarith
        have hcoeff_nn : 0 ≤ (2 * (k : ℝ) - 1) / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
        refine (mul_le_mul_of_nonneg_left hfrac hcoeff_nn).trans_eq ?_
        rw [show ((k : ℝ) - 1) * (k : ℝ) + 1 / 4 = (2 * (k : ℝ) - 1) ^ 2 / 4 by ring]
        field_simp [Real.pi_ne_zero, (by linarith : 2 * (k : ℝ) - 1 ≠ 0)]
      have hdenT : 0 < Real.pi * (T : ℝ) := by positivity
      have htail : Real.sin (Real.pi * x) / (Real.pi * ((T : ℝ) + x)) < 1 / (Real.pi * (T : ℝ)) :=
        (div_le_div_of_nonneg_right (Real.sin_le_one _) (by positivity)).trans_lt
          (one_div_lt_one_div_of_lt hdenT (by nlinarith [Real.pi_pos]))
      linarith

/-- **Odd harmonic sum identity**:
`∑_{k = 1}^{T} 1 / (2k - 1) = H_{2T} - (1 / 2) H_T`. -/
theorem sum_odd_inv_eq_harmonic (T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / (2 * (k : ℝ) - 1) =
      (harmonic (2 * T) : ℝ) - (1 / 2) * (harmonic T : ℝ) := by
  induction T with
  | zero => simp [harmonic_zero]
  | succ T ih =>
    have h2T : 2 * (T + 1) = (2 * T + 1) + 1 := by omega
    have h2T1 : 2 * ((T + 1 : ℕ) : ℝ) - 1 = 2 * (T : ℝ) + 1 := by push_cast; ring
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 T), ih, h2T, h2T1,
      harmonic_succ (2 * T + 1), harmonic_succ (2 * T), harmonic_succ T]
    push_cast
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    field_simp [(by linarith : (T : ℝ) + 1 ≠ 0), (by linarith : 2 * (T : ℝ) + 2 ≠ 0),
      (by linarith : 2 * (T : ℝ) + 1 ≠ 0)]; ring

/-- **Sharp Euler–Mascheroni bracket**: for every `1 ≤ T`,
`1 / (2T + 2) < H_T - ln T - γ < 1 / (2T)`. -/
theorem harmonic_sub_log_sub_eulerMascheroni_bounds {T : ℕ} (hT : 1 ≤ T) :
    1 / (2 * (T : ℝ) + 2) <
      (harmonic T : ℝ) - Real.log (T : ℝ) - Real.eulerMascheroniConstant ∧
    (harmonic T : ℝ) - Real.log (T : ℝ) - Real.eulerMascheroniConstant <
      1 / (2 * (T : ℝ)) := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hlow_dt := Real.one_div_24_mul_sq_succ_lt_deTempleSeq_sub_eulerMascheroniConstant T
  have hhigh_dt := Real.deTempleSeq_sub_eulerMascheroniConstant_lt_one_div_24_mul_sq hT
  rw [Real.deTempleSeq_apply] at hlow_dt hhigh_dt
  have hlog_eq : Real.log ((T : ℝ) + 1 / 2) - Real.log (T : ℝ) =
      Real.log (1 + 1 / (2 * (T : ℝ))) := by
    rw [← Real.log_div (by linarith) (by linarith)]; congr 1
    field_simp [show (T : ℝ) ≠ 0 by linarith]
  refine ⟨?_, ?_⟩
  · have hlog_lb : 1 / (2 * (T : ℝ) + 1) ≤ Real.log (1 + 1 / (2 * (T : ℝ))) := by
      have h := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (2 * (T : ℝ)))
      have hd1 : 2 * (T : ℝ) + 1 ≠ 0 := by linarith
      rw [show (1 + 1 / (2 * (T : ℝ)))⁻¹ = (2 * (T : ℝ)) / (2 * (T : ℝ) + 1) by
        field_simp [hd1, (by linarith : 2 * (T : ℝ) ≠ 0)]] at h
      have halg : 1 / (2 * (T : ℝ) + 1) = 1 - (2 * (T : ℝ)) / (2 * (T : ℝ) + 1) := by
        field_simp [hd1]; ring
      linarith
    have hstep := one_div_lt_one_div_of_lt (by linarith : (0 : ℝ) < 2 * (T : ℝ) + 1)
      (by linarith : 2 * (T : ℝ) + 1 < 2 * (T : ℝ) + 2)
    have hdt_pos : 0 < 1 / (24 * ((T : ℝ) + 1) ^ 2) := by positivity
    linarith
  · set u : ℝ := 1 / (4 * (T : ℝ) + 1); have hu0 : 0 < u := by dsimp [u]; positivity
    have hu1 : u < 1 := by dsimp [u]; rw [div_lt_one (by linarith)]; linarith
    have hratio : 1 + 1 / (2 * (T : ℝ)) = (1 + u) / (1 - u) := by
      dsimp [u]; field_simp [(by linarith : 2 * (T : ℝ) ≠ 0),
        (by linarith : 4 * (T : ℝ) + 1 ≠ 0)]; ring
    have hlog_ub :
        Real.log (1 + 1 / (2 * (T : ℝ))) < 1 / (2 * (T : ℝ)) - 1 / (24 * (T : ℝ) ^ 2) := by
      rw [hratio]
      have hs := Real.hasSum_log_sub_log_of_abs_lt_one (by rw [abs_of_pos hu0]; exact hu1)
      rw [← Real.log_div (by linarith) (by linarith), ← hs.tsum_eq] at *
      have hu2 : u ^ 2 < 1 := by nlinarith
      have hgeom : HasSum (fun j : ℕ ↦ (2 * u) * (u ^ 2) ^ j) (2 * u / (1 - u ^ 2)) := by
        simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one (sq_nonneg u) hu2).mul_left (2 * u)
      have hle_geom :
          ∑' j : ℕ, 2 * (1 / (2 * (j : ℝ) + 1)) * u ^ (2 * j + 1) ≤ 2 * u / (1 - u ^ 2) := by
        rw [← hgeom.tsum_eq]; refine hs.summable.tsum_le_tsum (fun j ↦ ?_) hgeom.summable
        have hpow : u ^ (2 * j + 1) = u * (u ^ 2) ^ j := by rw [pow_succ', ← pow_mul, mul_comm 2 j]
        have hcoeff : 2 * (1 / (2 * (j : ℝ) + 1)) ≤ 2 := by
          have := one_div_le_one_div_of_le zero_lt_one
            (by linarith [Nat.cast_nonneg (α := ℝ) j] : (1 : ℝ) ≤ 2 * (j : ℝ) + 1); linarith
        rw [hpow]; calc 2 * (1 / (2 * (j : ℝ) + 1)) * (u * (u ^ 2) ^ j)
            ≤ 2 * (u * (u ^ 2) ^ j) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
          _ = 2 * u * (u ^ 2) ^ j := by ring
      have hsimp : 2 * u / (1 - u ^ 2) = (4 * (T : ℝ) + 1) / (4 * (T : ℝ) * (2 * (T : ℝ) + 1)) := by
        dsimp [u]; have hd1 : 4 * (T : ℝ) + 1 ≠ 0 := by linarith
        have hd2 : 4 * (T : ℝ) * (2 * (T : ℝ) + 1) ≠ 0 := by positivity
        rw [div_eq_div_iff (by nlinarith [sq_pos_of_ne_zero hd1]) hd2]
        calc 2 * (1 / (4 * (T : ℝ) + 1)) * (4 * (T : ℝ) * (2 * (T : ℝ) + 1))
            = (8 * (T : ℝ) * (2 * (T : ℝ) + 1)) / (4 * (T : ℝ) + 1) := by ring
          _ = (4 * (T : ℝ) + 1) * (1 - (1 / (4 * (T : ℝ) + 1)) ^ 2) := by field_simp [hd1]; ring
      have hquad : (4 * (T : ℝ) + 1) / (4 * (T : ℝ) * (2 * (T : ℝ) + 1)) <
          1 / (2 * (T : ℝ)) - 1 / (24 * (T : ℝ) ^ 2) := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    linarith

private lemma odd_harmonic_sub_log_bounds {T : ℕ} (hT : 1 ≤ T) :
    (1 / 2) * Real.log (T : ℝ) + Real.log 2 + (1 / 2) * Real.eulerMascheroniConstant -
        1 / (4 * (T : ℝ) * (2 * (T : ℝ) + 1)) <
      (harmonic (2 * T) : ℝ) - (1 / 2) * (harmonic T : ℝ) ∧
    (harmonic (2 * T) : ℝ) - (1 / 2) * (harmonic T : ℝ) <
      (1 / 2) * Real.log (T : ℝ) + Real.log 2 + (1 / 2) * Real.eulerMascheroniConstant +
        1 / (4 * (T : ℝ) * ((T : ℝ) + 1)) := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  obtain ⟨hT_lb, hT_ub⟩ := harmonic_sub_log_sub_eulerMascheroni_bounds hT
  obtain ⟨h2T_lb, h2T_ub⟩ :=
    harmonic_sub_log_sub_eulerMascheroni_bounds (by omega : 1 ≤ 2 * T)
  have hlog2T : Real.log ((2 * T : ℕ) : ℝ) = Real.log 2 + Real.log (T : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by linarith)]
  have h2T_cast : ((2 * T : ℕ) : ℝ) = 2 * (T : ℝ) := by push_cast; ring
  rw [hlog2T, h2T_cast] at h2T_lb h2T_ub; refine ⟨?_, ?_⟩
  · have halg : 1 / (2 * (2 * (T : ℝ)) + 2) - (1 / 2) * (1 / (2 * (T : ℝ))) =
        -(1 / (4 * (T : ℝ) * (2 * (T : ℝ) + 1))) := by
      field_simp [(by linarith : 4 * (T : ℝ) + 2 ≠ 0), (by linarith : 2 * (T : ℝ) ≠ 0),
        (by positivity : 4 * (T : ℝ) * (2 * (T : ℝ) + 1) ≠ 0)]; ring
    linarith
  · have halg : 1 / (2 * (2 * (T : ℝ))) - (1 / 2) * (1 / (2 * (T : ℝ) + 2)) =
        1 / (4 * (T : ℝ) * ((T : ℝ) + 1)) := by
      field_simp [(by linarith : 4 * (T : ℝ) ≠ 0), (by linarith : 2 * (T : ℝ) + 2 ≠ 0),
        (by positivity : 4 * (T : ℝ) * ((T : ℝ) + 1) ≠ 0)]; ring
    linarith

/-- **Sharp logarithmic operator norm bounds**: for all `0 < L` and `1 ≤ T`,
`(2/π)[ln T + 2 ln 2 + γ] - 1/(π T(2T + 1)) < ‖S_T‖` and
`‖S_T‖ < (2/π)[ln T + 2 ln 2 + γ] + (T + 2)/(π T(T + 1))`. -/
theorem norm_shannonSamplingOp_log_bounds {L : ℝ} (hL : 0 < L) {T : ℕ} (hT : 1 ≤ T) :
    (2 / Real.pi) * (Real.log (T : ℝ) + 2 * Real.log 2 + Real.eulerMascheroniConstant) -
      1 / (Real.pi * (T : ℝ) * (2 * (T : ℝ) + 1)) < ‖shannonSamplingOp L hL T‖ ∧
    ‖shannonSamplingOp L hL T‖ <
      (2 / Real.pi) * (Real.log (T : ℝ) + 2 * Real.log 2 + Real.eulerMascheroniConstant) +
        ((T : ℝ) + 2) / (Real.pi * (T : ℝ) * ((T : ℝ) + 1)) := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  obtain ⟨hsum_lb, hsum_ub⟩ := norm_shannonSamplingOp_sum_bounds hL hT
  rw [sum_odd_inv_eq_harmonic] at hsum_lb hsum_ub
  obtain ⟨hodd_lb, hodd_ub⟩ := odd_harmonic_sub_log_bounds hT
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; refine ⟨?_, ?_⟩
  · have hmul := mul_lt_mul_of_pos_left hodd_lb (by positivity : (0 : ℝ) < 4 / Real.pi)
    have hrew : (4 / Real.pi) * ((1 / 2) * Real.log (T : ℝ) + Real.log 2 +
          (1 / 2) * Real.eulerMascheroniConstant - 1 / (4 * (T : ℝ) * (2 * (T : ℝ) + 1))) =
        (2 / Real.pi) * (Real.log (T : ℝ) + 2 * Real.log 2 + Real.eulerMascheroniConstant) -
          1 / (Real.pi * (T : ℝ) * (2 * (T : ℝ) + 1)) := by
      field_simp [hpi, (by positivity : 4 * (T : ℝ) * (2 * (T : ℝ) + 1) ≠ 0),
        (by positivity : Real.pi * (T : ℝ) * (2 * (T : ℝ) + 1) ≠ 0)]; ring
    linarith
  · have hmul := mul_lt_mul_of_pos_left hodd_ub (by positivity : (0 : ℝ) < 4 / Real.pi)
    have hrew : (4 / Real.pi) * ((1 / 2) * Real.log (T : ℝ) + Real.log 2 +
          (1 / 2) * Real.eulerMascheroniConstant + 1 / (4 * (T : ℝ) * ((T : ℝ) + 1))) +
        1 / (Real.pi * (T : ℝ)) =
        (2 / Real.pi) * (Real.log (T : ℝ) + 2 * Real.log 2 + Real.eulerMascheroniConstant) +
          ((T : ℝ) + 2) / (Real.pi * (T : ℝ) * ((T : ℝ) + 1)) := by
      field_simp [hpi, (by positivity : 4 * (T : ℝ) * ((T : ℝ) + 1) ≠ 0),
        (by positivity : Real.pi * (T : ℝ) ≠ 0),
        (by positivity : Real.pi * (T : ℝ) * ((T : ℝ) + 1) ≠ 0)]; ring
    linarith

/-- **Asymptotic logarithmic growth of `‖S_T‖` (`\label{sec:Shannon}`, line 517)**:
`lim_{T → ∞} (‖S_T‖ - (2/π) ln T) = (4/π) ln 2 + 2γ/π`. -/
theorem tendsto_norm_shannonSamplingOp_sub_log {L : ℝ} (hL : 0 < L) :
    Tendsto (fun T : ℕ ↦ ‖shannonSamplingOp L hL T‖ - (2 / Real.pi) * Real.log (T : ℝ))
      atTop (𝓝 ((4 / Real.pi) * Real.log 2 + 2 * Real.eulerMascheroniConstant / Real.pi)) := by
  set c : ℝ := (4 / Real.pi) * Real.log 2 + 2 * Real.eulerMascheroniConstant / Real.pi
  have hc_rew : ∀ T : ℕ, (2 / Real.pi) * (Real.log (T : ℝ) + 2 * Real.log 2 +
      Real.eulerMascheroniConstant) - (2 / Real.pi) * Real.log (T : ℝ) = c := fun _ ↦ by
    dsimp [c]; ring
  have h1div : Tendsto (fun T : ℕ ↦ (1 : ℝ) / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2div : Tendsto (fun T : ℕ ↦ (2 : ℝ) / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_lower : Tendsto (fun T : ℕ ↦ c - 1 / (Real.pi * (T : ℝ) * (2 * (T : ℝ) + 1)))
      atTop (𝓝 c) := by
    have h0 : Tendsto (fun T : ℕ ↦ 1 / (Real.pi * (T : ℝ) * (2 * (T : ℝ) + 1))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1div
        (.of_forall fun _ ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc (T : ℝ) = 1 * (T : ℝ) * 1 := by ring
        _ ≤ Real.pi * (T : ℝ) * (2 * (T : ℝ) + 1) := by gcongr <;> linarith
    simpa using tendsto_const_nhds.sub h0
  have h_upper : Tendsto (fun T : ℕ ↦ c + ((T : ℝ) + 2) / (Real.pi * (T : ℝ) * ((T : ℝ) + 1)))
      atTop (𝓝 c) := by
    have h0 : Tendsto (fun T : ℕ ↦ ((T : ℝ) + 2) / (Real.pi * (T : ℝ) * ((T : ℝ) + 1)))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2div
        (.of_forall fun _ ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc ((T : ℝ) + 2) * (T : ℝ) ≤ (2 * ((T : ℝ) + 1)) * (T : ℝ) := by gcongr; linarith
        _ = 2 * (1 * (T : ℝ) * ((T : ℝ) + 1)) := by ring
        _ ≤ 2 * (Real.pi * (T : ℝ) * ((T : ℝ) + 1)) := by gcongr; linarith
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower h_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with T hT
    linarith [(norm_shannonSamplingOp_log_bounds hL hT).1, hc_rew T]
  · filter_upwards [eventually_ge_atTop 1] with T hT
    linarith [(norm_shannonSamplingOp_log_bounds hL hT).2, hc_rew T]

/-! ### 4. Banach–Steinhaus Divergence on `C₀(ℝ, ℂ)` (`\label{sec:Shannon}` Remark) -/

/-- **Banach–Steinhaus divergence remark (`\label{sec:Shannon}`, lines 523–537)**: because
`‖S_T‖ → ∞` as `T → ∞`, there exists `f ∈ C₀(ℝ, ℂ)` whose truncated Shannon sampling sums
`S_T f` do not converge in `C₀(ℝ, ℂ)`. -/
theorem exists_zeroAtInfty_not_tendsto_shannonSamplingOp {L : ℝ} (hL : 0 < L) :
    ∃ f : C₀(ℝ, ℂ), ¬ ∃ g : C₀(ℝ, ℂ),
      Tendsto (fun T : ℕ ↦ shannonSamplingOp L hL T f) atTop (𝓝 g) := by
  by_contra h_all; push Not at h_all
  have hpt : ∀ f : C₀(ℝ, ℂ), ∃ C : ℝ, ∀ T : ℕ, ‖shannonSamplingOp L hL T f‖ ≤ C := by
    intro f; obtain ⟨g, hg⟩ := h_all f; obtain ⟨C, hC⟩ := hg.norm.bddAbove_range
    exact ⟨C, fun T ↦ hC ⟨T, rfl⟩⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  have hlog : Tendsto (fun T : ℕ ↦ (2 / Real.pi) * Real.log (T : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity : (0 : ℝ) < 2 / Real.pi)
  have hnorm_atTop : Tendsto (fun T : ℕ ↦ ‖shannonSamplingOp L hL T‖) atTop atTop :=
    (hlog.atTop_add (tendsto_norm_shannonSamplingOp_sub_log hL)).congr fun T ↦ by ring
  obtain ⟨T, hT⟩ := (hnorm_atTop.eventually_gt_atTop C').exists; linarith [hC' T]

/-! ### 5. Perturbation Bounds and Erratum Counterexample -/

section NumericalConstants

private lemma log_five_gt_d9 : (160943791 / 100000000 : ℝ) < Real.log 5 := by
  have hbound := Real.abs_log_sub_add_sum_range_le (by norm_num : |(1 / 5 : ℝ)| < 1) 12
  rw [show |(1 / 5 : ℝ)| = (1 / 5 : ℝ) by norm_num] at hbound
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hbound; norm_num at hbound
  have hlog_4_5 : Real.log (4 / 5 : ℝ) < -(22314355 / 100000000 : ℝ) := by
    linarith [(abs_le.mp hbound).2]
  have h5_eq : Real.log 5 = 2 * Real.log 2 - Real.log (4 / 5 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have hlog2 : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

private lemma eulerMascheroniConstant_lt_57721568 :
    Real.eulerMascheroniConstant < (57721568 / 100000000 : ℝ) := by
  have h := Real.one_div_24_mul_sq_succ_lt_deTempleSeq_sub_eulerMascheroniConstant 312
  rw [Real.deTempleSeq_apply, show ((312 : ℕ) : ℝ) + 1 / 2 = 5 ^ 4 / 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [harmonic] at h; have hlog5 := log_five_gt_d9
  have hlog2 : Real.log 2 < (6931471808 / 10000000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  linarith

private lemma gamma_term_gt_five_fourths_plus_120000 :
    (5 / 4 : ℝ) + 1 / 120000 <
      (4 / Real.pi) * Real.log 2 + 2 * Real.eulerMascheroniConstant / Real.pi := by
  have hlog2 : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hgamma : (577215 / 1000000 : ℝ) < Real.eulerMascheroniConstant :=
    Real.eulerMascheroniConstant_gt_d6
  have hpi_lt : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  rw [div_mul_eq_mul_div, ← add_div, lt_div_iff₀ Real.pi_pos]; nlinarith

end NumericalConstants

/-- **Repaired universal worst-case perturbation bound**: for all
`0 < L`, `1 ≤ T`, `0 < ε`, and `‖ε_k‖ ≤ ε` (`|k| ≤ T`),
`‖f̃(t) - f(t)‖ < ε ((2/π)[ln T + 2 ln 2 + γ] + (T + 2)/(π T(T + 1)))`. -/
theorem shannon_perturbation_repaired_upper_bound {L : ℝ} (hL : 0 < L) {T : ℕ} (hT : 1 ≤ T)
    {ε : ℝ} (hε : 0 < ε) {ε_seq : ℤ → ℂ}
    (hε_bound : ∀ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ‖ε_seq k‖ ≤ ε) (t : ℝ) :
    ‖perturbedShannonCorrection L T ε_seq t‖ <
      ε * ((2 / Real.pi) * (Real.log (T : ℝ) + 2 * Real.log 2 + Real.eulerMascheroniConstant) +
        ((T : ℝ) + 2) / (Real.pi * (T : ℝ) * ((T : ℝ) + 1))) := by
  have hcorr_le : ‖perturbedShannonCorrection L T ε_seq t‖ ≤ ε * shannonKernelAbsSum L T t := by
    rw [perturbedShannonCorrection_apply, shannonKernelAbsSum_apply, Finset.mul_sum]
    calc ‖∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
            ε_seq k * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ)‖
        ≤ ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
            ‖ε_seq k * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
            ε * |Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi)| := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr; exact hε_bound k hk
  have hlt := lt_of_le_of_lt (shannonKernelAbsSum_le_opNorm hL T t)
    (norm_shannonSamplingOp_log_bounds hL hT).2
  exact hcorr_le.trans_lt (mul_lt_mul_of_pos_left hlt hε)

/-- **Paper upper bound `\label{eq:upper_bound}` on the valid range `1 ≤ T ≤ 19433`**: for
`1 ≤ T ≤ 19433`, the sharper constant `(4/π) ln 2 + 2γ/π + (T + 2)/(π T(T + 1))` does not exceed
`5/4 + 1/(2T)`, so `\label{eq:upper_bound}` holds for all `1 ≤ T ≤ 19433`. -/
theorem shannon_perturbation_paper_upper_bound_of_le {L : ℝ} (hL : 0 < L) {T : ℕ} (hT1 : 1 ≤ T)
    (hT2 : T ≤ 19433) {ε : ℝ} (hε : 0 < ε) {ε_seq : ℤ → ℂ}
    (hε_bound : ∀ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ‖ε_seq k‖ ≤ ε) (t : ℝ) :
    ‖perturbedShannonCorrection L T ε_seq t‖ <
      ε * ((2 / Real.pi) * Real.log (T : ℝ) + 5 / 4 + 1 / (2 * (T : ℝ))) := by
  refine (shannon_perturbation_repaired_upper_bound hL hT1 hε hε_bound t).trans_le
    (mul_le_mul_of_nonneg_left ?_ hε.le)
  have hT_lo : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT1
  have hT_hi : (T : ℝ) ≤ 19433 := Nat.cast_le.mpr hT2
  have hlog2 : Real.log 2 < (6931471808 / 10000000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hgamma := eulerMascheroniConstant_lt_57721568
  have hpi_lo : (314159265 / 100000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (314159266 / 100000000 : ℝ) := by linarith [Real.pi_lt_d20]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  suffices hconst :
      (4 / Real.pi) * Real.log 2 + 2 * Real.eulerMascheroniConstant / Real.pi +
        ((T : ℝ) + 2) / (Real.pi * (T : ℝ) * ((T : ℝ) + 1)) ≤ 5 / 4 + 1 / (2 * (T : ℝ)) by
    have hlin : (2 / Real.pi) * (Real.log (T : ℝ) + 2 * Real.log 2 + Real.eulerMascheroniConstant) =
        (2 / Real.pi) * Real.log (T : ℝ) + (4 / Real.pi) * Real.log 2 +
          2 * Real.eulerMascheroniConstant / Real.pi := by ring
    linarith
  have h1 : (4 / Real.pi) * Real.log 2 + 2 * Real.eulerMascheroniConstant / Real.pi - 5 / 4 <
      933 / 100000000 := by
    rw [div_mul_eq_mul_div, ← add_div, sub_lt_iff_lt_add, div_lt_iff₀ Real.pi_pos]; nlinarith
  have h2 : (933 / 100000000 : ℝ) ≤
      1 / (2 * (T : ℝ)) - ((T : ℝ) + 2) / (Real.pi * (T : ℝ) * ((T : ℝ) + 1)) := by
    have hrew : 1 / (2 * (T : ℝ)) - ((T : ℝ) + 2) / (Real.pi * (T : ℝ) * ((T : ℝ) + 1)) =
        ((Real.pi - 2) * (T : ℝ) + (Real.pi - 4)) / (2 * Real.pi * (T : ℝ) * ((T : ℝ) + 1)) := by
      field_simp [hpi, (by linarith : 2 * (T : ℝ) ≠ 0),
        (by positivity : Real.pi * (T : ℝ) * ((T : ℝ) + 1) ≠ 0),
        (by positivity : 2 * Real.pi * (T : ℝ) * ((T : ℝ) + 1) ≠ 0)]; ring
    rw [hrew, le_div_iff₀ (by positivity)]
    have hsq : (T : ℝ) ^ 2 ≤ 19434 * (T : ℝ) - 19433 := by nlinarith
    have hden_ub : (933 / 100000000 : ℝ) * (2 * Real.pi * (T : ℝ) * ((T : ℝ) + 1)) ≤
        (933 / 100000000 : ℝ) * (2 * Real.pi * (19435 * (T : ℝ) - 19433)) := by
      have hfac : 0 ≤ (933 / 100000000 : ℝ) * (2 * Real.pi) := by positivity
      calc (933 / 100000000 : ℝ) * (2 * Real.pi * (T : ℝ) * ((T : ℝ) + 1))
          = ((933 / 100000000 : ℝ) * (2 * Real.pi)) * ((T : ℝ) ^ 2 + (T : ℝ)) := by ring
        _ ≤ ((933 / 100000000 : ℝ) * (2 * Real.pi)) * (19435 * (T : ℝ) - 19433) :=
            mul_le_mul_of_nonneg_left (by linarith) hfac
        _ = (933 / 100000000 : ℝ) * (2 * Real.pi * (19435 * (T : ℝ) - 19433)) := by ring
    have hL1 : 0 < ((Real.pi - 2) * 1 + (Real.pi - 4)) -
        (933 / 100000000 : ℝ) * (2 * Real.pi * (19435 * 1 - 19433)) := by
      linarith [hpi_lo, hpi_hi]
    have hL2 : 0 < ((Real.pi - 2) * 19433 + (Real.pi - 4)) -
        (933 / 100000000 : ℝ) * (2 * Real.pi * (19435 * 19433 - 19433)) := by
      linarith [hpi_lo, hpi_hi]
    have hconv :
        19432 * (((Real.pi - 2) * (T : ℝ) + (Real.pi - 4)) -
          (933 / 100000000 : ℝ) * (2 * Real.pi * (19435 * (T : ℝ) - 19433))) =
        (19433 - (T : ℝ)) * (((Real.pi - 2) * 1 + (Real.pi - 4)) -
          (933 / 100000000 : ℝ) * (2 * Real.pi * (19435 * 1 - 19433))) +
        ((T : ℝ) - 1) * (((Real.pi - 2) * 19433 + (Real.pi - 4)) -
          (933 / 100000000 : ℝ) * (2 * Real.pi * (19435 * 19433 - 19433))) := by ring
    nlinarith
  linarith

/-- **Adversarial worst-case perturbation lower bound**: for
`ε_k = ε sign(sinc(π / 2 - k π))` (`0 < L`, `1 ≤ T`, `0 < ε`),
`‖f̃ - f‖_{C₀} ≥ ε ((2/π) ln T + (4/π) ln 2 + 2γ/π) > ε ((2/π) ln T + 5/4)`. -/
theorem shannon_perturbation_lower_bound {L : ℝ} (hL : 0 < L) {T : ℕ} (hT : 1 ≤ T)
    {ε : ℝ} (hε : 0 < ε) :
    let ε_seq : ℤ → ℂ := fun k ↦
      ((ε * Real.sign (Real.sinc (Real.pi / 2 - (k : ℝ) * Real.pi)) : ℝ) : ℂ)
    ε * ((2 / Real.pi) * Real.log (T : ℝ) + (4 / Real.pi) * Real.log 2 +
      2 * Real.eulerMascheroniConstant / Real.pi) ≤
        ‖perturbedShannonCorrection L T ε_seq (1 / (2 * L))‖ ∧
    ε * ((2 / Real.pi) * Real.log (T : ℝ) + 5 / 4) <
      ‖perturbedShannonCorrection L T ε_seq (1 / (2 * L))‖ := by
  intro ε_seq
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hval : perturbedShannonCorrection L T ε_seq (1 / (2 * L)) =
      ((ε * shannonKernelAbsSum L T (1 / (2 * L)) : ℝ) : ℂ) := by
    rw [perturbedShannonCorrection_apply, shannonKernelAbsSum_apply, Finset.mul_sum,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [ε_seq]
    rw [show L * Real.pi * (1 / (2 * L)) - (k : ℝ) * Real.pi = Real.pi / 2 - (k : ℝ) * Real.pi by
      field_simp [hL.ne'], ← Complex.ofReal_mul, mul_assoc, sign_mul_self]
  have hnorm : ‖perturbedShannonCorrection L T ε_seq (1 / (2 * L))‖ =
      ε * shannonKernelAbsSum L T (1 / (2 * L)) := by
    rw [hval, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hε.le (shannonKernelAbsSum_nonneg L T _))]
  rw [hnorm, shannonKernelAbsSum_half_inv_L hL hT, sum_odd_inv_eq_harmonic]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs_gt :
      (2 / Real.pi) * Real.log (T : ℝ) + (4 / Real.pi) * Real.log 2 +
        2 * Real.eulerMascheroniConstant / Real.pi <
        (4 / Real.pi) * ((harmonic (2 * T) : ℝ) - (1 / 2) * (harmonic T : ℝ)) +
          2 / (Real.pi * (2 * (T : ℝ) + 1)) := by
    have hmul := mul_lt_mul_of_pos_left (odd_harmonic_sub_log_bounds hT).1
      (by positivity : (0 : ℝ) < 4 / Real.pi)
    have hrew : (4 / Real.pi) * ((1 / 2) * Real.log (T : ℝ) + Real.log 2 +
          (1 / 2) * Real.eulerMascheroniConstant - 1 / (4 * (T : ℝ) * (2 * (T : ℝ) + 1))) +
        2 / (Real.pi * (2 * (T : ℝ) + 1)) =
        (2 / Real.pi) * Real.log (T : ℝ) + (4 / Real.pi) * Real.log 2 +
          2 * Real.eulerMascheroniConstant / Real.pi +
          (2 * (T : ℝ) - 1) / (Real.pi * (T : ℝ) * (2 * (T : ℝ) + 1)) := by
      field_simp [hpi, (by positivity : 4 * (T : ℝ) * (2 * (T : ℝ) + 1) ≠ 0),
        (by positivity : Real.pi * (2 * (T : ℝ) + 1) ≠ 0),
        (by positivity : Real.pi * (T : ℝ) * (2 * (T : ℝ) + 1) ≠ 0)]; ring
    have h2T1 : 0 < 2 * (T : ℝ) - 1 := by linarith
    have hrem_pos : 0 < (2 * (T : ℝ) - 1) / (Real.pi * (T : ℝ) * (2 * (T : ℝ) + 1)) := by
      positivity
    linarith
  refine ⟨mul_le_mul_of_nonneg_left hs_gt.le hε.le, ?_⟩
  have hfive := gamma_term_gt_five_fourths_plus_120000
  exact mul_lt_mul_of_pos_left (by linarith) hε

/-- **Counterexample disproving strict `<` in `\label{eq:upper_bound}` for large `T`**: at
`T = 60000`, `N = 1`, `L = 1`, `ε = 1`, `f = 0 ∈ 𝓑_{1/2}(ℝ)`, and the adversarial sign sequence
`ε_k = sign(sinc(π / 2 - k π))`, we have
`‖f̃ - f‖_{C₀} ≥ ‖f̃(1/2) - f(1/2)‖ ≥ (2/π) ln 60000 + 5/4 + 1/(2 · 60000)`. -/
theorem counterexample_thm_errordata_upper_bound :
    let N : ℝ := 1; let L : ℝ := 1; let T : ℕ := 60000; let ε : ℝ := 1; let f : ℝ → ℂ := 0
    let ε_seq : ℤ → ℂ := fun k ↦
      ((ε * Real.sign (Real.sinc (Real.pi / 2 - (k : ℝ) * Real.pi)) : ℝ) : ℂ)
    N ≤ L ∧ 0 < ε ∧ IsBandlimitedHalfN N f ∧
      (∀ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ‖ε_seq k‖ ≤ ε) ∧
      (2 / Real.pi) * Real.log (T : ℝ) + 5 / 4 + 1 / (2 * (T : ℝ)) ≤
        ‖perturbedShannonCorrection L T ε_seq (1 / (2 * L))‖ := by
  refine ⟨le_rfl, zero_lt_one, ?_, ?_, ?_⟩
  · rw [isBandlimitedHalfN_iff]; exact MeasureTheory.isPaleyWiener_zero (1 / 2)
  · intro k _; dsimp; rw [one_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases Real.sign_apply_eq (Real.sinc (Real.pi / 2 - (k : ℝ) * Real.pi)) with h | h | h <;>
      simp [h]
  · have hlb := (shannon_perturbation_lower_bound (L := 1) zero_lt_one
      (T := 60000) (by norm_num) (ε := 1) zero_lt_one).1
    dsimp at hlb ⊢; norm_num at hlb ⊢
    have hgt := gamma_term_gt_five_fourths_plus_120000; linarith

/-- **Perturbed Shannon sampling series (`\label{Thm:errordata}`, line 554)**: for `0 < N ≤ L`,
a continuous bandlimited function `f ∈ 𝓑_{N/2}(ℝ)`, `T : ℕ`, and sample perturbations `ε_seq`,
`∑_{k ∈ ℤ} perturbedSample L T f ε_seq k * sinc(L π t - k π)` converges pointwise to
`f t + perturbedShannonCorrection L T ε_seq t`. -/
theorem perturbedShannonSum_hasSum_eq {N L : ℝ} (hN : 0 < N) (hNL : N ≤ L) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandlimitedHalfN N f) (T : ℕ) (ε_seq : ℤ → ℂ) (t : ℝ) :
    HasSum (fun k : ℤ ↦
        perturbedSample L T f ε_seq k * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ))
      (f t + perturbedShannonCorrection L T ε_seq t) := by
  let δ : ℤ → ℂ := fun k ↦
    if |k| ≤ (T : ℤ) then ε_seq k * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ) else 0
  have hδ_supp : ∀ k : ℤ, k ∉ Finset.Icc (-(T : ℤ)) (T : ℤ) → δ k = 0 := fun k hk ↦ by
    dsimp only [δ]; rw [ite_eq_right_iff]; intro hle
    exact absurd (Finset.mem_Icc.mpr (abs_le.mp hle)) hk
  have hcorr : perturbedShannonCorrection L T ε_seq t =
      ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), δ k := by
    rw [perturbedShannonCorrection_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have habs : |k| ≤ (T : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
    dsimp only [δ]; exact (ite_eq_left_iff.mpr fun h ↦ absurd habs h).symm
  have hδ_sum : HasSum δ (perturbedShannonCorrection L T ε_seq t) := by
    rw [hcorr]
    have hs := (summable_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) hδ_supp).hasSum
    rwa [tsum_eq_sum (L := SummationFilter.unconditional ℤ) hδ_supp] at hs
  refine ((wks_sampling_series hN hNL hf_cont hf t).add hδ_sum).congr_fun fun k ↦ ?_
  by_cases hk : |k| ≤ (T : ℤ)
  · simp [perturbedSample_apply, δ, hk, add_mul]
  · simp [perturbedSample_apply, δ, hk]

/-- **Difference formula (`\label{Thm:errordata}`, line 554)**: for `0 < N ≤ L` and continuous
`f ∈ 𝓑_{N/2}(ℝ)`, `f̃(t) - f(t) = perturbedShannonCorrection L T ε_seq t`. -/
theorem tsum_perturbedSample_sub_eq {N L : ℝ} (hN : 0 < N) (hNL : N ≤ L) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandlimitedHalfN N f) (T : ℕ) (ε_seq : ℤ → ℂ) (t : ℝ) :
    (∑' k : ℤ, perturbedSample L T f ε_seq k *
        (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ)) - f t =
      perturbedShannonCorrection L T ε_seq t := by
  rw [(perturbedShannonSum_hasSum_eq hN hNL hf_cont hf T ε_seq t).tsum_eq]; ring

/-- **Repaired universal worst-case perturbation bound in full-series
form (`f̃ - f`)**. -/
theorem shannon_perturbation_repaired_upper_bound_tsum {N L : ℝ} (hN : 0 < N) (hNL : N ≤ L)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf : IsBandlimitedHalfN N f) {T : ℕ} (hT : 1 ≤ T)
    {ε : ℝ} (hε : 0 < ε) {ε_seq : ℤ → ℂ}
    (hε_bound : ∀ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ‖ε_seq k‖ ≤ ε) (t : ℝ) :
    ‖(∑' k : ℤ, perturbedSample L T f ε_seq k *
        (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ)) - f t‖ <
      ε * ((2 / Real.pi) * (Real.log (T : ℝ) + 2 * Real.log 2 + Real.eulerMascheroniConstant) +
        ((T : ℝ) + 2) / (Real.pi * (T : ℝ) * ((T : ℝ) + 1))) := by
  rw [tsum_perturbedSample_sub_eq hN hNL hf_cont hf]
  exact shannon_perturbation_repaired_upper_bound (lt_of_lt_of_le hN hNL) hT hε hε_bound t

/-- **Paper upper bound `\label{eq:upper_bound}` on `1 ≤ T ≤ 19433` in full-series form**. -/
theorem shannon_perturbation_paper_upper_bound_of_le_tsum {N L : ℝ} (hN : 0 < N) (hNL : N ≤ L)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf : IsBandlimitedHalfN N f) {T : ℕ} (hT1 : 1 ≤ T)
    (hT2 : T ≤ 19433) {ε : ℝ} (hε : 0 < ε) {ε_seq : ℤ → ℂ}
    (hε_bound : ∀ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ‖ε_seq k‖ ≤ ε) (t : ℝ) :
    ‖(∑' k : ℤ, perturbedSample L T f ε_seq k *
        (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ)) - f t‖ <
      ε * ((2 / Real.pi) * Real.log (T : ℝ) + 5 / 4 + 1 / (2 * (T : ℝ))) := by
  rw [tsum_perturbedSample_sub_eq hN hNL hf_cont hf]
  exact shannon_perturbation_paper_upper_bound_of_le
    (lt_of_lt_of_le hN hNL) hT1 hT2 hε hε_bound t

/-- **Adversarial worst-case lower bound in full-series form
(`f̃ - f`)**. -/
theorem shannon_perturbation_lower_bound_tsum {N L : ℝ} (hN : 0 < N) (hNL : N ≤ L) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandlimitedHalfN N f) {T : ℕ} (hT : 1 ≤ T) {ε : ℝ}
    (hε : 0 < ε) :
    let ε_seq : ℤ → ℂ := fun k ↦
      ((ε * Real.sign (Real.sinc (Real.pi / 2 - (k : ℝ) * Real.pi)) : ℝ) : ℂ)
    ε * ((2 / Real.pi) * Real.log (T : ℝ) + (4 / Real.pi) * Real.log 2 +
      2 * Real.eulerMascheroniConstant / Real.pi) ≤
        ‖(∑' k : ℤ, perturbedSample L T f ε_seq k *
          (Real.sinc (L * Real.pi * (1 / (2 * L)) - (k : ℝ) * Real.pi) : ℂ)) -
          f (1 / (2 * L))‖ ∧
    ε * ((2 / Real.pi) * Real.log (T : ℝ) + 5 / 4) <
      ‖(∑' k : ℤ, perturbedSample L T f ε_seq k *
        (Real.sinc (L * Real.pi * (1 / (2 * L)) - (k : ℝ) * Real.pi) : ℂ)) -
        f (1 / (2 * L))‖ := by
  intro ε_seq
  rw [tsum_perturbedSample_sub_eq hN hNL hf_cont hf]
  exact shannon_perturbation_lower_bound (lt_of_lt_of_le hN hNL) hT hε

/-- **Full-series counterexample disproving strict `<` in `\label{eq:upper_bound}` at
`T = 60000` (`f̃(1/2) - f(1/2)`)**. -/
theorem counterexample_thm_errordata_upper_bound_tsum :
    let N : ℝ := 1; let L : ℝ := 1; let T : ℕ := 60000; let ε : ℝ := 1; let f : ℝ → ℂ := 0
    let ε_seq : ℤ → ℂ := fun k ↦
      ((ε * Real.sign (Real.sinc (Real.pi / 2 - (k : ℝ) * Real.pi)) : ℝ) : ℂ)
    N ≤ L ∧ 0 < ε ∧ IsBandlimitedHalfN N f ∧
      (∀ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ‖ε_seq k‖ ≤ ε) ∧
      (2 / Real.pi) * Real.log (T : ℝ) + 5 / 4 + 1 / (2 * (T : ℝ)) ≤
        ‖(∑' k : ℤ, perturbedSample L T f ε_seq k *
          (Real.sinc (L * Real.pi * (1 / (2 * L)) - (k : ℝ) * Real.pi) : ℂ)) -
          f (1 / (2 * L))‖ := by
  rcases counterexample_thm_errordata_upper_bound with ⟨hNL, hε, hf, hbd, hlb⟩
  refine ⟨hNL, hε, hf, hbd, ?_⟩
  rw [tsum_perturbedSample_sub_eq zero_lt_one hNL continuous_zero hf]
  exact hlb

/-! ### 6. Stochastic Average-Case Error Analysis -/

/-- **Stochastic average-case expectation and variance (`\label{Rem:average case}`,
lines 662–694)**: for uncorrelated centered real noise variables `X_k` (`k ∈ {-T, ..., T}`) with
`𝔼[X_k] = 0` and `𝔼[X_k^2] = ρ^2`, the stochastic approximation error
`Δ_T(t, ω) = ∑_{k = -T}^{T} X_k(ω) sinc(L π t - k π)` satisfies `𝔼[Δ_T(t)] = 0` and
`𝔼[Δ_T(t)^2] = ρ^2 ∑_{k = -T}^{T} sinc(L π t - k π)^2 ≤ ρ^2`. -/
theorem stochastic_shannon_error_expectation_and_variance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L ρ : ℝ} (hL : 0 < L) (T : ℕ) (t : ℝ) (X : ℤ → Ω → ℝ)
    (hX_int : ∀ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), Integrable (X k) P)
    (hX_sq_int : ∀ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), Integrable (fun ω ↦ (X k ω) ^ 2) P)
    (hX_mean : ∀ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ∫ ω, X k ω ∂P = 0)
    (hX_var : ∀ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ∫ ω, (X k ω) ^ 2 ∂P = ρ ^ 2)
    (hX_uncorr : ∀ j ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ∀ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
      j ≠ k → Integrable (fun ω ↦ X j ω * X k ω) P ∧ ∫ ω, X j ω * X k ω ∂P = 0) :
    let Δ_T : Ω → ℝ := fun ω ↦
      ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
        X k ω * Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi)
    (∫ ω, Δ_T ω ∂P = 0) ∧
    (∫ ω, (Δ_T ω) ^ 2 ∂P =
      ρ ^ 2 * ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
        (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi)) ^ 2) ∧
    (∫ ω, (Δ_T ω) ^ 2 ∂P ≤ ρ ^ 2) := by
  intro Δ_T; set S : Finset ℤ := Finset.Icc (-(T : ℤ)) (T : ℤ)
  set c : ℤ → ℝ := fun k ↦ Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi)
  have hsum_int : ∀ (s : Finset ℤ) (g : ℤ → Ω → ℝ), (∀ k ∈ s, Integrable (g k) P) →
      Integrable (fun ω ↦ ∑ k ∈ s, g k ω) P ∧
        (∫ ω, ∑ k ∈ s, g k ω ∂P) = ∑ k ∈ s, ∫ ω, g k ω ∂P := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => intro _ _; exact ⟨integrable_zero _ _ _, by simp⟩
    | insert a s ha ih =>
      intro g hg
      have ha_int := hg a (Finset.mem_insert_self a s)
      obtain ⟨hs_int, hs_eq⟩ := ih g fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
      refine ⟨?_, ?_⟩
      · simp only [Finset.sum_insert ha]; exact ha_int.add hs_int
      · simp only [Finset.sum_insert ha]; rw [integral_add ha_int hs_int, hs_eq]
  have hexp : ∫ ω, Δ_T ω ∂P = 0 := by
    dsimp [Δ_T]; rw [(hsum_int S _ fun k hk ↦ (hX_int k hk).mul_const (c k)).2]
    refine Finset.sum_eq_zero fun k hk ↦ ?_; rw [integral_mul_const, hX_mean k hk, zero_mul]
  have hvar : ∫ ω, (Δ_T ω) ^ 2 ∂P = ρ ^ 2 * ∑ k ∈ S, (c k) ^ 2 := by
    have hsq_expand : ∀ ω : Ω, (Δ_T ω) ^ 2 = ∑ j ∈ S, ∑ k ∈ S, (c j * c k) * (X j ω * X k ω) := by
      intro ω; dsimp [Δ_T]; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [c]; ring
    simp_rw [hsq_expand]
    have hint_pair : ∀ j ∈ S, ∀ k ∈ S, Integrable (fun ω ↦ (c j * c k) * (X j ω * X k ω)) P := by
      intro j hj k hk; by_cases hjk : j = k
      · subst hjk; simpa [sq] using (hX_sq_int j hj).const_mul (c j * c j)
      · exact (hX_uncorr j hj k hk hjk).1.const_mul (c j * c k)
    rw [(hsum_int S _ fun j hj ↦ (hsum_int S _ fun k hk ↦ hint_pair j hj k hk).1).2]
    have hdiag : ∀ j ∈ S, (∫ ω, ∑ k ∈ S, (c j * c k) * (X j ω * X k ω) ∂P) = ρ ^ 2 * (c j) ^ 2 := by
      intro j hj; rw [(hsum_int S _ fun k hk ↦ hint_pair j hj k hk).2]
      have hterm : ∀ k ∈ S, (∫ ω, (c j * c k) * (X j ω * X k ω) ∂P) =
          if k = j then ρ ^ 2 * (c j) ^ 2 else 0 := by
        intro k hk; rw [integral_const_mul]; split_ifs with hkj
        · subst hkj
          rw [show (fun ω ↦ X k ω * X k ω) = fun ω ↦ (X k ω) ^ 2 from funext fun ω ↦ (sq _).symm,
            hX_var k hk]; ring
        · rw [(hX_uncorr j hj k hk (Ne.symm hkj)).2, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S j,
        ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum]
  have hvar_le : ∫ ω, (Δ_T ω) ^ 2 ∂P ≤ ρ ^ 2 := by
    rw [hvar]; have hsum_le_one : ∑ k ∈ S, (c k) ^ 2 ≤ 1 := by
      rw [← tsum_sinc_sq_eq_one hL t]
      exact (summable_sinc_sq hL t).sum_le_tsum S (fun _ _ ↦ sq_nonneg _)
    nlinarith [sq_nonneg ρ]
  exact ⟨hexp, hvar, hvar_le⟩

end Papers.arxiv_2306_17594
