module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Liu, Xinhua Xiong, "Values and
   recurrence relations for integrals of powers of arctan and logarithm and associated
   Euler-like sums", arXiv:2308.01583, https://arxiv.org/abs/2308.01583. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_01583/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ArctanSeries
public import PaperLib.Analysis.SpecialFunctions.LogRationalIntegral
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2308_01583.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2308_01583.ArctanLogSqSector
import Papers.arxiv_2308_01583.ClosedFormIntegrals
import Papers.arxiv_2308_01583.DoubleSeries
import Papers.arxiv_2308_01583.MixedClosedFormIntegrals
import Papers.arxiv_2308_01583.StructureTheorems

/-!
# Euler-Like Sums Involving $h_n$ and $t_n$ (Part I: Theorems `TH1`–`TH2`)

Formalization of the first half of Section 3 of Xiaoyu Liu and Xinhua Xiong, *Values and
recurrence relations for integrals of powers of arctan and logarithm and associated Euler-like
sums* (`1-6.05.tex`, `arXiv:2308.01583v1`, lines 798–1076;
public-domain dedication `CC0 1.0`):

* **Theorem `\label{TH1}`** (`\eqref{EQTH1.1}` and `\eqref{EQTH1.2}`, lines 799–834):
  closed-form evaluations `theorem_TH1_1` and `theorem_TH1_2` for all $k \in \mathbb{N}$,
  counterexamples `theorem_TH1_1_source_literal_ne_one`, `theorem_TH1_1_source_proof_denom_ne`,
  and `theorem_TH1_2_source_proof_denom_ne` for the shifted source denominators, and the four
  Example evaluations at $k = 1, 2$ (`example_TH1_1_one`, `example_TH1_2_one`,
  `example_TH1_1_two`, `example_TH1_2_two`, lines 837–853).
* **Theorem `\label{TH2}`** (`\eqref{EQTH2.1}` and `\eqref{EQTH2.2}`, lines 855–899):
  closed-form evaluations `theorem_TH2_1` and `theorem_TH2_2` for all $k \in \mathbb{N}$,
  counterexamples `theorem_TH2_1_source_denom_ne_two` and `theorem_TH2_2_source_denom_ne_one`,
  and the four Example evaluations at $k = 1, 2$ (`example_TH2_1_one`, `example_TH2_2_one`,
  `example_TH2_1_two`, `example_TH2_2_two`, lines 902–927).

## Formalization Notes

- Throughout Section 3 (`1-6.05.tex`, lines 827, 894, 979, 1046), when rewriting
  $(\arctan x)^p = x^p (\arctan x / x)^p$, the source writes $x^{a - p}$ instead of $x^{a + p}$,
  shifting the denominator parameter $2k$ in the $t_n$-series by $-4$ in `\eqref{EQTH1.1}`–
  `\eqref{EQTH1.2}`, `\eqref{EQTH4.1}`–`\eqref{EQTH4.2}`, and `\eqref{EQTH5}`, and by $-6$ in
  `\eqref{EQTH2.1}`–`\eqref{EQTH2.2}` (plus omitting the factor $2$ on $n$ on lines 802 and 810).
-/

@[expose] public section

namespace Papers.arxiv_2308_01583

open Filter MeasureTheory Set PaperLib
open scoped Interval Topology

/-! ### Shared Dominated-Convergence, Harmonic-Bound, and Counterexample Helpers -/

theorem oddHarmonic_succ_le_three_mul_rpow_half (n : ℕ) :
    Harmonic.oddHarmonic (n + 1) 1 ≤ 3 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
  have hodd := Harmonic.oddHarmonic_one_le_one_add_half_log (Nat.succ_pos n)
  have harg_pos : 0 < 2 * ((n + 1 : ℕ) : ℝ) - 1 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have harg_le : 2 * ((n + 1 : ℕ) : ℝ) - 1 ≤ 2 * ((n : ℝ) + 1) := by push_cast; linarith
  have hlog_le : Real.log (2 * ((n + 1 : ℕ) : ℝ) - 1) ≤ 3 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    calc
      Real.log (2 * ((n + 1 : ℕ) : ℝ) - 1) ≤ Real.log (2 * ((n : ℝ) + 1)) :=
        Real.log_le_log harg_pos harg_le
      _ = Real.log 2 + Real.log ((n : ℝ) + 1) := Real.log_mul (by norm_num) hn1.ne'
      _ ≤ 1 + Real.log ((n : ℝ) + 1) := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 1 + ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) := by
          gcongr; exact Real.log_le_rpow_div hn1.le (by norm_num : (0 : ℝ) < 1 / 2)
      _ ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) + 2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by linarith
      _ = 3 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by ring
  linarith

private lemma oddHarmonic_div_succ_le (n : ℕ) :
    Harmonic.oddHarmonic (n + 1) 1 / ((n : ℝ) + 1) ≤ 3 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  refine (div_le_div_of_nonneg_right (oddHarmonic_succ_le_three_mul_rpow_half n) hn1.le).trans_eq ?_
  calc
    3 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) =
        3 * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1)) := by ring
    _ = 3 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        congr 1; rw [← Real.rpow_sub_one hn1.ne']; norm_num

private lemma sum_range_rpow_neg_half_le (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ≤
      2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    set a : ℝ := ((n : ℝ) + 1) ^ (1 / 2 : ℝ)
    set b : ℝ := (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / 2 : ℝ)
    have ha0 : 0 < a := by positivity
    have hb0 : 0 < b := by positivity
    have hdiff : b ^ 2 - a ^ 2 = 1 := by
      simp only [a, b, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1)]
      push_cast; ring
    have hab : b - a = 1 / (b + a) := by
      have hba : b + a ≠ 0 := by positivity
      field_simp [hba]; linarith
    have hrpow : (((n + 1 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = 1 / b := by
      simp only [b, Real.rpow_neg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1), one_div]
    have hle : b + a ≤ 2 * b := by
      have hab' : a ≤ b := Real.rpow_le_rpow (by positivity)
        (by push_cast; linarith : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1) (by norm_num)
      linarith
    have hinv : 1 / (2 * b) ≤ 1 / (b + a) := one_div_le_one_div_of_le (by positivity) hle
    have h2b : 1 / b = 2 * (1 / (2 * b)) := by field_simp [hb0.ne']
    linarith

private lemma nested_oddHarmonic_div_le (n : ℕ) :
    3 * (∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) /
      (2 * (n : ℝ) + 3) ≤ 9 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  have hsum_le :
      (∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) ≤
        6 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    have h1 : (∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) ≤
        3 * ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
      rw [Finset.mul_sum]
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 2), Finset.sum_range_succ]
        have hstep := oddHarmonic_div_succ_le (n + 1)
        push_cast at hstep ⊢; linarith
    linarith [sum_range_rpow_neg_half_le n]
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hden : 2 * ((n : ℝ) + 1) ≤ 2 * (n : ℝ) + 3 := by linarith
  calc
    3 * (∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) / (2 * (n : ℝ) + 3)
      ≤ 3 * (6 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) / (2 * ((n : ℝ) + 1)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsum_le (by norm_num))
          (by positivity) hden
    _ = 9 * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1)) := by field_simp [hn1.ne']; ring
    _ = 9 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        congr 1; rw [← Real.rpow_sub_one hn1.ne']; norm_num

private lemma summable_rpow_neg_three_halves :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  have h := (Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (3 / 2 : ℝ))).comp_injective
    (add_left_injective 1)
  refine h.congr fun n ↦ ?_
  rw [Function.comp_apply, Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]

private lemma paperI_add_le_inv (m p : ℕ) : paperI (m + p) p 0 0 ≤ 1 / ((m : ℝ) + 1) := by
  rw [paperI_add_eq_integral m p 0 0]; simp only [pow_zero, mul_one, div_one]
  have hle : ∫ x in (0 : ℝ)..1, x ^ m * (Real.arctan x) ^ p ≤ ∫ x in (0 : ℝ)..1, x ^ m := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((intervalIntegrable_paperI_integrand (m + p) p 0 0).congr fun _ _ ↦ by simp)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun x hx ↦ ?_
    have harc0 : 0 ≤ Real.arctan x := Real.arctan_nonneg.mpr hx.1
    have harc1 : Real.arctan x ≤ 1 := by
      have h1 := Real.arctan_strictMono.monotone hx.2
      rw [Real.arctan_one] at h1
      linarith [Real.pi_le_four]
    exact mul_le_of_le_one_right (pow_nonneg hx.1 m) (pow_le_one₀ harc0 harc1)
  rw [_root_.integral_pow] at hle; simpa using hle

theorem milgramConst_one_two : Real.milgramConst 1 2 = 10 / 3 := by
  rw [Real.milgramConst_two_right, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton, Harmonic.oddHarmonic_eq_sum_range,
    Harmonic.oddHarmonic_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]; norm_num [Real.rpow_neg_one]

private lemma oddHarmonic_div_antitone :
    Antitone (fun k : ℕ ↦ Harmonic.oddHarmonic (k + 1) 1 / ((k : ℝ) + 1)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [Harmonic.oddHarmonic_succ]; push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity), Real.rpow_neg_one]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hge1 : (1 : ℝ) ≤ Harmonic.oddHarmonic (k + 1) 1 := by
    simpa using Harmonic.oddHarmonic_mono_left (Nat.succ_pos k) 1
  have hterm : (2 * ((k : ℝ) + 1) + 1)⁻¹ * ((k : ℝ) + 1) ≤ 1 := by
    rw [inv_mul_eq_div, div_le_one (by positivity)]; linarith
  nlinarith

private lemma milgram_two_div_pair_le {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (m : ℕ) :
    Real.milgramConst (2 * m + 1 + 2) 2 /
        (((2 * m + 1 + 2 : ℕ) + 3 / 2) * (2 * (2 * m + 1 + 2 : ℕ) + c)) ≤
      Real.milgramConst (2 * m + 2) 2 /
        (((2 * m + 2 : ℕ) + 3 / 2) * (2 * (2 * m + 2 : ℕ) + c)) := by
  rw [Real.milgramConst_two_right, Real.milgramConst_two_right,
    show 2 * m + 1 + 2 = 2 * m + 3 by omega,
    show 2 * m + 3 + 1 = (2 * m + 2 + 1) + 1 by omega,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * m + 2 + 1 + 1),
    show 2 * m + 2 + 1 + 1 = 2 * m + 4 by omega,
    show 2 * m + 2 + 1 = 2 * m + 3 by omega]
  have hsum_ge : (1 : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 (2 * m + 3), Harmonic.oddHarmonic i 1 / (i : ℝ) := by
    simpa using Finset.single_le_sum (f := fun i : ℕ ↦ Harmonic.oddHarmonic i 1 / (i : ℝ))
      (fun i _ ↦ div_nonneg (Harmonic.oddHarmonic_nonneg i 1) (Nat.cast_nonneg i))
      (a := 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  set S := ∑ i ∈ Finset.Icc 1 (2 * m + 3), Harmonic.oddHarmonic i 1 / (i : ℝ)
  set T := Harmonic.oddHarmonic (2 * m + 4) 1 / ((2 * m + 4 : ℕ) : ℝ)
  have hT0 : 0 ≤ T := by positivity [Harmonic.oddHarmonic_nonneg (2 * m + 4) 1]
  have hST : (2 * (m : ℝ) + 3) * T ≤ S := by
    have hle : ∑ _i ∈ Finset.Icc 1 (2 * m + 3), T ≤ S := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      have hanti := oddHarmonic_div_antitone (by omega : i - 1 ≤ 2 * m + 3)
      dsimp only at hanti
      rw [show (i - 1) + 1 = i by omega] at hanti
      convert hanti using 2
      · push_cast; ring
      · rw [Nat.cast_sub hi1]; push_cast; ring
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hle
    have hcard : (((2 * m + 3 + 1 - 1 : ℕ) : ℝ)) = 2 * (m : ℝ) + 3 := by push_cast; ring
    rwa [hcard] at hle
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hc23 : (((2 * m + 3 : ℕ) : ℝ)) = 2 * (m : ℝ) + 3 := by push_cast; ring
  have hc22 : (((2 * m + 2 : ℕ) : ℝ)) = 2 * (m : ℝ) + 2 := by push_cast; ring
  rw [hc23, hc22]
  have hcub := mul_le_mul_of_nonneg_right hST (by linarith : 0 ≤ 8 * (m : ℝ) + 13 + c)
  have hTm2 : 0 ≤ (m : ℝ) ^ 2 * T := mul_nonneg (sq_nonneg _) hT0
  nlinarith

private lemma summable_milgram_two_div_mul {c : ℝ} (hc : 1 ≤ c) :
    Summable (fun n : ℕ ↦
      (3 / 4 : ℝ) * (Real.milgramConst n 2 / (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + c)))) := by
  refine (summable_rpow_neg_three_halves.mul_left 9).of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [Real.milgramConst_nonneg n 2]),
    Real.milgramConst_two_right]
  have hn1 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 3 / 2 ≠ 0 := by positivity
  have hden : (n : ℝ) + 1 ≤ 2 * (n : ℝ) + c := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (Harmonic.oddHarmonic_nonneg i 1) (Nat.cast_nonneg i)
  have h1 :
      (3 / 4 : ℝ) *
          (2 * (∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) /
            (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + c))) ≤
        (3 * (∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) /
          (2 * (n : ℝ) + 3)) / ((n : ℝ) + 1) := by
    have heq :
        (3 / 4 : ℝ) *
            (2 * (∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) /
              (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + c))) =
          (3 * (∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) /
            (2 * (n : ℝ) + 3)) / (2 * (n : ℝ) + c) := by
      field_simp [hn1, hn2]; ring
    rw [heq]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  calc
    (3 / 4 : ℝ) *
        (2 * (∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) /
          (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + c))) ≤
        (3 * (∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) /
          (2 * (n : ℝ) + 3)) / ((n : ℝ) + 1) := h1
    _ ≤ 9 * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right (nested_oddHarmonic_div_le n) (by positivity)
    _ = 9 * (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((n : ℝ) + 1)) := by ring
    _ = 9 * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        congr 1; rw [← Real.rpow_sub_one (by positivity)]; norm_num

private lemma tsum_alt_ne_of_pair {a : ℕ → ℝ} (ha : Summable a)
    (hpair : ∀ m : ℕ, a (2 * m + 1 + 2) ≤ a (2 * m + 2)) {I : ℝ} (hlt : I < a 0 - a 1) :
    (∑' n : ℕ, (-1 : ℝ) ^ n * a n) ≠ I := by
  have hsum : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n * a n) :=
    ha.norm.of_norm_bounded fun n ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, le_rfl]
  let g : ℕ → ℝ := fun b ↦ (-1 : ℝ) ^ b * a (b + 2)
  have hrest : 0 ≤ ∑' b : ℕ, g b := by
    have hg : Summable g :=
      ((summable_nat_add_iff 2).mpr ha).norm.of_norm_bounded fun n ↦ by
        dsimp only [g]
        simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, le_rfl]
    have he : Summable (fun k : ℕ ↦ g (2 * k)) :=
      hg.comp_injective (mul_right_injective₀ two_ne_zero)
    have ho : Summable (fun k : ℕ ↦ g (2 * k + 1)) :=
      hg.comp_injective fun j₁ j₂ h ↦ by omega
    rw [← tsum_even_add_odd he ho, ← he.tsum_add ho]
    refine tsum_nonneg fun m ↦ ?_
    dsimp only [g]
    rw [(even_two_mul m).neg_one_pow, (odd_two_mul_add_one m).neg_one_pow]; linarith [hpair m]
  have htot : ∑' n : ℕ, (-1 : ℝ) ^ n * a n = a 0 - a 1 + ∑' b : ℕ, g b := by
    rw [hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]
    simp only [zero_add, pow_zero, one_mul, pow_one, neg_one_mul]
    have hshift :
        (∑' b : ℕ, (-1 : ℝ) ^ (b + 1 + 1) * a (b + 1 + 1)) = ∑' b : ℕ, g b :=
      tsum_congr fun b ↦ by dsimp only [g]; rw [show b + 1 + 1 = b + 2 by omega, pow_add]; norm_num
    rw [hshift]; ring
  linarith

theorem paperI_add_ne_of_lt {m₁ m₂ : ℕ} (hm : m₁ < m₂) (p q r : ℕ) (_hp : 1 ≤ p) :
    paperI (m₁ + p) p q r ≠ paperI (m₂ + p) p q r := by
  rw [paperI_add_eq_integral m₁ p q r, paperI_add_eq_integral m₂ p q r]
  intro heq
  have hi1 : IntervalIntegrable
      (fun x : ℝ ↦ x ^ m₁ * (Real.log x) ^ q * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r) volume 0 1 :=
    (intervalIntegrable_paperI_integrand (m₁ + p) p q r).congr fun _ _ ↦ by simp
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ x ^ m₂ * (Real.log x) ^ q * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r) volume 0 1 :=
    (intervalIntegrable_paperI_integrand (m₂ + p) p q r).congr fun _ _ ↦ by simp
  have hsub := intervalIntegral.integral_sub hi1 hi2
  rw [heq, sub_self] at hsub
  have hq2 : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by
    rw [← pow_add, ← two_mul, (even_two_mul q).neg_one_pow]
  have hpos :
      0 < ∫ x in (0 : ℝ)..1,
        (x ^ m₁ - x ^ m₂) * (-Real.log x) ^ q * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((((intervalIntegrable_paperI_integrand (m₁ + p) p q r).sub
        (intervalIntegrable_paperI_integrand (m₂ + p) p q r)).const_mul ((-1 : ℝ) ^ q)).congr
        fun x _ ↦ ?_)
      (fun x hx ↦ by
        have h1 : 0 < x ^ m₁ - x ^ m₂ := sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ hx.1 hx.2 hm)
        have h2 : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
        have h3 : 0 < Real.arctan x := Real.arctan_pos.mpr hx.1
        positivity)
      zero_lt_one
    simp only [Nat.add_sub_cancel]
    have hlog : (Real.log x) ^ q = (-1 : ℝ) ^ q * (-Real.log x) ^ q := by
      conv_lhs => rw [show Real.log x = -(-Real.log x) by ring, neg_pow]
    rw [hlog]
    linear_combination
      ((x ^ m₁ - x ^ m₂) * (-Real.log x) ^ q * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r) * hq2
  have hzero :
      (∫ x in (0 : ℝ)..1,
        (x ^ m₁ - x ^ m₂) * (-Real.log x) ^ q * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r) = 0 := by
    calc
      _ = (-1 : ℝ) ^ q *
            ∫ x in (0 : ℝ)..1,
              (x ^ m₁ * (Real.log x) ^ q * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r -
                x ^ m₂ * (Real.log x) ^ q * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          have hlog : (Real.log x) ^ q = (-1 : ℝ) ^ q * (-Real.log x) ^ q := by
            conv_lhs => rw [show Real.log x = -(-Real.log x) by ring, neg_pow]
          rw [hlog]
          linear_combination
            -((x ^ m₁ - x ^ m₂) * (-Real.log x) ^ q * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r) * hq2
      _ = 0 := by rw [hsub, mul_zero]
  linarith

theorem hasSum_integral_pow_mul_log_pow_mul_of_hasSum_even_power
    {c : ℕ → ℝ} {g : ℝ → ℝ} {d : ℕ} {C : ℝ} (hC : 0 < C)
    (hc : ∀ n : ℕ, |c n| ≤ C * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)))
    (hg_sum : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun n : ℕ ↦ c n * x ^ (2 * n + d)) (g x))
    (m q : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ q * (q.factorial : ℝ) * c n /
          ((2 * (n : ℝ) + (d : ℝ) + (m : ℝ) + 1) ^ (q + 1)))
      (∫ x in (0 : ℝ)..1, x ^ m * (Real.log x) ^ q * g x) := by
  have hsum_norm : Summable fun n : ℕ ↦
      |c n| * ((q.factorial : ℝ) / (((2 * n + d + m : ℕ) : ℝ) + 1) ^ (q + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_rpow_neg_three_halves.mul_left (C * (q.factorial : ℝ)))
    have hp1 : (n : ℝ) + 1 ≤ ((2 * n + d + m : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) m]
    have hpow : (n : ℝ) + 1 ≤ (((2 * n + d + m : ℕ) : ℝ) + 1) ^ (q + 1) :=
      hp1.trans (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Nat.succ_ne_zero q))
    calc
      |c n| * ((q.factorial : ℝ) / (((2 * n + d + m : ℕ) : ℝ) + 1) ^ (q + 1))
        ≤ (C * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) * ((q.factorial : ℝ) / ((n : ℝ) + 1)) :=
          mul_le_mul (hc n) (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow)
            (by positivity) (by positivity)
      _ = C * (q.factorial : ℝ) * (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((n : ℝ) + 1)) := by ring
      _ = C * (q.factorial : ℝ) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
          congr 1; rw [← Real.rpow_sub_one (by positivity)]; norm_num
  have hterm_sum : Summable fun n : ℕ ↦
      c n * ((-1 : ℝ) ^ q * (q.factorial : ℝ) / (((2 * n + d + m : ℕ) : ℝ) + 1) ^ (q + 1)) :=
    hsum_norm.of_norm_bounded fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (a := (q.factorial : ℝ)) (Nat.cast_nonneg _),
        abs_of_pos (a := (((2 * n + d + m : ℕ) : ℝ) + 1) ^ (q + 1)) (by positivity)]
  have hint_eq : (∫ x in (0 : ℝ)..1, x ^ m * (Real.log x) ^ q * g x) =
      ∫ x in (0 : ℝ)..1, ∑' n : ℕ, c n * (x ^ (2 * n + d + m) * (Real.log x) ^ q) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [← ((hg_sum x hx).mul_left (x ^ m * (Real.log x) ^ q)).tsum_eq]
    exact tsum_congr fun n ↦ by rw [pow_add x (2 * n + d) m]; ring
  rw [hint_eq, integral_zero_one_tsum_pow_mul_log_pow q hsum_norm]
  exact hterm_sum.hasSum.congr_fun fun n ↦ by push_cast; ring

theorem hasSum_oddHarmonic_arctan_sq_integral (m q : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ (n + q) * (q.factorial : ℝ) * Harmonic.oddHarmonic (n + 1) 1 /
          (((n : ℝ) + 1) * (2 * (n : ℝ) + (m : ℝ) + 3) ^ (q + 1)))
      (paperI (m + 2) 2 q 0) := by
  have h := hasSum_integral_pow_mul_log_pow_mul_of_hasSum_even_power
    (c := fun n : ℕ ↦ (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 / ((n : ℝ) + 1))
    (g := fun x : ℝ ↦ (Real.arctan x) ^ 2) (d := 2) (C := 3) (by norm_num)
    (fun n ↦ by
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Harmonic.oddHarmonic_nonneg (n + 1) 1),
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      exact oddHarmonic_div_succ_le n)
    (fun x hx ↦ (Real.hasSum_arctan_sq (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)).congr_fun
      fun n ↦ by ring) m q
  rw [paperI_add_eq_integral m 2 q 0]; simp only [pow_zero, div_one]
  refine h.congr_fun fun n ↦ ?_
  rw [pow_add (-1 : ℝ) n q,
    show 2 * (n : ℝ) + ((2 : ℕ) : ℝ) + (m : ℝ) + 1 = 2 * (n : ℝ) + (m : ℝ) + 3 by
      push_cast; ring]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hden : (2 * (n : ℝ) + (m : ℝ) + 3) ^ (q + 1) ≠ 0 := by positivity
  field_simp [hn1, hden]

theorem hasSum_milgram_one_of_oddHarmonic {s : ℕ → ℝ} {D : ℕ → ℝ} {I : ℝ}
    (hD : ∀ n : ℕ, D n ≠ 0)
    (h : HasSum (fun n : ℕ ↦ s n * Harmonic.oddHarmonic (n + 1) 1 / (((n : ℝ) + 1) * D n)) I) :
    HasSum (fun n : ℕ ↦ s n * Real.milgramConst n 1 / (2 * ((n : ℝ) + 1) * D n)) I := by
  refine h.congr_fun fun n ↦ ?_
  rw [Real.milgramConst_one_right]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hdn := hD n
  field_simp [hn1, hdn]

theorem hasSum_nested_oddHarmonic_arctan_cube_integral (m q : ℕ) :
    HasSum
      (fun n : ℕ ↦
        ∑ i ∈ Finset.Icc 1 (n + 1),
          (-1 : ℝ) ^ (n + q) * (q.factorial : ℝ) * 3 * Harmonic.oddHarmonic i 1 /
            ((i : ℝ) * (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + (m : ℝ) + 4) ^ (q + 1)))
      (paperI (m + 3) 3 q 0) := by
  have h := hasSum_integral_pow_mul_log_pow_mul_of_hasSum_even_power
    (c := fun n : ℕ ↦
      3 * (-1 : ℝ) ^ n * (∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) /
        (2 * (n : ℝ) + 3))
    (g := fun x : ℝ ↦ (Real.arctan x) ^ 3) (d := 3) (C := 9) (by norm_num)
    (fun n ↦ by
      have hsum_nonneg :
          0 ≤ ∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ) :=
        Finset.sum_nonneg fun i _ ↦
          div_nonneg (Harmonic.oddHarmonic_nonneg i 1) (Nat.cast_nonneg i)
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow, abs_neg,
        abs_one, one_pow, mul_one, abs_of_nonneg hsum_nonneg,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 3)]
      exact nested_oddHarmonic_div_le n)
    (fun x hx ↦ (Real.hasSum_arctan_cube (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)).congr_fun
      fun n ↦ by ring) m q
  rw [paperI_add_eq_integral m 3 q 0]; simp only [pow_zero, div_one]
  refine h.congr_fun fun n ↦ ?_
  have hn3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have hden : (2 * (n : ℝ) + (m : ℝ) + 4) ^ (q + 1) ≠ 0 := by positivity
  rw [show 2 * (n : ℝ) + ((3 : ℕ) : ℝ) + (m : ℝ) + 1 = 2 * (n : ℝ) + (m : ℝ) + 4 by
      push_cast; ring,
    show (-1 : ℝ) ^ q * (q.factorial : ℝ) *
        (3 * (-1 : ℝ) ^ n * (∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) /
          (2 * (n : ℝ) + 3)) /
        (2 * (n : ℝ) + (m : ℝ) + 4) ^ (q + 1) =
      ((-1 : ℝ) ^ (n + q) * (q.factorial : ℝ) * 3 /
        ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + (m : ℝ) + 4) ^ (q + 1))) *
        ∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ) by
      rw [pow_add (-1 : ℝ) n q]; field_simp [hn3, hden], Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi0 : (i : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; positivity
  field_simp [hi0, hn3, hden]

theorem hasSum_milgram_two_of_nested {D : ℕ → ℝ} {I : ℝ} (hD : ∀ n : ℕ, D n ≠ 0)
    (h : HasSum
      (fun j : ℕ ↦ ∑ i ∈ Finset.Icc 1 (j + 1),
        (-1 : ℝ) ^ j * 3 * Harmonic.oddHarmonic i 1 / ((i : ℝ) * (2 * (j : ℝ) + 3) * D j)) I) :
    HasSum
      (fun n : ℕ ↦ (3 / 4 : ℝ) * ((-1 : ℝ) ^ n * Real.milgramConst n 2 /
        (((n : ℝ) + 3 / 2) * D n))) I := by
  refine h.congr_fun fun n ↦ ?_
  rw [Real.milgramConst_two_right,
    show (3 / 4 : ℝ) * ((-1 : ℝ) ^ n *
        (2 * ∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) /
        (((n : ℝ) + 3 / 2) * D n)) =
      ((3 / 4 : ℝ) * (-1 : ℝ) ^ n * 2 / (((n : ℝ) + 3 / 2) * D n)) *
        ∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ) by ring,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_pos : (i : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; positivity
  have hn1 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 3 / 2 ≠ 0 := by positivity
  have hdn := hD n
  field_simp [hi_pos, hn1, hn2, hdn]; ring

/-! ### Special Evaluations of `fracHarmonic`, `Real.polygamma`, and `Real.log` -/

section SpecialEvaluations

theorem fracHarmonic_one : fracHarmonic (1 : ℝ) = 1 := by
  have h := fracHarmonic_add_one (by norm_num : (-1 : ℝ) < 0)
  rw [zero_add, fracHarmonic_zero] at h; norm_num at h; exact h

theorem fracHarmonic_one_half : fracHarmonic (1 / 2 : ℝ) = 2 - 2 * Real.log 2 := by
  have h := fracHarmonic_add_one (by norm_num : (-1 : ℝ) < -1 / 2)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, fracHarmonic_neg_half] at h; linarith

theorem fracHarmonic_three_half : fracHarmonic (3 / 2 : ℝ) = 8 / 3 - 2 * Real.log 2 := by
  have h := fracHarmonic_add_one (by norm_num : (-1 : ℝ) < 1 / 2)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, fracHarmonic_one_half] at h; linarith

theorem fracHarmonic_neg_quarter_sub_quarter :
    fracHarmonic (-1 / 4 : ℝ) - fracHarmonic (1 / 4 : ℝ) = Real.pi - 4 := by
  rw [fracHarmonic_sub_fracHarmonic,
    show (-1 / 4 : ℝ) + 1 = 3 / 4 by norm_num, show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num,
    show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num,
    Real.digamma_apply_add_one (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])]
  linarith [Real.digamma_three_fourth_sub_digamma_one_fourth]

theorem fracHarmonic_quarter_sub_three_quarter :
    fracHarmonic (1 / 4 : ℝ) - fracHarmonic (3 / 4 : ℝ) = 8 / 3 - Real.pi := by
  rw [fracHarmonic_sub_fracHarmonic,
    show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num, show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num,
    show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num,
    Real.digamma_apply_add_one (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]),
    Real.digamma_apply_add_one (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])]
  linarith [Real.digamma_three_fourth_sub_digamma_one_fourth]

theorem polygamma_zero_five_quarter_sub_three_quarter :
    Real.polygamma 0 (5 / 4 : ℝ) - Real.polygamma 0 (3 / 4 : ℝ) = 4 - Real.pi := by
  rw [Real.polygamma_zero, Real.polygamma_zero, show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num,
    Real.digamma_apply_add_one (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])]
  linarith [Real.digamma_three_fourth_sub_digamma_one_fourth]

theorem polygamma_zero_seven_quarter_sub_five_quarter :
    Real.polygamma 0 (7 / 4 : ℝ) - Real.polygamma 0 (5 / 4 : ℝ) = Real.pi - 8 / 3 := by
  rw [Real.polygamma_zero, Real.polygamma_zero,
    show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num,
    Real.digamma_apply_add_one (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]),
    Real.digamma_apply_add_one (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])]
  linarith [Real.digamma_three_fourth_sub_digamma_one_fourth]

theorem polygamma_one_five_quarter_sub_three_quarter :
    Real.polygamma 1 (5 / 4 : ℝ) - Real.polygamma 1 (3 / 4 : ℝ) =
      16 * DirichletBeta.catalanConstant - 16 := by
  have hk := Real.polygamma_one_fourth_sub_polygamma_three_fourth (q := 1) le_rfl
  norm_num [Nat.factorial] at hk; rw [← DirichletBeta.catalanConstant_def] at hk
  rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num,
    Real.polygamma_add_one_of_pos le_rfl (by norm_num : (0 : ℝ) < 1 / 4)]
  norm_num [Nat.factorial]; linarith

theorem polygamma_one_seven_quarter_sub_five_quarter :
    Real.polygamma 1 (7 / 4 : ℝ) - Real.polygamma 1 (5 / 4 : ℝ) =
      128 / 9 - 16 * DirichletBeta.catalanConstant := by
  have hk := Real.polygamma_one_fourth_sub_polygamma_three_fourth (q := 1) le_rfl
  norm_num [Nat.factorial] at hk; rw [← DirichletBeta.catalanConstant_def] at hk
  rw [show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num,
    Real.polygamma_add_one_of_pos le_rfl (by norm_num : (0 : ℝ) < 3 / 4),
    Real.polygamma_add_one_of_pos le_rfl (by norm_num : (0 : ℝ) < 1 / 4)]
  norm_num [Nat.factorial]; linarith

theorem polygamma_zero_three_half_sub_one :
    Real.polygamma 0 (3 / 2 : ℝ) - Real.polygamma 0 1 = 2 - 2 * Real.log 2 := by
  have h := fracHarmonic_one_half; have h1 := fracHarmonic_zero
  rw [fracHarmonic_def, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, ← Real.polygamma_zero] at h
  rw [fracHarmonic_def, zero_add, ← Real.polygamma_zero] at h1; linarith

theorem polygamma_zero_one_sub_half :
    Real.polygamma 0 1 - Real.polygamma 0 (1 / 2 : ℝ) = 2 * Real.log 2 := by
  have h := polygamma_zero_three_half_sub_one
  rw [Real.polygamma_zero, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.digamma_apply_add_one (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])] at h
  norm_num at h; rw [Real.polygamma_zero, Real.polygamma_zero]; linarith

theorem polygamma_zero_two_sub_three_half :
    Real.polygamma 0 2 - Real.polygamma 0 (3 / 2 : ℝ) = 2 * Real.log 2 - 1 := by
  have h1 := fracHarmonic_one; have h0 := fracHarmonic_zero
  rw [fracHarmonic_def, one_add_one_eq_two, ← Real.polygamma_zero] at h1
  rw [fracHarmonic_def, zero_add, ← Real.polygamma_zero] at h0
  linarith [polygamma_zero_three_half_sub_one]

theorem polygamma_one_three_half : Real.polygamma 1 (3 / 2 : ℝ) = Real.pi ^ 2 / 2 - 4 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.polygamma_add_one_of_pos le_rfl (by norm_num : (0 : ℝ) < 1 / 2),
    Real.polygamma_one_one_half]; norm_num; ring

theorem polygamma_one_two : Real.polygamma 1 2 = Real.pi ^ 2 / 6 - 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num,
    Real.polygamma_add_one_of_pos le_rfl zero_lt_one,
    Real.polygamma_one_one]; norm_num; ring

theorem eq_and_eq_of_rel {S₁ S₁' S₂ S₂' F R : ℝ}
    (hc₁ : S₁ = S₁') (h₁ : S₁' = S₂') (hc₂ : S₂ = S₂') (h₂ : S₂' = F) (hF : F = R) :
    S₁ = R ∧ S₂ = R :=
  ⟨hc₁.trans (h₁.trans (h₂.trans hF)), hc₂.trans (h₂.trans hF)⟩

end SpecialEvaluations

private lemma hasSum_TH1_oddHarmonic (m : ℕ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 /
      (((n : ℝ) + 1) * (2 * (n : ℝ) + (m : ℝ) + 3))) (paperI (m + 2) 2 0 0) := by
  refine (hasSum_oddHarmonic_arctan_sq_integral m 0).congr_fun fun n ↦ ?_
  push_cast; simp only [add_zero, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one]

private lemma hasSum_TH1_1_milgram (k : ℕ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.milgramConst n 1 /
      (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 3))) (paperI (2 * k + 2) 2 0 0) :=
  hasSum_milgram_one_of_oddHarmonic (fun _ ↦ by positivity)
    (by simpa using hasSum_TH1_oddHarmonic (2 * k))

/-- Theorem `\label{TH1}`, equation `\eqref{EQTH1.1}` (`1-6.05.tex`, lines 800–807):
for all $k \in \mathbb{N}$,
$$\sum_{n=0}^\infty \frac{(-1)^n h_{n+1}}{(n + 1)(2n + 2k + 3)}
  = \sum_{n=0}^\infty \frac{(-1)^n t_n(1)}{2(n + 1)(2n + 2k + 3)}
  = \frac{1}{2(2k + 1)}\left[\frac{\pi^2}{8} - \sum_{j=1}^k (-1)^{j+1}
    \frac{\pi + H_{(2k - 2j - 1)/4} - H_{(2k - 2j + 1)/4}}{2k - 2j + 2}
    - (-1)^k 2 G + \frac{(-1)^k \pi \ln 2}{2}\right].$$ -/
theorem theorem_TH1_1 (k : ℕ) :
    (∑' n : ℕ,
      (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 3))) =
      (∑' n : ℕ,
        (-1 : ℝ) ^ n * Real.milgramConst n 1 /
          (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 3))) ∧
    (∑' n : ℕ,
      (-1 : ℝ) ^ n * Real.milgramConst n 1 /
        (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 3))) =
      1 / (2 * (2 * (k : ℝ) + 1)) *
        (Real.pi ^ 2 / 8 -
          (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) *
            ((Real.pi +
                fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 1) / 4) -
                fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) + 1) / 4)) /
              (2 * (k : ℝ) - 2 * (j : ℝ) + 2))) -
          (-1 : ℝ) ^ k * (2 * DirichletBeta.catalanConstant) +
          (-1 : ℝ) ^ k * Real.pi * Real.log 2 / 2) := by
  have h1 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 /
      (((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 3))) (paperI (2 * k + 2) 2 0 0) := by
    simpa using hasSum_TH1_oddHarmonic (2 * k)
  rw [h1.tsum_eq, (hasSum_TH1_1_milgram k).tsum_eq, lemma_PTH1_even k]
  exact ⟨rfl, rfl⟩

private lemma tsum_milgram_one_div_linear_ne {α c : ℝ} (hα : 1 ≤ α) (hc : 1 ≤ c) {I : ℝ}
    (hlt : I < 1 / c - 2 / (3 * (α + c))) :
    (∑' n : ℕ, (-1 : ℝ) ^ n * Real.milgramConst n 1 / (2 * ((n : ℝ) + 1) * (α * (n : ℝ) + c))) ≠
      I := by
  set a : ℕ → ℝ := fun n ↦ Harmonic.oddHarmonic (n + 1) 1 / (((n : ℝ) + 1) * (α * (n : ℝ) + c))
  have ha_sum : Summable a := by
    refine (summable_rpow_neg_three_halves.mul_left 3).of_norm_bounded fun n ↦ ?_
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have hden : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) * (α * (n : ℝ) + c) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hn1.le
    dsimp [a]
    rw [abs_of_nonneg (div_nonneg (Harmonic.oddHarmonic_nonneg (n + 1) 1)
      (mul_nonneg hn1.le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])))]
    refine (div_le_div₀ (by positivity) (oddHarmonic_succ_le_three_mul_rpow_half n)
      (by positivity) hden).trans_eq ?_
    rw [← Real.rpow_natCast ((n : ℝ) + 1) 2, mul_div_assoc, ← Real.rpow_sub hn1]; norm_num
  have ha0 : a 0 = 1 / c := by
    simp [a, Harmonic.oddHarmonic_eq_sum_range, Finset.sum_range_succ]
  have ha1 : a 1 = 2 / (3 * (α + c)) := by
    simp [a, Harmonic.oddHarmonic_eq_sum_range, Finset.sum_range_succ]
    have h1 : (0 : ℝ) < α + c := by linarith
    norm_num [Real.rpow_neg_one]; field_simp [h1.ne']; ring
  have hcongr : (∑' n : ℕ, (-1 : ℝ) ^ n * Real.milgramConst n 1 /
      (2 * ((n : ℝ) + 1) * (α * (n : ℝ) + c))) = ∑' n : ℕ, (-1 : ℝ) ^ n * a n :=
    tsum_congr fun n ↦ by
      dsimp [a]; rw [Real.milgramConst_one_right]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hnc : α * (n : ℝ) + c ≠ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      field_simp [hn1, hnc]
  rw [hcongr]
  refine tsum_alt_ne_of_pair ha_sum (fun m ↦ ?_) (by rw [ha0, ha1]; linarith)
  have hanti := oddHarmonic_div_antitone (by omega : 2 * m + 2 ≤ 2 * m + 1 + 2)
  dsimp only at hanti
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hd1 : 0 < α * ((2 * m + 2 : ℕ) : ℝ) + c := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (2 * m + 2)]
  have hd2 : α * ((2 * m + 2 : ℕ) : ℝ) + c ≤ α * ((2 * m + 1 + 2 : ℕ) : ℝ) + c := by
    push_cast; nlinarith
  dsimp [a]
  rw [← div_div, ← div_div]
  exact div_le_div₀ (div_nonneg (Harmonic.oddHarmonic_nonneg _ 1) (by positivity)) hanti hd1 hd2

/-- Counterexample at $k = 1$ showing that the literal denominator $2(n + 1)(n + 2k - 1)$
printed on line 802 of `1-6.05.tex` in `\eqref{EQTH1.1}` disagrees with $I(4, 2, 0, 0)$. -/
theorem theorem_TH1_1_source_literal_ne_one :
    (∑' n : ℕ, (-1 : ℝ) ^ n * Real.milgramConst n 1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 1))) ≠
      paperI 4 2 0 0 := by
  have hupper := paperI_add_le_inv 2 2; norm_num at hupper
  simpa [one_mul] using tsum_milgram_one_div_linear_ne (α := 1) (c := 1) le_rfl le_rfl
    (by linarith)

/-- Counterexample at $k = 1$ showing that the shifted denominator $2(n + 1)(2n + 2k - 1)$
used in the proof on line 831 (and line 840) disagrees with $I(4, 2, 0, 0)$. -/
theorem theorem_TH1_1_source_proof_denom_ne :
    (∑' n : ℕ, (-1 : ℝ) ^ n * Real.milgramConst n 1 / (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1))) ≠
      paperI 4 2 0 0 := by
  have hupper := paperI_add_le_inv 2 2; norm_num at hupper
  exact tsum_milgram_one_div_linear_ne (α := 2) (c := 1) (by norm_num) le_rfl (by linarith)

private lemma hasSum_TH1_2_milgram (k : ℕ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.milgramConst n 1 /
      (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 4))) (paperI (2 * k + 3) 2 0 0) :=
  hasSum_milgram_one_of_oddHarmonic (fun _ ↦ by positivity)
    (by convert hasSum_TH1_oddHarmonic (2 * k + 1) using 3; push_cast; ring)

/-- Theorem `\label{TH1}`, equation `\eqref{EQTH1.2}` (`1-6.05.tex`, lines 808–813):
for all $k \in \mathbb{N}$,
$$\sum_{n=0}^\infty \frac{(-1)^n h_{n+1}}{(n + 1)(2n + 2k + 4)}
  = \sum_{n=0}^\infty \frac{(-1)^n t_n(1)}{2(n + 1)(2n + 2k + 4)}
  = \frac{1}{4(k + 1)}\left[\frac{\pi^2}{8} - \sum_{j=1}^{k+1} (-1)^{j+1}
    \frac{\pi + H_{(k - j)/2} - H_{(k - j + 1)/2}}{2k - 2j + 3}
    - \frac{\pi^2 (-1)^{k+1}}{8}\right].$$ -/
theorem theorem_TH1_2 (k : ℕ) :
    (∑' n : ℕ,
      (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 4))) =
      (∑' n : ℕ,
        (-1 : ℝ) ^ n * Real.milgramConst n 1 /
          (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 4))) ∧
    (∑' n : ℕ,
      (-1 : ℝ) ^ n * Real.milgramConst n 1 /
        (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 4))) =
      1 / (4 * ((k : ℝ) + 1)) *
        (Real.pi ^ 2 / 8 -
          (∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j + 1) *
            ((Real.pi +
                fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
                fracHarmonic (((k : ℝ) - (j : ℝ) + 1) / 2)) /
              (2 * (k : ℝ) - 2 * (j : ℝ) + 3))) -
          Real.pi ^ 2 * (-1 : ℝ) ^ (k + 1) / 8) := by
  have h1 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 /
      (((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 4))) (paperI (2 * k + 3) 2 0 0) := by
    convert hasSum_TH1_oddHarmonic (2 * k + 1) using 3; push_cast; ring
  rw [h1.tsum_eq, (hasSum_TH1_2_milgram k).tsum_eq, lemma_PTH1_odd k]
  exact ⟨rfl, rfl⟩

/-- Counterexample at $k = 1$ showing that the shifted denominator $2(n + 1)(2n + 2k)$
used on line 843 disagrees with $I(5, 2, 0, 0)$. -/
theorem theorem_TH1_2_source_proof_denom_ne :
    (∑' n : ℕ, (-1 : ℝ) ^ n * Real.milgramConst n 1 / (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 2))) ≠
      paperI 5 2 0 0 := by
  have hupper := paperI_add_le_inv 3 2; norm_num at hupper
  exact tsum_milgram_one_div_linear_ne (α := 2) (c := 2) (by norm_num) (by norm_num) (by linarith)

/-- Example of Theorem `\label{TH1}` (`\eqref{EQTH1.1}`, $k = 1$, line 841). -/
theorem example_TH1_1_one :
    (∑' n : ℕ, (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 5))) =
      1 / 48 * (16 + 16 * DirichletBeta.catalanConstant + Real.pi ^ 2 -
        4 * Real.pi * (2 + Real.log 2)) ∧
    (∑' n : ℕ, (-1 : ℝ) ^ n * Real.milgramConst n 1 /
        (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 5))) =
      1 / 48 * (16 + 16 * DirichletBeta.catalanConstant + Real.pi ^ 2 -
        4 * Real.pi * (2 + Real.log 2)) := by
  refine eq_and_eq_of_rel (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH1_1 1).1
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH1_1 1).2 ?_
  simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton, pow_one, mul_one]
  norm_num
  simp only [← neg_div]
  rw [eq_add_of_sub_eq fracHarmonic_neg_quarter_sub_quarter]; ring

/-- Example of Theorem `\label{TH1}` (`\eqref{EQTH1.2}`, $k = 1$, line 844). -/
theorem example_TH1_2_one :
    (∑' n : ℕ, (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 6))) =
      1 / 12 * (1 + Real.pi - 4 * Real.log 2) ∧
    (∑' n : ℕ, (-1 : ℝ) ^ n * Real.milgramConst n 1 /
        (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 6))) =
      1 / 12 * (1 + Real.pi - 4 * Real.log 2) := by
  refine eq_and_eq_of_rel (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH1_2 1).1
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH1_2 1).2 ?_
  simp only [Nat.cast_one, show (1 : ℕ) + 1 = 2 by decide,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  norm_num
  simp only [← neg_div]
  rw [fracHarmonic_one_half, fracHarmonic_neg_half]; ring

/-- Example of Theorem `\label{TH1}` (`\eqref{EQTH1.1}`, $k = 2$, line 848). -/
theorem example_TH1_1_two :
    (∑' n : ℕ, (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 7))) =
      1 / 240 * (-64 - 48 * DirichletBeta.catalanConstant +
        3 * Real.pi * (8 + Real.pi + Real.log 16)) ∧
    (∑' n : ℕ, (-1 : ℝ) ^ n * Real.milgramConst n 1 /
        (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 7))) =
      1 / 240 * (-64 - 48 * DirichletBeta.catalanConstant +
        3 * Real.pi * (8 + Real.pi + Real.log 16)) := by
  refine eq_and_eq_of_rel (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH1_1 2).1
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH1_1 2).2 ?_
  simp only [Nat.cast_ofNat, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton]
  norm_num
  simp only [← neg_div]
  rw [eq_add_of_sub_eq fracHarmonic_neg_quarter_sub_quarter,
    eq_add_of_sub_eq fracHarmonic_quarter_sub_three_quarter,
    show Real.log 16 = 4 * Real.log 2 by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow 2 4]; norm_num]
  ring

/-- Example of Theorem `\label{TH1}` (`\eqref{EQTH1.2}`, $k = 2$, line 851). -/
theorem example_TH1_2_two :
    (∑' n : ℕ, (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 8))) =
      1 / 720 * (-52 - 52 * Real.pi + 15 * Real.pi ^ 2 + 184 * Real.log 2) ∧
    (∑' n : ℕ, (-1 : ℝ) ^ n * Real.milgramConst n 1 /
        (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 8))) =
      1 / 720 * (-52 - 52 * Real.pi + 15 * Real.pi ^ 2 + 184 * Real.log 2) := by
  refine eq_and_eq_of_rel (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH1_2 2).1
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH1_2 2).2 ?_
  simp only [Nat.cast_ofNat, show (2 : ℕ) + 1 = 3 by decide,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  norm_num
  simp only [← neg_div]
  rw [fracHarmonic_one, fracHarmonic_one_half, fracHarmonic_neg_half]; ring

/-! ### Theorem `\label{TH2}` (`\eqref{EQTH2.1}`, `\eqref{EQTH2.2}`, Lines 855–927) -/

private lemma hasSum_TH2_oddHarmonic (m : ℕ) :
    HasSum (fun j : ℕ ↦ ∑ i ∈ Finset.Icc 1 (j + 1),
      (-1 : ℝ) ^ j * 3 * Harmonic.oddHarmonic i 1 /
        ((i : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + (m : ℝ) + 4))) (paperI (m + 3) 3 0 0) := by
  refine (hasSum_nested_oddHarmonic_arctan_cube_integral m 0).congr_fun fun j ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast; simp only [add_zero, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one]

private lemma hasSum_TH2_1_milgram (k : ℕ) :
    HasSum (fun n : ℕ ↦ (3 / 4 : ℝ) * ((-1 : ℝ) ^ n * Real.milgramConst n 2 /
      (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 2 * (k : ℝ) + 4)))) (paperI (2 * k + 3) 3 0 0) :=
  hasSum_milgram_two_of_nested (fun _ ↦ by positivity)
    (by simpa using hasSum_TH2_oddHarmonic (2 * k))

/-- Theorem `\label{TH2}`, equation `\eqref{EQTH2.1}` (`1-6.05.tex`, lines 856–866):
for all $k \in \mathbb{N}$,
$$\sum_{j=0}^\infty \sum_{i=1}^{j+1} \frac{(-1)^j 3 h_i}{i(2j + 3)(2j + 2k + 4)}
  = \frac{3}{4} \sum_{n=0}^\infty \frac{(-1)^n t_n(2)}{(n + \frac{3}{2})(2n + 2k + 4)}
  = I(2k + 3, 3, 0, 0).$$ -/
theorem theorem_TH2_1 (k : ℕ) :
    (∑' j : ℕ, ∑ i ∈ Finset.Icc 1 (j + 1),
      (-1 : ℝ) ^ j * 3 * Harmonic.oddHarmonic i 1 /
        ((i : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 2 * (k : ℝ) + 4))) =
      (3 / 4 : ℝ) * ∑' n : ℕ,
        (-1 : ℝ) ^ n * Real.milgramConst n 2 /
          (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 2 * (k : ℝ) + 4)) ∧
    (3 / 4 : ℝ) * ∑' n : ℕ,
        (-1 : ℝ) ^ n * Real.milgramConst n 2 /
          (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 2 * (k : ℝ) + 4)) =
      Real.pi ^ 3 / (64 * (2 * (k : ℝ) + 1)) -
        3 / (2 * (k : ℝ) + 1) *
          (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) / (4 * ((k : ℝ) + 1 - (j : ℝ))) *
            (Real.pi ^ 2 / 8 -
              (-1 : ℝ) ^ (k + 1 - j) * (Real.pi ^ 2 / 8) -
              (∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
                ((Real.pi +
                    fracHarmonic (((k : ℝ) - (j : ℝ) - (j' : ℝ)) / 2) -
                    fracHarmonic (((k : ℝ) - (j : ℝ) - (j' : ℝ) + 1) / 2)) /
                  (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3))))) -
        (-1 : ℝ) ^ k * 3 / (64 * (2 * (k : ℝ) + 1)) *
          (16 * DirichletBeta.catalanConstant * Real.pi - Real.pi ^ 2 * Real.log 4 -
            21 * (riemannZeta 3).re) := by
  have h1 : HasSum (fun j : ℕ ↦ ∑ i ∈ Finset.Icc 1 (j + 1),
      (-1 : ℝ) ^ j * 3 * Harmonic.oddHarmonic i 1 /
        ((i : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 2 * (k : ℝ) + 4)))
      (paperI (2 * k + 3) 3 0 0) := by simpa using hasSum_TH2_oddHarmonic (2 * k)
  rw [h1.tsum_eq, ← tsum_mul_left, (hasSum_TH2_1_milgram k).tsum_eq, lemma_PTH2_even k]
  refine ⟨rfl, ?_⟩
  congr 2; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Counterexample at $k = 2$ showing that the shifted denominator $(n + 3/2)(2n + 2k - 2)$
printed on line 858 (and line 917) disagrees with $I(7, 3, 0, 0)$. -/
theorem theorem_TH2_1_source_denom_ne_two :
    (3 / 4 : ℝ) * ∑' n : ℕ,
        (-1 : ℝ) ^ n * Real.milgramConst n 2 / (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 2)) ≠
      paperI 7 3 0 0 := by
  set a : ℕ → ℝ := fun n ↦
    (3 / 4 : ℝ) * (Real.milgramConst n 2 / (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 2)))
  have ha0 : a 0 = 1 / 2 := by
    dsimp [a]; rw [Real.milgramConst_zero_left]; norm_num
  have ha1 : a 1 = 1 / 4 := by dsimp [a]; rw [milgramConst_one_two]; norm_num
  have hupper := paperI_add_le_inv 4 3; norm_num at hupper
  have hcongr :
      (3 / 4 : ℝ) * ∑' n : ℕ,
        (-1 : ℝ) ^ n * Real.milgramConst n 2 / (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 2)) =
        ∑' n : ℕ, (-1 : ℝ) ^ n * a n := by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by dsimp [a]; ring
  rw [hcongr]
  refine tsum_alt_ne_of_pair (summable_milgram_two_div_mul (by norm_num))
    (fun m ↦ mul_le_mul_of_nonneg_left (milgram_two_div_pair_le (by norm_num) le_rfl m)
      (by norm_num))
    (by change paperI 7 3 0 0 < a 0 - a 1; rw [ha0, ha1]; linarith)

private lemma hasSum_TH2_2_milgram (k : ℕ) :
    HasSum (fun n : ℕ ↦ (3 / 4 : ℝ) * ((-1 : ℝ) ^ n * Real.milgramConst n 2 /
      (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 2 * (k : ℝ) + 5)))) (paperI (2 * k + 4) 3 0 0) :=
  hasSum_milgram_two_of_nested (fun _ ↦ by positivity)
    (by convert hasSum_TH2_oddHarmonic (2 * k + 1) using 3; push_cast; ring)

/-- Theorem `\label{TH2}`, equation `\eqref{EQTH2.2}` (`1-6.05.tex`, lines 868–880):
for all $k \in \mathbb{N}$,
$$\sum_{j=0}^\infty \sum_{i=1}^{j+1} \frac{(-1)^j 3 h_i}{i(2j + 3)(2j + 2k + 5)}
  = \frac{3}{4} \sum_{n=0}^\infty \frac{(-1)^n t_n(2)}{(n + \frac{3}{2})(2n + 2k + 5)}
  = I(2k + 4, 3, 0, 0).$$ -/
theorem theorem_TH2_2 (k : ℕ) :
    (∑' j : ℕ, ∑ i ∈ Finset.Icc 1 (j + 1),
      (-1 : ℝ) ^ j * 3 * Harmonic.oddHarmonic i 1 /
        ((i : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 2 * (k : ℝ) + 5))) =
      (3 / 4 : ℝ) * ∑' n : ℕ,
        (-1 : ℝ) ^ n * Real.milgramConst n 2 /
          (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 2 * (k : ℝ) + 5)) ∧
    (3 / 4 : ℝ) * ∑' n : ℕ,
        (-1 : ℝ) ^ n * Real.milgramConst n 2 /
          (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 2 * (k : ℝ) + 5)) =
      Real.pi ^ 3 / (128 * ((k : ℝ) + 1)) -
        3 / (2 * (k : ℝ) + 2) *
          (∑ j ∈ Finset.Icc 1 (k + 1),
            (-1 : ℝ) ^ (j + 1) / (2 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) *
              (Real.pi ^ 2 / 8 -
                (-1 : ℝ) ^ (k + 1 - j) * (2 * DirichletBeta.catalanConstant) +
                (-1 : ℝ) ^ (k + 1 - j) * Real.pi * Real.log 2 / 2 -
                (∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
                  ((Real.pi +
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4) -
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3) / 4)) /
                    (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 4))))) -
        (-1 : ℝ) ^ (k + 1) * Real.pi ^ 3 / (128 * ((k : ℝ) + 1)) := by
  have h1 : HasSum (fun j : ℕ ↦ ∑ i ∈ Finset.Icc 1 (j + 1),
      (-1 : ℝ) ^ j * 3 * Harmonic.oddHarmonic i 1 /
        ((i : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 2 * (k : ℝ) + 5)))
      (paperI (2 * k + 4) 3 0 0) := by
    convert hasSum_TH2_oddHarmonic (2 * k + 1) using 3; push_cast; ring
  rw [h1.tsum_eq, ← tsum_mul_left, (hasSum_TH2_2_milgram k).tsum_eq, lemma_PTH2_odd k]
  refine ⟨rfl, ?_⟩
  congr 2; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Counterexample at $k = 1$ showing that the shifted denominator $(n + 3/2)(2n + 2k - 1)$
printed on line 870 (and line 911) disagrees with $I(6, 3, 0, 0)$. -/
theorem theorem_TH2_2_source_denom_ne_one :
    (3 / 4 : ℝ) * ∑' n : ℕ,
        (-1 : ℝ) ^ n * Real.milgramConst n 2 / (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 1)) ≠
      paperI 6 3 0 0 := by
  set a : ℕ → ℝ := fun n ↦
    (3 / 4 : ℝ) * (Real.milgramConst n 2 / (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 1)))
  have ha0 : a 0 = 1 := by
    dsimp [a]; rw [Real.milgramConst_zero_left]; norm_num
  have ha1 : a 1 = 1 / 3 := by dsimp [a]; rw [milgramConst_one_two]; norm_num
  have hupper := paperI_add_le_inv 3 3; norm_num at hupper
  have hcongr :
      (3 / 4 : ℝ) * ∑' n : ℕ,
        (-1 : ℝ) ^ n * Real.milgramConst n 2 / (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 1)) =
        ∑' n : ℕ, (-1 : ℝ) ^ n * a n := by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by dsimp [a]; ring
  rw [hcongr]
  refine tsum_alt_ne_of_pair (summable_milgram_two_div_mul le_rfl) (fun m ↦ ?_)
    (by change paperI 6 3 0 0 < a 0 - a 1; rw [ha0, ha1]; linarith)
  exact mul_le_mul_of_nonneg_left (milgram_two_div_pair_le le_rfl (by norm_num) m) (by norm_num)

/-- Example of Theorem `\label{TH2}` (`\eqref{EQTH2.1}`, $k = 1$, lines 904–908). -/
theorem example_TH2_1_one :
    (∑' j : ℕ, ∑ i ∈ Finset.Icc 1 (j + 1),
      (-1 : ℝ) ^ j * 3 * Harmonic.oddHarmonic i 1 /
        ((i : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 6))) =
      1 / 192 * (48 * (1 + DirichletBeta.catalanConstant) * Real.pi + Real.pi ^ 3 -
        96 * Real.log 2 - 6 * Real.pi ^ 2 * (2 + Real.log 2) - 63 * (riemannZeta 3).re) ∧
    (3 / 4 : ℝ) * ∑' n : ℕ,
      (-1 : ℝ) ^ n * Real.milgramConst n 2 / (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 6)) =
      1 / 192 * (48 * (1 + DirichletBeta.catalanConstant) * Real.pi + Real.pi ^ 3 -
        96 * Real.log 2 - 6 * Real.pi ^ 2 * (2 + Real.log 2) - 63 * (riemannZeta 3).re) := by
  refine eq_and_eq_of_rel
    (tsum_congr fun j ↦ Finset.sum_congr rfl fun i _ ↦ by push_cast; ring) (theorem_TH2_1 1).1
    (congrArg ((3 / 4 : ℝ) * ·) (tsum_congr fun n ↦ by push_cast; ring)) (theorem_TH2_1 1).2 ?_
  simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton, sub_self, pow_one, mul_one]
  norm_num
  simp only [← neg_div]
  rw [fracHarmonic_neg_half,
    show Real.log 4 = 2 * Real.log 2 by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow 2 2]; norm_num]
  ring

/-- Example of Theorem `\label{TH2}` (`\eqref{EQTH2.2}`, $k = 1$, lines 909–913). -/
theorem example_TH2_2_one :
    (∑' j : ℕ, ∑ i ∈ Finset.Icc 1 (j + 1),
      (-1 : ℝ) ^ j * 3 * Harmonic.oddHarmonic i 1 /
        ((i : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 7))) =
      1 / 32 * (-8 - 32 * DirichletBeta.catalanConstant +
        Real.pi * (4 + Real.pi + Real.log 256)) ∧
    (3 / 4 : ℝ) * ∑' n : ℕ,
      (-1 : ℝ) ^ n * Real.milgramConst n 2 / (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 7)) =
      1 / 32 * (-8 - 32 * DirichletBeta.catalanConstant +
        Real.pi * (4 + Real.pi + Real.log 256)) := by
  refine eq_and_eq_of_rel
    (tsum_congr fun j ↦ Finset.sum_congr rfl fun i _ ↦ by push_cast; ring) (theorem_TH2_2 1).1
    (congrArg ((3 / 4 : ℝ) * ·) (tsum_congr fun n ↦ by push_cast; ring)) (theorem_TH2_2 1).2 ?_
  simp only [Nat.cast_one, show (1 : ℕ) + 1 = 2 by decide,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty]
  norm_num
  simp only [← neg_div]
  rw [eq_add_of_sub_eq fracHarmonic_neg_quarter_sub_quarter,
    show Real.log 256 = 8 * Real.log 2 by
      rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, Real.log_pow 2 8]; norm_num]
  ring

/-- Example of Theorem `\label{TH2}` (`\eqref{EQTH2.1}`, $k = 2$, lines 915–919). -/
theorem example_TH2_1_two :
    (∑' j : ℕ, ∑ i ∈ Finset.Icc 1 (j + 1),
      (-1 : ℝ) ^ j * 3 * Harmonic.oddHarmonic i 1 /
        ((i : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 8))) =
      1 / 320 * (-16 + 160 * Real.log 2 + Real.pi * (-64 - 48 * DirichletBeta.catalanConstant +
        Real.pi * (12 + Real.pi + Real.log 64)) + 63 * (riemannZeta 3).re) ∧
    (3 / 4 : ℝ) * ∑' n : ℕ,
      (-1 : ℝ) ^ n * Real.milgramConst n 2 / (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 8)) =
      1 / 320 * (-16 + 160 * Real.log 2 + Real.pi * (-64 - 48 * DirichletBeta.catalanConstant +
        Real.pi * (12 + Real.pi + Real.log 64)) + 63 * (riemannZeta 3).re) := by
  refine eq_and_eq_of_rel
    (tsum_congr fun j ↦ Finset.sum_congr rfl fun i _ ↦ by push_cast; ring) (theorem_TH2_1 2).1
    (congrArg ((3 / 4 : ℝ) * ·) (tsum_congr fun n ↦ by push_cast; ring)) (theorem_TH2_1 2).2 ?_
  simp only [Nat.cast_ofNat, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton]
  norm_num
  simp only [← neg_div]
  rw [fracHarmonic_one_half, fracHarmonic_neg_half,
    show Real.log 4 = 2 * Real.log 2 by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow 2 2]; norm_num,
    show Real.log 64 = 6 * Real.log 2 by
      rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, Real.log_pow 2 6]; norm_num]
  ring

/-- Example of Theorem `\label{TH2}` (`\eqref{EQTH2.2}`, $k = 2$, lines 920–925). -/
theorem example_TH2_2_two :
    (∑' j : ℕ, ∑ i ∈ Finset.Icc 1 (j + 1),
      (-1 : ℝ) ^ j * 3 * Harmonic.oddHarmonic i 1 /
        ((i : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 9))) =
      1 / 960 * (288 + 736 * DirichletBeta.catalanConstant - 26 * Real.pi ^ 2 + 5 * Real.pi ^ 3 -
        8 * Real.pi * (16 + 23 * Real.log 2)) ∧
    (3 / 4 : ℝ) * ∑' n : ℕ,
      (-1 : ℝ) ^ n * Real.milgramConst n 2 / (((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 9)) =
      1 / 960 * (288 + 736 * DirichletBeta.catalanConstant - 26 * Real.pi ^ 2 + 5 * Real.pi ^ 3 -
        8 * Real.pi * (16 + 23 * Real.log 2)) := by
  refine eq_and_eq_of_rel
    (tsum_congr fun j ↦ Finset.sum_congr rfl fun i _ ↦ by push_cast; ring) (theorem_TH2_2 2).1
    (congrArg ((3 / 4 : ℝ) * ·) (tsum_congr fun n ↦ by push_cast; ring)) (theorem_TH2_2 2).2 ?_
  simp only [Nat.cast_ofNat, show (2 : ℕ) + 1 = 3 by decide,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty]
  norm_num
  simp only [← neg_div]
  rw [eq_add_of_sub_eq fracHarmonic_neg_quarter_sub_quarter,
    eq_add_of_sub_eq fracHarmonic_quarter_sub_three_quarter]
  ring


end Papers.arxiv_2308_01583
