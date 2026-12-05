module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, M. A. Kurkov, P. Vitale,
   "Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics", arXiv:2304.04857 (v2),
   https://arxiv.org/abs/2304.04857, DOI: https://doi.org/10.1007/JHEP11(2023)200. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_2304_04857.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic
import TauCeti.RingTheory.PowerSeries.CharacteristicSeries

/-!
# Scalar Universal Bernoulli Series and Matrix $\ell^\infty$ Operator Norm

This module formalizes the scalar generating function, coefficient decay bounds, convergence of
the Bernoulli power series for $G(p) = \frac{\mathrm{i}p}{2} + \frac{p}{2}\cot\frac{p}{2}$, and
the induced matrix $\ell^\infty$ operator norm bounds needed for the universal Poisson gauge model
of Section 1 (Eqs. (1.15), (1.16)) of V. G. Kupriyanov, M. A. Kurkov, and
P. Vitale, *Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics*
(`arXiv:2304.04857v2`).

## Main declarations

* `Papers.«arxiv-2304.04857».universalFunctionG`: The complex generating function
  $G(p) = \frac{\mathrm{i}p}{2} + \frac{p}{2}\cot\frac{p}{2}$ (Eq. (1.16)).
* `Papers.«arxiv-2304.04857».universalSeriesCoeff` and
  `Papers.«arxiv-2304.04857».universalSeriesCoeffPrinted`: The coefficients
  $B_n^+ / n!$ (`bernoulli' n / n!`) matching $G(p)$ and the printed $B_n^- / n!$
  (`bernoulli n / n!`), with `hasSum_universalSeries_eq_universalFunctionG` proving convergence
  for $0 < |p| < 2\pi$ and `hasSum_universalSeriesPrinted_eq` /
  `not_hasSum_universalSeriesPrinted_one` exposing the $n = 1$ sign discrepancy.
* `Papers.«arxiv-2304.04857».matInfNorm`: The induced $\ell^\infty$ operator norm on real
  $d \times d$ matrices, together with submultiplicativity, power bounds, and continuity
  (`isOpen_universalDomain` for $\|\mathrm{i}\hat{A}\|_\infty < 2\pi$).

## Source correspondence

* Section 1, Eq. (1.16) (lines 251–253): `universalFunctionG`, `universalSeriesCoeff`,
  `universalSeriesCoeffPrinted`, `hasSum_universalSeries_eq_universalFunctionG`,
  `hasSum_universalSeriesPrinted_eq`, `not_hasSum_universalSeriesPrinted_one`

## Formalization notes

In Section 1, Eq. (1.16) (`main.tex` lines 251–253, `arXiv:2304.04857v2`), the paper
writes $G(p) = \frac{\mathrm{i}p}{2} + \frac{p}{2}\cot\frac{p}{2} =
\sum_{n=0}^{\infty}\frac{(\mathrm{i}p)^n B_n^-}{n!}$ with $B_1^- = -1/2$. Using the generating
function identity $\frac{z}{1 - e^{-z}} = \frac{z}{2} + \frac{z}{2}\coth\frac{z}{2}$ at
$z = \mathrm{i}p$, the Taylor expansion of $\frac{\mathrm{i}p}{2} + \frac{p}{2}\cot\frac{p}{2}$ has
coefficient $+\frac{1}{2}$ at $n = 1$, i.e. $B_n^+$ (`bernoulli' n`), not $B_n^-$ (`bernoulli n`).
`universalSeriesCoeff` uses `bernoulli' n` to match $G(p)$ and solve the master equations, while
`hasSum_universalSeriesPrinted_eq` and `not_hasSum_universalSeriesPrinted_one` formalize the
discrepancy in the printed series. See `Papers/arxiv-2304.04857/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix Nat NNReal

section ScalarUniversalSeries

/-- The universal scalar generating function
$G(p) = \frac{\mathrm{i}p}{2} + \frac{p}{2} \cot\frac{p}{2}$ (Eq. (1.16), line 251). -/
noncomputable def universalFunctionG (p : ℂ) : ℂ :=
  (Complex.I * p) / 2 + (p / 2) * (Complex.cos (p / 2) / Complex.sin (p / 2))

lemma universalFunctionG_def (p : ℂ) :
    universalFunctionG p =
      (Complex.I * p) / 2 + (p / 2) * (Complex.cos (p / 2) / Complex.sin (p / 2)) := by
  rw [universalFunctionG]

/-- The $n$-th series coefficient $\frac{B_n^+}{n!}$ of $G(p) = \frac{\mathrm{i}p}{2} +
\frac{p}{2}\cot\frac{p}{2} = \sum_{n=0}^{\infty} \frac{(\mathrm{i}p)^n B_n^+}{n!}$, using
`bernoulli' n` with $B_1^+ = +1/2$ (sign-corrected form of Eq. (1.16)). -/
noncomputable def universalSeriesCoeff (n : ℕ) : ℝ :=
  (bernoulli' n : ℝ) / (Nat.factorial n : ℝ)

lemma universalSeriesCoeff_def (n : ℕ) :
    universalSeriesCoeff n = (bernoulli' n : ℝ) / (Nat.factorial n : ℝ) := by
  rw [universalSeriesCoeff]

@[simp]
lemma universalSeriesCoeff_zero : universalSeriesCoeff 0 = 1 := by
  simp [universalSeriesCoeff_def]

@[simp]
lemma universalSeriesCoeff_one : universalSeriesCoeff 1 = 1 / 2 := by
  simp [universalSeriesCoeff_def, bernoulli'_one]

/-- The literal printed $n$-th coefficient $\frac{B_n^-}{n!}$ in Eq. (1.16), using
`bernoulli n` with $B_1^- = -1/2$. -/
noncomputable def universalSeriesCoeffPrinted (n : ℕ) : ℝ :=
  (bernoulli n : ℝ) / (Nat.factorial n : ℝ)

lemma universalSeriesCoeffPrinted_def (n : ℕ) :
    universalSeriesCoeffPrinted n = (bernoulli n : ℝ) / (Nat.factorial n : ℝ) := by
  rw [universalSeriesCoeffPrinted]

@[simp]
lemma universalSeriesCoeffPrinted_zero : universalSeriesCoeffPrinted 0 = 1 := by
  simp [universalSeriesCoeffPrinted_def]

@[simp]
lemma universalSeriesCoeffPrinted_one : universalSeriesCoeffPrinted 1 = -1 / 2 := by
  simp [universalSeriesCoeffPrinted_def, bernoulli_one]

lemma universalSeriesCoeff_sub_printed (n : ℕ) :
    universalSeriesCoeff n - universalSeriesCoeffPrinted n = if n = 1 then 1 else 0 := by
  by_cases hn : n = 1
  · subst hn; simp [universalSeriesCoeff_one, universalSeriesCoeffPrinted_one]; norm_num
  · simp [universalSeriesCoeff_def, universalSeriesCoeffPrinted_def,
      bernoulli_eq_bernoulli'_of_ne_one hn, hn]

/-- The series coefficient bound $|B_n^+ / n!| \le 4 / (2\pi)^n$ valid for all $n \in \mathbb{N}$
via Euler's $\zeta(2k)$ formula (`hasSum_zeta_nat`) and $\zeta(2) = \pi^2 / 6$
(`hasSum_zeta_two`). -/
theorem abs_universalSeriesCoeff_le (n : ℕ) :
    |universalSeriesCoeff n| ≤ 4 / (2 * Real.pi) ^ n := by
  rcases n with _ | _ | m
  · norm_num [universalSeriesCoeff_zero]
  · rw [universalSeriesCoeff_one, pow_one, abs_of_pos (by norm_num)]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    rw [le_div_iff₀ hpi_pos]
    linarith
  · rw [universalSeriesCoeff_def]
    rcases Nat.even_or_odd (m + 2) with ⟨k, hk⟩ | hk
    · have hk' : m + 2 = 2 * k := by omega
      have hk_pos : k ≠ 0 := by omega
      have hzk := hasSum_zeta_nat hk_pos
      have hz2 := hasSum_zeta_two
      have hle_terms : ∀ j : ℕ, (1 : ℝ) / (j : ℝ) ^ (2 * k) ≤ 1 / (j : ℝ) ^ 2 := by
        intro j
        rcases j with _ | j
        · simp [hk_pos]
        · have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by norm_cast; omega
          have hk1 : 2 ≤ 2 * k := by omega
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hj1 hk1)
      have hsum_le :
          ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
              (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) ≤
            Real.pi ^ 2 / 6 :=
        hasSum_le hle_terms hzk hz2
      have hsum_nonneg :
          0 ≤ (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
              (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) :=
        hzk.nonneg fun _ ↦ by positivity
      have h_abs_eq :
          |(bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)| =
            (((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
                (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) * 2) /
              (2 * Real.pi) ^ (2 * k) := by
        have hpos_den : 0 < (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) := by positivity
        have hpow2 : (2 : ℝ) ^ (2 * k) = 2 * (2 : ℝ) ^ (2 * k - 1) := by
          rcases k with _ | k'
          · exact (hk_pos rfl).elim
          · have hexp : 2 * (k' + 1) = (2 * (k' + 1) - 1) + 1 := by omega
            conv_lhs => rw [hexp, pow_succ]
            ring
        rw [abs_div, abs_of_pos (by positivity : 0 < ((2 * k)! : ℝ))]
        have h1 :
            |(-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
                (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)| =
              ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
                (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) :=
          abs_of_nonneg hsum_nonneg
        rw [abs_div, abs_of_pos (by positivity : 0 < ((2 * k)! : ℝ)),
          abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (2 * k - 1)),
          abs_of_pos (by positivity : 0 < Real.pi ^ (2 * k))] at h1
        have hB :
            |(bernoulli (2 * k) : ℝ)| = (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) := by
          have hmul' := congrArg (· * ((2 * k)! : ℝ)) h1
          rw [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at hmul'
          have hmul :
              ((2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k)) * |(bernoulli (2 * k) : ℝ)| =
                ((2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k)) *
                  ((-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ)) := by
            calc
              ((2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k)) * |(bernoulli (2 * k) : ℝ)|
                = (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) * |(bernoulli (2 * k) : ℝ)| := by ring
              _ = (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
                    (bernoulli (2 * k) : ℝ) := hmul'
              _ = ((2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k)) *
                    ((-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ)) := by ring
          exact mul_left_cancel₀ hpos_den.ne' hmul
        rw [hB, mul_pow, hpow2]
        field_simp [hpos_den.ne']
      have hne1 : 2 * k ≠ 1 := by omega
      rw [hk', ← bernoulli_eq_bernoulli'_of_ne_one hne1, h_abs_eq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hpi3 : Real.pi < 3.15 := Real.pi_lt_d2
      have hpi2 : Real.pi ^ 2 / 6 * 2 ≤ 4 := by nlinarith [Real.pi_pos]
      linarith
    · have hodd : Odd (m + 2) := hk
      have hm_odd : bernoulli' (m + 2) = 0 := by
        rw [← bernoulli_eq_bernoulli'_of_ne_one (by omega)]
        exact bernoulli_eq_zero_of_odd hodd (by omega)
      simp only [hm_odd, Rat.cast_zero, zero_div, abs_zero]
      positivity

theorem abs_universalSeriesCoeffPrinted_le (n : ℕ) :
    |universalSeriesCoeffPrinted n| ≤ 4 / (2 * Real.pi) ^ n := by
  by_cases hn : n = 1
  · subst hn
    rw [universalSeriesCoeffPrinted_one, pow_one, abs_div, abs_neg, abs_one,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · rw [universalSeriesCoeffPrinted_def, bernoulli_eq_bernoulli'_of_ne_one hn]
    simpa [universalSeriesCoeff_def] using abs_universalSeriesCoeff_le n

theorem summable_universalSeries_norm {p : ℂ} (hp : ‖p‖ < 2 * Real.pi) :
    Summable fun n : ℕ ↦ ‖(universalSeriesCoeff n : ℂ) * (Complex.I * p) ^ n‖ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hr_nn : 0 ≤ ‖p‖ / (2 * Real.pi) := by positivity
  have hr_lt : ‖p‖ / (2 * Real.pi) < 1 := (div_lt_one hpi).mpr hp
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left 4)
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, div_pow]
  calc
    |universalSeriesCoeff n| * ‖p‖ ^ n
      ≤ (4 / (2 * Real.pi) ^ n) * ‖p‖ ^ n :=
        mul_le_mul_of_nonneg_right (abs_universalSeriesCoeff_le n) (by positivity)
    _ = 4 * (‖p‖ ^ n / (2 * Real.pi) ^ n) := by ring

/-- Convergence of the Bernoulli power series $\sum_{n=0}^{\infty} \frac{B_n^+}{n!} (\mathrm{i}p)^n$
to $G(p) = \frac{\mathrm{i}p}{2} + \frac{p}{2}\cot\frac{p}{2}$ for $0 < |p| < 2\pi$
(sign-corrected Eq. (1.16), line 251). -/
theorem hasSum_universalSeries_eq_universalFunctionG {p : ℂ}
    (hp0 : p ≠ 0) (hp : ‖p‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (universalSeriesCoeff n : ℂ) * (Complex.I * p) ^ n)
      (universalFunctionG p) := by
  let z : ℂ := Complex.I * p
  have hz0 : z ≠ 0 := mul_ne_zero Complex.I_ne_zero hp0
  have hz_norm : ‖z‖ < 2 * Real.pi := by simpa [z, norm_mul, Complex.norm_I] using hp
  have hexp_ne : 1 - Complex.exp (-z) ≠ 0 := by
    intro h0
    have hexp1 : Complex.exp (-z) = 1 := sub_eq_zero.mp h0 |>.symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Int.cast_zero, zero_mul, neg_eq_zero] at hk
      exact hz0 hk
    · have hk1 : (1 : ℝ) ≤ ‖(k : ℂ)‖ := by
        rw [Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs hk0
      have hge : 2 * Real.pi ≤ ‖z‖ := by
        have hneg : ‖-z‖ = ‖z‖ := norm_neg z
        have hk_norm : ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ = ‖(k : ℂ)‖ * (2 * Real.pi) := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        rw [← hneg, hk, hk_norm]
        nlinarith [Real.pi_pos]
      linarith
  have hsG : Summable fun n : ℕ ↦ (universalSeriesCoeff n : ℂ) * z ^ n :=
    (summable_universalSeries_norm hp).of_norm
  let e : ℕ → ℂ := fun n ↦ if n = 0 then 0 else -((-z) ^ n / (n ! : ℂ))
  have he_norm : Summable fun n : ℕ ↦ ‖e n‖ := by
    refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((NormedSpace.expSeries_div_hasSum_exp (x := ‖z‖)).summable)
    by_cases hn : n = 0
    · simp [e, hn]
    · simp only [e, hn, ↓reduceIte, norm_neg, norm_div, norm_pow, Complex.norm_natCast]
      exact le_rfl
  have he_hasSum : HasSum e (1 - Complex.exp (-z)) := by
    have hfun : e = fun n ↦ (if n = 0 then (1 : ℂ) else 0) - (-z) ^ n / (n ! : ℂ) := by
      ext n
      rcases n with _ | n <;> simp [e]
    rw [hfun]
    have h0 : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 0 1
    have h1 := NormedSpace.expSeries_div_hasSum_exp (-z)
    simpa [← Complex.exp_eq_exp_ℂ] using h0.sub h1
  have hprod :
      ((∑' n : ℕ, (universalSeriesCoeff n : ℂ) * z ^ n) * (1 - Complex.exp (-z))) =
        ∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n,
          ((universalSeriesCoeff kl.1 : ℂ) * z ^ kl.1) * e kl.2 := by
    rw [← he_hasSum.tsum_eq]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_universalSeries_norm hp) he_norm
  have hcoeff :
      ∀ n : ℕ,
        (∑ kl ∈ Finset.antidiagonal n,
          ((universalSeriesCoeff kl.1 : ℂ) * z ^ kl.1) * e kl.2) =
        if n = 1 then z else 0 := by
    intro n
    have hps := congrArg (PowerSeries.coeff n)
      (TauCeti.bernoulli'PowerSeries_mul_one_sub_exp_neg ℚ)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_X] at hps
    have hpsℂ := congrArg (algebraMap ℚ ℂ) hps
    rw [map_sum] at hpsℂ
    have hterm_eq :
        (∑ kl ∈ Finset.antidiagonal n,
          ((universalSeriesCoeff kl.1 : ℂ) * z ^ kl.1) * e kl.2) =
        (∑ kl ∈ Finset.antidiagonal n,
          algebraMap ℚ ℂ (PowerSeries.coeff kl.1 (bernoulli'PowerSeries ℚ) *
            PowerSeries.coeff kl.2 (1 - PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)))) *
          z ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
      have hc1 :
          (universalSeriesCoeff kl.1 : ℂ) =
            algebraMap ℚ ℂ (PowerSeries.coeff kl.1 (bernoulli'PowerSeries ℚ)) := by
        rw [TauCeti.coeff_bernoulli'PowerSeries]
        simp [universalSeriesCoeff_def, eq_ratCast]
      have hc2 :
          e kl.2 =
            algebraMap ℚ ℂ
              (PowerSeries.coeff kl.2 (1 - PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ))) *
              z ^ kl.2 := by
        simp only [e, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_rescale,
          PowerSeries.coeff_exp, eq_ratCast]
        rcases kl.2 with _ | m
        · simp
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Rat.cast_neg,
            Rat.cast_mul, Rat.cast_pow, Rat.cast_one, Rat.cast_div, Rat.cast_natCast]
          have hnegpow : (-z) ^ (m + 1) = (-1 : ℂ) ^ (m + 1) * z ^ (m + 1) := by
            rw [← neg_one_mul, mul_pow]
          rw [hnegpow]
          ring
      rw [hc1, hc2, ← hadd, pow_add, map_mul]
      ring
    rw [hterm_eq, hpsℂ]
    split_ifs with hn
    · subst hn; simp
    · simp
  have htsum_eq :
      (∑' n : ℕ, (universalSeriesCoeff n : ℂ) * z ^ n) * (1 - Complex.exp (-z)) = z := by
    rw [hprod]
    simp_rw [hcoeff]
    exact (hasSum_ite_eq (1 : ℕ) z).tsum_eq
  have hrat : z / (1 - Complex.exp (-z)) = universalFunctionG p := by
    have hpos_e : Complex.exp (Complex.I * (p / 2)) =
        Complex.cos (p / 2) + Complex.I * Complex.sin (p / 2) := by
      simpa [mul_comm] using Complex.exp_mul_I (p / 2)
    have hneg_e : Complex.exp (-(Complex.I * (p / 2))) =
        Complex.cos (p / 2) - Complex.I * Complex.sin (p / 2) := by
      have h := Complex.exp_mul_I (-(p / 2))
      rw [Complex.cos_neg, Complex.sin_neg] at h
      simpa [mul_comm, mul_neg, sub_eq_add_neg] using h
    have hsin :
        Complex.exp (Complex.I * (p / 2)) - Complex.exp (-(Complex.I * (p / 2))) =
          2 * Complex.I * Complex.sin (p / 2) := by
      rw [hpos_e, hneg_e]
      ring
    have hdiff_eq :
        Complex.exp (Complex.I * (p / 2)) * (1 - Complex.exp (-z)) =
          2 * Complex.I * Complex.sin (p / 2) := by
      have hmul :
          Complex.exp (Complex.I * (p / 2)) * Complex.exp (-z) =
            Complex.exp (-(Complex.I * (p / 2))) := by
        rw [← Complex.exp_add]
        congr 1
        dsimp [z]
        ring
      rw [mul_sub, mul_one, hmul, hsin]
    have hhalf_ne : Complex.exp (Complex.I * (p / 2)) ≠ 0 := Complex.exp_ne_zero _
    have hsin_ne : Complex.sin (p / 2) ≠ 0 := by
      intro h0
      have hprod0 : 2 * Complex.I * Complex.sin (p / 2) = 0 := by simp [h0]
      rw [← hdiff_eq] at hprod0
      rcases mul_eq_zero.mp hprod0 with h | h
      · exact hhalf_ne h
      · exact hexp_ne h
    rw [universalFunctionG_def]
    apply mul_right_cancel₀ (mul_ne_zero hhalf_ne hexp_ne)
    calc
      z / (1 - Complex.exp (-z)) * (Complex.exp (Complex.I * (p / 2)) * (1 - Complex.exp (-z)))
        = z * Complex.exp (Complex.I * (p / 2)) := by
          field_simp [hexp_ne]
      _ = (Complex.I * p) * (Complex.cos (p / 2) + Complex.I * Complex.sin (p / 2)) := by
          rw [hpos_e]
      _ = ((Complex.I * p) / 2 + p / 2 * (Complex.cos (p / 2) / Complex.sin (p / 2))) *
            (2 * Complex.I * Complex.sin (p / 2)) := by
          field_simp [Complex.I_ne_zero, hsin_ne]
          ring
      _ = ((Complex.I * p) / 2 + p / 2 * (Complex.cos (p / 2) / Complex.sin (p / 2))) *
            (Complex.exp (Complex.I * (p / 2)) * (1 - Complex.exp (-z))) := by
          rw [hdiff_eq]
  rw [← hrat]
  have hdiv : ∑' n : ℕ, (universalSeriesCoeff n : ℂ) * z ^ n = z / (1 - Complex.exp (-z)) :=
    eq_div_of_mul_eq hexp_ne htsum_eq
  simpa [z, hdiv] using hsG.hasSum

/-- The literal printed series in Eq. (1.16) (using `bernoulli n`) converges to
$G(p) - \mathrm{i}p$ for $0 < |p| < 2\pi$, differing from $G(p)$ by the $n = 1$ term
$-\mathrm{i}p$. -/
theorem hasSum_universalSeriesPrinted_eq {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (universalSeriesCoeffPrinted n : ℂ) * (Complex.I * p) ^ n)
      (universalFunctionG p - Complex.I * p) := by
  have h1 := hasSum_universalSeries_eq_universalFunctionG hp0 hp
  have hdiff : HasSum (fun n : ℕ ↦ if n = 1 then Complex.I * p else 0) (Complex.I * p) :=
    hasSum_ite_eq 1 (Complex.I * p)
  have hfun :
      (fun n : ℕ ↦ (universalSeriesCoeffPrinted n : ℂ) * (Complex.I * p) ^ n) =
        fun n : ℕ ↦
          (universalSeriesCoeff n : ℂ) * (Complex.I * p) ^ n -
            (if n = 1 then Complex.I * p else 0) := by
    ext n
    by_cases hn : n = 1
    · subst hn
      simp [universalSeriesCoeff_one, universalSeriesCoeffPrinted_one]
      ring
    · have hc := universalSeriesCoeff_sub_printed n
      simp only [hn, ↓reduceIte] at hc
      have hce : (universalSeriesCoeffPrinted n : ℂ) = (universalSeriesCoeff n : ℂ) := by
        exact_mod_cast (sub_eq_zero.mp hc).symm
      simp [hn, hce]
  rw [hfun]
  exact h1.sub hdiff

/-- Counterexample showing the literal printed series Eq. (1.16) (with $B_1^- = -1/2$)
does not sum to $G(p)$ at $p = 1$. -/
theorem not_hasSum_universalSeriesPrinted_one :
    ¬ HasSum (fun n : ℕ ↦ (universalSeriesCoeffPrinted n : ℂ) * (Complex.I * 1) ^ n)
      (universalFunctionG 1) := by
  intro h
  have hpi : ‖(1 : ℂ)‖ < 2 * Real.pi := by
    simp only [norm_one]
    linarith [Real.two_le_pi]
  have h2 := hasSum_universalSeriesPrinted_eq (p := (1 : ℂ)) one_ne_zero hpi
  have heq := h.unique h2
  have hI : Complex.I * (1 : ℂ) = 0 := by
    have hsub := sub_eq_zero.mpr heq.symm
    simp at hsub
  simp [Complex.I_ne_zero] at hI

end ScalarUniversalSeries

section MatrixInfNormAndConvergence

open scoped Matrix.Norms.Operator

variable {d : ℕ}

/-- The induced $\ell^\infty$ matrix operator norm $\max_i \sum_j |M_{ij}|$ on real
$d \times d$ matrices, agreeing with `Matrix.Norms.Operator`. -/
noncomputable def matInfNorm (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin d)).sup fun i : Fin d ↦ ∑ j : Fin d, ‖M i j‖₊ : ℝ≥0) : ℝ)

lemma matInfNorm_def (M : Matrix (Fin d) (Fin d) ℝ) :
    matInfNorm M =
      (((Finset.univ : Finset (Fin d)).sup fun i : Fin d ↦ ∑ j : Fin d, ‖M i j‖₊ : ℝ≥0) : ℝ) := by
  rw [matInfNorm]

private lemma matInfNorm_eq_operator_norm (M : Matrix (Fin d) (Fin d) ℝ) :
    matInfNorm M = ‖M‖ := by
  rw [matInfNorm_def, Matrix.linfty_opNorm_def]

@[simp]
lemma matInfNorm_zero : matInfNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  rw [matInfNorm_eq_operator_norm, norm_zero]

lemma matInfNorm_nonneg (M : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ matInfNorm M := by
  rw [matInfNorm_def]
  exact NNReal.coe_nonneg _

lemma matInfNorm_add_le (M N : Matrix (Fin d) (Fin d) ℝ) :
    matInfNorm (M + N) ≤ matInfNorm M + matInfNorm N := by
  simpa only [matInfNorm_eq_operator_norm] using norm_add_le M N

lemma matInfNorm_smul (c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    matInfNorm (c • M) = |c| * matInfNorm M := by
  simpa only [matInfNorm_eq_operator_norm, Real.norm_eq_abs] using norm_smul c M

lemma matInfNorm_mul_le (M N : Matrix (Fin d) (Fin d) ℝ) :
    matInfNorm (M * N) ≤ matInfNorm M * matInfNorm N := by
  simpa only [matInfNorm_eq_operator_norm] using Matrix.linfty_opNorm_mul M N

lemma abs_apply_le_matInfNorm (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |M i j| ≤ matInfNorm M := by
  simpa only [matInfNorm_eq_operator_norm, Real.norm_eq_abs] using
    Matrix.norm_apply_le_linfty_opNorm M i j

lemma sum_abs_row_le_matInfNorm (M : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    (∑ j : Fin d, |M i j|) ≤ matInfNorm M := by
  rw [matInfNorm_def]
  have hs : (∑ j : Fin d, |M i j|) = ↑(∑ j : Fin d, ‖M i j‖₊) := by
    simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
  rw [hs]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun i' : Fin d ↦ ∑ j : Fin d, ‖M i' j‖₊) (Finset.mem_univ i))

lemma matInfNorm_pow_le (M : Matrix (Fin d) (Fin d) ℝ) :
    ∀ {n : ℕ}, 1 ≤ n → matInfNorm (M ^ n) ≤ (matInfNorm M) ^ n
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    rw [pow_succ, pow_succ]
    calc
      matInfNorm (M ^ (n + 1) * M) ≤ matInfNorm (M ^ (n + 1)) * matInfNorm M :=
        matInfNorm_mul_le _ _
      _ ≤ (matInfNorm M) ^ (n + 1) * matInfNorm M :=
        mul_le_mul_of_nonneg_right (matInfNorm_pow_le M (by omega)) (matInfNorm_nonneg M)

lemma abs_pow_apply_le_matInfNorm (M : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (i j : Fin d) :
    |(M ^ n) i j| ≤ (matInfNorm M) ^ n := by
  rcases n with _ | n
  · simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  · exact (abs_apply_le_matInfNorm (M ^ (n + 1)) i j).trans (matInfNorm_pow_le M (by omega))

private lemma continuous_sum_univ {X : Type*} [TopologicalSpace X] {α M : Type*}
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] (s : Finset α) (f : α → X → M)
    (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

lemma continuous_matInfNorm_comp {X : Type*} [TopologicalSpace X]
    {M : X → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j : Fin d, Continuous (fun x ↦ M x i j)) :
    Continuous (fun x ↦ matInfNorm (M x)) := by
  unfold matInfNorm
  refine NNReal.continuous_coe.comp ?_
  have hrow : ∀ i : Fin d, Continuous (fun x ↦ ∑ j : Fin d, ‖M x i j‖₊) :=
    fun i ↦ continuous_sum_univ Finset.univ (fun j x ↦ ‖M x i j‖₊)
      fun j _ ↦ continuous_nnNorm.comp (hM i j)
  have hfold :
      ∀ s : Finset (Fin d),
        Continuous (fun x ↦ (s.sup fun i ↦ ∑ j : Fin d, ‖M x i j‖₊ : ℝ≥0)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have heq :
          (fun x ↦ ((insert a s).sup fun i ↦ ∑ j : Fin d, ‖M x i j‖₊ : ℝ≥0)) =
          fun x ↦ (∑ j : Fin d, ‖M x a j‖₊) ⊔ (s.sup fun i ↦ ∑ j : Fin d, ‖M x i j‖₊) := by
        funext x
        exact Finset.sup_insert
      rw [heq]
      exact (hrow a).sup ih
  exact hfold Finset.univ

lemma continuous_adjMatrix_entry (sc : LieStructureConstants d) (i j : Fin d) :
    Continuous (fun A : Fin d → ℝ ↦ adjMatrix sc A i j) := by
  have hfun : (fun A : Fin d → ℝ ↦ adjMatrix sc A i j) =
      fun A ↦ ∑ t : Fin d, sc.f t i j * A t := by
    ext A; exact adjMatrix_apply sc A i j
  rw [hfun]
  exact continuous_sum_univ Finset.univ (fun (t : Fin d) (A : Fin d → ℝ) ↦ sc.f t i j * A t)
    fun t _ ↦ continuous_const.mul (continuous_apply t)

lemma isOpen_universalDomain (sc : LieStructureConstants d) :
    IsOpen {A : Fin d → ℝ | matInfNorm (adjMatrix sc A) < 2 * Real.pi} :=
  isOpen_lt (continuous_matInfNorm_comp (continuous_adjMatrix_entry sc)) continuous_const

end MatrixInfNormAndConvergence

end Papers.arxiv_2304_04857
