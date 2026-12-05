module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Walter Van Assche, "Unique special solution for
discrete Painlevé II", arXiv:2308.07011 (v1), https://arxiv.org/abs/2308.07011 (DOI:
10.1080/10236198.2023.2294919). Original paper copyright (c) 2023 Walter Van Assche, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv-2308.07011/README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Verblunsky
public import Papers.arxiv_2308_07011.BesselMoments
public import Papers.arxiv_2308_07011.DerivativeRecurrence

import Papers.arxiv_2308_07011.SolutionBounds
import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Moment Recurrence and Unique Special Solution for Discrete Painlevé II

This module formalizes Lemma 2 and Theorem 1 (together with the unshifted discrete Painlevé II
uniqueness corollaries at $x_0 = \pm 1$) of `arXiv:2308.07011v1`:

* **Three-term moment recurrence (Lemma 2)**: for any $t \in \mathbb{R}$ and any sequence
  $a : \mathbb{Z} \to \mathbb{R}$ with $a_{-1} = -1$ and $a_n \in (-1, 1)$ ($n \ge 0$) solving the
  cleared discrete Painlevé II equation `IsClearedPainleveIISol t a`, the Fourier–Stieltjes
  moments $\mu_k = \int_{S^1} z^k \, d\nu(z)$ of the Verblunsky probability measure $\nu$
  satisfy $(n - 1)\mu_{n-1} + \frac{t}{2}(\mu_n - \mu_{n-2}) = 0$ for all $n \ge 1$ (with
  $\mu_{-1} = \mu_1$), and their real parts satisfy `IsPainleveMomentSeq t`.
* **Periwal–Shevitz Verblunsky solution**: for every $t \in \mathbb{R}$, the real Verblunsky
  coefficients `periwalShevitzVerblunsky t` of `periwalShevitzMeasure t` (extracted directly from
  the canonical OPUC parameters `Polynomial.opucGamma (periwalShevitzMeasure t)`) satisfy
  $a_{-1} = -1$, $-1 < a_n < 1$ for all $n \ge 0$, $a_0 = I_1(t) / I_0(t)$, and
  `IsClearedPainleveIISol t a` (hence `IsShiftedPainleveIISol t a` for $t \ne 0$).
* **Unique special solution of discrete Painlevé II (Theorem 1)**: for every $t \ne 0$,
  `periwalShevitzVerblunsky t` is the unique sequence $a : \mathbb{Z} \to \mathbb{R}$ solving
  $a_{n+1} + a_{n-1} = \frac{-2(n+1)a_n}{t(1 - a_n^2)}$ with $a_{-1} = -1$ and $-1 < a_n < 1$ for
  all $n \ge 0$. Shifting back via $x_{n+1} = \pm a_n$ and $\alpha = -2 / t$ yields the unique
  bounded special solutions of $x_{n+1} + x_{n-1} = \frac{\alpha n x_n}{1 - x_n^2}$ for every
  $\alpha \ne 0$ with $x_0 = 1$ and with $x_0 = -1$.
* **Sharpness and non-vacuity**: at $t = 0$ the cleared recurrence admits multiple bounded
  solutions, at $\alpha = 0$ no solution with $x_0 = 1$ stays in $(-1, 1)$, and at $t = 2$
  ($\alpha = -1$) `periwalShevitzVerblunsky 2` furnishes an explicit non-degenerate witness.

## Main declarations

* `moment_recurrence_of_isClearedPainleveIISol`,
  `moment_recurrence_nat_of_isClearedPainleveIISol`,
  `isPainleveMomentSeq_re_circleMoment`.
* `periwalShevitzOrthPoly`, `periwalShevitzVerblunsky`,
  `periwalShevitzVerblunsky_neg_one`, `periwalShevitzVerblunsky_mem_Ioo`,
  `periwalShevitzVerblunsky_zero`, `verblunskyMeasure_periwalShevitzVerblunsky`,
  `isClearedPainleveIISol_periwalShevitzVerblunsky`,
  `isShiftedPainleveIISol_periwalShevitzVerblunsky`.
* `verblunskyMeasure_eq_periwalShevitzMeasure_of_isShiftedPainleveIISol`,
  `eq_periwalShevitzVerblunsky_of_isShiftedPainleveIISol`,
  `unique_special_solution_shifted_dPII`,
  `unique_special_solution_dPII_one`,
  `unique_special_solution_dPII_neg_one`.
* `exists_distinct_isClearedPainleveIISol_zero`,
  `not_exists_isDiscretePainleveIISol_zero_one`,
  `witness_periwalShevitzVerblunsky_two`.

## Source correspondence

`main.tex` (`arXiv:2308.07011v1`):
* Section 2 (`\label{lem2}`, `\eqref{murec}`, `\eqref{ckn}`, `main.tex:188-232`):
  `moment_recurrence_of_isClearedPainleveIISol`,
  `moment_recurrence_nat_of_isClearedPainleveIISol`,
  `isPainleveMomentSeq_re_circleMoment`.
* Section 3 (`\label{thm1}`, `main.tex:69-74, 234-260`) and Section 1 (`\eqref{dPII}`,
  $x_0 = \pm 1$, `main.tex:52-66`):
  `periwalShevitzVerblunsky`, `periwalShevitzVerblunsky_zero`,
  `isClearedPainleveIISol_periwalShevitzVerblunsky`,
  `isShiftedPainleveIISol_periwalShevitzVerblunsky`,
  `verblunskyMeasure_eq_periwalShevitzMeasure_of_isShiftedPainleveIISol`,
  `eq_periwalShevitzVerblunsky_of_isShiftedPainleveIISol`,
  `unique_special_solution_shifted_dPII`,
  `unique_special_solution_dPII_one`,
  `unique_special_solution_dPII_neg_one`.
-/

public section
noncomputable section

open scoped Polynomial
open PaperLib

namespace Papers.arxiv_2308_07011

/-! ### 1. Three-term moment recurrence for Verblunsky measures (Lemma 2) -/

section MomentRecurrence

private lemma szegoPoly_one_ofReal (a : ℕ → ℝ) :
    Polynomial.szegoPoly (fun k : ℕ ↦ (a k : ℂ)) 1 =
      Polynomial.X - Polynomial.C (a 0 : ℂ) := by
  rw [Polynomial.szegoPoly_one, Complex.conj_ofReal]

private lemma szegoPoly_two_ofReal (a : ℕ → ℝ) :
    Polynomial.szegoPoly (fun k : ℕ ↦ (a k : ℂ)) 2 =
      Polynomial.X ^ 2 - Polynomial.C ((a 0 * (1 - a 1) : ℝ) : ℂ) * Polynomial.X -
        Polynomial.C (a 1 : ℂ) := by
  rw [Polynomial.szegoPoly_two, Complex.conj_ofReal, Complex.conj_ofReal]
  push_cast
  simp only [map_mul, map_sub, map_one]
  ring

private lemma szegoRhoSq_one_ofReal (a : ℕ → ℝ) :
    Polynomial.szegoRhoSq (fun k : ℕ ↦ (a k : ℂ)) 1 = 1 - a 0 ^ 2 := by
  rw [Polynomial.szegoRhoSq_def, Finset.prod_range_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

private lemma szegoRhoSq_two_ofReal (a : ℕ → ℝ) :
    Polynomial.szegoRhoSq (fun k : ℕ ↦ (a k : ℂ)) 2 = (1 - a 0 ^ 2) * (1 - a 1 ^ 2) := by
  rw [Polynomial.szegoRhoSq_def, Finset.prod_range_succ, Finset.prod_range_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma circlePolyInner_X_pow_szegoPoly_one (a : ℕ → ℝ) (n : ℕ) :
    let ac : ℕ → ℂ := fun k ↦ (a k : ℂ)
    let ν := MeasureTheory.verblunskyMeasure ac
    MeasureTheory.circlePolyInner ν (Polynomial.X ^ n) (Polynomial.szegoPoly ac 1) =
      MeasureTheory.circleZMoment ν ((n : ℤ) - 1) -
        (a 0 : ℂ) * MeasureTheory.circleZMoment ν (n : ℤ) := by
  dsimp only
  let ac : ℕ → ℂ := fun k ↦ (a k : ℂ)
  let ν := MeasureTheory.verblunskyMeasure ac
  rw [szegoPoly_one_ofReal, MeasureTheory.circlePolyInner_sub_right,
    show Polynomial.C (a 0 : ℂ) = Polynomial.C (a 0 : ℂ) * 1 by rw [mul_one],
    MeasureTheory.circlePolyInner_C_mul_right, Complex.conj_ofReal]
  have h1 : MeasureTheory.circlePolyInner ν (Polynomial.X ^ n) Polynomial.X =
      MeasureTheory.circleZMoment ν ((n : ℤ) - 1) := by
    simpa using MeasureTheory.circlePolyInner_X_pow ν n 1
  have h0 : MeasureTheory.circlePolyInner ν (Polynomial.X ^ n) 1 =
      MeasureTheory.circleZMoment ν (n : ℤ) := by
    simpa using MeasureTheory.circlePolyInner_X_pow ν n 0
  rw [h1, h0]

private lemma circlePolyInner_X_pow_szegoPoly_two (a : ℕ → ℝ) (n : ℕ) :
    let ac : ℕ → ℂ := fun k ↦ (a k : ℂ)
    let ν := MeasureTheory.verblunskyMeasure ac
    MeasureTheory.circlePolyInner ν (Polynomial.X ^ n) (Polynomial.szegoPoly ac 2) =
      MeasureTheory.circleZMoment ν ((n : ℤ) - 2) -
        ((a 0 * (1 - a 1) : ℝ) : ℂ) * MeasureTheory.circleZMoment ν ((n : ℤ) - 1) -
        (a 1 : ℂ) * MeasureTheory.circleZMoment ν (n : ℤ) := by
  dsimp only
  let ac : ℕ → ℂ := fun k ↦ (a k : ℂ)
  let ν := MeasureTheory.verblunskyMeasure ac
  rw [szegoPoly_two_ofReal, MeasureTheory.circlePolyInner_sub_right,
    MeasureTheory.circlePolyInner_sub_right, MeasureTheory.circlePolyInner_C_mul_right,
    show Polynomial.C (a 1 : ℂ) = Polynomial.C (a 1 : ℂ) * 1 by rw [mul_one],
    MeasureTheory.circlePolyInner_C_mul_right, Complex.conj_ofReal, Complex.conj_ofReal]
  have h2 : MeasureTheory.circlePolyInner ν (Polynomial.X ^ n) (Polynomial.X ^ 2) =
      MeasureTheory.circleZMoment ν ((n : ℤ) - 2) := by
    simpa using MeasureTheory.circlePolyInner_X_pow ν n 2
  have h1 : MeasureTheory.circlePolyInner ν (Polynomial.X ^ n) Polynomial.X =
      MeasureTheory.circleZMoment ν ((n : ℤ) - 1) := by
    simpa using MeasureTheory.circlePolyInner_X_pow ν n 1
  have h0 : MeasureTheory.circlePolyInner ν (Polynomial.X ^ n) 1 =
      MeasureTheory.circleZMoment ν (n : ℤ) := by
    simpa using MeasureTheory.circlePolyInner_X_pow ν n 0
  rw [h2, h1, h0]

private lemma circlePolyInner_szegoPoly_one_left {μ : MeasureTheory.Measure Circle}
    [MeasureTheory.IsFiniteMeasure μ] {N k : ℕ} {Φ : ℕ → ℂ[X]}
    (hΦ : Polynomial.IsCircleMonicOrthogonalUpTo μ N Φ) (hk : k ≤ N) :
    MeasureTheory.circlePolyInner μ (Φ k) 1 = if k = 0 then (μ.real Set.univ : ℂ) else 0 := by
  split_ifs with hk0
  · subst hk0
    rw [Polynomial.zero_eq_one_of_isCircleMonicOrthogonalUpTo hΦ,
      ← MeasureTheory.ofReal_circlePolyNormSq, MeasureTheory.circlePolyNormSq_one]
  · have hdeg0 : (1 : ℂ[X]).degree < (k : WithBot ℕ) := by
      rw [Polynomial.degree_one]
      exact WithBot.coe_lt_coe.mpr (Nat.pos_of_ne_zero hk0)
    exact Polynomial.circlePolyInner_eq_zero_of_degree_lt_of_upTo hΦ hk hdeg0

/-- **Lemma 2 (`\label{lem2}`, `\eqref{murec}`)**: for any $t \in \mathbb{R}$ and any sequence
$a : \mathbb{Z} \to \mathbb{R}$ with $a_{-1} = -1$ and $a_n \in (-1, 1)$ ($n \ge 0$) solving
`IsClearedPainleveIISol t a`, the Fourier–Stieltjes moments
$\mu_k = \int_{S^1} z^k \, d\nu(z)$ of the Verblunsky measure $\nu$ satisfy
$$(n - 1)\mu_{n-1} + \frac{t}{2}(\mu_n - \mu_{n-2}) = 0$$
for every $n \ge 1$. -/
theorem moment_recurrence_of_isClearedPainleveIISol {t : ℝ} {a : ℤ → ℝ}
    (ha_init : a (-1) = -1) (ha_bound : ∀ n : ℕ, -1 < a n ∧ a n < 1)
    (hrec : IsClearedPainleveIISol t a) {n : ℕ} (hn : 1 ≤ n) :
    let ν := MeasureTheory.verblunskyMeasure (fun k : ℕ ↦ (a k : ℂ))
    ((n : ℂ) - 1) * MeasureTheory.circleZMoment ν ((n : ℤ) - 1) +
      ((t / 2 : ℝ) : ℂ) *
        (MeasureTheory.circleZMoment ν (n : ℤ) -
          MeasureTheory.circleZMoment ν ((n : ℤ) - 2)) = 0 := by
  dsimp only
  let b : ℕ → ℝ := fun k ↦ a k
  let ac : ℕ → ℂ := fun k ↦ (b k : ℂ)
  let ν := MeasureTheory.verblunskyMeasure ac
  have hac : ∀ k : ℕ, ‖ac k‖ < 1 := fun k ↦ by
    dsimp [ac, b]; rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr (ha_bound k)
  have : MeasureTheory.IsProbabilityMeasure ν :=
    MeasureTheory.isProbabilityMeasure_verblunskyMeasure hac
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have heven : MeasureTheory.circleZMoment ν (-1) = MeasureTheory.circleZMoment ν 1 :=
      MeasureTheory.circleZMoment_neg_verblunskyMeasure_ofReal ha_bound 1
    change (((1 : ℕ) : ℂ) - 1) * MeasureTheory.circleZMoment ν (((1 : ℕ) : ℤ) - 1) +
        ((t / 2 : ℝ) : ℂ) *
          (MeasureTheory.circleZMoment ν ((1 : ℕ) : ℤ) -
            MeasureTheory.circleZMoment ν (((1 : ℕ) : ℤ) - 2)) = 0
    rw [Nat.cast_one, Nat.cast_one, sub_self, zero_mul, zero_add,
      show (1 : ℤ) - 2 = -1 by omega, heven, sub_self, mul_zero]
  · have hΦ : Polynomial.IsCircleMonicOrthogonalSeq ν (Polynomial.szegoPoly ac) :=
      Polynomial.isCircleMonicOrthogonalSeq_verblunskyMeasure hac
    let c : ℕ → ℂ := fun k ↦
      MeasureTheory.circlePolyInner ν (Polynomial.X ^ n) (Polynomial.szegoPoly ac k) /
        (MeasureTheory.circlePolyNormSq ν (Polynomial.szegoPoly ac k) : ℂ)
    have hmon : (Polynomial.X : ℂ[X]) ^ n =
        ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * Polynomial.szegoPoly ac k :=
      Polynomial.X_pow_eq_sum_of_isCircleMonicOrthogonalUpTo
        (Polynomial.isCircleMonicOrthogonalSeq_iff_forall_upTo.mp hΦ n) le_rfl
    have hderiv_lhs : ((Polynomial.X : ℂ[X]) ^ n).derivative =
        Polynomial.C (n : ℂ) * Polynomial.X ^ (n - 1) := by
      rw [Polynomial.derivative_X_pow]
    have hderiv_rhs :
        (∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * Polynomial.szegoPoly ac k).derivative =
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C (c k) * (Polynomial.szegoPoly ac k).derivative := by
      rw [Polynomial.derivative_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.derivative_C_mul]
    have hderiv_eq : Polynomial.C (n : ℂ) * Polynomial.X ^ (n - 1) =
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (c k) * (Polynomial.szegoPoly ac k).derivative := by
      rw [← hderiv_lhs, ← hderiv_rhs, hmon]
    have hinner_lhs :
        MeasureTheory.circlePolyInner ν (Polynomial.C (n : ℂ) * Polynomial.X ^ (n - 1)) 1 =
          (n : ℂ) * MeasureTheory.circleZMoment ν ((n : ℤ) - 1) := by
      rw [MeasureTheory.circlePolyInner_C_mul_left,
        show (1 : ℂ[X]) = Polynomial.X ^ 0 from (pow_zero Polynomial.X).symm,
        MeasureTheory.circlePolyInner_X_pow, Nat.cast_zero, sub_zero,
        show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega]
    have hinner_term : ∀ k ∈ Finset.range (n + 1),
        MeasureTheory.circlePolyInner ν
            (Polynomial.C (c k) * (Polynomial.szegoPoly ac k).derivative) 1 =
          if k = 1 then c 1 else if k = 2 then c 2 * (painleveDerivCoeff t a 2 : ℂ) else 0 := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [MeasureTheory.circlePolyInner_C_mul_left]
      rcases k with _ | _ | _ | m
      · simp
      · have hd1 : (Polynomial.szegoPoly ac 1).derivative = Polynomial.szegoPoly ac 0 := by
          rw [szegoPoly_one_ofReal, Polynomial.derivative_sub, Polynomial.derivative_X,
            Polynomial.derivative_C, sub_zero, Polynomial.szegoPoly_zero]
        rw [hd1, circlePolyInner_szegoPoly_one_left
            (Polynomial.isCircleMonicOrthogonalSeq_iff_forall_upTo.mp hΦ n) (by omega),
          MeasureTheory.probReal_univ, Complex.ofReal_one]
        simp
      · have hd2 : (Polynomial.szegoPoly ac 2).derivative =
            Polynomial.C (2 : ℂ) * Polynomial.szegoPoly ac 1 +
              Polynomial.C (painleveDerivCoeff t a 2 : ℂ) * Polynomial.szegoPoly ac 0 := by
          have h2 := derivative_szegoPoly_of_isClearedPainleveIISol ha_init ha_bound hrec
            (show 1 ≤ 2 by omega)
          rw [show ((2 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) by omega,
            show ((2 : ℕ) : ℤ) - 2 = ((0 : ℕ) : ℤ) by omega,
            szegoPolyExt_natCast, szegoPolyExt_natCast] at h2
          exact h2
        rw [hd2, MeasureTheory.circlePolyInner_add_left, MeasureTheory.circlePolyInner_C_mul_left,
          MeasureTheory.circlePolyInner_C_mul_left,
          circlePolyInner_szegoPoly_one_left
            (Polynomial.isCircleMonicOrthogonalSeq_iff_forall_upTo.mp hΦ n) (by omega),
          circlePolyInner_szegoPoly_one_left
            (Polynomial.isCircleMonicOrthogonalSeq_iff_forall_upTo.mp hΦ n) (by omega),
          MeasureTheory.probReal_univ, Complex.ofReal_one]
        simp only [one_ne_zero, ↓reduceIte, mul_zero, zero_add, mul_one,
          show ¬ ((2 : ℕ) = 1) by omega]
      · have hkm3 : 1 ≤ m + 3 := by omega
        have hd3 := derivative_szegoPoly_of_isClearedPainleveIISol ha_init ha_bound hrec hkm3
        rw [show ((m + 3 : ℕ) : ℤ) - 1 = ((m + 2 : ℕ) : ℤ) by omega,
          show ((m + 3 : ℕ) : ℤ) - 2 = ((m + 1 : ℕ) : ℤ) by omega,
          szegoPolyExt_natCast, szegoPolyExt_natCast] at hd3
        rw [hd3, MeasureTheory.circlePolyInner_add_left, MeasureTheory.circlePolyInner_C_mul_left,
          MeasureTheory.circlePolyInner_C_mul_left,
          circlePolyInner_szegoPoly_one_left
            (Polynomial.isCircleMonicOrthogonalSeq_iff_forall_upTo.mp hΦ n) (by omega),
          circlePolyInner_szegoPoly_one_left
            (Polynomial.isCircleMonicOrthogonalSeq_iff_forall_upTo.mp hΦ n) (by omega)]
        simp only [show m + 2 ≠ 0 by omega, show m + 1 ≠ 0 by omega,
          show m + 3 ≠ 1 by omega, show m + 3 ≠ 2 by omega, ↓reduceIte, mul_zero, add_zero]
    have hsum_eq : (n : ℂ) * MeasureTheory.circleZMoment ν ((n : ℤ) - 1) =
        c 1 + c 2 * (painleveDerivCoeff t a 2 : ℂ) := by
      have h1 := congrArg (fun P : ℂ[X] ↦ MeasureTheory.circlePolyInner ν P 1) hderiv_eq
      rw [hinner_lhs, MeasureTheory.circlePolyInner_sum_left] at h1
      have hsum_split :
          (∑ k ∈ Finset.range (n + 1),
            MeasureTheory.circlePolyInner ν
              (Polynomial.C (c k) * (Polynomial.szegoPoly ac k).derivative) 1) =
            c 1 + c 2 * (painleveDerivCoeff t a 2 : ℂ) := by
        rw [Finset.sum_congr rfl hinner_term,
          ← Finset.add_sum_erase _ _
            (Finset.mem_range.mpr (by omega : 1 < n + 1)),
          ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr
              ⟨by omega, Finset.mem_range.mpr (by omega : 2 < n + 1)⟩),
          Finset.sum_eq_zero (fun k hk ↦ by
            have hk2 : k ≠ 2 := (Finset.mem_erase.mp hk).1
            have hk1 : k ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [hk1, hk2])]
        simp
      exact h1.trans hsum_split
    have hc1 : c 1 =
        (MeasureTheory.circleZMoment ν ((n : ℤ) - 1) -
          (a 0 : ℂ) * MeasureTheory.circleZMoment ν (n : ℤ)) /
          ((1 - a 0 ^ 2 : ℝ) : ℂ) := by
      dsimp [c]
      rw [circlePolyInner_X_pow_szegoPoly_one b n,
        MeasureTheory.circlePolyNormSq_verblunskyMeasure hac 1, szegoRhoSq_one_ofReal]
      rfl
    have hc2 : c 2 =
        (MeasureTheory.circleZMoment ν ((n : ℤ) - 2) -
          ((a 0 * (1 - a 1) : ℝ) : ℂ) * MeasureTheory.circleZMoment ν ((n : ℤ) - 1) -
          (a 1 : ℂ) * MeasureTheory.circleZMoment ν (n : ℤ)) /
          (((1 - a 0 ^ 2) * (1 - a 1 ^ 2) : ℝ) : ℂ) := by
      dsimp [c]
      rw [circlePolyInner_X_pow_szegoPoly_two b n,
        MeasureTheory.circlePolyNormSq_verblunskyMeasure hac 2, szegoRhoSq_two_ofReal]
      rfl
    have hB2 : (painleveDerivCoeff t a 2 : ℂ) =
        (((t / 2) * (1 - a 0 ^ 2) * (1 - a 1 ^ 2) : ℝ) : ℂ) := by
      rw [painleveDerivCoeff_def]
      norm_num
    have ha01 : (t / 2) * (1 - a 0 ^ 2) * a 1 = (t / 2) * (1 - a 0 ^ 2) - a 0 := by
      have h0 := (isClearedPainleveIISol_iff t a).mp hrec 0
      rw [show ((0 : ℕ) : ℤ) - 1 = -1 by omega, ha_init] at h0
      norm_num at h0
      linarith
    have ha01_c : ((t : ℂ) / 2) * (1 - (a 0 : ℂ) ^ 2) * (a 1 : ℂ) =
        ((t : ℂ) / 2) * (1 - (a 0 : ℂ) ^ 2) - (a 0 : ℂ) := by
      exact_mod_cast ha01
    have h1a0_r : 1 - a 0 ^ 2 ≠ 0 := by
      have h0 : -1 < a 0 ∧ a 0 < 1 := ha_bound 0
      have hsq : a 0 ^ 2 < 1 := by rw [sq]; nlinarith [h0.1, h0.2]
      linarith
    have h1a1_r : 1 - a 1 ^ 2 ≠ 0 := by
      have h1' : -1 < a 1 ∧ a 1 < 1 := ha_bound 1
      have hsq : a 1 ^ 2 < 1 := by rw [sq]; nlinarith [h1'.1, h1'.2]
      linarith
    have h1a0 : (1 - (a 0 : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1a0_r
    have h1a1 : (1 - (a 1 : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1a1_r
    rw [hc1, hc2, hB2] at hsum_eq
    push_cast at hsum_eq
    have hcancel :
        (MeasureTheory.circleZMoment ν ((n : ℤ) - 2) -
          (a 0 : ℂ) * (1 - (a 1 : ℂ)) * MeasureTheory.circleZMoment ν ((n : ℤ) - 1) -
          (a 1 : ℂ) * MeasureTheory.circleZMoment ν (n : ℤ)) /
          ((1 - (a 0 : ℂ) ^ 2) * (1 - (a 1 : ℂ) ^ 2)) *
          ((t : ℂ) / 2 * (1 - (a 0 : ℂ) ^ 2) * (1 - (a 1 : ℂ) ^ 2)) =
        ((t : ℂ) / 2 * (1 - (a 0 : ℂ) ^ 2)) *
          (MeasureTheory.circleZMoment ν ((n : ℤ) - 2) -
            (a 0 : ℂ) * (1 - (a 1 : ℂ)) * MeasureTheory.circleZMoment ν ((n : ℤ) - 1) -
            (a 1 : ℂ) * MeasureTheory.circleZMoment ν (n : ℤ)) /
          (1 - (a 0 : ℂ) ^ 2) := by
      field_simp [h1a0, h1a1]
    rw [hcancel, ← add_div, eq_div_iff h1a0] at hsum_eq
    have hprod_id :
        ((t : ℂ) / 2 * (1 - (a 0 : ℂ) ^ 2)) * ((a 0 : ℂ) * (1 - (a 1 : ℂ))) =
          (a 0 : ℂ) * (a 0 : ℂ) := by
      have hr : ((t / 2) * (1 - a 0 ^ 2)) * (a 0 * (1 - a 1)) = a 0 * a 0 := by
        linear_combination -a 0 * ha01
      exact_mod_cast hr
    have hsimp :
        (MeasureTheory.circleZMoment ν ((n : ℤ) - 1) -
            (a 0 : ℂ) * MeasureTheory.circleZMoment ν (n : ℤ)) +
          ((t : ℂ) / 2 * (1 - (a 0 : ℂ) ^ 2)) *
            (MeasureTheory.circleZMoment ν ((n : ℤ) - 2) -
              (a 0 : ℂ) * (1 - (a 1 : ℂ)) * MeasureTheory.circleZMoment ν ((n : ℤ) - 1) -
              (a 1 : ℂ) * MeasureTheory.circleZMoment ν (n : ℤ)) =
        (1 - (a 0 : ℂ) ^ 2) *
          (MeasureTheory.circleZMoment ν ((n : ℤ) - 1) -
            ((t : ℂ) / 2) * MeasureTheory.circleZMoment ν (n : ℤ) +
            ((t : ℂ) / 2) * MeasureTheory.circleZMoment ν ((n : ℤ) - 2)) := by
      linear_combination
        -MeasureTheory.circleZMoment ν ((n : ℤ) - 1) * hprod_id -
          MeasureTheory.circleZMoment ν (n : ℤ) * ha01_c
    rw [hsimp] at hsum_eq
    have hdiv := mul_left_cancel₀ h1a0 (by linear_combination hsum_eq :
      (1 - (a 0 : ℂ) ^ 2) * ((n : ℂ) * MeasureTheory.circleZMoment ν ((n : ℤ) - 1)) =
        (1 - (a 0 : ℂ) ^ 2) *
          (MeasureTheory.circleZMoment ν ((n : ℤ) - 1) -
            ((t : ℂ) / 2) * MeasureTheory.circleZMoment ν (n : ℤ) +
            ((t : ℂ) / 2) * MeasureTheory.circleZMoment ν ((n : ℤ) - 2)))
    push_cast
    linear_combination hdiv

/-- Natural-indexed form of Lemma 2 for $n \ge 2$:
$(n - 1)\mu_{n-1} + \frac{t}{2}(\mu_n - \mu_{n-2}) = 0$. -/
theorem moment_recurrence_nat_of_isClearedPainleveIISol {t : ℝ} {a : ℤ → ℝ}
    (ha_init : a (-1) = -1) (ha_bound : ∀ n : ℕ, -1 < a n ∧ a n < 1)
    (hrec : IsClearedPainleveIISol t a) {n : ℕ} (hn : 2 ≤ n) :
    let ν := MeasureTheory.verblunskyMeasure (fun k : ℕ ↦ (a k : ℂ))
    ((n : ℂ) - 1) * MeasureTheory.circleZMoment ν (n - 1) +
      ((t / 2 : ℝ) : ℂ) *
        (MeasureTheory.circleZMoment ν n - MeasureTheory.circleZMoment ν (n - 2)) = 0 := by
  dsimp only
  have h := moment_recurrence_of_isClearedPainleveIISol ha_init ha_bound hrec (by omega : 1 ≤ n)
  dsimp only at h
  have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hn2' : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  rw [← hn1, ← hn2'] at h ⊢
  exact h

/-- The real parts of the natural moments of the Verblunsky measure associated to a bounded
solution of `IsClearedPainleveIISol t a` satisfy `IsPainleveMomentSeq t`. -/
theorem isPainleveMomentSeq_re_circleMoment {t : ℝ} {a : ℤ → ℝ}
    (ha_init : a (-1) = -1) (ha_bound : ∀ n : ℕ, -1 < a n ∧ a n < 1)
    (hrec : IsClearedPainleveIISol t a) :
    IsPainleveMomentSeq t
      (fun n : ℕ ↦ (MeasureTheory.circleZMoment (MeasureTheory.verblunskyMeasure
        (fun k : ℕ ↦ (a k : ℂ))) n).re) := by
  rw [isPainleveMomentSeq_iff_succ]
  intro n
  have h := moment_recurrence_nat_of_isClearedPainleveIISol ha_init ha_bound hrec
    (show 2 ≤ n + 2 by omega)
  have hre := congrArg Complex.re h
  rw [show ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) by omega,
    show ((n + 2 : ℕ) : ℤ) - 2 = (n : ℤ) by omega] at hre
  simp only [Nat.cast_add, Nat.cast_ofNat, Complex.add_re, Complex.mul_re,
    Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.one_re, Complex.zero_re, sub_zero, zero_mul] at hre
  norm_num at hre
  push_cast at hre ⊢
  linarith

end MomentRecurrence

/-! ### 2. The Periwal–Shevitz special solution -/

section PeriwalShevitzSolution

/-- The canonical monic orthogonal polynomial sequence on `Circle` for `periwalShevitzMeasure t`,
given directly by `Polynomial.opucPhi`. -/
def periwalShevitzOrthPoly (t : ℝ) : ℕ → ℂ[X] :=
  Polynomial.opucPhi (periwalShevitzMeasure t)

theorem periwalShevitzOrthPoly_def (t : ℝ) :
    periwalShevitzOrthPoly t = Polynomial.opucPhi (periwalShevitzMeasure t) := by rfl

theorem isCircleMonicOrthogonalSeq_periwalShevitzOrthPoly (t : ℝ) :
    Polynomial.IsCircleMonicOrthogonalSeq (periwalShevitzMeasure t) (periwalShevitzOrthPoly t) :=
  Polynomial.isCircleMonicOrthogonalSeq_opucPhi (infinite_support_periwalShevitzMeasure t)

/-- The real Verblunsky coefficient sequence $a_n^*(t)$ ($n \ge -1$, with $a_{-1}^*(t) = -1$)
associated to the Periwal–Shevitz probability measure `periwalShevitzMeasure t`, defined via
the canonical OPUC Verblunsky coefficients `Polynomial.opucGamma`. -/
def periwalShevitzVerblunsky (t : ℝ) : ℤ → ℝ :=
  Polynomial.verblunskyExt
    (fun n : ℕ ↦ (Polynomial.opucGamma (periwalShevitzMeasure t) n).re)

theorem periwalShevitzVerblunsky_def (t : ℝ) :
    periwalShevitzVerblunsky t = Polynomial.verblunskyExt
      (fun n : ℕ ↦ (Polynomial.opucGamma (periwalShevitzMeasure t) n).re) := by rfl

/-- At index `-1`, `periwalShevitzVerblunsky t (-1) = -1`. -/
@[simp, grind =] theorem periwalShevitzVerblunsky_neg_one (t : ℝ) :
    periwalShevitzVerblunsky t (-1) = -1 :=
  Polynomial.verblunskyExt_neg_one _

/-- Every coefficient `periwalShevitzVerblunsky t n` ($n \in \mathbb{N}$) lies in `(-1, 1)`. -/
theorem periwalShevitzVerblunsky_mem_Ioo (t : ℝ) (n : ℕ) :
    -1 < periwalShevitzVerblunsky t n ∧ periwalShevitzVerblunsky t n < 1 := by
  rw [periwalShevitzVerblunsky_def, Polynomial.verblunskyExt_natCast]
  have hΦ := isCircleMonicOrthogonalSeq_periwalShevitzOrthPoly t
  have him : (Polynomial.opucGamma (periwalShevitzMeasure t) n).im = 0 := by
    rw [← Polynomial.verblunskyCoeffOfPoly_opucPhi]
    refine Polynomial.im_verblunskyCoeffOfPoly_eq_zero hΦ (fun k ↦ ?_) n
    rw [MeasureTheory.circleZMoment_def, integral_zpow_periwalShevitzMeasure, Complex.ofReal_im]
  have hlt : ‖Polynomial.opucGamma (periwalShevitzMeasure t) n‖ < 1 :=
    Polynomial.norm_opucGamma_lt_one (infinite_support_periwalShevitzMeasure t) n
  have habs : |(Polynomial.opucGamma (periwalShevitzMeasure t) n).re| < 1 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    have hre_eq : ((Polynomial.opucGamma (periwalShevitzMeasure t) n).re : ℂ) =
        Polynomial.opucGamma (periwalShevitzMeasure t) n :=
      Complex.ext rfl (by simp [him])
    rwa [hre_eq]
  exact abs_lt.mp habs

private lemma ofReal_periwalShevitzVerblunsky_eq (t : ℝ) (n : ℕ) :
    (periwalShevitzVerblunsky t n : ℂ) =
      Polynomial.opucGamma (periwalShevitzMeasure t) n := by
  rw [periwalShevitzVerblunsky_def, Polynomial.verblunskyExt_natCast]
  have hΦ := isCircleMonicOrthogonalSeq_periwalShevitzOrthPoly t
  have him : (Polynomial.opucGamma (periwalShevitzMeasure t) n).im = 0 := by
    rw [← Polynomial.verblunskyCoeffOfPoly_opucPhi]
    refine Polynomial.im_verblunskyCoeffOfPoly_eq_zero hΦ (fun k ↦ ?_) n
    rw [MeasureTheory.circleZMoment_def, integral_zpow_periwalShevitzMeasure, Complex.ofReal_im]
  exact Complex.ext rfl (by simp [him])

private lemma periwalShevitzOrthPoly_eq_szegoPoly (t : ℝ) (n : ℕ) :
    periwalShevitzOrthPoly t n =
      Polynomial.szegoPoly (fun k : ℕ ↦ (periwalShevitzVerblunsky t k : ℂ)) n := by
  rw [periwalShevitzOrthPoly_def,
    Polynomial.opucPhi_eq_szegoPoly (infinite_support_periwalShevitzMeasure t) n]
  congr 1; funext k; exact (ofReal_periwalShevitzVerblunsky_eq t k).symm

/-- The initial Verblunsky coefficient of `periwalShevitzMeasure t` is $I_1(t) / I_0(t)$. -/
theorem periwalShevitzVerblunsky_zero (t : ℝ) :
    periwalShevitzVerblunsky t 0 = Real.besselI 1 t / Real.besselI 0 t := by
  apply Complex.ofReal_injective
  have hΦ := isCircleMonicOrthogonalSeq_periwalShevitzOrthPoly t
  have hΦ1 := Polynomial.isCircleMonicOrthogonalSeq_iff_forall_upTo.mp hΦ 1
  have horth : MeasureTheory.circlePolyInner (periwalShevitzMeasure t)
      (periwalShevitzOrthPoly t 1) (periwalShevitzOrthPoly t 0) = 0 :=
    (Polynomial.isCircleMonicOrthogonalSeq_iff.mp hΦ).2.2.1 0 1 (by omega)
  rw [periwalShevitzOrthPoly_eq_szegoPoly t 1, szegoPoly_one_ofReal,
    Polynomial.zero_eq_one_of_isCircleMonicOrthogonalUpTo hΦ1,
    MeasureTheory.circlePolyInner_sub_left,
    show Polynomial.C (periwalShevitzVerblunsky t ((0 : ℕ) : ℤ) : ℂ) =
      Polynomial.C (periwalShevitzVerblunsky t ((0 : ℕ) : ℤ) : ℂ) * 1 by rw [mul_one],
    MeasureTheory.circlePolyInner_C_mul_left,
    ← MeasureTheory.ofReal_circlePolyNormSq, MeasureTheory.circlePolyNormSq_one,
    MeasureTheory.probReal_univ, Complex.ofReal_one, mul_one,
    show Polynomial.X = (Polynomial.X : ℂ[X]) ^ 1 from (pow_one Polynomial.X).symm,
    show (1 : ℂ[X]) = Polynomial.X ^ 0 from (pow_zero Polynomial.X).symm,
    MeasureTheory.circlePolyInner_X_pow, Nat.cast_zero, sub_zero,
    MeasureTheory.circleZMoment_def, integral_zpow_periwalShevitzMeasure] at horth
  simp only [Int.cast_one, Nat.cast_one, sub_eq_zero] at horth
  exact horth.symm

/-- The Verblunsky measure of `periwalShevitzVerblunsky t` equals `periwalShevitzMeasure t`. -/
theorem verblunskyMeasure_periwalShevitzVerblunsky (t : ℝ) :
    MeasureTheory.verblunskyMeasure (fun n : ℕ ↦ (periwalShevitzVerblunsky t n : ℂ)) =
      periwalShevitzMeasure t := by
  have hac : ∀ n : ℕ, ‖(periwalShevitzVerblunsky t n : ℂ)‖ < 1 := fun n ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr (periwalShevitzVerblunsky_mem_Ioo t n)
  symm
  refine MeasureTheory.eq_verblunskyMeasure hac ?_
  have hseq : Polynomial.szegoPoly (fun n : ℕ ↦ (periwalShevitzVerblunsky t n : ℂ)) =
      periwalShevitzOrthPoly t := by
    funext n; exact (periwalShevitzOrthPoly_eq_szegoPoly t n).symm
  rw [hseq]
  exact isCircleMonicOrthogonalSeq_periwalShevitzOrthPoly t

/-- For every `t : ℝ`, `periwalShevitzVerblunsky t` solves `IsClearedPainleveIISol t`. -/
theorem isClearedPainleveIISol_periwalShevitzVerblunsky (t : ℝ) :
    IsClearedPainleveIISol t (periwalShevitzVerblunsky t) := by
  let a : ℤ → ℝ := periwalShevitzVerblunsky t
  let b : ℕ → ℝ := fun k ↦ a k
  let ac : ℕ → ℂ := fun k ↦ (b k : ℂ)
  let ν := periwalShevitzMeasure t
  have ha_init : a (-1) = -1 := periwalShevitzVerblunsky_neg_one t
  have ha_bound : ∀ n : ℕ, -1 < a n ∧ a n < 1 := periwalShevitzVerblunsky_mem_Ioo t
  have hac : ∀ n : ℕ, ‖ac n‖ < 1 := fun n ↦ by
    dsimp [ac, b]; rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr (ha_bound n)
  have hΦ : Polynomial.IsCircleMonicOrthogonalSeq ν (Polynomial.szegoPoly ac) := by
    have h0 := isCircleMonicOrthogonalSeq_periwalShevitzOrthPoly t
    have hseq : periwalShevitzOrthPoly t = Polynomial.szegoPoly ac := by
      funext n; exact periwalShevitzOrthPoly_eq_szegoPoly t n
    rwa [hseq] at h0
  refine isClearedPainleveIISol_of_derivative_realSzegoPoly ha_init ha_bound fun n hn ↦ ?_
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (RingHom.injective _)
  rw [← Polynomial.derivative_map, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_C, Polynomial.map_realSzegoPoly, map_realSzegoPolyExt,
    map_realSzegoPolyExt, Complex.coe_algebraMap, Complex.ofReal_natCast]
  change (Polynomial.szegoPoly ac n).derivative =
    Polynomial.C (n : ℂ) * szegoPolyExt ac ((n : ℤ) - 1) +
      Polynomial.C (painleveDerivCoeff t a n : ℂ) * szegoPolyExt ac ((n : ℤ) - 2)
  have hdeg_der :
      (Polynomial.szegoPoly ac n).derivative ∈ Polynomial.degreeLE ℂ ((n - 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.mem_degreeLE]
    have hlt := Polynomial.degree_derivative_lt (Polynomial.monic_szegoPoly ac n).ne_zero
    rw [Polynomial.degree_szegoPoly] at hlt
    rcases eq_or_ne (Polynomial.szegoPoly ac n).derivative 0 with h0 | hne
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree hne] at hlt ⊢
      have hlt' : (Polynomial.szegoPoly ac n).derivative.natDegree < n := WithBot.coe_lt_coe.mp hlt
      norm_cast; omega
  have hexp := Polynomial.eq_sum_of_isCircleMonicOrthogonalUpTo
    (Polynomial.isCircleMonicOrthogonalSeq_iff_forall_upTo.mp hΦ n)
    (Nat.sub_le n 1) hdeg_der
  let D : ℂ[X] → ℂ[X] := fun R ↦
    Polynomial.X * (Polynomial.X * R).derivative +
      Polynomial.C ((t / 2 : ℝ) : ℂ) * (Polynomial.X ^ 2 * R - R)
  have hcoeff_ibp : ∀ k : ℕ,
      MeasureTheory.circlePolyInner ν (Polynomial.szegoPoly ac n).derivative
        (Polynomial.szegoPoly ac k) =
      MeasureTheory.circlePolyInner ν (Polynomial.szegoPoly ac n)
        (D (Polynomial.szegoPoly ac k)) :=
    fun k ↦ by
      rw [MeasureTheory.circlePolyInner_def, MeasureTheory.circlePolyInner_def]
      exact integral_derivative_mul_conj_periwalShevitzMeasure t
        (Polynomial.szegoPoly ac n) (Polynomial.szegoPoly ac k)
  have hD_deg : ∀ k : ℕ, (D (Polynomial.szegoPoly ac k)).degree ≤ ((k + 2 : ℕ) : WithBot ℕ) := by
    intro k
    dsimp [D]
    refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
    · have h1 : (Polynomial.X * Polynomial.szegoPoly ac k).degree ≤ ((k + 1 : ℕ) : WithBot ℕ) := by
        refine (Polynomial.degree_mul_le _ _).trans ?_
        rw [Polynomial.degree_X, Polynomial.degree_szegoPoly]
        norm_cast; omega
      have h2 : ((Polynomial.X * Polynomial.szegoPoly ac k).derivative).degree ≤
          (k : WithBot ℕ) := by
        rcases eq_or_ne (Polynomial.X * Polynomial.szegoPoly ac k) 0 with h0 | hne
        · simp [h0]
        · exact Order.le_of_lt_succ ((Polynomial.degree_derivative_lt hne).trans_le h1)
      refine (Polynomial.degree_mul_le _ _).trans ?_
      rw [Polynomial.degree_X]
      refine (add_le_add_right h2 1).trans ?_
      norm_cast; omega
    · refine (Polynomial.degree_mul_le _ _).trans ?_
      refine (add_le_add_left (Polynomial.degree_C_le) _).trans ?_
      rw [zero_add]
      refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.degree_mul_le _ _).trans ?_
        rw [Polynomial.degree_X_pow, Polynomial.degree_szegoPoly]
        norm_cast; omega
      · rw [Polynomial.degree_szegoPoly]
        norm_cast; omega
  have hcoeff_zero : ∀ k : ℕ, k + 2 < n →
      MeasureTheory.circlePolyInner ν (Polynomial.szegoPoly ac n).derivative
        (Polynomial.szegoPoly ac k) = 0 := by
    intro k hk
    rw [hcoeff_ibp]
    exact Polynomial.circlePolyInner_eq_zero_of_degree_lt_of_upTo
      (Polynomial.isCircleMonicOrthogonalSeq_iff_forall_upTo.mp hΦ n) le_rfl
      ((hD_deg k).trans_lt (WithBot.coe_lt_coe.mpr hk))
  have hcoeff_self : ∀ k : ℕ, (Polynomial.szegoPoly ac k).coeff k = 1 := fun k ↦ by
    have hdeg := Polynomial.natDegree_szegoPoly ac k
    have hmon := (Polynomial.monic_szegoPoly ac k).coeff_natDegree
    rwa [hdeg] at hmon
  have hcoeff_top :
      MeasureTheory.circlePolyInner ν (Polynomial.szegoPoly ac n).derivative
        (Polynomial.szegoPoly ac (n - 1)) /
        (MeasureTheory.circlePolyNormSq ν (Polynomial.szegoPoly ac (n - 1)) : ℂ) = (n : ℂ) := by
    have hdiff : ((Polynomial.szegoPoly ac n).derivative -
        Polynomial.C (n : ℂ) * Polynomial.szegoPoly ac (n - 1)).degree <
          ((n - 1 : ℕ) : WithBot ℕ) := by
      have hlead_der : (Polynomial.szegoPoly ac n).derivative.coeff (n - 1) = (n : ℂ) := by
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, hcoeff_self n,
          ← Nat.cast_add_one, Nat.sub_add_cancel hn, one_mul]
      have hlead_rhs : (Polynomial.C (n : ℂ) * Polynomial.szegoPoly ac (n - 1)).coeff (n - 1) =
          (n : ℂ) := by
        rw [Polynomial.coeff_C_mul, hcoeff_self (n - 1), mul_one]
      have hdeg_le1 : (Polynomial.szegoPoly ac n).derivative.degree ≤
          ((n - 1 : ℕ) : WithBot ℕ) := by
        rw [← Polynomial.mem_degreeLE]; exact hdeg_der
      have hdeg_le2 : (Polynomial.C (n : ℂ) * Polynomial.szegoPoly ac (n - 1)).degree ≤
          ((n - 1 : ℕ) : WithBot ℕ) := by
        refine (Polynomial.degree_mul_le _ _).trans ?_
        rw [Polynomial.degree_szegoPoly]
        exact (add_le_add_left Polynomial.degree_C_le _).trans (by simp)
      refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm ↦ ?_
      rw [Polynomial.coeff_sub]
      rcases eq_or_lt_of_le hm with rfl | hm'
      · rw [hlead_der, hlead_rhs, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_degree_lt (hdeg_le1.trans_lt (WithBot.coe_lt_coe.mpr hm')),
          Polynomial.coeff_eq_zero_of_degree_lt (hdeg_le2.trans_lt (WithBot.coe_lt_coe.mpr hm')),
          sub_self]
    have horth_diff : MeasureTheory.circlePolyInner ν (Polynomial.szegoPoly ac (n - 1))
        ((Polynomial.szegoPoly ac n).derivative -
          Polynomial.C (n : ℂ) * Polynomial.szegoPoly ac (n - 1)) = 0 :=
      Polynomial.circlePolyInner_eq_zero_of_degree_lt_of_upTo
        (Polynomial.isCircleMonicOrthogonalSeq_iff_forall_upTo.mp hΦ n) (Nat.sub_le n 1) hdiff
    rw [MeasureTheory.circlePolyInner_sub_right, MeasureTheory.circlePolyInner_C_mul_right,
      ← MeasureTheory.ofReal_circlePolyNormSq, sub_eq_zero] at horth_diff
    have hconj := congrArg (starRingEnd ℂ) horth_diff
    rw [MeasureTheory.circlePolyInner_conj_symm, map_mul, Complex.conj_ofReal] at hconj
    simp only [Complex.conj_natCast] at hconj
    have hpos : (MeasureTheory.circlePolyNormSq ν (Polynomial.szegoPoly ac (n - 1)) : ℂ) ≠ 0 := by
      exact_mod_cast ((Polynomial.isCircleMonicOrthogonalSeq_iff.mp hΦ).2.2.2 (n - 1)).ne'
    rw [hconj, mul_div_cancel_right₀ _ hpos]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [hexp, Finset.sum_range_one, hcoeff_top, Nat.cast_one, Polynomial.C_1, one_mul]
    simp [szegoPolyExt_neg_one]
  · have hn2' : 2 ≤ n := hn2
    have hcoeff_sub :
        MeasureTheory.circlePolyInner ν (Polynomial.szegoPoly ac n).derivative
          (Polynomial.szegoPoly ac (n - 2)) /
          (MeasureTheory.circlePolyNormSq ν (Polynomial.szegoPoly ac (n - 2)) : ℂ) =
        (painleveDerivCoeff t a n : ℂ) := by
      rw [hcoeff_ibp]
      have hD_diff : (D (Polynomial.szegoPoly ac (n - 2)) -
          Polynomial.C ((t / 2 : ℝ) : ℂ) * Polynomial.szegoPoly ac n).degree <
            (n : WithBot ℕ) := by
        have hdeg_D : (D (Polynomial.szegoPoly ac (n - 2))).degree ≤ (n : WithBot ℕ) := by
          have := hD_deg (n - 2)
          rwa [show n - 2 + 2 = n by omega] at this
        have hdeg_R : (Polynomial.C ((t / 2 : ℝ) : ℂ) * Polynomial.szegoPoly ac n).degree ≤
            (n : WithBot ℕ) := by
          refine (Polynomial.degree_mul_le _ _).trans ?_
          rw [Polynomial.degree_szegoPoly]
          exact (add_le_add_left Polynomial.degree_C_le _).trans (by simp)
        have hcoeff_D : (D (Polynomial.szegoPoly ac (n - 2))).coeff n = ((t / 2 : ℝ) : ℂ) := by
          dsimp [D]
          have h1 : ((Polynomial.X * Polynomial.szegoPoly ac (n - 2)).derivative).coeff (n - 1) =
              0 := by
            apply Polynomial.coeff_eq_zero_of_degree_lt
            have hdegX : (Polynomial.X * Polynomial.szegoPoly ac (n - 2)).degree ≤
                ((n - 1 : ℕ) : WithBot ℕ) := by
              refine (Polynomial.degree_mul_le _ _).trans ?_
              rw [Polynomial.degree_X, Polynomial.degree_szegoPoly]
              norm_cast; omega
            rcases eq_or_ne (Polynomial.X * Polynomial.szegoPoly ac (n - 2)) 0 with h0 | hne
            · simp [h0]
            · exact (Polynomial.degree_derivative_lt hne).trans_le hdegX
          have h2 : (Polynomial.X ^ 2 * Polynomial.szegoPoly ac (n - 2)).coeff n = 1 := by
            simp only [Polynomial.coeff_X_pow_mul', hn2', ↓reduceIte, hcoeff_self (n - 2)]
          have h3 : (Polynomial.szegoPoly ac (n - 2)).coeff n = 0 := by
            apply Polynomial.coeff_eq_zero_of_degree_lt
            rw [Polynomial.degree_szegoPoly]
            have hlt2 : n - 2 < n := by omega
            exact WithBot.coe_lt_coe.mpr hlt2
          have hX :
              (Polynomial.X * (Polynomial.X * Polynomial.szegoPoly ac (n - 2)).derivative).coeff
                n = 0 := by
            conv_lhs => arg 2; rw [← Nat.sub_add_cancel hn]
            rw [Polynomial.coeff_X_mul, h1]
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, hX, h2, h3, sub_zero, mul_one,
            zero_add]
        have hcoeff_R : (Polynomial.C ((t / 2 : ℝ) : ℂ) * Polynomial.szegoPoly ac n).coeff n =
            ((t / 2 : ℝ) : ℂ) := by
          simp only [Polynomial.coeff_C_mul, hcoeff_self n, mul_one]
        refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm ↦ ?_
        rw [Polynomial.coeff_sub]
        rcases eq_or_lt_of_le hm with rfl | hm'
        · rw [hcoeff_D, hcoeff_R, sub_self]
        · rw [Polynomial.coeff_eq_zero_of_degree_lt (hdeg_D.trans_lt (WithBot.coe_lt_coe.mpr hm')),
            Polynomial.coeff_eq_zero_of_degree_lt (hdeg_R.trans_lt (WithBot.coe_lt_coe.mpr hm')),
            sub_self]
      have horth_D : MeasureTheory.circlePolyInner ν (Polynomial.szegoPoly ac n)
          (D (Polynomial.szegoPoly ac (n - 2)) -
            Polynomial.C ((t / 2 : ℝ) : ℂ) * Polynomial.szegoPoly ac n) = 0 :=
        Polynomial.circlePolyInner_eq_zero_of_degree_lt_of_upTo
          (Polynomial.isCircleMonicOrthogonalSeq_iff_forall_upTo.mp hΦ n) le_rfl hD_diff
      rw [MeasureTheory.circlePolyInner_sub_right, MeasureTheory.circlePolyInner_C_mul_right,
        ← MeasureTheory.ofReal_circlePolyNormSq, Complex.conj_ofReal, sub_eq_zero] at horth_D
      have hnorm_n := Polynomial.circlePolyNormSq_eq_mul_szegoRhoSq hΦ n
      have hnorm_n2 := Polynomial.circlePolyNormSq_eq_mul_szegoRhoSq hΦ (n - 2)
      rw [MeasureTheory.probReal_univ, one_mul,
        funext (Polynomial.verblunskyCoeffOfPoly_szegoPoly ac)] at hnorm_n hnorm_n2
      have hpos_n2 :
          (MeasureTheory.circlePolyNormSq ν (Polynomial.szegoPoly ac (n - 2)) : ℂ) ≠ 0 := by
        exact_mod_cast ((Polynomial.isCircleMonicOrthogonalSeq_iff.mp hΦ).2.2.2 (n - 2)).ne'
      rw [horth_D, hnorm_n, hnorm_n2, painleveDerivCoeff_eq_szegoKappaSq_div t hn2' ha_bound]
      have hrho_n : (Polynomial.szegoRhoSq ac n : ℂ) = (Polynomial.szegoKappaSq ac n : ℂ)⁻¹ := by
        rw [Polynomial.szegoKappaSq_def, Complex.ofReal_inv, inv_inv]
      have hrho_n2 : (Polynomial.szegoRhoSq ac (n - 2) : ℂ) =
          (Polynomial.szegoKappaSq ac (n - 2) : ℂ)⁻¹ := by
        rw [Polynomial.szegoKappaSq_def, Complex.ofReal_inv, inv_inv]
      have hkap_n : (Polynomial.szegoKappaSq ac n : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Polynomial.szegoKappaSq_pos fun k _ ↦ hac k).ne'
      have hkap_n2 : (Polynomial.szegoKappaSq ac (n - 2) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Polynomial.szegoKappaSq_pos fun k _ ↦ hac k).ne'
      rw [hrho_n, hrho_n2, Complex.ofReal_mul, Complex.ofReal_div]
      dsimp only [ac, b] at hkap_n hkap_n2 ⊢
      rw [Complex.ofReal_div]
      field_simp [hkap_n, hkap_n2]
    rw [hexp,
      ← Finset.add_sum_erase _ _
        (Finset.mem_range.mpr (by omega : n - 1 < n - 1 + 1)),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr
          ⟨by omega, Finset.mem_range.mpr (by omega : n - 2 < n - 1 + 1)⟩),
      Finset.sum_eq_zero (fun k hk ↦ by
        have hk2 : k ≠ n - 2 := (Finset.mem_erase.mp hk).1
        have hk1 : k ≠ n - 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hk_mem := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
        have hkn1 : k ≤ n - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
        rw [hcoeff_zero k (by omega), zero_div, Polynomial.C_0, zero_mul]),
      add_zero, hcoeff_top, hcoeff_sub,
      show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
      show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega,
      szegoPolyExt_natCast, szegoPolyExt_natCast]

/-- For every `t ≠ 0`, `periwalShevitzVerblunsky t` solves the shifted discrete Painlevé II
equation `IsShiftedPainleveIISol t`. -/
theorem isShiftedPainleveIISol_periwalShevitzVerblunsky {t : ℝ} (ht : t ≠ 0) :
    IsShiftedPainleveIISol t (periwalShevitzVerblunsky t) :=
  (isShiftedPainleveIISol_iff_isClearedPainleveIISol ht
    (periwalShevitzVerblunsky_mem_Ioo t)).mpr (isClearedPainleveIISol_periwalShevitzVerblunsky t)

end PeriwalShevitzSolution

/-! ### 3. Proof of Theorem 1 and unshifted discrete Painlevé II uniqueness -/

section UniqueSpecialSolution

private lemma besselI_neg_nat_left (m : ℕ) (t : ℝ) :
    Real.besselI (-(m : ℝ)) t = Real.besselI (m : ℝ) t := by
  have h1 := integral_zpow_periwalShevitzMeasure t (-(m : ℤ))
  have h2 := integral_zpow_periwalShevitzMeasure_natAbs t (-(m : ℤ))
  rw [h1, Int.natAbs_neg, Int.natAbs_natCast] at h2
  have hreal := Complex.ofReal_injective h2
  have hI0 : Real.besselI 0 t ≠ 0 := (Real.besselI_zero_left_pos t).ne'
  rw [show ((-(m : ℤ) : ℤ) : ℝ) = -(m : ℝ) by push_cast; ring] at hreal
  exact (div_left_inj₀ hI0).mp hreal

/-- If `t ≠ 0` and `a : ℤ → ℝ` satisfies `a (-1) = -1`, `-1 < a n < 1` for all `n : ℕ`, and
`IsShiftedPainleveIISol t a`, then the Verblunsky measure of `(a n : ℂ)` coincides with
`periwalShevitzMeasure t`. -/
theorem verblunskyMeasure_eq_periwalShevitzMeasure_of_isShiftedPainleveIISol
    {t : ℝ} (ht : t ≠ 0) {a : ℤ → ℝ} (ha_init : a (-1) = -1)
    (ha_bound : ∀ n : ℕ, -1 < a n ∧ a n < 1) (hrec : IsShiftedPainleveIISol t a) :
    MeasureTheory.verblunskyMeasure (fun n : ℕ ↦ (a n : ℂ)) = periwalShevitzMeasure t := by
  let ac : ℕ → ℂ := fun n ↦ (a n : ℂ)
  let ν := MeasureTheory.verblunskyMeasure ac
  have hac : ∀ n : ℕ, ‖ac n‖ < 1 := fun n ↦ by
    dsimp [ac]; rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr (ha_bound n)
  have : MeasureTheory.IsProbabilityMeasure ν :=
    MeasureTheory.isProbabilityMeasure_verblunskyMeasure hac
  have hclear := (isShiftedPainleveIISol_iff_isClearedPainleveIISol ht ha_bound).mp hrec
  have hmseq := isPainleveMomentSeq_re_circleMoment ha_init ha_bound hclear
  have hm0 : (MeasureTheory.circleZMoment ν 0).re = 1 := by
    rw [MeasureTheory.circleZMoment_def]
    simp [MeasureTheory.probReal_univ]
  have hmbdd : ∀ n : ℕ, |(MeasureTheory.circleZMoment ν n).re| ≤ 1 := by
    intro n
    have h1 : |(MeasureTheory.circleZMoment ν n).re| ≤ ‖MeasureTheory.circleZMoment ν n‖ :=
      Complex.abs_re_le_norm _
    have h2 : ‖MeasureTheory.circleZMoment ν n‖ ≤ 1 := by
      rw [MeasureTheory.circleZMoment_def]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      simp [MeasureTheory.probReal_univ]
    exact h1.trans h2
  have hre_nat : ∀ n : ℕ,
      (MeasureTheory.circleZMoment ν n).re = Real.besselI (n : ℝ) t / Real.besselI 0 t :=
    eq_besselI_div_of_isPainleveMomentSeq_one ht hmseq hm0 hmbdd
  apply MeasureTheory.Measure.ext_of_forall_integral_zpow_eq
  intro k
  rw [← MeasureTheory.circleZMoment_def, integral_zpow_periwalShevitzMeasure]
  have him_k : (MeasureTheory.circleZMoment ν k).im = 0 :=
    MeasureTheory.im_circleZMoment_verblunskyMeasure_ofReal ha_bound k
  have hre_k :
      (MeasureTheory.circleZMoment ν k).re = Real.besselI (k : ℝ) t / Real.besselI 0 t := by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact hre_nat m
    · rw [MeasureTheory.circleZMoment_neg_verblunskyMeasure_ofReal ha_bound m, hre_nat m,
        show ((-(m : ℤ) : ℤ) : ℝ) = -(m : ℝ) by push_cast; ring,
        besselI_neg_nat_left]
  exact Complex.ext hre_k him_k

/-- Any solution `a : ℤ → ℝ` of `IsShiftedPainleveIISol t a` (`t ≠ 0`) with `a (-1) = -1` and
`-1 < a n < 1` for all `n : ℕ` coincides with `periwalShevitzVerblunsky t` on all `k ≥ -1`. -/
theorem eq_periwalShevitzVerblunsky_of_isShiftedPainleveIISol
    {t : ℝ} (ht : t ≠ 0) {a : ℤ → ℝ} (ha_init : a (-1) = -1)
    (ha_bound : ∀ n : ℕ, -1 < a n ∧ a n < 1) (hrec : IsShiftedPainleveIISol t a) :
    ∀ k : ℤ, -1 ≤ k → a k = periwalShevitzVerblunsky t k := by
  have hmeas := verblunskyMeasure_eq_periwalShevitzMeasure_of_isShiftedPainleveIISol
    ht ha_init ha_bound hrec
  let ac : ℕ → ℂ := fun n ↦ (a n : ℂ)
  have hac : ∀ n : ℕ, ‖ac n‖ < 1 := fun n ↦ by
    dsimp [ac]; rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr (ha_bound n)
  have hΦ_a : Polynomial.IsCircleMonicOrthogonalSeq (periwalShevitzMeasure t)
      (Polynomial.szegoPoly ac) := by
    rw [← hmeas]; exact Polynomial.isCircleMonicOrthogonalSeq_verblunskyMeasure hac
  have hΦ_eq : Polynomial.szegoPoly ac = periwalShevitzOrthPoly t :=
    Polynomial.eq_of_isCircleMonicOrthogonalSeq hΦ_a
      (isCircleMonicOrthogonalSeq_periwalShevitzOrthPoly t)
  intro k hk
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + 1 by omega)
  have hk_eq : k = (m : ℤ) - 1 := by omega
  rw [hk_eq]
  rcases m with _ | m'
  · rw [Nat.cast_zero, zero_sub, ha_init, periwalShevitzVerblunsky_neg_one]
  · rw [show ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℤ) by omega]
    have hcoeff : Polynomial.verblunskyCoeffOfPoly (Polynomial.szegoPoly ac) m' =
        Polynomial.verblunskyCoeffOfPoly (periwalShevitzOrthPoly t) m' :=
      congrArg (fun F ↦ Polynomial.verblunskyCoeffOfPoly F m') hΦ_eq
    rw [Polynomial.verblunskyCoeffOfPoly_szegoPoly, periwalShevitzOrthPoly_def,
      Polynomial.verblunskyCoeffOfPoly_opucPhi, ← ofReal_periwalShevitzVerblunsky_eq t m'] at hcoeff
    exact Complex.ofReal_injective hcoeff

/-- **Theorem 1 (`\label{thm1}`, `main.tex:69-74`)**: for every $t \ne 0$, the discrete Painlevé II
equation $a_{n+1} + a_{n-1} = \frac{-2(n+1)a_n}{t(1 - a_n^2)}$ with initial value $a_{-1} = -1$ has
a unique solution $(a_n)_{n \ge -1}$ for which $-1 < a_n < 1$ for all $n \ge 0$, given by
$a = \mathrm{periwalShevitzVerblunsky}\ t$ with $a_0 = I_1(t) / I_0(t)$. -/
theorem unique_special_solution_shifted_dPII {t : ℝ} (ht : t ≠ 0) :
    (periwalShevitzVerblunsky t (-1) = -1 ∧
      (∀ n : ℕ, -1 < periwalShevitzVerblunsky t n ∧ periwalShevitzVerblunsky t n < 1) ∧
      IsShiftedPainleveIISol t (periwalShevitzVerblunsky t) ∧
      periwalShevitzVerblunsky t 0 = Real.besselI 1 t / Real.besselI 0 t) ∧
    (∀ a : ℤ → ℝ, a (-1) = -1 → (∀ n : ℕ, -1 < a n ∧ a n < 1) →
      IsShiftedPainleveIISol t a → ∀ k : ℤ, -1 ≤ k → a k = periwalShevitzVerblunsky t k) ∧
    (∃! b : ℕ → ℝ, (∀ n : ℕ, -1 < b n ∧ b n < 1) ∧
      IsShiftedPainleveIISol t (Polynomial.verblunskyExt b)) := by
  refine ⟨⟨periwalShevitzVerblunsky_neg_one t, periwalShevitzVerblunsky_mem_Ioo t,
    isShiftedPainleveIISol_periwalShevitzVerblunsky ht, periwalShevitzVerblunsky_zero t⟩,
    fun a ha_init ha_bound hrec k hk ↦
      eq_periwalShevitzVerblunsky_of_isShiftedPainleveIISol ht ha_init ha_bound hrec k hk, ?_⟩
  refine ⟨fun n : ℕ ↦ periwalShevitzVerblunsky t n,
    ⟨periwalShevitzVerblunsky_mem_Ioo t, ?_⟩, ?_⟩
  · have hext : Polynomial.verblunskyExt (fun n : ℕ ↦ periwalShevitzVerblunsky t n) =
        periwalShevitzVerblunsky t := by
      rw [periwalShevitzVerblunsky_def]
      congr 1; funext n; rw [Polynomial.verblunskyExt_natCast]
    rw [hext]
    exact isShiftedPainleveIISol_periwalShevitzVerblunsky ht
  · intro b ⟨hb_bound, hb_rec⟩
    funext n
    have huniq := eq_periwalShevitzVerblunsky_of_isShiftedPainleveIISol ht
      (Polynomial.verblunskyExt_neg_one b)
      (fun m ↦ by rw [Polynomial.verblunskyExt_natCast]; exact hb_bound m)
      hb_rec (n : ℤ) (by omega)
    simpa [Polynomial.verblunskyExt_natCast] using huniq

/-- Uniqueness for the unshifted discrete Painlevé II equation
$x_{n+1} + x_{n-1} = \frac{\alpha n x_n}{1 - x_n^2}$ (`\eqref{dPII}`, `main.tex:52-65`) with
$\alpha \ne 0$, $x_0 = 1$, and $-1 < x_n < 1$ for all $n \ge 1$. -/
theorem unique_special_solution_dPII_one {α : ℝ} (hα : α ≠ 0) :
    ∃! x : ℕ → ℝ, x 0 = 1 ∧ (∀ n : ℕ, 1 ≤ n → -1 < x n ∧ x n < 1) ∧
      IsDiscretePainleveIISol α x := by
  let t : ℝ := -2 / α
  have ht : t ≠ 0 := div_ne_zero (by norm_num) hα
  let x₀ : ℕ → ℝ := fun n ↦ -periwalShevitzVerblunsky t ((n : ℤ) - 1)
  have hx₀_zero : x₀ 0 = 1 := by
    dsimp [x₀]; simp [periwalShevitzVerblunsky_neg_one]
  have hx₀_bound : ∀ n : ℕ, 1 ≤ n → -1 < x₀ n ∧ x₀ n < 1 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    dsimp [x₀]
    rw [show (m : ℤ) + 1 - 1 = (m : ℤ) by omega]
    obtain ⟨hlo, hhi⟩ := periwalShevitzVerblunsky_mem_Ioo t m
    exact ⟨by linarith, by linarith⟩
  have hx₀_rec : IsDiscretePainleveIISol α x₀ := by
    have hα_eq : α = -2 / t := by dsimp [t]; field_simp [hα]
    rw [hα_eq]
    exact (isDiscretePainleveIISol_neg_unshiftToNat_iff ht (periwalShevitzVerblunsky t)).mpr
      (isShiftedPainleveIISol_periwalShevitzVerblunsky ht)
  refine ⟨x₀, ⟨hx₀_zero, hx₀_bound, hx₀_rec⟩, ?_⟩
  intro x ⟨hx0, hx_bound, hx_rec⟩
  let a : ℤ → ℝ := Polynomial.verblunskyExt (fun n : ℕ ↦ -x (n + 1))
  have ha_init : a (-1) = -1 := Polynomial.verblunskyExt_neg_one _
  have ha_bound : ∀ n : ℕ, -1 < a n ∧ a n < 1 := by
    intro n
    dsimp [a]
    rw [Polynomial.verblunskyExt_natCast]
    obtain ⟨hlo, hhi⟩ := hx_bound (n + 1) (by omega)
    exact ⟨by linarith, by linarith⟩
  have ha_rec : IsShiftedPainleveIISol t a := by
    rw [isShiftedPainleveIISol_iff]
    intro n
    dsimp [a]
    have h1 : Polynomial.verblunskyExt (fun k : ℕ ↦ -x (k + 1)) ((n : ℤ) + 1) = -x (n + 2) := by
      rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, Polynomial.verblunskyExt_natCast]
    have h0 : Polynomial.verblunskyExt (fun k : ℕ ↦ -x (k + 1)) (n : ℤ) = -x (n + 1) :=
      Polynomial.verblunskyExt_natCast _ n
    have hm1 : Polynomial.verblunskyExt (fun k : ℕ ↦ -x (k + 1)) ((n : ℤ) - 1) = -x n := by
      rcases n with _ | m
      · simp [Polynomial.verblunskyExt_neg_one, hx0]
      · rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, Polynomial.verblunskyExt_natCast]
    rw [h1, h0, hm1]
    have hxn := (isDiscretePainleveIISol_iff α x).mp hx_rec (n + 1) (by omega)
    rw [Nat.add_sub_cancel] at hxn
    have h1x : 1 - x (n + 1) ^ 2 ≠ 0 := by
      have hb := hx_bound (n + 1) (by omega)
      have hsq : x (n + 1) ^ 2 < 1 := by rw [sq]; nlinarith [hb.1, hb.2]
      linarith
    have ht_def : t = -2 / α := rfl
    rw [ht_def]
    push_cast at hxn ⊢
    field_simp [hα, h1x] at hxn ⊢
    linear_combination -hxn
  funext n
  rcases n with _ | m
  · rw [hx0, hx₀_zero]
  · have huniq := eq_periwalShevitzVerblunsky_of_isShiftedPainleveIISol ht ha_init ha_bound ha_rec
      (m : ℤ) (by omega)
    dsimp [a] at huniq
    rw [Polynomial.verblunskyExt_natCast] at huniq
    dsimp [x₀]
    rw [show (m : ℤ) + 1 - 1 = (m : ℤ) by omega]
    linarith

/-- Sign-symmetric uniqueness (`x_n ↦ -x_n`, `main.tex:58-59`) for the unshifted discrete
Painlevé II equation with $\alpha \ne 0$, $x_0 = -1$, and $-1 < x_n < 1$ for all $n \ge 1$. -/
theorem unique_special_solution_dPII_neg_one {α : ℝ} (hα : α ≠ 0) :
    ∃! x : ℕ → ℝ, x 0 = -1 ∧ (∀ n : ℕ, 1 ≤ n → -1 < x n ∧ x n < 1) ∧
      IsDiscretePainleveIISol α x := by
  obtain ⟨x₁, ⟨hx₁0, hx₁b, hx₁r⟩, huniq⟩ := unique_special_solution_dPII_one hα
  refine ⟨fun n ↦ -x₁ n, ⟨by simp [hx₁0], fun n hn ↦ ?_, hx₁r.neg⟩, ?_⟩
  · obtain ⟨hlo, hhi⟩ := hx₁b n hn; exact ⟨by linarith, by linarith⟩
  · intro x ⟨hx0, hxb, hxr⟩
    have hneg_eq : (fun n ↦ -x n) = x₁ := by
      refine huniq (fun n ↦ -x n) ⟨by simp [hx0], fun n hn ↦ ?_, hxr.neg⟩
      obtain ⟨hlo, hhi⟩ := hxb n hn; exact ⟨by linarith, by linarith⟩
    funext n
    have hn := congrFun hneg_eq n
    linarith

end UniqueSpecialSolution

/-! ### 4. Parameter sharpness at $t = 0$, $\alpha = 0$ and intended-domain non-vacuity -/

section SharpnessAndWitnesses

/-- Sharpness of $t \ne 0$ in the cleared discrete Painlevé II recurrence: at $t = 0$, distinct
sequences $a^{(0)}$ and $a^{(1)}$ with $a^{(0)}_{-1} = 0$ and $a^{(1)}_{-1} = 1/2$ both satisfy
$-1 < a_n < 1$ ($n \ge 0$) and `IsClearedPainleveIISol 0 a`. -/
theorem exists_distinct_isClearedPainleveIISol_zero :
    ∃ a₁ a₂ : ℤ → ℝ, a₁ ≠ a₂ ∧
      a₁ (-1) = 0 ∧ (∀ n : ℕ, -1 < a₁ n ∧ a₁ n < 1) ∧ IsClearedPainleveIISol 0 a₁ ∧
      a₂ (-1) = 1 / 2 ∧ (∀ n : ℕ, -1 < a₂ n ∧ a₂ n < 1) ∧ IsClearedPainleveIISol 0 a₂ := by
  let a₁ : ℤ → ℝ := fun _ ↦ 0
  let a₂ : ℤ → ℝ := fun k : ℤ ↦ if k < 0 then (1 / 2 : ℝ) else 0
  refine ⟨a₁, a₂, ?_, rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_,
    by norm_num [a₂], fun n ↦ ?_, ?_⟩
  · intro h
    have h0 := congrFun h (-1)
    norm_num [a₁, a₂] at h0
  · rw [isClearedPainleveIISol_iff]; intro n; dsimp [a₁]; ring
  · dsimp [a₂]
    split_ifs with hlt
    · exact absurd (Nat.cast_nonneg n) (not_le.mpr hlt)
    · norm_num
  · have ha₂_nat : ∀ m : ℕ, a₂ (m : ℤ) = 0 := fun m ↦ by
      dsimp [a₂]
      split_ifs with hlt
      · exact absurd (Nat.cast_nonneg m) (not_le.mpr hlt)
      · rfl
    rw [isClearedPainleveIISol_iff]
    intro n
    have hn1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by omega
    rw [hn1, ha₂_nat (n + 1), ha₂_nat n]
    ring

/-- Sharpness of $\alpha \ne 0$ in Theorem 2 and unshifted discrete Painlevé II: at $\alpha = 0$,
no sequence `x : ℕ → ℝ` with $x_0 = 1$ and `IsDiscretePainleveIISol 0 x` satisfies
$-1 < x_n < 1$ for all $n \ge 1$ (since $x_2 = -x_0 = -1$). -/
theorem not_exists_isDiscretePainleveIISol_zero_one :
    ¬ ∃ x : ℕ → ℝ, x 0 = 1 ∧ (∀ n : ℕ, 1 ≤ n → -1 < x n ∧ x n < 1) ∧
      IsDiscretePainleveIISol 0 x := by
  rintro ⟨x, hx0, hxb, hxr⟩
  have h1 := (isDiscretePainleveIISol_iff 0 x).mp hxr 1 (by omega)
  rw [Nat.sub_self, hx0, zero_mul, zero_mul, zero_div] at h1
  have h2 := (hxb 2 (by omega)).1
  linarith

/-- Non-vacuity benchmark at $t = 2$ ($\alpha = -1$): `periwalShevitzVerblunsky 2` jointly
satisfies all hypotheses and conclusions of Theorem 1 and the Section 4 upper bounds. -/
theorem witness_periwalShevitzVerblunsky_two :
    let a := periwalShevitzVerblunsky 2
    a (-1) = -1 ∧
      (∀ n : ℕ, -1 < a n ∧ a n < 1) ∧
      IsShiftedPainleveIISol 2 a ∧
      a 0 = Real.besselI 1 2 / Real.besselI 0 2 ∧
      ∀ n : ℕ, |a n| ≤ (4 : ℝ) ^ (n + 1) *
        (((n + 1).factorial : ℝ) / ((2 * (n + 1)).factorial : ℝ)) := by
  dsimp only
  refine ⟨periwalShevitzVerblunsky_neg_one 2, periwalShevitzVerblunsky_mem_Ioo 2,
    isShiftedPainleveIISol_periwalShevitzVerblunsky (by norm_num),
    periwalShevitzVerblunsky_zero 2, fun n ↦ ?_⟩
  have hb := abs_le_of_isShiftedPainleveIISol (t := 2) (by norm_num)
    (isShiftedPainleveIISol_periwalShevitzVerblunsky (by norm_num))
    (periwalShevitzVerblunsky_neg_one 2) (periwalShevitzVerblunsky_mem_Ioo 2) n
  have habs : |-2 / (2 : ℝ)| = 1 := by norm_num
  have h4 : (4 : ℝ) ^ (n + 1) = 2 ^ (n + 1) * 2 ^ (n + 1) := by rw [← mul_pow]; norm_num
  have h2n : 2 * (n + 1) = 2 * n + 2 := by omega
  rw [h4, h2n]
  simpa [habs] using hb.2

end SharpnessAndWitnesses

end Papers.arxiv_2308_07011
