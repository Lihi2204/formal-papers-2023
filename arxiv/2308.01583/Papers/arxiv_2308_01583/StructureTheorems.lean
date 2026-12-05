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

public import PaperLib.Analysis.SpecialFunctions.LogRationalIntegral
public import Papers.arxiv_2308_01583.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Structure Theorems for Arctan–Logarithmic Integrals

Structure theorems, auxiliary recurrence relations, and partial-fraction reductions from Xiaoyu
Liu and Xinhua Xiong, *Values and recurrence relations for integrals of powers of arctan and
logarithm and associated Euler-like sums* (`1-6.05.tex`,
`arXiv:2308.01583v1`, lines 555–796; public-domain dedication `CC0 1.0`):

* Elementary unit-interval evaluations (`integral_pow_mul_log_pow`,
  `integral_one_div_one_add_sq_pow_rec`, `integral_one_div_one_add_sq_pow`,
  `integral_mul_div_one_add_sq`, `integral_mul_div_one_add_sq_pow`), and IBP recurrences for
  $B(q, r) = \int_0^1 \frac{(\log x)^q}{(1 + x^2)^r}\,dx$ and
  $A(q, r) = \int_0^1 \frac{x (\log x)^q}{(1 + x^2)^r}\,dx$ (`integral_log_pow_div_one_add_sq_pow`,
  `integral_mul_log_pow_div_one_add_sq_pow`).
* Partial-fraction decompositions of $x^m / (1 + x^2)^r$ (general odd/even and sub-degree
  $\lfloor m / 2 \rfloor + (m \bmod 2) < r$).
* Structure theorems for $I(a, 0, 1, r)$ (`proposition_MT1_odd`, `proposition_MT1_even`),
  $I(a, 0, 2, r)$ (`proposition_MT2_odd`, `proposition_MT2_even`), general $I(a, 0, q, r)$
  (`theorem_DTTH1_odd`, `theorem_DTTH1_even_odd_q`, `theorem_DTTH1_even_even_q`), and
  $I(a, p, 0, r)$ (`theorem_MT4_integral`, `theorem_MT4`).

## Main declarations

- `Papers.arxiv_2308_01583.integral_pow_mul_log_pow`,
  `Papers.arxiv_2308_01583.integral_one_div_one_add_sq_pow_rec`,
  `Papers.arxiv_2308_01583.integral_one_div_one_add_sq_pow`
- `Papers.arxiv_2308_01583.integral_mul_div_one_add_sq`,
  `Papers.arxiv_2308_01583.integral_mul_div_one_add_sq_pow`
- `Papers.arxiv_2308_01583.integral_log_pow_div_one_add_sq_pow`,
  `Papers.arxiv_2308_01583.integral_mul_log_pow_div_one_add_sq_pow`
- `Papers.arxiv_2308_01583.partialFraction_odd_pow_div_one_add_sq_pow`,
  `Papers.arxiv_2308_01583.partialFraction_even_pow_div_one_add_sq_pow`,
  `Papers.arxiv_2308_01583.partialFraction_even_pow_div_one_add_sq_pow_of_lt`,
  `Papers.arxiv_2308_01583.partialFraction_odd_pow_div_one_add_sq_pow_of_lt`,
  `Papers.arxiv_2308_01583.partialFraction_pow_div_one_add_sq_pow_of_lt`
- `Papers.arxiv_2308_01583.proposition_MT1_odd`, `Papers.arxiv_2308_01583.proposition_MT1_even`,
  `Papers.arxiv_2308_01583.proposition_MT2_odd`, `Papers.arxiv_2308_01583.proposition_MT2_even`
- `Papers.arxiv_2308_01583.theorem_DTTH1_odd`,
  `Papers.arxiv_2308_01583.theorem_DTTH1_even_odd_q`,
  `Papers.arxiv_2308_01583.theorem_DTTH1_even_even_q`
- `Papers.arxiv_2308_01583.theorem_MT4_integral`, `Papers.arxiv_2308_01583.theorem_MT4`

## Source correspondence

- `1-6.05.tex` (`arXiv:2308.01583v1`), Section 2 (lines 555–796):
  - Proposition `\label{MT1}` (lines 557–564): `proposition_MT1_odd`, `proposition_MT1_even`.
  - Lines 580–590 (`\label{YY1}`–`\label{JS1.2}`): `integral_one_div_one_add_sq_pow_rec`,
    `integral_one_div_one_add_sq_pow`, `integral_mul_div_one_add_sq`,
    `integral_mul_div_one_add_sq_pow`.
  - Proposition `\label{MT2}` (lines 594–602): `proposition_MT2_odd`, `proposition_MT2_even`.
  - Theorem `\label{DTTH1}` (lines 649–666) and lines 669–742:
    `integral_log_pow_div_one_add_sq_pow`, `integral_mul_log_pow_div_one_add_sq_pow`,
    `partialFraction_odd_pow_div_one_add_sq_pow`, `partialFraction_even_pow_div_one_add_sq_pow`,
    `integral_pow_mul_log_pow`, `theorem_DTTH1_odd`, `theorem_DTTH1_even_odd_q`,
    `theorem_DTTH1_even_even_q`.
  - Theorem `\label{MT4}` (lines 748–795):
    `partialFraction_even_pow_div_one_add_sq_pow_of_lt`,
    `partialFraction_odd_pow_div_one_add_sq_pow_of_lt`,
    `partialFraction_pow_div_one_add_sq_pow_of_lt`, `theorem_MT4_integral`, `theorem_MT4`.

## Formalization Notes

- On line 560 of `1-6.05.tex`, $k \in \mathbb{N}$ includes $k = 0$ (corresponding
  to $a = -1$), for which $\int_0^1 x^{-1} \log x / (1 + x^2)^r\,dx$ diverges at $0$;
  `proposition_MT1_odd` requires $1 \le k$.
- On lines 681, 684, 701, and 704 of `1-6.05.tex`, the partial-fraction expansions of
  $x^3 / (1 + x^2)^{r+1}$ and $x^2 / (1 + x^2)^{r+1}$ write $+$ instead of $-$, and line 696
  includes an extra factor $x$ on $\ln^{q-2}(x)$; we instead prove exact integration-by-parts
  recurrences directly for $A(q, r)$ and $B(q, r)$.
- On lines 736–739 of `1-6.05.tex`, the polynomial quotient of $x^{2n-1}$ or $x^{2n}$ divided by
  $(1 + x^2)^r$ is written symbolically as a single monomial $\int_0^1 x^m \ln^q(x)\,dx$, whereas
  for large $n$ it is a $\mathbb{Q}$-linear combination of monomials.
- On line 749 of `1-6.05.tex`, the hypothesis $a - p < 2r$ omits the boundary
  case $a - p = 2r - 1$, where partial fractions introduces a $1 / (1 + x^2)$ denominator with
  factor $x$ (for instance, at $a = 1, p = 0, r = 1$, $\int_0^1 \frac{x}{1+x^2}\,dx =
  \frac{1}{2}\log 2$). The sharp condition is
  $\lfloor (a - p) / 2 \rfloor + ((a - p) \bmod 2) < r$ (requiring $p \le a$ to avoid natural
  subtraction truncation in $a - p$).
- On lines 779–782 of `1-6.05.tex`, the recurrence for
  $\int_0^{\pi/4} \theta \cos^{2r-2}\theta\,d\theta$ omits the factor $(2r - 3)/(2r - 2)$ on
  $\int_0^{\pi/4} \theta \cos^{2r-4}\theta\,d\theta$ (equivalently $(2r - 2)/(2r - 3)$ on the
  left-hand side); `theorem_MT4` uses the corrected recurrence.
-/

@[expose] public section

namespace Papers.arxiv_2308_01583

open Filter MeasureTheory Set PaperLib
open scoped Topology

/-! ### Integrability, Endpoint Limits, and Integration-by-Parts Helpers -/

private lemma intervalIntegrable_pow_mul_log_pow_div_one_add_sq_pow (m q r : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ m * (Real.log x) ^ q / (1 + x ^ 2) ^ r) volume 0 1 := by
  have hbase := Real.intervalIntegrable_pow_mul_log_pow_div_one_add_sq m q
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 + x ^ 2) / (1 + x ^ 2) ^ r) (uIcc 0 1) :=
    ((continuous_const.add (continuous_id.pow 2)).div
      ((continuous_const.add (continuous_id.pow 2)).pow r)
      fun x ↦ pow_ne_zero r (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)).ne').continuousOn
  refine (hbase.mul_continuousOn hcont).congr fun x _ ↦ ?_
  field_simp [show (1 + x ^ 2) ≠ 0 by positivity]

private lemma intervalIntegrable_pow_mul_log_pow (m q : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ m * (Real.log x) ^ q) volume 0 1 := by
  simpa using intervalIntegrable_pow_mul_log_pow_div_one_add_sq_pow m q 0

private lemma tendsto_pow_mul_log_pow_nhdsGT_zero {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ k * (Real.log x) ^ r) (𝓝[>] 0) (𝓝 0) := by
  cases r with
  | zero =>
    have ht := (continuous_pow k (M := ℝ)).continuousAt (x := 0) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rw [zero_pow (by omega : k ≠ 0)] at ht; simpa only [pow_zero, mul_one] using ht
  | succ r =>
    have hlog := (_root_.tendsto_log_mul_rpow_nhdsGT_zero
      (by positivity : (0 : ℝ) < (k : ℝ) / ((r + 1 : ℕ) : ℝ))).pow (r + 1)
    rw [zero_pow (Nat.succ_ne_zero r)] at hlog
    refine hlog.congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
    rw [mul_pow, mul_comm, ← Real.rpow_natCast (x ^ ((k : ℝ) / ((r + 1 : ℕ) : ℝ))) (r + 1),
      ← Real.rpow_mul hx.le, div_mul_cancel₀ _ (by positivity : ((r + 1 : ℕ) : ℝ) ≠ 0),
      Real.rpow_natCast]

private lemma tendsto_pow_mul_log_pow_div_one_add_sq_pow_nhdsGT_zero
    {k : ℕ} (hk : 1 ≤ k) (q j : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ k * (Real.log x) ^ q / (1 + x ^ 2) ^ j) (𝓝[>] 0) (𝓝 0) := by
  have hden : Tendsto (fun x : ℝ ↦ (1 + x ^ 2) ^ j) (𝓝[>] 0) (𝓝 1) := by
    simpa using (by fun_prop : ContinuousAt (fun x : ℝ ↦ (1 + x ^ 2) ^ j) 0).tendsto.mono_left
      nhdsWithin_le_nhds
  have hdiv := (tendsto_pow_mul_log_pow_nhdsGT_zero hk q).div hden one_ne_zero
  rw [zero_div] at hdiv; exact hdiv

private lemma tendsto_log_pow_mul_nhdsLT_one (q : ℕ) {v : ℝ → ℝ} (hv : ContinuousAt v 1) :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ (q + 1) * v x) (𝓝[<] 1) (𝓝 0) := by
  have hlog : ContinuousAt (fun x : ℝ ↦ (Real.log x) ^ (q + 1)) 1 :=
    (Real.continuousAt_log one_ne_zero).pow (q + 1)
  have hz : (Real.log (1 : ℝ)) ^ (q + 1) * v 1 = 0 := by simp [Real.log_one]
  simpa only [hz] using (hlog.tendsto.mul hv.tendsto).mono_left nhdsWithin_le_nhds

private lemma intervalIntegral_log_pow_mul_deriv {v v' : ℝ → ℝ} (q : ℕ)
    (hv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt v (v' x) x)
    (huv' : IntervalIntegrable (fun x ↦ (Real.log x) ^ (q + 1) * v' x) volume 0 1)
    (hu'v : IntervalIntegrable (fun x ↦ ((q + 1 : ℕ) : ℝ) * (Real.log x) ^ q / x * v x)
      volume 0 1)
    (h0 : Tendsto (fun x ↦ (Real.log x) ^ (q + 1) * v x) (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto (fun x ↦ (Real.log x) ^ (q + 1) * v x) (𝓝[<] 1) (𝓝 0)) :
    ∫ x in (0 : ℝ)..1, (Real.log x) ^ (q + 1) * v' x =
      -∫ x in (0 : ℝ)..1, ((q + 1 : ℕ) : ℝ) * (Real.log x) ^ q / x * v x := by
  have hu : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ (Real.log t) ^ (q + 1))
      (((q + 1 : ℕ) : ℝ) * (Real.log x) ^ q / x) x := fun x hx ↦ by
    have hd := (Real.hasDerivAt_log hx.1.ne').pow (q + 1)
    convert hd using 1; simp only [Nat.add_sub_cancel]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun x hx ↦ (hu x hx).mul (hv x hx)) (hu'v.add huv') h0 h1
  rw [intervalIntegral.integral_add hu'v huv', sub_zero] at hftc; linarith

private lemma hasDerivAt_one_div_one_add_sq_pow (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 / (1 + t ^ 2) ^ m)
      (-2 * (m : ℝ) * x / (1 + x ^ 2) ^ (m + 1)) x := by
  have hden : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ m)
      ((m : ℝ) * (1 + x ^ 2) ^ (m - 1) * (2 * x)) x := by
    simpa [mul_assoc] using ((hasDerivAt_pow 2 x).const_add 1).fun_pow m
  convert hden.inv (by positivity : (1 + x ^ 2) ^ m ≠ 0) using 1
  · ext t; exact one_div _
  · cases m with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, sq ((1 + x ^ 2) ^ (m + 1)), pow_succ (1 + x ^ 2) (m + 1)]
      field_simp [show (1 + x ^ 2) ≠ 0 by positivity]; ring

private lemma hasDerivAt_id_div_one_add_sq_pow (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / (1 + t ^ 2) ^ m)
      (-(2 * (m : ℝ) - 1) / (1 + x ^ 2) ^ m + 2 * (m : ℝ) / (1 + x ^ 2) ^ (m + 1)) x := by
  convert (hasDerivAt_id x).fun_mul (hasDerivAt_one_div_one_add_sq_pow m x) using 1
  · ext t; simp [div_eq_mul_inv]
  · rw [pow_succ (1 + x ^ 2) m]; simp only [id_eq]
    field_simp [show (1 + x ^ 2) ≠ 0 by positivity]; ring

/-! ### Helper Integral Evaluations and Recurrences -/

/-- Moment-logarithm evaluation:
$\int_0^1 x^m (\log x)^q\,dx = \frac{(-1)^q q!}{(m + 1)^{q + 1}}$ for $m, q \in \mathbb{N}$. -/
theorem integral_pow_mul_log_pow (m q : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ m * (Real.log x) ^ q =
      (-1 : ℝ) ^ q * (q.factorial : ℝ) / ((m : ℝ) + 1) ^ (q + 1) := by
  induction q with
  | zero => simp [_root_.integral_pow]
  | succ q ih =>
    let v : ℝ → ℝ := fun x ↦ x ^ (m + 1) / ((m : ℝ) + 1)
    have hv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt v (x ^ m) x := fun x _ ↦ by
      have hd := (hasDerivAt_pow (m + 1) x).div_const ((m : ℝ) + 1)
      convert hd using 1; push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
    have hu'v_eq : ∀ x ∈ Ioo (0 : ℝ) 1, ((q + 1 : ℕ) : ℝ) * (Real.log x) ^ q / x * v x =
        (((q + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) * (x ^ m * (Real.log x) ^ q) := fun x hx ↦ by
      dsimp [v]; rw [pow_succ]; field_simp [hx.1.ne']
    have hu'v : IntervalIntegrable
        (fun x ↦ ((q + 1 : ℕ) : ℝ) * (Real.log x) ^ q / x * v x) volume 0 1 := by
      refine ((intervalIntegrable_pow_mul_log_pow m q).const_mul
        (((q + 1 : ℕ) : ℝ) / ((m : ℝ) + 1))).congr_uIoo fun x hx ↦ ?_
      rw [uIoo_of_le zero_le_one] at hx; exact (hu'v_eq x hx).symm
    have h0 : Tendsto (fun x ↦ (Real.log x) ^ (q + 1) * v x) (𝓝[>] 0) (𝓝 0) := by
      have ht := (tendsto_pow_mul_log_pow_nhdsGT_zero (Nat.succ_pos m) (q + 1)).div_const
        ((m : ℝ) + 1)
      rw [zero_div] at ht; exact ht.congr fun x ↦ by dsimp [v]; rw [pow_succ x m]; ring
    have hibp := intervalIntegral_log_pow_mul_deriv q hv
      (by simpa only [mul_comm] using intervalIntegrable_pow_mul_log_pow m (q + 1))
      hu'v h0 (tendsto_log_pow_mul_nhdsLT_one q (by dsimp [v]; fun_prop))
    rw [show (∫ x in (0 : ℝ)..1, (Real.log x) ^ (q + 1) * x ^ m) =
        ∫ x in (0 : ℝ)..1, x ^ m * (Real.log x) ^ (q + 1) from
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _,
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one hu'v_eq,
      intervalIntegral.integral_const_mul, ih] at hibp
    rw [hibp, Nat.factorial_succ, Nat.cast_mul, pow_succ, pow_succ ((m : ℝ) + 1) (q + 1)]
    field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring

private lemma intervalIntegrable_log_pow_div (q r : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ (Real.log x) ^ q / (1 + x ^ 2) ^ r) volume 0 1 := by
  simpa using intervalIntegrable_pow_mul_log_pow_div_one_add_sq_pow 0 q r

/-- Reduction recurrence for $\int_0^1 (1 + x^2)^{-r}\,dx$ ($r \ge 2$):
$\int_0^1 \frac{dx}{(1 + x^2)^r} = \frac{1}{2^r (r - 1)} +
\frac{2r - 3}{2(r - 1)} \int_0^1 \frac{dx}{(1 + x^2)^{r - 1}}$. -/
theorem integral_one_div_one_add_sq_pow_rec {r : ℕ} (hr : 2 ≤ r) :
    ∫ x in (0 : ℝ)..1, 1 / (1 + x ^ 2) ^ r =
      1 / ((2 : ℝ) ^ r * ((r : ℝ) - 1)) +
        (2 * (r : ℝ) - 3) / (2 * ((r : ℝ) - 1)) *
          ∫ x in (0 : ℝ)..1, 1 / (1 + x ^ 2) ^ (r - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 2 := ⟨r - 2, by omega⟩
  let c₁ : ℝ := -(2 * ((m + 1 : ℕ) : ℝ) - 1)
  let c₂ : ℝ := 2 * ((m + 1 : ℕ) : ℝ)
  have hm := intervalIntegrable_log_pow_div 0 (m + 1)
  have hr' := intervalIntegrable_log_pow_div 0 (m + 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_id_div_one_add_sq_pow (m + 1) x)
    (((hm.const_mul c₁).add (hr'.const_mul c₂)).congr fun _ _ ↦ by
      dsimp [c₁, c₂]; simp only [pow_zero]; ring)
  rw [intervalIntegral.integral_add ((hm.const_mul c₁).congr fun _ _ ↦ by
        dsimp [c₁]; simp only [pow_zero]; ring)
      ((hr'.const_mul c₂).congr fun _ _ ↦ by dsimp [c₂]; simp only [pow_zero]; ring),
    show (∫ x in (0 : ℝ)..1, -(2 * ((m + 1 : ℕ) : ℝ) - 1) / (1 + x ^ 2) ^ (m + 1)) =
      c₁ * ∫ x in (0 : ℝ)..1, 1 / (1 + x ^ 2) ^ (m + 1) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [c₁]; ring,
    show (∫ x in (0 : ℝ)..1, 2 * ((m + 1 : ℕ) : ℝ) / (1 + x ^ 2) ^ (m + 2)) =
      c₂ * ∫ x in (0 : ℝ)..1, 1 / (1 + x ^ 2) ^ (m + 2) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [c₂]; ring,
    show (1 : ℝ) / (1 + (1 : ℝ) ^ 2) ^ (m + 1) = 1 / (2 : ℝ) ^ (m + 1) by norm_num,
    show (0 : ℝ) / (1 + (0 : ℝ) ^ 2) ^ (m + 1) = 0 by simp, sub_zero] at hftc
  rw [show m + 2 - 1 = m + 1 by omega,
    show ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 by push_cast; ring,
    show 2 * ((m + 2 : ℕ) : ℝ) - 3 = 2 * ((m : ℝ) + 1) - 1 by push_cast; ring,
    show ∫ x in (0 : ℝ)..1, 1 / (1 + x ^ 2) ^ (m + 2) = (1 / (2 : ℝ) ^ (m + 1) +
        (2 * ((m : ℝ) + 1) - 1) * ∫ x in (0 : ℝ)..1, 1 / (1 + x ^ 2) ^ (m + 1)) /
        (2 * ((m : ℝ) + 1)) from eq_div_of_mul_eq (by positivity)
      (by dsimp [c₁, c₂] at hftc; push_cast at hftc; linear_combination hftc),
    pow_succ (2 : ℝ) (m + 1)]
  field_simp [show (m : ℝ) + 1 ≠ 0 by positivity, show (2 : ℝ) ^ (m + 1) ≠ 0 by positivity]

/-- Rational-plus-$\pi$ structure of $\int_0^1 (1 + x^2)^{-r}\,dx$ for every $r \ge 1$. -/
theorem integral_one_div_one_add_sq_pow {r : ℕ} (hr : 1 ≤ r) :
    ∃ c₀ c₁ : ℚ, (∫ x in (0 : ℝ)..1, 1 / (1 + x ^ 2) ^ r) = (c₀ : ℝ) + (c₁ : ℝ) * Real.pi := by
  induction r, hr using Nat.le_induction with
  | base => refine ⟨0, 1 / 4, ?_⟩; simp; ring
  | succ r hr ih =>
    obtain ⟨c₀, c₁, hc⟩ := ih
    have hrec := integral_one_div_one_add_sq_pow_rec (by omega : 2 ≤ r + 1)
    rw [Nat.add_sub_cancel, hc] at hrec
    let a : ℚ := 1 / ((2 : ℚ) ^ (r + 1) * (r : ℚ))
    let b : ℚ := (2 * (r : ℚ) - 1) / (2 * (r : ℚ))
    refine ⟨a + b * c₀, b * c₁, ?_⟩
    rw [hrec, show 1 / ((2 : ℝ) ^ (r + 1) * (((r + 1 : ℕ) : ℝ) - 1)) = (a : ℝ) by
        dsimp [a]; push_cast; field_simp [show (r : ℝ) ≠ 0 by positivity]; ring,
      show (2 * ((r + 1 : ℕ) : ℝ) - 3) / (2 * (((r + 1 : ℕ) : ℝ) - 1)) = (b : ℝ) by
        dsimp [b]; push_cast; field_simp [show (r : ℝ) ≠ 0 by positivity]; ring]
    push_cast; ring

/-- Base $r = 1$ evaluation: $\int_0^1 \frac{x}{1 + x^2}\,dx = \frac{1}{2} \log 2$. -/
theorem integral_mul_div_one_add_sq : ∫ x in (0 : ℝ)..1, x / (1 + x ^ 2) = 1 / 2 * Real.log 2 := by
  have h := integral_id_div_sq_add_sq (a := (0 : ℝ)) (b := 1) (c := 1) one_ne_zero
  simp only [one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.log_one, sub_zero] at h
  rw [h]; norm_num; ring

/-- Higher-power evaluation for $r \ge 2$:
$\int_0^1 \frac{x}{(1 + x^2)^r}\,dx = \frac{1 - 2^{-(r - 1)}}{2(r - 1)}$. -/
theorem integral_mul_div_one_add_sq_pow {r : ℕ} (hr : 2 ≤ r) :
    ∫ x in (0 : ℝ)..1, x / (1 + x ^ 2) ^ r =
      (1 - (2 : ℝ)⁻¹ ^ (r - 1)) / (2 * ((r : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 2 := ⟨r - 2, by omega⟩
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -1 / (2 * ((m : ℝ) + 1) * (1 + t ^ 2) ^ (m + 1)))
        (x / (1 + x ^ 2) ^ (m + 2)) x := fun x _ ↦ by
    rw [show (fun t : ℝ ↦ -1 / (2 * ((m : ℝ) + 1) * (1 + t ^ 2) ^ (m + 1))) =
        fun t : ℝ ↦ -(1 / (2 * ((m : ℝ) + 1))) * (1 / (1 + t ^ 2) ^ (m + 1)) by
      ext t; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity,
        show (1 + t ^ 2) ^ (m + 1) ≠ 0 by positivity]]
    exact (show -(1 / (2 * ((m : ℝ) + 1))) * (-2 * ((m + 1 : ℕ) : ℝ) * x /
        (1 + x ^ 2) ^ (m + 1 + 1)) = x / (1 + x ^ 2) ^ (m + 2) by
      push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]) ▸
      ((hasDerivAt_one_div_one_add_sq_pow (m + 1) x).const_mul (-(1 / (2 * ((m : ℝ) + 1)))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by simpa using intervalIntegrable_pow_mul_log_pow_div_one_add_sq_pow 1 0 (m + 2))
  rw [hftc, show m + 2 - 1 = m + 1 by omega,
    show (1 + (1 : ℝ) ^ 2) ^ (m + 1) = (2 : ℝ) ^ (m + 1) by norm_num,
    show (1 + (0 : ℝ) ^ 2) ^ (m + 1) = 1 by norm_num,
    show ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 by push_cast; ring, ← one_div (2 : ℝ), one_div_pow]
  field_simp [show (m : ℝ) + 1 ≠ 0 by positivity, show (2 : ℝ) ^ (m + 1) ≠ 0 by positivity]; ring

private lemma one_sub_one_div_pow_eq (x : ℝ) (m : ℕ) :
    1 - 1 / (1 + x ^ 2) ^ m = x ^ 2 * ∑ j ∈ Finset.Icc 1 m, 1 / (1 + x ^ 2) ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), mul_add, ← ih, pow_succ (1 + x ^ 2) m]
    field_simp [show (1 + x ^ 2) ≠ 0 by positivity]; ring

/-- Integration-by-parts recurrence for $A(q, r) = \int_0^1 \frac{x (\log x)^q}{(1 + x^2)^r}\,dx$
($q \ge 1, r \ge 2$): $A(q, r) = -\frac{q}{2(r - 1)} \sum_{j = 1}^{r - 1} A(q - 1, j)$. -/
theorem integral_mul_log_pow_div_one_add_sq_pow {q r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    ∫ x in (0 : ℝ)..1, x * (Real.log x) ^ q / (1 + x ^ 2) ^ r =
      -((q : ℝ) / (2 * ((r : ℝ) - 1))) *
        ∑ j ∈ Finset.Icc 1 (r - 1),
          ∫ x in (0 : ℝ)..1, x * (Real.log x) ^ (q - 1) / (1 + x ^ 2) ^ j := by
  obtain ⟨q', rfl⟩ : ∃ q' : ℕ, q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 2 := ⟨r - 2, by omega⟩
  let v : ℝ → ℝ := fun x ↦ (1 - 1 / (1 + x ^ 2) ^ (m + 1)) / (2 * ((m : ℝ) + 1))
  have hv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt v (x / (1 + x ^ 2) ^ (m + 2)) x := fun x _ ↦ by
    have hd := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_one_div_one_add_sq_pow (m + 1) x))
      |>.div_const (2 * ((m : ℝ) + 1))
    convert hd using 1; push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring
  have hu'v_eq : ∀ x ∈ Ioo (0 : ℝ) 1, ((q' + 1 : ℕ) : ℝ) * (Real.log x) ^ q' / x * v x =
      (((q' + 1 : ℕ) : ℝ) / (2 * ((m : ℝ) + 1))) *
        ∑ j ∈ Finset.Icc 1 (m + 1), x * (Real.log x) ^ q' / (1 + x ^ 2) ^ j := fun x hx ↦ by
    dsimp [v]; rw [one_sub_one_div_pow_eq]; simp only [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by
      field_simp [hx.1.ne', show (m : ℝ) + 1 ≠ 0 by positivity]
  have hu'v : IntervalIntegrable
      (fun x ↦ ((q' + 1 : ℕ) : ℝ) * (Real.log x) ^ q' / x * v x) volume 0 1 := by
    refine ((IntervalIntegrable.const_mul ((IntervalIntegrable.sum (Finset.Icc 1 (m + 1)) fun j _ ↦
      by simpa using intervalIntegrable_pow_mul_log_pow_div_one_add_sq_pow 1 q' j).congr
        fun x _ ↦ Finset.sum_apply x (Finset.Icc 1 (m + 1)) _)
        (((q' + 1 : ℕ) : ℝ) / (2 * ((m : ℝ) + 1))))).congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_le zero_le_one] at hx; exact (hu'v_eq x hx).symm
  have h0 : Tendsto (fun x ↦ (Real.log x) ^ (q' + 1) * v x) (𝓝[>] 0) (𝓝 0) := by
    have ht := (tendsto_finsetSum (Finset.Icc 1 (m + 1)) fun j _ ↦
      tendsto_pow_mul_log_pow_div_one_add_sq_pow_nhdsGT_zero
        (k := 2) (by decide) (q' + 1) j).const_mul (1 / (2 * ((m : ℝ) + 1)))
    rw [Finset.sum_const_zero, mul_zero] at ht
    refine ht.congr fun x ↦ ?_
    dsimp [v]; rw [one_sub_one_div_pow_eq]; simp only [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hibp := intervalIntegral_log_pow_mul_deriv q' hv
    ((intervalIntegrable_pow_mul_log_pow_div_one_add_sq_pow 1 (q' + 1) (m + 2)).congr fun _ _ ↦ by
      simp only [pow_one]; ring)
    hu'v h0 (tendsto_log_pow_mul_nhdsLT_one q' (by dsimp [v]; fun_prop (disch := positivity)))
  rw [show (∫ x in (0 : ℝ)..1, (Real.log x) ^ (q' + 1) * (x / (1 + x ^ 2) ^ (m + 2))) =
      ∫ x in (0 : ℝ)..1, x * (Real.log x) ^ (q' + 1) / (1 + x ^ 2) ^ (m + 2) from
    intervalIntegral.integral_congr fun _ _ ↦ by ring,
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one hu'v_eq,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun j _ ↦ by
      simpa using intervalIntegrable_pow_mul_log_pow_div_one_add_sq_pow 1 q' j] at hibp
  rw [hibp, show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel]; push_cast; ring

/-- Integration-by-parts recurrence for $B(q, r) = \int_0^1 \frac{(\log x)^q}{(1 + x^2)^r}\,dx$
($q \ge 1, r \ge 2$):
$B(q, r) = \frac{2r - 3}{2(r - 1)} B(q, r - 1) - \frac{q}{2(r - 1)} B(q - 1, r - 1)$. -/
theorem integral_log_pow_div_one_add_sq_pow {q r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    ∫ x in (0 : ℝ)..1, (Real.log x) ^ q / (1 + x ^ 2) ^ r =
      (2 * (r : ℝ) - 3) / (2 * ((r : ℝ) - 1)) *
          (∫ x in (0 : ℝ)..1, (Real.log x) ^ q / (1 + x ^ 2) ^ (r - 1)) -
        (q : ℝ) / (2 * ((r : ℝ) - 1)) *
          (∫ x in (0 : ℝ)..1, (Real.log x) ^ (q - 1) / (1 + x ^ 2) ^ (r - 1)) := by
  obtain ⟨q', rfl⟩ : ∃ q' : ℕ, q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 2 := ⟨r - 2, by omega⟩
  let v : ℝ → ℝ := fun x ↦ x / (1 + x ^ 2) ^ (m + 1)
  let c₁ : ℝ := -(2 * ((m + 1 : ℕ) : ℝ) - 1)
  let c₂ : ℝ := 2 * ((m + 1 : ℕ) : ℝ)
  have hm := intervalIntegrable_log_pow_div (q' + 1) (m + 1)
  have hr' := intervalIntegrable_log_pow_div (q' + 1) (m + 2)
  have huv'_eq : ∀ x : ℝ, (Real.log x) ^ (q' + 1) *
      (c₁ / (1 + x ^ 2) ^ (m + 1) + c₂ / (1 + x ^ 2) ^ (m + 2)) =
      c₁ * ((Real.log x) ^ (q' + 1) / (1 + x ^ 2) ^ (m + 1)) +
        c₂ * ((Real.log x) ^ (q' + 1) / (1 + x ^ 2) ^ (m + 2)) := fun _ ↦ by ring
  have hu'v_eq : ∀ x ∈ Ioo (0 : ℝ) 1, ((q' + 1 : ℕ) : ℝ) * (Real.log x) ^ q' / x * v x =
      ((q' + 1 : ℕ) : ℝ) * ((Real.log x) ^ q' / (1 + x ^ 2) ^ (m + 1)) := fun x hx ↦ by
    dsimp [v]; field_simp [hx.1.ne']
  have hu'v : IntervalIntegrable
      (fun x ↦ ((q' + 1 : ℕ) : ℝ) * (Real.log x) ^ q' / x * v x) volume 0 1 := by
    refine ((intervalIntegrable_log_pow_div q' (m + 1)).const_mul
      ((q' + 1 : ℕ) : ℝ)).congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_le zero_le_one] at hx; exact (hu'v_eq x hx).symm
  have h0 : Tendsto (fun x ↦ (Real.log x) ^ (q' + 1) * v x) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_pow_mul_log_pow_div_one_add_sq_pow_nhdsGT_zero le_rfl (q' + 1) (m + 1)).congr
      fun x ↦ by dsimp [v]; simp only [pow_one]; ring
  have h1 : Tendsto (fun x ↦ (Real.log x) ^ (q' + 1) * v x) (𝓝[<] 1) (𝓝 0) :=
    tendsto_log_pow_mul_nhdsLT_one q' (by dsimp [v]; fun_prop (disch := positivity))
  have hibp := intervalIntegral_log_pow_mul_deriv q'
    (fun x _ ↦ hasDerivAt_id_div_one_add_sq_pow (m + 1) x)
    (((hm.const_mul c₁).add (hr'.const_mul c₂)).congr fun _ _ ↦ (huv'_eq _).symm) hu'v h0 h1
  rw [intervalIntegral.integral_congr fun x _ ↦ huv'_eq x,
    intervalIntegral.integral_add (hm.const_mul c₁) (hr'.const_mul c₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one hu'v_eq,
    intervalIntegral.integral_const_mul] at hibp
  rw [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel,
    show 2 * ((m + 2 : ℕ) : ℝ) - 3 = 2 * ((m : ℝ) + 1) - 1 by push_cast; ring,
    show ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 by push_cast; ring,
    show ∫ x in (0 : ℝ)..1, (Real.log x) ^ (q' + 1) / (1 + x ^ 2) ^ (m + 2) =
      ((2 * ((m : ℝ) + 1) - 1) *
          (∫ x in (0 : ℝ)..1, (Real.log x) ^ (q' + 1) / (1 + x ^ 2) ^ (m + 1)) -
        ((q' : ℝ) + 1) *
          (∫ x in (0 : ℝ)..1, (Real.log x) ^ q' / (1 + x ^ 2) ^ (m + 1))) /
        (2 * ((m : ℝ) + 1)) from eq_div_of_mul_eq (by positivity)
      (by dsimp [c₁, c₂] at hibp; push_cast at hibp; linear_combination hibp)]
  push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]

/-! ### Partial-Fraction Decompositions -/

private lemma partialFraction_step_ge_two (m : ℕ) {r : ℕ} (hr : 2 ≤ r) (x : ℝ) :
    x ^ (m + 2) / (1 + x ^ 2) ^ r =
      x ^ m / (1 + x ^ 2) ^ (r - 1) - x ^ m / (1 + x ^ 2) ^ r := by
  obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ (1 + x ^ 2) r']
  field_simp [show (1 + x ^ 2) ≠ 0 by positivity]; ring

private lemma partialFraction_step_one (m : ℕ) (x : ℝ) :
    x ^ (m + 2) / (1 + x ^ 2) = x ^ m - x ^ m / (1 + x ^ 2) := by
  field_simp [show (1 + x ^ 2) ≠ 0 by positivity]; ring

private lemma sum_Icc_sub_step {a₀ r' : ℕ} (ha₀ : a₀ ≤ r' + 1) (C₁ C₂ : ℕ → ℚ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc a₀ (r' + 1),
        (((if i ≤ r' then C₁ i else 0) - C₂ i : ℚ) : ℝ) * f i) =
      (∑ i ∈ Finset.Icc a₀ r', (C₁ i : ℝ) * f i) -
        ∑ i ∈ Finset.Icc a₀ (r' + 1), (C₂ i : ℝ) * f i := by
  have hIcc : (∑ i ∈ Finset.Icc a₀ (r' + 1), (if i ≤ r' then (C₁ i : ℝ) else 0) * f i) =
      ∑ i ∈ Finset.Icc a₀ r', (C₁ i : ℝ) * f i := by
    rw [Finset.sum_Icc_succ_top ha₀]
    simp only [show ¬(r' + 1 ≤ r') by omega, ↓reduceIte, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_Icc.mp hi).2]
  rw [← hIcc, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by push_cast; split_ifs <;> ring

private lemma sum_range_add_two_sub (M : ℕ) (a : ℚ) (p₁ p₂ : ℕ → ℚ) (x : ℝ) :
    (∑ m ∈ Finset.range (M + 2),
        (((if m = M then a else 0) + (if m < M then p₁ m - p₂ m else 0) : ℚ) : ℝ) * x ^ m) =
      (a : ℝ) * x ^ M + (∑ m ∈ Finset.range M, (p₁ m : ℝ) * x ^ m) -
        ∑ m ∈ Finset.range M, (p₂ m : ℝ) * x ^ m := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [show M + 1 ≠ M by omega, show ¬(M + 1 < M) by omega, show ¬(M < M) by omega,
    ↓reduceIte, add_zero, Rat.cast_zero, zero_mul]
  rw [show (∑ m ∈ Finset.range M,
      (((if m = M then a else 0) + (if m < M then p₁ m - p₂ m else 0) : ℚ) : ℝ) * x ^ m) =
      (∑ m ∈ Finset.range M, (p₁ m : ℝ) * x ^ m) - ∑ m ∈ Finset.range M, (p₂ m : ℝ) * x ^ m by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m hm ↦ by
      have hmlt : m < M := Finset.mem_range.mp hm
      simp only [hmlt.ne, ↓reduceIte, zero_add, hmlt, Rat.cast_sub]; ring]
  ring

private lemma partialFraction_general_aux (b : ℕ) :
    ∀ n r : ℕ, 1 ≤ r →
      ∃ (p : ℕ → ℚ) (C : ℕ → ℚ), ∀ x : ℝ,
        x ^ (2 * n + b) / (1 + x ^ 2) ^ r =
          (∑ m ∈ Finset.range (2 * n + b), (p m : ℝ) * x ^ m) +
            ∑ i ∈ Finset.Icc 1 r, (C i : ℝ) * (x ^ b / (1 + x ^ 2) ^ i) := by
  intro n; induction n with
  | zero =>
    intro r hr; refine ⟨fun _ ↦ 0, fun i ↦ if i = r then 1 else 0, fun x ↦ ?_⟩
    simp only [mul_zero, zero_add, Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single r (fun _ _ hi ↦ by simp [hi])
      (fun h ↦ (h (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)).elim)]; simp
  | succ n ih =>
    intro r hr; by_cases hr1 : r = 1
    · subst hr1; obtain ⟨p, C, hpc⟩ := ih 1 (le_refl 1)
      refine ⟨fun m ↦ (if m = 2 * n + b then 1 else 0) + (if m < 2 * n + b then 0 - p m else 0),
        fun i ↦ -C i, fun x ↦ ?_⟩
      rw [show 2 * (n + 1) + b = (2 * n + b) + 2 by omega, pow_one,
        partialFraction_step_one (2 * n + b) x,
        show x ^ (2 * n + b) / (1 + x ^ 2) = x ^ (2 * n + b) / (1 + x ^ 2) ^ 1 by simp, hpc x,
        sum_range_add_two_sub (2 * n + b) 1 (fun _ ↦ 0) p x,
        show (∑ i ∈ Finset.Icc 1 1, ((-C i : ℚ) : ℝ) * (x ^ b / (1 + x ^ 2) ^ i)) =
          -(∑ i ∈ Finset.Icc 1 1, (C i : ℝ) * (x ^ b / (1 + x ^ 2) ^ i)) by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring]
      simp; ring
    · obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' + 1 := ⟨r - 1, by omega⟩
      obtain ⟨p₁, C₁, hpc₁⟩ := ih r' (by omega); obtain ⟨p₂, C₂, hpc₂⟩ := ih (r' + 1) hr
      refine ⟨fun m ↦ (if m = 2 * n + b then 0 else 0) +
          (if m < 2 * n + b then p₁ m - p₂ m else 0),
        fun i ↦ (if i ≤ r' then C₁ i else 0) - C₂ i, fun x ↦ ?_⟩
      have hstep := partialFraction_step_ge_two (2 * n + b) (by omega : 2 ≤ r' + 1) x
      rw [Nat.add_sub_cancel] at hstep
      rw [show 2 * (n + 1) + b = (2 * n + b) + 2 by omega, hstep, hpc₁ x, hpc₂ x,
        sum_range_add_two_sub (2 * n + b) 0 p₁ p₂ x, sum_Icc_sub_step (by omega : 1 ≤ r' + 1)]
      simp; ring

/-- Partial-fraction decomposition of $x^{2n - 1} / (1 + x^2)^r$ ($n, r \ge 1$) into a rational
polynomial of degree $< 2n - 1$ plus a rational linear combination of $x / (1 + x^2)^i$ for
$1 \le i \le r$. -/
theorem partialFraction_odd_pow_div_one_add_sq_pow {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∃ (p : ℕ → ℚ) (C : ℕ → ℚ), ∀ x : ℝ,
      x ^ (2 * n - 1) / (1 + x ^ 2) ^ r =
        (∑ m ∈ Finset.range (2 * n - 1), (p m : ℝ) * x ^ m) +
          ∑ i ∈ Finset.Icc 1 r, (C i : ℝ) * (x / (1 + x ^ 2) ^ i) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p, C, hpc⟩ := partialFraction_general_aux 1 k r hr
  exact ⟨p, C, fun x ↦ by
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; simpa only [pow_one] using hpc x⟩

/-- Partial-fraction decomposition of $x^{2n} / (1 + x^2)^r$ ($r \ge 1$) into a rational polynomial
of degree $< 2n$ plus a rational linear combination of $1 / (1 + x^2)^i$ for $1 \le i \le r$. -/
theorem partialFraction_even_pow_div_one_add_sq_pow (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (p : ℕ → ℚ) (D : ℕ → ℚ), ∀ x : ℝ,
      x ^ (2 * n) / (1 + x ^ 2) ^ r =
        (∑ m ∈ Finset.range (2 * n), (p m : ℝ) * x ^ m) +
          ∑ i ∈ Finset.Icc 1 r, (D i : ℝ) * (1 / (1 + x ^ 2) ^ i) := by
  obtain ⟨p, D, hpd⟩ := partialFraction_general_aux 0 n r hr
  exact ⟨p, D, fun x ↦ by simpa only [add_zero, pow_zero] using hpd x⟩

private lemma partialFraction_subdegree_aux (b a₀ : ℕ) (ha₀ : 1 ≤ a₀) :
    ∀ k r : ℕ, k + a₀ ≤ r → ∃ C : ℕ → ℚ, ∀ x : ℝ,
      x ^ (2 * k + b) / (1 + x ^ 2) ^ r =
        ∑ i ∈ Finset.Icc a₀ r, (C i : ℝ) * (x ^ b / (1 + x ^ 2) ^ i) := by
  intro k; induction k with
  | zero =>
    intro r hr; refine ⟨fun i ↦ if i = r then 1 else 0, fun x ↦ ?_⟩
    rw [mul_zero, zero_add, Finset.sum_eq_single r (fun _ _ hi ↦ by simp [hi])
      (fun h ↦ (h (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).elim)]; simp
  | succ k ih =>
    intro r hr; obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' + 1 := ⟨r - 1, by omega⟩
    obtain ⟨C₁, hC₁⟩ := ih r' (by omega); obtain ⟨C₂, hC₂⟩ := ih (r' + 1) (by omega)
    refine ⟨fun i ↦ (if i ≤ r' then C₁ i else 0) - C₂ i, fun x ↦ ?_⟩
    have hstep := partialFraction_step_ge_two (2 * k + b) (by omega : 2 ≤ r' + 1) x
    rw [Nat.add_sub_cancel] at hstep
    rw [show 2 * (k + 1) + b = (2 * k + b) + 2 by omega, hstep, hC₁ x, hC₂ x,
      sum_Icc_sub_step (by omega : a₀ ≤ r' + 1)]

/-- Pure partial-fraction decomposition for even sub-degree $2k < 2r$ ($k < r$):
$x^{2k} / (1 + x^2)^r = \sum_{i = 1}^r C_i / (1 + x^2)^i$ with no polynomial remainder. -/
theorem partialFraction_even_pow_div_one_add_sq_pow_of_lt {k r : ℕ} (hkr : k < r) :
    ∃ C : ℕ → ℚ, ∀ x : ℝ, x ^ (2 * k) / (1 + x ^ 2) ^ r =
      ∑ i ∈ Finset.Icc 1 r, (C i : ℝ) * (1 / (1 + x ^ 2) ^ i) := by
  obtain ⟨C, hC⟩ := partialFraction_subdegree_aux 0 1 (le_refl 1) k r (by omega)
  exact ⟨C, fun x ↦ by simpa only [add_zero, pow_zero] using hC x⟩

/-- Pure partial-fraction decomposition for odd sub-degree $2k + 1 < 2r - 1$ ($k + 1 < r$):
$x^{2k + 1} / (1 + x^2)^r = \sum_{i = 2}^r D_i x / (1 + x^2)^i$ with no $i = 1$ pole term. -/
theorem partialFraction_odd_pow_div_one_add_sq_pow_of_lt {k r : ℕ} (hkr : k + 1 < r) :
    ∃ D : ℕ → ℚ, ∀ x : ℝ, x ^ (2 * k + 1) / (1 + x ^ 2) ^ r =
      ∑ i ∈ Finset.Icc 2 r, (D i : ℝ) * (x / (1 + x ^ 2) ^ i) := by
  obtain ⟨D, hD⟩ := partialFraction_subdegree_aux 1 2 (by decide) k r (by omega)
  exact ⟨D, fun x ↦ by simpa only [pow_one] using hD x⟩

/-- Combined pure partial-fraction decomposition under the sharp bound
$\lfloor m / 2 \rfloor + (m \bmod 2) < r$: $x^m / (1 + x^2)^r$ expands purely over
$1 / (1 + x^2)^i$ ($1 \le i \le r$) and $x / (1 + x^2)^i$ ($2 \le i \le r$). -/
theorem partialFraction_pow_div_one_add_sq_pow_of_lt {m r : ℕ} (hmr : m / 2 + m % 2 < r) :
    ∃ C D : ℕ → ℚ, ∀ x : ℝ, x ^ m / (1 + x ^ 2) ^ r =
      (∑ i ∈ Finset.Icc 1 r, (C i : ℝ) * (1 / (1 + x ^ 2) ^ i)) +
        ∑ i ∈ Finset.Icc 2 r, (D i : ℝ) * (x / (1 + x ^ 2) ^ i) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · obtain ⟨C, hC⟩ := partialFraction_even_pow_div_one_add_sq_pow_of_lt (by omega : k < r)
    exact ⟨C, fun _ ↦ 0, fun x ↦ by simp [hC x]⟩
  · obtain ⟨D, hD⟩ := partialFraction_odd_pow_div_one_add_sq_pow_of_lt (by omega : k + 1 < r)
    exact ⟨fun _ ↦ 0, D, fun x ↦ by simp [hD x]⟩

/-! ### Basis Closure Helpers and Structure Theorems `MT1`, `MT2`, `DTTH1` -/

private lemma sum_rat_mul_mem {P : ℝ → Prop} (h0 : P 0) (hadd : ∀ {x y : ℝ}, P x → P y → P (x + y))
    (hmul : ∀ (a : ℚ) {y : ℝ}, P y → P ((a : ℝ) * y)) {ι : Type*} (s : Finset ι)
    (w : ι → ℚ) (f : ι → ℝ) (hf : ∀ i ∈ s, P (f i)) : P (∑ i ∈ s, (w i : ℝ) * f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact hadd (hmul (w x) (hf x (Finset.mem_insert_self x s)))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_Icc_eq_sum_Icc_of_le {a b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (c : ℕ → ℚ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc a b₁, (c i : ℝ) * f i) =
      ∑ i ∈ Finset.Icc a b₂, ((if i ≤ b₁ then c i else 0 : ℚ) : ℝ) * f i := by
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hb)]
  · exact Finset.sum_congr rfl fun _ hi ↦ by simp [(Finset.mem_Icc.mp hi).2]
  · intro _ hi hni
    exact by simp [show ¬(_ ≤ b₁) from fun hle ↦
      hni (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, hle⟩)]

private def InOddBasis (q : ℕ) (y : ℝ) : Prop :=
  ∃ (l₀ l_const : ℚ) (l : ℕ → ℚ), y = (l₀ : ℝ) * Real.log 2 +
    (∑ i ∈ Finset.Icc 1 q, (l i : ℝ) * (riemannZeta ((i + 1 : ℕ) : ℂ)).re) + (l_const : ℝ)

private lemma inOddBasis_ratCast (q : ℕ) (a : ℚ) : InOddBasis q (a : ℝ) :=
  ⟨0, a, fun _ ↦ 0, by simp⟩

private lemma inOddBasis_mono {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) {y : ℝ} (hy : InOddBasis q₁ y) :
    InOddBasis q₂ y := by
  obtain ⟨l₀, lc, l, rfl⟩ := hy
  exact ⟨l₀, lc, fun i ↦ if i ≤ q₁ then l i else 0,
    by rw [sum_Icc_eq_sum_Icc_of_le hq l (fun i ↦ (riemannZeta ((i + 1 : ℕ) : ℂ)).re)]⟩

private lemma inOddBasis_add {q : ℕ} {x y : ℝ} (hx : InOddBasis q x) (hy : InOddBasis q y) :
    InOddBasis q (x + y) := by
  obtain ⟨l₀, lc, l, rfl⟩ := hx; obtain ⟨m₀, mc, m, rfl⟩ := hy
  exact ⟨l₀ + m₀, lc + mc, fun i ↦ l i + m i,
    by push_cast; simp [add_mul, Finset.sum_add_distrib]; ring⟩

private lemma inOddBasis_rat_mul {q : ℕ} (a : ℚ) {y : ℝ} (hy : InOddBasis q y) :
    InOddBasis q ((a : ℝ) * y) := by
  obtain ⟨l₀, lc, l, rfl⟩ := hy
  exact ⟨a * l₀, a * lc, fun i ↦ a * l i, by push_cast; simp [mul_add, mul_assoc, Finset.mul_sum]⟩

private lemma A_structure (q : ℕ) :
    ∀ r : ℕ, 1 ≤ r →
      InOddBasis q (∫ x in (0 : ℝ)..1, x * (Real.log x) ^ q / (1 + x ^ 2) ^ r) := by
  induction q with
  | zero =>
    intro r hr; rcases eq_or_lt_of_le hr with rfl | hr1
    · exact ⟨1 / 2, 0, fun _ ↦ 0, by simp [integral_mul_div_one_add_sq]⟩
    · exact (show (((1 - (1 / 2 : ℚ) ^ (r - 1)) / (2 * ((r : ℚ) - 1)) : ℚ) : ℝ) =
        ∫ x in (0 : ℝ)..1, x * (Real.log x) ^ 0 / (1 + x ^ 2) ^ r by
        simp only [pow_zero, mul_one, integral_mul_div_one_add_sq_pow (by omega : 2 ≤ r)]
        push_cast; ring) ▸ inOddBasis_ratCast 0 _
  | succ q ih =>
    intro r hr; rcases eq_or_lt_of_le hr with rfl | hr1
    · have hA := Real.integral_mul_log_pow_div_one_add_sq (Nat.succ_pos q)
      refine ⟨0, 0, fun i ↦ if i = q + 1 then (-1 : ℚ) ^ (q + 1) * ((q + 1).factorial : ℚ) /
        (2 : ℚ) ^ (1 + 2 * (q + 1)) * ((2 : ℚ) ^ (q + 1) - 1) else 0, ?_⟩
      simp only [pow_one, Rat.cast_zero, zero_mul, zero_add, add_zero] at hA ⊢
      rw [hA, Finset.sum_eq_single (q + 1) (fun _ _ hi ↦ by simp [hi])
        (fun h ↦ (h (Finset.mem_Icc.mpr ⟨Nat.succ_pos q, le_rfl⟩)).elim),
        show ((q + 1 : ℕ) : ℂ) + 1 = (((q + 1 + 1 : ℕ) : ℂ)) by push_cast; ring |>.symm]
      simp only [ite_true, Nat.succ_eq_add_one]; push_cast; rfl
    · rw [integral_mul_log_pow_div_one_add_sq_pow (Nat.succ_pos q) (by omega : 2 ≤ r),
        Nat.succ_eq_add_one, Nat.add_sub_cancel, show -(((q + 1 : ℕ) : ℝ) / (2 * ((r : ℝ) - 1))) =
        ((-(((q + 1 : ℕ) : ℚ) / (2 * ((r : ℚ) - 1))) : ℚ) : ℝ) by push_cast; rfl]
      refine inOddBasis_rat_mul _ (inOddBasis_mono (Nat.le_succ q) ?_)
      simpa using sum_rat_mul_mem (by simpa using inOddBasis_ratCast q 0) inOddBasis_add
        inOddBasis_rat_mul (Finset.Icc 1 (r - 1)) (fun _ ↦ 1)
        (fun j ↦ ∫ x in (0 : ℝ)..1, x * (Real.log x) ^ q / (1 + x ^ 2) ^ j)
        (fun j hj ↦ ih j (Finset.mem_Icc.mp hj).1)

private def InEvenBasis (q : ℕ) (y : ℝ) : Prop :=
  ∃ (l₀ l_const : ℚ) (l c : ℕ → ℚ), y = (l₀ : ℝ) * DirichletBeta.catalanConstant +
    (∑ i ∈ Finset.Icc 1 (q / 2 + 1), (l i : ℝ) * Real.pi ^ (2 * i - 1)) +
    (∑ j ∈ Finset.Icc 2 ((q + 1) / 2), (c j : ℝ) *
      (Real.polygamma (2 * j - 1) (1 / 4) - Real.polygamma (2 * j - 1) (3 / 4))) + (l_const : ℝ)

private lemma inEvenBasis_ratCast (q : ℕ) (a : ℚ) : InEvenBasis q (a : ℝ) :=
  ⟨0, a, fun _ ↦ 0, fun _ ↦ 0, by simp⟩

private lemma inEvenBasis_mono {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) {y : ℝ} (hy : InEvenBasis q₁ y) :
    InEvenBasis q₂ y := by
  obtain ⟨l₀, lc, l, c, rfl⟩ := hy
  exact ⟨l₀, lc, fun i ↦ if i ≤ q₁ / 2 + 1 then l i else 0,
    fun j ↦ if j ≤ (q₁ + 1) / 2 then c j else 0, by
    rw [sum_Icc_eq_sum_Icc_of_le (b₂ := q₂ / 2 + 1) (by omega) l _,
      sum_Icc_eq_sum_Icc_of_le (b₂ := (q₂ + 1) / 2) (by omega) c _]⟩

private lemma inEvenBasis_add {q : ℕ} {x y : ℝ} (hx : InEvenBasis q x) (hy : InEvenBasis q y) :
    InEvenBasis q (x + y) := by
  obtain ⟨l₀, lc, l, c, rfl⟩ := hx; obtain ⟨m₀, mc, m, d, rfl⟩ := hy
  exact ⟨l₀ + m₀, lc + mc, fun i ↦ l i + m i, fun j ↦ c j + d j,
    by push_cast; simp [add_mul, Finset.sum_add_distrib]; ring⟩

private lemma inEvenBasis_rat_mul {q : ℕ} (a : ℚ) {y : ℝ} (hy : InEvenBasis q y) :
    InEvenBasis q ((a : ℝ) * y) := by
  obtain ⟨l₀, lc, l, c, rfl⟩ := hy
  exact ⟨a * l₀, a * lc, fun i ↦ a * l i, fun j ↦ a * c j,
    by push_cast; simp [mul_add, mul_assoc, Finset.mul_sum]⟩

private lemma B_structure_base_r1 (q : ℕ) :
    InEvenBasis (q + 1) (∫ x in (0 : ℝ)..1, (Real.log x) ^ (q + 1) / (1 + x ^ 2)) := by
  rcases Nat.even_or_odd' (q + 1) with ⟨k, hk | hk⟩
  · have hk_pos : 1 ≤ k := by omega
    obtain ⟨β, hβ⟩ : ∃ β : ℚ, (DirichletBeta.dirichletBeta (2 * k + 1 : ℕ)).re =
        (β : ℝ) * Real.pi ^ (2 * k + 1) :=
      ⟨(-1 : ℚ) ^ k * (eulerNumber (2 * k) : ℚ) / (2 ^ (2 * k + 2) * ((2 * k).factorial : ℚ)), by
        rw [show ((2 * k + 1 : ℕ) : ℂ) = 2 * (k : ℂ) + 1 by push_cast; rfl,
          DirichletBeta.dirichletBeta_two_mul_add_one_re k]; push_cast; ring⟩
    refine ⟨0, 0, fun i ↦ if i = k + 1 then ((2 * k).factorial : ℚ) * β else 0, fun _ ↦ 0, ?_⟩
    rw [hk, Real.integral_log_pow_div_one_add_sq_even_nat hk_pos, hβ]
    simp only [Rat.cast_zero, zero_mul, zero_add, add_zero, Finset.sum_const_zero]
    rw [show (2 * k) / 2 + 1 = k + 1 by omega, Finset.sum_eq_single (k + 1)
      (fun _ _ hi ↦ by simp [hi]) (fun h ↦ (h (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).elim)]
    simp only [ite_true, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; push_cast; ring
  · cases k with
    | zero =>
      rw [show q + 1 = 1 by omega]
      exact ⟨-1, 0, fun _ ↦ 0, fun _ ↦ 0, by simp [Real.integral_log_div_one_add_sq]⟩
    | succ k =>
      have hkol := Real.polygamma_one_fourth_sub_polygamma_three_fourth (by omega : 1 ≤ k + 2)
      rw [show 2 * (k + 2) - 1 = 2 * (k + 1) + 1 by omega,
        show 2 * (k + 2) = 2 * (k + 1) + 2 by omega] at hkol
      refine ⟨0, 0, fun _ ↦ 0, fun j ↦ if j = k + 2 then -(1 : ℚ) / (2 : ℚ) ^ (4 * (k + 2))
        else 0, ?_⟩
      rw [hk, Real.integral_log_pow_div_one_add_sq_odd_nat (k + 1)]
      simp only [Rat.cast_zero, zero_mul, zero_add, add_zero, Finset.sum_const_zero]
      rw [show (2 * (k + 1) + 1 + 1) / 2 = k + 2 by omega, Finset.sum_eq_single (k + 2)
        (fun _ _ hj ↦ by simp [hj]) (fun h ↦ (h (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).elim)]
      simp only [ite_true, show 2 * (k + 2) - 1 = 2 * (k + 1) + 1 by omega, hkol]
      push_cast; field_simp [show (2 : ℝ) ^ (4 * (k + 2)) ≠ 0 by positivity]

private lemma B_structure (q : ℕ) :
    ∀ r : ℕ, 1 ≤ r →
      InEvenBasis q (∫ x in (0 : ℝ)..1, (Real.log x) ^ q / (1 + x ^ 2) ^ r) := by
  induction q with
  | zero =>
    intro r hr; obtain ⟨c₀, c₁, hc⟩ := integral_one_div_one_add_sq_pow hr
    exact ⟨0, c₀, fun _ ↦ c₁, fun _ ↦ 0, by simpa [pow_zero, add_comm] using hc⟩
  | succ q ih =>
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => simpa only [pow_one] using B_structure_base_r1 q
    | succ r hr ihr =>
      rw [integral_log_pow_div_one_add_sq_pow (Nat.succ_pos q) (by omega : 2 ≤ r + 1),
        Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_sub_cancel, sub_eq_add_neg,
        show (2 * ((r + 1 : ℕ) : ℝ) - 3) / (2 * (((r + 1 : ℕ) : ℝ) - 1)) =
          (((2 * ((r + 1 : ℕ) : ℚ) - 3) / (2 * (((r + 1 : ℕ) : ℚ) - 1)) : ℚ) : ℝ) by
          push_cast; rfl, ← neg_mul,
        show -(((q + 1 : ℕ) : ℝ) / (2 * (((r + 1 : ℕ) : ℝ) - 1))) =
          ((-(((q + 1 : ℕ) : ℚ) / (2 * (((r + 1 : ℕ) : ℚ) - 1))) : ℚ) : ℝ) by push_cast; rfl]
      exact inEvenBasis_add (inEvenBasis_rat_mul _ ihr)
        (inEvenBasis_rat_mul _ (inEvenBasis_mono (Nat.le_succ q) (ih r hr)))

private lemma intervalIntegrable_finsetSum_rat_mul {ι : Type*} (s : Finset ι)
    (w : ι → ℚ) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun x : ℝ ↦ ∑ i ∈ s, (w i : ℝ) * f i x) volume 0 1 :=
  (IntervalIntegrable.sum s fun i hi ↦ (hf i hi).const_mul (w i : ℝ)).congr fun x _ ↦
    Finset.sum_apply x s _

private lemma integral_finsetSum_rat_mul {ι : Type*} (s : Finset ι)
    (w : ι → ℚ) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    ∫ x in (0 : ℝ)..1, (∑ i ∈ s, (w i : ℝ) * f i x) =
      ∑ i ∈ s, (w i : ℝ) * ∫ x in (0 : ℝ)..1, f i x := by
  rw [intervalIntegral.integral_finsetSum fun i hi ↦ (hf i hi).const_mul (w i : ℝ)]
  exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _

private lemma paperI_zero_eq_decomposition (a b q r M : ℕ)
    {p C : ℕ → ℚ} (hsplit : ∀ x : ℝ, x ^ a / (1 + x ^ 2) ^ r =
      (∑ m ∈ Finset.range M, (p m : ℝ) * x ^ m) +
        ∑ i ∈ Finset.Icc 1 r, (C i : ℝ) * (x ^ b / (1 + x ^ 2) ^ i)) :
    paperI a 0 q r = ((∑ m ∈ Finset.range M,
        p m * (-1 : ℚ) ^ q * (q.factorial : ℚ) / ((m : ℚ) + 1) ^ (q + 1) : ℚ) : ℝ) +
      ∑ i ∈ Finset.Icc 1 r, (C i : ℝ) *
        ∫ x in (0 : ℝ)..1, x ^ b * (Real.log x) ^ q / (1 + x ^ 2) ^ i := by
  simp only [paperI_def, Nat.sub_zero, pow_zero, mul_one]
  have hm : ∀ m ∈ Finset.range M,
      IntervalIntegrable (fun x : ℝ ↦ x ^ m * (Real.log x) ^ q) volume 0 1 :=
    fun m _ ↦ intervalIntegrable_pow_mul_log_pow m q
  have hi : ∀ i ∈ Finset.Icc 1 r,
      IntervalIntegrable (fun x : ℝ ↦ x ^ b * (Real.log x) ^ q / (1 + x ^ 2) ^ i) volume 0 1 :=
    fun i _ ↦ intervalIntegrable_pow_mul_log_pow_div_one_add_sq_pow b q i
  rw [show (fun x : ℝ ↦ x ^ a * (Real.log x) ^ q / (1 + x ^ 2) ^ r) = fun x : ℝ ↦
      (∑ m ∈ Finset.range M, (p m : ℝ) * (x ^ m * (Real.log x) ^ q)) +
        ∑ i ∈ Finset.Icc 1 r, (C i : ℝ) * (x ^ b * (Real.log x) ^ q / (1 + x ^ 2) ^ i) by
    ext x; rw [← div_mul_eq_mul_div, hsplit x, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    intervalIntegral.integral_add (intervalIntegrable_finsetSum_rat_mul (Finset.range M) p _ hm)
      (intervalIntegrable_finsetSum_rat_mul (Finset.Icc 1 r) C _ hi),
    integral_finsetSum_rat_mul (Finset.range M) p _ hm,
    integral_finsetSum_rat_mul (Finset.Icc 1 r) C _ hi]
  congr 1; push_cast
  exact Finset.sum_congr rfl fun m _ ↦ by rw [integral_pow_mul_log_pow]; ring

private lemma dtth1_even_general (n q : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    InEvenBasis q (paperI (2 * n) 0 q r) := by
  obtain ⟨p, D, hpd⟩ := partialFraction_even_pow_div_one_add_sq_pow n hr
  rw [paperI_zero_eq_decomposition (2 * n) 0 q r (2 * n)
    (fun x ↦ by simpa only [pow_zero] using hpd x)]
  exact inEvenBasis_add (inEvenBasis_ratCast q _) (sum_rat_mul_mem
    (by simpa using inEvenBasis_ratCast q 0) inEvenBasis_add inEvenBasis_rat_mul
    (Finset.Icc 1 r) D _ fun i hi ↦ by
      simpa only [pow_zero, one_mul] using B_structure q i (Finset.mem_Icc.mp hi).1)

private lemma dtth1_odd_general {r n q : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    InOddBasis q (paperI (2 * n - 1) 0 q r) := by
  obtain ⟨p, C, hpc⟩ := partialFraction_odd_pow_div_one_add_sq_pow hn hr
  rw [paperI_zero_eq_decomposition (2 * n - 1) 1 q r (2 * n - 1)
    (fun x ↦ by simpa only [pow_one] using hpc x)]
  exact inOddBasis_add (inOddBasis_ratCast q _) (sum_rat_mul_mem
    (by simpa using inOddBasis_ratCast q 0) inOddBasis_add inOddBasis_rat_mul
    (Finset.Icc 1 r) C _ fun i hi ↦ by
      simpa only [pow_one] using A_structure q i (Finset.mem_Icc.mp hi).1)

/-- Structure theorem for $I(2k - 1, 0, 1, r)$ ($k \ge 1, r > 1$):
$I(2k - 1, 0, 1, r) = l_0 + l_1 \log 2 + l_2 \pi^2$ with $l_0, l_1, l_2 \in \mathbb{Q}$. -/
theorem proposition_MT1_odd {k r : ℕ} (hk : 1 ≤ k) (hr : 1 < r) :
    ∃ l₀ l₁ l₂ : ℚ,
      paperI (2 * k - 1) 0 1 r = (l₀ : ℝ) + (l₁ : ℝ) * Real.log 2 + (l₂ : ℝ) * Real.pi ^ 2 := by
  obtain ⟨m₀, mc, l, h⟩ := dtth1_odd_general (q := 1) (by omega : 1 ≤ r) hk
  exact ⟨mc, m₀, l 1 / 6, by
    rw [h, Finset.Icc_self, Finset.sum_singleton]; norm_num [Harmonic.riemannZeta_two_re]; ring⟩

/-- Structure theorem for $I(2k, 0, 1, r)$ ($k \in \mathbb{N}, r > 1$):
$I(2k, 0, 1, r) = l_0 + l_1 G + l_2 \pi$ with $l_0, l_1, l_2 \in \mathbb{Q}$. -/
theorem proposition_MT1_even (k : ℕ) {r : ℕ} (hr : 1 < r) :
    ∃ l₀ l₁ l₂ : ℚ,
      paperI (2 * k) 0 1 r =
        (l₀ : ℝ) + (l₁ : ℝ) * DirichletBeta.catalanConstant + (l₂ : ℝ) * Real.pi := by
  obtain ⟨l₀, lc, l, c, h⟩ := dtth1_even_general k 1 (by omega : 1 ≤ r)
  exact ⟨lc, l₀, l 1, by rw [h]; simp [Finset.Icc_self]; ring⟩

/-- Structure theorem for $I(2k - 1, 0, 2, r)$ ($k \ge 1, r \ge 2$):
$I(2k - 1, 0, 2, r) = l_1 \mathrm{Re}\,\zeta(3) + l_2 \pi^2 + l_3 \log 2 + l_4$
with $l_1, l_2, l_3, l_4 \in \mathbb{Q}$. -/
theorem proposition_MT2_odd {k r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ∃ l₁ l₂ l₃ l₄ : ℚ,
      paperI (2 * k - 1) 0 2 r =
        (l₁ : ℝ) * (riemannZeta 3).re + (l₂ : ℝ) * Real.pi ^ 2 +
          (l₃ : ℝ) * Real.log 2 + (l₄ : ℝ) := by
  obtain ⟨m₀, mc, l, h⟩ := dtth1_odd_general (q := 2) (by omega : 1 ≤ r) hk
  exact ⟨l 2, l 1 / 6, m₀, mc, by
    rw [h, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num [Harmonic.riemannZeta_two_re]; ring⟩

/-- Structure theorem for $I(2k, 0, 2, r)$ ($k \in \mathbb{N}, r \ge 2$):
$I(2k, 0, 2, r) = l_1 \pi^3 + l_2 G + l_3 \pi + l_4$
with $l_1, l_2, l_3, l_4 \in \mathbb{Q}$. -/
theorem proposition_MT2_even (k : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    ∃ l₁ l₂ l₃ l₄ : ℚ,
      paperI (2 * k) 0 2 r =
        (l₁ : ℝ) * Real.pi ^ 3 + (l₂ : ℝ) * DirichletBeta.catalanConstant +
          (l₃ : ℝ) * Real.pi + (l₄ : ℝ) := by
  obtain ⟨l₀, lc, l, c, h⟩ := dtth1_even_general k 2 (by omega : 1 ≤ r)
  exact ⟨l 2, l₀, l 1, lc, by
    rw [h, show (2 : ℕ) / 2 + 1 = 2 by decide, show (2 + 1) / 2 = 1 by decide,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      show Finset.Icc 2 1 = ∅ by decide, Finset.sum_empty]; norm_num; ring⟩

/-- General odd-$a$ structure theorem ($r, n, q \ge 1$):
$I(2n - 1, 0, q, r) = l_0 \log 2 + \sum_{i=1}^q l_i \mathrm{Re}\,\zeta(i + 1) + l_{\mathrm{const}}$
with rational coefficients. -/
theorem theorem_DTTH1_odd {r n q : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (hq : 1 ≤ q) :
    ∃ (l₀ l_const : ℚ) (l : ℕ → ℚ),
      paperI (2 * n - 1) 0 q r =
        (l₀ : ℝ) * Real.log 2 +
          (∑ i ∈ Finset.Icc 1 q, (l i : ℝ) * (riemannZeta ((i + 1 : ℕ) : ℂ)).re) +
          (l_const : ℝ) := by
  obtain ⟨q', rfl⟩ : ∃ q' : ℕ, q = q' + 1 := ⟨q - 1, by omega⟩; exact dtth1_odd_general hr hn

/-- General even-$a$, odd-$q$ structure theorem ($r, n, k \ge 1$):
$I(2n, 0, 2k - 1, r)$ is a $\mathbb{Q}$-linear combination of $1$, $G$, $\pi^{2i-1}$
($1 \le i \le k$), and $\psi^{(2j-1)}(1/4) - \psi^{(2j-1)}(3/4)$ ($2 \le j \le k$). -/
theorem theorem_DTTH1_even_odd_q {r n k : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ (l₀ l_const : ℚ) (l c : ℕ → ℚ),
      paperI (2 * n) 0 (2 * k - 1) r =
        (l₀ : ℝ) * DirichletBeta.catalanConstant +
          (∑ i ∈ Finset.Icc 1 k, (l i : ℝ) * Real.pi ^ (2 * i - 1)) +
          (∑ j ∈ Finset.Icc 2 k,
            (c j : ℝ) * (Real.polygamma (2 * j - 1) (1 / 4) -
              Real.polygamma (2 * j - 1) (3 / 4))) +
          (l_const : ℝ) := by
  obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨l₀, lc, l, c, h⟩ := dtth1_even_general (n' + 1) (2 * k - 1) hr
  exact ⟨l₀, lc, l, c, by
    rw [h, show (2 * k - 1) / 2 + 1 = k by omega, show (2 * k - 1 + 1) / 2 = k by omega]⟩

/-- General even-$a$, even-$q$ structure theorem ($r, n, k \ge 1$):
$I(2n, 0, 2k, r)$ is a $\mathbb{Q}$-linear combination of $1$, $G$, $\pi^{2i-1}$
($1 \le i \le k + 1$), and $\psi^{(2j-1)}(1/4) - \psi^{(2j-1)}(3/4)$ ($2 \le j \le k$). -/
theorem theorem_DTTH1_even_even_q {r n k : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ (l₀ l_const : ℚ) (l c : ℕ → ℚ),
      paperI (2 * n) 0 (2 * k) r =
        (l₀ : ℝ) * DirichletBeta.catalanConstant +
          (∑ i ∈ Finset.Icc 1 (k + 1), (l i : ℝ) * Real.pi ^ (2 * i - 1)) +
          (∑ j ∈ Finset.Icc 2 k,
            (c j : ℝ) * (Real.polygamma (2 * j - 1) (1 / 4) -
              Real.polygamma (2 * j - 1) (3 / 4))) +
          (l_const : ℝ) := by
  obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨l₀, lc, l, c, h⟩ := dtth1_even_general (n' + 1) (2 * (k' + 1)) hr
  exact ⟨l₀, lc, l, c, by rw [h, show (2 * (k' + 1)) / 2 + 1 = k' + 1 + 1 by omega,
    show (2 * (k' + 1) + 1) / 2 = k' + 1 by omega]⟩

/-! ### Trigonometric Reductions and Structure Theorem `MT4` -/

private def InPiPoly (p : ℕ) (y : ℝ) : Prop :=
  ∃ c : ℕ → ℚ, y = ∑ i ∈ Finset.range (p + 2), (c i : ℝ) * Real.pi ^ i

private lemma inPiPoly_rat_mul_pi_pow {p k : ℕ} (hk : k ≤ p + 1) (a : ℚ) :
    InPiPoly p ((a : ℝ) * Real.pi ^ k) :=
  ⟨fun i ↦ if i = k then a else 0, by
    rw [Finset.sum_eq_single k (fun _ _ hi ↦ by simp [hi])
      (fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim)]; simp⟩

private lemma inPiPoly_ratCast (p : ℕ) (a : ℚ) : InPiPoly p (a : ℝ) := by
  simpa using inPiPoly_rat_mul_pi_pow (p := p) (k := 0) (Nat.zero_le _) a

private lemma inPiPoly_mono {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) {y : ℝ} (hy : InPiPoly p₁ y) :
    InPiPoly p₂ y := by
  obtain ⟨c, rfl⟩ := hy
  refine ⟨fun i ↦ if i < p₁ + 2 then c i else 0, ?_⟩
  rw [← Finset.sum_subset (Finset.range_mono (by omega : p₁ + 2 ≤ p₂ + 2))]
  · exact Finset.sum_congr rfl fun _ hi ↦ by simp [Finset.mem_range.mp hi]
  · intro _ _ hni; exact by simp [show ¬(_ < p₁ + 2) from fun h ↦ hni (Finset.mem_range.mpr h)]

private lemma inPiPoly_add {p : ℕ} {x y : ℝ} (hx : InPiPoly p x) (hy : InPiPoly p y) :
    InPiPoly p (x + y) := by
  obtain ⟨c, rfl⟩ := hx; obtain ⟨d, rfl⟩ := hy
  exact ⟨fun i ↦ c i + d i, by push_cast; simp [add_mul, Finset.sum_add_distrib]⟩

private lemma inPiPoly_rat_mul {p : ℕ} (a : ℚ) {y : ℝ} (hy : InPiPoly p y) :
    InPiPoly p ((a : ℝ) * y) := by
  obtain ⟨c, rfl⟩ := hy; exact ⟨fun i ↦ a * c i, by push_cast; simp [mul_assoc, Finset.mul_sum]⟩

private lemma continuous_pow_mul_arctan_pow_div (m p i : ℕ) :
    Continuous (fun x : ℝ ↦ x ^ m * (Real.arctan x) ^ p / (1 + x ^ 2) ^ i) :=
  ((continuous_pow m).mul (Real.continuous_arctan.pow p)).div
    ((continuous_const.add (continuous_id.pow 2)).pow i) fun x ↦ by positivity

private lemma intervalIntegrable_pow_mul_arctan_pow_div (c : ℝ) (m p i : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ c * (x ^ m * (Real.arctan x) ^ p / (1 + x ^ 2) ^ i))
      volume 0 1 :=
  (continuous_const.mul (continuous_pow_mul_arctan_pow_div m p i)).intervalIntegrable _ _

private lemma mem_Ioo_pi_div_two_of_mem_uIcc {θ : ℝ} (hθ : θ ∈ uIcc (0 : ℝ) (Real.pi / 4)) :
    θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [uIcc_of_le (by positivity)] at hθ
  exact ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩

private lemma integral_arctan_pow_div_one_add_sq_pow_eq (p : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∫ x in (0 : ℝ)..1, (Real.arctan x) ^ p / (1 + x ^ 2) ^ r =
      ∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ p * (Real.cos θ) ^ (2 * r - 2) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s + 1 := ⟨r - 1, by omega⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (fun θ hθ ↦ Real.hasDerivAt_tan_of_mem_Ioo (mem_Ioo_pi_div_two_of_mem_uIcc hθ))
    (fun θ hθ ↦ ContinuousAt.continuousWithinAt (by
      have hcos := (Real.cos_pos_of_mem_Ioo (mem_Ioo_pi_div_two_of_mem_uIcc hθ)).ne'
      fun_prop (disch := exact pow_ne_zero 2 hcos)))
    (by simpa only [pow_zero, one_mul] using continuous_pow_mul_arctan_pow_div 0 p (s + 1))
  rw [Real.tan_zero, Real.tan_pi_div_four] at hsub
  rw [← hsub, show 2 * (s + 1) - 2 = 2 * s by omega]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have hI := mem_Ioo_pi_div_two_of_mem_uIcc hθ
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hI).ne'
  rw [Function.comp_apply, Real.arctan_tan hI.1 hI.2, div_eq_mul_inv, ← inv_pow,
    Real.inv_one_add_tan_sq hcos, pow_succ (Real.cos θ ^ 2) s, ← pow_mul]
  field_simp [hcos]

private lemma cos_pi_div_four_pow_two_mul (k : ℕ) :
    Real.cos (Real.pi / 4) ^ (2 * k) = 1 / (2 : ℝ) ^ k := by
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  rw [pow_mul, Real.cos_pi_div_four, hsq, one_div_pow]

private lemma hasDerivAt_neg_cos_pow_div_two_mul_add_two (s : ℕ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(Real.cos t ^ (2 * s + 2)) / (2 * (s : ℝ) + 2))
      (Real.sin θ * Real.cos θ ^ (2 * s + 1)) θ := by
  have hd := (((Real.hasDerivAt_cos θ).fun_pow (2 * s + 2)).neg).div_const (2 * (s : ℝ) + 2)
  convert hd using 1
  rw [show 2 * s + 2 - 1 = 2 * s + 1 by omega]; push_cast
  field_simp [show 2 * (s : ℝ) + 2 ≠ 0 by positivity]

private lemma trig_ibp_cos_pow_step (p s : ℕ) :
    ((2 * (s : ℝ) + 2) * ∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ p * Real.cos θ ^ (2 * s + 2)) -
      ((2 * (s : ℝ) + 1) * ∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ p * Real.cos θ ^ (2 * s)) =
      (Real.pi / 4) ^ p / (2 : ℝ) ^ (s + 1) - (p : ℝ) *
        ∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ (p - 1) * (Real.sin θ * Real.cos θ ^ (2 * s + 1)) := by
  let v : ℝ → ℝ := fun θ ↦ Real.sin θ * Real.cos θ ^ (2 * s + 1)
  let v' : ℝ → ℝ := fun θ ↦
    (2 * (s : ℝ) + 2) * Real.cos θ ^ (2 * s + 2) - (2 * (s : ℝ) + 1) * Real.cos θ ^ (2 * s)
  have hv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 4), HasDerivAt v (v' θ) θ := fun θ _ ↦ by
    have hprod := (Real.hasDerivAt_sin θ).fun_mul ((Real.hasDerivAt_cos θ).fun_pow (2 * s + 1))
    convert hprod using 1; dsimp [v']
    rw [show 2 * s + 2 = (2 * s + 1) + 1 by omega, pow_succ (Real.cos θ) (2 * s + 1),
      pow_succ (Real.cos θ) (2 * s)]
    push_cast; linear_combination (2 * (s : ℝ) + 1) * Real.cos θ ^ (2 * s) *
      Real.sin_sq_add_cos_sq θ
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun θ _ ↦ hasDerivAt_pow p θ) hv
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [show (fun θ ↦ θ ^ p * v' θ) = fun θ ↦ (2 * (s : ℝ) + 2) * (θ ^ p * Real.cos θ ^ (2 * s + 2)) -
      (2 * (s : ℝ) + 1) * (θ ^ p * Real.cos θ ^ (2 * s)) by ext θ; dsimp [v']; ring,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show (∫ θ in (0 : ℝ)..(Real.pi / 4), ((p : ℝ) * θ ^ (p - 1)) * v θ) =
      (p : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ (p - 1) * (Real.sin θ * Real.cos θ ^ (2 * s + 1))
      by rw [← intervalIntegral.integral_const_mul]
         exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [v]; ring,
    show (Real.pi / 4) ^ p * v (Real.pi / 4) - 0 ^ p * v 0 = (Real.pi / 4) ^ p / (2 : ℝ) ^ (s + 1)
      by dsimp [v]; rw [Real.sin_zero, zero_mul, mul_zero, sub_zero, Real.sin_pi_div_four,
        ← Real.cos_pi_div_four, ← pow_succ', show 2 * s + 1 + 1 = 2 * (s + 1) by omega,
        cos_pi_div_four_pow_two_mul, mul_one_div]] at hibp
  exact hibp

private lemma trig_cos_pow_one_rec (s : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ 1 * Real.cos θ ^ (2 * s + 2) =
      ((2 * (s : ℚ) + 1) / (2 * (s : ℚ) + 2) : ℚ) *
          (∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ 1 * Real.cos θ ^ (2 * s)) +
        (1 / ((2 : ℚ) ^ (s + 1) * 4 * (2 * (s : ℚ) + 2)) : ℚ) * Real.pi ^ 1 +
        (-((1 - 1 / (2 : ℚ) ^ (s + 1)) / (2 * (s : ℚ) + 2) ^ 2) : ℚ) := by
  have hibp := trig_ibp_cos_pow_step 1 s
  simp only [Nat.sub_self, pow_zero, one_mul, pow_one, show
    ∫ θ in (0 : ℝ)..(Real.pi / 4), Real.sin θ * Real.cos θ ^ (2 * s + 1) =
      (1 - 1 / (2 : ℝ) ^ (s + 1)) / (2 * (s : ℝ) + 2) by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ _ ↦ hasDerivAt_neg_cos_pow_div_two_mul_add_two s θ)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      show 2 * s + 2 = 2 * (s + 1) by omega, cos_pi_div_four_pow_two_mul, Real.cos_zero, one_pow]
    ring] at hibp ⊢
  have hs_ne : 2 * (s : ℝ) + 2 ≠ 0 := by positivity
  rw [show ∫ θ in (0 : ℝ)..(Real.pi / 4), θ * Real.cos θ ^ (2 * s + 2) =
      ((2 * (s : ℝ) + 1) * (∫ θ in (0 : ℝ)..(Real.pi / 4), θ * Real.cos θ ^ (2 * s)) +
        ((Real.pi / 4) / (2 : ℝ) ^ (s + 1) -
          ((1 - 1 / (2 : ℝ) ^ (s + 1)) / (2 * (s : ℝ) + 2)))) / (2 * (s : ℝ) + 2) from
    eq_div_of_mul_eq hs_ne (by linear_combination hibp)]
  push_cast; field_simp [hs_ne, show (2 : ℝ) ^ (s + 1) ≠ 0 by positivity]; ring

private lemma trig_cos_pow_add_two_rec (k s : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ (k + 2) * Real.cos θ ^ (2 * s + 2) =
      ((2 * (s : ℚ) + 1) / (2 * (s : ℚ) + 2) : ℚ) *
          (∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ (k + 2) * Real.cos θ ^ (2 * s)) +
        (-(((k : ℚ) + 2) * ((k : ℚ) + 1) / (2 * (s : ℚ) + 2) ^ 2) : ℚ) *
          (∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ k * Real.cos θ ^ (2 * s + 2)) +
        (1 / ((2 : ℚ) ^ (s + 1) * 4 ^ (k + 2) * (2 * (s : ℚ) + 2)) : ℚ) * Real.pi ^ (k + 2) +
        (((k : ℚ) + 2) / ((2 : ℚ) ^ (s + 1) * 4 ^ (k + 1) * (2 * (s : ℚ) + 2) ^ 2) : ℚ) *
          Real.pi ^ (k + 1) := by
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun θ _ ↦ by simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (k + 1) θ)
    (fun θ _ ↦ hasDerivAt_neg_cos_pow_div_two_mul_add_two s θ)
    (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 4))
    (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 4))
  rw [show (Real.pi / 4) ^ (k + 1) * (-(Real.cos (Real.pi / 4) ^ (2 * s + 2)) /
      (2 * (s : ℝ) + 2)) - (0 : ℝ) ^ (k + 1) * (-(Real.cos 0 ^ (2 * s + 2)) /
      (2 * (s : ℝ) + 2)) = -((Real.pi / 4) ^ (k + 1) / ((2 : ℝ) ^ (s + 1) * (2 * (s : ℝ) + 2)))
      by rw [show 2 * s + 2 = 2 * (s + 1) by omega, cos_pi_div_four_pow_two_mul,
           zero_pow (Nat.succ_ne_zero k), zero_mul, sub_zero]
         field_simp [show (2 : ℝ) ^ (s + 1) ≠ 0 by positivity,
           show 2 * (s : ℝ) + 2 ≠ 0 by positivity],
    show (∫ θ in (0 : ℝ)..(Real.pi / 4), (((k : ℝ) + 1) * θ ^ k) *
      (-(Real.cos θ ^ (2 * s + 2)) / (2 * (s : ℝ) + 2))) = -(((k : ℝ) + 1) / (2 * (s : ℝ) + 2)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ k * Real.cos θ ^ (2 * s + 2) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring] at hibp2
  have hibp := trig_ibp_cos_pow_step (k + 2) s
  rw [show k + 2 - 1 = k + 1 by omega, show ∫ θ in (0 : ℝ)..(Real.pi / 4),
      θ ^ (k + 1) * (Real.sin θ * Real.cos θ ^ (2 * s + 1)) =
      -((Real.pi / 4) ^ (k + 1) / ((2 : ℝ) ^ (s + 1) * (2 * (s : ℝ) + 2))) +
        ((k : ℝ) + 1) / (2 * (s : ℝ) + 2) *
          ∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ k * Real.cos θ ^ (2 * s + 2) by linarith] at hibp
  have hs_ne : 2 * (s : ℝ) + 2 ≠ 0 := by positivity
  rw [show ∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ (k + 2) * Real.cos θ ^ (2 * s + 2) =
      ((2 * (s : ℝ) + 1) * (∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ (k + 2) * Real.cos θ ^ (2 * s)) +
        ((Real.pi / 4) ^ (k + 2) / (2 : ℝ) ^ (s + 1) - ((k : ℝ) + 2) *
          (-((Real.pi / 4) ^ (k + 1) / ((2 : ℝ) ^ (s + 1) * (2 * (s : ℝ) + 2))) +
            ((k : ℝ) + 1) / (2 * (s : ℝ) + 2) *
              ∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ k * Real.cos θ ^ (2 * s + 2)))) /
        (2 * (s : ℝ) + 2) from
    eq_div_of_mul_eq hs_ne (by push_cast at hibp; linear_combination hibp),
    div_pow, div_pow, pow_succ (4 : ℝ) (k + 1)]
  push_cast; field_simp [hs_ne, show (2 : ℝ) ^ (s + 1) ≠ 0 by positivity,
    show (4 : ℝ) ^ (k + 1) ≠ 0 by positivity]; ring

private lemma K_trig_structure :
    ∀ p s : ℕ, InPiPoly p (∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ p * (Real.cos θ) ^ (2 * s)) := by
  intro p; induction p using Nat.strong_induction_on with
  | ind p ihp =>
    intro s; rcases p with _ | _ | k
    · obtain ⟨c₀, c₁, hc⟩ := integral_one_div_one_add_sq_pow (Nat.succ_pos s)
      rw [← show ∫ x in (0 : ℝ)..1, (Real.arctan x) ^ 0 / (1 + x ^ 2) ^ (s + 1) =
          ∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ 0 * (Real.cos θ) ^ (2 * s) by
        simpa [show 2 * (s + 1) - 2 = 2 * s by omega] using
          integral_arctan_pow_div_one_add_sq_pow_eq 0 (Nat.succ_pos s),
        show (∫ x in (0 : ℝ)..1, (Real.arctan x) ^ 0 / (1 + x ^ 2) ^ (s + 1)) =
          (c₀ : ℝ) + (c₁ : ℝ) * Real.pi ^ 1 by simpa only [pow_zero, pow_one] using hc]
      exact inPiPoly_add (inPiPoly_ratCast 0 c₀) (inPiPoly_rat_mul_pi_pow le_rfl c₁)
    · induction s with
      | zero =>
        simp only [mul_zero, pow_zero, mul_one, _root_.integral_pow,
          zero_pow (by decide : 0 + 1 + 1 ≠ 0), sub_zero]
        rw [show (Real.pi / 4) ^ (0 + 1 + 1) / (((0 + 1 : ℕ) : ℝ) + 1) =
            ((1 / 32 : ℚ) : ℝ) * Real.pi ^ 2 by push_cast; ring]
        exact inPiPoly_rat_mul_pi_pow le_rfl (1 / 32)
      | succ s ihs =>
        rw [show 2 * (s + 1) = 2 * s + 2 by omega, trig_cos_pow_one_rec s]
        exact inPiPoly_add (inPiPoly_add (inPiPoly_rat_mul _ ihs)
          (inPiPoly_rat_mul_pi_pow (by decide) _)) (inPiPoly_ratCast 1 _)
    · induction s with
      | zero =>
        simp only [mul_zero, pow_zero, mul_one, _root_.integral_pow,
          zero_pow (by omega : k + 2 + 1 ≠ 0), sub_zero]
        rw [show (Real.pi / 4) ^ (k + 2 + 1) / (((k + 2 : ℕ) : ℝ) + 1) =
            (((1 / 4 : ℚ) ^ (k + 3) / ((k : ℚ) + 3) : ℚ) : ℝ) * Real.pi ^ (k + 3) by
          push_cast; rw [div_pow, one_div_pow]
          field_simp [show (4 : ℝ) ^ (k + 3) ≠ 0 by positivity]; ring]
        exact inPiPoly_rat_mul_pi_pow le_rfl _
      | succ s ihs =>
        have hK_prev := ihp k (by omega) (s + 1)
        rw [show 2 * (s + 1) = 2 * s + 2 by omega] at hK_prev ⊢
        rw [trig_cos_pow_add_two_rec k s]
        exact inPiPoly_add (inPiPoly_add (inPiPoly_add (inPiPoly_rat_mul _ ihs)
            (inPiPoly_rat_mul _ (inPiPoly_mono (by omega : k ≤ k + 2) hK_prev)))
            (inPiPoly_rat_mul_pi_pow (by omega) _)) (inPiPoly_rat_mul_pi_pow (by omega) _)

private lemma K_structure (p : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    InPiPoly p (∫ x in (0 : ℝ)..1, (Real.arctan x) ^ p / (1 + x ^ 2) ^ r) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s + 1 := ⟨r - 1, by omega⟩
  rw [integral_arctan_pow_div_one_add_sq_pow_eq p hr, show 2 * (s + 1) - 2 = 2 * s by omega]
  exact K_trig_structure p s

private lemma L_structure (p : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    InPiPoly p (∫ x in (0 : ℝ)..1, x * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r) := by
  cases p with
  | zero =>
    let c : ℚ := (1 - (1 / 2 : ℚ) ^ (r - 1)) / (2 * ((r : ℚ) - 1))
    exact (show (c : ℝ) = ∫ x in (0 : ℝ)..1, x * (Real.arctan x) ^ 0 / (1 + x ^ 2) ^ r by
      simp only [pow_zero, mul_one, integral_mul_div_one_add_sq_pow hr]; dsimp [c]; push_cast; ring)
      ▸ inPiPoly_ratCast 0 c
  | succ k =>
    obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s + 2 := ⟨r - 2, by omega⟩
    let u : ℝ → ℝ := fun x ↦ (Real.arctan x) ^ (k + 1)
    let u' : ℝ → ℝ := fun x ↦ ((k : ℝ) + 1) * (Real.arctan x) ^ k / (1 + x ^ 2)
    let v : ℝ → ℝ := fun x ↦ -1 / (2 * ((s : ℝ) + 1) * (1 + x ^ 2) ^ (s + 1))
    let v' : ℝ → ℝ := fun x ↦ x / (1 + x ^ 2) ^ (s + 2)
    have hu : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x := fun x _ ↦ by
      have hd := (Real.hasDerivAt_arctan x).fun_pow (k + 1); rw [Nat.add_sub_cancel] at hd
      exact (show ((k + 1 : ℕ) : ℝ) * Real.arctan x ^ k * (1 / (1 + x ^ 2)) = u' x by
        dsimp [u']; push_cast; ring) ▸ hd
    have hv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x := fun x _ ↦ by
      rw [show v = fun t : ℝ ↦ -(1 / (2 * ((s : ℝ) + 1))) * (1 / (1 + t ^ 2) ^ (s + 1)) by
        ext t; dsimp [v]; field_simp [show (s : ℝ) + 1 ≠ 0 by positivity,
          show (1 + t ^ 2) ^ (s + 1) ≠ 0 by positivity]]
      exact (show -(1 / (2 * ((s : ℝ) + 1))) * (-2 * ((s + 1 : ℕ) : ℝ) * x /
          (1 + x ^ 2) ^ (s + 1 + 1)) = v' x by
        dsimp [v']; push_cast; field_simp [show (s : ℝ) + 1 ≠ 0 by positivity]) ▸
        ((hasDerivAt_one_div_one_add_sq_pow (s + 1) x).const_mul (-(1 / (2 * ((s : ℝ) + 1)))))
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((intervalIntegrable_pow_mul_arctan_pow_div ((k : ℝ) + 1) 0 k 1).congr fun _ _ ↦ by
        dsimp [u']; simp only [pow_zero, one_mul, pow_one]; ring)
      ((intervalIntegrable_pow_mul_arctan_pow_div 1 1 0 (s + 2)).congr fun _ _ ↦ by
        dsimp [v']; simp only [pow_one, pow_zero, mul_one, one_mul])
    rw [show (∫ x in (0 : ℝ)..1, u x * v' x) =
        ∫ x in (0 : ℝ)..1, x * (Real.arctan x) ^ (k + 1) / (1 + x ^ 2) ^ (s + 2) from
      intervalIntegral.integral_congr fun _ _ ↦ by dsimp [u, v']; ring,
      show (∫ x in (0 : ℝ)..1, u' x * v x) = -(((k : ℝ) + 1) / (2 * ((s : ℝ) + 1))) *
        ∫ x in (0 : ℝ)..1, (Real.arctan x) ^ k / (1 + x ^ 2) ^ (s + 2) by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp [u', v]; rw [pow_succ (1 + x ^ 2) (s + 1)]
        field_simp [show (1 + x ^ 2) ≠ 0 by positivity, show (s : ℝ) + 1 ≠ 0 by positivity],
      show u 1 * v 1 - u 0 * v 0 = (-(1 / ((2 : ℚ) ^ (s + 2) * 4 ^ (k + 1) *
        ((s : ℚ) + 1))) : ℚ) * Real.pi ^ (k + 1) by
        dsimp [u, v]; rw [Real.arctan_one, Real.arctan_zero, zero_pow (Nat.succ_ne_zero k),
          zero_mul, sub_zero, div_pow,
          show (1 + (1 : ℝ) ^ 2) ^ (s + 1) = (2 : ℝ) ^ (s + 1) by norm_num]
        push_cast; rw [show s + 2 = (s + 1) + 1 by omega, pow_succ (2 : ℝ) (s + 1)]
        field_simp [show (2 : ℝ) ^ (s + 1) ≠ 0 by positivity,
          show (4 : ℝ) ^ (k + 1) ≠ 0 by positivity, show (s : ℝ) + 1 ≠ 0 by positivity]] at hibp
    rw [hibp, neg_mul, sub_neg_eq_add, show ((k : ℝ) + 1) / (2 * ((s : ℝ) + 1)) =
      (((k : ℚ) + 1) / (2 * ((s : ℚ) + 1)) : ℚ) by push_cast; rfl]
    exact inPiPoly_add (inPiPoly_rat_mul_pi_pow (Nat.le_succ _) _)
      (inPiPoly_rat_mul _ (inPiPoly_mono (Nat.le_succ k) (K_structure k (by omega))))

/-- Polynomial-in-$\pi$ structure for $\int_0^1 \frac{x^m (\arctan x)^p}{(1 + x^2)^r}\,dx$
under the sharp sub-degree condition $\lfloor m / 2 \rfloor + (m \bmod 2) < r$. -/
theorem theorem_MT4_integral {m p r : ℕ} (hmr : m / 2 + m % 2 < r) :
    ∃ c : ℕ → ℚ,
      (∫ x in (0 : ℝ)..1, x ^ m * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r) =
        ∑ i ∈ Finset.range (p + 2), (c i : ℝ) * Real.pi ^ i := by
  obtain ⟨C, D, hCD⟩ := partialFraction_pow_div_one_add_sq_pow_of_lt hmr
  have hc : ∀ i ∈ Finset.Icc 1 r,
      IntervalIntegrable (fun x : ℝ ↦ (Real.arctan x) ^ p / (1 + x ^ 2) ^ i) volume 0 1 :=
    fun i _ ↦ (intervalIntegrable_pow_mul_arctan_pow_div 1 0 p i).congr fun _ _ ↦ by simp
  have hd : ∀ i ∈ Finset.Icc 2 r,
      IntervalIntegrable (fun x : ℝ ↦ x * (Real.arctan x) ^ p / (1 + x ^ 2) ^ i) volume 0 1 :=
    fun i _ ↦ (intervalIntegrable_pow_mul_arctan_pow_div 1 1 p i).congr fun _ _ ↦ by simp
  rw [show (fun x : ℝ ↦ x ^ m * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r) = fun x : ℝ ↦
      (∑ i ∈ Finset.Icc 1 r, (C i : ℝ) * ((Real.arctan x) ^ p / (1 + x ^ 2) ^ i)) +
        ∑ i ∈ Finset.Icc 2 r, (D i : ℝ) * (x * (Real.arctan x) ^ p / (1 + x ^ 2) ^ i) by
    ext x; rw [← div_mul_eq_mul_div, hCD x, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    intervalIntegral.integral_add (intervalIntegrable_finsetSum_rat_mul (Finset.Icc 1 r) C _ hc)
      (intervalIntegrable_finsetSum_rat_mul (Finset.Icc 2 r) D _ hd),
    integral_finsetSum_rat_mul (Finset.Icc 1 r) C _ hc,
    integral_finsetSum_rat_mul (Finset.Icc 2 r) D _ hd]
  exact inPiPoly_add
    (sum_rat_mul_mem (by simpa using inPiPoly_ratCast p 0) inPiPoly_add inPiPoly_rat_mul
      (Finset.Icc 1 r) C _ fun i hi ↦ K_structure p (Finset.mem_Icc.mp hi).1)
    (sum_rat_mul_mem (by simpa using inPiPoly_ratCast p 0) inPiPoly_add inPiPoly_rat_mul
      (Finset.Icc 2 r) D _ fun i hi ↦ L_structure p (Finset.mem_Icc.mp hi).1)

/-- Polynomial-in-$\pi$ structure of $I(a, p, 0, r)$ under $p \le a$ and the sharp bound
$\lfloor (a - p) / 2 \rfloor + ((a - p) \bmod 2) < r$. -/
theorem theorem_MT4 {a p r : ℕ} (hpa : p ≤ a) (har : (a - p) / 2 + (a - p) % 2 < r) :
    ∃ c : ℕ → ℚ, paperI a p 0 r = ∑ i ∈ Finset.range (p + 2), (c i : ℝ) * Real.pi ^ i := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, a = d + p := ⟨a - p, (Nat.sub_add_cancel hpa).symm⟩
  subst hd; rw [paperI_add_eq_integral]; simp only [pow_zero, mul_one]
  exact theorem_MT4_integral (by simpa [Nat.add_sub_cancel] using har)

end Papers.arxiv_2308_01583
