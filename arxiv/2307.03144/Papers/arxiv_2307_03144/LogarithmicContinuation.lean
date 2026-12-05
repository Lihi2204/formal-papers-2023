module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Klinger-Logan, Ksenia Fedosova,
   "Shifted convolution sums motivated by string theory", arXiv:2307.03144,
   https://arxiv.org/abs/2307.03144, DOI: https://doi.org/10.1016/j.jnt.2024.01.012. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03144.LogarithmicConvolution

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Meromorphic Continuations, Special Values, and Vanishing for Theorem 1.2 (`arXiv:2307.03144`)

This module formalizes the meromorphic continuation, special-value, and vanishing parts of
Theorem 1.2 (`Draft3.tex`, Sections 1.1 and 3.2, `\label{thm:final_exact_result2}`,
`\eqref{eq:target_sum2}`) of Ksenia Fedosova and Kim Klinger-Logan, *"Shifted convolution sums
motivated by string theory"* (`arXiv:2307.03144`):

1. **Meromorphic continuations (`logTermOne`, `logTermTwo`, `logTermThree`, `logFirstThreeTerms`,
   `logInnerSum`, `logInnerSumUnweighted`)**: exact agreement at integer exponents $Q \le -2$ and
   holomorphy in $r_1$ away from $r_1 = -1$ and in $Q$ away from $Q = -1$ and $r_2 + Q = -1$
   (`differentiableAt_logFirstThreeTerms_left`, `differentiableAt_logFirstThreeTerms_right`,
   `differentiableAt_logInnerSum`, `differentiableAt_logInnerSumUnweighted`).
2. **Special-value simplifications (Theorem 1.2, Cases 1–3)**:
   - Case 1: `logFirstThreeTerms_of_pos_of_even` ($Q \in \mathbb{N}_+$, $2 \mid r_2$, $r_2 + Q > 0$)
     together with `logFirstThreeTerms_one_neg_one_two_ne_logTermOne` at $(n, Q, r_2) = (1, 2, -1)$
     witnessing the omitted $2 \mid r_2$ parity condition.
   - Case 2: `logFirstThreeTerms_zero_of_even_pos` ($Q = 0$, $r_1, r_2 \in 2\mathbb{N}_+$) together
     with `logFirstThreeTerms_one_one_one_zero_ne_printed` at $(1, 1, 1, 0)$ (odd $r_2$) and
     `logFirstThreeTerms_two_one_two_zero_ne_printed` at $(2, 1, 2, 0)$ (odd $r_1$, even $r_2$)
     witnessing the omitted evenness of both $r_1$ and $r_2$.
   - Case 3: `logFirstThreeTerms_zero_zero_zero` ($Q = r_1 = r_2 = 0$).
3. **Off-divisor inner-sum vanishing**:
   - Fourth term: `bilateralHurwitz_neg_natCast_eq_zero` for all $Q \in \mathbb{N}_0$.
   - Fifth term: `logInnerSum_eq_zero` and `logInnerSumUnweighted_eq_zero` (bundling holomorphy)
     for $2 \mid r_2$, $r_2 + Q \in \mathbb{N}_0$, and $Q \neq -1$, together with
     `logInnerSum_one_two_one_zero_ne_zero` and `logInnerSumUnweighted_one_two_one_zero_ne_zero` at
     $(n, d, r_2, Q) = (1, 2, 1, 0)$ witnessing the omitted $2 \mid r_2$ parity condition.

## Main declarations

- `Papers.«arxiv-2307.03144».logTermOne`, `Papers.«arxiv-2307.03144».logTermTwo`,
  `Papers.«arxiv-2307.03144».logTermThree`, `Papers.«arxiv-2307.03144».logFirstThreeTerms`,
  `Papers.«arxiv-2307.03144».logInnerSum`, `Papers.«arxiv-2307.03144».logInnerSumUnweighted`
- `Papers.«arxiv-2307.03144».differentiableAt_logFirstThreeTerms_left`,
  `Papers.«arxiv-2307.03144».differentiableAt_logFirstThreeTerms_right`,
  `Papers.«arxiv-2307.03144».differentiableAt_logInnerSum`,
  `Papers.«arxiv-2307.03144».differentiableAt_logInnerSumUnweighted`
- `Papers.«arxiv-2307.03144».logFirstThreeTerms_of_pos_of_even`,
  `Papers.«arxiv-2307.03144».logFirstThreeTerms_zero_of_even_pos`,
  `Papers.«arxiv-2307.03144».logFirstThreeTerms_zero_zero_zero`
- `Papers.«arxiv-2307.03144».bilateralHurwitz_neg_natCast_eq_zero`,
  `Papers.«arxiv-2307.03144».logInnerSum_eq_zero`,
  `Papers.«arxiv-2307.03144».logInnerSumUnweighted_eq_zero`
- `Papers.«arxiv-2307.03144».logFirstThreeTerms_one_neg_one_two_ne_logTermOne`,
  `Papers.«arxiv-2307.03144».logFirstThreeTerms_one_one_one_zero_ne_printed`,
  `Papers.«arxiv-2307.03144».logFirstThreeTerms_two_one_two_zero_ne_printed`,
  `Papers.«arxiv-2307.03144».logInnerSum_one_two_one_zero_ne_zero`,
  `Papers.«arxiv-2307.03144».logInnerSumUnweighted_one_two_one_zero_ne_zero`

## Source correspondence

- `Draft3.tex` (`arXiv:2307.03144`), Section 1.1 & Section 3.2:
  - Theorem 1.2 (`\label{thm:final_exact_result2}`): meromorphic continuation, Cases 1–3
    simplification, and fourth- and fifth-term inner-sum vanishing.
-/

public section

namespace Papers.arxiv_2307_03144

open Complex Real Set Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction.Moebius

private lemma exp_pi_mul_I_mul_intCast_cont (P : ℤ) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * (P : ℂ)) = (-1 : ℂ) ^ P := by
  rw [mul_comm ((Real.pi : ℂ) * Complex.I) (P : ℂ), Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma inv_neg_one_zpow_cont (P : ℤ) : ((-1 : ℂ) ^ P)⁻¹ = (-1 : ℂ) ^ P := by
  rw [← inv_zpow, inv_neg, inv_one]

private lemma neg_one_zpow_sq_cont (P : ℤ) : ((-1 : ℂ) ^ P) ^ 2 = 1 := by
  rw [sq, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show P + P = 2 * P by ring, zpow_mul, zpow_two]
  norm_num

private lemma summable_pnat_cpow_of_re_lt_neg_one_cont {r : ℂ} (hr : r.re < -1) :
    Summable (fun k : ℕ+ ↦ ((k : ℕ) : ℂ) ^ r) :=
  (LSeries.summable_cpow_mul_gcd_cpow (d := 1) one_ne_zero hr 0).congr fun _ ↦ by simp

private lemma riemannZeta_neg_one_val_cont : riemannZeta (-1) = -1 / 12 := by
  have h := riemannZeta_neg_nat_eq_bernoulli' 1
  simp only [Nat.cast_one] at h; rw [h]; norm_num [bernoulli'_two]

private lemma deriv_riemannZeta_zero_ofReal_cont :
    deriv riemannZeta 0 = -(Real.log (2 * Real.pi) : ℂ) / 2 := by
  rw [deriv_riemannZeta_zero, Complex.ofReal_log (by positivity), Complex.ofReal_mul,
    Complex.ofReal_ofNat]

/-! ### 1. Meromorphic Continuation Definitions and Integer Agreement -/

/-- Meromorphic continuation of the first term in Theorem 1.2 Eq. (1.7). -/
noncomputable def logTermOne (n : ℤ) (r₁ r₂ Q : ℂ) : ℂ :=
  -riemannZeta (-r₁) * intSigma r₂ n * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ)

/-- Definitional unfolding of `logTermOne`. -/
theorem logTermOne_def (n : ℤ) (r₁ r₂ Q : ℂ) :
    logTermOne n r₁ r₂ Q =
      -riemannZeta (-r₁) * intSigma r₂ n * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ) := by rfl

/-- Meromorphic continuation of the second term in Theorem 1.2 Eq. (1.7) using the exponential
parity continuation `evenDeltaCont Q = e^{π i Q} + 1`. -/
noncomputable def logTermTwo (n : ℤ) (r₁ r₂ Q : ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * Q) * evenDeltaCont Q * riemannZeta (-Q) *
    ∑ d ∈ n.natAbs.divisors, (d : ℂ) ^ (Q + r₁) * gcdDirichletLogDiff d (r₂ + Q) (-Q)

/-- Definitional unfolding of `logTermTwo`. -/
theorem logTermTwo_def (n : ℤ) (r₁ r₂ Q : ℂ) :
    logTermTwo n r₁ r₂ Q =
      Complex.exp ((Real.pi : ℂ) * Complex.I * Q) * evenDeltaCont Q * riemannZeta (-Q) *
        ∑ d ∈ n.natAbs.divisors, (d : ℂ) ^ (Q + r₁) * gcdDirichletLogDiff d (r₂ + Q) (-Q) := by rfl

/-- Meromorphic continuation of the third term in Theorem 1.2 Eq. (1.7). -/
noncomputable def logTermThree (n : ℤ) (r₁ r₂ Q : ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * Q) * evenDeltaCont Q *
    ∑ d ∈ n.natAbs.divisors, (d : ℂ) ^ (Q + r₁) *
      ((Real.log (d : ℝ) : ℂ) * riemannZeta (-Q) - deriv riemannZeta (-Q)) *
      LSeries.gcdDirichletSeries d (r₂ + Q) (-Q)

/-- Definitional unfolding of `logTermThree`. -/
theorem logTermThree_def (n : ℤ) (r₁ r₂ Q : ℂ) :
    logTermThree n r₁ r₂ Q =
      Complex.exp ((Real.pi : ℂ) * Complex.I * Q) * evenDeltaCont Q *
        ∑ d ∈ n.natAbs.divisors, (d : ℂ) ^ (Q + r₁) *
          ((Real.log (d : ℝ) : ℂ) * riemannZeta (-Q) - deriv riemannZeta (-Q)) *
          LSeries.gcdDirichletSeries d (r₂ + Q) (-Q) := by rfl

/-- Sum of the meromorphic continuations of the first three terms in Theorem 1.2 Eq. (1.7). -/
noncomputable def logFirstThreeTerms (n : ℤ) (r₁ r₂ Q : ℂ) : ℂ :=
  logTermOne n r₁ r₂ Q + logTermTwo n r₁ r₂ Q + logTermThree n r₁ r₂ Q

/-- Definitional unfolding of `logFirstThreeTerms`. -/
theorem logFirstThreeTerms_def (n : ℤ) (r₁ r₂ Q : ℂ) :
    logFirstThreeTerms n r₁ r₂ Q =
      logTermOne n r₁ r₂ Q + logTermTwo n r₁ r₂ Q + logTermThree n r₁ r₂ Q := by rfl

/-- Meromorphic continuation of the inner sum of the fifth term in Theorem 1.2 (including the
required `1 / gcd(c', d)^Q` weight inside the `c'` sum). -/
noncomputable def logInnerSum (n : ℤ) (d : ℕ) (r₂ Q : ℂ) : ℂ :=
  ∑ c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n),
    (HurwitzZeta.complexHurwitzZeta (-r₂ - Q) (((c' : ℕ) : ℂ) / (d : ℂ)) /
      ((Nat.gcd c' d : ℕ) : ℂ) ^ Q) * bilateralHurwitzLog (-Q) (shiftU n c' d)

/-- Definitional unfolding of `logInnerSum`. -/
theorem logInnerSum_def (n : ℤ) (d : ℕ) (r₂ Q : ℂ) :
    logInnerSum n d r₂ Q =
      ∑ c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n),
        (HurwitzZeta.complexHurwitzZeta (-r₂ - Q) (((c' : ℕ) : ℂ) / (d : ℂ)) /
          ((Nat.gcd c' d : ℕ) : ℂ) ^ Q) * bilateralHurwitzLog (-Q) (shiftU n c' d) := by rfl

/-- Unweighted variant of the fifth-term inner sum matching `Draft3.tex` L203 verbatim. -/
noncomputable def logInnerSumUnweighted (n : ℤ) (d : ℕ) (r₂ Q : ℂ) : ℂ :=
  ∑ c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n),
    HurwitzZeta.complexHurwitzZeta (-r₂ - Q) (((c' : ℕ) : ℂ) / (d : ℂ)) *
      bilateralHurwitzLog (-Q) (shiftU n c' d)

/-- Definitional unfolding of `logInnerSumUnweighted`. -/
theorem logInnerSumUnweighted_def (n : ℤ) (d : ℕ) (r₂ Q : ℂ) :
    logInnerSumUnweighted n d r₂ Q =
      ∑ c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n),
        HurwitzZeta.complexHurwitzZeta (-r₂ - Q) (((c' : ℕ) : ℂ) / (d : ℂ)) *
          bilateralHurwitzLog (-Q) (shiftU n c' d) := by rfl

/-- Agreement of `logTermOne` with the first term of Theorem 1.2 at any integer `Q : ℤ`. -/
theorem logTermOne_intCast (n : ℤ) (r₁ r₂ : ℂ) (Q : ℤ) :
    logTermOne n r₁ r₂ (Q : ℂ) =
      -riemannZeta (-r₁) * intSigma r₂ n * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ) := by
  rw [logTermOne_def, cpow_intCast]

/-- Agreement of `logTermTwo` with the second term of Theorem 1.2 at any integer `Q : ℤ`. -/
theorem logTermTwo_intCast (n : ℤ) (r₁ r₂ : ℂ) (Q : ℤ) :
    logTermTwo n r₁ r₂ (Q : ℂ) =
      2 * (-1 : ℂ) ^ Q * evenDelta Q * riemannZeta (-(Q : ℂ)) *
        ∑ d ∈ n.natAbs.divisors,
          (d : ℂ) ^ ((Q : ℂ) + r₁) * gcdDirichletLogDiff d (r₂ + (Q : ℂ)) (-(Q : ℂ)) := by
  rw [logTermTwo_def, exp_pi_mul_I_mul_intCast_cont, evenDeltaCont_intCast]; ring

/-- Agreement of `logTermThree` with the third term of Theorem 1.2 at any integer `Q : ℤ`. -/
theorem logTermThree_intCast (n : ℤ) (r₁ r₂ : ℂ) (Q : ℤ) :
    logTermThree n r₁ r₂ (Q : ℂ) =
      2 * (-1 : ℂ) ^ Q * evenDelta Q *
        ∑ d ∈ n.natAbs.divisors, (d : ℂ) ^ ((Q : ℂ) + r₁) *
          ((Real.log (d : ℝ) : ℂ) * riemannZeta (-(Q : ℂ)) - deriv riemannZeta (-(Q : ℂ))) *
          LSeries.gcdDirichletSeries d (r₂ + (Q : ℂ)) (-(Q : ℂ)) := by
  rw [logTermThree_def, exp_pi_mul_I_mul_intCast_cont, evenDeltaCont_intCast]; ring

/-- Agreement of `logInnerSum` with the fifth-term inner sum at integer `Q ≤ -2` (`d ≠ 0`,
`¬ (d : ℤ) ∣ n`). -/
theorem logInnerSum_intCast {n : ℤ} {d : ℕ} (hd : d ≠ 0) (hndvd : ¬ (d : ℤ) ∣ n) (r₂ : ℂ)
    {Q : ℤ} (hQ : Q ≤ -2) :
    logInnerSum n d r₂ (Q : ℂ) =
      ∑ c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n),
        (HurwitzZeta.complexHurwitzZeta (-r₂ - (Q : ℂ)) (((c' : ℕ) : ℂ) / (d : ℂ)) /
          ((Nat.gcd c' d : ℕ) : ℂ) ^ Q) *
          ∑' m : ℤ, (((m : ℝ) + shiftU n c' d : ℝ) : ℂ) ^ Q *
            (Real.log |(m : ℝ) + shiftU n c' d| : ℂ) := by
  rw [logInnerSum_def]
  refine Finset.sum_congr rfl fun c' hc' ↦ ?_
  have hu : ∀ m : ℤ, (m : ℝ) + shiftU n c' d ≠ 0 := fun m hm ↦
    shiftU_ne_int_of_not_dvd hd (Finset.mem_filter.mp hc').2 hndvd (-m) (by push_cast; linarith)
  have hbil := tsum_int_add_zpow_neg_mul_log_eq_bilateralHurwitzLog (s := -Q) (by omega) hu
  rw [neg_neg, Int.cast_neg] at hbil; rw [cpow_intCast, hbil]

/-! ### 2. Holomorphy of `logFirstThreeTerms` in `r₁` and `Q` -/

private lemma gcdDirichletSeries_eq_zeta_mul_sum {d : ℕ} (hd : d ≠ 0) (t₁ t₂ : ℂ) :
    LSeries.gcdDirichletSeries d t₁ t₂ = riemannZeta (-t₁) *
      ∑ l ∈ d.divisors, (∑ e ∈ l.divisors, (μ (l / e) : ℂ) * (e : ℂ) ^ t₂) * (l : ℂ) ^ t₁ := by
  rw [LSeries.gcdDirichletSeries_def, LSeries.gcdEulerProduct_eq_sum_divisors hd (-t₁ - t₂) t₂]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [show -(-t₁ - t₂ + t₂) = t₁ by ring]

private lemma differentiableAt_weighted_div_sum (d : ℕ) (c : ℕ → ℕ → ℂ) (a : ℕ → ℂ) (r₂ Q : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∑ l ∈ d.divisors,
      (∑ e ∈ l.divisors, c l e * (e : ℂ) ^ (-w)) * (a l * (l : ℂ) ^ (r₂ + w))) Q :=
  DifferentiableAt.fun_sum fun _l hl ↦
    (DifferentiableAt.fun_sum fun _e he ↦
      (differentiableAt_id.fun_neg.const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors he).ne'))).const_mul _).fun_mul
      (((differentiableAt_id.const_add r₂).const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hl).ne'))).const_mul _)

private lemma deriv_gcdDirichletSeries_left_formula {d : ℕ} (hd : d ≠ 0) {t₁ : ℂ}
    (ht₁ : t₁ ≠ -1) (t₂ : ℂ) :
    deriv (fun z ↦ LSeries.gcdDirichletSeries d z t₂) t₁ =
      (-deriv riemannZeta (-t₁)) *
        (∑ l ∈ d.divisors, (∑ e ∈ l.divisors, (μ (l / e) : ℂ) * (e : ℂ) ^ t₂) * (l : ℂ) ^ t₁) +
      riemannZeta (-t₁) *
        (∑ l ∈ d.divisors, (∑ e ∈ l.divisors, (μ (l / e) : ℂ) * (e : ℂ) ^ t₂) *
          ((Real.log l : ℂ) * (l : ℂ) ^ t₁)) := by
  simp_rw [gcdDirichletSeries_eq_zeta_mul_sum hd]
  have hζ : HasDerivAt (fun z ↦ riemannZeta (-z)) (-deriv riemannZeta (-t₁)) t₁ :=
    ((differentiableAt_riemannZeta (fun h ↦ ht₁ (by linear_combination -h))).hasDerivAt.comp t₁
      (hasDerivAt_neg t₁)).congr_deriv (by ring)
  have hP : HasDerivAt (fun z ↦ ∑ l ∈ d.divisors,
        (∑ e ∈ l.divisors, (μ (l / e) : ℂ) * (e : ℂ) ^ t₂) * (l : ℂ) ^ z)
      (∑ l ∈ d.divisors, (∑ e ∈ l.divisors, (μ (l / e) : ℂ) * (e : ℂ) ^ t₂) *
        ((Real.log l : ℂ) * (l : ℂ) ^ t₁)) t₁ :=
    HasDerivAt.fun_sum fun l hl ↦
      (((hasDerivAt_id t₁).const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hl).ne'))).congr_deriv
        (by dsimp only [id]; rw [Complex.natCast_log]; ring)).const_mul _
  exact (hζ.fun_mul hP).deriv

private lemma deriv_gcdDirichletSeries_right_formula {d : ℕ} (hd : d ≠ 0) (t₁ t₂ : ℂ) :
    deriv (fun z ↦ LSeries.gcdDirichletSeries d t₁ z) t₂ =
      riemannZeta (-t₁) *
        ∑ l ∈ d.divisors,
          (∑ e ∈ l.divisors, ((μ (l / e) : ℂ) * (Real.log e : ℂ)) * (e : ℂ) ^ t₂) *
            (l : ℂ) ^ t₁ := by
  simp_rw [gcdDirichletSeries_eq_zeta_mul_sum hd]
  have hP : HasDerivAt (fun z ↦ ∑ l ∈ d.divisors,
        (∑ e ∈ l.divisors, (μ (l / e) : ℂ) * (e : ℂ) ^ z) * (l : ℂ) ^ t₁)
      (∑ l ∈ d.divisors,
        (∑ e ∈ l.divisors, ((μ (l / e) : ℂ) * (Real.log e : ℂ)) * (e : ℂ) ^ t₂) *
          (l : ℂ) ^ t₁) t₂ :=
    HasDerivAt.fun_sum fun l _ ↦ (HasDerivAt.fun_sum fun e he ↦
      (((hasDerivAt_id t₂).const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors he).ne'))).const_mul
        (μ (l / e) : ℂ)).congr_deriv (by dsimp only [id]; rw [Complex.natCast_log]; ring)).mul_const
      _
  exact (hP.const_mul _).deriv

/-- Holomorphy of `w ↦ logFirstThreeTerms n w r₂ Q` in `r₁` away from `r₁ = -1`. -/
theorem differentiableAt_logFirstThreeTerms_left (n : ℤ) {r₁ : ℂ} (hr₁ : r₁ ≠ -1) (r₂ Q : ℂ) :
    DifferentiableAt ℂ (fun w ↦ logFirstThreeTerms n w r₂ Q) r₁ := by
  simp_rw [logFirstThreeTerms_def, logTermOne_def, logTermTwo_def, logTermThree_def]
  have hζ₁ : DifferentiableAt ℂ (fun w : ℂ ↦ riemannZeta (-w)) r₁ :=
    (differentiableAt_riemannZeta (fun h ↦ hr₁ (by linear_combination -h))).comp r₁
      differentiableAt_id.neg
  refine (((hζ₁.fun_neg.mul_const (intSigma r₂ n)).mul_const ((n : ℂ) ^ Q)).mul_const
    (Real.log |(n : ℝ)| : ℂ)).fun_add ?_ |>.fun_add ?_
  · exact (DifferentiableAt.fun_sum fun d hd ↦
      ((differentiableAt_id.const_add Q).const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'))).mul_const
        (gcdDirichletLogDiff d (r₂ + Q) (-Q))).const_mul _
  · exact (DifferentiableAt.fun_sum fun d hd ↦
      (((differentiableAt_id.const_add Q).const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'))).mul_const
        ((Real.log (d : ℝ) : ℂ) * riemannZeta (-Q) - deriv riemannZeta (-Q))).mul_const
        (LSeries.gcdDirichletSeries d (r₂ + Q) (-Q))).const_mul _

/-- Holomorphy of `w ↦ logFirstThreeTerms n r₁ r₂ w` in `Q` whenever `n ≠ 0`, `Q ≠ -1`, and
`r₂ + Q ≠ -1`. -/
theorem differentiableAt_logFirstThreeTerms_right {n : ℤ} (hn : n ≠ 0) (r₁ r₂ : ℂ) {Q : ℂ}
    (hQ : Q ≠ -1) (hr₂Q : r₂ + Q ≠ -1) :
    DifferentiableAt ℂ (fun w ↦ logFirstThreeTerms n r₁ r₂ w) Q := by
  simp_rw [logFirstThreeTerms_def, logTermOne_def, logTermTwo_def, logTermThree_def]
  have hnegQ : -Q ≠ 1 := fun h ↦ hQ (by linear_combination -h)
  have hnegr₂Q : -(r₂ + Q) ≠ 1 := fun h ↦ hr₂Q (by linear_combination -h)
  have hexp : DifferentiableAt ℂ (fun w ↦ Complex.exp ((Real.pi : ℂ) * Complex.I * w)) Q :=
    (differentiableAt_id.const_mul ((Real.pi : ℂ) * Complex.I)).cexp
  have heven := differentiable_evenDeltaCont Q
  have hζQ : DifferentiableAt ℂ (fun w ↦ riemannZeta (-w)) Q :=
    (differentiableAt_riemannZeta hnegQ).comp Q differentiableAt_id.fun_neg
  have hζ'Q : DifferentiableAt ℂ (fun w ↦ deriv riemannZeta (-w)) Q :=
    ((analyticOn_riemannZeta.deriv (-Q) hnegQ).differentiableAt).comp Q differentiableAt_id.fun_neg
  have hζr₂Q : DifferentiableAt ℂ (fun w ↦ riemannZeta (-(r₂ + w))) Q :=
    (differentiableAt_riemannZeta hnegr₂Q).comp Q (differentiableAt_id.const_add r₂).fun_neg
  have hζ'r₂Q : DifferentiableAt ℂ (fun w ↦ deriv riemannZeta (-(r₂ + w))) Q :=
    ((analyticOn_riemannZeta.deriv (-(r₂ + Q)) hnegr₂Q).differentiableAt).comp Q
      (differentiableAt_id.const_add r₂).fun_neg
  refine ((((differentiableAt_id.const_cpow (Or.inl (Int.cast_ne_zero.mpr hn))).const_mul _
    ).mul_const _).fun_add
    (((hexp.fun_mul heven).fun_mul hζQ).fun_mul (DifferentiableAt.fun_sum fun d hd ↦ ?_))).fun_add
    ((hexp.fun_mul heven).fun_mul (DifferentiableAt.fun_sum fun d hd ↦ ?_))
  · have hd_ne : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have hopen : IsOpen {w : ℂ | r₂ + w ≠ -1} :=
      isOpen_ne.preimage (continuous_const.add continuous_id')
    have hP0 := differentiableAt_weighted_div_sum d (fun l e ↦ (μ (l / e) : ℂ)) (fun _ ↦ 1) r₂ Q
    have hP1 := differentiableAt_weighted_div_sum d (fun l e ↦ (μ (l / e) : ℂ))
      (fun l ↦ (Real.log l : ℂ)) r₂ Q
    have hP2 := differentiableAt_weighted_div_sum d
      (fun l e ↦ (μ (l / e) : ℂ) * (Real.log e : ℂ)) (fun _ ↦ 1) r₂ Q
    have hcurve : DifferentiableAt ℂ (fun w ↦ gcdDirichletLogDiff d (r₂ + w) (-w)) Q := by
      refine (((hζ'r₂Q.fun_neg.fun_mul hP0).fun_add (hζr₂Q.fun_mul hP1)).fun_sub
        (hζr₂Q.fun_mul hP2)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hr₂Q] with w hw
      simp only [gcdDirichletLogDiff_def, deriv_gcdDirichletSeries_left_formula hd_ne hw (-w),
        deriv_gcdDirichletSeries_right_formula hd_ne (r₂ + w) (-w), one_mul]
    exact ((differentiableAt_id.add_const r₁).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr hd_ne))).fun_mul hcurve
  · have hd_ne : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have hgcdS : DifferentiableAt ℂ (fun w ↦ LSeries.gcdDirichletSeries d (r₂ + w) (-w)) Q := by
      rw [show (fun w ↦ LSeries.gcdDirichletSeries d (r₂ + w) (-w)) = fun w ↦
        riemannZeta (-(r₂ + w)) * ∑ l ∈ d.divisors,
          (∑ e ∈ l.divisors, (μ (l / e) : ℂ) * (e : ℂ) ^ (-w)) * (1 * (l : ℂ) ^ (r₂ + w)) from
        funext fun w ↦ by rw [gcdDirichletSeries_eq_zeta_mul_sum hd_ne]; simp]
      exact hζr₂Q.fun_mul
        (differentiableAt_weighted_div_sum d (fun l e ↦ (μ (l / e) : ℂ)) (fun _ ↦ 1) r₂ Q)
    exact (((differentiableAt_id.add_const r₁).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr hd_ne))).fun_mul ((hζQ.const_mul _).fun_sub hζ'Q)).fun_mul hgcdS

/-- Holomorphy of `w ↦ logInnerSum n d r₂ w` in `Q` whenever `d ≠ 0`, `¬ (d : ℤ) ∣ n`, `Q ≠ -1`,
and `r₂ + Q ≠ -1`. -/
theorem differentiableAt_logInnerSum {n : ℤ} {d : ℕ} (hd : d ≠ 0) (hndvd : ¬ (d : ℤ) ∣ n)
    (r₂ : ℂ) {Q : ℂ} (hQ : Q ≠ -1) (hr₂Q : r₂ + Q ≠ -1) :
    DifferentiableAt ℂ (fun w ↦ logInnerSum n d r₂ w) Q := by
  simp_rw [logInnerSum_def]
  have hnegQ : -Q ≠ 1 := fun h ↦ hQ (by linear_combination -h)
  have hnegr₂Q : -r₂ - Q ≠ 1 := fun h ↦ hr₂Q (by linear_combination -h)
  refine DifferentiableAt.fun_sum fun c' hc' ↦ ?_
  obtain ⟨hc'Icc, hgcd⟩ := Finset.mem_filter.mp hc'
  have hc'_pos : 0 < c' := (Finset.mem_Icc.mp hc'Icc).1
  have hre_pos : 0 < (((c' : ℕ) : ℂ) / (d : ℂ)).re := by
    have hcast : (((c' : ℕ) : ℂ) / (d : ℂ)) = (((c' : ℝ) / (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
    exact div_pos (Nat.cast_pos.mpr hc'_pos) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))
  have hhurw : DifferentiableAt ℂ (fun w ↦
      HurwitzZeta.complexHurwitzZeta (-r₂ - w) (((c' : ℕ) : ℂ) / (d : ℂ))) Q :=
    (HurwitzZeta.differentiableAt_complexHurwitzZeta_of_re_pos hre_pos hnegr₂Q).comp Q
      ((differentiableAt_const (-r₂)).sub differentiableAt_id)
  have hgcd_ne : ((Nat.gcd c' d : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_right c' (Nat.pos_of_ne_zero hd)).ne'
  have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ ((Nat.gcd c' d : ℕ) : ℂ) ^ w) Q :=
    differentiableAt_id.const_cpow (Or.inl hgcd_ne)
  have hpow_ne : ((Nat.gcd c' d : ℕ) : ℂ) ^ Q ≠ 0 := by
    rw [cpow_def_of_ne_zero hgcd_ne]; exact Complex.exp_ne_zero _
  have hu : ∀ m : ℤ, (m : ℝ) + shiftU n c' d ≠ 0 := fun m hm ↦
    shiftU_ne_int_of_not_dvd hd hgcd hndvd (-m) (by push_cast; linarith)
  have hlog : DifferentiableAt ℂ (fun w ↦ bilateralHurwitzLog (-w) (shiftU n c' d)) Q :=
    (differentiableAt_bilateralHurwitzLog hu hnegQ).comp Q differentiableAt_id.neg
  exact (hhurw.div hpow hpow_ne).mul hlog

/-- Holomorphy of `w ↦ logInnerSumUnweighted n d r₂ w` in `Q` whenever `d ≠ 0`, `¬ (d : ℤ) ∣ n`,
`Q ≠ -1`, and `r₂ + Q ≠ -1`. -/
theorem differentiableAt_logInnerSumUnweighted {n : ℤ} {d : ℕ} (hd : d ≠ 0)
    (hndvd : ¬ (d : ℤ) ∣ n) (r₂ : ℂ) {Q : ℂ} (hQ : Q ≠ -1) (hr₂Q : r₂ + Q ≠ -1) :
    DifferentiableAt ℂ (fun w ↦ logInnerSumUnweighted n d r₂ w) Q := by
  simp_rw [logInnerSumUnweighted_def]
  have hnegQ : -Q ≠ 1 := fun h ↦ hQ (by linear_combination -h)
  have hnegr₂Q : -r₂ - Q ≠ 1 := fun h ↦ hr₂Q (by linear_combination -h)
  refine DifferentiableAt.fun_sum fun c' hc' ↦ ?_
  obtain ⟨hc'Icc, hgcd⟩ := Finset.mem_filter.mp hc'
  have hc'_pos : 0 < c' := (Finset.mem_Icc.mp hc'Icc).1
  have hre_pos : 0 < (((c' : ℕ) : ℂ) / (d : ℂ)).re := by
    have hcast : (((c' : ℕ) : ℂ) / (d : ℂ)) = (((c' : ℝ) / (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
    exact div_pos (Nat.cast_pos.mpr hc'_pos) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))
  have hhurw : DifferentiableAt ℂ (fun w ↦
      HurwitzZeta.complexHurwitzZeta (-r₂ - w) (((c' : ℕ) : ℂ) / (d : ℂ))) Q :=
    (HurwitzZeta.differentiableAt_complexHurwitzZeta_of_re_pos hre_pos hnegr₂Q).comp Q
      ((differentiableAt_const (-r₂)).sub differentiableAt_id)
  have hu : ∀ m : ℤ, (m : ℝ) + shiftU n c' d ≠ 0 := fun m hm ↦
    shiftU_ne_int_of_not_dvd hd hgcd hndvd (-m) (by push_cast; linarith)
  have hlog : DifferentiableAt ℂ (fun w ↦ bilateralHurwitzLog (-w) (shiftU n c' d)) Q :=
    (differentiableAt_bilateralHurwitzLog hu hnegQ).comp Q differentiableAt_id.neg
  exact hhurw.mul hlog

/-! ### 3. Special-Value Simplifications and Counterexamples -/

/-- At any odd integer `Q ≠ -1` with `n ≠ 0` and `r₂ + Q ≠ -1`, `logFirstThreeTerms` is holomorphic
at `Q` and reduces to `logTermOne`. -/
theorem logFirstThreeTerms_of_odd_int {n : ℤ} (hn : n ≠ 0) (r₁ r₂ : ℂ) {Q : ℤ}
    (hQ_odd : ¬ (2 : ℤ) ∣ Q) (hQ : Q ≠ -1) (hr₂Q : r₂ + (Q : ℂ) ≠ -1) :
    DifferentiableAt ℂ (fun w ↦ logFirstThreeTerms n r₁ r₂ w) (Q : ℂ) ∧
      logFirstThreeTerms n r₁ r₂ (Q : ℂ) = logTermOne n r₁ r₂ (Q : ℂ) := by
  refine ⟨differentiableAt_logFirstThreeTerms_right hn r₁ r₂ (by exact_mod_cast hQ) hr₂Q, ?_⟩
  rw [logFirstThreeTerms_def, logTermTwo_def, logTermThree_def, evenDeltaCont_intCast,
    evenDelta_of_not_dvd hQ_odd]; ring

/-- **Theorem 1.2, Case 1** (with `(2 : ℤ) ∣ r₂`): for `n : ℤ`, `r₁ : ℂ`, `Q : ℕ`
(`0 < Q`), and `r₂ : ℤ` with `(2 : ℤ) ∣ r₂` and `0 < r₂ + (Q : ℤ)`, `logFirstThreeTerms` reduces
to the first term. -/
theorem logFirstThreeTerms_of_pos_of_even (n : ℤ) (r₁ : ℂ) {Q : ℕ} (hQ : 0 < Q)
    {r₂ : ℤ} (hr₂_even : (2 : ℤ) ∣ r₂) (hpos : 0 < r₂ + (Q : ℤ)) :
    logFirstThreeTerms n r₁ (r₂ : ℂ) (Q : ℂ) =
      -riemannZeta (-r₁) * intSigma (r₂ : ℂ) n * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ) := by
  by_cases hQ_even : (2 : ℤ) ∣ (Q : ℤ)
  · obtain ⟨m, hm⟩ := hQ_even
    lift m to ℕ using (by omega : 0 ≤ m) with m
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hζQ : riemannZeta (-(Q : ℂ)) = 0 := by
      rw [show Q = 2 * (m' + 1) by omega,
        show -((2 * (m' + 1) : ℕ) : ℂ) = -2 * ((m' : ℂ) + 1) by push_cast; ring]
      exact riemannZeta_neg_two_mul_nat_add_one m'
    obtain ⟨k, hk⟩ := hr₂_even
    obtain ⟨p, hp⟩ : (2 : ℤ) ∣ (r₂ + (Q : ℤ)) := ⟨k + (m' + 1 : ℤ), by omega⟩
    lift p to ℕ using (by omega : 0 ≤ p) with p
    have hgcd0 : ∀ d : ℕ, LSeries.gcdDirichletSeries d ((r₂ : ℂ) + (Q : ℂ)) (-(Q : ℂ)) = 0 :=
      fun d ↦ by
        rw [show (r₂ : ℂ) + (Q : ℂ) = 2 * (p : ℂ) by exact_mod_cast hp]
        exact LSeries.gcdDirichletSeries_two_mul_nat (by omega) d (-(Q : ℂ))
    rw [logFirstThreeTerms_def, logTermOne_def, logTermTwo_def, logTermThree_def, hζQ, cpow_natCast]
    simp only [mul_zero, zero_mul, Finset.sum_const_zero, hgcd0, add_zero]
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [logFirstThreeTerms_def, logTermOne_def, logTermTwo_def, logTermThree_def,
        zero_cpow (Nat.cast_ne_zero.mpr hQ.ne')]
    · have hr₂Q : (r₂ : ℂ) + (((Q : ℤ) : ℂ)) ≠ -1 := by
        exact_mod_cast (by omega : r₂ + (Q : ℤ) ≠ -1)
      have h := (logFirstThreeTerms_of_odd_int hn r₁ (r₂ : ℂ) (Q := (Q : ℤ)) hQ_even (by omega)
        hr₂Q).2
      rw [Int.cast_natCast, logTermOne_def, cpow_natCast] at h; exact h

/-- Exact evaluation `deriv riemannZeta (-2) = -riemannZeta 3 / (4 * π ^ 2)` via the functional
equation `riemannZeta_one_sub`. -/
theorem deriv_riemannZeta_neg_two :
    deriv riemannZeta (-2) = -riemannZeta 3 / (4 * (Real.pi : ℂ) ^ 2) := by
  let F : ℂ → ℂ := fun w ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w * riemannZeta w
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hF_diff : DifferentiableAt ℂ F 3 :=
    (((differentiableAt_id.fun_neg.const_cpow (Or.inl (mul_ne_zero (by norm_num) hpi0))).const_mul
      2).fun_mul (Complex.differentiableAt_Gamma 3 fun m hm ↦ by
        have hre := congrArg Complex.re hm; simp at hre; linarith)).fun_mul
      (differentiableAt_riemannZeta (by norm_num))
  have hcos : HasDerivAt (fun w : ℂ ↦ Complex.cos ((Real.pi : ℂ) * w / 2))
      ((Real.pi : ℂ) / 2) 3 := by
    have hlin : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * w / 2) ((Real.pi : ℂ) / 2) 3 :=
      (((hasDerivAt_id (3 : ℂ)).const_mul (Real.pi : ℂ)).div_const 2).congr_deriv (by ring)
    have hsin : Complex.sin ((Real.pi : ℂ) * 3 / 2) = -1 := by
      rw [show (Real.pi : ℂ) * 3 / 2 = (Real.pi : ℂ) / 2 + (Real.pi : ℂ) by ring,
        Complex.sin_add_pi, Complex.sin_pi_div_two]
    exact hlin.ccos.congr_deriv (by rw [hsin]; ring)
  have hcos3 : Complex.cos ((Real.pi : ℂ) * 3 / 2) = 0 := by
    rw [show (Real.pi : ℂ) * 3 / 2 = (Real.pi : ℂ) / 2 + (Real.pi : ℂ) by ring,
      Complex.cos_add_pi, Complex.cos_pi_div_two, neg_zero]
  have hrhs_deriv : HasDerivAt (fun w ↦ F w * Complex.cos ((Real.pi : ℂ) * w / 2))
      (F 3 * ((Real.pi : ℂ) / 2)) 3 :=
    (hF_diff.hasDerivAt.fun_mul hcos).congr_deriv (by rw [hcos3]; ring)
  have hlhs_deriv : HasDerivAt (fun w : ℂ ↦ riemannZeta (1 - w)) (-deriv riemannZeta (-2)) 3 := by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) 3 :=
      ((hasDerivAt_const (3 : ℂ) (1 : ℂ)).fun_sub (hasDerivAt_id (3 : ℂ))).congr_deriv (by ring)
    have hz := (differentiableAt_riemannZeta (s := 1 - 3) (by norm_num)).hasDerivAt.comp 3 hsub
    rw [show (1 : ℂ) - 3 = -2 by norm_num] at hz; exact hz.congr_deriv (by ring)
  have hev : (fun w : ℂ ↦ riemannZeta (1 - w)) =ᶠ[𝓝 (3 : ℂ)]
      fun w ↦ F w * Complex.cos ((Real.pi : ℂ) * w / 2) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with w hw
    have hw_nat : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m hm ↦ by
      have hre : w.re = -(m : ℝ) := by rw [hm]; simp
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hw1 : w ≠ 1 := fun h ↦ by
      have hre : w.re = 1 := by rw [h]; simp
      linarith
    dsimp only [F]; rw [riemannZeta_one_sub hw_nat hw1]; ring
  have heq := (hlhs_deriv.congr_of_eventuallyEq hev.symm).unique hrhs_deriv
  have hG3 : Complex.Gamma (3 : ℂ) = 2 := by
    rw [show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]; norm_num
  have hpow3 : (2 * (Real.pi : ℂ)) ^ (-(3 : ℂ)) = (8 * (Real.pi : ℂ) ^ 3)⁻¹ := by
    rw [show -(3 : ℂ) = ((-3 : ℤ) : ℂ) by norm_num, cpow_intCast, zpow_neg]; norm_num; ring
  dsimp only [F] at heq; rw [hG3, hpow3] at heq
  have hval : -deriv riemannZeta (-2) = riemannZeta 3 / (4 * (Real.pi : ℂ) ^ 2) := by
    rw [heq]; field_simp [hpi0]; ring
  linear_combination -hval

/-- Nonvanishing of `deriv riemannZeta (-2)`. -/
theorem deriv_riemannZeta_neg_two_ne_zero : deriv riemannZeta (-2) ≠ 0 := by
  rw [deriv_riemannZeta_neg_two]
  have hζ3 : riemannZeta 3 ≠ 0 := fun h ↦ by
    have hpos : 0 < (riemannZeta ((3 : ℝ) : ℂ)).re := riemannZeta_re_pos_of_one_lt (by norm_num)
    rw [show ((3 : ℝ) : ℂ) = 3 by norm_num, h, zero_re] at hpos; exact lt_irrefl 0 hpos
  exact div_ne_zero (neg_ne_zero.mpr hζ3)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))

/-- Exact evaluation of `logFirstThreeTerms` at `(n, Q, r₂) = (1, 2, -1)` (with `Q = 2 > 0`,
`r₂ + Q = 1 > 0`, and odd `r₂ = -1`):
`logFirstThreeTerms 1 r₁ (-1) 2 = deriv riemannZeta (-2) / 6`. -/
theorem logFirstThreeTerms_one_neg_one_two (r₁ : ℂ) :
    logFirstThreeTerms 1 r₁ (-1) 2 = deriv riemannZeta (-2) / 6 := by
  rw [logFirstThreeTerms_def, logTermOne_def, logTermTwo_def, logTermThree_def,
    show riemannZeta (-2 : ℂ) = 0 by simpa using riemannZeta_neg_two_mul_nat_add_one 0,
    show evenDeltaCont (2 : ℂ) = 2 by
      have h := evenDeltaCont_intCast 2; rw [evenDelta_of_dvd (by decide)] at h; simpa using h,
    show Complex.exp ((Real.pi : ℂ) * Complex.I * 2) = 1 by
      have h := exp_pi_mul_I_mul_intCast_cont 2; norm_num at h; exact h,
    show (1 : ℤ).natAbs.divisors = {1} by decide, Finset.sum_singleton, Finset.sum_singleton,
    show (-1 : ℂ) + 2 = 1 by norm_num, LSeries.gcdDirichletSeries_one_left,
    riemannZeta_neg_one_val_cont]
  simp only [Int.cast_one, abs_one, Real.log_one, Complex.ofReal_zero, mul_zero, zero_mul,
    Nat.cast_one, one_cpow, zero_sub, zero_add, one_mul]; ring

/-- Nonvanishing discrepancy showing necessity of `2 ∣ r₂` in Theorem 1.2, Case 1: at
`(n, Q, r₂) = (1, 2, -1)` (with `Q = 2 ∈ ℕ` and `r₂ + Q = 1 ∈ ℕ`),
`logFirstThreeTerms 1 r₁ (-1) 2 ≠ logTermOne 1 r₁ (-1) 2`. -/
theorem logFirstThreeTerms_one_neg_one_two_ne_logTermOne (r₁ : ℂ) :
    logFirstThreeTerms 1 r₁ (-1) 2 ≠ logTermOne 1 r₁ (-1) 2 := by
  rw [logFirstThreeTerms_one_neg_one_two, logTermOne_def]
  simp only [Int.cast_one, abs_one, Real.log_one, Complex.ofReal_zero, mul_zero]
  exact div_ne_zero deriv_riemannZeta_neg_two_ne_zero (by norm_num)

/-- General evaluation of `logFirstThreeTerms` at `Q = 0` for `n : ℤ`, `r₁ : ℂ`, and `r₂ ≠ -1`. -/
theorem logFirstThreeTerms_zero (n : ℤ) (r₁ : ℂ) {r₂ : ℂ} (hr₂ : r₂ ≠ -1) :
    logFirstThreeTerms n r₁ r₂ 0 =
      -riemannZeta (-r₁) * intSigma r₂ n * (Real.log |(n : ℝ)| : ℂ) +
        ∑ d ∈ n.natAbs.divisors, (d : ℂ) ^ r₁ *
          (deriv riemannZeta (-r₂) + riemannZeta (-r₂) *
            ((∑ l ∈ d.divisors, (ArithmeticFunction.vonMangoldt l : ℂ) * (l : ℂ) ^ r₂) +
              (Real.log (2 * Real.pi) : ℂ) - (Real.log (d : ℝ) : ℂ))) := by
  rw [logFirstThreeTerms_def, logTermOne_def, logTermTwo_def, logTermThree_def, cpow_zero,
    mul_one, mul_zero, Complex.exp_zero, one_mul, neg_zero, riemannZeta_zero,
    deriv_riemannZeta_zero_ofReal_cont, show evenDeltaCont (0 : ℂ) = 2 by
      simpa using evenDeltaCont_intCast 0, show (2 : ℂ) * (-1 / 2) = -1 by norm_num, neg_one_mul,
    Finset.mul_sum, add_assoc, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [zero_add, add_zero, gcdDirichletLogDiff_def, deriv_gcdDirichletSeries_fst_at_zero d hr₂,
    deriv_gcdDirichletSeries_snd_at_zero (Nat.pos_of_mem_divisors hd),
    LSeries.gcdDirichletSeries_zero_right]; ring

/-- **Theorem 1.2, Case 2** (with `r₁ = 2 k₁`, `r₂ = 2 k₂ ∈ 2ℕ₊`): for `n : ℤ` and
`k₁, k₂ : ℕ` (`0 < k₁`, `0 < k₂`),
`logFirstThreeTerms n (2 * k₁) (2 * k₂) 0 = intSigma (2 * k₁) n * deriv riemannZeta (-(2 * k₂))`. -/
theorem logFirstThreeTerms_zero_of_even_pos (n : ℤ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    logFirstThreeTerms n (2 * (k₁ : ℂ)) (2 * (k₂ : ℂ)) 0 =
      intSigma (2 * (k₁ : ℂ)) n * deriv riemannZeta (-(2 * (k₂ : ℂ))) := by
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₁.ne'
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₂.ne'
  have hr₂_ne : (2 * ((m₂ + 1 : ℕ) : ℂ)) ≠ -1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero, neg_re,
      one_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m₂]
  rw [logFirstThreeTerms_zero n _ hr₂_ne,
    show riemannZeta (-(2 * ((m₁ + 1 : ℕ) : ℂ))) = 0 by
      rw [show -(2 * ((m₁ + 1 : ℕ) : ℂ)) = -2 * ((m₁ : ℂ) + 1) by push_cast; ring]
      exact riemannZeta_neg_two_mul_nat_add_one m₁,
    show riemannZeta (-(2 * ((m₂ + 1 : ℕ) : ℂ))) = 0 by
      rw [show -(2 * ((m₂ + 1 : ℕ) : ℂ)) = -2 * ((m₂ : ℂ) + 1) by push_cast; ring]
      exact riemannZeta_neg_two_mul_nat_add_one m₂]
  simp only [neg_zero, zero_mul, zero_add, add_zero, ← Finset.sum_mul, intSigma_eq_sum_divisors]

/-- Exact evaluation of `logFirstThreeTerms` at `(n, r₁, r₂, Q) = (1, 1, 1, 0)` (odd `r₁`, `r₂`):
`logFirstThreeTerms 1 1 1 0 = deriv riemannZeta (-1) - Real.log (2 * Real.pi) / 12`. -/
theorem logFirstThreeTerms_one_one_one_zero :
    logFirstThreeTerms 1 1 1 0 = deriv riemannZeta (-1) - (Real.log (2 * Real.pi) : ℂ) / 12 := by
  rw [logFirstThreeTerms_zero 1 1 (by norm_num),
    show (1 : ℤ).natAbs.divisors = {1} by decide, Finset.sum_singleton,
    show (1 : ℕ).divisors = {1} by decide, Finset.sum_singleton, riemannZeta_neg_one_val_cont]
  simp only [Int.cast_one, abs_one, Real.log_one, Complex.ofReal_zero, mul_zero, zero_add,
    Nat.cast_one, cpow_one, one_mul, ArithmeticFunction.vonMangoldt_apply_one, sub_zero]; ring

/-- Counterexample showing necessity of `2 ∣ r₂` in Theorem 1.2, Case 2: at
`(n, r₁, r₂, Q) = (1, 1, 1, 0)` (odd `r₂ = 1`),
`logFirstThreeTerms 1 1 1 0 ≠ intSigma 1 1 * deriv riemannZeta (-1)`. -/
theorem logFirstThreeTerms_one_one_one_zero_ne_printed :
    logFirstThreeTerms 1 1 1 0 ≠ intSigma 1 1 * deriv riemannZeta (-1) := by
  rw [logFirstThreeTerms_one_one_one_zero, intSigma_one_right, one_mul]
  intro heq
  exact (Real.log_pos (by linarith [Real.pi_gt_three])).ne'
    (Complex.ofReal_eq_zero.mp (by linear_combination -12 * heq : (Real.log (2 * Real.pi) : ℂ) = 0))

/-- Exact evaluation of `logFirstThreeTerms` at `(n, r₁, r₂, Q) = (2, 1, 2, 0)` (odd `r₁`, even
`r₂`, `|n| ≥ 2`):
`logFirstThreeTerms 2 1 2 0 = 5 / 12 * Real.log 2 + intSigma 1 2 * deriv riemannZeta (-2)`. -/
theorem logFirstThreeTerms_two_one_two_zero :
    logFirstThreeTerms 2 1 2 0 =
      5 / 12 * (Real.log 2 : ℂ) + intSigma 1 2 * deriv riemannZeta (-2) := by
  rw [logFirstThreeTerms_zero 2 1 (by norm_num), riemannZeta_neg_one_val_cont,
    show riemannZeta (-2 : ℂ) = 0 by simpa using riemannZeta_neg_two_mul_nat_add_one 0,
    intSigma_eq_sum_divisors, intSigma_eq_sum_divisors,
    show (2 : ℤ).natAbs.divisors = {1, 2} by decide, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  simp only [Nat.cast_one, Nat.cast_ofNat, one_cpow, cpow_one, Int.cast_ofNat,
    show |(2 : ℝ)| = 2 by norm_num, zero_mul, add_zero, show (2 : ℂ) ^ (2 : ℂ) = 4 by norm_num]
  ring

/-- Counterexample showing necessity of `2 ∣ r₁` in Theorem 1.2, Case 2: at
`(n, r₁, r₂, Q) = (2, 1, 2, 0)` (odd `r₁ = 1`, even `r₂ = 2`, `n = 2`),
`logFirstThreeTerms 2 1 2 0 ≠ intSigma 1 2 * deriv riemannZeta (-2)`. -/
theorem logFirstThreeTerms_two_one_two_zero_ne_printed :
    logFirstThreeTerms 2 1 2 0 ≠ intSigma 1 2 * deriv riemannZeta (-2) := by
  rw [logFirstThreeTerms_two_one_two_zero]
  intro heq
  exact (Real.log_pos one_lt_two).ne'
    (Complex.ofReal_eq_zero.mp (by linear_combination (12 / 5 : ℂ) * heq : (Real.log 2 : ℂ) = 0))

/-- **Theorem 1.2, Case 3**: for every `n : ℤ`,
`logFirstThreeTerms n 0 0 0 = (Real.log |n| / 2 - Real.log (2 * π)) * intSigma 0 n`. -/
theorem logFirstThreeTerms_zero_zero_zero (n : ℤ) :
    logFirstThreeTerms n 0 0 0 =
      ((Real.log |(n : ℝ)| : ℂ) / 2 - (Real.log (2 * Real.pi) : ℂ)) * intSigma 0 n := by
  rw [logFirstThreeTerms_zero n 0 (by norm_num), neg_zero, riemannZeta_zero,
    deriv_riemannZeta_zero_ofReal_cont]
  have hsum : (∑ d ∈ n.natAbs.divisors, (d : ℂ) ^ (0 : ℂ) *
      (-(Real.log (2 * Real.pi) : ℂ) / 2 + -1 / 2 *
        ((∑ l ∈ d.divisors, (ArithmeticFunction.vonMangoldt l : ℂ) * (l : ℂ) ^ (0 : ℂ)) +
          (Real.log (2 * Real.pi) : ℂ) - (Real.log (d : ℝ) : ℂ)))) =
      -(Real.log (2 * Real.pi) : ℂ) * intSigma 0 n := by
    rw [intSigma_eq_sum_divisors, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hvM : (∑ l ∈ d.divisors, (ArithmeticFunction.vonMangoldt l : ℂ) * (l : ℂ) ^ (0 : ℂ)) =
        (Real.log (d : ℝ) : ℂ) := by
      simp_rw [cpow_zero, mul_one]; rw [← Complex.ofReal_sum, ArithmeticFunction.vonMangoldt_sum]
    rw [cpow_zero, one_mul, hvM]; ring
  rw [hsum]; ring

/-! ### 4. Vanishing of Fourth- and Fifth-Term Inner Sums and Counterexamples -/

/-- **Theorem 1.2, 4th-term inner-sum vanishing**: for every `Q : ℕ`, the meromorphic continuation
`bilateralHurwitz (-(Q : ℂ)) (shiftU n c d)` vanishes identically. -/
theorem bilateralHurwitz_neg_natCast_eq_zero (n : ℤ) (c d Q : ℕ) :
    bilateralHurwitz (-(Q : ℂ)) ((shiftU n c d : ℝ) : ℂ) = 0 := by
  simpa using bilateralHurwitz_intCast_eq_zero_of_nonpos (s := -(Q : ℤ)) (by omega)
    ((shiftU n c d : ℝ) : ℂ)

private lemma sum_weighted_logInner_eq_zero {n : ℤ} {d : ℕ} (hd : d ≠ 0) (hndvd : ¬ (d : ℤ) ∣ n)
    (w : ℕ → ℂ) {k Q : ℤ} {m : ℕ} (hm : 2 * k + Q = (m : ℤ)) (hQ : Q ≠ -1) :
    (∑ c' ∈ (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n),
      w (Nat.gcd c' d) *
        HurwitzZeta.complexHurwitzZeta (-(2 * (k : ℂ)) - (Q : ℂ)) (((c' : ℕ) : ℂ) / (d : ℂ)) *
        bilateralHurwitzLog (-(Q : ℂ)) (shiftU n c' d)) = 0 := by
  set S := (Finset.Icc 1 d).filter (fun c' ↦ (Nat.gcd c' d : ℤ) ∣ n)
  let T : ℕ → ℂ := fun c' ↦ w (Nat.gcd c' d) *
    HurwitzZeta.complexHurwitzZeta (-(2 * (k : ℂ)) - (Q : ℂ)) (((c' : ℕ) : ℂ) / (d : ℂ)) *
    bilateralHurwitzLog (-(Q : ℂ)) (shiftU n c' d)
  have hmem_inv : ∀ c' ∈ S, d - c' ∈ S := fun c' hc' ↦ by
    obtain ⟨hIcc, hgcd⟩ := Finset.mem_filter.mp hc'
    obtain ⟨hc1, hcd⟩ := Finset.mem_Icc.mp hIcc
    have : c' < d := lt_of_le_of_ne hcd fun heq ↦ hndvd (by rwa [heq, Nat.gcd_self] at hgcd)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      by rwa [Nat.gcd_self_sub_left hcd]⟩
  have hT_neg : ∀ c' ∈ S, T (d - c') = -T c' := fun c' hc' ↦ by
    obtain ⟨hIcc, hgcd⟩ := Finset.mem_filter.mp hc'
    have hcd : c' ≤ d := (Finset.mem_Icc.mp hIcc).2
    have hsign_m : (-1 : ℂ) ^ (-(m : ℤ) + 1) = -((-1 : ℂ) ^ Q) := by
      rw [show -(m : ℤ) + 1 = 2 * (-k) + (-Q + 1) by omega,
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul,
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_neg, inv_neg_one_zpow_cont, zpow_one]; ring
    have hhurw : HurwitzZeta.complexHurwitzZeta (-(2 * (k : ℂ)) - (Q : ℂ))
        (((d - c' : ℕ) : ℂ) / (d : ℂ)) = -((-1 : ℂ) ^ Q) *
        HurwitzZeta.complexHurwitzZeta (-(2 * (k : ℂ)) - (Q : ℂ)) (((c' : ℕ) : ℂ) / (d : ℂ)) := by
      rw [Nat.cast_sub hcd, sub_div, div_self (Nat.cast_ne_zero.mpr hd),
        show -(2 * (k : ℂ)) - (Q : ℂ) = ((-(m : ℤ) : ℤ) : ℂ) by
          exact_mod_cast (by omega : -(2 * k) - Q = -(m : ℤ)),
        complexHurwitzZeta_one_sub_of_nonpos (by omega), hsign_m]
    obtain ⟨j, hj⟩ := shiftU_sub_self_add_int hcd hd hgcd
    have hu : ∀ l : ℤ, (l : ℝ) + shiftU n c' d ≠ 0 := fun l hl ↦
      shiftU_ne_int_of_not_dvd hd hgcd hndvd (-l) (by push_cast; linarith)
    dsimp only [T]
    rw [Nat.gcd_self_sub_left hcd, hhurw, hj, bilateralHurwitzLog_add_intCast,
      show -(Q : ℂ) = ((-Q : ℤ) : ℂ) by push_cast; rfl,
      (bilateralHurwitzLog_intCast_neg hu (by omega : -Q ≠ 1)).2,
      zpow_neg, inv_neg_one_zpow_cont]
    linear_combination -(w (Nat.gcd c' d) *
      HurwitzZeta.complexHurwitzZeta (-(2 * (k : ℂ)) - (Q : ℂ)) (((c' : ℕ) : ℂ) / (d : ℂ)) *
      bilateralHurwitzLog ((-Q : ℤ) : ℂ) (shiftU n c' d)) * neg_one_zpow_sq_cont Q
  have hbij : ∑ c' ∈ S, T (d - c') = ∑ c' ∈ S, T c' :=
    Finset.sum_bij (fun c' _ ↦ d - c') hmem_inv
      (fun _ ha _ hb hab ↦ by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2; omega)
      (fun c' hc' ↦ ⟨d - c', hmem_inv c' hc', by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc').1).2; omega⟩)
      (fun _ _ ↦ rfl)
  have hneg_sum : ∑ c' ∈ S, T c' = -(∑ c' ∈ S, T c') :=
    (hbij.symm.trans (Finset.sum_congr rfl hT_neg)).trans (Finset.sum_neg_distrib T)
  have htwo : 2 * (∑ c' ∈ S, T c') = 0 := by linear_combination hneg_sum
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- **Theorem 1.2, 5th-term inner-sum holomorphy and vanishing** (with `r₂ = 2 * k`,
`2 * k + Q = m ∈ ℕ₀`, and `Q ≠ -1`). -/
theorem logInnerSum_eq_zero {n : ℤ} {d : ℕ} (hd : d ≠ 0) (hndvd : ¬ (d : ℤ) ∣ n)
    {k Q : ℤ} {m : ℕ} (hm : 2 * k + Q = (m : ℤ)) (hQ : Q ≠ -1) :
    DifferentiableAt ℂ (fun w ↦ logInnerSum n d (2 * (k : ℂ)) w) (Q : ℂ) ∧
      logInnerSum n d (2 * (k : ℂ)) (Q : ℂ) = 0 := by
  have hr₂Q : 2 * (k : ℂ) + (Q : ℂ) ≠ -1 := by exact_mod_cast (by omega : 2 * k + Q ≠ -1)
  refine ⟨differentiableAt_logInnerSum hd hndvd (2 * (k : ℂ)) (by exact_mod_cast hQ) hr₂Q, ?_⟩
  rw [logInnerSum_def, ← sum_weighted_logInner_eq_zero hd hndvd
    (fun g ↦ ((g : ℂ) ^ (Q : ℂ))⁻¹) hm hQ]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv]; ring

/-- Unweighted 5th-term inner-sum holomorphy and vanishing under `r₂ = 2 * k`, `2 * k + Q = m ∈ ℕ₀`,
and `Q ≠ -1`. -/
theorem logInnerSumUnweighted_eq_zero {n : ℤ} {d : ℕ} (hd : d ≠ 0) (hndvd : ¬ (d : ℤ) ∣ n)
    {k Q : ℤ} {m : ℕ} (hm : 2 * k + Q = (m : ℤ)) (hQ : Q ≠ -1) :
    DifferentiableAt ℂ (fun w ↦ logInnerSumUnweighted n d (2 * (k : ℂ)) w) (Q : ℂ) ∧
      logInnerSumUnweighted n d (2 * (k : ℂ)) (Q : ℂ) = 0 := by
  have hr₂Q : 2 * (k : ℂ) + (Q : ℂ) ≠ -1 := by exact_mod_cast (by omega : 2 * k + Q ≠ -1)
  refine ⟨differentiableAt_logInnerSumUnweighted hd hndvd (2 * (k : ℂ)) (by exact_mod_cast hQ) hr₂Q,
    ?_⟩
  rw [logInnerSumUnweighted_def, ← sum_weighted_logInner_eq_zero hd hndvd (fun _ ↦ 1) hm hQ]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def boolNatEquivNat : Bool × ℕ ≃ ℕ where
  toFun p := if p.1 then 2 * p.2 + 1 else 2 * p.2
  invFun n := (n % 2 = 1, n / 2)
  left_inv := fun ⟨b, m⟩ ↦ by cases b <;> simp; omega
  right_inv n := by dsimp only; by_cases h : n % 2 = 1 <;> (simp [h]; omega)

/-- Exact identity `HurwitzZeta.complexHurwitzZeta s (1 / 2) = (2 ^ s - 1) * riemannZeta s`
for all `s ≠ 1`. -/
theorem complexHurwitzZeta_half {s : ℂ} (hs : s ≠ 1) :
    HurwitzZeta.complexHurwitzZeta s (1 / 2) = ((2 : ℂ) ^ s - 1) * riemannZeta s := by
  refine (DifferentiableOn.analyticOnNhd
      (fun w hw ↦ (HurwitzZeta.differentiableAt_complexHurwitzZeta_of_re_pos
        (by norm_num) hw).differentiableWithinAt) isOpen_compl_singleton
    ).eqOn_of_preconnected_of_eventuallyEq
    (DifferentiableOn.analyticOnNhd (fun w hw ↦
      (((differentiableAt_id.const_cpow (Or.inl (by norm_num))).sub_const 1).fun_mul
        (differentiableAt_riemannZeta hw)).differentiableWithinAt) isOpen_compl_singleton)
    (isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)
      1).isPreconnected (by simp : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ)) ?_ hs
  refine eventually_of_mem
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : 1 < (2 : ℂ).re))
    fun w hw ↦ ?_
  have hw' : 1 < w.re := hw
  have hsum_all : Summable (fun m : ℕ ↦ (m : ℂ) ^ (-w)) :=
    (summable_pnat_iff_summable_nat (f := fun m : ℕ ↦ (m : ℂ) ^ (-w))).mp
      (summable_pnat_cpow_of_re_lt_neg_one_cont (by rw [Complex.neg_re]; linarith))
  have hsplit : (∑' m : ℕ, (m : ℂ) ^ (-w)) =
      (∑' m : ℕ, ((2 * m : ℕ) : ℂ) ^ (-w)) + ∑' m : ℕ, ((2 * m + 1 : ℕ) : ℂ) ^ (-w) := by
    have hp : Summable (fun p : Bool × ℕ ↦ (boolNatEquivNat p : ℂ) ^ (-w)) :=
      boolNatEquivNat.summable_iff.mpr hsum_all
    rw [← boolNatEquivNat.tsum_eq,
      hp.tsum_prod' (fun b ↦ hp.comp_injective (Prod.mk_right_injective b)), tsum_bool]
    simp only [boolNatEquivNat, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, add_comm]
  have hzeta_eq : (∑' m : ℕ, (m : ℂ) ^ (-w)) = riemannZeta w := by
    rw [zeta_eq_tsum_one_div_nat_cpow hw']; exact tsum_congr fun _ ↦ by rw [one_div, cpow_neg]
  have heven : (∑' m : ℕ, ((2 * m : ℕ) : ℂ) ^ (-w)) = (2 : ℂ) ^ (-w) * riemannZeta w := by
    rw [← hzeta_eq, ← tsum_mul_left]
    exact tsum_congr fun _ ↦ by rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Nat.cast_ofNat]
  have hodd : (∑' m : ℕ, ((2 * m + 1 : ℕ) : ℂ) ^ (-w)) = (1 - (2 : ℂ) ^ (-w)) * riemannZeta w := by
    rw [hzeta_eq, heven] at hsplit; linear_combination -hsplit
  have h2mul : (2 : ℂ) ^ w * (2 : ℂ) ^ (-w) = 1 := by
    rw [← cpow_add _ _ (by norm_num), add_neg_cancel, cpow_zero]
  have h2inv : ((2 : ℂ)⁻¹) ^ (-w) = (2 : ℂ) ^ w :=
    mul_right_cancel₀ (by rw [cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _)
      ((by rw [← Complex.ofReal_ofNat, ← Complex.ofReal_inv,
        ← Complex.mul_cpow_ofReal_nonneg (by norm_num) (by norm_num)]; norm_num :
        ((2 : ℂ)⁻¹) ^ (-w) * (2 : ℂ) ^ (-w) = 1).trans h2mul.symm)
  dsimp only [id]; rw [HurwitzZeta.complexHurwitzZeta_eq_tsum_of_one_lt_re hw' (1 / 2)]
  rw [show (fun n : ℕ ↦ ((n : ℂ) + 1 / 2) ^ (-w)) =
      fun n : ℕ ↦ (2 : ℂ) ^ w * ((2 * n + 1 : ℕ) : ℂ) ^ (-w) from funext fun n ↦ by
    rw [show ((n : ℂ) + 1 / 2) = (((2⁻¹ : ℝ) : ℂ) * (((2 * n + 1 : ℕ) : ℝ) : ℂ)) by
        push_cast; ring,
      Complex.mul_cpow_ofReal_nonneg (by norm_num) (Nat.cast_nonneg _), Complex.ofReal_natCast,
      Complex.ofReal_inv, Complex.ofReal_ofNat, h2inv], tsum_mul_left, hodd]
  linear_combination -riemannZeta w * h2mul

/-- Exact evaluation `bilateralHurwitzLog 0 (1 / 2) = Real.log 2`. -/
theorem bilateralHurwitzLog_zero_half : bilateralHurwitzLog 0 (1 / 2) = (Real.log 2 : ℂ) := by
  rw [bilateralHurwitzLog_of_mem_Ioo ⟨by norm_num, by norm_num⟩,
    show ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num,
    show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num, mul_zero, Complex.exp_zero, one_mul]
  have hev : (fun w ↦ HurwitzZeta.complexHurwitzZeta w (1 / 2)) =ᶠ[𝓝 (0 : ℂ)]
      fun w ↦ ((2 : ℂ) ^ w - 1) * riemannZeta w :=
    Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds zero_ne_one)
      fun _ hw ↦ complexHurwitzZeta_half hw
  have hpow : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) ^ w - 1) (Real.log 2 : ℂ) 0 :=
    (((hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))).sub_const
      1).congr_deriv (by
      dsimp only [id]; rw [cpow_zero, one_mul, mul_one,
        Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat])
  rw [hev.deriv_eq, (hpow.fun_mul (differentiableAt_riemannZeta zero_ne_one).hasDerivAt).deriv,
    cpow_zero, sub_self, zero_mul, add_zero, riemannZeta_zero]; ring

/-- Exact evaluation of the fifth-term inner sum at `(n, d, r₂, Q) = (1, 2, 1, 0)` (odd
`r₂ = 1`): `logInnerSum 1 2 1 0 = Real.log 2 / 24`. -/
theorem logInnerSum_one_two_one_zero : logInnerSum 1 2 1 0 = (Real.log 2 : ℂ) / 24 := by
  rw [logInnerSum_def, show (Finset.Icc 1 2).filter (fun c' ↦ (Nat.gcd c' 2 : ℤ) ∣ 1) = {1} by
      decide, Finset.sum_singleton, neg_zero, shiftU_one_one_two, bilateralHurwitzLog_zero_half,
    show (-1 : ℂ) - 0 = -1 by ring, show ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) = 1 / 2 by norm_num,
    complexHurwitzZeta_half (by norm_num), riemannZeta_neg_one_val_cont, cpow_neg_one, cpow_zero,
    div_one]; ring

/-- Counterexample showing necessity of `2 ∣ r₂` for fifth-term inner-sum vanishing: at
`(n, d, r₂, Q) = (1, 2, 1, 0)`, `logInnerSum 1 2 1 0 ≠ 0`. -/
theorem logInnerSum_one_two_one_zero_ne_zero : logInnerSum 1 2 1 0 ≠ 0 := by
  rw [logInnerSum_one_two_one_zero]
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne') (by norm_num)

/-- Exact evaluation of the unweighted fifth-term inner sum at `(n, d, r₂, Q) = (1, 2, 1, 0)`:
`logInnerSumUnweighted 1 2 1 0 = Real.log 2 / 24`. -/
theorem logInnerSumUnweighted_one_two_one_zero :
    logInnerSumUnweighted 1 2 1 0 = (Real.log 2 : ℂ) / 24 := by
  rw [logInnerSumUnweighted_def, show (Finset.Icc 1 2).filter (fun c' ↦ (Nat.gcd c' 2 : ℤ) ∣ 1) =
      {1} by decide, Finset.sum_singleton, neg_zero, shiftU_one_one_two,
    bilateralHurwitzLog_zero_half, show (-1 : ℂ) - 0 = -1 by ring,
    show ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) = 1 / 2 by norm_num,
    complexHurwitzZeta_half (by norm_num), riemannZeta_neg_one_val_cont, cpow_neg_one]; ring

/-- Counterexample showing necessity of `2 ∣ r₂` for unweighted fifth-term inner-sum vanishing:
at `(n, d, r₂, Q) = (1, 2, 1, 0)`, `logInnerSumUnweighted 1 2 1 0 ≠ 0`. -/
theorem logInnerSumUnweighted_one_two_one_zero_ne_zero :
    logInnerSumUnweighted 1 2 1 0 ≠ 0 := by
  rw [logInnerSumUnweighted_one_two_one_zero]
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne') (by norm_num)

end Papers.arxiv_2307_03144
