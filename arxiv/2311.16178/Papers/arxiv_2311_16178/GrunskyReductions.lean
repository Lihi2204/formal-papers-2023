module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradovic, Nikola Tuneski, "On the
   difference of initial logarithmic coefficients for the class of univalent functions",
   arXiv:2311.16178, https://arxiv.org/abs/2311.16178v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.HigherLogarithmicCoeff
public import Papers.arxiv_2311_16178.DomainOptimization

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Grunsky Specializations and Algebraic Reductions for Logarithmic Coefficient Differences

This module formalizes the Grunsky-coefficient specializations, Lebedev substitutions, and
modulus-reduction chains from Section 1 and Section 2 of Milutin Obradović and Nikola Tuneski,
*"On the difference of initial logarithmic coefficients for the class of univalent functions"*,
`arXiv:2311.16178v1`, proved under standard Lean axioms:

1. **Section 1 Taylor and Lebedev identities**:
   explicit formulas for $\gamma_1, \gamma_2, \gamma_3, \gamma_4$ in terms of the initial Taylor
   coefficients $a_2, a_3, a_4, a_5$, the two-variable and one-variable specializations of the odd
   Grunsky inequality for $f_2(z) = \sqrt{f(z^2)}$, and the resulting coefficient bounds.
2. **Reduction of $|\gamma_3| - |\gamma_2|$**:
   elimination of $\omega_{3,3}$ via the fifth Lebedev relation, exact Grunsky expressions for
   $\gamma_2$ and $\gamma_3$, the reverse triangle inequality bound via $|\omega_{1,1}| \le 1$,
   membership of $(|\omega_{1,1}|, |\omega_{1,3}|)$ in `phiDomain`, and the upper bound
   $|\gamma_3| - |\gamma_2| \le \Phi(|\omega_{1,1}|, |\omega_{1,3}|)$.
3. **Reduction of $|\gamma_4| - |\gamma_3|$**:
   expression of $\gamma_4$ via Lebedev's relations, elimination of $\omega_{3,3}$ and
   $\omega_{3,5}$, the reverse triangle inequality bound via $|\omega_{1,1}| \le 1$, membership of
   $(|\omega_{1,1}|^2, |\omega_{1,3}|^2)$ in `psiDomain`, and the upper bound
   $|\gamma_4| - |\gamma_3| \le \Psi(|\omega_{1,1}|^2, |\omega_{1,3}|^2)$.

## Main declarations

- `Papers.arxiv_2311_16178.logCoeff_one_eq_taylor`,
  `Papers.arxiv_2311_16178.logCoeff_two_eq_taylor`,
  `Papers.arxiv_2311_16178.logCoeff_three_eq_taylor`,
  `Papers.arxiv_2311_16178.logCoeff_four_eq_taylor`
- `Papers.arxiv_2311_16178.oddSqrtLift_grunsky_two_vars`,
  `Papers.arxiv_2311_16178.oddSqrtLift_grunsky_four_sq_le_one`,
  `Papers.arxiv_2311_16178.norm_oddSqrtLift_grunsky_one_one_le_one`,
  `Papers.arxiv_2311_16178.norm_oddSqrtLift_grunsky_one_three_le`,
  `Papers.arxiv_2311_16178.norm_oddSqrtLift_grunsky_one_five_le`,
  `Papers.arxiv_2311_16178.norm_oddSqrtLift_grunsky_one_seven_le`
- `Papers.arxiv_2311_16178.oddSqrtLift_grunsky_three_three_eq`,
  `Papers.arxiv_2311_16178.logCoeff_two_eq_grunsky`,
  `Papers.arxiv_2311_16178.logCoeff_three_eq_grunsky`,
  `Papers.arxiv_2311_16178.norm_logCoeff_three_sub_two_eq`,
  `Papers.arxiv_2311_16178.norm_logCoeff_three_sub_two_le_grunsky`,
  `Papers.arxiv_2311_16178.norm_grunsky_pair_mem_phiDomain`,
  `Papers.arxiv_2311_16178.norm_logCoeff_three_sub_two_le_phiFun`
- `Papers.arxiv_2311_16178.logCoeff_four_eq_grunsky_mid`,
  `Papers.arxiv_2311_16178.logCoeff_four_eq_grunsky`,
  `Papers.arxiv_2311_16178.norm_grunsky_sq_pair_mem_psiDomain`,
  `Papers.arxiv_2311_16178.norm_logCoeff_four_sub_three_le_grunsky`,
  `Papers.arxiv_2311_16178.norm_logCoeff_four_sub_three_le_psiFun`

## Source correspondence

- `main.tex`, lines 163–165 and 315:
  `logCoeff_one_eq_taylor`, `logCoeff_two_eq_taylor`, `logCoeff_three_eq_taylor`,
  `logCoeff_four_eq_taylor`.
- `main.tex`, lines 225–249:
  `oddSqrtLift_grunsky_two_vars`, `oddSqrtLift_grunsky_four_sq_le_one`,
  `norm_oddSqrtLift_grunsky_one_one_le_one`, `norm_oddSqrtLift_grunsky_one_three_le`,
  `norm_oddSqrtLift_grunsky_one_five_le`, `norm_oddSqrtLift_grunsky_one_seven_le`.
- `main.tex`, lines 251–289: `oddSqrtLift_grunsky_three_three_eq`, `logCoeff_two_eq_grunsky`,
  `logCoeff_three_eq_grunsky`, `norm_logCoeff_three_sub_two_eq`,
  `norm_logCoeff_three_sub_two_le_grunsky`, `norm_grunsky_pair_mem_phiDomain`,
  `norm_logCoeff_three_sub_two_le_phiFun`.
- `main.tex`, lines 318–344:
  `logCoeff_four_eq_grunsky_mid`, `logCoeff_four_eq_grunsky`,
  `norm_grunsky_sq_pair_mem_psiDomain`, `norm_logCoeff_four_sub_three_le_grunsky`,
  `norm_logCoeff_four_sub_three_le_psiFun`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_16178

open Complex

/-! ### Initial logarithmic coefficients in terms of Taylor coefficients -/

/-- First logarithmic coefficient $\gamma_1(f) = a_2 / 2$ for $f \in \mathcal{A}$. -/
theorem logCoeff_one_eq_taylor {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 1 = (iteratedDeriv 2 f 0 / 2) / 2 :=
  hf.logCoeff_one

/-- Second logarithmic coefficient $\gamma_2(f) = \frac{1}{2}(a_3 - \frac{1}{2}a_2^2)$ for
$f \in \mathcal{A}$. -/
theorem logCoeff_two_eq_taylor {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 2 =
      ((iteratedDeriv 3 f 0 / 6) - (1 / 2 : ℂ) * (iteratedDeriv 2 f 0 / 2) ^ 2) / 2 := by
  rw [hf.logCoeff_two]; ring

/-- Third logarithmic coefficient $\gamma_3(f) = \frac{1}{2}(a_4 - a_2 a_3 + \frac{1}{3}a_2^3)$
for $f \in \mathcal{A}$. -/
theorem logCoeff_three_eq_taylor {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 3 =
      ((iteratedDeriv 4 f 0 / 24) - (iteratedDeriv 2 f 0 / 2) * (iteratedDeriv 3 f 0 / 6) +
        (1 / 3 : ℂ) * (iteratedDeriv 2 f 0 / 2) ^ 3) / 2 :=
  hf.logCoeff_three_eq_iteratedDeriv

/-- Fourth logarithmic coefficient
$\gamma_4(f) = \frac{1}{2}(a_5 - a_2 a_4 - \frac{1}{2}a_3^2 + a_2^2 a_3 - \frac{1}{4}a_2^4)$
for $f \in \mathcal{A}$. -/
theorem logCoeff_four_eq_taylor {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 4 =
      ((iteratedDeriv 5 f 0 / 120) - (iteratedDeriv 2 f 0 / 2) * (iteratedDeriv 4 f 0 / 24) -
        (1 / 2 : ℂ) * (iteratedDeriv 3 f 0 / 6) ^ 2 +
        (iteratedDeriv 2 f 0 / 2) ^ 2 * (iteratedDeriv 3 f 0 / 6) -
        (1 / 4 : ℂ) * (iteratedDeriv 2 f 0 / 2) ^ 4) / 2 :=
  hf.logCoeff_four

/-! ### Odd Grunsky specializations and coefficient bounds -/

/-- Two-variable specialization ($x_{2p-1} = 0$ for $p \ge 3$) of the odd Grunsky inequality
for $f_2(z) = \sqrt{f(z^2)}$, truncated at the first four odd rows. -/
theorem oddSqrtLift_grunsky_two_vars {f : ℂ → ℂ} (hf : IsSchlicht f) (x₁ x₃ : ℂ) :
    ‖grunskyCoeff (oddSqrtLift f) 1 1 * x₁ +
        grunskyCoeff (oddSqrtLift f) 3 1 * x₃‖ ^ 2 +
      3 * ‖grunskyCoeff (oddSqrtLift f) 1 3 * x₁ +
        grunskyCoeff (oddSqrtLift f) 3 3 * x₃‖ ^ 2 +
      5 * ‖grunskyCoeff (oddSqrtLift f) 1 5 * x₁ +
        grunskyCoeff (oddSqrtLift f) 3 5 * x₃‖ ^ 2 +
      7 * ‖grunskyCoeff (oddSqrtLift f) 1 7 * x₁ +
        grunskyCoeff (oddSqrtLift f) 3 7 * x₃‖ ^ 2 ≤
      ‖x₁‖ ^ 2 + ‖x₃‖ ^ 2 / 3 :=
  odd_grunsky_two_var_trunc hf.isSchlicht_oddSqrtLift x₁ x₃

/-- One-variable specialization ($x_1 = 1$, $x_3 = 0$) of the odd Grunsky inequality:
$|\omega_{1,1}|^2 + 3|\omega_{1,3}|^2 + 5|\omega_{1,5}|^2 + 7|\omega_{1,7}|^2 \le 1$. -/
theorem oddSqrtLift_grunsky_four_sq_le_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖grunskyCoeff (oddSqrtLift f) 1 1‖ ^ 2 +
      3 * ‖grunskyCoeff (oddSqrtLift f) 1 3‖ ^ 2 +
      5 * ‖grunskyCoeff (oddSqrtLift f) 1 5‖ ^ 2 +
      7 * ‖grunskyCoeff (oddSqrtLift f) 1 7‖ ^ 2 ≤ 1 :=
  odd_grunsky_col1_le_one hf.isSchlicht_oddSqrtLift

private lemma norm_le_inv_sqrt_mul_sqrt {k : ℝ} (hk : 0 < k) {z : ℂ} {r : ℝ}
    (h : k * ‖z‖ ^ 2 ≤ r) : ‖z‖ ≤ (1 / Real.sqrt k) * Real.sqrt r := by
  have hz_sq : ‖z‖ ^ 2 ≤ r / k := (le_div_iff₀' hk).mpr h
  have hsqrt : Real.sqrt (‖z‖ ^ 2) ≤ Real.sqrt (r / k) := Real.sqrt_le_sqrt hz_sq
  rw [Real.sqrt_sq (norm_nonneg z), Real.sqrt_div' r hk.le] at hsqrt
  rw [one_div_mul_eq_div]
  exact hsqrt

/-- First bound of `\label{eq-9}`: $|\omega_{1,1}(f_2)| \le 1$ for $f \in \mathcal{S}$. -/
theorem norm_oddSqrtLift_grunsky_one_one_le_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖grunskyCoeff (oddSqrtLift f) 1 1‖ ≤ 1 :=
  norm_grunskyCoeff_one_one_le_one_of_odd hf.isSchlicht_oddSqrtLift

/-- Second bound of `\label{eq-9}`:
$|\omega_{1,3}(f_2)| \le \frac{1}{\sqrt{3}}\sqrt{1 - |\omega_{1,1}(f_2)|^2}$. -/
theorem norm_oddSqrtLift_grunsky_one_three_le {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖grunskyCoeff (oddSqrtLift f) 1 3‖ ≤
      (1 / Real.sqrt 3) * Real.sqrt (1 - ‖grunskyCoeff (oddSqrtLift f) 1 1‖ ^ 2) := by
  have h4 := oddSqrtLift_grunsky_four_sq_le_one hf
  refine norm_le_inv_sqrt_mul_sqrt (by norm_num : (0 : ℝ) < 3) ?_
  nlinarith [sq_nonneg ‖grunskyCoeff (oddSqrtLift f) 1 5‖,
    sq_nonneg ‖grunskyCoeff (oddSqrtLift f) 1 7‖]

/-- Third bound of `\label{eq-9}`:
$|\omega_{1,5}(f_2)| \le
  \frac{1}{\sqrt{5}}\sqrt{1 - |\omega_{1,1}(f_2)|^2 - 3|\omega_{1,3}(f_2)|^2}$. -/
theorem norm_oddSqrtLift_grunsky_one_five_le {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖grunskyCoeff (oddSqrtLift f) 1 5‖ ≤
      (1 / Real.sqrt 5) *
        Real.sqrt (1 - ‖grunskyCoeff (oddSqrtLift f) 1 1‖ ^ 2 -
          3 * ‖grunskyCoeff (oddSqrtLift f) 1 3‖ ^ 2) := by
  have h4 := oddSqrtLift_grunsky_four_sq_le_one hf
  refine norm_le_inv_sqrt_mul_sqrt (by norm_num : (0 : ℝ) < 5) ?_
  nlinarith [sq_nonneg ‖grunskyCoeff (oddSqrtLift f) 1 7‖]

/-- Fourth bound of `\label{eq-9}`:
$|\omega_{1,7}(f_2)| \le \frac{1}{\sqrt{7}}
  \sqrt{1 - |\omega_{1,1}(f_2)|^2 - 3|\omega_{1,3}(f_2)|^2 - 5|\omega_{1,5}(f_2)|^2}$. -/
theorem norm_oddSqrtLift_grunsky_one_seven_le {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖grunskyCoeff (oddSqrtLift f) 1 7‖ ≤
      (1 / Real.sqrt 7) *
        Real.sqrt (1 - ‖grunskyCoeff (oddSqrtLift f) 1 1‖ ^ 2 -
          3 * ‖grunskyCoeff (oddSqrtLift f) 1 3‖ ^ 2 -
          5 * ‖grunskyCoeff (oddSqrtLift f) 1 5‖ ^ 2) := by
  have h4 := oddSqrtLift_grunsky_four_sq_le_one hf
  exact norm_le_inv_sqrt_mul_sqrt (by norm_num : (0 : ℝ) < 7) (by linarith)

/-! ### Reduction of $|\gamma_3(f)| - |\gamma_2(f)|$ to $\Phi$ on `phiDomain` -/

/-- Identity `\label{eq-11}` solving Lebedev's fifth relation for $\omega_{3,3}(f_2)$:
$\omega_{3,3} = \omega_{1,5} - \omega_{1,1}\omega_{1,3} + \frac{1}{3}\omega_{1,1}^3$. -/
theorem oddSqrtLift_grunsky_three_three_eq {f : ℂ → ℂ} (hf : IsSchlicht f) :
    grunskyCoeff (oddSqrtLift f) 3 3 =
      grunskyCoeff (oddSqrtLift f) 1 5 -
        grunskyCoeff (oddSqrtLift f) 1 1 * grunskyCoeff (oddSqrtLift f) 1 3 +
        (1 / 3 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 1 ^ 3 :=
  grunskyCoeff_three_three_oddSqrtLift hf

private lemma taylorCoeffZero_two_eq_iteratedDeriv (f : ℂ → ℂ) :
    taylorCoeffZero f 2 = iteratedDeriv 2 f 0 / 2 := by
  rw [taylorCoeffZero_def]; norm_num [Nat.factorial]

private lemma taylorCoeffZero_three_eq_iteratedDeriv (f : ℂ → ℂ) :
    taylorCoeffZero f 3 = iteratedDeriv 3 f 0 / 6 := by
  rw [taylorCoeffZero_def]; norm_num [Nat.factorial]

private lemma taylorCoeffZero_four_eq_iteratedDeriv (f : ℂ → ℂ) :
    taylorCoeffZero f 4 = iteratedDeriv 4 f 0 / 24 := by
  rw [taylorCoeffZero_def]; norm_num [Nat.factorial]

private lemma taylorCoeffZero_five_eq_iteratedDeriv (f : ℂ → ℂ) :
    taylorCoeffZero f 5 = iteratedDeriv 5 f 0 / 120 := by
  rw [taylorCoeffZero_def]; norm_num [Nat.factorial]

/-- Grunsky expression for the second logarithmic coefficient:
$\gamma_2(f) = \omega_{1,3}(f_2) + \frac{1}{2}\omega_{1,1}(f_2)^2$. -/
theorem logCoeff_two_eq_grunsky {f : ℂ → ℂ} (hf : IsSchlicht f) :
    logCoeff f 2 =
      grunskyCoeff (oddSqrtLift f) 1 3 +
        (1 / 2 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 1 ^ 2 := by
  rw [hf.isNormalizedAnalytic.logCoeff_two,
    ← taylorCoeffZero_two_eq_iteratedDeriv, ← taylorCoeffZero_three_eq_iteratedDeriv,
    taylorCoeffZero_two_eq_grunsky_oddSqrtLift hf,
    taylorCoeffZero_three_eq_grunsky_oddSqrtLift hf]
  ring

/-- Grunsky expression for the third logarithmic coefficient:
$\gamma_3(f) = \omega_{3,3}(f_2) + 2\omega_{1,1}(f_2)\omega_{1,3}(f_2)$. -/
theorem logCoeff_three_eq_grunsky {f : ℂ → ℂ} (hf : IsSchlicht f) :
    logCoeff f 3 =
      grunskyCoeff (oddSqrtLift f) 3 3 +
        2 * grunskyCoeff (oddSqrtLift f) 1 1 *
          grunskyCoeff (oddSqrtLift f) 1 3 := by
  rw [hf.isNormalizedAnalytic.logCoeff_three_eq_iteratedDeriv,
    ← taylorCoeffZero_two_eq_iteratedDeriv, ← taylorCoeffZero_three_eq_iteratedDeriv,
    ← taylorCoeffZero_four_eq_iteratedDeriv,
    taylorCoeffZero_two_eq_grunsky_oddSqrtLift hf,
    taylorCoeffZero_three_eq_grunsky_oddSqrtLift hf,
    taylorCoeffZero_four_eq_grunsky_oddSqrtLift hf]
  ring

/-- Exact Grunsky representation `\label{eq-12}` of $|\gamma_3(f)| - |\gamma_2(f)|$. -/
theorem norm_logCoeff_three_sub_two_eq {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖logCoeff f 3‖ - ‖logCoeff f 2‖ =
      ‖grunskyCoeff (oddSqrtLift f) 3 3 +
          2 * grunskyCoeff (oddSqrtLift f) 1 1 * grunskyCoeff (oddSqrtLift f) 1 3‖ -
        ‖grunskyCoeff (oddSqrtLift f) 1 3 +
          (1 / 2 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 1 ^ 2‖ := by
  rw [logCoeff_three_eq_grunsky hf, logCoeff_two_eq_grunsky hf]

/-- Triangle-inequality and Lebedev reduction (`\label{eq-14}`, first step):
$|\gamma_3(f)| - |\gamma_2(f)| \le |\omega_{1,5}(f_2) - \frac{1}{6}\omega_{1,1}(f_2)^3|$. -/
theorem norm_logCoeff_three_sub_two_le_grunsky {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖logCoeff f 3‖ - ‖logCoeff f 2‖ ≤
      ‖grunskyCoeff (oddSqrtLift f) 1 5 -
        (1 / 6 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 1 ^ 3‖ := by
  let w₁₁ := grunskyCoeff (oddSqrtLift f) 1 1
  have hw₁₁ : ‖w₁₁‖ ≤ 1 := norm_oddSqrtLift_grunsky_one_one_le_one hf
  have hmul_le : ‖w₁₁‖ * ‖logCoeff f 2‖ ≤ ‖logCoeff f 2‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hw₁₁
  have hrev : ‖logCoeff f 3‖ - ‖w₁₁ * logCoeff f 2‖ ≤ ‖logCoeff f 3 - w₁₁ * logCoeff f 2‖ :=
    norm_sub_norm_le _ _
  have hid : logCoeff f 3 - w₁₁ * logCoeff f 2 =
      grunskyCoeff (oddSqrtLift f) 1 5 - (1 / 6 : ℂ) * w₁₁ ^ 3 := by
    rw [logCoeff_three_eq_grunsky hf, logCoeff_two_eq_grunsky hf,
      oddSqrtLift_grunsky_three_three_eq hf]
    dsimp only [w₁₁]
    ring
  rw [norm_mul] at hrev
  linarith [hid ▸ hrev]

/-- For every $f \in \mathcal{S}$, $(|\omega_{1,1}(f_2)|, |\omega_{1,3}(f_2)|)$ lies in
`phiDomain`. -/
theorem norm_grunsky_pair_mem_phiDomain {f : ℂ → ℂ} (hf : IsSchlicht f) :
    (‖grunskyCoeff (oddSqrtLift f) 1 1‖, ‖grunskyCoeff (oddSqrtLift f) 1 3‖) ∈
      phiDomain := by
  rw [mem_phiDomain_iff]
  exact ⟨norm_nonneg _, norm_oddSqrtLift_grunsky_one_one_le_one hf, norm_nonneg _,
    norm_oddSqrtLift_grunsky_one_three_le hf⟩

/-- Majorant reduction `\label{eq-14}`: for every $f \in \mathcal{S}$,
$|\gamma_3(f)| - |\gamma_2(f)| \le \Phi(|\omega_{1,1}(f_2)|, |\omega_{1,3}(f_2)|)$. -/
theorem norm_logCoeff_three_sub_two_le_phiFun {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖logCoeff f 3‖ - ‖logCoeff f 2‖ ≤
      phiFun ‖grunskyCoeff (oddSqrtLift f) 1 1‖
        ‖grunskyCoeff (oddSqrtLift f) 1 3‖ := by
  let w₁₁ := grunskyCoeff (oddSqrtLift f) 1 1
  let w₁₅ := grunskyCoeff (oddSqrtLift f) 1 5
  have h1 : ‖logCoeff f 3‖ - ‖logCoeff f 2‖ ≤ ‖w₁₅ - (1 / 6 : ℂ) * w₁₁ ^ 3‖ :=
    norm_logCoeff_three_sub_two_le_grunsky hf
  have htri : ‖w₁₅ - (1 / 6 : ℂ) * w₁₁ ^ 3‖ ≤ ‖w₁₅‖ + (1 / 6 : ℝ) * ‖w₁₁‖ ^ 3 := by
    have hnorm : ‖(1 / 6 : ℂ) * w₁₁ ^ 3‖ = (1 / 6 : ℝ) * ‖w₁₁‖ ^ 3 := by
      rw [norm_mul, norm_pow]
      have hconst : ‖(1 / 6 : ℂ)‖ = (1 / 6 : ℝ) := by norm_num
      rw [hconst]
    exact (norm_sub_le _ _).trans_eq (by rw [hnorm])
  have hw₁₅ := norm_oddSqrtLift_grunsky_one_five_le hf
  rw [phiFun_apply]
  linarith

/-! ### Reduction of $|\gamma_4(f)| - |\gamma_3(f)|$ to $\Psi$ on `psiDomain` -/

/-- Intermediate Grunsky formula `\label{eq-16}` for $\gamma_4(f)$ in terms of
$\omega_{1,1}, \omega_{1,3}, \omega_{3,3}, \omega_{3,5}$ of $f_2$. -/
theorem logCoeff_four_eq_grunsky_mid {f : ℂ → ℂ} (hf : IsSchlicht f) :
    logCoeff f 4 =
      (2 * grunskyCoeff (oddSqrtLift f) 3 5 +
        3 * grunskyCoeff (oddSqrtLift f) 1 3 ^ 2 +
        4 * grunskyCoeff (oddSqrtLift f) 1 1 * grunskyCoeff (oddSqrtLift f) 3 3 +
        4 * grunskyCoeff (oddSqrtLift f) 1 1 ^ 2 *
          grunskyCoeff (oddSqrtLift f) 1 3 -
        (5 / 6 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 1 ^ 4) / 2 := by
  rw [hf.isNormalizedAnalytic.logCoeff_four,
    ← taylorCoeffZero_two_eq_iteratedDeriv, ← taylorCoeffZero_three_eq_iteratedDeriv,
    ← taylorCoeffZero_four_eq_iteratedDeriv, ← taylorCoeffZero_five_eq_iteratedDeriv,
    taylorCoeffZero_two_eq_grunsky_oddSqrtLift hf,
    taylorCoeffZero_three_eq_grunsky_oddSqrtLift hf,
    taylorCoeffZero_four_eq_grunsky_oddSqrtLift hf,
    taylorCoeffZero_five_eq_grunsky_oddSqrtLift hf]
  ring

/-- Simplified Grunsky formula for $\gamma_4(f)$ after eliminating $\omega_{3,3}$ and
$\omega_{3,5}$:
$\gamma_4(f) = \omega_{1,7} + \omega_{1,1}\omega_{1,5} + \omega_{1,1}^2\omega_{1,3} +
\frac{1}{2}\omega_{1,3}^2 + \frac{1}{4}\omega_{1,1}^4$. -/
theorem logCoeff_four_eq_grunsky {f : ℂ → ℂ} (hf : IsSchlicht f) :
    logCoeff f 4 =
      grunskyCoeff (oddSqrtLift f) 1 7 +
        grunskyCoeff (oddSqrtLift f) 1 1 * grunskyCoeff (oddSqrtLift f) 1 5 +
        grunskyCoeff (oddSqrtLift f) 1 1 ^ 2 * grunskyCoeff (oddSqrtLift f) 1 3 +
        (1 / 2 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 3 ^ 2 +
        (1 / 4 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 1 ^ 4 := by
  have h5 := oddSqrtLift_grunsky_three_three_eq hf
  have h6 := grunsky_oddSqrtLift_rel_three_five hf
  rw [logCoeff_four_eq_grunsky_mid hf]
  linear_combination -h6 + grunskyCoeff (oddSqrtLift f) 1 1 * h5

/-- For every $f \in \mathcal{S}$, $(|\omega_{1,1}(f_2)|^2, |\omega_{1,3}(f_2)|^2)$ lies in
`psiDomain`. -/
theorem norm_grunsky_sq_pair_mem_psiDomain {f : ℂ → ℂ} (hf : IsSchlicht f) :
    (‖grunskyCoeff (oddSqrtLift f) 1 1‖ ^ 2,
      ‖grunskyCoeff (oddSqrtLift f) 1 3‖ ^ 2) ∈ psiDomain := by
  rw [mem_psiDomain_iff]
  have h4 := oddSqrtLift_grunsky_four_sq_le_one hf
  have h11 : ‖grunskyCoeff (oddSqrtLift f) 1 1‖ ≤ 1 :=
    norm_oddSqrtLift_grunsky_one_one_le_one hf
  refine ⟨sq_nonneg _, ?_, sq_nonneg _, ?_⟩
  · nlinarith [norm_nonneg (grunskyCoeff (oddSqrtLift f) 1 1)]
  · linarith [sq_nonneg ‖grunskyCoeff (oddSqrtLift f) 1 5‖,
      sq_nonneg ‖grunskyCoeff (oddSqrtLift f) 1 7‖]

/-- Triangle-inequality and Lebedev reduction (`\label{eq-18}`, first step):
$|\gamma_4(f)| - |\gamma_3(f)| \le |\omega_{1,7}(f_2) + \frac{1}{2}\omega_{1,3}(f_2)^2 -
\frac{1}{12}\omega_{1,1}(f_2)^4|$. -/
theorem norm_logCoeff_four_sub_three_le_grunsky {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖logCoeff f 4‖ - ‖logCoeff f 3‖ ≤
      ‖grunskyCoeff (oddSqrtLift f) 1 7 +
        (1 / 2 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 3 ^ 2 -
        (1 / 12 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 1 ^ 4‖ := by
  let w₁₁ := grunskyCoeff (oddSqrtLift f) 1 1
  have hw₁₁ : ‖w₁₁‖ ≤ 1 := norm_oddSqrtLift_grunsky_one_one_le_one hf
  have hmul_le : ‖w₁₁‖ * ‖logCoeff f 3‖ ≤ ‖logCoeff f 3‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hw₁₁
  have hrev : ‖logCoeff f 4‖ - ‖w₁₁ * logCoeff f 3‖ ≤ ‖logCoeff f 4 - w₁₁ * logCoeff f 3‖ :=
    norm_sub_norm_le _ _
  have hid : logCoeff f 4 - w₁₁ * logCoeff f 3 =
      grunskyCoeff (oddSqrtLift f) 1 7 +
        (1 / 2 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 3 ^ 2 - (1 / 12 : ℂ) * w₁₁ ^ 4 := by
    rw [logCoeff_four_eq_grunsky hf, logCoeff_three_eq_grunsky hf,
      oddSqrtLift_grunsky_three_three_eq hf]
    dsimp only [w₁₁]
    ring
  rw [norm_mul] at hrev
  linarith [hid ▸ hrev]

/-- Majorant reduction `\label{eq-18}`: for every $f \in \mathcal{S}$,
$|\gamma_4(f)| - |\gamma_3(f)| \le \Psi(|\omega_{1,1}(f_2)|^2, |\omega_{1,3}(f_2)|^2)$. -/
theorem norm_logCoeff_four_sub_three_le_psiFun {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖logCoeff f 4‖ - ‖logCoeff f 3‖ ≤
      psiFun (‖grunskyCoeff (oddSqrtLift f) 1 1‖ ^ 2)
        (‖grunskyCoeff (oddSqrtLift f) 1 3‖ ^ 2) := by
  let w₁₁ := grunskyCoeff (oddSqrtLift f) 1 1
  let w₁₃ := grunskyCoeff (oddSqrtLift f) 1 3
  let w₁₅ := grunskyCoeff (oddSqrtLift f) 1 5
  let w₁₇ := grunskyCoeff (oddSqrtLift f) 1 7
  have h1 : ‖logCoeff f 4‖ - ‖logCoeff f 3‖ ≤
      ‖w₁₇ + (1 / 2 : ℂ) * w₁₃ ^ 2 - (1 / 12 : ℂ) * w₁₁ ^ 4‖ :=
    norm_logCoeff_four_sub_three_le_grunsky hf
  have htri : ‖w₁₇ + (1 / 2 : ℂ) * w₁₃ ^ 2 - (1 / 12 : ℂ) * w₁₁ ^ 4‖ ≤
      ‖w₁₇‖ + (1 / 2 : ℝ) * ‖w₁₃‖ ^ 2 + (1 / 12 : ℝ) * ‖w₁₁‖ ^ 4 := by
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    have htwelfth : ‖(1 / 12 : ℂ)‖ = (1 / 12 : ℝ) := by norm_num
    have hn2 : ‖(1 / 2 : ℂ) * w₁₃ ^ 2‖ = (1 / 2 : ℝ) * ‖w₁₃‖ ^ 2 := by
      rw [norm_mul, norm_pow, hhalf]
    have hn4 : ‖(1 / 12 : ℂ) * w₁₁ ^ 4‖ = (1 / 12 : ℝ) * ‖w₁₁‖ ^ 4 := by
      rw [norm_mul, norm_pow, htwelfth]
    linarith [norm_sub_le (w₁₇ + (1 / 2 : ℂ) * w₁₃ ^ 2) ((1 / 12 : ℂ) * w₁₁ ^ 4),
      norm_add_le w₁₇ ((1 / 2 : ℂ) * w₁₃ ^ 2), hn2, hn4]
  have hw₁₇ := norm_oddSqrtLift_grunsky_one_seven_le hf
  have hrad : 1 - ‖w₁₁‖ ^ 2 - 3 * ‖w₁₃‖ ^ 2 - 5 * ‖w₁₅‖ ^ 2 ≤ 1 - ‖w₁₁‖ ^ 2 - 3 * ‖w₁₃‖ ^ 2 := by
    linarith [sq_nonneg ‖w₁₅‖]
  have hsqrt_le : Real.sqrt (1 - ‖w₁₁‖ ^ 2 - 3 * ‖w₁₃‖ ^ 2 - 5 * ‖w₁₅‖ ^ 2) ≤
      Real.sqrt (1 - ‖w₁₁‖ ^ 2 - 3 * ‖w₁₃‖ ^ 2) := Real.sqrt_le_sqrt hrad
  have hdrop : (1 / Real.sqrt 7) *
        Real.sqrt (1 - ‖w₁₁‖ ^ 2 - 3 * ‖w₁₃‖ ^ 2 - 5 * ‖w₁₅‖ ^ 2) ≤
      (1 / Real.sqrt 7) * Real.sqrt (1 - ‖w₁₁‖ ^ 2 - 3 * ‖w₁₃‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  rw [psiFun_apply]
  have hpow4 : (‖w₁₁‖ ^ 2) ^ 2 = ‖w₁₁‖ ^ 4 := by ring
  linarith [hpow4]

end Papers.arxiv_2311_16178

end
