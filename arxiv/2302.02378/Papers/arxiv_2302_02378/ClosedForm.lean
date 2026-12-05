module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matan Eliashar, Nati Linial, "A note on
   Fermat's Last Theorem for $n=4$", arXiv:2302.02378 (v1), https://arxiv.org/abs/2302.02378v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2302_02378.Sequences

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed-Form Solutions and the Near-FLT($n=4$) Identity $x_n^4 + y_n^4 - 8 = z_n^2$

This module derives the explicit algebraic closed forms over $\mathbb{Q}(\sqrt{577}) \subset
\mathbb{R}$ for the recurrence sequences $(x_n, y_n, z_n)_{n \ge 0}$ of Eliashar and Linial
(`arXiv:2302.02378v1`), expands $x_n^4 + y_n^4 - 8$ and $z_n^2$ in powers of $\lambda_1^n$,
verifies the five matching coefficient identities, and proves the main Diophantine identity
$x_n^4 + y_n^4 - 8 = z_n^2$ for every $n \in \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2302_02378.lambda1`, `lambda2`, `mu1`, `mu2`: characteristic roots
  $24 \pm \sqrt{577}$ and $1153 \pm 48\sqrt{577}$.
- `Papers.arxiv_2302_02378.coeffA`, `coeffB`, `coeffC`, `coeffD`, `coeffE`, `coeffF`,
  `coeffG`: closed-form coefficients in $\mathbb{Q}(\sqrt{577})$.
- `Papers.arxiv_2302_02378.seqX_closed_form`, `seqY_closed_form`, `seqZ_closed_form`:
  explicit Binet-type formulas for $x_n$, $y_n$, and $z_n$.
- `Papers.arxiv_2302_02378.seqX_pow_four_add_seqY_pow_four_sub_eight`, `seqZ_sq_expansion`:
  Laurent-polynomial expansions in $\lambda_1^n$.
- `Papers.arxiv_2302_02378.coeff_eq_one`, `coeff_eq_two`, `coeff_eq_three`, `coeff_eq_four`,
  `coeff_eq_five`: the five coefficient identities matching $x_n^4 + y_n^4 - 8$ with $z_n^2$.
- `Papers.arxiv_2302_02378.seq_satisfies_diophantine`: main theorem asserting
  $x_n^4 + y_n^4 - 8 = z_n^2$ for all $n \in \mathbb{N}$.
- `Papers.arxiv_2302_02378.exists_infinite_near_flt4_solutions`: existence of an infinite
  strictly increasing sequence of positive integer triples $(x_n, y_n, z_n)$ with
  $z_n > x_n^2, y_n^2$ and $x_n^4 + y_n^4 - 8 = z_n^2$.

## Source correspondence

- `main.tex` `\label{eqn:explicit:xy}` (lines 98–104): closed forms for $x_n, y_n$ and root
  properties (`lambda1`, `lambda2`, `coeffA`–`coeffD`, `seqX_closed_form`, `seqY_closed_form`).
- `main.tex` (lines 106–109): expansion of $x_n^4$ and $x_n^4 + y_n^4 - 8$
  (`seqX_pow_four_expansion`, `seqX_pow_four_add_seqY_pow_four_sub_eight`).
- `main.tex` `\label{eqn:explicit:z}` (lines 112–122): closed form for $z_n$, root identities
  $\mu_1 = \lambda_1^2$, $\mu_2 = \lambda_2^2 = \lambda_1^{-2}$, and expansion of $z_n^2$
  (`mu1`, `mu2`, `coeffE`–`coeffG`, `seqZ_closed_form`, `seqZ_sq_expansion`).
- `main.tex` (lines 124–137): the five coefficient equalities (`coeff_eq_one` through
  `coeff_eq_five`).
- `main.tex` `\label{eqn:general}` (lines 81–85, 138): main Diophantine theorem
  (`seq_satisfies_diophantine`, `exists_infinite_near_flt4_solutions`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_02378

private lemma sq_sqrt_577 : Real.sqrt 577 ^ 2 = 577 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt_577_ne_zero : Real.sqrt 577 ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (by norm_num)

/-- Characteristic root $\lambda_1 = 24 + \sqrt{577}$ of $\lambda^2 = 48\lambda + 1$. -/
noncomputable def lambda1 : ℝ :=
  24 + Real.sqrt 577

/-- Characteristic root $\lambda_2 = 24 - \sqrt{577}$ of $\lambda^2 = 48\lambda + 1$. -/
noncomputable def lambda2 : ℝ :=
  24 - Real.sqrt 577

/-- Coefficient $a = 11 + \frac{265}{\sqrt{577}}$ in the closed form of $x_n$. -/
noncomputable def coeffA : ℝ :=
  11 + 265 / Real.sqrt 577

/-- Coefficient $b = 11 - \frac{265}{\sqrt{577}}$ in the closed form of $x_n$. -/
noncomputable def coeffB : ℝ :=
  11 - 265 / Real.sqrt 577

/-- Coefficient $c = \frac{23}{2} + \frac{551}{2\sqrt{577}}$ in the closed form of $y_n$. -/
noncomputable def coeffC : ℝ :=
  23 / 2 + 551 / (2 * Real.sqrt 577)

/-- Coefficient $d = \frac{23}{2} - \frac{551}{2\sqrt{577}}$ in the closed form of $y_n$. -/
noncomputable def coeffD : ℝ :=
  23 / 2 - 551 / (2 * Real.sqrt 577)

/-- Characteristic root $\mu_1 = 1153 + 48\sqrt{577}$ of $\mu^2 = 2306\mu - 1$. -/
noncomputable def mu1 : ℝ :=
  1153 + 48 * Real.sqrt 577

/-- Characteristic root $\mu_2 = 1153 - 48\sqrt{577}$ of $\mu^2 = 2306\mu - 1$. -/
noncomputable def mu2 : ℝ :=
  1153 - 48 * Real.sqrt 577

/-- Coefficient $e = \frac{413661}{1154} + \frac{17221}{1154}\sqrt{577}$ in $z_n$. -/
noncomputable def coeffE : ℝ :=
  413661 / 1154 + 17221 / 1154 * Real.sqrt 577

/-- Coefficient $f = \frac{413661}{1154} - \frac{17221}{1154}\sqrt{577}$ in $z_n$. -/
noncomputable def coeffF : ℝ :=
  413661 / 1154 - 17221 / 1154 * Real.sqrt 577

/-- Alternating-term coefficient $g = \frac{48}{577}$ in the closed form of $z_n$. -/
noncomputable def coeffG : ℝ :=
  48 / 577

theorem lambda1_def : lambda1 = 24 + Real.sqrt 577 := by unfold lambda1; rfl

theorem lambda2_def : lambda2 = 24 - Real.sqrt 577 := by unfold lambda2; rfl

theorem coeffA_def : coeffA = 11 + 265 / Real.sqrt 577 := by unfold coeffA; rfl

theorem coeffB_def : coeffB = 11 - 265 / Real.sqrt 577 := by unfold coeffB; rfl

theorem coeffC_def : coeffC = 23 / 2 + 551 / (2 * Real.sqrt 577) := by unfold coeffC; rfl

theorem coeffD_def : coeffD = 23 / 2 - 551 / (2 * Real.sqrt 577) := by unfold coeffD; rfl

theorem mu1_def : mu1 = 1153 + 48 * Real.sqrt 577 := by unfold mu1; rfl

theorem mu2_def : mu2 = 1153 - 48 * Real.sqrt 577 := by unfold mu2; rfl

theorem coeffE_def : coeffE = 413661 / 1154 + 17221 / 1154 * Real.sqrt 577 := by
  unfold coeffE; rfl

theorem coeffF_def : coeffF = 413661 / 1154 - 17221 / 1154 * Real.sqrt 577 := by
  unfold coeffF; rfl

theorem coeffG_def : coeffG = 48 / 577 := by unfold coeffG; rfl

/-- $\lambda_1$ satisfies $\lambda_1^2 = 48\lambda_1 + 1$. -/
theorem lambda1_sq : lambda1 ^ 2 = 48 * lambda1 + 1 := by
  rw [lambda1_def]
  linear_combination sq_sqrt_577

/-- $\lambda_2$ satisfies $\lambda_2^2 = 48\lambda_2 + 1$. -/
theorem lambda2_sq : lambda2 ^ 2 = 48 * lambda2 + 1 := by
  rw [lambda2_def]
  linear_combination sq_sqrt_577

/-- Sum of roots $\lambda_1 + \lambda_2 = 48$. -/
theorem lambda1_add_lambda2 : lambda1 + lambda2 = 48 := by
  rw [lambda1_def, lambda2_def]
  ring

/-- Product of roots $\lambda_1 \cdot \lambda_2 = -1$. -/
theorem lambda1_mul_lambda2 : lambda1 * lambda2 = -1 := by
  rw [lambda1_def, lambda2_def]
  linear_combination -sq_sqrt_577

/-- Positivity $\lambda_1 > 0$. -/
theorem lambda1_pos : 0 < lambda1 := by
  rw [lambda1_def]
  have h : 0 < Real.sqrt 577 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Non-vanishing $\lambda_1 \neq 0$. -/
theorem lambda1_ne_zero : lambda1 ≠ 0 :=
  lambda1_pos.ne'

/-- Distinctness $\lambda_1 \neq \lambda_2$. -/
theorem lambda1_ne_lambda2 : lambda1 ≠ lambda2 := by
  rw [lambda1_def, lambda2_def]
  intro h
  have h0 : Real.sqrt 577 = 0 := by linarith
  exact sqrt_577_ne_zero h0

/-- Relation $\lambda_2 = -\lambda_1^{-1}$. -/
theorem lambda2_eq_neg_inv : lambda2 = -lambda1⁻¹ := by
  have h := lambda1_mul_lambda2
  have h1 := lambda1_ne_zero
  field_simp
  linarith

/-- Power relation $\lambda_2^n = (-1)^n (\lambda_1^n)^{-1}$. -/
theorem lambda2_pow_eq (n : ℕ) : lambda2 ^ n = (-1 : ℝ) ^ n * (lambda1 ^ n)⁻¹ := by
  rw [lambda2_eq_neg_inv, neg_eq_neg_one_mul, mul_pow, inv_pow]

/-- Even-power relation $\lambda_2^{2n} = (\lambda_1^{2n})^{-1}$. -/
theorem lambda2_pow_two_mul_eq (n : ℕ) : lambda2 ^ (2 * n) = (lambda1 ^ (2 * n))⁻¹ := by
  rw [lambda2_pow_eq, pow_mul (-1 : ℝ) 2 n]
  norm_num

/-- Fourth-power relation $\lambda_2^{4n} = (\lambda_1^{4n})^{-1}$. -/
theorem lambda2_pow_four_mul_eq (n : ℕ) : lambda2 ^ (4 * n) = (lambda1 ^ (4 * n))⁻¹ := by
  rw [lambda2_pow_eq, pow_mul (-1 : ℝ) 4 n]
  norm_num

/-- $\mu_1$ satisfies $\mu_1^2 = 2306\mu_1 - 1$. -/
theorem mu1_sq : mu1 ^ 2 = 2306 * mu1 - 1 := by
  rw [mu1_def]
  linear_combination (2304 : ℝ) * sq_sqrt_577

/-- $\mu_2$ satisfies $\mu_2^2 = 2306\mu_2 - 1$. -/
theorem mu2_sq : mu2 ^ 2 = 2306 * mu2 - 1 := by
  rw [mu2_def]
  linear_combination (2304 : ℝ) * sq_sqrt_577

/-- Sum of roots $\mu_1 + \mu_2 = 2306$. -/
theorem mu1_add_mu2 : mu1 + mu2 = 2306 := by
  rw [mu1_def, mu2_def]
  ring

/-- Product of roots $\mu_1 \cdot \mu_2 = 1$. -/
theorem mu1_mul_mu2 : mu1 * mu2 = 1 := by
  rw [mu1_def, mu2_def]
  linear_combination (-2304 : ℝ) * sq_sqrt_577

/-- Distinctness $\mu_1 \neq \mu_2$. -/
theorem mu1_ne_mu2 : mu1 ≠ mu2 := by
  rw [mu1_def, mu2_def]
  intro h
  have h0 : Real.sqrt 577 = 0 := by linarith
  exact sqrt_577_ne_zero h0

/-- Root squaring identity $\mu_1 = \lambda_1^2$. -/
theorem mu1_eq_lambda1_sq : mu1 = lambda1 ^ 2 := by
  rw [mu1_def, lambda1_def]
  linear_combination -sq_sqrt_577

/-- Root squaring identity $\mu_2 = \lambda_2^2$. -/
theorem mu2_eq_lambda2_sq : mu2 = lambda2 ^ 2 := by
  rw [mu2_def, lambda2_def]
  linear_combination -sq_sqrt_577

/-- Inverse-square root identity $\mu_2 = (\lambda_1^2)^{-1}$. -/
theorem mu2_eq_lambda1_inv_sq : mu2 = (lambda1 ^ 2)⁻¹ := by
  rw [mu2_eq_lambda2_sq, lambda2_eq_neg_inv]
  have h1 := lambda1_ne_zero
  field_simp

/-- Closed-form formula $x_n = a\lambda_1^n + b\lambda_2^n$ for all $n \in \mathbb{N}$. -/
theorem seqX_closed_form (n : ℕ) : (seqX n : ℝ) = coeffA * lambda1 ^ n + coeffB * lambda2 ^ n := by
  have hsol : (LinearRecurrence.orderTwo (lambda1 + lambda2) (lambda1 * lambda2)).IsSolution
      (fun k ↦ (seqX k : ℝ)) := by
    rw [lambda1_add_lambda2, lambda1_mul_lambda2]
    exact isSolution_orderTwo_seqX_real
  rw [LinearRecurrence.eq_div_of_isSolution_orderTwo lambda1_ne_lambda2 hsol n]
  have h0 : (seqX 0 : ℝ) = 22 := by exact_mod_cast seqX_zero
  have h1 : (seqX 1 : ℝ) = 1058 := by exact_mod_cast seqX_one
  have hne : lambda1 - lambda2 ≠ 0 := sub_ne_zero.mpr lambda1_ne_lambda2
  have hs : Real.sqrt 577 ≠ 0 := sqrt_577_ne_zero
  rw [h0, h1, coeffA_def, coeffB_def, lambda1_def, lambda2_def]
  field_simp
  ring

/-- Closed-form formula $y_n = c\lambda_1^n + d\lambda_2^n$ for all $n \in \mathbb{N}$. -/
theorem seqY_closed_form (n : ℕ) : (seqY n : ℝ) = coeffC * lambda1 ^ n + coeffD * lambda2 ^ n := by
  have hsol : (LinearRecurrence.orderTwo (lambda1 + lambda2) (lambda1 * lambda2)).IsSolution
      (fun k ↦ (seqY k : ℝ)) := by
    rw [lambda1_add_lambda2, lambda1_mul_lambda2]
    exact isSolution_orderTwo_seqY_real
  rw [LinearRecurrence.eq_div_of_isSolution_orderTwo lambda1_ne_lambda2 hsol n]
  have h0 : (seqY 0 : ℝ) = 23 := by exact_mod_cast seqY_zero
  have h1 : (seqY 1 : ℝ) = 1103 := by exact_mod_cast seqY_one
  have hne : lambda1 - lambda2 ≠ 0 := sub_ne_zero.mpr lambda1_ne_lambda2
  have hs : Real.sqrt 577 ≠ 0 := sqrt_577_ne_zero
  rw [h0, h1, coeffC_def, coeffD_def, lambda1_def, lambda2_def]
  field_simp
  ring

/-- Closed-form formula $z_n = e\mu_1^n + f\mu_2^n + (-1)^n g$ for all $n \in \mathbb{N}$. -/
theorem seqZ_closed_form (n : ℕ) :
    (seqZ n : ℝ) = coeffE * mu1 ^ n + coeffF * mu2 ^ n + (-1 : ℝ) ^ n * coeffG := by
  have hsol : (LinearRecurrence.orderTwo (mu1 + mu2) (mu1 * mu2)).IsSolution
      (fun k ↦ (seqZ k : ℝ) - (-1 : ℝ) ^ k * coeffG) := by
    rw [mu1_add_mu2, mu1_mul_mu2, coeffG_def]
    exact isSolution_orderTwo_seqZ_shifted_real
  have hbinet := LinearRecurrence.eq_div_of_isSolution_orderTwo mu1_ne_mu2 hsol n
  have h0 : (seqZ 0 : ℝ) = 717 := by exact_mod_cast seqZ_zero
  have h1 : (seqZ 1 : ℝ) = 1653213 := by exact_mod_cast seqZ_one
  have hne : mu1 - mu2 ≠ 0 := sub_ne_zero.mpr mu1_ne_mu2
  have hs : Real.sqrt 577 ≠ 0 := sqrt_577_ne_zero
  have hlin : (seqZ n : ℝ) - (-1 : ℝ) ^ n * coeffG = coeffE * mu1 ^ n + coeffF * mu2 ^ n := by
    rw [hbinet, h0, h1, coeffE_def, coeffF_def, coeffG_def, mu1_def, mu2_def]
    simp only [pow_zero, one_mul, pow_one, neg_one_mul]
    field_simp
    ring_nf
    simp only [sq_sqrt_577]
    ring
  linarith

private lemma sqrt_577_pow_three : Real.sqrt 577 ^ 3 = 577 * Real.sqrt 577 := by
  calc
    Real.sqrt 577 ^ 3 = Real.sqrt 577 ^ 2 * Real.sqrt 577 := by ring
    _ = 577 * Real.sqrt 577 := by rw [sq_sqrt_577]

private lemma sqrt_577_pow_four : Real.sqrt 577 ^ 4 = 577 ^ 2 := by
  calc
    Real.sqrt 577 ^ 4 = (Real.sqrt 577 ^ 2) ^ 2 := by ring
    _ = 577 ^ 2 := by rw [sq_sqrt_577]

private lemma sqrt_577_pow_five : Real.sqrt 577 ^ 5 = 577 ^ 2 * Real.sqrt 577 := by
  calc
    Real.sqrt 577 ^ 5 = Real.sqrt 577 ^ 4 * Real.sqrt 577 := by ring
    _ = 577 ^ 2 * Real.sqrt 577 := by rw [sqrt_577_pow_four]

private lemma sqrt_577_pow_six : Real.sqrt 577 ^ 6 = 577 ^ 3 := by
  calc
    Real.sqrt 577 ^ 6 = (Real.sqrt 577 ^ 2) ^ 3 := by ring
    _ = 577 ^ 3 := by rw [sq_sqrt_577]

private lemma fourth_pow_linear_comb_expansion (p q : ℝ) (n : ℕ) :
    (p * lambda1 ^ n + q * lambda2 ^ n) ^ 4 =
      p ^ 4 * lambda1 ^ (4 * n) + (-1 : ℝ) ^ n * (4 * p ^ 3 * q) * lambda1 ^ (2 * n) +
        6 * p ^ 2 * q ^ 2 + (-1 : ℝ) ^ n * (4 * p * q ^ 3) * (lambda1 ^ (2 * n))⁻¹ +
        q ^ 4 * (lambda1 ^ (4 * n))⁻¹ := by
  have h1 : lambda1 ≠ 0 := lambda1_ne_zero
  have h2 : lambda2 = -lambda1⁻¹ := lambda2_eq_neg_inv
  have hsign2 : (-1 : ℝ) ^ (n * 2) = 1 := by
    rw [mul_comm, pow_mul (-1 : ℝ) 2 n]
    norm_num
  have hsign3 : (-1 : ℝ) ^ (n * 3) = (-1 : ℝ) ^ n := by
    have : n * 3 = n * 2 + n := by ring
    rw [this, pow_add, hsign2, one_mul]
  have hsign4 : (-1 : ℝ) ^ (n * 4) = 1 := by
    rw [mul_comm, pow_mul (-1 : ℝ) 4 n]
    norm_num
  rw [h2, neg_eq_neg_one_mul, mul_pow, inv_pow]
  have hp4 : lambda1 ^ (4 * n) = (lambda1 ^ n) ^ 4 := by rw [← pow_mul]; ring_nf
  have hp2 : lambda1 ^ (2 * n) = (lambda1 ^ n) ^ 2 := by rw [← pow_mul]; ring_nf
  rw [hp4, hp2]
  have hpow_ne : lambda1 ^ n ≠ 0 := pow_ne_zero n h1
  calc
    (p * lambda1 ^ n + q * ((-1 : ℝ) ^ n * (lambda1 ^ n)⁻¹)) ^ 4
      = p ^ 4 * (lambda1 ^ n) ^ 4 +
          4 * p ^ 3 * q * (-1 : ℝ) ^ n * ((lambda1 ^ n) ^ 3 * (lambda1 ^ n)⁻¹) +
          6 * p ^ 2 * q ^ 2 * (-1 : ℝ) ^ (n * 2) * ((lambda1 ^ n) ^ 2 * ((lambda1 ^ n)⁻¹) ^ 2) +
          4 * p * q ^ 3 * (-1 : ℝ) ^ (n * 3) * (lambda1 ^ n * ((lambda1 ^ n)⁻¹) ^ 3) +
          q ^ 4 * (-1 : ℝ) ^ (n * 4) * ((lambda1 ^ n)⁻¹) ^ 4 := by
          ring
    _ = p ^ 4 * (lambda1 ^ n) ^ 4 + (-1 : ℝ) ^ n * (4 * p ^ 3 * q) * (lambda1 ^ n) ^ 2 +
          6 * p ^ 2 * q ^ 2 + (-1 : ℝ) ^ n * (4 * p * q ^ 3) * ((lambda1 ^ n) ^ 2)⁻¹ +
          q ^ 4 * ((lambda1 ^ n) ^ 4)⁻¹ := by
          rw [hsign2, hsign3, hsign4]
          field_simp

/-- Laurent-polynomial expansion of $x_n^4$ in powers of $\lambda_1^n$. -/
theorem seqX_pow_four_expansion (n : ℕ) :
    (seqX n : ℝ) ^ 4 =
      coeffA ^ 4 * lambda1 ^ (4 * n) +
        (-1 : ℝ) ^ n * (4 * coeffA ^ 3 * coeffB) * lambda1 ^ (2 * n) +
        6 * coeffA ^ 2 * coeffB ^ 2 +
        (-1 : ℝ) ^ n * (4 * coeffA * coeffB ^ 3) * (lambda1 ^ (2 * n))⁻¹ +
        coeffB ^ 4 * (lambda1 ^ (4 * n))⁻¹ := by
  rw [seqX_closed_form, fourth_pow_linear_comb_expansion]

/-- Laurent-polynomial expansion of $y_n^4$ in powers of $\lambda_1^n$. -/
theorem seqY_pow_four_expansion (n : ℕ) :
    (seqY n : ℝ) ^ 4 =
      coeffC ^ 4 * lambda1 ^ (4 * n) +
        (-1 : ℝ) ^ n * (4 * coeffC ^ 3 * coeffD) * lambda1 ^ (2 * n) +
        6 * coeffC ^ 2 * coeffD ^ 2 +
        (-1 : ℝ) ^ n * (4 * coeffC * coeffD ^ 3) * (lambda1 ^ (2 * n))⁻¹ +
        coeffD ^ 4 * (lambda1 ^ (4 * n))⁻¹ := by
  rw [seqY_closed_form, fourth_pow_linear_comb_expansion]

/-- Laurent-polynomial expansion of $x_n^4 + y_n^4 - 8$ in powers of $\lambda_1^n$. -/
theorem seqX_pow_four_add_seqY_pow_four_sub_eight (n : ℕ) :
    (seqX n : ℝ) ^ 4 + (seqY n : ℝ) ^ 4 - 8 =
      (coeffA ^ 4 + coeffC ^ 4) * lambda1 ^ (4 * n) +
        (-1 : ℝ) ^ n * (4 * coeffA ^ 3 * coeffB + 4 * coeffC ^ 3 * coeffD) * lambda1 ^ (2 * n) +
        (6 * coeffA ^ 2 * coeffB ^ 2 + 6 * coeffC ^ 2 * coeffD ^ 2 - 8) +
        (-1 : ℝ) ^ n * (4 * coeffA * coeffB ^ 3 + 4 * coeffC * coeffD ^ 3) *
          (lambda1 ^ (2 * n))⁻¹ +
        (coeffB ^ 4 + coeffD ^ 4) * (lambda1 ^ (4 * n))⁻¹ := by
  rw [seqX_pow_four_expansion, seqY_pow_four_expansion]
  ring

/-- Laurent-polynomial expansion of $z_n^2$ in powers of $\lambda_1^n$. -/
theorem seqZ_sq_expansion (n : ℕ) :
    (seqZ n : ℝ) ^ 2 =
      coeffE ^ 2 * lambda1 ^ (4 * n) +
        2 * coeffE * coeffG * (-1 : ℝ) ^ n * lambda1 ^ (2 * n) +
        (2 * coeffE * coeffF + coeffG ^ 2) +
        2 * coeffF * coeffG * (-1 : ℝ) ^ n * (lambda1 ^ (2 * n))⁻¹ +
        coeffF ^ 2 * (lambda1 ^ (4 * n))⁻¹ := by
  rw [seqZ_closed_form, mu1_eq_lambda1_sq, mu2_eq_lambda1_inv_sq]
  have h1 : lambda1 ≠ 0 := lambda1_ne_zero
  have hsign2 : (-1 : ℝ) ^ (n * 2) = 1 := by
    rw [mul_comm, pow_mul (-1 : ℝ) 2 n]
    norm_num
  have hp2 : (lambda1 ^ 2) ^ n = lambda1 ^ (2 * n) := by rw [← pow_mul]
  have hp4 : (lambda1 ^ (2 * n)) ^ 2 = lambda1 ^ (4 * n) := by rw [← pow_mul]; ring_nf
  have hpow2_ne : lambda1 ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) h1
  rw [inv_pow, hp2]
  calc
    (coeffE * lambda1 ^ (2 * n) + coeffF * (lambda1 ^ (2 * n))⁻¹ +
        (-1 : ℝ) ^ n * coeffG) ^ 2
      = coeffE ^ 2 * (lambda1 ^ (2 * n)) ^ 2 +
          2 * coeffE * coeffG * (-1 : ℝ) ^ n * lambda1 ^ (2 * n) +
          (2 * coeffE * coeffF * (lambda1 ^ (2 * n) * (lambda1 ^ (2 * n))⁻¹) +
            (-1 : ℝ) ^ (n * 2) * coeffG ^ 2) +
          2 * coeffF * coeffG * (-1 : ℝ) ^ n * (lambda1 ^ (2 * n))⁻¹ +
          coeffF ^ 2 * ((lambda1 ^ (2 * n)) ^ 2)⁻¹ := by
          ring
    _ = coeffE ^ 2 * lambda1 ^ (4 * n) +
          2 * coeffE * coeffG * (-1 : ℝ) ^ n * lambda1 ^ (2 * n) +
          (2 * coeffE * coeffF + coeffG ^ 2) +
          2 * coeffF * coeffG * (-1 : ℝ) ^ n * (lambda1 ^ (2 * n))⁻¹ +
          coeffF ^ 2 * (lambda1 ^ (4 * n))⁻¹ := by
          rw [hsign2, hp4]
          field_simp

/-- First coefficient identity: $e^2 = a^4 + c^4$. -/
theorem coeff_eq_one : coeffE ^ 2 = coeffA ^ 4 + coeffC ^ 4 := by
  have hs := sqrt_577_ne_zero
  rw [coeffE_def, coeffA_def, coeffC_def]
  field_simp
  ring_nf
  simp only [sq_sqrt_577, sqrt_577_pow_three, sqrt_577_pow_four, sqrt_577_pow_five,
    sqrt_577_pow_six]
  ring

/-- Second coefficient identity: $f^2 = b^4 + d^4$. -/
theorem coeff_eq_two : coeffF ^ 2 = coeffB ^ 4 + coeffD ^ 4 := by
  have hs := sqrt_577_ne_zero
  rw [coeffF_def, coeffB_def, coeffD_def]
  field_simp
  ring_nf
  simp only [sq_sqrt_577, sqrt_577_pow_three, sqrt_577_pow_four, sqrt_577_pow_five,
    sqrt_577_pow_six]
  ring

/-- Third coefficient identity: $2eg = 4a^3b + 4c^3d$. -/
theorem coeff_eq_three :
    2 * coeffE * coeffG = 4 * coeffA ^ 3 * coeffB + 4 * coeffC ^ 3 * coeffD := by
  have hs := sqrt_577_ne_zero
  rw [coeffE_def, coeffG_def, coeffA_def, coeffB_def, coeffC_def, coeffD_def]
  field_simp
  ring_nf
  simp only [sqrt_577_pow_three, sqrt_577_pow_four, sqrt_577_pow_five]
  ring

/-- Fourth coefficient identity: $2fg = 4ab^3 + 4cd^3$. -/
theorem coeff_eq_four :
    2 * coeffF * coeffG = 4 * coeffA * coeffB ^ 3 + 4 * coeffC * coeffD ^ 3 := by
  have hs := sqrt_577_ne_zero
  rw [coeffF_def, coeffG_def, coeffA_def, coeffB_def, coeffC_def, coeffD_def]
  field_simp
  ring_nf
  simp only [sqrt_577_pow_three, sqrt_577_pow_four, sqrt_577_pow_five]
  ring

/-- Fifth coefficient identity: $2ef + g^2 = 6a^2b^2 + 6c^2d^2 - 8$. -/
theorem coeff_eq_five :
    2 * coeffE * coeffF + coeffG ^ 2 =
      6 * coeffA ^ 2 * coeffB ^ 2 + 6 * coeffC ^ 2 * coeffD ^ 2 - 8 := by
  have hs := sqrt_577_ne_zero
  rw [coeffE_def, coeffF_def, coeffG_def, coeffA_def, coeffB_def, coeffC_def, coeffD_def]
  field_simp
  ring_nf
  simp only [sq_sqrt_577, sqrt_577_pow_four, sqrt_577_pow_six]
  ring

/-- Real-valued Diophantine identity $(x_n : \mathbb{R})^4 + (y_n : \mathbb{R})^4 - 8 =
(z_n : \mathbb{R})^2$ for all $n \in \mathbb{N}$. -/
theorem seq_satisfies_diophantine_real (n : ℕ) :
    (seqX n : ℝ) ^ 4 + (seqY n : ℝ) ^ 4 - 8 = (seqZ n : ℝ) ^ 2 := by
  rw [seqX_pow_four_add_seqY_pow_four_sub_eight, seqZ_sq_expansion, ← coeff_eq_one, ← coeff_eq_two,
    ← coeff_eq_three, ← coeff_eq_four, ← coeff_eq_five]
  ring

/-- Main theorem (`Eq. (1)`): for every $n \in \mathbb{N}$, the positive integer triple
$(x_n, y_n, z_n)$ satisfies $x_n^4 + y_n^4 - 8 = z_n^2$. -/
theorem seq_satisfies_diophantine (n : ℕ) : seqX n ^ 4 + seqY n ^ 4 - 8 = seqZ n ^ 2 := by
  exact_mod_cast seq_satisfies_diophantine_real n

/-- Lower bound $x_n \ge 22$ for all $n \in \mathbb{N}$. -/
theorem seqX_ge_22 (n : ℕ) : 22 ≤ seqX n := by
  have hmono : seqX 0 ≤ seqX n := seqX_strictMono.monotone (Nat.zero_le n)
  have h0 : seqX 0 = 22 := seqX_zero
  linarith

/-- Lower bound $y_n \ge 23$ for all $n \in \mathbb{N}$. -/
theorem seqY_ge_23 (n : ℕ) : 23 ≤ seqY n := by
  have hmono : seqY 0 ≤ seqY n := seqY_strictMono.monotone (Nat.zero_le n)
  have h0 : seqY 0 = 23 := seqY_zero
  linarith

/-- For every $n \in \mathbb{N}$, $z_n > x_n^2$, so $(x_n, y_n, z_n)$ lies in the region
$z > x^2, y^2$ where $x^4 + y^4 = z^2$ has no solutions. -/
theorem seqX_sq_lt_seqZ (n : ℕ) : seqX n ^ 2 < seqZ n := by
  have heq := seq_satisfies_diophantine n
  have hy := seqY_ge_23 n
  have hz := seqZ_pos n
  have hy2 : 23 ^ 2 ≤ seqY n ^ 2 := by nlinarith
  have hy4 : 8 < seqY n ^ 4 := by
    have h4 : seqY n ^ 4 = (seqY n ^ 2) ^ 2 := by ring
    nlinarith
  have hsq : (seqX n ^ 2) ^ 2 < seqZ n ^ 2 := by linarith
  nlinarith [sq_nonneg (seqX n)]

/-- For every $n \in \mathbb{N}$, $z_n > y_n^2$. -/
theorem seqY_sq_lt_seqZ (n : ℕ) : seqY n ^ 2 < seqZ n := by
  have heq := seq_satisfies_diophantine n
  have hx := seqX_ge_22 n
  have hz := seqZ_pos n
  have hx2 : 22 ^ 2 ≤ seqX n ^ 2 := by nlinarith
  have hx4 : 8 < seqX n ^ 4 := by
    have h4 : seqX n ^ 4 = (seqX n ^ 2) ^ 2 := by ring
    nlinarith
  have hsq : (seqY n ^ 2) ^ 2 < seqZ n ^ 2 := by linarith
  nlinarith [sq_nonneg (seqY n)]

/-- Bundled main result: there exist strictly increasing sequences $(x_n, y_n, z_n)_{n \ge 0}$
of positive integers satisfying $z_n > x_n^2$, $z_n > y_n^2$, and $x_n^4 + y_n^4 - 8 = z_n^2$
for every $n \in \mathbb{N}$. -/
theorem exists_infinite_near_flt4_solutions :
    ∃ x y z : ℕ → ℤ,
      StrictMono x ∧ StrictMono y ∧ StrictMono z ∧
      ∀ n : ℕ, 0 < x n ∧ 0 < y n ∧ 0 < z n ∧
        x n ^ 2 < z n ∧ y n ^ 2 < z n ∧ x n ^ 4 + y n ^ 4 - 8 = z n ^ 2 :=
  ⟨seqX, seqY, seqZ, seqX_strictMono, seqY_strictMono, seqZ_strictMono, fun n ↦
    ⟨seqX_pos n, seqY_pos n, seqZ_pos n, seqX_sq_lt_seqZ n, seqY_sq_lt_seqZ n,
      seq_satisfies_diophantine n⟩⟩

end Papers.arxiv_2302_02378
