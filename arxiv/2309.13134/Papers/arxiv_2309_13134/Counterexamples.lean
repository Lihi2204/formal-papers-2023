module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomi Tanabe, Nawapan Wattanawanichkul, "An
   Alternative Approach to Computing $\beta(2k+1)$", arXiv:2309.13134,
   https://arxiv.org/abs/2309.13134. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13134.BetaEven
public import Papers.arxiv_2309_13134.DirichletBeta
public import Papers.arxiv_2309_13134.EulerProperties

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Formal Counterexamples to Statement Discrepancies in `arXiv:2309.13134v1`

This module provides machine-checked counterexamples on canonical carriers for the three
statement discrepancies in Tanabe and Wattanawanichkul (`arXiv:2309.13134v1`) documented in
`README.md#formalization-notes`:

1. **Theorem 2 sign discrepancy (`\label{thm:beta_even}`, Eq. `\label{eq:thm_beta_even}`)**:
   `paperBetaEvenRHS k` models the literal right-hand side of Theorem 2 in `arXiv:2309.13134v1`,
   $\frac{(-1)^{k-1} \pi^{2k}}{2 (2k - 1)!} \int_0^{1/2} E_{2k-1}(t)\sec(\pi t)\,\mathrm{d}t$.
   We prove `paperBetaEvenRHS_eq_neg_dirichletBetaReal` (`paperBetaEvenRHS k = -dirichletBetaReal
   (2 * k)` for all $1 \le k$), `dirichletBetaReal_two_pos` ($0 < \beta_{\mathbb{R}}(2)$),
   `paperBetaEvenRHS_one_lt_zero` (`paperBetaEvenRHS 1 < 0`), and
   `paperBetaEvenRHS_ne_dirichletBetaReal` (`paperBetaEvenRHS 1 ≠ dirichletBetaReal 2`).
2. **Proposition 1 `(1.4)` endpoint vanishing at $k = 0$**:
   Proposition 1 `(1.4)` in `arXiv:2309.13134v1` asserts $E_{2k}(1) = E_{2k}(0) = 0$ for all
   $k \in \mathbb{Z}_{\ge 0}$, whereas at $k = 0$ we prove `eulerFun_zero_one : eulerFun 0 1 = 1`,
   `eulerFun_zero_zero : eulerFun 0 0 = 1`, and `not_forall_eulerFun_two_mul_eq_zero`.
3. **Definition 2 (`|t| = \pi`) and Definition 1 (`|t| = \pi / 2`) boundary divergence**:
   Definition 2 in `arXiv:2309.13134v1` states $\sum_{k=0}^\infty E_k(x) \frac{t^k}{k!} =
   \frac{2 e^{x t}}{e^t + 1}$ for $|t| \le \pi$ (and Definition 1 omits the radius bound). Because
   $\frac{2 e^{x z}}{e^z + 1}$ has simple poles at $z = \pm i \pi$ on $|z| = \pi$, we prove
   `not_summable_eulerFun_mul_pi_pow_div_factorial` and
   `not_summable_eulerFun_mul_neg_pi_pow_div_factorial` for every $x \in \mathbb{R}$, and deduce
   `not_summable_eulerNumber_mul_pi_div_two_pow_div_factorial` and
   `not_summable_eulerNumber_mul_neg_pi_div_two_pow_div_factorial` at $|t| = \pi / 2$.

## Main declarations

- `paperBetaEvenRHS`, `paperBetaEvenRHS_eq_neg_dirichletBetaReal`, `dirichletBetaReal_two_pos`,
  `paperBetaEvenRHS_one_lt_zero`, `paperBetaEvenRHS_ne_dirichletBetaReal`: sign disproof for
  Theorem 2 at $k = 1$
- `eulerFun_zero_one`, `eulerFun_zero_zero`, `not_forall_eulerFun_two_mul_eq_zero`: disproof of
  Proposition 1 `(1.4)` at $k = 0$
- `not_summable_eulerFun_mul_pi_pow_div_factorial`,
  `not_summable_eulerFun_mul_neg_pi_pow_div_factorial`: divergence of the Euler polynomial
  generating series at $t = \pm \pi$ for every $x \in \mathbb{R}$
- `not_summable_eulerNumber_mul_pi_div_two_pow_div_factorial`,
  `not_summable_eulerNumber_mul_neg_pi_div_two_pow_div_factorial`: divergence of the Euler number
  generating series at $t = \pm \pi / 2$

## Source correspondence

- `main.tex`, Theorem 2 (`\label{thm:beta_even}`, Eq.
  `\label{eq:thm_beta_even}`): `paperBetaEvenRHS`, `paperBetaEvenRHS_ne_dirichletBetaReal`
- `main.tex`, Proposition 1 (`\label{props:Euler}`, item
  `\label{prop:eval2k}`): `eulerFun_zero_one`, `eulerFun_zero_zero`,
  `not_forall_eulerFun_two_mul_eq_zero`
- `main.tex`, Definitions 1 and 2: `not_summable_eulerFun_mul_pi_pow_div_factorial`,
  `not_summable_eulerNumber_mul_pi_div_two_pow_div_factorial`

## Formalization Notes

All declarations in this module formalize counterexamples to the unamended statements in
`arXiv:2309.13134v1`; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2309_13134

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

/-- Literal right-hand side of Theorem 2 in `arXiv:2309.13134v1`,
featuring $(-1)^{k - 1}$ in place of $(-1)^k$. -/
noncomputable def paperBetaEvenRHS (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k - 1) * Real.pi ^ (2 * k) / (2 * ((2 * k - 1).factorial : ℝ)) *
    ∫ t in (0 : ℝ)..(1 / 2), eulerFun (2 * k - 1) t * (Real.cos (Real.pi * t))⁻¹

/-- Definitional formula for `paperBetaEvenRHS`. -/
theorem paperBetaEvenRHS_def (k : ℕ) :
    paperBetaEvenRHS k =
      (-1 : ℝ) ^ (k - 1) * Real.pi ^ (2 * k) / (2 * ((2 * k - 1).factorial : ℝ)) *
        ∫ t in (0 : ℝ)..(1 / 2), eulerFun (2 * k - 1) t * (Real.cos (Real.pi * t))⁻¹ :=
  rfl

/-- For every positive integer $1 \le k$, `paperBetaEvenRHS k = -dirichletBetaReal (2 * k)`. -/
theorem paperBetaEvenRHS_eq_neg_dirichletBetaReal {k : ℕ} (hk : 1 ≤ k) :
    paperBetaEvenRHS k = -dirichletBetaReal (2 * k) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [paperBetaEvenRHS_def, dirichletBetaReal_two_mul hk, Nat.succ_sub_one,
    pow_succ (-1 : ℝ) k']
  ring

/-- Positivity of $\beta_{\mathbb{R}}(2)$: $0 < \beta_{\mathbb{R}}(2)$. -/
theorem dirichletBetaReal_two_pos : 0 < dirichletBetaReal 2 := by
  have h2 := dirichletBetaReal_two_mul (le_refl 1)
  rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, mul_one, pow_one, show (2 : ℕ) - 1 = 1 by decide,
    Nat.factorial_one, Nat.cast_one] at h2
  have hint_pos :
      0 < ∫ t in (0 : ℝ)..(1 / 2), -(eulerFun 1 t * (Real.cos (Real.pi * t))⁻¹) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_eulerFun_mul_cos_inv (le_refl 1)).neg ?_ (by norm_num)
    intro t ht
    rw [eulerFun_one t]
    have hcos : 0 < Real.cos (Real.pi * t) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos, ht.2]⟩
    have hnum : t - 1 / 2 < 0 := sub_neg.mpr ht.2
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hnum (inv_pos.mpr hcos))
  rw [intervalIntegral.integral_neg] at hint_pos
  have hint_neg :
      (∫ t in (0 : ℝ)..(1 / 2), eulerFun 1 t * (Real.cos (Real.pi * t))⁻¹) < 0 :=
    neg_pos.mp hint_pos
  have hpre : -1 * Real.pi ^ 2 / (2 * 1) < 0 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith [sq_pos_of_pos hpi]
  rw [h2]
  exact mul_pos_of_neg_of_neg hpre hint_neg

/-- Counterexample to the sign in Theorem 2 at $k = 1$:
`paperBetaEvenRHS 1 < 0`. -/
theorem paperBetaEvenRHS_one_lt_zero : paperBetaEvenRHS 1 < 0 := by
  rw [paperBetaEvenRHS_eq_neg_dirichletBetaReal (le_refl 1),
    show ((1 : ℕ) : ℝ) = 1 by norm_num, mul_one]
  exact neg_neg_of_pos dirichletBetaReal_two_pos

/-- Counterexample to Theorem 2 at $k = 1$:
`paperBetaEvenRHS 1 ≠ dirichletBetaReal 2`. -/
theorem paperBetaEvenRHS_ne_dirichletBetaReal :
    paperBetaEvenRHS 1 ≠ dirichletBetaReal 2 := by
  linarith [paperBetaEvenRHS_one_lt_zero, dirichletBetaReal_two_pos]

/-- Counterexample to Proposition 1 `(1.4)` at $k = 0$, $x = 1$: $E_0(1) = 1 \ne 0$. -/
theorem eulerFun_zero_one : eulerFun 0 1 = 1 :=
  eulerFun_zero 1

/-- Counterexample to Proposition 1 `(1.4)` at $k = 0$, $x = 0$: $E_0(0) = 1 \ne 0$. -/
theorem eulerFun_zero_zero : eulerFun 0 0 = 1 :=
  eulerFun_zero 0

/-- Formal disproof of the unamended Proposition 1 `(1.4)` claiming $E_{2k}(1) = E_{2k}(0) = 0$
for all $k \in \mathbb{N}$. -/
theorem not_forall_eulerFun_two_mul_eq_zero :
    ¬ ∀ k : ℕ, eulerFun (2 * k) 1 = 0 ∧ eulerFun (2 * k) 0 = 0 := by
  intro h
  have h0 := (h 0).1
  rw [mul_zero, eulerFun_zero_one] at h0
  exact one_ne_zero h0

private lemma not_summable_eulerFun_mul_pi_abs (x : ℝ) :
    ¬ Summable (fun k : ℕ ↦ |eulerFun k x| * Real.pi ^ k / (k.factorial : ℝ)) := by
  intro hsum
  set C : ℝ := ∑' k : ℕ, |eulerFun k x| * Real.pi ^ k / (k.factorial : ℝ)
  have hC_nonneg : 0 ≤ C :=
    tsum_nonneg fun k ↦ by positivity
  have hden_pos : 0 < Real.pi * (C + 1) + 2 := by positivity [Real.pi_pos]
  set r : ℝ := Real.pi * (1 - 1 / (Real.pi * (C + 1) + 2))
  have hr_pos : 0 < r := by
    have h1 : 1 / (Real.pi * (C + 1) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by nlinarith [Real.pi_pos])
    exact mul_pos Real.pi_pos (by linarith)
  have hr_lt : r < Real.pi := by
    have h1 : 0 < 1 / (Real.pi * (C + 1) + 2) := one_div_pos.mpr hden_pos
    nlinarith [Real.pi_pos]
  have hsub_eq : Real.pi - r = Real.pi / (Real.pi * (C + 1) + 2) := by
    dsimp [r]
    field_simp [hden_pos.ne']
    ring
  set z : ℂ := (r : ℂ) * Complex.I
  have hz_norm : ‖z‖ < Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Complex.norm_I, mul_one]
    exact hr_lt
  have hgen := hasSum_eulerFunC_generating (x : ℂ) hz_norm
  have hterm_norm : ∀ k : ℕ,
      ‖eulerFunC k (x : ℂ) * z ^ k / (k.factorial : ℂ)‖ ≤
        |eulerFun k x| * Real.pi ^ k / (k.factorial : ℝ) := by
    intro k
    rw [← ofReal_eulerFun k x, norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast]
    have hzn : ‖z‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Complex.norm_I, mul_one]
    rw [hzn]
    refine div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr_lt.le k) (abs_nonneg _))
      (Nat.cast_nonneg _)
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖eulerFunC k (x : ℂ) * z ^ k / (k.factorial : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm hsum
  have htsum_le :
      ‖2 * Complex.exp ((x : ℂ) * z) / (Complex.exp z + 1)‖ ≤ C := by
    rw [← hgen.tsum_eq]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm_norm hsum)
  have hnum_norm : ‖2 * Complex.exp ((x : ℂ) * z)‖ = 2 := by
    have harg : (x : ℂ) * z = (((x * r : ℝ) : ℂ) * Complex.I) := by
      dsimp [z]
      push_cast
      ring
    rw [norm_mul, Complex.norm_ofNat, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hden_le : ‖Complex.exp z + 1‖ ≤ Real.pi - r := by
    let g : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
    have hg : ∀ t ∈ Icc r Real.pi,
        HasDerivWithinAt g (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) (Icc r Real.pi) t := by
      intro t _
      have hd : HasDerivAt g (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) (1 * Complex.I) t :=
          (Complex.ofRealCLM.hasDerivAt).mul_const Complex.I
        refine h1.cexp.congr_deriv ?_
        simp only [one_mul]
        ring
      exact hd.hasDerivWithinAt
    have hbound : ∀ t ∈ Ico r Real.pi, ‖Complex.I * Complex.exp ((t : ℂ) * Complex.I)‖ ≤ 1 := by
      intro t _
      rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hg hbound Real.pi
      (right_mem_Icc.mpr hr_lt.le)
    have hg_pi : g Real.pi = -1 := by
      dsimp [g]
      exact Complex.exp_pi_mul_I
    have hg_r : g r = Complex.exp z := rfl
    rw [hg_pi, hg_r, one_mul, ← norm_neg, neg_sub] at hmvt
    simpa [sub_eq_add_neg] using hmvt
  have hden_pos' : 0 < ‖Complex.exp z + 1‖ := by
    rw [norm_pos_iff]
    intro h0
    have him := congrArg Complex.im h0
    have hexp : Complex.exp z = Real.cos r + Real.sin r * Complex.I := by
      dsimp [z]
      simpa using Complex.exp_ofReal_mul_I r
    rw [Complex.add_im, Complex.one_im, add_zero, hexp, Complex.zero_im] at him
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
    have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr_pos hr_lt
    linarith
  have hlow : 2 / (Real.pi - r) ≤ C := by
    have hdiv : 2 / (Real.pi - r) ≤ 2 / ‖Complex.exp z + 1‖ :=
      div_le_div_of_nonneg_left zero_le_two hden_pos' hden_le
    rw [norm_div, hnum_norm] at htsum_le
    exact hdiv.trans htsum_le
  have hcalc : 2 / (Real.pi - r) = 2 * (C + 1) + 4 / Real.pi := by
    rw [hsub_eq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hden_pos.ne']
    ring
  have h4pi : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
  linarith

/-- Divergence of the Euler polynomial generating series at $t = \pi$ (erratum in Definition 2
`\label{def:Eulerpoly}` of `arXiv:2309.13134v1`, which states convergence for $|t| \le \pi$):
for every $x \in \mathbb{R}$, $\sum_{k=0}^\infty E_k(x) \frac{\pi^k}{k!}$ is not summable. -/
theorem not_summable_eulerFun_mul_pi_pow_div_factorial (x : ℝ) :
    ¬ Summable (fun k : ℕ ↦ eulerFun k x * Real.pi ^ k / (k.factorial : ℝ)) := by
  intro hsum
  apply not_summable_eulerFun_mul_pi_abs x
  refine hsum.abs.congr fun k ↦ ?_
  simp only [abs_div, abs_mul, abs_pow, abs_of_pos Real.pi_pos, Nat.abs_cast]

/-- Divergence of the Euler polynomial generating series at $t = -\pi$ for every $x \in \mathbb{R}$:
$\sum_{k=0}^\infty E_k(x) \frac{(-\pi)^k}{k!}$ is not summable. -/
theorem not_summable_eulerFun_mul_neg_pi_pow_div_factorial (x : ℝ) :
    ¬ Summable (fun k : ℕ ↦ eulerFun k x * (-Real.pi) ^ k / (k.factorial : ℝ)) := by
  intro hsum
  apply not_summable_eulerFun_mul_pi_abs x
  refine hsum.abs.congr fun k ↦ ?_
  simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos Real.pi_pos, Nat.abs_cast]

/-- Divergence of the Euler number generating series at $t = \pi / 2$ (Definition 1
`\label{def:Eulernumber}`): $\sum_{k=0}^\infty E_k \frac{(\pi / 2)^k}{k!}$ is not summable. -/
theorem not_summable_eulerNumber_mul_pi_div_two_pow_div_factorial :
    ¬ Summable (fun k : ℕ ↦ (eulerNumber k : ℝ) * (Real.pi / 2) ^ k / (k.factorial : ℝ)) := by
  intro hsum
  apply not_summable_eulerFun_mul_pi_pow_div_factorial (1 / 2)
  refine hsum.congr fun k ↦ ?_
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  rw [eulerNumber_eq k, div_pow]
  field_simp [h2k]

/-- Divergence of the Euler number generating series at $t = -\pi / 2$ (Definition 1
`\label{def:Eulernumber}`): $\sum_{k=0}^\infty E_k \frac{(-\pi / 2)^k}{k!}$ is not summable. -/
theorem not_summable_eulerNumber_mul_neg_pi_div_two_pow_div_factorial :
    ¬ Summable (fun k : ℕ ↦ (eulerNumber k : ℝ) * (-(Real.pi / 2)) ^ k / (k.factorial : ℝ)) := by
  intro hsum
  apply not_summable_eulerFun_mul_neg_pi_pow_div_factorial (1 / 2)
  refine hsum.congr fun k ↦ ?_
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  rw [eulerNumber_eq k, show -(Real.pi / 2) = (-Real.pi) / 2 by ring, div_pow]
  field_simp [h2k]

end Papers.arxiv_2309_13134
