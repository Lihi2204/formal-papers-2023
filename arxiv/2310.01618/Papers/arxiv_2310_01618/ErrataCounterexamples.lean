module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zappala, Daniel Levine, Sizhuang
   He, Syed Rizvi, Sacha Levy, David van Dijk, "Operator Learning Meets Numerical Analysis:
   Improving Neural Networks through Iterative Methods", arXiv:2310.01618 (v1),
   https://arxiv.org/abs/2310.01618. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01618.TransformerIteration

/-!
# Sharpness and Errata Counterexamples for Operator and Neural Iterations

This module collects compiling Lean 4 counterexamples on genuine Banach-space and discretized
matrix carriers backing every entry in `README.md#formalization-notes` for Emanuele Zappala,
Daniel Levine, Sizhuang He, Syed Rizvi, Sacha Levy, and David van Dijk, *Operator Learning Meets
Numerical Analysis: Improving Neural Networks through Iterative Methods* (`arXiv:2310.01618v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2310.01618».banach_caccioppoli_strict_rate_counterexample_fixedPoint`: on `ℝ` with
  contractive `T(x) = (1 / 2) * x` (`k = 1 / 2`) initialized at the fixed point `u₀ = 0`, both the
  a priori and a posteriori strict `<` error bounds fail (`0 < 0` is false).
* `Papers.«arxiv-2310.01618».banach_caccioppoli_strict_rate_counterexample_nonzero_init`: even away
  from the fixed point (`u₀ = 1 ≠ 0`), the linear contraction `T(x) = (1 / 2) * x` on `ℝ` (`k =
  1 / 2 ∈ (0, 1)`) attains exact equality `‖T^[n] u₀ - u‖ = k^n / (1 - k) * ‖u₀ - T u₀‖` and
  `‖T^[n] u₀ - u‖ = k / (1 - k) * ‖T^[n - 1] u₀ - T^[n] u₀‖` for every `n ≥ 1`, refuting strict
  `<`.
* `Papers.«arxiv-2310.01618».picardIterate_step_missing_lambda_counterexample`: on `ℝ` with the
  continuous contraction `T(x) = (1 / 4) * x + 1` (`k = 1 / 4 > 0`), `lam = 2 ≠ 0`
  (`|lam| * k = 1 / 2 < 1`), and `f = 0`, for every `n : ℕ` (and in particular every `n > 1`) we
  have `‖y_{n+1} - y_n‖ = 2 * (1 / 2)^n > (1 / 2)^n = |lam|^n * k^n * ‖T(y₀)‖`, illustrating the
  omitted factor `|lam|` in the intermediate step inequality `main.tex:190` (while
  `thm:iteration_method`, `cor:existence`, and `cor:uniform` themselves hold unconditionally).

## Source correspondence

* `thm:Banach_Caccioppoli`, `eqn:BC_rate1`, `eqn:BC_rate2` (`main.tex:221-227`) →
  `banach_caccioppoli_strict_rate_counterexample_fixedPoint`,
  `banach_caccioppoli_strict_rate_counterexample_nonzero_init`
* Intermediate Picard step display (`main.tex:184-191`) →
  `picardIterate_step_missing_lambda_counterexample`
* Unbounded-initialization divergence on discretized `[0, 1]` grids for `subsec:Transformers`
  (`main.tex:701, 720-725`) → `transformer_unbounded_init_counterexample` (in
  `TransformerIteration.lean`)

## Formalization notes

See `README.md#formalization-notes` for full mathematical context and repaired statements.
-/

public section

namespace Papers.arxiv_2310_01618

/-- Linear contraction `x ↦ (1 / 2) * x` on the real Banach space `ℝ`. -/
noncomputable def halfLinearContraction (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x

/-- Unapplied definitional equality for `halfLinearContraction`. -/
theorem halfLinearContraction_def : halfLinearContraction = fun x : ℝ ↦ (1 / 2 : ℝ) * x := by
  rfl

/-- Evaluation of `halfLinearContraction` at `x`. -/
@[simp, grind =]
theorem halfLinearContraction_apply (x : ℝ) : halfLinearContraction x = (1 / 2 : ℝ) * x := by
  rfl

/-- Closed-form `n`-th iterate `halfLinearContraction^[n] x = (1 / 2)^n * x`. -/
theorem halfLinearContraction_iterate (n : ℕ) (x : ℝ) :
    halfLinearContraction^[n] x = (1 / 2 : ℝ) ^ n * x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, halfLinearContraction_apply, ih, pow_succ]
    ring

/-- `halfLinearContraction` is `(1 / 2)`-contractive on `ℝ` (`0 < 1 / 2 < 1`). -/
theorem halfLinearContraction_norm_sub_le (x y : ℝ) :
    ‖halfLinearContraction x - halfLinearContraction y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
  rw [halfLinearContraction_apply, halfLinearContraction_apply, ← mul_sub, norm_mul,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Counterexample to strict `<` in the Banach–Caccioppoli a priori and a posteriori error bounds
at the fixed point `u₀ = u = 0`: on the Banach space `ℝ`, `halfLinearContraction` is contractive
with constant `k = 1 / 2 ∈ (0, 1)`, yet at `u₀ = 0` both strict inequalities reduce to `0 < 0` and
fail for every `n ≥ 1`. -/
theorem banach_caccioppoli_strict_rate_counterexample_fixedPoint :
    (0 : ℝ) < 1 / 2 ∧
    (1 / 2 : ℝ) < 1 ∧
    (∀ x y : ℝ, ‖halfLinearContraction x - halfLinearContraction y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) ∧
    halfLinearContraction 0 = 0 ∧
    (∀ n : ℕ,
      ¬ (‖halfLinearContraction^[n] 0 - 0‖ <
        (1 / 2 : ℝ) ^ n / (1 - 1 / 2) * ‖(0 : ℝ) - halfLinearContraction^[1] 0‖)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ¬ (‖halfLinearContraction^[n] 0 - 0‖ <
        (1 / 2 : ℝ) / (1 - 1 / 2) *
          ‖halfLinearContraction^[n - 1] 0 - halfLinearContraction^[n] 0‖)) := by
  refine ⟨by norm_num, by norm_num, halfLinearContraction_norm_sub_le, by simp, ?_, ?_⟩
  · intro n
    simp [halfLinearContraction_iterate]
  · intro n _
    simp [halfLinearContraction_iterate]

/-- Counterexample to strict `<` in the Banach–Caccioppoli a priori and a posteriori error bounds
for nonzero initializations `u₀ ≠ u`: on `ℝ` with `halfLinearContraction` (`k = 1 / 2 ∈ (0, 1)`),
unique fixed point `u = 0`, and `u₀ = 1 ≠ 0`, both the a priori and a posteriori bounds hold with
exact equality `‖u_n - u‖ = (1 / 2)^n` for every `n ≥ 1`, so strict `<` fails for every `n ≥ 1`. -/
theorem banach_caccioppoli_strict_rate_counterexample_nonzero_init :
    (0 : ℝ) < 1 / 2 ∧
    (1 / 2 : ℝ) < 1 ∧
    (∀ x y : ℝ, ‖halfLinearContraction x - halfLinearContraction y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) ∧
    halfLinearContraction 0 = 0 ∧
    (1 : ℝ) ≠ 0 ∧
    (∀ n : ℕ,
      ‖halfLinearContraction^[n] 1 - 0‖ =
        (1 / 2 : ℝ) ^ n / (1 - 1 / 2) * ‖(1 : ℝ) - halfLinearContraction^[1] 1‖ ∧
      ¬ (‖halfLinearContraction^[n] 1 - 0‖ <
        (1 / 2 : ℝ) ^ n / (1 - 1 / 2) * ‖(1 : ℝ) - halfLinearContraction^[1] 1‖)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ‖halfLinearContraction^[n] 1 - 0‖ =
        (1 / 2 : ℝ) / (1 - 1 / 2) *
          ‖halfLinearContraction^[n - 1] 1 - halfLinearContraction^[n] 1‖ ∧
      ¬ (‖halfLinearContraction^[n] 1 - 0‖ <
        (1 / 2 : ℝ) / (1 - 1 / 2) *
          ‖halfLinearContraction^[n - 1] 1 - halfLinearContraction^[n] 1‖)) := by
  refine ⟨by norm_num, by norm_num, halfLinearContraction_norm_sub_le, by simp, one_ne_zero,
    ?_, ?_⟩
  · intro n
    have heq :
        ‖halfLinearContraction^[n] 1 - 0‖ =
          (1 / 2 : ℝ) ^ n / (1 - 1 / 2) * ‖(1 : ℝ) - halfLinearContraction^[1] 1‖ := by
      rw [halfLinearContraction_iterate, mul_one, sub_zero, Real.norm_eq_abs,
        abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n), Function.iterate_one,
        halfLinearContraction_apply]
      norm_num
    exact ⟨heq, by rw [heq]; exact lt_irrefl _⟩
  · intro n hn
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn) with ⟨m, rfl⟩
    have heq :
        ‖halfLinearContraction^[m + 1] 1 - 0‖ =
          (1 / 2 : ℝ) / (1 - 1 / 2) *
            ‖halfLinearContraction^[m + 1 - 1] 1 - halfLinearContraction^[m + 1] 1‖ := by
      rw [Nat.add_sub_cancel, halfLinearContraction_iterate, halfLinearContraction_iterate,
        mul_one, mul_one, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (m + 1))]
      have hdiff : (1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]
        ring
      rw [hdiff, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (m + 1))]
      ring
    exact ⟨heq, by rw [heq]; exact lt_irrefl _⟩

/-- Continuous affine `(1 / 4)`-contraction `x ↦ (1 / 4) * x + 1` on `ℝ`. -/
noncomputable def quarterAffineContraction (x : ℝ) : ℝ :=
  (1 / 4 : ℝ) * x + 1

/-- Unapplied definitional equality for `quarterAffineContraction`. -/
theorem quarterAffineContraction_def :
    quarterAffineContraction = fun x : ℝ ↦ (1 / 4 : ℝ) * x + 1 := by
  rfl

/-- Evaluation of `quarterAffineContraction` at `x`. -/
@[simp, grind =]
theorem quarterAffineContraction_apply (x : ℝ) :
    quarterAffineContraction x = (1 / 4 : ℝ) * x + 1 := by
  rfl

/-- `quarterAffineContraction` is `(1 / 4)`-Lipschitz on `ℝ`. -/
theorem quarterAffineContraction_norm_sub_le (x y : ℝ) :
    ‖quarterAffineContraction x - quarterAffineContraction y‖ ≤ (1 / 4 : ℝ) * ‖x - y‖ := by
  rw [quarterAffineContraction_apply, quarterAffineContraction_apply, add_sub_add_right_eq_sub,
    ← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]

private lemma picardIterate_quarterAffine_step (n : ℕ) :
    picardIterate quarterAffineContraction 2 0 (n + 1) -
      picardIterate quarterAffineContraction 2 0 n = 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    simp only [picardIterate_succ, quarterAffineContraction_apply, smul_eq_mul, add_zero] at ih ⊢
    calc
      2 * (1 / 4 * (2 * (1 / 4 * picardIterate quarterAffineContraction 2 0 n + 1)) + 1) -
          2 * (1 / 4 * picardIterate quarterAffineContraction 2 0 n + 1)
        = (1 / 2 : ℝ) *
            (2 * (1 / 4 * picardIterate quarterAffineContraction 2 0 n + 1) -
              picardIterate quarterAffineContraction 2 0 n) := by ring
      _ = (1 / 2 : ℝ) * (2 * (1 / 2 : ℝ) ^ n) := by rw [ih]
      _ = 2 * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

/-- Counterexample showing the necessity of the extra `|lam|` factor in the Picard step bound
`‖y_{n+1} - y_n‖ ≤ (|lam| * k)^n * (|lam| * ‖T f‖)`: for the continuous `(1 / 4)`-Lipschitz
operator `quarterAffineContraction` (`k = 1 / 4 > 0`), `lam = 2 ≠ 0` (`|lam| * k = 1 / 2 < 1`),
and `f = 0`, we have `‖y_{n+1} - y_n‖ = 2 * (1 / 2)^n > (1 / 2)^n = |lam|^n * k^n * ‖T(y₀)‖` for
every `n : ℕ` (and in particular for every `n > 1`). -/
theorem picardIterate_step_missing_lambda_counterexample :
    Continuous quarterAffineContraction ∧
    (0 : ℝ) < 1 / 4 ∧
    (∀ x y : ℝ, ‖quarterAffineContraction x - quarterAffineContraction y‖ ≤ (1 / 4 : ℝ) * ‖x - y‖) ∧
    (2 : ℝ) ≠ 0 ∧
    |(2 : ℝ)| * (1 / 4 : ℝ) < 1 ∧
    (∀ n : ℕ,
      ¬ (‖picardIterate quarterAffineContraction 2 0 (n + 1) -
          picardIterate quarterAffineContraction 2 0 n‖ ≤
        |(2 : ℝ)| ^ n * (1 / 4 : ℝ) ^ n *
          ‖quarterAffineContraction (picardIterate quarterAffineContraction 2 0 0)‖)) ∧
    (∀ n : ℕ, 1 < n →
      ¬ (‖picardIterate quarterAffineContraction 2 0 (n + 1) -
          picardIterate quarterAffineContraction 2 0 n‖ ≤
        |(2 : ℝ)| ^ n * (1 / 4 : ℝ) ^ n *
          ‖quarterAffineContraction (picardIterate quarterAffineContraction 2 0 0)‖)) := by
  have hcont : Continuous quarterAffineContraction := by
    rw [quarterAffineContraction_def]
    fun_prop
  have hrefute : ∀ n : ℕ,
      ¬ (‖picardIterate quarterAffineContraction 2 0 (n + 1) -
          picardIterate quarterAffineContraction 2 0 n‖ ≤
        |(2 : ℝ)| ^ n * (1 / 4 : ℝ) ^ n *
          ‖quarterAffineContraction (picardIterate quarterAffineContraction 2 0 0)‖) := by
    intro n
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n
    have hstep := picardIterate_quarterAffine_step n
    have hlhs :
        ‖picardIterate quarterAffineContraction 2 0 (n + 1) -
            picardIterate quarterAffineContraction 2 0 n‖ = 2 * (1 / 2 : ℝ) ^ n := by
      rw [hstep, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hrhs :
        |(2 : ℝ)| ^ n * (1 / 4 : ℝ) ^ n *
            ‖quarterAffineContraction (picardIterate quarterAffineContraction 2 0 0)‖ =
          (1 / 2 : ℝ) ^ n := by
      rw [picardIterate_zero, quarterAffineContraction_apply, mul_zero, zero_add, norm_one,
        mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_pow]
      norm_num
    rw [hlhs, hrhs]
    linarith
  exact ⟨hcont, by norm_num, quarterAffineContraction_norm_sub_le, by norm_num, by norm_num,
    hrefute, fun n _ ↦ hrefute n⟩

end Papers.arxiv_2310_01618
