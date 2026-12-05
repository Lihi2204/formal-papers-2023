module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. R. Mane, "Factorial moments of the Poisson distribution of order k", arXiv:2311.15184 (v1),
https://arxiv.org/abs/2311.15184. Original paper copyright (c) 2023 S. R. Mane, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Probability.Distributions.PoissonOrder.WeightedSum

/-!
# Factorial Moment Generating Function of the Poisson Distribution of Order k

This module formalizes the factorial moment generating function (FMGF) derivation of the factorial
moments of the Poisson distribution of order `k` from S. R. Mane,
*Factorial moments of the Poisson distribution of order k* (`arXiv:2311.15184v1`,
`main.tex`, lines 352–428).

Specifically, we define the two-parameter real FMGF
`poissonOrderFMGF k lam t = exp (-k * lam) * exp (lam * ∑ j ∈ Icc 1 k, t ^ j)`, establish its
smoothness and normalization at `t = 1`, identify it with the probability-generating function of
`poissonOrderMeasure k r`, express all falling-factorial moments of `poissonOrderMeasure k r` as
iterated derivatives of `poissonOrderFMGF k r` at `1`, and compute the closed first, second, and
third derivatives together with the resulting binomial-coefficient and expanded polynomial formulas
for the first three factorial moments and their low-order specializations at `k = 1` and `k = 2`.

## Main declarations

- **Factorial moment generating function and PGF bridge**:
  - `Papers.arxiv_2311_15184.poissonOrderFMGF`,
    `Papers.arxiv_2311_15184.poissonOrderFMGF_def`,
    `Papers.arxiv_2311_15184.poissonOrderFMGF_one`,
    `Papers.arxiv_2311_15184.contDiff_poissonOrderFMGF`.
  - `Papers.arxiv_2311_15184.pgf_poissonOrderMeasure_eq_poissonOrderFMGF`,
    `Papers.arxiv_2311_15184.factorialMoment_poissonOrderMeasure_eq_iteratedDeriv_fmgf`.
- **First derivative and first factorial moment**:
  - `Papers.arxiv_2311_15184.deriv_poissonOrderFMGF`,
    `Papers.arxiv_2311_15184.deriv_pgf_poissonOrderMeasure`,
    `Papers.arxiv_2311_15184.deriv_poissonOrderFMGF_one_eq_sum`,
    `Papers.arxiv_2311_15184.deriv_poissonOrderFMGF_one`,
    `Papers.arxiv_2311_15184.factorialMoment_one_poissonOrderMeasure_eq_choose`.
- **Second derivative and second factorial moment**:
  - `Papers.arxiv_2311_15184.iteratedDeriv_two_poissonOrderFMGF`,
    `Papers.arxiv_2311_15184.iteratedDeriv_two_pgf_poissonOrderMeasure`,
    `Papers.arxiv_2311_15184.iteratedDeriv_two_poissonOrderFMGF_one_eq_choose`,
    `Papers.arxiv_2311_15184.iteratedDeriv_two_poissonOrderFMGF_one`,
    `Papers.arxiv_2311_15184.factorialMoment_two_poissonOrderMeasure_eq_choose`,
    `Papers.arxiv_2311_15184.factorialMoment_two_poissonOrderMeasure`.
- **Third derivative, third factorial moment, and low-order vanishing specializations**:
  - `Papers.arxiv_2311_15184.iteratedDeriv_three_poissonOrderFMGF`,
    `Papers.arxiv_2311_15184.iteratedDeriv_three_pgf_poissonOrderMeasure`,
    `Papers.arxiv_2311_15184.iteratedDeriv_three_poissonOrderFMGF_one_eq_choose`,
    `Papers.arxiv_2311_15184.iteratedDeriv_three_poissonOrderFMGF_one`,
    `Papers.arxiv_2311_15184.factorialMoment_three_poissonOrderMeasure_eq_choose`,
    `Papers.arxiv_2311_15184.factorialMoment_three_poissonOrderMeasure`,
    `Papers.arxiv_2311_15184.factorialMoment_three_poissonOrderMeasure_one_eq`,
    `Papers.arxiv_2311_15184.factorialMoment_three_poissonOrderMeasure_two_eq`.

## Source correspondence

Source file: `main.tex` (`arXiv:2311.15184v1`, lines 352–428)

- `\label{qe:Poisson_orderk_FMGF}` and iterated-derivative formula at `t = 1` (lines 352–363):
  `Papers.arxiv_2311_15184.poissonOrderFMGF`,
  `Papers.arxiv_2311_15184.poissonOrderFMGF_def`,
  `Papers.arxiv_2311_15184.poissonOrderFMGF_one`,
  `Papers.arxiv_2311_15184.contDiff_poissonOrderFMGF`,
  `Papers.arxiv_2311_15184.pgf_poissonOrderMeasure_eq_poissonOrderFMGF`,
  `Papers.arxiv_2311_15184.factorialMoment_poissonOrderMeasure_eq_iteratedDeriv_fmgf`.
- Enumerated items 1–2 (first derivative and first factorial moment, lines 365–374):
  `Papers.arxiv_2311_15184.deriv_poissonOrderFMGF`,
  `Papers.arxiv_2311_15184.deriv_pgf_poissonOrderMeasure`,
  `Papers.arxiv_2311_15184.deriv_poissonOrderFMGF_one_eq_sum`,
  `Papers.arxiv_2311_15184.deriv_poissonOrderFMGF_one`,
  `Papers.arxiv_2311_15184.factorialMoment_one_poissonOrderMeasure_eq_choose`.
- Enumerated items 3–4 (second derivative and second factorial moment, lines 375–395):
  `Papers.arxiv_2311_15184.iteratedDeriv_two_poissonOrderFMGF`,
  `Papers.arxiv_2311_15184.iteratedDeriv_two_pgf_poissonOrderMeasure`,
  `Papers.arxiv_2311_15184.iteratedDeriv_two_poissonOrderFMGF_one_eq_choose`,
  `Papers.arxiv_2311_15184.iteratedDeriv_two_poissonOrderFMGF_one`,
  `Papers.arxiv_2311_15184.factorialMoment_two_poissonOrderMeasure_eq_choose`,
  `Papers.arxiv_2311_15184.factorialMoment_two_poissonOrderMeasure`.
- Enumerated items 5–6 (third derivative, third factorial moment, and `k = 1, 2` vanishing remarks,
  lines 397–427):
  `Papers.arxiv_2311_15184.iteratedDeriv_three_poissonOrderFMGF`,
  `Papers.arxiv_2311_15184.iteratedDeriv_three_pgf_poissonOrderMeasure`,
  `Papers.arxiv_2311_15184.iteratedDeriv_three_poissonOrderFMGF_one_eq_choose`,
  `Papers.arxiv_2311_15184.iteratedDeriv_three_poissonOrderFMGF_one`,
  `Papers.arxiv_2311_15184.factorialMoment_three_poissonOrderMeasure_eq_choose`,
  `Papers.arxiv_2311_15184.factorialMoment_three_poissonOrderMeasure`,
  `Papers.arxiv_2311_15184.factorialMoment_three_poissonOrderMeasure_one_eq`,
  `Papers.arxiv_2311_15184.factorialMoment_three_poissonOrderMeasure_two_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2311_15184

open ProbabilityTheory
open scoped ContDiff NNReal Nat

/-! ### Factorial moment generating function and PGF bridge -/

/-- The factorial moment generating function (FMGF) of the Poisson distribution of order `k` with
rate parameter `lam : ℝ` at `t : ℝ`:
`M(t) = exp (-k * lam) * exp (lam * ∑ j ∈ Icc 1 k, t ^ j)`. -/
noncomputable def poissonOrderFMGF (k : ℕ) (lam t : ℝ) : ℝ :=
  Real.exp (- (k : ℝ) * lam) * Real.exp (lam * ∑ j ∈ Finset.Icc 1 k, t ^ j)

/-- Unfolding definition of `Papers.arxiv_2311_15184.poissonOrderFMGF`. -/
theorem poissonOrderFMGF_def (k : ℕ) (lam t : ℝ) :
    poissonOrderFMGF k lam t =
      Real.exp (- (k : ℝ) * lam) * Real.exp (lam * ∑ j ∈ Finset.Icc 1 k, t ^ j) :=
  rfl

/-- Normalization of `poissonOrderFMGF k lam` at `t = 1`: `poissonOrderFMGF k lam 1 = 1`. -/
@[simp, grind =]
theorem poissonOrderFMGF_one (k : ℕ) (lam : ℝ) :
    poissonOrderFMGF k lam 1 = 1 := by
  rw [poissonOrderFMGF_def, ← Real.exp_add]
  have hcard : (Finset.Icc 1 k).card = k := by
    rw [Nat.card_Icc]
    omega
  simp only [one_pow, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
  ring_nf
  exact Real.exp_zero

/-- For every order `k : ℕ` and parameter `lam : ℝ`, `poissonOrderFMGF k lam` is `C^∞` smooth on
`ℝ`. -/
theorem contDiff_poissonOrderFMGF (k : ℕ) (lam : ℝ) :
    ContDiff ℝ ∞ (poissonOrderFMGF k lam) := by
  unfold poissonOrderFMGF
  fun_prop

/-- For every `k : ℕ`, rate `r : ℝ≥0`, and `t : ℝ`, the probability-generating function of
`poissonOrderMeasure k r` coincides with `poissonOrderFMGF k (r : ℝ) t`. -/
theorem pgf_poissonOrderMeasure_eq_poissonOrderFMGF (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    TauCeti.Probability.pgf id (poissonOrderMeasure k r) t = poissonOrderFMGF k (r : ℝ) t := by
  rw [pgf_poissonOrderMeasure_eq_exp_mul_exp, poissonOrderFMGF_def]

private lemma pgf_poissonOrderMeasure_eq_poissonOrderFMGF_fn (k : ℕ) (r : ℝ≥0) :
    TauCeti.Probability.pgf id (poissonOrderMeasure k r) = poissonOrderFMGF k (r : ℝ) :=
  funext (pgf_poissonOrderMeasure_eq_poissonOrderFMGF k r)

/-- The `n`-th falling-factorial moment of `poissonOrderMeasure k r` equals the `n`-th derivative
of `poissonOrderFMGF k (r : ℝ)` evaluated at `t = 1`. -/
theorem factorialMoment_poissonOrderMeasure_eq_iteratedDeriv_fmgf (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) n (poissonOrderMeasure k r) =
      iteratedDeriv n (poissonOrderFMGF k (r : ℝ)) 1 := by
  rw [factorialMoment_poissonOrderMeasure_eq_iteratedDeriv_pgf_one,
    pgf_poissonOrderMeasure_eq_poissonOrderFMGF_fn]

/-! ### Auxiliary polynomial sums and binomial-coefficient identities -/

private def fmgfPoly₀ (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, t ^ j

private def fmgfPoly₁ (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * t ^ (j - 1)

private def fmgfPoly₂ (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 k, (Nat.choose j 2 : ℝ) * t ^ (j - 2)

private def fmgfPoly₃ (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 k, (Nat.choose j 3 : ℝ) * t ^ (j - 3)

private lemma hasDerivAt_fmgfPoly₀ (k : ℕ) (t : ℝ) :
    HasDerivAt (fmgfPoly₀ k) (fmgfPoly₁ k t) t :=
  HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_pow j t

private lemma hasDerivAt_fmgfPoly₁ (k : ℕ) (t : ℝ) :
    HasDerivAt (fmgfPoly₁ k) ((2 ! : ℝ) * fmgfPoly₂ k t) t := by
  have hsum : HasDerivAt (fmgfPoly₁ k)
      (∑ j ∈ Finset.Icc 1 k, (j : ℝ) * (((j - 1 : ℕ) : ℝ) * t ^ (j - 1 - 1))) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pow (j - 1) t).const_mul (j : ℝ)
  convert hsum using 1
  have hsub : ∑ j ∈ Finset.Icc 2 k, (2 ! : ℝ) * ((Nat.choose j 2 : ℝ) * t ^ (j - 2)) =
      ∑ j ∈ Finset.Icc 1 k, (2 ! : ℝ) * ((Nat.choose j 2 : ℝ) * t ^ (j - 2)) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left one_le_two) fun j hj hj2 ↦ ?_
    have hlt : j < 2 := by
      rw [Finset.mem_Icc] at hj hj2
      omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [fmgfPoly₂, Finset.mul_sum, hsub]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnat : 2 ! * Nat.choose j 2 = j * (j - 1) := by
    calc
      2 ! * Nat.choose j 2 = Nat.choose j 2 * 2 := mul_comm _ _
      _ = Nat.choose j 1 * (j - 1) := Nat.choose_succ_right_eq j 1
      _ = j * (j - 1) := by rw [Nat.choose_one_right]
  have hcast : (2 ! : ℝ) * (Nat.choose j 2 : ℝ) = (j : ℝ) * ((j - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.sub_sub, ← mul_assoc, hcast, mul_assoc]

private lemma hasDerivAt_fmgfPoly₂ (k : ℕ) (t : ℝ) :
    HasDerivAt (fmgfPoly₂ k) (3 * fmgfPoly₃ k t) t := by
  have hsum : HasDerivAt (fmgfPoly₂ k)
      (∑ j ∈ Finset.Icc 2 k, (Nat.choose j 2 : ℝ) * (((j - 2 : ℕ) : ℝ) * t ^ (j - 2 - 1))) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pow (j - 2) t).const_mul (Nat.choose j 2 : ℝ)
  convert hsum using 1
  rw [fmgfPoly₃, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnat : 3 * Nat.choose j 3 = Nat.choose j 2 * (j - 2) := by
    rw [mul_comm, Nat.choose_succ_right_eq]
  have hcast : (3 : ℝ) * (Nat.choose j 3 : ℝ) = (Nat.choose j 2 : ℝ) * ((j - 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.sub_sub, ← mul_assoc, hcast, mul_assoc]

private lemma hasDerivAt_poissonOrderFMGF (k : ℕ) (lam t : ℝ) :
    HasDerivAt (poissonOrderFMGF k lam) (lam * poissonOrderFMGF k lam t * fmgfPoly₁ k t) t := by
  have h : HasDerivAt (poissonOrderFMGF k lam)
      (Real.exp (- (k : ℝ) * lam) * (Real.exp (lam * fmgfPoly₀ k t) * (lam * fmgfPoly₁ k t))) t :=
    (((hasDerivAt_fmgfPoly₀ k t).const_mul lam).exp).const_mul (Real.exp (- (k : ℝ) * lam))
  have hderiv : lam * poissonOrderFMGF k lam t * fmgfPoly₁ k t =
      Real.exp (- (k : ℝ) * lam) * (Real.exp (lam * fmgfPoly₀ k t) * (lam * fmgfPoly₁ k t)) := by
    rw [poissonOrderFMGF_def, fmgfPoly₀]
    ring
  rwa [hderiv]

private lemma fmgfPoly₁_one (k : ℕ) :
    fmgfPoly₁ k 1 = (Nat.choose (k + 1) 2 : ℝ) := by
  rw [fmgfPoly₁]
  simp only [one_pow, mul_one]
  have hsum : ∑ j ∈ Finset.Icc 1 k, j = Nat.choose (k + 1) 2 := by
    simpa only [Nat.choose_one_right] using Nat.sum_Icc_choose k 1
  rw [← Nat.cast_sum, hsum]

private lemma fmgfPoly₂_one (k : ℕ) :
    fmgfPoly₂ k 1 = (Nat.choose (k + 1) 3 : ℝ) := by
  rw [fmgfPoly₂]
  simp only [one_pow, mul_one]
  exact_mod_cast Nat.sum_Icc_choose k 2

private lemma fmgfPoly₃_one (k : ℕ) :
    fmgfPoly₃ k 1 = (Nat.choose (k + 1) 4 : ℝ) := by
  rw [fmgfPoly₃]
  simp only [one_pow, mul_one]
  have hsub : ∑ j ∈ Finset.Icc 3 k, (Nat.choose j 3 : ℝ) =
      ∑ j ∈ Finset.Icc 2 k, (Nat.choose j 3 : ℝ) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by decide)) fun j hj hj3 ↦ ?_
    have hlt : j < 3 := by
      rw [Finset.mem_Icc] at hj hj3
      omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [← hsub]
  exact_mod_cast Nat.sum_Icc_choose k 3

private lemma cast_choose_succ_two (k : ℕ) :
    (Nat.choose (k + 1) 2 : ℝ) = (k * (k + 1) : ℝ) / 2 := by
  rw [Nat.cast_choose_two]
  push_cast
  ring

private lemma cast_choose_succ_three (k : ℕ) :
    (Nat.choose (k + 1) 3 : ℝ) = ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) / 6 := by
  rw [eq_div_iff (by norm_num : (6 : ℝ) ≠ 0)]
  have hnat : 3 ! * Nat.choose (k + 1) 3 = (k + 1).descFactorial 3 :=
    (Nat.descFactorial_eq_factorial_mul_choose (k + 1) 3).symm
  have hcast : (6 : ℝ) * (Nat.choose (k + 1) 3 : ℝ) = (((k + 1).descFactorial 3 : ℕ) : ℝ) := by
    simpa [Nat.factorial] using (congrArg (Nat.cast : ℕ → ℝ) hnat)
  rw [mul_comm, hcast]
  rcases k with _ | k
  · simp
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.add_sub_cancel]
    push_cast
    ring

private lemma cast_choose_succ_four (k : ℕ) :
    (Nat.choose (k + 1) 4 : ℝ) =
      ((k : ℝ) - 2) * ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) / 24 := by
  rw [eq_div_iff (by norm_num : (24 : ℝ) ≠ 0)]
  have hnat : 4 ! * Nat.choose (k + 1) 4 = (k + 1).descFactorial 4 :=
    (Nat.descFactorial_eq_factorial_mul_choose (k + 1) 4).symm
  have hcast : (24 : ℝ) * (Nat.choose (k + 1) 4 : ℝ) = (((k + 1).descFactorial 4 : ℕ) : ℝ) := by
    simpa [Nat.factorial] using (congrArg (Nat.cast : ℕ → ℝ) hnat)
  rw [mul_comm, hcast]
  rcases k with _ | _ | k
  · simp
  · simp
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.add_sub_cancel]
    push_cast
    ring

/-! ### First derivative and first factorial moment -/

/-- First derivative of `poissonOrderFMGF k lam` at `t : ℝ`. -/
theorem deriv_poissonOrderFMGF (k : ℕ) (lam t : ℝ) :
    deriv (poissonOrderFMGF k lam) t =
      lam * Real.exp (- (k : ℝ) * lam) * Real.exp (lam * ∑ j ∈ Finset.Icc 1 k, t ^ j) *
        ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * t ^ (j - 1) := by
  rw [(hasDerivAt_poissonOrderFMGF k lam t).deriv, poissonOrderFMGF_def, fmgfPoly₁]
  ring

/-- First derivative of the probability-generating function of `poissonOrderMeasure k r` at
`t : ℝ`. -/
theorem deriv_pgf_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    deriv (TauCeti.Probability.pgf id (poissonOrderMeasure k r)) t =
      (r : ℝ) * Real.exp (- (k : ℝ) * (r : ℝ)) *
        Real.exp ((r : ℝ) * ∑ j ∈ Finset.Icc 1 k, t ^ j) *
        ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * t ^ (j - 1) := by
  rw [pgf_poissonOrderMeasure_eq_poissonOrderFMGF_fn, deriv_poissonOrderFMGF]

/-- Evaluation of the first derivative of `poissonOrderFMGF k lam` at `t = 1` as
`lam * ∑ j ∈ Icc 1 k, j`. -/
theorem deriv_poissonOrderFMGF_one_eq_sum (k : ℕ) (lam : ℝ) :
    deriv (poissonOrderFMGF k lam) 1 = lam * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) := by
  rw [(hasDerivAt_poissonOrderFMGF k lam 1).deriv, poissonOrderFMGF_one, mul_one, fmgfPoly₁]
  simp

/-- Closed binomial-coefficient evaluation of the first derivative of `poissonOrderFMGF k lam` at
`t = 1`: `deriv (poissonOrderFMGF k lam) 1 = Nat.choose (k + 1) 2 * lam`. -/
theorem deriv_poissonOrderFMGF_one (k : ℕ) (lam : ℝ) :
    deriv (poissonOrderFMGF k lam) 1 = (Nat.choose (k + 1) 2 : ℝ) * lam := by
  rw [(hasDerivAt_poissonOrderFMGF k lam 1).deriv, poissonOrderFMGF_one, mul_one, fmgfPoly₁_one,
    mul_comm]

/-- First falling-factorial moment of `poissonOrderMeasure k r` in binomial-coefficient form:
`factorialMoment (fun m : ℕ ↦ (m : ℝ)) 1 (poissonOrderMeasure k r) = Nat.choose (k + 1) 2 * r`. -/
theorem factorialMoment_one_poissonOrderMeasure_eq_choose (k : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 1 (poissonOrderMeasure k r) =
      (Nat.choose (k + 1) 2 : ℝ) * (r : ℝ) := by
  rw [factorialMoment_poissonOrderMeasure_eq_iteratedDeriv_fmgf, iteratedDeriv_one,
    deriv_poissonOrderFMGF_one]

/-! ### Second derivative and second factorial moment -/

private lemma hasDerivAt_deriv_poissonOrderFMGF (k : ℕ) (lam t : ℝ) :
    HasDerivAt (deriv (poissonOrderFMGF k lam))
      (lam * poissonOrderFMGF k lam t *
        (lam * (fmgfPoly₁ k t) ^ 2 + (2 ! : ℝ) * fmgfPoly₂ k t)) t := by
  have hfn : deriv (poissonOrderFMGF k lam) =
      fun s ↦ (lam * poissonOrderFMGF k lam s) * fmgfPoly₁ k s :=
    funext fun s ↦ (hasDerivAt_poissonOrderFMGF k lam s).deriv
  rw [hfn]
  have h := ((hasDerivAt_poissonOrderFMGF k lam t).const_mul lam).mul (hasDerivAt_fmgfPoly₁ k t)
  convert h using 1
  ring

/-- Second derivative of `poissonOrderFMGF k lam` at `t : ℝ`. -/
theorem iteratedDeriv_two_poissonOrderFMGF (k : ℕ) (lam t : ℝ) :
    iteratedDeriv 2 (poissonOrderFMGF k lam) t =
      lam * Real.exp (- (k : ℝ) * lam) * Real.exp (lam * ∑ j ∈ Finset.Icc 1 k, t ^ j) *
        (lam * (∑ j ∈ Finset.Icc 1 k, (j : ℝ) * t ^ (j - 1)) ^ 2 +
          (2 ! : ℝ) * ∑ j ∈ Finset.Icc 2 k, (Nat.choose j 2 : ℝ) * t ^ (j - 2)) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hasDerivAt_deriv_poissonOrderFMGF k lam t).deriv, poissonOrderFMGF_def, fmgfPoly₁, fmgfPoly₂]
  ring

/-- Second derivative of the probability-generating function of `poissonOrderMeasure k r` at
`t : ℝ`. -/
theorem iteratedDeriv_two_pgf_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    iteratedDeriv 2 (TauCeti.Probability.pgf id (poissonOrderMeasure k r)) t =
      (r : ℝ) * Real.exp (- (k : ℝ) * (r : ℝ)) *
        Real.exp ((r : ℝ) * ∑ j ∈ Finset.Icc 1 k, t ^ j) *
        ((r : ℝ) * (∑ j ∈ Finset.Icc 1 k, (j : ℝ) * t ^ (j - 1)) ^ 2 +
          (2 ! : ℝ) * ∑ j ∈ Finset.Icc 2 k, (Nat.choose j 2 : ℝ) * t ^ (j - 2)) := by
  rw [pgf_poissonOrderMeasure_eq_poissonOrderFMGF_fn, iteratedDeriv_two_poissonOrderFMGF]

/-- Binomial-coefficient evaluation of the second derivative of `poissonOrderFMGF k lam` at
`t = 1`. -/
theorem iteratedDeriv_two_poissonOrderFMGF_one_eq_choose (k : ℕ) (lam : ℝ) :
    iteratedDeriv 2 (poissonOrderFMGF k lam) 1 =
      lam ^ 2 * (Nat.choose (k + 1) 2 : ℝ) ^ 2 +
        (2 ! : ℝ) * lam * (Nat.choose (k + 1) 3 : ℝ) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hasDerivAt_deriv_poissonOrderFMGF k lam 1).deriv, poissonOrderFMGF_one, fmgfPoly₁_one,
    fmgfPoly₂_one]
  ring

/-- Expanded polynomial evaluation of the second derivative of `poissonOrderFMGF k lam` at
`t = 1`. -/
theorem iteratedDeriv_two_poissonOrderFMGF_one (k : ℕ) (lam : ℝ) :
    iteratedDeriv 2 (poissonOrderFMGF k lam) 1 =
      ((k * (k + 1) : ℝ) / 2) ^ 2 * lam ^ 2 +
        ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) / 3 * lam := by
  have h2 : (2 ! : ℝ) = 2 := by norm_num
  rw [iteratedDeriv_two_poissonOrderFMGF_one_eq_choose, cast_choose_succ_two,
    cast_choose_succ_three, h2]
  ring

/-- Second falling-factorial moment of `poissonOrderMeasure k r` in binomial-coefficient form. -/
theorem factorialMoment_two_poissonOrderMeasure_eq_choose (k : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 2 (poissonOrderMeasure k r) =
      (r : ℝ) ^ 2 * (Nat.choose (k + 1) 2 : ℝ) ^ 2 +
        (2 ! : ℝ) * (r : ℝ) * (Nat.choose (k + 1) 3 : ℝ) := by
  rw [factorialMoment_poissonOrderMeasure_eq_iteratedDeriv_fmgf,
    iteratedDeriv_two_poissonOrderFMGF_one_eq_choose]

/-- Expanded polynomial formula for the second falling-factorial moment of
`poissonOrderMeasure k r`. -/
theorem factorialMoment_two_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 2 (poissonOrderMeasure k r) =
      ((k * (k + 1) : ℝ) / 2) ^ 2 * (r : ℝ) ^ 2 +
        ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) / 3 * (r : ℝ) := by
  rw [factorialMoment_poissonOrderMeasure_eq_iteratedDeriv_fmgf,
    iteratedDeriv_two_poissonOrderFMGF_one]

/-! ### Third derivative, third factorial moment, and low-order vanishing specializations -/

private lemma hasDerivAt_iteratedDeriv_two_poissonOrderFMGF (k : ℕ) (lam t : ℝ) :
    HasDerivAt (iteratedDeriv 2 (poissonOrderFMGF k lam))
      (lam * poissonOrderFMGF k lam t *
        (lam ^ 2 * (fmgfPoly₁ k t) ^ 3 +
          3 * (2 ! : ℝ) * lam * fmgfPoly₂ k t * fmgfPoly₁ k t +
          (3 ! : ℝ) * fmgfPoly₃ k t)) t := by
  have hfn : iteratedDeriv 2 (poissonOrderFMGF k lam) =
      fun s ↦ (lam * poissonOrderFMGF k lam s) *
        (lam * (fmgfPoly₁ k s) ^ 2 + (2 ! : ℝ) * fmgfPoly₂ k s) := by
    ext s
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      (hasDerivAt_deriv_poissonOrderFMGF k lam s).deriv]
  rw [hfn]
  have hsq : HasDerivAt (fun s ↦ lam * (fmgfPoly₁ k s) ^ 2)
      (lam * ((2 : ℕ) * (fmgfPoly₁ k t) ^ (2 - 1) * ((2 ! : ℝ) * fmgfPoly₂ k t))) t :=
    ((hasDerivAt_fmgfPoly₁ k t).pow 2).const_mul lam
  have hbr : HasDerivAt (fun s ↦ lam * (fmgfPoly₁ k s) ^ 2 + (2 ! : ℝ) * fmgfPoly₂ k s)
      (lam * ((2 : ℕ) * (fmgfPoly₁ k t) ^ (2 - 1) * ((2 ! : ℝ) * fmgfPoly₂ k t)) +
        (2 ! : ℝ) * (3 * fmgfPoly₃ k t)) t :=
    hsq.add ((hasDerivAt_fmgfPoly₂ k t).const_mul (2 ! : ℝ))
  have h := ((hasDerivAt_poissonOrderFMGF k lam t).const_mul lam).mul hbr
  have h3 : (3 ! : ℝ) = 3 * (2 ! : ℝ) := by norm_num
  convert h using 1
  rw [h3]
  push_cast
  ring

/-- Third derivative of `poissonOrderFMGF k lam` at `t : ℝ`. -/
theorem iteratedDeriv_three_poissonOrderFMGF (k : ℕ) (lam t : ℝ) :
    iteratedDeriv 3 (poissonOrderFMGF k lam) t =
      lam * Real.exp (- (k : ℝ) * lam) * Real.exp (lam * ∑ j ∈ Finset.Icc 1 k, t ^ j) *
        (lam ^ 2 * (∑ j ∈ Finset.Icc 1 k, (j : ℝ) * t ^ (j - 1)) ^ 3 +
          3 * (2 ! : ℝ) * lam *
            (∑ j ∈ Finset.Icc 2 k, (Nat.choose j 2 : ℝ) * t ^ (j - 2)) *
            (∑ j ∈ Finset.Icc 1 k, (j : ℝ) * t ^ (j - 1)) +
          (3 ! : ℝ) * ∑ j ∈ Finset.Icc 2 k, (Nat.choose j 3 : ℝ) * t ^ (j - 3)) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
    (hasDerivAt_iteratedDeriv_two_poissonOrderFMGF k lam t).deriv, poissonOrderFMGF_def, fmgfPoly₁,
    fmgfPoly₂, fmgfPoly₃]
  ring

/-- Third derivative of the probability-generating function of `poissonOrderMeasure k r` at
`t : ℝ`. -/
theorem iteratedDeriv_three_pgf_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    iteratedDeriv 3 (TauCeti.Probability.pgf id (poissonOrderMeasure k r)) t =
      (r : ℝ) * Real.exp (- (k : ℝ) * (r : ℝ)) *
        Real.exp ((r : ℝ) * ∑ j ∈ Finset.Icc 1 k, t ^ j) *
        ((r : ℝ) ^ 2 * (∑ j ∈ Finset.Icc 1 k, (j : ℝ) * t ^ (j - 1)) ^ 3 +
          3 * (2 ! : ℝ) * (r : ℝ) *
            (∑ j ∈ Finset.Icc 2 k, (Nat.choose j 2 : ℝ) * t ^ (j - 2)) *
            (∑ j ∈ Finset.Icc 1 k, (j : ℝ) * t ^ (j - 1)) +
          (3 ! : ℝ) * ∑ j ∈ Finset.Icc 2 k, (Nat.choose j 3 : ℝ) * t ^ (j - 3)) := by
  rw [pgf_poissonOrderMeasure_eq_poissonOrderFMGF_fn, iteratedDeriv_three_poissonOrderFMGF]

/-- Binomial-coefficient evaluation of the third derivative of `poissonOrderFMGF k lam` at
`t = 1`. -/
theorem iteratedDeriv_three_poissonOrderFMGF_one_eq_choose (k : ℕ) (lam : ℝ) :
    iteratedDeriv 3 (poissonOrderFMGF k lam) 1 =
      lam ^ 3 * (Nat.choose (k + 1) 2 : ℝ) ^ 3 +
        6 * lam ^ 2 * (Nat.choose (k + 1) 2 : ℝ) * (Nat.choose (k + 1) 3 : ℝ) +
        (3 ! : ℝ) * lam * (Nat.choose (k + 1) 4 : ℝ) := by
  have h2 : (2 ! : ℝ) = 2 := by norm_num
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
    (hasDerivAt_iteratedDeriv_two_poissonOrderFMGF k lam 1).deriv, poissonOrderFMGF_one,
    fmgfPoly₁_one, fmgfPoly₂_one, fmgfPoly₃_one, h2]
  ring

/-- Expanded polynomial evaluation of the third derivative of `poissonOrderFMGF k lam` at
`t = 1`. -/
theorem iteratedDeriv_three_poissonOrderFMGF_one (k : ℕ) (lam : ℝ) :
    iteratedDeriv 3 (poissonOrderFMGF k lam) 1 =
      ((k * (k + 1) : ℝ) / 2) ^ 3 * lam ^ 3 +
        2 * ((k * (k + 1) : ℝ) / 2) ^ 2 * ((k : ℝ) - 1) * lam ^ 2 +
        ((k : ℝ) - 2) * ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) / 4 * lam := by
  have h3 : (3 ! : ℝ) = 6 := by norm_num
  rw [iteratedDeriv_three_poissonOrderFMGF_one_eq_choose, cast_choose_succ_two,
    cast_choose_succ_three, cast_choose_succ_four, h3]
  ring

/-- Third falling-factorial moment of `poissonOrderMeasure k r` in binomial-coefficient form. -/
theorem factorialMoment_three_poissonOrderMeasure_eq_choose (k : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 3 (poissonOrderMeasure k r) =
      (r : ℝ) ^ 3 * (Nat.choose (k + 1) 2 : ℝ) ^ 3 +
        6 * (r : ℝ) ^ 2 * (Nat.choose (k + 1) 2 : ℝ) * (Nat.choose (k + 1) 3 : ℝ) +
        (3 ! : ℝ) * (r : ℝ) * (Nat.choose (k + 1) 4 : ℝ) := by
  rw [factorialMoment_poissonOrderMeasure_eq_iteratedDeriv_fmgf,
    iteratedDeriv_three_poissonOrderFMGF_one_eq_choose]

/-- Expanded polynomial formula for the third falling-factorial moment of
`poissonOrderMeasure k r`. -/
theorem factorialMoment_three_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 3 (poissonOrderMeasure k r) =
      ((k * (k + 1) : ℝ) / 2) ^ 3 * (r : ℝ) ^ 3 +
        2 * ((k * (k + 1) : ℝ) / 2) ^ 2 * ((k : ℝ) - 1) * (r : ℝ) ^ 2 +
        ((k : ℝ) - 2) * ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) / 4 * (r : ℝ) := by
  rw [factorialMoment_poissonOrderMeasure_eq_iteratedDeriv_fmgf,
    iteratedDeriv_three_poissonOrderFMGF_one]

/-- At order `k = 1`, the quadratic and linear terms in the third falling-factorial moment vanish,
reducing to `(r : ℝ) ^ 3`. -/
theorem factorialMoment_three_poissonOrderMeasure_one_eq (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 3 (poissonOrderMeasure 1 r) = (r : ℝ) ^ 3 := by
  rw [factorialMoment_three_poissonOrderMeasure]
  push_cast
  ring

/-- At order `k = 2`, the linear term in the third falling-factorial moment vanishes, yielding
`27 * (r : ℝ) ^ 3 + 18 * (r : ℝ) ^ 2`. -/
theorem factorialMoment_three_poissonOrderMeasure_two_eq (r : ℝ≥0) :
    factorialMoment (fun m : ℕ ↦ (m : ℝ)) 3 (poissonOrderMeasure 2 r) =
      27 * (r : ℝ) ^ 3 + 18 * (r : ℝ) ^ 2 := by
  rw [factorialMoment_three_poissonOrderMeasure]
  push_cast
  ring

end Papers.arxiv_2311_15184
