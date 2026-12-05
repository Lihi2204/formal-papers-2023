module

/-
Source paper attribution (adapted work):
- Title: Orthogonality of the big -1 Jacobi polynomials for non-standard parameters
- Authors: Howard S. Cohl, Roberto S. Costas-Santos
- Source: https://arxiv.org/abs/2308.13583 (arXiv:2308.13583v1)
- Copyright / Dedication: CC0 1.0 Public Domain Dedication (2023) by the authors
- License: Creative Commons CC0 1.0 Universal
  https://creativecommons.org/publicdomain/zero/1.0/
  https://creativecommons.org/publicdomain/zero/1.0/legalcode
- Warranty disclaimer: Provided "as-is" without warranty of any kind (CC0 1.0 Section 4).
- Adaptation notice: This AI-generated Lean 4 module is an adaptation of the source paper above.
- Non-endorsement: The authors and creators do not endorse this adaptation or its use.
-/

public import Papers.arxiv_2308_13583.Orthogonality

/-!
# Remark 3.6 Diagonal Jet Counterexample and Joint Non-Vacuity Witnesses

This module proves:
- `remark_3_6_diagonal_L0_not_orthogonal_counterexample`: the errata counterexample for Remark 3.6
  (`main.tex:855-872`) showing that the diagonal rank-one jet sum `sobolevJetBilinFormAlpha` cannot
  simultaneously make $Q_0^{(0)}, Q_1^{(0)}, Q_2^{(0)}$ orthogonal with non-vanishing squared norms
  at $N = 1, \beta = 1/2, c = 2$ ($\alpha = -3$).
- `bigMinusOneJacobi_alpha_neg_joint_nonvacuity_witness` and
  `bigMinusOneJacobi_beta_neg_joint_nonvacuity_witness`: complete joint non-vacuity witnesses for
  both branches ($\alpha = -2N - 1$ and $\beta = -2N - 1$) at $N = 1$ with explicit jet moment
  weights, shifted Favard moment functionals, and non-vanishing regularized coupling constant
  `bigMinusOneJacobiLambdaReg`.
-/

namespace Papers.arxiv_2308_13583

open Complex PaperLib Polynomial Finset

public section

/-! ## Errata Counterexample for Diagonal Jet Form & Joint Non-Vacuity Witnesses -/

private theorem witness_alpha_neg_valid :
    ∀ r : ℕ, r ≠ 0 → (-2 * ((1 : ℕ) : ℂ) - 1) + (1 / 2 : ℂ) + 2 * (r : ℂ) ≠ 0 := by
  intro r _ h0
  have hcast : ((4 * r : ℕ) : ℂ) = ((5 : ℕ) : ℂ) := by
    push_cast at h0 ⊢; linear_combination 2 * h0
  have hnat : 4 * r = 5 := Nat.cast_injective hcast
  omega

private theorem witness_alpha_neg_Q1 :
    bigMinusOneJacobiPoly (-2 * ((1 : ℕ) : ℂ) - 1) (1 / 2) 2 1 = X + C 11 := by
  rw [bigMinusOneJacobiPoly_one (-2 * ((1 : ℕ) : ℂ) - 1) (1 / 2) 2 (by norm_num) (by norm_num),
    bigMinusOneJacobiRecB_def]
  have he : Even (0 : ℕ) := Even.zero
  simp only [he, ↓reduceIte, Nat.cast_zero, Nat.cast_one]
  have h11 : (-2 + (2 - 1 : ℂ) * 0 / (-2 * 1 - 1 + 1 / 2 + 2 * 0) +
      (2 + 1) * (1 / 2 + 0 + 1) / (-2 * 1 - 1 + 1 / 2 + 2 * 0 + 2)) = -11 := by norm_num
  rw [h11, map_neg, sub_neg_eq_add]

private theorem witness_alpha_neg_Q2 :
    bigMinusOneJacobiPoly (-2 * ((1 : ℕ) : ℂ) - 1) (1 / 2) 2 2 =
      (X - C (29 / 3)) * (X + C 11) + C 108 := by
  have hv : BigMinusOneJacobiRecurrenceValid (-2 * ((1 : ℕ) : ℂ) - 1) (1 / 2) 1 := by
    rw [bigMinusOneJacobiRecurrenceValid_def]
    exact fun r _ hr ↦ witness_alpha_neg_valid r hr
  have h2 := bigMinusOneJacobiPoly_add_two (-2 * ((1 : ℕ) : ℂ) - 1) (1 / 2) 2 0
    (by norm_num) (by norm_num) hv
  rw [zero_add, witness_alpha_neg_Q1, bigMinusOneJacobiPoly_zero, mul_one] at h2
  rw [h2, bigMinusOneJacobiRecB_def, bigMinusOneJacobiRecU_def]
  have hodd : ¬ Even (1 : ℕ) := by decide
  simp only [zero_add, hodd, ↓reduceIte, Nat.cast_one]
  have hb1 : (2 : ℂ) - (2 - 1) * (1 + 1) / (-2 * 1 - 1 + 1 / 2 + 2 * 1 + 2) -
      (2 + 1) * (1 / 2 + 1) / (-2 * 1 - 1 + 1 / 2 + 2 * 1) = 29 / 3 := by norm_num
  have hu1 : ((2 + 1 : ℂ) ^ 2 * (-2 * 1 - 1 + 1) * (1 / 2 + 1) /
      (-2 * 1 - 1 + 1 / 2 + 2 * 1) ^ 2) = -108 := by norm_num
  rw [hb1, hu1, map_neg, sub_neg_eq_add]

/-- Errata counterexample for Remark 3.6 (`\label{rem:2}`, lines 855–872): because
$Q_0^{(0)}(X) = 1$ has vanishing derivatives of order $j \ge 1$, the *diagonal* rank-one jet sum
`sobolevJetBilinFormAlpha N lam mu` ($\sum_{j=0}^N \lambda_j p^{(j)}(1) q^{(j)}(1) +
\sum_{j=0}^{N-1} \mu_j p^{(j)}(-1) q^{(j)}(-1)$) satisfies
$\mathscr{L}_0^{\mathrm{diag}}(Q_0^{(0)}, q) = \lambda_0 q(1) + \mu_0 q(-1)$, which at
$N = 1, \beta = 1/2, c = 2$ ($\alpha = -3$) forces $\mathscr{L}_0^{\mathrm{diag}}(Q_0^{(0)},
Q_0^{(0)}) = 0$ whenever $\mathscr{L}_0^{\mathrm{diag}}(Q_0^{(0)}, Q_1^{(0)}) = 0$ and
$\mathscr{L}_0^{\mathrm{diag}}(Q_0^{(0)}, Q_2^{(0)}) = 0$ (whereas the moment bilinear form
`jetMomentBilinFormAlpha 1 lam mu` evaluating derivatives of the product $p \cdot q$ makes
$Q_0^{(0)}, Q_1^{(0)}, Q_2^{(0)}$ orthogonal with non-zero squared norms). -/
theorem remark_3_6_diagonal_L0_not_orthogonal_counterexample (lam mu : ℕ → ℂ)
    (h01 : sobolevJetBilinFormAlpha 1 lam mu
      (bigMinusOneJacobiPoly (-2 * ((1 : ℕ) : ℂ) - 1) (1 / 2) 2 0)
      (bigMinusOneJacobiPoly (-2 * ((1 : ℕ) : ℂ) - 1) (1 / 2) 2 1) = 0)
    (h02 : sobolevJetBilinFormAlpha 1 lam mu
      (bigMinusOneJacobiPoly (-2 * ((1 : ℕ) : ℂ) - 1) (1 / 2) 2 0)
      (bigMinusOneJacobiPoly (-2 * ((1 : ℕ) : ℂ) - 1) (1 / 2) 2 2) = 0) :
    sobolevJetBilinFormAlpha 1 lam mu
      (bigMinusOneJacobiPoly (-2 * ((1 : ℕ) : ℂ) - 1) (1 / 2) 2 0)
      (bigMinusOneJacobiPoly (-2 * ((1 : ℕ) : ℂ) - 1) (1 / 2) 2 0) = 0 := by
  rw [bigMinusOneJacobiPoly_zero, witness_alpha_neg_Q1] at h01
  rw [bigMinusOneJacobiPoly_zero, witness_alpha_neg_Q2] at h02
  rw [bigMinusOneJacobiPoly_zero]
  simp only [sobolevJetBilinFormAlpha_apply, sum_range_succ, range_zero, sum_empty, zero_add,
    Function.iterate_zero, id_eq, Function.iterate_one, derivative_one, eval_zero, zero_mul,
    mul_zero, add_zero, eval_one, one_mul, eval_add, eval_sub, eval_mul, eval_X,
    eval_C] at h01 h02 ⊢
  linear_combination (1 / 9 : ℂ) * h01 - (1 / 12 : ℂ) * h02

/-- Complete joint non-vacuity witness for the $\alpha = -2N - 1$ branch (Lemma 3.3, Lemma 3.4,
Theorem 3.5 `theorem_3_5_orthogonality_alpha_neg`, and the non-vanishing regularized coupling
constant `bigMinusOneJacobiLambdaReg`) at $N = 1, \beta = 1/2, c = 2$, jet moment weights
$(\lambda_0, \lambda_1, \mu_0) = (-8, 6, 9)$, and shifted Favard moment functional `uShifted`. -/
theorem bigMinusOneJacobi_alpha_neg_joint_nonvacuity_witness :
    let N : ℕ := 1
    let β : ℂ := 1 / 2
    let c : ℂ := 2
    let lamN : ℂ := bigMinusOneJacobiLambdaReg 1 N β c
    let lam : ℕ → ℂ := fun j ↦ if j = 0 then -8 else 6
    let mu : ℕ → ℂ := fun _ ↦ 9
    let uShifted : ℂ[X] →ₗ[ℂ] ℂ :=
      favardFunctional
        (bigMinusOneJacobiRecB (2 * (N : ℂ) + 1) β (-c))
        (bigMinusOneJacobiRecU (2 * (N : ℂ) + 1) β (-c))
    c ≠ 1 ∧ c ≠ -1 ∧ lamN ≠ 0 ∧
      bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1) β c (2 * N + 1) = 0 ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ 2 * N →
        bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1) β c n ≠ 0) ∧
      (∀ r : ℕ, r ≠ 0 → (-2 * (N : ℂ) - 1) + β + 2 * (r : ℂ) ≠ 0) ∧
      (∀ m : ℕ, ∀ k ≤ N,
        (((m / 2 : ℕ) : ℂ) + if Even m then 0 else 1) + (β + 1) / 2 + (k : ℂ) ≠ 0) ∧
      bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c (2 * N + 1) =
        (X ^ 2 - 1) ^ N * (X - 1) ∧
      (∀ i < 2 * N + 1, ∀ j < 2 * N + 1, i ≠ j →
        jetMomentBilinFormAlpha N lam mu
          (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c i)
          (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c j) = 0) ∧
      (∀ i < 2 * N + 1,
        jetMomentBilinFormAlpha N lam mu
          (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c i)
          (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c i) ≠ 0) ∧
      Polynomial.IsOrthogonalFamily uShifted
        (bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c)) ∧
      (∀ n m : ℕ, n ≠ m →
        degenerateBilinFormAlpha (jetMomentBilinFormAlpha N lam mu) uShifted lamN N
          (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n)
          (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c m) = 0) ∧
      (∀ n : ℕ,
        degenerateBilinFormAlpha (jetMomentBilinFormAlpha N lam mu) uShifted lamN N
          (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n)
          (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c n) ≠ 0) := by
  dsimp only
  have hc1 : (2 : ℂ) ≠ 1 := by norm_num
  have hcm1 : (2 : ℂ) ≠ -1 := by norm_num
  have hlamN : bigMinusOneJacobiLambdaReg 1 1 (1 / 2) 2 ≠ 0 := by
    refine bigMinusOneJacobiLambdaReg_ne_zero one_ne_zero hc1 hcm1 ?_
    simp only [ascPochhammer_succ_eval, ascPochhammer_zero, eval_one, one_mul]
    norm_num
  have hvalid : ∀ r : ℕ, r ≠ 0 →
      (-2 * ((1 : ℕ) : ℂ) - 1) + (1 / 2 : ℂ) + 2 * (r : ℂ) ≠ 0 := witness_alpha_neg_valid
  have hβ : ∀ m : ℕ, ∀ k ≤ (1 : ℕ),
      (((m / 2 : ℕ) : ℂ) + if Even m then 0 else 1) + ((1 / 2 : ℂ) + 1) / 2 + (k : ℂ) ≠ 0 := by
    intro m k _ h0
    by_cases hm : Even m
    · simp only [hm, ↓reduceIte, add_zero] at h0
      have hcast : ((4 * (m / 2) + 4 * k + 3 : ℕ) : ℂ) = ((0 : ℕ) : ℂ) := by
        push_cast; linear_combination 4 * h0
      have hnat := Nat.cast_injective hcast
      omega
    · simp only [hm, ↓reduceIte] at h0
      have hcast : ((4 * (m / 2) + 4 * k + 7 : ℕ) : ℂ) = ((0 : ℕ) : ℂ) := by
        push_cast; linear_combination 4 * h0
      have hnat := Nat.cast_injective hcast
      omega
  have hL0_orth : ∀ i < 2 * 1 + 1, ∀ j < 2 * 1 + 1, i ≠ j →
      jetMomentBilinFormAlpha 1 (fun j ↦ if j = 0 then -8 else 6) (fun _ ↦ 9)
        (bigMinusOneJacobiPoly (-2 * ((1 : ℕ) : ℂ) - 1) (1 / 2) 2 i)
        (bigMinusOneJacobiPoly (-2 * ((1 : ℕ) : ℂ) - 1) (1 / 2) 2 j) = 0 := by
    intro i hi j hj hij
    interval_cases i <;> interval_cases j
    all_goals try contradiction
    all_goals
      simp only [bigMinusOneJacobiPoly_zero, witness_alpha_neg_Q1, witness_alpha_neg_Q2,
        jetMomentBilinFormAlpha_apply, jetMomentFunctionalAlpha_apply, sum_range_succ,
        range_zero, sum_empty, zero_add, Function.iterate_zero, id_eq, Function.iterate_one,
        derivative_one, derivative_add, derivative_sub, derivative_mul, derivative_X,
        derivative_C, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, eval_zero]
      norm_num
  have hL0_norm : ∀ i < 2 * 1 + 1,
      jetMomentBilinFormAlpha 1 (fun j ↦ if j = 0 then -8 else 6) (fun _ ↦ 9)
        (bigMinusOneJacobiPoly (-2 * ((1 : ℕ) : ℂ) - 1) (1 / 2) 2 i)
        (bigMinusOneJacobiPoly (-2 * ((1 : ℕ) : ℂ) - 1) (1 / 2) 2 i) ≠ 0 := by
    intro i hi
    interval_cases i
    all_goals
      simp only [bigMinusOneJacobiPoly_zero, witness_alpha_neg_Q1, witness_alpha_neg_Q2,
        jetMomentBilinFormAlpha_apply, jetMomentFunctionalAlpha_apply, sum_range_succ,
        range_zero, sum_empty, zero_add, Function.iterate_zero, id_eq, Function.iterate_one,
        derivative_one, derivative_add, derivative_sub, derivative_mul, derivative_X,
        derivative_C, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, eval_zero]
      norm_num
  have hu_orth : Polynomial.IsOrthogonalFamily
      (favardFunctional
        (bigMinusOneJacobiRecB (2 * ((1 : ℕ) : ℂ) + 1) (1 / 2) (-2))
        (bigMinusOneJacobiRecU (2 * ((1 : ℕ) : ℂ) + 1) (1 / 2) (-2)))
      (bigMinusOneJacobiPoly (2 * ((1 : ℕ) : ℂ) + 1) (1 / 2) (-2)) := by
    have hfun : bigMinusOneJacobiPoly (2 * ((1 : ℕ) : ℂ) + 1) (1 / 2) (-2) =
        Polynomial.monicThreeTerm
          (bigMinusOneJacobiRecB (2 * ((1 : ℕ) : ℂ) + 1) (1 / 2) (-2))
          (bigMinusOneJacobiRecU (2 * ((1 : ℕ) : ℂ) + 1) (1 / 2) (-2)) := by
      ext n : 1
      refine bigMinusOneJacobiPoly_eq_monicThreeTerm _ _ _ n (by norm_num) (by norm_num) ?_
      intro r _ _ h0
      have hcast : ((4 * r + 7 : ℕ) : ℂ) = ((0 : ℕ) : ℂ) := by
        push_cast; linear_combination 2 * h0
      have hnat := Nat.cast_injective hcast
      omega
    rw [hfun]
    refine isOrthogonalFamily_favardFunctional _ _ fun k ↦ ?_
    have hreal : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
    have hα : (2 * ((1 : ℕ) : ℂ) + 1) = ((3 : ℝ) : ℂ) := by norm_num
    have hβr : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hα, hβr, hreal, ← ofReal_bigMinusOneJacobiRecUReal]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (bigMinusOneJacobiRecUReal_pos
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Nat.succ_pos k)))
  have hthm := theorem_3_5_orthogonality_alpha_neg 1
    (fun j ↦ if j = 0 then -8 else 6) (fun _ ↦ 9)
    (favardFunctional
      (bigMinusOneJacobiRecB (2 * ((1 : ℕ) : ℂ) + 1) (1 / 2) (-2))
      (bigMinusOneJacobiRecU (2 * ((1 : ℕ) : ℂ) + 1) (1 / 2) (-2)))
    (bigMinusOneJacobiLambdaReg 1 1 (1 / 2) 2) (1 / 2) 2 hc1 hcm1 hlamN
    hvalid hβ hL0_orth hL0_norm hu_orth
  refine ⟨hc1, hcm1, hlamN,
    bigMinusOneJacobiRecU_two_mul_add_one_alpha_neg 1 (1 / 2) 2, ?_, hvalid, hβ, ?_,
    hL0_orth, hL0_norm, hu_orth, hthm.1, hthm.2⟩
  · intro n hn1 hn2
    interval_cases n
    · rw [bigMinusOneJacobiRecU_def]; norm_num
    · rw [bigMinusOneJacobiRecU_def]; norm_num
  · refine bigMinusOneJacobiPoly_two_mul_add_one_alpha_neg 1 (1 / 2) 2 hc1 hcm1 ?_
    intro k hk
    interval_cases k <;> norm_num

private theorem witness_beta_neg_valid :
    ∀ r : ℕ, r ≠ 0 → (1 / 2 : ℂ) + (-2 * ((1 : ℕ) : ℂ) - 1) + 2 * (r : ℂ) ≠ 0 := by
  intro r _ h0
  have hcast : ((4 * r : ℕ) : ℂ) = ((5 : ℕ) : ℂ) := by
    push_cast at h0 ⊢; linear_combination 2 * h0
  have hnat : 4 * r = 5 := Nat.cast_injective hcast
  omega

private theorem witness_beta_neg_Q1 :
    bigMinusOneJacobiPoly (1 / 2) (-2 * ((1 : ℕ) : ℂ) - 1) 2 1 = X - C 10 := by
  rw [bigMinusOneJacobiPoly_one (1 / 2) (-2 * ((1 : ℕ) : ℂ) - 1) 2 (by norm_num) (by norm_num),
    bigMinusOneJacobiRecB_def]
  have he : Even (0 : ℕ) := Even.zero
  simp only [he, ↓reduceIte, Nat.cast_zero, Nat.cast_one]
  have h10 : (-2 + (2 - 1 : ℂ) * 0 / (1 / 2 + (-2 * 1 - 1) + 2 * 0) +
      (2 + 1) * (-2 * 1 - 1 + 0 + 1) / (1 / 2 + (-2 * 1 - 1) + 2 * 0 + 2)) = 10 := by norm_num
  rw [h10]

private theorem witness_beta_neg_Q2 :
    bigMinusOneJacobiPoly (1 / 2) (-2 * ((1 : ℕ) : ℂ) - 1) 2 2 =
      (X + C (34 / 3)) * (X - C 10) + C 108 := by
  have hv : BigMinusOneJacobiRecurrenceValid (1 / 2) (-2 * ((1 : ℕ) : ℂ) - 1) 1 := by
    rw [bigMinusOneJacobiRecurrenceValid_def]
    exact fun r _ hr ↦ witness_beta_neg_valid r hr
  have h2 := bigMinusOneJacobiPoly_add_two (1 / 2) (-2 * ((1 : ℕ) : ℂ) - 1) 2 0
    (by norm_num) (by norm_num) hv
  rw [zero_add, witness_beta_neg_Q1, bigMinusOneJacobiPoly_zero, mul_one] at h2
  rw [h2, bigMinusOneJacobiRecB_def, bigMinusOneJacobiRecU_def]
  have hodd : ¬ Even (1 : ℕ) := by decide
  simp only [zero_add, hodd, ↓reduceIte, Nat.cast_one]
  have hb1 : (2 : ℂ) - (2 - 1) * (1 + 1) / (1 / 2 + (-2 * 1 - 1) + 2 * 1 + 2) -
      (2 + 1) * (-2 * 1 - 1 + 1) / (1 / 2 + (-2 * 1 - 1) + 2 * 1) = -(34 / 3) := by norm_num
  have hu1 : ((2 + 1 : ℂ) ^ 2 * (1 / 2 + 1) * (-2 * 1 - 1 + 1) /
      (1 / 2 + (-2 * 1 - 1) + 2 * 1) ^ 2) = -108 := by norm_num
  rw [hb1, hu1, map_neg, sub_neg_eq_add, map_neg, sub_neg_eq_add]

/-- Complete joint non-vacuity witness for the $\beta = -2N - 1$ branch (Lemma 3.3, Lemma 3.4,
Theorem 3.5 `theorem_3_5_orthogonality_beta_neg`, and the non-vanishing regularized coupling
constant `bigMinusOneJacobiLambdaReg`) at $N = 1, \alpha = 1/2, c = 2$, jet moment weights
$(\kappa_0, \kappa_1, \ell_0) = (-5, 12, 9)$, and shifted Favard moment functional `u2`. -/
theorem bigMinusOneJacobi_beta_neg_joint_nonvacuity_witness :
    let N : ℕ := 1
    let α : ℂ := 1 / 2
    let c : ℂ := 2
    let lamN : ℂ := bigMinusOneJacobiLambdaReg 1 N α c
    let kap : ℕ → ℂ := fun j ↦ if j = 0 then -5 else 12
    let ell : ℕ → ℂ := fun _ ↦ 9
    let u2 : ℂ[X] →ₗ[ℂ] ℂ :=
      favardFunctional
        (bigMinusOneJacobiRecB α (2 * (N : ℂ) + 1) (-c))
        (bigMinusOneJacobiRecU α (2 * (N : ℂ) + 1) (-c))
    c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧ lamN ≠ 0 ∧
      bigMinusOneJacobiRecU α (-2 * (N : ℂ) - 1) c (2 * N + 1) = 0 ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ 2 * N →
        bigMinusOneJacobiRecU α (-2 * (N : ℂ) - 1) c n ≠ 0) ∧
      (∀ r : ℕ, r ≠ 0 → α + (-2 * (N : ℂ) - 1) + 2 * (r : ℂ) ≠ 0) ∧
      (∀ m : ℕ, ∀ k ≤ N,
        ((α + 1) / 2 + ((m / 2 : ℕ) : ℂ) + if Even m then 0 else 1) + (k : ℂ) ≠ 0) ∧
      bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c (2 * N + 1) =
        (X ^ 2 - C c ^ 2) ^ N * (X + C c) ∧
      (∀ i < 2 * N + 1, ∀ j < 2 * N + 1, i ≠ j →
        jetMomentBilinFormBeta N c kap ell
          (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c i)
          (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c j) = 0) ∧
      (∀ i < 2 * N + 1,
        jetMomentBilinFormBeta N c kap ell
          (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c i)
          (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c i) ≠ 0) ∧
      Polynomial.IsOrthogonalFamily u2
        (bigMinusOneJacobiPoly α (2 * (N : ℂ) + 1) (-c)) ∧
      (∀ n m : ℕ, n ≠ m →
        degenerateBilinFormBeta (jetMomentBilinFormBeta N c kap ell) u2 lamN N c
          (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n)
          (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c m) = 0) ∧
      (∀ n : ℕ,
        degenerateBilinFormBeta (jetMomentBilinFormBeta N c kap ell) u2 lamN N c
          (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n)
          (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c n) ≠ 0) := by
  dsimp only
  have hc0 : (2 : ℂ) ≠ 0 := by norm_num
  have hc1 : (2 : ℂ) ≠ 1 := by norm_num
  have hcm1 : (2 : ℂ) ≠ -1 := by norm_num
  have hlamN : bigMinusOneJacobiLambdaReg 1 1 (1 / 2) 2 ≠ 0 := by
    refine bigMinusOneJacobiLambdaReg_ne_zero one_ne_zero hc1 hcm1 ?_
    simp only [ascPochhammer_succ_eval, ascPochhammer_zero, eval_one, one_mul]
    norm_num
  have hvalid : ∀ r : ℕ, r ≠ 0 →
      (1 / 2 : ℂ) + (-2 * ((1 : ℕ) : ℂ) - 1) + 2 * (r : ℂ) ≠ 0 := witness_beta_neg_valid
  have hα : ∀ m : ℕ, ∀ k ≤ (1 : ℕ),
      (((1 / 2 : ℂ) + 1) / 2 + ((m / 2 : ℕ) : ℂ) + if Even m then 0 else 1) + (k : ℂ) ≠ 0 := by
    intro m k _ h0
    by_cases hm : Even m
    · simp only [hm, ↓reduceIte, add_zero] at h0
      have hcast : ((4 * (m / 2) + 4 * k + 3 : ℕ) : ℂ) = ((0 : ℕ) : ℂ) := by
        push_cast; linear_combination 4 * h0
      have hnat := Nat.cast_injective hcast
      omega
    · simp only [hm, ↓reduceIte] at h0
      have hcast : ((4 * (m / 2) + 4 * k + 7 : ℕ) : ℂ) = ((0 : ℕ) : ℂ) := by
        push_cast; linear_combination 4 * h0
      have hnat := Nat.cast_injective hcast
      omega
  have hL1_orth : ∀ i < 2 * 1 + 1, ∀ j < 2 * 1 + 1, i ≠ j →
      jetMomentBilinFormBeta 1 2 (fun j ↦ if j = 0 then -5 else 12) (fun _ ↦ 9)
        (bigMinusOneJacobiPoly (1 / 2) (-2 * ((1 : ℕ) : ℂ) - 1) 2 i)
        (bigMinusOneJacobiPoly (1 / 2) (-2 * ((1 : ℕ) : ℂ) - 1) 2 j) = 0 := by
    intro i hi j hj hij
    interval_cases i <;> interval_cases j
    all_goals try contradiction
    all_goals
      simp only [bigMinusOneJacobiPoly_zero, witness_beta_neg_Q1, witness_beta_neg_Q2,
        jetMomentBilinFormBeta_apply, jetMomentFunctionalBeta_apply, sum_range_succ,
        range_zero, sum_empty, zero_add, Function.iterate_zero, id_eq, Function.iterate_one,
        derivative_one, derivative_add, derivative_sub, derivative_mul, derivative_X,
        derivative_C, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, eval_zero]
      norm_num
  have hL1_norm : ∀ i < 2 * 1 + 1,
      jetMomentBilinFormBeta 1 2 (fun j ↦ if j = 0 then -5 else 12) (fun _ ↦ 9)
        (bigMinusOneJacobiPoly (1 / 2) (-2 * ((1 : ℕ) : ℂ) - 1) 2 i)
        (bigMinusOneJacobiPoly (1 / 2) (-2 * ((1 : ℕ) : ℂ) - 1) 2 i) ≠ 0 := by
    intro i hi
    interval_cases i
    all_goals
      simp only [bigMinusOneJacobiPoly_zero, witness_beta_neg_Q1, witness_beta_neg_Q2,
        jetMomentBilinFormBeta_apply, jetMomentFunctionalBeta_apply, sum_range_succ,
        range_zero, sum_empty, zero_add, Function.iterate_zero, id_eq, Function.iterate_one,
        derivative_one, derivative_add, derivative_sub, derivative_mul, derivative_X,
        derivative_C, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, eval_zero]
      norm_num
  have hu_orth : Polynomial.IsOrthogonalFamily
      (favardFunctional
        (bigMinusOneJacobiRecB (1 / 2) (2 * ((1 : ℕ) : ℂ) + 1) (-2))
        (bigMinusOneJacobiRecU (1 / 2) (2 * ((1 : ℕ) : ℂ) + 1) (-2)))
      (bigMinusOneJacobiPoly (1 / 2) (2 * ((1 : ℕ) : ℂ) + 1) (-2)) := by
    have hfun : bigMinusOneJacobiPoly (1 / 2) (2 * ((1 : ℕ) : ℂ) + 1) (-2) =
        Polynomial.monicThreeTerm
          (bigMinusOneJacobiRecB (1 / 2) (2 * ((1 : ℕ) : ℂ) + 1) (-2))
          (bigMinusOneJacobiRecU (1 / 2) (2 * ((1 : ℕ) : ℂ) + 1) (-2)) := by
      ext n : 1
      refine bigMinusOneJacobiPoly_eq_monicThreeTerm _ _ _ n (by norm_num) (by norm_num) ?_
      intro r _ _ h0
      have hcast : ((4 * r + 7 : ℕ) : ℂ) = ((0 : ℕ) : ℂ) := by
        push_cast; linear_combination 2 * h0
      have hnat := Nat.cast_injective hcast
      omega
    rw [hfun]
    refine isOrthogonalFamily_favardFunctional _ _ fun k ↦ ?_
    have hreal : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
    have hαr : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have hβr : (2 * ((1 : ℕ) : ℂ) + 1) = ((3 : ℝ) : ℂ) := by norm_num
    rw [hαr, hβr, hreal, ← ofReal_bigMinusOneJacobiRecUReal]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (bigMinusOneJacobiRecUReal_pos
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Nat.succ_pos k)))
  have hthm := theorem_3_5_orthogonality_beta_neg 1
    (fun j ↦ if j = 0 then -5 else 12) (fun _ ↦ 9)
    (favardFunctional
      (bigMinusOneJacobiRecB (1 / 2) (2 * ((1 : ℕ) : ℂ) + 1) (-2))
      (bigMinusOneJacobiRecU (1 / 2) (2 * ((1 : ℕ) : ℂ) + 1) (-2)))
    (bigMinusOneJacobiLambdaReg 1 1 (1 / 2) 2) (1 / 2) 2 hc1 hcm1 hlamN
    hvalid hα hL1_orth hL1_norm hu_orth
  refine ⟨hc0, hc1, hcm1, hlamN,
    bigMinusOneJacobiRecU_two_mul_add_one_beta_neg 1 (1 / 2) 2, ?_, hvalid, hα, ?_,
    hL1_orth, hL1_norm, hu_orth, hthm.1, hthm.2⟩
  · intro n hn1 hn2
    interval_cases n
    · rw [bigMinusOneJacobiRecU_def]; norm_num
    · rw [bigMinusOneJacobiRecU_def]; norm_num
  · refine bigMinusOneJacobiPoly_two_mul_add_one_beta_neg 1 (1 / 2) 2 hc1 hcm1 ?_
    intro k hk
    interval_cases k <;> norm_num

end

end Papers.arxiv_2308_13583
