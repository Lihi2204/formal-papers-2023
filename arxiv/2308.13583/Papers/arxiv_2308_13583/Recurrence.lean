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

public import Mathlib.Algebra.Polynomial.RingDivision
public import Papers.arxiv_2308_13583.Factorization

/-!
# Three-Term Recurrence Relation, Monicity, Lemma 3.4, and Lowering Operators

This module formalizes the three-term recurrence relation (3.3) for the monic
big $-1$ Jacobi polynomials $Q_n^{(0)}(x; \alpha, \beta, c)$, proves their identification with
`Polynomial.monicThreeTerm`, establishes their monicity and exact degree, proves Lemma 3.4 and
the two-step recurrence proof of the factorization (lines 623–693), provides
the genuine-carrier errata counterexample for the sign typo in Lemma 3.4 line 646, constructs the
Favard moment linear functional `favardFunctional` for `Polynomial.monicThreeTerm`, and defines the
concrete $(2N + 1)$-fold lowering operators $\tau_\alpha^{2N + 1}$ and $\tau_\beta^{2N + 1}$ and
reflected functional $\mathbf{u}_1$ used in Theorem 3.5.
-/

namespace Papers.arxiv_2308_13583

open Complex PaperLib Polynomial Finset

public section

/-! ## Auxiliary Contiguous Identities for the Three-Term Recurrence -/

/-- Uniform difference representation of the second term in `bigMinusOneJacobiEval_two_mul`,
eliminating the `m = 0` branch via Contiguous Relation 3 (`r3`):
$$\mathbf{1}_{m \neq 0}\, m F_{m - 1}(b, d + 1; z) = F_m(b, d + 1; z) - F_m(b, d; z).$$ -/
theorem clearedHypergeometric_if_mul_sub_one (m : ℕ) (b d z : ℂ) :
    (if m = 0 then (0 : ℂ)
     else (m : ℂ) * clearedHypergeometric (m - 1) b (d + 1) z) =
      clearedHypergeometric m b (d + 1) z - clearedHypergeometric m b d z := by
  rcases m with _ | k
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hr3 := clearedHypergeometric_contiguous_r3 k b d z
    push_cast
    linear_combination -hr3

/-- Contiguous Relation 7 (`r7`), expressing $F_{m + 1}(b + 1, d; z)$ in terms of $F_m(b, d; z)$
and $F_m(b + 1, d + 1; z)$:
$$F_{m + 1}(b + 1, d; z) = (d + m) F_m(b, d; z) - (b + m + 1) z F_m(b + 1, d + 1; z).$$ -/
theorem clearedHypergeometric_contiguous_r7 (m : ℕ) (b d z : ℂ) :
    clearedHypergeometric (m + 1) (b + 1) d z =
      (d + (m : ℂ)) * clearedHypergeometric m b d z -
        (b + (m : ℂ) + 1) * z * clearedHypergeometric m (b + 1) (d + 1) z := by
  have hr1 := clearedHypergeometric_contiguous_r1 m b d z
  have hr5 := clearedHypergeometric_contiguous_r5 m b d z
  linear_combination hr1 + hr5

/-- Contiguous Relation 8 (`r8`), expressing $(b + 1) F_{k + 1}(b + 2, d + 1; z)$ in terms of
$F_{k + 1}(b + 1, d; z)$ and $F_k(b + 1, d + 1; z)$ by combining `r4` and `r3`:
$$(b + 1) F_{k + 1}(b + 2, d + 1; z) =
  (b + k + 2) F_{k + 1}(b + 1, d; z) + (b + 1 - d)(k + 1) F_k(b + 1, d + 1; z).$$ -/
theorem clearedHypergeometric_contiguous_r8 (k : ℕ) (b d z : ℂ) :
    (b + 1) * clearedHypergeometric (k + 1) (b + 2) (d + 1) z =
      (b + (k : ℂ) + 2) * clearedHypergeometric (k + 1) (b + 1) d z +
        (b + 1 - d) * ((k : ℂ) + 1) * clearedHypergeometric k (b + 1) (d + 1) z := by
  have hr4 := clearedHypergeometric_contiguous_r4 (k + 1) (b + 1) d z
  have hr3 := clearedHypergeometric_contiguous_r3 k (b + 1) d z
  have hb2 : b + 1 + 1 = b + 2 := by ring
  rw [hb2] at hr4
  push_cast at hr4
  linear_combination hr4 + (b + 1 - d) * hr3

/-! ## Section 3: Three-Term Recurrence Relation (3.3) -/

/-- Base case $n = 0$ of the three-term recurrence relation (3.3) with
initial conditions $Q_{-1}^{(0)}(x) = 0$ and $Q_0^{(0)}(x) = 1$:
$$x Q_0^{(0)}(x; \alpha, \beta, c) =
  Q_1^{(0)}(x; \alpha, \beta, c) + b_0(\alpha, \beta, c) Q_0^{(0)}(x; \alpha, \beta, c).$$ -/
theorem bigMinusOneJacobiEval_recurrence_zero (α β c x : ℂ)
    (hcm1 : c ≠ -1) (hαβ : α + β + 2 ≠ 0) :
    x * bigMinusOneJacobiEval α β c 0 x =
      bigMinusOneJacobiEval α β c 1 x +
        bigMinusOneJacobiRecB α β c 0 * bigMinusOneJacobiEval α β c 0 x := by
  have h1 : (1 : ℕ) = 2 * 0 + 1 := rfl
  rw [bigMinusOneJacobiEval_zero, h1, bigMinusOneJacobiEval_two_mul_add_one,
    bigMinusOneJacobiRecB_def]
  simp only [Even.zero, ↓reduceIte, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, add_zero,
    pow_zero, mul_one, zero_div, ascPochhammer_one, eval_X, clearedHypergeometric_zero_left]
  have hc_add : c + 1 ≠ 0 := by intro h; apply hcm1; linear_combination h
  have h1c : 1 + c ≠ 0 := by intro h; apply hcm1; linear_combination h
  have harg1 : (1 : ℂ) + α + β + 1 = α + β + 2 := by ring
  have harg2 : α + β + 1 + 1 = α + β + 2 := by ring
  rw [harg1, harg2]
  have hden : (α + β + 2) / 2 ≠ 0 := div_ne_zero hαβ two_ne_zero
  field_simp [hc_add, h1c, hden, hαβ]
  ring

/-- Polynomial form of the $n = 0$ recurrence relation (3.3):
$$Q_1^{(0)}(X; \alpha, \beta, c) = X - b_0(\alpha, \beta, c).$$ -/
theorem bigMinusOneJacobiPoly_one (α β c : ℂ)
    (hcm1 : c ≠ -1) (hαβ : α + β + 2 ≠ 0) :
    bigMinusOneJacobiPoly α β c 1 = X - C (bigMinusOneJacobiRecB α β c 0) := by
  apply Polynomial.funext
  intro x
  rw [eval_sub, eval_X, eval_C, eval_bigMinusOneJacobiPoly]
  have h := bigMinusOneJacobiEval_recurrence_zero α β c x hcm1 hαβ
  rw [bigMinusOneJacobiEval_zero, mul_one, mul_one] at h
  linear_combination -h

/-- Odd-index case $n = 2m + 1$ of the three-term recurrence relation (3.3):
$$x Q_{2m + 1}^{(0)}(x) =
  Q_{2m + 2}^{(0)}(x) + b_{2m + 1} Q_{2m + 1}^{(0)}(x) + u_{2m + 1} Q_{2m}^{(0)}(x).$$ -/
theorem bigMinusOneJacobiEval_recurrence_odd (α β c x : ℂ) (m : ℕ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hden1 : (ascPochhammer ℂ (m + 1)).eval ((α + β + 2 * (m : ℂ) + 2) / 2) ≠ 0)
    (hden2 : (ascPochhammer ℂ (m + 1)).eval ((α + β + 2 * (m : ℂ) + 4) / 2) ≠ 0) :
    x * bigMinusOneJacobiEval α β c (2 * m + 1) x =
      bigMinusOneJacobiEval α β c (2 * m + 2) x +
        bigMinusOneJacobiRecB α β c (2 * m + 1) * bigMinusOneJacobiEval α β c (2 * m + 1) x +
        bigMinusOneJacobiRecU α β c (2 * m + 1) * bigMinusOneJacobiEval α β c (2 * m) x := by
  have h2m2 : 2 * m + 2 = 2 * (m + 1) := by omega
  rw [h2m2, bigMinusOneJacobiEval_two_mul α β c m x,
    bigMinusOneJacobiEval_two_mul α β c (m + 1) x,
    bigMinusOneJacobiEval_two_mul_add_one α β c m x]
  dsimp only
  set z := (1 - x ^ 2) / (1 - c ^ 2)
  set b := (α + β + 2 * (m : ℂ) + 2) / 2
  set d := (α + 1) / 2
  have hb_even : ((2 * m : ℕ) + α + β + 2) / 2 = b := by dsimp [b]; push_cast; ring
  have hb_odd1 : ((2 * m + 1 : ℕ) + α + β + 1) / 2 = b := by dsimp [b]; push_cast; ring
  have hb_odd2 : ((2 * m + 1 : ℕ) + α + β + 3) / 2 = b + 1 := by dsimp [b]; push_cast; ring
  have hb_next : ((2 * (m + 1) : ℕ) + α + β + 2) / 2 = b + 1 := by dsimp [b]; push_cast; ring
  have hd1 : (α + 3) / 2 = d + 1 := by dsimp [d]; ring
  rw [hb_even, hb_odd1, hb_odd2, hb_next, hd1]
  have hif_m : (if m = 0 then (0 : ℂ)
      else (m : ℂ) * (1 - x) / (c + 1) * clearedHypergeometric (m - 1) b (d + 1) z) =
      (1 - x) / (c + 1) *
        (clearedHypergeometric m b (d + 1) z - clearedHypergeometric m b d z) := by
    calc
      (if m = 0 then (0 : ℂ)
       else (m : ℂ) * (1 - x) / (c + 1) * clearedHypergeometric (m - 1) b (d + 1) z) =
        (1 - x) / (c + 1) *
          (if m = 0 then (0 : ℂ)
           else (m : ℂ) * clearedHypergeometric (m - 1) b (d + 1) z) := by
        split_ifs <;> ring
      _ = (1 - x) / (c + 1) *
            (clearedHypergeometric m b (d + 1) z - clearedHypergeometric m b d z) := by
        rw [clearedHypergeometric_if_mul_sub_one]
  rw [hif_m]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  set Dm := (ascPochhammer ℂ m).eval b
  have hD1_eq : (ascPochhammer ℂ (m + 1)).eval b = Dm * (b + (m : ℂ)) :=
    ascPochhammer_succ_eval m b
  have hDm : Dm ≠ 0 := by
    rw [hD1_eq] at hden1; exact left_ne_zero_of_mul hden1
  have hbm : b + (m : ℂ) ≠ 0 := by
    rw [hD1_eq] at hden1; exact right_ne_zero_of_mul hden1
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hsplit := ascPochhammer_eval_succ_left b m
    rw [hb0, zero_mul] at hsplit
    rw [hb0] at hden1
    exact hden1 hsplit
  have hb1_eq : (α + β + 2 * (m : ℂ) + 4) / 2 = b + 1 := by dsimp [b]; ring
  rw [hb1_eq] at hden2
  have hD2_mul : b * (ascPochhammer ℂ (m + 1)).eval (b + 1) =
      Dm * (b + (m : ℂ)) * (b + (m : ℂ) + 1) := by
    have h1 := ascPochhammer_eval_succ_left b (m + 1)
    have h2 := ascPochhammer_succ_eval (m + 1) b
    have hcast : b + ((m + 1 : ℕ) : ℂ) = b + (m : ℂ) + 1 := by push_cast; ring
    rw [hcast, hD1_eq] at h2
    exact h1.symm.trans h2
  have hbm1 : b + (m : ℂ) + 1 ≠ 0 := by
    intro h0
    have hmul : b * (ascPochhammer ℂ (m + 1)).eval (b + 1) = 0 := by
      rw [hD2_mul, h0, mul_zero]
    exact mul_ne_zero hb_ne hden2 hmul
  have hD2_eq : (ascPochhammer ℂ (m + 1)).eval (b + 1) =
      Dm * (b + (m : ℂ)) * (b + (m : ℂ) + 1) / b := by
    rw [eq_div_iff hb_ne, mul_comm, hD2_mul]
  set A := clearedHypergeometric m b d z
  set B := clearedHypergeometric m b (d + 1) z
  set C := clearedHypergeometric m (b + 1) (d + 1) z
  have hr7 : clearedHypergeometric (m + 1) (b + 1) d z =
      (d + (m : ℂ)) * A - (b + (m : ℂ) + 1) * z * C :=
    clearedHypergeometric_contiguous_r7 m b d z
  have hr4 : (d + (m : ℂ)) * A = b * C - (b - d) * B :=
    (clearedHypergeometric_contiguous_r4 m b d z).symm
  have hc_sub : 1 - c ^ 2 ≠ 0 := by
    have : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr hc1.symm) (by intro h; apply hcm1; linear_combination h)
  have hc_add : c + 1 ≠ 0 := by intro h; apply hcm1; linear_combination h
  have h1c : 1 + c ≠ 0 := by intro h; apply hcm1; linear_combination h
  have hodd : ¬ Even (2 * m + 1) := by simp
  rw [bigMinusOneJacobiRecB_def, bigMinusOneJacobiRecU_def]
  simp only [hodd, ↓reduceIte]
  have hα_eq : α = 2 * d - 1 := by dsimp [d]; ring
  have hβ_eq : β = 2 * b - 2 * d - 2 * (m : ℂ) - 1 := by dsimp [b, d]; ring
  have hden_2n2 : α + β + 2 * ((2 * m + 1 : ℕ) : ℂ) + 2 = 2 * (b + (m : ℂ) + 1) := by
    rw [hα_eq, hβ_eq]; push_cast; ring
  have hden_2n : α + β + 2 * ((2 * m + 1 : ℕ) : ℂ) = 2 * (b + (m : ℂ)) := by
    rw [hα_eq, hβ_eq]; push_cast; ring
  have hnum_odd : α + β + ((2 * m + 1 : ℕ) : ℂ) + 1 = 2 * b := by
    rw [hα_eq, hβ_eq]; push_cast; ring
  have hnum_u1 : α + ((2 * m + 1 : ℕ) : ℂ) = 2 * (d + (m : ℂ)) := by
    rw [hα_eq]; push_cast; ring
  have hnum_u2 : β + ((2 * m + 1 : ℕ) : ℂ) = 2 * (b - d) := by
    rw [hβ_eq]; push_cast; ring
  rw [hD1_eq, hD2_eq, hr7, hden_2n2, hden_2n, hnum_odd, hnum_u1, hnum_u2]
  have hu_mul :
      (c + 1) ^ 2 * (2 * (d + (m : ℂ))) * (2 * (b - d)) / (2 * (b + (m : ℂ))) ^ 2 *
        ((1 - c ^ 2) ^ m / Dm * (A + (1 - x) / (c + 1) * (B - A))) =
      (c + 1) ^ 2 * (2 * (b - d)) / (2 * (b + (m : ℂ))) ^ 2 *
        ((1 - c ^ 2) ^ m / Dm *
          (2 * ((d + (m : ℂ)) * A +
            (1 - x) / (c + 1) * ((d + (m : ℂ)) * B - (d + (m : ℂ)) * A)))) := by
    ring
  rw [hu_mul, hr4, pow_succ (1 - c ^ 2) m]
  have hz_def : z = (1 - x ^ 2) / (1 - c ^ 2) := rfl
  rw [hz_def]
  have hcast_m1 : ((m + 1 : ℕ) : ℂ) = (m : ℂ) + 1 := by push_cast; ring
  have hcast_2m2 : ((2 * m + 1 : ℕ) : ℂ) + 1 = 2 * ((m : ℂ) + 1) := by push_cast; ring
  rw [hcast_m1, hcast_2m2]
  have h2bm : 2 * (b + (m : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hbm
  have h2bm1 : 2 * (b + (m : ℂ) + 1) ≠ 0 := mul_ne_zero two_ne_zero hbm1
  field_simp [hDm, hbm, hbm1, hb_ne, hc_sub, hc_add, h1c, h2bm, h2bm1]
  ring

/-- Non-zero even-index case $n = 2(k + 1)$ of the three-term recurrence relation (3.3):
$$x Q_{2k + 2}^{(0)}(x) =
  Q_{2k + 3}^{(0)}(x) + b_{2k + 2} Q_{2k + 2}^{(0)}(x) + u_{2k + 2} Q_{2k + 1}^{(0)}(x).$$ -/
theorem bigMinusOneJacobiEval_recurrence_even_succ (α β c x : ℂ) (k : ℕ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hden1 : (ascPochhammer ℂ (k + 1)).eval ((α + β + 2 * (k : ℂ) + 2) / 2) ≠ 0)
    (hden3 : (ascPochhammer ℂ (k + 2)).eval ((α + β + 2 * (k : ℂ) + 4) / 2) ≠ 0) :
    x * bigMinusOneJacobiEval α β c (2 * (k + 1)) x =
      bigMinusOneJacobiEval α β c (2 * (k + 1) + 1) x +
        bigMinusOneJacobiRecB α β c (2 * (k + 1)) *
          bigMinusOneJacobiEval α β c (2 * (k + 1)) x +
        bigMinusOneJacobiRecU α β c (2 * (k + 1)) *
          bigMinusOneJacobiEval α β c (2 * k + 1) x := by
  rw [bigMinusOneJacobiEval_two_mul α β c (k + 1) x,
    bigMinusOneJacobiEval_two_mul_add_one α β c (k + 1) x,
    bigMinusOneJacobiEval_two_mul_add_one α β c k x]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  set z := (1 - x ^ 2) / (1 - c ^ 2)
  set b := (α + β + 2 * (k : ℂ) + 2) / 2
  set d := (α + 1) / 2
  have hb_odd1 : ((2 * k + 1 : ℕ) + α + β + 1) / 2 = b := by dsimp [b]; push_cast; ring
  have hb_odd2 : ((2 * k + 1 : ℕ) + α + β + 3) / 2 = b + 1 := by dsimp [b]; push_cast; ring
  have hb_even : ((2 * (k + 1) : ℕ) + α + β + 2) / 2 = b + 1 := by dsimp [b]; push_cast; ring
  have hb_next1 : ((2 * (k + 1) + 1 : ℕ) + α + β + 1) / 2 = b + 1 := by dsimp [b]; push_cast; ring
  have hb_next2 : ((2 * (k + 1) + 1 : ℕ) + α + β + 3) / 2 = b + 2 := by dsimp [b]; push_cast; ring
  have hd1 : (α + 3) / 2 = d + 1 := by dsimp [d]; ring
  rw [hb_odd1, hb_odd2, hb_even, hb_next1, hb_next2, hd1]
  have hb1_eq : (α + β + 2 * (k : ℂ) + 4) / 2 = b + 1 := by dsimp [b]; ring
  rw [hb1_eq] at hden3
  set D2 := (ascPochhammer ℂ (k + 1)).eval (b + 1)
  have hD3_eq : (ascPochhammer ℂ (k + 1 + 1)).eval (b + 1) = D2 * (b + (k : ℂ) + 2) := by
    have h := ascPochhammer_succ_eval (k + 1) (b + 1)
    have hcast : b + 1 + ((k + 1 : ℕ) : ℂ) = b + (k : ℂ) + 2 := by push_cast; ring
    rwa [hcast] at h
  have hD2 : D2 ≠ 0 := by
    rw [hD3_eq] at hden3; exact left_ne_zero_of_mul hden3
  have hbk2 : b + (k : ℂ) + 2 ≠ 0 := by
    rw [hD3_eq] at hden3; exact right_ne_zero_of_mul hden3
  have hD1_mul : b * D2 = (ascPochhammer ℂ (k + 1)).eval b * (b + (k : ℂ) + 1) := by
    have h1 := ascPochhammer_eval_succ_left b (k + 1)
    have h2 := ascPochhammer_succ_eval (k + 1) b
    have hcast : b + ((k + 1 : ℕ) : ℂ) = b + (k : ℂ) + 1 := by push_cast; ring
    rw [hcast] at h2
    exact h1.symm.trans h2
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hsplit := ascPochhammer_eval_succ_left b k
    rw [hb0, zero_mul] at hsplit
    rw [hb0] at hden1
    exact hden1 hsplit
  have hbk1 : b + (k : ℂ) + 1 ≠ 0 := by
    intro h0
    have hmul : b * D2 = 0 := by rw [hD1_mul, h0, mul_zero]
    exact mul_ne_zero hb_ne hD2 hmul
  have hD1_eq : (ascPochhammer ℂ (k + 1)).eval b = b * D2 / (b + (k : ℂ) + 1) := by
    rw [eq_div_iff hbk1, hD1_mul]
  set U := clearedHypergeometric (k + 1) (b + 1) d z
  set V := clearedHypergeometric k (b + 1) (d + 1) z
  have hr7 : (d + (k : ℂ)) * clearedHypergeometric k b d z =
      U + (b + (k : ℂ) + 1) * z * V := by
    have h := clearedHypergeometric_contiguous_r7 k b d z
    linear_combination -h
  have hr8 : (b + 1) * clearedHypergeometric (k + 1) (b + 2) (d + 1) z =
      (b + (k : ℂ) + 2) * U + (b + 1 - d) * ((k : ℂ) + 1) * V :=
    clearedHypergeometric_contiguous_r8 k b d z
  have hc_sub : 1 - c ^ 2 ≠ 0 := by
    have : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr hc1.symm) (by intro h; apply hcm1; linear_combination h)
  have hc_add : c + 1 ≠ 0 := by intro h; apply hcm1; linear_combination h
  have h1c : 1 + c ≠ 0 := by intro h; apply hcm1; linear_combination h
  have heven : Even (2 * (k + 1)) := even_two_mul (k + 1)
  rw [bigMinusOneJacobiRecB_def, bigMinusOneJacobiRecU_def]
  simp only [heven, ↓reduceIte]
  have hα_eq : α = 2 * d - 1 := by dsimp [d]; ring
  have hβ_eq : β = 2 * b - 2 * d - 2 * (k : ℂ) - 1 := by dsimp [b, d]; ring
  have hden_2n2 : α + β + 2 * ((2 * (k + 1) : ℕ) : ℂ) + 2 = 2 * (b + (k : ℂ) + 2) := by
    rw [hα_eq, hβ_eq]; push_cast; ring
  have hden_2n : α + β + 2 * ((2 * (k + 1) : ℕ) : ℂ) = 2 * (b + (k : ℂ) + 1) := by
    rw [hα_eq, hβ_eq]; push_cast; ring
  have hnum_odd1 : α + β + ((2 * k + 1 : ℕ) : ℂ) + 1 = 2 * b := by
    rw [hα_eq, hβ_eq]; push_cast; ring
  have hnum_odd3 : α + β + ((2 * (k + 1) + 1 : ℕ) : ℂ) + 1 = 2 * (b + 1) := by
    rw [hα_eq, hβ_eq]; push_cast; ring
  have hnum_u : α + β + ((2 * (k + 1) : ℕ) : ℂ) = 2 * b := by
    rw [hα_eq, hβ_eq]; push_cast; ring
  have hnum_b : β + ((2 * (k + 1) : ℕ) : ℂ) + 1 = 2 * (b + 1 - d) := by
    rw [hβ_eq]; push_cast; ring
  rw [hD3_eq, hD1_eq, hr7, hden_2n2, hden_2n, hnum_odd1, hnum_odd3, hnum_u, hnum_b]
  have hterm3_sub :
      2 * (b + 1) * (1 - x) / (2 * (1 + c)) *
        clearedHypergeometric (k + 1) (b + 2) (d + 1) z =
      (1 - x) / (1 + c) * ((b + 1) * clearedHypergeometric (k + 1) (b + 2) (d + 1) z) := by
    field_simp [h1c]
  rw [hterm3_sub, hr8, pow_succ (1 - c ^ 2) k]
  have hz_def : z = (1 - x ^ 2) / (1 - c ^ 2) := rfl
  rw [hz_def]
  have hcast_k1 : ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
  have hcast_2k2 : ((2 * (k + 1) : ℕ) : ℂ) = 2 * ((k : ℂ) + 1) := by push_cast; ring
  rw [hcast_k1, hcast_2k2]
  have h2bk1 : 2 * (b + (k : ℂ) + 1) ≠ 0 := mul_ne_zero two_ne_zero hbk1
  have h2bk2 : 2 * (b + (k : ℂ) + 2) ≠ 0 := mul_ne_zero two_ne_zero hbk2
  field_simp [hD2, hbk1, hbk2, hb_ne, hc_sub, hc_add, h1c, h2bk1, h2bk2]
  ring

/-- Non-vanishing predicate for the Pochhammer and recurrence denominators at step $n$ of the
three-term recurrence relation (3.3): every denominator has the form
$\alpha + \beta + 2 r$ for $1 \le r \le n + 1$. -/
def BigMinusOneJacobiRecurrenceValid (α β : ℂ) (n : ℕ) : Prop :=
  ∀ r ≤ n + 1, r ≠ 0 → α + β + 2 * (r : ℂ) ≠ 0

theorem bigMinusOneJacobiRecurrenceValid_def (α β : ℂ) (n : ℕ) :
    BigMinusOneJacobiRecurrenceValid α β n =
      (∀ r ≤ n + 1, r ≠ 0 → α + β + 2 * (r : ℂ) ≠ 0) := by
  unfold BigMinusOneJacobiRecurrenceValid
  rfl

private theorem ascPochhammer_denom_ne_zero_of_valid {α β : ℂ} {n r s : ℕ}
    (h : BigMinusOneJacobiRecurrenceValid α β n)
    (hrs1 : 1 ≤ r) (hrs2 : r + s ≤ n + 2) :
    (ascPochhammer ℂ s).eval ((α + β + 2 * (r : ℂ)) / 2) ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, hj, hjeq⟩
  apply h (r + j) (by omega) (by omega)
  push_cast
  linear_combination 2 * hjeq

/-- Unified three-term recurrence relation (3.3) for `bigMinusOneJacobiEval`
at index $n + 1$:
$$x Q_{n + 1}^{(0)}(x) =
  Q_{n + 2}^{(0)}(x) + b_{n + 1} Q_{n + 1}^{(0)}(x) + u_{n + 1} Q_n^{(0)}(x).$$ -/
theorem bigMinusOneJacobiEval_recurrence_succ (α β c x : ℂ) (n : ℕ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hvalid : BigMinusOneJacobiRecurrenceValid α β (n + 1)) :
    x * bigMinusOneJacobiEval α β c (n + 1) x =
      bigMinusOneJacobiEval α β c (n + 2) x +
        bigMinusOneJacobiRecB α β c (n + 1) * bigMinusOneJacobiEval α β c (n + 1) x +
        bigMinusOneJacobiRecU α β c (n + 1) * bigMinusOneJacobiEval α β c n x := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hden1 : (ascPochhammer ℂ (m + 1)).eval ((α + β + 2 * (m : ℂ) + 2) / 2) ≠ 0 := by
      have harg : (α + β + 2 * (m : ℂ) + 2) / 2 = (α + β + 2 * ((m + 1 : ℕ) : ℂ)) / 2 := by
        push_cast; ring
      rw [harg]
      exact ascPochhammer_denom_ne_zero_of_valid hvalid (by omega) (by omega)
    have hden2 : (ascPochhammer ℂ (m + 1)).eval ((α + β + 2 * (m : ℂ) + 4) / 2) ≠ 0 := by
      have harg : (α + β + 2 * (m : ℂ) + 4) / 2 = (α + β + 2 * ((m + 2 : ℕ) : ℂ)) / 2 := by
        push_cast; ring
      rw [harg]
      exact ascPochhammer_denom_ne_zero_of_valid hvalid (by omega) (by omega)
    exact bigMinusOneJacobiEval_recurrence_odd α β c x m hc1 hcm1 hden1 hden2
  · have h2m2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    have h2m3 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
    rw [h2m2, h2m3]
    have hden1 : (ascPochhammer ℂ (m + 1)).eval ((α + β + 2 * (m : ℂ) + 2) / 2) ≠ 0 := by
      have harg : (α + β + 2 * (m : ℂ) + 2) / 2 = (α + β + 2 * ((m + 1 : ℕ) : ℂ)) / 2 := by
        push_cast; ring
      rw [harg]
      exact ascPochhammer_denom_ne_zero_of_valid hvalid (by omega) (by omega)
    have hden3 : (ascPochhammer ℂ (m + 2)).eval ((α + β + 2 * (m : ℂ) + 4) / 2) ≠ 0 := by
      have harg : (α + β + 2 * (m : ℂ) + 4) / 2 = (α + β + 2 * ((m + 2 : ℕ) : ℂ)) / 2 := by
        push_cast; ring
      rw [harg]
      exact ascPochhammer_denom_ne_zero_of_valid hvalid (by omega) (by omega)
    exact bigMinusOneJacobiEval_recurrence_even_succ α β c x m hc1 hcm1 hden1 hden3

/-- Polynomial form of the three-term recurrence relation (3.3) in
$\mathbb{C}[X]$:
$$Q_{n + 2}^{(0)}(X) =
  (X - C(b_{n + 1})) Q_{n + 1}^{(0)}(X) - C(u_{n + 1}) Q_n^{(0)}(X).$$ -/
theorem bigMinusOneJacobiPoly_add_two (α β c : ℂ) (n : ℕ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hvalid : BigMinusOneJacobiRecurrenceValid α β (n + 1)) :
    bigMinusOneJacobiPoly α β c (n + 2) =
      (X - C (bigMinusOneJacobiRecB α β c (n + 1))) * bigMinusOneJacobiPoly α β c (n + 1) -
        C (bigMinusOneJacobiRecU α β c (n + 1)) * bigMinusOneJacobiPoly α β c n := by
  apply Polynomial.funext
  intro x
  simp only [eval_sub, eval_mul, eval_X, eval_C, eval_bigMinusOneJacobiPoly]
  have h := bigMinusOneJacobiEval_recurrence_succ α β c x n hc1 hcm1 hvalid
  linear_combination -h

/-- Identification of the big $-1$ Jacobi polynomials $Q_n^{(0)}(X; \alpha, \beta, c)$ with the
canonical monic three-term recurrence family `Polynomial.monicThreeTerm`:
$$Q_n^{(0)}(X; \alpha, \beta, c) =
  \mathrm{monicThreeTerm}(b(\alpha, \beta, c), u(\alpha, \beta, c))_n.$$ -/
theorem bigMinusOneJacobiPoly_eq_monicThreeTerm (α β c : ℂ) (n : ℕ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hvalid : ∀ r ≤ n, r ≠ 0 → α + β + 2 * (r : ℂ) ≠ 0) :
    bigMinusOneJacobiPoly α β c n =
      Polynomial.monicThreeTerm
        (bigMinusOneJacobiRecB α β c) (bigMinusOneJacobiRecU α β c) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [monicThreeTerm_one]
    apply bigMinusOneJacobiPoly_one α β c hcm1
    simpa using hvalid 1 (by omega) (by omega)
  | more m ih0 ih1 =>
    have hv : BigMinusOneJacobiRecurrenceValid α β (m + 1) := by
      intro r hr hrne
      exact hvalid r (by omega) hrne
    rw [bigMinusOneJacobiPoly_add_two α β c m hc1 hcm1 hv,
      monicThreeTerm_add_two,
      ih1 (fun r hr hrne ↦ hvalid r (by omega) hrne),
      ih0 (fun r hr hrne ↦ hvalid r (by omega) hrne)]

/-- Every big $-1$ Jacobi polynomial $Q_n^{(0)}(X; \alpha, \beta, c)$ is monic whenever its
recurrence denominators up to degree $n$ are non-zero. -/
theorem monic_bigMinusOneJacobiPoly (α β c : ℂ) (n : ℕ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hvalid : ∀ r ≤ n, r ≠ 0 → α + β + 2 * (r : ℂ) ≠ 0) :
    (bigMinusOneJacobiPoly α β c n).Monic := by
  rw [bigMinusOneJacobiPoly_eq_monicThreeTerm α β c n hc1 hcm1 hvalid]
  exact Polynomial.monic_monicThreeTerm _ _ n

/-- Exact degree $\mathrm{natDegree}(Q_n^{(0)}(X; \alpha, \beta, c)) = n$ whenever the recurrence
denominators up to degree $n$ are non-zero. -/
theorem natDegree_bigMinusOneJacobiPoly (α β c : ℂ) (n : ℕ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hvalid : ∀ r ≤ n, r ≠ 0 → α + β + 2 * (r : ℂ) ≠ 0) :
    (bigMinusOneJacobiPoly α β c n).natDegree = n := by
  rw [bigMinusOneJacobiPoly_eq_monicThreeTerm α β c n hc1 hcm1 hvalid]
  exact Polynomial.natDegree_monicThreeTerm _ _ n

/-! ## Section 3: Lemma 3.4 and Two-Step Recurrence Factorization -/

/-- Lemma 3.4 (`\label{lem:2}`, line 652) shift identity for $b_n$ when $\alpha = -2N - 1$:
$$\widehat{b}_n := -b_{n + 2N + 1}(-2N - 1, \beta, c) = b_n(2N + 1, \beta, -c).$$ -/
theorem bigMinusOneJacobiRecB_shift_alpha_neg (N n : ℕ) (β c : ℂ)
    (h1 : (2 * (N : ℂ) + 1) + β + 2 * (n : ℂ) ≠ 0)
    (h2 : (2 * (N : ℂ) + 1) + β + 2 * (n : ℂ) + 2 ≠ 0) :
    -bigMinusOneJacobiRecB (-2 * (N : ℂ) - 1) β c (n + (2 * N + 1)) =
      bigMinusOneJacobiRecB (2 * (N : ℂ) + 1) β (-c) n := by
  rw [bigMinusOneJacobiRecB_def, bigMinusOneJacobiRecB_def]
  have hpar : Even (n + (2 * N + 1)) ↔ ¬ Even n := by
    rw [Nat.even_add, Nat.not_even_iff_odd]
    simp
  have hd1 : -2 * (N : ℂ) - 1 + β + 2 * ((n + (2 * N + 1) : ℕ) : ℂ) =
      (2 * (N : ℂ) + 1) + β + 2 * (n : ℂ) := by push_cast; ring
  by_cases hn : Even n
  · have hodd : ¬ Even (n + (2 * N + 1)) := by rwa [hpar, not_not]
    simp only [hn, hodd, ↓reduceIte]
    rw [hd1]
    have hfrac1 :
        (c + 1) * (β + ((n + (2 * N + 1) : ℕ) : ℂ)) /
          ((2 * (N : ℂ) + 1) + β + 2 * (n : ℂ)) =
        (c + 1) + (-c - 1) * (n : ℂ) / ((2 * (N : ℂ) + 1) + β + 2 * (n : ℂ)) := by
      rw [← sub_eq_iff_eq_add, ← sub_div, div_eq_iff h1]; push_cast; ring
    have hfrac2 :
        (c - 1) * (((n + (2 * N + 1) : ℕ) : ℂ) + 1) /
          ((2 * (N : ℂ) + 1) + β + 2 * (n : ℂ) + 2) =
        (c - 1) + (-c + 1) * (β + (n : ℂ) + 1) / ((2 * (N : ℂ) + 1) + β + 2 * (n : ℂ) + 2) := by
      rw [← sub_eq_iff_eq_add, ← sub_div, div_eq_iff h2]; push_cast; ring
    rw [hfrac1, hfrac2]
    ring
  · have heven : Even (n + (2 * N + 1)) := hpar.mpr hn
    simp only [hn, heven, ↓reduceIte]
    rw [hd1]
    have hfrac1 :
        (c - 1) * ((n + (2 * N + 1) : ℕ) : ℂ) /
          ((2 * (N : ℂ) + 1) + β + 2 * (n : ℂ)) =
        (c - 1) + (-c + 1) * (β + (n : ℂ)) / ((2 * (N : ℂ) + 1) + β + 2 * (n : ℂ)) := by
      rw [← sub_eq_iff_eq_add, ← sub_div, div_eq_iff h1]; push_cast; ring
    have hfrac2 :
        (c + 1) * (β + ((n + (2 * N + 1) : ℕ) : ℂ) + 1) /
          ((2 * (N : ℂ) + 1) + β + 2 * (n : ℂ) + 2) =
        (c + 1) + (-c - 1) * ((n : ℂ) + 1) / ((2 * (N : ℂ) + 1) + β + 2 * (n : ℂ) + 2) := by
      rw [← sub_eq_iff_eq_add, ← sub_div, div_eq_iff h2]; push_cast; ring
    rw [hfrac1, hfrac2]
    ring

/-- Lemma 3.4 (`\label{lem:2}`, line 653) shift identity for $u_n$ when $\alpha = -2N - 1$:
$$\widehat{u}_n := u_{n + 2N + 1}(-2N - 1, \beta, c) = u_n(2N + 1, \beta, -c).$$ -/
theorem bigMinusOneJacobiRecU_shift_alpha_neg (N n : ℕ) (β c : ℂ) :
    bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1) β c (n + (2 * N + 1)) =
      bigMinusOneJacobiRecU (2 * (N : ℂ) + 1) β (-c) n := by
  rw [bigMinusOneJacobiRecU_def, bigMinusOneJacobiRecU_def]
  have hpar : Even (n + (2 * N + 1)) ↔ ¬ Even n := by
    rw [Nat.even_add, Nat.not_even_iff_odd]
    simp
  by_cases hn : Even n
  · have hodd : ¬ Even (n + (2 * N + 1)) := by rwa [hpar, not_not]
    simp only [hn, hodd, ↓reduceIte]
    have hd : (-2 * (N : ℂ) - 1 + β + 2 * ((n + (2 * N + 1) : ℕ) : ℂ)) ^ 2 =
        (2 * (N : ℂ) + 1 + β + 2 * (n : ℂ)) ^ 2 := by push_cast; ring
    rw [hd]; push_cast; ring
  · have heven : Even (n + (2 * N + 1)) := hpar.mpr hn
    simp only [hn, heven, ↓reduceIte]
    have hd : (-2 * (N : ℂ) - 1 + β + 2 * ((n + (2 * N + 1) : ℕ) : ℂ)) ^ 2 =
        (2 * (N : ℂ) + 1 + β + 2 * (n : ℂ)) ^ 2 := by push_cast; ring
    rw [hd]; push_cast; ring

/-- Lemma 3.4 (`\label{lem:2}`, line 665) shift identity for $b_n$ when $\beta = -2N - 1$:
$$\widetilde{b}_n := b_{n + 2N + 1}(\alpha, -2N - 1, c) = b_n(\alpha, 2N + 1, -c).$$ -/
theorem bigMinusOneJacobiRecB_shift_beta_neg (N n : ℕ) (α c : ℂ) :
    bigMinusOneJacobiRecB α (-2 * (N : ℂ) - 1) c (n + (2 * N + 1)) =
      bigMinusOneJacobiRecB α (2 * (N : ℂ) + 1) (-c) n := by
  rw [bigMinusOneJacobiRecB_def, bigMinusOneJacobiRecB_def]
  have hpar : Even (n + (2 * N + 1)) ↔ ¬ Even n := by
    rw [Nat.even_add, Nat.not_even_iff_odd]
    simp
  by_cases hn : Even n
  · have hodd : ¬ Even (n + (2 * N + 1)) := by rwa [hpar, not_not]
    simp only [hn, hodd, ↓reduceIte]
    have hd1 : α + (-2 * (N : ℂ) - 1) + 2 * ((n + (2 * N + 1) : ℕ) : ℂ) =
        α + (2 * (N : ℂ) + 1) + 2 * (n : ℂ) := by push_cast; ring
    rw [hd1]; push_cast; ring
  · have heven : Even (n + (2 * N + 1)) := hpar.mpr hn
    simp only [hn, heven, ↓reduceIte]
    have hd1 : α + (-2 * (N : ℂ) - 1) + 2 * ((n + (2 * N + 1) : ℕ) : ℂ) =
        α + (2 * (N : ℂ) + 1) + 2 * (n : ℂ) := by push_cast; ring
    rw [hd1]; push_cast; ring

/-- Lemma 3.4 (`\label{lem:2}`, line 667) shift identity for $u_n$ when $\beta = -2N - 1$:
$$\widetilde{u}_n := u_{n + 2N + 1}(\alpha, -2N - 1, c) = u_n(\alpha, 2N + 1, -c).$$ -/
theorem bigMinusOneJacobiRecU_shift_beta_neg (N n : ℕ) (α c : ℂ) :
    bigMinusOneJacobiRecU α (-2 * (N : ℂ) - 1) c (n + (2 * N + 1)) =
      bigMinusOneJacobiRecU α (2 * (N : ℂ) + 1) (-c) n := by
  rw [bigMinusOneJacobiRecU_def, bigMinusOneJacobiRecU_def]
  have hpar : Even (n + (2 * N + 1)) ↔ ¬ Even n := by
    rw [Nat.even_add, Nat.not_even_iff_odd]
    simp
  by_cases hn : Even n
  · have hodd : ¬ Even (n + (2 * N + 1)) := by rwa [hpar, not_not]
    simp only [hn, hodd, ↓reduceIte]
    have hd : (α + (-2 * (N : ℂ) - 1) + 2 * ((n + (2 * N + 1) : ℕ) : ℂ)) ^ 2 =
        (α + (2 * (N : ℂ) + 1) + 2 * (n : ℂ)) ^ 2 := by push_cast; ring
    rw [hd]; push_cast; ring
  · have heven : Even (n + (2 * N + 1)) := hpar.mpr hn
    simp only [hn, heven, ↓reduceIte]
    have hd : (α + (-2 * (N : ℂ) - 1) + 2 * ((n + (2 * N + 1) : ℕ) : ℂ)) ^ 2 =
        (α + (2 * (N : ℂ) + 1) + 2 * (n : ℂ)) ^ 2 := by push_cast; ring
    rw [hd]; push_cast; ring

/-- Lemma 3.4 (`\label{lem:2}`, lines 644–655 & 685–690) recurrence relation for the
$\alpha = -2N - 1$ quotient polynomials $Q_n^{(0)}(x; 2N + 1, \beta, -c)$ (with the repaired
$+Q_{n + 1}^{(0)}$ sign):
$$x Q_{n + 1}^{(0)}(x; 2N + 1, \beta, -c) =
  Q_{n + 2}^{(0)}(x; 2N + 1, \beta, -c) +
  \widehat{b}_{n + 1} Q_{n + 1}^{(0)}(x; 2N + 1, \beta, -c) +
  \widehat{u}_{n + 1} Q_n^{(0)}(x; 2N + 1, \beta, -c),$$
where $\widehat{b}_k = -b_{k + 2N + 1}(-2N - 1, \beta, c) = b_k(2N + 1, \beta, -c)$ and
$\widehat{u}_k = u_{k + 2N + 1}(-2N - 1, \beta, c) = u_k(2N + 1, \beta, -c)$. -/
theorem bigMinusOneJacobiEval_lemma_3_4_alpha (N n : ℕ) (β c x : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hvalid : BigMinusOneJacobiRecurrenceValid (2 * (N : ℂ) + 1) β (n + 1)) :
    x * bigMinusOneJacobiEval (2 * (N : ℂ) + 1) β (-c) (n + 1) x =
      bigMinusOneJacobiEval (2 * (N : ℂ) + 1) β (-c) (n + 2) x +
        (-bigMinusOneJacobiRecB (-2 * (N : ℂ) - 1) β c (n + 1 + (2 * N + 1))) *
          bigMinusOneJacobiEval (2 * (N : ℂ) + 1) β (-c) (n + 1) x +
        bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1) β c (n + 1 + (2 * N + 1)) *
          bigMinusOneJacobiEval (2 * (N : ℂ) + 1) β (-c) n x := by
  have h1 : (2 * (N : ℂ) + 1) + β + 2 * ((n + 1 : ℕ) : ℂ) ≠ 0 :=
    hvalid (n + 1) (by omega) (by omega)
  have h2 : (2 * (N : ℂ) + 1) + β + 2 * ((n + 1 : ℕ) : ℂ) + 2 ≠ 0 := by
    have h := hvalid (n + 2) (by omega) (by omega)
    push_cast at h ⊢; convert h using 1; ring
  rw [bigMinusOneJacobiRecB_shift_alpha_neg N (n + 1) β c h1 h2,
    bigMinusOneJacobiRecU_shift_alpha_neg N (n + 1) β c]
  have hmc1 : -c ≠ 1 := by intro h; apply hcm1; linear_combination -h
  have hmcm1 : -c ≠ -1 := by intro h; apply hc1; linear_combination -h
  exact bigMinusOneJacobiEval_recurrence_succ (2 * (N : ℂ) + 1) β (-c) x n hmc1 hmcm1 hvalid

/-- Lemma 3.4 (`\label{lem:2}`, lines 685–690) signed-argument recurrence from the proof of
Lemma 3.4:
$$x (-1)^{n + 1} Q_{n + 1}^{(0)}(-x; 2N + 1, \beta, -c) =
  (-1)^{n + 2} Q_{n + 2}^{(0)}(-x; 2N + 1, \beta, -c) +
  b_{n + 1 + 2N + 1}(-2N - 1, \beta, c) (-1)^{n + 1} Q_{n + 1}^{(0)}(-x; 2N + 1, \beta, -c) +
  u_{n + 1 + 2N + 1}(-2N - 1, \beta, c) (-1)^n Q_n^{(0)}(-x; 2N + 1, \beta, -c).$$ -/
theorem bigMinusOneJacobiEval_lemma_3_4_alpha_signed (N n : ℕ) (β c x : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hvalid : BigMinusOneJacobiRecurrenceValid (2 * (N : ℂ) + 1) β (n + 1)) :
    x * ((-1 : ℂ) ^ (n + 1) * bigMinusOneJacobiEval (2 * (N : ℂ) + 1) β (-c) (n + 1) (-x)) =
      (-1 : ℂ) ^ (n + 2) * bigMinusOneJacobiEval (2 * (N : ℂ) + 1) β (-c) (n + 2) (-x) +
        bigMinusOneJacobiRecB (-2 * (N : ℂ) - 1) β c (n + 1 + (2 * N + 1)) *
          ((-1 : ℂ) ^ (n + 1) * bigMinusOneJacobiEval (2 * (N : ℂ) + 1) β (-c) (n + 1) (-x)) +
        bigMinusOneJacobiRecU (-2 * (N : ℂ) - 1) β c (n + 1 + (2 * N + 1)) *
          ((-1 : ℂ) ^ n * bigMinusOneJacobiEval (2 * (N : ℂ) + 1) β (-c) n (-x)) := by
  have h := bigMinusOneJacobiEval_lemma_3_4_alpha N n β c (-x) hc1 hcm1 hvalid
  have hp1 : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by rw [pow_succ]; ring
  have hp2 : (-1 : ℂ) ^ (n + 2) = (-1 : ℂ) ^ n := by
    rw [show n + 2 = n + 1 + 1 by omega, pow_succ, hp1]; ring
  rw [hp1, hp2]
  linear_combination ((-1 : ℂ) ^ n) * h

/-- Lemma 3.4 (`\label{lem:2}`, lines 656–669) recurrence relation for the $\beta = -2N - 1$
quotient polynomials $Q_n^{(0)}(x; \alpha, 2N + 1, -c)$:
$$x Q_{n + 1}^{(0)}(x; \alpha, 2N + 1, -c) =
  Q_{n + 2}^{(0)}(x; \alpha, 2N + 1, -c) +
  \widetilde{b}_{n + 1} Q_{n + 1}^{(0)}(x; \alpha, 2N + 1, -c) +
  \widetilde{u}_{n + 1} Q_n^{(0)}(x; \alpha, 2N + 1, -c),$$
where $\widetilde{b}_k = b_{k + 2N + 1}(\alpha, -2N - 1, c) = b_k(\alpha, 2N + 1, -c)$ and
$\widetilde{u}_k = u_{k + 2N + 1}(\alpha, -2N - 1, c) = u_k(\alpha, 2N + 1, -c)$. -/
theorem bigMinusOneJacobiEval_lemma_3_4_beta (N n : ℕ) (α c x : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hvalid : BigMinusOneJacobiRecurrenceValid α (2 * (N : ℂ) + 1) (n + 1)) :
    x * bigMinusOneJacobiEval α (2 * (N : ℂ) + 1) (-c) (n + 1) x =
      bigMinusOneJacobiEval α (2 * (N : ℂ) + 1) (-c) (n + 2) x +
        bigMinusOneJacobiRecB α (-2 * (N : ℂ) - 1) c (n + 1 + (2 * N + 1)) *
          bigMinusOneJacobiEval α (2 * (N : ℂ) + 1) (-c) (n + 1) x +
        bigMinusOneJacobiRecU α (-2 * (N : ℂ) - 1) c (n + 1 + (2 * N + 1)) *
          bigMinusOneJacobiEval α (2 * (N : ℂ) + 1) (-c) n x := by
  rw [bigMinusOneJacobiRecB_shift_beta_neg N (n + 1) α c,
    bigMinusOneJacobiRecU_shift_beta_neg N (n + 1) α c]
  have hmc1 : -c ≠ 1 := by intro h; apply hcm1; linear_combination -h
  have hmcm1 : -c ≠ -1 := by intro h; apply hc1; linear_combination -h
  exact bigMinusOneJacobiEval_recurrence_succ α (2 * (N : ℂ) + 1) (-c) x n hmc1 hmcm1 hvalid

/-- Base case $n = 0$ of Lemma 3.4 (`\label{lem:2}`, lines 644–655) for $\alpha = -2N - 1$:
$$x Q_0^{(0)}(x; 2N + 1, \beta, -c) =
  Q_1^{(0)}(x; 2N + 1, \beta, -c) + \widehat{b}_0 Q_0^{(0)}(x; 2N + 1, \beta, -c),$$
where $\widehat{b}_0 = -b_{2N + 1}(-2N - 1, \beta, c) = b_0(2N + 1, \beta, -c)$. -/
theorem bigMinusOneJacobiEval_lemma_3_4_alpha_zero (N : ℕ) (β c x : ℂ)
    (hc1 : c ≠ 1) (h1 : (2 * (N : ℂ) + 1) + β ≠ 0) (h2 : (2 * (N : ℂ) + 1) + β + 2 ≠ 0) :
    x * bigMinusOneJacobiEval (2 * (N : ℂ) + 1) β (-c) 0 x =
      bigMinusOneJacobiEval (2 * (N : ℂ) + 1) β (-c) 1 x +
        (-bigMinusOneJacobiRecB (-2 * (N : ℂ) - 1) β c (0 + (2 * N + 1))) *
          bigMinusOneJacobiEval (2 * (N : ℂ) + 1) β (-c) 0 x := by
  have h1' : (2 * (N : ℂ) + 1) + β + 2 * ((0 : ℕ) : ℂ) ≠ 0 := by simpa using h1
  have h2' : (2 * (N : ℂ) + 1) + β + 2 * ((0 : ℕ) : ℂ) + 2 ≠ 0 := by simpa using h2
  rw [bigMinusOneJacobiRecB_shift_alpha_neg N 0 β c h1' h2']
  have hmcm1 : -c ≠ -1 := by intro h; apply hc1; linear_combination -h
  exact bigMinusOneJacobiEval_recurrence_zero (2 * (N : ℂ) + 1) β (-c) x hmcm1 h2

/-- Base case $n = 0$ of Lemma 3.4 (`\label{lem:2}`, lines 656–669) for $\beta = -2N - 1$:
$$x Q_0^{(0)}(x; \alpha, 2N + 1, -c) =
  Q_1^{(0)}(x; \alpha, 2N + 1, -c) + \widetilde{b}_0 Q_0^{(0)}(x; \alpha, 2N + 1, -c),$$
where $\widetilde{b}_0 = b_{2N + 1}(\alpha, -2N - 1, c) = b_0(\alpha, 2N + 1, -c)$. -/
theorem bigMinusOneJacobiEval_lemma_3_4_beta_zero (N : ℕ) (α c x : ℂ)
    (hc1 : c ≠ 1) (h2 : α + (2 * (N : ℂ) + 1) + 2 ≠ 0) :
    x * bigMinusOneJacobiEval α (2 * (N : ℂ) + 1) (-c) 0 x =
      bigMinusOneJacobiEval α (2 * (N : ℂ) + 1) (-c) 1 x +
        bigMinusOneJacobiRecB α (-2 * (N : ℂ) - 1) c (0 + (2 * N + 1)) *
          bigMinusOneJacobiEval α (2 * (N : ℂ) + 1) (-c) 0 x := by
  rw [bigMinusOneJacobiRecB_shift_beta_neg N 0 α c]
  have hmcm1 : -c ≠ -1 := by intro h; apply hc1; linear_combination -h
  exact bigMinusOneJacobiEval_recurrence_zero α (2 * (N : ℂ) + 1) (-c) x hmcm1 h2

/-- General two-step recurrence factorization theorem (lines 623–638) for
`Polynomial.monicThreeTerm`: whenever $u_{K + 1} = 0$, every polynomial of degree $K + 1 + m$
factorizes as the degree-$(K + 1)$ polynomial times the monic three-term polynomial with shifted
recurrence coefficients $(b_{n + K + 1}, u_{n + K + 1})$. -/
theorem monicThreeTerm_add_of_eq_zero {R : Type*} [CommRing R]
    (b u : ℕ → R) (K : ℕ) (hK : u (K + 1) = 0) (m : ℕ) :
    Polynomial.monicThreeTerm b u (K + 1 + m) =
      Polynomial.monicThreeTerm b u (K + 1) *
        Polynomial.monicThreeTerm (fun n ↦ b (n + (K + 1))) (fun n ↦ u (n + (K + 1))) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show K + 1 + 1 = K + 2 by omega, monicThreeTerm_add_two, hK, map_zero, zero_mul, sub_zero,
      monicThreeTerm_one, zero_add, mul_comm]
  | more n ih0 ih1 =>
    rw [show K + 1 + (n + 2) = (K + 1 + n) + 2 by omega,
      monicThreeTerm_add_two,
      show K + 1 + n + 1 = K + 1 + (n + 1) by omega,
      ih1, ih0, monicThreeTerm_add_two,
      show K + 1 + (n + 1) = n + 1 + (K + 1) by omega]
    ring

/-- Reflection invariance of `Polynomial.monicThreeTerm`: replacing $X$ by $-X$ and multiplying by
$(-1)^m$ negates the diagonal recurrence coefficients $b_n$ while preserving $u_n$. -/
theorem neg_one_pow_mul_monicThreeTerm_comp_neg_X {R : Type*} [CommRing R]
    (b u : ℕ → R) (m : ℕ) :
    (-1 : R[X]) ^ m * (Polynomial.monicThreeTerm b u m).comp (-X) =
      Polynomial.monicThreeTerm (fun n ↦ -b n) u m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [pow_one, monicThreeTerm_one, sub_comp, X_comp, C_comp, map_neg]
    ring
  | more n ih0 ih1 =>
    rw [monicThreeTerm_add_two, monicThreeTerm_add_two,
      sub_comp, mul_comp, mul_comp, sub_comp, X_comp, C_comp, C_comp, map_neg]
    have hp1 : (-1 : R[X]) ^ (n + 1) = -((-1 : R[X]) ^ n) := by rw [pow_succ]; ring
    have hp2 : (-1 : R[X]) ^ (n + 2) = (-1 : R[X]) ^ n := by
      rw [show n + 2 = n + 1 + 1 by omega, pow_succ, pow_succ]; ring
    rw [← ih1, ← ih0, hp1, hp2]
    ring

/-! ## Errata Counterexample for the Sign Typo in Lemma 3.4 Line 646 -/

/-- Counterexample to the verbatim minus sign in front of $Q_{n + 1}^{(0)}(x; 2N + 1, \beta, -c)$
in Lemma 3.4 (`\label{lem:2}`, line 646): at $N = 1, n = 0, \beta = 1, c = 2, x = 0$, the LHS of
line 645 is $0$, whereas the verbatim RHS with $-Q_{n + 1}^{(0)}(x; 2N + 1, \beta, -c)$ and
$Q_{-1}^{(0)} = 0$ evaluates to $10/3 \neq 0$. -/
theorem lemma_3_4_alpha_sign_typo_counterexample :
    let N : ℕ := 1
    let n : ℕ := 0
    let β : ℂ := 1
    let c : ℂ := 2
    let x : ℂ := 0
    let bhat := -bigMinusOneJacobiRecB (-2 * (N : ℂ) - 1) β c (n + (2 * N + 1))
    x * bigMinusOneJacobiEval (2 * (N : ℂ) + 1) β (-c) n x ≠
      -bigMinusOneJacobiEval (2 * (N : ℂ) + 1) β (-c) (n + 1) x +
        bhat * bigMinusOneJacobiEval (2 * (N : ℂ) + 1) β (-c) n x := by
  dsimp only
  have h1 : (0 + 1 : ℕ) = 2 * 0 + 1 := rfl
  rw [bigMinusOneJacobiEval_zero, h1, bigMinusOneJacobiEval_two_mul_add_one,
    bigMinusOneJacobiRecB_def]
  simp only [Nat.cast_one, Nat.cast_zero, mul_zero, zero_add, pow_zero, mul_one,
    ascPochhammer_one, eval_X, clearedHypergeometric_zero_left]
  have hodd : ¬ Even (2 * 1 + 1) := by decide
  simp only [hodd, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  norm_num

/-! ## Constructive Favard Moment Functional for `Polynomial.monicThreeTerm` -/

/-- Coefficient table $A_{m, k}$ expanding $X^m$ in the monic three-term recurrence basis
$P_k = \mathrm{monicThreeTerm}\ b\ u\ k$:
- $A_{0, 0} = 1$, $A_{0, k + 1} = 0$,
- $A_{m + 1, 0} = b_0 A_{m, 0} + u_1 A_{m, 1}$,
- $A_{m + 1, k + 1} = A_{m, k} + b_{k + 1} A_{m, k + 1} + u_{k + 2} A_{m, k + 2}$. -/
def favardCoeff {R : Type*} [CommRing R] (b u : ℕ → R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => b 0 * favardCoeff b u m 0 + u 1 * favardCoeff b u m 1
  | m + 1, k + 1 =>
      favardCoeff b u m k + b (k + 1) * favardCoeff b u m (k + 1) +
        u (k + 2) * favardCoeff b u m (k + 2)

theorem favardCoeff_eq_zero_of_lt {R : Type*} [CommRing R] (b u : ℕ → R) :
    ∀ {m k : ℕ}, m < k → favardCoeff b u m k = 0
  | 0, _ + 1, _ => rfl
  | m + 1, k + 1, h => by
    simp only [favardCoeff,
      favardCoeff_eq_zero_of_lt b u (by omega : m < k),
      favardCoeff_eq_zero_of_lt b u (by omega : m < k + 1),
      favardCoeff_eq_zero_of_lt b u (by omega : m < k + 2),
      mul_zero, add_zero]

@[simp]
theorem favardCoeff_self {R : Type*} [CommRing R] (b u : ℕ → R) :
    ∀ k : ℕ, favardCoeff b u k k = 1
  | 0 => rfl
  | k + 1 => by
    simp only [favardCoeff, favardCoeff_self b u k,
      favardCoeff_eq_zero_of_lt b u (by omega : k < k + 1),
      favardCoeff_eq_zero_of_lt b u (by omega : k < k + 2),
      mul_zero, add_zero]

/-- Auxiliary $k$-th coordinate functional $L_k : R[X] \to_R R$ defined on monomials by
$L_k(X^m) = A_{m, k}$. -/
noncomputable def favardFunctionalAt {R : Type*} [CommRing R] (b u : ℕ → R) (k : ℕ) :
    R[X] →ₗ[R] R :=
  Polynomial.momentFunctional (fun m ↦ favardCoeff b u m k)

/-- The canonical Favard moment linear functional $L_0 : R[X] \to_R R$ associated to three-term
recurrence sequences $(b_n, u_n)$, normalized by $L_0(1) = 1$ and $L_0(P_n) = 0$ for $n \ge 1$. -/
noncomputable def favardFunctional {R : Type*} [CommRing R] (b u : ℕ → R) :
    R[X] →ₗ[R] R :=
  favardFunctionalAt b u 0

theorem favardFunctional_def {R : Type*} [CommRing R] (b u : ℕ → R) :
    favardFunctional b u = favardFunctionalAt b u 0 := by
  unfold favardFunctional
  rfl

theorem favardFunctionalAt_X_mul_zero {R : Type*} [CommRing R] (b u : ℕ → R) (f : R[X]) :
    favardFunctionalAt b u 0 (X * f) =
      b 0 * favardFunctionalAt b u 0 f + u 1 * favardFunctionalAt b u 1 f := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [mul_add, map_add, map_add, map_add, ihp, ihq]
    ring
  | monomial m c =>
    have hX : X * monomial m c = monomial (m + 1) c := by simp
    rw [hX, favardFunctionalAt, favardFunctionalAt,
      Polynomial.momentFunctional_monomial, Polynomial.momentFunctional_monomial,
      Polynomial.momentFunctional_monomial, favardCoeff]
    ring

theorem favardFunctionalAt_X_mul_succ {R : Type*} [CommRing R] (b u : ℕ → R) (k : ℕ) (f : R[X]) :
    favardFunctionalAt b u (k + 1) (X * f) =
      favardFunctionalAt b u k f + b (k + 1) * favardFunctionalAt b u (k + 1) f +
        u (k + 2) * favardFunctionalAt b u (k + 2) f := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [mul_add, map_add, map_add, map_add, map_add, ihp, ihq]
    ring
  | monomial m c =>
    have hX : X * monomial m c = monomial (m + 1) c := by simp
    rw [hX, favardFunctionalAt, favardFunctionalAt, favardFunctionalAt,
      Polynomial.momentFunctional_monomial, Polynomial.momentFunctional_monomial,
      Polynomial.momentFunctional_monomial, Polynomial.momentFunctional_monomial, favardCoeff]
    ring

theorem favardFunctionalAt_eq_coeff_of_natDegree_le {R : Type*} [CommRing R]
    (b u : ℕ → R) {k : ℕ} {q : R[X]} (hq : q.natDegree ≤ k) :
    favardFunctionalAt b u k q = q.coeff k := by
  rw [favardFunctionalAt, Polynomial.momentFunctional_apply]
  by_cases hmem : k ∈ q.support
  · rw [Finset.sum_eq_single k]
    · rw [favardCoeff_self, mul_one]
    · intro i hi hik
      have hi_le : i ≤ k := (Polynomial.le_natDegree_of_mem_supp i hi).trans hq
      rw [favardCoeff_eq_zero_of_lt b u (lt_of_le_of_ne hi_le hik), mul_zero]
    · intro hk_not
      exact (hk_not hmem).elim
  · rw [Polynomial.notMem_support_iff.mp hmem, Finset.sum_eq_zero]
    intro i hi
    have hi_le : i ≤ k := (Polynomial.le_natDegree_of_mem_supp i hi).trans hq
    have hik : i ≠ k := fun h ↦ hmem (h ▸ hi)
    rw [favardCoeff_eq_zero_of_lt b u (lt_of_le_of_ne hi_le hik), mul_zero]

/-- Fundamental projection identity for `favardFunctional`: for every $n \in \mathbb{N}$ and every
$f \in R[X]$,
$$L_0(f \cdot P_n) = \left(\prod_{j = 0}^{n - 1} u_{j + 1}\right) L_n(f).$$ -/
theorem favardFunctional_mul_monicThreeTerm {R : Type*} [CommRing R]
    (b u : ℕ → R) (n : ℕ) :
    ∀ f : R[X],
      favardFunctional b u (f * Polynomial.monicThreeTerm b u n) =
        (∏ j ∈ range n, u (j + 1)) * favardFunctionalAt b u n f := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro f
    simp [favardFunctional]
  | one =>
    intro f
    rw [Polynomial.monicThreeTerm_one, mul_sub, mul_comm f X, mul_comm f (C (b 0)),
      C_mul', map_sub, map_smul, smul_eq_mul, favardFunctional_def,
      favardFunctionalAt_X_mul_zero, prod_range_one]
    ring
  | more m ih0 ih1 =>
    intro f
    rw [Polynomial.monicThreeTerm_add_two]
    have hsplit : f * ((X - C (b (m + 1))) * Polynomial.monicThreeTerm b u (m + 1) -
        C (u (m + 1)) * Polynomial.monicThreeTerm b u m) =
        (X * f - b (m + 1) • f) * Polynomial.monicThreeTerm b u (m + 1) -
          u (m + 1) • (f * Polynomial.monicThreeTerm b u m) := by
      simp only [smul_eq_C_mul]
      ring
    rw [hsplit, map_sub, map_smul, smul_eq_mul, ih1 (X * f - b (m + 1) • f), ih0 f,
      map_sub, map_smul, smul_eq_mul, favardFunctionalAt_X_mul_succ,
      prod_range_succ _ (m + 1), prod_range_succ _ m]
    ring

/-- Pairwise orthogonality of `Polynomial.monicThreeTerm b u` with respect to
`favardFunctional b u` over any commutative ring. -/
theorem favardFunctional_monicThreeTerm_mul_eq_zero {R : Type*} [CommRing R]
    (b u : ℕ → R) {i j : ℕ} (hij : i ≠ j) :
    favardFunctional b u
      (Polynomial.monicThreeTerm b u i * Polynomial.monicThreeTerm b u j) = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [favardFunctional_mul_monicThreeTerm]
    nontriviality R
    have hdeg : (Polynomial.monicThreeTerm b u i).natDegree ≤ j :=
      (Polynomial.natDegree_monicThreeTerm b u i).le.trans (le_of_lt hlt)
    rw [favardFunctionalAt_eq_coeff_of_natDegree_le b u hdeg,
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((Polynomial.natDegree_monicThreeTerm b u i).trans_lt hlt),
      mul_zero]
  · rw [mul_comm, favardFunctional_mul_monicThreeTerm]
    nontriviality R
    have hdeg : (Polynomial.monicThreeTerm b u j).natDegree ≤ i :=
      (Polynomial.natDegree_monicThreeTerm b u j).le.trans (le_of_lt hgt)
    rw [favardFunctionalAt_eq_coeff_of_natDegree_le b u hdeg,
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((Polynomial.natDegree_monicThreeTerm b u j).trans_lt hgt),
      mul_zero]

/-- Squared-norm identity for `Polynomial.monicThreeTerm b u` under `favardFunctional b u`:
$$L_0(P_n^2) = \prod_{j = 0}^{n - 1} u_{j + 1}.$$ -/
theorem favardFunctional_monicThreeTerm_sq {R : Type*} [CommRing R]
    (b u : ℕ → R) (n : ℕ) :
    favardFunctional b u (Polynomial.monicThreeTerm b u n ^ 2) =
      ∏ j ∈ range n, u (j + 1) := by
  nontriviality R
  rw [sq, favardFunctional_mul_monicThreeTerm,
    favardFunctionalAt_eq_coeff_of_natDegree_le b u
      (Polynomial.natDegree_monicThreeTerm b u n).le]
  have hlead : (Polynomial.monicThreeTerm b u n).coeff n = 1 := by
    have hm : (Polynomial.monicThreeTerm b u n).leadingCoeff = 1 :=
      Polynomial.monic_monicThreeTerm b u n
    rwa [Polynomial.leadingCoeff, Polynomial.natDegree_monicThreeTerm b u n] at hm
  rw [hlead, mul_one]

/-- Constructive Favard theorem for `Polynomial.monicThreeTerm b u`: if $u_{k + 1} \ne 0$ for all
$k \in \mathbb{N}$ over an integral domain $R$, then `Polynomial.monicThreeTerm b u` is an
orthogonal polynomial family with respect to `favardFunctional b u`. -/
theorem isOrthogonalFamily_favardFunctional {R : Type*} [CommRing R] [IsDomain R]
    (b u : ℕ → R) (hu : ∀ k : ℕ, u (k + 1) ≠ 0) :
    Polynomial.IsOrthogonalFamily (favardFunctional b u) (Polynomial.monicThreeTerm b u) := by
  rw [Polynomial.isOrthogonalFamily_iff]
  refine ⟨fun i ↦ ⟨Polynomial.natDegree_monicThreeTerm b u i,
      (Polynomial.monic_monicThreeTerm b u i).ne_zero⟩,
    fun i j hij ↦ favardFunctional_monicThreeTerm_mul_eq_zero b u hij,
    fun i ↦ ?_⟩
  rw [favardFunctional_monicThreeTerm_sq]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hu k

/-! ## Section 3: Concrete Lowering Operators $\tau_\alpha^{2N + 1}$ and $\tau_\beta^{2N + 1}$ -/

/-- The monic degree-$(2N + 1)$ polynomial factor
$M_{\alpha, N}(X) = (X^2 - 1)^N (X - 1) = Q_{2N + 1}^{(0)}(X; -2N - 1, \beta, c)$
from Lemma 3.3 Equation (3.11). -/
noncomputable def bigMinusOneJacobiAlphaFactor (N : ℕ) : ℂ[X] :=
  (X ^ 2 - 1) ^ N * (X - 1)

theorem bigMinusOneJacobiAlphaFactor_def (N : ℕ) :
    bigMinusOneJacobiAlphaFactor N = (X ^ 2 - 1) ^ N * (X - 1) := by
  unfold bigMinusOneJacobiAlphaFactor
  rfl

theorem monic_bigMinusOneJacobiAlphaFactor (N : ℕ) :
    (bigMinusOneJacobiAlphaFactor N).Monic := by
  rw [bigMinusOneJacobiAlphaFactor_def]
  have hm1 : ((X : ℂ[X]) ^ 2 - 1).Monic := by
    simpa using monic_X_pow_sub_C (1 : ℂ) (by omega : 2 ≠ 0)
  exact (hm1.pow N).mul (monic_X_sub_C 1)

theorem natDegree_bigMinusOneJacobiAlphaFactor (N : ℕ) :
    (bigMinusOneJacobiAlphaFactor N).natDegree = 2 * N + 1 := by
  rw [bigMinusOneJacobiAlphaFactor_def]
  have hm1 : ((X : ℂ[X]) ^ 2 - 1).Monic := by
    simpa using monic_X_pow_sub_C (1 : ℂ) (by omega : 2 ≠ 0)
  have hd1 : ((X : ℂ[X]) ^ 2 - 1).natDegree = 2 := by
    simpa using natDegree_X_pow_sub_C (n := 2) (a := (1 : ℂ))
  have hm2 : ((X : ℂ[X]) - 1).Monic := by
    simpa using monic_X_sub_C (1 : ℂ)
  have hd2 : ((X : ℂ[X]) - 1).natDegree = 1 := by
    simpa using natDegree_X_sub_C (1 : ℂ)
  rw [(hm1.pow N).natDegree_mul hm2, hm1.natDegree_pow, hd1, hd2]
  omega

theorem degree_bigMinusOneJacobiAlphaFactor (N : ℕ) :
    (bigMinusOneJacobiAlphaFactor N).degree = (2 * N + 1 : ℕ) := by
  rw [degree_eq_natDegree (monic_bigMinusOneJacobiAlphaFactor N).ne_zero,
    natDegree_bigMinusOneJacobiAlphaFactor]

/-- The monic degree-$(2N + 1)$ polynomial factor
$M_{\beta, N, c}(X) = (X^2 - c^2)^N (X + c) = Q_{2N + 1}^{(0)}(X; \alpha, -2N - 1, c)$
from Lemma 3.3 Equation (3.12). -/
noncomputable def bigMinusOneJacobiBetaFactor (N : ℕ) (c : ℂ) : ℂ[X] :=
  (X ^ 2 - C c ^ 2) ^ N * (X + C c)

theorem bigMinusOneJacobiBetaFactor_def (N : ℕ) (c : ℂ) :
    bigMinusOneJacobiBetaFactor N c = (X ^ 2 - C c ^ 2) ^ N * (X + C c) := by
  unfold bigMinusOneJacobiBetaFactor
  rfl

theorem monic_bigMinusOneJacobiBetaFactor (N : ℕ) (c : ℂ) :
    (bigMinusOneJacobiBetaFactor N c).Monic := by
  rw [bigMinusOneJacobiBetaFactor_def]
  have hm1 : ((X : ℂ[X]) ^ 2 - C c ^ 2).Monic := by
    rw [← map_pow]
    exact monic_X_pow_sub_C (c ^ 2) (by omega : 2 ≠ 0)
  have hm2 : ((X : ℂ[X]) + C c).Monic := by
    simpa [sub_neg_eq_add] using monic_X_sub_C (-c)
  exact (hm1.pow N).mul hm2

theorem natDegree_bigMinusOneJacobiBetaFactor (N : ℕ) (c : ℂ) :
    (bigMinusOneJacobiBetaFactor N c).natDegree = 2 * N + 1 := by
  rw [bigMinusOneJacobiBetaFactor_def]
  have hm1 : ((X : ℂ[X]) ^ 2 - C c ^ 2).Monic := by
    rw [← map_pow]
    exact monic_X_pow_sub_C (c ^ 2) (by omega : 2 ≠ 0)
  have hd1 : ((X : ℂ[X]) ^ 2 - C c ^ 2).natDegree = 2 := by
    rw [← map_pow]
    exact natDegree_X_pow_sub_C (n := 2) (a := c ^ 2)
  have hm2 : ((X : ℂ[X]) + C c).Monic := by
    simpa [sub_neg_eq_add] using monic_X_sub_C (-c)
  have hd2 : ((X : ℂ[X]) + C c).natDegree = 1 := by
    simp
  rw [(hm1.pow N).natDegree_mul hm2, hm1.natDegree_pow, hd1, hd2]
  omega

theorem degree_bigMinusOneJacobiBetaFactor (N : ℕ) (c : ℂ) :
    (bigMinusOneJacobiBetaFactor N c).degree = (2 * N + 1 : ℕ) := by
  rw [degree_eq_natDegree (monic_bigMinusOneJacobiBetaFactor N c).ne_zero,
    natDegree_bigMinusOneJacobiBetaFactor]

/-- Concrete $\mathbb{C}$-linear operator
$\tau_\alpha^{2N + 1} : \mathbb{C}[X] \to_{\mathbb{C}} \mathbb{C}[X]$ realized as monic polynomial
division `Polynomial.divByMonicHom` by $M_{\alpha, N}(X) = (X^2 - 1)^N (X - 1)$. -/
noncomputable def tauAlphaIter (N : ℕ) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  Polynomial.divByMonicHom (bigMinusOneJacobiAlphaFactor N)

theorem tauAlphaIter_apply (N : ℕ) (p : ℂ[X]) :
    tauAlphaIter N p = p /ₘ bigMinusOneJacobiAlphaFactor N := by
  unfold tauAlphaIter
  rfl

/-- Concrete $\mathbb{C}$-linear operator
$\tau_\beta^{2N + 1} : \mathbb{C}[X] \to_{\mathbb{C}} \mathbb{C}[X]$ realized as monic polynomial
division `Polynomial.divByMonicHom` by $M_{\beta, N, c}(X) = (X^2 - c^2)^N (X + c)$. -/
noncomputable def tauBetaIter (N : ℕ) (c : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  Polynomial.divByMonicHom (bigMinusOneJacobiBetaFactor N c)

theorem tauBetaIter_apply (N : ℕ) (c : ℂ) (p : ℂ[X]) :
    tauBetaIter N c p = p /ₘ bigMinusOneJacobiBetaFactor N c := by
  unfold tauBetaIter
  rfl

/-- Proof of lines 803 and 812 in Theorem 3.5: for $0 \le j < 2N + 1$,
$$\tau_\alpha^{2N + 1}\!\left(Q_j^{(0)}(X; -2N - 1, \beta, c)\right) = 0.$$ -/
theorem tauAlphaIter_bigMinusOneJacobiPoly_of_lt (N j : ℕ) (β c : ℂ)
    (hj : j < 2 * N + 1) (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hvalid : ∀ r ≤ j, r ≠ 0 → (-2 * (N : ℂ) - 1) + β + 2 * (r : ℂ) ≠ 0) :
    tauAlphaIter N (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c j) = 0 := by
  rw [tauAlphaIter_apply, divByMonic_eq_zero_iff (monic_bigMinusOneJacobiAlphaFactor N),
    degree_bigMinusOneJacobiAlphaFactor]
  exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
    ((natDegree_bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c j hc1 hcm1 hvalid).trans_lt hj))

/-- Proof of lines 817–818 in Theorem 3.5 from Lemma 3.3 (`\label{id:bmonejfactbe1}`,
`bigMinusOneJacobiPoly_factor_alpha_neg`): for $m \ge 0$,
$$\tau_\alpha^{2N + 1}\!\left(Q_{2N + 1 + m}^{(0)}(X; -2N - 1, \beta, c)\right) =
  (-1)^m Q_m^{(0)}(-X; 2N + 1, \beta, -c).$$ -/
theorem tauAlphaIter_bigMinusOneJacobiPoly_add (N m : ℕ) (β c : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hβ : ∀ k ≤ N,
      (((m / 2 : ℕ) : ℂ) + if Even m then 0 else 1) + (β + 1) / 2 + (k : ℂ) ≠ 0) :
    tauAlphaIter N (bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c (2 * N + 1 + m)) =
      (-1 : ℂ[X]) ^ m * (bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c) m).comp (-X) := by
  rw [tauAlphaIter_apply, bigMinusOneJacobiPoly_factor_alpha_neg N m β c hc1 hcm1 hβ]
  have hmul : C ((-1 : ℂ) ^ m) * (X ^ 2 - 1) ^ N * (X - 1) *
      (bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c) m).comp (-X) =
      bigMinusOneJacobiAlphaFactor N *
        ((-1 : ℂ[X]) ^ m * (bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c) m).comp (-X)) := by
    rw [bigMinusOneJacobiAlphaFactor_def, map_pow, map_neg, map_one]; ring
  rw [hmul, mul_divByMonic_cancel_left _ (monic_bigMinusOneJacobiAlphaFactor N)]

/-- Analog of lines 803 and 812 for $\beta = -2N - 1$: for $0 \le j < 2N + 1$,
$$\tau_\beta^{2N + 1}\!\left(Q_j^{(0)}(X; \alpha, -2N - 1, c)\right) = 0.$$ -/
theorem tauBetaIter_bigMinusOneJacobiPoly_of_lt (N j : ℕ) (α c : ℂ)
    (hj : j < 2 * N + 1) (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hvalid : ∀ r ≤ j, r ≠ 0 → α + (-2 * (N : ℂ) - 1) + 2 * (r : ℂ) ≠ 0) :
    tauBetaIter N c (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c j) = 0 := by
  rw [tauBetaIter_apply, divByMonic_eq_zero_iff (monic_bigMinusOneJacobiBetaFactor N c),
    degree_bigMinusOneJacobiBetaFactor]
  exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
    ((natDegree_bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c j hc1 hcm1 hvalid).trans_lt hj))

/-- Analog of lines 817–818 for $\beta = -2N - 1$ from Lemma 3.3 (`\label{id:bmonejfactal1}`,
`bigMinusOneJacobiPoly_factor_beta_neg`): for $m \ge 0$,
$$\tau_\beta^{2N + 1}\!\left(Q_{2N + 1 + m}^{(0)}(X; \alpha, -2N - 1, c)\right) =
  Q_m^{(0)}(X; \alpha, 2N + 1, -c).$$ -/
theorem tauBetaIter_bigMinusOneJacobiPoly_add (N m : ℕ) (α c : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hα : ∀ k ≤ N,
      ((α + 1) / 2 + ((m / 2 : ℕ) : ℂ) + if Even m then 0 else 1) + (k : ℂ) ≠ 0) :
    tauBetaIter N c (bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c (2 * N + 1 + m)) =
      bigMinusOneJacobiPoly α (2 * (N : ℂ) + 1) (-c) m := by
  rw [tauBetaIter_apply, bigMinusOneJacobiPoly_factor_beta_neg N m α c hc1 hcm1 hα]
  have hmul : (X ^ 2 - C c ^ 2) ^ N * (X + C c) *
      bigMinusOneJacobiPoly α (2 * (N : ℂ) + 1) (-c) m =
      bigMinusOneJacobiBetaFactor N c *
        bigMinusOneJacobiPoly α (2 * (N : ℂ) + 1) (-c) m := by
    rw [bigMinusOneJacobiBetaFactor_def]
  rw [hmul, mul_divByMonic_cancel_left _ (monic_bigMinusOneJacobiBetaFactor N c)]

/-- The reflected linear functional $\mathbf{u}_1 \in \mathbb{P}'$ of Theorem 3.5 (line 770):
$$\langle \mathbf{u}_1, f(X) \rangle := \langle \mathbf{u}_{\text{shifted}}, f(-X) \rangle.$$ -/
noncomputable def reflectFunctional (u : ℂ[X] →ₗ[ℂ] ℂ) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun f := u (f.comp (-X))
  map_add' f g := by rw [add_comp, map_add]
  map_smul' r f := by rw [smul_comp, map_smul, RingHom.id_apply]

@[simp]
theorem reflectFunctional_apply (u : ℂ[X] →ₗ[ℂ] ℂ) (f : ℂ[X]) :
    reflectFunctional u f = u (f.comp (-X)) := by
  unfold reflectFunctional
  rfl

end

end Papers.arxiv_2308_13583
