module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Connecting exceptional
   orthogonal polynomials of different kind", arXiv:2310.16674,
   https://arxiv.org/abs/2310.16674, DOI: https://doi.org/10.1063/5.0186779. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16674.ExceptionalJacobiDefs

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# $X_m$-Jacobi Miki Operators, Appendix B, and Literature Link (`arxiv-2310.16674`)

Formalizes the Miki--Tsujimoto differential-operator representations for type I, II, and III
$X_m$-Jacobi polynomials, the Appendix B mixed parameter-shift identity (Eq. (2.12)),
and the Gómez-Ullate--Marcellán--Milson conversion (Eq. (2.11)) in both algebraic and
`Real.Gamma` forms, with sharp pole counterexamples.

## Main declarations

* `Papers.arxiv_2310_16674.xJacobiI_eq_miki_operator`, `xJacobiI_miki_pole_sharpness`,
  `xJacobiII_eq_miki_operator`, `xJacobiII_miki_pole_sharpness`, `xJacobiIII_eq_miki_operator`,
  `xJacobiIII_miki_pole_sharpness`
* `Papers.arxiv_2310_16674.monicJacobi_eq_identity`, `monicJacobi_eq_identity_pole_disproof`
* `Papers.arxiv_2310_16674.gomezUllateJacobi`, `gomezUllateJacobi_def`,
  `gomezUllateJacobi_eq_xJacobiII_algebraic`, `gomezUllateJacobi_eq_xJacobiII`,
  `gomezUllateJacobi_pole_disproof`

## Source correspondence

* `main.tex`, Section II.3 (Eqs. (2.11)--(2.12), lines 278--359) and Appendix B (lines 849--898).

## Formalization notes

* `xJacobiI_miki_pole_sharpness`, `xJacobiII_miki_pole_sharpness`, `xJacobiIII_miki_pole_sharpness`,
  `monicJacobi_eq_identity_pole_disproof`, and `gomezUllateJacobi_pole_disproof` witness the
  binomial and Gamma poles documented in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace Papers.arxiv_2310_16674

section XJacobiOperators

variable (K : Type*) [Field K] [CharZero K]

/-- Miki--Tsujimoto differential-operator representation of `xJacobiI K α β m n` away from
`Ring.choose (α - β + 2m) m = 0` and `Ring.choose (α + β + 2n) n = 0`. -/
theorem xJacobiI_eq_miki_operator {α β : K} {m n : ℕ}
    (hm : Ring.choose (α - β + 2 * (m : K)) m ≠ 0)
    (hn : Ring.choose (α + β + 2 * (n : K)) n ≠ 0) :
    xJacobiI K α β m n =
      C ((β + (n : K) - (m : K))⁻¹) *
        (monicJacobi K α (-β) m *
            ((1 + X) * derivative (monicJacobi K α β n) + C β * monicJacobi K α β n) -
          (1 + X) * derivative (monicJacobi K α (-β) m) * monicJacobi K α β n) := by
  have hm' : Ring.choose (α + (-β) + 2 * (m : K)) m ≠ 0 := by convert hm using 2; ring
  rw [xJacobiI_def, derivative_monicJacobi hm', derivative_monicJacobi hn]
  ring

/-- Pole sharpness for `xJacobiI_eq_miki_operator`: at `α = 0, β = 2, m = 1, n = 0`,
`Ring.choose (α - β + 2m) m = 0` annihilates `monicJacobi K 0 (-2) 1 = 0` on the right-hand side
while `xJacobiI K 0 2 1 0 = -(1 + X) ≠ 0`. -/
theorem xJacobiI_miki_pole_sharpness :
    Ring.choose ((0 : K) - 2 + 2 * ((1 : ℕ) : K)) 1 = 0 ∧
      xJacobiI K 0 2 1 0 ≠
        C ((2 + ((0 : ℕ) : K) - ((1 : ℕ) : K))⁻¹) *
          (monicJacobi K 0 (-2) 1 *
              ((1 + X) * derivative (monicJacobi K 0 2 0) + C 2 * monicJacobi K 0 2 0) -
            (1 + X) * derivative (monicJacobi K 0 (-2) 1) * monicJacobi K 0 2 0) := by
  have hz : Ring.choose ((0 : K) + (-2) + 2 * (1 : ℕ)) 1 = 0 := by
    rw [Ring.choose_one_right]; push_cast; ring
  refine ⟨by rw [Ring.choose_one_right]; push_cast; ring, ?_⟩
  rw [xJacobiI_def, monicJacobi_eq_zero_of_choose_eq_zero hz]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.sub_self, monicJacobi_zero, derivative_zero,
    derivative_one, mul_zero, zero_mul, sub_zero, add_zero, zero_sub, mul_one]
  intro heq
  have hev := congrArg (eval (0 : K)) heq
  simp only [eval_mul, eval_neg, eval_C, eval_add, eval_one, eval_X, eval_zero] at hev
  norm_num at hev

/-- Miki--Tsujimoto differential-operator representation of `xJacobiII K α β m n` away from
`Ring.choose (β - α + 2m) m = 0` and `Ring.choose (α + β + 2n) n = 0`. -/
theorem xJacobiII_eq_miki_operator {α β : K} {m n : ℕ}
    (hm : Ring.choose (β - α + 2 * (m : K)) m ≠ 0)
    (hn : Ring.choose (α + β + 2 * (n : K)) n ≠ 0) :
    xJacobiII K α β m n =
      C (((m : K) - (n : K) - α)⁻¹) *
        (monicJacobi K (-α) β m *
            ((1 - X) * derivative (monicJacobi K α β n) - C α * monicJacobi K α β n) -
          (1 - X) * derivative (monicJacobi K (-α) β m) * monicJacobi K α β n) := by
  have hm' : Ring.choose (-α + β + 2 * (m : K)) m ≠ 0 := by convert hm using 2; ring
  rw [xJacobiII_def, derivative_monicJacobi hm', derivative_monicJacobi hn]
  ring

/-- Pole sharpness for `xJacobiII_eq_miki_operator` at `α = 2, β = 0, m = 1, n = 0`, where
`Ring.choose (β - α + 2m) m = 0`. -/
theorem xJacobiII_miki_pole_sharpness :
    Ring.choose ((0 : K) - 2 + 2 * ((1 : ℕ) : K)) 1 = 0 ∧
      xJacobiII K 2 0 1 0 ≠
        C ((((1 : ℕ) : K) - ((0 : ℕ) : K) - 2)⁻¹) *
          (monicJacobi K (-2) 0 1 *
              ((1 - X) * derivative (monicJacobi K 2 0 0) - C 2 * monicJacobi K 2 0 0) -
            (1 - X) * derivative (monicJacobi K (-2) 0 1) * monicJacobi K 2 0 0) := by
  have hz : Ring.choose ((-2 : K) + 0 + 2 * (1 : ℕ)) 1 = 0 := by
    rw [Ring.choose_one_right]; push_cast; ring
  refine ⟨by rw [Ring.choose_one_right]; push_cast; ring, ?_⟩
  rw [xJacobiII_def, monicJacobi_eq_zero_of_choose_eq_zero hz]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.sub_self, monicJacobi_zero, derivative_zero,
    derivative_one, mul_zero, zero_mul, sub_zero, zero_sub, mul_one]
  intro heq
  have hev := congrArg (eval (0 : K)) heq
  simp only [eval_mul, eval_neg, eval_C, eval_sub, eval_one, eval_X, eval_zero] at hev
  norm_num at hev

/-- Miki--Tsujimoto differential-operator representation of `xJacobiIII K α β m n` for `m + 1 ≤ n`
away from `Ring.choose (-α - β + 2m) m = 0` and `Ring.choose (α + β + 2(n - m - 1)) (n - m) = 0`.
-/
theorem xJacobiIII_eq_miki_operator {α β : K} {m n : ℕ} (h : m + 1 ≤ n)
    (hm : Ring.choose (-α - β + 2 * (m : K)) m ≠ 0)
    (hn : Ring.choose (α + β + 2 * ((n - m - 1 : ℕ) : K)) (n - m) ≠ 0) :
    xJacobiIII K α β m n =
      C ((α + β + (n : K) - 2 * (m : K) - 1)⁻¹) *
        (monicJacobi K (-α) (-β) m *
            ((X ^ 2 - 1) * derivative (monicJacobi K α β (n - m - 1)) +
              (C (α + β) * X + C (α - β)) * monicJacobi K α β (n - m - 1)) +
          (1 - X ^ 2) * derivative (monicJacobi K (-α) (-β) m) *
            monicJacobi K α β (n - m - 1)) := by
  have hm' : Ring.choose (-α + -β + 2 * (m : K)) m ≠ 0 := by convert hm using 2; ring
  have hn' : Ring.choose (α + β + 2 * ((n - m - 1 : ℕ) : K)) ((n - m - 1) + 1) ≠ 0 := by
    rwa [show n - m - 1 + 1 = n - m by omega]
  have hA9 := one_sub_X_sq_mul_derivative_monicJacobi hn'
  have hop : (X ^ 2 - 1) * derivative (monicJacobi K α β (n - m - 1)) +
      (C (α + β) * X + C (α - β)) * monicJacobi K α β (n - m - 1) =
      C (α + β + (n : K) - (m : K) - 1) * monicJacobi K (α - 1) (β - 1) (n - m) := by
    rw [show n - m - 1 + 1 = n - m by omega] at hA9
    have hcoeff : ((n - m - 1 : ℕ) : K) + α + β = α + β + (n : K) - (m : K) - 1 := by
      have h1 : n - m - 1 + 1 = n - m := by omega
      have h2 : (n - m) + m = n := by omega
      have hc1 : ((n - m - 1 : ℕ) : K) + 1 = ((n - m : ℕ) : K) := by exact_mod_cast h1
      have hc2 : ((n - m : ℕ) : K) + (m : K) = (n : K) := by exact_mod_cast h2
      linear_combination hc1 + hc2
    have hc_op : C (α - β) * monicJacobi K α β (n - m - 1) =
        -C (β - α) * monicJacobi K α β (n - m - 1) := by
      rw [← map_neg, show -(β - α) = α - β by ring]
    rw [hcoeff] at hA9
    linear_combination -hA9 + hc_op
  rw [xJacobiIII_of_ge K α β h, hop, derivative_monicJacobi hm']
  ring

/-- Pole sharpness for `xJacobiIII_eq_miki_operator` at `α = 1, β = 1, m = 1, n = 2`, where
`Ring.choose (-α - β + 2m) m = 0`. -/
theorem xJacobiIII_miki_pole_sharpness :
    Ring.choose (-(1 : K) - 1 + 2 * ((1 : ℕ) : K)) 1 = 0 ∧
      xJacobiIII K 1 1 1 2 ≠
        C ((1 + 1 + ((2 : ℕ) : K) - 2 * ((1 : ℕ) : K) - 1)⁻¹) *
          (monicJacobi K (-1) (-1) 1 *
              ((X ^ 2 - 1) * derivative (monicJacobi K 1 1 (2 - 1 - 1)) +
                (C (1 + 1) * X + C (1 - 1)) * monicJacobi K 1 1 (2 - 1 - 1)) +
            (1 - X ^ 2) * derivative (monicJacobi K (-1) (-1) 1) *
              monicJacobi K 1 1 (2 - 1 - 1)) := by
  have hz : Ring.choose ((-1 : K) + (-1) + 2 * (1 : ℕ)) 1 = 0 := by
    rw [Ring.choose_one_right]; push_cast; ring
  refine ⟨by rw [Ring.choose_one_right]; push_cast; ring, ?_⟩
  rw [xJacobiIII_of_ge K 1 1 (by omega), monicJacobi_eq_zero_of_choose_eq_zero hz]
  simp only [Nat.cast_one, Nat.cast_ofNat, show (2 : ℕ) - 1 - 1 = 0 by omega, monicJacobi_zero,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, sub_self, map_zero, map_one, one_mul]
  intro heq
  have hev := congrArg (eval (0 : K)) heq
  simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_zero] at hev
  norm_num at hev

/-- Mixed-parameter monic Jacobi contiguous identity away from the degree-reduction locus
`Ring.choose (2m - α + β - 2) m = 0`:
`(α + 1) \widehat{P}_m^{(-α-1,β-1)}(X) + m (1 - X) \widehat{P}_{m-1}^{(-α,β)}(X)`
`= (α + 1 - m) \widehat{P}_m^{(-α-2,β)}(X)`. -/
theorem monicJacobi_eq_identity {α β : K} {m : ℕ}
    (h : Ring.choose (2 * (m : K) - α + β - 2) m ≠ 0) :
    C (α + 1) * monicJacobi K (-α - 1) (β - 1) m +
        C (m : K) * (1 - X) * monicJacobi K (-α) β (m - 1) =
      C (α + 1 - (m : K)) * monicJacobi K (-α - 2) β m :=
  monicJacobi_mixed_param_shift h

/-- Pole disproof for `monicJacobi_eq_identity` at `m = 1, α = 0, β = 0`. -/
theorem monicJacobi_eq_identity_pole_disproof :
    Ring.choose (2 * ((1 : ℕ) : K) - 0 + 0 - 2) 1 = 0 ∧
      C ((0 : K) + 1) * monicJacobi K (-(0 : K) - 1) (0 - 1) 1 +
          C ((1 : ℕ) : K) * (1 - X) * monicJacobi K (-(0 : K)) 0 (1 - 1) ≠
        C ((0 : K) + 1 - (1 : ℕ)) * monicJacobi K (-(0 : K) - 2) 0 1 :=
  monicJacobi_mixed_param_shift_pole_sharpness K

/-- Gómez-Ullate--Marcellán--Milson type-II $X_m$-Jacobi polynomial `\widehat{P}_{m,n}^{(α,β)}`
defined directly in terms of classical Jacobi polynomials `jacobiPoly` for `m ≤ n`:
`((-1)^m / (α + 1 + n - m)) * (((n - m + α + β + 1) / 2) * (X - 1) *`
`P_m^{(-α-1,β-1)}(X) * P_{n-m-1}^{(α+2,β)}(X)`
`+ (α + 1 - m) * P_m^{(-α-2,β)}(X) * P_{n-m}^{(α+1,β-1)}(X))`
(with the first term omitted when `n = m`). -/
noncomputable def gomezUllateJacobi (α β : K) (m n : ℕ) : K[X] :=
  if n = m then
    C ((-1 : K) ^ m / (α + 1) * (α + 1 - (m : K))) * jacobiPoly K (-α - 2) β m
  else if m + 1 ≤ n then
    C ((-1 : K) ^ m / (α + 1 + (n : K) - (m : K))) *
      (C (((n - m : ℕ) : K) + α + β + 1) * C (2 : K)⁻¹ * (X - 1) *
          jacobiPoly K (-α - 1) (β - 1) m * jacobiPoly K (α + 2) β (n - m - 1) +
        C (α + 1 - (m : K)) * jacobiPoly K (-α - 2) β m *
          jacobiPoly K (α + 1) (β - 1) (n - m))
  else 0

/-- Definitional expansion of `gomezUllateJacobi`. -/
theorem gomezUllateJacobi_def (α β : K) (m n : ℕ) :
    gomezUllateJacobi K α β m n =
      if n = m then
        C ((-1 : K) ^ m / (α + 1) * (α + 1 - (m : K))) * jacobiPoly K (-α - 2) β m
      else if m + 1 ≤ n then
        C ((-1 : K) ^ m / (α + 1 + (n : K) - (m : K))) *
          (C (((n - m : ℕ) : K) + α + β + 1) * C (2 : K)⁻¹ * (X - 1) *
              jacobiPoly K (-α - 1) (β - 1) m * jacobiPoly K (α + 2) β (n - m - 1) +
            C (α + 1 - (m : K)) * jacobiPoly K (-α - 2) β m *
              jacobiPoly K (α + 1) (β - 1) (n - m))
      else 0 :=
  rfl

/-- Algebraic normalization conversion between `gomezUllateJacobi` and `xJacobiII` over any
characteristic-zero field `K`: for `m ≤ n`, away from the Jacobi degree-reduction poles
`Ring.choose (2m - α + β - 2) m = 0` and `Ring.choose (2(n - m) + α + β) (n - m) = 0`
(and away from `α + 1 + n - 2m = 0`). -/
theorem gomezUllateJacobi_eq_xJacobiII_algebraic {α β : K} {m n : ℕ} (h : m ≤ n)
    (h1 : Ring.choose (2 * (m : K) - α + β - 2) m ≠ 0)
    (h2 : Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m) ≠ 0)
    (hden : α + 1 + (n : K) - 2 * (m : K) ≠ 0) :
    gomezUllateJacobi K α β m n =
      C ((-1 : K) ^ m * (α + 1 + (n : K) - 2 * (m : K)) / (α + 1 + (n : K) - (m : K)) *
          (Ring.choose (2 * (m : K) - α + β - 2) m *
            Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m) / (2 : K) ^ n)) *
        xJacobiII K (α + 1) (β - 1) m (n - m) := by
  have hm1 : Ring.choose (-α - 1 + (β - 1) + 2 * (m : K)) m ≠ 0 := by convert h1 using 2; ring
  have hm2 : Ring.choose (-α - 2 + β + 2 * (m : K)) m ≠ 0 := by convert h1 using 2; ring
  have hn2 : Ring.choose (α + 1 + (β - 1) + 2 * ((n - m : ℕ) : K)) (n - m) ≠ 0 := by
    convert h2 using 2; ring
  have hid := monicJacobi_eq_identity (K := K) (α := α) (β := β) (m := m) h1
  have hcast : ((n - m : ℕ) : K) = (n : K) - (m : K) := Nat.cast_sub h
  have hden' : (m : K) - ((n - m : ℕ) : K) - (α + 1) = -(α + 1 + (n : K) - 2 * (m : K)) := by
    rw [hcast]; ring
  have hinv : (α + 1 + (n : K) - 2 * (m : K)) * ((m : K) - ((n - m : ℕ) : K) - (α + 1))⁻¹ = -1 := by
    rw [hden', inv_neg]
    have hmul := mul_inv_cancel₀ hden
    linear_combination -hmul
  have hpref : (-1 : K) ^ m * (α + 1 + (n : K) - 2 * (m : K)) / (α + 1 + (n : K) - (m : K)) *
        (Ring.choose (2 * (m : K) - α + β - 2) m *
          Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m) / (2 : K) ^ n) *
        ((m : K) - ((n - m : ℕ) : K) - (α + 1))⁻¹ =
      -((-1 : K) ^ m / (α + 1 + (n : K) - (m : K)) *
        (Ring.choose (2 * (m : K) - α + β - 2) m *
          Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m) / (2 : K) ^ n)) := by
    calc _ = ((-1 : K) ^ m / (α + 1 + (n : K) - (m : K)) *
            (Ring.choose (2 * (m : K) - α + β - 2) m *
              Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m) / (2 : K) ^ n)) *
            ((α + 1 + (n : K) - 2 * (m : K)) *
              ((m : K) - ((n - m : ℕ) : K) - (α + 1))⁻¹) := by ring
      _ = _ := by rw [hinv]; ring
  have hRHS_common : C ((-1 : K) ^ m * (α + 1 + (n : K) - 2 * (m : K)) /
        (α + 1 + (n : K) - (m : K)) * (Ring.choose (2 * (m : K) - α + β - 2) m *
          Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m) / (2 : K) ^ n)) *
      xJacobiII K (α + 1) (β - 1) m (n - m) =
      C ((-1 : K) ^ m / (α + 1 + (n : K) - (m : K)) *
        (Ring.choose (2 * (m : K) - α + β - 2) m *
          Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m) / (2 : K) ^ n)) *
      (C ((n - m : ℕ) : K) * (X - 1) * monicJacobi K (-α - 1) (β - 1) m *
          monicJacobi K (α + 2) β (n - m - 1) +
        C (α + 1 - (m : K)) * monicJacobi K (-α - 2) β m *
          monicJacobi K (α + 1) (β - 1) (n - m)) := by
    rw [xJacobiII_def, ← mul_assoc, ← map_mul, hpref, map_neg,
      show -(α + 1) = -α - 1 by ring, show -α - 1 + 1 = -α by ring,
      show α + 1 + 1 = α + 2 by ring, show β - 1 + 1 = β by ring]
    have hbr : -(monicJacobi K (-α - 1) (β - 1) m *
          (C ((n - m : ℕ) : K) * (1 - X) * monicJacobi K (α + 2) β (n - m - 1) -
            C (α + 1) * monicJacobi K (α + 1) (β - 1) (n - m)) -
        C (m : K) * (1 - X) * monicJacobi K (-α) β (m - 1) *
          monicJacobi K (α + 1) (β - 1) (n - m)) =
        C ((n - m : ℕ) : K) * (X - 1) * monicJacobi K (-α - 1) (β - 1) m *
          monicJacobi K (α + 2) β (n - m - 1) +
        (C (α + 1) * monicJacobi K (-α - 1) (β - 1) m +
          C (m : K) * (1 - X) * monicJacobi K (-α) β (m - 1)) *
          monicJacobi K (α + 1) (β - 1) (n - m) := by ring
    rw [neg_mul]
    rw [show -(C ((-1 : K) ^ m / (α + 1 + (n : K) - (m : K)) *
          (Ring.choose (2 * (m : K) - α + β - 2) m *
            Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m) / (2 : K) ^ n)) *
        (monicJacobi K (-α - 1) (β - 1) m *
            (C ((n - m : ℕ) : K) * (1 - X) * monicJacobi K (α + 2) β (n - m - 1) -
              C (α + 1) * monicJacobi K (α + 1) (β - 1) (n - m)) -
          C (m : K) * (1 - X) * monicJacobi K (-α) β (m - 1) *
            monicJacobi K (α + 1) (β - 1) (n - m))) =
        C ((-1 : K) ^ m / (α + 1 + (n : K) - (m : K)) *
          (Ring.choose (2 * (m : K) - α + β - 2) m *
            Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m) / (2 : K) ^ n)) *
        (-(monicJacobi K (-α - 1) (β - 1) m *
            (C ((n - m : ℕ) : K) * (1 - X) * monicJacobi K (α + 2) β (n - m - 1) -
              C (α + 1) * monicJacobi K (α + 1) (β - 1) (n - m)) -
          C (m : K) * (1 - X) * monicJacobi K (-α) β (m - 1) *
            monicJacobi K (α + 1) (β - 1) (n - m))) by ring]
    rw [hbr, hid]
  rw [hRHS_common]
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [gomezUllateJacobi_def, ite_eq_left rfl, Nat.sub_self,
      jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi hm2]
    simp only [Nat.cast_zero, map_zero, zero_mul, zero_add, monicJacobi_zero, mul_one,
      Ring.choose_zero_right]
    rw [show -α - 2 + β + 2 * (m : K) = 2 * (m : K) - α + β - 2 by ring,
      ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
      show α + 1 + (m : K) - (m : K) = α + 1 by ring]
    congr 2; ring
  · have hge : m + 1 ≤ n := hlt
    have hn1 : 1 ≤ n - m := by omega
    have h2' : Ring.choose ((α + 1) + (β - 1) + 2 * ((n - m : ℕ) : K)) (n - m) ≠ 0 := by
      convert h2 using 2; ring
    have hch_n1 : Ring.choose (α + 2 + β + 2 * ((n - m - 1 : ℕ) : K)) (n - m - 1) ≠ 0 := by
      rw [ringChoose_jacobi_ne_zero_iff] at h2' ⊢
      intro k hk h0
      apply h2' (k + 1) (by omega)
      rw [Nat.cast_sub hn1, Nat.cast_one] at h0
      push_cast; linear_combination h0
    have hs_rel : ((n - m : ℕ) : K) * Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m) =
        (((n - m : ℕ) : K) + α + β + 1) *
          Ring.choose (α + 2 + β + 2 * ((n - m - 1 : ℕ) : K)) (n - m - 1) := by
      have hstep := Ring.choose_smul_choose (2 * ((n - m : ℕ) : K) + α + β)
        (show n - m - 1 ≤ n - m by omega)
      have hsub_eq : n - m - (n - m - 1) = 1 := by omega
      have hch_nat : (n - m).choose (n - m - 1) = n - m := by
        have hs : n - m = (n - m - 1) + 1 := by omega
        nth_rw 1 [hs]; rw [Nat.choose_succ_self_right, ← hs]
      rw [hsub_eq, hch_nat, nsmul_eq_mul, Ring.choose_one_right] at hstep
      have ha_eq : α + 2 + β + 2 * ((n - m - 1 : ℕ) : K) = 2 * ((n - m : ℕ) : K) + α + β := by
        rw [Nat.cast_sub hn1, Nat.cast_one]; ring
      have hb_eq : 2 * ((n - m : ℕ) : K) + α + β - ((n - m - 1 : ℕ) : K) =
          ((n - m : ℕ) : K) + α + β + 1 := by
        rw [Nat.cast_sub hn1, Nat.cast_one]; ring
      rw [ha_eq, ← hb_eq]
      calc ((n - m : ℕ) : K) * Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m)
          = Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m - 1) *
              (2 * ((n - m : ℕ) : K) + α + β - ((n - m - 1 : ℕ) : K)) := hstep
        _ = (2 * ((n - m : ℕ) : K) + α + β - ((n - m - 1 : ℕ) : K)) *
              Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m - 1) := by ring
    rw [gomezUllateJacobi_def, ite_eq_right hlt.ne', ite_eq_left hge,
      jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi hm1,
      jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi hch_n1,
      jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi hm2,
      jacobiPoly_eq_choose_div_two_pow_mul_monicJacobi hn2]
    have ha_m1 : -α - 1 + (β - 1) + 2 * (m : K) = 2 * (m : K) - α + β - 2 := by ring
    have ha_m2 : -α - 2 + β + 2 * (m : K) = 2 * (m : K) - α + β - 2 := by ring
    have ha_n2 : α + 1 + (β - 1) + 2 * ((n - m : ℕ) : K) =
        2 * ((n - m : ℕ) : K) + α + β := by ring
    have ha_n1 : α + 2 + β + 2 * ((n - m - 1 : ℕ) : K) =
        2 * ((n - m : ℕ) : K) + α + β := by
      rw [Nat.cast_sub hn1, Nat.cast_one]; ring
    rw [ha_m1, ha_m2, ha_n2]
    have h2n : (2 : K) ^ n = (2 : K) ^ m * (2 : K) ^ (n - m) := by
      rw [← pow_add, show m + (n - m) = n by omega]
    have h2nm : (2 : K) ^ (n - m) = (2 : K) * (2 : K) ^ (n - m - 1) := by
      nth_rw 1 [show n - m = (n - m - 1) + 1 by omega]; rw [pow_succ]; ring
    have hc1 : (((n - m : ℕ) : K) + α + β + 1) * (2 : K)⁻¹ *
          (Ring.choose (2 * (m : K) - α + β - 2) m / (2 : K) ^ m) *
          (Ring.choose (α + 2 + β + 2 * ((n - m - 1 : ℕ) : K)) (n - m - 1) /
            (2 : K) ^ (n - m - 1)) =
        (Ring.choose (2 * (m : K) - α + β - 2) m *
          Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m) / (2 : K) ^ n) *
          ((n - m : ℕ) : K) := by
      have h2_ne : (2 : K) ≠ 0 := two_ne_zero
      have h2m_ne : (2 : K) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
      have h2nm1_ne : (2 : K) ^ (n - m - 1) ≠ 0 := pow_ne_zero (n - m - 1) two_ne_zero
      rw [h2n, h2nm, ha_n1]
      rw [ha_n1] at hs_rel
      have hs' : (((n - m : ℕ) : K) + α + β + 1) *
            Ring.choose (((n - m : ℕ) : K) * 2 + α + β) (n - m - 1) =
          ((n - m : ℕ) : K) * Ring.choose (((n - m : ℕ) : K) * 2 + α + β) (n - m) := by
        simpa [mul_comm (2 : K)] using hs_rel.symm
      field_simp [h2_ne, h2m_ne, h2nm1_ne]
      exact hs'
    have hc2 : (α + 1 - (m : K)) *
          (Ring.choose (2 * (m : K) - α + β - 2) m / (2 : K) ^ m) *
          (Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m) / (2 : K) ^ (n - m)) =
        (Ring.choose (2 * (m : K) - α + β - 2) m *
          Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m) / (2 : K) ^ n) *
          (α + 1 - (m : K)) := by
      rw [h2n]; ring
    let P : K[X] := (X - 1) * monicJacobi K (-α - 1) (β - 1) m *
      monicJacobi K (α + 2) β (n - m - 1)
    let Q : K[X] := monicJacobi K (-α - 2) β m * monicJacobi K (α + 1) (β - 1) (n - m)
    have hL : C (((n - m : ℕ) : K) + α + β + 1) * C (2 : K)⁻¹ * (X - 1) *
          (C (Ring.choose (2 * (m : K) - α + β - 2) m / (2 : K) ^ m) *
            monicJacobi K (-α - 1) (β - 1) m) *
          (C (Ring.choose (α + 2 + β + 2 * ((n - m - 1 : ℕ) : K)) (n - m - 1) /
              (2 : K) ^ (n - m - 1)) * monicJacobi K (α + 2) β (n - m - 1)) +
        C (α + 1 - (m : K)) *
          (C (Ring.choose (2 * (m : K) - α + β - 2) m / (2 : K) ^ m) *
            monicJacobi K (-α - 2) β m) *
          (C (Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m) / (2 : K) ^ (n - m)) *
            monicJacobi K (α + 1) (β - 1) (n - m)) =
        C ((((n - m : ℕ) : K) + α + β + 1) * (2 : K)⁻¹ *
          (Ring.choose (2 * (m : K) - α + β - 2) m / (2 : K) ^ m) *
          (Ring.choose (α + 2 + β + 2 * ((n - m - 1 : ℕ) : K)) (n - m - 1) /
            (2 : K) ^ (n - m - 1))) * P +
        C ((α + 1 - (m : K)) *
          (Ring.choose (2 * (m : K) - α + β - 2) m / (2 : K) ^ m) *
          (Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m) / (2 : K) ^ (n - m))) * Q := by
      dsimp [P, Q]; simp only [map_mul]; ring
    have hR : C (Ring.choose (2 * (m : K) - α + β - 2) m *
          Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m) / (2 : K) ^ n) *
        (C ((n - m : ℕ) : K) * (X - 1) * monicJacobi K (-α - 1) (β - 1) m *
            monicJacobi K (α + 2) β (n - m - 1) +
          C (α + 1 - (m : K)) * monicJacobi K (-α - 2) β m *
            monicJacobi K (α + 1) (β - 1) (n - m)) =
        C ((Ring.choose (2 * (m : K) - α + β - 2) m *
          Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m) / (2 : K) ^ n) *
          ((n - m : ℕ) : K)) * P +
        C ((Ring.choose (2 * (m : K) - α + β - 2) m *
          Ring.choose (2 * ((n - m : ℕ) : K) + α + β) (n - m) / (2 : K) ^ n) *
          (α + 1 - (m : K))) * Q := by
      dsimp [P, Q]; simp only [map_mul]; ring
    rw [hL, hc1, hc2, ← hR, ← mul_assoc, ← map_mul]

/-- Real Gamma normalization conversion between `gomezUllateJacobi` and `xJacobiII`: for `m ≤ n`,
away from the Gamma poles `m - α + β - 1 + k ≠ 0` and `n - m + α + β + 1 + k ≠ 0` (`k : ℕ`) and
away from `α + 1 + n - 2m = 0`. -/
theorem gomezUllateJacobi_eq_xJacobiII {α β : ℝ} {m n : ℕ} (h : m ≤ n)
    (hm_pole : ∀ k : ℕ, (m : ℝ) - α + β - 1 ≠ -(k : ℝ))
    (hn_pole : ∀ k : ℕ, ((n - m : ℕ) : ℝ) + α + β + 1 ≠ -(k : ℝ))
    (hden : α + 1 + (n : ℝ) - 2 * (m : ℝ) ≠ 0) :
    gomezUllateJacobi ℝ α β m n =
      C ((-1 : ℝ) ^ m * (α + 1 + (n : ℝ) - 2 * (m : ℝ)) / (α + 1 + (n : ℝ) - (m : ℝ)) *
          (Real.Gamma (2 * (m : ℝ) - α + β - 1) *
            Real.Gamma (2 * (n : ℝ) - 2 * (m : ℝ) + α + β + 1) /
            (2 ^ n * (m ! : ℝ) * ((n - m)! : ℝ) * Real.Gamma ((m : ℝ) - α + β - 1) *
              Real.Gamma ((n : ℝ) - (m : ℝ) + α + β + 1)))) *
        xJacobiII ℝ (α + 1) (β - 1) m (n - m) := by
  have h1 : Ring.choose (2 * (m : ℝ) - α + β - 2) m ≠ 0 := by
    have hr := ringChoose_jacobi_ne_zero_of_add_ne_neg_nat
      (α := -α - 2) (β := β) (n := m) (fun k ↦ by
        have hk := hm_pole k; intro h0; apply hk; linear_combination h0)
    convert hr using 2; ring
  have h2 : Ring.choose (2 * ((n - m : ℕ) : ℝ) + α + β) (n - m) ≠ 0 := by
    have hr := ringChoose_jacobi_ne_zero_of_add_ne_neg_nat
      (α := α + 1) (β := β - 1) (n := n - m) (fun k ↦ by
        have hk := hn_pole k; intro h0; apply hk; linear_combination h0)
    convert hr using 2; ring
  rw [gomezUllateJacobi_eq_xJacobiII_algebraic ℝ h h1 h2 hden]
  congr 2
  have hG1 := Real.Gamma_add_nat_div_Gamma_eq ((m : ℝ) - α + β - 1) hm_pole (n := m)
  have hG2 := Real.Gamma_add_nat_div_Gamma_eq (((n - m : ℕ) : ℝ) + α + β + 1) hn_pole (n := n - m)
  have hC1 : (m ! : ℝ) * Ring.choose (2 * (m : ℝ) - α + β - 2) m =
      Real.Gamma (2 * (m : ℝ) - α + β - 1) / Real.Gamma ((m : ℝ) - α + β - 1) := by
    have hf : (m ! : ℝ) * Ring.choose (((m : ℝ) - α + β - 1) + (m : ℝ) - 1) m =
        (ascPochhammer ℝ m).eval ((m : ℝ) - α + β - 1) := by
      have h1' : (m ! : ℝ) * Ring.multichoose ((m : ℝ) - α + β - 1) m =
          (ascPochhammer ℕ m).smeval ((m : ℝ) - α + β - 1) := by
        simpa [nsmul_eq_mul] using
          Ring.factorial_nsmul_multichoose_eq_ascPochhammer ((m : ℝ) - α + β - 1) m
      rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1'
    rw [show ((m : ℝ) - α + β - 1) + (m : ℝ) - 1 = 2 * (m : ℝ) - α + β - 2 by ring] at hf
    rw [hf, ← hG1, show (m : ℝ) - α + β - 1 + (m : ℝ) = 2 * (m : ℝ) - α + β - 1 by ring]
  have hC2 : ((n - m)! : ℝ) * Ring.choose (2 * ((n - m : ℕ) : ℝ) + α + β) (n - m) =
      Real.Gamma (2 * (n : ℝ) - 2 * (m : ℝ) + α + β + 1) /
        Real.Gamma ((n : ℝ) - (m : ℝ) + α + β + 1) := by
    have hf : ((n - m)! : ℝ) * Ring.choose ((((n - m : ℕ) : ℝ) + α + β + 1) +
        ((n - m : ℕ) : ℝ) - 1) (n - m) =
        (ascPochhammer ℝ (n - m)).eval (((n - m : ℕ) : ℝ) + α + β + 1) := by
      have h1' : ((n - m)! : ℝ) * Ring.multichoose (((n - m : ℕ) : ℝ) + α + β + 1) (n - m) =
          (ascPochhammer ℕ (n - m)).smeval (((n - m : ℕ) : ℝ) + α + β + 1) := by
        simpa [nsmul_eq_mul] using
          Ring.factorial_nsmul_multichoose_eq_ascPochhammer (((n - m : ℕ) : ℝ) + α + β + 1)
            (n - m)
      rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1'
    rw [show (((n - m : ℕ) : ℝ) + α + β + 1) + ((n - m : ℕ) : ℝ) - 1 =
      2 * ((n - m : ℕ) : ℝ) + α + β by ring] at hf
    rw [hf, ← hG2, Nat.cast_sub h]
    ring_nf
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hk_ne : ((n - m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hGm : Real.Gamma ((m : ℝ) - α + β - 1) ≠ 0 := Real.Gamma_ne_zero hm_pole
  have hGn : Real.Gamma ((n : ℝ) - (m : ℝ) + α + β + 1) ≠ 0 := by
    rw [← Nat.cast_sub h]; exact Real.Gamma_ne_zero hn_pole
  have hChoose1 : Ring.choose (2 * (m : ℝ) - α + β - 2) m =
      Real.Gamma (2 * (m : ℝ) - α + β - 1) / ((m ! : ℝ) * Real.Gamma ((m : ℝ) - α + β - 1)) := by
    field_simp [hm_ne, hGm] at hC1 ⊢; linarith
  have hChoose2 : Ring.choose (2 * ((n - m : ℕ) : ℝ) + α + β) (n - m) =
      Real.Gamma (2 * (n : ℝ) - 2 * (m : ℝ) + α + β + 1) /
        (((n - m)! : ℝ) * Real.Gamma ((n : ℝ) - (m : ℝ) + α + β + 1)) := by
    field_simp [hk_ne, hGn] at hC2 ⊢; linarith
  rw [hChoose1, hChoose2]
  field_simp [hm_ne, hk_ne, h2n, hGm, hGn]

/-- Pole disproof for `gomezUllateJacobi_eq_xJacobiII_algebraic`: at `α = 1, β = 1, m = 1, n = 1`,
`Ring.choose (2m - α + β - 2) m = 0` annihilates the right-hand side while
`gomezUllateJacobi K 1 1 1 1 ≠ 0` (`jacobiPoly K (-3) 1 1 = -2 ≠ 0`). -/
theorem gomezUllateJacobi_pole_disproof :
    Ring.choose (2 * ((1 : ℕ) : K) - 1 + 1 - 2) 1 = 0 ∧
      gomezUllateJacobi K 1 1 1 1 ≠
        C ((-1 : K) ^ 1 * (1 + 1 + ((1 : ℕ) : K) - 2 * ((1 : ℕ) : K)) /
              (1 + 1 + ((1 : ℕ) : K) - ((1 : ℕ) : K)) *
            (Ring.choose (2 * ((1 : ℕ) : K) - 1 + 1 - 2) 1 *
              Ring.choose (2 * ((1 - 1 : ℕ) : K) + 1 + 1) (1 - 1) / (2 : K) ^ 1)) *
          xJacobiII K (1 + 1) (1 - 1) 1 (1 - 1) := by
  have hz : Ring.choose (2 * ((1 : ℕ) : K) - (1 : K) + 1 - 2) 1 = 0 := by
    rw [Ring.choose_one_right]; push_cast; ring
  refine ⟨hz, ?_⟩
  rw [hz, zero_mul, zero_div, mul_zero, map_zero, zero_mul, gomezUllateJacobi_def, ite_eq_left rfl,
    jacobiPoly_one]
  intro heq
  have hev := congrArg (eval (0 : K)) heq
  simp only [Nat.cast_one, eval_mul, eval_C, eval_add, eval_X, eval_zero] at hev
  norm_num at hev

end XJacobiOperators

end Papers.arxiv_2310_16674
