module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabiha Saba, Ali Boussayoud, "Gaussian
   Mersenne Lucas numbers and polynomials", arXiv:2303.03802, https://arxiv.org/abs/2303.03802v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Abderrezzak--Boussayoud Symmetric Functions for Two-Parameter Sequences

This module formalizes the symmetric function operator `S_n(λ - μ)` and its two-variable
specialization `S_n(λ₁ + λ₂)` from Section 1 of Saba and Boussayoud, together with the
two-variable generating functions, decimated even/odd generating functions, and explicit
binomial expansions used in Sections 2 and 3.

## Main declarations

* `Papers.arxiv_2303_03802.symmDiff`: the symmetric function `S_n(α - μ)` for finite
  alphabets `α : σ → R`, `μ : τ → R`, vanishing for `n < 0`.
* `Papers.arxiv_2303_03802.mk_symmDiff_eq_prod_mul_invOfUnit`: formal generating function
  `∑ n, symmDiff α μ n * X ^ n = (∏ j, (1 - C (μ j) * X)) * invOfUnit (∏ i, (1 - C (α i) * X)) 1`.
* `Papers.arxiv_2303_03802.symmDiff_eq_sum_range`: convolution expansion
  `symmDiff α μ n = ∑ j ≤ n, symmDiff Fin.elim0 μ (n - j) * symmDiff α Fin.elim0 j`.
* `Papers.arxiv_2303_03802.mk_symmDiff_zero_singleton_eq_prod`: specialization to the
  singleton-zero denominator alphabet `{0}`.
* `Papers.arxiv_2303_03802.symmSumTwo`: two-variable symmetric function `S_n(a + b)`, equal to
  `LinearRecurrence.lucasU (a + b) (a * b) (n + 1)` for `n ≥ 0`.
* `Papers.arxiv_2303_03802.symmSumTwo_natCast_eq_div`: Binet quotient formula
  `(a ^ (n + 1) - b ^ (n + 1)) / (a - b)` over a field when `a ≠ b`.
* `Papers.arxiv_2303_03802.mk_symmSumTwo_neg_eq_invOfUnit`,
  `Papers.arxiv_2303_03802.mk_symmSumTwo_neg_sub_one_eq_X_mul_invOfUnit`: generating functions
  for `S_n(a + [-b])` and `S_{n - 1}(a + [-b])`.
* `Papers.arxiv_2303_03802.mk_symmSumTwo_neg_two_mul_sub_one_eq`,
  `Papers.arxiv_2303_03802.mk_symmSumTwo_neg_two_mul_eq`,
  `Papers.arxiv_2303_03802.mk_symmSumTwo_neg_two_mul_add_one_eq`: generating functions of
  `S_{2n - 1}(a + [-b])`, `S_{2n}(a + [-b])`, and `S_{2n + 1}(a + [-b])`.
* `Papers.arxiv_2303_03802.lucasU_succ_eq_sum_choose`,
  `Papers.arxiv_2303_03802.symmSumTwo_neg_eq_sum_choose`: explicit binomial expansions.

## Source correspondence

* `main.tex` (`arXiv:2303.03802v1`):
  * Section 1, `Definition 1` (`Equation 1.3`), generating-function factorization, and Cauchy
    convolution: `Papers.arxiv_2303_03802.symmDiff`,
    `Papers.arxiv_2303_03802.mk_symmDiff_eq_prod_mul_invOfUnit`,
    `Papers.arxiv_2303_03802.mk_symmDiff_eq_prod_mul_inv`,
    `Papers.arxiv_2303_03802.prod_one_sub_mul_mk_symmDiff_eq`,
    `Papers.arxiv_2303_03802.mk_symmDiff_empty_eq_prod`,
    `Papers.arxiv_2303_03802.mk_symmDiff_empty_right_eq_invOfUnit`,
    `Papers.arxiv_2303_03802.mk_symmDiff_eq_mul`,
    `Papers.arxiv_2303_03802.symmDiff_eq_sum_range`.
  * Section 1, `Remark 1`: `Papers.arxiv_2303_03802.mk_symmDiff_zero_singleton_eq_prod`.
  * Section 1, `Definition 2`: `Papers.arxiv_2303_03802.symmSumTwo`,
    `Papers.arxiv_2303_03802.symmSumTwo_zero`, `Papers.arxiv_2303_03802.symmSumTwo_one`,
    `Papers.arxiv_2303_03802.symmSumTwo_two`,
    `Papers.arxiv_2303_03802.symmSumTwo_natCast_eq_div`.
  * `Equations 2.8, 2.9, 3.12, 3.13` (two-variable generating functions):
    `Papers.arxiv_2303_03802.denom_mul_mk_symmSumTwo_neg_eq_one`,
    `Papers.arxiv_2303_03802.mk_symmSumTwo_neg_eq_invOfUnit`,
    `Papers.arxiv_2303_03802.mk_symmSumTwo_neg_eq_inv`,
    `Papers.arxiv_2303_03802.mk_symmSumTwo_neg_sub_one_eq_X_mul_invOfUnit`,
    `Papers.arxiv_2303_03802.mk_symmSumTwo_neg_sub_one_eq_X_mul_inv`.
  * `Equations 2.15, 2.16, 2.17` (decimated even/odd generating functions):
    `Papers.arxiv_2303_03802.mk_symmSumTwo_neg_two_mul_sub_one_eq`,
    `Papers.arxiv_2303_03802.mk_symmSumTwo_neg_two_mul_sub_one_eq_inv`,
    `Papers.arxiv_2303_03802.mk_symmSumTwo_neg_two_mul_eq`,
    `Papers.arxiv_2303_03802.mk_symmSumTwo_neg_two_mul_eq_inv`,
    `Papers.arxiv_2303_03802.mk_symmSumTwo_neg_two_mul_add_one_eq`,
    `Papers.arxiv_2303_03802.mk_symmSumTwo_neg_two_mul_add_one_eq_inv`.
  * `Equations 3.16, 3.17` (binomial expansions):
    `Papers.arxiv_2303_03802.symmSumTwo_neg_eq_sum_choose`,
    `Papers.arxiv_2303_03802.symmSumTwo_neg_sub_one_eq_sum_choose`.

## Formalization Notes

None for the results formalized in this module; see `README.md#formalization-notes` for
sign discrepancies in downstream applications in Sections 2 and 3.
-/

public section

namespace Papers.arxiv_2303_03802

open Finset

section SymmDiff

variable {σ τ R : Type*} [Fintype σ] [Fintype τ] [CommRing R]

/-- The Abderrezzak--Boussayoud symmetric function `S_n(α - μ)` associated with finite
alphabets `α : σ → R` and `μ : τ → R`, vanishing for `n < 0` and defined for `n ≥ 0` as the
`n`-th coefficient of `(∏ j, (1 - C (μ j) * X)) * invOfUnit (∏ i, (1 - C (α i) * X)) 1`. -/
noncomputable def symmDiff (α : σ → R) (μ : τ → R) (n : ℤ) : R :=
  if n < 0 then 0
  else PowerSeries.coeff n.toNat
    ((∏ j : τ, (1 - PowerSeries.C (μ j) * PowerSeries.X)) *
      PowerSeries.invOfUnit (∏ i : σ, (1 - PowerSeries.C (α i) * PowerSeries.X)) 1)

/-- Definitional unfolding of `symmDiff`. -/
theorem symmDiff_def (α : σ → R) (μ : τ → R) (n : ℤ) :
    symmDiff α μ n =
      if n < 0 then 0
      else PowerSeries.coeff n.toNat
        ((∏ j : τ, (1 - PowerSeries.C (μ j) * PowerSeries.X)) *
          PowerSeries.invOfUnit (∏ i : σ, (1 - PowerSeries.C (α i) * PowerSeries.X)) 1) := by
  rfl

/-- `symmDiff α μ n` vanishes for negative integer indices `n < 0`. -/
@[simp, grind =]
theorem symmDiff_of_neg (α : σ → R) (μ : τ → R) {n : ℤ} (hn : n < 0) :
    symmDiff α μ n = 0 := by
  simp [symmDiff_def, hn]

/-- For a natural number `n : ℕ`, `symmDiff α μ n` is the `n`-th power-series coefficient of
`(∏ j, (1 - C (μ j) * X)) * invOfUnit (∏ i, (1 - C (α i) * X)) 1`. -/
@[simp, grind =]
theorem symmDiff_natCast (α : σ → R) (μ : τ → R) (n : ℕ) :
    symmDiff α μ n = PowerSeries.coeff n
      ((∏ j : τ, (1 - PowerSeries.C (μ j) * PowerSeries.X)) *
        PowerSeries.invOfUnit (∏ i : σ, (1 - PowerSeries.C (α i) * PowerSeries.X)) 1) := by
  simp [symmDiff_def]

/-- The product `∏ i, (1 - C (α i) * X)` has constant coefficient `1` in `PowerSeries R`. -/
theorem constantCoeff_prod_one_sub_C_mul_X (α : σ → R) :
    PowerSeries.constantCoeff (∏ i : σ, (1 - PowerSeries.C (α i) * PowerSeries.X)) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun i _ ↦ by simp

/-- Formal generating function of `symmDiff α μ`:
`∑_{n ≥ 0} S_n(α - μ) z^n = (∏ j, (1 - μ_j z)) * invOfUnit (∏ i, (1 - α_i z)) 1`. -/
theorem mk_symmDiff_eq_prod_mul_invOfUnit (α : σ → R) (μ : τ → R) :
    PowerSeries.mk (fun n : ℕ ↦ symmDiff α μ n) =
      (∏ j : τ, (1 - PowerSeries.C (μ j) * PowerSeries.X)) *
        PowerSeries.invOfUnit (∏ i : σ, (1 - PowerSeries.C (α i) * PowerSeries.X)) 1 := by
  ext n
  rw [PowerSeries.coeff_mk, symmDiff_natCast]

/-- Field-valued formal generating function of `symmDiff α μ` using `PowerSeries.inv`. -/
theorem mk_symmDiff_eq_prod_mul_inv {K : Type*} [Field K] (α : σ → K) (μ : τ → K) :
    PowerSeries.mk (fun n : ℕ ↦ symmDiff α μ n) =
      (∏ j : τ, (1 - PowerSeries.C (μ j) * PowerSeries.X)) *
        (∏ i : σ, (1 - PowerSeries.C (α i) * PowerSeries.X))⁻¹ := by
  rw [mk_symmDiff_eq_prod_mul_invOfUnit,
    PowerSeries.invOfUnit_eq' _ 1 (constantCoeff_prod_one_sub_C_mul_X α)]

/-- Denominator-cleared generating identity for `symmDiff α μ`:
`(∏ i, (1 - α_i z)) * ∑_{n ≥ 0} S_n(α - μ) z^n = ∏ j, (1 - μ_j z)`. -/
theorem prod_one_sub_mul_mk_symmDiff_eq (α : σ → R) (μ : τ → R) :
    (∏ i : σ, (1 - PowerSeries.C (α i) * PowerSeries.X)) *
        PowerSeries.mk (fun n : ℕ ↦ symmDiff α μ n) =
      ∏ j : τ, (1 - PowerSeries.C (μ j) * PowerSeries.X) := by
  rw [mk_symmDiff_eq_prod_mul_invOfUnit, mul_left_comm,
    PowerSeries.mul_invOfUnit _ 1 (constantCoeff_prod_one_sub_C_mul_X α), mul_one]

/-- Generating series for the pure-numerator alphabet `-μ` (with empty denominator alphabet):
`∑_{n ≥ 0} S_n(-μ) z^n = ∏ j, (1 - μ_j z)`. -/
theorem mk_symmDiff_empty_eq_prod (μ : τ → R) :
    PowerSeries.mk (fun n : ℕ ↦ symmDiff (Fin.elim0 : Fin 0 → R) μ n) =
      ∏ j : τ, (1 - PowerSeries.C (μ j) * PowerSeries.X) := by
  have h := prod_one_sub_mul_mk_symmDiff_eq (Fin.elim0 : Fin 0 → R) μ
  simpa using h

/-- Generating series for the singleton-zero denominator alphabet `{0}`:
`∑_{n ≥ 0} S_n({0} - μ) z^n = ∏ j, (1 - μ_j z)`. -/
theorem mk_symmDiff_zero_singleton_eq_prod (μ : τ → R) :
    PowerSeries.mk (fun n : ℕ ↦ symmDiff (fun _ : Fin 1 ↦ (0 : R)) μ n) =
      ∏ j : τ, (1 - PowerSeries.C (μ j) * PowerSeries.X) := by
  have h := prod_one_sub_mul_mk_symmDiff_eq (fun _ : Fin 1 ↦ (0 : R)) μ
  simpa using h

/-- Generating series for the pure-denominator alphabet `α` (with empty numerator alphabet):
`∑_{n ≥ 0} S_n(α) z^n = invOfUnit (∏ i, (1 - α_i z)) 1`. -/
theorem mk_symmDiff_empty_right_eq_invOfUnit (α : σ → R) :
    PowerSeries.mk (fun n : ℕ ↦ symmDiff α (Fin.elim0 : Fin 0 → R) n) =
      PowerSeries.invOfUnit (∏ i : σ, (1 - PowerSeries.C (α i) * PowerSeries.X)) 1 := by
  rw [mk_symmDiff_eq_prod_mul_invOfUnit]
  simp

/-- Generating-function factorization `∑ S_n(α - μ) z^n = (∑ S_n(α) z^n) * (∑ S_n(-μ) z^n)`. -/
theorem mk_symmDiff_eq_mul (α : σ → R) (μ : τ → R) :
    PowerSeries.mk (fun n : ℕ ↦ symmDiff α μ n) =
      PowerSeries.mk (fun n : ℕ ↦ symmDiff α (Fin.elim0 : Fin 0 → R) n) *
        PowerSeries.mk (fun n : ℕ ↦ symmDiff (Fin.elim0 : Fin 0 → R) μ n) := by
  rw [mk_symmDiff_eq_prod_mul_invOfUnit, mk_symmDiff_empty_right_eq_invOfUnit,
    mk_symmDiff_empty_eq_prod, mul_comm]

/-- Cauchy-convolution formula `S_n(α - μ) = ∑_{j=0}^n S_{n - j}(-μ) S_j(α)`. -/
theorem symmDiff_eq_sum_range (α : σ → R) (μ : τ → R) (n : ℕ) :
    symmDiff α μ n =
      ∑ j ∈ Finset.range (n + 1),
        symmDiff (Fin.elim0 : Fin 0 → R) μ (n - j) *
          symmDiff α (Fin.elim0 : Fin 0 → R) j := by
  have h := congrArg (PowerSeries.coeff n) (mk_symmDiff_eq_mul α μ)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [h]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp only
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_comm, Nat.cast_sub hj_le]

/-- Identification of `symmDiff α Fin.elim0 n` with the evaluated complete homogeneous symmetric
polynomial `MvPolynomial.eval α (MvPolynomial.hsymm σ R n)`. -/
theorem symmDiff_empty_right_eq_eval_hsymm [DecidableEq σ] (α : σ → R) (n : ℕ) :
    symmDiff α (Fin.elim0 : Fin 0 → R) n = MvPolynomial.eval α (MvPolynomial.hsymm σ R n) := by
  have hmk : PowerSeries.mk (fun m ↦ MvPolynomial.eval α (MvPolynomial.hsymm σ R m)) =
      ∏ i : σ, PowerSeries.mk (fun m : ℕ ↦ α i ^ m) := by
    simpa [MvPolynomial.aeval_def] using TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := R) α
  have hprod :
      (∏ i : σ, (1 - PowerSeries.C (α i) * PowerSeries.X)) *
          PowerSeries.mk (fun m ↦ MvPolynomial.eval α (MvPolynomial.hsymm σ R m)) = 1 := by
    rw [hmk, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    ext m
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
    cases m with
    | zero => simp
    | succ k =>
      have hsub : (1 - PowerSeries.C (α i) * PowerSeries.X : PowerSeries R) =
          PowerSeries.mk
            (fun r : ℕ ↦ if r = 0 then (1 : R) else if r = 1 then -α i else 0) := by
        ext r
        rcases r with _ | _ | r <;> simp
      rw [hsub, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ', Finset.sum_range_succ']
      have htail :
          ∑ x ∈ Finset.range k,
            PowerSeries.coeff (x + 1 + 1)
              (PowerSeries.mk
                (fun r : ℕ ↦ if r = 0 then (1 : R) else if r = 1 then -α i else 0)) *
              PowerSeries.coeff (k + 1 - (x + 1 + 1)) (PowerSeries.mk fun m ↦ α i ^ m) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp
      simp only [PowerSeries.coeff_mk, one_ne_zero, ↓reduceIte, Nat.succ_ne_zero, Nat.sub_zero,
        Nat.add_sub_cancel, zero_add] at htail ⊢
      rw [htail, zero_add, pow_succ]
      ring
  have heq : PowerSeries.mk (fun m : ℕ ↦ symmDiff α (Fin.elim0 : Fin 0 → R) m) =
      PowerSeries.mk (fun m ↦ MvPolynomial.eval α (MvPolynomial.hsymm σ R m)) := by
    calc
      PowerSeries.mk (fun m : ℕ ↦ symmDiff α (Fin.elim0 : Fin 0 → R) m)
        = (PowerSeries.invOfUnit (∏ i : σ, (1 - PowerSeries.C (α i) * PowerSeries.X)) 1) * 1 := by
            rw [mk_symmDiff_empty_right_eq_invOfUnit, mul_one]
      _ = (PowerSeries.invOfUnit (∏ i : σ, (1 - PowerSeries.C (α i) * PowerSeries.X)) 1) *
            ((∏ i : σ, (1 - PowerSeries.C (α i) * PowerSeries.X)) *
              PowerSeries.mk (fun m ↦ MvPolynomial.eval α (MvPolynomial.hsymm σ R m))) := by
            rw [hprod]
      _ = PowerSeries.mk (fun m ↦ MvPolynomial.eval α (MvPolynomial.hsymm σ R m)) := by
            rw [← mul_assoc, PowerSeries.invOfUnit_mul _ 1 (constantCoeff_prod_one_sub_C_mul_X α),
              one_mul]
  simpa [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) heq

/-- Identification of `symmDiff Fin.elim0 μ n` with the signed evaluated elementary symmetric
polynomial `(-1) ^ n * MvPolynomial.eval μ (MvPolynomial.esymm τ R n)`. -/
theorem symmDiff_empty_left_eq_neg_one_pow_mul_eval_esymm (μ : τ → R) (n : ℕ) :
    symmDiff (Fin.elim0 : Fin 0 → R) μ n =
      (-1 : R) ^ n * MvPolynomial.eval μ (MvPolynomial.esymm τ R n) := by
  classical
  have h := congrArg (PowerSeries.map (MvPolynomial.eval μ))
    (TauCeti.mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X (σ := τ) R)
  have hmk :
      PowerSeries.mk
          (fun m : ℕ ↦ (-1 : R) ^ m * MvPolynomial.eval μ (MvPolynomial.esymm τ R m)) =
        ∏ j : τ, (1 - PowerSeries.C (μ j) * PowerSeries.X) := by
    ext m
    have hm := congrArg (PowerSeries.coeff m) h
    simpa [PowerSeries.coeff_map, map_prod] using hm
  rw [← mk_symmDiff_empty_eq_prod μ] at hmk
  simpa [PowerSeries.coeff_mk] using (congrArg (PowerSeries.coeff n) hmk).symm

end SymmDiff

section SymmSumTwo

variable {R : Type*} [CommRing R]

/-- The two-variable symmetric function `S_n(a + b)`, defined as `symmDiff ![a, b] Fin.elim0 n`. -/
noncomputable def symmSumTwo (a b : R) (n : ℤ) : R :=
  symmDiff ![a, b] (Fin.elim0 : Fin 0 → R) n

/-- Definitional unfolding of `symmSumTwo`. -/
theorem symmSumTwo_def (a b : R) (n : ℤ) :
    symmSumTwo a b n = symmDiff ![a, b] (Fin.elim0 : Fin 0 → R) n := by
  rfl

/-- `symmSumTwo a b n` vanishes for `n < 0`. -/
@[simp, grind =]
theorem symmSumTwo_of_neg (a b : R) {n : ℤ} (hn : n < 0) : symmSumTwo a b n = 0 :=
  symmDiff_of_neg _ _ hn

/-- Generating series for `symmSumTwo a b`:
`(1 - (a + b) z + a b z^2) * ∑_{n ≥ 0} S_n(a + b) z^n = 1`. -/
theorem one_sub_add_mul_mk_symmSumTwo_eq_one (a b : R) :
    (1 - PowerSeries.C (a + b) * PowerSeries.X + PowerSeries.C (a * b) * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a b n) = 1 := by
  have hprod : (∏ i : Fin 2, (1 - PowerSeries.C (![a, b] i) * PowerSeries.X)) =
      1 - PowerSeries.C (a + b) * PowerSeries.X + PowerSeries.C (a * b) * PowerSeries.X ^ 2 := by
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul]
    ring
  have h := prod_one_sub_mul_mk_symmDiff_eq ![a, b] (Fin.elim0 : Fin 0 → R)
  simpa [symmSumTwo_def, hprod] using h

private theorem constantCoeff_one_sub_add_mul_X_sq (p q : R) :
    PowerSeries.constantCoeff
      (1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) = 1 := by
  simp only [map_add, map_sub, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X,
    mul_zero, zero_pow two_ne_zero, sub_zero, add_zero]

/-- Closed-form power-series inverse identity for `symmSumTwo a b`:
`∑_{n ≥ 0} S_n(a + b) z^n = invOfUnit (1 - (a + b) z + a b z^2) 1`. -/
theorem mk_symmSumTwo_eq_invOfUnit (a b : R) :
    PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a b n) =
      PowerSeries.invOfUnit
        (1 - PowerSeries.C (a + b) * PowerSeries.X + PowerSeries.C (a * b) * PowerSeries.X ^ 2)
        1 := by
  set D : PowerSeries R :=
    1 - PowerSeries.C (a + b) * PowerSeries.X + PowerSeries.C (a * b) * PowerSeries.X ^ 2
  have hD : PowerSeries.constantCoeff D = 1 := constantCoeff_one_sub_add_mul_X_sq (a + b) (a * b)
  calc
    PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a b n)
      = (PowerSeries.invOfUnit D 1 * D) * PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a b n) := by
          rw [PowerSeries.invOfUnit_mul D 1 hD, one_mul]
    _ = PowerSeries.invOfUnit D 1 * (D * PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a b n)) := by
          rw [mul_assoc]
    _ = PowerSeries.invOfUnit D 1 := by
          rw [one_sub_add_mul_mk_symmSumTwo_eq_one, mul_one]

/-- Field-valued generating function of `symmSumTwo a b`:
`∑_{n ≥ 0} S_n(a + b) z^n = (1 - (a + b) z + a b z^2)⁻¹`. -/
theorem mk_symmSumTwo_eq_inv {K : Type*} [Field K] (a b : K) :
    PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a b n) =
      (1 - PowerSeries.C (a + b) * PowerSeries.X +
        PowerSeries.C (a * b) * PowerSeries.X ^ 2)⁻¹ := by
  rw [mk_symmSumTwo_eq_invOfUnit,
    PowerSeries.invOfUnit_eq' _ 1 (constantCoeff_one_sub_add_mul_X_sq (a + b) (a * b))]

private theorem coeff_one_sub_add_mul_coeff_zero {u : ℕ → R} {p q : R}
    (h : (1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) *
        PowerSeries.mk u = 1) :
    u 0 = 1 := by
  have h0 := congrArg (PowerSeries.coeff 0) h
  simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0

private theorem coeff_one_sub_add_mul_coeff_one {u : ℕ → R} {p q : R}
    (h : (1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) *
        PowerSeries.mk u = 1) :
    u 1 - p * u 0 = 0 := by
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [PowerSeries.coeff_one, ite_eq_right one_ne_zero] at h1
  rw [add_mul, sub_mul, one_mul, map_add, map_sub, PowerSeries.coeff_mk,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul 0 (PowerSeries.mk u),
    PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul] at h1
  have hX2 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * PowerSeries.mk u) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    simp
  rw [hX2, mul_zero, add_zero] at h1
  exact h1

private theorem coeff_one_sub_add_mul_coeff_add_two {u : ℕ → R} {p q : R}
    (h : (1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) *
        PowerSeries.mk u = 1) (n : ℕ) :
    u (n + 2) - p * u (n + 1) + q * u n = 0 := by
  have hn := congrArg (PowerSeries.coeff (n + 2)) h
  rw [PowerSeries.coeff_one, ite_eq_right (by omega : n + 2 ≠ 0)] at hn
  rw [add_mul, sub_mul, one_mul, map_add, map_sub, PowerSeries.coeff_mk,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul (n + 1),
    PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk] at hn
  exact hn

/-- Initial value `S_0(a + b) = 1` over any commutative ring. -/
theorem symmSumTwo_zero (a b : R) : symmSumTwo a b 0 = 1 := by
  change (fun n : ℕ ↦ symmSumTwo a b n) 0 = 1
  exact coeff_one_sub_add_mul_coeff_zero (one_sub_add_mul_mk_symmSumTwo_eq_one a b)

/-- First-degree value `S_1(a + b) = a + b` over any commutative ring. -/
theorem symmSumTwo_one (a b : R) : symmSumTwo a b 1 = a + b := by
  have h1 := coeff_one_sub_add_mul_coeff_one (one_sub_add_mul_mk_symmSumTwo_eq_one a b)
  change symmSumTwo a b (1 : ℕ) - (a + b) * symmSumTwo a b (0 : ℕ) = 0 at h1
  rw [Nat.cast_zero, symmSumTwo_zero] at h1
  linear_combination h1

/-- Two-step recurrence `S_{n + 2}(a + b) = (a + b) S_{n + 1}(a + b) - a b S_n(a + b)` for
`n : ℕ`. -/
theorem symmSumTwo_add_two (a b : R) (n : ℕ) :
    symmSumTwo a b ((n + 2 : ℕ) : ℤ) =
      (a + b) * symmSumTwo a b ((n + 1 : ℕ) : ℤ) - a * b * symmSumTwo a b n := by
  have hn := coeff_one_sub_add_mul_coeff_add_two (one_sub_add_mul_mk_symmSumTwo_eq_one a b) n
  linear_combination hn

/-- Identification `S_n(a + b) = LinearRecurrence.lucasU (a + b) (a * b) (n + 1)` for `n : ℕ`. -/
theorem symmSumTwo_natCast_eq_lucasU (a b : R) (n : ℕ) :
    symmSumTwo a b n = LinearRecurrence.lucasU (a + b) (a * b) (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Nat.cast_zero, symmSumTwo_zero, zero_add, LinearRecurrence.lucasU_one]
  | one =>
    rw [Nat.cast_one, symmSumTwo_one]
    simp
  | more k ih0 ih1 =>
    rw [symmSumTwo_add_two, ih1, ih0, show k + 2 + 1 = (k + 1) + 2 by omega,
      LinearRecurrence.lucasU_add_two]
    simp

/-- Second-degree value `S_2(a + b) = a ^ 2 + a * b + b ^ 2` over any commutative ring. -/
theorem symmSumTwo_two (a b : R) : symmSumTwo a b 2 = a ^ 2 + a * b + b ^ 2 := by
  have h := symmSumTwo_add_two a b 0
  rw [Nat.zero_add, Nat.cast_zero, symmSumTwo_zero, Nat.cast_one, symmSumTwo_one] at h
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, h]
  ring

/-- Division-free Binet formula `(a - b) * S_n(a + b) = a ^ (n + 1) - b ^ (n + 1)` for `n : ℕ`. -/
theorem sub_mul_symmSumTwo_natCast (a b : R) (n : ℕ) :
    (a - b) * symmSumTwo a b n = a ^ (n + 1) - b ^ (n + 1) := by
  rw [symmSumTwo_natCast_eq_lucasU, LinearRecurrence.sub_mul_lucasU_eq_sub_pow]

/-- Binet quotient formula `S_n(a + b) = (a ^ (n + 1) - b ^ (n + 1)) / (a - b)` over a field `K`
when `a ≠ b`. -/
theorem symmSumTwo_natCast_eq_div {K : Type*} [Field K] {a b : K} (hab : a ≠ b) (n : ℕ) :
    symmSumTwo a b n = (a ^ (n + 1) - b ^ (n + 1)) / (a - b) := by
  rw [eq_div_iff (sub_ne_zero.mpr hab), mul_comm, sub_mul_symmSumTwo_natCast]

/-- Explicit expansion `S_n(a + b) = ∑_{i=0}^n a ^ i * b ^ (n - i)` for `n : ℕ`. -/
theorem symmSumTwo_natCast_eq_sum_range (a b : R) (n : ℕ) :
    symmSumTwo a b n = ∑ i ∈ Finset.range (n + 1), a ^ i * b ^ (n - i) := by
  rw [symmSumTwo_def, symmDiff_empty_right_eq_eval_hsymm, TauCeti.eval_hsymm_fin_two]
  simp

end SymmSumTwo

section TwoVarNegIdentities

variable {R : Type*} [CommRing R]

/-- Denominator-cleared generating identity for `S_n(a + [-b])`:
`(1 - (a - b) z - a b z^2) * ∑_{n ≥ 0} S_n(a + [-b]) z^n = 1`. -/
theorem denom_mul_mk_symmSumTwo_neg_eq_one (a b : R) :
    (1 - PowerSeries.C (a - b) * PowerSeries.X - PowerSeries.C (a * b) * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a (-b) n) = 1 := by
  have h := one_sub_add_mul_mk_symmSumTwo_eq_one a (-b)
  have hden :
      1 - PowerSeries.C (a - b) * PowerSeries.X - PowerSeries.C (a * b) * PowerSeries.X ^ 2 =
        1 - PowerSeries.C (a + -b) * PowerSeries.X +
          PowerSeries.C (a * -b) * PowerSeries.X ^ 2 := by
    rw [← sub_eq_add_neg a b, mul_neg, map_neg]
    ring
  rwa [hden]

/-- Closed-form inverse generating function for `S_n(a + [-b])`:
`∑_{n ≥ 0} S_n(a + [-b]) z^n = invOfUnit (1 - (a - b) z - a b z^2) 1`. -/
theorem mk_symmSumTwo_neg_eq_invOfUnit (a b : R) :
    PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a (-b) n) =
      PowerSeries.invOfUnit
        (1 - PowerSeries.C (a - b) * PowerSeries.X - PowerSeries.C (a * b) * PowerSeries.X ^ 2)
        1 := by
  have h := mk_symmSumTwo_eq_invOfUnit a (-b)
  have hden :
      1 - PowerSeries.C (a - b) * PowerSeries.X - PowerSeries.C (a * b) * PowerSeries.X ^ 2 =
        1 - PowerSeries.C (a + -b) * PowerSeries.X +
          PowerSeries.C (a * -b) * PowerSeries.X ^ 2 := by
    rw [← sub_eq_add_neg a b, mul_neg, map_neg]
    ring
  rwa [hden]

/-- Field-valued generating function for `S_n(a + [-b])`:
`∑_{n ≥ 0} S_n(a + [-b]) z^n = (1 - (a - b) z - a b z^2)⁻¹`. -/
theorem mk_symmSumTwo_neg_eq_inv {K : Type*} [Field K] (a b : K) :
    PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a (-b) n) =
      (1 - PowerSeries.C (a - b) * PowerSeries.X -
        PowerSeries.C (a * b) * PowerSeries.X ^ 2)⁻¹ := by
  have h := mk_symmSumTwo_eq_inv a (-b)
  have hden :
      1 - PowerSeries.C (a - b) * PowerSeries.X - PowerSeries.C (a * b) * PowerSeries.X ^ 2 =
        1 - PowerSeries.C (a + -b) * PowerSeries.X +
          PowerSeries.C (a * -b) * PowerSeries.X ^ 2 := by
    rw [← sub_eq_add_neg a b, mul_neg, map_neg]
    ring
  rwa [hden]

/-- Shifted generating function for `S_{n - 1}(a + [-b])`:
`∑_{n ≥ 0} S_{n - 1}(a + [-b]) z^n = z * invOfUnit (1 - (a - b) z - a b z^2) 1`. -/
theorem mk_symmSumTwo_neg_sub_one_eq_X_mul_invOfUnit (a b : R) :
    PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a (-b) ((n : ℤ) - 1)) =
      PowerSeries.X *
        PowerSeries.invOfUnit
          (1 - PowerSeries.C (a - b) * PowerSeries.X - PowerSeries.C (a * b) * PowerSeries.X ^ 2)
          1 := by
  rw [← mk_symmSumTwo_neg_eq_invOfUnit a b]
  ext n
  cases n with
  | zero => simp
  | succ k => simp

/-- Field-valued shifted generating function for `S_{n - 1}(a + [-b])`:
`∑_{n ≥ 0} S_{n - 1}(a + [-b]) z^n = z * (1 - (a - b) z - a b z^2)⁻¹`. -/
theorem mk_symmSumTwo_neg_sub_one_eq_X_mul_inv {K : Type*} [Field K] (a b : K) :
    PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a (-b) ((n : ℤ) - 1)) =
      PowerSeries.X *
        (1 - PowerSeries.C (a - b) * PowerSeries.X -
          PowerSeries.C (a * b) * PowerSeries.X ^ 2)⁻¹ := by
  rw [← mk_symmSumTwo_neg_eq_inv a b]
  ext n
  cases n with
  | zero => simp
  | succ k => simp

/-- Denominator-cleared shifted identity for `S_{n - 1}(a + [-b])`:
`(1 - (a - b) z - a b z^2) * ∑_{n ≥ 0} S_{n - 1}(a + [-b]) z^n = z`. -/
theorem denom_mul_mk_symmSumTwo_neg_sub_one_eq_X (a b : R) :
    (1 - PowerSeries.C (a - b) * PowerSeries.X - PowerSeries.C (a * b) * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a (-b) ((n : ℤ) - 1)) = PowerSeries.X := by
  rw [mk_symmSumTwo_neg_sub_one_eq_X_mul_invOfUnit, mul_left_comm]
  have hconst : PowerSeries.constantCoeff
      (1 - PowerSeries.C (a - b) * PowerSeries.X - PowerSeries.C (a * b) * PowerSeries.X ^ 2) =
      1 := by
    simp
  rw [PowerSeries.mul_invOfUnit _ 1 hconst, mul_one]

/-- Two-step recurrence for `S_k(a + [-b])` on nonnegative `k`:
`S_{k + 2}(a + [-b]) = (a - b) S_{k + 1}(a + [-b]) + a b S_k(a + [-b])`. -/
theorem symmSumTwo_neg_add_two (a b : R) (k : ℕ) :
    symmSumTwo a (-b) ((k + 2 : ℕ) : ℤ) =
      (a - b) * symmSumTwo a (-b) ((k + 1 : ℕ) : ℤ) + a * b * symmSumTwo a (-b) k := by
  have h := symmSumTwo_add_two a (-b) k
  rw [← sub_eq_add_neg a b, mul_neg] at h
  linear_combination h

/-- Decimated two-step recurrence for `S_k(a + [-b])` along steps of size `2`:
for all `k : ℕ`, `S_{k + 4} = ((a - b) ^ 2 + 2 a b) S_{k + 2} - a^2 b^2 S_k`. -/
private theorem symmSumTwo_neg_add_four (a b : R) (k : ℕ) :
    symmSumTwo a (-b) ((k + 4 : ℕ) : ℤ) =
      ((a - b) ^ 2 + 2 * a * b) * symmSumTwo a (-b) ((k + 2 : ℕ) : ℤ) -
        a ^ 2 * b ^ 2 * symmSumTwo a (-b) k := by
  have h2 := symmSumTwo_neg_add_two a b (k + 2)
  have h1 := symmSumTwo_neg_add_two a b (k + 1)
  have h0 := symmSumTwo_neg_add_two a b k
  rw [show k + 2 + 2 = k + 4 by omega, show k + 2 + 1 = k + 3 by omega] at h2
  rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at h1
  linear_combination h2 + (a - b) * h1 - a * b * h0

private theorem constantCoeff_evenOddDenom (a b : R) :
    PowerSeries.constantCoeff
      (1 - PowerSeries.C ((a - b) ^ 2 + 2 * a * b) * PowerSeries.X +
        PowerSeries.C (a ^ 2 * b ^ 2) * PowerSeries.X ^ 2) = 1 :=
  constantCoeff_one_sub_add_mul_X_sq ((a - b) ^ 2 + 2 * a * b) (a ^ 2 * b ^ 2)

private theorem evenOddDenom_mul_mk_coeff_one (u : ℕ → R) (p q : R) :
    PowerSeries.coeff 1
      ((1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) *
        PowerSeries.mk u) = u 1 - p * u 0 := by
  rw [add_mul, sub_mul, one_mul, map_add, map_sub, PowerSeries.coeff_mk,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul 0 (PowerSeries.mk u),
    PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul]
  have hX2 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * PowerSeries.mk u) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    simp
  rw [hX2, mul_zero, add_zero]

private theorem evenOddDenom_mul_mk_coeff {u : ℕ → R} {p q : R}
    (hrec : ∀ n : ℕ, u (n + 2) = p * u (n + 1) - q * u n) (n : ℕ) :
    PowerSeries.coeff (n + 2)
      ((1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) *
        PowerSeries.mk u) = 0 := by
  rw [add_mul, sub_mul, one_mul, map_add, map_sub, PowerSeries.coeff_mk,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul (n + 1),
    PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]
  linear_combination hrec n

private theorem eq_mul_invOfUnit_of_mul_eq {A B D : PowerSeries R}
    (hD : PowerSeries.constantCoeff D = 1) (h : D * A = B) :
    A = B * PowerSeries.invOfUnit D 1 := by
  calc
    A = (PowerSeries.invOfUnit D 1 * D) * A := by rw [PowerSeries.invOfUnit_mul D 1 hD, one_mul]
    _ = (D * A) * PowerSeries.invOfUnit D 1 := by ring
    _ = B * PowerSeries.invOfUnit D 1 := by rw [h]

/-- Generating function of `S_{2n - 1}(a + [-b])` over any commutative ring:
`∑_{n ≥ 0} S_{2n - 1}(a + [-b]) z^n =
  (a - b) z * invOfUnit (1 - ((a - b)^2 + 2ab) z + a^2 b^2 z^2) 1`. -/
theorem mk_symmSumTwo_neg_two_mul_sub_one_eq (a b : R) :
    PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a (-b) (2 * (n : ℤ) - 1)) =
      (PowerSeries.C (a - b) * PowerSeries.X) *
        PowerSeries.invOfUnit
          (1 - PowerSeries.C ((a - b) ^ 2 + 2 * a * b) * PowerSeries.X +
            PowerSeries.C (a ^ 2 * b ^ 2) * PowerSeries.X ^ 2) 1 := by
  refine eq_mul_invOfUnit_of_mul_eq (constantCoeff_evenOddDenom a b) ?_
  ext m
  rcases m with _ | _ | m
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [evenOddDenom_mul_mk_coeff_one]
    have h0 : symmSumTwo a (-b) (2 * ((0 : ℕ) : ℤ) - 1) = 0 := by simp
    have h1 : symmSumTwo a (-b) (2 * ((1 : ℕ) : ℤ) - 1) = a - b := by
      simpa [← sub_eq_add_neg] using symmSumTwo_one a (-b)
    rw [h0, h1, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]
    ring
  · have hrec : ∀ k : ℕ, symmSumTwo a (-b) (2 * ((k + 2 : ℕ) : ℤ) - 1) =
        ((a - b) ^ 2 + 2 * a * b) * symmSumTwo a (-b) (2 * ((k + 1 : ℕ) : ℤ) - 1) -
          a ^ 2 * b ^ 2 * symmSumTwo a (-b) (2 * (k : ℤ) - 1) := by
      intro k
      rcases k with _ | k
      · have h3 : symmSumTwo a (-b) (2 * ((2 : ℕ) : ℤ) - 1) =
            (a - b) * ((a - b) ^ 2 + 2 * a * b) := by
          have ha := symmSumTwo_neg_add_two a b 1
          have hb := symmSumTwo_neg_add_two a b 0
          have h1 : symmSumTwo a (-b) ((1 : ℕ) : ℤ) = a - b := by
            simpa [← sub_eq_add_neg] using symmSumTwo_one a (-b)
          have h0 : symmSumTwo a (-b) ((0 : ℕ) : ℤ) = 1 := symmSumTwo_zero a (-b)
          rw [h1, h0] at hb
          rw [show (1 + 2 : ℕ) = 3 by rfl, show (1 + 1 : ℕ) = 2 by rfl, hb, h1] at ha
          rw [show (2 * ((2 : ℕ) : ℤ) - 1) = ((3 : ℕ) : ℤ) by rfl, ha]
          ring
        have h1 : symmSumTwo a (-b) (2 * ((1 : ℕ) : ℤ) - 1) = a - b := by
          simpa [← sub_eq_add_neg] using symmSumTwo_one a (-b)
        have hm1 : symmSumTwo a (-b) (2 * ((0 : ℕ) : ℤ) - 1) = 0 := by simp
        rw [h3, h1, hm1]
        ring
      · have heq := symmSumTwo_neg_add_four a b (2 * k + 1)
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
          show (2 : ℤ) * ((k : ℤ) + 1 + 2) - 1 = (2 * k + 1 + 4 : ℕ) by push_cast; ring,
          show (2 : ℤ) * ((k : ℤ) + 1 + 1) - 1 = (2 * k + 1 + 2 : ℕ) by push_cast; ring,
          show (2 : ℤ) * ((k : ℤ) + 1) - 1 = (2 * k + 1 : ℕ) by push_cast; ring] using heq
    rw [evenOddDenom_mul_mk_coeff hrec m, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, ite_eq_right (by omega : m + 2 ≠ 1), mul_zero]

/-- Field-valued generating function of `S_{2n - 1}(a + [-b])`:
`∑_{n ≥ 0} S_{2n - 1}(a + [-b]) z^n =
  (a - b) z * (1 - ((a - b)^2 + 2ab) z + a^2 b^2 z^2)⁻¹`. -/
theorem mk_symmSumTwo_neg_two_mul_sub_one_eq_inv {K : Type*} [Field K] (a b : K) :
    PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a (-b) (2 * (n : ℤ) - 1)) =
      (PowerSeries.C (a - b) * PowerSeries.X) *
        (1 - PowerSeries.C ((a - b) ^ 2 + 2 * a * b) * PowerSeries.X +
          PowerSeries.C (a ^ 2 * b ^ 2) * PowerSeries.X ^ 2)⁻¹ := by
  rw [mk_symmSumTwo_neg_two_mul_sub_one_eq,
    PowerSeries.invOfUnit_eq' _ 1 (constantCoeff_evenOddDenom a b)]

/-- Generating function of `S_{2n}(a + [-b])` over any commutative ring:
`∑_{n ≥ 0} S_{2n}(a + [-b]) z^n =
  (1 - a b z) * invOfUnit (1 - ((a - b)^2 + 2ab) z + a^2 b^2 z^2) 1`. -/
theorem mk_symmSumTwo_neg_two_mul_eq (a b : R) :
    PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a (-b) (2 * (n : ℤ))) =
      (1 - PowerSeries.C (a * b) * PowerSeries.X) *
        PowerSeries.invOfUnit
          (1 - PowerSeries.C ((a - b) ^ 2 + 2 * a * b) * PowerSeries.X +
            PowerSeries.C (a ^ 2 * b ^ 2) * PowerSeries.X ^ 2) 1 := by
  refine eq_mul_invOfUnit_of_mul_eq (constantCoeff_evenOddDenom a b) ?_
  ext m
  rcases m with _ | _ | m
  · simp [PowerSeries.coeff_zero_eq_constantCoeff, symmSumTwo_zero]
  · rw [evenOddDenom_mul_mk_coeff_one]
    have h0 : symmSumTwo a (-b) (2 * ((0 : ℕ) : ℤ)) = 1 := by simp [symmSumTwo_zero]
    have h2 : symmSumTwo a (-b) (2 * ((1 : ℕ) : ℤ)) = a ^ 2 - a * b + b ^ 2 := by
      have h := symmSumTwo_two a (-b)
      rw [show (2 : ℤ) * ((1 : ℕ) : ℤ) = (2 : ℤ) by rfl, h]
      ring
    have hrhs : PowerSeries.coeff 1 (1 - PowerSeries.C (a * b) * PowerSeries.X : PowerSeries R) =
        -(a * b) := by
      simp
    rw [h0, h2, hrhs]
    ring
  · have hrec : ∀ k : ℕ, symmSumTwo a (-b) (2 * ((k + 2 : ℕ) : ℤ)) =
        ((a - b) ^ 2 + 2 * a * b) * symmSumTwo a (-b) (2 * ((k + 1 : ℕ) : ℤ)) -
          a ^ 2 * b ^ 2 * symmSumTwo a (-b) (2 * (k : ℤ)) := by
      intro k
      have heq := symmSumTwo_neg_add_four a b (2 * k)
      have h4 : (2 : ℤ) * ((k + 2 : ℕ) : ℤ) = ((2 * k + 4 : ℕ) : ℤ) := by push_cast; ring
      have h2 : (2 : ℤ) * ((k + 1 : ℕ) : ℤ) = ((2 * k + 2 : ℕ) : ℤ) := by push_cast; ring
      have h0 : (2 : ℤ) * (k : ℤ) = ((2 * k : ℕ) : ℤ) := by push_cast; ring
      rw [h4, h2, h0]
      exact heq
    rw [evenOddDenom_mul_mk_coeff hrec m, map_sub, PowerSeries.coeff_one,
      ite_eq_right (by omega : m + 2 ≠ 0), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, ite_eq_right (by omega : m + 2 ≠ 1), mul_zero, sub_zero]

/-- Field-valued generating function of `S_{2n}(a + [-b])`:
`∑_{n ≥ 0} S_{2n}(a + [-b]) z^n =
  (1 - a b z) * (1 - ((a - b)^2 + 2ab) z + a^2 b^2 z^2)⁻¹`. -/
theorem mk_symmSumTwo_neg_two_mul_eq_inv {K : Type*} [Field K] (a b : K) :
    PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a (-b) (2 * (n : ℤ))) =
      (1 - PowerSeries.C (a * b) * PowerSeries.X) *
        (1 - PowerSeries.C ((a - b) ^ 2 + 2 * a * b) * PowerSeries.X +
          PowerSeries.C (a ^ 2 * b ^ 2) * PowerSeries.X ^ 2)⁻¹ := by
  rw [mk_symmSumTwo_neg_two_mul_eq,
    PowerSeries.invOfUnit_eq' _ 1 (constantCoeff_evenOddDenom a b)]

/-- Generating function of `S_{2n + 1}(a + [-b])` over any commutative ring:
`∑_{n ≥ 0} S_{2n + 1}(a + [-b]) z^n =
  (a - b) * invOfUnit (1 - ((a - b)^2 + 2ab) z + a^2 b^2 z^2) 1`. -/
theorem mk_symmSumTwo_neg_two_mul_add_one_eq (a b : R) :
    PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a (-b) (2 * (n : ℤ) + 1)) =
      PowerSeries.C (a - b) *
        PowerSeries.invOfUnit
          (1 - PowerSeries.C ((a - b) ^ 2 + 2 * a * b) * PowerSeries.X +
            PowerSeries.C (a ^ 2 * b ^ 2) * PowerSeries.X ^ 2) 1 := by
  refine eq_mul_invOfUnit_of_mul_eq (constantCoeff_evenOddDenom a b) ?_
  ext m
  rcases m with _ | _ | m
  · have h1 : symmSumTwo a (-b) (2 * ((0 : ℕ) : ℤ) + 1) = a - b := by
      simpa [← sub_eq_add_neg] using symmSumTwo_one a (-b)
    simp only [PowerSeries.coeff_zero_eq_constantCoeff]
    rw [map_mul, constantCoeff_evenOddDenom, one_mul, PowerSeries.constantCoeff_mk,
      PowerSeries.constantCoeff_C, Nat.cast_zero]
    exact h1
  · rw [evenOddDenom_mul_mk_coeff_one]
    have h1 : symmSumTwo a (-b) (2 * ((0 : ℕ) : ℤ) + 1) = a - b := by
      simpa [← sub_eq_add_neg] using symmSumTwo_one a (-b)
    have h3 : symmSumTwo a (-b) (2 * ((1 : ℕ) : ℤ) + 1) =
        (a - b) * ((a - b) ^ 2 + 2 * a * b) := by
      have ha := symmSumTwo_neg_add_two a b 1
      have hb := symmSumTwo_neg_add_two a b 0
      have h1' : symmSumTwo a (-b) ((1 : ℕ) : ℤ) = a - b := by
        simpa [← sub_eq_add_neg] using symmSumTwo_one a (-b)
      have h0' : symmSumTwo a (-b) ((0 : ℕ) : ℤ) = 1 := symmSumTwo_zero a (-b)
      rw [h1', h0'] at hb
      rw [show (1 + 2 : ℕ) = 3 by rfl, show (1 + 1 : ℕ) = 2 by rfl, hb, h1'] at ha
      rw [show 2 * ((1 : ℕ) : ℤ) + 1 = ((3 : ℕ) : ℤ) by rfl, ha]
      ring
    rw [h1, h3, PowerSeries.coeff_C, ite_eq_right (by omega : 1 ≠ 0)]
    ring
  · have hrec : ∀ k : ℕ, symmSumTwo a (-b) (2 * ((k + 2 : ℕ) : ℤ) + 1) =
        ((a - b) ^ 2 + 2 * a * b) * symmSumTwo a (-b) (2 * ((k + 1 : ℕ) : ℤ) + 1) -
          a ^ 2 * b ^ 2 * symmSumTwo a (-b) (2 * (k : ℤ) + 1) := by
      intro k
      have heq := symmSumTwo_neg_add_four a b (2 * k + 1)
      have h4 : (2 : ℤ) * ((k + 2 : ℕ) : ℤ) + 1 = ((2 * k + 1 + 4 : ℕ) : ℤ) := by push_cast; ring
      have h2 : (2 : ℤ) * ((k + 1 : ℕ) : ℤ) + 1 = ((2 * k + 1 + 2 : ℕ) : ℤ) := by push_cast; ring
      have h0 : (2 : ℤ) * (k : ℤ) + 1 = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h4, h2, h0]
      exact heq
    rw [evenOddDenom_mul_mk_coeff hrec m, PowerSeries.coeff_C, ite_eq_right (by omega : m + 2 ≠ 0)]

/-- Field-valued generating function of `S_{2n + 1}(a + [-b])`:
`∑_{n ≥ 0} S_{2n + 1}(a + [-b]) z^n =
  (a - b) * (1 - ((a - b)^2 + 2ab) z + a^2 b^2 z^2)⁻¹`. -/
theorem mk_symmSumTwo_neg_two_mul_add_one_eq_inv {K : Type*} [Field K] (a b : K) :
    PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a (-b) (2 * (n : ℤ) + 1)) =
      PowerSeries.C (a - b) *
        (1 - PowerSeries.C ((a - b) ^ 2 + 2 * a * b) * PowerSeries.X +
          PowerSeries.C (a ^ 2 * b ^ 2) * PowerSeries.X ^ 2)⁻¹ := by
  rw [mk_symmSumTwo_neg_two_mul_add_one_eq,
    PowerSeries.invOfUnit_eq' _ 1 (constantCoeff_evenOddDenom a b)]

/-- Explicit binomial formula for `LinearRecurrence.lucasU p q (n + 1)` over any commutative ring:
`U_{n + 1}(p, q) = ∑_{j = 0}^{⌊n/2⌋} (-1)^j \binom{n - j}{j} p^{n - 2j} q^j`. -/
theorem lucasU_succ_eq_sum_choose (p q : R) (n : ℕ) :
    LinearRecurrence.lucasU p q (n + 1) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : R) ^ j * ((n - j).choose j : R) * p ^ (n - 2 * j) * q ^ j := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.reduceAdd, Nat.reduceDiv, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_zero, one_mul, pow_one, mul_one]
    simp
  | more m ih0 ih1 =>
    have hrec : LinearRecurrence.lucasU p q (m + 3) =
        p * LinearRecurrence.lucasU p q (m + 2) - q * LinearRecurrence.lucasU p q (m + 1) :=
      LinearRecurrence.lucasU_add_two p q (m + 1)
    rw [hrec, ih1, ih0]
    let f : ℕ → ℕ → R := fun k j ↦
      (-1 : R) ^ j * ((k - j).choose j : R) * p ^ (k - 2 * j) * q ^ j
    change p * (∑ j ∈ Finset.range ((m + 1) / 2 + 1), f (m + 1) j) -
        q * (∑ j ∈ Finset.range (m / 2 + 1), f m j) =
      ∑ j ∈ Finset.range ((m + 2) / 2 + 1), f (m + 2) j
    have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
    rw [hdiv, Finset.sum_range_succ' (f (m + 2)) (m / 2 + 1)]
    have h0 : f (m + 2) 0 = p * f (m + 1) 0 := by
      simp [f, pow_succ']
    have hstep (j : ℕ) (hj : j ∈ Finset.range (m / 2 + 1)) :
        f (m + 2) (j + 1) = p * f (m + 1) (j + 1) - q * f m j := by
      have hj_le : j ≤ m / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h2j : 2 * j ≤ m := by omega
      have hchoose : (m + 2 - (j + 1)).choose (j + 1) =
          (m + 1 - (j + 1)).choose (j + 1) + (m - j).choose j := by
        have h1 : m + 2 - (j + 1) = (m - j) + 1 := by omega
        have h2 : m + 1 - (j + 1) = m - j := by omega
        rw [h1, h2, Nat.choose_succ_succ' (m - j) j, add_comm]
      dsimp only [f]
      rw [hchoose, Nat.cast_add]
      have hexp1 : m + 2 - 2 * (j + 1) = m - 2 * j := by omega
      rcases lt_or_ge (m + 1) (2 * (j + 1)) with hlt | hle
      · have hch0 : (m + 1 - (j + 1)).choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hch0, Nat.cast_zero, mul_zero, zero_mul, zero_mul, mul_zero, zero_sub, hexp1,
          pow_succ (-1 : R) j, pow_succ q j]
        ring
      · have hexp2 : m + 2 - 2 * (j + 1) = (m + 1 - 2 * (j + 1)) + 1 := by omega
        have hp : p ^ (m - 2 * j) = p * p ^ (m + 1 - 2 * (j + 1)) := by
          rw [← hexp1, hexp2, pow_succ']
        rw [hexp1, hp, pow_succ (-1 : R) j, pow_succ q j]
        ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, h0]
    have hp_extend :
        (∑ j ∈ Finset.range (m / 2 + 1), p * f (m + 1) (j + 1)) + p * f (m + 1) 0 =
          p * ∑ j ∈ Finset.range ((m + 1) / 2 + 1), f (m + 1) j := by
      rw [← Finset.sum_range_succ' (fun j ↦ p * f (m + 1) j) (m / 2 + 1), ← Finset.mul_sum]
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hr1 : (r + r) / 2 + 1 = r + 1 := by omega
        have hr2 : (r + r + 1) / 2 = r := by omega
        rw [hr1, hr2, Finset.sum_range_succ (f (r + r + 1)) (r + 1)]
        have hzero : f (r + r + 1) (r + 1) = 0 := by
          have hch : (r + r + 1 - (r + 1)).choose (r + 1) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          dsimp only [f]
          rw [hch]
          ring
        rw [hzero, add_zero]
      · have hr1 : (2 * r + 1) / 2 + 1 = r + 1 := by omega
        have hr2 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
        rw [hr1, hr2]
    have hq_eq : ∑ j ∈ Finset.range (m / 2 + 1), q * f m j =
        q * ∑ j ∈ Finset.range (m / 2 + 1), f m j := by
      rw [← Finset.mul_sum]
    rw [sub_add_eq_add_sub, hp_extend, hq_eq]

/-- Explicit binomial formula for `S_n(a + [-b])` over any commutative ring:
`S_n(a + [-b]) = ∑_{j = 0}^{⌊n/2⌋} \binom{n - j}{j} (a - b)^{n - 2j} (a b)^j`. -/
theorem symmSumTwo_neg_eq_sum_choose (a b : R) (n : ℕ) :
    symmSumTwo a (-b) n =
      ∑ j ∈ Finset.range (n / 2 + 1),
        ((n - j).choose j : R) * (a - b) ^ (n - 2 * j) * (a * b) ^ j := by
  rw [symmSumTwo_natCast_eq_lucasU, ← sub_eq_add_neg, mul_neg, lucasU_succ_eq_sum_choose]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_pow (a * b) j]
  have hsign : (-1 : R) ^ j * (-1 : R) ^ j = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨j, two_mul j⟩]
  calc
    (-1 : R) ^ j * ((n - j).choose j : R) * (a - b) ^ (n - 2 * j) * ((-1 : R) ^ j * (a * b) ^ j)
      = ((-1 : R) ^ j * (-1 : R) ^ j) *
          (((n - j).choose j : R) * (a - b) ^ (n - 2 * j) * (a * b) ^ j) := by ring
    _ = ((n - j).choose j : R) * (a - b) ^ (n - 2 * j) * (a * b) ^ j := by rw [hsign, one_mul]

/-- Explicit binomial formula for `S_{n - 1}(a + [-b])` when `1 ≤ n`:
`S_{n - 1}(a + [-b]) = ∑_{j = 0}^{⌊(n-1)/2⌋} \binom{n - j - 1}{j} (a - b)^{n - 2j - 1} (a b)^j`. -/
theorem symmSumTwo_neg_sub_one_eq_sum_choose (a b : R) {n : ℕ} (hn : 1 ≤ n) :
    symmSumTwo a (-b) ((n : ℤ) - 1) =
      ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
        ((n - j - 1).choose j : R) * (a - b) ^ (n - 2 * j - 1) * (a * b) ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, symmSumTwo_neg_eq_sum_choose]
  refine Finset.sum_congr (by rw [Nat.add_sub_cancel]) fun j _ ↦ ?_
  rw [show m + 1 - j - 1 = m - j by omega, show m + 1 - 2 * j - 1 = m - 2 * j by omega]

end TwoVarNegIdentities

end Papers.arxiv_2303_03802
