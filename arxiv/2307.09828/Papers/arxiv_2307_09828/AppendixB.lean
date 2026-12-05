module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Meljanac, S. Mignemi, "Realizations of
   the Yang-Poisson model on canonical phase space", arXiv:2307.09828 (v1),
   https://arxiv.org/abs/2307.09828. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Real.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Tactic
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Perturbative Expansion of the Symmetric Yang-Poisson Realization

This module formalizes the formal power series expansion, coupled recurrence relations,
uniqueness theorem, and exponent-consistency counterexample for the symmetric Yang-Poisson
realization on canonical phase space from Meljanac and Mignemi, *Realizations of the
Yang-Poisson model on canonical phase space* (`arXiv:2307.09828v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2307_09828.sqrtOneAddZSqSeries`: the bivariate formal power series expansion of
  `(1 + z ^ 2) ^ (1 / 2)` in `MvPowerSeries (Fin 2) ℝ`.
* `Papers.arxiv_2307_09828.symSeriesF`: the bivariate formal power series expansion of
  `(1 - (u - (sqrtOneAddZSqSeries - 1))) ^ (1 / 2)` in `MvPowerSeries (Fin 2) ℝ`.
* `Papers.arxiv_2307_09828.symCoeff`: the `(m, n)` coefficient of `u ^ m * z ^ n` in
  `symSeriesF`, together with low-order evaluations up to total degree four.
* `Papers.arxiv_2307_09828.RecurrenceB3` and `Papers.arxiv_2307_09828.RecurrenceB4`: the
  coupled quadratic recurrence relations governing the perturbative expansion coefficients.
* `Papers.arxiv_2307_09828.hSeriesCoeff`: the convolution coefficient in the expansion of the
  scalar generator `h`.
* `Papers.arxiv_2307_09828.recurrenceB3_symCoeff`,
  `Papers.arxiv_2307_09828.recurrenceB4_symCoeff`, and
  `Papers.arxiv_2307_09828.hSeriesCoeff_symCoeff_eq`: verification that `symCoeff` solves both
  recurrences and that `hSeriesCoeff symCoeff` gives the product expansion of `F(u, z) * G(v, z)`.
* `Papers.arxiv_2307_09828.eq_symCoeff_of_recurrenceB3_recurrenceB4`: uniqueness of the
  perturbative solution given `f 0 0 = 1` and `f 1 0 = -1 / 2`.
* `Papers.arxiv_2307_09828.counterexample_compiled_B1_exponents`: counterexample showing that
  the literal prefactor `α ^ (2 * m + n) * β ^ n` paired with `(p ^ 2) ^ m * (α * β * (x · p)) ^ n`
  produces `{xHat_1, xHat_2} = α ^ 2 * M_{12} ≠ β ^ 2 * M_{12}` at order two, whereas
  `(β ^ 2 * p ^ 2) ^ m * (α * β * (x · p)) ^ n` yields `β ^ 2 * M_{12}` and matches `symSeriesF`.

## Source correspondence

Formalizes the perturbative power-series derivation of the symmetric realization in Appendix B of
`arXiv:2307.09828v1` (strictly preceding `\end`), including the bivariate radical series, the
two quadratic recurrences, the product expansion for `h`, and the uniqueness argument.
-/

@[expose] public section

namespace Papers.arxiv_2307_09828

open Finset

/-! ### 1. Bivariate Formal Power Series for the Symmetric Solution -/

section BivariateSeries

private theorem binomialSeries_half_sq :
    (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ)) ^ 2 = 1 + PowerSeries.X := by
  rw [sq, ← PowerSeries.binomialSeries_add,
    show (1 / 2 : ℝ) + 1 / 2 = ((1 : ℕ) : ℝ) by norm_num,
    PowerSeries.binomialSeries_nat, pow_one]

/-- Formal power series expansion of `(1 + z ^ 2) ^ (1 / 2 : ℝ)` in `MvPowerSeries (Fin 2) ℝ`,
with `u = MvPowerSeries.X 0` and `z = MvPowerSeries.X 1`. -/
noncomputable def sqrtOneAddZSqSeries : MvPowerSeries (Fin 2) ℝ :=
  PowerSeries.subst ((MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℝ) ^ 2)
    (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ))

/-- Definitional unfolding of `sqrtOneAddZSqSeries`. -/
theorem sqrtOneAddZSqSeries_def :
    sqrtOneAddZSqSeries =
      PowerSeries.subst ((MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℝ) ^ 2)
        (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ)) := rfl

private theorem constantCoeff_X_one_sq :
    MvPowerSeries.constantCoeff ((MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℝ) ^ 2) = 0 := by
  simp

private theorem hasSubst_X_one_sq :
    PowerSeries.HasSubst ((MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℝ) ^ 2) :=
  PowerSeries.HasSubst.of_constantCoeff_zero constantCoeff_X_one_sq

/-- The constant coefficient of `sqrtOneAddZSqSeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_sqrtOneAddZSqSeries :
    MvPowerSeries.constantCoeff sqrtOneAddZSqSeries = 1 := by
  rw [sqrtOneAddZSqSeries_def,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero constantCoeff_X_one_sq]
  simp

/-- Squaring `sqrtOneAddZSqSeries` recovers `1 + (MvPowerSeries.X 1) ^ 2`. -/
@[simp]
theorem sqrtOneAddZSqSeries_sq :
    sqrtOneAddZSqSeries ^ 2 = 1 + (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℝ) ^ 2 := by
  rw [sqrtOneAddZSqSeries_def, ← PowerSeries.subst_pow hasSubst_X_one_sq,
    binomialSeries_half_sq, ← map_one PowerSeries.C, PowerSeries.subst_add hasSubst_X_one_sq,
    PowerSeries.subst_C, PowerSeries.subst_X hasSubst_X_one_sq, map_one]

/-- Formal power series expansion of `(1 - (u - (√(1 + z²) - 1))) ^ (1 / 2 : ℝ)` in
`MvPowerSeries (Fin 2) ℝ`, with `u = MvPowerSeries.X 0` and `z = MvPowerSeries.X 1`. -/
noncomputable def symSeriesF : MvPowerSeries (Fin 2) ℝ :=
  PowerSeries.subst
    (-(MvPowerSeries.X 0 - (sqrtOneAddZSqSeries - 1) : MvPowerSeries (Fin 2) ℝ))
    (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ))

/-- Definitional unfolding of `symSeriesF`. -/
theorem symSeriesF_def :
    symSeriesF =
      PowerSeries.subst
        (-(MvPowerSeries.X 0 - (sqrtOneAddZSqSeries - 1) : MvPowerSeries (Fin 2) ℝ))
        (PowerSeries.binomialSeries ℝ (1 / 2 : ℝ)) := rfl

private theorem constantCoeff_symArg :
    MvPowerSeries.constantCoeff
      (-(MvPowerSeries.X 0 - (sqrtOneAddZSqSeries - 1) : MvPowerSeries (Fin 2) ℝ)) = 0 := by
  simp [constantCoeff_sqrtOneAddZSqSeries]

private theorem hasSubst_symArg :
    PowerSeries.HasSubst
      (-(MvPowerSeries.X 0 - (sqrtOneAddZSqSeries - 1) : MvPowerSeries (Fin 2) ℝ)) :=
  PowerSeries.HasSubst.of_constantCoeff_zero constantCoeff_symArg

/-- The constant coefficient of `symSeriesF` is `1`. -/
@[simp, grind =]
theorem constantCoeff_symSeriesF : MvPowerSeries.constantCoeff symSeriesF = 1 := by
  rw [symSeriesF_def,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero constantCoeff_symArg]
  simp

/-- Squaring `symSeriesF` yields `sqrtOneAddZSqSeries - MvPowerSeries.X 0`. -/
@[simp]
theorem symSeriesF_sq :
    symSeriesF ^ 2 = sqrtOneAddZSqSeries - (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℝ) := by
  rw [symSeriesF_def, ← PowerSeries.subst_pow hasSubst_symArg, binomialSeries_half_sq,
    ← map_one PowerSeries.C, PowerSeries.subst_add hasSubst_symArg, PowerSeries.subst_C,
    PowerSeries.subst_X hasSubst_symArg, map_one]
  ring

/-- The coefficient `f_{m, n}` of `u ^ m * z ^ n` in `symSeriesF`. -/
noncomputable def symCoeff (m n : ℕ) : ℝ :=
  MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) symSeriesF

/-- Definitional unfolding of `symCoeff`. -/
theorem symCoeff_def (m n : ℕ) :
    symCoeff m n =
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) symSeriesF := rfl

/-- Constant term `symCoeff 0 0 = 1`. -/
@[simp, grind =]
theorem symCoeff_zero_zero : symCoeff 0 0 = 1 := by
  rw [symCoeff_def, Finsupp.single_zero, Finsupp.single_zero, add_zero,
    MvPowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_symSeriesF]

end BivariateSeries

/-! ### 2. Coupled Quadratic Recurrence Relations and Product Expansion -/

section Recurrences

/-- First quadratic recurrence relation for the symmetric realization expansion, holding for all
`(m, n) ≠ (0, 0)`. -/
def RecurrenceB3 (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ m n : ℕ, (m ≠ 0 ∨ n ≠ 0) →
    ∑ l ∈ Finset.range (m + 2), ∑ k ∈ Finset.range (n + 1),
      (l : ℝ) * f l k * f (m + 1 - l) (n - k) = 0

/-- Definitional unfolding of `RecurrenceB3`. -/
theorem recurrenceB3_def (f : ℕ → ℕ → ℝ) :
    RecurrenceB3 f ↔
      ∀ m n : ℕ, (m ≠ 0 ∨ n ≠ 0) →
        ∑ l ∈ Finset.range (m + 2), ∑ k ∈ Finset.range (n + 1),
          (l : ℝ) * f l k * f (m + 1 - l) (n - k) = 0 :=
  Iff.rfl

/-- Second quadratic recurrence relation for the symmetric realization expansion, arising from the
mixed `{h, xHat}` and `{h, pHat}` brackets for all `m, m', n : ℕ`. -/
def RecurrenceB4 (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ m m' n : ℕ,
    (∑ k ∈ Finset.range (n + 2),
      ((n + 1 : ℝ) * f m k * f m' (n + 1 - k)
        - 2 * (m : ℝ) * (k : ℝ) * f m (n + 1 - k) * f m' k
        - 2 * (m' : ℝ) * (k : ℝ) * f m k * f m' (n + 1 - k)))
      - 4 * ((m : ℝ) + 1) * ((m' : ℝ) + 1) *
        ∑ k ∈ Finset.range n, f (m + 1) k * f (m' + 1) (n - 1 - k) = 0

/-- Definitional unfolding of `RecurrenceB4`. -/
theorem recurrenceB4_def (f : ℕ → ℕ → ℝ) :
    RecurrenceB4 f ↔
      ∀ m m' n : ℕ,
        (∑ k ∈ Finset.range (n + 2),
          ((n + 1 : ℝ) * f m k * f m' (n + 1 - k)
            - 2 * (m : ℝ) * (k : ℝ) * f m (n + 1 - k) * f m' k
            - 2 * (m' : ℝ) * (k : ℝ) * f m k * f m' (n + 1 - k)))
          - 4 * ((m : ℝ) + 1) * ((m' : ℝ) + 1) *
            ∑ k ∈ Finset.range n, f (m + 1) k * f (m' + 1) (n - 1 - k) = 0 :=
  Iff.rfl

/-- Convolution coefficient `h^n_{m, m'}` in the product expansion `h = f(p^2, z) * g(x^2, z)`. -/
def hSeriesCoeff (f : ℕ → ℕ → ℝ) (m m' n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), f m k * f m' (n - k)

/-- Definitional unfolding of `hSeriesCoeff`. -/
theorem hSeriesCoeff_def (f : ℕ → ℕ → ℝ) (m m' n : ℕ) :
    hSeriesCoeff f m m' n = ∑ k ∈ Finset.range (n + 1), f m k * f m' (n - k) := rfl

end Recurrences

/-! ### 3. Verification that `symCoeff` Solves the Recurrence System and Product Formula -/

section Verification

private theorem coeff_mul_fin2 (φ ψ : MvPowerSeries (Fin 2) ℝ) (m n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) (φ * ψ) =
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (n + 1),
        MvPowerSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b) φ *
          MvPowerSeries.coeff (Finsupp.single 0 (m - a) + Finsupp.single 1 (n - b)) ψ := by
  classical
  rw [MvPowerSeries.coeff_mul, ← Finset.sum_product']
  refine (Finset.sum_bij
    (fun (ab : ℕ × ℕ) _ ↦ (Finsupp.single (0 : Fin 2) ab.1 + Finsupp.single 1 ab.2,
      Finsupp.single (0 : Fin 2) (m - ab.1) + Finsupp.single 1 (n - ab.2)))
    (fun ab hab ↦ ?_) (fun ab₁ _ ab₂ _ h ↦ ?_) (fun pq hpq ↦ ?_) (fun _ _ ↦ rfl)).symm
  · simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hab
    rw [Finset.mem_antidiagonal]
    ext i
    fin_cases i <;> simp <;> lia
  · have h0 := DFunLike.congr_fun (Prod.mk.inj h).1 0
    have h1 := DFunLike.congr_fun (Prod.mk.inj h).1 1
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
    exact Prod.ext h0 h1
  · rw [Finset.mem_antidiagonal] at hpq
    refine ⟨(pq.1 0, pq.1 1), ?_, ?_⟩
    · have h0 := DFunLike.congr_fun hpq 0
      have h1 := DFunLike.congr_fun hpq 1
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
      simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨by lia, by lia⟩
    · have h0 := DFunLike.congr_fun hpq 0
      have h1 := DFunLike.congr_fun hpq 1
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
      refine Prod.ext ?_ ?_ <;>
      · ext i
        fin_cases i <;> simp <;> lia

private theorem pderiv_zero_sqrtOneAddZSqSeries :
    MvPowerSeries.pderiv (R := ℝ) 0 sqrtOneAddZSqSeries = 0 := by
  rw [sqrtOneAddZSqSeries_def, PowerSeries.pderiv_subst hasSubst_X_one_sq]
  have hp : MvPowerSeries.pderiv (R := ℝ) 0
      ((MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℝ) ^ 2) = 0 := by
    rw [MvPowerSeries.pderiv_pow, MvPowerSeries.pderiv_X_of_ne (by decide)]
    simp
  rw [hp, mul_zero]

private theorem two_mul_symSeriesF_mul_pderiv_zero :
    2 * symSeriesF * MvPowerSeries.pderiv (R := ℝ) 0 symSeriesF = -1 := by
  have h := congrArg (MvPowerSeries.pderiv (R := ℝ) 0) symSeriesF_sq
  rw [MvPowerSeries.pderiv_pow, Nat.cast_ofNat, pow_one, map_sub,
    pderiv_zero_sqrtOneAddZSqSeries, MvPowerSeries.pderiv_X_self, zero_sub] at h
  simpa [mul_assoc] using h

private theorem coeff_symSeriesF_mul_pderiv_zero (m n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n)
        (symSeriesF * MvPowerSeries.pderiv (R := ℝ) 0 symSeriesF) =
      ∑ l ∈ Finset.range (m + 2), ∑ k ∈ Finset.range (n + 1),
        (l : ℝ) * symCoeff l k * symCoeff (m + 1 - l) (n - k) := by
  rw [mul_comm, coeff_mul_fin2, Finset.sum_range_succ' _ (m + 1)]
  simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [MvPowerSeries.coeff_pderiv]
  have hadd : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b + Finsupp.single 0 1 =
      Finsupp.single 0 (a + 1) + Finsupp.single 1 b := by
    ext i
    fin_cases i <;> simp
  have hval : ((Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b : Fin 2 →₀ ℕ) 0) = a := by
    simp
  rw [hadd, hval, ← symCoeff_def, ← symCoeff_def]
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_add_right]
  ring

/-- The coefficient `symCoeff 1 0` equals `-1 / 2`. -/
@[simp, grind =]
theorem symCoeff_one_zero : symCoeff 1 0 = -1 / 2 := by
  have h := congrArg (MvPowerSeries.coeff (0 : Fin 2 →₀ ℕ)) two_mul_symSeriesF_mul_pderiv_zero
  have h0 : (0 : Fin 2 →₀ ℕ) = Finsupp.single 0 0 + Finsupp.single 1 0 := by simp
  have hC2 : (2 : MvPowerSeries (Fin 2) ℝ) = MvPowerSeries.C 2 := by rw [map_ofNat]
  rw [mul_assoc, hC2, MvPowerSeries.coeff_C_mul, h0, coeff_symSeriesF_mul_pderiv_zero] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_mul,
    Nat.cast_one, one_mul, Nat.sub_self, Nat.sub_zero, symCoeff_zero_zero, mul_one] at h
  rw [← h0, map_neg, MvPowerSeries.coeff_zero_one] at h
  linarith

/-- The symmetric series coefficients `symCoeff` satisfy the first quadratic recurrence for all
`(m, n) ≠ (0, 0)`. -/
theorem recurrenceB3_symCoeff : RecurrenceB3 symCoeff := by
  intro m n hmn
  have h := congrArg (MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n))
    two_mul_symSeriesF_mul_pderiv_zero
  have hne : Finsupp.single (0 : Fin 2) m + Finsupp.single 1 n ≠ 0 := by
    intro hzero
    rcases hmn with hm | hn
    · have h0 : m = 0 := by simpa using DFunLike.congr_fun hzero 0
      exact hm h0
    · have h1 : n = 0 := by simpa using DFunLike.congr_fun hzero 1
      exact hn h1
  have hC2 : (2 : MvPowerSeries (Fin 2) ℝ) = MvPowerSeries.C 2 := by rw [map_ofNat]
  rw [mul_assoc, hC2, MvPowerSeries.coeff_C_mul, coeff_symSeriesF_mul_pderiv_zero, map_neg,
    ← map_one MvPowerSeries.C, MvPowerSeries.coeff_C_of_ne_zero hne, neg_zero] at h
  exact mul_eq_zero.mp h |>.resolve_left two_ne_zero

/-- Embedding of `(u, z)` into `(u, v, z)` on `Fin 3`. -/
def embUZ : Fin 2 ↪ Fin 3 where
  toFun := ![0, 2]
  inj' a b h := by fin_cases a <;> fin_cases b <;> simp_all

/-- Embedding of `(v, z)` into `(u, v, z)` on `Fin 3`. -/
def embVZ : Fin 2 ↪ Fin 3 where
  toFun := ![1, 2]
  inj' a b h := by fin_cases a <;> fin_cases b <;> simp_all

private theorem embUZ_zero : embUZ 0 = 0 := rfl
private theorem embUZ_one : embUZ 1 = 2 := rfl
private theorem embVZ_zero : embVZ 0 = 1 := rfl
private theorem embVZ_one : embVZ 1 = 2 := rfl

private theorem one_notMem_range_embUZ : (1 : Fin 3) ∉ Set.range embUZ := by
  rintro ⟨a, ha⟩
  fin_cases a
  · exact absurd ha (by decide)
  · exact absurd ha (by decide)

private theorem zero_notMem_range_embVZ : (0 : Fin 3) ∉ Set.range embVZ := by
  rintro ⟨a, ha⟩
  fin_cases a
  · exact absurd ha (by decide)
  · exact absurd ha (by decide)

private theorem pderiv_rename_apply (e : Fin 2 ↪ Fin 3)
    (p : MvPowerSeries (Fin 2) ℝ) (j : Fin 2) :
    MvPowerSeries.pderiv (R := ℝ) (e j) (MvPowerSeries.rename e p) =
      MvPowerSeries.rename e (MvPowerSeries.pderiv j p) := by
  rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.pderiv_subst (MvPowerSeries.HasSubst.X_comp e),
    Finset.sum_eq_single j]
  · simp [← MvPowerSeries.rename_eq_subst]
  · intro k _ hk
    rw [Function.comp_apply, MvPowerSeries.pderiv_X_of_ne (fun h ↦ hk (e.injective h)), mul_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

private theorem pderiv_rename_UZ (p : MvPowerSeries (Fin 2) ℝ) (j : Fin 2) :
    MvPowerSeries.pderiv (R := ℝ) (embUZ j) (MvPowerSeries.rename embUZ p) =
      MvPowerSeries.rename embUZ (MvPowerSeries.pderiv j p) :=
  pderiv_rename_apply embUZ p j

private theorem pderiv_rename_VZ (p : MvPowerSeries (Fin 2) ℝ) (j : Fin 2) :
    MvPowerSeries.pderiv (R := ℝ) (embVZ j) (MvPowerSeries.rename embVZ p) =
      MvPowerSeries.rename embVZ (MvPowerSeries.pderiv j p) :=
  pderiv_rename_apply embVZ p j

private theorem pderiv_zero_rename_embUZ_sqrt :
    MvPowerSeries.pderiv (R := ℝ) 0 (MvPowerSeries.rename embUZ sqrtOneAddZSqSeries) = 0 := by
  change MvPowerSeries.pderiv (R := ℝ) (embUZ 0)
      (MvPowerSeries.rename embUZ sqrtOneAddZSqSeries) = 0
  rw [pderiv_rename_UZ, pderiv_zero_sqrtOneAddZSqSeries, map_zero]

private theorem pderiv_one_rename_embVZ_sqrt :
    MvPowerSeries.pderiv (R := ℝ) 1 (MvPowerSeries.rename embVZ sqrtOneAddZSqSeries) = 0 := by
  change MvPowerSeries.pderiv (R := ℝ) (embVZ 0)
      (MvPowerSeries.rename embVZ sqrtOneAddZSqSeries) = 0
  rw [pderiv_rename_VZ, pderiv_zero_sqrtOneAddZSqSeries, map_zero]

private theorem rename_embUZ_sqrt_eq_embVZ :
    MvPowerSeries.rename embUZ sqrtOneAddZSqSeries =
      MvPowerSeries.rename embVZ sqrtOneAddZSqSeries := by
  set sU := MvPowerSeries.rename embUZ sqrtOneAddZSqSeries
  set sV := MvPowerSeries.rename embVZ sqrtOneAddZSqSeries
  have hsq : sU ^ 2 = sV ^ 2 := by
    rw [← map_pow, ← map_pow, sqrtOneAddZSqSeries_sq, map_add, map_one, map_pow,
      MvPowerSeries.rename_X, embUZ_one, map_add, map_one, map_pow,
      MvPowerSeries.rename_X, embVZ_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have hc := congrArg MvPowerSeries.constantCoeff h
    rw [MvPowerSeries.constantCoeff_rename, map_neg, MvPowerSeries.constantCoeff_rename,
      constantCoeff_sqrtOneAddZSqSeries] at hc
    linarith

private theorem pde_three_var :
    let F3 : MvPowerSeries (Fin 3) ℝ := MvPowerSeries.rename embUZ symSeriesF
    let G3 : MvPowerSeries (Fin 3) ℝ := MvPowerSeries.rename embVZ symSeriesF
    MvPowerSeries.pderiv (R := ℝ) 2 (F3 * G3)
      - 2 * MvPowerSeries.X 0 * MvPowerSeries.pderiv 0 F3 * MvPowerSeries.pderiv 2 G3
      - 2 * MvPowerSeries.X 1 * MvPowerSeries.pderiv 2 F3 * MvPowerSeries.pderiv 1 G3
      - 4 * MvPowerSeries.X 2 * MvPowerSeries.pderiv 0 F3 * MvPowerSeries.pderiv 1 G3 = 0 := by
  intro F3 G3
  set S3 : MvPowerSeries (Fin 3) ℝ := MvPowerSeries.rename embUZ sqrtOneAddZSqSeries
  have hS3_sq : S3 ^ 2 = 1 + (MvPowerSeries.X 2 : MvPowerSeries (Fin 3) ℝ) ^ 2 := by
    rw [← map_pow, sqrtOneAddZSqSeries_sq, map_add, map_one, map_pow,
      MvPowerSeries.rename_X, embUZ_one]
  have hF3_sq : F3 ^ 2 = S3 - MvPowerSeries.X 0 := by
    rw [← map_pow, symSeriesF_sq, map_sub, MvPowerSeries.rename_X, embUZ_zero]
  have hG3_sq : G3 ^ 2 = S3 - MvPowerSeries.X 1 := by
    rw [← map_pow, symSeriesF_sq, map_sub, MvPowerSeries.rename_X, embVZ_zero,
      ← rename_embUZ_sqrt_eq_embVZ]
  have hSd2 : S3 * MvPowerSeries.pderiv (R := ℝ) 2 S3 = MvPowerSeries.X 2 := by
    have h := congrArg (MvPowerSeries.pderiv (R := ℝ) 2) hS3_sq
    rw [MvPowerSeries.pderiv_pow, Nat.cast_ofNat, pow_one, map_add, MvPowerSeries.pderiv_one,
      zero_add, MvPowerSeries.pderiv_pow, Nat.cast_ofNat, pow_one,
      MvPowerSeries.pderiv_X_self, mul_one] at h
    have h2 : (2 : MvPowerSeries (Fin 3) ℝ) * (S3 * MvPowerSeries.pderiv 2 S3) =
        2 * MvPowerSeries.X 2 := by
      simpa [mul_assoc] using h
    have h2ne : (2 : MvPowerSeries (Fin 3) ℝ) ≠ 0 := by
      intro h0
      have hc := congrArg MvPowerSeries.constantCoeff h0
      rw [← map_ofNat MvPowerSeries.C 2, MvPowerSeries.constantCoeff_C] at hc
      norm_num at hc
    exact mul_left_cancel₀ h2ne h2
  have hFd0 : 2 * F3 * MvPowerSeries.pderiv (R := ℝ) 0 F3 = -1 := by
    have h := congrArg (MvPowerSeries.pderiv (R := ℝ) 0) hF3_sq
    rw [MvPowerSeries.pderiv_pow, Nat.cast_ofNat, pow_one, map_sub,
      pderiv_zero_rename_embUZ_sqrt, MvPowerSeries.pderiv_X_self, zero_sub] at h
    simpa [mul_assoc] using h
  have hFd2 : 2 * F3 * MvPowerSeries.pderiv (R := ℝ) 2 F3 = MvPowerSeries.pderiv 2 S3 := by
    have h := congrArg (MvPowerSeries.pderiv (R := ℝ) 2) hF3_sq
    rw [MvPowerSeries.pderiv_pow, Nat.cast_ofNat, pow_one, map_sub,
      MvPowerSeries.pderiv_X_of_ne (by decide), sub_zero] at h
    simpa [mul_assoc] using h
  have hGd1 : 2 * G3 * MvPowerSeries.pderiv (R := ℝ) 1 G3 = -1 := by
    have h := congrArg (MvPowerSeries.pderiv (R := ℝ) 1) hG3_sq
    rw [MvPowerSeries.pderiv_pow, Nat.cast_ofNat, pow_one, map_sub] at h
    dsimp only [S3] at h
    rw [rename_embUZ_sqrt_eq_embVZ, pderiv_one_rename_embVZ_sqrt,
      MvPowerSeries.pderiv_X_self, zero_sub] at h
    simpa [mul_assoc] using h
  have hGd2 : 2 * G3 * MvPowerSeries.pderiv (R := ℝ) 2 G3 = MvPowerSeries.pderiv 2 S3 := by
    have h := congrArg (MvPowerSeries.pderiv (R := ℝ) 2) hG3_sq
    rw [MvPowerSeries.pderiv_pow, Nat.cast_ofNat, pow_one, map_sub,
      MvPowerSeries.pderiv_X_of_ne (by decide), sub_zero] at h
    simpa [mul_assoc] using h
  set P : MvPowerSeries (Fin 3) ℝ :=
    MvPowerSeries.pderiv (R := ℝ) 2 (F3 * G3)
      - 2 * MvPowerSeries.X 0 * MvPowerSeries.pderiv 0 F3 * MvPowerSeries.pderiv 2 G3
      - 2 * MvPowerSeries.X 1 * MvPowerSeries.pderiv 2 F3 * MvPowerSeries.pderiv 1 G3
      - 4 * MvPowerSeries.X 2 * MvPowerSeries.pderiv 0 F3 * MvPowerSeries.pderiv 1 G3
  have hmul : (2 * S3 * F3 * G3) * P = 0 := by
    have hleib : MvPowerSeries.pderiv (R := ℝ) 2 (F3 * G3) =
        F3 * MvPowerSeries.pderiv 2 G3 + G3 * MvPowerSeries.pderiv 2 F3 := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    calc
      (2 * S3 * F3 * G3) * P
        = S3 * (G3 ^ 2) * (2 * F3 * MvPowerSeries.pderiv 2 F3)
          + S3 * (F3 ^ 2) * (2 * G3 * MvPowerSeries.pderiv 2 G3)
          - MvPowerSeries.X 0 * (2 * F3 * MvPowerSeries.pderiv 0 F3) *
              (S3 * (2 * G3 * MvPowerSeries.pderiv 2 G3))
          - MvPowerSeries.X 1 * (S3 * (2 * F3 * MvPowerSeries.pderiv 2 F3)) *
              (2 * G3 * MvPowerSeries.pderiv 1 G3)
          - 2 * S3 * MvPowerSeries.X 2 * (2 * F3 * MvPowerSeries.pderiv 0 F3) *
              (2 * G3 * MvPowerSeries.pderiv 1 G3) := by
          dsimp only [P]
          rw [hleib]
          ring
      _ = (S3 - MvPowerSeries.X 1) * (S3 * MvPowerSeries.pderiv 2 S3)
          + (S3 - MvPowerSeries.X 0) * (S3 * MvPowerSeries.pderiv 2 S3)
          - MvPowerSeries.X 0 * (-1) * (S3 * MvPowerSeries.pderiv 2 S3)
          - MvPowerSeries.X 1 * (S3 * MvPowerSeries.pderiv 2 S3) * (-1)
          - 2 * S3 * MvPowerSeries.X 2 * (-1) * (-1) := by
          rw [hF3_sq, hG3_sq, hFd0, hFd2, hGd1, hGd2]
          ring
      _ = (S3 - MvPowerSeries.X 1) * MvPowerSeries.X 2
          + (S3 - MvPowerSeries.X 0) * MvPowerSeries.X 2
          - MvPowerSeries.X 0 * (-1) * MvPowerSeries.X 2
          - MvPowerSeries.X 1 * MvPowerSeries.X 2 * (-1)
          - 2 * S3 * MvPowerSeries.X 2 * (-1) * (-1) := by
          rw [hSd2]
      _ = 0 := by ring
  have hne : (2 * S3 * F3 * G3) ≠ 0 := by
    intro h0
    have hc := congrArg MvPowerSeries.constantCoeff h0
    simp only [map_mul, map_ofNat, MvPowerSeries.constantCoeff_rename,
      constantCoeff_sqrtOneAddZSqSeries, constantCoeff_symSeriesF, S3, F3, G3] at hc
    norm_num at hc
  exact (mul_eq_zero.mp hmul).resolve_left hne

private theorem coeff_mul_fin3 (φ ψ : MvPowerSeries (Fin 3) ℝ) (m m' n : ℕ) :
    MvPowerSeries.coeff
        (Finsupp.single 0 m + Finsupp.single 1 m' + Finsupp.single 2 n) (φ * ψ) =
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m' + 1), ∑ c ∈ Finset.range (n + 1),
        MvPowerSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c) φ *
          MvPowerSeries.coeff
            (Finsupp.single 0 (m - a) + Finsupp.single 1 (m' - b) +
              Finsupp.single 2 (n - c)) ψ := by
  classical
  rw [MvPowerSeries.coeff_mul,
    ← Finset.sum_product' (Finset.range (m + 1)) (Finset.range (m' + 1)),
    ← Finset.sum_product' (Finset.range (m + 1) ×ˢ Finset.range (m' + 1)) (Finset.range (n + 1))]
  refine (Finset.sum_bij
    (fun (abc : (ℕ × ℕ) × ℕ) _ ↦
      (Finsupp.single (0 : Fin 3) abc.1.1 + Finsupp.single 1 abc.1.2 + Finsupp.single 2 abc.2,
       Finsupp.single (0 : Fin 3) (m - abc.1.1) + Finsupp.single 1 (m' - abc.1.2) +
         Finsupp.single 2 (n - abc.2)))
    (fun abc habc ↦ ?_) (fun abc₁ _ abc₂ _ h ↦ ?_) (fun pq hpq ↦ ?_) (fun _ _ ↦ rfl)).symm
  · simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at habc
    rw [Finset.mem_antidiagonal]
    ext i
    fin_cases i <;> simp <;> lia
  · have h0 := DFunLike.congr_fun (Prod.mk.inj h).1 0
    have h1 := DFunLike.congr_fun (Prod.mk.inj h).1 1
    have h2 := DFunLike.congr_fun (Prod.mk.inj h).1 2
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), add_zero, zero_add] at h0 h1 h2
    exact Prod.ext (Prod.ext h0 h1) h2
  · rw [Finset.mem_antidiagonal] at hpq
    refine ⟨((pq.1 0, pq.1 1), pq.1 2), ?_, ?_⟩
    · have h0 := DFunLike.congr_fun hpq 0
      have h1 := DFunLike.congr_fun hpq 1
      have h2 := DFunLike.congr_fun hpq 2
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), add_zero, zero_add] at h0 h1 h2
      simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨⟨by lia, by lia⟩, by lia⟩
    · have h0 := DFunLike.congr_fun hpq 0
      have h1 := DFunLike.congr_fun hpq 1
      have h2 := DFunLike.congr_fun hpq 2
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), add_zero, zero_add] at h0 h1 h2
      refine Prod.ext ?_ ?_ <;>
      · ext i
        fin_cases i <;> simp <;> lia

private theorem coeff_rename_embUZ_mul_embVZ (f g : MvPowerSeries (Fin 2) ℝ) (m m' n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 m' + Finsupp.single 2 n)
        (MvPowerSeries.rename embUZ f * MvPowerSeries.rename embVZ g) =
      ∑ k ∈ Finset.range (n + 1),
        MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) f *
          MvPowerSeries.coeff (Finsupp.single 0 m' + Finsupp.single 1 (n - k)) g := by
  rw [coeff_mul_fin3]
  have hF : ∀ a b c : ℕ,
      MvPowerSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c)
          (MvPowerSeries.rename embUZ f) =
        if b = 0 then MvPowerSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 c) f else 0 := by
    intro a b c
    split_ifs with hb
    · subst hb
      simp only [Finsupp.single_zero, add_zero]
      have hemb : Finsupp.single (0 : Fin 3) a + Finsupp.single 2 c =
          Finsupp.embDomain embUZ (Finsupp.single 0 a + Finsupp.single 1 c) := by
        rw [Finsupp.embDomain_add, Finsupp.embDomain_single, Finsupp.embDomain_single,
          embUZ_zero, embUZ_one]
      rw [hemb, MvPowerSeries.coeff_embDomain_rename]
    · apply MvPowerSeries.coeff_rename_eq_zero
      rintro ⟨x, hx⟩
      have h1 : b = (Finsupp.mapDomain embUZ x) 1 := by
        have hx1 := (DFunLike.congr_fun hx 1).symm
        simpa [Finsupp.single_apply] using hx1
      rw [Finsupp.mapDomain_of_notMem_range _ _ one_notMem_range_embUZ] at h1
      exact hb h1
  have hG : ∀ a b c : ℕ,
      MvPowerSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c)
          (MvPowerSeries.rename embVZ g) =
        if a = 0 then MvPowerSeries.coeff (Finsupp.single 0 b + Finsupp.single 1 c) g else 0 := by
    intro a b c
    split_ifs with ha
    · subst ha
      simp only [Finsupp.single_zero, zero_add]
      have hemb : Finsupp.single (1 : Fin 3) b + Finsupp.single 2 c =
          Finsupp.embDomain embVZ (Finsupp.single 0 b + Finsupp.single 1 c) := by
        rw [Finsupp.embDomain_add, Finsupp.embDomain_single, Finsupp.embDomain_single,
          embVZ_zero, embVZ_one]
      rw [hemb, MvPowerSeries.coeff_embDomain_rename]
    · apply MvPowerSeries.coeff_rename_eq_zero
      rintro ⟨x, hx⟩
      have h0 : a = (Finsupp.mapDomain embVZ x) 0 := by
        have hx0 := (DFunLike.congr_fun hx 0).symm
        simpa [Finsupp.single_apply] using hx0
      rw [Finsupp.mapDomain_of_notMem_range _ _ zero_notMem_range_embVZ] at h0
      exact ha h0
  simp_rw [hF, hG]
  rw [Finset.sum_eq_single m]
  · simp only [Nat.sub_self, ↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro a ha ham
    have hma : m - a ≠ 0 := by
      rw [Finset.mem_range, Nat.lt_succ_iff] at ha
      lia
    simp [hma]
  · simp

/-- The `(m, m', n)` coefficient of `F(u, z) * G(v, z)` in `MvPowerSeries (Fin 3) ℝ` equals
`hSeriesCoeff symCoeff m m' n`. -/
theorem hSeriesCoeff_symCoeff_eq (m m' n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 m' + Finsupp.single 2 n)
      (MvPowerSeries.rename embUZ symSeriesF * MvPowerSeries.rename embVZ symSeriesF) =
      hSeriesCoeff symCoeff m m' n := by
  rw [coeff_rename_embUZ_mul_embVZ, hSeriesCoeff_def]
  rfl

private theorem coeff_X_mul_fin3 (i : Fin 3) (φ : MvPowerSeries (Fin 3) ℝ) (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X i * φ) =
      if 1 ≤ d i then MvPowerSeries.coeff (d - Finsupp.single i 1) φ else 0 := by
  simp only [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, one_mul, Finsupp.single_le_iff]

/-- The symmetric series coefficients `symCoeff` satisfy the second quadratic recurrence for all
`m, m', n : ℕ`. -/
theorem recurrenceB4_symCoeff : RecurrenceB4 symCoeff := by
  intro m m' n
  set F3 : MvPowerSeries (Fin 3) ℝ := MvPowerSeries.rename embUZ symSeriesF
  set G3 : MvPowerSeries (Fin 3) ℝ := MvPowerSeries.rename embVZ symSeriesF
  set d : Fin 3 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 m' + Finsupp.single 2 n
  have h1 : MvPowerSeries.coeff d (MvPowerSeries.pderiv (R := ℝ) 2 (F3 * G3)) =
      ∑ k ∈ Finset.range (n + 2), (n + 1 : ℝ) * symCoeff m k * symCoeff m' (n + 1 - k) := by
    rw [MvPowerSeries.coeff_pderiv]
    have hd2 : d 2 = n := by simp [d]
    have hdadd : d + Finsupp.single 2 1 =
        Finsupp.single 0 m + Finsupp.single 1 m' + Finsupp.single 2 (n + 1) := by
      ext i
      fin_cases i <;> simp [d]
    rw [hd2, hdadd, hSeriesCoeff_symCoeff_eq, hSeriesCoeff_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have h2 : MvPowerSeries.coeff d
        (2 * MvPowerSeries.X 0 * MvPowerSeries.pderiv (R := ℝ) 0 F3 * MvPowerSeries.pderiv 2 G3) =
      ∑ k ∈ Finset.range (n + 2),
        2 * (m : ℝ) * (k : ℝ) * symCoeff m (n + 1 - k) * symCoeff m' k := by
    have hrew : (2 : MvPowerSeries (Fin 3) ℝ) * MvPowerSeries.X 0 *
        MvPowerSeries.pderiv (R := ℝ) 0 F3 * MvPowerSeries.pderiv 2 G3 =
        MvPowerSeries.C (2 : ℝ) * (MvPowerSeries.X 0 *
          (MvPowerSeries.pderiv 0 F3 * MvPowerSeries.pderiv 2 G3)) := by
      rw [map_ofNat]
      ring
    rw [hrew, MvPowerSeries.coeff_C_mul, coeff_X_mul_fin3]
    cases m with
    | zero =>
      have hd0 : ¬ (1 ≤ d 0) := by simp [d]
      simp [hd0]
    | succ m0 =>
      have hd0 : 1 ≤ d 0 := by simp [d]
      have hdsub : d - Finsupp.single 0 1 =
          Finsupp.single 0 m0 + Finsupp.single 1 m' + Finsupp.single 2 n := by
        ext i
        fin_cases i <;> simp [d]
      rw [ite_eq_left hd0, hdsub]
      change 2 * MvPowerSeries.coeff
          (Finsupp.single 0 m0 + Finsupp.single 1 m' + Finsupp.single 2 n)
          (MvPowerSeries.pderiv (R := ℝ) (embUZ 0) F3 *
            MvPowerSeries.pderiv (R := ℝ) (embVZ 1) G3) = _
      rw [pderiv_rename_UZ, pderiv_rename_VZ, coeff_rename_embUZ_mul_embVZ, Finset.mul_sum]
      have hreflect :
          (∑ k ∈ Finset.range (n + 1),
            2 * (MvPowerSeries.coeff (Finsupp.single 0 m0 + Finsupp.single 1 k)
                (MvPowerSeries.pderiv (R := ℝ) 0 symSeriesF) *
              MvPowerSeries.coeff (Finsupp.single 0 m' + Finsupp.single 1 (n - k))
                (MvPowerSeries.pderiv (R := ℝ) 1 symSeriesF))) =
          ∑ j ∈ Finset.range (n + 1),
            2 * ((m0 : ℝ) + 1) * ((j : ℝ) + 1) * symCoeff (m0 + 1) (n - j) *
              symCoeff m' (j + 1) := by
        rw [← Finset.sum_range_reflect (fun j ↦
          2 * ((m0 : ℝ) + 1) * ((j : ℝ) + 1) * symCoeff (m0 + 1) (n - j) *
            symCoeff m' (j + 1)) (n + 1)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range, Nat.lt_succ_iff] at hk
        rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]
        have ha1 : Finsupp.single (0 : Fin 2) m0 + Finsupp.single 1 k + Finsupp.single 0 1 =
            Finsupp.single 0 (m0 + 1) + Finsupp.single 1 k := by
          ext i
          fin_cases i <;> simp
        have ha2 : Finsupp.single (0 : Fin 2) m' + Finsupp.single 1 (n - k) + Finsupp.single 1 1 =
            Finsupp.single 0 m' + Finsupp.single 1 (n - k + 1) := by
          ext i
          fin_cases i <;> simp
        have hv1 : ((Finsupp.single (0 : Fin 2) m0 + Finsupp.single 1 k : Fin 2 →₀ ℕ) 0) =
            m0 := by
          simp
        have hv2 : ((Finsupp.single (0 : Fin 2) m' + Finsupp.single 1 (n - k) : Fin 2 →₀ ℕ) 1) =
            n - k := by
          simp
        have hn1 : n + 1 - 1 - k = n - k := by omega
        rw [ha1, ha2, hv1, hv2, ← symCoeff_def, ← symCoeff_def, hn1, Nat.sub_sub_self hk]
        ring
      rw [hreflect, Finset.sum_range_succ' _ (n + 1)]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.add_sub_add_right]
      push_cast
      ring
  have h3 : MvPowerSeries.coeff d
        (2 * MvPowerSeries.X 1 * MvPowerSeries.pderiv (R := ℝ) 2 F3 * MvPowerSeries.pderiv 1 G3) =
      ∑ k ∈ Finset.range (n + 2),
        2 * (m' : ℝ) * (k : ℝ) * symCoeff m k * symCoeff m' (n + 1 - k) := by
    have hrew : (2 : MvPowerSeries (Fin 3) ℝ) * MvPowerSeries.X 1 *
        MvPowerSeries.pderiv (R := ℝ) 2 F3 * MvPowerSeries.pderiv 1 G3 =
        MvPowerSeries.C (2 : ℝ) * (MvPowerSeries.X 1 *
          (MvPowerSeries.pderiv 2 F3 * MvPowerSeries.pderiv 1 G3)) := by
      rw [map_ofNat]
      ring
    rw [hrew, MvPowerSeries.coeff_C_mul, coeff_X_mul_fin3]
    cases m' with
    | zero =>
      have hd1 : ¬ (1 ≤ d 1) := by simp [d]
      simp [hd1]
    | succ m1 =>
      have hd1 : 1 ≤ d 1 := by simp [d]
      have hdsub : d - Finsupp.single 1 1 =
          Finsupp.single 0 m + Finsupp.single 1 m1 + Finsupp.single 2 n := by
        ext i
        fin_cases i <;> simp [d]
      rw [ite_eq_left hd1, hdsub]
      change 2 * MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 m1 + Finsupp.single 2 n)
          (MvPowerSeries.pderiv (R := ℝ) (embUZ 1) F3 *
            MvPowerSeries.pderiv (R := ℝ) (embVZ 0) G3) = _
      rw [pderiv_rename_UZ, pderiv_rename_VZ, coeff_rename_embUZ_mul_embVZ,
        Finset.sum_range_succ' _ (n + 1)]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]
      have ha1 : Finsupp.single (0 : Fin 2) m + Finsupp.single 1 k + Finsupp.single 1 1 =
          Finsupp.single 0 m + Finsupp.single 1 (k + 1) := by
        ext i
        fin_cases i <;> simp
      have ha2 : Finsupp.single (0 : Fin 2) m1 + Finsupp.single 1 (n - k) + Finsupp.single 0 1 =
          Finsupp.single 0 (m1 + 1) + Finsupp.single 1 (n - k) := by
        ext i
        fin_cases i <;> simp
      have hv1 : ((Finsupp.single (0 : Fin 2) m + Finsupp.single 1 k : Fin 2 →₀ ℕ) 1) = k := by
        simp
      have hv2 : ((Finsupp.single (0 : Fin 2) m1 + Finsupp.single 1 (n - k) : Fin 2 →₀ ℕ) 0) =
          m1 := by
        simp
      rw [ha1, ha2, hv1, hv2, ← symCoeff_def, ← symCoeff_def, Nat.add_sub_add_right]
      push_cast
      ring
  have h4 : MvPowerSeries.coeff d
        (4 * MvPowerSeries.X 2 * MvPowerSeries.pderiv (R := ℝ) 0 F3 * MvPowerSeries.pderiv 1 G3) =
      4 * ((m : ℝ) + 1) * ((m' : ℝ) + 1) *
        ∑ k ∈ Finset.range n, symCoeff (m + 1) k * symCoeff (m' + 1) (n - 1 - k) := by
    have hrew : (4 : MvPowerSeries (Fin 3) ℝ) * MvPowerSeries.X 2 *
        MvPowerSeries.pderiv (R := ℝ) 0 F3 * MvPowerSeries.pderiv 1 G3 =
        MvPowerSeries.C (4 : ℝ) * (MvPowerSeries.X 2 *
          (MvPowerSeries.pderiv 0 F3 * MvPowerSeries.pderiv 1 G3)) := by
      rw [map_ofNat]
      ring
    rw [hrew, MvPowerSeries.coeff_C_mul, coeff_X_mul_fin3]
    cases n with
    | zero =>
      have hd2 : ¬ (1 ≤ d 2) := by simp [d]
      simp [hd2]
    | succ n0 =>
      have hd2 : 1 ≤ d 2 := by simp [d]
      have hdsub : d - Finsupp.single 2 1 =
          Finsupp.single 0 m + Finsupp.single 1 m' + Finsupp.single 2 n0 := by
        ext i
        fin_cases i <;> simp [d]
      rw [ite_eq_left hd2, hdsub]
      change 4 * MvPowerSeries.coeff
          (Finsupp.single 0 m + Finsupp.single 1 m' + Finsupp.single 2 n0)
          (MvPowerSeries.pderiv (R := ℝ) (embUZ 0) F3 *
            MvPowerSeries.pderiv (R := ℝ) (embVZ 0) G3) = _
      rw [pderiv_rename_UZ, pderiv_rename_VZ, coeff_rename_embUZ_mul_embVZ, Nat.add_sub_cancel,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]
      have ha1 : Finsupp.single (0 : Fin 2) m + Finsupp.single 1 k + Finsupp.single 0 1 =
          Finsupp.single 0 (m + 1) + Finsupp.single 1 k := by
        ext i
        fin_cases i <;> simp
      have ha2 : Finsupp.single (0 : Fin 2) m' + Finsupp.single 1 (n0 - k) +
          Finsupp.single 0 1 = Finsupp.single 0 (m' + 1) + Finsupp.single 1 (n0 - k) := by
        ext i
        fin_cases i <;> simp
      have hv1 : ((Finsupp.single (0 : Fin 2) m + Finsupp.single 1 k : Fin 2 →₀ ℕ) 0) = m := by
        simp
      have hv2 : ((Finsupp.single (0 : Fin 2) m' + Finsupp.single 1 (n0 - k) : Fin 2 →₀ ℕ) 0) =
          m' := by
        simp
      rw [ha1, ha2, hv1, hv2, ← symCoeff_def, ← symCoeff_def]
      ring
  have hpde := congrArg (MvPowerSeries.coeff d) pde_three_var
  rw [map_sub, map_sub, map_sub, map_zero, h1, h2, h3, h4,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib] at hpde
  exact hpde

/-- Low-order coefficient `symCoeff 0 1 = 0`. -/
@[simp, grind =]
theorem symCoeff_zero_one : symCoeff 0 1 = 0 := by
  have h := recurrenceB4_symCoeff 0 0 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_mul,
    one_mul, mul_zero, sub_zero, Nat.sub_zero, Nat.sub_self, symCoeff_zero_zero, mul_one] at h
  linarith

/-- Low-order coefficient `symCoeff 0 2 = 1 / 4`. -/
@[simp, grind =]
theorem symCoeff_zero_two : symCoeff 0 2 = 1 / 4 := by
  have h := recurrenceB4_symCoeff 0 0 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_mul,
    Nat.cast_one, mul_zero, sub_zero, Nat.reduceAdd, Nat.sub_zero,
    Nat.reduceSub, Nat.sub_self, symCoeff_zero_zero, symCoeff_zero_one, symCoeff_one_zero,
    mul_one] at h
  linarith

/-- Low-order coefficient `symCoeff 2 0 = -1 / 8`. -/
@[simp, grind =]
theorem symCoeff_two_zero : symCoeff 2 0 = -1 / 8 := by
  have h := recurrenceB3_symCoeff 1 0 (Or.inl one_ne_zero)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_mul,
    Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self, symCoeff_zero_zero, symCoeff_one_zero,
    mul_one] at h
  norm_num at h
  linarith

/-- Low-order coefficient `symCoeff 1 2 = 1 / 8`. -/
@[simp, grind =]
theorem symCoeff_one_two : symCoeff 1 2 = 1 / 8 := by
  have h := recurrenceB3_symCoeff 0 2 (Or.inr (by decide))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_mul,
    Nat.cast_one, one_mul, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, symCoeff_zero_zero,
    symCoeff_zero_one, symCoeff_zero_two, symCoeff_one_zero, mul_zero, add_zero, mul_one] at h
  linarith

end Verification

/-! ### 4. Uniqueness of the Perturbative Solution -/

section Uniqueness

/-- At `(m, n) = (0, 0)`, the sum in `RecurrenceB3 symCoeff` evaluates to `-1 / 2 ≠ 0`, showing
why `(m ≠ 0 ∨ n ≠ 0)` is required in `RecurrenceB3`. -/
theorem not_recurrenceB3_at_zero_zero :
    ∑ l ∈ Finset.range 2, ∑ k ∈ Finset.range 1,
      (l : ℝ) * symCoeff l k * symCoeff (1 - l) (0 - k) ≠ 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_mul,
    Nat.cast_one, one_mul, Nat.sub_self, Nat.sub_zero, symCoeff_zero_zero, symCoeff_one_zero,
    mul_one]
  norm_num

/-- Without the `(0, 0)` bracket normalization `f 1 0 = -1 / 2`, the conditions `f 0 0 = 1`,
`RecurrenceB3 f`, and `RecurrenceB4 f` do not uniquely determine `f`: the trivial solution
`f m n = if m = 0 ∧ n = 0 then 1 else 0` satisfies all three hypotheses yet differs from
`symCoeff` at `(1, 0)`. -/
theorem counterexample_recurrenceB3_B4_nonunique :
    ∃ f : ℕ → ℕ → ℝ,
      f 0 0 = 1 ∧ RecurrenceB3 f ∧ RecurrenceB4 f ∧ f 1 0 ≠ symCoeff 1 0 := by
  refine ⟨fun m n ↦ if m = 0 ∧ n = 0 then 1 else 0, rfl, ?_, ?_, ?_⟩
  · intro m n _
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    cases l with
    | zero => simp
    | succ l0 => simp
  · intro m m' n
    have h1 : ∑ k ∈ Finset.range (n + 2),
        ((n + 1 : ℝ) * (if m = 0 ∧ k = 0 then 1 else 0) *
            (if m' = 0 ∧ n + 1 - k = 0 then 1 else 0)
          - 2 * (m : ℝ) * (k : ℝ) * (if m = 0 ∧ n + 1 - k = 0 then 1 else 0) *
            (if m' = 0 ∧ k = 0 then 1 else 0)
          - 2 * (m' : ℝ) * (k : ℝ) * (if m = 0 ∧ k = 0 then 1 else 0) *
            (if m' = 0 ∧ n + 1 - k = 0 then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs <;> simp_all
    have h2 : ∑ k ∈ Finset.range n,
        (if m + 1 = 0 ∧ k = 0 then (1 : ℝ) else 0) *
          (if m' + 1 = 0 ∧ n - 1 - k = 0 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp
    rw [h1, h2, mul_zero, sub_zero]
  · simp [symCoeff_one_zero]
    norm_num

/-- Uniqueness of the perturbative solution: any coefficient array `f : ℕ → ℕ → ℝ` with
`f 0 0 = 1` and `f 1 0 = -1 / 2` satisfying both `RecurrenceB3 f` and `RecurrenceB4 f` agrees
with `symCoeff` for all `m, n : ℕ`. -/
theorem eq_symCoeff_of_recurrenceB3_recurrenceB4 {f : ℕ → ℕ → ℝ}
    (hf00 : f 0 0 = 1) (hf10 : f 1 0 = -1 / 2)
    (hB3 : RecurrenceB3 f) (hB4 : RecurrenceB4 f) :
    ∀ m n : ℕ, f m n = symCoeff m n := by
  suffices h : ∀ n m : ℕ, f m n = symCoeff m n from fun m n ↦ h n m
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih_n =>
    cases n with
    | zero =>
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih_m =>
        rcases m with _ | _ | k
        · exact hf00.trans symCoeff_zero_zero.symm
        · exact hf10.trans symCoeff_one_zero.symm
        · have hf_rec := hB3 (k + 1) 0 (Or.inl (Nat.succ_ne_zero k))
          have hs_rec := recurrenceB3_symCoeff (k + 1) 0 (Or.inl (Nat.succ_ne_zero k))
          simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero,
            Finset.sum_range_succ _ (k + 2)] at hf_rec hs_rec
          have hsum_eq :
              (∑ l ∈ Finset.range (k + 2), (l : ℝ) * f l 0 * f (k + 2 - l) 0) =
                ∑ l ∈ Finset.range (k + 2),
                  (l : ℝ) * symCoeff l 0 * symCoeff (k + 2 - l) 0 := by
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            rw [Finset.mem_range] at hl
            cases l with
            | zero => simp
            | succ l0 =>
              have hlt1 : l0 + 1 < k + 2 := hl
              have hlt2 : k + 2 - (l0 + 1) < k + 2 := by omega
              rw [ih_m (l0 + 1) hlt1, ih_m (k + 2 - (l0 + 1)) hlt2]
          rw [hsum_eq, Nat.sub_self, hf00, mul_one] at hf_rec
          simp only [Nat.sub_self, symCoeff_zero_zero, mul_one] at hs_rec
          have hmul : ((k + 2 : ℕ) : ℝ) * f (k + 2) 0 =
              ((k + 2 : ℕ) : ℝ) * symCoeff (k + 2) 0 := by
            linarith
          exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))) hmul
    | succ n' =>
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih_m =>
        cases m with
        | zero =>
          have hf_rec := hB4 0 0 n'
          have hs_rec := recurrenceB4_symCoeff 0 0 n'
          simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, zero_add, mul_one]
            at hf_rec hs_rec
          rw [Finset.sum_range_succ _ (n' + 1), Finset.sum_range_succ' _ n'] at hf_rec hs_rec
          simp only [Nat.add_sub_add_right, Nat.sub_zero, Nat.sub_self] at hf_rec hs_rec
          have hsum1_eq :
              (∑ k ∈ Finset.range n', (n' + 1 : ℝ) * f 0 (k + 1) * f 0 (n' - k)) =
                ∑ k ∈ Finset.range n',
                  (n' + 1 : ℝ) * symCoeff 0 (k + 1) * symCoeff 0 (n' - k) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            rw [ih_n (k + 1) (by omega) 0, ih_n (n' - k) (by omega) 0]
          have hsum2_eq :
              (∑ k ∈ Finset.range n', f 1 k * f 1 (n' - 1 - k)) =
                ∑ k ∈ Finset.range n', symCoeff 1 k * symCoeff 1 (n' - 1 - k) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            rw [ih_n k (by omega) 1, ih_n (n' - 1 - k) (by omega) 1]
          rw [hsum1_eq, hsum2_eq, hf00, mul_one, mul_one] at hf_rec
          simp only [symCoeff_zero_zero, mul_one] at hs_rec
          have hmul : (2 * ((n' : ℝ) + 1)) * f 0 (n' + 1) =
              (2 * ((n' : ℝ) + 1)) * symCoeff 0 (n' + 1) := by
            linarith
          have hne : (2 * ((n' : ℝ) + 1)) ≠ 0 := by positivity
          exact mul_left_cancel₀ hne hmul
        | succ m' =>
          have hf_rec := hB3 m' (n' + 1) (Or.inr (Nat.succ_ne_zero n'))
          have hs_rec := recurrenceB3_symCoeff m' (n' + 1) (Or.inr (Nat.succ_ne_zero n'))
          rw [Finset.sum_range_succ _ (m' + 1)] at hf_rec hs_rec
          rw [Finset.sum_range_succ _ (n' + 1)] at hf_rec hs_rec
          simp only [Nat.sub_self] at hf_rec hs_rec
          have hsum1_eq :
              (∑ l ∈ Finset.range (m' + 1), ∑ k ∈ Finset.range (n' + 2),
                (l : ℝ) * f l k * f (m' + 1 - l) (n' + 1 - k)) =
                ∑ l ∈ Finset.range (m' + 1), ∑ k ∈ Finset.range (n' + 2),
                  (l : ℝ) * symCoeff l k * symCoeff (m' + 1 - l) (n' + 1 - k) := by
            refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_range] at hl hk
            cases l with
            | zero => simp
            | succ l0 =>
              have hfl : f (l0 + 1) k = symCoeff (l0 + 1) k := by
                rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hklt
                · exact ih_m (l0 + 1) hl
                · exact ih_n k hklt (l0 + 1)
              have hfr : f (m' + 1 - (l0 + 1)) (n' + 1 - k) =
                  symCoeff (m' + 1 - (l0 + 1)) (n' + 1 - k) := by
                cases k with
                | zero =>
                  rw [Nat.sub_zero]
                  exact ih_m (m' + 1 - (l0 + 1)) (by omega)
                | succ k0 =>
                  exact ih_n (n' + 1 - (k0 + 1)) (by omega) (m' + 1 - (l0 + 1))
              rw [hfl, hfr]
          have hsum2_eq :
              (∑ k ∈ Finset.range (n' + 1),
                ((m' + 1 : ℕ) : ℝ) * f (m' + 1) k * f 0 (n' + 1 - k)) =
                ∑ k ∈ Finset.range (n' + 1),
                  ((m' + 1 : ℕ) : ℝ) * symCoeff (m' + 1) k * symCoeff 0 (n' + 1 - k) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            have hf1 : f (m' + 1) k = symCoeff (m' + 1) k := ih_n k hk (m' + 1)
            have hf2 : f 0 (n' + 1 - k) = symCoeff 0 (n' + 1 - k) := by
              cases k with
              | zero =>
                rw [Nat.sub_zero]
                exact ih_m 0 (Nat.succ_pos m')
              | succ k0 =>
                exact ih_n (n' + 1 - (k0 + 1)) (by omega) 0
            rw [hf1, hf2]
          rw [hsum1_eq, hsum2_eq, hf00, mul_one] at hf_rec
          simp only [symCoeff_zero_zero, mul_one] at hs_rec
          have hmul : ((m' + 1 : ℕ) : ℝ) * f (m' + 1) (n' + 1) =
              ((m' + 1 : ℕ) : ℝ) * symCoeff (m' + 1) (n' + 1) := by
            linarith
          exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')) hmul

end Uniqueness

/-! ### 5. Counterexample to Literal Exponents in the Perturbative Position Expansion -/

section ExponentCounterexample

/-- Minkowski diagonal sign `η_{μμ}` on `Fin 3` (`-1` for `μ = 0`, `1` for `μ = 1, 2`). -/
def minkowskiSign3 (μ : Fin 3) : ℝ := if μ.val = 0 then -1 else 1

/-- Definitional unfolding of `minkowskiSign3`. -/
theorem minkowskiSign3_def (μ : Fin 3) :
    minkowskiSign3 μ = if μ.val = 0 then -1 else 1 := rfl

/-- Canonical position coordinate `x_μ` in the polynomial phase space `MvPolynomial (Fin 6) ℝ`. -/
noncomputable def posVar (μ : Fin 3) : MvPolynomial (Fin 6) ℝ :=
  MvPolynomial.X (μ.castAdd 3)

/-- Definitional unfolding of `posVar`. -/
theorem posVar_def (μ : Fin 3) : posVar μ = MvPolynomial.X (μ.castAdd 3) := rfl

/-- Canonical momentum coordinate `p_μ` in the polynomial phase space `MvPolynomial (Fin 6) ℝ`. -/
noncomputable def momVar (μ : Fin 3) : MvPolynomial (Fin 6) ℝ :=
  MvPolynomial.X (μ.natAdd 3)

/-- Definitional unfolding of `momVar`. -/
theorem momVar_def (μ : Fin 3) : momVar μ = MvPolynomial.X (μ.natAdd 3) := rfl

/-- Minkowski squared momentum `p^2 = ∑ μ, η_{μμ} p_μ^2` in `MvPolynomial (Fin 6) ℝ`. -/
noncomputable def pSqPoly : MvPolynomial (Fin 6) ℝ :=
  ∑ μ : Fin 3, MvPolynomial.C (minkowskiSign3 μ) * momVar μ ^ 2

/-- Definitional unfolding of `pSqPoly`. -/
theorem pSqPoly_def :
    pSqPoly = ∑ μ : Fin 3, MvPolynomial.C (minkowskiSign3 μ) * momVar μ ^ 2 := rfl

/-- Minkowski phase-space contraction `x · p = ∑ μ, η_{μμ} x_μ p_μ` in
`MvPolynomial (Fin 6) ℝ`. -/
noncomputable def xpPoly : MvPolynomial (Fin 6) ℝ :=
  ∑ μ : Fin 3, MvPolynomial.C (minkowskiSign3 μ) * posVar μ * momVar μ

/-- Definitional unfolding of `xpPoly`. -/
theorem xpPoly_def :
    xpPoly = ∑ μ : Fin 3, MvPolynomial.C (minkowskiSign3 μ) * posVar μ * momVar μ := rfl

/-- Canonical Lorentz generator `M_{μν} = x_μ p_ν - x_ν p_μ` in `MvPolynomial (Fin 6) ℝ`. -/
noncomputable def lorentzGenPoly (μ ν : Fin 3) : MvPolynomial (Fin 6) ℝ :=
  posVar μ * momVar ν - posVar ν * momVar μ

/-- Definitional unfolding of `lorentzGenPoly`. -/
theorem lorentzGenPoly_def (μ ν : Fin 3) :
    lorentzGenPoly μ ν = posVar μ * momVar ν - posVar ν * momVar μ := rfl

/-- Canonical Poisson bracket `{F, G} = ∑ μ, η_{μμ} (∂_{x_μ} F ∂_{p_μ} G - ∂_{p_μ} F ∂_{x_μ} G)`
on `MvPolynomial (Fin 6) ℝ`. -/
noncomputable def canonicalBracket (F G : MvPolynomial (Fin 6) ℝ) : MvPolynomial (Fin 6) ℝ :=
  ∑ μ : Fin 3, MvPolynomial.C (minkowskiSign3 μ) *
    (MvPolynomial.pderiv (μ.castAdd 3) F * MvPolynomial.pderiv (μ.natAdd 3) G -
      MvPolynomial.pderiv (μ.natAdd 3) F * MvPolynomial.pderiv (μ.castAdd 3) G)

/-- Definitional unfolding of `canonicalBracket`. -/
theorem canonicalBracket_def (F G : MvPolynomial (Fin 6) ℝ) :
    canonicalBracket F G =
      ∑ μ : Fin 3, MvPolynomial.C (minkowskiSign3 μ) *
        (MvPolynomial.pderiv (μ.castAdd 3) F * MvPolynomial.pderiv (μ.natAdd 3) G -
          MvPolynomial.pderiv (μ.natAdd 3) F * MvPolynomial.pderiv (μ.castAdd 3) G) :=
  rfl

/-- Extension of `canonicalBracket` to formal power series in a deformation parameter `t`. -/
noncomputable def seriesBracket (F G : PowerSeries (MvPolynomial (Fin 6) ℝ)) :
    PowerSeries (MvPolynomial (Fin 6) ℝ) :=
  PowerSeries.mk fun d ↦
    ∑ pq ∈ Finset.antidiagonal d,
      canonicalBracket (PowerSeries.coeff pq.1 F) (PowerSeries.coeff pq.2 G)

/-- Definitional unfolding of `seriesBracket`. -/
theorem seriesBracket_def (F G : PowerSeries (MvPolynomial (Fin 6) ℝ)) :
    seriesBracket F G =
      PowerSeries.mk fun d ↦
        ∑ pq ∈ Finset.antidiagonal d,
          canonicalBracket (PowerSeries.coeff pq.1 F) (PowerSeries.coeff pq.2 G) :=
  rfl

/-- Formal perturbative series in total `(α, β)` degree for the literal exponent expression
`x_μ * ∑_{m,n} α^{2m+n} β^n f_{m,n} (p^2)^m (α β x·p)^n`. -/
noncomputable def xHatCompiledSeries (f : ℕ → ℕ → ℝ) (α β : ℝ) (μ : Fin 3) :
    PowerSeries (MvPolynomial (Fin 6) ℝ) :=
  PowerSeries.mk fun d ↦
    ∑ m ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1),
      if 2 * m + 4 * n = d then
        MvPolynomial.C (f m n * α ^ (2 * m + 2 * n) * β ^ (2 * n)) *
          (posVar μ * pSqPoly ^ m * xpPoly ^ n)
      else 0

/-- Definitional unfolding of `xHatCompiledSeries`. -/
theorem xHatCompiledSeries_def (f : ℕ → ℕ → ℝ) (α β : ℝ) (μ : Fin 3) :
    xHatCompiledSeries f α β μ =
      PowerSeries.mk fun d ↦
        ∑ m ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1),
          if 2 * m + 4 * n = d then
            MvPolynomial.C (f m n * α ^ (2 * m + 2 * n) * β ^ (2 * n)) *
              (posVar μ * pSqPoly ^ m * xpPoly ^ n)
          else 0 :=
  rfl

/-- Formal perturbative series in total `(α, β)` degree obtained by substituting
`(β^2 p^2 t^2, α β (x · p) t^2)` into `symSeriesF` and multiplying by `x_μ`. -/
noncomputable def xHatCorrectedSeries (α β : ℝ) (μ : Fin 3) :
    PowerSeries (MvPolynomial (Fin 6) ℝ) :=
  PowerSeries.C (posVar μ) *
    (MvPowerSeries.subst
      (![PowerSeries.C (MvPolynomial.C (β ^ 2) * pSqPoly) * PowerSeries.X ^ 2,
         PowerSeries.C (MvPolynomial.C (α * β) * xpPoly) * PowerSeries.X ^ 2] :
        Fin 2 → PowerSeries (MvPolynomial (Fin 6) ℝ))
      symSeriesF : PowerSeries (MvPolynomial (Fin 6) ℝ))

/-- Definitional unfolding of `xHatCorrectedSeries`. -/
theorem xHatCorrectedSeries_def (α β : ℝ) (μ : Fin 3) :
    xHatCorrectedSeries α β μ =
      PowerSeries.C (posVar μ) *
        (MvPowerSeries.subst
          (![PowerSeries.C (MvPolynomial.C (β ^ 2) * pSqPoly) * PowerSeries.X ^ 2,
             PowerSeries.C (MvPolynomial.C (α * β) * xpPoly) * PowerSeries.X ^ 2] :
            Fin 2 → PowerSeries (MvPolynomial (Fin 6) ℝ))
          symSeriesF : PowerSeries (MvPolynomial (Fin 6) ℝ)) :=
  rfl

private theorem castAdd_ne_natAdd (a b : Fin 3) : a.castAdd 3 ≠ b.natAdd 3 := by
  intro h
  have hv := Fin.ext_iff.mp h
  simp at hv
  omega

private theorem canonicalBracket_posVar_one_posVar_two_mul_pSq :
    canonicalBracket (posVar 1) (posVar 2 * pSqPoly) +
      canonicalBracket (posVar 1 * pSqPoly) (posVar 2) =
        MvPolynomial.C (-2 : ℝ) * lorentzGenPoly 1 2 := by
  rw [canonicalBracket_def, canonicalBracket_def]
  simp only [Fin.sum_univ_three, minkowskiSign3, Fin.isValue]
  have hp1_x : ∀ μ : Fin 3, MvPolynomial.pderiv (μ.castAdd 3) pSqPoly = 0 := by
    intro μ
    rw [pSqPoly, map_sum]
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, add_zero,
      Derivation.leibniz_pow, smul_eq_mul, momVar,
      MvPolynomial.pderiv_X_of_ne (castAdd_ne_natAdd μ ν).symm]
    simp
  have hp1_p : ∀ μ : Fin 3, MvPolynomial.pderiv (μ.natAdd 3) pSqPoly =
      MvPolynomial.C (2 * minkowskiSign3 μ) * momVar μ := by
    intro μ
    rw [pSqPoly, map_sum, Finset.sum_eq_single μ]
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, add_zero,
        Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, pow_one, momVar,
        MvPolynomial.pderiv_X_self, mul_one, ← momVar, map_mul, map_ofNat]
      ring
    · intro ν _ hν
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, add_zero,
        Derivation.leibniz_pow, smul_eq_mul, momVar, MvPolynomial.pderiv_X_of_ne]
      · simp
      · intro h
        exact hν (Fin.ext (by have hv := Fin.ext_iff.mp h; simp at hv; omega))
    · simp
  simp only [Derivation.leibniz, smul_eq_mul, hp1_x, hp1_p, posVar, momVar, lorentzGenPoly,
    MvPolynomial.pderiv_X_of_ne (castAdd_ne_natAdd _ _),
    MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (by decide : Fin.castAdd 3 (1 : Fin 3) ≠ Fin.castAdd 3 0),
    MvPolynomial.pderiv_X_of_ne (by decide : Fin.castAdd 3 (1 : Fin 3) ≠ Fin.castAdd 3 2),
    MvPolynomial.pderiv_X_of_ne (by decide : Fin.castAdd 3 (2 : Fin 3) ≠ Fin.castAdd 3 0),
    MvPolynomial.pderiv_X_of_ne (by decide : Fin.castAdd 3 (2 : Fin 3) ≠ Fin.castAdd 3 1),
    minkowskiSign3, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte,
    mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub,
    map_neg, map_ofNat, map_one]
  ring

private theorem canonicalBracket_smul_left (c : ℝ) (F G : MvPolynomial (Fin 6) ℝ) :
    canonicalBracket (MvPolynomial.C c * F) G = MvPolynomial.C c * canonicalBracket F G := by
  rw [canonicalBracket_def, canonicalBracket_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, add_zero]
  ring

private theorem canonicalBracket_smul_right (c : ℝ) (F G : MvPolynomial (Fin 6) ℝ) :
    canonicalBracket F (MvPolynomial.C c * G) = MvPolynomial.C c * canonicalBracket F G := by
  rw [canonicalBracket_def, canonicalBracket_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, add_zero]
  ring

private theorem coeff_zero_xHatCompiledSeries {f : ℕ → ℕ → ℝ} (hf00 : f 0 0 = 1)
    (α β : ℝ) (μ : Fin 3) :
    PowerSeries.coeff 0 (xHatCompiledSeries f α β μ) = posVar μ := by
  rw [xHatCompiledSeries, PowerSeries.coeff_mk]
  simp [hf00]

private theorem coeff_one_xHatCompiledSeries (f : ℕ → ℕ → ℝ) (α β : ℝ) (μ : Fin 3) :
    PowerSeries.coeff 1 (xHatCompiledSeries f α β μ) = 0 := by
  rw [xHatCompiledSeries, PowerSeries.coeff_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num

private theorem coeff_two_xHatCompiledSeries {f : ℕ → ℕ → ℝ} (hf10 : f 1 0 = -1 / 2)
    (α β : ℝ) (μ : Fin 3) :
    PowerSeries.coeff 2 (xHatCompiledSeries f α β μ) =
      MvPolynomial.C ((-1 / 2 : ℝ) * α ^ 2) * (posVar μ * pSqPoly) := by
  rw [xHatCompiledSeries, PowerSeries.coeff_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [hf10]

private theorem coeff_two_seriesBracket_xHatCompiledSeries {f : ℕ → ℕ → ℝ}
    (hf00 : f 0 0 = 1) (hf10 : f 1 0 = -1 / 2) (α β : ℝ) :
    PowerSeries.coeff 2
        (seriesBracket (xHatCompiledSeries f α β 1) (xHatCompiledSeries f α β 2)) =
      MvPolynomial.C (α ^ 2) * lorentzGenPoly 1 2 := by
  rw [seriesBracket, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b : ℕ ↦
        canonicalBracket (PowerSeries.coeff a (xHatCompiledSeries f α β 1))
          (PowerSeries.coeff b (xHatCompiledSeries f α β 2)))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.reduceSub, Nat.sub_self, coeff_zero_xHatCompiledSeries hf00,
    coeff_one_xHatCompiledSeries, coeff_two_xHatCompiledSeries hf10]
  have h00 : canonicalBracket 0 0 = 0 := by
    rw [canonicalBracket_def]
    simp
  rw [h00, add_zero, canonicalBracket_smul_right, canonicalBracket_smul_left, ← mul_add,
    canonicalBracket_posVar_one_posVar_two_mul_pSq, ← mul_assoc, ← MvPolynomial.C_mul]
  have hnum : (-1 / 2 : ℝ) * α ^ 2 * -2 = α ^ 2 := by ring
  rw [hnum]

/-- Exact coefficient expansion of `xHatCorrectedSeries α β μ` at every order `d : ℕ`, matching
`symSeriesF` evaluated at `(β^2 * p^2, α * β * (x · p))`. -/
theorem coeff_xHatCorrectedSeries (α β : ℝ) (μ : Fin 3) (d : ℕ) :
    PowerSeries.coeff d (xHatCorrectedSeries α β μ) =
      ∑ m ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1),
        if 2 * m + 2 * n = d then
          MvPolynomial.C (symCoeff m n * α ^ n * β ^ (2 * m + n)) *
            (posVar μ * pSqPoly ^ m * xpPoly ^ n)
        else 0 := by
  classical
  set a : Fin 2 → PowerSeries (MvPolynomial (Fin 6) ℝ) :=
    ![PowerSeries.C (MvPolynomial.C (β ^ 2) * pSqPoly) * PowerSeries.X ^ 2,
      PowerSeries.C (MvPolynomial.C (α * β) * xpPoly) * PowerSeries.X ^ 2]
  have ha : MvPowerSeries.HasSubst a := by
    have hX : MvPowerSeries.constantCoeff
        (PowerSeries.X : PowerSeries (MvPolynomial (Fin 6) ℝ)) = 0 :=
      PowerSeries.constantCoeff_X
    apply MvPowerSeries.hasSubst_of_constantCoeff_zero
    intro i
    fin_cases i <;> simp [a, map_mul, map_pow, hX]
  rw [xHatCorrectedSeries, PowerSeries.coeff_C_mul]
  change posVar μ *
      MvPowerSeries.coeff (Finsupp.single () d) (MvPowerSeries.subst a symSeriesF) = _
  rw [MvPowerSeries.coeff_subst ha]
  have hprod : ∀ e : Fin 2 →₀ ℕ,
      (e.prod fun s k ↦ a s ^ k) =
        PowerSeries.C (MvPolynomial.C (α ^ e 1 * β ^ (2 * e 0 + e 1)) *
          (pSqPoly ^ e 0 * xpPoly ^ e 1)) * PowerSeries.X ^ (2 * e 0 + 2 * e 1) := by
    intro e
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    dsimp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_pow, mul_pow, ← PowerSeries.C.map_pow, ← PowerSeries.C.map_pow,
      ← pow_mul, ← pow_mul, mul_mul_mul_comm, ← PowerSeries.C.map_mul, ← pow_add]
    congr 1
    rw [mul_pow, mul_pow, ← MvPolynomial.C.map_pow, ← MvPolynomial.C.map_pow,
      ← pow_mul, mul_pow, mul_mul_mul_comm, ← MvPolynomial.C.map_mul,
      mul_left_comm (β ^ (2 * e 0)), ← pow_add]
  have hcoeff : ∀ (Q : MvPolynomial (Fin 6) ℝ) (k : ℕ),
      MvPowerSeries.coeff (Finsupp.single () d) (PowerSeries.C Q * PowerSeries.X ^ k) =
        if d = k then Q else 0 := by
    intro Q k
    change PowerSeries.coeff d (PowerSeries.C Q * PowerSeries.X ^ k) = _
    rw [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_C]
    split_ifs <;> first | rfl | exfalso; omega
  have hsmul : ∀ (r : ℝ) (Q : MvPolynomial (Fin 6) ℝ),
      r • Q = MvPolynomial.C r * Q := fun r Q ↦ by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  simp_rw [hprod, hcoeff, smul_ite, smul_zero, hsmul]
  set S : Finset (Fin 2 →₀ ℕ) :=
    (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).image
      (fun mn : ℕ × ℕ ↦ Finsupp.single (0 : Fin 2) mn.1 + Finsupp.single 1 mn.2)
  have hsupp : (Function.support fun e : Fin 2 →₀ ℕ ↦
      if d = 2 * e 0 + 2 * e 1 then
        MvPolynomial.C (MvPowerSeries.coeff e symSeriesF) *
          (MvPolynomial.C (α ^ e 1 * β ^ (2 * e 0 + e 1)) * (pSqPoly ^ e 0 * xpPoly ^ e 1))
      else 0) ⊆ S := by
    intro e he
    rw [Function.mem_support, ne_eq] at he
    split_ifs at he with hde
    · rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨(e 0, e 1), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
        exact ⟨by omega, by omega⟩
      · ext i
        fin_cases i <;> simp
    · exact (he rfl).elim
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image, Finset.mul_sum,
    ← Finset.sum_product']
  · refine Finset.sum_congr rfl fun mn _ ↦ ?_
    have h0 : ((Finsupp.single (0 : Fin 2) mn.1 + Finsupp.single 1 mn.2 : Fin 2 →₀ ℕ) 0) =
        mn.1 := by
      simp
    have h1 : ((Finsupp.single (0 : Fin 2) mn.1 + Finsupp.single 1 mn.2 : Fin 2 →₀ ℕ) 1) =
        mn.2 := by
      simp
    rw [h0, h1, ← symCoeff_def]
    by_cases hde : d = 2 * mn.1 + 2 * mn.2
    · rw [ite_eq_left hde, ite_eq_left hde.symm, ← mul_assoc (MvPolynomial.C (symCoeff mn.1 mn.2)),
        ← MvPolynomial.C.map_mul, mul_assoc (symCoeff mn.1 mn.2)]
      ring
    · rw [ite_eq_right hde, ite_eq_right (fun h ↦ hde h.symm), mul_zero]
  · intro mn₁ _ mn₂ _ h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
    exact Prod.ext h0 h1

private theorem coeff_zero_xHatCorrectedSeries (α β : ℝ) (μ : Fin 3) :
    PowerSeries.coeff 0 (xHatCorrectedSeries α β μ) = posVar μ := by
  rw [coeff_xHatCorrectedSeries]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num

private theorem coeff_one_xHatCorrectedSeries (α β : ℝ) (μ : Fin 3) :
    PowerSeries.coeff 1 (xHatCorrectedSeries α β μ) = 0 := by
  rw [coeff_xHatCorrectedSeries]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num

private theorem coeff_two_xHatCorrectedSeries (α β : ℝ) (μ : Fin 3) :
    PowerSeries.coeff 2 (xHatCorrectedSeries α β μ) =
      MvPolynomial.C ((-1 / 2 : ℝ) * β ^ 2) * (posVar μ * pSqPoly) := by
  rw [coeff_xHatCorrectedSeries]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [symCoeff_one_zero]

private theorem coeff_two_seriesBracket_xHatCorrectedSeries (α β : ℝ) :
    PowerSeries.coeff 2
        (seriesBracket (xHatCorrectedSeries α β 1) (xHatCorrectedSeries α β 2)) =
      MvPolynomial.C (β ^ 2) * lorentzGenPoly 1 2 := by
  rw [seriesBracket, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b : ℕ ↦
        canonicalBracket (PowerSeries.coeff a (xHatCorrectedSeries α β 1))
          (PowerSeries.coeff b (xHatCorrectedSeries α β 2)))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.reduceSub, Nat.sub_self, coeff_zero_xHatCorrectedSeries,
    coeff_one_xHatCorrectedSeries, coeff_two_xHatCorrectedSeries]
  have h00 : canonicalBracket 0 0 = 0 := by
    rw [canonicalBracket_def]
    simp
  rw [h00, add_zero, canonicalBracket_smul_right, canonicalBracket_smul_left, ← mul_add,
    canonicalBracket_posVar_one_posVar_two_mul_pSq, ← mul_assoc, ← MvPolynomial.C_mul]
  have hnum : (-1 / 2 : ℝ) * β ^ 2 * -2 = β ^ 2 := by ring
  rw [hnum]

/-- Phase-space evaluation map `MvPolynomial (Fin 6) ℝ →+* ℝ` at
`(x, p) : (Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
noncomputable def evalPhaseSpace (x p : Fin 3 → ℝ) : MvPolynomial (Fin 6) ℝ →+* ℝ :=
  MvPolynomial.eval (Fin.append x p)

/-- Definitional unfolding of `evalPhaseSpace`. -/
theorem evalPhaseSpace_def (x p : Fin 3 → ℝ) :
    evalPhaseSpace x p = MvPolynomial.eval (Fin.append x p) := rfl

/-- Counterexample to the literal exponents `α ^ (2 * m + n) * β ^ n` in the compiled position
expansion: for `α = 1, β = 2` and `f = symCoeff`, the order-2 coefficient of `p^2` in
`xHatCompiledSeries symCoeff 1 2 μ` has prefactor `-1 / 2 = α ^ 2 * (-1 / 2)` (whereas
`xHatCorrectedSeries 1 2 μ` has `-2 = β ^ 2 * (-1 / 2)`), and evaluating the order-2 canonical
Poisson bracket `{xHat_1, xHat_2}` at `x = (0, 1, 0), p = (0, 0, 1)` yields
`α ^ 2 * M_{12} = 1 ≠ 4 = β ^ 2 * M_{12}`, while `xHatCorrectedSeries 1 2` matches `symSeriesF`
and gives `β ^ 2 * M_{12} = 4`. -/
theorem counterexample_compiled_B1_exponents :
    let α : ℝ := 1
    let β : ℝ := 2
    let x : Fin 3 → ℝ := ![0, 1, 0]
    let p : Fin 3 → ℝ := ![0, 0, 1]
    (∀ μ : Fin 3,
      PowerSeries.coeff 2 (xHatCompiledSeries symCoeff α β μ) =
        MvPolynomial.C (-1 / 2 : ℝ) * (posVar μ * pSqPoly)) ∧
    (∀ μ : Fin 3,
      PowerSeries.coeff 2 (xHatCorrectedSeries α β μ) =
        MvPolynomial.C (-2 : ℝ) * (posVar μ * pSqPoly)) ∧
    evalPhaseSpace x p
        (PowerSeries.coeff 2
          (seriesBracket (xHatCompiledSeries symCoeff α β 1)
            (xHatCompiledSeries symCoeff α β 2))) =
      α ^ 2 * evalPhaseSpace x p (lorentzGenPoly 1 2) ∧
    evalPhaseSpace x p
        (PowerSeries.coeff 2
          (seriesBracket (xHatCorrectedSeries α β 1) (xHatCorrectedSeries α β 2))) =
      β ^ 2 * evalPhaseSpace x p (lorentzGenPoly 1 2) ∧
    evalPhaseSpace x p
        (PowerSeries.coeff 2
          (seriesBracket (xHatCompiledSeries symCoeff α β 1)
            (xHatCompiledSeries symCoeff α β 2))) ≠
      β ^ 2 * evalPhaseSpace x p (lorentzGenPoly 1 2) := by
  intro α β x p
  have hcomp : ∀ μ : Fin 3,
      PowerSeries.coeff 2 (xHatCompiledSeries symCoeff α β μ) =
        MvPolynomial.C (-1 / 2 : ℝ) * (posVar μ * pSqPoly) := by
    intro μ
    rw [coeff_two_xHatCompiledSeries symCoeff_one_zero α β μ]
    norm_num [α]
  have hcorr : ∀ μ : Fin 3,
      PowerSeries.coeff 2 (xHatCorrectedSeries α β μ) =
        MvPolynomial.C (-2 : ℝ) * (posVar μ * pSqPoly) := by
    intro μ
    rw [coeff_two_xHatCorrectedSeries α β μ]
    norm_num [β]
  have hbr_comp :
      evalPhaseSpace x p
          (PowerSeries.coeff 2
            (seriesBracket (xHatCompiledSeries symCoeff α β 1)
              (xHatCompiledSeries symCoeff α β 2))) =
        α ^ 2 * evalPhaseSpace x p (lorentzGenPoly 1 2) := by
    rw [coeff_two_seriesBracket_xHatCompiledSeries symCoeff_zero_zero symCoeff_one_zero,
      map_mul, evalPhaseSpace, MvPolynomial.eval_C]
  have hbr_corr :
      evalPhaseSpace x p
          (PowerSeries.coeff 2
            (seriesBracket (xHatCorrectedSeries α β 1) (xHatCorrectedSeries α β 2))) =
        β ^ 2 * evalPhaseSpace x p (lorentzGenPoly 1 2) := by
    rw [coeff_two_seriesBracket_xHatCorrectedSeries, map_mul, evalPhaseSpace, MvPolynomial.eval_C]
  have hM12 : evalPhaseSpace x p (lorentzGenPoly 1 2) = 1 := by
    simp [evalPhaseSpace, lorentzGenPoly, posVar, momVar, Fin.append, Fin.addCases, x, p]
  refine ⟨hcomp, hcorr, hbr_comp, hbr_corr, ?_⟩
  rw [hbr_comp, hM12]
  norm_num [α, β]

end ExponentCounterexample

end Papers.arxiv_2307_09828
