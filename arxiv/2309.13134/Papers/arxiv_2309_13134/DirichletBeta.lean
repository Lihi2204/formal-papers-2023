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

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent
import TauCeti.NumberTheory.DirichletCharacter.LValues
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct

/-!
# Dirichlet Beta Function and Special Values of Dirichlet $L$-Functions

This module formalizes the introductory definitions and classical special-value formulas of
Section 1 of Tanabe and Wattanawanichkul (`arXiv:2309.13134v1`):
* Euler's formula for $\zeta(2k)$ at positive even integers $2k$ ($k \ge 1$);
* Neukirch's special-value formula expressing $L(k, \chi)$ in terms of the Gauss sum $\tau(\chi)$
  and the generalized Bernoulli number $B_{k, \overline{\chi}}$ for any primitive Dirichlet
  character $\chi$ of conductor $N$ and integer $k \ge 1$ with $\chi(-1) = (-1)^k$;
* the canonical primitive character $\chi_4$ modulo $4$ (`dirichletChi4`), its primitivity,
  uniqueness among primitive characters of conductor $4$, self-conjugacy, and Gauss sum
  $\tau(\chi_4) = 2i$;
* the Dirichlet $\beta$-function $\beta(s) = L(s, \chi_4)$ (`dirichletBeta` and
  `dirichletBetaReal`), together with its unconditional series representation for
  $\mathrm{Re}(s) > 1$ and ordered partial-sum convergence
  $\lim_{N \to \infty} \sum_{m=0}^N \frac{(-1)^m}{(2m+1)^s} = \beta(s)$ for all real $s \ge 1$.

## Main declarations

- `euler_zeta_two_mul`: Euler's formula for $\zeta(2k)$ ($k \ge 1$)
- `gaussSum_stdAddChar_eq_sum_Icc`: representation of $\tau(\chi)$ as $\sum_{a=1}^N \chi(a)
  e^{2\pi i a / N}$
- `dirichletLFunction_nat_eq_generalizedBernoulli`: Neukirch's formula for $L(k, \chi)$ ($k \ge 1$,
  $\chi(-1) = (-1)^k$)
- `dirichletChi4`, `dirichletChi4_intCast`, `dirichletChi4_isPrimitive`,
  `eq_dirichletChi4_of_isPrimitive`, `inv_dirichletChi4`, `conj_dirichletChi4`,
  `gaussSum_dirichletChi4`: primitive Dirichlet character $\chi_4$ modulo $4$ and its properties
- `dirichletBeta`, `dirichletBetaReal`, `hasSum_dirichletBeta`, `tsum_dirichletBeta`,
  `hasSum_dirichletBetaReal`, `tendsto_sum_dirichletBetaReal`: Dirichlet $\beta$-function and its
  convergent Dirichlet series representations

## Source correspondence

- `main.tex`, Section 1, Eq.: `euler_zeta_two_mul`
- `main.tex`, Section 1, Eq.: `gaussSum_stdAddChar_eq_sum_Icc`,
  `dirichletLFunction_nat_eq_generalizedBernoulli`
- `main.tex`, Section 1, Dirichlet
  $\beta$-function: `dirichletChi4`, `dirichletChi4_isPrimitive`,
  `eq_dirichletChi4_of_isPrimitive`, `dirichletBeta`, `dirichletBetaReal`,
  `hasSum_dirichletBeta`, `tsum_dirichletBeta`, `hasSum_dirichletBetaReal`,
  `tendsto_sum_dirichletBetaReal`

## Formalization Notes

None in Section 1's formulas for $\zeta(2k)$, $L(k, \chi)$, or $\beta(s)$ (the sign discrepancy in
Theorem 2 is handled in `BetaEven` and `Counterexamples`).
-/

@[expose] public section

namespace Papers.arxiv_2309_13134

open Complex Finset Filter Topology
open scoped Real

/-- Euler's formula for the Riemann zeta function at a positive even integer $2k$ ($k \ge 1$):
$\zeta(2k) = \sum_{n=1}^\infty \frac{1}{n^{2k}} =
\frac{(-1)^{k-1} 2^{2k-1} \pi^{2k}}{(2k)!} B_{2k}$. -/
theorem euler_zeta_two_mul {k : ℕ} (hk : 1 ≤ k) :
    riemannZeta (2 * k) =
      (-1 : ℂ) ^ (k - 1) * (2 : ℂ) ^ (2 * k - 1) * (Real.pi : ℂ) ^ (2 * k) *
        (_root_.bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ) ∧
    HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (2 * k))
      ((-1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) := by
  have hk0 : k ≠ 0 := by omega
  have hsignC : (-1 : ℂ) ^ (k + 1) = (-1 : ℂ) ^ (k - 1) := by
    rw [show k + 1 = (k - 1) + 2 by omega, pow_add, neg_one_sq, mul_one]
  have hsignR : (-1 : ℝ) ^ (k + 1) = (-1 : ℝ) ^ (k - 1) := by
    rw [show k + 1 = (k - 1) + 2 by omega, pow_add, neg_one_sq, mul_one]
  refine ⟨?_, ?_⟩
  · simpa [hsignC] using riemannZeta_two_mul_nat hk0
  · have hz := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (2 * k)) 1).mpr
      (hasSum_zeta_nat hk0)
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero,
      hk0, or_self, not_false_eq_true, zero_pow, div_zero, sub_zero] at hz
    simpa [hsignR] using hz

/-- Explicit formula for the Gauss sum $\tau(\chi)$ of a Dirichlet character $\chi$ modulo $N$
indexed over $a \in \{1, \dots, N\}$:
$\tau(\chi) = \sum_{a=1}^N \chi(a) \exp(2\pi i a / N)$. -/
theorem gaussSum_stdAddChar_eq_sum_Icc {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    gaussSum χ ZMod.stdAddChar =
      ∑ a ∈ Finset.Icc 1 N, χ a * Complex.exp (2 * Real.pi * Complex.I * a / N) := by
  rw [gaussSum]
  have hsum0 : (∑ a : ZMod N, χ a * ZMod.stdAddChar a) =
      ∑ a ∈ Finset.range N, χ a * Complex.exp (2 * Real.pi * Complex.I * a / N) := by
    have h1 : (∑ a : ZMod N, χ a * ZMod.stdAddChar a) =
        ∑ a : ZMod N, χ (a.val : ZMod N) * ZMod.stdAddChar (a.val : ZMod N) := by
      simp only [ZMod.natCast_zmod_val]
    rw [h1, ZMod.sum_val_eq_sum_range (fun a : ℕ ↦ χ (a : ZMod N) * ZMod.stdAddChar (a : ZMod N))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Int.cast_natCast a, ZMod.stdAddChar_coe]
    push_cast
    rfl
  rw [hsum0]
  have hNpos : 0 < N := NeZero.pos N
  have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0N : χ ((0 : ℕ) : ZMod N) * Complex.exp (2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) / N) =
      χ ((N : ℕ) : ZMod N) * Complex.exp (2 * Real.pi * Complex.I * ((N : ℕ) : ℂ) / N) := by
    have hN0 : ((N : ℕ) : ZMod N) = 0 := ZMod.natCast_self N
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((N : ℕ) : ℂ) / N) = 1 := by
      have harg : 2 * Real.pi * Complex.I * ((N : ℕ) : ℂ) / N = 2 * Real.pi * Complex.I := by
        field_simp [hNc]
      rw [harg, Complex.exp_two_pi_mul_I]
    have h0Z : ((0 : ℕ) : ZMod N) = 0 := Nat.cast_zero
    rw [hN0, hexp, mul_one, h0Z]
    simp
  have hsum := Finset.sum_range_succ
    (fun a : ℕ ↦ χ a * Complex.exp (2 * Real.pi * Complex.I * a / N)) N
  rw [← h0N] at hsum
  have hsum2 : (∑ x ∈ Finset.range (N + 1),
      χ x * Complex.exp (2 * Real.pi * Complex.I * x / N)) =
      (∑ a ∈ Finset.Icc 1 N, χ a * Complex.exp (2 * Real.pi * Complex.I * a / N)) +
        χ ((0 : ℕ) : ZMod N) * Complex.exp (2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) / N) := by
    have h0Z : ((0 : ℕ) : ZMod N) = 0 := Nat.cast_zero
    have h0C : ((0 : ℕ) : ℂ) = 0 := Nat.cast_zero
    rw [hr, Finset.sum_insert (by simp), h0Z, h0C, add_comm]
  rw [hsum2] at hsum
  exact add_right_cancel hsum.symm

/-- Pointwise complex conjugate of a complex Dirichlet character coincides with its inverse. -/
theorem ringHomComp_starRingEnd_eq_inv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ.ringHomComp (starRingEnd ℂ) = χ⁻¹ := by
  refine DFunLike.ext _ _ fun a ↦ ?_
  rw [MulChar.ringHomComp_apply]
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hu_pow : (u : ZMod N) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
    have hχ_pow : (χ u) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← map_pow, hu_pow, map_one]
    have hnorm : ‖χ u‖ = 1 := by
      have h1 : ‖χ u‖ ^ Fintype.card (ZMod N)ˣ = 1 := by
        rw [← norm_pow, hχ_pow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp h1
    have hmul : χ u * (starRingEnd ℂ) (χ u) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
    have hne : χ u ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul
      exact zero_ne_one hmul
    rw [MulChar.inv_apply_eq_inv' χ (u : ZMod N)]
    have hinv : χ u * (χ u)⁻¹ = 1 := mul_inv_cancel₀ hne
    exact mul_left_cancel₀ hne (hmul.trans hinv.symm)
  · rw [χ.map_nonunit ha, χ⁻¹.map_nonunit ha, map_zero]

/-- Neukirch's special-value formula for Dirichlet $L$-functions: for any primitive character $\chi$
of conductor $N$ and positive integer $k \ge 1$ satisfying $\chi(-1) = (-1)^k$,
$L(k, \chi) = (-1)^{k-1} \frac{\tau(\chi)}{2} \left(\frac{2\pi i}{N}\right)^k
\frac{B_{k, \overline{\chi}}}{k!}$. -/
theorem dirichletLFunction_nat_eq_generalizedBernoulli {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) {k : ℕ} (hk : 1 ≤ k)
    (hpar : χ (-1) = (-1 : ℂ) ^ k) :
    χ.LFunction k =
      (-1 : ℂ) ^ (k - 1) * (gaussSum χ ZMod.stdAddChar / 2) *
        (2 * Real.pi * Complex.I / N) ^ k *
        (DirichletCharacter.generalizedBernoulli (χ.ringHomComp (starRingEnd ℂ)) k /
          (k.factorial : ℂ)) := by
  rw [ringHomComp_starRingEnd_eq_inv]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [pow_one] at hpar
    have hodd : χ.Odd := hpar
    have hχ1 : χ ≠ 1 := by
      rintro rfl
      exact DirichletCharacter.Odd.not_even 1 hodd DirichletCharacter.even_one
    have hL := DirichletCharacter.two_mul_LFunction_one_eq_sum_mul_cot χ hodd
    have hcot := hχ.inv.sum_inv_mul_pi_mul_cot (dvd_refl N) (inv_ne_one.mpr hχ1)
    simp only [inv_inv, ZMod.natCast_zmod_val] at hcot
    have hsum_eq : (∑ a : ZMod N, χ a / N * (Real.pi * cot (Real.pi * (a.val / N)))) =
        (1 / (N : ℂ)) * ∑ j : ZMod N, χ j * (Real.pi * cot (Real.pi * (j.val / N))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    rw [hsum_eq, hcot] at hL
    have hdiv : χ.LFunction 1 =
        ((1 / (N : ℂ)) * (N * (2 * Real.pi * Complex.I / N *
          gaussSum χ ZMod.stdAddChar * χ⁻¹.generalizedBernoulli 1))) / 2 := by
      linear_combination hL / 2
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, one_mul, pow_one, Nat.factorial_one, div_one]
      at hdiv ⊢
    rw [hdiv]
    field_simp [hN]
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have htau_prod :=
      DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive hχ
        (ZMod.isPrimitive_stdAddChar N)
    rw [ZMod.card, hpar] at htau_prod
    have hinv_prim : χ⁻¹.IsPrimitive := hχ.inv
    have hgb := χ⁻¹.gaussSum_mul_tsum_inv_pow_eq_generalizedBernoulli hinv_prim hk2
    rw [inv_inv] at hgb
    have hL_series : χ.LFunction ↑(k' + 1) = LSeries (χ ·) ↑(k' + 1) :=
      DirichletCharacter.LFunction_eq_LSeries χ (by simp; omega)
    let f : ℤ → ℂ := fun n ↦ χ (n : ZMod N) * (n : ℂ) ^ (-((k' + 1 : ℕ) : ℤ))
    have hL_sum : HasSum (fun m : ℕ ↦ f ((m : ℤ) + 1)) (χ.LFunction ↑(k' + 1)) := by
      rw [hL_series]
      have hs := (DirichletCharacter.LSeriesSummable_of_one_lt_re χ (s := ((k' + 1 : ℕ) : ℂ))
        (by simp; omega)).LSeriesHasSum
      have hs' := (hasSum_nat_add_iff' 1).mpr hs
      simp only [Finset.sum_range_one, LSeries.term_zero, sub_zero] at hs'
      refine hs'.congr_fun fun m ↦ ?_
      dsimp only [f]
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), Complex.cpow_natCast, zpow_neg,
        zpow_natCast, div_eq_mul_inv]
      norm_cast
    have hneg_sum : HasSum (fun m : ℕ ↦ f (-((m : ℤ) + 1))) (χ.LFunction ↑(k' + 1)) := by
      refine hL_sum.congr_fun fun m ↦ ?_
      dsimp only [f]
      have hc1 : χ ((-((m : ℤ) + 1) : ℤ) : ZMod N) =
          (-1 : ℂ) ^ (k' + 1) * χ (((m : ℤ) + 1 : ℤ) : ZMod N) := by
        rw [show -((m : ℤ) + 1) = (-1 : ℤ) * ((m : ℤ) + 1) by ring, Int.cast_mul, map_mul,
          Int.cast_neg, Int.cast_one, hpar]
      have hc2 : ((-((m : ℤ) + 1) : ℤ) : ℂ) ^ (-((k' + 1 : ℕ) : ℤ)) =
          (-1 : ℂ) ^ (k' + 1) * (((m : ℤ) + 1 : ℤ) : ℂ) ^ (-((k' + 1 : ℕ) : ℤ)) := by
        rw [Int.cast_neg, neg_eq_neg_one_mul, mul_zpow, zpow_neg, zpow_natCast, ← inv_pow,
          inv_neg_one]
      rw [hc1, hc2]
      have hsq : (-1 : ℂ) ^ (k' + 1) * (-1 : ℂ) ^ (k' + 1) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      linear_combination
        (χ (((m : ℤ) + 1 : ℤ) : ZMod N) * (((m : ℤ) + 1 : ℤ) : ℂ) ^ (-((k' + 1 : ℕ) : ℤ))) * hsq
    have hZ_sum : HasSum f (2 * χ.LFunction ↑(k' + 1)) := by
      have h0 : f 0 = 0 := by
        dsimp only [f]
        rw [Int.cast_zero, Int.cast_zero, zero_zpow _ (by omega : -((k' + 1 : ℕ) : ℤ) ≠ 0),
          mul_zero]
      have hsum := hL_sum.of_add_one_of_neg_add_one hneg_sum
      rw [h0, add_zero, ← two_mul] at hsum
      exact hsum
    change gaussSum χ⁻¹ ZMod.stdAddChar * (∑' n : ℤ, f n) = _ at hgb
    rw [hZ_sum.tsum_eq] at hgb
    have hmul := congr_arg (gaussSum χ ZMod.stdAddChar * ·) hgb
    have hlhs : gaussSum χ ZMod.stdAddChar *
        (gaussSum χ⁻¹ ZMod.stdAddChar * (2 * χ.LFunction ↑(k' + 1))) =
        (-1 : ℂ) ^ (k' + 1) * N * (2 * χ.LFunction ↑(k' + 1)) := by
      rw [← mul_assoc, htau_prod]
    rw [hlhs] at hmul
    have hm1_ne : (-1 : ℂ) ^ (k' + 1) ≠ 0 := pow_ne_zero (k' + 1) (by norm_num)
    have hpre : (-1 : ℂ) ^ (k' + 1) * N * 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hm1_ne hN) (two_ne_zero (α := ℂ))
    apply mul_left_cancel₀ hpre
    have h2pi : (2 * Real.pi * Complex.I) ^ (k' + 1) =
        (2 * Real.pi * Complex.I / N) ^ (k' + 1) * (N : ℂ) ^ (k' + 1) := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero (k' + 1) hN)]
    have hNk : (N : ℂ) ^ (k' + 1) = (N : ℂ) * (N : ℂ) ^ k' := pow_succ' (N : ℂ) k'
    have hpow_neg : (-1 : ℂ) ^ (k' + 1) * (-1 : ℂ) ^ k' = -1 := by
      rw [pow_succ', mul_assoc, ← mul_pow]
      norm_num
    have hfac : (((k' + 1).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k' + 1))
    rw [Nat.succ_sub_one]
    calc (-1 : ℂ) ^ (k' + 1) * N * 2 * χ.LFunction ↑(k' + 1)
        = (-1 : ℂ) ^ (k' + 1) * N * (2 * χ.LFunction ↑(k' + 1)) := by ring
      _ = gaussSum χ ZMod.stdAddChar *
            (-(2 * Real.pi * Complex.I) ^ (k' + 1) /
              ((((k' + 1).factorial : ℕ) : ℂ) * (N : ℂ) ^ k') *
              χ⁻¹.generalizedBernoulli (k' + 1)) := hmul
      _ = (((-1 : ℂ) ^ (k' + 1) * (-1 : ℂ) ^ k')) *
            gaussSum χ ZMod.stdAddChar *
            ((2 * Real.pi * Complex.I) ^ (k' + 1) /
              ((((k' + 1).factorial : ℕ) : ℂ) * (N : ℂ) ^ k') *
              χ⁻¹.generalizedBernoulli (k' + 1)) := by
          rw [hpow_neg]
          ring
      _ = (-1 : ℂ) ^ (k' + 1) * N * 2 *
            ((-1 : ℂ) ^ k' * (gaussSum χ ZMod.stdAddChar / 2) *
              (2 * Real.pi * Complex.I / N) ^ (k' + 1) *
              (χ⁻¹.generalizedBernoulli (k' + 1) / (((k' + 1).factorial : ℕ) : ℂ))) := by
          rw [h2pi, hNk]
          field_simp [hN, hfac]

/-- The canonical primitive quadratic Dirichlet character $\chi_4$ modulo $4$, taking values
$\chi_4(1) = 1$, $\chi_4(3) = -1$, and $\chi_4(0) = \chi_4(2) = 0$. -/
noncomputable def dirichletChi4 : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- Explicit evaluation of `dirichletChi4` on integers: $0$ on even integers, $1$ for
$n \equiv 1 \pmod 4$, and $-1$ for $n \equiv 3 \pmod 4$. -/
theorem dirichletChi4_intCast (n : ℤ) :
    dirichletChi4 (n : ZMod 4) =
      if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  rw [dirichletChi4, MulChar.ringHomComp_apply, ZMod.χ₄_int_eq_if_mod_four]
  split_ifs <;> simp

/-- Explicit evaluation of `dirichletChi4` on odd natural numbers $2m + 1$:
$\chi_4(2m + 1) = (-1)^m$. -/
theorem dirichletChi4_two_mul_add_one (m : ℕ) :
    dirichletChi4 ((2 * m + 1 : ℕ) : ZMod 4) = (-1 : ℂ) ^ m := by
  rw [dirichletChi4, MulChar.ringHomComp_apply, ZMod.χ₄_eq_neg_one_pow (by omega),
    show (2 * m + 1) / 2 = m by omega]
  simp

/-- Explicit vanishing of `dirichletChi4` on even natural numbers $2m$: $\chi_4(2m) = 0$. -/
theorem dirichletChi4_two_mul (m : ℕ) :
    dirichletChi4 ((2 * m : ℕ) : ZMod 4) = 0 := by
  rw [← Int.cast_natCast (2 * m), dirichletChi4_intCast]
  simp

/-- `dirichletChi4` is a primitive Dirichlet character of conductor $4$. -/
theorem dirichletChi4_isPrimitive : dirichletChi4.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : dirichletChi4.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level dirichletChi4
  have hmem : dirichletChi4.conductor ∈ Nat.divisors 4 :=
    Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
  have hdiv4 : Nat.divisors 4 = {1, 2, 4} := by decide
  rw [hdiv4] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have h3 : dirichletChi4 ((3 : ℤ) : ZMod 4) = -1 := by
    simpa using dirichletChi4_two_mul_add_one 1
  rcases hmem with hc | hc | hc
  · exfalso
    have h1eq : dirichletChi4 = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc
    rw [h1eq, MulChar.one_apply (by decide : IsUnit ((3 : ℤ) : ZMod 4))] at h3
    norm_num at h3
  · exfalso
    obtain ⟨h24, χ₀, hχ₀⟩ := dirichletChi4.factorsThrough_conductor
    have h3eq : dirichletChi4 ((3 : ℤ) : ZMod 4) =
        χ₀ ((3 : ℤ) : ZMod dirichletChi4.conductor) := by
      conv_lhs => rw [hχ₀]
      exact DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ h24 (by decide)
    have h31 : ((3 : ℤ) : ZMod dirichletChi4.conductor) = 1 := by
      rw [← ZMod.intCast_mod 3 _, hc]
      decide
    rw [h3, h31, map_one] at h3eq
    norm_num at h3eq
  · exact hc

/-- Uniqueness of the primitive Dirichlet character modulo $4$: any primitive character of
conductor $4$ coincides with `dirichletChi4`. -/
theorem eq_dirichletChi4_of_isPrimitive {χ : DirichletCharacter ℂ 4} (hχ : χ.IsPrimitive) :
    χ = dirichletChi4 := by
  have hneg_sq : χ (-1) ^ 2 = 1 := by
    rw [sq, ← map_mul, neg_one_mul, neg_neg, map_one]
  have hneg_cases : χ (-1) = 1 ∨ χ (-1) = -1 := sq_eq_one_iff.mp hneg_sq
  rcases hneg_cases with heven | hodd
  · exfalso
    have h1 : χ = 1 := by
      refine DFunLike.ext χ 1 fun a ↦ ?_
      have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
      rcases ha with rfl | rfl | rfl | rfl
      · simp [χ.map_nonunit (by decide : ¬IsUnit (0 : ZMod 4)),
          (1 : DirichletCharacter ℂ 4).map_nonunit (by decide : ¬IsUnit (0 : ZMod 4))]
      · simp
      · simp [χ.map_nonunit (by decide : ¬IsUnit (2 : ZMod 4)),
          (1 : DirichletCharacter ℂ 4).map_nonunit (by decide : ¬IsUnit (2 : ZMod 4))]
      · have h3 : (3 : ZMod 4) = -1 := by decide
        rw [h3, heven, MulChar.one_apply (by decide : IsUnit (-1 : ZMod 4))]
    rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hχ
    exact absurd hχ (by decide)
  · refine DFunLike.ext χ dirichletChi4 fun a ↦ ?_
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
    rcases ha with rfl | rfl | rfl | rfl
    · simp [χ.map_nonunit (by decide : ¬IsUnit (0 : ZMod 4)),
        dirichletChi4.map_nonunit (by decide : ¬IsUnit (0 : ZMod 4))]
    · simp
    · simp [χ.map_nonunit (by decide : ¬IsUnit (2 : ZMod 4)),
        dirichletChi4.map_nonunit (by decide : ¬IsUnit (2 : ZMod 4))]
    · have h3 : (3 : ZMod 4) = ((-1 : ℤ) : ZMod 4) := by decide
      rw [h3, show ((-1 : ℤ) : ZMod 4) = (-1 : ZMod 4) by push_cast; rfl, hodd]
      have hm1 : (-1 : ZMod 4) = ((-1 : ℤ) : ZMod 4) := by push_cast; rfl
      rw [hm1, dirichletChi4_intCast (-1)]
      norm_num

/-- `dirichletChi4` is self-inverse: $\chi_4^{-1} = \chi_4$. -/
@[simp]
theorem inv_dirichletChi4 : dirichletChi4⁻¹ = dirichletChi4 := by
  refine DFunLike.ext dirichletChi4⁻¹ dirichletChi4 fun a ↦ ?_
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
  rcases ha with rfl | rfl | rfl | rfl <;>
    simp [MulChar.inv_apply_eq_inv', dirichletChi4, MulChar.ringHomComp_apply]

/-- `dirichletChi4` is self-conjugate: $\overline{\chi_4} = \chi_4$. -/
@[simp]
theorem conj_dirichletChi4 :
    (dirichletChi4.ringHomComp (starRingEnd ℂ) : DirichletCharacter ℂ 4) = dirichletChi4 := by
  rw [ringHomComp_starRingEnd_eq_inv, inv_dirichletChi4]

/-- The Gauss sum of `dirichletChi4` equals $2i$: $\tau(\chi_4) = 2i$. -/
@[simp]
theorem gaussSum_dirichletChi4 : gaussSum dirichletChi4 ZMod.stdAddChar = 2 * Complex.I := by
  rw [gaussSum_stdAddChar_eq_sum_Icc]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.cast_one, Nat.cast_ofNat,
    Finset.sum_insert, Finset.sum_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  have h1 : dirichletChi4 (1 : ZMod 4) = 1 := map_one dirichletChi4
  have h2 : dirichletChi4 (2 : ZMod 4) = 0 := by simpa using dirichletChi4_two_mul 1
  have h3 : dirichletChi4 (3 : ZMod 4) = -1 := by simpa using dirichletChi4_two_mul_add_one 1
  have h4 : dirichletChi4 (4 : ZMod 4) = 0 := by simpa using dirichletChi4_two_mul 2
  have he1 : Complex.exp (2 * Real.pi * Complex.I * 1 / 4) = Complex.I := by
    rw [show (2 * Real.pi * Complex.I * 1 / 4 : ℂ) = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have he3 : Complex.exp (2 * Real.pi * Complex.I * 3 / 4) = -Complex.I := by
    rw [show (2 * Real.pi * Complex.I * 3 / 4 : ℂ) = Real.pi * Complex.I + Real.pi / 2 * Complex.I
      by ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    ring
  rw [h1, h2, h3, h4, he1, he3]
  ring

/-- The complex Dirichlet $\beta$-function $\beta(s) = L(s, \chi_4)$, defined as the analytic
continuation of $\sum_{m=0}^\infty \frac{(-1)^m}{(2m+1)^s}$ via `DirichletCharacter.LFunction`. -/
noncomputable def dirichletBeta (s : ℂ) : ℂ := dirichletChi4.LFunction s

/-- Definitional characterization of `dirichletBeta`. -/
theorem dirichletBeta_def (s : ℂ) : dirichletBeta s = dirichletChi4.LFunction s := rfl

/-- The real-valued Dirichlet $\beta$-function on $\mathbb{R}$, given by
$\beta_{\mathbb{R}}(s) = \mathrm{Re}(\beta(s))$. -/
noncomputable def dirichletBetaReal (s : ℝ) : ℝ := (dirichletBeta s).re

/-- Definitional characterization of `dirichletBetaReal`. -/
theorem dirichletBetaReal_def (s : ℝ) : dirichletBetaReal s = (dirichletBeta s).re := rfl

private lemma dirichletBeta_term_eq (s : ℂ) (n : ℕ) :
    LSeries.term (dirichletChi4 ·) s n =
      if n % 2 = 0 then 0 else (-1 : ℂ) ^ (n / 2) / (n : ℂ) ^ s := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  rw [LSeries.term_of_ne_zero hn]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmod : (m + m) % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte]
    rw [show m + m = 2 * m by omega, dirichletChi4_two_mul, zero_div]
  · have hmod : ¬((2 * m + 1) % 2 = 0) := by omega
    simp only [hmod, ↓reduceIte]
    rw [dirichletChi4_two_mul_add_one, show (2 * m + 1) / 2 = m by omega]

/-- Unconditional series expansion of `dirichletBeta` in the half-plane $\mathrm{Re}(s) > 1$:
$\sum_{m=0}^\infty \frac{(-1)^m}{(2m+1)^s} = \beta(s)$. -/
theorem hasSum_dirichletBeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m / ((2 * m + 1 : ℕ) : ℂ) ^ s) (dirichletBeta s) := by
  have hL : dirichletBeta s = LSeries (dirichletChi4 ·) s :=
    DirichletCharacter.LFunction_eq_LSeries dirichletChi4 hs
  have hsum : HasSum (LSeries.term (dirichletChi4 ·) s) (dirichletBeta s) := by
    rw [hL]
    exact (DirichletCharacter.LSeriesSummable_of_one_lt_re dirichletChi4 hs).LSeriesHasSum
  have hodd : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun a b h ↦ by
    dsimp at h; omega
  have hsub : HasSum (fun m : ℕ ↦ LSeries.term (dirichletChi4 ·) s (2 * m + 1))
      (dirichletBeta s) := by
    refine (hodd.hasSum_iff fun n hn ↦ ?_).mpr hsum
    rw [dirichletBeta_term_eq]
    have heven : n % 2 = 0 := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · omega
      · exact absurd ⟨m, rfl⟩ hn
    simp [heven]
  refine hsub.congr_fun fun m ↦ ?_
  rw [dirichletBeta_term_eq]
  have hmod : ¬((2 * m + 1) % 2 = 0) := by omega
  simp only [hmod, ↓reduceIte]
  rw [show (2 * m + 1) / 2 = m by omega]

/-- `tsum` evaluation of `dirichletBeta` for $\mathrm{Re}(s) > 1$:
$\beta(s) = \sum_{m=0}^\infty \frac{(-1)^m}{(2m+1)^s}$. -/
theorem tsum_dirichletBeta {s : ℂ} (hs : 1 < s.re) :
    dirichletBeta s = ∑' m : ℕ, (-1 : ℂ) ^ m / ((2 * m + 1 : ℕ) : ℂ) ^ s :=
  (hasSum_dirichletBeta hs).tsum_eq.symm

/-- For real $s > 1$, the real Dirichlet $\beta$-series $\sum_{m=0}^\infty \frac{(-1)^m}{(2m+1)^s}$
converges unconditionally to `dirichletBetaReal s`, and `dirichletBeta s` is real. -/
theorem hasSum_dirichletBetaReal {s : ℝ} (hs : 1 < s) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ s) (dirichletBetaReal s) := by
  have hC := hasSum_dirichletBeta (s := (s : ℂ)) (by simpa using hs)
  refine (Complex.reCLM.hasSum hC).congr_fun fun m ↦ ?_
  have hpos : (0 : ℝ) ≤ 2 * (m : ℝ) + 1 := by positivity
  have hcast : ((2 * m + 1 : ℕ) : ℂ) ^ (s : ℂ) = (((2 * (m : ℝ) + 1) ^ s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hpos]
    push_cast
    rfl
  rw [hcast]
  have hnum : (-1 : ℂ) ^ m = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
  rw [hnum, ← Complex.ofReal_div, Complex.reCLM_apply, Complex.ofReal_re]

/-- For every real $s > 1$, `(dirichletBetaReal s : ℂ) = dirichletBeta s`. -/
theorem ofReal_dirichletBetaReal_of_one_lt {s : ℝ} (hs : 1 < s) :
    (dirichletBetaReal s : ℂ) = dirichletBeta s := by
  have h1 := (hasSum_dirichletBeta (s := (s : ℂ)) (by simpa using hs)).tsum_eq
  have h2 := (hasSum_dirichletBetaReal hs).tsum_eq
  have hterm : ∀ m : ℕ,
      (-1 : ℂ) ^ m / ((2 * m + 1 : ℕ) : ℂ) ^ (s : ℂ) =
        ((((-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ s : ℝ)) : ℂ) := fun m ↦ by
    have hpos : (0 : ℝ) ≤ 2 * (m : ℝ) + 1 := by positivity
    have hcast : ((2 * m + 1 : ℕ) : ℂ) ^ (s : ℂ) = (((2 * (m : ℝ) + 1) ^ s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hpos]
      push_cast
      rfl
    rw [hcast]
    push_cast
    rfl
  rw [← h1, ← h2]
  simp_rw [hterm]
  exact Complex.ofReal_tsum _

/-- Ordered partial-sum convergence of the Dirichlet $\beta$-series for all real $s \ge 1$
(including the conditionally convergent boundary case $s = 1$):
$\lim_{N \to \infty} \sum_{m=0}^N \frac{(-1)^m}{(2m+1)^s} = \beta_{\mathbb{R}}(s)$. -/
theorem tendsto_sum_dirichletBetaReal {s : ℝ} (hs : 1 ≤ s) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ s)
      atTop (𝓝 (dirichletBetaReal s)) := by
  rcases eq_or_lt_of_le hs with rfl | hs1
  · have hχ1 : dirichletChi4 ≠ 1 := by
      intro h
      have h3 := congr_arg (fun χ : DirichletCharacter ℂ 4 ↦ χ (3 : ZMod 4)) h
      have h3v : dirichletChi4 (3 : ZMod 4) = -1 := by
        simpa using dirichletChi4_two_mul_add_one 1
      rw [h3v, MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))] at h3
      norm_num at h3
    have h2N : Tendsto (fun N : ℕ ↦ 2 * N + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    have hlim := (DirichletCharacter.tendsto_sum_Icc_div_LFunction_one dirichletChi4 hχ1).comp h2N
    have hre := Complex.reCLM.continuous.continuousAt.tendsto.comp hlim
    refine hre.congr fun N ↦ ?_
    simp only [Function.comp_apply, Complex.reCLM_apply]
    have hsum_eq : (∑ n ∈ Finset.Icc 1 (2 * N + 1), dirichletChi4 (n : ZMod 4) / (n : ℂ)) =
        ∑ m ∈ Finset.range (N + 1), (-1 : ℂ) ^ m / (2 * (m : ℂ) + 1) := by
      induction N with
      | zero =>
        simp [Finset.Icc_self]
      | succ N ih =>
        rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 2 by omega,
          Finset.sum_Icc_succ_top (by omega : 1 ≤ (2 * N + 1) + 2),
          Finset.sum_Icc_succ_top (by omega : 1 ≤ (2 * N + 1) + 1),
          Finset.sum_range_succ (fun m : ℕ ↦ (-1 : ℂ) ^ m / (2 * (m : ℂ) + 1)) (N + 1), ← ih]
        have hev : dirichletChi4 (((2 * N + 1 + 1 : ℕ) : ZMod 4)) = 0 := by
          simpa [show 2 * N + 1 + 1 = 2 * (N + 1) by omega] using
            dirichletChi4_two_mul (N + 1)
        have hod : dirichletChi4 (((2 * N + 1 + 2 : ℕ) : ZMod 4)) = (-1 : ℂ) ^ (N + 1) := by
          simpa [show 2 * N + 1 + 2 = 2 * (N + 1) + 1 by omega] using
            dirichletChi4_two_mul_add_one (N + 1)
        rw [hev, zero_div, add_zero, hod]
        congr 1
        push_cast
        ring
    rw [hsum_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hnum : (-1 : ℂ) ^ m = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
    have hden : (2 * (m : ℂ) + 1) = (((2 * (m : ℝ) + 1 : ℝ)) : ℂ) := by push_cast; rfl
    rw [hnum, hden, ← Complex.ofReal_div, Complex.ofReal_re, Real.rpow_one]
  · exact ((hasSum_dirichletBetaReal hs1).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-- At $s = 1$, `(dirichletBetaReal 1 : ℂ) = dirichletBeta 1`. -/
theorem ofReal_dirichletBetaReal_one : (dirichletBetaReal 1 : ℂ) = dirichletBeta 1 := by
  have hχ1 : dirichletChi4 ≠ 1 := by
    intro h
    have h3 := congr_arg (fun χ : DirichletCharacter ℂ 4 ↦ χ (3 : ZMod 4)) h
    have h3v : dirichletChi4 (3 : ZMod 4) = -1 := by
      simpa using dirichletChi4_two_mul_add_one 1
    rw [h3v, MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))] at h3
    norm_num at h3
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hlim := (DirichletCharacter.tendsto_sum_Icc_div_LFunction_one dirichletChi4 hχ1).comp h2N
  have hlimR := (Complex.continuous_ofReal.tendsto (dirichletBetaReal 1)).comp
    (tendsto_sum_dirichletBetaReal (le_refl 1))
  refine tendsto_nhds_unique ?_ hlim
  refine hlimR.congr fun N ↦ ?_
  simp only [Function.comp_apply, Complex.ofReal_sum]
  induction N with
  | zero => simp [Finset.Icc_self]
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 2 by omega,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ (2 * N + 1) + 2),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ (2 * N + 1) + 1),
      Finset.sum_range_succ (fun m : ℕ ↦
        (((-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ (1 : ℝ) : ℝ) : ℂ)) (N + 1), ih]
    have hev : dirichletChi4 (((2 * N + 1 + 1 : ℕ) : ZMod 4)) = 0 := by
      simpa [show 2 * N + 1 + 1 = 2 * (N + 1) by omega] using
        dirichletChi4_two_mul (N + 1)
    have hod : dirichletChi4 (((2 * N + 1 + 2 : ℕ) : ZMod 4)) = (-1 : ℂ) ^ (N + 1) := by
      simpa [show 2 * N + 1 + 2 = 2 * (N + 1) + 1 by omega] using
        dirichletChi4_two_mul_add_one (N + 1)
    rw [hev, zero_div, add_zero, hod]
    simp only [Real.rpow_one]
    congr 1
    push_cast
    ring

end Papers.arxiv_2309_13134
