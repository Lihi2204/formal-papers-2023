/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Béla Nagy and Szilárd Gy. Révész, "On the weighted trigonometric Bojanov-Chebyshev extremal
problem", arXiv:2309.06083 (arXiv:2309.06083v1), https://arxiv.org/abs/2309.06083v1. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2309_06083/README.md. -/

public import PaperLib.Analysis.Approximation.HaarSubspace
public import PaperLib.Analysis.SumOfTranslates.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.EReal.BigOperators

/-!
# Real and Generalized Trigonometric Polynomials for the Weighted Bojanov--Chebyshev Problem

This module formalizes the trigonometric polynomial foundations from Sections 1 and 2.1 of Nagy
and Révész (`arXiv:2309.06083v1`):

1. **Real trigonometric polynomials**: `realTrigPoly`, $1$-periodicity, membership in
   `AddCircle.realTrigPolySubspace 1 n`, and the complex conjugate-pair root factorization
   `T(t) = c₀ ∏_{j=1}^{2n} \sin(\pi (t - z_j))`.
2. **Generalized trigonometric polynomials (GTPs)**: `genTrigPoly`, `monicGenTrigPoly`,
   `IsGenTrigPoly`, $1$-periodicity, the $\mathbb{C}^n \to \mathbb{R}^n$ real-part reduction
   $|\sin(\pi(t - z))| \ge |\sin(\pi(t - \mathrm{Re}\, z))|$, and `|T| ∈ \mathcal{T}_{2n}`.
3. **Weighted sup norms and log-sine bridge**: `weightedSupNorm`, `weightField`, and exact
   logarithmic correspondence with `SumOfTranslates.sumTranslates` and `torusMaxSup` for the
   log-sine kernel `SumOfTranslates.logSinKernel`.

## Main declarations

* `Papers.arxiv_2309_06083.realTrigPoly`, `Papers.arxiv_2309_06083.realTrigPolyMap`,
  `Papers.arxiv_2309_06083.realTrigPolyMap_mem_realTrigPolySubspace`.
* `Papers.arxiv_2309_06083.realTrigPoly_conjugatePairFactorization`,
  `Papers.arxiv_2309_06083.realTrigPoly_rootFactorization`.
* `Papers.arxiv_2309_06083.genTrigPoly`, `Papers.arxiv_2309_06083.monicGenTrigPoly`,
  `Papers.arxiv_2309_06083.IsGenTrigPoly`, `Papers.arxiv_2309_06083.genTrigPoly_le_re`,
  `Papers.arxiv_2309_06083.abs_realTrigPoly_isGenTrigPoly`.
* `Papers.arxiv_2309_06083.weightedSupNorm`,
  `Papers.arxiv_2309_06083.weightedSupNorm_monic_realPart_le`,
  `Papers.arxiv_2309_06083.weightField`,
  `Papers.arxiv_2309_06083.isPeriodicFieldFun_weightField`,
  `Papers.arxiv_2309_06083.log_mul_monicGenTrigPoly_eq_sumTranslates`,
  `Papers.arxiv_2309_06083.exp_torusMaxSup_weightField`,
  `Papers.arxiv_2309_06083.exp_liftedArcMax_weightField`.

## Source correspondence

* `main.tex` (`arXiv:2309.06083v1`): Section 1
  (`\eqref{def:gtp}`, $\mathbb{C}^n \to \mathbb{R}^n$ reduction) and Section 2.1
  (equations (1)--(2) and log reformulation).

## Formalization Notes

None in this module.
-/

@[expose] public noncomputable section

open Complex Filter MeasureTheory Polynomial Set
open scoped ComplexConjugate Polynomial Real

namespace Papers.arxiv_2309_06083

/-! ### Real trigonometric polynomials and Haar subspace membership -/

/-- A $1$-periodic real trigonometric polynomial of degree at most $n$:
$$T(t) = a_0 + \sum_{j=1}^n \bigl(a_j \sin(2\pi j t) + b_j \cos(2\pi j t)\bigr).$$ -/
def realTrigPoly (n : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  a₀ + ∑ j ∈ Finset.Icc 1 n,
    (a j * Real.sin (2 * Real.pi * j * t) + b j * Real.cos (2 * Real.pi * j * t))

/-- Definitional formula for `realTrigPoly`. -/
theorem realTrigPoly_def (n : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    realTrigPoly n a₀ a b t = a₀ + ∑ j ∈ Finset.Icc 1 n,
      (a j * Real.sin (2 * Real.pi * j * t) + b j * Real.cos (2 * Real.pi * j * t)) := rfl

/-- Evaluation formula for `realTrigPoly`. -/
@[simp, grind =]
theorem realTrigPoly_apply (n : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    realTrigPoly n a₀ a b t = a₀ + ∑ j ∈ Finset.Icc 1 n,
      (a j * Real.sin (2 * Real.pi * j * t) + b j * Real.cos (2 * Real.pi * j * t)) := rfl

/-- Every `realTrigPoly` is $1$-periodic on $\mathbb{R}$. -/
theorem realTrigPoly_periodic (n : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    Function.Periodic (realTrigPoly n a₀ a b) 1 := by
  intro t
  simp only [realTrigPoly_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : Real.sin (2 * Real.pi * j * (t + 1)) = Real.sin (2 * Real.pi * j * t) := by
    rw [show 2 * Real.pi * j * (t + 1) = 2 * Real.pi * j * t + j * (2 * Real.pi) by ring]
    exact Real.sin_add_nat_mul_two_pi _ j
  have hc : Real.cos (2 * Real.pi * j * (t + 1)) = Real.cos (2 * Real.pi * j * t) := by
    rw [show 2 * Real.pi * j * (t + 1) = 2 * Real.pi * j * t + j * (2 * Real.pi) by ring]
    exact Real.cos_add_nat_mul_two_pi _ j
  rw [hs, hc]

/-- Every `realTrigPoly` is continuous on $\mathbb{R}$. -/
theorem continuous_realTrigPoly (n : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    Continuous (realTrigPoly n a₀ a b) := by
  unfold realTrigPoly
  fun_prop

/-- The continuous map on `UnitAddCircle` obtained by descending `realTrigPoly`. -/
def realTrigPolyMap (n : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) : C(UnitAddCircle, ℝ) :=
  ⟨fun t ↦ realTrigPoly n a₀ a b (SumOfTranslates.torusLift0 t), by
    rw [(QuotientAddGroup.isQuotientMap_mk _).continuous_iff]
    have hcomp :
        (fun t ↦ realTrigPoly n a₀ a b (SumOfTranslates.torusLift0 t)) ∘
          ((↑) : ℝ → UnitAddCircle) =
          realTrigPoly n a₀ a b := by
      ext r
      have hper : Function.Periodic (realTrigPoly n a₀ a b) 1 := realTrigPoly_periodic n a₀ a b
      have hcoe : ((SumOfTranslates.torusLift0 (r : UnitAddCircle) : ℝ) : UnitAddCircle) =
          (r : UnitAddCircle) := SumOfTranslates.coe_torusLift0 _
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hcoe)
      have h1 : SumOfTranslates.torusLift0 (r : UnitAddCircle) = r - (k : ℤ) * 1 := by
        have : (k : ℤ) • (1 : ℝ) = (k : ℝ) * 1 := zsmul_eq_mul 1 k
        linarith
      change realTrigPoly n a₀ a b (SumOfTranslates.torusLift0 (r : UnitAddCircle)) = _
      rw [h1, sub_eq_add_neg, show -(k * 1 : ℝ) = ((-k : ℤ) : ℝ) * 1 by push_cast; ring]
      exact hper.int_mul (-k) r
    rw [hcomp]
    exact continuous_realTrigPoly n a₀ a b⟩

/-- Evaluating `realTrigPolyMap` at a real residue class recovers `realTrigPoly`. -/
@[simp, grind =]
theorem realTrigPolyMap_apply_coe (n : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    realTrigPolyMap n a₀ a b (t : UnitAddCircle) = realTrigPoly n a₀ a b t := by
  change realTrigPoly n a₀ a b (SumOfTranslates.torusLift0 (t : UnitAddCircle)) = _
  have hper := realTrigPoly_periodic n a₀ a b
  have hcoe : ((SumOfTranslates.torusLift0 (t : UnitAddCircle) : ℝ) : UnitAddCircle) =
      (t : UnitAddCircle) := SumOfTranslates.coe_torusLift0 _
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hcoe)
  have h1 : SumOfTranslates.torusLift0 (t : UnitAddCircle) = t - (k : ℤ) * 1 := by
    have : (k : ℤ) • (1 : ℝ) = (k : ℝ) * 1 := zsmul_eq_mul 1 k
    linarith
  rw [h1, sub_eq_add_neg, show -(k * 1 : ℝ) = ((-k : ℤ) : ℝ) * 1 by push_cast; ring]
  exact hper.int_mul (-k) t

private theorem realFourierCos_one_coe (k : ℕ) (t : ℝ) :
    AddCircle.realFourierCos 1 k (t : UnitAddCircle) = Real.cos (2 * Real.pi * k * t) := by
  rw [AddCircle.realFourierCos_apply, fourier_coe_apply]
  have harg : (2 * ↑Real.pi * I * ↑(k : ℤ) * ↑t / ↑(1 : ℝ) : ℂ) =
      ((2 * Real.pi * k * t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private theorem realFourierSin_one_coe (k : ℕ) (t : ℝ) :
    AddCircle.realFourierSin 1 k (t : UnitAddCircle) = Real.sin (2 * Real.pi * k * t) := by
  rw [AddCircle.realFourierSin_apply, fourier_coe_apply]
  have harg : (2 * ↑Real.pi * I * ↑(k : ℤ) * ↑t / ↑(1 : ℝ) : ℂ) =
      ((2 * Real.pi * k * t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_im]

/-- Every `realTrigPolyMap n a₀ a b` belongs to the real trigonometric polynomial Haar subspace
`AddCircle.realTrigPolySubspace 1 n`. -/
theorem realTrigPolyMap_mem_realTrigPolySubspace (n : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    realTrigPolyMap n a₀ a b ∈ AddCircle.realTrigPolySubspace 1 n := by
  rw [AddCircle.realTrigPolySubspace_def]
  have heq : realTrigPolyMap n a₀ a b =
      a₀ • AddCircle.realFourierCos 1 0 + ∑ j ∈ Finset.Icc 1 n,
        (a j • AddCircle.realFourierSin 1 j + b j • AddCircle.realFourierCos 1 j) := by
    ext x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [realTrigPolyMap_apply_coe, realTrigPoly_apply]
    simp only [ContinuousMap.add_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realFourierCos_one_coe,
      realFourierSin_one_coe]
    norm_num
  rw [heq]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ?_))) ?_
  · exact ⟨0, Nat.zero_le n, rfl⟩
  · refine Submodule.sum_mem _ fun j hj ↦ Submodule.add_mem _ ?_ ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Or.inr ⟨j, (Finset.mem_Icc.mp hj).2, rfl⟩))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Or.inl ⟨j, (Finset.mem_Icc.mp hj).2, rfl⟩))

/-! ### Complex sine norm identity and root factorization -/

/-- Complex sine norm-squared identity $|\sin(\pi(t - z))|^2 = \sin^2(\pi(t - \mathrm{Re}\, z)) +
\sinh^2(\pi\, \mathrm{Im}\, z)$. -/
theorem norm_sin_pi_sub_complex_sq (t : ℝ) (z : ℂ) :
    ‖Complex.sin (Real.pi * ((t : ℂ) - z))‖ ^ 2 =
      Real.sin (Real.pi * (t - z.re)) ^ 2 + Real.sinh (Real.pi * z.im) ^ 2 := by
  set u : ℝ := Real.pi * (t - z.re)
  set v : ℝ := -(Real.pi * z.im)
  have hz : (Real.pi : ℂ) * ((t : ℂ) - z) = (u : ℂ) + (v : ℂ) * I := by
    apply Complex.ext
    · simp [u, v]
    · simp [u, v]
  rw [hz, Complex.sin_add_mul_I, Complex.sq_norm, Complex.normSq_apply]
  have h1 : Real.sinh v ^ 2 = Real.sinh (Real.pi * z.im) ^ 2 := by
    dsimp [v]; rw [Real.sinh_neg, neg_sq]
  have hcosh : Real.cosh v ^ 2 = Real.sinh v ^ 2 + 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq v]
  have htrig : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.I_im, mul_one, add_zero, Complex.add_im, Complex.mul_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
    Complex.sinh_ofReal_im]
  nlinarith

/-- Replacing a complex node $z \in \mathbb{C}$ by its real part $\mathrm{Re}\, z$ can only
decrease $|\sin(\pi(t - z))|$. -/
theorem abs_sin_pi_sub_re_le (t : ℝ) (z : ℂ) :
    |Real.sin (Real.pi * (t - z.re))| ≤ ‖Complex.sin (Real.pi * ((t : ℂ) - z))‖ := by
  have hsq : |Real.sin (Real.pi * (t - z.re))| ^ 2 ≤
      ‖Complex.sin (Real.pi * ((t : ℂ) - z))‖ ^ 2 := by
    rw [sq_abs, norm_sin_pi_sub_complex_sq]
    linarith [sq_nonneg (Real.sinh (Real.pi * z.im))]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

private noncomputable def trigLaurentPoly (n : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) : ℂ[X] :=
  C (a₀ : ℂ) * X ^ n + ∑ j ∈ Finset.Icc 1 n,
    (C (((b j : ℂ) - I * (a j : ℂ)) / 2) * X ^ (n + j) +
      C (((b j : ℂ) + I * (a j : ℂ)) / 2) * X ^ (n - j))

private theorem coeff_trigLaurentPoly (n : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    (trigLaurentPoly n a₀ a b).coeff k =
      if k = n then (a₀ : ℂ)
      else if n < k ∧ k ≤ 2 * n then ((b (k - n) : ℂ) - I * (a (k - n) : ℂ)) / 2
      else if k < n then ((b (n - k) : ℂ) + I * (a (n - k) : ℂ)) / 2
      else 0 := by
  classical
  have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → ℂ[X]),
      (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]
  rw [trigLaurentPoly, coeff_add, coeff_C_mul_X_pow, hcoeff_sum]
  have hsum : ∑ j ∈ Finset.Icc 1 n,
      (C (((b j : ℂ) - I * (a j : ℂ)) / 2) * X ^ (n + j) +
        C (((b j : ℂ) + I * (a j : ℂ)) / 2) * X ^ (n - j)).coeff k =
      if k = n then 0
      else if n < k ∧ k ≤ 2 * n then ((b (k - n) : ℂ) - I * (a (k - n) : ℂ)) / 2
      else if k < n then ((b (n - k) : ℂ) + I * (a (n - k) : ℂ)) / 2
      else 0 := by
    simp only [coeff_add, coeff_C_mul_X_pow]
    rw [Finset.sum_add_distrib]
    have hs1 : ∑ j ∈ Finset.Icc 1 n,
        (if k = n + j then ((b j : ℂ) - I * (a j : ℂ)) / 2 else 0) =
        if n < k ∧ k ≤ 2 * n then ((b (k - n) : ℂ) - I * (a (k - n) : ℂ)) / 2 else 0 := by
      split_ifs with hk
      · rw [Finset.sum_eq_single (k - n)]
        · exact ite_eq_left (by omega)
        · intro j _ hne; exact ite_eq_right (by omega)
        · intro hmem; exfalso; apply hmem; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        have := Finset.mem_Icc.mp hj
        exact ite_eq_right (by omega)
    have hs2 : ∑ j ∈ Finset.Icc 1 n,
        (if k = n - j then ((b j : ℂ) + I * (a j : ℂ)) / 2 else 0) =
        if k < n then ((b (n - k) : ℂ) + I * (a (n - k) : ℂ)) / 2 else 0 := by
      split_ifs with hk
      · rw [Finset.sum_eq_single (n - k)]
        · exact ite_eq_left (by omega)
        · intro j hj hne
          have := Finset.mem_Icc.mp hj
          exact ite_eq_right (by omega)
        · intro hmem; exfalso; apply hmem; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        have := Finset.mem_Icc.mp hj
        exact ite_eq_right (by omega)
    rw [hs1, hs2]
    by_cases hkn : k = n
    · simp [hkn]
    · by_cases hk1 : n < k ∧ k ≤ 2 * n
      · simp [hkn, hk1, show ¬ k < n by omega]
      · by_cases hk2 : k < n
        · simp [hkn, hk1, hk2]
        · simp [hkn, hk1, hk2]
  rw [hsum]
  split_ifs <;> simp

private theorem natDegree_trigLaurentPoly {n : ℕ} (hn : 1 ≤ n) (a₀ : ℝ) (a b : ℕ → ℝ)
    (hab : a n ^ 2 + b n ^ 2 ≠ 0) :
    (trigLaurentPoly n a₀ a b).natDegree = 2 * n := by
  have hc2n : (trigLaurentPoly n a₀ a b).coeff (2 * n) =
      ((b n : ℂ) - I * (a n : ℂ)) / 2 := by
    rw [coeff_trigLaurentPoly]
    split_ifs <;> try omega
    simp [show 2 * n - n = n by omega]
  have hne : (trigLaurentPoly n a₀ a b).coeff (2 * n) ≠ 0 := by
    rw [hc2n]
    intro h0
    have hre := congrArg Complex.re (mul_eq_zero_of_left h0 2)
    have him := congrArg Complex.im (mul_eq_zero_of_left h0 2)
    simp at hre him
    have : b n = 0 := by linarith
    have : a n = 0 := by linarith
    apply hab; nlinarith
  refine le_antisymm ?_ (le_natDegree_of_ne_zero hne)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_trigLaurentPoly]
  split_ifs <;> try omega
  rfl

private theorem coeff_zero_trigLaurentPoly {n : ℕ} (hn : 1 ≤ n) (a₀ : ℝ) (a b : ℕ → ℝ)
    (hab : a n ^ 2 + b n ^ 2 ≠ 0) :
    (trigLaurentPoly n a₀ a b).coeff 0 ≠ 0 := by
  rw [coeff_trigLaurentPoly]
  split_ifs <;> try omega
  intro h0
  have hre := congrArg Complex.re (mul_eq_zero_of_left h0 2)
  have him := congrArg Complex.im (mul_eq_zero_of_left h0 2)
  simp only [Nat.sub_zero, div_mul_cancel₀ _ (two_ne_zero' ℂ), add_re, ofReal_re, mul_re, I_re,
    mul_zero, ofReal_im, I_im, zero_re, add_im, mul_im, zero_im] at hre him
  apply hab; nlinarith

private theorem reverse_trigLaurentPoly {n : ℕ} (hn : 1 ≤ n) (a₀ : ℝ) (a b : ℕ → ℝ)
    (hab : a n ^ 2 + b n ^ 2 ≠ 0) :
    (trigLaurentPoly n a₀ a b).reverse = (trigLaurentPoly n a₀ a b).map (starRingEnd ℂ) := by
  have hdeg := natDegree_trigLaurentPoly hn a₀ a b hab
  ext k
  rw [coeff_reverse, coeff_map, hdeg]
  by_cases hk : k ≤ 2 * n
  · rw [revAt_le hk, coeff_trigLaurentPoly, coeff_trigLaurentPoly]
    by_cases hkn : k = n
    · rw [hkn]
      simp [show 2 * n - n = n by omega]
    · by_cases hk1 : n < k ∧ k ≤ 2 * n
      · split_ifs <;> try omega
        have hsub : n - (2 * n - k) = k - n := by omega
        rw [hsub]
        simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      · by_cases hk2 : k < n
        · split_ifs <;> try omega
          have hsub : 2 * n - k - n = n - k := by omega
          rw [hsub]
          simp [map_div₀, map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          ring
        · omega
  · have hlt : 2 * n < k := Nat.lt_of_not_le hk
    rw [revAt_eq_self_of_lt hlt, coeff_eq_zero_of_natDegree_lt (hdeg ▸ hlt), map_zero]

private theorem eval_trigLaurentPoly_exp (n : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    (trigLaurentPoly n a₀ a b).eval (Complex.exp (2 * Real.pi * I * t)) =
      Complex.exp (2 * Real.pi * I * n * t) * (realTrigPoly n a₀ a b t : ℂ) := by
  set w : ℂ := Complex.exp (2 * Real.pi * I * t)
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hwn : w ^ n = Complex.exp (2 * Real.pi * I * n * t) := by
    dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hwj (j : ℕ) (hj : j ≤ n) :
      w ^ (n + j) = Complex.exp (2 * Real.pi * I * n * t) * Complex.exp (2 * Real.pi * I * j * t) ∧
      w ^ (n - j) = Complex.exp (2 * Real.pi * I * n * t) *
        Complex.exp (-(2 * Real.pi * I * j * t)) := by
    have hp : Complex.exp (2 * Real.pi * I * j * t) = w ^ j := by
      dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; ring
    have hm : Complex.exp (-(2 * Real.pi * I * j * t)) = w⁻¹ ^ j := by
      rw [Complex.exp_neg, hp, inv_pow]
    refine ⟨by rw [pow_add, hwn, hp], ?_⟩
    rw [hm, ← hwn, show w ^ n * w⁻¹ ^ j = w ^ (n - j) * (w ^ j * w⁻¹ ^ j) by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj], ← mul_pow,
      mul_inv_cancel₀ hw_ne, one_pow, mul_one]
  have heval_sum : ∀ (s : Finset ℕ) (f : ℕ → ℂ[X]),
      (∑ j ∈ s, f j).eval w = ∑ j ∈ s, (f j).eval w := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]
  rw [trigLaurentPoly, eval_add, eval_mul, eval_C, eval_pow, eval_X, hwn, heval_sum]
  rw [realTrigPoly_apply, Complex.ofReal_add, Complex.ofReal_sum, mul_add, Finset.mul_sum]
  congr 1
  · ring
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := (Finset.mem_Icc.mp hj).2
  obtain ⟨hp, hm⟩ := hwj j hj_le
  rw [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_mul, eval_C, eval_pow, eval_X, hp, hm]
  let θr : ℝ := 2 * Real.pi * j * t
  have hθp : (2 * (Real.pi : ℂ) * I * (j : ℂ) * (t : ℂ)) = (θr : ℂ) * I := by
    dsimp [θr]; push_cast; ring
  have hexp_p : Complex.exp (2 * Real.pi * I * j * t) =
      (Real.cos θr : ℂ) + (Real.sin θr : ℂ) * I := by
    rw [hθp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp_m : Complex.exp (-(2 * Real.pi * I * j * t)) =
      (Real.cos θr : ℂ) - (Real.sin θr : ℂ) * I := by
    rw [hθp, show -((θr : ℂ) * I) = (-(θr : ℂ)) * I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [hexp_p, hexp_m, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
  change (((b j : ℂ) - I * (a j : ℂ)) / 2) *
      (Complex.exp (2 * Real.pi * I * n * t) * ((Real.cos θr : ℂ) + (Real.sin θr : ℂ) * I)) +
      (((b j : ℂ) + I * (a j : ℂ)) / 2) *
      (Complex.exp (2 * Real.pi * I * n * t) * ((Real.cos θr : ℂ) - (Real.sin θr : ℂ) * I)) =
      Complex.exp (2 * Real.pi * I * n * t) *
        ((a j : ℂ) * (Real.sin θr : ℂ) + (b j : ℂ) * (Real.cos θr : ℂ))
  linear_combination
    -((a j : ℂ) * (Real.sin θr : ℂ) * Complex.exp (2 * Real.pi * I * n * t)) * Complex.I_sq

private theorem sin_pi_sub_eq_exp_mul (t z : ℂ) :
    Complex.sin (Real.pi * (t - z)) =
      (2 * I)⁻¹ * Complex.exp (-I * Real.pi * t) * Complex.exp (-I * Real.pi * z) *
        (Complex.exp (2 * Real.pi * I * t) - Complex.exp (2 * Real.pi * I * z)) := by
  have hterm1 : Complex.exp (-I * Real.pi * t) * Complex.exp (-I * Real.pi * z) *
      Complex.exp (2 * Real.pi * I * t) = Complex.exp (Real.pi * (t - z) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hterm2 : Complex.exp (-I * Real.pi * t) * Complex.exp (-I * Real.pi * z) *
      Complex.exp (2 * Real.pi * I * z) = Complex.exp (-(Real.pi * (t - z) * I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [Complex.sin, mul_assoc ((2 * I)⁻¹) _ _, mul_assoc ((2 * I)⁻¹) _ _,
    mul_sub (Complex.exp (-I * Real.pi * t) * Complex.exp (-I * Real.pi * z)), hterm1, hterm2]
  have hI : I ^ 2 = -1 := Complex.I_sq
  field_simp [two_ne_zero' ℂ, I_ne_zero]
  linear_combination
    (Complex.exp (-(Real.pi * (t - z) * I)) - Complex.exp (Real.pi * (t - z) * I)) * hI

private theorem roots_reverse_of_coeff_zero_ne {p : ℂ[X]} (hp0 : p.coeff 0 ≠ 0) :
    p.reverse.roots = p.roots.map fun w ↦ w⁻¹ := by
  have hp_ne : p ≠ 0 := fun h ↦ hp0 (by simp [h])
  have hroots : p.roots.card = p.natDegree :=
    (Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm
  have hp_eq : C p.leadingCoeff * (p.roots.map fun w ↦ X - C w).prod = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
  have hw_ne : ∀ w ∈ p.roots, w ≠ 0 := fun w hw h0 ↦ by
    subst h0
    exact hp0 (by simpa [coeff_zero_eq_eval_zero] using (mem_roots hp_ne).mp hw)
  have hrev_lin (w : ℂ) (hw : w ≠ 0) : (X - C w).reverse = C (-w) * (X - C w⁻¹) := by
    have hdeg1 : (X - C w).natDegree = 1 := natDegree_X_sub_C w
    ext k
    rw [coeff_reverse, hdeg1, coeff_C_mul]
    rcases k with _ | _ | k
    · simp [revAt_le, hw]
    · simp [revAt_le]
    · rw [revAt_eq_self_of_lt (by omega : 1 < k + 2)]
      simp [coeff_X]
  have hrev_prod_aux : ∀ s : Multiset ℂ, (∀ w ∈ s, w ≠ 0) →
      (s.map fun w ↦ X - C w).prod.reverse =
        C ((-1) ^ s.card * s.prod) * (s.map fun w ↦ X - C w⁻¹).prod := by
    intro s hs
    induction s using Multiset.induction with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero, mul_one]
      rw [← C_1, reverse_C]
    | @cons w s ih =>
      have hw0 : w ≠ 0 := hs w (Multiset.mem_cons_self w s)
      have hws : ∀ u ∈ s, u ≠ 0 := fun u hu ↦ hs u (Multiset.mem_cons_of_mem hu)
      rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, hrev_lin w hw0, ih hws,
        Multiset.card_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ']
      simp only [map_mul, map_pow, map_neg, map_one]
      ring
  have hrev_prod := hrev_prod_aux p.roots hw_ne
  have hrev_p :
      p.reverse = C (p.leadingCoeff * ((-1) ^ p.roots.card * p.roots.prod)) *
        (p.roots.map fun w ↦ X - C w⁻¹).prod := by
    conv_lhs => rw [← hp_eq]
    rw [reverse_mul_of_domain, reverse_C, hrev_prod, ← mul_assoc, ← map_mul]
  have hc_ne : p.leadingCoeff * ((-1) ^ p.roots.card * p.roots.prod) ≠ 0 := by
    refine mul_ne_zero (leadingCoeff_ne_zero.mpr hp_ne) (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Multiset.prod_ne_zero ?_))
    intro h0
    exact hw_ne 0 h0 rfl
  have hm : (p.roots.map fun w ↦ X - C w⁻¹) = ((p.roots.map (·⁻¹)).map fun a ↦ X - C a) := by
    rw [Multiset.map_map]; rfl
  rw [hrev_p, roots_C_mul _ hc_ne, hm, roots_multiset_prod_X_sub_C]

private theorem inv_conj_mem_and_count {p : ℂ[X]} (hp0 : p.coeff 0 ≠ 0)
    (hrev : p.reverse = p.map (starRingEnd ℂ)) :
    p.roots.map (fun w ↦ (star w)⁻¹) = p.roots := by
  have hroots : p.roots.card = p.natDegree :=
    (Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm
  have h1 : p.reverse.roots = p.roots.map fun w ↦ w⁻¹ := roots_reverse_of_coeff_zero_ne hp0
  have h2 : (p.map (starRingEnd ℂ)).roots = p.roots.map (starRingEnd ℂ) :=
    (roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective hroots).symm
  rw [hrev, h2] at h1
  have hmap := congrArg (Multiset.map (starRingEnd ℂ)) h1
  simp only [Multiset.map_map, Function.comp_def, RingHomCompTriple.comp_apply,
    RingHom.id_apply, Multiset.map_id'] at hmap
  conv_rhs => rw [hmap]
  refine Multiset.map_congr rfl fun w _ ↦ ?_
  exact (map_inv₀ (starRingEnd ℂ) w).symm

private noncomputable def unitRootLift (w : ℂ) : ℝ :=
  Complex.arg w / (2 * Real.pi)

private theorem exp_two_pi_I_unitRootLift {w : ℂ} (hw : ‖w‖ = 1) :
    Complex.exp (2 * Real.pi * I * (unitRootLift w : ℂ)) = w := by
  have hmul : (2 * (Real.pi : ℂ) * I * (unitRootLift w : ℂ)) = (Complex.arg w : ℂ) * I := by
    dsimp [unitRootLift]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast; field_simp
  rw [hmul]
  have h := Complex.norm_mul_exp_arg_mul_I w
  rw [hw] at h
  simpa using h

private noncomputable def upperRootLift (w : ℂ) : ℂ :=
  Complex.log w / (2 * Real.pi * I)

private theorem exp_two_pi_I_upperRootLift {w : ℂ} (hw : w ≠ 0) :
    Complex.exp (2 * Real.pi * I * upperRootLift w) = w := by
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [upperRootLift, mul_div_cancel₀ _ hpi, Complex.exp_log hw]

private theorem exp_two_pi_I_conj_upperRootLift {w : ℂ} (hw : w ≠ 0) :
    Complex.exp (2 * Real.pi * I * star (upperRootLift w)) = (star w)⁻¹ := by
  have h1 : 2 * (Real.pi : ℂ) * I * star (upperRootLift w) =
      -(starRingEnd ℂ (2 * (Real.pi : ℂ) * I * upperRootLift w)) := by
    simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [h1, Complex.exp_neg, Complex.exp_conj, exp_two_pi_I_upperRootLift hw]
  rfl

private theorem im_upperRootLift_pos {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) :
    0 < (upperRootLift w).im := by
  set c : ℝ := -1 / (2 * Real.pi)
  have hdiv : upperRootLift w = Complex.log w * ((c : ℂ) * I) := by
    dsimp [upperRootLift, c]
    have hI : I ^ 2 = -1 := Complex.I_sq
    push_cast
    field_simp [Real.pi_ne_zero, I_ne_zero]
    rw [hI]; ring
  rw [hdiv, Complex.mul_im]
  have hcre : ((c : ℂ) * I).re = 0 := by simp [Complex.mul_re]
  have hcim : ((c : ℂ) * I).im = c := by simp [Complex.mul_im]
  rw [hcre, hcim, Complex.log_re, mul_zero, add_zero]
  have hneg : Real.log ‖w‖ < 0 := Real.log_neg (norm_pos_iff.mpr hw0) hw1
  have hc_neg : c < 0 := by
    dsimp [c]
    have hpi : 0 < 2 * Real.pi := by positivity
    exact div_neg_of_neg_of_pos (by norm_num) hpi
  exact mul_pos_of_neg_of_neg hneg hc_neg

private theorem prod_fin_eq_multiset_prod {α β : Type*} [CommMonoid β]
    (s : Multiset α) (f : α → β) :
    (∏ i : Fin s.card, f (s.toList.get (Fin.cast s.length_toList.symm i))) =
      (s.map f).prod := by
  have hlist : List.ofFn (fun i : Fin s.toList.length ↦ f (s.toList.get i)) = s.toList.map f := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
  conv_rhs => rw [← Multiset.coe_toList s, Multiset.map_coe, Multiset.prod_coe, ← hlist,
    List.prod_ofFn]
  rw [← Equiv.prod_comp (finCongr s.length_toList)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rfl

private theorem multiset_prod_sin_pi_sub (Z : Multiset ℂ) (t : ℂ) :
    (Z.map fun z ↦ Complex.sin (Real.pi * (t - z))).prod =
      ((2 * I)⁻¹ ^ Z.card * Complex.exp (-I * Real.pi * t * Z.card) *
        Complex.exp (-I * Real.pi * Z.sum)) *
        (Z.map fun z ↦
          Complex.exp (2 * Real.pi * I * t) - Complex.exp (2 * Real.pi * I * z)).prod := by
  induction Z using Multiset.induction with
  | empty => simp
  | @cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, ih,
      Multiset.card_cons, Multiset.sum_cons, sin_pi_sub_eq_exp_mul]
    rw [pow_succ', Nat.cast_succ]
    have h1 : Complex.exp (-I * Real.pi * t * ((s.card : ℂ) + 1)) =
        Complex.exp (-I * Real.pi * t) * Complex.exp (-I * Real.pi * t * s.card) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (-I * Real.pi * (z + s.sum)) =
        Complex.exp (-I * Real.pi * z) * Complex.exp (-I * Real.pi * s.sum) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [h1, h2]
    ring

/-- **Conjugate-pair real factorization of a trigonometric polynomial**: any degree-$n$ real
trigonometric polynomial $T(t) = a_0 + \sum_{j=1}^n (a_j \sin(2\pi j t) + b_j \cos(2\pi j t))$ with
$n \ge 1$ and $a_n^2 + b_n^2 \ne 0$ factors over $\mathbb{R}$ as
$$T(t) = c_0 \prod_{i=1}^k \sin(\pi(t - r_i)) \prod_{i=1}^m |\sin(\pi(t - u_i))|^2$$
with $c_0 \ne 0$, $r_i \in \mathbb{R}$, $\mathrm{Im}\, u_i > 0$, and $k + 2m = 2n$. -/
theorem realTrigPoly_conjugatePairFactorization {n : ℕ} (hn : 1 ≤ n) (a₀ : ℝ) (a b : ℕ → ℝ)
    (hab : a n ^ 2 + b n ^ 2 ≠ 0) :
    ∃ (c₀ : ℝ) (k m : ℕ) (r : Fin k → ℝ) (u : Fin m → ℂ),
      c₀ ≠ 0 ∧ k + 2 * m = 2 * n ∧ (∀ i, 0 < (u i).im) ∧
      ∀ t : ℝ, realTrigPoly n a₀ a b t =
        c₀ * (∏ i : Fin k, Real.sin (Real.pi * (t - r i))) *
          ∏ i : Fin m, ‖Complex.sin (Real.pi * ((t : ℂ) - u i))‖ ^ 2 := by
  classical
  let P := trigLaurentPoly n a₀ a b
  have hdeg : P.natDegree = 2 * n := natDegree_trigLaurentPoly hn a₀ a b hab
  have hp0 : P.coeff 0 ≠ 0 := coeff_zero_trigLaurentPoly hn a₀ a b hab
  have hp_ne : P ≠ 0 := fun h ↦ hp0 (by simp [h])
  have hrev := reverse_trigLaurentPoly hn a₀ a b hab
  have hinv := inv_conj_mem_and_count hp0 hrev
  have hroots_card : P.roots.card = 2 * n := by
    rw [← hdeg]; exact (Splits.natDegree_eq_card_roots (IsAlgClosed.splits P)).symm
  have hw_ne : ∀ w ∈ P.roots, w ≠ 0 := fun w hw h0 ↦ by
    subst h0
    exact hp0 (by simpa [coeff_zero_eq_eval_zero] using (mem_roots hp_ne).mp hw)
  let Seq := P.roots.filter fun w ↦ ‖w‖ = 1
  let Slt := P.roots.filter fun w ↦ ‖w‖ < 1
  let Sgt := P.roots.filter fun w ↦ 1 < ‖w‖
  have hSgt_eq : Sgt = Slt.map (fun w ↦ (star w)⁻¹) := by
    dsimp [Sgt, Slt]
    conv_lhs => rw [← hinv]
    rw [Multiset.filter_map]
    congr 1
    refine Multiset.filter_congr fun w hw ↦ ?_
    have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr (hw_ne w hw)
    have hnorm_inv : ‖(star w)⁻¹‖ = ‖w‖⁻¹ := by rw [norm_inv, norm_star]
    rw [Function.comp_apply, hnorm_inv, one_lt_inv_iff₀]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hw0, h⟩⟩
  have hsplit : P.roots = Seq + Slt + Sgt := by
    ext w
    rw [Multiset.count_add, Multiset.count_add]
    simp only [Seq, Slt, Sgt, Multiset.count_filter]
    rcases lt_trichotomy ‖w‖ 1 with hlt | heq | hgt
    · simp [hlt, hlt.ne, hlt.not_gt]
    · simp [heq]
    · simp [hgt, hgt.ne', hgt.not_gt]
  let k := Seq.card
  let m := Slt.card
  have hkm : k + 2 * m = 2 * n := by
    have hc := congrArg Multiset.card hsplit
    rw [hroots_card, hSgt_eq, Multiset.card_add, Multiset.card_add, Multiset.card_map] at hc
    dsimp [k, m]; omega
  let r : Fin k → ℝ := fun i ↦
    (Seq.map unitRootLift).toList.get (Fin.cast (by simp [k]) i)
  let u : Fin m → ℂ := fun i ↦
    (Slt.map upperRootLift).toList.get (Fin.cast (by simp [m]) i)
  have hu_im : ∀ i : Fin m, 0 < (u i).im := fun i ↦ by
    have hmem : u i ∈ (Slt.map upperRootLift).toList := List.get_mem _ _
    rw [Multiset.mem_toList, Multiset.mem_map] at hmem
    obtain ⟨w, hw, hwu⟩ := hmem
    have hwm := Multiset.mem_filter.mp hw
    rw [← hwu]
    exact im_upperRootLift_pos (hw_ne w hwm.1) hwm.2
  let Z : Multiset ℂ :=
    Seq.map (fun w ↦ (unitRootLift w : ℂ)) + Slt.map upperRootLift +
      Slt.map (fun w ↦ starRingEnd ℂ (upperRootLift w))
  have hZ_card : Z.card = 2 * n := by
    dsimp [Z]
    rw [Multiset.card_add, Multiset.card_add, Multiset.card_map, Multiset.card_map,
      Multiset.card_map]
    omega
  have hZ_exp : Z.map (fun z ↦ Complex.exp (2 * Real.pi * I * z)) = P.roots := by
    dsimp [Z]
    rw [Multiset.map_add, Multiset.map_add, Multiset.map_map, Multiset.map_map, Multiset.map_map]
    rw [hsplit, hSgt_eq]
    congr 1
    · congr 1
      · refine (Multiset.map_congr rfl fun w hw ↦ ?_).trans (Multiset.map_id' Seq)
        exact exp_two_pi_I_unitRootLift (Multiset.mem_filter.mp hw).2
      · refine (Multiset.map_congr rfl fun w hw ↦ ?_).trans (Multiset.map_id' Slt)
        exact exp_two_pi_I_upperRootLift (hw_ne w (Multiset.mem_filter.mp hw).1)
    · refine Multiset.map_congr rfl fun w hw ↦ ?_
      exact exp_two_pi_I_conj_upperRootLift (hw_ne w (Multiset.mem_filter.mp hw).1)
  let κ : ℂ := ((2 * I)⁻¹ ^ (2 * n) * Complex.exp (-I * Real.pi * Z.sum)) / P.leadingCoeff
  have hκ_ne : κ ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero
      (mul_ne_zero two_ne_zero I_ne_zero))) (Complex.exp_ne_zero _))
      (leadingCoeff_ne_zero.mpr hp_ne)
  let R : ℝ → ℝ := fun t ↦
    (∏ i : Fin k, Real.sin (Real.pi * (t - r i))) *
      ∏ i : Fin m, ‖Complex.sin (Real.pi * ((t : ℂ) - u i))‖ ^ 2
  have hR_eq (t : ℝ) :
      (R t : ℂ) = (Z.map fun z ↦ Complex.sin (Real.pi * ((t : ℂ) - z))).prod := by
    dsimp [R, Z]
    rw [Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add]
    have hSeq : (Seq.map (fun w ↦ Complex.sin (Real.pi * ((t : ℂ) - (unitRootLift w : ℂ))))).prod =
        ∏ i : Fin k, (Real.sin (Real.pi * (t - r i)) : ℂ) := by
      have h1 : (Seq.map fun w ↦ Complex.sin (Real.pi * ((t : ℂ) - (unitRootLift w : ℂ)))) =
          (Seq.map unitRootLift).map fun x : ℝ ↦ Complex.sin (Real.pi * ((t : ℂ) - (x : ℂ))) := by
        rw [Multiset.map_map]; rfl
      rw [h1, ← prod_fin_eq_multiset_prod (Seq.map unitRootLift)]
      have hcard_k : (Seq.map unitRootLift).card = k := by simp [k]
      rw [← Equiv.prod_comp (finCongr hcard_k)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_sin]
      rfl
    have hSlt :
        ((Slt.map fun w ↦ Complex.sin (Real.pi * ((t : ℂ) - upperRootLift w))).prod *
          (Slt.map fun w ↦
            Complex.sin (Real.pi * ((t : ℂ) - starRingEnd ℂ (upperRootLift w)))).prod) =
        ∏ i : Fin m, (‖Complex.sin (Real.pi * ((t : ℂ) - u i))‖ ^ 2 : ℂ) := by
      have h1 : (Slt.map fun w ↦ Complex.sin (Real.pi * ((t : ℂ) - upperRootLift w))) =
          (Slt.map upperRootLift).map fun z ↦ Complex.sin (Real.pi * ((t : ℂ) - z)) := by
        rw [Multiset.map_map]; rfl
      have h2 : (Slt.map fun w ↦
            Complex.sin (Real.pi * ((t : ℂ) - starRingEnd ℂ (upperRootLift w)))) =
          (Slt.map upperRootLift).map fun z ↦
            Complex.sin (Real.pi * ((t : ℂ) - starRingEnd ℂ z)) := by
        rw [Multiset.map_map]; rfl
      rw [h1, h2, ← prod_fin_eq_multiset_prod (Slt.map upperRootLift),
        ← prod_fin_eq_multiset_prod (Slt.map upperRootLift), ← Finset.prod_mul_distrib]
      have hcard_m : (Slt.map upperRootLift).card = m := by simp [m]
      rw [← Equiv.prod_comp (finCongr hcard_m.symm)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hget : (Slt.map upperRootLift).toList.get
          (Fin.cast (Slt.map upperRootLift).length_toList.symm ((finCongr hcard_m.symm) i)) =
          u i := by
        dsimp [u]; congr 1
      rw [hget]
      have hconj : Complex.sin (Real.pi * ((t : ℂ) - starRingEnd ℂ (u i))) =
          starRingEnd ℂ (Complex.sin (Real.pi * ((t : ℂ) - u i))) := by
        rw [← Complex.sin_conj, map_mul, Complex.conj_ofReal, map_sub, Complex.conj_ofReal]
      rw [hconj, Complex.mul_conj']
    have hM1 : (Multiset.map (fun z ↦ Complex.sin (Real.pi * ((t : ℂ) - z)))
        (Seq.map fun w ↦ (unitRootLift w : ℂ))).prod =
        (Seq.map fun w ↦ Complex.sin (Real.pi * ((t : ℂ) - (unitRootLift w : ℂ)))).prod := by
      rw [Multiset.map_map]; rfl
    have hM2 : (Multiset.map (fun z ↦ Complex.sin (Real.pi * ((t : ℂ) - z)))
        (Slt.map upperRootLift)).prod =
        (Slt.map fun w ↦ Complex.sin (Real.pi * ((t : ℂ) - upperRootLift w))).prod := by
      rw [Multiset.map_map]; rfl
    have hM3 : (Multiset.map (fun z ↦ Complex.sin (Real.pi * ((t : ℂ) - z)))
        (Slt.map fun w ↦ starRingEnd ℂ (upperRootLift w))).prod =
        (Slt.map fun w ↦
          Complex.sin (Real.pi * ((t : ℂ) - starRingEnd ℂ (upperRootLift w)))).prod := by
      rw [Multiset.map_map]; rfl
    rw [hM1, hM2, hM3, hSeq, mul_assoc, hSlt, Complex.ofReal_mul, Complex.ofReal_prod,
      Complex.ofReal_prod]
    simp only [Complex.ofReal_pow]
  have hmain (t : ℝ) : (R t : ℂ) = κ * (realTrigPoly n a₀ a b t : ℂ) := by
    rw [hR_eq t, multiset_prod_sin_pi_sub, hZ_card]
    have hlin : (Z.map fun z ↦ Complex.exp (2 * Real.pi * I * (t : ℂ)) -
        Complex.exp (2 * Real.pi * I * z)).prod =
        (P.roots.map fun w ↦ Complex.exp (2 * Real.pi * I * (t : ℂ)) - w).prod := by
      rw [← hZ_exp, Multiset.map_map]; rfl
    have hpoly : P.eval (Complex.exp (2 * Real.pi * I * (t : ℂ))) =
        P.leadingCoeff *
          (P.roots.map fun w ↦ Complex.exp (2 * Real.pi * I * (t : ℂ)) - w).prod := by
      have hp_eq := C_leadingCoeff_mul_prod_multiset_X_sub_C
        (Splits.natDegree_eq_card_roots (IsAlgClosed.splits P)).symm
      conv_lhs => rw [← hp_eq]
      simp [eval_multiset_prod]
    have hlhs := eval_trigLaurentPoly_exp n a₀ a b t
    have hprod_eval : (P.roots.map fun w ↦ Complex.exp (2 * Real.pi * I * (t : ℂ)) - w).prod =
        Complex.exp (2 * Real.pi * I * n * t) * (realTrigPoly n a₀ a b t : ℂ) / P.leadingCoeff := by
      rw [← hlhs, hpoly, mul_div_cancel_left₀ _ (leadingCoeff_ne_zero.mpr hp_ne)]
    rw [hlin, hprod_eval]
    have hexp1 : Complex.exp (-I * Real.pi * (t : ℂ) * ((2 * n : ℕ) : ℂ)) *
        Complex.exp (2 * Real.pi * I * n * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have hz : -I * ↑Real.pi * ↑t * ↑(2 * n) + 2 * ↑Real.pi * I * ↑n * ↑t = 0 := by
        push_cast; ring
      rw [hz, Complex.exp_zero]
    dsimp [κ]
    calc ((2 * I)⁻¹ ^ (2 * n) * Complex.exp (-I * ↑Real.pi * ↑t * ↑(2 * n)) *
          Complex.exp (-I * ↑Real.pi * Z.sum)) *
          (Complex.exp (2 * ↑Real.pi * I * ↑n * ↑t) *
            (realTrigPoly n a₀ a b t : ℂ) / P.leadingCoeff)
        = ((2 * I)⁻¹ ^ (2 * n) * Complex.exp (-I * ↑Real.pi * Z.sum) / P.leadingCoeff) *
            (Complex.exp (-I * ↑Real.pi * ↑t * ↑(2 * n)) *
              Complex.exp (2 * ↑Real.pi * I * ↑n * ↑t)) *
            (realTrigPoly n a₀ a b t : ℂ) := by ring
      _ = ((2 * I)⁻¹ ^ (2 * n) * Complex.exp (-I * ↑Real.pi * Z.sum) / P.leadingCoeff) *
            (realTrigPoly n a₀ a b t : ℂ) := by rw [hexp1, mul_one]
  have hex_t₀ : ∃ t₀ : ℝ, R t₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hinj : Set.InjOn (fun t : ℝ ↦ Complex.exp (2 * Real.pi * I * t)) (Ico 0 1) := by
      intro t₁ ht₁ t₂ ht₂ heq
      rw [Complex.exp_eq_exp_iff_exists_int] at heq
      obtain ⟨j, hj⟩ := heq
      have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have hsub : ((t₁ - t₂ : ℝ) : ℂ) = ((j : ℝ) : ℂ) := by
        apply mul_left_cancel₀ h2piI
        push_cast
        linear_combination hj
      have hsub_real : t₁ - t₂ = (j : ℝ) := Complex.ofReal_injective hsub
      have hj_gt : (-1 : ℝ) < j := by linarith [ht₁.1, ht₂.2]
      have hj_lt : (j : ℝ) < 1 := by linarith [ht₁.2, ht₂.1]
      have hj_int : -1 < j ∧ j < 1 := ⟨by exact_mod_cast hj_gt, by exact_mod_cast hj_lt⟩
      have hj0 : j = 0 := by omega
      linarith [show (j : ℝ) = 0 by simp [hj0]]
    have hinf : ((fun t : ℝ ↦ Complex.exp (2 * Real.pi * I * t)) '' Ico 0 1).Infinite :=
      (Set.Ico_infinite (zero_lt_one)).image hinj
    obtain ⟨w₀, ⟨t₀, ht₀, rfl⟩, hw₀_not⟩ := hinf.exists_notMem_finset P.roots.toFinset
    have hR0 : (R t₀ : ℂ) = 0 := by rw [hnone t₀, Complex.ofReal_zero]
    rw [hmain t₀, mul_eq_zero] at hR0
    rcases hR0 with h0 | hT0
    · exact hκ_ne h0
    · apply hw₀_not
      rw [Multiset.mem_toFinset, mem_roots hp_ne, IsRoot, eval_trigLaurentPoly_exp, hT0, mul_zero]
  obtain ⟨t₀, ht₀⟩ := hex_t₀
  let c₀ : ℝ := realTrigPoly n a₀ a b t₀ / R t₀
  have hc₀_inv : κ⁻¹ = (c₀ : ℂ) := by
    have hm := hmain t₀
    have hc_mul : κ * (realTrigPoly n a₀ a b t₀ : ℂ) = (R t₀ : ℂ) := hm.symm
    have hR_ne : (R t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀
    have hT_ne : (realTrigPoly n a₀ a b t₀ : ℂ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hc_mul; exact hR_ne hc_mul.symm
    dsimp [c₀]
    rw [Complex.ofReal_div]
    field_simp [hκ_ne, hR_ne, hT_ne]
    exact hc_mul.symm
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    rw [h0, Complex.ofReal_zero] at hc₀_inv
    exact inv_ne_zero hκ_ne hc₀_inv
  refine ⟨c₀, k, m, r, u, hc₀_ne, hkm, hu_im, fun t ↦ ?_⟩
  apply Complex.ofReal_injective
  have hc_mul : (realTrigPoly n a₀ a b t : ℂ) = κ⁻¹ * (R t : ℂ) := by
    rw [hmain t, ← mul_assoc, inv_mul_cancel₀ hκ_ne, one_mul]
  rw [hc_mul, hc₀_inv, ← Complex.ofReal_mul]
  congr 1
  dsimp [R]
  ring

/-- **Complex root factorization of a trigonometric polynomial** (Section 2.1, equation (2)):
for $n \ge 1$ and $a_n^2 + b_n^2 \ne 0$, there exist $c_0 \in \mathbb{R} \setminus \{0\}$ and
$z_1, \dots, z_{2n} \in \mathbb{C}$ whose nonreal entries occur in conjugate pairs such that
$$T(t) = c_0 \prod_{j=1}^{2n} \sin\bigl(\pi(t - z_j)\bigr) \qquad (t \in \mathbb{R}).$$ -/
theorem realTrigPoly_rootFactorization {n : ℕ} (hn : 1 ≤ n) (a₀ : ℝ) (a b : ℕ → ℝ)
    (hab : a n ^ 2 + b n ^ 2 ≠ 0) :
    ∃ (c₀ : ℝ) (z : Fin (2 * n) → ℂ),
      c₀ ≠ 0 ∧
      (∀ w : ℂ, w.im ≠ 0 →
        (Multiset.ofList (List.ofFn z)).count (star w) =
          (Multiset.ofList (List.ofFn z)).count w) ∧
      ∀ t : ℝ, (realTrigPoly n a₀ a b t : ℂ) =
        (c₀ : ℂ) * ∏ j : Fin (2 * n), Complex.sin (Real.pi * ((t : ℂ) - z j)) := by
  obtain ⟨c₀, k, m, r, u, hc₀_ne, hkm, hu_im, hfac⟩ :=
    realTrigPoly_conjugatePairFactorization hn a₀ a b hab
  let zAux : Fin (k + (m + m)) → ℂ :=
    Fin.append (fun i ↦ (r i : ℂ)) (Fin.append u (fun i ↦ star (u i)))
  have hlen : k + (m + m) = 2 * n := by omega
  let z : Fin (2 * n) → ℂ := fun j ↦ zAux (Fin.cast hlen.symm j)
  have hcount : ∀ w : ℂ, w.im ≠ 0 →
      (Multiset.ofList (List.ofFn z)).count (star w) =
        (Multiset.ofList (List.ofFn z)).count w := by
    intro w hw
    have hperm : Multiset.ofList (List.ofFn z) =
        Multiset.ofList (List.ofFn fun i : Fin k ↦ (r i : ℂ)) +
          Multiset.ofList (List.ofFn u) +
          Multiset.ofList (List.ofFn fun i : Fin m ↦ star (u i)) := by
      have hlist : List.ofFn z = List.ofFn zAux := by
        refine List.ext_getElem (by simp [hlen]) fun i h1 h2 ↦ ?_
        simp [z]
      rw [hlist]
      dsimp [zAux]
      rw [List.ofFn_fin_append, List.ofFn_fin_append]
      simp only [List.append_assoc]
    rw [hperm, Multiset.count_add, Multiset.count_add, Multiset.count_add, Multiset.count_add]
    have hreal_zero (v : ℂ) (hv : v.im ≠ 0) :
        (Multiset.ofList (List.ofFn fun i : Fin k ↦ (r i : ℂ))).count v = 0 := by
      rw [Multiset.count_eq_zero, Multiset.mem_coe, List.mem_ofFn]
      rintro ⟨i, hi⟩
      apply hv; rw [← hi]; simp
    have hsw : (star w).im ≠ 0 := by
      change (starRingEnd ℂ w).im ≠ 0
      simpa [Complex.conj_im] using neg_ne_zero.mpr hw
    rw [hreal_zero (star w) hsw, hreal_zero w hw, zero_add, zero_add]
    have hmap : Multiset.ofList (List.ofFn fun i : Fin m ↦ star (u i)) =
        (Multiset.ofList (List.ofFn u)).map star := by
      have : List.ofFn (fun i : Fin m ↦ star (u i)) = (List.ofFn u).map star := by
        simp [Function.comp_def]
      rw [this, Multiset.map_coe]
    rw [hmap]
    have hstar_count (v : ℂ) :
        ((Multiset.ofList (List.ofFn u)).map star).count (star v) =
          (Multiset.ofList (List.ofFn u)).count v := by
      rw [Multiset.count_map_eq_count' _ _ star_injective]
    have h1 := hstar_count w
    have h2 := hstar_count (star w)
    rw [star_star] at h2
    omega
  refine ⟨c₀, z, hc₀_ne, hcount, fun t ↦ ?_⟩
  have hprod : ∏ j : Fin (2 * n), Complex.sin (Real.pi * ((t : ℂ) - z j)) =
      (∏ i : Fin k, (Real.sin (Real.pi * (t - r i)) : ℂ)) *
        ∏ i : Fin m, (‖Complex.sin (Real.pi * ((t : ℂ) - u i))‖ ^ 2 : ℂ) := by
    rw [← Equiv.prod_comp (finCongr hlen)]
    have hcast : ∀ i : Fin (k + (m + m)), z (finCongr hlen i) = zAux i := fun i ↦ by
      simp [z]
    simp_rw [hcast, zAux, Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Fin.append_left]
      rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
    · simp_rw [Fin.append_right]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Fin.append_left]
      change Complex.sin (Real.pi * ((t : ℂ) - u i)) *
          Complex.sin (Real.pi * ((t : ℂ) - starRingEnd ℂ (u i))) = _
      have hconj : Complex.sin (Real.pi * ((t : ℂ) - starRingEnd ℂ (u i))) =
          starRingEnd ℂ (Complex.sin (Real.pi * ((t : ℂ) - u i))) := by
        rw [← Complex.sin_conj, map_mul, Complex.conj_ofReal, map_sub, Complex.conj_ofReal]
      rw [hconj, Complex.mul_conj']
  rw [hfac t, hprod]
  push_cast
  ring

/-! ### Generalized trigonometric polynomials (GTPs) -/

/-- A generalized trigonometric polynomial (GTP) of degree $n$:
$$T(\mathbf{z}, t) = c_0 \prod_{j=1}^n \lvert \sin\pi(t - z_j) \rvert^{\nu_j}.$$ -/
def genTrigPoly {n : ℕ} (c₀ : ℝ) (ν : Fin n → ℝ) (z : Fin n → ℂ) (t : ℝ) : ℝ :=
  c₀ * ∏ j : Fin n, ‖Complex.sin (Real.pi * ((t : ℂ) - z j))‖ ^ (ν j)

/-- Definitional formula for `genTrigPoly`. -/
theorem genTrigPoly_def {n : ℕ} (c₀ : ℝ) (ν : Fin n → ℝ) (z : Fin n → ℂ) (t : ℝ) :
    genTrigPoly c₀ ν z t =
      c₀ * ∏ j : Fin n, ‖Complex.sin (Real.pi * ((t : ℂ) - z j))‖ ^ (ν j) := rfl

/-- Evaluation formula for `genTrigPoly`. -/
@[simp, grind =]
theorem genTrigPoly_apply {n : ℕ} (c₀ : ℝ) (ν : Fin n → ℝ) (z : Fin n → ℂ) (t : ℝ) :
    genTrigPoly c₀ ν z t =
      c₀ * ∏ j : Fin n, ‖Complex.sin (Real.pi * ((t : ℂ) - z j))‖ ^ (ν j) := rfl

/-- Monic generalized trigonometric polynomial ($c_0 = 1$). -/
def monicGenTrigPoly {n : ℕ} (ν : Fin n → ℝ) (z : Fin n → ℂ) (t : ℝ) : ℝ :=
  genTrigPoly 1 ν z t

/-- Definitional formula for `monicGenTrigPoly`. -/
theorem monicGenTrigPoly_def {n : ℕ} (ν : Fin n → ℝ) (z : Fin n → ℂ) (t : ℝ) :
    monicGenTrigPoly ν z t =
      ∏ j : Fin n, ‖Complex.sin (Real.pi * ((t : ℂ) - z j))‖ ^ (ν j) := by
  simp [monicGenTrigPoly, genTrigPoly]

/-- Evaluation formula for `monicGenTrigPoly`. -/
@[simp, grind =]
theorem monicGenTrigPoly_apply {n : ℕ} (ν : Fin n → ℝ) (z : Fin n → ℂ) (t : ℝ) :
    monicGenTrigPoly ν z t =
      ∏ j : Fin n, ‖Complex.sin (Real.pi * ((t : ℂ) - z j))‖ ^ (ν j) :=
  monicGenTrigPoly_def ν z t

/-- Membership in the family $\mathcal{T}_n$ of generalized trigonometric polynomials with
$c_0 > 0$ and $\nu_1, \dots, \nu_n > 0$. -/
def IsGenTrigPoly (n : ℕ) (T : ℝ → ℝ) : Prop :=
  ∃ (c₀ : ℝ) (ν : Fin n → ℝ) (z : Fin n → ℂ),
    0 < c₀ ∧ (∀ j, 0 < ν j) ∧ T = genTrigPoly c₀ ν z

/-- Unfolding lemma for `IsGenTrigPoly`. -/
theorem isGenTrigPoly_def (n : ℕ) (T : ℝ → ℝ) :
    IsGenTrigPoly n T ↔
      ∃ (c₀ : ℝ) (ν : Fin n → ℝ) (z : Fin n → ℂ),
        0 < c₀ ∧ (∀ j, 0 < ν j) ∧ T = genTrigPoly c₀ ν z := Iff.rfl

/-- Every `genTrigPoly` is $1$-periodic on $\mathbb{R}$. -/
theorem genTrigPoly_periodic {n : ℕ} (c₀ : ℝ) (ν : Fin n → ℝ) (z : Fin n → ℂ) :
    Function.Periodic (genTrigPoly c₀ ν z) 1 := by
  intro t
  simp only [genTrigPoly_apply]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have harg : (Real.pi : ℂ) * (((t + 1 : ℝ) : ℂ) - z j) =
      (Real.pi : ℂ) * ((t : ℂ) - z j) + Real.pi := by
    push_cast; ring
  rw [harg, Complex.sin_add_pi, norm_neg]

/-- Nonnegativity of `genTrigPoly` when $c_0 \ge 0$. -/
theorem genTrigPoly_nonneg {n : ℕ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (ν : Fin n → ℝ)
    (z : Fin n → ℂ) (t : ℝ) :
    0 ≤ genTrigPoly c₀ ν z t := by
  rw [genTrigPoly_apply]
  exact mul_nonneg hc₀ (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)

/-- For real nodes $x \in \mathbb{R}^n$, `monicGenTrigPoly` evaluates to
$\prod_{j=1}^n \lvert \sin\pi(t - x_j) \rvert^{\nu_j}$. -/
theorem monicGenTrigPoly_ofReal {n : ℕ} (ν : Fin n → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) t =
      ∏ j : Fin n, |Real.sin (Real.pi * (t - x j))| ^ (ν j) := by
  rw [monicGenTrigPoly_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.norm_real,
    Real.norm_eq_abs]

/-- **$\mathbb{C}^n \to \mathbb{R}^n$ reduction**: replacing complex nodes $z_j$ by their real
parts $\mathrm{Re}\, z_j$ decreases `genTrigPoly` pointwise whenever $c_0 \ge 0$ and $\nu_j > 0$. -/
theorem genTrigPoly_le_re {n : ℕ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {ν : Fin n → ℝ}
    (hν : ∀ j, 0 < ν j) (z : Fin n → ℂ) (t : ℝ) :
    genTrigPoly c₀ ν (fun j ↦ ((z j).re : ℂ)) t ≤ genTrigPoly c₀ ν z t := by
  simp only [genTrigPoly_apply]
  refine mul_le_mul_of_nonneg_left ?_ hc₀
  refine Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun j _ ↦ ?_
  rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.norm_real,
    Real.norm_eq_abs]
  exact Real.rpow_le_rpow (abs_nonneg _) (abs_sin_pi_sub_re_le t (z j)) (hν j).le

/-- The modulus $|T(t)|$ of any degree-$n$ ($n \ge 1$) real trigonometric polynomial with
$a_n^2 + b_n^2 \ne 0$ belongs to the generalized trigonometric polynomial class
$\mathcal{T}_{2n}$. -/
theorem abs_realTrigPoly_isGenTrigPoly {n : ℕ} (hn : 1 ≤ n) (a₀ : ℝ) (a b : ℕ → ℝ)
    (hab : a n ^ 2 + b n ^ 2 ≠ 0) :
    IsGenTrigPoly (2 * n) (fun t ↦ |realTrigPoly n a₀ a b t|) := by
  obtain ⟨c₀, z, hc₀_ne, _, hfac⟩ := realTrigPoly_rootFactorization hn a₀ a b hab
  refine ⟨|c₀|, fun _ ↦ 1, z, abs_pos.mpr hc₀_ne, fun _ ↦ one_pos, ?_⟩
  ext t
  rw [genTrigPoly_apply]
  have hnorm : ‖(realTrigPoly n a₀ a b t : ℂ)‖ = |realTrigPoly n a₀ a b t| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [← hnorm, hfac t, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_one]

/-! ### Weighted sup norms and log-sine reformulation -/

/-- Weighted supremum norm $\|f\|_w = \sup_{t \in \mathbb{R}} w(t) |f(t)|$. -/
def weightedSupNorm (w f : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun t : ℝ ↦ w t * |f t|)

/-- Definitional formula for `weightedSupNorm`. -/
theorem weightedSupNorm_def (w f : ℝ → ℝ) :
    weightedSupNorm w f = sSup (Set.range fun t : ℝ ↦ w t * |f t|) := rfl

/-- Boundedness above of $t \mapsto w(t) |\mathrm{monicGenTrigPoly}\, \nu\, z\, t|$ on
$\mathbb{R}$ when $w$ is bounded above and $\nu_j > 0$. -/
theorem bddAbove_weighted_monicGenTrigPoly {n : ℕ} {w : ℝ → ℝ}
    (hw_bdd : ∃ B : ℝ, ∀ t, w t ≤ B)
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j) (z : Fin n → ℂ) :
    BddAbove (Set.range fun t : ℝ ↦ w t * |monicGenTrigPoly ν z t|) := by
  obtain ⟨B, hB⟩ := hw_bdd
  let M : ℝ := ∏ j : Fin n, Real.cosh (Real.pi * (z j).im) ^ (ν j)
  have hM : 0 ≤ M := Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (Real.cosh_pos _).le _
  refine ⟨max B 0 * M, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hT_nonneg : 0 ≤ monicGenTrigPoly ν z t :=
    genTrigPoly_nonneg zero_le_one ν z t
  have hT_le : |monicGenTrigPoly ν z t| ≤ M := by
    rw [abs_of_nonneg hT_nonneg, monicGenTrigPoly_apply]
    refine Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun j _ ↦ ?_
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ (hν j).le
    have hsq : ‖Complex.sin (Real.pi * ((t : ℂ) - z j))‖ ^ 2 ≤
        Real.cosh (Real.pi * (z j).im) ^ 2 := by
      rw [norm_sin_pi_sub_complex_sq]
      have hcosh : Real.cosh (Real.pi * (z j).im) ^ 2 =
          Real.sinh (Real.pi * (z j).im) ^ 2 + 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * (z j).im)]
      have hsin_le : Real.sin (Real.pi * (t - (z j).re)) ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (t - (z j).re)),
          sq_nonneg (Real.cos (Real.pi * (t - (z j).re)))]
      linarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.cosh_pos _).le] at h1
  exact mul_le_mul ((hB t).trans (le_max_left B 0)) hT_le (abs_nonneg _) (le_max_right B 0)

/-- Replacing complex nodes $z_j$ by their real parts $\mathrm{Re}\, z_j$ does not increase
the weighted sup norm `weightedSupNorm`. -/
theorem weightedSupNorm_monic_realPart_le {n : ℕ} {w : ℝ → ℝ}
    (hw_nonneg : ∀ t, 0 ≤ w t) (hw_bdd : ∃ B : ℝ, ∀ t, w t ≤ B)
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j) (z : Fin n → ℂ) :
    weightedSupNorm w (monicGenTrigPoly ν (fun j ↦ ((z j).re : ℂ))) ≤
      weightedSupNorm w (monicGenTrigPoly ν z) := by
  rw [weightedSupNorm_def, weightedSupNorm_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  have h1 : |monicGenTrigPoly ν (fun j ↦ ((z j).re : ℂ)) t| ≤ |monicGenTrigPoly ν z t| := by
    have hnn1 : 0 ≤ monicGenTrigPoly ν (fun j ↦ ((z j).re : ℂ)) t :=
      genTrigPoly_nonneg zero_le_one ν _ t
    have hnn2 : 0 ≤ monicGenTrigPoly ν z t := genTrigPoly_nonneg zero_le_one ν _ t
    rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
    exact genTrigPoly_le_re zero_le_one hν z t
  exact (mul_le_mul_of_nonneg_left h1 (hw_nonneg t)).trans
    (le_csSup (bddAbove_weighted_monicGenTrigPoly hw_bdd hν z) (Set.mem_range_self t))

/-- External field $J(t) = \log w(t)$ (with `⊥` where $w(t) \le 0$). -/
def weightField (w : ℝ → ℝ) (t : ℝ) : EReal :=
  if w t ≤ 0 then ⊥ else (Real.log (w t) : EReal)

/-- Definitional formula for `weightField`. -/
theorem weightField_def (w : ℝ → ℝ) (t : ℝ) :
    weightField w t = if w t ≤ 0 then ⊥ else (Real.log (w t) : EReal) := rfl

/-- If $w$ is $1$-periodic, upper bounded, and positive at more than $n$ points of $\mathbb{T}$,
then `weightField w` is a $1$-periodic external $n$-field function. -/
theorem isPeriodicFieldFun_weightField {n : ℕ} {w : ℝ → ℝ}
    (hw_per : Function.Periodic w 1) (hw_bdd : ∃ B : ℝ, ∀ t, w t ≤ B)
    (hw_pos : ∃ s : Finset UnitAddCircle,
      (∀ y ∈ s, 0 < w (SumOfTranslates.torusLift0 y)) ∧ n < s.card) :
    SumOfTranslates.IsPeriodicFieldFun n (weightField w) := by
  rw [SumOfTranslates.isPeriodicFieldFun_def]
  refine ⟨fun t ↦ by simp [weightField_def, hw_per t], ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hw_bdd
    refine ⟨max B 1 - 1, fun t ↦ ?_⟩
    rw [weightField_def]
    split_ifs with hle
    · exact bot_le
    · push Not at hle
      have hlog : Real.log (w t) ≤ max B 1 - 1 := by
        have h1 : Real.log (w t) ≤ w t - 1 := Real.log_le_sub_one_of_pos hle
        linarith [hB t, le_max_left B 1]
      exact EReal.coe_le_coe_iff.mpr hlog
  · obtain ⟨s, hs, hcard⟩ := hw_pos
    let f : UnitAddCircle → ℝ := SumOfTranslates.torusLift0
    have hinj : InjOn f s := fun y₁ _ y₂ _ heq ↦ by
      have h1 : ((f y₁ : ℝ) : UnitAddCircle) = ((f y₂ : ℝ) : UnitAddCircle) := by rw [heq]
      rwa [SumOfTranslates.coe_torusLift0, SumOfTranslates.coe_torusLift0] at h1
    refine ⟨s.image f, fun t ht ↦ ?_, by rwa [Finset.card_image_of_injOn hinj]⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
    refine ⟨SumOfTranslates.torusLift0_mem_Ico y, ?_⟩
    rw [weightField_def, ite_eq_right (not_le.mpr (hs y hy))]
    exact EReal.coe_ne_bot _

/-- Weighted sum of log-sine kernels equals
$\log \bigl(w(t) \prod_j |\sin\pi(t - x_j)|^{\nu_j}\bigr)$ in `EReal`. -/
theorem log_mul_monicGenTrigPoly_eq_sumTranslates {n : ℕ} {w : ℝ → ℝ}
    (hw_nonneg : ∀ t, 0 ≤ w t) {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j)
    (x : Fin n → ℝ) (t : ℝ) :
    SumOfTranslates.sumTranslates
        (fun j s ↦ (ν j : EReal) * SumOfTranslates.logSinKernel s)
        (weightField w) x t =
      if w t * monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) t ≤ 0 then ⊥
      else (Real.log (w t * monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) t) : EReal) := by
  rw [SumOfTranslates.sumTranslates_apply, SumOfTranslates.pureSumTranslates_apply,
    weightField_def, monicGenTrigPoly_ofReal]
  have hprod_nonneg : 0 ≤ ∏ j : Fin n, |Real.sin (Real.pi * (t - x j))| ^ (ν j) :=
    Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  by_cases hw0 : w t ≤ 0
  · have hweq : w t = 0 := le_antisymm hw0 (hw_nonneg t)
    simp [hweq]
  · push Not at hw0
    by_cases hzero : ∃ j : Fin n, Real.sin (Real.pi * (t - x j)) = 0
    · obtain ⟨j₀, hj₀⟩ := hzero
      have hprod0 : ∏ j : Fin n, |Real.sin (Real.pi * (t - x j))| ^ (ν j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀)
          (by simp [hj₀, Real.zero_rpow (hν j₀).ne'])
      have hK0 : (ν j₀ : EReal) * SumOfTranslates.logSinKernel (t - x j₀) = ⊥ := by
        rw [SumOfTranslates.logSinKernel_def, ite_eq_left hj₀,
          EReal.coe_mul_bot_of_pos (hν j₀)]
      have hsum_bot :
          (∑ j : Fin n, (ν j : EReal) * SumOfTranslates.logSinKernel (t - x j)) = ⊥ := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun j ↦ (ν j : EReal) * SumOfTranslates.logSinKernel (t - x j)) (Finset.mem_univ j₀),
          hK0, EReal.bot_add]
      simp [hw0.not_ge, hprod0, hsum_bot]
    · push Not at hzero
      have hpos_sin : ∀ j : Fin n, 0 < |Real.sin (Real.pi * (t - x j))| :=
        fun j ↦ abs_pos.mpr (hzero j)
      have hprod_pos : 0 < ∏ j : Fin n, |Real.sin (Real.pi * (t - x j))| ^ (ν j) :=
        Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hpos_sin j) _
      have hmul_pos : 0 < w t * ∏ j : Fin n, |Real.sin (Real.pi * (t - x j))| ^ (ν j) :=
        mul_pos hw0 hprod_pos
      rw [ite_eq_right hw0.not_ge, ite_eq_right hmul_pos.not_ge]
      have hsum_coe : (∑ j : Fin n, (ν j : EReal) * SumOfTranslates.logSinKernel (t - x j)) =
          ((∑ j : Fin n, ν j * Real.log |Real.sin (Real.pi * (t - x j))| : ℝ) : EReal) := by
        rw [EReal.coe_finsetSum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [SumOfTranslates.logSinKernel_def, ite_eq_right (hzero j), EReal.coe_mul]
      rw [hsum_coe, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      rw [Real.log_mul hw0.ne' hprod_pos.ne', Real.log_prod fun j _ ↦
        (Real.rpow_pos_of_pos (hpos_sin j) _).ne']
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ (Real.log_rpow (hpos_sin j) (ν j)).symm

private theorem exists_pos_weighted_monicGenTrigPoly {n : ℕ} {w : ℝ → ℝ}
    (hw_pos : ∃ s : Finset UnitAddCircle,
      (∀ y ∈ s, 0 < w (SumOfTranslates.torusLift0 y)) ∧ n < s.card)
    (ν : Fin n → ℝ) (x : Fin n → ℝ) :
    ∃ t₀ : ℝ, 0 < w t₀ * |monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) t₀| := by
  obtain ⟨s, hs, hcard⟩ := hw_pos
  let bad : Finset UnitAddCircle := Finset.univ.image fun j ↦ (x j : UnitAddCircle)
  have hbad_card : bad.card ≤ n := Finset.card_image_le.trans (by simp)
  have hne : (s \ bad).Nonempty := by
    rw [← Finset.card_pos]; have := Finset.le_card_sdiff bad s; omega
  obtain ⟨y₀, hy₀⟩ := hne
  have hy₀s : y₀ ∈ s := (Finset.mem_sdiff.mp hy₀).1
  have hy₀b : y₀ ∉ bad := (Finset.mem_sdiff.mp hy₀).2
  refine ⟨SumOfTranslates.torusLift0 y₀, mul_pos (hs y₀ hy₀s) ?_⟩
  have hnn : 0 ≤ monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) (SumOfTranslates.torusLift0 y₀) :=
    genTrigPoly_nonneg zero_le_one ν _ _
  rw [abs_of_nonneg hnn, monicGenTrigPoly_ofReal]
  refine Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (abs_pos.mpr fun hsin ↦ ?_) _
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
  have hpi : (SumOfTranslates.torusLift0 y₀ - x j : ℝ) = (m : ℝ) :=
    mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hcoe_eq : y₀ = (x j : UnitAddCircle) := by
    rw [← SumOfTranslates.coe_torusLift0 y₀, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, hpi]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩
  exact hy₀b (hcoe_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- On real nodes $x \in \mathbb{R}^n$, $\exp(\overline{m}^*(x)) = \|T(x, \cdot)\|_w$ when
$w$ is $1$-periodic, nonnegative, upper bounded, and positive at $> n$ points of $\mathbb{T}$. -/
theorem exp_torusMaxSup_weightField {n : ℕ} {w : ℝ → ℝ}
    (hw_per : Function.Periodic w 1) (hw_nonneg : ∀ t, 0 ≤ w t)
    (hw_bdd : ∃ B : ℝ, ∀ t, w t ≤ B)
    (hw_pos : ∃ s : Finset UnitAddCircle,
      (∀ y ∈ s, 0 < w (SumOfTranslates.torusLift0 y)) ∧ n < s.card)
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j) (x : Fin n → ℝ) :
    Real.exp (SumOfTranslates.torusMaxSup
        (fun j s ↦ (ν j : EReal) * SumOfTranslates.logSinKernel s)
        (weightField w) (fun j ↦ (x j : UnitAddCircle))).toReal =
      weightedSupNorm w (monicGenTrigPoly ν (fun j ↦ (x j : ℂ))) := by
  let K : Fin n → ℝ → EReal := fun j s ↦ (ν j : EReal) * SumOfTranslates.logSinKernel s
  let J : ℝ → EReal := weightField w
  have hK_per : ∀ j, Function.Periodic (K j) 1 := fun j s ↦ by
    dsimp [K]; rw [SumOfTranslates.periodic_logSinKernel s]
  have hJ_per : Function.Periodic J 1 := fun t ↦ by simp [J, weightField_def, hw_per t]
  have hsup_bdd := bddAbove_weighted_monicGenTrigPoly hw_bdd hν (fun j ↦ (x j : ℂ))
  obtain ⟨t₀, ht₀⟩ := exists_pos_weighted_monicGenTrigPoly hw_pos ν x
  set M := weightedSupNorm w (monicGenTrigPoly ν (fun j ↦ (x j : ℂ)))
  have hM_pos : 0 < M := ht₀.trans_le (le_csSup hsup_bdd (Set.mem_range_self t₀))
  have hne_bot : SumOfTranslates.torusMaxSup K J (fun j ↦ (x j : UnitAddCircle)) ≠ ⊥ := by
    have hT0 : w t₀ * monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) t₀ > 0 := by
      have hnn : 0 ≤ monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) t₀ :=
        genTrigPoly_nonneg zero_le_one ν (fun j ↦ (x j : ℂ)) t₀
      rwa [abs_of_nonneg hnn] at ht₀
    have hF_nbot : SumOfTranslates.sumTranslates K J x t₀ ≠ ⊥ := by
      rw [show SumOfTranslates.sumTranslates K J x t₀ = _ from
        log_mul_monicGenTrigPoly_eq_sumTranslates hw_nonneg hν x t₀,
        ite_eq_right hT0.not_ge]
      exact EReal.coe_ne_bot _
    have hle : SumOfTranslates.sumTranslates K J x t₀ ≤
        SumOfTranslates.torusMaxSup K J (fun j ↦ (x j : UnitAddCircle)) := by
      rw [← SumOfTranslates.torusSumTranslates_coe hK_per hJ_per x t₀,
        SumOfTranslates.torusMaxSup_def]
      exact le_iSup (fun t ↦ SumOfTranslates.torusSumTranslates K J
        (fun j ↦ (x j : UnitAddCircle)) t) (t₀ : UnitAddCircle)
    exact fun hbot ↦ hF_nbot (le_bot_iff.mp (hle.trans_eq hbot))
  have hle_logM : SumOfTranslates.torusMaxSup K J (fun j ↦ (x j : UnitAddCircle)) ≤
      (Real.log M : EReal) := by
    rw [SumOfTranslates.torusMaxSup_def]
    refine iSup_le fun t ↦ ?_
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [SumOfTranslates.torusSumTranslates_coe hK_per hJ_per x r,
      log_mul_monicGenTrigPoly_eq_sumTranslates hw_nonneg hν x r]
    split_ifs with hr
    · exact bot_le
    · push Not at hr
      have hle_M : w r * monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) r ≤ M := by
        have hnn : 0 ≤ monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) r :=
          genTrigPoly_nonneg zero_le_one ν (fun j ↦ (x j : ℂ)) r
        have hb := le_csSup hsup_bdd (Set.mem_range_self r)
        rwa [abs_of_nonneg hnn] at hb
      exact EReal.coe_le_coe_iff.mpr (Real.log_le_log hr hle_M)
  have hne_top : SumOfTranslates.torusMaxSup K J (fun j ↦ (x j : UnitAddCircle)) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top (Real.log M)) hle_logM
  set S : ℝ := (SumOfTranslates.torusMaxSup K J (fun j ↦ (x j : UnitAddCircle))).toReal
  have hS_coe : (S : EReal) = SumOfTranslates.torusMaxSup K J (fun j ↦ (x j : UnitAddCircle)) :=
    EReal.coe_toReal hne_top hne_bot
  refine le_antisymm ?_ ?_
  · have hS_le : S ≤ Real.log M := EReal.coe_le_coe_iff.mp (hS_coe.symm ▸ hle_logM)
    exact (Real.exp_le_exp.mpr hS_le).trans_eq (Real.exp_log hM_pos)
  · rw [show M = weightedSupNorm w (monicGenTrigPoly ν (fun j ↦ (x j : ℂ))) from rfl,
      weightedSupNorm_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨r, rfl⟩
    have hnn : 0 ≤ monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) r :=
      genTrigPoly_nonneg zero_le_one ν (fun j ↦ (x j : ℂ)) r
    dsimp only
    rw [abs_of_nonneg hnn]
    by_cases hr : w r * monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) r ≤ 0
    · exact hr.trans (Real.exp_pos S).le
    · push Not at hr
      have hle_S : (Real.log (w r * monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) r) : EReal) ≤
          (S : EReal) := by
        rw [hS_coe, SumOfTranslates.torusMaxSup_def]
        have h1 : (Real.log (w r * monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) r) : EReal) =
            SumOfTranslates.torusSumTranslates K J (fun j ↦ (x j : UnitAddCircle))
              (r : UnitAddCircle) := by
          rw [SumOfTranslates.torusSumTranslates_coe hK_per hJ_per x r,
            log_mul_monicGenTrigPoly_eq_sumTranslates hw_nonneg hν x r,
            ite_eq_right hr.not_ge]
        rw [h1]
        exact le_iSup (fun t ↦ SumOfTranslates.torusSumTranslates K J
          (fun j ↦ (x j : UnitAddCircle)) t) (r : UnitAddCircle)
      exact (Real.exp_log hr).symm.trans_le (Real.exp_le_exp.mpr (EReal.coe_le_coe_iff.mp hle_S))

/-- On each lifted arc $I_k(x)$ when `liftedArcMax` is finite, $\exp(m_k^*(x))$ equals the
weighted arc supremum $\sup_{t \in I_k(x)} w(t)\, T(x, t)$. -/
theorem exp_liftedArcMax_weightField {n : ℕ} [NeZero n] {w : ℝ → ℝ}
    (hw_nonneg : ∀ t, 0 ≤ w t) (hw_bdd : ∃ B : ℝ, ∀ t, w t ≤ B)
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j) {x : Fin n → ℝ}
    (hx : x ∈ SumOfTranslates.liftedCyclicSimplex n) (k : Fin n)
    (hne : SumOfTranslates.liftedArcMax
        (fun j s ↦ (ν j : EReal) * SumOfTranslates.logSinKernel s)
        (weightField w) x k ≠ ⊥) :
    Real.exp (SumOfTranslates.liftedArcMax
        (fun j s ↦ (ν j : EReal) * SumOfTranslates.logSinKernel s)
        (weightField w) x k).toReal =
      sSup ((fun t ↦ w t * monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) t) ''
        SumOfTranslates.liftedArc x k) := by
  let K : Fin n → ℝ → EReal := fun j s ↦ (ν j : EReal) * SumOfTranslates.logSinKernel s
  let J : ℝ → EReal := weightField w
  have hsup_bdd_all := bddAbove_weighted_monicGenTrigPoly hw_bdd hν (fun j ↦ (x j : ℂ))
  have hImg_bdd : BddAbove ((fun t ↦ w t * monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) t) ''
      SumOfTranslates.liftedArc x k) := by
    obtain ⟨B, hB⟩ := hsup_bdd_all
    refine ⟨B, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    have hnn : 0 ≤ monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) t :=
      genTrigPoly_nonneg zero_le_one ν (fun j ↦ (x j : ℂ)) t
    have hb := hB (Set.mem_range_self t)
    rwa [abs_of_nonneg hnn] at hb
  have hArc_ne : (SumOfTranslates.liftedArc x k).Nonempty :=
    ⟨x k, Set.left_mem_Icc.mpr (SumOfTranslates.le_liftedArcEnd_of_mem hx k)⟩
  have hImg_ne : ((fun t ↦ w t * monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) t) ''
      SumOfTranslates.liftedArc x k).Nonempty := hArc_ne.image _
  have hbot_lt : (⊥ : EReal) < SumOfTranslates.liftedArcMax K J x k :=
    bot_lt_iff_ne_bot.mpr hne
  rw [SumOfTranslates.liftedArcMax_def] at hbot_lt
  simp only [lt_iSup_iff, exists_prop] at hbot_lt
  obtain ⟨t₀, ht₀_arc, ht₀_gt⟩ := hbot_lt
  have ht₀_pos : 0 < w t₀ * monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) t₀ := by
    rw [log_mul_monicGenTrigPoly_eq_sumTranslates hw_nonneg hν x t₀] at ht₀_gt
    by_contra hle
    rw [ite_eq_left (not_lt.mp hle)] at ht₀_gt
    exact lt_irrefl _ ht₀_gt
  set M := sSup ((fun t ↦ w t * monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) t) ''
    SumOfTranslates.liftedArc x k)
  have hM_pos : 0 < M := ht₀_pos.trans_le (le_csSup hImg_bdd (Set.mem_image_of_mem _ ht₀_arc))
  have hle_logM : SumOfTranslates.liftedArcMax K J x k ≤ (Real.log M : EReal) := by
    rw [SumOfTranslates.liftedArcMax_def]
    refine iSup₂_le fun t ht ↦ ?_
    rw [log_mul_monicGenTrigPoly_eq_sumTranslates hw_nonneg hν x t]
    split_ifs with hr
    · exact bot_le
    · push Not at hr
      exact EReal.coe_le_coe_iff.mpr
        (Real.log_le_log hr (le_csSup hImg_bdd (Set.mem_image_of_mem _ ht)))
  have hne_top : SumOfTranslates.liftedArcMax K J x k ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top (Real.log M)) hle_logM
  set S : ℝ := (SumOfTranslates.liftedArcMax K J x k).toReal
  have hS_coe : (S : EReal) = SumOfTranslates.liftedArcMax K J x k :=
    EReal.coe_toReal hne_top hne
  refine le_antisymm ?_ ?_
  · have hS_le : S ≤ Real.log M := EReal.coe_le_coe_iff.mp (hS_coe.symm ▸ hle_logM)
    exact (Real.exp_le_exp.mpr hS_le).trans_eq (Real.exp_log hM_pos)
  · refine csSup_le hImg_ne ?_
    rintro _ ⟨t, ht, rfl⟩
    by_cases hpos : w t * monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) t ≤ 0
    · exact hpos.trans (Real.exp_pos S).le
    · push Not at hpos
      have hle_S : (Real.log (w t * monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) t) : EReal) ≤
          (S : EReal) := by
        rw [hS_coe, SumOfTranslates.liftedArcMax_def]
        have h1 : (Real.log (w t * monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) t) : EReal) =
            SumOfTranslates.sumTranslates K J x t := by
          rw [log_mul_monicGenTrigPoly_eq_sumTranslates hw_nonneg hν x t,
            ite_eq_right hpos.not_ge]
        rw [h1]
        exact le_iSup₂ (f := fun s _ ↦ SumOfTranslates.sumTranslates K J x s) t ht
      exact (Real.exp_log hpos).symm.trans_le (Real.exp_le_exp.mpr (EReal.coe_le_coe_iff.mp hle_S))

end Papers.arxiv_2309_06083
