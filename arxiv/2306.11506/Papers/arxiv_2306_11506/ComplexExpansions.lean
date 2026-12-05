module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Taylor Brysiewicz, Jonathan D. Hauenstein, and Caroline Hills,
"Max-convolution through numerics and tropical geometry", arXiv:2306.11506,
https://arxiv.org/abs/2306.11506. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2306_11506.Defs
public import Papers.arxiv_2306_11506.Expansions

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Complex Analyticity at Infinity, Norm Identity, and Cauchy Integral Formula

This module formalizes the complex analyticity at infinity ($z = 0$ in $z = t^{-1}$) and Cauchy
integral representation of the higher-order ratio approximation $R_v^{(k)}(t)$ together with the
$\log t$-norm identity from Section 2 (Proposition 2.4 eq. (10) and Remark 2.6 eq. (11)) of
Taylor Brysiewicz, Jonathan D. Hauenstein, and Caroline Hills,
*Max-convolution through numerics and tropical geometry* (`arXiv:2306.11506`), under standard Lean
axioms.

## Main declarations

- **Complex analyticity and norm identity (Proposition 2.4, eq. (10))**:
  `complexHigherRatio`, `complexHigherRatio_def`, `analyticAt_complexHigherRatio_inv`, and
  `pNorm_eq_vecMax_mul_exp`.
- **Cauchy integral formula at infinity (Remark 2.6, eq. (11))**:
  `circleIntegral_higherRatio_inv`.

## Source correspondence

- Proposition 2.4 (`\label{prop:Expansions}`, eq. (10)): `complexHigherRatio`,
  `complexHigherRatio_def`, `analyticAt_complexHigherRatio_inv`, `pNorm_eq_vecMax_mul_exp`.
- Remark 2.6 (`\label{rem:Cauchy}`, eq. (11)): `circleIntegral_higherRatio_inv`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2306_11506

section ComplexHelpers

variable {n : ℕ} [NeZero n]

private lemma sub_vecMax_int_pos (v : Fin n → ℤ) {w : ℝ}
    (hw : w ∈ (distinctVals (fun i ↦ (v i : ℝ))).erase (vecMax (fun i ↦ (v i : ℝ)))) :
    ∃ d : ℕ, 1 ≤ d ∧ vecMax (fun i ↦ (v i : ℝ)) - w = (d : ℝ) ∧
      ⌊vecMax (fun i ↦ (v i : ℝ)) - w⌋₊ = d := by
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  have hmem : w ∈ distinctVals vr := Finset.mem_of_mem_erase hw
  have hne : w ≠ vecMax vr := Finset.ne_of_mem_erase hw
  obtain ⟨i, rfl⟩ := (mem_distinctVals_iff vr w).mp hmem
  have hlt : vr i < vecMax vr := lt_of_le_of_ne (le_vecMax vr i) hne
  have hM : vecMax vr = ((Finset.univ.sup' Finset.univ_nonempty v : ℤ) : ℝ) :=
    vecMax_intCast v
  set m : ℤ := Finset.univ.sup' Finset.univ_nonempty v - v i
  have hm_pos : 0 < m := by
    have hlt_int : v i < Finset.univ.sup' Finset.univ_nonempty v := by
      rw [hM] at hlt
      exact Int.cast_lt.mp hlt
    omega
  have hm_cast : ((m.toNat : ℤ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hm_pos.le
  have hdiff : vecMax (fun i ↦ (v i : ℝ)) - vr i = (m.toNat : ℝ) := by
    change vecMax vr - vr i = (m.toNat : ℝ)
    rw [hM, ← Int.cast_sub, ← hm_cast, Int.cast_natCast]
  refine ⟨m.toNat, by omega, hdiff, ?_⟩
  rw [hdiff, Nat.floor_natCast]

private lemma descFactorial_le_pow_real (a k : ℕ) :
    (a.descFactorial k : ℝ) ≤ (a : ℝ) ^ k := by
  exact_mod_cast Nat.descFactorial_le_pow a k

private lemma pow_add_const_mul_geom_bounded {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, ((j + d : ℝ) ^ d) * q ^ j ≤ B := by
  have hlim : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ d * q ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one d hq0 hq1
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim 1 zero_lt_one
  set B₀ : ℝ := ∑ m ∈ Finset.range (N + d), (m : ℝ) ^ d * q ^ m
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun m _ ↦
    mul_nonneg (pow_nonneg (Nat.cast_nonneg m) d) (pow_nonneg hq0 m)
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · refine ⟨(1 + (d : ℝ)) ^ d, by positivity, fun j ↦ ?_⟩
    cases j with
    | zero =>
      simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
      exact pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith) d
    | succ j' =>
      simp only [zero_pow (Nat.succ_ne_zero j'), mul_zero]
      positivity
  · have hqd_pos : 0 < q ^ d := pow_pos hq_pos d
    refine ⟨max (B₀ / q ^ d) ((1 + (d : ℝ)) ^ d), le_max_of_le_right (by positivity), fun j ↦ ?_⟩
    by_cases hlt : j + d < N + d
    · have hmem : j + d ∈ Finset.range (N + d) := Finset.mem_range.mpr hlt
      have hle_sum : ((j + d : ℕ) : ℝ) ^ d * q ^ (j + d) ≤ B₀ :=
        Finset.single_le_sum (fun m _ ↦
          mul_nonneg (pow_nonneg (Nat.cast_nonneg m) d) (pow_nonneg hq0 m)) hmem
      have hmul_q : (((j + d : ℝ) ^ d) * q ^ j) * q ^ d ≤ B₀ := by
        have hcast : ((j + d : ℕ) : ℝ) = (j + d : ℝ) := Nat.cast_add j d
        rw [hcast, pow_add] at hle_sum
        linarith
      exact ((le_div_iff₀ hqd_pos).mpr hmul_q).trans (le_max_left _ _)
    · have hge : N ≤ j + d := by omega
      have hdist := hN (j + d) hge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) d)
        (pow_nonneg hq0 _))] at hdist
      have hcast : ((j + d : ℕ) : ℝ) = (j + d : ℝ) := Nat.cast_add j d
      rw [hcast, pow_add] at hdist
      have h1 : (((j + d : ℝ) ^ d) * q ^ j) * q ^ d ≤ 1 := by linarith
      by_cases hd0 : d = 0
      · subst hd0
        simp only [pow_zero, mul_one] at h1
        exact h1.trans (le_max_of_le_right (by norm_num))
      · by_cases hj0 : j = 0
        · subst hj0
          simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
          exact (pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith) d).trans
            (le_max_right _ _)
        · have hjN : N ≤ j := by omega
          have hdistj := hN j hjN
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg j) d)
            (pow_nonneg hq0 j))] at hdistj
          have hratio : ((j + d : ℝ) / (j : ℝ)) ^ d ≤ ((1 + d : ℝ) ^ d) := by
            have hj1 : (1 : ℝ) ≤ (j : ℝ) := by
              have : 1 ≤ j := by omega
              exact_mod_cast this
            have hdiv_le : (j + d : ℝ) / (j : ℝ) ≤ 1 + (d : ℝ) := by
              rw [add_div, div_self (by linarith)]
              have : (d : ℝ) / (j : ℝ) ≤ (d : ℝ) := div_le_self (Nat.cast_nonneg d) hj1
              linarith
            exact pow_le_pow_left₀ (div_nonneg (by positivity) (by linarith)) hdiv_le d
          have hprod : ((j + d : ℝ) ^ d) * q ^ j =
              ((j + d : ℝ) / (j : ℝ)) ^ d * ((j : ℝ) ^ d * q ^ j) := by
            have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
            rw [div_pow]
            field_simp [hj_ne]
          have hbd : ((j + d : ℝ) ^ d) * q ^ j ≤ (1 + (d : ℝ)) ^ d := by
            rw [hprod]
            calc ((j + d : ℝ) / (j : ℝ)) ^ d * ((j : ℝ) ^ d * q ^ j)
                ≤ (1 + (d : ℝ)) ^ d * 1 :=
                  mul_le_mul hratio hdistj.le
                    (mul_nonneg (pow_nonneg (Nat.cast_nonneg j) d) (pow_nonneg hq0 j))
                    (pow_nonneg (by positivity) d)
              _ = (1 + (d : ℝ)) ^ d := mul_one _
          exact hbd.trans (le_max_right _ _)

end ComplexHelpers

section PropExpansions

variable {n : ℕ} [NeZero n]

/-- Complex-analytic extension of the higher-order ratio approximation $R_v^{(k)}(z)$ for an
integer vector `v : Fin n → ℤ`. -/
@[expose] noncomputable def complexHigherRatio (v : Fin n → ℤ) (k : ℕ) (z : ℂ) : ℂ :=
  if k = 0 then 0
  else -((-z) ^ k / ((k - 1).factorial : ℂ)) *
    iteratedDeriv (k - 1) (fun w : ℂ ↦
      (∑ i : Fin n, (v i : ℂ) * w ^ (v i - 1)) / (∑ i : Fin n, w ^ (v i))) z

omit [NeZero n] in
/-- Definitional expansion of `complexHigherRatio`. -/
lemma complexHigherRatio_def (v : Fin n → ℤ) (k : ℕ) (z : ℂ) :
    complexHigherRatio v k z =
      if k = 0 then 0
      else -((-z) ^ k / ((k - 1).factorial : ℂ)) *
        iteratedDeriv (k - 1) (fun w : ℂ ↦
          (∑ i : Fin n, (v i : ℂ) * w ^ (v i - 1)) / (∑ i : Fin n, w ^ (v i))) z := rfl

private noncomputable def tailPolyComplex (v : Fin n → ℤ) (z : ℂ) : ℂ :=
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  ∑ w ∈ (distinctVals vr).erase (vecMax vr),
    ((mult vr w : ℂ) / (maxMult vr : ℂ)) * z ^ ⌊vecMax vr - w⌋₊

private noncomputable def derivTailPolyComplex (v : Fin n → ℤ) (z : ℂ) : ℂ :=
  let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
  ∑ w ∈ (distinctVals vr).erase (vecMax vr),
    ((mult vr w : ℂ) / (maxMult vr : ℂ)) * ((vecMax vr - w : ℝ) : ℂ) *
      z ^ ⌊vecMax vr - w⌋₊

private lemma tailPolyComplex_zero (v : Fin n → ℤ) : tailPolyComplex v 0 = 0 := by
  rw [tailPolyComplex]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  obtain ⟨d, hd, _, hd_floor⟩ := sub_vecMax_int_pos v hw
  rw [hd_floor, zero_pow (by omega), mul_zero]

private lemma derivTailPolyComplex_zero (v : Fin n → ℤ) : derivTailPolyComplex v 0 = 0 := by
  rw [derivTailPolyComplex]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  obtain ⟨d, hd, _, hd_floor⟩ := sub_vecMax_int_pos v hw
  rw [hd_floor, zero_pow (by omega), mul_zero]

private lemma analyticAt_tailPolyComplex (v : Fin n → ℤ) (z₀ : ℂ) :
    AnalyticAt ℂ (tailPolyComplex v) z₀ := by
  have h : tailPolyComplex v = fun z : ℂ ↦
      let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
      ∑ w ∈ (distinctVals vr).erase (vecMax vr),
        ((mult vr w : ℂ) / (maxMult vr : ℂ)) * z ^ ⌊vecMax vr - w⌋₊ := rfl
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun w _ ↦ ?_
  exact analyticAt_const.mul (analyticAt_id.pow _)

private lemma analyticAt_derivTailPolyComplex (v : Fin n → ℤ) (z₀ : ℂ) :
    AnalyticAt ℂ (derivTailPolyComplex v) z₀ := by
  have h : derivTailPolyComplex v = fun z : ℂ ↦
      let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
      ∑ w ∈ (distinctVals vr).erase (vecMax vr),
        ((mult vr w : ℂ) / (maxMult vr : ℂ)) * ((vecMax vr - w : ℝ) : ℂ) *
          z ^ ⌊vecMax vr - w⌋₊ := rfl
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun w _ ↦ ?_
  exact analyticAt_const.mul (analyticAt_id.pow _)

private lemma complexLogDeriv_inv_eq (v : Fin n → ℤ) {w : ℂ} (hw : w ≠ 0)
    (h1 : 1 + tailPolyComplex v w⁻¹ ≠ 0) :
    let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    (∑ i : Fin n, (v i : ℂ) * w ^ (v i - 1)) / (∑ i : Fin n, w ^ (v i)) =
      w⁻¹ * ((vecMax vr : ℂ) -
        derivTailPolyComplex v w⁻¹ / (1 + tailPolyComplex v w⁻¹)) := by
  intro vr
  set M_int : ℤ := Finset.univ.sup' Finset.univ_nonempty v
  have hM_cast : (vecMax vr : ℂ) = (M_int : ℂ) := by
    exact_mod_cast vecMax_intCast v
  have hμ_ne : (maxMult vr : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (maxMult_pos vr).ne'
  have hwM_ne : w ^ M_int ≠ 0 := zpow_ne_zero M_int hw
  have hden_eq : ∑ i : Fin n, w ^ (v i) =
      (maxMult vr : ℂ) * w ^ M_int * (1 + tailPolyComplex v w⁻¹) := by
    have hsum_int : ∑ i : Fin n, w ^ (v i) =
        ∑ d ∈ distinctVals vr, (mult vr d : ℂ) * w ^ ⌊d⌋ := by
      have h1' := sum_eq_sum_distinctVals_complex vr (fun x : ℝ ↦ w ^ ⌊x⌋)
      convert h1' using 2
      simp [vr]
    rw [hsum_int]
    have hmax_mem : vecMax vr ∈ distinctVals vr := vecMax_mem_distinctVals vr
    rw [← Finset.add_sum_erase _ _ hmax_mem, tailPolyComplex, mul_add]
    congr 1
    · have hfl : ⌊vecMax vr⌋ = M_int := by
        rw [vecMax_intCast v, Int.floor_intCast]
      rw [← maxMult_def, hfl]
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      obtain ⟨k, _, hk_eq, hk_floor⟩ := sub_vecMax_int_pos v hd
      have hd_int : (⌊d⌋ : ℤ) = M_int - (k : ℤ) := by
        have hcast : ((⌊d⌋ : ℤ) : ℝ) = ((M_int - (k : ℤ) : ℤ) : ℝ) := by
          have hd_mem := Finset.mem_of_mem_erase hd
          obtain ⟨i, rfl⟩ := (mem_distinctVals_iff vr d).mp hd_mem
          have hM_r : vecMax vr = (M_int : ℝ) := vecMax_intCast v
          have hk_r : (M_int : ℝ) - (v i : ℝ) = (k : ℝ) := by rw [← hM_r]; exact hk_eq
          simp only [vr, Int.floor_intCast, Int.cast_sub, Int.cast_natCast]
          linarith
        exact Int.cast_injective hcast
      rw [hk_floor, hd_int, inv_pow, ← zpow_natCast, ← zpow_neg]
      have hpow : w ^ (M_int - (k : ℤ)) = w ^ M_int * w ^ (-(k : ℤ)) :=
        zpow_add₀ hw M_int (-(k : ℤ))
      rw [hpow]
      calc (mult vr d : ℂ) * (w ^ M_int * w ^ (-(k : ℤ)))
          = ((maxMult vr : ℂ) * ((mult vr d : ℂ) / (maxMult vr : ℂ))) *
              (w ^ M_int * w ^ (-(k : ℤ))) := by rw [mul_div_cancel₀ _ hμ_ne]
        _ = (maxMult vr : ℂ) * w ^ M_int *
              (((mult vr d : ℂ) / (maxMult vr : ℂ)) * w ^ (-(k : ℤ))) := by ring
  have hnum_eq : ∑ i : Fin n, (v i : ℂ) * w ^ (v i - 1) =
      (maxMult vr : ℂ) * w ^ (M_int - 1) *
        ((vecMax vr : ℂ) * (1 + tailPolyComplex v w⁻¹) - derivTailPolyComplex v w⁻¹) := by
    have hsum_int : ∑ i : Fin n, (v i : ℂ) * w ^ (v i - 1) =
        ∑ d ∈ distinctVals vr, (mult vr d : ℂ) * ((d : ℂ) * w ^ (⌊d⌋ - 1)) := by
      have h1' := sum_eq_sum_distinctVals_complex vr (fun x : ℝ ↦ (x : ℂ) * w ^ (⌊x⌋ - 1))
      convert h1' using 2
      simp [vr]
    rw [hsum_int]
    have hmax_mem : vecMax vr ∈ distinctVals vr := vecMax_mem_distinctVals vr
    rw [← Finset.add_sum_erase _ _ hmax_mem, tailPolyComplex, derivTailPolyComplex]
    have hfl : ⌊vecMax vr⌋ = M_int := by rw [vecMax_intCast v, Int.floor_intCast]
    have hhead : (mult vr (vecMax vr) : ℂ) * ((vecMax vr : ℂ) * w ^ (⌊vecMax vr⌋ - 1)) =
        (maxMult vr : ℂ) * w ^ (M_int - 1) * ((vecMax vr : ℂ) * 1) := by
      rw [← maxMult_def, hfl]
      ring
    rw [hhead]
    conv_rhs => rw [mul_sub, mul_add, mul_add, add_sub_assoc]
    congr 1
    dsimp [vr]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨k, _, hk_eq, hk_floor⟩ := sub_vecMax_int_pos v hd
    have hd_int : (⌊d⌋ : ℤ) = M_int - (k : ℤ) := by
      have hcast : ((⌊d⌋ : ℤ) : ℝ) = ((M_int - (k : ℤ) : ℤ) : ℝ) := by
        have hd_mem := Finset.mem_of_mem_erase hd
        obtain ⟨i, rfl⟩ := (mem_distinctVals_iff vr d).mp hd_mem
        have hM_r : vecMax vr = (M_int : ℝ) := vecMax_intCast v
        have hk_r : (M_int : ℝ) - (v i : ℝ) = (k : ℝ) := by rw [← hM_r]; exact hk_eq
        simp only [vr, Int.floor_intCast, Int.cast_sub, Int.cast_natCast]
        linarith
      exact Int.cast_injective hcast
    rw [hk_floor, hd_int, inv_pow, ← zpow_natCast, ← zpow_neg]
    have hpow : w ^ (M_int - (k : ℤ) - 1) = w ^ (M_int - 1) * w ^ (-(k : ℤ)) := by
      rw [← zpow_add₀ hw]
      congr 1
      ring
    have hd_sub : (vecMax vr : ℂ) - ((vecMax vr - d : ℝ) : ℂ) = (d : ℂ) := by
      rw [Complex.ofReal_sub]
      ring
    rw [hpow]
    calc (mult vr d : ℂ) * ((d : ℂ) * (w ^ (M_int - 1) * w ^ (-(k : ℤ))))
        = ((maxMult vr : ℂ) * ((mult vr d : ℂ) / (maxMult vr : ℂ))) *
            (((vecMax vr : ℂ) - ((vecMax vr - d : ℝ) : ℂ)) *
              (w ^ (M_int - 1) * w ^ (-(k : ℤ)))) := by
          rw [mul_div_cancel₀ _ hμ_ne, hd_sub]
      _ = (maxMult vr : ℂ) * w ^ (M_int - 1) *
            ((vecMax vr : ℂ) * (((mult vr d : ℂ) / (maxMult vr : ℂ)) * w ^ (-(k : ℤ)))) -
          (maxMult vr : ℂ) * w ^ (M_int - 1) *
            (((mult vr d : ℂ) / (maxMult vr : ℂ)) * ((vecMax vr - d : ℝ) : ℂ) *
              w ^ (-(k : ℤ))) := by ring
  rw [hnum_eq, hden_eq]
  have hwM1 : w ^ (M_int - 1) = w⁻¹ * w ^ M_int := by
    rw [sub_eq_add_neg, add_comm, zpow_add₀ hw, zpow_neg_one]
  rw [hwM1]
  have hden_ne : (maxMult vr : ℂ) * w ^ M_int * (1 + tailPolyComplex v w⁻¹) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hμ_ne hwM_ne) h1
  field_simp [hden_ne, h1]

private lemma iteratedDeriv_tsum_zpow_complex {c : ℕ → ℂ} {w₀ : ℂ} {ρ r₀ : ℝ}
    (hρ : 0 < ρ) (hw₀ : ρ < ‖w₀‖) (hr₀ : 0 < r₀)
    (hR_min_r₀ : (‖w₀‖ - ρ)⁻¹ < r₀)
    (hc : Summable (fun j : ℕ ↦ ‖c j‖ * r₀ ^ j)) (m : ℕ) :
    ∀ w ∈ Metric.ball w₀ ρ,
      iteratedDeriv m (fun y : ℂ ↦ ∑' j : ℕ, c j * y ^ (-(j + 1 : ℤ))) w =
        ∑' j : ℕ, (-1 : ℂ) ^ m * ((j + m).descFactorial m : ℂ) *
          c j * w ^ (-(j + m + 1 : ℤ)) := by
  set R_min : ℝ := ‖w₀‖ - ρ
  have hR_min_pos : 0 < R_min := sub_pos.mpr hw₀
  have hR_min_le : ∀ w ∈ Metric.ball w₀ ρ, R_min ≤ ‖w‖ := by
    intro w hw
    have hdist : ‖w - w₀‖ < ρ := by simpa [dist_eq_norm] using hw
    have hsub : ‖w₀‖ - ‖w‖ ≤ ‖w₀ - w‖ := norm_sub_norm_le w₀ w
    rw [norm_sub_rev] at hsub
    dsimp [R_min]
    linarith
  have hw_ne : ∀ w ∈ Metric.ball w₀ ρ, w ≠ 0 := by
    intro w hw h0
    have h1 := hR_min_le w hw
    rw [h0, norm_zero] at h1
    linarith
  have hq0 : 0 ≤ R_min⁻¹ / r₀ := div_nonneg (inv_nonneg.mpr hR_min_pos.le) hr₀.le
  have hq1 : R_min⁻¹ / r₀ < 1 := (div_lt_one hr₀).mpr hR_min_r₀
  induction m with
  | zero =>
    intro w _
    simp
  | succ m ih =>
    obtain ⟨B, hB0, hB⟩ := pow_add_const_mul_geom_bounded hq0 hq1 (m + 1)
    set u : ℕ → ℝ := fun j ↦ (R_min⁻¹ ^ (m + 2) * B) * (‖c j‖ * r₀ ^ j)
    have hu : Summable u := hc.mul_left _
    set g : ℕ → ℂ → ℂ := fun j y ↦
      (-1 : ℂ) ^ m * ((j + m).descFactorial m : ℂ) * c j * y ^ (-(j + m + 1 : ℤ))
    set g' : ℕ → ℂ → ℂ := fun j y ↦
      (-1 : ℂ) ^ (m + 1) * ((j + m + 1).descFactorial (m + 1) : ℂ) *
        c j * y ^ (-(j + m + 2 : ℤ))
    have hg : ∀ j : ℕ, ∀ y ∈ Metric.ball w₀ ρ, HasDerivAt (g j) (g' j y) y := by
      intro j y hy
      have hy0 : y ≠ 0 := hw_ne y hy
      have hd := (hasDerivAt_zpow (-(j + m + 1 : ℤ)) y (Or.inl hy0)).const_mul
        ((-1 : ℂ) ^ m * ((j + m).descFactorial m : ℂ) * c j)
      convert hd using 1
      dsimp [g']
      have hexp : -(j + m + 1 : ℤ) - 1 = -(j + m + 2 : ℤ) := by ring
      have hfac_id : ((j + m).descFactorial m : ℂ) * (-(j + m + 1 : ℤ) : ℂ) =
          -((j + m + 1).descFactorial (m + 1) : ℂ) := by
        have hnat : (j + m + 1).descFactorial (m + 1) =
            (j + m + 1) * (j + m).descFactorial m :=
          Nat.succ_descFactorial_succ (j + m) m
        have hcast : ((j + m + 1).descFactorial (m + 1) : ℂ) =
            ((j + m + 1 : ℕ) : ℂ) * ((j + m).descFactorial m : ℂ) := by
          exact_mod_cast hnat
        rw [hcast]
        push_cast
        ring
      rw [hexp]
      calc (-1 : ℂ) ^ (m + 1) * ((j + m + 1).descFactorial (m + 1) : ℂ) *
              c j * y ^ (-(j + m + 2 : ℤ))
          = (-1 : ℂ) ^ m * c j * (-((j + m + 1).descFactorial (m + 1) : ℂ)) *
              y ^ (-(j + m + 2 : ℤ)) := by ring
        _ = (-1 : ℂ) ^ m * c j * (((j + m).descFactorial m : ℂ) * (-(j + m + 1 : ℤ) : ℂ)) *
              y ^ (-(j + m + 2 : ℤ)) := by rw [← hfac_id]
        _ = (-1 : ℂ) ^ m * ((j + m).descFactorial m : ℂ) * c j *
              ((-(j + m + 1 : ℤ) : ℂ) * y ^ (-(j + m + 2 : ℤ))) := by ring
      simp
    have hg' : ∀ j : ℕ, ∀ y ∈ Metric.ball w₀ ρ, ‖g' j y‖ ≤ u j := by
      intro j y hy
      have hzpow_norm : ‖y ^ (-(j + m + 2 : ℤ))‖ ≤ R_min⁻¹ ^ (j + m + 2) := by
        have hcast_z : -(j + m + 2 : ℤ) = -((j + m + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [norm_zpow, hcast_z, zpow_neg, zpow_natCast, inv_pow]
        exact inv_anti₀ (pow_pos hR_min_pos _) (pow_le_pow_left₀ hR_min_pos.le (hR_min_le y hy) _)
      have hdesc : ((j + m + 1).descFactorial (m + 1) : ℝ) ≤
          (j + (m + 1) : ℝ) ^ (m + 1) := by
        calc ((j + m + 1).descFactorial (m + 1) : ℝ) ≤ ((j + m + 1 : ℕ) : ℝ) ^ (m + 1) :=
              descFactorial_le_pow_real (j + m + 1) (m + 1)
          _ = (j + (m + 1) : ℝ) ^ (m + 1) := by push_cast; ring
      have hgeom : R_min⁻¹ ^ j = (R_min⁻¹ / r₀) ^ j * r₀ ^ j := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero j hr₀.ne')]
      calc ‖g' j y‖
          = 1 * ((j + m + 1).descFactorial (m + 1) : ℝ) *
              ‖c j‖ * ‖y ^ (-(j + m + 2 : ℤ))‖ := by
            dsimp [g']
            rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
              Complex.norm_natCast]
        _ ≤ 1 * (j + (m + 1) : ℝ) ^ (m + 1) * ‖c j‖ * R_min⁻¹ ^ (j + m + 2) := by gcongr
        _ = (R_min⁻¹ ^ (m + 2) * ((j + (m + 1) : ℝ) ^ (m + 1) * (R_min⁻¹ / r₀) ^ j)) *
              (‖c j‖ * r₀ ^ j) := by
            have hexp : j + m + 2 = (m + 2) + j := by ring
            rw [hexp, pow_add R_min⁻¹ (m + 2) j, hgeom]
            ring
        _ ≤ (R_min⁻¹ ^ (m + 2) * B) * (‖c j‖ * r₀ ^ j) := by
            have h1 : 0 ≤ R_min⁻¹ ^ (m + 2) := pow_nonneg (inv_nonneg.mpr hR_min_pos.le) (m + 2)
            have h2 : 0 ≤ ‖c j‖ * r₀ ^ j := mul_nonneg (norm_nonneg _) (pow_nonneg hr₀.le j)
            gcongr
            simpa [Nat.cast_add] using hB j
    have hg0 : Summable (fun j : ℕ ↦ g j w₀) := by
      obtain ⟨Bm, hBm0, hBm⟩ := pow_add_const_mul_geom_bounded hq0 hq1 m
      have hw₀_mem : w₀ ∈ Metric.ball w₀ ρ := Metric.mem_ball_self hρ
      refine (hc.mul_left (R_min⁻¹ ^ (m + 1) * Bm)).of_norm_bounded fun j ↦ ?_
      have hzpow_norm : ‖w₀ ^ (-(j + m + 1 : ℤ))‖ ≤ R_min⁻¹ ^ (j + m + 1) := by
        have hcast_z : -(j + m + 1 : ℤ) = -((j + m + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [norm_zpow, hcast_z, zpow_neg, zpow_natCast, inv_pow]
        exact inv_anti₀ (pow_pos hR_min_pos _)
          (pow_le_pow_left₀ hR_min_pos.le (hR_min_le w₀ hw₀_mem) _)
      have hdesc : ((j + m).descFactorial m : ℝ) ≤ (j + m : ℝ) ^ m := by
        calc ((j + m).descFactorial m : ℝ) ≤ ((j + m : ℕ) : ℝ) ^ m :=
              descFactorial_le_pow_real (j + m) m
          _ = (j + m : ℝ) ^ m := by push_cast; ring
      have hgeom : R_min⁻¹ ^ j = (R_min⁻¹ / r₀) ^ j * r₀ ^ j := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero j hr₀.ne')]
      calc ‖g j w₀‖
          = 1 * ((j + m).descFactorial m : ℝ) * ‖c j‖ * ‖w₀ ^ (-(j + m + 1 : ℤ))‖ := by
            dsimp [g]
            rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
              Complex.norm_natCast]
        _ ≤ 1 * (j + m : ℝ) ^ m * ‖c j‖ * R_min⁻¹ ^ (j + m + 1) := by gcongr
        _ = (R_min⁻¹ ^ (m + 1) * ((j + m : ℝ) ^ m * (R_min⁻¹ / r₀) ^ j)) *
              (‖c j‖ * r₀ ^ j) := by
            have hexp : j + m + 1 = (m + 1) + j := by ring
            rw [hexp, pow_add R_min⁻¹ (m + 1) j, hgeom]
            ring
        _ ≤ (R_min⁻¹ ^ (m + 1) * Bm) * (‖c j‖ * r₀ ^ j) := by
            have h1 : 0 ≤ R_min⁻¹ ^ (m + 1) := pow_nonneg (inv_nonneg.mpr hR_min_pos.le) (m + 1)
            have h2 : 0 ≤ ‖c j‖ * r₀ ^ j := mul_nonneg (norm_nonneg _) (pow_nonneg hr₀.le j)
            gcongr
            exact hBm j
    intro w hw
    have hderiv_all : ∀ y ∈ Metric.ball w₀ ρ,
        deriv (fun z : ℂ ↦ ∑' j : ℕ, g j z) y = ∑' j : ℕ, g' j y :=
      fun y hy ↦ (hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
        (convex_ball w₀ ρ).isPreconnected hg hg' (Metric.mem_ball_self hρ) hg0 hy).deriv
    have hev_deriv :
        deriv (iteratedDeriv m (fun y : ℂ ↦ ∑' j : ℕ, c j * y ^ (-(j + 1 : ℤ)))) =ᶠ[𝓝 w]
          fun y : ℂ ↦ ∑' j : ℕ, g' j y := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
      have hev_y : iteratedDeriv m (fun z : ℂ ↦ ∑' j : ℕ, c j * z ^ (-(j + 1 : ℤ))) =ᶠ[𝓝 y]
          fun z : ℂ ↦ ∑' j : ℕ, g j z := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        exact ih z hz
      rw [hev_y.deriv_eq, hderiv_all y hy]
    rw [iteratedDeriv_succ, hev_deriv.self_of_nhds]
    dsimp [g']
    refine tsum_congr fun j ↦ ?_
    push_cast
    ring

/-- Analyticity at infinity ($z = 0$ in the inverted variable $z = t^{-1}$) of the higher-order
ratio approximation `complexHigherRatio v k z⁻¹` for any `k ≥ 1` (Proposition 2.4). -/
theorem analyticAt_complexHigherRatio_inv (v : Fin n → ℤ) {k : ℕ} (hk : 1 ≤ k) :
    let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    AnalyticAt ℂ
      (fun z : ℂ ↦ if z = 0 then (vecMax vr : ℂ) else complexHigherRatio v k z⁻¹) 0 := by
  intro vr
  set g : ℂ → ℂ := fun z ↦
    (vecMax vr : ℂ) - derivTailPolyComplex v z / (1 + tailPolyComplex v z)
  have hg_zero : g 0 = (vecMax vr : ℂ) := by
    simp [g, tailPolyComplex_zero, derivTailPolyComplex_zero]
  have hg_an : AnalyticAt ℂ g 0 := by
    refine analyticAt_const.sub ((analyticAt_derivTailPolyComplex v 0).div
      (analyticAt_const.add (analyticAt_tailPolyComplex v 0)) ?_)
    rw [tailPolyComplex_zero, add_zero]
    exact one_ne_zero
  set c : ℕ → ℂ := fun j ↦ iteratedDeriv j g 0 / (j.factorial : ℂ)
  have hc0 : c 0 = (vecMax vr : ℂ) := by
    simp [c, hg_zero]
  have hps_g : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ c) 0 :=
    hg_an.hasFPowerSeriesAt
  obtain ⟨r, hball⟩ := hps_g
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hball.r_pos
  have hr₀_real : (0 : ℝ) < (r₀ : ℝ) := ENNReal.coe_pos.mp hr₀_pos
  have hsum_r₀ : Summable (fun j : ℕ ↦ ‖c j‖ * (r₀ : ℝ) ^ j) := by
    have hs := (hball.hasSum (y := ((r₀ : ℝ) : ℂ)) (by
      have hnorm : ‖((r₀ : ℝ) : ℂ)‖ = (r₀ : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_real]
      rw [mem_eball_zero_iff, ← ofReal_norm, hnorm, ENNReal.ofReal_coe_nnreal]
      exact hr₀_lt)).summable
    have hs' : Summable (fun j : ℕ ↦ c j * ((r₀ : ℝ) : ℂ) ^ j) := by
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pow_pos hr₀_real _)] using hs'.norm
  have hcont_den : ContinuousAt (fun z : ℂ ↦ 1 + tailPolyComplex v z) 0 :=
    (analyticAt_const.add (analyticAt_tailPolyComplex v 0)).continuousAt
  have hev_ne : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + tailPolyComplex v z ≠ 0 := by
    refine hcont_den.eventually_ne ?_
    rw [tailPolyComplex_zero, add_zero]
    exact one_ne_zero
  rw [Metric.eventually_nhds_iff] at hev_ne
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hev_ne
  set r₂ : ℝ := min (r₀ : ℝ) r₁
  have hr₂_pos : 0 < r₂ := lt_min hr₀_real hr₁_pos
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  set d : ℕ → ℂ := fun j ↦ ((j + m).choose m : ℂ) * c j
  refine ⟨FormalMultilinearSeries.ofScalars ℂ d, ?_⟩
  rw [hasFPowerSeriesAt_iff, Metric.eventually_nhds_iff]
  refine ⟨r₂, hr₂_pos, fun {z} hz ↦ ?_⟩
  rw [zero_add]
  have hz_lt_r₂ : ‖z‖ < r₂ := by simpa [dist_zero_right] using hz
  by_cases hz0 : z = 0
  · subst hz0
    simp only [↓reduceIte]
    have hsingle : HasSum (fun j : ℕ ↦ (0 : ℂ) ^ j •
        (FormalMultilinearSeries.ofScalars ℂ d).coeff j)
        ((0 : ℂ) ^ 0 • (FormalMultilinearSeries.ofScalars ℂ d).coeff 0) := by
      refine hasSum_single 0 fun j hj ↦ ?_
      rw [zero_pow hj, zero_smul]
    convert hsingle using 1
    simp [d, hc0]
  · simp only [hz0, ↓reduceIte]
    set w₀ : ℂ := z⁻¹
    have hw₀_ne : w₀ ≠ 0 := inv_ne_zero hz0
    have hw₀_norm : ‖w₀‖ = ‖z‖⁻¹ := norm_inv z
    have hnorm_w₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
    have hw₀_inv_lt : ‖w₀‖⁻¹ < r₂ := by
      rw [hw₀_norm, inv_inv]
      exact hz_lt_r₂
    have hw₀_inv_r₀ : ‖w₀‖⁻¹ < (r₀ : ℝ) := hw₀_inv_lt.trans_le (min_le_left _ _)
    set ρ : ℝ := (‖w₀‖ - r₂⁻¹) / 2
    have hr₂_inv_lt : r₂⁻¹ < ‖w₀‖ := inv_lt_of_inv_lt₀ hnorm_w₀_pos hw₀_inv_lt
    have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
    have hρ_lt_w₀ : ρ < ‖w₀‖ := by
      have : 0 < r₂⁻¹ := inv_pos.mpr hr₂_pos
      dsimp [ρ]
      linarith
    have hR_min_r₂ : (‖w₀‖ - ρ)⁻¹ < r₂ := by
      have hsub_gt : r₂⁻¹ < ‖w₀‖ - ρ := by dsimp [ρ]; linarith
      exact inv_lt_of_inv_lt₀ hr₂_pos hsub_gt
    have hR_min_r₀ : (‖w₀‖ - ρ)⁻¹ < (r₀ : ℝ) := hR_min_r₂.trans_le (min_le_left _ _)
    have hball_eq : ∀ w ∈ Metric.ball w₀ ρ,
        ((∑ i : Fin n, (v i : ℂ) * w ^ (v i - 1)) / (∑ i : Fin n, w ^ (v i))) =
          ∑' j : ℕ, c j * w ^ (-(j + 1 : ℤ)) := by
      intro w hw
      have hdist : ‖w - w₀‖ < ρ := by simpa [dist_eq_norm] using hw
      have hw_ge : ‖w₀‖ - ρ ≤ ‖w‖ := by
        have hsub : ‖w₀‖ - ‖w‖ ≤ ‖w₀ - w‖ := norm_sub_norm_le w₀ w
        rw [norm_sub_rev] at hsub
        linarith
      have hw_ne : w ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hw_ge
        linarith
      have hwinv_lt_r₂ : ‖w⁻¹‖ < r₂ := by
        rw [norm_inv]
        exact (inv_anti₀ (by linarith) hw_ge).trans_lt hR_min_r₂
      have hwinv_r₁ : dist w⁻¹ 0 < r₁ := by
        simpa [dist_zero_right] using hwinv_lt_r₂.trans_le (min_le_right _ _)
      have hwinv_r : ‖w⁻¹‖ₑ < r := by
        have hlt : ‖w⁻¹‖ < (r₀ : ℝ) := hwinv_lt_r₂.trans_le (min_le_left _ _)
        have h1 : ‖w⁻¹‖ₑ < ENNReal.ofReal (r₀ : ℝ) := by
          rw [← ofReal_norm]
          exact (ENNReal.ofReal_lt_ofReal_iff hr₀_real).mpr hlt
        rw [ENNReal.ofReal_coe_nnreal] at h1
        exact h1.trans hr₀_lt
      have hg_sum : HasSum (fun j : ℕ ↦ c j * (w⁻¹) ^ j) (g w⁻¹) := by
        have hs := hball.hasSum (y := w⁻¹) (mem_eball_zero_iff.mpr hwinv_r)
        rw [zero_add] at hs
        convert hs using 1
        ext j
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
      rw [complexLogDeriv_inv_eq v hw_ne (hr₁ (y := w⁻¹) hwinv_r₁)]
      change w⁻¹ * g w⁻¹ = ∑' j : ℕ, c j * w ^ (-(j + 1 : ℤ))
      rw [← hg_sum.tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_neg_one]
      have hexp : (-1 : ℤ) + -(j : ℤ) = -(j + 1 : ℤ) := by ring
      calc w ^ (-1 : ℤ) * (c j * w ^ (-(j : ℤ)))
          = c j * (w ^ (-1 : ℤ) * w ^ (-(j : ℤ))) := by ring
        _ = c j * w ^ (-(j + 1 : ℤ)) := by rw [← zpow_add₀ hw_ne, hexp]
    have hev_w₀ : ((fun w : ℂ ↦
        (∑ i : Fin n, (v i : ℂ) * w ^ (v i - 1)) / (∑ i : Fin n, w ^ (v i)))) =ᶠ[𝓝 w₀]
        fun w : ℂ ↦ ∑' j : ℕ, c j * w ^ (-(j + 1 : ℤ)) := by
      filter_upwards [Metric.ball_mem_nhds w₀ hρ_pos] with w hw
      exact hball_eq w hw
    have hiter_w₀ := iteratedDeriv_tsum_zpow_complex hρ_pos hρ_lt_w₀ hr₀_real
      hR_min_r₀ hsum_r₀ m w₀ (Metric.mem_ball_self hρ_pos)
    have hchr : complexHigherRatio v (m + 1) w₀ =
        ∑' j : ℕ, z ^ j • (FormalMultilinearSeries.ofScalars ℂ d).coeff j := by
      rw [complexHigherRatio_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
        Nat.add_sub_cancel, hev_w₀.iteratedDeriv_eq, hiter_w₀, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
      dsimp [d, w₀]
      have hsign : (-z⁻¹) ^ (m + 1) * (-1 : ℂ) ^ m = -(z⁻¹ ^ (m + 1)) := by
        rw [neg_pow, pow_succ (-1 : ℂ) m]
        have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          norm_num
        calc (-1 : ℂ) ^ m * -1 * z⁻¹ ^ (m + 1) * (-1 : ℂ) ^ m
            = -(((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * z⁻¹ ^ (m + 1)) := by ring
          _ = -(z⁻¹ ^ (m + 1)) := by rw [hsq, one_mul]
      have hpow : z⁻¹ ^ (m + 1) * (z⁻¹) ^ (-(j + m + 1 : ℤ)) = z ^ j := by
        rw [← zpow_natCast, ← zpow_add₀ hw₀_ne, inv_zpow', neg_add, neg_neg]
        have hexp : -((m + 1 : ℕ) : ℤ) + (j + m + 1 : ℤ) = (j : ℤ) := by push_cast; ring
        rw [hexp, zpow_natCast]
      have hbin : ((j + m).descFactorial m : ℂ) / (m.factorial : ℂ) =
          ((j + m).choose m : ℂ) := by
        have hnat : (j + m).descFactorial m = (j + m).choose m * m.factorial :=
          Nat.descFactorial_eq_factorial_mul_choose (j + m) m |>.trans (mul_comm _ _)
        have hcast : ((j + m).descFactorial m : ℂ) =
            ((j + m).choose m : ℂ) * (m.factorial : ℂ) := by
          exact_mod_cast hnat
        have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        rw [hcast, mul_div_cancel_right₀ _ hfac]
      calc -((-z⁻¹) ^ (m + 1) / (m.factorial : ℂ)) *
            ((-1 : ℂ) ^ m * ((j + m).descFactorial m : ℂ) *
              c j * (z⁻¹) ^ (-(j + m + 1 : ℤ)))
          = ((-((-z⁻¹) ^ (m + 1) * (-1 : ℂ) ^ m) * (z⁻¹) ^ (-(j + m + 1 : ℤ))) *
              (((j + m).descFactorial m : ℂ) / (m.factorial : ℂ))) * c j := by ring
        _ = z ^ j * (((j + m).choose m : ℂ) * c j) := by
            rw [hsign, neg_neg, hpow, hbin]
            ring
    rw [hchr]
    -- show summability at `z`
    have hsumm_z : Summable (fun j : ℕ ↦
        z ^ j • (FormalMultilinearSeries.ofScalars ℂ d).coeff j) := by
      have hq_z : ‖z‖ / (r₀ : ℝ) < 1 :=
        (div_lt_one hr₀_real).mpr (hz_lt_r₂.trans_le (min_le_left _ _))
      obtain ⟨Bz, _, hBz⟩ := pow_add_const_mul_geom_bounded
        (div_nonneg (norm_nonneg z) hr₀_real.le) hq_z m
      refine (hsum_r₀.mul_left Bz).of_norm_bounded fun j ↦ ?_
      rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, norm_mul, norm_pow]
      dsimp [d]
      rw [norm_mul, Complex.norm_natCast]
      have hchoose : ((j + m).choose m : ℝ) ≤ (j + m : ℝ) ^ m := by
        have hle : (j + m).choose m ≤ (j + m).descFactorial m := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)
        calc ((j + m).choose m : ℝ) ≤ ((j + m).descFactorial m : ℝ) := by exact_mod_cast hle
          _ ≤ ((j + m : ℕ) : ℝ) ^ m := descFactorial_le_pow_real (j + m) m
          _ = (j + m : ℝ) ^ m := by push_cast; ring
      have hgeom : ‖z‖ ^ j = (‖z‖ / (r₀ : ℝ)) ^ j * (r₀ : ℝ) ^ j := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero j hr₀_real.ne')]
      calc ‖z‖ ^ j * (((j + m).choose m : ℝ) * ‖c j‖)
          ≤ ‖z‖ ^ j * ((j + m : ℝ) ^ m * ‖c j‖) := by gcongr
        _ = ((j + m : ℝ) ^ m * (‖z‖ / (r₀ : ℝ)) ^ j) * (‖c j‖ * (r₀ : ℝ) ^ j) := by
            rw [hgeom]
            ring
        _ ≤ Bz * (‖c j‖ * (r₀ : ℝ) ^ j) := by
            have h2 : 0 ≤ ‖c j‖ * (r₀ : ℝ) ^ j :=
              mul_nonneg (norm_nonneg _) (pow_nonneg hr₀_real.le j)
            gcongr
            exact hBz j
    exact hsumm_z.hasSum

/-- Relation between the $\log t$-norm and `logApprox` of the componentwise log-absolute value
vector for entrywise positive vectors (Proposition 2.4, eq. (10)). -/
theorem pNorm_eq_vecMax_mul_exp (v : Fin n → ℝ) (hv : ∀ i : Fin n, 0 < v i)
    {t : ℝ} (ht : 1 < t) :
    pNorm v (Real.log t) =
      vecMax v * Real.exp (logApprox (fun i ↦ Real.log |v i|) t - Real.log (vecMax v)) := by
  have hv_ne : ∀ i : Fin n, v i ≠ 0 := fun i ↦ (hv i).ne'
  have hM_pos : 0 < vecMax v := by
    obtain ⟨i₀, hi₀⟩ := exists_eq_vecMax v
    exact hi₀ ▸ hv i₀
  conv_lhs =>
    rw [pNorm_eq_exp_logApprox_log_abs v ht hv_ne,
      show logApprox (fun i ↦ Real.log |v i|) t =
        Real.log (vecMax v) +
          (logApprox (fun i ↦ Real.log |v i|) t - Real.log (vecMax v)) by ring,
      Real.exp_add, Real.exp_log hM_pos]

end PropExpansions

/-! ### Remark 2.6: Cauchy integral representation at infinity -/

section RemarkCauchy

variable {n : ℕ} [NeZero n]

/-- Cauchy integral formula around $z = 0$ recovering `vecMax vr` from the inverted higher-order
ratio approximation `complexHigherRatio v k z⁻¹` for any `k ≥ 1` (Remark 2.6, eq. (11)). -/
theorem circleIntegral_higherRatio_inv (v : Fin n → ℤ) {k : ℕ} (hk : 1 ≤ k) :
    let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    ∃ r > 0,
      (2 * Real.pi * Complex.I)⁻¹ •
        (∮ z in C(0, r), z⁻¹ • complexHigherRatio v k z⁻¹) = (vecMax vr : ℂ) := by
  intro vr
  set F : ℂ → ℂ := fun z ↦
    if z = 0 then (vecMax vr : ℂ) else complexHigherRatio v k z⁻¹
  have hF_an : AnalyticAt ℂ F 0 := analyticAt_complexHigherRatio_inv v hk
  obtain ⟨r₀, hr₀_pos, hF_on⟩ := hF_an.exists_ball_analyticOnNhd
  set r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  refine ⟨r, hr_pos, ?_⟩
  have hdiff : DifferentiableOn ℂ F (Metric.closedBall 0 r) := by
    intro z hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hz_le : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      dsimp [r] at hz_le
      linarith
    exact (hF_on z hz_ball).differentiableAt.differentiableWithinAt
  have hcauchy : (∮ z in C(0, r), (z - 0)⁻¹ • F z) = (2 * Real.pi * Complex.I) • F 0 :=
    hdiff.circleIntegral_sub_inv_smul (Metric.mem_ball_self hr_pos)
  have hcongr : (∮ z in C(0, r), z⁻¹ • complexHigherRatio v k z⁻¹) =
      ∮ z in C(0, r), (z - 0)⁻¹ • F z := by
    refine circleIntegral.integral_congr hr_pos.le fun z hz ↦ ?_
    have hz_ne : z ≠ 0 := by
      intro h0
      rw [mem_sphere_iff_norm, sub_zero, h0, norm_zero] at hz
      linarith
    simp [F, hz_ne]
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hcongr, hcauchy, inv_smul_smul₀ h2pi]
  simp [F]

end RemarkCauchy

end Papers.arxiv_2306_11506
