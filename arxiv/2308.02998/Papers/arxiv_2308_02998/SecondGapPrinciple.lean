/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Dolce, "A note on some Diophantine
   inequalities over adelic curves", arXiv:2308.02998, https://arxiv.org/abs/2308.02998.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AdelicCurve.DysonApproximation
public import Papers.arxiv_2308_02998.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.Transcendental.Lindemann.Theorem

/-!
# Diophantine Inequalities over Adelic Curves: Second Gap Principle

This module formalizes Section 3.2 (Definition 3.3 on logarithmic length, the parameter bounds for
`N` and `Γ`, the adelic Dyson `h`-gap contradiction `\label{eq:h_gap}`, general real-line
covering lemmas, and the repaired second gap principle `\label{prop:gap2}`) of Paolo Dolce,
*A note on some Diophantine inequalities over adelic curves*
(`Dioph_Inequalities.tex`).

## Main declarations

* `Papers.arxiv_2308_02998.logLength`, `Papers.arxiv_2308_02998.logLength_def`,
  `Papers.arxiv_2308_02998.logLength_nonneg`, `Papers.arxiv_2308_02998.logLength_pos`,
  `Papers.arxiv_2308_02998.logLength_lt_div`: logarithmic length `Real.log (b / a)` (Definition 3.3)
  and its positivity and ratio upper bound.
* `Papers.arxiv_2308_02998.two_one_sq_mul_log_lt_ceil`: strict ceiling bound
  `21 ^ 2 * Real.log (2 * n) < Nat.ceil (21 ^ 2 * Real.log (2 * n))` via Lindemann–Weierstrass
  (`TauCeti.linearIndependent_exp`).
* `Papers.arxiv_2308_02998.dyson_threshold_lt_dysonDim`,
  `Papers.arxiv_2308_02998.three_hundred_six_le_dysonDim`,
  `Papers.arxiv_2308_02998.two_add_seven_sqrt_div_le`,
  `Papers.arxiv_2308_02998.one_le_two_mul_factorial_div`,
  `Papers.arxiv_2308_02998.one_lt_gammaScale`,
  `Papers.arxiv_2308_02998.sixteen_le_dysonScale_threshold`,
  `Papers.arxiv_2308_02998.mem_bigApproxSolSet_log_iff`: parameter bounds for the Dyson dimension
  `N`, the scale parameter `Γ = 8 * n * N ^ 2 * N!`, and the height threshold `Real.log A`.
* `Papers.arxiv_2308_02998.no_hGap_chain_of_isApproxSol`: Dyson `h`-gap contradiction
  (`\label{eq:h_gap}`) ruling out `N` large solutions `β j` with
  `Γ * X.logHeight (β j) ≤ X.logHeight (β (j + 1))` under
  `4 ^ (2 * N!) * ∏ H(α_i) ^ (2 * N! / n) ≤ A`.
* `Papers.arxiv_2308_02998.exists_Icc_cover_of_no_strict_chain`,
  `Papers.arxiv_2308_02998.exists_Ico_cover_of_min_exists`: general real-line covering lemmas by
  at most `N - 1` intervals `[a, Γ * a]` or `[a, Γ * a)`.
* `Papers.arxiv_2308_02998.exists_interval_cover_of_isApproxSol`,
  `Papers.arxiv_2308_02998.exists_Ico_cover_of_isApproxSol_of_min`: repaired second gap principle
  (`\label{prop:gap2}`) and its half-open ratio-interval variant for downstream cardinality bounds.

## Source correspondence

* `Dioph_Inequalities.tex`:
  * Definition 3.3: `Papers.arxiv_2308_02998.logLength`, `Papers.arxiv_2308_02998.logLength_def`,
    `Papers.arxiv_2308_02998.logLength_nonneg`, `Papers.arxiv_2308_02998.logLength_pos`,
    `Papers.arxiv_2308_02998.logLength_lt_div`.
  * `\label{eq:h_gap}`: `Papers.arxiv_2308_02998.no_hGap_chain_of_isApproxSol`.
  * `\label{prop:gap2}`: `Papers.arxiv_2308_02998.exists_interval_cover_of_isApproxSol`,
    `Papers.arxiv_2308_02998.exists_Ico_cover_of_isApproxSol_of_min`.

## Formalization notes

* In `\label{prop:gap2}` (`Dioph_Inequalities.tex`), the parameter
  inequality is written in the reversed direction `A ≤ 4 ^ (2 * N!) * ∏ H(α_i) ^ (2 * N! / n)`,
  whereas the derivation of `\label{eq:h_gap}` and the column-bounding inequality require
  `4 ^ (2 * N!) * ∏ H(α_i) ^ (2 * N! / n) ≤ A` so that `log ρ_j ≤ h(β_j) + log A`.
* The repaired covering conclusion separates the ratio bound `b_k / a_k ≤ Γ` (so `a_k, b_k` cover
  all large solution heights with `b_k = Γ * a_k` and `logLength (a_k) (b_k) < Γ`) from the
  logarithmic-length bound `Real.log (b_k / a_k) ≤ Γ`, since `logLength (a_k) (b_k) ≤ Γ` allows
  ratios `b_k / a_k` up to `Real.exp Γ` rather than `Γ`.
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2308_02998

/-! ### Logarithmic length (Definition 3.3) -/

section LogLength

/-- The **logarithmic length** of an interval with positive endpoints `a` and `b`, defined as
`Real.log (b / a)`. -/
noncomputable def logLength (a b : ℝ) : ℝ :=
  Real.log (b / a)

/-- Defining equation of `Papers.arxiv_2308_02998.logLength`. -/
theorem logLength_def (a b : ℝ) : logLength a b = Real.log (b / a) :=
  rfl

/-- For `0 < a ≤ b`, `logLength a b` is nonnegative. -/
theorem logLength_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : 0 ≤ logLength a b := by
  rw [logLength_def]
  exact Real.log_nonneg ((one_le_div ha).mpr hab)

/-- For `0 < a < b`, `logLength a b` is strictly positive. -/
theorem logLength_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) : 0 < logLength a b := by
  rw [logLength_def]
  exact Real.log_pos ((one_lt_div ha).mpr hab)

/-- For `0 < a ≤ b`, `logLength a b` is strictly less than the ratio `b / a`. -/
theorem logLength_lt_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : logLength a b < b / a := by
  rw [logLength_def]
  have hpos : 0 < b / a := div_pos (ha.trans_le hab) ha
  linarith [Real.log_le_sub_one_of_pos hpos]

end LogLength

/-! ### Lindemann–Weierstrass strict ceiling and parameter bounds -/

section ParameterBounds

/-- For `1 ≤ n`, `(21 : ℝ) ^ 2 * Real.log (2 * n)` is strictly smaller than its ceiling, proved
by contradiction via Lindemann–Weierstrass (`TauCeti.linearIndependent_exp`). -/
theorem two_one_sq_mul_log_lt_ceil {n : ℕ} (hn : 1 ≤ n) :
    (21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ)) <
      (Nat.ceil ((21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ))) : ℝ) := by
  by_contra hnot
  push Not at hnot
  set x : ℝ := (21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ))
  set k : ℕ := Nat.ceil x
  have heq : x = (k : ℝ) := le_antisymm (Nat.le_ceil x) hnot
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n_gt_one : (1 : ℝ) < 2 * (n : ℝ) := by linarith
  have hx_pos : 0 < x := mul_pos (by norm_num) (Real.log_pos h2n_gt_one)
  have hk_pos : 0 < k := Nat.ceil_pos.mpr hx_pos
  have hlog_pow : Real.log ((2 * (n : ℝ)) ^ 441) = (k : ℝ) := by
    rw [Real.log_pow]
    have h441 : ((441 : ℕ) : ℝ) = (21 : ℝ) ^ 2 := by norm_num
    rw [h441, ← heq]
  set M : ℕ := (2 * n) ^ 441
  have hexp_real : Real.exp (k : ℝ) = (M : ℝ) := by
    rw [← hlog_pow, Real.exp_log (pow_pos (by linarith) 441)]
    dsimp only [M]
    push_cast
    rfl
  have hexp_complex : Complex.exp ((k : integralClosure ℚ ℂ) : ℂ) = (M : ℂ) := by
    have hcoe : ((k : integralClosure ℚ ℂ) : ℂ) = ((k : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcoe, ← Complex.ofReal_exp, hexp_real, Complex.ofReal_natCast]
  let u : Bool → integralClosure ℚ ℂ := fun b ↦ if b then 0 else (k : integralClosure ℚ ℂ)
  have hu_inj : u.Injective := by
    intro b₁ b₂ hb
    cases b₁ <;> cases b₂
    · rfl
    · simp only [u, Bool.false_eq_true, ↓reduceIte] at hb
      rw [Nat.cast_eq_zero] at hb
      exact absurd hb hk_pos.ne'
    · simp only [u, Bool.false_eq_true, ↓reduceIte] at hb
      have hk0 : (k : integralClosure ℚ ℂ) = 0 := hb.symm
      rw [Nat.cast_eq_zero] at hk0
      exact absurd hk0 hk_pos.ne'
    · rfl
  have hli := TauCeti.linearIndependent_exp u hu_inj
  let c : Bool → integralClosure ℚ ℂ := fun b ↦ if b then -(M : integralClosure ℚ ℂ) else 1
  have hsum : ∑ b : Bool, c b • Complex.exp (u b) = 0 := by
    rw [Fintype.sum_bool]
    simp only [c, u, ↓reduceIte, Bool.false_eq_true, Subalgebra.coe_zero, Complex.exp_zero,
      Subalgebra.smul_def, Subalgebra.coe_one, hexp_complex]
    push_cast
    rw [smul_eq_mul, smul_eq_mul, mul_one, one_mul, neg_add_cancel]
  have hfalse := Fintype.linearIndependent_iff.mp hli c hsum false
  simp only [c, Bool.false_eq_true, ↓reduceIte, one_ne_zero] at hfalse

/-- For `1 ≤ n` and any `ε : ℝ`, `21 ^ 2 * Real.log (2 * n)` is strictly less than the Dyson
dimension `N = max ⌈21 ^ 2 * Real.log (2 * n)⌉ ⌈49 * Real.log (2 * n) / ε ^ 2⌉`. -/
theorem dyson_threshold_lt_dysonDim {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    let N := max (Nat.ceil ((21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ))))
      (Nat.ceil (49 * Real.log (2 * (n : ℝ)) / ε ^ 2))
    (21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ)) < (N : ℝ) := by
  intro N
  have hlt := two_one_sq_mul_log_lt_ceil hn
  have hle : Nat.ceil ((21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ))) ≤ N := le_max_left _ _
  exact hlt.trans_le (Nat.cast_le.mpr hle)

/-- For `1 ≤ n` and any `ε : ℝ`, the Dyson dimension `N` is at least `306`. -/
theorem three_hundred_six_le_dysonDim {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    let N := max (Nat.ceil ((21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ))))
      (Nat.ceil (49 * Real.log (2 * (n : ℝ)) / ε ^ 2))
    306 ≤ N := by
  intro N
  refine le_trans ?_ (le_max_left _ _)
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_le : Real.log 2 ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log zero_lt_two (by linarith)
  have h305 : (305 : ℝ) < (21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ)) := by
    have h2 := Real.log_two_gt_d9
    nlinarith
  exact Nat.lt_ceil.mpr h305

/-- For `1 ≤ n` and `0 < ε`, the Dyson error term `2 + 7 * √(log (2n)) / √N` is at most
`2 + ε`. -/
theorem two_add_seven_sqrt_div_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let N := max (Nat.ceil ((21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ))))
      (Nat.ceil (49 * Real.log (2 * (n : ℝ)) / ε ^ 2))
    2 + 7 * Real.sqrt (Real.log (2 * (n : ℝ))) / Real.sqrt (N : ℝ) ≤ 2 + ε := by
  intro N
  have hN306 : 306 ≤ N := three_hundred_six_le_dysonDim hn ε
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (by omega : 0 < N)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hceil_le : 49 * Real.log (2 * (n : ℝ)) / ε ^ 2 ≤ (N : ℝ) := by
    have hle : Nat.ceil (49 * Real.log (2 * (n : ℝ)) / ε ^ 2) ≤ N := le_max_right _ _
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hle)
  have hmul : 49 * Real.log (2 * (n : ℝ)) ≤ ε ^ 2 * (N : ℝ) := by
    rw [div_le_iff₀ (sq_pos_of_pos hε)] at hceil_le
    linarith
  have hsqrt : Real.sqrt (49 * Real.log (2 * (n : ℝ))) ≤ Real.sqrt (ε ^ 2 * (N : ℝ)) :=
    Real.sqrt_le_sqrt hmul
  have hlhs : Real.sqrt (49 * Real.log (2 * (n : ℝ))) =
      7 * Real.sqrt (Real.log (2 * (n : ℝ))) := by
    rw [show (49 : ℝ) = (7 : ℝ) ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 7),
      Real.sqrt_sq (by norm_num)]
  have hrhs : Real.sqrt (ε ^ 2 * (N : ℝ)) = ε * Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
  rw [hlhs, hrhs] at hsqrt
  have hdiv : 7 * Real.sqrt (Real.log (2 * (n : ℝ))) / Real.sqrt (N : ℝ) ≤ ε :=
    (div_le_iff₀ hsqrt_pos).mpr hsqrt
  linarith

private lemma three_pow_le_factorial {k : ℕ} (hk : 7 ≤ k) : 3 ^ k ≤ k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

/-- For `1 ≤ n` and any `ε : ℝ`, `1 ≤ 2 * (N.factorial : ℝ) / (n : ℝ)`. -/
theorem one_le_two_mul_factorial_div {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    let N := max (Nat.ceil ((21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ))))
      (Nat.ceil (49 * Real.log (2 * (n : ℝ)) / ε ^ 2))
    1 ≤ 2 * (N.factorial : ℝ) / (n : ℝ) := by
  intro N
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN306 : 306 ≤ N := three_hundred_six_le_dysonDim hn ε
  have hthresh : (21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ)) < (N : ℝ) :=
    dyson_threshold_lt_dysonDim hn ε
  have hlog_lt : Real.log (2 * (n : ℝ)) < (N : ℝ) / 441 := by
    linarith
  have hexp_lt : 2 * (n : ℝ) < Real.exp ((N : ℝ) / 441) := by
    rw [← Real.exp_log (by linarith : 0 < 2 * (n : ℝ))]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hexp_le : Real.exp ((N : ℝ) / 441) ≤ Real.exp (N : ℝ) := by
    apply Real.exp_le_exp.mpr
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hexp_pow : Real.exp (N : ℝ) = (Real.exp 1) ^ N := by
    rw [← Real.exp_nat_mul, mul_one]
  have he_lt_3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow_lt : (Real.exp 1) ^ N < (3 : ℝ) ^ N :=
    pow_lt_pow_left₀ he_lt_3 (Real.exp_pos 1).le (by omega)
  have hfac_le : (3 : ℝ) ^ N ≤ (N.factorial : ℝ) := by
    exact_mod_cast three_pow_le_factorial (by omega : 7 ≤ N)
  have h2n_lt_fac : 2 * (n : ℝ) < (N.factorial : ℝ) := by linarith
  rw [le_div_iff₀ hn_pos]
  linarith

/-- For `1 ≤ n` and any `ε : ℝ`, `1 < Γ` where `Γ = 8 * n * N ^ 2 * N!`. -/
theorem one_lt_gammaScale {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    let N := max (Nat.ceil ((21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ))))
      (Nat.ceil (49 * Real.log (2 * (n : ℝ)) / ε ^ 2))
    let Γ := 8 * (n : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ)
    1 < Γ := by
  intro N Γ
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN_ge : (306 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (three_hundred_six_le_dysonDim hn ε)
  have hfac_ge : (1 : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have h1 : (1 : ℝ) ≤ (n : ℝ) * (N : ℝ) ^ 2 := by nlinarith
  have h2 : (1 : ℝ) ≤ (n : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ) := by nlinarith
  dsimp only [Γ]
  linarith

/-- The Dyson height-scale threshold `4 ^ (2 * N!) * ∏ i, X.mulHeight (α i) ^ (2 * N! / n)` is
always at least `16`. -/
theorem sixteen_le_dysonScale_threshold {K Ω : Type*} [Field K] [MeasurableSpace Ω]
    (X : AdelicCurve K Ω) {n : ℕ} (α : Fin n → K) (ε : ℝ) :
    let N := max (Nat.ceil ((21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ))))
      (Nat.ceil (49 * Real.log (2 * (n : ℝ)) / ε ^ 2))
    16 ≤ (4 : ℝ) ^ (2 * N.factorial) *
      ∏ i : Fin n, X.mulHeight (α i) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ)) := by
  intro N
  have h4 : (16 : ℝ) ≤ (4 : ℝ) ^ (2 * N.factorial) := by
    have h2 : 2 ≤ 2 * N.factorial := Nat.le_mul_of_pos_right 2 (Nat.factorial_pos N)
    calc
      (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
      _ ≤ (4 : ℝ) ^ (2 * N.factorial) := pow_le_pow_right₀ (by norm_num) h2
  have hprod : 1 ≤ ∏ i : Fin n, X.mulHeight (α i) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ)) := by
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one)
      fun i _ ↦ Real.one_le_rpow (X.one_le_mulHeight (α i)) (by positivity)
  nlinarith

/-- When `0 < A`, `β ∈ bigApproxSolSet X α A S θ (Real.log A)` if and only if
`IsApproxSol X α A S θ β ∧ A ≤ X.mulHeight β`. -/
theorem mem_bigApproxSolSet_log_iff {K Ω : Type*} [Field K] [MeasurableSpace Ω]
    (X : AdelicCurve K Ω) {n : ℕ} (α : Fin n → K) {A : ℝ} (S : Set Ω) (θ : Ω → ℝ)
    (hA : 0 < A) (β : K) :
    β ∈ bigApproxSolSet X α A S θ (Real.log A) ↔
      IsApproxSol X α A S θ β ∧ A ≤ X.mulHeight β := by
  rw [mem_bigApproxSolSet_iff, AdelicCurve.mulHeight_def, Real.log_le_iff_le_exp hA]

end ParameterBounds

/-! ### Core Dyson contradiction (`\label{eq:h_gap}`) -/

section DysonContradiction

private lemma four_mul_log_two_le_log_of_dysonScale {K Ω : Type*} [Field K] [MeasurableSpace Ω]
    (X : AdelicCurve K Ω) {n : ℕ} (α : Fin n → K) {A ε : ℝ} :
    let N := max (Nat.ceil ((21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ))))
      (Nat.ceil (49 * Real.log (2 * (n : ℝ)) / ε ^ 2))
    (4 : ℝ) ^ (2 * N.factorial) * ∏ i, X.mulHeight (α i) ^ (2 * (N.factorial : ℝ) / n) ≤ A →
      16 ≤ A ∧ 0 < A ∧ 4 * Real.log 2 ≤ Real.log A := by
  intro N hA_ge
  have h16_le_A : 16 ≤ A := (sixteen_le_dysonScale_threshold X α ε).trans hA_ge
  have hA_pos : 0 < A := by linarith
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h4log2_le_A : 4 * Real.log 2 ≤ Real.log A := by
    rw [← hlog16]
    exact Real.log_le_log (by norm_num) h16_le_A
  exact ⟨h16_le_A, hA_pos, h4log2_le_A⟩

/-- **Core Dyson `h`-gap contradiction** (`\label{eq:h_gap}`): on a proper normalized adelic curve
`X` over a field `K` of characteristic zero, if `4 ^ (2 * N!) * ∏ H(α_i) ^ (2 * N! / n) ≤ A`
and `2 + ε ≤ ∫ ω in S, θ ω ∂X.measure`, there cannot exist `N` solutions `β : Fin N → K` of
system `(1)` satisfying `A ≤ X.mulHeight (β j)` and
`Γ * X.logHeight (β j) ≤ X.logHeight (β (j + 1))` for all consecutive indices. -/
theorem no_hGap_chain_of_isApproxSol {K Ω : Type*} [Field K] [CharZero K] [MeasurableSpace Ω]
    (X : AdelicCurve K Ω) [X.IsProper] [X.IsNormalized]
    {n : ℕ} (hn : 1 ≤ n) {α : Fin n → K} (hα_inj : Function.Injective α)
    {A ε : ℝ} (hε : 0 < ε) {S : Set Ω} (hS : MeasurableSet S) {θ : Ω → ℝ}
    (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω) (hθ_ge : 2 + ε ≤ ∫ ω in S, θ ω ∂X.measure) :
    let N := max (Nat.ceil ((21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ))))
      (Nat.ceil (49 * Real.log (2 * (n : ℝ)) / ε ^ 2))
    let Γ := 8 * (n : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ)
    (4 : ℝ) ^ (2 * N.factorial) * ∏ i, X.mulHeight (α i) ^ (2 * (N.factorial : ℝ) / n) ≤ A →
      ¬ ∃ β : Fin N → K,
        (∀ j : Fin N, IsApproxSol X α A S θ (β j) ∧ A ≤ X.mulHeight (β j)) ∧
        (∀ j : Fin N, (hj : j.1 + 1 < N) →
          Γ * X.logHeight (β j) ≤ X.logHeight (β ⟨j.1 + 1, hj⟩)) := by
  intro N Γ hA_ge ⟨β, hβ_sol, hβ_gap⟩
  have hθ_int : IntegrableOn θ S X.measure := by
    by_contra hnot
    have hzero : ∫ ω in S, θ ω ∂X.measure = 0 := MeasureTheory.integral_undef hnot
    linarith
  obtain ⟨-, hA_pos, -⟩ := four_mul_log_two_le_log_of_dysonScale X α hA_ge
  have hlogA_le_h : ∀ j : Fin N, Real.log A ≤ X.logHeight (β j) := fun j ↦ by
    rw [← X.log_mulHeight (β j)]
    exact Real.log_le_log hA_pos (hβ_sol j).2
  have hα_lt_A : ∀ i : Fin n, X.mulHeight (α i) < A := by
    intro i
    have hexp_ge : 1 ≤ 2 * (N.factorial : ℝ) / (n : ℝ) := one_le_two_mul_factorial_div hn ε
    have hH_le_rpow : X.mulHeight (α i) ≤
        X.mulHeight (α i) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ)) := by
      calc
        X.mulHeight (α i) = X.mulHeight (α i) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ X.mulHeight (α i) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (X.one_le_mulHeight (α i)) hexp_ge
    have hrpow_le_prod : X.mulHeight (α i) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ)) ≤
        ∏ k : Fin n, X.mulHeight (α k) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest : 1 ≤ ∏ k ∈ Finset.univ.erase i,
          X.mulHeight (α k) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ)) := by
        simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one)
          fun k _ ↦ Real.one_le_rpow (X.one_le_mulHeight (α k)) (by positivity)
      exact le_mul_of_one_le_right
        (Real.rpow_nonneg (X.mulHeight_pos (α i)).le _) hrest
    have h4_ge : (16 : ℝ) ≤ (4 : ℝ) ^ (2 * N.factorial) := by
      have h2 : 2 ≤ 2 * N.factorial := Nat.le_mul_of_pos_right 2 (Nat.factorial_pos N)
      calc
        (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
        _ ≤ (4 : ℝ) ^ (2 * N.factorial) := pow_le_pow_right₀ (by norm_num) h2
    have hmul_le : 16 * X.mulHeight (α i) ≤ A := by
      calc
        16 * X.mulHeight (α i) ≤ (4 : ℝ) ^ (2 * N.factorial) *
            ∏ k : Fin n, X.mulHeight (α k) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ)) :=
          mul_le_mul h4_ge (hH_le_rpow.trans hrpow_le_prod) (X.mulHeight_pos (α i)).le
            (by positivity)
        _ ≤ A := hA_ge
    linarith [X.one_le_mulHeight (α i)]
  let αMat : Fin n → Fin N → K := fun i _ ↦ α i
  have hdistinct : AdelicCurve.HasComponentwiseDistinctRows αMat β := by
    rw [AdelicCurve.hasComponentwiseDistinctRows_iff]
    refine ⟨fun _ h₁ h₂ hne heq ↦ hne (hα_inj heq), fun j i heq ↦ ?_⟩
    have hlt : X.mulHeight (α i) < X.mulHeight (β j) := (hα_lt_A i).trans_le (hβ_sol j).2
    dsimp only [αMat] at heq
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hlog_scale_le_A : 2 * (N.factorial : ℝ) * Real.log 4 +
      (2 * (N.factorial : ℝ) / (n : ℝ)) * ∑ i : Fin n, X.logHeight (α i) ≤ Real.log A := by
    have h4_ne : (4 : ℝ) ^ (2 * N.factorial) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hrpow_ne : ∀ i : Fin n,
        X.mulHeight (α i) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ)) ≠ 0 :=
      fun i ↦ (Real.rpow_pos_of_pos (X.mulHeight_pos (α i)) _).ne'
    have hprod_ne :
        (∏ i : Fin n, X.mulHeight (α i) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hrpow_ne i
    have hprod_pos :
        0 < (4 : ℝ) ^ (2 * N.factorial) *
          ∏ i : Fin n, X.mulHeight (α i) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ)) :=
      mul_pos (pow_pos (by norm_num) _)
        (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (X.mulHeight_pos (α i)) _)
    have hlog := Real.log_le_log hprod_pos hA_ge
    rw [Real.log_mul h4_ne hprod_ne, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
      Real.log_prod fun i _ ↦ hrpow_ne i] at hlog
    have hsum :
        ∑ i : Fin n, Real.log (X.mulHeight (α i) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ))) =
          (2 * (N.factorial : ℝ) / (n : ℝ)) * ∑ i : Fin n, X.logHeight (α i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.log_rpow (X.mulHeight_pos (α i)), X.log_mulHeight]
    rwa [hsum] at hlog
  have hlog_rho_le : ∀ j : Fin N,
      Real.log (X.boxRho αMat β j) ≤ X.logHeight (β j) + Real.log A := fun j ↦ by
    rw [X.log_boxRho_eq αMat β j]
    dsimp only [αMat]
    linarith
  have hgap : X.HasHGap αMat β := by
    rw [AdelicCurve.hasHGap_iff]
    intro j hj
    have hrho_le_2h : Real.log (X.boxRho αMat β j) ≤ 2 * X.logHeight (β j) := by
      linarith [hlog_rho_le j, hlogA_le_h j]
    have hrho'_gt : X.logHeight (β ⟨j.1 + 1, hj⟩) <
        Real.log (X.boxRho' αMat β ⟨j.1 + 1, hj⟩) := by
      rw [X.log_boxRho'_eq αMat β ⟨j.1 + 1, hj⟩]
      have hfac_log4 : 0 < (N.factorial : ℝ) * Real.log 4 :=
        mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)) (Real.log_pos (by norm_num))
      have hsum_nn : 0 ≤ ((N.factorial : ℝ) / (2 * (n : ℝ))) *
          ∑ i : Fin n, X.logHeight (αMat i ⟨j.1 + 1, hj⟩) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ X.logHeight_nonneg _)
      linarith
    have hΓ_pos : 0 < Γ := zero_lt_one.trans (one_lt_gammaScale hn ε)
    have hmul_lt : 4 * (n : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ) *
        Real.log (X.boxRho αMat β j) < Real.log (X.boxRho' αMat β ⟨j.1 + 1, hj⟩) := by
      have h1 : Γ * Real.log (X.boxRho αMat β j) ≤ Γ * (2 * X.logHeight (β j)) :=
        mul_le_mul_of_nonneg_left hrho_le_2h hΓ_pos.le
      have h2 : Γ * X.logHeight (β j) ≤ X.logHeight (β ⟨j.1 + 1, hj⟩) := hβ_gap j hj
      have hEq : Γ = 2 * (4 * (n : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ)) := by
        dsimp only [Γ]
        ring
      linarith
    have hrho'_pos : 0 < Real.log (X.boxRho' αMat β ⟨j.1 + 1, hj⟩) :=
      X.log_boxRho'_pos αMat β ⟨j.1 + 1, hj⟩
    have hcoeff_pos : 0 < 4 * (n : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ) := by
      have hΓ_eq : 2 * (4 * (n : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ)) = Γ := by
        dsimp only [Γ]
        ring
      linarith
    rw [div_lt_div_iff₀ hrho'_pos hcoeff_pos]
    simpa [mul_comm] using hmul_lt
  have hN_thresh : (21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ)) < (N : ℝ) :=
    dyson_threshold_lt_dysonDim hn ε
  have hθ_le : ∀ (j : Fin N) (i : Fin n), ∀ ω ∈ S,
      θ ω ≤ -(Real.log (X.absVal ω (αMat i j - β j)) / Real.log (X.boxRho αMat β j)) := by
    intro j i ω hω
    have hne : β j ≠ α i := (hdistinct.2 j i).symm
    have hpt := (hβ_sol j).1.log_absVal_sub_le hA_pos hne hω
    have hsub_eq : X.absVal ω (αMat i j - β j) = X.absVal ω (β j - α i) :=
      (X.absVal ω).map_sub (α i) (β j)
    have hrho_pos : 0 < Real.log (X.boxRho αMat β j) := X.log_boxRho_pos αMat β j
    have hle_mul : θ ω * Real.log (X.boxRho αMat β j) ≤
        -Real.log (X.absVal ω (αMat i j - β j)) := by
      have h1 : θ ω * Real.log (X.boxRho αMat β j) ≤ θ ω * (Real.log A + X.logHeight (β j)) :=
        mul_le_mul_of_nonneg_left (by linarith [hlog_rho_le j]) (hθ_nn ω hω)
      rw [hsub_eq]
      linarith
    rw [neg_div']
    exact (le_div_iff₀ hrho_pos).mpr hle_mul
  have hdyson := X.integral_le_of_uniform_columnBounding hn hN_thresh αMat β hdistinct hgap hS
    hθ_int hθ_nn hθ_le
  have hsqrt_le : 2 + 7 * Real.sqrt (Real.log (2 * (n : ℝ))) / Real.sqrt (N : ℝ) ≤ 2 + ε :=
    two_add_seven_sqrt_div_le hn hε
  linarith

end DysonContradiction

/-! ### General real-line covering lemmas and repaired Proposition 3.9 -/

section CoveringAndGap2

private noncomputable def strictStepRem (T : Set ℝ) (Γ : ℝ) : ℕ → Set ℝ
  | 0 => T
  | k + 1 => {x ∈ strictStepRem T Γ k | Γ * sInf (strictStepRem T Γ k) < x}

private lemma strictStepRem_subset (T : Set ℝ) (Γ : ℝ) (k : ℕ) :
    strictStepRem T Γ k ⊆ T := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih => exact fun _ hx ↦ ih hx.1

private lemma strictStepRem_antitone (T : Set ℝ) (Γ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    strictStepRem T Γ k ⊆ strictStepRem T Γ j := by
  induction hjk with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact fun _ hx ↦ ih hx.1

/-- **General real-line closed-interval covering lemma**: if `T ⊆ [c, ∞)` (`c > 0`) contains no
`N`-term sequence `x` with `Γ * x j < x (j + 1)` (`1 < Γ`), then `T` is covered by at most `N - 1`
intervals `[a k, b k]` with `c ≤ a k < b k = Γ * a k`. -/
theorem exists_Icc_cover_of_no_strict_chain (T : Set ℝ) {c Γ : ℝ} (hc : 0 < c)
    (hT : ∀ x ∈ T, c ≤ x) (hΓ : 1 < Γ) (N : ℕ)
    (hno : ¬ ∃ x : Fin N → ℝ, (∀ j, x j ∈ T) ∧
      (∀ j : Fin N, (hj : j.1 + 1 < N) → Γ * x j < x ⟨j.1 + 1, hj⟩)) :
    ∃ (M : ℕ) (a b : Fin M → ℝ), M ≤ N - 1 ∧
      (∀ k, c ≤ a k ∧ a k < b k ∧ b k = Γ * a k) ∧
      ∀ x ∈ T, ∃ k, x ∈ Set.Icc (a k) (b k) := by
  classical
  have hΓ_pos : 0 < Γ := zero_lt_one.trans hΓ
  have hrem_empty : strictStepRem T Γ (N - 1) = ∅ := by
    rcases Nat.eq_zero_or_pos N with rfl | _
    · exact False.elim (hno ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩)
    · by_contra hne_eq
      have hne : (strictStepRem T Γ (N - 1)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne_eq
      have hback : ∀ m : ℕ, m ≤ N - 1 →
          ∃ y : ℕ → ℝ,
            (∀ k ≤ m, y k ∈ strictStepRem T Γ (N - 1 - k)) ∧
            (∀ k, k + 1 ≤ m → Γ * y (k + 1) < y k) := by
        intro m hm
        induction m with
        | zero =>
          obtain ⟨x₀, hx₀⟩ := hne
          refine ⟨fun _ ↦ x₀, fun k hk ↦ ?_, fun _ hk ↦ absurd hk (by omega)⟩
          obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
          simpa using hx₀
        | succ m ih =>
          obtain ⟨y, hy_mem, hy_gap⟩ := ih (Nat.le_of_succ_le hm)
          have hm_sub : N - 1 - m = (N - 1 - (m + 1)) + 1 := by omega
          have hy_next : y m ∈ strictStepRem T Γ ((N - 1 - (m + 1)) + 1) := by
            rw [← hm_sub]
            exact hy_mem m le_rfl
          have hy_prev_mem : y m ∈ strictStepRem T Γ (N - 1 - (m + 1)) := hy_next.1
          have hy_lt : Γ * sInf (strictStepRem T Γ (N - 1 - (m + 1))) < y m := hy_next.2
          have hnonempty : (strictStepRem T Γ (N - 1 - (m + 1))).Nonempty := ⟨_, hy_prev_mem⟩
          have hsInf_lt : sInf (strictStepRem T Γ (N - 1 - (m + 1))) < y m / Γ :=
            (lt_div_iff₀' hΓ_pos).mpr hy_lt
          obtain ⟨z, hz_mem, hz_lt⟩ := exists_lt_of_csInf_lt hnonempty hsInf_lt
          have hΓz : Γ * z < y m := (lt_div_iff₀' hΓ_pos).mp hz_lt
          let y' : ℕ → ℝ := fun k ↦ if k ≤ m then y k else z
          refine ⟨y', fun k hk ↦ ?_, fun k hk ↦ ?_⟩
          · dsimp only [y']
            split_ifs with hkm
            · exact hy_mem k hkm
            · obtain rfl : k = m + 1 := by omega
              exact hz_mem
          · dsimp only [y']
            by_cases hk_lt : k + 1 ≤ m
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_lt h,
                ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_of_succ_le hk_lt) h]
              exact hy_gap k hk_lt
            · have hk_eq : k = m := by omega
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_lt,
                ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k ≤ m) h, hk_eq]
              exact hΓz
      obtain ⟨y, hy_mem, hy_gap⟩ := hback (N - 1) le_rfl
      let x : Fin N → ℝ := fun j ↦ y (N - 1 - j.1)
      refine hno ⟨x, fun j ↦ strictStepRem_subset T Γ _ (hy_mem _ (Nat.sub_le _ _)), fun j hj ↦ ?_⟩
      have hidx : N - 1 - j.1 = (N - 1 - (j.1 + 1)) + 1 := by omega
      dsimp only [x]
      rw [hidx]
      exact hy_gap (N - 1 - (j.1 + 1)) (by omega)
  have hex : ∃ k, strictStepRem T Γ k = ∅ := ⟨N - 1, hrem_empty⟩
  let M : ℕ := Nat.find hex
  have hMN : M ≤ N - 1 := Nat.find_le hrem_empty
  have hM_empty : strictStepRem T Γ M = ∅ := Nat.find_spec hex
  have hrem_ne : ∀ k < M, (strictStepRem T Γ k).Nonempty := fun k hk ↦
    Set.nonempty_iff_ne_empty.mpr (Nat.find_min hex hk)
  let a : Fin M → ℝ := fun k ↦ sInf (strictStepRem T Γ k.1)
  let b : Fin M → ℝ := fun k ↦ Γ * a k
  refine ⟨M, a, b, hMN, fun k ↦ ?_, fun x hx ↦ ?_⟩
  · have hne := hrem_ne k.1 k.2
    have hc_le : c ≤ a k := le_csInf hne fun z hz ↦ hT z (strictStepRem_subset T Γ _ hz)
    have ha_pos : 0 < a k := hc.trans_le hc_le
    exact ⟨hc_le, lt_mul_of_one_lt_left ha_pos hΓ, rfl⟩
  · have hnotM : x ∉ strictStepRem T Γ M := by rw [hM_empty]; exact Set.notMem_empty x
    have hex_not : ∃ m, x ∉ strictStepRem T Γ m := ⟨M, hnotM⟩
    let m : ℕ := Nat.find hex_not
    have hm_le : m ≤ M := Nat.find_le hnotM
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have hx0 : x ∉ strictStepRem T Γ 0 := hm0 ▸ Nat.find_spec hex_not
      exact hx0 hx
    have hk_lt : m - 1 < M := by omega
    have hx_in : x ∈ strictStepRem T Γ (m - 1) := by
      by_contra hnot
      exact Nat.find_min hex_not (by omega : m - 1 < m) hnot
    have hx_not_next : x ∉ strictStepRem T Γ ((m - 1) + 1) := by
      rw [Nat.sub_add_cancel hm_pos]
      exact Nat.find_spec hex_not
    have ha_le : a ⟨m - 1, hk_lt⟩ ≤ x := by
      have hbdd : BddBelow (strictStepRem T Γ (m - 1)) :=
        ⟨c, fun z hz ↦ hT z (strictStepRem_subset T Γ _ hz)⟩
      exact csInf_le hbdd hx_in
    have hx_le_b : x ≤ b ⟨m - 1, hk_lt⟩ := by
      by_contra hgt
      push Not at hgt
      exact hx_not_next ⟨hx_in, hgt⟩
    exact ⟨⟨m - 1, hk_lt⟩, ha_le, hx_le_b⟩

private noncomputable def weakStepRem (T : Set ℝ) (Γ : ℝ) : ℕ → Set ℝ
  | 0 => T
  | k + 1 => {x ∈ weakStepRem T Γ k | Γ * sInf (weakStepRem T Γ k) ≤ x}

private lemma weakStepRem_subset (T : Set ℝ) (Γ : ℝ) (k : ℕ) :
    weakStepRem T Γ k ⊆ T := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih => exact fun _ hx ↦ ih hx.1

private lemma weakStepRem_antitone (T : Set ℝ) (Γ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    weakStepRem T Γ k ⊆ weakStepRem T Γ j := by
  induction hjk with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact fun _ hx ↦ ih hx.1

private lemma sInf_weakStepRem_mem {T : Set ℝ} (Γ : ℝ)
    (hmin : ∀ U ⊆ T, U.Nonempty → ∃ m ∈ U, ∀ x ∈ U, m ≤ x) {k : ℕ}
    (hne : (weakStepRem T Γ k).Nonempty) :
    sInf (weakStepRem T Γ k) ∈ weakStepRem T Γ k ∧
      ∀ x ∈ weakStepRem T Γ k, sInf (weakStepRem T Γ k) ≤ x := by
  obtain ⟨m, hm_mem, hm_le⟩ := hmin (weakStepRem T Γ k) (weakStepRem_subset T Γ k) hne
  have hm_eq : sInf (weakStepRem T Γ k) = m :=
    le_antisymm (csInf_le ⟨m, hm_le⟩ hm_mem) (le_csInf hne hm_le)
  rw [hm_eq]
  exact ⟨hm_mem, hm_le⟩

/-- **General real-line half-open covering lemma**: if every nonempty subset of `T : Set ℝ`
attains its minimum and `T` contains no `N`-term sequence `x` with `Γ * x j ≤ x (j + 1)`,
then `T` is covered by at most `N - 1` half-open intervals `Set.Ico (a k) (Γ * a k)` with
`a k ∈ T`. -/
theorem exists_Ico_cover_of_min_exists (T : Set ℝ) (Γ : ℝ) (N : ℕ)
    (hmin : ∀ U ⊆ T, U.Nonempty → ∃ m ∈ U, ∀ x ∈ U, m ≤ x)
    (hno : ¬ ∃ x : Fin N → ℝ, (∀ j, x j ∈ T) ∧
      (∀ j : Fin N, (hj : j.1 + 1 < N) → Γ * x j ≤ x ⟨j.1 + 1, hj⟩)) :
    ∃ (M : ℕ) (a : Fin M → ℝ), M ≤ N - 1 ∧
      (∀ k, a k ∈ T) ∧ ∀ x ∈ T, ∃ k, x ∈ Set.Ico (a k) (Γ * a k) := by
  classical
  have hrem_empty : weakStepRem T Γ (N - 1) = ∅ := by
    rcases Nat.eq_zero_or_pos N with rfl | _
    · exact False.elim (hno ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩)
    · by_contra hne_eq
      have hne : (weakStepRem T Γ (N - 1)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne_eq
      have hj_ne : ∀ j : Fin N, (weakStepRem T Γ j.1).Nonempty := fun j ↦
        hne.mono (weakStepRem_antitone T Γ (by omega : j.1 ≤ N - 1))
      let x : Fin N → ℝ := fun j ↦ sInf (weakStepRem T Γ j.1)
      refine hno ⟨x, fun j ↦ weakStepRem_subset T Γ j.1 (sInf_weakStepRem_mem Γ hmin (hj_ne j)).1,
        fun j hj ↦ ?_⟩
      have hmem : x ⟨j.1 + 1, hj⟩ ∈ weakStepRem T Γ (j.1 + 1) :=
        (sInf_weakStepRem_mem Γ hmin (hj_ne ⟨j.1 + 1, hj⟩)).1
      exact hmem.2
  have hex : ∃ k, weakStepRem T Γ k = ∅ := ⟨N - 1, hrem_empty⟩
  let M : ℕ := Nat.find hex
  have hMN : M ≤ N - 1 := Nat.find_le hrem_empty
  have hM_empty : weakStepRem T Γ M = ∅ := Nat.find_spec hex
  have hrem_ne : ∀ k < M, (weakStepRem T Γ k).Nonempty := fun k hk ↦
    Set.nonempty_iff_ne_empty.mpr (Nat.find_min hex hk)
  let a : Fin M → ℝ := fun k ↦ sInf (weakStepRem T Γ k.1)
  refine ⟨M, a, hMN, fun k ↦ weakStepRem_subset T Γ k.1 (sInf_weakStepRem_mem Γ hmin
    (hrem_ne k.1 k.2)).1, fun x hx ↦ ?_⟩
  have hnotM : x ∉ weakStepRem T Γ M := by rw [hM_empty]; exact Set.notMem_empty x
  have hex_not : ∃ m, x ∉ weakStepRem T Γ m := ⟨M, hnotM⟩
  let m : ℕ := Nat.find hex_not
  have hm_le : m ≤ M := Nat.find_le hnotM
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hx0 : x ∉ weakStepRem T Γ 0 := hm0 ▸ Nat.find_spec hex_not
    exact hx0 hx
  have hk_lt : m - 1 < M := by omega
  have hx_in : x ∈ weakStepRem T Γ (m - 1) := by
    by_contra hnot
    exact Nat.find_min hex_not (by omega : m - 1 < m) hnot
  have hx_not_next : x ∉ weakStepRem T Γ ((m - 1) + 1) := by
    rw [Nat.sub_add_cancel hm_pos]
    exact Nat.find_spec hex_not
  have ha_le : a ⟨m - 1, hk_lt⟩ ≤ x :=
    (sInf_weakStepRem_mem Γ hmin (hrem_ne (m - 1) hk_lt)).2 x hx_in
  have hx_lt : x < Γ * a ⟨m - 1, hk_lt⟩ := by
    by_contra hge
    push Not at hge
    exact hx_not_next ⟨hx_in, hge⟩
  exact ⟨⟨m - 1, hk_lt⟩, ha_le, hx_lt⟩

private lemma no_weak_logHeight_chain {K Ω : Type*} [Field K] [CharZero K] [MeasurableSpace Ω]
    (X : AdelicCurve K Ω) [X.IsProper] [X.IsNormalized]
    {n : ℕ} (hn : 1 ≤ n) {α : Fin n → K} (hα_inj : Function.Injective α)
    {A ε : ℝ} (hε : 0 < ε) {S : Set Ω} (hS : MeasurableSet S) {θ : Ω → ℝ}
    (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω) (hθ_ge : 2 + ε ≤ ∫ ω in S, θ ω ∂X.measure) :
    let N := max (Nat.ceil ((21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ))))
      (Nat.ceil (49 * Real.log (2 * (n : ℝ)) / ε ^ 2))
    let Γ := 8 * (n : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ)
    (4 : ℝ) ^ (2 * N.factorial) * ∏ i, X.mulHeight (α i) ^ (2 * (N.factorial : ℝ) / n) ≤ A →
      ¬ ∃ x : Fin N → ℝ,
        (∀ j, x j ∈ X.logHeight '' bigApproxSolSet X α A S θ (Real.log A)) ∧
        (∀ j : Fin N, (hj : j.1 + 1 < N) → Γ * x j ≤ x ⟨j.1 + 1, hj⟩) := by
  intro N Γ hA_ge ⟨x, hx_mem, hx_gap⟩
  classical
  obtain ⟨-, hA_pos, -⟩ := four_mul_log_two_le_log_of_dysonScale X α hA_ge
  have hchoose : ∀ j : Fin N,
      ∃ β : K, (IsApproxSol X α A S θ β ∧ A ≤ X.mulHeight β) ∧ X.logHeight β = x j := by
    intro j
    obtain ⟨β, hβ, hEq⟩ := hx_mem j
    rw [mem_bigApproxSolSet_log_iff X α S θ hA_pos] at hβ
    exact ⟨β, hβ, hEq⟩
  let β : Fin N → K := fun j ↦ Classical.choose (hchoose j)
  have hβ_sol : ∀ j : Fin N, IsApproxSol X α A S θ (β j) ∧ A ≤ X.mulHeight (β j) :=
    fun j ↦ (Classical.choose_spec (hchoose j)).1
  have hβ_eq : ∀ j : Fin N, X.logHeight (β j) = x j :=
    fun j ↦ (Classical.choose_spec (hchoose j)).2
  refine no_hGap_chain_of_isApproxSol X hn hα_inj hε hS hθ_nn hθ_ge hA_ge ⟨β, hβ_sol, ?_⟩
  intro j hj
  rw [hβ_eq j, hβ_eq ⟨j.1 + 1, hj⟩]
  exact hx_gap j hj

/-- **Repaired second gap principle** (`\label{prop:gap2}`): on a proper normalized adelic curve
`X` over a characteristic-zero field `K`, if `4 ^ (2 * N!) * ∏ H(α_i) ^ (2 * N! / n) ≤ A` and
`2 + ε ≤ ∫ ω in S, θ ω ∂X.measure`, then the logarithmic heights of all solutions `β` of system
`(1)` satisfying `A ≤ X.mulHeight β` are covered by at most `N - 1` closed intervals `[a k, b k]`
with `1 < a k < b k`, `b k / a k ≤ Γ`, and `logLength (a k) (b k) ≤ Γ`. -/
theorem exists_interval_cover_of_isApproxSol {K Ω : Type*} [Field K] [CharZero K]
    [MeasurableSpace Ω] (X : AdelicCurve K Ω) [X.IsProper] [X.IsNormalized]
    {n : ℕ} (hn : 1 ≤ n) {α : Fin n → K} (hα_inj : Function.Injective α)
    {A ε : ℝ} (hε : 0 < ε) {S : Set Ω} (hS : MeasurableSet S) {θ : Ω → ℝ}
    (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω) (hθ_ge : 2 + ε ≤ ∫ ω in S, θ ω ∂X.measure) :
    let N := max (Nat.ceil ((21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ))))
      (Nat.ceil (49 * Real.log (2 * (n : ℝ)) / ε ^ 2))
    let Γ := 8 * (n : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ)
    (4 : ℝ) ^ (2 * N.factorial) * ∏ i, X.mulHeight (α i) ^ (2 * (N.factorial : ℝ) / n) ≤ A →
      ∃ (M : ℕ) (a b : Fin M → ℝ), M ≤ N - 1 ∧
        (∀ k, 1 < a k ∧ a k < b k ∧ b k / a k ≤ Γ ∧ logLength (a k) (b k) ≤ Γ) ∧
        ∀ β, IsApproxSol X α A S θ β → A ≤ X.mulHeight β →
          ∃ k, X.logHeight β ∈ Set.Icc (a k) (b k) := by
  intro N Γ hA_ge
  obtain ⟨-, hA_pos, h4log2_le_A⟩ := four_mul_log_two_le_log_of_dysonScale X α hA_ge
  have h1_lt_c : 1 < 4 * Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  let T : Set ℝ := X.logHeight '' bigApproxSolSet X α A S θ (Real.log A)
  have hT_ge : ∀ x ∈ T, 4 * Real.log 2 ≤ x := by
    rintro _ ⟨β, hβ, rfl⟩
    rw [mem_bigApproxSolSet_iff] at hβ
    exact h4log2_le_A.trans hβ.2
  have hno : ¬ ∃ x : Fin N → ℝ, (∀ j, x j ∈ T) ∧
      (∀ j : Fin N, (hj : j.1 + 1 < N) → Γ * x j < x ⟨j.1 + 1, hj⟩) := by
    rintro ⟨x, hx_mem, hx_gap⟩
    exact no_weak_logHeight_chain X hn hα_inj hε hS hθ_nn hθ_ge hA_ge
      ⟨x, hx_mem, fun j hj ↦ (hx_gap j hj).le⟩
  obtain ⟨M, a, b, hMN, hab, hcov⟩ := exists_Icc_cover_of_no_strict_chain T (by linarith) hT_ge
    (one_lt_gammaScale hn ε) N hno
  refine ⟨M, a, b, hMN, fun k ↦ ?_, fun β hβ hAβ ↦ ?_⟩
  · obtain ⟨hc_le, hlt, heq⟩ := hab k
    have ha_pos : 0 < a k := by linarith
    have hdiv : b k / a k ≤ Γ := by
      rw [heq, mul_div_cancel_right₀ _ ha_pos.ne']
    have hloglen : logLength (a k) (b k) ≤ Γ :=
      (logLength_lt_div ha_pos hlt.le).le.trans hdiv
    exact ⟨h1_lt_c.trans_le hc_le, hlt, hdiv, hloglen⟩
  · have hmem : β ∈ bigApproxSolSet X α A S θ (Real.log A) :=
      (mem_bigApproxSolSet_log_iff X α S θ hA_pos β).mpr ⟨hβ, hAβ⟩
    exact hcov (X.logHeight β) ⟨β, hmem, rfl⟩

/-- Half-open `Set.Ico (a k) (Γ * a k)` variant of `exists_interval_cover_of_isApproxSol`
assuming every nonempty subset of `X.logHeight '' bigApproxSolSet X α A S θ (Real.log A)` attains
its minimum, for direct consumption in the quantitative cardinality theorem. -/
theorem exists_Ico_cover_of_isApproxSol_of_min {K Ω : Type*} [Field K] [CharZero K]
    [MeasurableSpace Ω] (X : AdelicCurve K Ω) [X.IsProper] [X.IsNormalized]
    {n : ℕ} (hn : 1 ≤ n) {α : Fin n → K} (hα_inj : Function.Injective α)
    {A ε : ℝ} (hε : 0 < ε) {S : Set Ω} (hS : MeasurableSet S) {θ : Ω → ℝ}
    (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω) (hθ_ge : 2 + ε ≤ ∫ ω in S, θ ω ∂X.measure) :
    let N := max (Nat.ceil ((21 : ℝ) ^ 2 * Real.log (2 * (n : ℝ))))
      (Nat.ceil (49 * Real.log (2 * (n : ℝ)) / ε ^ 2))
    let Γ := 8 * (n : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ)
    (4 : ℝ) ^ (2 * N.factorial) * ∏ i, X.mulHeight (α i) ^ (2 * (N.factorial : ℝ) / n) ≤ A →
      (∀ U ⊆ X.logHeight '' bigApproxSolSet X α A S θ (Real.log A),
        U.Nonempty → ∃ m ∈ U, ∀ x ∈ U, m ≤ x) →
      ∃ (M : ℕ) (a : Fin M → ℝ), M ≤ N - 1 ∧
        (∀ k, a k ∈ X.logHeight '' bigApproxSolSet X α A S θ (Real.log A)) ∧
        ∀ β ∈ bigApproxSolSet X α A S θ (Real.log A),
          ∃ k, X.logHeight β ∈ Set.Ico (a k) (Γ * a k) := by
  intro N Γ hA_ge hmin
  obtain ⟨M, a, hMN, haT, hcov⟩ := exists_Ico_cover_of_min_exists
    (X.logHeight '' bigApproxSolSet X α A S θ (Real.log A)) Γ N hmin
    (no_weak_logHeight_chain X hn hα_inj hε hS hθ_nn hθ_ge hA_ge)
  exact ⟨M, a, hMN, haT, fun β hβ ↦ hcov (X.logHeight β) ⟨β, hβ, rfl⟩⟩

end CoveringAndGap2

end Papers.arxiv_2308_02998
