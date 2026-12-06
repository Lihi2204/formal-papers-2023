/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Chehade, Shuzhou Wang, Zhenhua Wang,
   "Suzuki Type Estimates for Exponentiated Sums and Generalized Lie-Trotter Formulas in
   JB-Algebras", arXiv:2306.13168 (v1), https://arxiv.org/abs/2306.13168v1, DOI:
   https://doi.org/10.1016/j.laa.2023.10.004. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13168.Defs

import PaperLib.Analysis.JordanBanach.ShirshovCohn

/-!
# Suzuki Error Estimations and Lie–Trotter Convergence in Unital JB-Algebras

This module formalizes the Section 3 Suzuki error estimates and Lie–Trotter limits in unital
JB-algebras (`Papers.arxiv_2306_13168.jbAlgebra_norm_exp_sum_sub_trotterProduct_le`,
`Papers.arxiv_2306_13168.jbAlgebra_suzuki_symm_estimates`, and
`Papers.arxiv_2306_13168.jbAlgebra_tendsto_symmTrotterProduct`); see
`Papers.arxiv_2306_13168.CStarSuzukiEstimates` for factor-free $C^*$ bounds and witnesses.

## Main declarations

* `Papers.arxiv_2306_13168.jbAlgebra_norm_exp_sum_sub_trotterProduct_le`,
  `Papers.arxiv_2306_13168.jbAlgebra_tendsto_trotterProduct`,
  `Papers.arxiv_2306_13168.jbAlgebra_tendsto_trotterProduct_two`
* `Papers.arxiv_2306_13168.symmTrotterSeries`, `Papers.arxiv_2306_13168.symmTrotterSeries_base`,
  `Papers.arxiv_2306_13168.symmTrotterSeries_succ`,
  `Papers.arxiv_2306_13168.symmTrotterSeries_zero`,
  `Papers.arxiv_2306_13168.symmTrotterSeries_one`,
  `Papers.arxiv_2306_13168.symmTrotterSeries_two`,
  `Papers.arxiv_2306_13168.norm_symmTrotterSeries_le_of_pos`,
  `Papers.arxiv_2306_13168.norm_symmTrotterSeries_le`,
  `Papers.arxiv_2306_13168.tsum_symmTrotterSeries`,
  `Papers.arxiv_2306_13168.summable_norm_symmTrotterSeries`,
  `Papers.arxiv_2306_13168.norm_symmTrotterStep_sub_expPartialSum_le`
* `Papers.arxiv_2306_13168.fwdQuadChain`, `Papers.arxiv_2306_13168.fwdQuadChain_zero`,
  `Papers.arxiv_2306_13168.fwdQuadChain_succ`, `Papers.arxiv_2306_13168.fwdQuadChain_one`,
  `Papers.arxiv_2306_13168.invQuadChain`, `Papers.arxiv_2306_13168.invQuadChain_zero`,
  `Papers.arxiv_2306_13168.invQuadChain_succ`,
  `Papers.arxiv_2306_13168.fwdQuadChain_invQuadChain`
* `Papers.arxiv_2306_13168.invQuadChainSeries`,
  `Papers.arxiv_2306_13168.invQuadChainSeries_zero`,
  `Papers.arxiv_2306_13168.invQuadChainSeries_succ`, `Papers.arxiv_2306_13168.invQuadSeries`,
  `Papers.arxiv_2306_13168.invQuadSeries_def`, `Papers.arxiv_2306_13168.invQuadSeries_zero`,
  `Papers.arxiv_2306_13168.invQuadSeries_one`,
  `Papers.arxiv_2306_13168.norm_invQuadSeries_le_of_pos`,
  `Papers.arxiv_2306_13168.norm_invQuadSeries_le`, `Papers.arxiv_2306_13168.tsum_invQuadSeries`,
  `Papers.arxiv_2306_13168.summable_norm_invQuadSeries`,
  `Papers.arxiv_2306_13168.norm_invQuadChain_exp_sub_one_le`
* `Papers.arxiv_2306_13168.jbAlgebra_norm_exp_sum_sub_symmTrotterProduct_le_sq`,
  `Papers.arxiv_2306_13168.jbAlgebra_norm_exp_sum_sub_symmTrotterProduct_le`,
  `Papers.arxiv_2306_13168.jbAlgebra_suzuki_symm_estimates`,
  `Papers.arxiv_2306_13168.jbAlgebra_tendsto_symmTrotterProduct`

## Source correspondence

* `main.tex`:
  - `\label{Tjsuzuki1}` — `Papers.arxiv_2306_13168.jbAlgebra_norm_exp_sum_sub_trotterProduct_le`
  - Generalized and two-factor Lie–Trotter corollary following `\label{Tjsuzuki1}` —
    `Papers.arxiv_2306_13168.jbAlgebra_tendsto_trotterProduct`,
    `Papers.arxiv_2306_13168.jbAlgebra_tendsto_trotterProduct_two`
  - `\label{Tjsuzuki2}` (i) and (ii) —
    `Papers.arxiv_2306_13168.jbAlgebra_norm_exp_sum_sub_symmTrotterProduct_le_sq`,
    `Papers.arxiv_2306_13168.jbAlgebra_norm_exp_sum_sub_symmTrotterProduct_le`,
    `Papers.arxiv_2306_13168.jbAlgebra_suzuki_symm_estimates`
  - Symmetrized Lie–Trotter corollary following `\label{Tjsuzuki2}` —
    `Papers.arxiv_2306_13168.jbAlgebra_tendsto_symmTrotterProduct`

## Formalization Notes

All theorems in this module—including `\label{Tjsuzuki2}`, which uses `JBAlgebra.norm_quadOp_le`
derived from the fully proved Shirshov–Cohn theorem `JBAlgebra.shirshovCohn` in
`PaperLib.Analysis.JordanBanach.ShirshovCohn`—are proved unconditionally under standard Lean
axioms.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Nat

namespace Papers.arxiv_2306_13168

open JordanBanach
open PaperLib
open PaperLib.CommJordan PaperLib.JordanBanach

/-! ### 1. Left-Nested Suzuki Estimation and Generalized Lie–Trotter Corollary -/

section LeftNestedSuzuki

/-- Nonassociative $O(1/n^2)$ Suzuki error bound for `trotterProduct ℝ x n` in a unital
JB-algebra `A` for `0 < n`. -/
theorem jbAlgebra_norm_exp_sum_sub_trotterProduct_le {A : Type*} [JBAlgebra A] {m : ℕ}
    (x : Fin m → A) {n : ℕ} (hn : 0 < n) :
    ‖exp ℝ (∑ j, x j) - trotterProduct ℝ x n‖ ≤
      1 / (3 * (n : ℝ) ^ 2) * (∑ j, ‖x j‖) ^ 3 * Real.exp (∑ j, ‖x j‖) := by
  have h := norm_unitalMulPow_leftJordanProd_exp_sub_exp_le
    (JBAlgebra.norm_one_le (A := A)) x (1 : ℝ) hn
  rw [norm_sub_rev, trotterProduct_def]
  refine (le_of_eq_of_le ?_ h).trans_eq ?_
  · simp only [one_div, one_smul]
  · simp only [norm_one, one_pow, one_mul]; ring

/-- Multi-factor Lie–Trotter product convergence `trotterProduct ℝ x n → exp ℝ (∑ j, x j)` as
`n → ∞` for any finite family `x : Fin m → A` in a unital JB-algebra `A`. -/
theorem jbAlgebra_tendsto_trotterProduct {A : Type*} [JBAlgebra A] {m : ℕ} (x : Fin m → A) :
    Tendsto (fun n : ℕ ↦ trotterProduct ℝ x n) atTop (𝓝 (exp ℝ (∑ j, x j))) := by
  simpa only [trotterProduct_def, one_div, one_smul] using
    tendsto_unitalMulPow_leftJordanProd_exp x (1 : ℝ)

/-- Two-element Lie–Trotter formula
`unitalMulPow (exp ℝ (n⁻¹ • a) * exp ℝ (n⁻¹ • b)) n → exp ℝ (a + b)` in a unital JB-algebra. -/
theorem jbAlgebra_tendsto_trotterProduct_two {A : Type*} [JBAlgebra A] (a b : A) :
    Tendsto (fun n : ℕ ↦ unitalMulPow (exp ℝ ((n : ℝ)⁻¹ • a) * exp ℝ ((n : ℝ)⁻¹ • b)) n)
      atTop (𝓝 (exp ℝ (a + b))) := by
  simpa only [trotterProduct_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.sum_univ_two] using jbAlgebra_tendsto_trotterProduct ![a, b]

end LeftNestedSuzuki

/-! ### 2. Graded Quadratic Cauchy Series and Inverse Operator Chains -/

section QuadCauchyHelpers

private lemma two_mul_two_mul_nat_inv (n : ℕ) : (2 : ℝ) * (2 * (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

private lemma two_smul_two_mul_nat_inv_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (v : E) : (2 : ℝ) • ((2 * (n : ℝ))⁻¹ • v) = (n : ℝ)⁻¹ • v := by
  rw [smul_smul, two_mul_two_mul_nat_inv]

private lemma norm_nat_inv_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (v : E) : ‖(n : ℝ)⁻¹ • v‖ = ‖v‖ / (n : ℝ) := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]

private lemma two_mul_norm_two_mul_nat_inv_smul {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (v : E) : 2 * ‖(2 * (n : ℝ))⁻¹ • v‖ = ‖v‖ / (n : ℝ) := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc,
    two_mul_two_mul_nat_inv, inv_mul_eq_div]

private lemma cauchyMul_congr_le {B : Type*} [NonUnitalNonAssocSemiring B]
    {f₁ f₂ g₁ g₂ : ℕ → B} {p : ℕ}
    (hf : ∀ k ≤ p, f₁ k = f₂ k) (hg : ∀ k ≤ p, g₁ k = g₂ k) :
    cauchyMul f₁ g₁ p = cauchyMul f₂ g₂ p := by
  rw [cauchyMul_def, cauchyMul_def]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hsum : ij.1 + ij.2 = p := Finset.mem_antidiagonal.mp hij
  rw [hf ij.1 (by omega), hg ij.2 (by omega)]

private lemma quadCauchy_congr_le {A : Type*} [NonUnitalJordanBanachAlgebra ℝ A]
    {f₁ f₂ g₁ g₂ : ℕ → A} {p : ℕ}
    (hf : ∀ k ≤ p, f₁ k = f₂ k) (hg : ∀ k ≤ p, g₁ k = g₂ k) :
    quadCauchy ℝ f₁ g₁ p = quadCauchy ℝ f₂ g₂ p := by
  rw [quadCauchy_def, quadCauchy_def]
  have hfg : ∀ k ≤ p, cauchyMul f₁ g₁ k = cauchyMul f₂ g₂ k :=
    fun k hk ↦ cauchyMul_congr_le (fun i hi ↦ hf i (hi.trans hk)) (fun i hi ↦ hg i (hi.trans hk))
  have hff : ∀ k ≤ p, cauchyMul f₁ f₁ k = cauchyMul f₂ f₂ k :=
    fun k hk ↦ cauchyMul_congr_le (fun i hi ↦ hf i (hi.trans hk)) (fun i hi ↦ hf i (hi.trans hk))
  rw [cauchyMul_congr_le hf hfg, cauchyMul_congr_le hff hg]

private lemma cauchyMul_real_mono {α₁ α₂ β₁ β₂ : ℕ → ℝ}
    (hα0 : ∀ k, 0 ≤ α₁ k) (hβ0 : ∀ k, 0 ≤ β₁ k)
    (hα : ∀ k, α₁ k ≤ α₂ k) (hβ : ∀ k, β₁ k ≤ β₂ k) (p : ℕ) :
    cauchyMul α₁ β₁ p ≤ cauchyMul α₂ β₂ p := by
  rw [cauchyMul_def, cauchyMul_def]
  exact Finset.sum_le_sum fun ij _ ↦
    mul_le_mul (hα ij.1) (hβ ij.2) (hβ0 ij.2) (le_trans (hα0 ij.1) (hα ij.1))

private lemma cauchyMul_real_nonneg {α β : ℕ → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k) (p : ℕ) : 0 ≤ cauchyMul α β p := by
  rw [cauchyMul_def]; exact Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hα ij.1) (hβ ij.2)

private lemma norm_quadCauchy_expTerm_le_of_pos {A : Type*} [JordanBanachAlgebra ℝ A]
    (a : A) {g : ℕ → A} {C s : ℝ} (hg0 : g 0 = 1) (hC : 1 ≤ C) (hs : 0 ≤ s)
    (hg : ∀ q, 0 < q → ‖g q‖ ≤ C * (s ^ q / (q ! : ℝ))) {p : ℕ} (hp : 0 < p) :
    ‖quadCauchy ℝ (expTerm ℝ a) g p‖ ≤ (3 * C) * ((2 * ‖a‖ + s) ^ p / (p ! : ℝ)) := by
  let α : ℕ → ℝ := fun q ↦ 1 * (‖a‖ ^ q / (q ! : ℝ))
  let β : ℕ → ℝ := fun q ↦ C * (s ^ q / (q ! : ℝ))
  let β₁ : ℕ → ℝ := fun q ↦ if q = 0 then 1 else β q
  have hα_nn : ∀ q, 0 ≤ α q := fun q ↦ by dsimp only [α]; positivity
  have hβ_nn : ∀ q, 0 ≤ β q := fun q ↦ by dsimp only [β]; positivity
  have hβ₁_nn : ∀ q, 0 ≤ β₁ q := fun q ↦ by
    dsimp only [β₁]; split_ifs <;> [exact zero_le_one; exact hβ_nn q]
  have hβ₁_le : ∀ q, β₁ q ≤ β q := fun q ↦ by
    dsimp only [β₁]
    split_ifs with hq
    · subst hq
      simpa only [β, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] using hC
    · exact le_rfl
  have hα0 : α 0 = 1 := by dsimp only [α]; simp
  have hβ₁0 : β₁ 0 = 1 := rfl
  have hbase := norm_quadCauchy_le_of_zero_eq_one (α := α) (β := β₁) (expTerm_zero ℝ a) hg0
    hα0 hβ₁0
    (fun q hq ↦ by dsimp only [α]; rw [one_mul]; exact norm_expTerm_le_of_pos ℝ a hq)
    (fun q hq ↦ by dsimp only [β₁]; simp only [hq.ne', ↓reduceIte]; exact hg q hq) hp
  have hmono1 : cauchyMul α (cauchyMul α β₁) p ≤ cauchyMul α (cauchyMul α β) p :=
    cauchyMul_real_mono hα_nn (fun q ↦ cauchyMul_real_nonneg hα_nn hβ₁_nn q)
      (fun _ ↦ le_rfl) (fun q ↦ cauchyMul_real_mono hα_nn hβ₁_nn (fun _ ↦ le_rfl) hβ₁_le q) p
  have hmono2 : cauchyMul (cauchyMul α α) β₁ p ≤ cauchyMul (cauchyMul α α) β p :=
    cauchyMul_real_mono (fun q ↦ cauchyMul_real_nonneg hα_nn hα_nn q) hβ₁_nn
      (fun _ ↦ le_rfl) hβ₁_le p
  have hcalc1 : cauchyMul α (cauchyMul α β) p = C * ((2 * ‖a‖ + s) ^ p / (p ! : ℝ)) := by
    have hmid : cauchyMul α β = fun m ↦ (1 * C) * ((‖a‖ + s) ^ m / (m ! : ℝ)) :=
      funext fun m ↦ Real.cauchyMul_mul_pow_div_factorial 1 C ‖a‖ s m
    rw [hmid, Real.cauchyMul_mul_pow_div_factorial,
      show ‖a‖ + (‖a‖ + s) = 2 * ‖a‖ + s by ring]; ring
  have hcalc2 : cauchyMul (cauchyMul α α) β p = C * ((2 * ‖a‖ + s) ^ p / (p ! : ℝ)) := by
    have hmid : cauchyMul α α = fun m ↦ (1 * 1) * ((‖a‖ + ‖a‖) ^ m / (m ! : ℝ)) :=
      funext fun m ↦ Real.cauchyMul_mul_pow_div_factorial 1 1 ‖a‖ ‖a‖ m
    rw [hmid, Real.cauchyMul_mul_pow_div_factorial,
      show ‖a‖ + ‖a‖ + s = 2 * ‖a‖ + s by ring]; ring
  linarith

private lemma summable_norm_of_pos_majorant {E : Type*} [NormedAddCommGroup E] {f : ℕ → E}
    {C r : ℝ} (h : ∀ p, 0 < p → ‖f p‖ ≤ C * (r ^ p / (p ! : ℝ))) :
    Summable fun p ↦ ‖f p‖ := by
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ h (p + 1) p.succ_pos)
    ((summable_nat_add_iff 1).mpr ((Real.summable_pow_div_factorial r).mul_left C))

/-- Graded quadratic Cauchy series expanding `symmTrotterStep ℝ x n` for `x : Fin (k + 1) → A`:
defined by `expTerm ℝ ((n : ℝ)⁻¹ • x 0)` at `k = 0`, and by applying `quadCauchy ℝ` with
`expTerm ℝ ((2 * (n : ℝ))⁻¹ • x (Fin.last (k + 1)))` to the preceding series at `k + 1`. -/
def symmTrotterSeries {A : Type*} [JordanBanachAlgebra ℝ A] :
    {k : ℕ} → (Fin (k + 1) → A) → ℕ → ℕ → A
  | 0, x, n, p => expTerm ℝ ((n : ℝ)⁻¹ • x 0) p
  | k + 1, x, n, p =>
    quadCauchy ℝ (expTerm ℝ ((2 * (n : ℝ))⁻¹ • x (Fin.last (k + 1))))
      (symmTrotterSeries (fun j : Fin (k + 1) ↦ x j.castSucc) n) p

/-- Base case `k = 0` of `Papers.arxiv_2306_13168.symmTrotterSeries`. -/
theorem symmTrotterSeries_base {A : Type*} [JordanBanachAlgebra ℝ A]
    (x : Fin 1 → A) (n p : ℕ) :
    symmTrotterSeries x n p = expTerm ℝ ((n : ℝ)⁻¹ • x 0) p := rfl

/-- Recursive step of `Papers.arxiv_2306_13168.symmTrotterSeries` at `k + 1`. -/
theorem symmTrotterSeries_succ {A : Type*} [JordanBanachAlgebra ℝ A] {k : ℕ}
    (x : Fin (k + 2) → A) (n p : ℕ) :
    symmTrotterSeries x n p =
      quadCauchy ℝ (expTerm ℝ ((2 * (n : ℝ))⁻¹ • x (Fin.last (k + 1))))
        (symmTrotterSeries (fun j : Fin (k + 1) ↦ x j.castSucc) n) p := rfl

private lemma symmTrotterSeries_eq_expTerm_of_le_two {A : Type*} [JordanBanachAlgebra ℝ A]
    {k : ℕ} (x : Fin (k + 1) → A) (n : ℕ) {p : ℕ} (hp : p ≤ 2) :
    symmTrotterSeries x n p = expTerm ℝ ((n : ℝ)⁻¹ • ∑ j, x j) p := by
  induction k generalizing p with
  | zero => rw [symmTrotterSeries_base, Fin.sum_univ_one]
  | succ k ih =>
    rw [symmTrotterSeries_succ]
    have hcongr := quadCauchy_congr_le (f₂ := expTerm ℝ ((2 * (n : ℝ))⁻¹ • x (Fin.last (k + 1))))
      (g₂ := expTerm ℝ ((n : ℝ)⁻¹ • ∑ j : Fin (k + 1), x j.castSucc))
      (fun _ _ ↦ rfl) (fun q hq ↦ ih (fun j ↦ x j.castSucc) (hq.trans hp))
    rw [hcongr]
    have hlin : (2 : ℝ) • ((2 * (n : ℝ))⁻¹ • x (Fin.last (k + 1))) +
        (n : ℝ)⁻¹ • ∑ j : Fin (k + 1), x j.castSucc = (n : ℝ)⁻¹ • ∑ j : Fin (k + 2), x j := by
      rw [two_smul_two_mul_nat_inv_smul, ← smul_add, add_comm, ← Fin.sum_univ_castSucc]
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
    · rw [expTerm_quadCauchy_deg_zero, expTerm_zero]
    · rw [expTerm_quadCauchy_deg_one, hlin, expTerm_one]
    · rw [expTerm_quadCauchy_deg_two, hlin]

/-- Degree-`0` evaluation `symmTrotterSeries x n 0 = 1`. -/
@[simp, grind =]
theorem symmTrotterSeries_zero {A : Type*} [JordanBanachAlgebra ℝ A] {k : ℕ}
    (x : Fin (k + 1) → A) (n : ℕ) : symmTrotterSeries x n 0 = 1 := by
  rw [symmTrotterSeries_eq_expTerm_of_le_two x n (by omega), expTerm_zero]

/-- Degree-`1` evaluation `symmTrotterSeries x n 1 = (n : ℝ)⁻¹ • ∑ j, x j`. -/
theorem symmTrotterSeries_one {A : Type*} [JordanBanachAlgebra ℝ A] {k : ℕ}
    (x : Fin (k + 1) → A) (n : ℕ) : symmTrotterSeries x n 1 = (n : ℝ)⁻¹ • ∑ j, x j := by
  rw [symmTrotterSeries_eq_expTerm_of_le_two x n (by omega), expTerm_one]

/-- Degree-`2` evaluation
`symmTrotterSeries x n 2 = (2⁻¹ : ℝ) • (((n : ℝ)⁻¹ • ∑ j, x j) * ((n : ℝ)⁻¹ • ∑ j, x j))`. -/
theorem symmTrotterSeries_two {A : Type*} [JordanBanachAlgebra ℝ A] {k : ℕ}
    (x : Fin (k + 1) → A) (n : ℕ) :
    symmTrotterSeries x n 2 =
      (2⁻¹ : ℝ) • (((n : ℝ)⁻¹ • ∑ j, x j) * ((n : ℝ)⁻¹ • ∑ j, x j)) := by
  rw [symmTrotterSeries_eq_expTerm_of_le_two x n le_rfl, expTerm_two]

/-- Positive-degree majorant bound for `Papers.arxiv_2306_13168.symmTrotterSeries` without
unit-norm assumptions. -/
theorem norm_symmTrotterSeries_le_of_pos {A : Type*} [JordanBanachAlgebra ℝ A] {k : ℕ}
    (x : Fin (k + 1) → A) (n : ℕ) {p : ℕ} (hp : 0 < p) :
    ‖symmTrotterSeries x n p‖ ≤ (3 : ℝ) ^ k * ((∑ j, ‖x j‖) / (n : ℝ)) ^ p / (p ! : ℝ) := by
  induction k generalizing p with
  | zero =>
    rw [symmTrotterSeries_base, pow_zero, one_mul, Fin.sum_univ_one]
    simpa only [norm_nat_inv_smul] using norm_expTerm_le_of_pos ℝ ((n : ℝ)⁻¹ • x 0) hp
  | succ k ih =>
    rw [symmTrotterSeries_succ]
    have hstep := norm_quadCauchy_expTerm_le_of_pos
      ((2 * (n : ℝ))⁻¹ • x (Fin.last (k + 1)))
      (symmTrotterSeries_zero (fun j : Fin (k + 1) ↦ x j.castSucc) n)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) n.cast_nonneg)
      (fun q hq ↦ by simpa only [mul_div_assoc] using ih (fun j ↦ x j.castSucc) hq) hp
    refine hstep.trans_eq ?_
    have hsum : (∑ i : Fin (k + 1), ‖x i.castSucc‖) + ‖x (Fin.last (k + 1))‖ = ∑ j, ‖x j‖ :=
      (Fin.sum_univ_castSucc (fun j : Fin (k + 2) ↦ ‖x j‖)).symm
    rw [two_mul_norm_two_mul_nat_inv_smul, ← add_div, add_comm ‖x (Fin.last (k + 1))‖, hsum,
      pow_succ', mul_div_assoc]

/-- Full-range majorant bound for `Papers.arxiv_2306_13168.symmTrotterSeries` in any unital
JB-algebra. -/
theorem norm_symmTrotterSeries_le {A : Type*} [JBAlgebra A] {k : ℕ}
    (x : Fin (k + 1) → A) (n p : ℕ) :
    ‖symmTrotterSeries x n p‖ ≤ (3 : ℝ) ^ k * ((∑ j, ‖x j‖) / (n : ℝ)) ^ p / (p ! : ℝ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [symmTrotterSeries_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    exact (JBAlgebra.norm_one_le (A := A)).trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
  · exact norm_symmTrotterSeries_le_of_pos x n hp

/-- Absolute summability of `Papers.arxiv_2306_13168.symmTrotterSeries`. -/
theorem summable_norm_symmTrotterSeries {A : Type*} [JordanBanachAlgebra ℝ A] {k : ℕ}
    (x : Fin (k + 1) → A) (n : ℕ) : Summable fun p ↦ ‖symmTrotterSeries x n p‖ :=
  summable_norm_of_pos_majorant fun p hp ↦ by
    simpa only [mul_div_assoc] using norm_symmTrotterSeries_le_of_pos x n hp

/-- Series evaluation `(∑' p, symmTrotterSeries x n p) = symmTrotterStep ℝ x n`. -/
theorem tsum_symmTrotterSeries {A : Type*} [JordanBanachAlgebra ℝ A] {k : ℕ}
    (x : Fin (k + 1) → A) (n : ℕ) :
    (∑' p, symmTrotterSeries x n p) = symmTrotterStep ℝ x n := by
  induction k with
  | zero =>
    rw [symmTrotterStep_one, exp_def]
    exact tsum_congr fun p ↦ symmTrotterSeries_base x n p
  | succ k ih =>
    let a : A := (2 * (n : ℝ))⁻¹ • x (Fin.last (k + 1))
    have hquad := tsum_quadCauchy_eq_quadOp (𝕜 := ℝ) (summable_norm_expTerm ℝ a)
      (summable_norm_symmTrotterSeries (fun j : Fin (k + 1) ↦ x j.castSucc) n)
    rw [symmTrotterStep_succ_succ_eq_quadOp, ← mul_inv]
    change _ = CommJordan.quadOp ℝ (exp ℝ a) _
    rw [← ih (fun j ↦ x j.castSucc), exp_def ℝ a, hquad]
    exact tsum_congr fun p ↦ (symmTrotterSeries_succ x n p).symm

/-- Third-order remainder bound between `symmTrotterStep ℝ x n` and its degree-`2` Taylor
polynomial `expPartialSum ℝ 2 ((n : ℝ)⁻¹ • ∑ j, x j)` in any unital real Jordan–Banach algebra. -/
theorem norm_symmTrotterStep_sub_expPartialSum_le {A : Type*} [JordanBanachAlgebra ℝ A] {k : ℕ}
    (x : Fin (k + 1) → A) (n : ℕ) :
    ‖symmTrotterStep ℝ x n - expPartialSum ℝ 2 ((n : ℝ)⁻¹ • ∑ j, x j)‖ ≤
      (3 : ℝ) ^ k * ((∑ j, ‖x j‖) ^ 3 / (6 * (n : ℝ) ^ 3) *
        Real.exp ((∑ j, ‖x j‖) / (n : ℝ))) := by
  set r : ℝ := (∑ j, ‖x j‖) / (n : ℝ)
  have hr0 : 0 ≤ r := div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) n.cast_nonneg
  let α : ℕ → ℝ := fun p ↦ (3 : ℝ) ^ k * (r ^ p / (p ! : ℝ))
  have htail := norm_tsum_sub_sum_range_le_of_ge (summable_norm_symmTrotterSeries x n)
    (fun p hp ↦ by
      simpa only [α, r, mul_div_assoc] using
        norm_symmTrotterSeries_le_of_pos x n (lt_of_lt_of_le (Nat.succ_pos 2) hp))
    ((Real.summable_pow_div_factorial r).mul_left ((3 : ℝ) ^ k))
    (fun q hq ↦ symmTrotterSeries_eq_expTerm_of_le_two x n (by omega))
  have htsum_α : (∑' p, α p) = (3 : ℝ) ^ k * Real.exp r := by
    dsimp only [α]; rw [tsum_mul_left]; congr 1
    simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add] using
      (Real.exp_sub_sum_range_eq_tsum r 0).symm
  have hsum_α : ∑ q ∈ Finset.range 3, α q = (3 : ℝ) ^ k * (1 + r + r ^ 2 / 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [α, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat]; ring
  rw [tsum_symmTrotterSeries, ← expPartialSum_def, htsum_α, hsum_α, ← mul_sub] at htail
  calc
    ‖symmTrotterStep ℝ x n - expPartialSum ℝ 2 ((n : ℝ)⁻¹ • ∑ j, x j)‖
        ≤ (3 : ℝ) ^ k * (Real.exp r - 1 - r - r ^ 2 / 2) := by
          simpa only [sub_add_eq_sub_sub] using htail
    _ ≤ (3 : ℝ) ^ k * (r ^ 3 / 6 * Real.exp r) :=
          mul_le_mul_of_nonneg_left (Real.exp_sub_quadratic_le hr0) (by positivity)
    _ = (3 : ℝ) ^ k * ((∑ j, ‖x j‖) ^ 3 / (6 * (n : ℝ) ^ 3) * Real.exp r) := by
          dsimp only [r]; rw [div_pow, div_div, mul_comm ((n : ℝ) ^ 3) 6]

/-- Forward iterated quadratic operator chain
`U_{exp(x_{m-1}/(2n))} ⋯ U_{exp(x_0/(2n))}(z)` on `z : A`. -/
def fwdQuadChain {A : Type*} [JordanBanachAlgebra ℝ A] :
    {m : ℕ} → (Fin m → A) → ℕ → A → A
  | 0, _, _, z => z
  | m + 1, x, n, z =>
    CommJordan.quadOp ℝ (exp ℝ ((2 * (n : ℝ))⁻¹ • x (Fin.last m)))
      (fwdQuadChain (fun j : Fin m ↦ x j.castSucc) n z)

/-- Base case `m = 0` of `Papers.arxiv_2306_13168.fwdQuadChain`. -/
@[simp, grind =]
theorem fwdQuadChain_zero {A : Type*} [JordanBanachAlgebra ℝ A]
    (x : Fin 0 → A) (n : ℕ) (z : A) : fwdQuadChain x n z = z := rfl

/-- Recursive step of `Papers.arxiv_2306_13168.fwdQuadChain` at `m + 1`. -/
theorem fwdQuadChain_succ {A : Type*} [JordanBanachAlgebra ℝ A] {m : ℕ}
    (x : Fin (m + 1) → A) (n : ℕ) (z : A) :
    fwdQuadChain x n z =
      CommJordan.quadOp ℝ (exp ℝ ((2 * (n : ℝ))⁻¹ • x (Fin.last m)))
        (fwdQuadChain (fun j : Fin m ↦ x j.castSucc) n z) := rfl

private lemma fwdQuadChain_sub {A : Type*} [JordanBanachAlgebra ℝ A] {m : ℕ}
    (x : Fin m → A) (n : ℕ) (u v : A) :
    fwdQuadChain x n (u - v) = fwdQuadChain x n u - fwdQuadChain x n v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [fwdQuadChain_succ, fwdQuadChain_succ, fwdQuadChain_succ, ih, map_sub]

/-- Evaluating `fwdQuadChain x n` at `1` recovers `symmTrotterStep ℝ x n`. -/
@[simp, grind =]
theorem fwdQuadChain_one {A : Type*} [JordanBanachAlgebra ℝ A] {m : ℕ}
    (x : Fin m → A) (n : ℕ) : fwdQuadChain x n 1 = symmTrotterStep ℝ x n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero =>
      rw [fwdQuadChain_succ, fwdQuadChain_zero, quadOp_exp_one,
        two_smul_two_mul_nat_inv_smul, symmTrotterStep_one]; rfl
    | succ k => rw [fwdQuadChain_succ, ih, symmTrotterStep_succ_succ_eq_quadOp, ← mul_inv]

/-- Inverse iterated quadratic operator chain
`U_{exp(-x_0/(2n))} U_{exp(-x_1/(2n))} ⋯ U_{exp(-x_{m-1}/(2n))}(z)` on `z : A`. -/
def invQuadChain {A : Type*} [JordanBanachAlgebra ℝ A] :
    {m : ℕ} → (Fin m → A) → ℕ → A → A
  | 0, _, _, z => z
  | _ + 1, x, n, z =>
    CommJordan.quadOp ℝ (exp ℝ (-((2 * (n : ℝ))⁻¹ • x 0))) (invQuadChain (Fin.tail x) n z)

/-- Base case `m = 0` of `Papers.arxiv_2306_13168.invQuadChain`. -/
@[simp, grind =]
theorem invQuadChain_zero {A : Type*} [JordanBanachAlgebra ℝ A]
    (x : Fin 0 → A) (n : ℕ) (z : A) : invQuadChain x n z = z := rfl

/-- Recursive step of `Papers.arxiv_2306_13168.invQuadChain` at `m + 1`. -/
theorem invQuadChain_succ {A : Type*} [JordanBanachAlgebra ℝ A] {m : ℕ}
    (x : Fin (m + 1) → A) (n : ℕ) (z : A) :
    invQuadChain x n z =
      CommJordan.quadOp ℝ (exp ℝ (-((2 * (n : ℝ))⁻¹ • x 0)))
        (invQuadChain (Fin.tail x) n z) := rfl

private lemma invQuadChain_castSucc {A : Type*} [JordanBanachAlgebra ℝ A] {m : ℕ}
    (x : Fin (m + 1) → A) (n : ℕ) (z : A) :
    invQuadChain x n z =
      invQuadChain (fun j : Fin m ↦ x j.castSucc) n
        (CommJordan.quadOp ℝ (exp ℝ (-((2 * (n : ℝ))⁻¹ • x (Fin.last m)))) z) := by
  induction m with
  | zero => rw [invQuadChain_succ, invQuadChain_zero, invQuadChain_zero]; rfl
  | succ m ih =>
    rw [invQuadChain_succ, ih (Fin.tail x)]
    have htail : (fun j : Fin m ↦ Fin.tail x j.castSucc) =
        Fin.tail (fun j : Fin (m + 1) ↦ x j.castSucc) := by
      ext j; simp only [Fin.tail, Fin.succ_castSucc]
    have hlast : Fin.tail x (Fin.last m) = x (Fin.last (m + 1)) := by
      simp only [Fin.tail, Fin.succ_last]
    rw [htail, hlast]
    exact (invQuadChain_succ (fun j : Fin (m + 1) ↦ x j.castSucc) n _).symm

/-- Applying `fwdQuadChain x n` cancels `invQuadChain x n` back to `z`. -/
@[simp, grind =]
theorem fwdQuadChain_invQuadChain {A : Type*} [JordanBanachAlgebra ℝ A] {m : ℕ}
    (x : Fin m → A) (n : ℕ) (z : A) : fwdQuadChain x n (invQuadChain x n z) = z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [fwdQuadChain_succ, invQuadChain_castSucc, ih]
    simpa only [_root_.mul_apply_eq_comp, one_apply_eq_self] using
      DFunLike.congr_fun
        (quadOp_exp_comp_quadOp_exp_neg ℝ ((2 * (n : ℝ))⁻¹ • x (Fin.last m))) z

/-- Parameterized graded quadratic Cauchy series expanding
`invQuadChain y n (exp ℝ ((n : ℝ)⁻¹ • c))` for an arbitrary inner vector `c : A`. -/
def invQuadChainSeries {A : Type*} [JordanBanachAlgebra ℝ A] :
    {k : ℕ} → (Fin k → A) → ℕ → A → ℕ → A
  | 0, _, n, c, p => expTerm ℝ ((n : ℝ)⁻¹ • c) p
  | _ + 1, y, n, c, p =>
    quadCauchy ℝ (expTerm ℝ (-((2 * (n : ℝ))⁻¹ • y 0)))
      (invQuadChainSeries (Fin.tail y) n c) p

/-- Base case `k = 0` of `Papers.arxiv_2306_13168.invQuadChainSeries`. -/
@[simp, grind =]
theorem invQuadChainSeries_zero {A : Type*} [JordanBanachAlgebra ℝ A]
    (y : Fin 0 → A) (n : ℕ) (c : A) (p : ℕ) :
    invQuadChainSeries y n c p = expTerm ℝ ((n : ℝ)⁻¹ • c) p := rfl

/-- Recursive step of `Papers.arxiv_2306_13168.invQuadChainSeries` at `k + 1`. -/
theorem invQuadChainSeries_succ {A : Type*} [JordanBanachAlgebra ℝ A] {k : ℕ}
    (y : Fin (k + 1) → A) (n : ℕ) (c : A) (p : ℕ) :
    invQuadChainSeries y n c p =
      quadCauchy ℝ (expTerm ℝ (-((2 * (n : ℝ))⁻¹ • y 0)))
        (invQuadChainSeries (Fin.tail y) n c) p := rfl

private lemma invQuadChainSeries_eq_expTerm_of_le_one {A : Type*} [JordanBanachAlgebra ℝ A]
    {k : ℕ} (y : Fin k → A) (n : ℕ) (c : A) {p : ℕ} (hp : p ≤ 1) :
    invQuadChainSeries y n c p = expTerm ℝ ((n : ℝ)⁻¹ • (c - ∑ j, y j)) p := by
  induction k generalizing p with
  | zero => simp [invQuadChainSeries_zero]
  | succ k ih =>
    rw [invQuadChainSeries_succ]
    have hcongr := quadCauchy_congr_le (f₂ := expTerm ℝ (-((2 * (n : ℝ))⁻¹ • y 0)))
      (g₂ := expTerm ℝ ((n : ℝ)⁻¹ • (c - ∑ j, Fin.tail y j)))
      (fun _ _ ↦ rfl) (fun q hq ↦ ih (Fin.tail y) (hq.trans hp))
    rw [hcongr]
    have hlin : (2 : ℝ) • (-((2 * (n : ℝ))⁻¹ • y 0)) +
        (n : ℝ)⁻¹ • (c - ∑ j, Fin.tail y j) = (n : ℝ)⁻¹ • (c - ∑ j, y j) := by
      rw [smul_neg, two_smul_two_mul_nat_inv_smul, Fin.sum_univ_succ, ← smul_neg, ← smul_add]
      congr 1; abel
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · rw [expTerm_quadCauchy_deg_zero, expTerm_zero]
    · rw [expTerm_quadCauchy_deg_one, hlin, expTerm_one]

private lemma norm_invQuadChainSeries_le_of_pos {A : Type*} [JordanBanachAlgebra ℝ A] {k : ℕ}
    (y : Fin k → A) (n : ℕ) (c : A) {p : ℕ} (hp : 0 < p) :
    ‖invQuadChainSeries y n c p‖ ≤
      (3 : ℝ) ^ k * (((∑ j, ‖y j‖) + ‖c‖) / (n : ℝ)) ^ p / (p ! : ℝ) := by
  induction k generalizing p with
  | zero =>
    rw [invQuadChainSeries_zero, pow_zero, one_mul, Finset.univ_eq_empty, Finset.sum_empty,
      zero_add]
    simpa only [norm_nat_inv_smul] using norm_expTerm_le_of_pos ℝ ((n : ℝ)⁻¹ • c) hp
  | succ k ih =>
    rw [invQuadChainSeries_succ]
    have h0 : invQuadChainSeries (Fin.tail y) n c 0 = 1 := by
      rw [invQuadChainSeries_eq_expTerm_of_le_one _ _ _ (by omega), expTerm_zero]
    have hstep := norm_quadCauchy_expTerm_le_of_pos (-((2 * (n : ℝ))⁻¹ • y 0)) h0
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
      (div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg c))
        n.cast_nonneg)
      (fun q hq ↦ by simpa only [mul_div_assoc] using ih (Fin.tail y) hq) hp
    refine hstep.trans_eq ?_
    have hsum_y : ‖y 0‖ + ∑ i, ‖Fin.tail y i‖ = ∑ j, ‖y j‖ :=
      (Fin.sum_univ_succ (fun j ↦ ‖y j‖)).symm
    rw [norm_neg, two_mul_norm_two_mul_nat_inv_smul, ← add_div, ← add_assoc, hsum_y,
      pow_succ', mul_div_assoc]

private lemma summable_norm_invQuadChainSeries {A : Type*} [JordanBanachAlgebra ℝ A] {k : ℕ}
    (y : Fin k → A) (n : ℕ) (c : A) : Summable fun p ↦ ‖invQuadChainSeries y n c p‖ :=
  summable_norm_of_pos_majorant fun p hp ↦ by
    simpa only [mul_div_assoc] using norm_invQuadChainSeries_le_of_pos y n c hp

private lemma tsum_invQuadChainSeries {A : Type*} [JordanBanachAlgebra ℝ A] {k : ℕ}
    (y : Fin k → A) (n : ℕ) (c : A) :
    (∑' p, invQuadChainSeries y n c p) = invQuadChain y n (exp ℝ ((n : ℝ)⁻¹ • c)) := by
  induction k with
  | zero => rw [invQuadChain_zero, exp_def]; rfl
  | succ k ih =>
    let a : A := -((2 * (n : ℝ))⁻¹ • y 0)
    have hquad := tsum_quadCauchy_eq_quadOp (𝕜 := ℝ) (summable_norm_expTerm ℝ a)
      (summable_norm_invQuadChainSeries (Fin.tail y) n c)
    rw [invQuadChain_succ]
    change _ = CommJordan.quadOp ℝ (exp ℝ a) _
    rw [← ih (Fin.tail y), exp_def ℝ a, hquad]
    exact tsum_congr fun p ↦ (invQuadChainSeries_succ y n c p).symm

/-- Graded quadratic Cauchy series expanding
`invQuadChain x n (exp ℝ ((n : ℝ)⁻¹ • ∑ j, x j))`. -/
def invQuadSeries {A : Type*} [JordanBanachAlgebra ℝ A] {m : ℕ}
    (x : Fin m → A) (n p : ℕ) : A :=
  invQuadChainSeries x n (∑ j, x j) p

/-- Definitional formula for `Papers.arxiv_2306_13168.invQuadSeries`. -/
theorem invQuadSeries_def {A : Type*} [JordanBanachAlgebra ℝ A] {m : ℕ}
    (x : Fin m → A) (n p : ℕ) :
    invQuadSeries x n p = invQuadChainSeries x n (∑ j, x j) p := rfl

/-- Degree-`0` evaluation `invQuadSeries x n 0 = 1`. -/
@[simp, grind =]
theorem invQuadSeries_zero {A : Type*} [JordanBanachAlgebra ℝ A] {m : ℕ}
    (x : Fin m → A) (n : ℕ) : invQuadSeries x n 0 = 1 := by
  rw [invQuadSeries_def, invQuadChainSeries_eq_expTerm_of_le_one x n _ (by omega), expTerm_zero]

/-- Degree-`1` vanishing `invQuadSeries x n 1 = 0`. -/
@[simp, grind =]
theorem invQuadSeries_one {A : Type*} [JordanBanachAlgebra ℝ A] {m : ℕ}
    (x : Fin m → A) (n : ℕ) : invQuadSeries x n 1 = 0 := by
  rw [invQuadSeries_def, invQuadChainSeries_eq_expTerm_of_le_one x n _ le_rfl, expTerm_one,
    sub_self, smul_zero]

/-- Positive-degree majorant bound
`‖invQuadSeries x n p‖ ≤ (3 : ℝ) ^ m * (2 * (∑ j, ‖x j‖) / n) ^ p / p!`. -/
theorem norm_invQuadSeries_le_of_pos {A : Type*} [JordanBanachAlgebra ℝ A] {m : ℕ}
    (x : Fin m → A) (n : ℕ) {p : ℕ} (hp : 0 < p) :
    ‖invQuadSeries x n p‖ ≤ (3 : ℝ) ^ m * (2 * (∑ j, ‖x j‖) / (n : ℝ)) ^ p / (p ! : ℝ) := by
  rw [invQuadSeries_def]
  refine (norm_invQuadChainSeries_le_of_pos x n (∑ j, x j) hp).trans ?_
  have hnn : 0 ≤ ((∑ j, ‖x j‖) + ‖∑ j, x j‖) / (n : ℝ) :=
    div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
      n.cast_nonneg
  have hle : ((∑ j, ‖x j‖) + ‖∑ j, x j‖) / (n : ℝ) ≤ 2 * (∑ j, ‖x j‖) / (n : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
    linarith [norm_sum_le Finset.univ x]
  gcongr

/-- Full-range majorant bound for `Papers.arxiv_2306_13168.invQuadSeries` in any unital
JB-algebra. -/
theorem norm_invQuadSeries_le {A : Type*} [JBAlgebra A] {m : ℕ}
    (x : Fin m → A) (n p : ℕ) :
    ‖invQuadSeries x n p‖ ≤ (3 : ℝ) ^ m * (2 * (∑ j, ‖x j‖) / (n : ℝ)) ^ p / (p ! : ℝ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [invQuadSeries_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    exact (JBAlgebra.norm_one_le (A := A)).trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
  · exact norm_invQuadSeries_le_of_pos x n hp

/-- Absolute summability of `Papers.arxiv_2306_13168.invQuadSeries`. -/
theorem summable_norm_invQuadSeries {A : Type*} [JordanBanachAlgebra ℝ A] {m : ℕ}
    (x : Fin m → A) (n : ℕ) : Summable fun p ↦ ‖invQuadSeries x n p‖ :=
  summable_norm_invQuadChainSeries x n (∑ j, x j)

/-- Series evaluation
`(∑' p, invQuadSeries x n p) = invQuadChain x n (exp ℝ ((n : ℝ)⁻¹ • ∑ j, x j))`. -/
theorem tsum_invQuadSeries {A : Type*} [JordanBanachAlgebra ℝ A] {m : ℕ}
    (x : Fin m → A) (n : ℕ) :
    (∑' p, invQuadSeries x n p) = invQuadChain x n (exp ℝ ((n : ℝ)⁻¹ • ∑ j, x j)) :=
  tsum_invQuadChainSeries x n (∑ j, x j)

/-- Second-order remainder bound on `invQuadChain x n (exp ℝ ((n : ℝ)⁻¹ • ∑ j, x j)) - 1` in any
unital real Jordan–Banach algebra. -/
theorem norm_invQuadChain_exp_sub_one_le {A : Type*} [JordanBanachAlgebra ℝ A] {m : ℕ}
    (x : Fin m → A) (n : ℕ) :
    ‖invQuadChain x n (exp ℝ ((n : ℝ)⁻¹ • ∑ j, x j)) - 1‖ ≤
      (3 : ℝ) ^ m * (2 * (∑ j, ‖x j‖) ^ 2 / (n : ℝ) ^ 2 *
        Real.exp (2 * (∑ j, ‖x j‖) / (n : ℝ))) := by
  set r : ℝ := 2 * (∑ j, ‖x j‖) / (n : ℝ)
  have hr0 : 0 ≤ r :=
    div_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) n.cast_nonneg
  let g : ℕ → A := fun q ↦ if q = 0 then 1 else 0
  let α : ℕ → ℝ := fun p ↦ (3 : ℝ) ^ m * (r ^ p / (p ! : ℝ))
  have hfg : ∀ q < 2, invQuadSeries x n q = g q := fun q hq ↦ by
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> simp [g]
  have htail := norm_tsum_sub_sum_range_le_of_ge (summable_norm_invQuadSeries x n)
    (fun p hp ↦ by
      simpa only [α, r, mul_div_assoc] using
        norm_invQuadSeries_le_of_pos x n (lt_of_lt_of_le Nat.zero_lt_two hp))
    ((Real.summable_pow_div_factorial r).mul_left ((3 : ℝ) ^ m)) hfg
  have hsum_g : ∑ q ∈ Finset.range 2, g q = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [g]
  have htsum_α : (∑' p, α p) = (3 : ℝ) ^ m * Real.exp r := by
    dsimp only [α]; rw [tsum_mul_left]; congr 1
    simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add] using
      (Real.exp_sub_sum_range_eq_tsum r 0).symm
  have hsum_α : ∑ q ∈ Finset.range 2, α q = (3 : ℝ) ^ m * (1 + r) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [α, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
    ring
  rw [tsum_invQuadSeries, hsum_g, htsum_α, hsum_α, ← mul_sub] at htail
  calc
    ‖invQuadChain x n (exp ℝ ((n : ℝ)⁻¹ • ∑ j, x j)) - 1‖
        ≤ (3 : ℝ) ^ m * (Real.exp r - 1 - r) := by simpa only [sub_add_eq_sub_sub] using htail
    _ ≤ (3 : ℝ) ^ m * (r ^ 2 / 2 * Real.exp r) :=
          mul_le_mul_of_nonneg_left (Real.exp_sub_one_sub_le hr0) (by positivity)
    _ = (3 : ℝ) ^ m * (2 * (∑ j, ‖x j‖) ^ 2 / (n : ℝ) ^ 2 * Real.exp r) := by
          dsimp only [r]; rw [div_pow, mul_pow]; ring

end QuadCauchyHelpers

/-! ### 3. Symmetrized Suzuki Error Bounds and Lie–Trotter Convergence in Unital JB-Algebras -/

section SymmTrotterTelescoping

private lemma norm_fwdQuadChain_le_of_quadOp_le {A : Type*} [JordanBanachAlgebra ℝ A]
    (h1 : ‖(1 : A)‖ ≤ 1) (hquad : ∀ a b : A, ‖CommJordan.quadOp ℝ a b‖ ≤ ‖a‖ ^ 2 * ‖b‖)
    {m : ℕ} (x : Fin m → A) (n : ℕ) (z : A) :
    ‖fwdQuadChain x n z‖ ≤ Real.exp ((∑ j, ‖x j‖) / (n : ℝ)) * ‖z‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [fwdQuadChain_succ]
    have hexp_sq : ‖exp ℝ ((2 * (n : ℝ))⁻¹ • x (Fin.last m))‖ ^ 2 ≤
        Real.exp (‖x (Fin.last m)‖ / (n : ℝ)) := by
      calc
        ‖exp ℝ ((2 * (n : ℝ))⁻¹ • x (Fin.last m))‖ ^ 2
            ≤ (Real.exp ‖(2 * (n : ℝ))⁻¹ • x (Fin.last m)‖) ^ 2 := by
              gcongr; exact norm_exp_le_of_norm_one_le ℝ h1 _
        _ = Real.exp (2 * ‖(2 * (n : ℝ))⁻¹ • x (Fin.last m)‖) := by
              rw [← Real.exp_nat_mul]; push_cast; rfl
        _ = Real.exp (‖x (Fin.last m)‖ / (n : ℝ)) := by rw [two_mul_norm_two_mul_nat_inv_smul]
    calc
      ‖CommJordan.quadOp ℝ (exp ℝ ((2 * (n : ℝ))⁻¹ • x (Fin.last m)))
          (fwdQuadChain (fun j : Fin m ↦ x j.castSucc) n z)‖
          ≤ ‖exp ℝ ((2 * (n : ℝ))⁻¹ • x (Fin.last m))‖ ^ 2 *
              ‖fwdQuadChain (fun j : Fin m ↦ x j.castSucc) n z‖ := hquad _ _
      _ ≤ Real.exp (‖x (Fin.last m)‖ / (n : ℝ)) *
            (Real.exp ((∑ j : Fin m, ‖x j.castSucc‖) / (n : ℝ)) * ‖z‖) := by
            gcongr; exact ih (fun j ↦ x j.castSucc)
      _ = Real.exp ((∑ j : Fin (m + 1), ‖x j‖) / (n : ℝ)) * ‖z‖ := by
            rw [← mul_assoc, ← Real.exp_add, Fin.sum_univ_castSucc, add_div, add_comm]

private lemma norm_exp_sum_sub_symmTrotterProduct_le_of_step_diff
    {A : Type*} [JordanBanachAlgebra ℝ A]
    (h1 : ‖(1 : A)‖ ≤ 1) (hquad : ∀ a b : A, ‖CommJordan.quadOp ℝ a b‖ ≤ ‖a‖ ^ 2 * ‖b‖)
    {m : ℕ} (x : Fin m → A) {n : ℕ} (hn : 0 < n) {B : ℝ}
    (hdiff : ‖exp ℝ ((n : ℝ)⁻¹ • ∑ j, x j) - symmTrotterStep ℝ x n‖ ≤ B) :
    ‖exp ℝ (∑ j, x j) - symmTrotterProduct ℝ x n‖ ≤
      (n : ℝ) * B * Real.exp (((n : ℝ) - 1) / (n : ℝ) * ∑ j, ‖x j‖) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hdiff
  set S : ℝ := ∑ j, ‖x j‖
  set G : A := exp ℝ ((n : ℝ)⁻¹ • ∑ j, x j)
  set H : A := symmTrotterStep ℝ x n
  have hG_pow : unitalMulPow G n = exp ℝ (∑ j, x j) := by
    dsimp only [G]; rw [unitalMulPow_exp, smul_smul, mul_inv_cancel₀ hnR.ne', one_smul]
  have hG_norm : ‖G‖ ≤ Real.exp (S / (n : ℝ)) := by
    refine (norm_exp_le_of_norm_one_le ℝ h1 _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_nat_inv_smul]; exact div_le_div_of_nonneg_right (norm_sum_le _ _) hnR.le
  have hH_norm : ‖H‖ ≤ Real.exp (S / (n : ℝ)) := by
    rw [show H = fwdQuadChain x n 1 from (fwdQuadChain_one x n).symm]
    exact (norm_fwdQuadChain_le_of_quadOp_le h1 hquad x n 1).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le h1)
  have hmax_pow : max ‖G‖ ‖H‖ ^ (n - 1) ≤ Real.exp (((n : ℝ) - 1) / (n : ℝ) * S) := by
    calc
      max ‖G‖ ‖H‖ ^ (n - 1)
          ≤ (Real.exp (S / (n : ℝ))) ^ (n - 1) :=
            pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) (max_le hG_norm hH_norm) (n - 1)
      _ = Real.exp (((n : ℝ) - 1) * (S / (n : ℝ))) := by
            rw [← Real.exp_nat_mul, Nat.cast_pred hn]
      _ = Real.exp (((n : ℝ) - 1) / (n : ℝ) * S) := by ring_nf
  rw [← hG_pow, symmTrotterProduct_def]
  calc
    ‖unitalMulPow G n - unitalMulPow H n‖
        ≤ (n : ℝ) * ‖G - H‖ * max ‖G‖ ‖H‖ ^ (n - 1) :=
          norm_unitalMulPow_sub_unitalMulPow_le_max G H hn
    _ ≤ (n : ℝ) * B * Real.exp (((n : ℝ) - 1) / (n : ℝ) * S) := by gcongr

private lemma norm_exp_sum_sub_symmTrotterProduct_le_sq_of_step_taylor
    {A : Type*} [JordanBanachAlgebra ℝ A]
    (h1 : ‖(1 : A)‖ ≤ 1) (hquad : ∀ a b : A, ‖CommJordan.quadOp ℝ a b‖ ≤ ‖a‖ ^ 2 * ‖b‖)
    {m : ℕ} (x : Fin m → A) {n : ℕ} (hn : 0 < n) {C₁ : ℝ}
    (hH : ‖symmTrotterStep ℝ x n - expPartialSum ℝ 2 ((n : ℝ)⁻¹ • ∑ j, x j)‖ ≤
      C₁ * ((∑ j, ‖x j‖) ^ 3 / (6 * (n : ℝ) ^ 3) * Real.exp ((∑ j, ‖x j‖) / (n : ℝ)))) :
    ‖exp ℝ (∑ j, x j) - symmTrotterProduct ℝ x n‖ ≤
      (C₁ + 1) / (6 * (n : ℝ) ^ 2) * (∑ j, ‖x j‖) ^ 3 * Real.exp (∑ j, ‖x j‖) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set S : ℝ := ∑ j, ‖x j‖
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set G : A := exp ℝ ((n : ℝ)⁻¹ • ∑ j, x j)
  set F : A := expPartialSum ℝ 2 ((n : ℝ)⁻¹ • ∑ j, x j)
  set H : A := symmTrotterStep ℝ x n
  have hG_F : ‖G - F‖ ≤ S ^ 3 / (6 * (n : ℝ) ^ 3) * Real.exp (S / (n : ℝ)) := by
    have ht := norm_expTail_le ℝ 2 ((n : ℝ)⁻¹ • ∑ j, x j)
    rw [expTail_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at ht
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, sub_add_eq_sub_sub] at ht
    have hle : ‖(n : ℝ)⁻¹ • ∑ j, x j‖ ≤ S / (n : ℝ) := by
      rw [norm_nat_inv_smul]; exact div_le_div_of_nonneg_right (norm_sum_le _ _) hnR.le
    calc
      ‖G - F‖ ≤ ‖(n : ℝ)⁻¹ • ∑ j, x j‖ ^ 3 / 6 * Real.exp ‖(n : ℝ)⁻¹ • ∑ j, x j‖ :=
        ht.trans (Real.exp_sub_quadratic_le (norm_nonneg _))
      _ ≤ (S / (n : ℝ)) ^ 3 / 6 * Real.exp (S / (n : ℝ)) := by gcongr
      _ = S ^ 3 / (6 * (n : ℝ) ^ 3) * Real.exp (S / (n : ℝ)) := by
        rw [div_pow, div_div, mul_comm ((n : ℝ) ^ 3) 6]
  have hGH : ‖G - H‖ ≤ (C₁ + 1) * (S ^ 3 / (6 * (n : ℝ) ^ 3) * Real.exp (S / (n : ℝ))) := by
    rw [show G - H = (G - F) - (H - F) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add hG_F hH).trans_eq (by ring))
  refine (norm_exp_sum_sub_symmTrotterProduct_le_of_step_diff h1 hquad x hn hGH).trans_eq ?_
  have hexp : Real.exp (S / (n : ℝ)) * Real.exp (((n : ℝ) - 1) / (n : ℝ) * S) = Real.exp S := by
    rw [← Real.exp_add]; congr 1; field_simp [hnR.ne']; ring
  calc
    (n : ℝ) * ((C₁ + 1) * (S ^ 3 / (6 * (n : ℝ) ^ 3) * Real.exp (S / (n : ℝ)))) *
        Real.exp (((n : ℝ) - 1) / (n : ℝ) * S)
        = ((n : ℝ) * (C₁ + 1) * S ^ 3 / (6 * (n : ℝ) ^ 3)) *
            (Real.exp (S / (n : ℝ)) * Real.exp (((n : ℝ) - 1) / (n : ℝ) * S)) := by ring
    _ = (C₁ + 1) / (6 * (n : ℝ) ^ 2) * S ^ 3 * Real.exp S := by rw [hexp]; field_simp [hnR.ne']

private lemma norm_exp_sum_sub_symmTrotterProduct_le_of_invQuad_bound
    {A : Type*} [JordanBanachAlgebra ℝ A]
    (h1 : ‖(1 : A)‖ ≤ 1) (hquad : ∀ a b : A, ‖CommJordan.quadOp ℝ a b‖ ≤ ‖a‖ ^ 2 * ‖b‖)
    {m : ℕ} (x : Fin m → A) {n : ℕ} (hn : 0 < n) {C₂ : ℝ}
    (hU : ‖invQuadChain x n (exp ℝ ((n : ℝ)⁻¹ • ∑ j, x j)) - 1‖ ≤
      C₂ * (2 * (∑ j, ‖x j‖) ^ 2 / (n : ℝ) ^ 2 * Real.exp (2 * (∑ j, ‖x j‖) / (n : ℝ)))) :
    ‖exp ℝ (∑ j, x j) - symmTrotterProduct ℝ x n‖ ≤
      2 * C₂ / (n : ℝ) * (∑ j, ‖x j‖) ^ 2 *
        Real.exp (((n : ℝ) + 2) / (n : ℝ) * ∑ j, ‖x j‖) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set S : ℝ := ∑ j, ‖x j‖
  set G : A := exp ℝ ((n : ℝ)⁻¹ • ∑ j, x j)
  set H : A := symmTrotterStep ℝ x n
  have hGH_eq : G - H = fwdQuadChain x n (invQuadChain x n G - 1) := by
    rw [fwdQuadChain_sub, fwdQuadChain_invQuadChain, fwdQuadChain_one]
  have hGH : ‖G - H‖ ≤
      Real.exp (S / (n : ℝ)) *
        (C₂ * (2 * S ^ 2 / (n : ℝ) ^ 2 * Real.exp (2 * S / (n : ℝ)))) := by
    rw [hGH_eq]
    exact (norm_fwdQuadChain_le_of_quadOp_le h1 hquad x n _).trans
      (mul_le_mul_of_nonneg_left hU (Real.exp_pos _).le)
  refine (norm_exp_sum_sub_symmTrotterProduct_le_of_step_diff h1 hquad x hn hGH).trans_eq ?_
  have hexp : Real.exp (S / (n : ℝ)) * Real.exp (2 * S / (n : ℝ)) *
      Real.exp (((n : ℝ) - 1) / (n : ℝ) * S) =
      Real.exp (((n : ℝ) + 2) / (n : ℝ) * S) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hnR.ne']; ring
  calc
    (n : ℝ) * (Real.exp (S / (n : ℝ)) *
        (C₂ * (2 * S ^ 2 / (n : ℝ) ^ 2 * Real.exp (2 * S / (n : ℝ))))) *
        Real.exp (((n : ℝ) - 1) / (n : ℝ) * S)
        = ((n : ℝ) * 2 * C₂ * S ^ 2 / (n : ℝ) ^ 2) *
            (Real.exp (S / (n : ℝ)) * Real.exp (2 * S / (n : ℝ)) *
              Real.exp (((n : ℝ) - 1) / (n : ℝ) * S)) := by ring
    _ = 2 * C₂ / (n : ℝ) * S ^ 2 * Real.exp (((n : ℝ) + 2) / (n : ℝ) * S) := by
          rw [hexp]; field_simp [hnR.ne']

/-- Second-order $O(1/n^2)$ symmetrized Suzuki error bound for `symmTrotterProduct ℝ x n` in any
unital JB-algebra `A` for `0 < m` and `0 < n`. -/
theorem jbAlgebra_norm_exp_sum_sub_symmTrotterProduct_le_sq {A : Type*} [JBAlgebra A] {m : ℕ}
    (hm : 0 < m) (x : Fin m → A) {n : ℕ} (hn : 0 < n) :
    ‖exp ℝ (∑ j, x j) - symmTrotterProduct ℝ x n‖ ≤
      ((3 : ℝ) ^ (m - 1) + 1) / (6 * (n : ℝ) ^ 2) * (∑ j, ‖x j‖) ^ 3 *
        Real.exp (∑ j, ‖x j‖) := by
  cases m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ k =>
    simpa only [Nat.add_sub_cancel] using
      norm_exp_sum_sub_symmTrotterProduct_le_sq_of_step_taylor
        (JBAlgebra.norm_one_le (A := A)) JBAlgebra.norm_quadOp_le x hn
        (norm_symmTrotterStep_sub_expPartialSum_le (k := k) x n)

/-- First-order $O(1/n)$ symmetrized Suzuki error bound for `symmTrotterProduct ℝ x n` in any
unital JB-algebra `A` for `0 < m` and `0 < n`. -/
theorem jbAlgebra_norm_exp_sum_sub_symmTrotterProduct_le {A : Type*} [JBAlgebra A] {m : ℕ}
    (hm : 0 < m) (x : Fin m → A) {n : ℕ} (hn : 0 < n) :
    ‖exp ℝ (∑ j, x j) - symmTrotterProduct ℝ x n‖ ≤
      2 * (3 : ℝ) ^ m / (n : ℝ) * (∑ j, ‖x j‖) ^ 2 *
        Real.exp (((n : ℝ) + 2) / (n : ℝ) * ∑ j, ‖x j‖) := by
  cases m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ k =>
    exact norm_exp_sum_sub_symmTrotterProduct_le_of_invQuad_bound
      (JBAlgebra.norm_one_le (A := A)) JBAlgebra.norm_quadOp_le x hn
      (norm_invQuadChain_exp_sub_one_le (m := k + 1) x n)

/-- Bundled symmetrized Suzuki error estimates (both $O(1/n^2)$ and $O(1/n)$ bounds) for
`symmTrotterProduct ℝ x n` in any unital JB-algebra `A` for `0 < m` and `0 < n`. -/
theorem jbAlgebra_suzuki_symm_estimates {A : Type*} [JBAlgebra A] {m : ℕ}
    (hm : 0 < m) (x : Fin m → A) {n : ℕ} (hn : 0 < n) :
    ‖exp ℝ (∑ j, x j) - symmTrotterProduct ℝ x n‖ ≤
        ((3 : ℝ) ^ (m - 1) + 1) / (6 * (n : ℝ) ^ 2) * (∑ j, ‖x j‖) ^ 3 *
          Real.exp (∑ j, ‖x j‖) ∧
      ‖exp ℝ (∑ j, x j) - symmTrotterProduct ℝ x n‖ ≤
        2 * (3 : ℝ) ^ m / (n : ℝ) * (∑ j, ‖x j‖) ^ 2 *
          Real.exp (((n : ℝ) + 2) / (n : ℝ) * ∑ j, ‖x j‖) :=
  ⟨jbAlgebra_norm_exp_sum_sub_symmTrotterProduct_le_sq hm x hn,
    jbAlgebra_norm_exp_sum_sub_symmTrotterProduct_le hm x hn⟩

/-- Generalized symmetrized Lie–Trotter product convergence
`symmTrotterProduct ℝ x n → exp ℝ (∑ j, x j)` in any unital JB-algebra `A`. -/
theorem jbAlgebra_tendsto_symmTrotterProduct {A : Type*} [JBAlgebra A] {m : ℕ}
    (x : Fin m → A) :
    Tendsto (fun n : ℕ ↦ symmTrotterProduct ℝ x n) atTop (𝓝 (exp ℝ (∑ j, x j))) := by
  simpa only [symmTrotterProduct_def, symmTrotterStep_def] using
    tendsto_unitalMulPow_inv_exp (symmTrotterCurve ℝ x) (∑ j, x j)
      (symmTrotterCurve_at_zero ℝ x) (hasDerivAt_symmTrotterCurve_at_zero ℝ x)

end SymmTrotterTelescoping

end Papers.arxiv_2306_13168

end
