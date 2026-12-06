module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Geanina Zaharia, Diana-Rodica Munteanu, "A Method for Solving quadratic Equations in Real
Quaternion Algebra by using Scilab software", arXiv:2304.08930v2,
https://arxiv.org/abs/2304.08930. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.Quaternion.QuadraticEquation

/-!
# Exact Rational and Integer Examples in Real Quaternions

This module formalizes the exact rational and integer worked examples from Section 5 of
Geanina Zaharia and Diana-Rodica Munteanu, *A Method for Solving quadratic Equations in Real
Quaternion Algebra by using Scilab software* (`main.tex`,
`arXiv:2304.08930v2`), together with exact counterexample witnesses for multiplication-order and
printed-output discrepancies.

## Main declarations

* **Example 5.1**: `Papers.arxiv_2304_08930.ex5_1_params`,
  `Papers.arxiv_2304_08930.ex5_1_sols`.
* **Example 5.2**: `Papers.arxiv_2304_08930.ex5_2_params`,
  `Papers.arxiv_2304_08930.ex5_2_sols`.
* **Example 5.3**: `Papers.arxiv_2304_08930.ex5_3_params`,
  `Papers.arxiv_2304_08930.ex5_3_sols`.
* **Example 5.8a (`α = -1`, `β = -1`)**: `Papers.arxiv_2304_08930.ex5_8a_params`,
  `Papers.arxiv_2304_08930.ex5_8a_sols`.
* **Discrepancy witnesses**: `Papers.arxiv_2304_08930.erratum_ex_5_1_right_mul_order`,
  `Papers.arxiv_2304_08930.erratum_ex_5_2_right_mul_order`,
  `Papers.arxiv_2304_08930.erratum_ex_5_3_right_mul_order`,
  `Papers.arxiv_2304_08930.erratum_ex_5_8a_printed_output`.

## Source correspondence

* `main.tex`, Section 5:
  - Lines 477–486 (Example 5.1 / `[HS;02]` Example 2.12): `ex5_1_params`, `ex5_1_sols`.
  - Lines 489–499 (Example 5.2 / `[HS;02]` Example 2.13): `ex5_2_params`, `ex5_2_sols`.
  - Lines 501–508 (Example 5.3 / `[HS;02]` Example 2.14): `ex5_3_params`, `ex5_3_sols`.
  - Lines 891–921 (Example 5.8a, `α = -1, β = -1`): `ex5_8a_params`, `ex5_8a_sols`.

## Formalization notes

* **Multiplication-order notation in Examples 5.1–5.3 (lines 477, 489, 501)**: the equations are
  written with `x e₁` on the right while identifying `b = e₁` and solving the left-coefficient
  equation `x ^ 2 + b * x + c = 0`; the reported solutions give nonzero residuals under right
  multiplication `x ^ 2 + x * b + c` (`erratum_ex_5_1_right_mul_order`,
  `erratum_ex_5_2_right_mul_order`, `erratum_ex_5_3_right_mul_order`).
* **Printed `e₂`-coordinates in Example 5.8a (lines 920–921)**: for `b = e₁ + e₂ + e₃`,
  `c = -e₁ + e₃`, and `α = β = -1`, the printed outputs correspond to `⟨0, -1/3, -2/3, -1/3⟩` and
  `⟨0, 0, -1/3, 0⟩` rather than the exact roots `⟨0, -1/3, -4/3, -1/3⟩` and `⟨0, 0, -1, 0⟩`
  (`erratum_ex_5_8a_printed_output`).
-/

public section

namespace Papers.arxiv_2304_08930

open QuaternionAlgebra
open scoped Quaternion

private lemma huangSo_sol_3_2_0 (W Y : ℝ) :
    (0 ≤ Y ∧ IsHuangSoSystemSol 3 2 0 W Y) ↔
      (W = 0 ∧ Y = 2) ∨ (W = 0 ∧ Y = 1) := by
  rw [isHuangSoSystemSol_and_nonneg_iff (by norm_num) (fun h ↦ by linarith)]
  have h1 : Real.sqrt ((3 : ℝ) ^ 2 - 4 * 2) = 1 := by norm_num
  constructor
  · rintro (⟨_, _, rfl, hY | hY⟩ | ⟨_, hlt, _⟩ | ⟨hne, _⟩)
    · left; refine ⟨rfl, ?_⟩; rw [h1] at hY; linarith
    · right; refine ⟨rfl, ?_⟩; rw [h1] at hY; linarith
    · exfalso; linarith
    · exact absurd rfl hne
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, by norm_num, rfl, Or.inl (by rw [h1]; norm_num)⟩
    · exact Or.inl ⟨rfl, by norm_num, rfl, Or.inr (by rw [h1]; norm_num)⟩

private lemma huangSo_sol_1_1_0 (W Y : ℝ) :
    (0 ≤ Y ∧ IsHuangSoSystemSol 1 1 0 W Y) ↔
      (W = 1 ∧ Y = 1) ∨ (W = -1 ∧ Y = 1) := by
  rw [isHuangSoSystemSol_and_nonneg_iff (by norm_num) (fun h ↦ by linarith)]
  have h1 : Real.sqrt (1 : ℝ) = 1 := by norm_num
  have h2 : Real.sqrt (2 * Real.sqrt (1 : ℝ) - 1) = 1 := by norm_num
  constructor
  · rintro (⟨_, hle, _⟩ | ⟨_, _, hW | hW, hY⟩ | ⟨hne, _⟩)
    · exfalso; linarith
    · left; exact ⟨by linarith [hW, h2], by linarith [hY, h1]⟩
    · right; exact ⟨by linarith [hW, h2], by linarith [hY, h1]⟩
    · exact absurd rfl hne
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, by norm_num, Or.inl h2.symm, h1.symm⟩)
    · exact Or.inr (Or.inl ⟨rfl, by norm_num, Or.inr (by rw [h2]), h1.symm⟩)

private lemma huangSo_cubic_root_3_3_2 : huangSoCubicPosRoot 3 3 2 = 1 := by
  apply huangSoCubicPosRoot_eq_of_pos_root (by norm_num) (fun h ↦ by linarith) (by norm_num)
  rw [eval_huangSoCubic]; norm_num

private lemma huangSo_sol_3_3_2 (W Y : ℝ) :
    (0 ≤ Y ∧ IsHuangSoSystemSol 3 3 2 W Y) ↔
      (W = 1 ∧ Y = 3) ∨ (W = -1 ∧ Y = 1) := by
  rw [isHuangSoSystemSol_and_nonneg_iff (by norm_num) (fun h ↦ by linarith)]
  have hr : huangSoCubicPosRoot 3 3 2 = 1 := huangSo_cubic_root_3_3_2
  have hs : Real.sqrt (huangSoCubicPosRoot 3 3 2) = 1 := by rw [hr]; norm_num
  constructor
  · rintro (⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, ⟨hW, hY⟩ | ⟨hW, hY⟩⟩)
    · exfalso; norm_num at h0
    · exfalso; norm_num at h0
    · left; rw [hs] at hW hY; rw [hr] at hY; exact ⟨hW, by linarith⟩
    · right; rw [hs] at hW hY; rw [hr] at hY; exact ⟨hW, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨by norm_num, Or.inl ⟨hs.symm, by rw [hs, hr]; norm_num⟩⟩)
    · exact Or.inr (Or.inr ⟨by norm_num, Or.inr ⟨by rw [hs], by rw [hs, hr]; norm_num⟩⟩)

private noncomputable def huangSoCase4Eval (b c : ℍ[ℝ]) (W Y : ℝ) : ℍ[ℝ] :=
  let m := W ^ 2 + b.imI ^ 2 + b.imJ ^ 2 + b.imK ^ 2
  ⟨(W - b.re) / 2,
    ((c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y) * b.imI - W * c.imI +
      (b.imJ * c.imK - b.imK * c.imJ)) / m,
    ((c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y) * b.imJ - W * c.imJ +
      (b.imK * c.imI - b.imI * c.imK)) / m,
    ((c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y) * b.imK - W * c.imK +
      b.imI * c.imJ - b.imJ * c.imI) / m⟩

private lemma case4_sol_iff_of_huangSo_pair {b c x₁ x₂ : ℍ[ℝ]} (hb : b.im ≠ 0)
    {A B C W₁ Y₁ W₂ Y₂ : ℝ}
    (hA : quadParamA b c = A) (hB : quadParamB b c = B) (hC : quadParamC b c = C)
    (hsys : ∀ W Y : ℝ,
      (0 ≤ Y ∧ IsHuangSoSystemSol A B C W Y) ↔
        (W = W₁ ∧ Y = Y₁) ∨ (W = W₂ ∧ Y = Y₂))
    (hx₁ : x₁ = huangSoCase4Eval b c W₁ Y₁) (hx₂ : x₂ = huangSoCase4Eval b c W₂ Y₂)
    (x : ℍ[ℝ]) :
    x ^ 2 + b * x + c = 0 ↔ x = x₁ ∨ x = x₂ := by
  rw [sq_add_mul_add_eq_zero_iff_case4_coords (α := -1) (β := -1)
    neg_one_lt_zero neg_one_lt_zero hb c x, hA, hB, hC]
  constructor
  · rintro ⟨W, Y, hY0, hsol, _, hre, hi, hj, hk⟩
    rcases (hsys W Y).mp ⟨hY0, hsol⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; rw [hx₁]; ext <;> simp [huangSoCase4Eval, hre, hi, hj, hk]
    · right; rw [hx₂]; ext <;> simp [huangSoCase4Eval, hre, hi, hj, hk]
  · rintro (rfl | rfl)
    · obtain ⟨hY0, hsol⟩ := (hsys W₁ Y₁).mpr (Or.inl ⟨rfl, rfl⟩)
      refine ⟨W₁, Y₁, hY0, hsol, case4_denom_pos neg_one_lt_zero neg_one_lt_zero hb W₁, ?_⟩
      simp [hx₁, huangSoCase4Eval]
    · obtain ⟨hY0, hsol⟩ := (hsys W₂ Y₂).mpr (Or.inr ⟨rfl, rfl⟩)
      refine ⟨W₂, Y₂, hY0, hsol, case4_denom_pos neg_one_lt_zero neg_one_lt_zero hb W₂, ?_⟩
      simp [hx₂, huangSoCase4Eval]

/-- Exact Huang–So invariants `(A, B, C) = (3, 2, 0)` for `b = ⟨0, 1, 0, 0⟩` and
`c = ⟨1, 0, 1, 0⟩` in `ℍ[ℝ]`. -/
theorem ex5_1_params :
    quadParamA (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ⟨1, 0, 1, 0⟩ = 3 ∧
      quadParamB (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ⟨1, 0, 1, 0⟩ = 2 ∧
      quadParamC (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ⟨1, 0, 1, 0⟩ = 0 := by
  simp only [quadParamA_eq, quadParamB_eq, quadParamC_eq]; norm_num

/-- Complete solution characterization for `x ^ 2 + ⟨0, 1, 0, 0⟩ * x + ⟨1, 0, 1, 0⟩ = 0` in
`ℍ[ℝ]`. -/
theorem ex5_1_sols (x : ℍ[ℝ]) :
    x ^ 2 + (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * x + ⟨1, 0, 1, 0⟩ = 0 ↔
      x = ⟨0, -1, 0, 1⟩ ∨ x = ⟨0, 0, 0, 1⟩ := by
  obtain ⟨hA, hB, hC⟩ := ex5_1_params
  refine case4_sol_iff_of_huangSo_pair (fun h ↦ by simpa using congrArg imI h)
    hA hB hC huangSo_sol_3_2_0 ?_ ?_ x <;>
    · ext <;> dsimp only [huangSoCase4Eval] <;> norm_num

/-- Exact Huang–So invariants `(A, B, C) = (1, 1, 0)` for `b = ⟨0, 1, 0, 0⟩` and
`c = ⟨0, 0, 1, 0⟩` in `ℍ[ℝ]`. -/
theorem ex5_2_params :
    quadParamA (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ⟨0, 0, 1, 0⟩ = 1 ∧
      quadParamB (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ⟨0, 0, 1, 0⟩ = 1 ∧
      quadParamC (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ⟨0, 0, 1, 0⟩ = 0 := by
  simp only [quadParamA_eq, quadParamB_eq, quadParamC_eq]; norm_num

/-- Complete solution characterization for `x ^ 2 + ⟨0, 1, 0, 0⟩ * x + ⟨0, 0, 1, 0⟩ = 0` in
`ℍ[ℝ]`. -/
theorem ex5_2_sols (x : ℍ[ℝ]) :
    x ^ 2 + (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * x + ⟨0, 0, 1, 0⟩ = 0 ↔
      x = ⟨1 / 2, -1 / 2, -1 / 2, 1 / 2⟩ ∨ x = ⟨-1 / 2, -1 / 2, 1 / 2, 1 / 2⟩ := by
  obtain ⟨hA, hB, hC⟩ := ex5_2_params
  refine case4_sol_iff_of_huangSo_pair (fun h ↦ by simpa using congrArg imI h)
    hA hB hC huangSo_sol_1_1_0 ?_ ?_ x <;>
    · ext <;> dsimp only [huangSoCase4Eval] <;> norm_num

/-- Exact Huang–So invariants `(A, B, C) = (3, 3, 2)` and exact positive auxiliary cubic root `1`
for `b = ⟨0, 1, 0, 0⟩` and `c = ⟨1, 1, 1, 0⟩` in `ℍ[ℝ]`. -/
theorem ex5_3_params :
    quadParamA (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ⟨1, 1, 1, 0⟩ = 3 ∧
      quadParamB (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ⟨1, 1, 1, 0⟩ = 3 ∧
      quadParamC (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ⟨1, 1, 1, 0⟩ = 2 ∧
      huangSoCubicPosRoot 3 3 2 = 1 := by
  refine ⟨?_, ?_, ?_, huangSo_cubic_root_3_3_2⟩ <;>
    · simp only [quadParamA_eq, quadParamB_eq, quadParamC_eq]; norm_num

/-- Complete solution characterization for `x ^ 2 + ⟨0, 1, 0, 0⟩ * x + ⟨1, 1, 1, 0⟩ = 0` in
`ℍ[ℝ]`. -/
theorem ex5_3_sols (x : ℍ[ℝ]) :
    x ^ 2 + (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * x + ⟨1, 1, 1, 0⟩ = 0 ↔
      x = ⟨1 / 2, -3 / 2, -1 / 2, 1 / 2⟩ ∨ x = ⟨-1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ := by
  obtain ⟨hA, hB, hC, _⟩ := ex5_3_params
  refine case4_sol_iff_of_huangSo_pair (fun h ↦ by simpa using congrArg imI h)
    hA hB hC huangSo_sol_3_3_2 ?_ ?_ x <;>
    · ext <;> dsimp only [huangSoCase4Eval] <;> norm_num

/-- Exact Huang–So invariants `(A, B, C) = (3, 2, 0)` for `b = ⟨0, 1, 1, 1⟩` and
`c = ⟨0, -1, 0, 1⟩` in `ℍ[ℝ,-1,-1]` (and `ℍ[ℝ]`). -/
theorem ex5_8a_params :
    quadParamA (⟨0, 1, 1, 1⟩ : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)]) ⟨0, -1, 0, 1⟩ = 3 ∧
      quadParamB (⟨0, 1, 1, 1⟩ : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)]) ⟨0, -1, 0, 1⟩ = 2 ∧
      quadParamC (⟨0, 1, 1, 1⟩ : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)]) ⟨0, -1, 0, 1⟩ = 0 := by
  simp only [quadParamA_eq, quadParamB_eq, quadParamC_eq]; norm_num

/-- Complete solution characterization for `x ^ 2 + ⟨0, 1, 1, 1⟩ * x + ⟨0, -1, 0, 1⟩ = 0` in
`ℍ[ℝ,-1,-1]` (and `ℍ[ℝ]`). -/
theorem ex5_8a_sols (x : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)]) :
    x ^ 2 + (⟨0, 1, 1, 1⟩ : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)]) * x + ⟨0, -1, 0, 1⟩ = 0 ↔
      x = ⟨0, -1 / 3, -4 / 3, -1 / 3⟩ ∨ x = ⟨0, 0, -1, 0⟩ := by
  obtain ⟨hA, hB, hC⟩ := ex5_8a_params
  refine case4_sol_iff_of_huangSo_pair (fun h ↦ by simpa using congrArg imI h)
    hA hB hC huangSo_sol_3_2_0 ?_ ?_ x <;>
    · ext <;> dsimp only [huangSoCase4Eval] <;> norm_num

/-- Right-multiplication order `x ^ 2 + x * b + c` fails to vanish at the solutions of
`x ^ 2 + b * x + c = 0` for `b = ⟨0, 1, 0, 0⟩` and `c = ⟨1, 0, 1, 0⟩` in `ℍ[ℝ]`. -/
theorem erratum_ex_5_1_right_mul_order :
    let b : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    let c : ℍ[ℝ] := ⟨1, 0, 1, 0⟩
    let x₁ : ℍ[ℝ] := ⟨0, -1, 0, 1⟩
    let x₂ : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
    x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
      x₁ ^ 2 + x₁ * b + c = ⟨0, 0, 2, 0⟩ ∧ x₁ ^ 2 + x₁ * b + c ≠ 0 ∧
      x₂ ^ 2 + x₂ * b + c = ⟨0, 0, 2, 0⟩ ∧ x₂ ^ 2 + x₂ * b + c ≠ 0 := by
  intro b c x₁ x₂
  have h1 : x₁ ^ 2 + x₁ * b + c = ⟨0, 0, 2, 0⟩ := by
    ext <;> simp only [b, c, x₁, sq, re_add, imI_add, imJ_add, imK_add, re_mul, imI_mul, imJ_mul,
      imK_mul] <;> norm_num
  have h2 : x₂ ^ 2 + x₂ * b + c = ⟨0, 0, 2, 0⟩ := by
    ext <;> simp only [b, c, x₂, sq, re_add, imI_add, imJ_add, imK_add, re_mul, imI_mul, imJ_mul,
      imK_mul] <;> norm_num
  refine ⟨(ex5_1_sols x₁).mpr (Or.inl rfl), (ex5_1_sols x₂).mpr (Or.inr rfl),
    h1, fun h ↦ ?_, h2, fun h ↦ ?_⟩
  · have hj := congrArg imJ (h1.symm.trans h); norm_num at hj
  · have hj := congrArg imJ (h2.symm.trans h); norm_num at hj

/-- Right-multiplication order `x ^ 2 + x * b + c` fails to vanish at the solutions of
`x ^ 2 + b * x + c = 0` for `b = ⟨0, 1, 0, 0⟩` and `c = ⟨0, 0, 1, 0⟩` in `ℍ[ℝ]`. -/
theorem erratum_ex_5_2_right_mul_order :
    let b : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    let c : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
    let x₁ : ℍ[ℝ] := ⟨1 / 2, -1 / 2, -1 / 2, 1 / 2⟩
    let x₂ : ℍ[ℝ] := ⟨-1 / 2, -1 / 2, 1 / 2, 1 / 2⟩
    x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
      x₁ ^ 2 + x₁ * b + c = ⟨0, 0, 1, 1⟩ ∧ x₁ ^ 2 + x₁ * b + c ≠ 0 ∧
      x₂ ^ 2 + x₂ * b + c = ⟨0, 0, 1, -1⟩ ∧ x₂ ^ 2 + x₂ * b + c ≠ 0 := by
  intro b c x₁ x₂
  have h1 : x₁ ^ 2 + x₁ * b + c = ⟨0, 0, 1, 1⟩ := by
    ext <;> simp only [b, c, x₁, sq, re_add, imI_add, imJ_add, imK_add, re_mul, imI_mul, imJ_mul,
      imK_mul] <;> norm_num
  have h2 : x₂ ^ 2 + x₂ * b + c = ⟨0, 0, 1, -1⟩ := by
    ext <;> simp only [b, c, x₂, sq, re_add, imI_add, imJ_add, imK_add, re_mul, imI_mul, imJ_mul,
      imK_mul] <;> norm_num
  refine ⟨(ex5_2_sols x₁).mpr (Or.inl rfl), (ex5_2_sols x₂).mpr (Or.inr rfl),
    h1, fun h ↦ ?_, h2, fun h ↦ ?_⟩
  · have hj := congrArg imJ (h1.symm.trans h); norm_num at hj
  · have hj := congrArg imJ (h2.symm.trans h); norm_num at hj

/-- Right-multiplication order `x ^ 2 + x * b + c` fails to vanish at the solutions of
`x ^ 2 + b * x + c = 0` for `b = ⟨0, 1, 0, 0⟩` and `c = ⟨1, 1, 1, 0⟩` in `ℍ[ℝ]`. -/
theorem erratum_ex_5_3_right_mul_order :
    let b : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    let c : ℍ[ℝ] := ⟨1, 1, 1, 0⟩
    let x₁ : ℍ[ℝ] := ⟨1 / 2, -3 / 2, -1 / 2, 1 / 2⟩
    let x₂ : ℍ[ℝ] := ⟨-1 / 2, 1 / 2, 1 / 2, 1 / 2⟩
    x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
      x₁ ^ 2 + x₁ * b + c = ⟨0, 0, 1, 1⟩ ∧ x₁ ^ 2 + x₁ * b + c ≠ 0 ∧
      x₂ ^ 2 + x₂ * b + c = ⟨0, 0, 1, -1⟩ ∧ x₂ ^ 2 + x₂ * b + c ≠ 0 := by
  intro b c x₁ x₂
  have h1 : x₁ ^ 2 + x₁ * b + c = ⟨0, 0, 1, 1⟩ := by
    ext <;> simp only [b, c, x₁, sq, re_add, imI_add, imJ_add, imK_add, re_mul, imI_mul, imJ_mul,
      imK_mul] <;> norm_num
  have h2 : x₂ ^ 2 + x₂ * b + c = ⟨0, 0, 1, -1⟩ := by
    ext <;> simp only [b, c, x₂, sq, re_add, imI_add, imJ_add, imK_add, re_mul, imI_mul, imJ_mul,
      imK_mul] <;> norm_num
  refine ⟨(ex5_3_sols x₁).mpr (Or.inl rfl), (ex5_3_sols x₂).mpr (Or.inr rfl),
    h1, fun h ↦ ?_, h2, fun h ↦ ?_⟩
  · have hj := congrArg imJ (h1.symm.trans h); norm_num at hj
  · have hj := congrArg imJ (h2.symm.trans h); norm_num at hj

/-- Candidate quaternions `⟨0, -1/3, -2/3, -1/3⟩` and `⟨0, 0, -1/3, 0⟩` do not solve
`x ^ 2 + ⟨0, 1, 1, 1⟩ * x + ⟨0, -1, 0, 1⟩ = 0` in `ℍ[ℝ]`. -/
theorem erratum_ex_5_8a_printed_output :
    let b : ℍ[ℝ] := ⟨0, 1, 1, 1⟩
    let c : ℍ[ℝ] := ⟨0, -1, 0, 1⟩
    let x₁_print : ℍ[ℝ] := ⟨0, -1 / 3, -2 / 3, -1 / 3⟩
    let x₂_print : ℍ[ℝ] := ⟨0, 0, -1 / 3, 0⟩
    x₁_print ^ 2 + b * x₁_print + c = ⟨2 / 3, -2 / 3, 0, 2 / 3⟩ ∧
      x₁_print ^ 2 + b * x₁_print + c ≠ 0 ∧
      x₂_print ^ 2 + b * x₂_print + c = ⟨2 / 9, -2 / 3, 0, 2 / 3⟩ ∧
      x₂_print ^ 2 + b * x₂_print + c ≠ 0 := by
  intro b c x₁_print x₂_print
  have h1 : x₁_print ^ 2 + b * x₁_print + c = ⟨2 / 3, -2 / 3, 0, 2 / 3⟩ := by
    ext <;> simp only [b, c, x₁_print, sq, re_add, imI_add, imJ_add, imK_add, re_mul, imI_mul,
      imJ_mul, imK_mul] <;> norm_num
  have h2 : x₂_print ^ 2 + b * x₂_print + c = ⟨2 / 9, -2 / 3, 0, 2 / 3⟩ := by
    ext <;> simp only [b, c, x₂_print, sq, re_add, imI_add, imJ_add, imK_add, re_mul, imI_mul,
      imJ_mul, imK_mul] <;> norm_num
  refine ⟨h1, fun h ↦ ?_, h2, fun h ↦ ?_⟩
  · have hre := congrArg re (h1.symm.trans h)
    norm_num at hre
  · have hre := congrArg re (h2.symm.trans h)
    norm_num at hre

end Papers.arxiv_2304_08930
