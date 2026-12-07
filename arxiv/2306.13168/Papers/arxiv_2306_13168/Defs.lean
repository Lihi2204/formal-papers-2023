/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Chehade, Shuzhou Wang, Zhenhua Wang,
   "Suzuki Type Estimates for Exponentiated Sums and Generalized Lie-Trotter Formulas in
   JB-Algebras", arXiv:2306.13168 (v3), https://arxiv.org/abs/2306.13168v3, DOI:
   https://doi.org/10.1016/j.laa.2023.10.004. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.JordanBanach.LieTrotter

/-!
# Trotter Products, Symmetrized Curves, and Index Reductions for JB-Algebras

This module defines the paper-specific multi-factor Trotter products, symmetrized exponential
curves, odd-length nested triple curves, and the symmetric-to-odd index reduction on top of the
canonical `PaperLib` Jordan–Banach and JB-algebra hierarchy
(`PaperLib.Analysis.JordanBanach`), under standard Lean axioms:

1. **Left-nested Trotter product (`trotterProduct`)**: the $n$-th Jordan power of
   `leftJordanProd (fun j ↦ exp 𝕜 ((n : 𝕜)⁻¹ • x j))`.
2. **Symmetrized Trotter curve, step, and product (`symmTrotterCurve`, `symmTrotterStep`,
   `symmTrotterProduct`)**: recursively nested quadratic/triple sandwich of
   `exp 𝕜 (((2 : 𝕜)⁻¹ * t) • x (Fin.last (m + 1)))` around the preceding $(m + 1)$-factor curve,
   together with its $t = 0$ value and derivative.
3. **Odd-length nested triple curve, step, and product (`oddTripleCurve`,
   `oddTripleTrotterStep`, `oddTripleTrotterProduct`)**: recursively nested normalized triple
   products of $(2m + 1)$ Jordan exponentials, together with its $t = 0$ value and derivative.
4. **Symmetric-to-odd index reduction (`symmToOddPair`)**: maps a family `x : Fin (m + 1) → A` to
   the $(2m + 1)$-element family `(x 0, x 1 / 2, x 1 / 2, ..., x m / 2, x m / 2)`, preserving sums
   (`sum_symmToOddPair`) and identifying the resulting odd triple curve and Trotter product with
   `symmTrotterCurve` and `symmTrotterProduct`.

## Main declarations

* `trotterProduct`, `trotterProduct_def`, `trotterProduct_zero_dim`, `trotterProduct_zero`,
  `trotterProduct_one`, `trotterProduct_one_of_pos`, `trotterProduct_two`
* `symmTrotterCurve`, `symmTrotterCurve_zero_dim`, `symmTrotterCurve_one`,
  `symmTrotterCurve_succ_succ`, `symmTrotterCurve_succ_succ_eq_quadOp`,
  `symmTrotterCurve_at_zero`, `hasDerivAt_symmTrotterCurve_at_zero`
* `symmTrotterStep`, `symmTrotterStep_def`, `symmTrotterStep_zero_dim`,
  `symmTrotterStep_at_zero`, `symmTrotterStep_one`, `symmTrotterStep_succ_succ`,
  `symmTrotterStep_succ_succ_eq_quadOp`
* `symmTrotterProduct`, `symmTrotterProduct_def`, `symmTrotterProduct_zero_dim`,
  `symmTrotterProduct_zero`, `symmTrotterProduct_one`, `symmTrotterProduct_one_of_pos`,
  `symmTrotterProduct_two`, `symmTrotterProduct_two_eq_jordanTriple`
* `oddTripleCurve`, `oddTripleCurve_zero`, `oddTripleCurve_succ`, `oddTripleCurve_at_zero`,
  `hasDerivAt_oddTripleCurve_at_zero`
* `oddTripleTrotterStep`, `oddTripleTrotterStep_def`, `oddTripleTrotterStep_at_zero`,
  `oddTripleTrotterStep_zero`, `oddTripleTrotterStep_succ`
* `oddTripleTrotterProduct`, `oddTripleTrotterProduct_def`, `oddTripleTrotterProduct_zero`,
  `oddTripleTrotterProduct_one`, `oddTripleTrotterProduct_one_of_pos`,
  `oddTripleTrotterProduct_succ`
* `symmToOddPair`, `symmToOddPair_def`, `symmToOddPair_zero`, `symmToOddPair_two_mul_add_one`,
  `symmToOddPair_two_mul_add_two`, `symmToOddPair_castSucc`, `sum_symmToOddPair`,
  `oddTripleCurve_symmToOddPair`, `oddTripleTrotterStep_symmToOddPair`,
  `oddTripleTrotterProduct_symmToOddPair`

## Source correspondence

* `main.tex`:
  - Definition 2.1 (commutative Jordan algebra) — canonical `PaperLib` class `IsCommJordan`
    (`Mathlib.Algebra.Jordan.Basic`, via `PaperLib.Algebra.Jordan.JBAlgebra`)
  - Definition 2.2 (real or complex Jordan–Banach algebra) — canonical `PaperLib` classes
    `NonUnitalJordanBanachAlgebra` and `JordanBanachAlgebra`
    (`PaperLib.Algebra.Jordan.JBAlgebra`)
  - Definition 2.3 (real JB-algebra) — canonical `PaperLib` classes `NonUnitalJBAlgebra` and
    `JBAlgebra` (`PaperLib.Algebra.Jordan.JBAlgebra`)
  - Definition 2.4 (Eq. (2.1), Jordan triple product $\{A, B, C\}$ and quadratic operator
    $U_A(B)$) — canonical `PaperLib` operations `CommJordan.jordanTriple` and `CommJordan.quadOp`
    (`PaperLib.Algebra.Jordan.JBAlgebra`, `PaperLib.Algebra.NonAssociative.Jordan.Basic`)
  - Exponential map $\exp(A)$ — canonical `PaperLib` definition `JordanBanach.exp`
    (`PaperLib.Analysis.JordanBanach.Exponential`)
  - Section 3 ($g_n(\{A_j\})$, $f_n(\{A_j\})$, and $H_k$) —
    `Papers.arxiv_2306_13168.trotterProduct`, `Papers.arxiv_2306_13168.symmTrotterCurve`,
    `Papers.arxiv_2306_13168.symmTrotterStep`, `Papers.arxiv_2306_13168.symmTrotterProduct`
  - Section 4 ($h_k(z)$, $h_n(\{A_j\})$, and odd-to-symmetrized reduction) —
    `Papers.arxiv_2306_13168.oddTripleCurve`,
    `Papers.arxiv_2306_13168.oddTripleTrotterStep`,
    `Papers.arxiv_2306_13168.oddTripleTrotterProduct`,
    `Papers.arxiv_2306_13168.symmToOddPair`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_13168

open JordanBanach
open PaperLib
open PaperLib.CommJordan PaperLib.JordanBanach

section TrotterDefs

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

private lemma unitalMulPow_one_left (n : ℕ) : unitalMulPow (1 : A) n = 1 := by
  simpa only [exp_zero, smul_zero] using unitalMulPow_exp (𝕜 := 𝕜) (0 : A) n

/-! ### 1. Left-Nested Trotter Product -/

/-- Left-nested $n$-step Lie–Trotter product
`unitalMulPow (leftJordanProd (fun j ↦ exp 𝕜 ((n : 𝕜)⁻¹ • x j))) n` in a unital Jordan–Banach
`𝕜`-algebra. -/
@[expose] def trotterProduct {m : ℕ} (x : Fin m → A) (n : ℕ) : A :=
  unitalMulPow (leftJordanProd (fun j ↦ exp 𝕜 ((n : 𝕜)⁻¹ • x j))) n

/-- Definitional formula for `Papers.arxiv_2306_13168.trotterProduct`. -/
theorem trotterProduct_def {m : ℕ} (x : Fin m → A) (n : ℕ) :
    trotterProduct 𝕜 x n =
      unitalMulPow (leftJordanProd (fun j ↦ exp 𝕜 ((n : 𝕜)⁻¹ • x j))) n := rfl

/-- Zero-dimensional specialization `trotterProduct 𝕜 x n = 1` for `x : Fin 0 → A`. -/
@[simp, grind =]
theorem trotterProduct_zero_dim (x : Fin 0 → A) (n : ℕ) :
    trotterProduct 𝕜 x n = 1 := by
  rw [trotterProduct_def, leftJordanProd_zero, unitalMulPow_one_left 𝕜]

/-- Zero-step specialization `trotterProduct 𝕜 x 0 = 1`. -/
@[simp, grind =]
theorem trotterProduct_zero {m : ℕ} (x : Fin m → A) :
    trotterProduct 𝕜 x 0 = 1 := by
  rw [trotterProduct_def, unitalMulPow_zero]

/-- Single-element specialization
`trotterProduct 𝕜 x n = unitalMulPow (exp 𝕜 ((n : 𝕜)⁻¹ • x 0)) n` for `x : Fin 1 → A`. -/
@[simp, grind =]
theorem trotterProduct_one (x : Fin 1 → A) (n : ℕ) :
    trotterProduct 𝕜 x n = unitalMulPow (exp 𝕜 ((n : 𝕜)⁻¹ • x 0)) n := by
  rw [trotterProduct_def, leftJordanProd_one]

/-- Positive-step evaluation `trotterProduct 𝕜 x n = exp 𝕜 (x 0)` for a single element. -/
theorem trotterProduct_one_of_pos (x : Fin 1 → A) {n : ℕ} (hn : 0 < n) :
    trotterProduct 𝕜 x n = exp 𝕜 (x 0) := by
  rw [trotterProduct_one, unitalMulPow_exp, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

/-- Two-element specialization
`trotterProduct 𝕜 x n = unitalMulPow (exp 𝕜 ((n : 𝕜)⁻¹ • x 0) * exp 𝕜 ((n : 𝕜)⁻¹ • x 1)) n`. -/
@[simp, grind =]
theorem trotterProduct_two (x : Fin 2 → A) (n : ℕ) :
    trotterProduct 𝕜 x n =
      unitalMulPow (exp 𝕜 ((n : 𝕜)⁻¹ • x 0) * exp 𝕜 ((n : 𝕜)⁻¹ • x 1)) n := by
  rw [trotterProduct_def, leftJordanProd_two]

/-! ### 2. Symmetrized Trotter Curve, Step, and Product -/

/-- Recursively symmetrized exponential curve of `x : Fin m → A` at parameter `t : 𝕜`, defined
by `1` at `m = 0`, `exp 𝕜 (t • x 0)` at `m = 1`, and the normalized Jordan triple sandwich of
`exp 𝕜 (((2 : 𝕜)⁻¹ * t) • x (Fin.last (m + 1)))` around the `(m + 1)`-factor curve at
`m + 2`. -/
@[expose] def symmTrotterCurve : {m : ℕ} → (Fin m → A) → 𝕜 → A
  | 0, _, _ => 1
  | 1, x, t => exp 𝕜 (t • x 0)
  | m + 2, x, t =>
    let outer := exp 𝕜 (((2 : 𝕜)⁻¹ * t) • x (Fin.last (m + 1)))
    CommJordan.jordanTriple outer
      (symmTrotterCurve (fun j : Fin (m + 1) ↦ x j.castSucc) t) outer

/-- Zero-dimensional specialization `symmTrotterCurve 𝕜 x t = 1` for `x : Fin 0 → A`. -/
@[simp, grind =]
theorem symmTrotterCurve_zero_dim (x : Fin 0 → A) (t : 𝕜) :
    symmTrotterCurve 𝕜 x t = 1 := rfl

/-- Single-element specialization `symmTrotterCurve 𝕜 x t = exp 𝕜 (t • x 0)`. -/
@[simp, grind =]
theorem symmTrotterCurve_one (x : Fin 1 → A) (t : 𝕜) :
    symmTrotterCurve 𝕜 x t = exp 𝕜 (t • x 0) := rfl

/-- Recursive step of `Papers.arxiv_2306_13168.symmTrotterCurve` at length `m + 2`. -/
theorem symmTrotterCurve_succ_succ {m : ℕ} (x : Fin (m + 2) → A) (t : 𝕜) :
    symmTrotterCurve 𝕜 x t =
      CommJordan.jordanTriple (exp 𝕜 (((2 : 𝕜)⁻¹ * t) • x (Fin.last (m + 1))))
        (symmTrotterCurve 𝕜 (fun j : Fin (m + 1) ↦ x j.castSucc) t)
        (exp 𝕜 (((2 : 𝕜)⁻¹ * t) • x (Fin.last (m + 1)))) := rfl

/-- Quadratic-operator form of the recursive step of `Papers.arxiv_2306_13168.symmTrotterCurve`
at length `m + 2`. -/
theorem symmTrotterCurve_succ_succ_eq_quadOp {m : ℕ} (x : Fin (m + 2) → A) (t : 𝕜) :
    symmTrotterCurve 𝕜 x t =
      CommJordan.quadOp 𝕜 (exp 𝕜 (((2 : 𝕜)⁻¹ * t) • x (Fin.last (m + 1))))
        (symmTrotterCurve 𝕜 (fun j : Fin (m + 1) ↦ x j.castSucc) t) := by
  rw [symmTrotterCurve_succ_succ, CommJordan.jordanTriple_self 𝕜]

/-- Value of `symmTrotterCurve 𝕜 x` at `0 : 𝕜` equals `1`. -/
@[simp, grind =]
theorem symmTrotterCurve_at_zero {m : ℕ} (x : Fin m → A) :
    symmTrotterCurve 𝕜 x 0 = 1 := by
  induction m with
  | zero => exact symmTrotterCurve_zero_dim 𝕜 x 0
  | succ m ih =>
    cases m with
    | zero => simp [symmTrotterCurve_one]
    | succ k =>
      rw [symmTrotterCurve_succ_succ, ih]
      simp only [mul_zero, zero_smul, exp_zero, CommJordan.jordanTriple_one_one]

/-- Derivative of `symmTrotterCurve 𝕜 x` at `0 : 𝕜` equals `∑ j, x j`. -/
theorem hasDerivAt_symmTrotterCurve_at_zero {m : ℕ} (x : Fin m → A) :
    HasDerivAt (symmTrotterCurve 𝕜 x) (∑ j, x j) 0 := by
  induction m with
  | zero =>
    simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
      (hasDerivAt_const (0 : 𝕜) (1 : A)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ (symmTrotterCurve_zero_dim 𝕜 x t))
  | succ m ih =>
    cases m with
    | zero =>
      rw [show (∑ j, x j) = x 0 from Fin.sum_univ_one x]
      simpa only [zero_smul, exp_zero, mul_one] using
        (hasDerivAt_exp_smul (𝕜 := 𝕜) (0 : 𝕜) (x 0)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ symmTrotterCurve_one 𝕜 x t)
    | succ k =>
      let f : 𝕜 → A := fun t ↦ exp 𝕜 (t • ((2 : 𝕜)⁻¹ • x (Fin.last (k + 1))))
      have hf : HasDerivAt f ((2 : 𝕜)⁻¹ • x (Fin.last (k + 1))) 0 := by
        simpa only [f, zero_smul, exp_zero, mul_one] using
          hasDerivAt_exp_smul (𝕜 := 𝕜) (0 : 𝕜) ((2 : 𝕜)⁻¹ • x (Fin.last (k + 1)))
      have hf0 : f 0 = 1 := by simp [f]
      have hg := ih (fun j : Fin (k + 1) ↦ x j.castSucc)
      have hg0 : symmTrotterCurve 𝕜 (fun j : Fin (k + 1) ↦ x j.castSucc) 0 = 1 :=
        symmTrotterCurve_at_zero 𝕜 _
      have htri := hf.jordanTriple_at_zero 𝕜 hg hf hf0 hg0 hf0
      have hfun : (fun t ↦ CommJordan.jordanTriple (f t)
          (symmTrotterCurve 𝕜 (fun j : Fin (k + 1) ↦ x j.castSucc) t) (f t)) =
          symmTrotterCurve 𝕜 x := by
        ext t
        rw [symmTrotterCurve_succ_succ]
        simp only [f, smul_smul, mul_comm t (2 : 𝕜)⁻¹]
      have hhalf : (2 : 𝕜)⁻¹ • x (Fin.last (k + 1)) + (2 : 𝕜)⁻¹ • x (Fin.last (k + 1)) =
          x (Fin.last (k + 1)) := by
        rw [← add_smul]
        norm_num
      have hderiv : (2 : 𝕜)⁻¹ • x (Fin.last (k + 1)) +
          (∑ j : Fin (k + 1), x j.castSucc) + (2 : 𝕜)⁻¹ • x (Fin.last (k + 1)) =
          ∑ j : Fin (k + 2), x j := by
        conv_rhs => rw [Fin.sum_univ_castSucc]
        rw [add_right_comm, hhalf, add_comm]
      rw [hfun, hderiv] at htri
      exact htri

/-- Single step `symmTrotterCurve 𝕜 x (n : 𝕜)⁻¹` of the symmetrized Trotter approximation. -/
@[expose] def symmTrotterStep {m : ℕ} (x : Fin m → A) (n : ℕ) : A :=
  symmTrotterCurve 𝕜 x (n : 𝕜)⁻¹

/-- Definitional formula for `Papers.arxiv_2306_13168.symmTrotterStep`. -/
theorem symmTrotterStep_def {m : ℕ} (x : Fin m → A) (n : ℕ) :
    symmTrotterStep 𝕜 x n = symmTrotterCurve 𝕜 x (n : 𝕜)⁻¹ := rfl

/-- Zero-dimensional specialization `symmTrotterStep 𝕜 x n = 1` for `x : Fin 0 → A`. -/
@[simp, grind =]
theorem symmTrotterStep_zero_dim (x : Fin 0 → A) (n : ℕ) :
    symmTrotterStep 𝕜 x n = 1 := rfl

/-- Zero-step specialization `symmTrotterStep 𝕜 x 0 = 1`. -/
@[simp, grind =]
theorem symmTrotterStep_at_zero {m : ℕ} (x : Fin m → A) :
    symmTrotterStep 𝕜 x 0 = 1 := by
  rw [symmTrotterStep_def, Nat.cast_zero, inv_zero, symmTrotterCurve_at_zero]

/-- Single-element specialization `symmTrotterStep 𝕜 x n = exp 𝕜 ((n : 𝕜)⁻¹ • x 0)`. -/
@[simp, grind =]
theorem symmTrotterStep_one (x : Fin 1 → A) (n : ℕ) :
    symmTrotterStep 𝕜 x n = exp 𝕜 ((n : 𝕜)⁻¹ • x 0) := rfl

/-- Recursive step of `Papers.arxiv_2306_13168.symmTrotterStep` at length `m + 2`. -/
theorem symmTrotterStep_succ_succ {m : ℕ} (x : Fin (m + 2) → A) (n : ℕ) :
    symmTrotterStep 𝕜 x n =
      CommJordan.jordanTriple (exp 𝕜 (((2 : 𝕜)⁻¹ * (n : 𝕜)⁻¹) • x (Fin.last (m + 1))))
        (symmTrotterStep 𝕜 (fun j : Fin (m + 1) ↦ x j.castSucc) n)
        (exp 𝕜 (((2 : 𝕜)⁻¹ * (n : 𝕜)⁻¹) • x (Fin.last (m + 1)))) := rfl

/-- Quadratic-operator form of `Papers.arxiv_2306_13168.symmTrotterStep` at length `m + 2`. -/
theorem symmTrotterStep_succ_succ_eq_quadOp {m : ℕ} (x : Fin (m + 2) → A) (n : ℕ) :
    symmTrotterStep 𝕜 x n =
      CommJordan.quadOp 𝕜 (exp 𝕜 (((2 : 𝕜)⁻¹ * (n : 𝕜)⁻¹) • x (Fin.last (m + 1))))
        (symmTrotterStep 𝕜 (fun j : Fin (m + 1) ↦ x j.castSucc) n) := by
  rw [symmTrotterStep_succ_succ, CommJordan.jordanTriple_self 𝕜]

/-- Symmetrized $n$-step Lie–Trotter product `unitalMulPow (symmTrotterStep 𝕜 x n) n`. -/
@[expose] def symmTrotterProduct {m : ℕ} (x : Fin m → A) (n : ℕ) : A :=
  unitalMulPow (symmTrotterStep 𝕜 x n) n

/-- Definitional formula for `Papers.arxiv_2306_13168.symmTrotterProduct`. -/
theorem symmTrotterProduct_def {m : ℕ} (x : Fin m → A) (n : ℕ) :
    symmTrotterProduct 𝕜 x n = unitalMulPow (symmTrotterStep 𝕜 x n) n := rfl

/-- Zero-dimensional specialization `symmTrotterProduct 𝕜 x n = 1` for `x : Fin 0 → A`. -/
@[simp, grind =]
theorem symmTrotterProduct_zero_dim (x : Fin 0 → A) (n : ℕ) :
    symmTrotterProduct 𝕜 x n = 1 := by
  rw [symmTrotterProduct_def, symmTrotterStep_zero_dim, unitalMulPow_one_left 𝕜]

/-- Zero-step specialization `symmTrotterProduct 𝕜 x 0 = 1`. -/
@[simp, grind =]
theorem symmTrotterProduct_zero {m : ℕ} (x : Fin m → A) :
    symmTrotterProduct 𝕜 x 0 = 1 := by
  rw [symmTrotterProduct_def, unitalMulPow_zero]

/-- Single-element specialization
`symmTrotterProduct 𝕜 x n = unitalMulPow (exp 𝕜 ((n : 𝕜)⁻¹ • x 0)) n`. -/
@[simp, grind =]
theorem symmTrotterProduct_one (x : Fin 1 → A) (n : ℕ) :
    symmTrotterProduct 𝕜 x n = unitalMulPow (exp 𝕜 ((n : 𝕜)⁻¹ • x 0)) n := by
  rw [symmTrotterProduct_def, symmTrotterStep_one]

/-- Positive-step evaluation `symmTrotterProduct 𝕜 x n = exp 𝕜 (x 0)` for a single element. -/
theorem symmTrotterProduct_one_of_pos (x : Fin 1 → A) {n : ℕ} (hn : 0 < n) :
    symmTrotterProduct 𝕜 x n = exp 𝕜 (x 0) := by
  rw [symmTrotterProduct_one, unitalMulPow_exp, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

/-- Two-element quadratic-operator expression for
`Papers.arxiv_2306_13168.symmTrotterProduct`. -/
@[simp, grind =]
theorem symmTrotterProduct_two (x : Fin 2 → A) (n : ℕ) :
    symmTrotterProduct 𝕜 x n =
      unitalMulPow
        (CommJordan.quadOp 𝕜 (exp 𝕜 ((2 * (n : 𝕜))⁻¹ • x 1)) (exp 𝕜 ((n : 𝕜)⁻¹ • x 0))) n := by
  rw [symmTrotterProduct_def, symmTrotterStep_succ_succ_eq_quadOp, symmTrotterStep_one,
    ← mul_inv]
  rfl

/-- Triple-product expression for the two-element symmetrized Trotter product. -/
theorem symmTrotterProduct_two_eq_jordanTriple (x : Fin 2 → A) (n : ℕ) :
    symmTrotterProduct 𝕜 x n =
      unitalMulPow
        (CommJordan.jordanTriple (exp 𝕜 ((2 * (n : 𝕜))⁻¹ • x 1)) (exp 𝕜 ((n : 𝕜)⁻¹ • x 0))
          (exp 𝕜 ((2 * (n : 𝕜))⁻¹ • x 1))) n := by
  rw [symmTrotterProduct_two, CommJordan.quadOp_eq_jordanTriple 𝕜]

/-! ### 3. Odd-Length Triple Curve, Step, and Product -/

/-- Recursively nested normalized Jordan triple curve of `(2 * m + 1)` elements at `t : 𝕜`,
defined by `exp 𝕜 (t • x 0)` at `m = 0` and wrapping the `(2 * m + 1)`-factor curve between
`exp 𝕜 (t • x ⟨2 * m + 1, _⟩)` and `exp 𝕜 (t • x ⟨2 * m + 2, _⟩)` at `m + 1`. -/
@[expose] def oddTripleCurve : {m : ℕ} → (Fin (2 * m + 1) → A) → 𝕜 → A
  | 0, x, t => exp 𝕜 (t • x 0)
  | m + 1, x, t =>
    CommJordan.jordanTriple (exp 𝕜 (t • x ⟨2 * m + 1, by omega⟩))
      (oddTripleCurve (fun j : Fin (2 * m + 1) ↦ x ⟨j.1, by omega⟩) t)
      (exp 𝕜 (t • x ⟨2 * m + 2, by omega⟩))

private lemma sum_fin_two_mul_add_three {M : Type*} [AddCommMonoid M] {m : ℕ}
    (f : Fin (2 * (m + 1) + 1) → M) :
    ∑ j : Fin (2 * (m + 1) + 1), f j =
      (∑ j : Fin (2 * m + 1), f ⟨j.1, by omega⟩) +
        f ⟨2 * m + 1, by omega⟩ + f ⟨2 * m + 2, by omega⟩ := by
  have h : ∀ g : Fin ((2 * m + 1) + 2) → M,
      ∑ j : Fin ((2 * m + 1) + 2), g j =
        (∑ j : Fin (2 * m + 1), g ⟨j.1, by omega⟩) +
          g ⟨2 * m + 1, by omega⟩ + g ⟨2 * m + 2, by omega⟩ := fun g ↦ by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rfl
  exact h f

/-- Base case `m = 0` of `Papers.arxiv_2306_13168.oddTripleCurve`. -/
@[simp, grind =]
theorem oddTripleCurve_zero (x : Fin (2 * 0 + 1) → A) (t : 𝕜) :
    oddTripleCurve 𝕜 x t = exp 𝕜 (t • x 0) := rfl

/-- Recursive step of `Papers.arxiv_2306_13168.oddTripleCurve` at `m + 1`. -/
theorem oddTripleCurve_succ {m : ℕ} (x : Fin (2 * (m + 1) + 1) → A) (t : 𝕜) :
    oddTripleCurve 𝕜 x t =
      CommJordan.jordanTriple (exp 𝕜 (t • x ⟨2 * m + 1, by omega⟩))
        (oddTripleCurve 𝕜 (fun j : Fin (2 * m + 1) ↦ x ⟨j.1, by omega⟩) t)
        (exp 𝕜 (t • x ⟨2 * m + 2, by omega⟩)) := rfl

/-- Value of `oddTripleCurve 𝕜 x` at `0 : 𝕜` equals `1`. -/
@[simp, grind =]
theorem oddTripleCurve_at_zero {m : ℕ} (x : Fin (2 * m + 1) → A) :
    oddTripleCurve 𝕜 x 0 = 1 := by
  induction m with
  | zero => simp [oddTripleCurve_zero]
  | succ m ih =>
    rw [oddTripleCurve_succ, ih]
    simp only [zero_smul, exp_zero, CommJordan.jordanTriple_one_one]

/-- Derivative of `oddTripleCurve 𝕜 x` at `0 : 𝕜` equals `∑ j, x j`. -/
theorem hasDerivAt_oddTripleCurve_at_zero {m : ℕ} (x : Fin (2 * m + 1) → A) :
    HasDerivAt (oddTripleCurve 𝕜 x) (∑ j, x j) 0 := by
  induction m with
  | zero =>
    rw [show (∑ j, x j) = x 0 from Fin.sum_univ_one x]
    simpa only [zero_smul, exp_zero, mul_one] using
      (hasDerivAt_exp_smul (𝕜 := 𝕜) (0 : 𝕜) (x 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ oddTripleCurve_zero 𝕜 x t)
  | succ m ih =>
    have hf : HasDerivAt (fun t : 𝕜 ↦ exp 𝕜 (t • x ⟨2 * m + 1, by omega⟩))
        (x ⟨2 * m + 1, by omega⟩) 0 := by
      simpa only [zero_smul, exp_zero, mul_one] using
        hasDerivAt_exp_smul (𝕜 := 𝕜) (0 : 𝕜) (x ⟨2 * m + 1, by omega⟩)
    have hh : HasDerivAt (fun t : 𝕜 ↦ exp 𝕜 (t • x ⟨2 * m + 2, by omega⟩))
        (x ⟨2 * m + 2, by omega⟩) 0 := by
      simpa only [zero_smul, exp_zero, mul_one] using
        hasDerivAt_exp_smul (𝕜 := 𝕜) (0 : 𝕜) (x ⟨2 * m + 2, by omega⟩)
    have hg := ih (fun j : Fin (2 * m + 1) ↦ x ⟨j.1, by omega⟩)
    have hg0 : oddTripleCurve 𝕜 (fun j : Fin (2 * m + 1) ↦ x ⟨j.1, by omega⟩) 0 = 1 :=
      oddTripleCurve_at_zero 𝕜 _
    have htri := hf.jordanTriple_at_zero 𝕜 hg hh (by simp) hg0 (by simp)
    have hfun : (fun t : 𝕜 ↦ CommJordan.jordanTriple (exp 𝕜 (t • x ⟨2 * m + 1, by omega⟩))
        (oddTripleCurve 𝕜 (fun j : Fin (2 * m + 1) ↦ x ⟨j.1, by omega⟩) t)
        (exp 𝕜 (t • x ⟨2 * m + 2, by omega⟩))) = oddTripleCurve 𝕜 x := by
      ext t
      exact (oddTripleCurve_succ 𝕜 x t).symm
    have hderiv : x ⟨2 * m + 1, by omega⟩ +
        (∑ j : Fin (2 * m + 1), x ⟨j.1, by omega⟩) + x ⟨2 * m + 2, by omega⟩ =
        ∑ j : Fin (2 * (m + 1) + 1), x j := by
      rw [sum_fin_two_mul_add_three x]
      abel
    rw [hfun, hderiv] at htri
    exact htri

/-- Single step `oddTripleCurve 𝕜 x (n : 𝕜)⁻¹` of the odd-length triple Trotter product. -/
@[expose] def oddTripleTrotterStep {m : ℕ} (x : Fin (2 * m + 1) → A) (n : ℕ) : A :=
  oddTripleCurve 𝕜 x (n : 𝕜)⁻¹

/-- Definitional formula for `Papers.arxiv_2306_13168.oddTripleTrotterStep`. -/
theorem oddTripleTrotterStep_def {m : ℕ} (x : Fin (2 * m + 1) → A) (n : ℕ) :
    oddTripleTrotterStep 𝕜 x n = oddTripleCurve 𝕜 x (n : 𝕜)⁻¹ := rfl

/-- Zero-step specialization `oddTripleTrotterStep 𝕜 x 0 = 1`. -/
@[simp, grind =]
theorem oddTripleTrotterStep_at_zero {m : ℕ} (x : Fin (2 * m + 1) → A) :
    oddTripleTrotterStep 𝕜 x 0 = 1 := by
  rw [oddTripleTrotterStep_def, Nat.cast_zero, inv_zero, oddTripleCurve_at_zero]

/-- Base case `m = 0` of `Papers.arxiv_2306_13168.oddTripleTrotterStep`. -/
@[simp, grind =]
theorem oddTripleTrotterStep_zero (x : Fin (2 * 0 + 1) → A) (n : ℕ) :
    oddTripleTrotterStep 𝕜 x n = exp 𝕜 ((n : 𝕜)⁻¹ • x 0) := rfl

/-- Recursive step of `Papers.arxiv_2306_13168.oddTripleTrotterStep` at `m + 1`. -/
theorem oddTripleTrotterStep_succ {m : ℕ} (x : Fin (2 * (m + 1) + 1) → A) (n : ℕ) :
    oddTripleTrotterStep 𝕜 x n =
      CommJordan.jordanTriple (exp 𝕜 ((n : 𝕜)⁻¹ • x ⟨2 * m + 1, by omega⟩))
        (oddTripleTrotterStep 𝕜 (fun j : Fin (2 * m + 1) ↦ x ⟨j.1, by omega⟩) n)
        (exp 𝕜 ((n : 𝕜)⁻¹ • x ⟨2 * m + 2, by omega⟩)) := rfl

/-- Odd-length $n$-step triple Trotter product `unitalMulPow (oddTripleTrotterStep 𝕜 x n) n`. -/
@[expose] def oddTripleTrotterProduct {m : ℕ} (x : Fin (2 * m + 1) → A) (n : ℕ) : A :=
  unitalMulPow (oddTripleTrotterStep 𝕜 x n) n

/-- Definitional formula for `Papers.arxiv_2306_13168.oddTripleTrotterProduct`. -/
theorem oddTripleTrotterProduct_def {m : ℕ} (x : Fin (2 * m + 1) → A) (n : ℕ) :
    oddTripleTrotterProduct 𝕜 x n = unitalMulPow (oddTripleTrotterStep 𝕜 x n) n := rfl

/-- Zero-step specialization `oddTripleTrotterProduct 𝕜 x 0 = 1`. -/
@[simp, grind =]
theorem oddTripleTrotterProduct_zero {m : ℕ} (x : Fin (2 * m + 1) → A) :
    oddTripleTrotterProduct 𝕜 x 0 = 1 := by
  rw [oddTripleTrotterProduct_def, unitalMulPow_zero]

/-- Single-element specialization
`oddTripleTrotterProduct 𝕜 x n = unitalMulPow (exp 𝕜 ((n : 𝕜)⁻¹ • x 0)) n`. -/
@[simp, grind =]
theorem oddTripleTrotterProduct_one (x : Fin (2 * 0 + 1) → A) (n : ℕ) :
    oddTripleTrotterProduct 𝕜 x n = unitalMulPow (exp 𝕜 ((n : 𝕜)⁻¹ • x 0)) n := by
  rw [oddTripleTrotterProduct_def, oddTripleTrotterStep_zero]

/-- Positive-step evaluation `oddTripleTrotterProduct 𝕜 x n = exp 𝕜 (x 0)` for `m = 0`. -/
theorem oddTripleTrotterProduct_one_of_pos (x : Fin (2 * 0 + 1) → A) {n : ℕ} (hn : 0 < n) :
    oddTripleTrotterProduct 𝕜 x n = exp 𝕜 (x 0) := by
  rw [oddTripleTrotterProduct_one, unitalMulPow_exp, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

/-- Recursive step of `Papers.arxiv_2306_13168.oddTripleTrotterProduct` at `m + 1`. -/
theorem oddTripleTrotterProduct_succ {m : ℕ} (x : Fin (2 * (m + 1) + 1) → A) (n : ℕ) :
    oddTripleTrotterProduct 𝕜 x n =
      unitalMulPow
        (CommJordan.jordanTriple (exp 𝕜 ((n : 𝕜)⁻¹ • x ⟨2 * m + 1, by omega⟩))
          (oddTripleTrotterStep 𝕜 (fun j : Fin (2 * m + 1) ↦ x ⟨j.1, by omega⟩) n)
          (exp 𝕜 ((n : 𝕜)⁻¹ • x ⟨2 * m + 2, by omega⟩))) n := rfl

end TrotterDefs

/-! ### 4. Symmetric-to-Odd Index Reduction -/

section SymmToOddPair

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [AddCommGroup A] [Module 𝕜 A]

/-- Expand an `(m + 1)`-tuple `x` into a `(2 * m + 1)`-tuple sending `0 ↦ x 0` and duplicating
each subsequent entry as `(2 : 𝕜)⁻¹ • x ⟨k + 1, _⟩` at positions `2 * k + 1` and `2 * k + 2`. -/
@[expose] def symmToOddPair {m : ℕ} (x : Fin (m + 1) → A) : Fin (2 * m + 1) → A :=
  fun j ↦ if j.1 = 0 then x 0 else (2 : 𝕜)⁻¹ • x ⟨(j.1 + 1) / 2, by omega⟩

/-- Definitional formula for `Papers.arxiv_2306_13168.symmToOddPair`. -/
theorem symmToOddPair_def {m : ℕ} (x : Fin (m + 1) → A) (j : Fin (2 * m + 1)) :
    symmToOddPair 𝕜 x j =
      if j.1 = 0 then x 0 else (2 : 𝕜)⁻¹ • x ⟨(j.1 + 1) / 2, by omega⟩ := rfl

/-- Initial-index evaluation `symmToOddPair 𝕜 x 0 = x 0`. -/
@[simp, grind =]
theorem symmToOddPair_zero {m : ℕ} (x : Fin (m + 1) → A) :
    symmToOddPair 𝕜 x 0 = x 0 := by
  simp [symmToOddPair_def]

/-- Odd-index evaluation `symmToOddPair 𝕜 x ⟨2 * k + 1, hk⟩ = (2 : 𝕜)⁻¹ • x ⟨k + 1, _⟩`. -/
@[simp, grind =]
theorem symmToOddPair_two_mul_add_one {m : ℕ} (x : Fin (m + 1) → A) {k : ℕ}
    (hk : 2 * k + 1 < 2 * m + 1) :
    symmToOddPair 𝕜 x ⟨2 * k + 1, hk⟩ = (2 : 𝕜)⁻¹ • x ⟨k + 1, by omega⟩ := by
  by_cases h0 : (⟨2 * k + 1, hk⟩ : Fin (2 * m + 1)).1 = 0
  · exfalso; dsimp at h0; omega
  · simp only [symmToOddPair_def, h0, ↓reduceIte]
    congr 2; ext; dsimp; omega

/-- Even positive-index evaluation
`symmToOddPair 𝕜 x ⟨2 * k + 2, hk⟩ = (2 : 𝕜)⁻¹ • x ⟨k + 1, _⟩`. -/
@[simp, grind =]
theorem symmToOddPair_two_mul_add_two {m : ℕ} (x : Fin (m + 1) → A) {k : ℕ}
    (hk : 2 * k + 2 < 2 * m + 1) :
    symmToOddPair 𝕜 x ⟨2 * k + 2, hk⟩ = (2 : 𝕜)⁻¹ • x ⟨k + 1, by omega⟩ := by
  by_cases h0 : (⟨2 * k + 2, hk⟩ : Fin (2 * m + 1)).1 = 0
  · exfalso; dsimp at h0; omega
  · simp only [symmToOddPair_def, h0, ↓reduceIte]
    congr 2; ext; dsimp; omega

/-- Restriction of `symmToOddPair 𝕜 x` to the initial `2 * m + 1` indices equals
`symmToOddPair 𝕜` applied to the initial `m + 1` entries of `x`. -/
theorem symmToOddPair_castSucc {m : ℕ} (x : Fin (m + 2) → A) :
    (fun j : Fin (2 * m + 1) ↦ symmToOddPair 𝕜 x ⟨j.1, by omega⟩) =
      symmToOddPair 𝕜 (fun j : Fin (m + 1) ↦ x j.castSucc) := by
  ext j
  by_cases hj : j.1 = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst hj0
    simp [symmToOddPair_def]
  · simp only [symmToOddPair_def, hj, ↓reduceIte, Fin.castSucc_mk]

/-- `symmToOddPair 𝕜` preserves finite sums:
`∑ j : Fin (2 * m + 1), symmToOddPair 𝕜 x j = ∑ j : Fin (m + 1), x j`. -/
@[simp, grind =]
theorem sum_symmToOddPair {m : ℕ} (x : Fin (m + 1) → A) :
    ∑ j : Fin (2 * m + 1), symmToOddPair 𝕜 x j = ∑ j : Fin (m + 1), x j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_fin_two_mul_add_three (symmToOddPair 𝕜 x)]
    have hpref :
        (∑ j : Fin (2 * m + 1), symmToOddPair 𝕜 x ⟨j.1, by omega⟩) =
          ∑ j : Fin (m + 1), x j.castSucc := by
      rw [symmToOddPair_castSucc 𝕜 x]
      exact ih (fun j : Fin (m + 1) ↦ x j.castSucc)
    rw [hpref, symmToOddPair_two_mul_add_one, symmToOddPair_two_mul_add_two]
    have hhalf : (2 : 𝕜)⁻¹ • x ⟨m + 1, by omega⟩ + (2 : 𝕜)⁻¹ • x ⟨m + 1, by omega⟩ =
        x (Fin.last (m + 1)) := by
      rw [← add_smul]
      norm_num
      rfl
    conv_rhs => rw [Fin.sum_univ_castSucc]
    rw [add_assoc, hhalf]

end SymmToOddPair

section Reduction

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

/-- Evaluating `oddTripleCurve` along `symmToOddPair 𝕜 x` recovers `symmTrotterCurve 𝕜 x`. -/
@[simp, grind =]
theorem oddTripleCurve_symmToOddPair {m : ℕ} (x : Fin (m + 1) → A) (t : 𝕜) :
    oddTripleCurve 𝕜 (symmToOddPair 𝕜 x) t = symmTrotterCurve 𝕜 x t := by
  induction m with
  | zero => simp [oddTripleCurve_zero, symmTrotterCurve_one]
  | succ m ih =>
    rw [oddTripleCurve_succ, symmTrotterCurve_succ_succ]
    rw [symmToOddPair_two_mul_add_one, symmToOddPair_two_mul_add_two]
    rw [symmToOddPair_castSucc 𝕜 x, ih (fun j : Fin (m + 1) ↦ x j.castSucc)]
    simp only [smul_smul, mul_comm t (2 : 𝕜)⁻¹]
    rfl

/-- Evaluating `oddTripleTrotterStep` along `symmToOddPair 𝕜 x` recovers
`symmTrotterStep 𝕜 x`. -/
@[simp, grind =]
theorem oddTripleTrotterStep_symmToOddPair {m : ℕ} (x : Fin (m + 1) → A) (n : ℕ) :
    oddTripleTrotterStep 𝕜 (symmToOddPair 𝕜 x) n = symmTrotterStep 𝕜 x n :=
  oddTripleCurve_symmToOddPair 𝕜 x (n : 𝕜)⁻¹

/-- Evaluating `oddTripleTrotterProduct` along `symmToOddPair 𝕜 x` recovers
`symmTrotterProduct 𝕜 x`. -/
@[simp, grind =]
theorem oddTripleTrotterProduct_symmToOddPair {m : ℕ} (x : Fin (m + 1) → A) (n : ℕ) :
    oddTripleTrotterProduct 𝕜 (symmToOddPair 𝕜 x) n = symmTrotterProduct 𝕜 x n := by
  rw [oddTripleTrotterProduct_def, symmTrotterProduct_def,
    oddTripleTrotterStep_symmToOddPair]

end Reduction

end Papers.arxiv_2306_13168
