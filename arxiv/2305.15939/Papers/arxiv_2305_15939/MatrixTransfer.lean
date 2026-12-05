/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ambre Chabert, "Weakly turbulent solution
   to Schr\"odinger equation on the two-dimensional torus with real potential decaying at
   infinity", arXiv:2305.15939 (v2), https://arxiv.org/abs/2305.15939 (DOI:
   https://doi.org/10.2140/apde.2025.18.2061). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Three-Mode Resonant Matrix Exponential and Energy-Transfer Moves

This module formalizes the finite-dimensional linear ODE propagator underlying the three-mode
resonant cascade of the resonant frequency system $(\mathcal{RFS})$ on $\mathbb{T}^2$ from
Section 3.1 of `main.tex`.

When only a single potential mode $r_k(t) = \phi(t)$ is active on an interval $[a, b]$, the
coupled triplet $(p_{k+1}, p_k, s_k)^T$ evolves according to the non-autonomous linear ODE
$\partial_t y(t) = \phi(t) A y(t)$ with skew-symmetric generator `transferMat`. Its exact
propagator is the explicit matrix exponential `transferExpMat (∫ s in a..t, φ s)`, which agrees
with `NormedSpace.exp`, preserves Euclidean energy (`sum_sq_transferExpMat_mulVec`), admits
an explicit complex-exponential expansion (`transferExpMat_mulVec_eq_exp_sum`), and executes the
three exact finite-time energy-transfer moves (`transferExpMat_move1`, `transferExpMat_move2`,
`transferExpMat_move3`).

## Main declarations

* `Papers.arxiv_2305_15939.transferMat`: the $3 \times 3$ skew-symmetric resonant generator $A$.
* `Papers.arxiv_2305_15939.transferMat_sq`, `Papers.arxiv_2305_15939.transferMat_pow_three`:
  algebraic identities $A^2$ and $A^3 = -2A$.
* `Papers.arxiv_2305_15939.transferExpMat`: explicit trigonometric formula for $\exp(T A)$.
* `Papers.arxiv_2305_15939.sum_sq_transferExpMat_mulVec`,
  `Papers.arxiv_2305_15939.abs_transferExpMat_mulVec_le_one`: $\ell^2$ energy conservation and
  unit-ball $\ell^\infty$ bound.
* `Papers.arxiv_2305_15939.hasDerivAt_transferExpMat`,
  `Papers.arxiv_2305_15939.exp_smul_transferMat`: derivative identity and identification
  `NormedSpace.exp (T • transferMat) = transferExpMat T`.
* `Papers.arxiv_2305_15939.hasDerivWithinAt_transferExpMat_integral`,
  `Papers.arxiv_2305_15939.hasDerivAt_transferExpMat_integral`,
  `Papers.arxiv_2305_15939.eq_transferExpMat_mulVec_of_hasDerivWithinAt`: existence and
  uniqueness for $\partial_t y = \phi(t) A y$ on $[a, b]$.
* `Papers.arxiv_2305_15939.transferExpMat_mulVec_eq_exp_sum`: complex-exponential decomposition
  in terms of $\exp(\pm i \sqrt{2} T)$.
* `Papers.arxiv_2305_15939.move1Init`, `Papers.arxiv_2305_15939.move1Target`,
  `Papers.arxiv_2305_15939.move2Init`, `Papers.arxiv_2305_15939.move2Target`,
  `Papers.arxiv_2305_15939.move3Init`, `Papers.arxiv_2305_15939.move3Target`, and
  `Papers.arxiv_2305_15939.transferExpMat_move1`, `transferExpMat_move2`,
  `transferExpMat_move3`, `transferExpMat_move2_scaled`, `transferExpMat_move3_scaled`:
  the three energy-transfer moves and their $\frac{1}{\sqrt{2}}$-scaled variants.
* `Papers.arxiv_2305_15939.transferExpMat_move1_erratum_mismatch`: witness for Erratum 2.

## Source correspondence

Anchored to `main.tex`:
* Sec. 2.1, ll. 190–196: $\ell^2$ norm conservation for $(\mathcal{RFS})$.
* Sec. 2.2, l. 247: reduced resonant chain equations.
* Sec. 3.1, ll. 312–430: three-mode linear system, generator matrix $A$, explicit matrix
  exponential $\exp(TA)$, and Moves 1–3.
* Sec. 3.3.2, ll. 676–697, and Remark `\label{behavioura}`, l. 760: scaled transfer steps and
  complex-exponential representation.

## Formalization Notes

* **Erratum 2** (`main.tex`, l. 678): the paper prints $\frac{7\pi}{8\sqrt{2}\alpha}$ instead of
  $\frac{7\pi}{4\sqrt{2}\alpha}$, producing total integral $\frac{7\pi}{8\sqrt{2}}$ and angle
  $\frac{7\pi}{8}$ instead of Move 1's $\frac{7\pi}{4}$ (`main.tex`, l. 382). This mismatch is
  witnessed by `transferExpMat_move1_erratum_mismatch`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15939

open MeasureTheory Set
open scoped Matrix Topology

/-! ### 1. Resonant Transfer Generator Matrix -/

/-- The $3 \times 3$ skew-symmetric generator matrix $A$ governing the three-mode resonant system
`∂_t (p_{k+1}, p_k, s_k) = φ(t) * A * (p_{k+1}, p_k, s_k)`. -/
def transferMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ![(![0, 1, 0] : Fin 3 → ℝ), ![-1, 0, -1], ![0, 1, 0]] i j

/-- Definitional expansion of `transferMat`. -/
theorem transferMat_def :
    transferMat = Matrix.of fun i j ↦
      ![(![0, 1, 0] : Fin 3 → ℝ), ![-1, 0, -1], ![0, 1, 0]] i j := by
  rfl

/-- Entrywise evaluation of `transferMat`. -/
@[simp]
theorem transferMat_apply (i j : Fin 3) :
    transferMat i j = ![(![0, 1, 0] : Fin 3 → ℝ), ![-1, 0, -1], ![0, 1, 0]] i j := by
  rfl

/-- Zeroth coordinate of `transferMat.mulVec v`, matching `∂_t p_{k+1} = φ(t) p_k`. -/
@[simp]
theorem transferMat_mulVec_0 (v : Fin 3 → ℝ) : transferMat.mulVec v 0 = v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- First coordinate of `transferMat.mulVec v`, matching `∂_t p_k = -φ(t) p_{k+1} - φ(t) s_k`. -/
@[simp]
theorem transferMat_mulVec_1 (v : Fin 3 → ℝ) : transferMat.mulVec v 1 = -v 0 - v 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Second coordinate of `transferMat.mulVec v`, matching `∂_t s_k = φ(t) p_k`. -/
@[simp]
theorem transferMat_mulVec_2 (v : Fin 3 → ℝ) : transferMat.mulVec v 2 = v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The generator `transferMat` is skew-symmetric: `transferMatᵀ = -transferMat`. -/
@[simp]
theorem transferMat_transpose : transferMatᵀ = -transferMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit formula for `transferMat ^ 2`. -/
theorem transferMat_sq :
    transferMat ^ 2 =
      Matrix.of fun i j ↦ ![(![-1, 0, -1] : Fin 3 → ℝ), ![0, -2, 0], ![-1, 0, -1]] i j := by
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp; norm_num

/-- Minimal polynomial identity `transferMat ^ 3 = (-2 : ℝ) • transferMat`. -/
theorem transferMat_pow_three : transferMat ^ 3 = (-2 : ℝ) • transferMat := by
  ext i j
  rw [pow_succ, transferMat_sq, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-! ### 2. Explicit Matrix Exponential `transferExpMat` -/

/-- Explicit trigonometric formula for the matrix exponential `exp (T • transferMat)`. -/
def transferExpMat (T : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    ![(![(Real.cos (T * Real.sqrt 2) + 1) / 2,
         Real.sin (T * Real.sqrt 2) / Real.sqrt 2,
         (Real.cos (T * Real.sqrt 2) - 1) / 2] : Fin 3 → ℝ),
      ![-Real.sin (T * Real.sqrt 2) / Real.sqrt 2,
         Real.cos (T * Real.sqrt 2),
         -Real.sin (T * Real.sqrt 2) / Real.sqrt 2],
      ![(Real.cos (T * Real.sqrt 2) - 1) / 2,
         Real.sin (T * Real.sqrt 2) / Real.sqrt 2,
         (Real.cos (T * Real.sqrt 2) + 1) / 2]] i j

/-- Definitional expansion of `transferExpMat`. -/
theorem transferExpMat_def (T : ℝ) :
    transferExpMat T = Matrix.of fun i j ↦
      ![(![(Real.cos (T * Real.sqrt 2) + 1) / 2,
           Real.sin (T * Real.sqrt 2) / Real.sqrt 2,
           (Real.cos (T * Real.sqrt 2) - 1) / 2] : Fin 3 → ℝ),
        ![-Real.sin (T * Real.sqrt 2) / Real.sqrt 2,
           Real.cos (T * Real.sqrt 2),
           -Real.sin (T * Real.sqrt 2) / Real.sqrt 2],
        ![(Real.cos (T * Real.sqrt 2) - 1) / 2,
           Real.sin (T * Real.sqrt 2) / Real.sqrt 2,
           (Real.cos (T * Real.sqrt 2) + 1) / 2]] i j := by
  rfl

/-- Entrywise evaluation of `transferExpMat`. -/
@[simp]
theorem transferExpMat_apply (T : ℝ) (i j : Fin 3) :
    transferExpMat T i j =
      ![(![(Real.cos (T * Real.sqrt 2) + 1) / 2,
           Real.sin (T * Real.sqrt 2) / Real.sqrt 2,
           (Real.cos (T * Real.sqrt 2) - 1) / 2] : Fin 3 → ℝ),
        ![-Real.sin (T * Real.sqrt 2) / Real.sqrt 2,
           Real.cos (T * Real.sqrt 2),
           -Real.sin (T * Real.sqrt 2) / Real.sqrt 2],
        ![(Real.cos (T * Real.sqrt 2) - 1) / 2,
           Real.sin (T * Real.sqrt 2) / Real.sqrt 2,
           (Real.cos (T * Real.sqrt 2) + 1) / 2]] i j := by
  rfl

/-- Rodrigues-type expansion of `transferExpMat T` as a quadratic polynomial in `transferMat`. -/
theorem transferExpMat_eq_add_smul (T : ℝ) :
    transferExpMat T =
      1 + (Real.sin (T * Real.sqrt 2) / Real.sqrt 2) • transferMat +
        ((1 - Real.cos (T * Real.sqrt 2)) / 2) • transferMat ^ 2 := by
  ext i j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.smul_apply,
    transferMat_sq]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- At `T = 0`, `transferExpMat 0` is the identity matrix. -/
@[simp]
theorem transferExpMat_zero : transferExpMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- One-parameter group property `transferExpMat (s + t) = transferExpMat s * transferExpMat t`. -/
theorem transferExpMat_add (s t : ℝ) :
    transferExpMat (s + t) = transferExpMat s * transferExpMat t := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by norm_num
  fin_cases i <;> fin_cases j <;>
    simp [add_mul, Real.cos_add, Real.sin_add] <;>
    field_simp <;>
    (try simp only [hsq]) <;>
    ring

/-- Right inverse identity `transferExpMat t * transferExpMat (-t) = 1`. -/
@[simp]
theorem transferExpMat_mul_neg (t : ℝ) : transferExpMat t * transferExpMat (-t) = 1 := by
  rw [← transferExpMat_add, add_neg_cancel, transferExpMat_zero]

/-- Left inverse identity `transferExpMat (-t) * transferExpMat t = 1`. -/
@[simp]
theorem transferExpMat_neg_mul (t : ℝ) : transferExpMat (-t) * transferExpMat t = 1 := by
  rw [← transferExpMat_add, neg_add_cancel, transferExpMat_zero]

/-- The generator `transferMat` commutes with `transferExpMat t`. -/
theorem transferMat_mul_transferExpMat (t : ℝ) :
    transferMat * transferExpMat t = transferExpMat t * transferMat := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Orthogonality transpose identity `(transferExpMat t)ᵀ = transferExpMat (-t)`. -/
@[simp]
theorem transferExpMat_transpose (t : ℝ) : (transferExpMat t)ᵀ = transferExpMat (-t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [neg_mul]

/-- Every `transferExpMat t` satisfies `(transferExpMat t)ᵀ * transferExpMat t = 1`. -/
theorem transferExpMat_transpose_mul_self (t : ℝ) :
    (transferExpMat t)ᵀ * transferExpMat t = 1 := by
  simp

/-- Every `transferExpMat t` satisfies `transferExpMat t * (transferExpMat t)ᵀ = 1`. -/
theorem transferExpMat_mul_self_transpose (t : ℝ) :
    transferExpMat t * (transferExpMat t)ᵀ = 1 := by
  simp

/-- Zeroth coordinate of `(transferExpMat T).mulVec v`. -/
theorem transferExpMat_mulVec_0 (T : ℝ) (v : Fin 3 → ℝ) :
    (transferExpMat T).mulVec v 0 =
      (Real.cos (T * Real.sqrt 2) + 1) / 2 * v 0 +
        Real.sin (T * Real.sqrt 2) / Real.sqrt 2 * v 1 +
        (Real.cos (T * Real.sqrt 2) - 1) / 2 * v 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]

/-- First coordinate of `(transferExpMat T).mulVec v`. -/
theorem transferExpMat_mulVec_1 (T : ℝ) (v : Fin 3 → ℝ) :
    (transferExpMat T).mulVec v 1 =
      -(Real.sin (T * Real.sqrt 2) / Real.sqrt 2) * v 0 +
        Real.cos (T * Real.sqrt 2) * v 1 -
        Real.sin (T * Real.sqrt 2) / Real.sqrt 2 * v 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Second coordinate of `(transferExpMat T).mulVec v`. -/
theorem transferExpMat_mulVec_2 (T : ℝ) (v : Fin 3 → ℝ) :
    (transferExpMat T).mulVec v 2 =
      (Real.cos (T * Real.sqrt 2) - 1) / 2 * v 0 +
        Real.sin (T * Real.sqrt 2) / Real.sqrt 2 * v 1 +
        (Real.cos (T * Real.sqrt 2) + 1) / 2 * v 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]

/-- Euclidean $\ell^2$ norm conservation along the propagator `transferExpMat T`. -/
theorem sum_sq_transferExpMat_mulVec (T : ℝ) (v : Fin 3 → ℝ) :
    ∑ i : Fin 3, (transferExpMat T).mulVec v i ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
  have hdot (u : Fin 3 → ℝ) : ∑ i : Fin 3, u i ^ 2 = dotProduct u u := by
    simp [dotProduct, sq]
  rw [hdot, hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, transferExpMat_transpose_mul_self, Matrix.one_mulVec]

/-- Unit-ball $\ell^\infty$ amplitude bound: if `∑ i, v i ^ 2 ≤ 1`, then every component of
`(transferExpMat T).mulVec v` has absolute value at most `1`. -/
theorem abs_transferExpMat_mulVec_le_one (T : ℝ) {v : Fin 3 → ℝ}
    (hv : ∑ i : Fin 3, v i ^ 2 ≤ 1) (i : Fin 3) :
    |(transferExpMat T).mulVec v i| ≤ 1 := by
  have hsingle : (transferExpMat T).mulVec v i ^ 2 ≤ 1 := by
    calc (transferExpMat T).mulVec v i ^ 2
      _ ≤ ∑ j : Fin 3, (transferExpMat T).mulVec v j ^ 2 :=
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      _ = ∑ j : Fin 3, v j ^ 2 := sum_sq_transferExpMat_mulVec T v
      _ ≤ 1 := hv
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Sharpness witness for `abs_transferExpMat_mulVec_le_one`: when `∑ i, v i ^ 2 > 1`, components
of `(transferExpMat T).mulVec v` can exceed `1`. -/
theorem exists_abs_transferExpMat_mulVec_gt_one :
    ∃ (T : ℝ) (v : Fin 3 → ℝ) (i : Fin 3),
      1 < ∑ j : Fin 3, v j ^ 2 ∧ 1 < |(transferExpMat T).mulVec v i| := by
  refine ⟨0, ![2, 0, 0], 0, ?_, ?_⟩
  · simp [Fin.sum_univ_three]
  · simp

/-! ### 3. Derivative and Identification with `NormedSpace.exp` -/

private lemma hasDerivAt_transferExpMat_entry_even (s t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (Real.cos (u * Real.sqrt 2) + s) / 2)
      (-Real.sin (t * Real.sqrt 2) / Real.sqrt 2) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.cos (u * Real.sqrt 2))
      (-Real.sin (t * Real.sqrt 2) * Real.sqrt 2) t := by
    simpa using! ((hasDerivAt_id t).mul_const (Real.sqrt 2)).cos
  have h2 := (h1.add_const s).div_const 2
  convert h2 using 1
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by norm_num
  field_simp
  linear_combination Real.sin (t * Real.sqrt 2) * hsq

private lemma hasDerivAt_transferExpMat_entry_sin (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sin (u * Real.sqrt 2) / Real.sqrt 2)
      (Real.cos (t * Real.sqrt 2)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.sin (u * Real.sqrt 2))
      (Real.cos (t * Real.sqrt 2) * Real.sqrt 2) t := by
    simpa using! ((hasDerivAt_id t).mul_const (Real.sqrt 2)).sin
  have h2 := h1.div_const (Real.sqrt 2)
  convert h2 using 1
  have hne : Real.sqrt 2 ≠ 0 := by norm_num
  field_simp

private lemma hasDerivAt_transferExpMat_entry_neg_sin (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -Real.sin (u * Real.sqrt 2) / Real.sqrt 2)
      (-Real.cos (t * Real.sqrt 2)) t := by
  simpa [neg_div] using! (hasDerivAt_transferExpMat_entry_sin t).fun_neg

private lemma hasDerivAt_transferExpMat_entry_cos (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.cos (u * Real.sqrt 2))
      (-Real.sin (t * Real.sqrt 2) * Real.sqrt 2) t := by
  simpa using! ((hasDerivAt_id t).mul_const (Real.sqrt 2)).cos

private lemma hasDerivAt_transferExpMat_entry_one_sub_cos (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 - Real.cos (u * Real.sqrt 2)) / 2)
      (Real.sin (t * Real.sqrt 2) / Real.sqrt 2) t := by
  have h1 := ((hasDerivAt_transferExpMat_entry_cos t).const_sub 1).div_const 2
  convert h1 using 1
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by norm_num
  field_simp
  linear_combination -Real.sin (t * Real.sqrt 2) * hsq

section MatrixNorm

open scoped Matrix.Norms.Operator

/-- The explicit matrix exponential satisfies
`d/dt (transferExpMat t) = transferMat * transferExpMat t`. -/
theorem hasDerivAt_transferExpMat (t : ℝ) :
    HasDerivAt transferExpMat (transferMat * transferExpMat t) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (Real.sin (u * Real.sqrt 2) / Real.sqrt 2) • transferMat)
      (Real.cos (t * Real.sqrt 2) • transferMat) t :=
    (hasDerivAt_transferExpMat_entry_sin t).smul_const transferMat
  have h2 : HasDerivAt (fun u : ℝ ↦ ((1 - Real.cos (u * Real.sqrt 2)) / 2) • transferMat ^ 2)
      ((Real.sin (t * Real.sqrt 2) / Real.sqrt 2) • transferMat ^ 2) t :=
    (hasDerivAt_transferExpMat_entry_one_sub_cos t).smul_const (transferMat ^ 2)
  have hfun : (fun u : ℝ ↦
      1 + (Real.sin (u * Real.sqrt 2) / Real.sqrt 2) • transferMat +
        ((1 - Real.cos (u * Real.sqrt 2)) / 2) • transferMat ^ 2) = transferExpMat :=
    funext fun u ↦ (transferExpMat_eq_add_smul u).symm
  have hsum : HasDerivAt transferExpMat
      (Real.cos (t * Real.sqrt 2) • transferMat +
        (Real.sin (t * Real.sqrt 2) / Real.sqrt 2) • transferMat ^ 2) t := by
    simpa only [hfun] using! (h1.const_add 1).fun_add h2
  convert hsum using 1
  calc transferMat * transferExpMat t
    _ = transferMat * (1 + (Real.sin (t * Real.sqrt 2) / Real.sqrt 2) • transferMat +
          ((1 - Real.cos (t * Real.sqrt 2)) / 2) • transferMat ^ 2) := by
      rw [transferExpMat_eq_add_smul]
    _ = transferMat + (Real.sin (t * Real.sqrt 2) / Real.sqrt 2) • transferMat ^ 2 +
          ((1 - Real.cos (t * Real.sqrt 2)) / 2) • transferMat ^ 3 := by
      simp only [mul_add, mul_one, mul_smul_comm, ← sq, ← pow_succ']
    _ = Real.cos (t * Real.sqrt 2) • transferMat +
          (Real.sin (t * Real.sqrt 2) / Real.sqrt 2) • transferMat ^ 2 := by
      rw [transferMat_pow_three, smul_smul]
      nth_rw 1 [← one_smul ℝ transferMat]
      rw [add_right_comm, ← add_smul]
      congr 2
      ring

private lemma exp_smul_transferMat_aux (T : ℝ) :
    NormedSpace.exp (T • transferMat) = transferExpMat T := by
  let _ : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℝ) := TauCeti.normedAlgebraRatOfReal
  let g : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦
    NormedSpace.exp (t • transferMat) * transferExpMat (-t)
  have hg : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • transferMat))
        (NormedSpace.exp (t • transferMat) * transferMat) t :=
      hasDerivAt_exp_smul_const (𝕂 := ℝ) transferMat t
    have h2 : HasDerivAt (fun u : ℝ ↦ transferExpMat (-u))
        (-(transferMat * transferExpMat (-t))) t := by
      have hcomp := (hasDerivAt_transferExpMat (-t)).scomp t (hasDerivAt_neg t)
      rw [neg_smul, one_smul] at hcomp
      exact hcomp
    convert h1.mul h2 using 1
    · exact (Matrix.linftyOpTopologicalSpace_eq (Fin 3) (Fin 3) ℝ).symm
    · noncomm_ring
  have hconst : g T = g 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt) (fun t ↦ (hg t).deriv) T 0
  have h0 : g 0 = 1 := by
    simp [g]
  rw [h0] at hconst
  calc NormedSpace.exp (T • transferMat)
    _ = NormedSpace.exp (T • transferMat) * (transferExpMat (-T) * transferExpMat T) := by
      rw [transferExpMat_neg_mul, mul_one]
    _ = g T * transferExpMat T := by rw [← mul_assoc]
    _ = transferExpMat T := by rw [hconst, one_mul]

end MatrixNorm

/-- Identification of Mathlib's `NormedSpace.exp (T • transferMat)` with the explicit matrix
`transferExpMat T`. -/
theorem exp_smul_transferMat (T : ℝ) :
    NormedSpace.exp (T • transferMat) = transferExpMat T :=
  exp_smul_transferMat_aux T

/-- Nontriviality witness: `transferExpMat (Real.pi / Real.sqrt 2) ≠ 1`. -/
theorem transferExpMat_ne_one_witness :
    transferExpMat (Real.pi / Real.sqrt 2) ≠ 1 := by
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) h
  have hpi : Real.pi / Real.sqrt 2 * Real.sqrt 2 = Real.pi := by
    have hne : Real.sqrt 2 ≠ 0 := by norm_num
    field_simp
  simp [hpi] at h11
  norm_num at h11

/-! ### 4. Non-Autonomous Linear ODE Existence and Uniqueness -/

private lemma transferExpMat_entry_hasDerivAt (t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun u ↦ transferExpMat u i j) ((transferMat * transferExpMat t) i j) t := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by norm_num
  fin_cases i <;> fin_cases j
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_transferExpMat_entry_even 1 t
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_transferExpMat_entry_sin t
  · convert hasDerivAt_transferExpMat_entry_even (-1) t using 1
    · ext u; simp [sub_eq_add_neg]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · convert hasDerivAt_transferExpMat_entry_neg_sin t using 1
    · ext u; simp [neg_div]
    · rw [Matrix.mul_apply, Fin.sum_univ_three]; simp; ring
  · convert hasDerivAt_transferExpMat_entry_cos t using 1
    · ext u; simp
    · have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [Matrix.mul_apply, Fin.sum_univ_three]; simp
      field_simp
      simp only [hsq2]
      ring
  · convert hasDerivAt_transferExpMat_entry_neg_sin t using 1
    · ext u; simp [neg_div]
    · rw [Matrix.mul_apply, Fin.sum_univ_three]; simp; ring
  · convert hasDerivAt_transferExpMat_entry_even (-1) t using 1
    · ext u; simp [sub_eq_add_neg]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_transferExpMat_entry_sin t
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_transferExpMat_entry_even 1 t

private lemma intervalIntegral_hasDerivWithinAt_Icc {φ : ℝ → ℝ} {a b t : ℝ}
    (hφ : ContinuousOn φ (Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ s in a..u, φ s) (φ t) (Set.Icc a b) t := by
  have hint : IntervalIntegrable φ volume a t :=
    (hφ.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hmeas : StronglyMeasurableAtFilter φ (𝓝[Set.Icc a b] t) :=
    hφ.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have hfact : Fact (t ∈ Set.Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas (hφ t ht)

private lemma hasDerivWithinAt_transferExpMat_comp_mulVec {g : ℝ → ℝ} {g' : ℝ}
    {s : Set ℝ} {t : ℝ} (hg : HasDerivWithinAt g g' s t) (y₀ : Fin 3 → ℝ) :
    HasDerivWithinAt (fun u ↦ (transferExpMat (g u)).mulVec y₀)
      (g' • (transferMat * transferExpMat (g t)).mulVec y₀) s t := by
  rw [hasDerivWithinAt_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine HasDerivWithinAt.fun_sum fun j _ ↦ ?_
  have hentry : HasDerivWithinAt (fun u ↦ transferExpMat (g u) i j)
      (g' * (transferMat * transferExpMat (g t)) i j) s t := by
    have hcomp := (transferExpMat_entry_hasDerivAt (g t) i j).comp_hasDerivWithinAt t hg
    simpa [mul_comm] using! hcomp
  simpa [mul_assoc] using! hentry.mul_const (y₀ j)

/-- Existence of a solution to the non-autonomous linear ODE
`∂_t y(t) = φ(t) * transferMat.mulVec (y(t))` on `[a, b]` via the explicit propagator
`y(t) = (transferExpMat (∫ s in a..t, φ s)).mulVec y₀`. -/
theorem hasDerivWithinAt_transferExpMat_integral {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : ContinuousOn φ (Set.Icc a b)) (y₀ : Fin 3 → ℝ) :
    ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun u ↦ (transferExpMat (∫ s in a..u, φ s)).mulVec y₀)
        (φ t • transferMat.mulVec ((transferExpMat (∫ s in a..t, φ s)).mulVec y₀))
        (Set.Icc a b) t := by
  intro t ht
  have hg := intervalIntegral_hasDerivWithinAt_Icc hφ ht
  simpa [Matrix.mulVec_mulVec] using hasDerivWithinAt_transferExpMat_comp_mulVec hg y₀

/-- Zeroth component derivative of the non-autonomous propagator along `[a, b]`:
`∂_t y₀(t) = φ(t) * y₁(t)`. -/
theorem hasDerivWithinAt_transferExpMat_integral_0 {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : ContinuousOn φ (Set.Icc a b)) (y₀ : Fin 3 → ℝ) :
    ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun u ↦ (transferExpMat (∫ s in a..u, φ s)).mulVec y₀ 0)
        (φ t * (transferExpMat (∫ s in a..t, φ s)).mulVec y₀ 1) (Set.Icc a b) t := by
  intro t ht
  have hvec := hasDerivWithinAt_pi.mp (hasDerivWithinAt_transferExpMat_integral hφ y₀ t ht) 0
  simpa only [Pi.smul_apply, smul_eq_mul, transferMat_mulVec_0] using! hvec

/-- First component derivative of the non-autonomous propagator along `[a, b]`:
`∂_t y₁(t) = -φ(t) * y₀(t) - φ(t) * y₂(t)`. -/
theorem hasDerivWithinAt_transferExpMat_integral_1 {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : ContinuousOn φ (Set.Icc a b)) (y₀ : Fin 3 → ℝ) :
    ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun u ↦ (transferExpMat (∫ s in a..u, φ s)).mulVec y₀ 1)
        (-φ t * (transferExpMat (∫ s in a..t, φ s)).mulVec y₀ 0 -
          φ t * (transferExpMat (∫ s in a..t, φ s)).mulVec y₀ 2) (Set.Icc a b) t := by
  intro t ht
  have hvec := hasDerivWithinAt_pi.mp (hasDerivWithinAt_transferExpMat_integral hφ y₀ t ht) 1
  convert hvec using 1
  simp only [Pi.smul_apply, smul_eq_mul, transferMat_mulVec_1]
  ring

/-- Second component derivative of the non-autonomous propagator along `[a, b]`:
`∂_t y₂(t) = φ(t) * y₁(t)`. -/
theorem hasDerivWithinAt_transferExpMat_integral_2 {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : ContinuousOn φ (Set.Icc a b)) (y₀ : Fin 3 → ℝ) :
    ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun u ↦ (transferExpMat (∫ s in a..u, φ s)).mulVec y₀ 2)
        (φ t * (transferExpMat (∫ s in a..t, φ s)).mulVec y₀ 1) (Set.Icc a b) t := by
  intro t ht
  have hvec := hasDerivWithinAt_pi.mp (hasDerivWithinAt_transferExpMat_integral hφ y₀ t ht) 2
  simpa only [Pi.smul_apply, smul_eq_mul, transferMat_mulVec_2] using! hvec

/-- Global derivative identity for the non-autonomous propagator when `φ` is continuous on `ℝ`. -/
theorem hasDerivAt_transferExpMat_integral {φ : ℝ → ℝ} (hφ : Continuous φ)
    (a : ℝ) (y₀ : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ (transferExpMat (∫ s in a..u, φ s)).mulVec y₀)
      (φ t • transferMat.mulVec ((transferExpMat (∫ s in a..t, φ s)).mulVec y₀)) t := by
  have hg : HasDerivAt (fun u ↦ ∫ s in a..u, φ s) (φ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable a t)
      (hφ.stronglyMeasurableAtFilter volume (𝓝 t)) hφ.continuousAt
  rw [← hasDerivWithinAt_univ]
  simpa only [← Matrix.mulVec_mulVec] using!
    hasDerivWithinAt_transferExpMat_comp_mulVec hg.hasDerivWithinAt y₀

/-- Assemble a vector `HasDerivWithinAt` for the generator `transferMat` from the three scalar
component derivatives `∂_t y₀ = φ y₁`, `∂_t y₁ = -φ y₀ - φ y₂`, `∂_t y₂ = φ y₁`. -/
theorem hasDerivWithinAt_transferMat_of_components {y : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ}
    {s : Set ℝ} {t : ℝ}
    (h0 : HasDerivWithinAt (fun u ↦ y u 0) (φ t * y t 1) s t)
    (h1 : HasDerivWithinAt (fun u ↦ y u 1) (-φ t * y t 0 - φ t * y t 2) s t)
    (h2 : HasDerivWithinAt (fun u ↦ y u 2) (φ t * y t 1) s t) :
    HasDerivWithinAt y (φ t • transferMat.mulVec (y t)) s t := by
  rw [hasDerivWithinAt_pi]
  intro i
  fin_cases i
  · change HasDerivWithinAt (fun u ↦ y u 0) _ s t
    convert h0 using 1
    simp [transferMat_mulVec_0]
  · change HasDerivWithinAt (fun u ↦ y u 1) _ s t
    convert h1 using 1
    simp [transferMat_mulVec_1]
    ring
  · change HasDerivWithinAt (fun u ↦ y u 2) _ s t
    convert h2 using 1
    simp [transferMat_mulVec_2]

/-- Uniqueness for the non-autonomous linear ODE on `[a, b]`: every continuous solution `y`
satisfying `HasDerivWithinAt y (φ t • transferMat.mulVec (y t)) (Set.Icc a b) t` on `[a, b]`
equals `(transferExpMat (∫ s in a..t, φ s)).mulVec (y a)`. -/
theorem eq_transferExpMat_mulVec_of_hasDerivWithinAt {φ : ℝ → ℝ} {y : ℝ → Fin 3 → ℝ} {a b : ℝ}
    (hφ : ContinuousOn φ (Set.Icc a b)) (hy : ContinuousOn y (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt y (φ t • transferMat.mulVec (y t)) (Set.Icc a b) t) :
    ∀ t ∈ Set.Icc a b,
      y t = (transferExpMat (∫ s in a..t, φ s)).mulVec (y a) := by
  let g : ℝ → ℝ := fun u ↦ ∫ s in a..u, φ s
  let z : ℝ → Fin 3 → ℝ := fun u ↦ (transferExpMat (-g u)).mulVec (y u)
  have hg_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt g (φ t) (Set.Icc a b) t :=
    fun t ht ↦ intervalIntegral_hasDerivWithinAt_Icc hφ ht
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun t ht ↦ (hg_deriv t ht).continuousWithinAt
  have hcos_cont : ContinuousOn (fun u ↦ Real.cos (-g u * Real.sqrt 2)) (Set.Icc a b) :=
    Real.continuous_cos.comp_continuousOn (hg_cont.neg.mul continuousOn_const)
  have hsin_cont : ContinuousOn (fun u ↦ Real.sin (-g u * Real.sqrt 2)) (Set.Icc a b) :=
    Real.continuous_sin.comp_continuousOn (hg_cont.neg.mul continuousOn_const)
  have hE_cont : ∀ i j : Fin 3, ContinuousOn (fun u ↦ transferExpMat (-g u) i j) (Set.Icc a b) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [transferExpMat_apply] <;> dsimp
    · exact (hcos_cont.add continuousOn_const).div_const _
    · exact hsin_cont.div_const _
    · exact (hcos_cont.sub continuousOn_const).div_const _
    · exact hsin_cont.neg.div_const _
    · exact hcos_cont
    · exact hsin_cont.neg.div_const _
    · exact (hcos_cont.sub continuousOn_const).div_const _
    · exact hsin_cont.div_const _
    · exact (hcos_cont.add continuousOn_const).div_const _
  have hz_cont : ContinuousOn z (Set.Icc a b) := by
    rw [continuousOn_pi]
    intro i
    simp only [z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hyc : ∀ j : Fin 3, ContinuousOn (fun u ↦ y u j) (Set.Icc a b) :=
      continuousOn_pi.mp hy
    exact (((hE_cont i 0).mul (hyc 0)).add ((hE_cont i 1).mul (hyc 1))).add
      ((hE_cont i 2).mul (hyc 2))
  have hz_deriv : ∀ t ∈ Set.Ico a b, HasDerivWithinAt z 0 (Set.Ici t) t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc a b := Set.mem_Icc_of_Ico ht
    have hz_icc : HasDerivWithinAt z 0 (Set.Icc a b) t := by
      rw [hasDerivWithinAt_pi]
      intro i
      simp only [z, Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hterm : ∀ j : Fin 3, HasDerivWithinAt (fun u ↦ transferExpMat (-g u) i j * y u j)
          ((-φ t * (transferExpMat (-g t) * transferMat) i j) * y t j +
            transferExpMat (-g t) i j * (φ t * transferMat.mulVec (y t) j)) (Set.Icc a b) t := by
        intro j
        have h1 : HasDerivWithinAt (fun u ↦ transferExpMat (-g u) i j)
            (-φ t * (transferExpMat (-g t) * transferMat) i j) (Set.Icc a b) t := by
          have hcomp := (transferExpMat_entry_hasDerivAt (-g t) i j).comp_hasDerivWithinAt t
            (hg_deriv t ht_icc).fun_neg
          convert hcomp using 1
          · rfl
          · rw [← transferMat_mul_transferExpMat (-g t)]
            ring
        have h2 : HasDerivWithinAt (fun u ↦ y u j) (φ t * transferMat.mulVec (y t) j)
            (Set.Icc a b) t := by
          simpa only [Pi.smul_apply, smul_eq_mul] using! hasDerivWithinAt_pi.mp (hderiv t ht_icc) j
        exact h1.mul h2
      have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
      convert hsum using 1
      have hcancel : ∑ j : Fin 3,
          ((-φ t * (transferExpMat (-g t) * transferMat) i j) * y t j +
            transferExpMat (-g t) i j * (φ t * transferMat.mulVec (y t) j)) = 0 := by
        rw [Finset.sum_add_distrib]
        have hleft : ∑ j : Fin 3, (-φ t * (transferExpMat (-g t) * transferMat) i j) * y t j =
            -φ t * ((transferExpMat (-g t)).mulVec (transferMat.mulVec (y t)) i) := by
          simp only [mul_assoc, ← Finset.mul_sum]
          congr 1
          change ((transferExpMat (-g t) * transferMat).mulVec (y t)) i = _
          rw [Matrix.mulVec_mulVec]
        have hright : ∑ j : Fin 3,
            transferExpMat (-g t) i j * (φ t * transferMat.mulVec (y t) j) =
            φ t * ((transferExpMat (-g t)).mulVec (transferMat.mulVec (y t)) i) := by
          calc ∑ j : Fin 3, transferExpMat (-g t) i j * (φ t * transferMat.mulVec (y t) j)
            _ = ∑ j : Fin 3, φ t * (transferExpMat (-g t) i j * transferMat.mulVec (y t) j) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
            _ = φ t * ((transferExpMat (-g t)).mulVec (transferMat.mulVec (y t)) i) := by
              simp only [← Finset.mul_sum, Matrix.mulVec, dotProduct]
        rw [hleft, hright]
        ring
      exact hcancel.symm
    exact hz_icc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hz_const := constant_of_has_deriv_right_zero hz_cont hz_deriv
  intro t ht
  have hzt := hz_const t ht
  have hza : z a = y a := by
    simp [z, g]
  rw [hza] at hzt
  calc y t
    _ = (transferExpMat (g t) * transferExpMat (-g t)).mulVec (y t) := by
      rw [transferExpMat_mul_neg, Matrix.one_mulVec]
    _ = (transferExpMat (g t)).mulVec (z t) := by
      rw [Matrix.mulVec_mulVec]
    _ = (transferExpMat (g t)).mulVec (y a) := by
      rw [hzt]

/-- Componentwise uniqueness corollary for the three-mode ODE on `[a, b]`. -/
theorem eq_transferExpMat_mulVec_of_component_hasDerivWithinAt {φ : ℝ → ℝ} {y : ℝ → Fin 3 → ℝ}
    {a b : ℝ} (hφ : ContinuousOn φ (Set.Icc a b)) (hy : ContinuousOn y (Set.Icc a b))
    (h0 : ∀ t ∈ Set.Icc a b, HasDerivWithinAt (fun u ↦ y u 0) (φ t * y t 1) (Set.Icc a b) t)
    (h1 : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun u ↦ y u 1) (-φ t * y t 0 - φ t * y t 2) (Set.Icc a b) t)
    (h2 : ∀ t ∈ Set.Icc a b, HasDerivWithinAt (fun u ↦ y u 2) (φ t * y t 1) (Set.Icc a b) t) :
    ∀ t ∈ Set.Icc a b,
      y t = (transferExpMat (∫ s in a..t, φ s)).mulVec (y a) :=
  eq_transferExpMat_mulVec_of_hasDerivWithinAt hφ hy fun t ht ↦
    hasDerivWithinAt_transferMat_of_components (h0 t ht) (h1 t ht) (h2 t ht)

/-! ### 5. Complex-Exponential Representation -/

private lemma complex_exp_mul_I_sqrt_two (T : ℝ) :
    Complex.exp (Complex.I * ((Real.sqrt 2 * T : ℝ) : ℂ)) =
      (Real.cos (T * Real.sqrt 2) : ℂ) + (Real.sin (T * Real.sqrt 2) : ℂ) * Complex.I := by
  rw [mul_comm Complex.I _, mul_comm (Real.sqrt 2) T, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]

private lemma complex_exp_neg_mul_I_sqrt_two (T : ℝ) :
    Complex.exp (-Complex.I * ((Real.sqrt 2 * T : ℝ) : ℂ)) =
      (Real.cos (T * Real.sqrt 2) : ℂ) - (Real.sin (T * Real.sqrt 2) : ℂ) * Complex.I := by
  have h : -Complex.I * ((Real.sqrt 2 * T : ℝ) : ℂ) =
      ((-(T * Real.sqrt 2) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg]
  simp only [Complex.ofReal_neg]
  ring

/-- Complex-exponential decomposition of the zeroth coordinate of `(transferExpMat T).mulVec v`. -/
theorem transferExpMat_mulVec_0_eq_exp_sum (T : ℝ) (v : Fin 3 → ℝ) :
    ((transferExpMat T).mulVec v 0 : ℂ) =
      (((v 0 - v 2 : ℝ) : ℂ) / 2) +
        (((v 0 + v 2 : ℝ) : ℂ) / 4 - Complex.I * (v 1 : ℂ) / (2 * Real.sqrt 2)) *
          Complex.exp (Complex.I * ((Real.sqrt 2 * T : ℝ) : ℂ)) +
        (((v 0 + v 2 : ℝ) : ℂ) / 4 + Complex.I * (v 1 : ℂ) / (2 * Real.sqrt 2)) *
          Complex.exp (-Complex.I * ((Real.sqrt 2 * T : ℝ) : ℂ)) := by
  rw [transferExpMat_mulVec_0, complex_exp_mul_I_sqrt_two, complex_exp_neg_mul_I_sqrt_two]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Complex-exponential decomposition of the first coordinate of `(transferExpMat T).mulVec v`. -/
theorem transferExpMat_mulVec_1_eq_exp_sum (T : ℝ) (v : Fin 3 → ℝ) :
    ((transferExpMat T).mulVec v 1 : ℂ) =
      ((v 1 : ℂ) / 2 + Complex.I * ((v 0 + v 2 : ℝ) : ℂ) / (2 * Real.sqrt 2)) *
          Complex.exp (Complex.I * ((Real.sqrt 2 * T : ℝ) : ℂ)) +
        ((v 1 : ℂ) / 2 - Complex.I * ((v 0 + v 2 : ℝ) : ℂ) / (2 * Real.sqrt 2)) *
          Complex.exp (-Complex.I * ((Real.sqrt 2 * T : ℝ) : ℂ)) := by
  rw [transferExpMat_mulVec_1, complex_exp_mul_I_sqrt_two, complex_exp_neg_mul_I_sqrt_two]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_neg]
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Complex-exponential decomposition of the second coordinate of `(transferExpMat T).mulVec v`. -/
theorem transferExpMat_mulVec_2_eq_exp_sum (T : ℝ) (v : Fin 3 → ℝ) :
    ((transferExpMat T).mulVec v 2 : ℂ) =
      (((v 2 - v 0 : ℝ) : ℂ) / 2) +
        (((v 0 + v 2 : ℝ) : ℂ) / 4 - Complex.I * (v 1 : ℂ) / (2 * Real.sqrt 2)) *
          Complex.exp (Complex.I * ((Real.sqrt 2 * T : ℝ) : ℂ)) +
        (((v 0 + v 2 : ℝ) : ℂ) / 4 + Complex.I * (v 1 : ℂ) / (2 * Real.sqrt 2)) *
          Complex.exp (-Complex.I * ((Real.sqrt 2 * T : ℝ) : ℂ)) := by
  rw [transferExpMat_mulVec_2, complex_exp_mul_I_sqrt_two, complex_exp_neg_mul_I_sqrt_two]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Unified complex-exponential representation of `(transferExpMat T).mulVec v` in terms of `1`,
`Complex.exp (Complex.I * (Real.sqrt 2 * T))`, and `Complex.exp (-Complex.I * (Real.sqrt 2 * T))`,
with `T`-independent vector coefficients. -/
theorem transferExpMat_mulVec_eq_exp_sum (T : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    ((transferExpMat T).mulVec v i : ℂ) =
      ![(((v 0 - v 2 : ℝ) : ℂ) / 2), 0, (((v 2 - v 0 : ℝ) : ℂ) / 2)] i +
        ![(((v 0 + v 2 : ℝ) : ℂ) / 4 - Complex.I * (v 1 : ℂ) / (2 * Real.sqrt 2)),
          ((v 1 : ℂ) / 2 + Complex.I * ((v 0 + v 2 : ℝ) : ℂ) / (2 * Real.sqrt 2)),
          (((v 0 + v 2 : ℝ) : ℂ) / 4 - Complex.I * (v 1 : ℂ) / (2 * Real.sqrt 2))] i *
            Complex.exp (Complex.I * ((Real.sqrt 2 * T : ℝ) : ℂ)) +
        ![(((v 0 + v 2 : ℝ) : ℂ) / 4 + Complex.I * (v 1 : ℂ) / (2 * Real.sqrt 2)),
          ((v 1 : ℂ) / 2 - Complex.I * ((v 0 + v 2 : ℝ) : ℂ) / (2 * Real.sqrt 2)),
          (((v 0 + v 2 : ℝ) : ℂ) / 4 + Complex.I * (v 1 : ℂ) / (2 * Real.sqrt 2))] i *
            Complex.exp (-Complex.I * ((Real.sqrt 2 * T : ℝ) : ℂ)) := by
  fin_cases i
  · simpa using transferExpMat_mulVec_0_eq_exp_sum T v
  · simpa using transferExpMat_mulVec_1_eq_exp_sum T v
  · simpa using transferExpMat_mulVec_2_eq_exp_sum T v

/-! ### 6. Three Energy-Transfer Moves and Erratum 2 Witness -/

/-- Initial vector for Move 1: `(1/2, -1/√2, 1/2)`. -/
def move1Init : Fin 3 → ℝ := ![1 / 2, -(1 / Real.sqrt 2), 1 / 2]

/-- Definitional expansion of `move1Init`. -/
theorem move1Init_def : move1Init = ![1 / 2, -(1 / Real.sqrt 2), 1 / 2] := by rfl

/-- Coordinate evaluation of `move1Init`. -/
@[simp]
theorem move1Init_apply (i : Fin 3) :
    move1Init i = ![1 / 2, -(1 / Real.sqrt 2), 1 / 2] i := by rfl

/-- Target vector for Move 1: `(1/√2, 0, 1/√2)`. -/
def move1Target : Fin 3 → ℝ := ![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2]

/-- Definitional expansion of `move1Target`. -/
theorem move1Target_def : move1Target = ![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2] := by rfl

/-- Coordinate evaluation of `move1Target`. -/
@[simp]
theorem move1Target_apply (i : Fin 3) :
    move1Target i = ![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2] i := by rfl

/-- Initial vector for Move 2: `(0, 1, 0)`. -/
def move2Init : Fin 3 → ℝ := ![0, 1, 0]

/-- Definitional expansion of `move2Init`. -/
theorem move2Init_def : move2Init = ![0, 1, 0] := by rfl

/-- Coordinate evaluation of `move2Init`. -/
@[simp]
theorem move2Init_apply (i : Fin 3) : move2Init i = ![0, 1, 0] i := by rfl

/-- Target vector for Move 2: `(1/√2, 0, 1/√2)`. -/
def move2Target : Fin 3 → ℝ := ![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2]

/-- Definitional expansion of `move2Target`. -/
theorem move2Target_def : move2Target = ![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2] := by rfl

/-- Coordinate evaluation of `move2Target`. -/
@[simp]
theorem move2Target_apply (i : Fin 3) :
    move2Target i = ![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2] i := by rfl

/-- Initial vector for Move 3: `(0, 0, 1)`. -/
def move3Init : Fin 3 → ℝ := ![0, 0, 1]

/-- Definitional expansion of `move3Init`. -/
theorem move3Init_def : move3Init = ![0, 0, 1] := by rfl

/-- Coordinate evaluation of `move3Init`. -/
@[simp]
theorem move3Init_apply (i : Fin 3) : move3Init i = ![0, 0, 1] i := by rfl

/-- Target vector for Move 3: `(-1, 0, 0)`. -/
def move3Target : Fin 3 → ℝ := ![-1, 0, 0]

/-- Definitional expansion of `move3Target`. -/
theorem move3Target_def : move3Target = ![-1, 0, 0] := by rfl

/-- Coordinate evaluation of `move3Target`. -/
@[simp]
theorem move3Target_apply (i : Fin 3) : move3Target i = ![-1, 0, 0] i := by rfl

/-- **First Move**: propagating `move1Init` by `T = 7π / (4√2)` produces `move1Target`. -/
theorem transferExpMat_move1 :
    (transferExpMat (7 * Real.pi / (4 * Real.sqrt 2))).mulVec move1Init = move1Target := by
  have harg : 7 * Real.pi / (4 * Real.sqrt 2) * Real.sqrt 2 = 2 * Real.pi - Real.pi / 4 := by
    have hne : Real.sqrt 2 ≠ 0 := by norm_num
    field_simp
    ring
  have hcos : Real.cos (7 * Real.pi / (4 * Real.sqrt 2) * Real.sqrt 2) = Real.sqrt 2 / 2 := by
    rw [harg, Real.cos_two_pi_sub, Real.cos_pi_div_four]
  have hsin : Real.sin (7 * Real.pi / (4 * Real.sqrt 2) * Real.sqrt 2) = -(Real.sqrt 2 / 2) := by
    rw [harg, Real.sin_two_pi_sub, Real.sin_pi_div_four]
  have hne : Real.sqrt 2 ≠ 0 := by norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i
  · change (transferExpMat (7 * Real.pi / (4 * Real.sqrt 2))).mulVec move1Init 0 = move1Target 0
    rw [transferExpMat_mulVec_0, hcos, hsin]
    simp
    field_simp
    ring_nf
    simp only [hsq2]
    ring
  · change (transferExpMat (7 * Real.pi / (4 * Real.sqrt 2))).mulVec move1Init 1 = move1Target 1
    rw [transferExpMat_mulVec_1, hcos, hsin]
    simp
    field_simp
    ring
  · change (transferExpMat (7 * Real.pi / (4 * Real.sqrt 2))).mulVec move1Init 2 = move1Target 2
    rw [transferExpMat_mulVec_2, hcos, hsin]
    simp
    field_simp
    ring_nf
    simp only [hsq2]
    ring

/-- **Second Move**: propagating `move2Init` by `T = π / (2√2)` produces `move2Target`. -/
theorem transferExpMat_move2 :
    (transferExpMat (Real.pi / (2 * Real.sqrt 2))).mulVec move2Init = move2Target := by
  have harg : Real.pi / (2 * Real.sqrt 2) * Real.sqrt 2 = Real.pi / 2 := by
    have hne : Real.sqrt 2 ≠ 0 := by norm_num
    field_simp
  have hcos : Real.cos (Real.pi / (2 * Real.sqrt 2) * Real.sqrt 2) = 0 := by
    rw [harg, Real.cos_pi_div_two]
  have hsin : Real.sin (Real.pi / (2 * Real.sqrt 2) * Real.sqrt 2) = 1 := by
    rw [harg, Real.sin_pi_div_two]
  ext i
  fin_cases i
  · change (transferExpMat (Real.pi / (2 * Real.sqrt 2))).mulVec move2Init 0 = move2Target 0
    rw [transferExpMat_mulVec_0, hcos, hsin]
    simp
  · change (transferExpMat (Real.pi / (2 * Real.sqrt 2))).mulVec move2Init 1 = move2Target 1
    rw [transferExpMat_mulVec_1, hcos, hsin]
    simp
  · change (transferExpMat (Real.pi / (2 * Real.sqrt 2))).mulVec move2Init 2 = move2Target 2
    rw [transferExpMat_mulVec_2, hcos, hsin]
    simp

/-- **Third Move**: propagating `move3Init` by `T = π / √2` produces `move3Target`. -/
theorem transferExpMat_move3 :
    (transferExpMat (Real.pi / Real.sqrt 2)).mulVec move3Init = move3Target := by
  have harg : Real.pi / Real.sqrt 2 * Real.sqrt 2 = Real.pi := by
    have hne : Real.sqrt 2 ≠ 0 := by norm_num
    field_simp
  have hcos : Real.cos (Real.pi / Real.sqrt 2 * Real.sqrt 2) = -1 := by
    rw [harg, Real.cos_pi]
  have hsin : Real.sin (Real.pi / Real.sqrt 2 * Real.sqrt 2) = 0 := by
    rw [harg, Real.sin_pi]
  ext i
  fin_cases i
  · change (transferExpMat (Real.pi / Real.sqrt 2)).mulVec move3Init 0 = move3Target 0
    rw [transferExpMat_mulVec_0, hcos, hsin]
    simp; norm_num
  · change (transferExpMat (Real.pi / Real.sqrt 2)).mulVec move3Init 1 = move3Target 1
    rw [transferExpMat_mulVec_1, hcos, hsin]
    simp
  · change (transferExpMat (Real.pi / Real.sqrt 2)).mulVec move3Init 2 = move3Target 2
    rw [transferExpMat_mulVec_2, hcos, hsin]
    simp

/-- Scaled Second Move: propagating `(0, 1/√2, 0)` by `T = π / (2√2)` produces `(1/2, 0, 1/2)`. -/
theorem transferExpMat_move2_scaled :
    (transferExpMat (Real.pi / (2 * Real.sqrt 2))).mulVec ![0, 1 / Real.sqrt 2, 0] =
      ![1 / 2, 0, 1 / 2] := by
  have hvec : (![0, 1 / Real.sqrt 2, 0] : Fin 3 → ℝ) = (1 / Real.sqrt 2) • move2Init := by
    ext i
    fin_cases i <;> simp
  have hne : Real.sqrt 2 ≠ 0 := by norm_num
  rw [hvec, Matrix.mulVec_smul, transferExpMat_move2]
  ext i
  fin_cases i
  · simp; field_simp; exact (Real.sq_sqrt (by norm_num)).symm
  · simp
  · simp; field_simp; exact (Real.sq_sqrt (by norm_num)).symm

/-- Scaled Third Move: propagating `(0, 0, 1/√2)` by `T = π / √2` produces `(-1/√2, 0, 0)`. -/
theorem transferExpMat_move3_scaled :
    (transferExpMat (Real.pi / Real.sqrt 2)).mulVec ![0, 0, 1 / Real.sqrt 2] =
      ![-(1 / Real.sqrt 2), 0, 0] := by
  have hvec : (![0, 0, 1 / Real.sqrt 2] : Fin 3 → ℝ) = (1 / Real.sqrt 2) • move3Init := by
    ext i
    fin_cases i <;> simp
  rw [hvec, Matrix.mulVec_smul, transferExpMat_move3]
  ext i
  fin_cases i <;> simp

/-- Counterexample showing that substituting the half-value total integral `7π / (8√2)` in
place of Move 1's `7π / (4√2)` fails to annihilate the middle component, so the resulting vector is
unequal to `move1Target`. -/
theorem transferExpMat_move1_erratum_mismatch :
    (transferExpMat (7 * Real.pi / (8 * Real.sqrt 2))).mulVec move1Init ≠ move1Target := by
  intro h
  have h1 := congrFun h 1
  have harg : 7 * Real.pi / (8 * Real.sqrt 2) * Real.sqrt 2 = Real.pi - Real.pi / 8 := by
    have hne : Real.sqrt 2 ≠ 0 := by norm_num
    field_simp
    ring
  rw [transferExpMat_mulVec_1, harg, Real.cos_pi_sub, Real.sin_pi_sub] at h1
  have h1' : -(Real.sqrt (2 - Real.sqrt 2) / 2 / Real.sqrt 2 * (1 / 2)) +
      Real.sqrt (2 + Real.sqrt 2) / 2 * (1 / Real.sqrt 2) -
      Real.sqrt (2 - Real.sqrt 2) / 2 / Real.sqrt 2 * (1 / 2) = 0 := by
    simpa using h1
  have hlt : Real.sqrt (2 - Real.sqrt 2) < Real.sqrt (2 + Real.sqrt 2) := by
    refine Real.sqrt_lt_sqrt ?_ ?_
    · have hle : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
      linarith
    · have hpos : 0 < Real.sqrt 2 := by positivity
      linarith
  have hne : Real.sqrt 2 ≠ 0 := by norm_num
  have hcomb : Real.sqrt (2 + Real.sqrt 2) = Real.sqrt (2 - Real.sqrt 2) := by
    field_simp at h1'
    linarith
  exact hlt.ne' hcomb

end Papers.arxiv_2305_15939
