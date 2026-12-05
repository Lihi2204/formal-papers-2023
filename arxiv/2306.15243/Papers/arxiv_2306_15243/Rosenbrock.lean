module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Ning and Taylor McDonnell,
   "Automating Steady and Unsteady Adjoints: Efficiently Utilizing Implicit and Algorithmic
   Differentiation", arXiv:2306.15243 (v1), https://arxiv.org/abs/2306.15243. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15243.NonlinearAdjoint
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Implicit Algorithmic Differentiation for the $n$-Dimensional Rosenbrock Problem

This module formalizes Section 3.1 ("Adjoint for a Nonlinear Solver") of Ning and McDonnell,
*Automating Steady and Unsteady Adjoints: Efficiently Utilizing Implicit and Algorithmic
Differentiation* (`arXiv:2306.15243`), instantiating the general nonlinear implicit AD framework of
`Papers.arxiv_2306_15243.NonlinearAdjoint` on the $n$-dimensional Rosenbrock root-finding
benchmark.

The residual `rosenbrockResidual n x y` arises as the state gradient
`coordGrad (rosenbrockObjective n x) y` of the parameterized $n$-dimensional Rosenbrock objective
for `2 ≤ n`. At the equilibrium `y = fun _ ↦ 1`, the residual vanishes identically in `x`, its
state Jacobian is symmetric tridiagonal with positive-definite quadratic form whenever `0 ≤ x_k`
and `0 < x_{n-2}`, and in particular is invertible at the paper's benchmark point
`paperRosenbrockParam n := fun _ ↦ 100`. This yields a local $C^\infty$ implicit state branch
with vanishing equilibrium input sensitivity and a unique nonzero reverse adjoint multiplier for
nonzero output seeds. At the concrete off-equilibrium point `(paperRosenbrockParam 2, ![2, 5])`,
all forward and reverse implicit AD passes (`inputJac`, `jvpRhs`, `forwardAdjointTangent`,
`reverseAdjoint`, and `vjpInputGrad`) are explicitly evaluated and shown to be nonzero.

## Main declarations

* `rosenbrockObjective`, `rosenbrockObjective_succ`,
  `rosenbrockResidual`, `coordGrad_rosenbrockObjective_eq`,
  `contDiff_uncurry_rosenbrockResidual`,
  `rosenbrockResidual_ones`, `rosenbrockResidual_eq_zero_iff_n_two`:
  $n$-dimensional Rosenbrock objective, 3-case root-finding residual, gradient identification,
  smoothness, equilibrium root at `(1, ..., 1)`, and uniqueness of the root for `n = 2`.
* `stateJac_rosenbrockResidual_ones_mulVec`,
  `isSymm_stateJac_rosenbrockResidual_ones`,
  `dotProduct_stateJac_rosenbrockResidual_ones`,
  `posDef_stateJac_rosenbrockResidual_ones`,
  `isUnit_stateJac_rosenbrockResidual_ones`: symmetry, quadratic form, positive
  definiteness, and invertibility of `stateJac` at `y = fun _ ↦ 1` for all `2 ≤ n`.
* `paperRosenbrockParam`,
  `posDef_stateJac_rosenbrockResidual_paper`,
  `isUnit_stateJac_rosenbrockResidual_paper`,
  `exists_implicitStateBranch_rosenbrock`,
  `inputJac_rosenbrockResidual_ones_eq_zero`,
  `coordJacobian_implicitBranch_rosenbrock_paper_eq_zero`,
  `existsUnique_isReverseAdjoint_rosenbrock_paper`,
  `reverseAdjoint_rosenbrock_paper_single_ne_zero`: benchmark instantiation at
  `x_i = 100`, local $C^\infty$ implicit state branch, vanishing equilibrium sensitivity, and
  unique nonzero reverse adjoints for nonzero output covectors.
* `inputJac_rosenbrockResidual_two`,
  `stateJac_rosenbrockResidual_two`,
  `det_stateJac_rosenbrockResidual_two`,
  `isUnit_stateJac_rosenbrockResidual_two_iff`,
  `exists_nonzero_forward_reverse_rosenbrock_two_offEq`: explicit general-`(x, y)`
  Jacobians for `n = 2` and concrete off-equilibrium forward/reverse AD witness at
  `x = paperRosenbrockParam 2`, `y = ![2, 5]`.

## Source correspondence

Corresponds to `implicitad.tex`, Section 3.1
("Adjoint for a Nonlinear Solver", lines 419–491):
* Eq. `\label{eq:rosen}` (lines 424–435): `rosenbrockObjective`, `rosenbrockResidual`,
  `coordGrad_rosenbrockObjective_eq`, `rosenbrockResidual_ones`.
* Benchmark setup `x_i = 100` for `n = 2, 4, ..., 128` (lines 437–439):
  `paperRosenbrockParam`, `posDef_stateJac_rosenbrockResidual_paper`,
  `isUnit_stateJac_rosenbrockResidual_paper`, `exists_implicitStateBranch_rosenbrock`.
* Implicit AD workflow `y = implicit(solve, residual, x)` (lines 476–490):
  `coordJacobian_implicitBranch_rosenbrock_paper_eq_zero`,
  `existsUnique_isReverseAdjoint_rosenbrock_paper`, `inputJac_rosenbrockResidual_two`,
  `stateJac_rosenbrockResidual_two`, `exists_nonzero_forward_reverse_rosenbrock_two_offEq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_15243

open AdjointSensitivity Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Rosenbrock Objective and Root-Finding Residual -/

section ObjectiveAndResidual

/-- Parameterized $n$-dimensional Rosenbrock objective
`∑ k : Fin (n - 1), (x_k (y_{k+1} - y_k^2)^2 + (1 - y_k)^2)`. -/
def rosenbrockObjective (n : ℕ) (x y : Fin n → ℝ) : ℝ :=
  ∑ k : Fin (n - 1),
    (x ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩ *
        (y ⟨k.1 + 1, Nat.lt_sub_iff_add_lt.mp k.isLt⟩ -
          y ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩ ^ 2) ^ 2 +
      (1 - y ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩) ^ 2)

lemma rosenbrockObjective_def (n : ℕ) (x y : Fin n → ℝ) :
    rosenbrockObjective n x y =
      ∑ k : Fin (n - 1),
        (x ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩ *
            (y ⟨k.1 + 1, Nat.lt_sub_iff_add_lt.mp k.isLt⟩ -
              y ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩ ^ 2) ^ 2 +
          (1 - y ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩) ^ 2) := rfl

theorem rosenbrockObjective_succ (n : ℕ) (x y : Fin (n + 1) → ℝ) :
    rosenbrockObjective (n + 1) x y =
      ∑ k : Fin n,
        (x k.castSucc * (y k.succ - y k.castSucc ^ 2) ^ 2 + (1 - y k.castSucc) ^ 2) := by
  rw [rosenbrockObjective_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rfl

/-- Root-finding gradient residual for the $n$-dimensional Rosenbrock problem
(Eq. `\label{eq:rosen}`, returning `0` when `n < 2`). -/
def rosenbrockResidual (n : ℕ) (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  if hn : 2 ≤ n then
    if i.1 = 0 then
      -4 * x i * y i * (y ⟨1, hn⟩ - y i ^ 2) - 2 * (1 - y i)
    else if hi1 : i.1 + 1 < n then
      -4 * x i * y i * (y ⟨i.1 + 1, hi1⟩ - y i ^ 2) - 2 * (1 - y i) +
        2 * x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ *
          (y i - y ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ ^ 2)
    else
      2 * x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ *
        (y i - y ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ ^ 2)
  else
    0

lemma rosenbrockResidual_def (n : ℕ) (x y : Fin n → ℝ) (i : Fin n) :
    rosenbrockResidual n x y i =
      if hn : 2 ≤ n then
        if i.1 = 0 then
          -4 * x i * y i * (y ⟨1, hn⟩ - y i ^ 2) - 2 * (1 - y i)
        else if hi1 : i.1 + 1 < n then
          -4 * x i * y i * (y ⟨i.1 + 1, hi1⟩ - y i ^ 2) - 2 * (1 - y i) +
            2 * x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ *
              (y i - y ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ ^ 2)
        else
          2 * x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ *
            (y i - y ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ ^ 2)
      else
        0 := rfl

@[simp, grind =] lemma rosenbrockResidual_of_lt_two {n : ℕ} (hn : n < 2)
    (x y : Fin n → ℝ) (i : Fin n) :
    rosenbrockResidual n x y i = 0 := by
  rw [rosenbrockResidual_def, dite_eq_right (not_le_of_gt hn)]

@[simp, grind =] lemma rosenbrockResidual_of_val_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (x y : Fin n → ℝ) {i : Fin n} (hi : i.1 = 0) :
    rosenbrockResidual n x y i = -4 * x i * y i * (y ⟨1, hn⟩ - y i ^ 2) - 2 * (1 - y i) := by
  rw [rosenbrockResidual_def, dite_eq_left hn, ite_eq_left hi]

@[simp, grind =] lemma rosenbrockResidual_zero (n : ℕ) (x y : Fin (n + 2) → ℝ) :
    rosenbrockResidual (n + 2) x y 0 = -4 * x 0 * y 0 * (y 1 - y 0 ^ 2) - 2 * (1 - y 0) := by
  rw [rosenbrockResidual_of_val_eq_zero (by omega) x y rfl]
  rfl

@[simp, grind =] lemma rosenbrockResidual_of_interior {n : ℕ} (hn : 2 ≤ n)
    (x y : Fin n → ℝ) {i : Fin n} (hi0 : 0 < i.1) (hi1 : i.1 + 1 < n) :
    rosenbrockResidual n x y i =
      -4 * x i * y i * (y ⟨i.1 + 1, hi1⟩ - y i ^ 2) - 2 * (1 - y i) +
        2 * x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ *
          (y i - y ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ ^ 2) := by
  rw [rosenbrockResidual_def, dite_eq_left hn, ite_eq_right (Nat.ne_of_gt hi0), dite_eq_left hi1]

@[simp, grind =] lemma rosenbrockResidual_of_val_succ_eq {n : ℕ} (hn : 2 ≤ n)
    (x y : Fin n → ℝ) {i : Fin n} (hi0 : 0 < i.1) (hi1 : i.1 + 1 = n) :
    rosenbrockResidual n x y i =
      2 * x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ *
        (y i - y ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ ^ 2) := by
  rw [rosenbrockResidual_def, dite_eq_left hn, ite_eq_right (Nat.ne_of_gt hi0),
    dite_eq_right (by omega)]

@[grind =] lemma rosenbrockResidual_last (n : ℕ) (x y : Fin (n + 2) → ℝ) :
    rosenbrockResidual (n + 2) x y (Fin.last (n + 1)) =
      2 * x (Fin.last n).castSucc * (y (Fin.last (n + 1)) - y (Fin.last n).castSucc ^ 2) := by
  rw [rosenbrockResidual_of_val_succ_eq (by omega) x y (by simp) (by simp)]
  rfl

private abbrev finProj {n : ℕ} (j : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j

private lemma hasFDerivAt_finProj_sq {n : ℕ} (j : Fin n) (y : Fin n → ℝ) :
    HasFDerivAt (fun y' : Fin n → ℝ ↦ y' j ^ 2) ((2 * y j) • finProj j) y := by
  refine ((finProj j).hasFDerivAt.pow 2).congr_fderiv ?_
  ext v; simp [smul_eq_mul]

private lemma hasFDerivAt_one_sub_finProj_sq {n : ℕ} (j : Fin n) (y : Fin n → ℝ) :
    HasFDerivAt (fun y' : Fin n → ℝ ↦ (1 - y' j) ^ 2) ((-2 * (1 - y j)) • finProj j) y := by
  have hsub : HasFDerivAt (fun y' : Fin n → ℝ ↦ 1 - y' j) (-finProj j) y := by
    refine ((hasFDerivAt_const (1 : ℝ) y).fun_sub (finProj j).hasFDerivAt).congr_fderiv ?_
    ext v; simp
  refine (hsub.pow 2).congr_fderiv ?_
  ext v; simp [smul_eq_mul]

private lemma hasFDerivAt_rosenbrockSummand {n : ℕ} (x y : Fin n → ℝ) (a b : Fin n) :
    HasFDerivAt (fun y' : Fin n → ℝ ↦ x a * (y' b - y' a ^ 2) ^ 2 + (1 - y' a) ^ 2)
      ((-4 * x a * y a * (y b - y a ^ 2) - 2 * (1 - y a)) • finProj a +
        (2 * x a * (y b - y a ^ 2)) • finProj b) y := by
  have hd : HasFDerivAt (fun y' : Fin n → ℝ ↦ y' b - y' a ^ 2)
      (finProj b - (2 * y a) • finProj a) y :=
    (finProj b).hasFDerivAt.fun_sub (hasFDerivAt_finProj_sq a y)
  have hsq1 : HasFDerivAt (fun y' : Fin n → ℝ ↦ (y' b - y' a ^ 2) ^ 2)
      ((2 * (y b - y a ^ 2)) • (finProj b - (2 * y a) • finProj a)) y := by
    refine (hd.pow 2).congr_fderiv ?_
    ext v; simp [smul_eq_mul]
  have h1 : HasFDerivAt (fun y' : Fin n → ℝ ↦ x a * (y' b - y' a ^ 2) ^ 2)
      (x a • ((2 * (y b - y a ^ 2)) • (finProj b - (2 * y a) • finProj a))) y :=
    hsq1.const_mul (x a)
  refine (h1.fun_add (hasFDerivAt_one_sub_finProj_sq a y)).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]; ring

private lemma rosenbrockResidual_eq_split {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ) (i : Fin n) :
    rosenbrockResidual n x y i =
      (if hi1 : i.1 + 1 < n then
        -4 * x i * y i * (y ⟨i.1 + 1, hi1⟩ - y i ^ 2) - 2 * (1 - y i) else 0) +
      (if 0 < i.1 then
        2 * x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ *
          (y i - y ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ ^ 2) else 0) := by
  · by_cases hi0 : i.1 = 0
    · rw [rosenbrockResidual_of_val_eq_zero hn x y hi0, dite_eq_left (by omega),
        ite_eq_right (by omega), add_zero]
      have hidx : (⟨i.1 + 1, by omega⟩ : Fin n) = ⟨1, hn⟩ := Fin.ext (by simp [hi0])
      rw [hidx]
    · have hi0' : 0 < i.1 := Nat.pos_of_ne_zero hi0
      by_cases hi1 : i.1 + 1 < n
      · rw [rosenbrockResidual_of_interior hn x y hi0' hi1, dite_eq_left hi1, ite_eq_left hi0']
      · have hi1' : i.1 + 1 = n := by have := i.isLt; omega
        rw [rosenbrockResidual_of_val_succ_eq hn x y hi0' hi1', dite_eq_right hi1,
          ite_eq_left hi0', zero_add]

/-- The state coordinate gradient of `rosenbrockObjective n x` equals `rosenbrockResidual n x`
for all `2 ≤ n`. -/
theorem coordGrad_rosenbrockObjective_eq {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ) :
    coordGrad (rosenbrockObjective n x) y = rosenbrockResidual n x y := by
  classical
  let aOf : Fin (n - 1) → Fin n := fun k ↦ ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩
  let bOf : Fin (n - 1) → Fin n := fun k ↦ ⟨k.1 + 1, Nat.lt_sub_iff_add_lt.mp k.isLt⟩
  let L : Fin (n - 1) → ((Fin n → ℝ) →L[ℝ] ℝ) := fun k ↦
    (-4 * x (aOf k) * y (aOf k) * (y (bOf k) - y (aOf k) ^ 2) - 2 * (1 - y (aOf k))) •
        finProj (aOf k) +
      (2 * x (aOf k) * (y (bOf k) - y (aOf k) ^ 2)) • finProj (bOf k)
  have hobj : HasFDerivAt (rosenbrockObjective n x) (∑ k : Fin (n - 1), L k) y := by
    have hfun : rosenbrockObjective n x = fun y' ↦
        ∑ k : Fin (n - 1),
          (x (aOf k) * (y' (bOf k) - y' (aOf k) ^ 2) ^ 2 + (1 - y' (aOf k)) ^ 2) := by
      ext y'; exact rosenbrockObjective_def n x y'
    rw [hfun]
    exact HasFDerivAt.fun_sum fun k _ ↦ hasFDerivAt_rosenbrockSummand x y (aOf k) (bOf k)
  ext i
  rw [coordGrad_apply, hobj.fderiv, sum_apply]
  have hsplit : (∑ k : Fin (n - 1), L k (Pi.single i 1)) =
      (∑ k : Fin (n - 1), if aOf k = i then
        -4 * x (aOf k) * y (aOf k) * (y (bOf k) - y (aOf k) ^ 2) - 2 * (1 - y (aOf k)) else 0) +
      (∑ k : Fin (n - 1), if bOf k = i then
        2 * x (aOf k) * (y (bOf k) - y (aOf k) ^ 2) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [L, Pi.single_apply, eq_comm]
  rw [hsplit, rosenbrockResidual_eq_split hn x y i]
  congr 1
  · by_cases hi1 : i.1 + 1 < n
    · rw [dite_eq_left hi1]
      let k₀ : Fin (n - 1) := ⟨i.1, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · simp [k₀, aOf, bOf]
      · intro k _ hk
        rw [ite_eq_right]
        intro hEq
        have hkval : k.1 = i.1 := congrArg Fin.val hEq
        exact hk (Fin.ext (by simp [k₀, hkval]))
      · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
    · rw [dite_eq_right hi1]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ite_eq_right]
      intro hEq
      have hk : k.1 = i.1 := congrArg Fin.val hEq
      have hlt := k.isLt
      omega
  · by_cases hi0 : 0 < i.1
    · rw [ite_eq_left hi0]
      let k₁ : Fin (n - 1) := ⟨i.1 - 1, by have := i.isLt; omega⟩
      rw [Finset.sum_eq_single k₁]
      · have hb : bOf k₁ = i := Fin.ext (by simp [bOf, k₁]; omega)
        rw [ite_eq_left hb, hb]
      · intro k _ hk
        rw [ite_eq_right]
        intro hEq
        have hkval : k.1 + 1 = i.1 := congrArg Fin.val hEq
        exact hk (Fin.ext (by simp [k₁]; omega))
      · intro hk₁; exact absurd (Finset.mem_univ k₁) hk₁
    · rw [ite_eq_right hi0]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ite_eq_right]
      intro hEq
      have hk : k.1 + 1 = i.1 := congrArg Fin.val hEq
      omega

/-- `Function.uncurry (rosenbrockResidual n)` is $C^\infty$ for every dimension `n`. -/
theorem contDiff_uncurry_rosenbrockResidual (n : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (rosenbrockResidual n)) := by
  rw [contDiff_pi]
  intro i
  change ContDiff ℝ ∞ fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ rosenbrockResidual n p.1 p.2 i
  by_cases hn : 2 ≤ n
  · have hx (j : Fin n) : ContDiff ℝ ∞ fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 j :=
      (finProj j).contDiff.comp contDiff_fst
    have hy (j : Fin n) : ContDiff ℝ ∞ fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.2 j :=
      (finProj j).contDiff.comp contDiff_snd
    by_cases hi0 : i.1 = 0
    · simp_rw [rosenbrockResidual_of_val_eq_zero hn _ _ hi0]
      exact (((((contDiff_const.mul (hx i)).mul (hy i)).mul
        ((hy ⟨1, hn⟩).sub ((hy i).pow 2)))).sub
        (contDiff_const.mul (contDiff_const.sub (hy i))))
    · have hi0' : 0 < i.1 := Nat.pos_of_ne_zero hi0
      by_cases hi1 : i.1 + 1 < n
      · simp_rw [rosenbrockResidual_of_interior hn _ _ hi0' hi1]
        refine (((((contDiff_const.mul (hx i)).mul (hy i)).mul
          ((hy ⟨i.1 + 1, hi1⟩).sub ((hy i).pow 2)))).sub
          (contDiff_const.mul (contDiff_const.sub (hy i)))).add ?_
        exact (contDiff_const.mul (hx _)).mul ((hy i).sub ((hy _).pow 2))
      · have hi1' : i.1 + 1 = n := by have := i.isLt; omega
        simp_rw [rosenbrockResidual_of_val_succ_eq hn _ _ hi0' hi1']
        exact (contDiff_const.mul (hx _)).mul ((hy i).sub ((hy _).pow 2))
  · simp_rw [rosenbrockResidual_of_lt_two (Nat.lt_of_not_ge hn)]
    exact contDiff_const

/-- The constant-ones state `y = fun _ ↦ 1` is an exact root of `rosenbrockResidual n x` for
every dimension `n` and parameter vector `x`. -/
@[simp] theorem rosenbrockResidual_ones (n : ℕ) (x : Fin n → ℝ) :
    rosenbrockResidual n x (fun _ ↦ 1) = 0 := by
  ext i
  by_cases hn : 2 ≤ n
  · rw [rosenbrockResidual_eq_split hn]
    split_ifs <;> norm_num
  · rw [rosenbrockResidual_of_lt_two (Nat.lt_of_not_ge hn)]
    rfl

/-- For `n = 2` and `x 0 ≠ 0`, `y = fun _ ↦ 1` is the unique root of `rosenbrockResidual 2 x`. -/
theorem rosenbrockResidual_eq_zero_iff_n_two {x : Fin 2 → ℝ} (hx : x 0 ≠ 0) (y : Fin 2 → ℝ) :
    rosenbrockResidual 2 x y = 0 ↔ y = fun _ ↦ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact rosenbrockResidual_ones 2 x⟩
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  simp only [Pi.zero_apply, rosenbrockResidual_zero] at h0
  have h1' : rosenbrockResidual 2 x y (Fin.last 1) = 0 := h1
  rw [rosenbrockResidual_last] at h1'
  have hy1 : y 1 - y 0 ^ 2 = 0 := by
    have hmul : 2 * x 0 * (y 1 - y 0 ^ 2) = 0 := h1'
    rcases mul_eq_zero.mp hmul with h2x | hy
    · exfalso; exact hx (by linarith)
    · exact hy
  rw [hy1, mul_zero, zero_sub] at h0
  have hy0_eq : y 0 = 1 := by linarith
  have hy1_eq : y 1 = 1 := by
    have : y 1 = y 0 ^ 2 := sub_eq_zero.mp hy1
    rw [this, hy0_eq]
    norm_num
  ext i
  fin_cases i <;> assumption

end ObjectiveAndResidual

/-! ### 2. Symmetry, Quadratic Form, Positive Definiteness, and Invertibility at `(1, ..., 1)` -/

section EquilibriumHessian

private lemma stateJac_mulVec_apply {n : ℕ} (r : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (x y v : Fin n → ℝ) (i : Fin n) :
    (stateJac r x y *ᵥ v) i = fderiv ℝ (fun y' ↦ r x y' i) y v := by
  rw [fderiv_eq_dotProduct_coordGrad, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coordGrad_apply, stateJac_apply]

private lemma hasFDerivAt_rosenbrockTermA {n : ℕ} (x : Fin n → ℝ) (k : Fin n) (hk : k.1 + 1 < n) :
    HasFDerivAt
      (fun y' : Fin n → ℝ ↦ -4 * x k * y' k * (y' ⟨k.1 + 1, hk⟩ - y' k ^ 2) - 2 * (1 - y' k))
      ((-4 * x k) • (finProj ⟨k.1 + 1, hk⟩ - (2 : ℝ) • finProj k) + (2 : ℝ) • finProj k)
      (fun _ ↦ 1) := by
  have h1 : HasFDerivAt (fun y' : Fin n → ℝ ↦ -4 * x k * y' k)
      ((-4 * x k) • finProj k) (fun _ ↦ 1) :=
    (finProj k).hasFDerivAt.const_mul (-4 * x k)
  have h2 : HasFDerivAt (fun y' : Fin n → ℝ ↦ y' ⟨k.1 + 1, hk⟩ - y' k ^ 2)
      (finProj ⟨k.1 + 1, hk⟩ - (2 : ℝ) • finProj k) (fun _ ↦ 1) := by
    refine ((finProj ⟨k.1 + 1, hk⟩).hasFDerivAt.fun_sub
      (hasFDerivAt_finProj_sq k (fun _ ↦ 1))).congr_fderiv ?_
    ext v; simp [smul_eq_mul]
  have hmul : HasFDerivAt
      (fun y' : Fin n → ℝ ↦ -4 * x k * y' k * (y' ⟨k.1 + 1, hk⟩ - y' k ^ 2))
      ((-4 * x k) • (finProj ⟨k.1 + 1, hk⟩ - (2 : ℝ) • finProj k)) (fun _ ↦ 1) := by
    refine (h1.mul h2).congr_fderiv ?_
    ext v; simp [smul_eq_mul]
  have hlin : HasFDerivAt (fun y' : Fin n → ℝ ↦ 2 * (1 - y' k))
      ((-2 : ℝ) • finProj k) (fun _ ↦ 1) := by
    refine (((hasFDerivAt_const (1 : ℝ) (fun _ ↦ 1)).fun_sub
      (finProj k).hasFDerivAt).const_mul 2).congr_fderiv ?_
    ext v; simp [smul_eq_mul]
  refine (hmul.fun_sub hlin).congr_fderiv ?_
  ext v; simp [smul_eq_mul]

private lemma hasFDerivAt_rosenbrockTermB {n : ℕ} (x : Fin n → ℝ) (k : Fin n) (_hk : 0 < k.1) :
    HasFDerivAt
      (fun y' : Fin n → ℝ ↦
        2 * x ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩ *
          (y' k - y' ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩ ^ 2))
      ((2 * x ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩) •
        (finProj k - (2 : ℝ) • finProj ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩))
      (fun _ ↦ 1) := by
  have hsub : HasFDerivAt
      (fun y' : Fin n → ℝ ↦
        y' k - y' ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩ ^ 2)
      (finProj k - (2 : ℝ) • finProj ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩)
      (fun _ ↦ 1) := by
    refine ((finProj k).hasFDerivAt.fun_sub
      (hasFDerivAt_finProj_sq ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩
        (fun _ ↦ 1))).congr_fderiv ?_
    ext v; simp [smul_eq_mul]
  exact hsub.const_mul (2 * x ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩)

/-- Action of `stateJac (rosenbrockResidual n) x (fun _ ↦ 1)` on any direction vector `v` for
`2 ≤ n`. -/
theorem stateJac_rosenbrockResidual_ones_mulVec {n : ℕ} (hn : 2 ≤ n)
    (x v : Fin n → ℝ) (i : Fin n) :
    (stateJac (rosenbrockResidual n) x (fun _ ↦ 1) *ᵥ v) i =
      (if hi1 : i.1 + 1 < n then
        -4 * x i * (v ⟨i.1 + 1, hi1⟩ - 2 * v i) + 2 * v i
      else 0) +
      (if 0 < i.1 then
        2 * x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ *
          (v i - 2 * v ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩)
      else 0) := by
  rw [stateJac_mulVec_apply]
  by_cases hi0 : i.1 = 0
  · have heq : (fun y' ↦ rosenbrockResidual n x y' i) =
        fun y' ↦ -4 * x i * y' i * (y' ⟨1, hn⟩ - y' i ^ 2) - 2 * (1 - y' i) := by
      ext y'; exact rosenbrockResidual_of_val_eq_zero hn x y' hi0
    have h1 : i.1 + 1 < n := by omega
    have hidx : (⟨1, hn⟩ : Fin n) = ⟨i.1 + 1, h1⟩ := Fin.ext (by simp [hi0])
    rw [heq]
    simp_rw [hidx]
    rw [(hasFDerivAt_rosenbrockTermA x i h1).fderiv, dite_eq_left h1, ite_eq_right (by omega),
      add_zero]
    simp [smul_eq_mul]
  · have hi0' : 0 < i.1 := Nat.pos_of_ne_zero hi0
    by_cases hi1 : i.1 + 1 < n
    · have heq : (fun y' ↦ rosenbrockResidual n x y' i) =
          fun y' ↦ -4 * x i * y' i * (y' ⟨i.1 + 1, hi1⟩ - y' i ^ 2) - 2 * (1 - y' i) +
            2 * x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ *
              (y' i - y' ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ ^ 2) := by
        ext y'; exact rosenbrockResidual_of_interior hn x y' hi0' hi1
      rw [heq, ((hasFDerivAt_rosenbrockTermA x i hi1).fun_add
        (hasFDerivAt_rosenbrockTermB x i hi0')).fderiv, dite_eq_left hi1, ite_eq_left hi0']
      simp [smul_eq_mul]
    · have hi1' : i.1 + 1 = n := by have := i.isLt; omega
      have heq : (fun y' ↦ rosenbrockResidual n x y' i) =
          fun y' ↦ 2 * x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ *
            (y' i - y' ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ ^ 2) := by
        ext y'; exact rosenbrockResidual_of_val_succ_eq hn x y' hi0' hi1'
      rw [heq, (hasFDerivAt_rosenbrockTermB x i hi0').fderiv, dite_eq_right hi1,
        ite_eq_left hi0', zero_add]
      simp [smul_eq_mul]

private lemma stateJac_rosenbrockResidual_ones_superdiag {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → ℝ) {i j : Fin n} (hstep : i.1 + 1 = j.1) :
    stateJac (rosenbrockResidual n) x (fun _ ↦ 1) i j = -4 * x i := by
  classical
  have hij : stateJac (rosenbrockResidual n) x (fun _ ↦ 1) i j =
      (stateJac (rosenbrockResidual n) x (fun _ ↦ 1) *ᵥ Pi.single j 1) i := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hne : i ≠ j := fun h ↦ by subst h; omega
  have hi1 : i.1 + 1 < n := by have := j.isLt; omega
  have hj_eq : (⟨i.1 + 1, hi1⟩ : Fin n) = j := Fin.ext hstep
  rw [hij, stateJac_rosenbrockResidual_ones_mulVec hn x (Pi.single j 1) i, dite_eq_left hi1,
    hj_eq, Pi.single_eq_same, Pi.single_eq_of_ne hne]
  by_cases hi0 : 0 < i.1
  · have hne' : (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ : Fin n) ≠ j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [ite_eq_left hi0, Pi.single_eq_of_ne hne']
    ring
  · rw [ite_eq_right hi0]
    ring

private lemma stateJac_rosenbrockResidual_ones_subdiag {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → ℝ) {i j : Fin n} (hstep : j.1 + 1 = i.1) :
    stateJac (rosenbrockResidual n) x (fun _ ↦ 1) i j = -4 * x j := by
  classical
  have hij : stateJac (rosenbrockResidual n) x (fun _ ↦ 1) i j =
      (stateJac (rosenbrockResidual n) x (fun _ ↦ 1) *ᵥ Pi.single j 1) i := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hne : i ≠ j := fun h ↦ by subst h; omega
  have hi0 : 0 < i.1 := by omega
  have hj_eq : (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ : Fin n) = j :=
    Fin.ext (by simp; omega)
  rw [hij, stateJac_rosenbrockResidual_ones_mulVec hn x (Pi.single j 1) i, ite_eq_left hi0,
    hj_eq, Pi.single_eq_same, Pi.single_eq_of_ne hne]
  by_cases hi1 : i.1 + 1 < n
  · have hne' : (⟨i.1 + 1, hi1⟩ : Fin n) ≠ j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [dite_eq_left hi1, Pi.single_eq_of_ne hne']
    ring
  · rw [dite_eq_right hi1]
    ring

private lemma stateJac_rosenbrockResidual_ones_off_tridiag {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → ℝ) {i j : Fin n} (hne : i ≠ j)
    (h1 : i.1 + 1 ≠ j.1) (h2 : j.1 + 1 ≠ i.1) :
    stateJac (rosenbrockResidual n) x (fun _ ↦ 1) i j = 0 := by
  classical
  have hij : stateJac (rosenbrockResidual n) x (fun _ ↦ 1) i j =
      (stateJac (rosenbrockResidual n) x (fun _ ↦ 1) *ᵥ Pi.single j 1) i := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hij, stateJac_rosenbrockResidual_ones_mulVec hn x (Pi.single j 1) i]
  have ht1 : (if hi1 : i.1 + 1 < n then
      -4 * x i * (Pi.single (M := fun _ : Fin n ↦ ℝ) j 1 ⟨i.1 + 1, hi1⟩ -
          2 * Pi.single (M := fun _ : Fin n ↦ ℝ) j 1 i) +
        2 * Pi.single (M := fun _ : Fin n ↦ ℝ) j 1 i else 0) = 0 := by
    by_cases hi1 : i.1 + 1 < n
    · have hne' : (⟨i.1 + 1, hi1⟩ : Fin n) ≠ j := fun h ↦ h1 (congrArg Fin.val h)
      rw [dite_eq_left hi1, Pi.single_eq_of_ne hne', Pi.single_eq_of_ne hne]
      ring
    · exact dite_eq_right hi1
  have ht2 : (if 0 < i.1 then
      2 * x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ *
        (Pi.single (M := fun _ : Fin n ↦ ℝ) j 1 i -
          2 * Pi.single (M := fun _ : Fin n ↦ ℝ) j 1
            ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩)
      else 0) = 0 := by
    by_cases hi0 : 0 < i.1
    · have hne' : (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ : Fin n) ≠ j := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [ite_eq_left hi0, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne']
      ring
    · exact ite_eq_right hi0
  rw [ht1, ht2, add_zero]

/-- Symmetry of the state Jacobian `stateJac (rosenbrockResidual n) x (fun _ ↦ 1)` for all `n`. -/
theorem isSymm_stateJac_rosenbrockResidual_ones (n : ℕ) (x : Fin n → ℝ) :
    (stateJac (rosenbrockResidual n) x (fun _ ↦ 1)).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  by_cases hn : 2 ≤ n
  · rcases eq_or_ne i j with rfl | hne
    · rfl
    · by_cases h1 : i.1 + 1 = j.1
      · rw [stateJac_rosenbrockResidual_ones_superdiag hn x h1,
          stateJac_rosenbrockResidual_ones_subdiag hn x h1]
      · by_cases h2 : j.1 + 1 = i.1
        · rw [stateJac_rosenbrockResidual_ones_subdiag hn x h2,
            stateJac_rosenbrockResidual_ones_superdiag hn x h2]
        · rw [stateJac_rosenbrockResidual_ones_off_tridiag hn x hne h1 h2,
            stateJac_rosenbrockResidual_ones_off_tridiag hn x hne.symm h2 h1]
  · have hlt : n < 2 := Nat.lt_of_not_ge hn
    have hzero (a b : Fin n) : stateJac (rosenbrockResidual n) x (fun _ ↦ 1) a b = 0 := by
      classical
      rw [stateJac_apply]
      have heq : (fun y' ↦ rosenbrockResidual n x y' a) = fun _ ↦ 0 := by
        ext y'; exact rosenbrockResidual_of_lt_two hlt x y' a
      rw [heq]
      simp
    rw [hzero i j, hzero j i]

/-- Exact sum-of-squares quadratic form of `stateJac (rosenbrockResidual n) x (fun _ ↦ 1)` for
all `2 ≤ n`. -/
theorem dotProduct_stateJac_rosenbrockResidual_ones {n : ℕ} (hn : 2 ≤ n) (x v : Fin n → ℝ) :
    v ⬝ᵥ (stateJac (rosenbrockResidual n) x (fun _ ↦ 1) *ᵥ v) =
      ∑ k : Fin (n - 1),
        (2 * x ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩ *
            (v ⟨k.1 + 1, Nat.lt_sub_iff_add_lt.mp k.isLt⟩ -
              2 * v ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩) ^ 2 +
          2 * (v ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩) ^ 2) := by
  cases n with
  | zero => omega
  | succ m =>
    have hmul : v ⬝ᵥ (stateJac (rosenbrockResidual (m + 1)) x (fun _ ↦ 1) *ᵥ v) =
        (∑ i : Fin (m + 1),
          if hi1 : i.1 + 1 < m + 1 then
            v i * (-4 * x i * (v ⟨i.1 + 1, hi1⟩ - 2 * v i) + 2 * v i)
          else 0) +
        (∑ i : Fin (m + 1),
          if 0 < i.1 then
            v i * (2 * x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ *
              (v i - 2 * v ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩))
          else 0) := by
      rw [dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [stateJac_rosenbrockResidual_ones_mulVec hn x v i, mul_add]
      congr 1 <;> split_ifs <;> simp
    have hS1 : (∑ i : Fin (m + 1),
        if hi1 : i.1 + 1 < m + 1 then
          v i * (-4 * x i * (v ⟨i.1 + 1, hi1⟩ - 2 * v i) + 2 * v i)
        else 0) =
        ∑ k : Fin m,
          v k.castSucc *
            (-4 * x k.castSucc * (v k.succ - 2 * v k.castSucc) + 2 * v k.castSucc) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ ((Fin.last m).1 + 1 < m + 1) := by simp
      rw [dite_eq_right hlast, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : k.castSucc.1 + 1 < m + 1 := by simp [k.isLt]
      rw [dite_eq_left hk]
      rfl
    have hS2 : (∑ i : Fin (m + 1),
        if 0 < i.1 then
          v i * (2 * x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩ *
            (v i - 2 * v ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩))
        else 0) =
        ∑ k : Fin m, v k.succ * (2 * x k.castSucc * (v k.succ - 2 * v k.castSucc)) := by
      rw [Fin.sum_univ_succ]
      have hzero : ¬ (0 < (0 : Fin (m + 1)).1) := by simp
      rw [ite_eq_right hzero, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : 0 < k.succ.1 := by simp
      rw [ite_eq_left hk]
      rfl
    rw [hmul, hS1, hS2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change v k.castSucc * (-4 * x k.castSucc * (v k.succ - 2 * v k.castSucc) + 2 * v k.castSucc) +
        v k.succ * (2 * x k.castSucc * (v k.succ - 2 * v k.castSucc)) =
      2 * x k.castSucc * (v k.succ - 2 * v k.castSucc) ^ 2 + 2 * v k.castSucc ^ 2
    ring

/-- Positive definiteness of `stateJac (rosenbrockResidual n) x (fun _ ↦ 1)` for all `2 ≤ n`
whenever `0 ≤ x_k` for all `k < n - 1` and `0 < x_{n-2}`. -/
theorem posDef_stateJac_rosenbrockResidual_ones {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx_nonneg : ∀ k : Fin (n - 1),
      0 ≤ x ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩)
    (hx_last : 0 < x ⟨n - 2, by omega⟩) :
    (stateJac (rosenbrockResidual n) x (fun _ ↦ 1)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_stateJac_rosenbrockResidual_ones n x))
    fun v hv ↦ ?_
  have hstar : star v = v := by ext i; simp
  rw [hstar, dotProduct_stateJac_rosenbrockResidual_ones hn x v]
  have hterm_nonneg : ∀ k : Fin (n - 1),
      0 ≤ 2 * x ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩ *
          (v ⟨k.1 + 1, Nat.lt_sub_iff_add_lt.mp k.isLt⟩ -
            2 * v ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩) ^ 2 +
        2 * (v ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩) ^ 2 := fun k ↦
    add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (hx_nonneg k)) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _))
  have hsum_nonneg : 0 ≤ ∑ k : Fin (n - 1),
      (2 * x ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩ *
          (v ⟨k.1 + 1, Nat.lt_sub_iff_add_lt.mp k.isLt⟩ -
            2 * v ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩) ^ 2 +
        2 * (v ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩) ^ 2) :=
    Finset.sum_nonneg fun k _ ↦ hterm_nonneg k
  refine lt_of_le_of_ne hsum_nonneg (fun hzero ↦ hv ?_)
  have hall_zero : ∀ k ∈ (Finset.univ : Finset (Fin (n - 1))),
      2 * x ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩ *
          (v ⟨k.1 + 1, Nat.lt_sub_iff_add_lt.mp k.isLt⟩ -
            2 * v ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩) ^ 2 +
        2 * (v ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nonneg k).mp hzero.symm
  have hv_init : ∀ k : Fin (n - 1),
      v ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩ = 0 := by
    intro k
    have hk := hall_zero k (Finset.mem_univ k)
    have hsq1 : 0 ≤ 2 * x ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩ *
        (v ⟨k.1 + 1, Nat.lt_sub_iff_add_lt.mp k.isLt⟩ -
          2 * v ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (hx_nonneg k)) (sq_nonneg _)
    have hsq2 : 0 ≤ 2 * (v ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    have h2 : 2 * (v ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩) ^ 2 = 0 := by linarith
    have hsq : (v ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  ext i
  by_cases hi : i.1 < n - 1
  · exact hv_init ⟨i.1, hi⟩
  · have hi_val : i.1 = n - 1 := by have := i.isLt; omega
    let klast : Fin (n - 1) := ⟨n - 2, by omega⟩
    have hklast := hall_zero klast (Finset.mem_univ klast)
    have hv_prev := hv_init klast
    have hidx1 : (⟨klast.1, Nat.lt_of_lt_of_le klast.isLt (Nat.sub_le n 1)⟩ : Fin n) =
        ⟨n - 2, by omega⟩ := Fin.ext rfl
    have hidx2 : (⟨klast.1 + 1, Nat.lt_sub_iff_add_lt.mp klast.isLt⟩ : Fin n) = i :=
      Fin.ext (by simp [klast, hi_val]; omega)
    rw [hidx1, hidx2] at hklast
    rw [hidx1] at hv_prev
    rw [hv_prev] at hklast
    have hmul : 2 * x ⟨n - 2, by omega⟩ * (v i - 2 * 0) ^ 2 = 0 := by linarith
    have hsq : (v i - 2 * 0) ^ 2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (by linarith)
    have hsub : v i - 2 * 0 = 0 := sq_eq_zero_iff.mp hsq
    simpa using hsub

/-- Invertibility of `stateJac (rosenbrockResidual n) x (fun _ ↦ 1)` for all `2 ≤ n` whenever
`0 ≤ x_k` for all `k < n - 1` and `0 < x_{n-2}`. -/
theorem isUnit_stateJac_rosenbrockResidual_ones {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx_nonneg : ∀ k : Fin (n - 1),
      0 ≤ x ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩)
    (hx_last : 0 < x ⟨n - 2, by omega⟩) :
    IsUnit (stateJac (rosenbrockResidual n) x (fun _ ↦ 1)) :=
  (posDef_stateJac_rosenbrockResidual_ones hn hx_nonneg hx_last).isUnit

end EquilibriumHessian

/-! ### 3. Benchmark Point `x_i = 100`, Smooth Implicit Branch, and Equilibrium Sensitivity -/

section BenchmarkAndImplicitBranch

/-- Benchmark parameter vector `x_i = 100` used in Section 3.1 (line 437). -/
def paperRosenbrockParam (n : ℕ) : Fin n → ℝ := fun _ ↦ 100

lemma paperRosenbrockParam_def (n : ℕ) : paperRosenbrockParam n = fun _ ↦ 100 := rfl

@[simp, grind =] lemma paperRosenbrockParam_apply (n : ℕ) (i : Fin n) :
    paperRosenbrockParam n i = 100 := rfl

/-- Positive definiteness of `stateJac` at the benchmark parameter `paperRosenbrockParam n` and
equilibrium `y = fun _ ↦ 1` for all `2 ≤ n`. -/
theorem posDef_stateJac_rosenbrockResidual_paper {n : ℕ} (hn : 2 ≤ n) :
    (stateJac (rosenbrockResidual n) (paperRosenbrockParam n) (fun _ ↦ 1)).PosDef :=
  posDef_stateJac_rosenbrockResidual_ones hn
    (fun _ ↦ by rw [paperRosenbrockParam_apply]; norm_num)
    (by rw [paperRosenbrockParam_apply]; norm_num)

/-- Invertibility of `stateJac` at the benchmark parameter `paperRosenbrockParam n` and equilibrium
`y = fun _ ↦ 1` for all `2 ≤ n`. -/
theorem isUnit_stateJac_rosenbrockResidual_paper {n : ℕ} (hn : 2 ≤ n) :
    IsUnit (stateJac (rosenbrockResidual n) (paperRosenbrockParam n) (fun _ ↦ 1)) :=
  (posDef_stateJac_rosenbrockResidual_paper hn).isUnit

/-- Local $C^\infty$ implicit state branch `yMap` solving `rosenbrockResidual n x (yMap x) = 0`
around `(paperRosenbrockParam n, fun _ ↦ 1)` for every `2 ≤ n`. -/
theorem exists_implicitStateBranch_rosenbrock {n : ℕ} (hn : 2 ≤ n) :
    ∃ (U : Set (Fin n → ℝ)) (V : Set ((Fin n → ℝ) × (Fin n → ℝ)))
      (yMap : (Fin n → ℝ) → (Fin n → ℝ)),
      IsOpen U ∧ IsOpen V ∧ (paperRosenbrockParam n, (fun _ ↦ 1)) ∈ V ∧
      paperRosenbrockParam n ∈ U ∧ yMap (paperRosenbrockParam n) = (fun _ ↦ 1) ∧
      ContDiffOn ℝ ∞ yMap U ∧
      (∀ x ∈ U, (x, yMap x) ∈ V ∧ rosenbrockResidual n x (yMap x) = 0 ∧
        IsUnit (stateJac (rosenbrockResidual n) x (yMap x))) ∧
      (∀ x y, (x, y) ∈ V → (rosenbrockResidual n x y = 0 ↔ x ∈ U ∧ y = yMap x)) := by
  obtain ⟨U, V, yMap, hU, hV, hmemV, _, hx₀U, hy₀, hcd, hbranch, huniq⟩ :=
    exists_implicitStateBranch (Ω := Set.univ) (n := ∞)
      isOpen_univ (contDiff_uncurry_rosenbrockResidual n).contDiffOn
      (by simp) (Set.mem_univ (paperRosenbrockParam n, fun _ ↦ 1))
      (rosenbrockResidual_ones n (paperRosenbrockParam n))
      (isUnit_stateJac_rosenbrockResidual_paper hn)
  exact ⟨U, V, yMap, hU, hV, hmemV, hx₀U, hy₀, hcd, hbranch, huniq⟩

/-- At `y = fun _ ↦ 1`, `rosenbrockResidual n x y` is identically zero in `x`, so
`inputJac (rosenbrockResidual n) x (fun _ ↦ 1) = 0`. -/
@[simp] theorem inputJac_rosenbrockResidual_ones_eq_zero (n : ℕ) (x : Fin n → ℝ) :
    inputJac (rosenbrockResidual n) x (fun _ ↦ 1) = 0 := by
  ext i j
  rw [inputJac_apply]
  have heq : (fun x' ↦ rosenbrockResidual n x' (fun _ ↦ 1) i) = fun _ ↦ 0 := by
    ext x'; simp
  rw [heq]
  simp

/-- Along any differentiable implicit branch `yMap` solving `rosenbrockResidual n x (yMap x) = 0`
near `paperRosenbrockParam n` with `yMap (paperRosenbrockParam n) = fun _ ↦ 1`, the total
equilibrium sensitivity vanishes: `coordJacobian yMap (paperRosenbrockParam n) = 0`. -/
theorem coordJacobian_implicitBranch_rosenbrock_paper_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {yMap : (Fin n → ℝ) → (Fin n → ℝ)}
    (hr_ev : ∀ᶠ x' in 𝓝 (paperRosenbrockParam n), rosenbrockResidual n x' (yMap x') = 0)
    (hy0 : yMap (paperRosenbrockParam n) = fun _ ↦ 1)
    (hy_diff : DifferentiableAt ℝ yMap (paperRosenbrockParam n)) :
    coordJacobian yMap (paperRosenbrockParam n) = 0 := by
  have hr_diff : DifferentiableAt ℝ (Function.uncurry (rosenbrockResidual n))
      (paperRosenbrockParam n, yMap (paperRosenbrockParam n)) :=
    (contDiff_uncurry_rosenbrockResidual n).contDiffAt.differentiableAt (by simp)
  have hJ : IsUnit (stateJac (rosenbrockResidual n) (paperRosenbrockParam n)
      (yMap (paperRosenbrockParam n))) := by
    rw [hy0]; exact isUnit_stateJac_rosenbrockResidual_paper hn
  rw [coordJacobian_eq_neg_inv_stateJac_mul_inputJac hr_ev hr_diff hy_diff hJ, hy0,
    inputJac_rosenbrockResidual_ones_eq_zero, Matrix.mul_zero]

/-- Unique solvability and nonvanishing of the reverse-mode adjoint multiplier at
`(paperRosenbrockParam n, fun _ ↦ 1)` for every nonzero output covector `ybar`. -/
theorem existsUnique_isReverseAdjoint_rosenbrock_paper {n : ℕ} (hn : 2 ≤ n)
    (ybar : Fin n → ℝ) :
    (∃! lam : Fin n → ℝ,
      IsReverseAdjoint (rosenbrockResidual n) (paperRosenbrockParam n) (fun _ ↦ 1) ybar lam) ∧
      (ybar ≠ 0 →
        reverseAdjoint (rosenbrockResidual n) (paperRosenbrockParam n) (fun _ ↦ 1) ybar ≠ 0) := by
  have hJ := isUnit_stateJac_rosenbrockResidual_paper hn
  refine ⟨existsUnique_isReverseAdjoint hJ ybar, fun hybar hzero ↦ hybar ?_⟩
  have hrev := isReverseAdjoint_reverseAdjoint hJ ybar
  rw [isReverseAdjoint_iff, hzero, Matrix.mulVec_zero] at hrev
  exact hrev.symm

/-- For `2 ≤ n` and the unit coordinate seed `ybar = Pi.single ⟨n - 1, _⟩ 1`, `reverseAdjoint`
at `(paperRosenbrockParam n, fun _ ↦ 1)` gives the unique nonzero adjoint multiplier. -/
theorem reverseAdjoint_rosenbrock_paper_single_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    let ybar : Fin n → ℝ := Pi.single ⟨n - 1, by omega⟩ 1
    let lam := reverseAdjoint (rosenbrockResidual n) (paperRosenbrockParam n) (fun _ ↦ 1) ybar
    IsReverseAdjoint (rosenbrockResidual n) (paperRosenbrockParam n) (fun _ ↦ 1) ybar lam ∧
      lam ≠ 0 ∧
      (∀ lam', IsReverseAdjoint (rosenbrockResidual n) (paperRosenbrockParam n) (fun _ ↦ 1)
        ybar lam' → lam' = lam) := by
  intro ybar lam
  have hJ := isUnit_stateJac_rosenbrockResidual_paper hn
  have hybar : ybar ≠ 0 := by
    intro h
    have hlast := congr_fun h ⟨n - 1, by omega⟩
    simp [ybar] at hlast
  obtain ⟨⟨lam', hlam', huniq⟩, hne⟩ := existsUnique_isReverseAdjoint_rosenbrock_paper hn ybar
  have hlam_eq : lam = lam' := (huniq lam (isReverseAdjoint_reverseAdjoint hJ ybar))
  refine ⟨isReverseAdjoint_reverseAdjoint hJ ybar, hne hybar, fun lam'' h'' ↦ ?_⟩
  exact (huniq lam'' h'').trans hlam_eq.symm

end BenchmarkAndImplicitBranch

/-! ### 4. General `n = 2` Jacobians and Non-Equilibrium Implicit AD Witness -/

section TwoDimensionalWitness

/-- Explicit input partial Jacobian `∂r/∂x` of `rosenbrockResidual 2` at any `(x, y)`. -/
theorem inputJac_rosenbrockResidual_two (x y : Fin 2 → ℝ) :
    inputJac (rosenbrockResidual 2) x y =
      !![-4 * y 0 * (y 1 - y 0 ^ 2), 0;
         2 * (y 1 - y 0 ^ 2), 0] := by
  have heq0 : (fun x' : Fin 2 → ℝ ↦ rosenbrockResidual 2 x' y 0) =
      fun x' ↦ -4 * x' 0 * y 0 * (y 1 - y 0 ^ 2) - 2 * (1 - y 0) := by
    ext x'; simp
  have heq1 : (fun x' : Fin 2 → ℝ ↦ rosenbrockResidual 2 x' y 1) =
      fun x' ↦ 2 * x' 0 * (y 1 - y 0 ^ 2) := by
    ext x'; have : (1 : Fin 2) = Fin.last 1 := rfl; rw [this, rosenbrockResidual_last]; rfl
  have hf0 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ -4 * x' 0 * y 0 * (y 1 - y 0 ^ 2) - 2 * (1 - y 0))
      ((-4 * y 0 * (y 1 - y 0 ^ 2)) • finProj 0) x := by
    have hmul : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ (-4 * y 0 * (y 1 - y 0 ^ 2)) * x' 0)
        ((-4 * y 0 * (y 1 - y 0 ^ 2)) • finProj 0) x :=
      (finProj 0).hasFDerivAt.const_mul (-4 * y 0 * (y 1 - y 0 ^ 2))
    have hfun : (fun x' : Fin 2 → ℝ ↦ (-4 * y 0 * (y 1 - y 0 ^ 2)) * x' 0 - 2 * (1 - y 0)) =
        fun x' ↦ -4 * x' 0 * y 0 * (y 1 - y 0 ^ 2) - 2 * (1 - y 0) := by
      ext x'; ring
    exact hfun ▸ hmul.sub_const (2 * (1 - y 0))
  have hf1 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ 2 * x' 0 * (y 1 - y 0 ^ 2))
      ((2 * (y 1 - y 0 ^ 2)) • finProj 0) x := by
    have hfun : (fun x' : Fin 2 → ℝ ↦ 2 * (y 1 - y 0 ^ 2) * x' 0) =
        fun x' ↦ 2 * x' 0 * (y 1 - y 0 ^ 2) := by
      ext x'; ring
    exact hfun ▸ (finProj 0).hasFDerivAt.const_mul (2 * (y 1 - y 0 ^ 2))
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    · rw [inputJac_apply]
      first | (rw [heq0, hf0.fderiv]; simp)
            | (rw [heq1, hf1.fderiv]; simp)

/-- Explicit state partial Jacobian `∂r/∂y` of `rosenbrockResidual 2` at any `(x, y)`. -/
theorem stateJac_rosenbrockResidual_two (x y : Fin 2 → ℝ) :
    stateJac (rosenbrockResidual 2) x y =
      !![12 * x 0 * y 0 ^ 2 - 4 * x 0 * y 1 + 2, -4 * x 0 * y 0;
         -4 * x 0 * y 0, 2 * x 0] := by
  have heq0 : (fun y' : Fin 2 → ℝ ↦ rosenbrockResidual 2 x y' 0) =
      fun y' ↦ -4 * x 0 * y' 0 * (y' 1 - y' 0 ^ 2) - 2 * (1 - y' 0) := by
    ext y'; simp
  have heq1 : (fun y' : Fin 2 → ℝ ↦ rosenbrockResidual 2 x y' 1) =
      fun y' ↦ 2 * x 0 * (y' 1 - y' 0 ^ 2) := by
    ext y'; have : (1 : Fin 2) = Fin.last 1 := rfl; rw [this, rosenbrockResidual_last]; rfl
  have hf0 : HasFDerivAt
      (fun y' : Fin 2 → ℝ ↦ -4 * x 0 * y' 0 * (y' 1 - y' 0 ^ 2) - 2 * (1 - y' 0))
      ((12 * x 0 * y 0 ^ 2 - 4 * x 0 * y 1 + 2) • finProj 0 + (-4 * x 0 * y 0) • finProj 1)
      y := by
    have hmul : HasFDerivAt
        (fun y' : Fin 2 → ℝ ↦ (-4 * x 0 * y' 0) * (y' 1 - y' 0 ^ 2))
        ((-4 * x 0 * y 0) • (finProj 1 - (2 * y 0) • finProj 0) +
          (y 1 - y 0 ^ 2) • ((-4 * x 0) • finProj 0)) y :=
      ((finProj 0).hasFDerivAt.const_mul (-4 * x 0)).mul
        ((finProj 1).hasFDerivAt.fun_sub (hasFDerivAt_finProj_sq 0 y))
    have hlin : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ 2 * (1 - y' 0)) ((-2 : ℝ) • finProj 0) y := by
      refine (((hasFDerivAt_const (1 : ℝ) y).fun_sub (finProj 0).hasFDerivAt).const_mul
        2).congr_fderiv ?_
      ext v; simp [smul_eq_mul]
    refine (hmul.fun_sub hlin).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  have hf1 : HasFDerivAt (fun y' : Fin 2 → ℝ ↦ 2 * x 0 * (y' 1 - y' 0 ^ 2))
      ((-4 * x 0 * y 0) • finProj 0 + (2 * x 0) • finProj 1) y := by
    refine (((finProj 1).hasFDerivAt.fun_sub
      (hasFDerivAt_finProj_sq 0 y)).const_mul (2 * x 0)).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    · rw [stateJac_apply]
      first | (rw [heq0, hf0.fderiv]; simp)
            | (rw [heq1, hf1.fderiv]; simp)

/-- Determinant formula for `stateJac (rosenbrockResidual 2) x y` at any `(x, y)`. -/
theorem det_stateJac_rosenbrockResidual_two (x y : Fin 2 → ℝ) :
    (stateJac (rosenbrockResidual 2) x y).det = 4 * x 0 * (2 * x 0 * (y 0 ^ 2 - y 1) + 1) := by
  rw [stateJac_rosenbrockResidual_two, Matrix.det_fin_two]
  simp; ring

/-- Necessary and sufficient invertibility criterion for `stateJac (rosenbrockResidual 2) x y`. -/
theorem isUnit_stateJac_rosenbrockResidual_two_iff (x y : Fin 2 → ℝ) :
    IsUnit (stateJac (rosenbrockResidual 2) x y) ↔
      x 0 ≠ 0 ∧ 2 * x 0 * (y 0 ^ 2 - y 1) + 1 ≠ 0 := by
  rw [isUnit_stateJac_iff_det_ne_zero, det_stateJac_rosenbrockResidual_two]
  simp [mul_eq_zero]

/-- Explicit off-equilibrium evaluation of `inputJac`, `stateJac`, `jvpRhs`,
`forwardAdjointTangent`, `reverseAdjoint`, and `vjpInputGrad` at `x = paperRosenbrockParam 2` and
`y = ![2, 5]`, witnessing nontrivial nonzero values across all forward and reverse implicit AD
passes. -/
theorem exists_nonzero_forward_reverse_rosenbrock_two_offEq :
    let x := paperRosenbrockParam 2
    let y : Fin 2 → ℝ := ![2, 5]
    let xdot : Fin 2 → ℝ := ![1, 0]
    let ybar : Fin 2 → ℝ := ![0, 1]
    IsUnit (stateJac (rosenbrockResidual 2) x y) ∧
      inputJac (rosenbrockResidual 2) x y = !![-8, 0; 2, 0] ∧
      inputJac (rosenbrockResidual 2) x y ≠ 0 ∧
      stateJac (rosenbrockResidual 2) x y = !![2802, -800; -800, 200] ∧
      jvpRhs (rosenbrockResidual 2) x y xdot = ![8, -2] ∧
      jvpRhs (rosenbrockResidual 2) x y xdot ≠ 0 ∧
      forwardAdjointTangent (rosenbrockResidual 2) x y xdot = ![0, -1 / 100] ∧
      forwardAdjointTangent (rosenbrockResidual 2) x y xdot ≠ 0 ∧
      reverseAdjoint (rosenbrockResidual 2) x y ybar = ![-2 / 199, -1401 / 39800] ∧
      reverseAdjoint (rosenbrockResidual 2) x y ybar ≠ 0 ∧
      vjpInputGrad (rosenbrockResidual 2) x y
        (reverseAdjoint (rosenbrockResidual 2) x y ybar) = ![-1 / 100, 0] ∧
      vjpInputGrad (rosenbrockResidual 2) x y
        (reverseAdjoint (rosenbrockResidual 2) x y ybar) ≠ 0 := by
  intro x y xdot ybar
  have hin : inputJac (rosenbrockResidual 2) x y = !![-8, 0; 2, 0] := by
    rw [inputJac_rosenbrockResidual_two]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [x, y, paperRosenbrockParam_apply]
  have hst : stateJac (rosenbrockResidual 2) x y = !![2802, -800; -800, 200] := by
    rw [stateJac_rosenbrockResidual_two]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [x, y, paperRosenbrockParam_apply]
  have hJ : IsUnit (stateJac (rosenbrockResidual 2) x y) := by
    rw [isUnit_stateJac_rosenbrockResidual_two_iff]
    norm_num [x, y, paperRosenbrockParam_apply]
  have hjvp : jvpRhs (rosenbrockResidual 2) x y xdot = ![8, -2] := by
    rw [jvpRhs_def, hin]; ext i; fin_cases i <;> simp [xdot]
  have hfwd : forwardAdjointTangent (rosenbrockResidual 2) x y xdot = ![0, -1 / 100] := by
    symm
    rw [eq_forwardAdjointTangent_iff hJ, isForwardAdjointTangent_iff, hst, hjvp]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hrev : reverseAdjoint (rosenbrockResidual 2) x y ybar = ![-2 / 199, -1401 / 39800] := by
    symm
    rw [eq_reverseAdjoint_iff hJ, isReverseAdjoint_iff, hst]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ybar] <;> norm_num
  have hvjp : vjpInputGrad (rosenbrockResidual 2) x y
      (reverseAdjoint (rosenbrockResidual 2) x y ybar) = ![-1 / 100, 0] := by
    rw [hrev, vjpInputGrad_def, hin]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  refine ⟨hJ, hin, ?_, hst, hjvp, ?_, hfwd, ?_, hrev, ?_, hvjp, ?_⟩
  · intro h; have h00 := congr_fun (congr_fun h 0) 0; rw [hin] at h00; norm_num at h00
  · intro h; have h0 := congr_fun h 0; rw [hjvp] at h0; norm_num at h0
  · intro h; have h1 := congr_fun h 1; rw [hfwd] at h1; norm_num at h1
  · intro h; have h0 := congr_fun h 0; rw [hrev] at h0; norm_num at h0
  · intro h; have h0 := congr_fun h 0; rw [hvjp] at h0; norm_num at h0

end TwoDimensionalWitness

end Papers.arxiv_2306_15243
