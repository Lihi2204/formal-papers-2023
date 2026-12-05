module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zappala, Daniel Levine, Sizhuang
   He, Syed Rizvi, Sacha Levy, David van Dijk, "Operator Learning Meets Numerical Analysis:
   Improving Neural Networks through Iterative Methods", arXiv:2310.01618 (v1),
   https://arxiv.org/abs/2310.01618. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Iterative Methods for Solving Operator Equations

This module formalizes Section 3 (`sec:operator_equations`) and the damped Picard /
Krasnoselskii–Mann iteration schemes (`algo:GNN`, `algo:Transformer`) of Emanuele Zappala,
Daniel Levine, Sizhuang He, Syed Rizvi, Sacha Levy, and David van Dijk, *Operator Learning
Meets Numerical Analysis: Improving Neural Networks through Iterative Methods*
(`arXiv:2310.01618v1`), proved under standard Lean axioms.

Given a normed space or Banach space `X` over `ℝ`, a nonlinear operator `T : X → X`, a scalar
`lam : ℝ`, and an element `f : X`, we study the operator equation `lam • T x + f = x` as the
fixed-point problem for the affine operator `P_lam(x) = lam • T x + f`, together with its
Picard and damped Picard iterative approximations.

## Main declarations

* `Papers.«arxiv-2310.01618».IsOperatorEqnSolution`: solution predicate `lam • T x + f = x`.
* `Papers.«arxiv-2310.01618».affineOperator`: the affine operator `x ↦ lam • T x + f`, together
  with `affineOperator_lipschitzWith`, `affineOperator_lipschitzOnWith`, and
  `affineOperator_contractingWith`.
* `Papers.«arxiv-2310.01618».picardIterate`: Picard iteration `y₀ = f`,
  `y_{n+1} = lam • T y_n + f`, together with `picardIterate_eq_iterate_affineOperator` and step
  bound `picardIterate_sub_succ_norm_le`.
* `Papers.«arxiv-2310.01618».theorem_iteration_method` and
  `Papers.«arxiv-2310.01618».exists_approx_operator_solution`: eventual `ε`-residual bound for
  Picard iterates when `|lam| * k < 1`.
* `Papers.«arxiv-2310.01618».corollary_existence` and
  `Papers.«arxiv-2310.01618».corollary_existence_closedBall`: existence, uniqueness, and
  Picard convergence on a Banach space (globally and on invariant closed balls).
* `Papers.«arxiv-2310.01618».corollary_uniform`: uniform-in-`f` iteration threshold when `T` is
  norm-bounded.
* `Papers.«arxiv-2310.01618».theorem_banach_caccioppoli`,
  `Papers.«arxiv-2310.01618».banach_caccioppoli_rate1_strict`, and
  `Papers.«arxiv-2310.01618».banach_caccioppoli_rate2_strict`: Banach–Caccioppoli fixed-point
  theorem with a priori and a posteriori convergence rate bounds.
* `Papers.«arxiv-2310.01618».dampedFixedPointIterate`,
  `Papers.«arxiv-2310.01618».dampedPicardIterate`, and
  `Papers.«arxiv-2310.01618».dampedPicardIterate_converges`: smoothed / damped Picard iteration
  and convergence to the same unique operator-equation solution for `0 ≤ alpha < 1`.
* `Papers.«arxiv-2310.01618».halfSinOperator` and
  `Papers.«arxiv-2310.01618».halfSinOperator_iteration_sanity`: concrete nonlinear contraction
  witness `x ↦ Real.sin x / 2` on `ℝ` exercising all main convergence theorems.

## Source correspondence

* `eqn:operator_eqn`, `eqn:Fixed_Point` (`main.tex:153-159`, `170`) →
  `IsOperatorEqnSolution`, `affineOperator`, `isOperatorEqnSolution_iff_isFixedPt_affineOperator`
* Picard iteration and step estimate (`main.tex:179-191`) →
  `picardIterate`, `picardIterate_eq_iterate_affineOperator`, `picardIterate_sub_succ_norm_le`,
  `picardIterate_sub_succ_norm_le_of_abs_le_one`
* `thm:iteration_method` (`main.tex:174-177`) →
  `theorem_iteration_method`, `exists_approx_operator_solution`
* `cor:existence` (`main.tex:199-201`) → `corollary_existence`
* `cor:uniform` (`main.tex:208-210`) → `corollary_uniform`
* `thm:Banach_Caccioppoli`, `eqn:BC_rate1`, `eqn:BC_rate2` (`main.tex:221-227`) →
  `theorem_banach_caccioppoli`, `banach_caccioppoli_rate1_strict`,
  `banach_caccioppoli_rate2_strict`
* `algo:GNN` (`main.tex:343-362`) and `algo:Transformer` (`main.tex:731-749`) →
  `dampedFixedPointIterate`, `dampedFixedPointIterate_converges`, `dampedPicardIterate`,
  `dampedPicardIterate_converges`

## Formalization notes

* In `thm:Banach_Caccioppoli` (`eqn:BC_rate1`, `eqn:BC_rate2`, `main.tex:221-227`), the a priori
  and a posteriori error bounds are written with strict `<`, whereas equality holds both when
  initialized at the fixed point `u₀ = u` (`0 = 0`) and on linear contractions `T x = k • x`
  with `u₀ ≠ 0`. Theorem `theorem_banach_caccioppoli` proves the sharp non-strict `≤` bounds,
  and `banach_caccioppoli_rate1_strict` / `banach_caccioppoli_rate2_strict` establish strict `<`
  under strict `k`-contractivity away from the fixed point.
* In the intermediate proof inequality `main.tex:190` for `thm:iteration_method`, iterating from
  `‖y₁ - y₀‖ = |lam| * ‖T(f)‖` (`main.tex:182`) yields the exact bound
  `(|lam| * k) ^ n * (|lam| * ‖T f‖)` (`picardIterate_sub_succ_norm_le`), which reduces to
  `(|lam| * k) ^ n * ‖T f‖` when `|lam| ≤ 1` (`picardIterate_sub_succ_norm_le_of_abs_le_one`);
  `thm:iteration_method`, `cor:existence`, and `cor:uniform` themselves hold unmodified for all
  `lam` satisfying `|lam| * k < 1`.
-/

@[expose] public section

open Filter Function Set
open scoped Topology NNReal

namespace Papers.arxiv_2310_01618

/-! ### Operator equation and affine fixed-point operator -/

section AlgebraicDefs

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Predicate asserting that `x` solves the operator equation `lam • T x + f = x`. -/
def IsOperatorEqnSolution (T : X → X) (lam : ℝ) (f x : X) : Prop :=
  lam • T x + f = x

/-- Unapplied definitional equality for `IsOperatorEqnSolution`. -/
theorem isOperatorEqnSolution_def (T : X → X) (lam : ℝ) (f : X) :
    IsOperatorEqnSolution T lam f = fun x ↦ lam • T x + f = x :=
  rfl

/-- Pointwise characterization of `IsOperatorEqnSolution`. -/
@[simp, grind =]
theorem isOperatorEqnSolution_iff (T : X → X) (lam : ℝ) (f x : X) :
    IsOperatorEqnSolution T lam f x ↔ lam • T x + f = x :=
  Iff.rfl

/-- The affine fixed-point operator `P_lam(x) = lam • T x + f` associated with the operator
equation `lam • T x + f = x`. -/
def affineOperator (T : X → X) (lam : ℝ) (f x : X) : X :=
  lam • T x + f

/-- Unapplied definitional equality for `affineOperator`. -/
theorem affineOperator_def (T : X → X) (lam : ℝ) (f : X) :
    affineOperator T lam f = fun x ↦ lam • T x + f :=
  rfl

/-- Evaluation of `affineOperator` at `x`. -/
@[simp, grind =]
theorem affineOperator_apply (T : X → X) (lam : ℝ) (f x : X) :
    affineOperator T lam f x = lam • T x + f :=
  rfl

/-- A point solves `lam • T x + f = x` if and only if it is a fixed point of
`affineOperator T lam f`. -/
theorem isOperatorEqnSolution_iff_isFixedPt_affineOperator (T : X → X) (lam : ℝ) (f x : X) :
    IsOperatorEqnSolution T lam f x ↔ IsFixedPt (affineOperator T lam f) x :=
  Iff.rfl

/-- Picard iteration `y₀ = f`, `y_{n+1} = lam • T y_n + f` for approximating a fixed point of
`affineOperator T lam f`. -/
def picardIterate (T : X → X) (lam : ℝ) (f : X) : ℕ → X
  | 0 => f
  | n + 1 => lam • T (picardIterate T lam f n) + f

/-- Initial step `y₀ = f` of `picardIterate`. -/
@[simp, grind =]
theorem picardIterate_zero (T : X → X) (lam : ℝ) (f : X) :
    picardIterate T lam f 0 = f :=
  rfl

/-- Recursive step `y_{n+1} = lam • T y_n + f` of `picardIterate`. -/
@[simp, grind =]
theorem picardIterate_succ (T : X → X) (lam : ℝ) (f : X) (n : ℕ) :
    picardIterate T lam f (n + 1) = lam • T (picardIterate T lam f n) + f :=
  rfl

/-- First Picard iterate `y₁ = lam • T f + f`. -/
theorem picardIterate_one (T : X → X) (lam : ℝ) (f : X) :
    picardIterate T lam f 1 = lam • T f + f :=
  rfl

/-- The `n`-th Picard iterate coincides with the `n`-fold iterate of `affineOperator T lam f`
evaluated at `f`. -/
theorem picardIterate_eq_iterate_affineOperator (T : X → X) (lam : ℝ) (f : X) (n : ℕ) :
    picardIterate T lam f n = (affineOperator T lam f)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [picardIterate_succ, Function.iterate_succ_apply', ← ih, affineOperator_apply]

/-- If `s` contains `f` and is forward-invariant under `affineOperator T lam f`, then every
Picard iterate belongs to `s`. -/
theorem picardIterate_mem_of_mapsTo {T : X → X} {lam : ℝ} {f : X} {s : Set X}
    (hf : f ∈ s) (hs : MapsTo (affineOperator T lam f) s s) (n : ℕ) :
    picardIterate T lam f n ∈ s := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    simpa only [picardIterate_succ, ← affineOperator_apply] using hs ih

end AlgebraicDefs

/-! ### Lipschitz, contractivity, and approximate-solution estimates -/

section NormedEstimates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Norm difference identity `‖P_lam(x) - P_lam(y)‖ = |lam| * ‖T x - T y‖` for
`affineOperator`. -/
theorem norm_affineOperator_sub_eq (T : X → X) (lam : ℝ) (f x y : X) :
    ‖affineOperator T lam f x - affineOperator T lam f y‖ = |lam| * ‖T x - T y‖ := by
  rw [affineOperator_apply, affineOperator_apply, add_sub_add_right_eq_sub, ← smul_sub,
    norm_smul, Real.norm_eq_abs]

/-- Norm Lipschitz bound for `affineOperator` when `T` is `k`-Lipschitz in norm. -/
theorem norm_affineOperator_sub_le {T : X → X} {k : ℝ}
    (hT : ∀ x y : X, ‖T x - T y‖ ≤ k * ‖x - y‖) (lam : ℝ) (f x y : X) :
    ‖affineOperator T lam f x - affineOperator T lam f y‖ ≤ |lam| * k * ‖x - y‖ := by
  rw [norm_affineOperator_sub_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hT x y) (abs_nonneg lam)

/-- If `T` is `k`-Lipschitz with `0 ≤ k`, then `affineOperator T lam f` is Lipschitz with
constant `Real.toNNReal (|lam| * k)`. -/
theorem affineOperator_lipschitzWith {T : X → X} {k : ℝ} (hk : 0 ≤ k)
    (hT : ∀ x y : X, ‖T x - T y‖ ≤ k * ‖x - y‖) (lam : ℝ) (f : X) :
    LipschitzWith (Real.toNNReal (|lam| * k)) (affineOperator T lam f) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (mul_nonneg (abs_nonneg lam) hk), dist_eq_norm, dist_eq_norm]
  exact norm_affineOperator_sub_le hT lam f x y

/-- If `T` is `k`-Lipschitz on a subset `s` with `0 ≤ k`, then `affineOperator T lam f` is
Lipschitz on `s` with constant `Real.toNNReal (|lam| * k)`. -/
theorem affineOperator_lipschitzOnWith {T : X → X} {s : Set X} {k : ℝ} (hk : 0 ≤ k)
    (hT : ∀ x ∈ s, ∀ y ∈ s, ‖T x - T y‖ ≤ k * ‖x - y‖) (lam : ℝ) (f : X) :
    LipschitzOnWith (Real.toNNReal (|lam| * k)) (affineOperator T lam f) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ (mul_nonneg (abs_nonneg lam) hk), dist_eq_norm, dist_eq_norm,
    norm_affineOperator_sub_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hT x hx y hy) (abs_nonneg lam)

/-- If `T` is `k`-Lipschitz with `0 ≤ k` and `|lam| * k < 1`, then `affineOperator T lam f` is a
contraction with constant `Real.toNNReal (|lam| * k)`. -/
theorem affineOperator_contractingWith {T : X → X} {k : ℝ} (hk : 0 ≤ k)
    (hT : ∀ x y : X, ‖T x - T y‖ ≤ k * ‖x - y‖) {lam : ℝ} (hlam : |lam| * k < 1) (f : X) :
    ContractingWith (Real.toNNReal (|lam| * k)) (affineOperator T lam f) := by
  refine ⟨?_, affineOperator_lipschitzWith hk hT lam f⟩
  rw [← NNReal.coe_lt_one, Real.coe_toNNReal _ (mul_nonneg (abs_nonneg lam) hk)]
  exact hlam

/-- Norm of the initial Picard displacement `‖y₁ - y₀‖ = |lam| * ‖T f‖`. -/
theorem norm_picardIterate_one_sub_zero (T : X → X) (lam : ℝ) (f : X) :
    ‖picardIterate T lam f 1 - picardIterate T lam f 0‖ = |lam| * ‖T f‖ := by
  rw [picardIterate_one, picardIterate_zero, add_sub_cancel_right, norm_smul, Real.norm_eq_abs]

/-- Geometric step bound `‖y_{n+1} - y_n‖ ≤ (|lam| * k) ^ n * (|lam| * ‖T f‖)` for Picard
iterates of a `k`-Lipschitz operator `T`. -/
theorem picardIterate_sub_succ_norm_le {T : X → X} {k : ℝ} (hk : 0 ≤ k)
    (hT : ∀ x y : X, ‖T x - T y‖ ≤ k * ‖x - y‖) (lam : ℝ) (f : X) (n : ℕ) :
    ‖picardIterate T lam f (n + 1) - picardIterate T lam f n‖ ≤
      (|lam| * k) ^ n * (|lam| * ‖T f‖) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul, norm_picardIterate_one_sub_zero]
  | succ n ih =>
    have hstep :
        ‖picardIterate T lam f (n + 2) - picardIterate T lam f (n + 1)‖ ≤
          (|lam| * k) * ‖picardIterate T lam f (n + 1) - picardIterate T lam f n‖ := by
      simpa only [picardIterate_succ, ← affineOperator_apply] using
        norm_affineOperator_sub_le hT lam f (picardIterate T lam f (n + 1))
          (picardIterate T lam f n)
    calc
      ‖picardIterate T lam f (n + 2) - picardIterate T lam f (n + 1)‖ ≤
          (|lam| * k) * ‖picardIterate T lam f (n + 1) - picardIterate T lam f n‖ := hstep
      _ ≤ (|lam| * k) * ((|lam| * k) ^ n * (|lam| * ‖T f‖)) :=
        mul_le_mul_of_nonneg_left ih (mul_nonneg (abs_nonneg lam) hk)
      _ = (|lam| * k) ^ (n + 1) * (|lam| * ‖T f‖) := by
        rw [pow_succ']
        ring

/-- When `|lam| ≤ 1`, the geometric step bound simplifies to
`‖y_{n+1} - y_n‖ ≤ (|lam| * k) ^ n * ‖T f‖`. -/
theorem picardIterate_sub_succ_norm_le_of_abs_le_one {T : X → X} {k : ℝ} (hk : 0 ≤ k)
    (hT : ∀ x y : X, ‖T x - T y‖ ≤ k * ‖x - y‖) {lam : ℝ} (hlam_le : |lam| ≤ 1)
    (f : X) (n : ℕ) :
    ‖picardIterate T lam f (n + 1) - picardIterate T lam f n‖ ≤ (|lam| * k) ^ n * ‖T f‖ := by
  refine (picardIterate_sub_succ_norm_le hk hT lam f n).trans ?_
  have hpow : 0 ≤ (|lam| * k) ^ n := pow_nonneg (mul_nonneg (abs_nonneg lam) hk) n
  have hmul : |lam| * ‖T f‖ ≤ ‖T f‖ :=
    (mul_le_mul_of_nonneg_right hlam_le (norm_nonneg (T f))).trans_eq (one_mul _)
  exact mul_le_mul_of_nonneg_left hmul hpow

/-- For fixed `ε > 0`, a `k`-Lipschitz operator `T`, scalar `lam` with `|lam| * k < 1`, and any
`f : X`, all sufficiently high Picard iterates achieve residual strictly below `ε`. -/
theorem theorem_iteration_method {T : X → X} {ε k : ℝ} (hε : 0 < ε) (hk : 0 ≤ k)
    (hT : ∀ x y : X, ‖T x - T y‖ ≤ k * ‖x - y‖) {lam : ℝ} (hlam : |lam| * k < 1) (f : X) :
    ∃ ν : ℕ, ∀ n ≥ ν,
      ‖lam • T (picardIterate T lam f n) + f - picardIterate T lam f n‖ < ε := by
  have hpow : Tendsto (fun n : ℕ ↦ (|lam| * k) ^ n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (abs_nonneg lam) hk) hlam
  have hlim : Tendsto (fun n : ℕ ↦ (|lam| * k) ^ n * (|lam| * ‖T f‖)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using hpow.mul_const (|lam| * ‖T f‖)
  obtain ⟨ν, hν⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 ε hε)
  refine ⟨ν, fun n hn ↦ ?_⟩
  rw [← picardIterate_succ]
  exact (picardIterate_sub_succ_norm_le hk hT lam f n).trans_lt (hν n hn)

/-- Under the hypotheses of `theorem_iteration_method`, there exists `y : X` whose operator
equation residual has norm strictly less than `ε`. -/
theorem exists_approx_operator_solution {T : X → X} {ε k : ℝ} (hε : 0 < ε) (hk : 0 ≤ k)
    (hT : ∀ x y : X, ‖T x - T y‖ ≤ k * ‖x - y‖) {lam : ℝ} (hlam : |lam| * k < 1) (f : X) :
    ∃ y : X, ‖lam • T y + f - y‖ < ε := by
  obtain ⟨ν, hν⟩ := theorem_iteration_method hε hk hT hlam f
  exact ⟨picardIterate T lam f ν, hν ν le_rfl⟩

/-- If `T` is `k`-Lipschitz and uniformly norm-bounded (`∃ M, ∀ x, ‖T x‖ ≤ M`), then for fixed
`ε > 0` and `lam` with `|lam| * k < 1`, the Picard iteration threshold `ν` can be chosen
uniformly with respect to `f : X`. -/
theorem corollary_uniform {T : X → X} {ε k : ℝ} (hε : 0 < ε) (hk : 0 ≤ k)
    (hT : ∀ x y : X, ‖T x - T y‖ ≤ k * ‖x - y‖) (hT_bdd : ∃ M : ℝ, ∀ x : X, ‖T x‖ ≤ M)
    {lam : ℝ} (hlam : |lam| * k < 1) :
    ∃ ν : ℕ, ∀ (f : X) (n : ℕ), ν ≤ n →
      ‖lam • T (picardIterate T lam f n) + f - picardIterate T lam f n‖ < ε := by
  obtain ⟨M, hM⟩ := hT_bdd
  have hpow : Tendsto (fun n : ℕ ↦ (|lam| * k) ^ n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (abs_nonneg lam) hk) hlam
  have hlim : Tendsto (fun n : ℕ ↦ (|lam| * k) ^ n * (|lam| * M)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using hpow.mul_const (|lam| * M)
  obtain ⟨ν, hν⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 ε hε)
  refine ⟨ν, fun f n hn ↦ ?_⟩
  rw [← picardIterate_succ]
  have hstep := picardIterate_sub_succ_norm_le hk hT lam f n
  have hbound : (|lam| * k) ^ n * (|lam| * ‖T f‖) ≤ (|lam| * k) ^ n * (|lam| * M) := by
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hM f) (abs_nonneg lam))
      (pow_nonneg (mul_nonneg (abs_nonneg lam) hk) n)
  exact (hstep.trans hbound).trans_lt (hν n hn)

/-- If `0 ≤ k`, `0 ≤ r`, `T 0 = 0`, `T` is `k`-Lipschitz on `Metric.closedBall 0 r`, and
`‖f‖ ≤ (1 - |lam| * k) * r`, then `affineOperator T lam f` maps `Metric.closedBall 0 r` into
itself. -/
theorem mapsTo_affineOperator_closedBall {T : X → X} {k r : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r)
    (hT0 : T 0 = 0)
    (hT : ∀ x ∈ Metric.closedBall (0 : X) r, ∀ y ∈ Metric.closedBall (0 : X) r,
      ‖T x - T y‖ ≤ k * ‖x - y‖)
    {lam : ℝ} {f : X} (hf : ‖f‖ ≤ (1 - |lam| * k) * r) :
    MapsTo (affineOperator T lam f) (Metric.closedBall (0 : X) r)
      (Metric.closedBall (0 : X) r) := by
  have h0 : (0 : X) ∈ Metric.closedBall (0 : X) r := Metric.mem_closedBall_self hr
  intro x hx
  have hTx : ‖T x‖ ≤ k * ‖x‖ := by
    simpa only [hT0, sub_zero] using hT x hx 0 h0
  have hx_norm : ‖x‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖affineOperator T lam f x‖ = ‖lam • T x + f‖ := rfl
    _ ≤ ‖lam • T x‖ + ‖f‖ := norm_add_le _ _
    _ = |lam| * ‖T x‖ + ‖f‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |lam| * (k * ‖x‖) + (1 - |lam| * k) * r :=
      add_le_add (mul_le_mul_of_nonneg_left hTx (abs_nonneg lam)) hf
    _ = |lam| * k * ‖x‖ + (1 - |lam| * k) * r := by ring
    _ ≤ |lam| * k * r + (1 - |lam| * k) * r :=
      add_le_add (mul_le_mul_of_nonneg_left hx_norm (mul_nonneg (abs_nonneg lam) hk)) le_rfl
    _ = r := by ring

end NormedEstimates

/-! ### Existence, uniqueness, Banach–Caccioppoli rates, and damped Picard iteration -/

section BanachExistence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- On a Banach space `X`, if `T` is `k`-Lipschitz with `0 ≤ k` and `|lam| * k < 1`, then the
operator equation `lam • T x + f = x` admits a unique solution `x` and `picardIterate T lam f`
converges to `x`. -/
theorem corollary_existence {T : X → X} {k : ℝ} (hk : 0 ≤ k)
    (hT : ∀ x y : X, ‖T x - T y‖ ≤ k * ‖x - y‖) {lam : ℝ} (hlam : |lam| * k < 1) (f : X) :
    (∃! x : X, IsOperatorEqnSolution T lam f x) ∧
      ∀ x : X, IsOperatorEqnSolution T lam f x →
        Tendsto (picardIterate T lam f) atTop (𝓝 x) := by
  have hP := affineOperator_contractingWith hk hT hlam f
  let xStar := hP.fixedPoint (affineOperator T lam f)
  have hxStar : IsOperatorEqnSolution T lam f xStar := hP.fixedPoint_isFixedPt
  have huniq : ∀ y : X, IsOperatorEqnSolution T lam f y → y = xStar :=
    fun _ hy ↦ hP.fixedPoint_unique hy
  refine ⟨⟨xStar, hxStar, huniq⟩, fun x hx ↦ ?_⟩
  rw [huniq x hx]
  have hconv := hP.tendsto_iterate_fixedPoint f
  simpa only [← picardIterate_eq_iterate_affineOperator] using hconv

/-- Local existence, uniqueness, and Picard convergence on a closed forward-invariant subset `s`
of a Banach space `X`. -/
theorem corollary_existence_on_isClosed {T : X → X} {s : Set X} (hs_closed : IsClosed s)
    {k : ℝ} (hk : 0 ≤ k) (hT : ∀ x ∈ s, ∀ y ∈ s, ‖T x - T y‖ ≤ k * ‖x - y‖)
    {lam : ℝ} (hlam : |lam| * k < 1) {f : X} (hf : f ∈ s)
    (hmaps : MapsTo (affineOperator T lam f) s s) :
    ∃ x ∈ s, IsOperatorEqnSolution T lam f x ∧
      Tendsto (picardIterate T lam f) atTop (𝓝 x) ∧
      ∀ y ∈ s, IsOperatorEqnSolution T lam f y → y = x := by
  have hsc : IsComplete s := hs_closed.isComplete
  have hlip := affineOperator_lipschitzOnWith hk hT lam f
  have hK : Real.toNNReal (|lam| * k) < 1 := by
    rw [← NNReal.coe_lt_one, Real.coe_toNNReal _ (mul_nonneg (abs_nonneg lam) hk)]
    exact hlam
  have hcontr : ContractingWith (Real.toNNReal (|lam| * k))
      (hmaps.restrict (affineOperator T lam f) s s) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    exact hlip.dist_le_mul x.1 x.2 y.1 y.2
  obtain ⟨x, hxs, hfp, hconv, _⟩ :=
    hcontr.exists_fixedPoint' hsc hmaps hf (edist_ne_top f _)
  refine ⟨x, hxs, hfp, ?_, fun y hys hy ↦ ?_⟩
  · simpa only [← picardIterate_eq_iterate_affineOperator] using hconv
  · have hx_sub : IsFixedPt (hmaps.restrict (affineOperator T lam f) s s) ⟨x, hxs⟩ :=
      Subtype.ext hfp
    have hy_sub : IsFixedPt (hmaps.restrict (affineOperator T lam f) s s) ⟨y, hys⟩ :=
      Subtype.ext hy
    exact congrArg Subtype.val (hcontr.fixedPoint_unique' hy_sub hx_sub)

/-- Local existence, uniqueness, and Picard convergence on `Metric.closedBall 0 r` when
`T 0 = 0`, `T` is `k`-Lipschitz on the closed ball with `|lam| * k < 1`, and
`‖f‖ ≤ (1 - |lam| * k) * r`. -/
theorem corollary_existence_closedBall {T : X → X} {k r : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r)
    (hT0 : T 0 = 0)
    (hT : ∀ x ∈ Metric.closedBall (0 : X) r, ∀ y ∈ Metric.closedBall (0 : X) r,
      ‖T x - T y‖ ≤ k * ‖x - y‖)
    {lam : ℝ} (hlam : |lam| * k < 1) {f : X} (hf : ‖f‖ ≤ (1 - |lam| * k) * r) :
    ∃ x ∈ Metric.closedBall (0 : X) r, IsOperatorEqnSolution T lam f x ∧
      Tendsto (picardIterate T lam f) atTop (𝓝 x) ∧
      ∀ y ∈ Metric.closedBall (0 : X) r, IsOperatorEqnSolution T lam f y → y = x := by
  have hf_mem : f ∈ Metric.closedBall (0 : X) r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmul : |lam| * k * r ≥ 0 := mul_nonneg (mul_nonneg (abs_nonneg lam) hk) hr
    linarith
  exact corollary_existence_on_isClosed Metric.isClosed_closedBall hk hT hlam hf_mem
    (mapsTo_affineOperator_closedBall hk hr hT0 hT hf)

end BanachExistence

/-! ### Banach–Caccioppoli fixed-point theorem and strict rate refinements -/

section BanachCaccioppoli

variable {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]

/-- Banach–Caccioppoli fixed-point theorem on a Banach space `X`: a `k`-contractive self-map
`T : X → X` with `0 < k < 1` admits a unique fixed point `u`, and for every initialization
`u₀ : X` the iterates `T^[n] u₀` converge to `u` with a priori rate
`‖T^[n] u₀ - u‖ ≤ k ^ n / (1 - k) * ‖u₀ - T^[1] u₀‖` and a posteriori rate
`‖T^[n] u₀ - u‖ ≤ k / (1 - k) * ‖T^[n - 1] u₀ - T^[n] u₀‖` for `1 ≤ n`. -/
theorem theorem_banach_caccioppoli {T : X → X} {k : ℝ} (hk_pos : 0 < k) (hk_lt : k < 1)
    (hT : ∀ x y : X, ‖T x - T y‖ ≤ k * ‖x - y‖) :
    (∃! u : X, T u = u) ∧
      ∀ u u₀ : X, T u = u →
        Tendsto (fun n ↦ T^[n] u₀) atTop (𝓝 u) ∧
        (∀ n : ℕ, ‖T^[n] u₀ - u‖ ≤ k ^ n / (1 - k) * ‖u₀ - T^[1] u₀‖) ∧
        (∀ n : ℕ, 1 ≤ n → ‖T^[n] u₀ - u‖ ≤ k / (1 - k) * ‖T^[n - 1] u₀ - T^[n] u₀‖) := by
  let K : ℝ≥0 := Real.toNNReal k
  have hK_coe : (K : ℝ) = k := Real.coe_toNNReal k hk_pos.le
  have hK_lt : K < 1 := by
    rw [← NNReal.coe_lt_one, hK_coe]
    exact hk_lt
  have hlip : LipschitzWith K T := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa only [dist_eq_norm, hK_coe] using hT x y
  have hC : ContractingWith K T := ⟨hK_lt, hlip⟩
  let uStar := hC.fixedPoint T
  have huStar : T uStar = uStar := hC.fixedPoint_isFixedPt
  have huniq : ∀ y : X, T y = y → y = uStar := fun _ hy ↦ hC.fixedPoint_unique hy
  refine ⟨⟨uStar, huStar, huniq⟩, fun u u₀ hu ↦ ?_⟩
  rw [huniq u hu]
  refine ⟨hC.tendsto_iterate_fixedPoint u₀, fun n ↦ ?_, fun n hn ↦ ?_⟩
  · have hap := hC.apriori_dist_iterate_fixedPoint_le u₀ n
    rw [dist_eq_norm, dist_eq_norm, hK_coe] at hap
    refine hap.trans_eq ?_
    rw [Function.iterate_one]
    ring
  · have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    have h_iter : T (T^[n - 1] u₀) = T^[n] u₀ := by
      rw [← Function.iterate_succ_apply' T (n - 1) u₀, Nat.succ_eq_add_one, hn_eq]
    have hdist := hC.dist_fixedPoint_le (T^[n - 1] u₀)
    rw [dist_eq_norm, dist_eq_norm, hK_coe, h_iter] at hdist
    calc
      ‖T^[n] u₀ - uStar‖ = ‖T (T^[n - 1] u₀) - T uStar‖ := by rw [h_iter, huStar]
      _ ≤ k * ‖T^[n - 1] u₀ - uStar‖ := hT _ _
      _ ≤ k * (‖T^[n - 1] u₀ - T^[n] u₀‖ / (1 - k)) :=
        mul_le_mul_of_nonneg_left hdist hk_pos.le
      _ = k / (1 - k) * ‖T^[n - 1] u₀ - T^[n] u₀‖ := by ring

end BanachCaccioppoli

section BanachCaccioppoliStrict

variable {X : Type*} [NormedAddCommGroup X]

private lemma strict_dist_fixedPoint_lt {T : X → X} {k : ℝ} (hk_lt : k < 1)
    (hT_strict : ∀ x y : X, x ≠ y → ‖T x - T y‖ < k * ‖x - y‖)
    {w u : X} (hu : T u = u) (hw : w ≠ u) :
    ‖w - u‖ < 1 / (1 - k) * ‖w - T w‖ := by
  have hTw : ‖T w - u‖ < k * ‖w - u‖ := by
    calc
      ‖T w - u‖ = ‖T w - T u‖ := by rw [hu]
      _ < k * ‖w - u‖ := hT_strict w u hw
  have htri : ‖w - u‖ < ‖w - T w‖ + k * ‖w - u‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub w (T w) u, hTw]
  have h1k : 0 < 1 - k := sub_pos.mpr hk_lt
  rw [one_div, inv_mul_eq_div, lt_div_iff₀ h1k]
  linarith

private lemma norm_iterate_sub_succ_le {T : X → X} {k : ℝ} (hk_nonneg : 0 ≤ k)
    (hT : ∀ x y : X, ‖T x - T y‖ ≤ k * ‖x - y‖) (u₀ : X) (n : ℕ) :
    ‖T^[n] u₀ - T^[n + 1] u₀‖ ≤ k ^ n * ‖u₀ - T u₀‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' T (n + 1)]
    calc
      ‖T (T^[n] u₀) - T (T^[n + 1] u₀)‖ ≤ k * ‖T^[n] u₀ - T^[n + 1] u₀‖ := hT _ _
      _ ≤ k * (k ^ n * ‖u₀ - T u₀‖) := mul_le_mul_of_nonneg_left ih hk_nonneg
      _ = k ^ (n + 1) * ‖u₀ - T u₀‖ := by
        rw [pow_succ']
        ring

/-- Strict a priori Banach–Caccioppoli convergence rate: when `0 < k < 1`, `T` is strictly
`k`-contractive (`∀ x ≠ y, ‖T x - T y‖ < k * ‖x - y‖`), `T u = u`, and `u₀ ≠ u`, we have
`‖T^[n] u₀ - u‖ < k ^ n / (1 - k) * ‖u₀ - T^[1] u₀‖` for every `n : ℕ`. -/
theorem banach_caccioppoli_rate1_strict {T : X → X} {k : ℝ} (hk_pos : 0 < k) (hk_lt : k < 1)
    (hT_strict : ∀ x y : X, x ≠ y → ‖T x - T y‖ < k * ‖x - y‖)
    {u u₀ : X} (hu : T u = u) (hu₀ : u₀ ≠ u) (n : ℕ) :
    ‖T^[n] u₀ - u‖ < k ^ n / (1 - k) * ‖u₀ - T^[1] u₀‖ := by
  have hT : ∀ x y : X, ‖T x - T y‖ ≤ k * ‖x - y‖ := fun x y ↦ by
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · exact (hT_strict x y hxy).le
  have h1k : 0 < 1 - k := sub_pos.mpr hk_lt
  have hu₀_step_pos : 0 < ‖u₀ - T u₀‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    have hlt : ‖u₀ - u‖ < k * ‖u₀ - u‖ := by
      calc
        ‖u₀ - u‖ = ‖T u₀ - T u‖ := by rw [← heq, hu]
        _ < k * ‖u₀ - u‖ := hT_strict u₀ u hu₀
    have hpos : 0 < ‖u₀ - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu₀)
    nlinarith
  rcases eq_or_ne (T^[n] u₀) u with h_eq | h_ne
  · rw [h_eq, sub_self, norm_zero, Function.iterate_one]
    exact mul_pos (div_pos (pow_pos hk_pos n) h1k) hu₀_step_pos
  · have hlt := strict_dist_fixedPoint_lt hk_lt hT_strict hu h_ne
    have h_iter : T (T^[n] u₀) = T^[n + 1] u₀ := (Function.iterate_succ_apply' T n u₀).symm
    rw [h_iter] at hlt
    have hgeom := norm_iterate_sub_succ_le hk_pos.le hT u₀ n
    calc
      ‖T^[n] u₀ - u‖ < 1 / (1 - k) * ‖T^[n] u₀ - T^[n + 1] u₀‖ := hlt
      _ ≤ 1 / (1 - k) * (k ^ n * ‖u₀ - T u₀‖) :=
        mul_le_mul_of_nonneg_left hgeom (one_div_nonneg.mpr h1k.le)
      _ = k ^ n / (1 - k) * ‖u₀ - T^[1] u₀‖ := by
        rw [Function.iterate_one]
        ring

/-- Strict a posteriori Banach–Caccioppoli convergence rate: when `0 < k < 1`, `T` is strictly
`k`-contractive (`∀ x ≠ y, ‖T x - T y‖ < k * ‖x - y‖`), `T u = u`, `1 ≤ n`, and
`T^[n - 1] u₀ ≠ u`, we have
`‖T^[n] u₀ - u‖ < k / (1 - k) * ‖T^[n - 1] u₀ - T^[n] u₀‖`. -/
theorem banach_caccioppoli_rate2_strict {T : X → X} {k : ℝ} (hk_pos : 0 < k) (hk_lt : k < 1)
    (hT_strict : ∀ x y : X, x ≠ y → ‖T x - T y‖ < k * ‖x - y‖)
    {u u₀ : X} (hu : T u = u) {n : ℕ} (hn : 1 ≤ n) (hne : T^[n - 1] u₀ ≠ u) :
    ‖T^[n] u₀ - u‖ < k / (1 - k) * ‖T^[n - 1] u₀ - T^[n] u₀‖ := by
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have h_iter : T (T^[n - 1] u₀) = T^[n] u₀ := by
    rw [← Function.iterate_succ_apply' T (n - 1) u₀, Nat.succ_eq_add_one, hn_eq]
  have hstep1 : ‖T (T^[n - 1] u₀) - u‖ < k * ‖T^[n - 1] u₀ - u‖ := by
    calc
      ‖T (T^[n - 1] u₀) - u‖ = ‖T (T^[n - 1] u₀) - T u‖ := by rw [hu]
      _ < k * ‖T^[n - 1] u₀ - u‖ := hT_strict _ _ hne
  have hstep2 : ‖T^[n - 1] u₀ - u‖ < 1 / (1 - k) * ‖T^[n - 1] u₀ - T (T^[n - 1] u₀)‖ :=
    strict_dist_fixedPoint_lt hk_lt hT_strict hu hne
  calc
    ‖T^[n] u₀ - u‖ = ‖T (T^[n - 1] u₀) - u‖ := by rw [h_iter]
    _ < k * ‖T^[n - 1] u₀ - u‖ := hstep1
    _ < k * (1 / (1 - k) * ‖T^[n - 1] u₀ - T (T^[n - 1] u₀)‖) :=
      mul_lt_mul_of_pos_left hstep2 hk_pos
    _ = k / (1 - k) * ‖T^[n - 1] u₀ - T^[n] u₀‖ := by
      rw [h_iter]
      ring

end BanachCaccioppoliStrict

/-! ### Damped / smoothed Picard iteration -/

section DampedIteration

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Smoothed fixed-point operator `x ↦ alpha • x + (1 - alpha) • S x`. -/
def dampedOperator (S : X → X) (alpha : ℝ) (x : X) : X :=
  alpha • x + (1 - alpha) • S x

/-- Unapplied definitional equality for `dampedOperator`. -/
theorem dampedOperator_def (S : X → X) (alpha : ℝ) :
    dampedOperator S alpha = fun x ↦ alpha • x + (1 - alpha) • S x :=
  rfl

/-- Evaluation of `dampedOperator` at `x`. -/
@[simp, grind =]
theorem dampedOperator_apply (S : X → X) (alpha : ℝ) (x : X) :
    dampedOperator S alpha x = alpha • x + (1 - alpha) • S x :=
  rfl

/-- When `alpha ≠ 1`, `dampedOperator S alpha` has the exact same fixed points as `S`. -/
theorem isFixedPt_dampedOperator_iff {S : X → X} {alpha : ℝ} (halpha : alpha ≠ 1) (x : X) :
    IsFixedPt (dampedOperator S alpha) x ↔ IsFixedPt S x := by
  constructor
  · intro hx
    have hxeq : alpha • x + (1 - alpha) • S x = x := hx.eq
    have hsub : (1 - alpha) • S x = (1 - alpha) • x := by
      calc
        (1 - alpha) • S x = (alpha • x + (1 - alpha) • S x) - alpha • x := by
          rw [add_sub_cancel_left]
        _ = x - alpha • x := by rw [hxeq]
        _ = (1 : ℝ) • x - alpha • x := by rw [one_smul]
        _ = (1 - alpha) • x := by rw [sub_smul]
    exact smul_right_injective X (sub_ne_zero.mpr halpha.symm) hsub
  · intro hx
    change alpha • x + (1 - alpha) • S x = x
    rw [hx.eq, ← add_smul, add_sub_cancel, one_smul]

/-- If `S` is `c`-contractive (`0 ≤ c < 1`) and `0 ≤ alpha < 1`, then `dampedOperator S alpha`
is contractive with constant `Real.toNNReal (alpha + (1 - alpha) * c)`. -/
theorem dampedOperator_contractingWith {S : X → X} {c alpha : ℝ} (hc_nonneg : 0 ≤ c)
    (hc_lt : c < 1) (hS : ∀ x y : X, ‖S x - S y‖ ≤ c * ‖x - y‖)
    (halpha_nonneg : 0 ≤ alpha) (halpha_lt : alpha < 1) :
    ContractingWith (Real.toNNReal (alpha + (1 - alpha) * c)) (dampedOperator S alpha) := by
  have h1a_pos : 0 < 1 - alpha := sub_pos.mpr halpha_lt
  have hconst_nonneg : 0 ≤ alpha + (1 - alpha) * c :=
    add_nonneg halpha_nonneg (mul_nonneg h1a_pos.le hc_nonneg)
  have hconst_lt : alpha + (1 - alpha) * c < 1 := by
    have hmul : (1 - alpha) * c < (1 - alpha) * 1 := mul_lt_mul_of_pos_left hc_lt h1a_pos
    linarith
  refine ⟨?_, LipschitzWith.of_dist_le' fun x y ↦ ?_⟩
  · rw [← NNReal.coe_lt_one, Real.coe_toNNReal _ hconst_nonneg]
    exact hconst_lt
  · rw [dist_eq_norm, dist_eq_norm, dampedOperator_apply, dampedOperator_apply]
    have hsplit :
        (alpha • x + (1 - alpha) • S x) - (alpha • y + (1 - alpha) • S y) =
          alpha • (x - y) + (1 - alpha) • (S x - S y) := by
      rw [smul_sub, smul_sub, add_sub_add_comm]
    rw [hsplit]
    calc
      ‖alpha • (x - y) + (1 - alpha) • (S x - S y)‖ ≤
          ‖alpha • (x - y)‖ + ‖(1 - alpha) • (S x - S y)‖ := norm_add_le _ _
      _ = alpha * ‖x - y‖ + (1 - alpha) * ‖S x - S y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg halpha_nonneg, abs_of_nonneg h1a_pos.le]
      _ ≤ alpha * ‖x - y‖ + (1 - alpha) * (c * ‖x - y‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hS x y) h1a_pos.le)
      _ = (alpha + (1 - alpha) * c) * ‖x - y‖ := by ring

/-- Damped fixed-point iteration `x₀` at `0` and `x_{n+1} = alpha • x_n + (1 - alpha) • S x_n`. -/
def dampedFixedPointIterate (S : X → X) (alpha : ℝ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 => alpha • dampedFixedPointIterate S alpha x₀ n +
      (1 - alpha) • S (dampedFixedPointIterate S alpha x₀ n)

/-- Initial step of `dampedFixedPointIterate`. -/
@[simp, grind =]
theorem dampedFixedPointIterate_zero (S : X → X) (alpha : ℝ) (x₀ : X) :
    dampedFixedPointIterate S alpha x₀ 0 = x₀ :=
  rfl

/-- Recursive step of `dampedFixedPointIterate`. -/
@[simp, grind =]
theorem dampedFixedPointIterate_succ (S : X → X) (alpha : ℝ) (x₀ : X) (n : ℕ) :
    dampedFixedPointIterate S alpha x₀ (n + 1) =
      alpha • dampedFixedPointIterate S alpha x₀ n +
        (1 - alpha) • S (dampedFixedPointIterate S alpha x₀ n) :=
  rfl

/-- `dampedFixedPointIterate` coincides with iteration of `dampedOperator S alpha`. -/
theorem dampedFixedPointIterate_eq_iterate (S : X → X) (alpha : ℝ) (x₀ : X) (n : ℕ) :
    dampedFixedPointIterate S alpha x₀ n = (dampedOperator S alpha)^[n] x₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dampedFixedPointIterate_succ, Function.iterate_succ_apply', ← ih, dampedOperator_apply]

/-- Damped Picard iteration `x₀ = f` and
`x_{n+1} = alpha • x_n + (1 - alpha) • (lam • T x_n + f)` for solving `lam • T x + f = x` with
smoothing parameter `alpha`. -/
def dampedPicardIterate (T : X → X) (lam alpha : ℝ) (f : X) : ℕ → X
  | 0 => f
  | n + 1 => alpha • dampedPicardIterate T lam alpha f n +
      (1 - alpha) • (lam • T (dampedPicardIterate T lam alpha f n) + f)

/-- Initial step `x₀ = f` of `dampedPicardIterate`. -/
@[simp, grind =]
theorem dampedPicardIterate_zero (T : X → X) (lam alpha : ℝ) (f : X) :
    dampedPicardIterate T lam alpha f 0 = f :=
  rfl

/-- Recursive step `x_{n+1} = alpha • x_n + (1 - alpha) • (lam • T x_n + f)` of
`dampedPicardIterate`. -/
@[simp, grind =]
theorem dampedPicardIterate_succ (T : X → X) (lam alpha : ℝ) (f : X) (n : ℕ) :
    dampedPicardIterate T lam alpha f (n + 1) =
      alpha • dampedPicardIterate T lam alpha f n +
        (1 - alpha) • (lam • T (dampedPicardIterate T lam alpha f n) + f) :=
  rfl

/-- At `alpha = 0`, `dampedPicardIterate` reduces to `picardIterate`. -/
@[simp]
theorem dampedPicardIterate_zero_alpha (T : X → X) (lam : ℝ) (f : X) (n : ℕ) :
    dampedPicardIterate T lam 0 f n = picardIterate T lam f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dampedPicardIterate_succ, zero_smul, zero_add, sub_zero, one_smul, ih, picardIterate_succ]

/-- `dampedPicardIterate` coincides with `dampedFixedPointIterate` applied to
`affineOperator T lam f`. -/
theorem dampedPicardIterate_eq_dampedFixedPointIterate (T : X → X) (lam alpha : ℝ) (f : X)
    (n : ℕ) :
    dampedPicardIterate T lam alpha f n =
      dampedFixedPointIterate (affineOperator T lam f) alpha f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dampedPicardIterate_succ, dampedFixedPointIterate_succ, ih, affineOperator_apply]

end DampedIteration

section DampedConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- On a Banach space `X`, if `S : X → X` satisfies `‖S x - S y‖ ≤ c * ‖x - y‖` with
`0 ≤ c < 1` and `0 ≤ alpha < 1`, then `dampedFixedPointIterate S alpha x₀` converges to the
unique fixed point of `S` from every initialization `x₀ : X`. -/
theorem dampedFixedPointIterate_converges {S : X → X} {c alpha : ℝ} (hc_nonneg : 0 ≤ c)
    (hc_lt : c < 1) (hS : ∀ x y : X, ‖S x - S y‖ ≤ c * ‖x - y‖)
    (halpha_nonneg : 0 ≤ alpha) (halpha_lt : alpha < 1) (x₀ : X) :
    (∃! u : X, S u = u) ∧
      ∀ u : X, S u = u → Tendsto (dampedFixedPointIterate S alpha x₀) atTop (𝓝 u) := by
  have hQ := dampedOperator_contractingWith hc_nonneg hc_lt hS halpha_nonneg halpha_lt
  let uStar := hQ.fixedPoint (dampedOperator S alpha)
  have huStar_Q : IsFixedPt (dampedOperator S alpha) uStar := hQ.fixedPoint_isFixedPt
  have huStar : S uStar = uStar :=
    (isFixedPt_dampedOperator_iff halpha_lt.ne uStar).mp huStar_Q
  have huniq : ∀ y : X, S y = y → y = uStar := fun y hy ↦
    hQ.fixedPoint_unique ((isFixedPt_dampedOperator_iff halpha_lt.ne y).mpr hy)
  refine ⟨⟨uStar, huStar, huniq⟩, fun u hu ↦ ?_⟩
  rw [huniq u hu]
  simpa only [← dampedFixedPointIterate_eq_iterate] using hQ.tendsto_iterate_fixedPoint x₀

/-- On a Banach space `X`, when `0 ≤ k`, `∀ x y, ‖T x - T y‖ ≤ k * ‖x - y‖`, `0 ≤ alpha < 1`,
and `|lam| * k < 1`, the damped Picard iterates `dampedPicardIterate T lam alpha f` converge to
the unique solution of `IsOperatorEqnSolution T lam f x`. -/
theorem dampedPicardIterate_converges {T : X → X} {k : ℝ} (hk : 0 ≤ k)
    (hT : ∀ x y : X, ‖T x - T y‖ ≤ k * ‖x - y‖) {lam alpha : ℝ}
    (halpha_nonneg : 0 ≤ alpha) (halpha_lt : alpha < 1) (hlam : |lam| * k < 1) (f : X) :
    (∃! x : X, IsOperatorEqnSolution T lam f x) ∧
      ∀ x : X, IsOperatorEqnSolution T lam f x →
        Tendsto (dampedPicardIterate T lam alpha f) atTop (𝓝 x) := by
  have hconv := dampedFixedPointIterate_converges
    (mul_nonneg (abs_nonneg lam) hk) hlam (norm_affineOperator_sub_le hT lam f)
    halpha_nonneg halpha_lt f
  refine ⟨hconv.1, fun x hx ↦ ?_⟩
  rw [funext (dampedPicardIterate_eq_dampedFixedPointIterate T lam alpha f)]
  exact hconv.2 x hx

end DampedConvergence

/-! ### Concrete nonlinear contraction sanity check on `ℝ` -/

/-- Concrete bounded nonlinear contraction `x ↦ Real.sin x / 2` on `ℝ`. -/
noncomputable def halfSinOperator (x : ℝ) : ℝ :=
  Real.sin x / 2

/-- Unapplied definitional equality for `halfSinOperator`. -/
theorem halfSinOperator_def : halfSinOperator = fun x ↦ Real.sin x / 2 :=
  rfl

/-- Evaluation of `halfSinOperator` at `x`. -/
@[simp, grind =]
theorem halfSinOperator_apply (x : ℝ) : halfSinOperator x = Real.sin x / 2 :=
  rfl

/-- `halfSinOperator` is genuinely nonlinear (`halfSinOperator (π / 2 + π / 2) ≠
halfSinOperator (π / 2) + halfSinOperator (π / 2)`). -/
theorem halfSinOperator_not_additive :
    ∃ x y : ℝ, halfSinOperator (x + y) ≠ halfSinOperator x + halfSinOperator y := by
  refine ⟨Real.pi / 2, Real.pi / 2, ?_⟩
  rw [halfSinOperator_apply, halfSinOperator_apply, add_halves, Real.sin_pi, Real.sin_pi_div_two]
  norm_num

/-- `halfSinOperator` is `(1 / 2)`-Lipschitz on `ℝ`. -/
theorem halfSinOperator_norm_sub_le (x y : ℝ) :
    ‖halfSinOperator x - halfSinOperator y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
  rw [halfSinOperator_apply, halfSinOperator_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    ← sub_div, abs_div, Nat.abs_ofNat]
  linarith [Real.abs_sin_sub_sin_le x y]

/-- `halfSinOperator` is uniformly bounded by `1 / 2` on `ℝ`. -/
theorem halfSinOperator_norm_le (x : ℝ) : ‖halfSinOperator x‖ ≤ 1 / 2 := by
  rw [halfSinOperator_apply, Real.norm_eq_abs, abs_div, Nat.abs_ofNat]
  linarith [Real.abs_sin_le_one x]

/-- Intended-domain verification on the bounded nonlinear contraction `halfSinOperator` on `ℝ`,
simultaneously witnessing unique solvability, Picard and damped Picard convergence, uniform-in-`f`
residual bounds, and strict Banach–Caccioppoli convergence rates. -/
theorem halfSinOperator_iteration_sanity (f : ℝ) :
    (∃! x : ℝ, IsOperatorEqnSolution halfSinOperator 1 f x) ∧
    (∀ x : ℝ, IsOperatorEqnSolution halfSinOperator 1 f x →
      Tendsto (picardIterate halfSinOperator 1 f) atTop (𝓝 x) ∧
      Tendsto (dampedPicardIterate halfSinOperator 1 (1 / 3) f) atTop (𝓝 x)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ ν : ℕ, ∀ (g : ℝ) (n : ℕ), ν ≤ n →
      ‖(1 : ℝ) • halfSinOperator (picardIterate halfSinOperator 1 g n) + g -
        picardIterate halfSinOperator 1 g n‖ < ε) ∧
    (∀ n : ℕ, ‖halfSinOperator^[n] 1 - 0‖ <
      (3 / 4 : ℝ) ^ n / (1 - 3 / 4) * ‖(1 : ℝ) - halfSinOperator^[1] 1‖) := by
  have hk : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hlam : |(1 : ℝ)| * (1 / 2 : ℝ) < 1 := by norm_num
  have hex := corollary_existence hk halfSinOperator_norm_sub_le hlam f
  have hdamp := dampedPicardIterate_converges hk halfSinOperator_norm_sub_le
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) hlam f
  refine ⟨hex.1, fun x hx ↦ ⟨hex.2 x hx, hdamp.2 x hx⟩, fun ε hε ↦ ?_, fun n ↦ ?_⟩
  · exact corollary_uniform hε hk halfSinOperator_norm_sub_le ⟨1 / 2, halfSinOperator_norm_le⟩ hlam
  · refine banach_caccioppoli_rate1_strict (by norm_num) (by norm_num) ?_ ?_ one_ne_zero n
    · intro x y hxy
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      calc
        ‖halfSinOperator x - halfSinOperator y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
          halfSinOperator_norm_sub_le x y
        _ < (3 / 4 : ℝ) * ‖x - y‖ := by linarith
    · simp

end Papers.arxiv_2310_01618
