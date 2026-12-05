/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Gonzalez Contreras, "Parametric
   factorization of non linear second order differential equations", arXiv:2310.19209 (v1),
   https://arxiv.org/abs/2310.19209. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LienardCenter.Basic
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2310_19209.Basic

import PaperLib.Analysis.ODE.LienardIsochronous
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Isochronous Liénard Oscillators via Parametric Factorization

Formalization of the Section 2 solvable nonlinear oscillator family from `arXiv:2310.19209v1` by
Gabriel Gonzalez Contreras, establishing the exact trigonometric antiderivatives, sharp
periodicity threshold `|C| > A_{m,0}`, complex standard and parametric factorizations, space
transformation between standard and mixed quadratic-linear Liénard equations, and concrete
regime witnesses under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_19209.oscCoeff`, `Papers.arxiv_2310_19209.oscCoeff_recurrence`:
  trigonometric antiderivative coefficients `A_{m,r}` and their telescoping recurrence.
* `Papers.arxiv_2310_19209.oscSum`, `Papers.arxiv_2310_19209.oscDenom`,
  `Papers.arxiv_2310_19209.hasDerivAt_oscDenom`, `Papers.arxiv_2310_19209.oscDenom_ne_zero_iff`:
  exact antiderivative of `(2m + 1) * sin(t - t₀)^(2m + 1)` and sharp nonvanishing iff
  `|C| > A_{m,0}`.
* `Papers.arxiv_2310_19209.isoLienardF`, `Papers.arxiv_2310_19209.isoLienardG`,
  `Papers.arxiv_2310_19209.isoStdPhi₁`, `Papers.arxiv_2310_19209.isoStdPhi₁_def`,
  `Papers.arxiv_2310_19209.isoStdPhi₂`, `Papers.arxiv_2310_19209.isoStdPhi₂_def`,
  `Papers.arxiv_2310_19209.isoSolQ`, `Papers.arxiv_2310_19209.isoSolQ_isLienardSol`,
  `Papers.arxiv_2310_19209.isoSolQ_stdFactorC`:
  periodic solutions of `q'' + (2m + 3) q^(2m + 1) q' + q + q^(4m + 3) = 0` and complex
  standard factorization `(D + q^(2m + 1) + i)(D + q^(2m + 1) - i) q = 0`.
* `Papers.arxiv_2310_19209.isoSolX`, `Papers.arxiv_2310_19209.mixedIsoF`,
  `Papers.arxiv_2310_19209.mixedIsoG`, `Papers.arxiv_2310_19209.isoParamPhi₁`,
  `Papers.arxiv_2310_19209.isoParamPhi₁_def`, `Papers.arxiv_2310_19209.isoParamPhi₂`,
  `Papers.arxiv_2310_19209.isoParamPhi₂_def`,
  `Papers.arxiv_2310_19209.isoSolX_isMixedLienardSolOn`,
  `Papers.arxiv_2310_19209.isoSolX_cleared_mixedLienard`,
  `Papers.arxiv_2310_19209.isoSolX_paramFactorC`:
  transformed periodic solutions `x(t) = q(t)^(2m + 1)` solving the mixed Liénard equation
  on `{t | x(t) ≠ 0}` and its cleared-denominator global form on `ℝ`, together with the complex
  parametric factorization `(D + x + i)(D + x - i) x^(1/(2m + 1)) = 0`.
* `Papers.arxiv_2310_19209.sabatiniTau_isoLienard`,
  `Papers.arxiv_2310_19209.isIsochronousCenter_isoLienard`,
  `Papers.arxiv_2310_19209.isIsochronousCenter_isoLienard_zero`,
  `Papers.arxiv_2310_19209.isoSolX_fig1_m1`, `Papers.arxiv_2310_19209.isoSolX_fig1_m2`:
  vanishing of Sabatini's functional and isochronicity for every `m : ℕ`, specialization at
  `m = 0` to `ODE.isIsochronousCenter_eulerPoissonLienard_one`, and concrete periodic regime
  witnesses for `m = 1` and `m = 2`.

## Source correspondence

* `Parametric-Factorization-1.tex` (`arXiv:2310.19209v1`):
  `\label{eq5a}` (`isoLienardF`, `isoLienardG`, `isoSolQ_isLienardSol`),
  `\label{eq5b}` (`isoStdPhi₁`, `isoStdPhi₂`, `isoSolQ_stdFactorC`),
  `\label{eq5c}` (`isoParamPhi₁`, `isoParamPhi₂`, `isoSolX_paramFactorC`),
  `\label{eq5d}` (`mixedIsoF`, `mixedIsoG`, `isoSolX_isMixedLienardSolOn`,
    `isoSolX_cleared_mixedLienard`),
  `\label{eq5e}`–`\label{eq5g}` (`oscCoeff`, `oscSum`, `oscDenom`, `oscDenom_ne_zero_iff`,
    `isoSolQ`, `isoSolX`),
  `\label{fig1}` (`isoSolX_fig1_m1`, `isoSolX_fig1_m2`).

## Formalization Notes

None for the Section 2 isochronous oscillator example covered in this module.
-/

public section

noncomputable section

open Filter Set

namespace Papers.arxiv_2310_19209

/-! ### 1. Trigonometric Antiderivative Coefficients and Sharp Nonvanishing -/

section TrigonometricAntiderivative

/-- Antiderivative coefficients `A_{m,r} = 2^(2(m - r)) * (m!)^2 * (2r)! / ((2m)! * (r!)^2)`
for `(2m + 1) ∫ sin^(2m + 1) u du`. -/
def oscCoeff (m r : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * (m - r)) * (m.factorial : ℝ) ^ 2 * ((2 * r).factorial : ℝ) /
    (((2 * m).factorial : ℝ) * (r.factorial : ℝ) ^ 2)

/-- Defining equality for `oscCoeff`. -/
theorem oscCoeff_def (m r : ℕ) :
    oscCoeff m r =
      (2 : ℝ) ^ (2 * (m - r)) * (m.factorial : ℝ) ^ 2 * ((2 * r).factorial : ℝ) /
        (((2 * m).factorial : ℝ) * (r.factorial : ℝ) ^ 2) := by rfl

/-- Evaluation lemma for `oscCoeff`. -/
@[simp]
theorem oscCoeff_apply (m r : ℕ) :
    oscCoeff m r =
      (2 : ℝ) ^ (2 * (m - r)) * (m.factorial : ℝ) ^ 2 * ((2 * r).factorial : ℝ) /
        (((2 * m).factorial : ℝ) * (r.factorial : ℝ) ^ 2) := by rfl

/-- Diagonal coefficient `A_{m,m} = 1`. -/
theorem oscCoeff_self (m : ℕ) : oscCoeff m m = 1 := by
  have hm : ((2 * m).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (2 * m)).ne'
  have hr : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  rw [oscCoeff_apply, Nat.sub_self, mul_zero, pow_zero, one_mul]
  field_simp [hm, hr]

/-- Positivity of `oscCoeff m r` for all `m, r : ℕ`. -/
theorem oscCoeff_pos (m r : ℕ) : 0 < oscCoeff m r := by
  rw [oscCoeff_apply]
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h2r : (0 : ℝ) < (2 * r).factorial := by exact_mod_cast Nat.factorial_pos (2 * r)
  have h2m : (0 : ℝ) < (2 * m).factorial := by exact_mod_cast Nat.factorial_pos (2 * m)
  have hr : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  positivity

/-- Telescoping recurrence `2 * (r + 1) * A_{m, r + 1} = (2 * r + 1) * A_{m, r}` for `r < m`. -/
theorem oscCoeff_recurrence {m r : ℕ} (hr : r < m) :
    2 * ((r : ℝ) + 1) * oscCoeff m (r + 1) = (2 * (r : ℝ) + 1) * oscCoeff m r := by
  have hsub : 2 * (m - r) = 2 * (m - (r + 1)) + 2 := by omega
  have hfac_r : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
  have hfac_2r : (2 * (r + 1)).factorial = (2 * r + 2) * ((2 * r + 1) * (2 * r).factorial) := by
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  have h2m : ((2 * m).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (2 * m)).ne'
  have hrf : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [oscCoeff_apply, oscCoeff_apply, hsub, pow_add, hfac_r, hfac_2r]
  push_cast
  field_simp [h2m, hrf, hr1]

/-- Closed form of the constant-term coefficient `A_{m,0} = 2^(2m) * (m!)^2 / (2m)!`. -/
theorem oscCoeff_zero_eq (m : ℕ) :
    oscCoeff m 0 = (2 : ℝ) ^ (2 * m) * (m.factorial : ℝ) ^ 2 / ((2 * m).factorial : ℝ) := by
  rw [oscCoeff_apply]
  simp

/-- Value `A_{0,0} = 1`. -/
theorem oscCoeff_zero_zero : oscCoeff 0 0 = 1 :=
  oscCoeff_self 0

/-- Value `A_{1,0} = 2`. -/
theorem oscCoeff_one_zero : oscCoeff 1 0 = 2 := by
  rw [oscCoeff_zero_eq]
  norm_num [Nat.factorial]

/-- Value `A_{2,0} = 8 / 3`. -/
theorem oscCoeff_two_zero : oscCoeff 2 0 = 8 / 3 := by
  rw [oscCoeff_zero_eq]
  norm_num [Nat.factorial]

/-- Trigonometric polynomial `-cos(u) * ∑_{r=0}^m A_{m,r} sin(u)^(2r)`. -/
def oscSum (m : ℕ) (u : ℝ) : ℝ :=
  -Real.cos u * ∑ r ∈ Finset.range (m + 1), oscCoeff m r * (Real.sin u) ^ (2 * r)

/-- Defining equality for `oscSum`. -/
theorem oscSum_def (m : ℕ) :
    oscSum m =
      fun u ↦ -Real.cos u * ∑ r ∈ Finset.range (m + 1), oscCoeff m r * (Real.sin u) ^ (2 * r) :=
  by rfl

/-- Evaluation lemma for `oscSum`. -/
theorem oscSum_apply (m : ℕ) (u : ℝ) :
    oscSum m u =
      -Real.cos u * ∑ r ∈ Finset.range (m + 1), oscCoeff m r * (Real.sin u) ^ (2 * r) := by rfl

/-- Value `oscSum m 0 = -A_{m,0}`. -/
theorem oscSum_zero (m : ℕ) : oscSum m 0 = -oscCoeff m 0 := by
  rw [oscSum_apply, Finset.sum_range_succ']
  simp

/-- Value `oscSum m π = A_{m,0}`. -/
theorem oscSum_pi (m : ℕ) : oscSum m Real.pi = oscCoeff m 0 := by
  rw [oscSum_apply, Finset.sum_range_succ']
  simp

/-- `oscSum m` is `2π`-periodic. -/
theorem oscSum_periodic (m : ℕ) : Function.Periodic (oscSum m) (2 * Real.pi) := by
  intro u
  rw [oscSum_apply, oscSum_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma sum_range_sub_succ (f : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, (f (j + 1) - f j)) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma oscSum_deriv_eq (m : ℕ) (u : ℝ) :
    Real.sin u * (∑ r ∈ Finset.range (m + 1), oscCoeff m r * (Real.sin u) ^ (2 * r)) +
      (-Real.cos u) * (∑ r ∈ Finset.range (m + 1),
        oscCoeff m r * (((2 * r : ℕ) : ℝ) * (Real.sin u) ^ (2 * r - 1) * Real.cos u)) =
      (2 * m + 1 : ℝ) * (Real.sin u) ^ (2 * m + 1) := by
  have hcos2 : -(Real.cos u) ^ 2 = (Real.sin u) ^ 2 - 1 := by
    linear_combination -Real.sin_sq_add_cos_sq u
  have h1 :
      Real.sin u * (∑ r ∈ Finset.range (m + 1), oscCoeff m r * (Real.sin u) ^ (2 * r)) =
        (∑ j ∈ Finset.range m, oscCoeff m j * (Real.sin u) ^ (2 * j + 1)) +
          oscCoeff m m * (Real.sin u) ^ (2 * m + 1) := by
    rw [Finset.mul_sum, Finset.sum_range_succ]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
    · rw [pow_succ]; ring
    · rw [pow_succ]; ring
  have h2 :
      (-Real.cos u) * (∑ r ∈ Finset.range (m + 1),
          oscCoeff m r * (((2 * r : ℕ) : ℝ) * (Real.sin u) ^ (2 * r - 1) * Real.cos u)) =
        ∑ j ∈ Finset.range m,
          ((2 * ((j + 1 : ℕ) : ℝ) * oscCoeff m (j + 1) * (Real.sin u) ^ (2 * (j + 1) + 1)) -
            (2 * (j : ℝ) + 1) * oscCoeff m j * (Real.sin u) ^ (2 * j + 1)) := by
    rw [Finset.mul_sum, Finset.sum_range_succ']
    simp only [mul_zero, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    have hrec := oscCoeff_recurrence hjm
    have hsub : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [hsub]
    have hstep :
        (-Real.cos u) * (oscCoeff m (j + 1) *
            (((2 * (j + 1) : ℕ) : ℝ) * (Real.sin u) ^ (2 * j + 1) * Real.cos u)) =
          (2 * ((j : ℝ) + 1) * oscCoeff m (j + 1)) * (Real.sin u) ^ (2 * j + 1) *
            (-(Real.cos u) ^ 2) := by
      push_cast; ring
    rw [hstep, hcos2]
    have hpow : (Real.sin u) ^ (2 * j + 1) * ((Real.sin u) ^ 2 - 1) =
        (Real.sin u) ^ (2 * (j + 1) + 1) - (Real.sin u) ^ (2 * j + 1) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]; ring
    have hsplit :
        (2 * ((j : ℝ) + 1) * oscCoeff m (j + 1)) * (Real.sin u) ^ (2 * j + 1) *
            ((Real.sin u) ^ 2 - 1) =
          (2 * ((j + 1 : ℕ) : ℝ) * oscCoeff m (j + 1) * (Real.sin u) ^ (2 * (j + 1) + 1)) -
            (2 * ((j : ℝ) + 1) * oscCoeff m (j + 1)) * (Real.sin u) ^ (2 * j + 1) := by
      calc
        (2 * ((j : ℝ) + 1) * oscCoeff m (j + 1)) * (Real.sin u) ^ (2 * j + 1) *
            ((Real.sin u) ^ 2 - 1)
            = (2 * ((j : ℝ) + 1) * oscCoeff m (j + 1)) *
                ((Real.sin u) ^ (2 * j + 1) * ((Real.sin u) ^ 2 - 1)) := by ring
        _ = (2 * ((j : ℝ) + 1) * oscCoeff m (j + 1)) *
              ((Real.sin u) ^ (2 * (j + 1) + 1) - (Real.sin u) ^ (2 * j + 1)) := by rw [hpow]
        _ = (2 * ((j + 1 : ℕ) : ℝ) * oscCoeff m (j + 1) * (Real.sin u) ^ (2 * (j + 1) + 1)) -
              (2 * ((j : ℝ) + 1) * oscCoeff m (j + 1)) * (Real.sin u) ^ (2 * j + 1) := by
            push_cast; ring
    rw [hsplit, hrec]
  rw [h1, h2]
  have hcombine :
      (∑ j ∈ Finset.range m, oscCoeff m j * (Real.sin u) ^ (2 * j + 1)) +
        ∑ j ∈ Finset.range m,
          ((2 * ((j + 1 : ℕ) : ℝ) * oscCoeff m (j + 1) * (Real.sin u) ^ (2 * (j + 1) + 1)) -
            (2 * (j : ℝ) + 1) * oscCoeff m j * (Real.sin u) ^ (2 * j + 1)) =
        ∑ j ∈ Finset.range m,
          ((2 * ((j + 1 : ℕ) : ℝ) * oscCoeff m (j + 1) * (Real.sin u) ^ (2 * (j + 1) + 1)) -
            (2 * (j : ℝ) * oscCoeff m j * (Real.sin u) ^ (2 * j + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  calc
    (∑ j ∈ Finset.range m, oscCoeff m j * (Real.sin u) ^ (2 * j + 1)) +
        oscCoeff m m * (Real.sin u) ^ (2 * m + 1) +
        ∑ j ∈ Finset.range m,
          ((2 * ((j + 1 : ℕ) : ℝ) * oscCoeff m (j + 1) * (Real.sin u) ^ (2 * (j + 1) + 1)) -
            (2 * (j : ℝ) + 1) * oscCoeff m j * (Real.sin u) ^ (2 * j + 1))
        = ((∑ j ∈ Finset.range m, oscCoeff m j * (Real.sin u) ^ (2 * j + 1)) +
            ∑ j ∈ Finset.range m,
              ((2 * ((j + 1 : ℕ) : ℝ) * oscCoeff m (j + 1) * (Real.sin u) ^ (2 * (j + 1) + 1)) -
                (2 * (j : ℝ) + 1) * oscCoeff m j * (Real.sin u) ^ (2 * j + 1))) +
            oscCoeff m m * (Real.sin u) ^ (2 * m + 1) := by ring
    _ = (∑ j ∈ Finset.range m,
            ((2 * ((j + 1 : ℕ) : ℝ) * oscCoeff m (j + 1) * (Real.sin u) ^ (2 * (j + 1) + 1)) -
              (2 * (j : ℝ) * oscCoeff m j * (Real.sin u) ^ (2 * j + 1)))) +
          oscCoeff m m * (Real.sin u) ^ (2 * m + 1) := by rw [hcombine]
    _ = (2 * (m : ℝ) * oscCoeff m m * (Real.sin u) ^ (2 * m + 1) -
            2 * ((0 : ℕ) : ℝ) * oscCoeff m 0 * (Real.sin u) ^ (2 * 0 + 1)) +
          oscCoeff m m * (Real.sin u) ^ (2 * m + 1) := by
          rw [sum_range_sub_succ (fun r ↦ 2 * (r : ℝ) * oscCoeff m r * (Real.sin u) ^ (2 * r + 1))]
    _ = (2 * m + 1 : ℝ) * (Real.sin u) ^ (2 * m + 1) := by
          rw [oscCoeff_self]
          simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero]
          ring

/-- Derivative of `oscSum m` at every `u : ℝ`. -/
theorem hasDerivAt_oscSum (m : ℕ) (u : ℝ) :
    HasDerivAt (oscSum m) ((2 * m + 1 : ℝ) * (Real.sin u) ^ (2 * m + 1)) u := by
  have hcos : HasDerivAt (-Real.cos) (-(-Real.sin u)) u :=
    (Real.hasDerivAt_cos u).neg
  have hsum :
      HasDerivAt (∑ r ∈ Finset.range (m + 1), fun v ↦ oscCoeff m r * (Real.sin v) ^ (2 * r))
        (∑ r ∈ Finset.range (m + 1),
          oscCoeff m r * (((2 * r : ℕ) : ℝ) * (Real.sin u) ^ (2 * r - 1) * Real.cos u)) u := by
    refine HasDerivAt.sum fun r _ ↦ ?_
    exact ((hasDerivAt_pow (2 * r) (Real.sin u)).comp u (Real.hasDerivAt_sin u)).const_mul
      (oscCoeff m r)
  have hmul := (hcos.mul hsum).congr_of_eventuallyEq (f₁ := oscSum m)
    (Eventually.of_forall fun v ↦ by
      rw [oscSum_apply, Pi.mul_apply, Pi.neg_apply, Finset.sum_apply])
  refine hmul.congr_deriv ?_
  rw [neg_neg, Finset.sum_apply, Pi.neg_apply]
  exact oscSum_deriv_eq m u

/-- `oscSum m` is monotone on `[0, π]`. -/
theorem monotoneOn_oscSum_Icc_zero_pi (m : ℕ) : MonotoneOn (oscSum m) (Icc 0 Real.pi) := by
  have hdiff : Differentiable ℝ (oscSum m) := fun u ↦ (hasDerivAt_oscSum m u).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun u hu ↦ ?_
  rw [(hasDerivAt_oscSum m u).deriv]
  have hsin : 0 ≤ Real.sin u := Real.sin_nonneg_of_mem_Icc (interior_subset hu)
  positivity

/-- `oscSum m` is antitone on `[π, 2π]`. -/
theorem antitoneOn_oscSum_Icc_pi_two_pi (m : ℕ) :
    AntitoneOn (oscSum m) (Icc Real.pi (2 * Real.pi)) := by
  have hdiff : Differentiable ℝ (oscSum m) := fun u ↦ (hasDerivAt_oscSum m u).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc Real.pi (2 * Real.pi))
    hdiff.continuous.continuousOn hdiff.differentiableOn fun u hu ↦ ?_
  rw [(hasDerivAt_oscSum m u).deriv]
  have hu' : u ∈ Icc Real.pi (2 * Real.pi) := interior_subset hu
  have hsin_le : Real.sin u ≤ 0 := by
    have h1 : Real.sin (u - 2 * Real.pi) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hu'.2]) (by linarith [hu'.1])
    have h2 : Real.sin (u - 2 * Real.pi) = Real.sin u := by
      rw [← Real.sin_add_two_pi (u - 2 * Real.pi), sub_add_cancel]
    rwa [← h2]
  have hpow : (Real.sin u) ^ (2 * m + 1) ≤ 0 := by
    rw [pow_succ, pow_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg _) m) hsin_le
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hpow

/-- Sharp global bound `|oscSum m u| ≤ A_{m,0}` for all `u : ℝ`. -/
theorem abs_oscSum_le (m : ℕ) (u : ℝ) : |oscSum m u| ≤ oscCoeff m 0 := by
  obtain ⟨v, hv, huv⟩ := (oscSum_periodic m).exists_mem_Ico₀ Real.two_pi_pos u
  rw [huv, abs_le]
  rcases le_or_gt v Real.pi with hvp | hvp
  · have hv0 : v ∈ Icc 0 Real.pi := ⟨hv.1, hvp⟩
    have hlow := monotoneOn_oscSum_Icc_zero_pi m
      ⟨le_refl 0, Real.pi_pos.le⟩ hv0 hv.1
    have hhigh := monotoneOn_oscSum_Icc_zero_pi m
      hv0 ⟨Real.pi_pos.le, le_refl Real.pi⟩ hvp
    rw [oscSum_zero] at hlow
    rw [oscSum_pi] at hhigh
    exact ⟨hlow, hhigh⟩
  · have hv2 : v ∈ Icc Real.pi (2 * Real.pi) := ⟨hvp.le, hv.2.le⟩
    have hlow := antitoneOn_oscSum_Icc_pi_two_pi m
      hv2 ⟨by linarith [Real.pi_pos], le_refl (2 * Real.pi)⟩ hv.2.le
    have hhigh := antitoneOn_oscSum_Icc_pi_two_pi m
      ⟨le_refl Real.pi, by linarith [Real.pi_pos]⟩ hv2 hvp.le
    have h2pi : oscSum m (2 * Real.pi) = -oscCoeff m 0 := by
      simpa [oscSum_zero] using oscSum_periodic m 0
    rw [h2pi] at hlow
    rw [oscSum_pi] at hhigh
    exact ⟨hlow, hhigh⟩

/-- Denominator `C - cos(t - t₀) ∑_{r=0}^m A_{m,r} sin(t - t₀)^(2r)` of the oscillator family. -/
def oscDenom (m : ℕ) (C t₀ t : ℝ) : ℝ :=
  C - Real.cos (t - t₀) * ∑ r ∈ Finset.range (m + 1), oscCoeff m r * (Real.sin (t - t₀)) ^ (2 * r)

/-- Defining equality for `oscDenom`. -/
theorem oscDenom_def (m : ℕ) (C t₀ : ℝ) :
    oscDenom m C t₀ =
      fun t ↦ C - Real.cos (t - t₀) *
        ∑ r ∈ Finset.range (m + 1), oscCoeff m r * (Real.sin (t - t₀)) ^ (2 * r) := by rfl

/-- Evaluation lemma for `oscDenom`. -/
theorem oscDenom_apply (m : ℕ) (C t₀ t : ℝ) :
    oscDenom m C t₀ t =
      C - Real.cos (t - t₀) *
        ∑ r ∈ Finset.range (m + 1), oscCoeff m r * (Real.sin (t - t₀)) ^ (2 * r) := by rfl

/-- Decomposition `oscDenom m C t₀ t = C + oscSum m (t - t₀)`. -/
theorem oscDenom_eq_add_oscSum (m : ℕ) (C t₀ t : ℝ) :
    oscDenom m C t₀ t = C + oscSum m (t - t₀) := by
  rw [oscDenom_apply, oscSum_apply]
  ring

/-- Value of `oscDenom` at `t = t₀`. -/
theorem oscDenom_self (m : ℕ) (C t₀ : ℝ) : oscDenom m C t₀ t₀ = C - oscCoeff m 0 := by
  rw [oscDenom_eq_add_oscSum, sub_self, oscSum_zero]
  ring

/-- Value of `oscDenom` at `t = t₀ + π`. -/
theorem oscDenom_add_pi (m : ℕ) (C t₀ : ℝ) :
    oscDenom m C t₀ (t₀ + Real.pi) = C + oscCoeff m 0 := by
  rw [oscDenom_eq_add_oscSum, add_sub_cancel_left, oscSum_pi]

/-- Derivative of `oscDenom m C t₀` with respect to `t`. -/
theorem hasDerivAt_oscDenom (m : ℕ) (C t₀ t : ℝ) :
    HasDerivAt (oscDenom m C t₀) ((2 * m + 1 : ℝ) * (Real.sin (t - t₀)) ^ (2 * m + 1)) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t₀
  have hcomp := (hasDerivAt_oscSum m (t - t₀)).comp t hsub
  have hadd := (hcomp.const_add C).congr_of_eventuallyEq (f₁ := oscDenom m C t₀)
    (Eventually.of_forall fun s ↦ oscDenom_eq_add_oscSum m C t₀ s)
  exact hadd.congr_deriv (by ring)

/-- Exact definite integral relation for `oscDenom m C t₀`. -/
theorem oscDenom_sub_eq_integral (m : ℕ) (C t₀ t : ℝ) :
    oscDenom m C t₀ t - (C - oscCoeff m 0) =
      ∫ s in t₀..t, (2 * m + 1 : ℝ) * (Real.sin (s - t₀)) ^ (2 * m + 1) := by
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ (2 * m + 1 : ℝ) * (Real.sin (s - t₀)) ^ (2 * m + 1))
      MeasureTheory.volume t₀ t := by
    refine Continuous.intervalIntegrable ?_ t₀ t
    exact continuous_const.mul
      ((Real.continuous_sin.comp (continuous_id.sub continuous_const)).pow _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_oscDenom m C t₀ s) hint, oscDenom_self]

/-- `oscDenom m C t₀` is `2π`-periodic in `t`. -/
theorem oscDenom_periodic (m : ℕ) (C t₀ : ℝ) :
    Function.Periodic (oscDenom m C t₀) (2 * Real.pi) := by
  intro t
  rw [oscDenom_eq_add_oscSum, oscDenom_eq_add_oscSum,
    show t + 2 * Real.pi - t₀ = (t - t₀) + 2 * Real.pi by ring, oscSum_periodic]

/-- Strict positivity of `oscDenom m C t₀ t` when `C > A_{m,0}`. -/
theorem oscDenom_pos_of_lt {m : ℕ} {C : ℝ} (hC : oscCoeff m 0 < C) (t₀ t : ℝ) :
    0 < oscDenom m C t₀ t := by
  have hb := (abs_le.mp (abs_oscSum_le m (t - t₀))).1
  rw [oscDenom_eq_add_oscSum]
  linarith

/-- Strict negativity of `oscDenom m C t₀ t` when `C < -A_{m,0}`. -/
theorem oscDenom_neg_of_lt {m : ℕ} {C : ℝ} (hC : C < -oscCoeff m 0) (t₀ t : ℝ) :
    oscDenom m C t₀ t < 0 := by
  have hb := (abs_le.mp (abs_oscSum_le m (t - t₀))).2
  rw [oscDenom_eq_add_oscSum]
  linarith

/-- Sharp characterization: `oscDenom m C t₀` is nowhere vanishing if and only if
`|C| > A_{m,0}`. -/
theorem oscDenom_ne_zero_iff (m : ℕ) (C t₀ : ℝ) :
    (∀ t : ℝ, oscDenom m C t₀ t ≠ 0) ↔ oscCoeff m 0 < |C| := by
  constructor
  · intro hne
    by_contra hnot
    have hle : |C| ≤ oscCoeff m 0 := not_lt.mp hnot
    rcases abs_le.mp hle with ⟨hlow, hhigh⟩
    have h0 : oscDenom m C t₀ t₀ ≠ 0 := hne t₀
    rw [oscDenom_self] at h0
    have hpi : oscDenom m C t₀ (t₀ + Real.pi) ≠ 0 := hne (t₀ + Real.pi)
    rw [oscDenom_add_pi] at hpi
    have hlt_high : C < oscCoeff m 0 := lt_of_le_of_ne hhigh (sub_ne_zero.mp h0)
    have hlt_low : -oscCoeff m 0 < C := lt_of_le_of_ne hlow (fun h ↦ hpi (by linarith))
    have hcont : Continuous (oscDenom m C t₀) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_oscDenom m C t₀ t).continuousAt
    have hmem : (0 : ℝ) ∈ Icc (oscDenom m C t₀ t₀) (oscDenom m C t₀ (t₀ + Real.pi)) := by
      rw [oscDenom_self, oscDenom_add_pi]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨t, _, ht⟩ :=
      intermediate_value_Icc (by linarith [Real.pi_pos]) hcont.continuousOn hmem
    exact hne t ht
  · intro hC t
    rcases lt_abs.mp hC with hpos | hneg
    · exact (oscDenom_pos_of_lt hpos t₀ t).ne'
    · exact (oscDenom_neg_of_lt (by linarith) t₀ t).ne

end TrigonometricAntiderivative

/-! ### 2. Isochronous Liénard Oscillator and Complex Standard Factorization -/

section StandardLienardOscillator

/-- Nonlinear damping coefficient `f(q) = (2m + 3) q^(2m + 1)` of the isochronous oscillator. -/
def isoLienardF (m : ℕ) (q : ℝ) : ℝ :=
  (2 * m + 3 : ℝ) * q ^ (2 * m + 1)

/-- Defining equality for `isoLienardF`. -/
theorem isoLienardF_def (m : ℕ) :
    isoLienardF m = fun q ↦ (2 * m + 3 : ℝ) * q ^ (2 * m + 1) := by rfl

/-- Evaluation lemma for `isoLienardF`. -/
@[simp]
theorem isoLienardF_apply (m : ℕ) (q : ℝ) :
    isoLienardF m q = (2 * m + 3 : ℝ) * q ^ (2 * m + 1) := by rfl

/-- Restoring force `g(q) = q + q^(4m + 3)` of the isochronous oscillator. -/
def isoLienardG (m : ℕ) (q : ℝ) : ℝ :=
  q + q ^ (4 * m + 3)

/-- Defining equality for `isoLienardG`. -/
theorem isoLienardG_def (m : ℕ) :
    isoLienardG m = fun q ↦ q + q ^ (4 * m + 3) := by rfl

/-- Evaluation lemma for `isoLienardG`. -/
@[simp]
theorem isoLienardG_apply (m : ℕ) (q : ℝ) :
    isoLienardG m q = q + q ^ (4 * m + 3) := by rfl

/-- Explicit solution `q(t) = sin(t - t₀) / oscDenom(m, C, t₀, t)^(1/(2m + 1))` using `oddRoot`. -/
def isoSolQ (m : ℕ) (C t₀ t : ℝ) : ℝ :=
  Real.sin (t - t₀) / oddRoot (2 * m + 1) (oscDenom m C t₀ t)

/-- Defining equality for `isoSolQ`. -/
theorem isoSolQ_def (m : ℕ) (C t₀ : ℝ) :
    isoSolQ m C t₀ =
      fun t ↦ Real.sin (t - t₀) / oddRoot (2 * m + 1) (oscDenom m C t₀ t) := by rfl

/-- Evaluation lemma for `isoSolQ`. -/
theorem isoSolQ_apply (m : ℕ) (C t₀ t : ℝ) :
    isoSolQ m C t₀ t = Real.sin (t - t₀) / oddRoot (2 * m + 1) (oscDenom m C t₀ t) := by rfl

/-- Real-power form of `isoSolQ` when `C > A_{m,0}`. -/
theorem isoSolQ_eq_rpow_of_lt {m : ℕ} {C : ℝ} (hC : oscCoeff m 0 < C) (t₀ t : ℝ) :
    isoSolQ m C t₀ t = Real.sin (t - t₀) / (oscDenom m C t₀ t) ^ (1 / (2 * m + 1 : ℝ)) := by
  rw [isoSolQ_apply, oddRoot_of_nonneg (oscDenom_pos_of_lt hC t₀ t).le]
  push_cast
  rfl

/-- `isoSolQ m C t₀` is `2π`-periodic in `t`. -/
theorem isoSolQ_periodic (m : ℕ) (C t₀ : ℝ) :
    Function.Periodic (isoSolQ m C t₀) (2 * Real.pi) := by
  intro t
  rw [isoSolQ_apply, isoSolQ_apply,
    show t + 2 * Real.pi - t₀ = (t - t₀) + 2 * Real.pi by ring,
    Real.sin_add_two_pi, oscDenom_periodic]

/-- `isoSolQ m C t₀` solves the standard Liénard equation `q'' + f(q) q' + g(q) = 0` on all of
`ℝ` whenever `|C| > A_{m,0}`. -/
theorem isoSolQ_isLienardSol {m : ℕ} {C : ℝ} (hC : oscCoeff m 0 < |C|) (t₀ : ℝ) :
    ODE.IsLienardSol (isoLienardF m) (isoLienardG m) (isoSolQ m C t₀) := by
  have hk_odd : Odd (2 * m + 1) := ⟨m, rfl⟩
  have hk_ne : 2 * m + 1 ≠ 0 := by omega
  have hD_ne : ∀ t : ℝ, oscDenom m C t₀ t ≠ 0 := (oscDenom_ne_zero_iff m C t₀).mpr hC
  let r : ℝ → ℝ := fun t ↦ (oddRoot (2 * m + 1) (oscDenom m C t₀ t))⁻¹
  have hr_pow : ∀ t : ℝ, (r t) ^ (2 * m + 1) = (oscDenom m C t₀ t)⁻¹ := fun t ↦ by
    dsimp [r]
    rw [inv_pow, oddRoot_pow hk_odd]
  have hq_eq : ∀ t : ℝ, isoSolQ m C t₀ t = Real.sin (t - t₀) * r t := fun t ↦ by
    rw [isoSolQ_apply, div_eq_mul_inv]
  have hr_deriv : ∀ t : ℝ,
      HasDerivAt r (-(isoSolQ m C t₀ t ^ (2 * m + 1) * r t)) t := by
    intro t
    have hD_t : oscDenom m C t₀ t ≠ 0 := hD_ne t
    have hu_ne : oddRoot (2 * m + 1) (oscDenom m C t₀ t) ≠ 0 :=
      (oddRoot_ne_zero_iff hk_odd).mpr hD_t
    have hodd := (hasDerivAt_oddRoot hk_ne hD_t).comp t (hasDerivAt_oscDenom m C t₀ t)
    have hinv := hodd.inv hu_ne
    refine hinv.congr_deriv ?_
    dsimp only [Function.comp_apply]
    have hsimp :
        -(1 / ((2 * m + 1 : ℕ) : ℝ) *
            (oddRoot (2 * m + 1) (oscDenom m C t₀ t) / oscDenom m C t₀ t) *
            ((2 * m + 1 : ℝ) * (Real.sin (t - t₀)) ^ (2 * m + 1))) /
          (oddRoot (2 * m + 1) (oscDenom m C t₀ t)) ^ 2 =
          -(Real.sin (t - t₀) ^ (2 * m + 1) * ((r t) ^ (2 * m + 1) * r t)) := by
      rw [hr_pow t]
      dsimp [r]
      have hk_eq : ((2 * m + 1 : ℕ) : ℝ) = (2 * m + 1 : ℝ) := by push_cast; ring
      rw [hk_eq]
      field_simp [hu_ne, hD_t, show (2 * m + 1 : ℝ) ≠ 0 by positivity]
    rw [hsimp, hq_eq t, mul_pow]
    ring
  let q' : ℝ → ℝ := fun t ↦ Real.cos (t - t₀) * r t - isoSolQ m C t₀ t ^ (2 * m + 2)
  have hq_d : ∀ t : ℝ, HasDerivAt (isoSolQ m C t₀) (q' t) t := by
    intro t
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s - t₀)) (Real.cos (t - t₀)) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (t - t₀)).comp t ((hasDerivAt_id t).sub_const t₀)
    have hmul := (hsin.mul (hr_deriv t)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ hq_eq s)
    refine hmul.congr_deriv ?_
    dsimp [q']
    rw [hq_eq t, show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]
    ring
  refine ⟨q', hq_d, fun t ↦ ?_⟩
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s - t₀)) (-Real.sin (t - t₀)) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (t - t₀)).comp t ((hasDerivAt_id t).sub_const t₀)
  have hpow := (hasDerivAt_pow (2 * m + 2) (isoSolQ m C t₀ t)).comp t (hq_d t)
  have hsub := (hcos.mul (hr_deriv t)).sub hpow
  refine hsub.congr_deriv ?_
  have hcos_rel : Real.cos (t - t₀) * r t = q' t + isoSolQ m C t₀ t ^ (2 * m + 2) := by
    dsimp [q']; ring
  have hpow_rel :
      isoSolQ m C t₀ t ^ (2 * m + 1) * isoSolQ m C t₀ t ^ (2 * m + 2) =
        isoSolQ m C t₀ t ^ (4 * m + 3) := by
    rw [← pow_add, show 2 * m + 1 + (2 * m + 2) = 4 * m + 3 by omega]
  rw [isoLienardF_apply, isoLienardG_apply]
  push_cast
  calc
    -Real.sin (t - t₀) * r t +
        Real.cos (t - t₀) * -(isoSolQ m C t₀ t ^ (2 * m + 1) * r t) -
        (2 * (m : ℝ) + 2) * isoSolQ m C t₀ t ^ (2 * m + 2 - 1) * q' t
        = -(Real.sin (t - t₀) * r t) -
            isoSolQ m C t₀ t ^ (2 * m + 1) * (Real.cos (t - t₀) * r t) -
            (2 * (m : ℝ) + 2) * isoSolQ m C t₀ t ^ (2 * m + 1) * q' t := by
            rw [show 2 * m + 2 - 1 = 2 * m + 1 by omega]; ring
    _ = -isoSolQ m C t₀ t -
          isoSolQ m C t₀ t ^ (2 * m + 1) * (q' t + isoSolQ m C t₀ t ^ (2 * m + 2)) -
          (2 * (m : ℝ) + 2) * isoSolQ m C t₀ t ^ (2 * m + 1) * q' t := by
          rw [← hq_eq t, hcos_rel]
    _ = -((2 * (m : ℝ) + 3) * isoSolQ m C t₀ t ^ (2 * m + 1) * q' t +
          (isoSolQ m C t₀ t + isoSolQ m C t₀ t ^ (4 * m + 3))) := by
          linear_combination -hpow_rel

/-- First complex standard factorization coefficient `φ₁(q) = -(q^(2m + 1) - i)`. -/
def isoStdPhi₁ (m : ℕ) (q : ℝ) : ℂ :=
  -((q : ℂ) ^ (2 * m + 1) - Complex.I)

/-- Defining equality for `isoStdPhi₁`. -/
theorem isoStdPhi₁_def (m : ℕ) :
    isoStdPhi₁ m = fun q : ℝ ↦ -((q : ℂ) ^ (2 * m + 1) - Complex.I) := by rfl

/-- Evaluation lemma for `isoStdPhi₁`. -/
@[simp]
theorem isoStdPhi₁_apply (m : ℕ) (q : ℝ) :
    isoStdPhi₁ m q = -((q : ℂ) ^ (2 * m + 1) - Complex.I) := by rfl

/-- Second complex standard factorization coefficient `φ₂(q) = -(q^(2m + 1) + i)`. -/
def isoStdPhi₂ (m : ℕ) (q : ℝ) : ℂ :=
  -((q : ℂ) ^ (2 * m + 1) + Complex.I)

/-- Defining equality for `isoStdPhi₂`. -/
theorem isoStdPhi₂_def (m : ℕ) :
    isoStdPhi₂ m = fun q : ℝ ↦ -((q : ℂ) ^ (2 * m + 1) + Complex.I) := by rfl

/-- Evaluation lemma for `isoStdPhi₂`. -/
@[simp]
theorem isoStdPhi₂_apply (m : ℕ) (q : ℝ) :
    isoStdPhi₂ m q = -((q : ℂ) ^ (2 * m + 1) + Complex.I) := by rfl

/-- Derivative of `isoStdPhi₁ m` along `ℝ`. -/
theorem hasDerivAt_isoStdPhi₁ (m : ℕ) (q : ℝ) :
    HasDerivAt (isoStdPhi₁ m) (-(((2 * m + 1 : ℕ) : ℂ) * (q : ℂ) ^ (2 * m))) q := by
  have hof : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) q := by
    simpa using (hasDerivAt_id q).ofReal_comp
  have hpow : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (2 * m + 1))
      (((2 * m + 1 : ℕ) : ℂ) * (q : ℂ) ^ (2 * m)) q := by
    simpa [Function.comp_def] using (hasDerivAt_pow (2 * m + 1) (q : ℂ)).scomp q hof
  rw [isoStdPhi₁_def]
  exact (hpow.sub_const Complex.I).neg

/-- Complex standard factorization conditions for `(isoStdPhi₁ m, isoStdPhi₂ m)` against
`(isoLienardF m, isoLienardG m)`. -/
theorem isoStdPhi_factorConditions (m : ℕ) (q : ℝ) :
    isoStdPhi₁ m q + isoStdPhi₂ m q +
        (q : ℂ) * (-(((2 * m + 1 : ℕ) : ℂ) * (q : ℂ) ^ (2 * m))) = -(isoLienardF m q : ℂ) ∧
      (q : ℂ) * (isoStdPhi₁ m q * isoStdPhi₂ m q) = (isoLienardG m q : ℂ) := by
  constructor
  · rw [isoStdPhi₁_apply, isoStdPhi₂_apply, isoLienardF_apply]
    push_cast
    have hpow : (q : ℂ) * (q : ℂ) ^ (2 * m) = (q : ℂ) ^ (2 * m + 1) := by
      rw [pow_succ']
    linear_combination -(((2 * m + 1 : ℕ) : ℂ) * hpow)
  · rw [isoStdPhi₁_apply, isoStdPhi₂_apply, isoLienardG_apply]
    push_cast
    have hpow : (q : ℂ) * ((q : ℂ) ^ (2 * m + 1)) ^ 2 = (q : ℂ) ^ (4 * m + 3) := by
      rw [← pow_mul, ← pow_succ', show (2 * m + 1) * 2 + 1 = 4 * m + 3 by omega]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination hpow - (q : ℂ) * hI

/-- `isoSolQ m C t₀` solves the complex factorized equation
`(D + q^(2m + 1) + i)(D + q^(2m + 1) - i) q = 0` on all of `ℝ` whenever `|C| > A_{m,0}`. -/
theorem isoSolQ_stdFactorC {m : ℕ} {C : ℝ} (hC : oscCoeff m 0 < |C|) (t₀ : ℝ) :
    IsSecondOrderFactorSolOn (isoSolQ m C t₀) (isoStdPhi₁ m) (isoStdPhi₂ m)
      (fun t ↦ (isoSolQ m C t₀ t : ℂ)) univ := by
  set q : ℝ → ℝ := isoSolQ m C t₀
  rcases isoSolQ_isLienardSol hC t₀ with ⟨q', hq', hq''⟩
  have hexp := hasDerivWithinAt_stdFactor (𝕜 := ℂ) (S := univ)
    (φ₁' := fun u : ℝ ↦ -(((2 * m + 1 : ℕ) : ℂ) * (u : ℂ) ^ (2 * m)))
    (fun t _ ↦ (hq' t).hasDerivWithinAt) (fun t _ ↦ (hq'' t).hasDerivWithinAt)
    (fun t _ ↦ hasDerivAt_isoStdPhi₁ m (isoSolQ m C t₀ t))
  have hrc : ∀ r : ℝ, (algebraMap ℝ ℂ r) = (r : ℂ) := congrFun Complex.coe_algebraMap
  simp only [hrc] at hexp
  refine isSecondOrderFactorSolOn_iff.mpr ⟨fun t ↦ (q' t : ℂ),
    fun t ↦ isoStdPhi₂ m (q t) * ((q' t : ℂ) - isoStdPhi₁ m (q t) * (q t : ℂ)),
    fun t ht ↦ ?_⟩
  have hqc : HasDerivWithinAt (fun s ↦ (q s : ℂ)) (q' t : ℂ) univ t :=
    (hq' t).ofReal_comp.hasDerivWithinAt
  refine ⟨hqc, ?_, by ring⟩
  refine (hexp t ht).congr_deriv ?_
  obtain ⟨hc1, hc2⟩ := isoStdPhi_factorConditions m (q t)
  have hq''C : (-(isoLienardF m (q t) * q' t + isoLienardG m (q t)) : ℝ) =
      -((isoLienardF m (q t) : ℂ) * (q' t : ℂ) + (isoLienardG m (q t) : ℂ)) := by
    push_cast; ring
  rw [hq''C]
  dsimp [q] at hc1 hc2 ⊢
  linear_combination -((q' t : ℂ) * hc1) + hc2

end StandardLienardOscillator

/-! ### 3. Space Transformation `x(t) = q(t)^(2m + 1)` and Mixed Liénard Equation -/

section MixedLienardTransform

/-- Transformed periodic solution `x(t) = sin(t - t₀)^(2m + 1) / oscDenom(m, C, t₀, t)` of the
mixed quadratic-linear Liénard equation. -/
def isoSolX (m : ℕ) (C t₀ t : ℝ) : ℝ :=
  (Real.sin (t - t₀)) ^ (2 * m + 1) / oscDenom m C t₀ t

/-- Defining equality for `isoSolX`. -/
theorem isoSolX_def (m : ℕ) (C t₀ : ℝ) :
    isoSolX m C t₀ = fun t ↦ (Real.sin (t - t₀)) ^ (2 * m + 1) / oscDenom m C t₀ t := by rfl

/-- Evaluation lemma for `isoSolX`. -/
theorem isoSolX_apply (m : ℕ) (C t₀ t : ℝ) :
    isoSolX m C t₀ t = (Real.sin (t - t₀)) ^ (2 * m + 1) / oscDenom m C t₀ t := by rfl

/-- Space transformation identity `x(t) = q(t)^(2m + 1)`. -/
theorem isoSolX_eq_isoSolQ_pow (m : ℕ) (C t₀ t : ℝ) :
    isoSolX m C t₀ t = (isoSolQ m C t₀ t) ^ (2 * m + 1) := by
  rw [isoSolX_apply, isoSolQ_apply, div_pow, oddRoot_pow ⟨m, rfl⟩]

/-- `isoSolX m C t₀` is `2π`-periodic in `t`. -/
theorem isoSolX_periodic (m : ℕ) (C t₀ : ℝ) :
    Function.Periodic (isoSolX m C t₀) (2 * Real.pi) := by
  intro t
  rw [isoSolX_eq_isoSolQ_pow, isoSolX_eq_isoSolQ_pow, isoSolQ_periodic]

/-- Continuity of `isoSolX m C t₀` when `|C| > A_{m,0}`. -/
theorem continuous_isoSolX {m : ℕ} {C : ℝ} (hC : oscCoeff m 0 < |C|) (t₀ : ℝ) :
    Continuous (isoSolX m C t₀) := by
  have hD_cont : Continuous (oscDenom m C t₀) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_oscDenom m C t₀ t).continuousAt
  have hD_ne : ∀ t : ℝ, oscDenom m C t₀ t ≠ 0 := (oscDenom_ne_zero_iff m C t₀).mpr hC
  have hnum : Continuous (fun t : ℝ ↦ (Real.sin (t - t₀)) ^ (2 * m + 1)) :=
    (Real.continuous_sin.comp (continuous_id.sub continuous_const)).pow _
  have hfun : (fun t : ℝ ↦ (Real.sin (t - t₀)) ^ (2 * m + 1) / oscDenom m C t₀ t) =
      isoSolX m C t₀ := by
    funext t; exact (isoSolX_apply m C t₀ t).symm
  rw [← hfun]
  exact hnum.div hD_cont hD_ne

/-- The nonvanishing locus `{t | isoSolX m C t₀ t ≠ 0}` is open when `|C| > A_{m,0}`. -/
theorem isOpen_isoSolX_ne_zero {m : ℕ} {C : ℝ} (hC : oscCoeff m 0 < |C|) (t₀ : ℝ) :
    IsOpen {t : ℝ | isoSolX m C t₀ t ≠ 0} :=
  (continuous_isoSolX hC t₀).isOpen_preimage {0}ᶜ isOpen_compl_singleton

/-- Linear damping coefficient `F(x) = (2m + 3) x` of the mixed Liénard equation. -/
def mixedIsoF (m : ℕ) (x : ℝ) : ℝ :=
  (2 * m + 3 : ℝ) * x

/-- Defining equality for `mixedIsoF`. -/
theorem mixedIsoF_def (m : ℕ) :
    mixedIsoF m = fun x ↦ (2 * m + 3 : ℝ) * x := by rfl

/-- Evaluation lemma for `mixedIsoF`. -/
@[simp]
theorem mixedIsoF_apply (m : ℕ) (x : ℝ) :
    mixedIsoF m x = (2 * m + 3 : ℝ) * x := by rfl

/-- Cubic restoring force `G(x) = (2m + 1)(x + x^3)` of the mixed Liénard equation. -/
def mixedIsoG (m : ℕ) (x : ℝ) : ℝ :=
  (2 * m + 1 : ℝ) * (x + x ^ 3)

/-- Defining equality for `mixedIsoG`. -/
theorem mixedIsoG_def (m : ℕ) :
    mixedIsoG m = fun x ↦ (2 * m + 1 : ℝ) * (x + x ^ 3) := by rfl

/-- Evaluation lemma for `mixedIsoG`. -/
@[simp]
theorem mixedIsoG_apply (m : ℕ) (x : ℝ) :
    mixedIsoG m x = (2 * m + 1 : ℝ) * (x + x ^ 3) := by rfl

/-- `isoSolX m C t₀` solves the mixed quadratic-linear Liénard equation with
`μ = -2m / (2m + 1)` on the open nonvanishing locus `{t | x(t) ≠ 0}` whenever `|C| > A_{m,0}`. -/
theorem isoSolX_isMixedLienardSolOn {m : ℕ} {C : ℝ} (hC : oscCoeff m 0 < |C|) (t₀ : ℝ) :
    IsMixedLienardSolOn (-((2 * m : ℝ) / (2 * m + 1))) (mixedIsoF m) (mixedIsoG m)
      {t : ℝ | isoSolX m C t₀ t ≠ 0} (isoSolX m C t₀) := by
  have hk_odd : Odd (2 * m + 1) := ⟨m, rfl⟩
  let S : Set ℝ := {t : ℝ | isoSolX m C t₀ t ≠ 0}
  have hqne : ∀ t ∈ S, isoSolQ m C t₀ t ≠ 0 := by
    intro t ht hq0
    apply ht
    rw [isoSolX_eq_isoSolQ_pow, hq0, zero_pow (by omega)]
  have hodd := isMixedLienardSolOn_oddPow_of_isLienardSolOn hk_odd hqne
    ((isoSolQ_isLienardSol hC t₀).on S)
  have hfun : (fun t ↦ (isoSolQ m C t₀ t) ^ (2 * m + 1)) = isoSolX m C t₀ := by
    funext t; exact (isoSolX_eq_isoSolQ_pow m C t₀ t).symm
  rw [hfun] at hodd
  have hμ : -((((2 * m + 1 : ℕ) : ℝ) - 1) / ((2 * m + 1 : ℕ) : ℝ)) =
      -((2 * m : ℝ) / (2 * m + 1)) := by
    push_cast; ring
  rw [hμ] at hodd
  refine hodd.congr_coeffs (fun t _ ↦ ?_) (fun t _ ↦ ?_)
  · rw [isoLienardF_apply, mixedIsoF_apply, oddRoot_pow hk_odd]
  · set u := isoSolX m C t₀ t
    rw [isoLienardG_apply, mixedIsoG_apply]
    simp only [Nat.add_one_sub_one]
    have h1 : (oddRoot (2 * m + 1) u) ^ (2 * m) * oddRoot (2 * m + 1) u = u := by
      rw [← pow_succ, oddRoot_pow hk_odd]
    have h3 : (oddRoot (2 * m + 1) u) ^ (2 * m) * (oddRoot (2 * m + 1) u) ^ (4 * m + 3) =
        u ^ 3 := by
      rw [← pow_add, show 2 * m + (4 * m + 3) = (2 * m + 1) * 3 by omega, pow_mul,
        oddRoot_pow hk_odd]
    push_cast
    linear_combination (2 * (m : ℝ) + 1) * (h1 + h3)

/-- Cleared-denominator global mixed Liénard identity for `isoSolX m C t₀` holding on all of `ℝ`
(including the zeros of `x(t)`). -/
theorem isoSolX_cleared_mixedLienard {m : ℕ} {C : ℝ} (hC : oscCoeff m 0 < |C|) (t₀ : ℝ) :
    ∃ x' x'' : ℝ → ℝ, ∀ t : ℝ,
      HasDerivAt (isoSolX m C t₀) (x' t) t ∧
      HasDerivAt x' (x'' t) t ∧
      isoSolX m C t₀ t * x'' t - ((2 * m : ℝ) / (2 * m + 1)) * (x' t) ^ 2 +
        isoSolX m C t₀ t * mixedIsoF m (isoSolX m C t₀ t) * x' t +
        isoSolX m C t₀ t * mixedIsoG m (isoSolX m C t₀ t) = 0 := by
  set q : ℝ → ℝ := isoSolQ m C t₀
  rcases isoSolQ_isLienardSol hC t₀ with ⟨q', hq', hq''⟩
  let q'' : ℝ → ℝ := fun s ↦ -(isoLienardF m (q s) * q' s + isoLienardG m (q s))
  have hx_eq : isoSolX m C t₀ = fun t ↦ (q t) ^ (2 * m + 1) := by
    funext t; exact isoSolX_eq_isoSolQ_pow m C t₀ t
  rw [hx_eq]
  let x' : ℝ → ℝ := fun t ↦ (2 * m + 1 : ℝ) * (q t) ^ (2 * m) * q' t
  let x'' : ℝ → ℝ := fun t ↦
    if m = 0 then q'' t
    else (2 * m + 1 : ℝ) *
      ((2 * m : ℝ) * (q t) ^ (2 * m - 1) * (q' t) ^ 2 + (q t) ^ (2 * m) * q'' t)
  refine ⟨x', x'', fun t ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · have hp := (hasDerivAt_pow (2 * m + 1) (q t)).comp t (hq' t)
    refine hp.congr_deriv ?_
    dsimp [x']
    push_cast
    ring
  · by_cases hm : m = 0
    · subst hm
      have hx'_eq : x' = q' := by
        funext s; dsimp [x']; ring
      have hx''_val : x'' t = q'' t := by
        dsimp [x'']
      rw [hx'_eq, hx''_val]
      exact hq'' t
    · have hx''_val : x'' t = (2 * m + 1 : ℝ) *
          ((2 * m : ℝ) * (q t) ^ (2 * m - 1) * (q' t) ^ 2 + (q t) ^ (2 * m) * q'' t) := by
        dsimp [x'']; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
      rw [hx''_val]
      have hpow_d : HasDerivAt (fun s : ℝ ↦ (q s) ^ (2 * m))
          ((2 * m : ℝ) * (q t) ^ (2 * m - 1) * q' t) t := by
        have hp := (hasDerivAt_pow (2 * m) (q t)).comp t (hq' t)
        refine hp.congr_deriv ?_
        push_cast
        ring
      have hmul := (hpow_d.const_mul (2 * m + 1 : ℝ)).mul (hq'' t)
      have hx'_fun : x' = (fun s : ℝ ↦ (2 * m + 1 : ℝ) * (q s) ^ (2 * m)) * q' := by
        funext s; dsimp [x', Pi.mul_apply]
      rw [hx'_fun]
      refine hmul.congr_deriv ?_
      dsimp [q, q'']
      ring
  · have hq_ode : q'' t + (2 * m + 3 : ℝ) * (q t) ^ (2 * m + 1) * q' t +
        (q t + (q t) ^ (4 * m + 3)) = 0 := by
      dsimp [q'']
      rw [isoLienardF_apply, isoLienardG_apply]
      ring
    by_cases hm : m = 0
    · subst hm
      have hx'_val : x' t = q' t := by dsimp [x']; ring
      have hx''_val : x'' t = q'' t := by dsimp [x'']
      rw [hx'_val, hx''_val, mixedIsoF_apply, mixedIsoG_apply]
      simp only [Nat.cast_zero, mul_zero, zero_add, zero_div, zero_mul, sub_zero, pow_one]
      have hode0 : q'' t + 3 * q t * q' t + (q t + (q t) ^ 3) = 0 := by
        simpa using hq_ode
      linear_combination q t * hode0
    · have hx''_val : x'' t = (2 * m + 1 : ℝ) *
          ((2 * m : ℝ) * (q t) ^ (2 * m - 1) * (q' t) ^ 2 + (q t) ^ (2 * m) * q'' t) := by
        dsimp [x'']; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
      rw [hx''_val, mixedIsoF_apply, mixedIsoG_apply]
      have hp1 : (q t) ^ (2 * m + 1) * (q t) ^ (2 * m - 1) = (q t) ^ (4 * m) := by
        rw [← pow_add, show 2 * m + 1 + (2 * m - 1) = 4 * m by omega]
      have hp2 : (q t) ^ (2 * m + 1) * (q t) ^ (2 * m) = (q t) ^ (4 * m + 1) := by
        rw [← pow_add, show 2 * m + 1 + 2 * m = 4 * m + 1 by omega]
      have hp3 : ((q t) ^ (2 * m)) ^ 2 = (q t) ^ (4 * m) := by
        rw [← pow_mul, show 2 * m * 2 = 4 * m by omega]
      have hp4 : (q t) ^ (2 * m + 1) * (q t) ^ (2 * m + 1) = (q t) ^ (4 * m + 1) * q t := by
        rw [← pow_add, show 2 * m + 1 + (2 * m + 1) = (4 * m + 1) + 1 by omega, pow_succ]
      have hp5 : (q t) ^ (2 * m + 1) * ((q t) ^ (2 * m + 1)) ^ 3 =
          (q t) ^ (4 * m + 1) * (q t) ^ (4 * m + 3) := by
        rw [← pow_mul, ← pow_add, ← pow_add,
          show 2 * m + 1 + (2 * m + 1) * 3 = 4 * m + 1 + (4 * m + 3) by omega]
      have hquad : ((2 * m : ℝ) / (2 * m + 1)) * (x' t) ^ 2 =
          (2 * m + 1 : ℝ) * (2 * m : ℝ) * (q t) ^ (4 * m) * (q' t) ^ 2 := by
        dsimp [x']
        have hk : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        calc
          ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) *
              ((2 * (m : ℝ) + 1) * (q t) ^ (2 * m) * q' t) ^ 2
              = (2 * (m : ℝ) + 1) * (2 * (m : ℝ)) * ((q t) ^ (2 * m)) ^ 2 * (q' t) ^ 2 := by
                field_simp [hk]
          _ = (2 * (m : ℝ) + 1) * (2 * (m : ℝ)) * (q t) ^ (4 * m) * (q' t) ^ 2 := by
                rw [hp3]
      have hf_term : (q t) ^ (2 * m + 1) * ((2 * m + 3 : ℝ) * (q t) ^ (2 * m + 1)) * x' t =
          (2 * m + 1 : ℝ) * (q t) ^ (4 * m + 1) *
            ((2 * m + 3 : ℝ) * (q t) ^ (2 * m + 1) * q' t) := by
        dsimp [x']
        calc
          (q t) ^ (2 * m + 1) * ((2 * m + 3 : ℝ) * (q t) ^ (2 * m + 1)) *
              ((2 * m + 1 : ℝ) * (q t) ^ (2 * m) * q' t)
              = (2 * m + 1 : ℝ) * ((q t) ^ (2 * m + 1) * (q t) ^ (2 * m)) *
                  ((2 * m + 3 : ℝ) * (q t) ^ (2 * m + 1) * q' t) := by ring
          _ = (2 * m + 1 : ℝ) * (q t) ^ (4 * m + 1) *
                ((2 * m + 3 : ℝ) * (q t) ^ (2 * m + 1) * q' t) := by rw [hp2]
      have hg_term : (q t) ^ (2 * m + 1) *
            ((2 * m + 1 : ℝ) * ((q t) ^ (2 * m + 1) + ((q t) ^ (2 * m + 1)) ^ 3)) =
          (2 * m + 1 : ℝ) * (q t) ^ (4 * m + 1) * (q t + (q t) ^ (4 * m + 3)) := by
        calc
          (q t) ^ (2 * m + 1) *
              ((2 * m + 1 : ℝ) * ((q t) ^ (2 * m + 1) + ((q t) ^ (2 * m + 1)) ^ 3))
              = (2 * m + 1 : ℝ) * ((q t) ^ (2 * m + 1) * (q t) ^ (2 * m + 1) +
                  (q t) ^ (2 * m + 1) * ((q t) ^ (2 * m + 1)) ^ 3) := by ring
          _ = (2 * m + 1 : ℝ) * ((q t) ^ (4 * m + 1) * q t +
                  (q t) ^ (4 * m + 1) * (q t) ^ (4 * m + 3)) := by rw [hp4, hp5]
          _ = (2 * m + 1 : ℝ) * (q t) ^ (4 * m + 1) * (q t + (q t) ^ (4 * m + 3)) := by ring
      have hx_term : (q t) ^ (2 * m + 1) *
            ((2 * m + 1 : ℝ) * ((2 * m : ℝ) * (q t) ^ (2 * m - 1) * (q' t) ^ 2 +
              (q t) ^ (2 * m) * q'' t)) =
          (2 * m + 1 : ℝ) * (2 * m : ℝ) * (q t) ^ (4 * m) * (q' t) ^ 2 +
            (2 * m + 1 : ℝ) * (q t) ^ (4 * m + 1) * q'' t := by
        calc
          (q t) ^ (2 * m + 1) *
              ((2 * m + 1 : ℝ) * ((2 * m : ℝ) * (q t) ^ (2 * m - 1) * (q' t) ^ 2 +
                (q t) ^ (2 * m) * q'' t))
              = (2 * m + 1 : ℝ) * (2 * m : ℝ) *
                  ((q t) ^ (2 * m + 1) * (q t) ^ (2 * m - 1)) * (q' t) ^ 2 +
                  (2 * m + 1 : ℝ) * ((q t) ^ (2 * m + 1) * (q t) ^ (2 * m)) * q'' t := by ring
          _ = (2 * m + 1 : ℝ) * (2 * m : ℝ) * (q t) ^ (4 * m) * (q' t) ^ 2 +
                (2 * m + 1 : ℝ) * (q t) ^ (4 * m + 1) * q'' t := by rw [hp1, hp2]
      rw [hx_term, hquad, hf_term, hg_term]
      linear_combination (2 * m + 1 : ℝ) * (q t) ^ (4 * m + 1) * hq_ode

/-- First complex parametric factorization coefficient `φ₁(x) = -(x - i)` for the transformed
mixed Liénard equation, matching `(D + x - i)` in `(D + x + i)(D + x - i) x^(1/(2m+1)) = 0`. -/
def isoParamPhi₁ (x : ℝ) : ℂ :=
  -((x : ℂ) - Complex.I)

/-- Defining equality for `isoParamPhi₁`. -/
theorem isoParamPhi₁_def : isoParamPhi₁ = fun x : ℝ ↦ -((x : ℂ) - Complex.I) := by rfl

/-- Evaluation lemma for `isoParamPhi₁`. -/
@[simp]
theorem isoParamPhi₁_apply (x : ℝ) : isoParamPhi₁ x = -((x : ℂ) - Complex.I) := by rfl

/-- Second complex parametric factorization coefficient `φ₂(x) = -(x + i)` for the transformed
mixed Liénard equation, matching `(D + x + i)` in `(D + x + i)(D + x - i) x^(1/(2m+1)) = 0`. -/
def isoParamPhi₂ (x : ℝ) : ℂ :=
  -((x : ℂ) + Complex.I)

/-- Defining equality for `isoParamPhi₂`. -/
theorem isoParamPhi₂_def : isoParamPhi₂ = fun x : ℝ ↦ -((x : ℂ) + Complex.I) := by rfl

/-- Evaluation lemma for `isoParamPhi₂`. -/
@[simp]
theorem isoParamPhi₂_apply (x : ℝ) : isoParamPhi₂ x = -((x : ℂ) + Complex.I) := by rfl

/-- Complex parametric factorization conditions for `(isoParamPhi₁, isoParamPhi₂)` with
`k = 2m + 1` against `(mixedIsoF m, mixedIsoG m)`. -/
theorem isoParamPhi_factorConditions (m : ℕ) (u : ℝ) :
    HasDerivAt isoParamPhi₁ (-1 : ℂ) u ∧
      isoParamPhi₁ u + isoParamPhi₂ u + (u : ℂ) * ((2 * m + 1 : ℕ) : ℂ) * (-1 : ℂ) =
        -(mixedIsoF m u : ℂ) ∧
      (u : ℂ) * ((2 * m + 1 : ℕ) : ℂ) * (isoParamPhi₁ u * isoParamPhi₂ u) =
        (mixedIsoG m u : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · have hof : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    rw [isoParamPhi₁_def]
    exact (hof.sub_const Complex.I).neg.congr_deriv (by ring)
  · rw [isoParamPhi₁_apply, isoParamPhi₂_apply, mixedIsoF_apply]
    push_cast
    ring
  · rw [isoParamPhi₁_apply, isoParamPhi₂_apply, mixedIsoG_apply]
    push_cast
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -((u : ℂ) * (2 * (m : ℂ) + 1) * hI)

/-- `isoSolX m C t₀` solves the complex parametric factorized equation
`(D + x + i)(D + x - i) x^(1/(2m + 1)) = 0` on `{t | x(t) ≠ 0}` whenever `|C| > A_{m,0}`. -/
theorem isoSolX_paramFactorC {m : ℕ} {C : ℝ} (hC : oscCoeff m 0 < |C|) (t₀ : ℝ) :
    IsSecondOrderFactorSolOn (isoSolX m C t₀) isoParamPhi₁ isoParamPhi₂
      (fun t ↦ (oddRoot (2 * m + 1) (isoSolX m C t₀ t) : ℂ))
      {t : ℝ | isoSolX m C t₀ t ≠ 0} := by
  have hk_odd : Odd (2 * m + 1) := ⟨m, rfl⟩
  let S : Set ℝ := {t : ℝ | isoSolX m C t₀ t ≠ 0}
  have hS : IsOpen S := isOpen_isoSolX_ne_zero hC t₀
  obtain ⟨x', x'', hx⟩ := isoSolX_cleared_mixedLienard hC t₀
  have hiff := paramFactorization_oddRoot_iff_isMixedLienardSolOn hk_odd hS
    (fun u _ ↦ (isoParamPhi_factorConditions m u).1)
    (fun u _ ↦ (isoParamPhi_factorConditions m u).2.1)
    (fun u _ ↦ (isoParamPhi_factorConditions m u).2.2)
    (fun _ ht ↦ ht)
    ⟨x', x'', fun t _ ↦ ⟨(hx t).1.hasDerivWithinAt, (hx t).2.1.hasDerivWithinAt⟩⟩
  have hμ : -((((2 * m + 1 : ℕ) : ℝ) - 1) / ((2 * m + 1 : ℕ) : ℝ)) =
      -((2 * m : ℝ) / (2 * m + 1)) := by
    push_cast; ring
  rw [hμ] at hiff
  exact hiff.mpr (isoSolX_isMixedLienardSolOn hC t₀)

end MixedLienardTransform

/-! ### 4. Specialization at `m = 0` and Concrete `m = 1, 2` Periodic Regimes -/

section SpecialCasesAndRegimes

/-- At `m = 0`, `isoLienardF 0` reduces to the linear damping `3 * q`. -/
theorem isoLienardF_zero : isoLienardF 0 = fun q : ℝ ↦ 3 * q := by
  funext q
  rw [isoLienardF_apply]
  norm_num

/-- At `m = 0`, `isoLienardG 0` reduces to the cubic restoring force `q + q^3`. -/
theorem isoLienardG_zero : isoLienardG 0 = fun q : ℝ ↦ q + q ^ 3 := by
  funext q
  rw [isoLienardG_apply]

/-- At every `m : ℕ`, Sabatini's functional `sabatiniTau (isoLienardF m) (isoLienardG m)` vanishes
identically on `ℝ`. -/
theorem sabatiniTau_isoLienard (m : ℕ) (y : ℝ) :
    ODE.sabatiniTau (isoLienardF m) (isoLienardG m) y = 0 := by
  have hd : deriv (isoLienardG m) 0 = 1 := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (4 * m + 3)) (0 : ℝ) 0 := by
      have h0 := hasDerivAt_pow (4 * m + 3) (0 : ℝ)
      have hne : 4 * m + 3 - 1 ≠ 0 := by omega
      simpa [zero_pow hne] using h0
    have h1 := ((hasDerivAt_id (0 : ℝ)).add hpow).congr_of_eventuallyEq (f₁ := isoLienardG m)
      (Eventually.of_forall fun x ↦ by rw [isoLienardG_apply]; rfl)
    simpa using h1.deriv
  rw [ODE.sabatiniTau_apply, hd]
  have hint : (∫ s in (0 : ℝ)..y, s * isoLienardF m s) = y ^ (2 * m + 3) := by
    have hcongr : (fun s : ℝ ↦ s * isoLienardF m s) =
        fun s ↦ (2 * m + 3 : ℝ) * s ^ (2 * m + 2) := by
      funext s; rw [isoLienardF_apply, show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow (2 * m + 2)]
    have hm2 : (2 * m + 2 + 1 : ℕ) = 2 * m + 3 := by omega
    have hm3 : (2 * m + 3 : ℝ) ≠ 0 := by positivity
    rw [hm2, zero_pow (by omega), sub_zero]
    push_cast; field_simp [hm3]; ring
  rw [hint, isoLienardG_apply]
  have hp1 : (y ^ (2 * m + 3)) ^ 2 = y ^ (4 * m + 6) := by
    rw [← pow_mul, show (2 * m + 3) * 2 = 4 * m + 6 by omega]
  have hp2 : y ^ 3 * (y + y ^ (4 * m + 3) - 1 * y) = y ^ (4 * m + 6) := by
    rw [one_mul, add_sub_cancel_left, ← pow_add, show 3 + (4 * m + 3) = 4 * m + 6 by omega]
  rw [hp1, hp2, sub_self]

/-- For every `m : ℕ`, `(isoLienardF m, isoLienardG m)` has an isochronous Liénard center at the
origin. -/
theorem isIsochronousCenter_isoLienard (m : ℕ) :
    ODE.IsIsochronousCenter (isoLienardF m) (isoLienardG m) := by
  have hf_an : AnalyticAt ℝ (isoLienardF m) 0 := by
    rw [isoLienardF_def]
    exact analyticAt_const.mul (analyticAt_id.pow (2 * m + 1))
  have hg_an : AnalyticAt ℝ (isoLienardG m) 0 := by
    rw [isoLienardG_def]
    exact analyticAt_id.add (analyticAt_id.pow (4 * m + 3))
  have hg'0 : 0 < deriv (isoLienardG m) 0 := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (4 * m + 3)) (0 : ℝ) 0 := by
      have h0 := hasDerivAt_pow (4 * m + 3) (0 : ℝ)
      have hne : 4 * m + 3 - 1 ≠ 0 := by omega
      simpa [zero_pow hne] using h0
    have h1 := ((hasDerivAt_id (0 : ℝ)).add hpow).congr_of_eventuallyEq (f₁ := isoLienardG m)
      (Eventually.of_forall fun x ↦ by rw [isoLienardG_apply]; rfl)
    rw [h1.deriv]
    norm_num
  refine (ODE.isIsochronousCenter_iff_odd_and_sabatiniTau_eq_zero hf_an hg_an
    (Eventually.of_forall fun y ↦ by
      rw [isoLienardG_apply, isoLienardG_apply,
        (show Odd (4 * m + 3) from ⟨2 * m + 1, by omega⟩).neg_pow]
      ring)
    (by rw [isoLienardF_apply, zero_pow (by omega), mul_zero])
    (by rw [isoLienardG_apply, zero_pow (by omega), add_zero]) hg'0).mpr ⟨?_, ?_⟩
  · exact Eventually.of_forall fun y ↦ by
      rw [isoLienardF_apply, isoLienardF_apply,
        (show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_pow]
      ring
  · exact Eventually.of_forall (sabatiniTau_isoLienard m)

/-- At `m = 0`, `(isoLienardF 0, isoLienardG 0)` is an isochronous Liénard center at the origin,
recovering the one-dimensional radial Euler–Poisson Liénard oscillator. -/
theorem isIsochronousCenter_isoLienard_zero :
    ODE.IsIsochronousCenter (isoLienardF 0) (isoLienardG 0) := by
  rw [isoLienardF_zero, isoLienardG_zero]
  exact ODE.isIsochronousCenter_eulerPoissonLienard_one

/-- Closed form of `isoSolQ` at `m = 0`: `q(t) = sin(t - t₀) / (C - cos(t - t₀))`. -/
theorem isoSolQ_zero_eq (C t₀ t : ℝ) :
    isoSolQ 0 C t₀ t = Real.sin (t - t₀) / (C - Real.cos (t - t₀)) := by
  rw [isoSolQ_apply, oscDenom_apply, Finset.sum_range_one]
  simp only [mul_zero, zero_add, pow_zero, mul_one, oscCoeff_zero_zero]
  rw [show oddRoot 1 (C - Real.cos (t - t₀)) = C - Real.cos (t - t₀) by
    simpa using oddRoot_pow_self odd_one (C - Real.cos (t - t₀))]

/-- At `m = 0`, `isoSolX 0 C t₀` coincides with `isoSolQ 0 C t₀`. -/
theorem isoSolX_zero_eq (C t₀ t : ℝ) : isoSolX 0 C t₀ t = isoSolQ 0 C t₀ t := by
  rw [isoSolX_eq_isoSolQ_pow]
  norm_num

/-- For `|C| > 1`, `q(t) = sin(t - t₀) / (C - cos(t - t₀))` is a global `2π`-periodic solution of
`q'' + 3 q q' + q + q^3 = 0`. -/
theorem isoSolQ_zero_isLienardSol {C : ℝ} (hC : 1 < |C|) (t₀ : ℝ) :
    Function.Periodic (isoSolQ 0 C t₀) (2 * Real.pi) ∧
      ODE.IsLienardSol (fun q : ℝ ↦ 3 * q) (fun q : ℝ ↦ q + q ^ 3) (isoSolQ 0 C t₀) := by
  have hC0 : oscCoeff 0 0 < |C| := by simpa [oscCoeff_zero_zero] using hC
  refine ⟨isoSolQ_periodic 0 C t₀, ?_⟩
  have hsol := isoSolQ_isLienardSol hC0 t₀
  rwa [isoLienardF_zero, isoLienardG_zero] at hsol

/-- Explicit denominator expansion for `m = 1`: `C - cos(t - t₀) * (2 + sin(t - t₀)^2)`. -/
theorem oscDenom_one_eq (C t₀ t : ℝ) :
    oscDenom 1 C t₀ t = C - Real.cos (t - t₀) * (2 + (Real.sin (t - t₀)) ^ 2) := by
  rw [oscDenom_apply, Finset.sum_range_succ, Finset.sum_range_one]
  rw [oscCoeff_one_zero, oscCoeff_self]
  norm_num

/-- Explicit denominator expansion for `m = 2`:
`C - cos(t - t₀) * (8/3 + (4/3) sin(t - t₀)^2 + sin(t - t₀)^4)`. -/
theorem oscDenom_two_eq (C t₀ t : ℝ) :
    oscDenom 2 C t₀ t =
      C - Real.cos (t - t₀) * (8 / 3 + (4 / 3) * (Real.sin (t - t₀)) ^ 2 +
        (Real.sin (t - t₀)) ^ 4) := by
  have hc21 : oscCoeff 2 1 = 4 / 3 := by
    rw [oscCoeff_apply]
    norm_num [Nat.factorial]
  rw [oscDenom_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [oscCoeff_two_zero, hc21, oscCoeff_self]
  norm_num

/-- Closed formula for the `m = 1, C = 3, t₀ = 0` periodic solution `x(t)`. -/
theorem isoSolX_fig1_m1_formula (t : ℝ) :
    isoSolX 1 3 0 t = (Real.sin t) ^ 3 / (3 - Real.cos t * (2 + (Real.sin t) ^ 2)) := by
  rw [isoSolX_apply, oscDenom_one_eq, sub_zero]

/-- Closed formula for the `m = 2, C = 3, t₀ = 0` periodic solution `x(t)`. -/
theorem isoSolX_fig1_m2_formula (t : ℝ) :
    isoSolX 2 3 0 t =
      (Real.sin t) ^ 5 /
        (3 - Real.cos t * (8 / 3 + (4 / 3) * (Real.sin t) ^ 2 + (Real.sin t) ^ 4)) := by
  rw [isoSolX_apply, oscDenom_two_eq, sub_zero]

/-- Concrete `m = 1, C = 3` (`3 > A_{1,0} = 2`) periodic witness for
`q'' + 5 q^3 q' + q + q^7 = 0`. -/
theorem isoSolQ_fig1_m1 :
    Function.Periodic (isoSolQ 1 3 0) (2 * Real.pi) ∧
      ODE.IsLienardSol (fun q : ℝ ↦ 5 * q ^ 3) (fun q : ℝ ↦ q + q ^ 7) (isoSolQ 1 3 0) := by
  have hC : oscCoeff 1 0 < |(3 : ℝ)| := by rw [oscCoeff_one_zero]; norm_num
  refine ⟨isoSolQ_periodic 1 3 0, ?_⟩
  have hsol := isoSolQ_isLienardSol hC 0
  have hf : isoLienardF 1 = fun q : ℝ ↦ 5 * q ^ 3 := by
    funext q; rw [isoLienardF_apply]; norm_num
  have hg : isoLienardG 1 = fun q : ℝ ↦ q + q ^ 7 := by
    funext q; rw [isoLienardG_apply]
  rwa [hf, hg] at hsol

/-- Concrete `m = 1, C = 3` (`3 > A_{1,0} = 2`) periodic witness for the mixed Liénard equation
`x'' - (2/3) (x')^2 / x + 5 x x' + 3(x + x^3) = 0`. -/
theorem isoSolX_fig1_m1 :
    Function.Periodic (isoSolX 1 3 0) (2 * Real.pi) ∧
      IsMixedLienardSolOn (-(2 / 3 : ℝ)) (fun x : ℝ ↦ 5 * x) (fun x : ℝ ↦ 3 * (x + x ^ 3))
        {t : ℝ | isoSolX 1 3 0 t ≠ 0} (isoSolX 1 3 0) := by
  have hC : oscCoeff 1 0 < |(3 : ℝ)| := by rw [oscCoeff_one_zero]; norm_num
  refine ⟨isoSolX_periodic 1 3 0, ?_⟩
  have hsol := isoSolX_isMixedLienardSolOn hC 0
  have hμ : -((2 * (1 : ℕ) : ℝ) / (2 * (1 : ℕ) + 1)) = -(2 / 3 : ℝ) := by norm_num
  have hf : mixedIsoF 1 = fun x : ℝ ↦ 5 * x := by
    funext x; rw [mixedIsoF_apply]; norm_num
  have hg : mixedIsoG 1 = fun x : ℝ ↦ 3 * (x + x ^ 3) := by
    funext x; rw [mixedIsoG_apply]; norm_num
  rwa [hμ, hf, hg] at hsol

/-- Concrete `m = 2, C = 3` (`3 > A_{2,0} = 8/3`) periodic witness for
`q'' + 7 q^5 q' + q + q^11 = 0`. -/
theorem isoSolQ_fig1_m2 :
    Function.Periodic (isoSolQ 2 3 0) (2 * Real.pi) ∧
      ODE.IsLienardSol (fun q : ℝ ↦ 7 * q ^ 5) (fun q : ℝ ↦ q + q ^ 11) (isoSolQ 2 3 0) := by
  have hC : oscCoeff 2 0 < |(3 : ℝ)| := by rw [oscCoeff_two_zero]; norm_num
  refine ⟨isoSolQ_periodic 2 3 0, ?_⟩
  have hsol := isoSolQ_isLienardSol hC 0
  have hf : isoLienardF 2 = fun q : ℝ ↦ 7 * q ^ 5 := by
    funext q; rw [isoLienardF_apply]; norm_num
  have hg : isoLienardG 2 = fun q : ℝ ↦ q + q ^ 11 := by
    funext q; rw [isoLienardG_apply]
  rwa [hf, hg] at hsol

/-- Concrete `m = 2, C = 3` (`3 > A_{2,0} = 8/3`) periodic witness for the mixed Liénard equation
`x'' - (4/5) (x')^2 / x + 7 x x' + 5(x + x^3) = 0`. -/
theorem isoSolX_fig1_m2 :
    Function.Periodic (isoSolX 2 3 0) (2 * Real.pi) ∧
      IsMixedLienardSolOn (-(4 / 5 : ℝ)) (fun x : ℝ ↦ 7 * x) (fun x : ℝ ↦ 5 * (x + x ^ 3))
        {t : ℝ | isoSolX 2 3 0 t ≠ 0} (isoSolX 2 3 0) := by
  have hC : oscCoeff 2 0 < |(3 : ℝ)| := by rw [oscCoeff_two_zero]; norm_num
  refine ⟨isoSolX_periodic 2 3 0, ?_⟩
  have hsol := isoSolX_isMixedLienardSolOn hC 0
  have hμ : -((2 * (2 : ℕ) : ℝ) / (2 * (2 : ℕ) + 1)) = -(4 / 5 : ℝ) := by norm_num
  have hf : mixedIsoF 2 = fun x : ℝ ↦ 7 * x := by
    funext x; rw [mixedIsoF_apply]; norm_num
  have hg : mixedIsoG 2 = fun x : ℝ ↦ 5 * (x + x ^ 3) := by
    funext x; rw [mixedIsoG_apply]; norm_num
  rwa [hμ, hf, hg] at hsol

end SpecialCasesAndRegimes

end Papers.arxiv_2310_19209

end

