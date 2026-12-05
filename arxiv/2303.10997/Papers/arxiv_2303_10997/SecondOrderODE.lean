/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rich\'ard Gr\"unwald and Zsolt P\'ales, "On
   the invariance of the arithmetic mean with respect to generalized Bajraktarevi\'c means",
   arXiv:2303.10997 (v1), https://arxiv.org/abs/2303.10997v1 (DOI:
   https://doi.org/10.1007/s10474-022-01230-5). Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2303_10997.IntervalCalculus

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Generalized Trigonometric/Hyperbolic Functions and Second-Order Constant-Coefficient ODEs

Calculus, power series, addition formulas, and solution-space theory for $F'' = \gamma F$ on
nonempty open real intervals `Real.IsOpenInterval` for `arXiv:2303.10997v1`, using standard Lean
axioms.

## Main declarations

- **Generalized sine and cosine (`genSin`, `genCos`)**: `genSin_neg`, `genSin_zero`, `genSin_pos`,
  `genCos_neg`, `genCos_zero`, `genCos_pos`, `genSin_at_zero`, `genCos_at_zero`, `genSin_neg_arg`,
  `genCos_neg_arg`, `genCos_pos_of_nonneg`, `hasDerivAt_genSin`, `hasDerivAt_genCos`,
  `deriv_genSin`, `deriv_genCos`, `deriv_deriv_genSin`, `deriv_deriv_genCos`,
  `iteratedDeriv_two_genSin`, `iteratedDeriv_two_genCos`, `contDiff_genSin`, `contDiff_genCos`,
  `hasSum_genSin`, `hasSum_genCos`, `genSin_eq_tsum`, `genCos_eq_tsum`,
  `genCos_sq_sub_mul_genSin_sq`, `genSin_add`, `genSin_sub`, `genCos_add`, `genCos_sub`.
- **ODE solutions (`IsSecondOrderConstSolOn`), Wronskian, and linear independence**:
  `isSecondOrderConstSolOn_zero`, `isSecondOrderConstSolOn_genSin`,
  `isSecondOrderConstSolOn_genCos`, `IsSecondOrderConstSolOn.{diffOrderOn, iteratedDeriv_two_eq,
  deriv_deriv_eq, mono, diffOrderOn_nat, contDiffOn, add, sub, neg, smul, eq_shift_comb,
  eq_zero_of_eq_zero, eq_linear_comb}`, `wronskian_const_of_isSecondOrderConstSolOn`,
  `exists_wronskian_const_of_isSecondOrderConstSolOn`, `genSin_genCos_linearIndependent_on`,
  `linearIndependent_pair_iff_on`, `linearIndependent_genSin_genCos`,
  `wronskian_ne_zero_of_linearIndependent`, `wronskian_ne_zero_of_linearIndependent'`,
  `linearIndependent_of_wronskian_ne_zero`, `linearIndependent_of_wronskian_ne_zero'`,
  `linearIndependent_pair_smul_left`.

## Source correspondence

- `main.tex` (`arXiv:2303.10997v1`):
  - Section 1 & Section 2 (preliminary ODE theory for Section 4 , ).

## Formalization notes

None.
-/

namespace Papers.arxiv_2303_10997

open Filter Set Topology
open scoped Nat

public section

/-! ### 1. Generalized Trigonometric and Hyperbolic Functions `genSin` and `genCos` -/

/-- Branch formula for `genSin` when `γ < 0`. -/
theorem genSin_neg {γ : ℝ} (hγ : γ < 0) (x : ℝ) :
    genSin γ x = Real.sin (√(-γ) * x) / √(-γ) := by
  rw [genSin_def, ite_eq_left_iff.mpr fun h ↦ absurd hγ h]

/-- Branch formula for `genSin` when `γ = 0`. -/
@[simp]
theorem genSin_zero (x : ℝ) : genSin 0 x = x := by
  rw [genSin_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Branch formula for `genSin` when `0 < γ`. -/
theorem genSin_pos {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    genSin γ x = Real.sinh (√γ * x) / √γ := by
  rw [genSin_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hγ.le),
    ite_eq_right_iff.mpr fun h ↦ absurd h hγ.ne']

/-- Branch formula for `genCos` when `γ < 0`. -/
theorem genCos_neg {γ : ℝ} (hγ : γ < 0) (x : ℝ) :
    genCos γ x = Real.cos (√(-γ) * x) := by
  rw [genCos_def, ite_eq_left_iff.mpr fun h ↦ absurd hγ h]

/-- Branch formula for `genCos` when `γ = 0`. -/
@[simp]
theorem genCos_zero (x : ℝ) : genCos 0 x = 1 := by
  rw [genCos_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Branch formula for `genCos` when `0 < γ`. -/
theorem genCos_pos {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    genCos γ x = Real.cosh (√γ * x) := by
  rw [genCos_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hγ.le),
    ite_eq_right_iff.mpr fun h ↦ absurd h hγ.ne']

/-- `genSin γ 0 = 0` for all `γ : ℝ`. -/
@[simp]
theorem genSin_at_zero (γ : ℝ) : genSin γ 0 = 0 := by
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · simp [genSin_neg hγ]
  · simp
  · simp [genSin_pos hγ]

/-- `genCos γ 0 = 1` for all `γ : ℝ`. -/
@[simp]
theorem genCos_at_zero (γ : ℝ) : genCos γ 0 = 1 := by
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · simp [genCos_neg hγ]
  · simp
  · simp [genCos_pos hγ]

/-- Oddness of `genSin` in its second argument. -/
@[simp]
theorem genSin_neg_arg (γ x : ℝ) : genSin γ (-x) = -genSin γ x := by
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · simp [genSin_neg hγ, mul_neg, Real.sin_neg, neg_div]
  · simp
  · simp [genSin_pos hγ, mul_neg, Real.sinh_neg, neg_div]

/-- Evenness of `genCos` in its second argument. -/
@[simp]
theorem genCos_neg_arg (γ x : ℝ) : genCos γ (-x) = genCos γ x := by
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · simp [genCos_neg hγ]
  · simp
  · simp [genCos_pos hγ]

/-- The derivative of `genSin γ` is `genCos γ`. -/
theorem hasDerivAt_genSin (γ x : ℝ) : HasDerivAt (genSin γ) (genCos γ x) x := by
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · rw [show genSin γ = fun t ↦ Real.sin (√(-γ) * t) / √(-γ) from funext (genSin_neg hγ),
      genCos_neg hγ]
    have hsq : √(-γ) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hγ)).ne'
    have h1 : HasDerivAt (fun t ↦ √(-γ) * t) (√(-γ)) x := by
      simpa using (hasDerivAt_id' x).const_mul (√(-γ))
    exact (((Real.hasDerivAt_sin (√(-γ) * x)).comp x h1).div_const (√(-γ))).congr_deriv
      (by field_simp [hsq])
  · simpa [show genSin 0 = id from funext genSin_zero] using hasDerivAt_id x
  · rw [show genSin γ = fun t ↦ Real.sinh (√γ * t) / √γ from funext (genSin_pos hγ),
      genCos_pos hγ]
    have hsq : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
    have h1 : HasDerivAt (fun t ↦ √γ * t) (√γ) x := by
      simpa using (hasDerivAt_id' x).const_mul (√γ)
    exact (((Real.hasDerivAt_sinh (√γ * x)).comp x h1).div_const (√γ)).congr_deriv
      (by field_simp [hsq])

/-- The derivative of `genCos γ` is `γ * genSin γ`. -/
theorem hasDerivAt_genCos (γ x : ℝ) : HasDerivAt (genCos γ) (γ * genSin γ x) x := by
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · rw [show genCos γ = fun t ↦ Real.cos (√(-γ) * t) from funext (genCos_neg hγ),
      genSin_neg hγ]
    have hsq : √(-γ) ^ 2 = -γ := Real.sq_sqrt (neg_pos.mpr hγ).le
    have hne : √(-γ) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hγ)).ne'
    have h1 : HasDerivAt (fun t ↦ √(-γ) * t) (√(-γ)) x := by
      simpa using (hasDerivAt_id' x).const_mul (√(-γ))
    refine ((Real.hasDerivAt_cos (√(-γ) * x)).comp x h1).congr_deriv ?_
    field_simp [hne]; rw [hsq]; ring
  · simpa [show genCos 0 = fun _ ↦ 1 from funext genCos_zero] using hasDerivAt_const x (1 : ℝ)
  · rw [show genCos γ = fun t ↦ Real.cosh (√γ * t) from funext (genCos_pos hγ),
      genSin_pos hγ]
    have hsq : √γ ^ 2 = γ := Real.sq_sqrt hγ.le
    have hne : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
    have h1 : HasDerivAt (fun t ↦ √γ * t) (√γ) x := by
      simpa using (hasDerivAt_id' x).const_mul (√γ)
    refine ((Real.hasDerivAt_cosh (√γ * x)).comp x h1).congr_deriv ?_
    field_simp [hne]; rw [hsq]; ring

/-- `deriv (genSin γ) = genCos γ`. -/
theorem deriv_genSin (γ : ℝ) : deriv (genSin γ) = genCos γ :=
  funext fun x ↦ (hasDerivAt_genSin γ x).deriv

/-- `deriv (genCos γ) = fun x ↦ γ * genSin γ x`. -/
theorem deriv_genCos (γ : ℝ) : deriv (genCos γ) = fun x ↦ γ * genSin γ x :=
  funext fun x ↦ (hasDerivAt_genCos γ x).deriv

/-- `deriv (deriv (genSin γ)) x = γ * genSin γ x`. -/
theorem deriv_deriv_genSin (γ x : ℝ) : deriv (deriv (genSin γ)) x = γ * genSin γ x := by
  rw [deriv_genSin, deriv_genCos]

/-- `deriv (deriv (genCos γ)) x = γ * genCos γ x`. -/
theorem deriv_deriv_genCos (γ x : ℝ) : deriv (deriv (genCos γ)) x = γ * genCos γ x := by
  rw [deriv_genCos]
  exact ((hasDerivAt_genSin γ x).const_mul γ).deriv

/-- `iteratedDeriv 2 (genSin γ) x = γ * genSin γ x`. -/
theorem iteratedDeriv_two_genSin (γ x : ℝ) :
    iteratedDeriv 2 (genSin γ) x = γ * genSin γ x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_genSin]

/-- `iteratedDeriv 2 (genCos γ) x = γ * genCos γ x`. -/
theorem iteratedDeriv_two_genCos (γ x : ℝ) :
    iteratedDeriv 2 (genCos γ) x = γ * genCos γ x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_genCos]

/-- Smoothness (including analyticity) of `genSin γ`. -/
theorem contDiff_genSin {n : WithTop ℕ∞} (γ : ℝ) : ContDiff ℝ n (genSin γ) := by
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · rw [show genSin γ = fun t ↦ Real.sin (√(-γ) * t) / √(-γ) from funext (genSin_neg hγ)]
    exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _
  · rw [show genSin 0 = id from funext genSin_zero]
    exact contDiff_id
  · rw [show genSin γ = fun t ↦ Real.sinh (√γ * t) / √γ from funext (genSin_pos hγ)]
    exact (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const _

/-- Smoothness (including analyticity) of `genCos γ`. -/
theorem contDiff_genCos {n : WithTop ℕ∞} (γ : ℝ) : ContDiff ℝ n (genCos γ) := by
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · rw [show genCos γ = fun t ↦ Real.cos (√(-γ) * t) from funext (genCos_neg hγ)]
    exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · rw [show genCos 0 = fun _ ↦ 1 from funext genCos_zero]
    exact contDiff_const
  · rw [show genCos γ = fun t ↦ Real.cosh (√γ * t) from funext (genCos_pos hγ)]
    exact Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)

/-- Positivity of `genCos γ x` whenever `0 ≤ γ`. -/
theorem genCos_pos_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) : 0 < genCos γ x := by
  rcases hγ.eq_or_lt with rfl | hpos
  · simp
  · rw [genCos_pos hpos]; exact Real.cosh_pos _

/-- Power series expansion of `genSin γ`. -/
theorem hasSum_genSin (γ x : ℝ) :
    HasSum (fun n : ℕ ↦ γ ^ n * x ^ (2 * n + 1) / ↑(2 * n + 1)!) (genSin γ x) := by
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · rw [genSin_neg hγ]
    have hsq : √(-γ) ^ 2 = -γ := Real.sq_sqrt (neg_pos.mpr hγ).le
    have hne : √(-γ) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hγ)).ne'
    refine ((Real.hasSum_sin (√(-γ) * x)).div_const (√(-γ))).congr_fun fun n ↦ ?_
    have hpow : (√(-γ) * x) ^ (2 * n + 1) = (√(-γ) ^ 2) ^ n * √(-γ) * x ^ (2 * n + 1) := by
      rw [mul_pow, pow_succ, pow_mul]
    have hneg : γ ^ n = (-1) ^ n * (-γ) ^ n := by rw [← mul_pow]; ring_nf
    rw [hpow, hsq, hneg]; field_simp [hne]
  · rw [genSin_zero]
    refine (hasSum_ite_eq 0 x).congr_fun fun n ↦ ?_
    rcases n with _ | n <;> simp
  · rw [genSin_pos hγ]
    have hsq : √γ ^ 2 = γ := Real.sq_sqrt hγ.le
    have hne : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
    refine ((Real.hasSum_sinh (√γ * x)).div_const (√γ)).congr_fun fun n ↦ ?_
    have hpow : (√γ * x) ^ (2 * n + 1) = (√γ ^ 2) ^ n * √γ * x ^ (2 * n + 1) := by
      rw [mul_pow, pow_succ, pow_mul]
    rw [hpow, hsq]; field_simp [hne]

/-- Power series expansion of `genCos γ`. -/
theorem hasSum_genCos (γ x : ℝ) :
    HasSum (fun n : ℕ ↦ γ ^ n * x ^ (2 * n) / ↑(2 * n)!) (genCos γ x) := by
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · rw [genCos_neg hγ]
    have hsq : √(-γ) ^ 2 = -γ := Real.sq_sqrt (neg_pos.mpr hγ).le
    refine (Real.hasSum_cos (√(-γ) * x)).congr_fun fun n ↦ ?_
    have hpow : (√(-γ) * x) ^ (2 * n) = (√(-γ) ^ 2) ^ n * x ^ (2 * n) := by
      rw [mul_pow, pow_mul]
    have hneg : γ ^ n = (-1) ^ n * (-γ) ^ n := by rw [← mul_pow]; ring_nf
    rw [hpow, hsq, hneg]; ring
  · rw [genCos_zero]
    refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n ↦ ?_
    rcases n with _ | n <;> simp
  · rw [genCos_pos hγ]
    have hsq : √γ ^ 2 = γ := Real.sq_sqrt hγ.le
    refine (Real.hasSum_cosh (√γ * x)).congr_fun fun n ↦ ?_
    rw [mul_pow, pow_mul (√γ), hsq]

/-- Series identity `genSin γ x = ∑' n, γ ^ n * x ^ (2 * n + 1) / (2 * n + 1)!`. -/
theorem genSin_eq_tsum (γ x : ℝ) :
    genSin γ x = ∑' n : ℕ, γ ^ n * x ^ (2 * n + 1) / ↑(2 * n + 1)! :=
  (hasSum_genSin γ x).tsum_eq.symm

/-- Series identity `genCos γ x = ∑' n, γ ^ n * x ^ (2 * n) / (2 * n)!`. -/
theorem genCos_eq_tsum (γ x : ℝ) :
    genCos γ x = ∑' n : ℕ, γ ^ n * x ^ (2 * n) / ↑(2 * n)! :=
  (hasSum_genCos γ x).tsum_eq.symm

/-- Fundamental Wronskian identity for `genCos` and `genSin`. -/
theorem genCos_sq_sub_mul_genSin_sq (γ x : ℝ) :
    genCos γ x ^ 2 - γ * genSin γ x ^ 2 = 1 := by
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · rw [genCos_neg hγ, genSin_neg hγ]
    have hsq : √(-γ) ^ 2 = -γ := Real.sq_sqrt (neg_pos.mpr hγ).le
    have hne : √(-γ) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hγ)).ne'
    have hid := Real.cos_sq_add_sin_sq (√(-γ) * x)
    field_simp [hne]; rw [hsq]; linear_combination -γ * hid
  · simp
  · rw [genCos_pos hγ, genSin_pos hγ]
    have hsq : √γ ^ 2 = γ := Real.sq_sqrt hγ.le
    have hne : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
    have hid := Real.cosh_sq_sub_sinh_sq (√γ * x)
    field_simp [hne]; rw [hsq]; linear_combination γ * hid

/-- Addition formula for `genSin`. -/
theorem genSin_add (γ x y : ℝ) :
    genSin γ (x + y) = genSin γ x * genCos γ y + genCos γ x * genSin γ y := by
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · simp only [genSin_neg hγ, genCos_neg hγ, mul_add, Real.sin_add]; ring
  · simp
  · simp only [genSin_pos hγ, genCos_pos hγ, mul_add, Real.sinh_add]; ring

/-- Subtraction formula for `genSin`. -/
theorem genSin_sub (γ x y : ℝ) :
    genSin γ (x - y) = genSin γ x * genCos γ y - genCos γ x * genSin γ y := by
  rw [sub_eq_add_neg, genSin_add, genCos_neg_arg, genSin_neg_arg]; ring

/-- Addition formula for `genCos`. -/
theorem genCos_add (γ x y : ℝ) :
    genCos γ (x + y) = genCos γ x * genCos γ y + γ * genSin γ x * genSin γ y := by
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · simp only [genCos_neg hγ, genSin_neg hγ, mul_add, Real.cos_add]
    have hsq : √(-γ) ^ 2 = -γ := Real.sq_sqrt (neg_pos.mpr hγ).le
    have hne : √(-γ) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hγ)).ne'
    field_simp [hne]; rw [hsq]; ring
  · simp
  · simp only [genCos_pos hγ, genSin_pos hγ, mul_add, Real.cosh_add]
    have hsq : √γ ^ 2 = γ := Real.sq_sqrt hγ.le
    have hne : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
    field_simp [hne]; rw [hsq]; ring

/-- Subtraction formula for `genCos`. -/
theorem genCos_sub (γ x y : ℝ) :
    genCos γ (x - y) = genCos γ x * genCos γ y - γ * genSin γ x * genSin γ y := by
  rw [sub_eq_add_neg, genCos_add, genCos_neg_arg, genSin_neg_arg]; ring

/-! ### 2. Second-Order Linear ODE `F'' = γ * F`, Wronskian, and Linear Independence -/

private lemma diffOrderOn_two_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (I : Set ℝ) :
    DiffOrderOn 2 f I :=
  (diffOrderOn_iff 2 f I).mpr ⟨hf.continuous.continuousOn, fun k hk ↦
    (hf.differentiable_iteratedDeriv k (by exact_mod_cast hk)).differentiableOn⟩

/-- The zero function solves `u'' = γ * u` on any set `I`. -/
theorem isSecondOrderConstSolOn_zero (I : Set ℝ) (γ : ℝ) :
    IsSecondOrderConstSolOn I γ (fun _ ↦ 0) :=
  (isSecondOrderConstSolOn_iff I γ _).mpr ⟨DiffOrderOn.const 2 0 I, fun _ _ ↦ by simp⟩

/-- `genSin γ` solves `u'' = γ * u` on any set `I`. -/
theorem isSecondOrderConstSolOn_genSin (I : Set ℝ) (γ : ℝ) :
    IsSecondOrderConstSolOn I γ (genSin γ) :=
  (isSecondOrderConstSolOn_iff I γ (genSin γ)).mpr
    ⟨diffOrderOn_two_of_contDiff (contDiff_genSin γ) I, fun x _ ↦ iteratedDeriv_two_genSin γ x⟩

/-- `genCos γ` solves `u'' = γ * u` on any set `I`. -/
theorem isSecondOrderConstSolOn_genCos (I : Set ℝ) (γ : ℝ) :
    IsSecondOrderConstSolOn I γ (genCos γ) :=
  (isSecondOrderConstSolOn_iff I γ (genCos γ)).mpr
    ⟨diffOrderOn_two_of_contDiff (contDiff_genCos γ) I, fun x _ ↦ iteratedDeriv_two_genCos γ x⟩

namespace IsSecondOrderConstSolOn

variable {I J : Set ℝ} {γ : ℝ} {u v : ℝ → ℝ}

/-- Extract `DiffOrderOn 2 u I` from `IsSecondOrderConstSolOn I γ u`. -/
theorem diffOrderOn (hu : IsSecondOrderConstSolOn I γ u) : DiffOrderOn 2 u I :=
  ((isSecondOrderConstSolOn_iff I γ u).mp hu).1

/-- Extract the equation `iteratedDeriv 2 u x = γ * u x` for `x ∈ I`. -/
theorem iteratedDeriv_two_eq (hu : IsSecondOrderConstSolOn I γ u) {x : ℝ} (hx : x ∈ I) :
    iteratedDeriv 2 u x = γ * u x :=
  ((isSecondOrderConstSolOn_iff I γ u).mp hu).2 x hx

private lemma hasDerivAt_of_sol (hu : IsSecondOrderConstSolOn I γ u) (hI : Real.IsOpenInterval I)
    {x : ℝ} (hx : x ∈ I) : HasDerivAt u (deriv u x) x :=
  hu.diffOrderOn.hasDerivAt hI (by norm_num) hx

private lemma hasDerivAt_deriv_of_sol (hu : IsSecondOrderConstSolOn I γ u)
    (hI : Real.IsOpenInterval I) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (deriv u) (γ * u x) x := by
  simpa only [iteratedDeriv_one, hu.iteratedDeriv_two_eq hx] using
    hu.diffOrderOn.iteratedDeriv_succ hI (k := 1) (by norm_num) hx

/-- Extract the equation `deriv (deriv u) x = γ * u x` for `x ∈ I`. -/
theorem deriv_deriv_eq (hu : IsSecondOrderConstSolOn I γ u) {x : ℝ} (hx : x ∈ I) :
    deriv (deriv u) x = γ * u x := by
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using hu.iteratedDeriv_two_eq hx

/-- Restrict a solution of `u'' = γ * u` to a subset. -/
theorem mono (hu : IsSecondOrderConstSolOn I γ u) (hJI : J ⊆ I) :
    IsSecondOrderConstSolOn J γ u :=
  (isSecondOrderConstSolOn_iff J γ u).mpr
    ⟨hu.diffOrderOn.mono hJI, fun _ hx ↦ hu.iteratedDeriv_two_eq (hJI hx)⟩

/-- Every solution of `u'' = γ * u` on an open interval `I` is `k`-times differentiable on `I`
for every `k : ℕ`. -/
theorem diffOrderOn_nat (hu : IsSecondOrderConstSolOn I γ u) (hI : Real.IsOpenInterval I) :
    ∀ k : ℕ, DiffOrderOn k u I := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | j
    · exact hu.diffOrderOn.of_le (by omega)
    · exact hu.diffOrderOn.of_le (by omega)
    · exact hu.diffOrderOn
    · have hih : DiffOrderOn (j + 1) (fun x ↦ γ * u x) I := (ih (j + 1) (by omega)).smul γ
      have hdd : DiffOrderOn (j + 1) (deriv (deriv u)) I :=
        hih.congrOn hI fun _ hx ↦ (hu.deriv_deriv_eq hx).symm
      have hderiv_diff : DifferentiableOn ℝ (deriv u) I := by
        simpa only [iteratedDeriv_one] using
          hu.diffOrderOn.differentiableOn_iteratedDeriv one_lt_two
      have hdu : DiffOrderOn (j + 2) (deriv u) I :=
        (diffOrderOn_succ_succ_iff_deriv j (deriv u) I).mpr ⟨hderiv_diff, hdd⟩
      exact (diffOrderOn_succ_succ_iff_deriv (j + 1) u I).mpr
        ⟨hu.diffOrderOn.differentiableOn (by omega), hdu⟩

/-- Every solution of `u'' = γ * u` on an open interval `I` is `C^k` on `I` for every `k : ℕ`. -/
theorem contDiffOn (hu : IsSecondOrderConstSolOn I γ u) (hI : Real.IsOpenInterval I) (k : ℕ) :
    ContDiffOn ℝ k u I := by
  simpa using (hu.diffOrderOn_nat hI (k + 1)).contDiffOn_pred hI (Nat.le_add_left 1 k)

/-- Sum of two solutions of `u'' = γ * u` on an open interval. -/
theorem add (hu : IsSecondOrderConstSolOn I γ u) (hI : Real.IsOpenInterval I)
    (hv : IsSecondOrderConstSolOn I γ v) :
    IsSecondOrderConstSolOn I γ (fun x ↦ u x + v x) := by
  refine (isSecondOrderConstSolOn_iff I γ _).mpr
    ⟨hu.diffOrderOn.add hI hv.diffOrderOn, fun x hx ↦ ?_⟩
  rw [iteratedDeriv_fun_add ((hu.contDiffOn hI 2).contDiffAt (isOpenInterval_mem_nhds hI hx))
    ((hv.contDiffOn hI 2).contDiffAt (isOpenInterval_mem_nhds hI hx)),
    hu.iteratedDeriv_two_eq hx, hv.iteratedDeriv_two_eq hx]
  ring

/-- Difference of two solutions of `u'' = γ * u` on an open interval. -/
theorem sub (hu : IsSecondOrderConstSolOn I γ u) (hI : Real.IsOpenInterval I)
    (hv : IsSecondOrderConstSolOn I γ v) :
    IsSecondOrderConstSolOn I γ (fun x ↦ u x - v x) := by
  refine (isSecondOrderConstSolOn_iff I γ _).mpr
    ⟨hu.diffOrderOn.sub hI hv.diffOrderOn, fun x hx ↦ ?_⟩
  rw [iteratedDeriv_fun_sub ((hu.contDiffOn hI 2).contDiffAt (isOpenInterval_mem_nhds hI hx))
    ((hv.contDiffOn hI 2).contDiffAt (isOpenInterval_mem_nhds hI hx)),
    hu.iteratedDeriv_two_eq hx, hv.iteratedDeriv_two_eq hx]
  ring

/-- Negation of a solution of `u'' = γ * u` on `I`. -/
theorem neg (hu : IsSecondOrderConstSolOn I γ u) :
    IsSecondOrderConstSolOn I γ (fun x ↦ -u x) :=
  (isSecondOrderConstSolOn_iff I γ _).mpr ⟨hu.diffOrderOn.neg, fun x hx ↦ by
    rw [iteratedDeriv_fun_neg, hu.iteratedDeriv_two_eq hx]; ring⟩

/-- Constant scalar multiple of a solution of `u'' = γ * u` on `I`. -/
theorem smul (hu : IsSecondOrderConstSolOn I γ u) (c : ℝ) :
    IsSecondOrderConstSolOn I γ (fun x ↦ c * u x) :=
  (isSecondOrderConstSolOn_iff I γ _).mpr ⟨hu.diffOrderOn.smul c, fun x hx ↦ by
    rw [iteratedDeriv_const_mul_field, hu.iteratedDeriv_two_eq hx]; ring⟩

/-- Exact representation of any solution `u` of `u'' = γ * u` on an open interval `I` in terms of
its initial values `u a` and `deriv u a` at `a ∈ I`. -/
theorem eq_shift_comb (hu : IsSecondOrderConstSolOn I γ u) (hI : Real.IsOpenInterval I)
    {a : ℝ} (ha : a ∈ I) {x : ℝ} (hx : x ∈ I) :
    u x = u a * genCos γ (x - a) + deriv u a * genSin γ (x - a) := by
  let C : ℝ → ℝ := fun t ↦ genCos γ (t - a)
  let S : ℝ → ℝ := fun t ↦ genSin γ (t - a)
  let A : ℝ → ℝ := fun t ↦ u t * C t - deriv u t * S t
  let B : ℝ → ℝ := fun t ↦ deriv u t * C t - γ * u t * S t
  have hC : ∀ t, HasDerivAt C (γ * S t) t := fun t ↦ by
    simpa only [C, S, Function.comp_def, mul_one] using
      (hasDerivAt_genCos γ (t - a)).comp t ((hasDerivAt_id' t).sub_const a)
  have hS : ∀ t, HasDerivAt S (C t) t := fun t ↦ by
    simpa only [C, S, Function.comp_def, mul_one] using
      (hasDerivAt_genSin γ (t - a)).comp t ((hasDerivAt_id' t).sub_const a)
  have hA_has : ∀ t ∈ I, HasDerivAt A 0 t := fun t ht ↦
    (((hu.hasDerivAt_of_sol hI ht).mul (hC t)).sub
      ((hu.hasDerivAt_deriv_of_sol hI ht).mul (hS t))).congr_deriv (by ring)
  have hB_has : ∀ t ∈ I, HasDerivAt B 0 t := fun t ht ↦
    (((hu.hasDerivAt_deriv_of_sol hI ht).mul (hC t)).sub
      (((hu.hasDerivAt_of_sol hI ht).const_mul γ).mul (hS t))).congr_deriv (by ring)
  have hA_const : A x = A a := eq_const_of_deriv_eq_zero hI
    (fun t ht ↦ (hA_has t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hA_has t ht).deriv) hx ha
  have hB_const : B x = B a := eq_const_of_deriv_eq_zero hI
    (fun t ht ↦ (hB_has t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hB_has t ht).deriv) hx ha
  have hAa : A a = u a := by simp [A, C, S]
  have hBa : B a = deriv u a := by simp [B, C, S]
  have hW : C x ^ 2 - γ * S x ^ 2 = 1 := genCos_sq_sub_mul_genSin_sq γ (x - a)
  calc
    u x = (C x ^ 2 - γ * S x ^ 2) * u x := by rw [hW, one_mul]
    _ = C x * A x + S x * B x := by dsimp only [A, B]; ring
    _ = u a * C x + deriv u a * S x := by rw [hA_const, hB_const, hAa, hBa]; ring

/-- Uniqueness for the initial-value problem `u'' = γ * u` on an open interval `I`: if `u a = 0`
and `deriv u a = 0` at some `a ∈ I`, then `u x = 0` for all `x ∈ I`. -/
theorem eq_zero_of_eq_zero (hu : IsSecondOrderConstSolOn I γ u) (hI : Real.IsOpenInterval I)
    {a : ℝ} (ha : a ∈ I) (hua : u a = 0) (hu'a : deriv u a = 0) {x : ℝ} (hx : x ∈ I) :
    u x = 0 := by
  rw [hu.eq_shift_comb hI ha hx, hua, hu'a, zero_mul, zero_mul, add_zero]

/-- Every solution `u` of `u'' = γ * u` on an open interval `I` is a linear combination of
`genSin γ` and `genCos γ` on `I`. -/
theorem eq_linear_comb (hu : IsSecondOrderConstSolOn I γ u) (hI : Real.IsOpenInterval I) :
    ∃ c₁ c₂ : ℝ, ∀ x ∈ I, u x = c₁ * genSin γ x + c₂ * genCos γ x := by
  obtain ⟨a, ha⟩ := hI.nonempty
  refine ⟨deriv u a * genCos γ a - γ * u a * genSin γ a,
    u a * genCos γ a - deriv u a * genSin γ a, fun x hx ↦ ?_⟩
  rw [hu.eq_shift_comb hI ha hx, genCos_sub, genSin_sub]; ring

end IsSecondOrderConstSolOn

/-- The Wronskian `deriv u * v - u * deriv v` of two solutions of `F'' = γ * F` on an open
interval `I` is constant on `I`. -/
theorem wronskian_const_of_isSecondOrderConstSolOn {I : Set ℝ} (hI : Real.IsOpenInterval I) {γ : ℝ}
    {u v : ℝ → ℝ} (hu : IsSecondOrderConstSolOn I γ u) (hv : IsSecondOrderConstSolOn I γ v)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    deriv u x * v x - u x * deriv v x = deriv u y * v y - u y * deriv v y := by
  let W : ℝ → ℝ := fun t ↦ deriv u t * v t - u t * deriv v t
  have hW_has : ∀ t ∈ I, HasDerivAt W 0 t := fun t ht ↦
    (((hu.hasDerivAt_deriv_of_sol hI ht).mul (hv.hasDerivAt_of_sol hI ht)).sub
      ((hu.hasDerivAt_of_sol hI ht).mul (hv.hasDerivAt_deriv_of_sol hI ht))).congr_deriv
      (by ring)
  exact eq_const_of_deriv_eq_zero hI
    (fun t ht ↦ (hW_has t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hW_has t ht).deriv) hx hy

/-- Existence of a constant value for the Wronskian of two solutions of `F'' = γ * F` on `I`. -/
theorem exists_wronskian_const_of_isSecondOrderConstSolOn {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {γ : ℝ} {u v : ℝ → ℝ} (hu : IsSecondOrderConstSolOn I γ u)
    (hv : IsSecondOrderConstSolOn I γ v) :
    ∃ c : ℝ, ∀ x ∈ I, deriv u x * v x - u x * deriv v x = c := by
  obtain ⟨a, ha⟩ := hI.nonempty
  exact ⟨deriv u a * v a - u a * deriv v a,
    fun x hx ↦ wronskian_const_of_isSecondOrderConstSolOn hI hu hv hx ha⟩

/-- `{genSin γ, genCos γ}` is linearly independent as functions on any open interval `I`. -/
theorem genSin_genCos_linearIndependent_on {I : Set ℝ} (hI : Real.IsOpenInterval I) (γ : ℝ)
    {c₁ c₂ : ℝ} (h : ∀ x ∈ I, c₁ * genSin γ x + c₂ * genCos γ x = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  obtain ⟨a, ha⟩ := hI.nonempty
  let f : ℝ → ℝ := fun x ↦ c₁ * genSin γ x + c₂ * genCos γ x
  have hf_eq : f =ᶠ[𝓝 a] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (isOpenInterval_mem_nhds hI ha) fun x hx ↦ h x hx
  have hfa : c₁ * genSin γ a + c₂ * genCos γ a = 0 := h a ha
  have hf'a : deriv f a = 0 := by rw [hf_eq.deriv_eq]; simp
  have hderiv : deriv f a = c₁ * genCos γ a + c₂ * (γ * genSin γ a) :=
    (((hasDerivAt_genSin γ a).const_mul c₁).add ((hasDerivAt_genCos γ a).const_mul c₂)).deriv
  rw [hderiv] at hf'a
  have hW : genCos γ a ^ 2 - γ * genSin γ a ^ 2 = 1 := genCos_sq_sub_mul_genSin_sq γ a
  constructor
  · linear_combination genCos γ a * hf'a - γ * genSin γ a * hfa - c₁ * hW
  · linear_combination genCos γ a * hfa - genSin γ a * hf'a - c₂ * hW

/-- Characterization of linear independence of two functions restricted to a set `I`. -/
theorem linearIndependent_pair_iff_on (I : Set ℝ) (u v : ℝ → ℝ) :
    LinearIndependent ℝ ![I.domRestrict u, I.domRestrict v] ↔
      ∀ c₁ c₂ : ℝ, (∀ x ∈ I, c₁ * u x + c₂ * v x = 0) → c₁ = 0 ∧ c₂ = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h c₁ c₂ hc
    have hsum : (∑ i : Fin 2, ![c₁, c₂] i • ![I.domRestrict u, I.domRestrict v] i) = 0 := by
      ext ⟨x, hx⟩
      simpa [Fin.sum_univ_two, Set.domRestrict_apply] using hc x hx
    exact ⟨h ![c₁, c₂] hsum 0, h ![c₁, c₂] hsum 1⟩
  · intro h g hg
    have hpt : ∀ x ∈ I, g 0 * u x + g 1 * v x = 0 := fun x hx ↦ by
      simpa [Fin.sum_univ_two, Set.domRestrict_apply] using congr_fun hg ⟨x, hx⟩
    obtain ⟨h0, h1⟩ := h (g 0) (g 1) hpt
    intro i
    fin_cases i <;> assumption

/-- Mathlib `LinearIndependent` formulation for `{genSin γ, genCos γ}` restricted to an open
interval `I`. -/
theorem linearIndependent_genSin_genCos {I : Set ℝ} (hI : Real.IsOpenInterval I) (γ : ℝ) :
    LinearIndependent ℝ ![I.domRestrict (genSin γ), I.domRestrict (genCos γ)] :=
  (linearIndependent_pair_iff_on I (genSin γ) (genCos γ)).mpr
    (fun _ _ ↦ genSin_genCos_linearIndependent_on hI γ)

/-- Two linearly independent solutions of `F'' = γ * F` on an open interval `I` have
nonvanishing Wronskian on `I`. -/
theorem wronskian_ne_zero_of_linearIndependent {I : Set ℝ} (hI : Real.IsOpenInterval I) {γ : ℝ}
    {u v : ℝ → ℝ} (hu : IsSecondOrderConstSolOn I γ u) (hv : IsSecondOrderConstSolOn I γ v)
    (hli : ∀ c₁ c₂ : ℝ, (∀ x ∈ I, c₁ * u x + c₂ * v x = 0) → c₁ = 0 ∧ c₂ = 0)
    {x : ℝ} (hx : x ∈ I) : deriv u x * v x - u x * deriv v x ≠ 0 := by
  intro hW
  by_cases hv0 : v x = 0 ∧ deriv v x = 0
  · exact one_ne_zero (hli 0 1 fun y hy ↦ by
      simpa using hv.eq_zero_of_eq_zero hI hx hv0.1 hv0.2 hy).2
  · have hsol : IsSecondOrderConstSolOn I γ (fun y ↦ v x * u y - u x * v y) :=
      (hu.smul (v x)).sub hI (hv.smul (u x))
    have hder : HasDerivAt (fun y ↦ v x * u y - u x * v y) 0 x :=
      (((hu.hasDerivAt_of_sol hI hx).const_mul (v x)).sub
        ((hv.hasDerivAt_of_sol hI hx).const_mul (u x))).congr_deriv (by linarith [hW])
    obtain ⟨hvx, hux⟩ := hli (v x) (-u x) fun y hy ↦ by
      have hy0 := hsol.eq_zero_of_eq_zero hI hx (by ring) hder.deriv hy; linarith
    rw [neg_eq_zero] at hux
    have hsol2 : IsSecondOrderConstSolOn I γ (fun y ↦ deriv v x * u y - deriv u x * v y) :=
      (hu.smul (deriv v x)).sub hI (hv.smul (deriv u x))
    have hder2 : HasDerivAt (fun y ↦ deriv v x * u y - deriv u x * v y) 0 x :=
      (((hu.hasDerivAt_of_sol hI hx).const_mul (deriv v x)).sub
        ((hv.hasDerivAt_of_sol hI hx).const_mul (deriv u x))).congr_deriv (by ring)
    obtain ⟨hdvx, _⟩ := hli (deriv v x) (-deriv u x) fun y hy ↦ by
      have hy0 := hsol2.eq_zero_of_eq_zero hI hx (by rw [hvx, hux]; ring) hder2.deriv hy; linarith
    exact hv0 ⟨hvx, hdvx⟩

/-- Canonical `LinearIndependent` version of `wronskian_ne_zero_of_linearIndependent`. -/
theorem wronskian_ne_zero_of_linearIndependent' {I : Set ℝ} (hI : Real.IsOpenInterval I) {γ : ℝ}
    {u v : ℝ → ℝ} (hu : IsSecondOrderConstSolOn I γ u) (hv : IsSecondOrderConstSolOn I γ v)
    (hli : LinearIndependent ℝ ![I.domRestrict u, I.domRestrict v])
    {x : ℝ} (hx : x ∈ I) : deriv u x * v x - u x * deriv v x ≠ 0 :=
  wronskian_ne_zero_of_linearIndependent hI hu hv ((linearIndependent_pair_iff_on I u v).mp hli) hx

/-- Two solutions of `F'' = γ * F` on an open interval `I` with nonvanishing Wronskian at some
point of `I` are linearly independent on `I`. -/
theorem linearIndependent_of_wronskian_ne_zero {I : Set ℝ} (hI : Real.IsOpenInterval I) {γ : ℝ}
    {u v : ℝ → ℝ} (hu : IsSecondOrderConstSolOn I γ u) (hv : IsSecondOrderConstSolOn I γ v)
    {x : ℝ} (hx : x ∈ I) (hW : deriv u x * v x - u x * deriv v x ≠ 0) :
    ∀ c₁ c₂ : ℝ, (∀ y ∈ I, c₁ * u y + c₂ * v y = 0) → c₁ = 0 ∧ c₂ = 0 := by
  intro c₁ c₂ hcomb
  let f : ℝ → ℝ := fun y ↦ c₁ * u y + c₂ * v y
  have hf_eq : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (isOpenInterval_mem_nhds hI hx) fun y hy ↦ hcomb y hy
  have hfx : c₁ * u x + c₂ * v x = 0 := hcomb x hx
  have hf'x : deriv f x = 0 := by rw [hf_eq.deriv_eq]; simp
  have hderiv : deriv f x = c₁ * deriv u x + c₂ * deriv v x :=
    (((hu.hasDerivAt_of_sol hI hx).const_mul c₁).add
      ((hv.hasDerivAt_of_sol hI hx).const_mul c₂)).deriv
  rw [hderiv] at hf'x
  have h1 : c₁ * (deriv u x * v x - u x * deriv v x) = 0 := by
    linear_combination v x * hf'x - deriv v x * hfx
  have h2 : c₂ * (deriv u x * v x - u x * deriv v x) = 0 := by
    linear_combination deriv u x * hfx - u x * hf'x
  exact ⟨(mul_eq_zero.mp h1).resolve_right hW, (mul_eq_zero.mp h2).resolve_right hW⟩

/-- Canonical `LinearIndependent` version of `linearIndependent_of_wronskian_ne_zero`. -/
theorem linearIndependent_of_wronskian_ne_zero' {I : Set ℝ} (hI : Real.IsOpenInterval I) {γ : ℝ}
    {u v : ℝ → ℝ} (hu : IsSecondOrderConstSolOn I γ u) (hv : IsSecondOrderConstSolOn I γ v)
    {x : ℝ} (hx : x ∈ I) (hW : deriv u x * v x - u x * deriv v x ≠ 0) :
    LinearIndependent ℝ ![I.domRestrict u, I.domRestrict v] :=
  (linearIndependent_pair_iff_on I u v).mpr
    (linearIndependent_of_wronskian_ne_zero hI hu hv hx hW)

/-- Scaling `(u, v)` on the left by `η ≠ 0` preserves
`LinearIndependent ℝ ![I.domRestrict u, I.domRestrict v]`. -/
theorem linearIndependent_pair_smul_left {I : Set ℝ} {u v : ℝ → ℝ} {η : ℝ} (hη : η ≠ 0)
    (hli : LinearIndependent ℝ ![I.domRestrict u, I.domRestrict v]) :
    LinearIndependent ℝ ![I.domRestrict (fun x ↦ η * u x), I.domRestrict (fun x ↦ η * v x)] := by
  rw [linearIndependent_pair_iff_on] at hli ⊢
  intro c₁ c₂ hcomb
  have hlin := hli (c₁ * η) (c₂ * η) fun x hx ↦ by linear_combination hcomb x hx
  exact ⟨(mul_eq_zero.mp hlin.1).resolve_right hη, (mul_eq_zero.mp hlin.2).resolve_right hη⟩

end

end Papers.arxiv_2303_10997
