module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Howard, "Shur type comparison theorems
   for affine curves with application to lattice point estimates", arXiv:2302.03809 (v1),
   https://arxiv.org/abs/2302.03809. Original paper copyright (c) 2023 Ralph Howard, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2302_03809.AffinePreliminaries
public import Papers.arxiv_2302_03809.LagrangeComparison

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Generalized Trigonometric Models, Sturm Non-Vanishing, and Third-Order Comparison Bounds

This module formalizes the constant-coefficient kernels, Sturm-type non-vanishing lemma,
forward-positivity criteria for third-order operators $y \mapsto y''' + \varkappa y'$, constant
affine curvature model curves, and sharp third-order initial value comparison bounds from Section 3
of Ralph Howard, *"Shur type comparison theorems for affine curves with application to lattice
point estimates"* (`arXiv:2302.03809v1`):

1. **Generalized trigonometric/hyperbolic functions** (`genCos` $\co_k$, `genSin` $\si_k$):
   derivatives `\eqref{trig_ders}`, Pythagorean identity `\eqref{trig_py}`, and addition formulas
   `\eqref{add_co}`–`\eqref{add_si}`.
2. **Constant-coefficient Lagrange kernels** (`prop:cont-kernels`): $P_k(s; r) = \si_k(s - r)$ for
   $y'' + k y$ and $Q_k(s; r)$ for $y''' + k y'$, together with their forward positivity.
3. **Sturm-type non-vanishing lemma** (`lem:Sturm`) and **three forward-positivity criteria**
   (`thm:3pos_conds`) for $y \mapsto y''' + \varkappa y'$.
4. **Constant affine curvature conic curves** (`lem:xbar,ybar`): $\overline{c}_k(s) =
   (\overline{x}_k(s), \overline{y}_k(s))$ on $x^2 + k y^2 - 2 y = 0$, and **third-order IVP
   comparison bounds with equality rigidity** (`prop:x_bd`, `prop:y_bd`).

## Main declarations

- `genCos`, `genSin`, `hasDerivAt_genCos`, `hasDerivAt_genSin`,
  `genCos_sq_add_mul_genSin_sq`, `genCos_add`, `genSin_add`.
- `constThirdKernel`, `lagrangeKernel_twoTermCoeff_two_zero_const`,
  `isForwardPositiveOn_lagrangeKernel_two_zero_const`,
  `lagrangeKernel_twoTermCoeff_three_one_const`, `constThirdKernel_nonneg`,
  `isForwardPositiveOn_lagrangeKernel_three_one_const_kernel`.
- `sturm_ne_zero_of_init_zero`, `sturm_ne_zero_of_deriv_zero`,
  `isForwardPositiveOn_lagrangeKernel_three_one_of_const`,
  `isForwardPositiveOn_lagrangeKernel_three_one_of_nonpos`,
  `isForwardPositiveOn_lagrangeKernel_three_one_of_le_const`.
- `modelX`, `modelY`, `modelConicCurve`, `isAffineUnitSpeedOn_modelConicCurve`,
  `affineCurvatureOn_modelConicCurve`, `modelConicCurve_mem_conic`,
  `modelX_bounds_and_rigidity`, `modelY_bounds_and_rigidity`.

## Source correspondence

- `affine_lattice.tex` (`arXiv:2302.03809v1`), Section 3:
  - Equations `\eqref{trig_ders}`–`\eqref{add_si}` (lines 691–728): `genCos`, `genSin`,
    `hasDerivAt_genCos`, `hasDerivAt_genSin`, `genCos_sq_add_mul_genSin_sq`, `genCos_add`,
    `genSin_add`.
  - Proposition 3.8 (`\label{prop:cont-kernels}`, lines 733–752):
    `lagrangeKernel_twoTermCoeff_two_zero_const`,
    `isForwardPositiveOn_lagrangeKernel_two_zero_const`,
    `lagrangeKernel_twoTermCoeff_three_one_const`,
    `isForwardPositiveOn_lagrangeKernel_three_one_const_kernel`.
  - Lemma 3.9 (`\label{lem:Sturm}`, lines 761–771): `sturm_ne_zero_of_init_zero`,
    `sturm_ne_zero_of_deriv_zero`.
  - Theorem 3.10 (`\label{thm:3pos_conds}`, lines 857–867):
    `isForwardPositiveOn_lagrangeKernel_three_one_of_const`,
    `isForwardPositiveOn_lagrangeKernel_three_one_of_nonpos`,
    `isForwardPositiveOn_lagrangeKernel_three_one_of_le_const`.
  - Lemma 3.11 (`\label{lem:xbar,ybar}`, lines 887–907): `modelX`, `modelY`, `modelConicCurve`,
    `modelX_ode_and_init`, `modelY_ode_and_init`, `isAffineUnitSpeedOn_modelConicCurve`,
    `affineCurvatureOn_modelConicCurve`, `modelConicCurve_mem_conic`.
  - Propositions 3.12 & 3.13 (`\label{prop:x_bd}`, `\label{prop:y_bd}`, lines 914–950):
    `modelX_bounds_and_rigidity`, `modelY_bounds_and_rigidity`.
-/

public section

open Set Filter intervalIntegral Affine
open scoped Matrix Topology ContDiff

namespace Papers.arxiv_2302_03809

section GeneralizedTrigonometry

/-- The generalized cosine function $\co_k(s)$ solving $y'' + k y = 0$ with $y(0) = 1, y'(0) = 0$
(Section 3, lines 699–703). -/
@[expose] noncomputable def genCos (k s : ℝ) : ℝ :=
  if 0 < k then Real.cos (Real.sqrt k * s)
  else if k = 0 then 1
  else Real.cosh (Real.sqrt (-k) * s)

/-- The generalized sine function $\si_k(s)$ solving $y'' + k y = 0$ with $y(0) = 0, y'(0) = 1$
(Section 3, lines 704–708). -/
@[expose] noncomputable def genSin (k s : ℝ) : ℝ :=
  if 0 < k then Real.sin (Real.sqrt k * s) / Real.sqrt k
  else if k = 0 then s
  else Real.sinh (Real.sqrt (-k) * s) / Real.sqrt (-k)

@[simp] theorem genCos_zero (k : ℝ) : genCos k 0 = 1 := by
  unfold genCos
  split_ifs <;> simp

@[simp] theorem genSin_zero (k : ℝ) : genSin k 0 = 0 := by
  unfold genSin
  split_ifs <;> simp

@[simp] theorem genCos_zero_coeff (s : ℝ) : genCos 0 s = 1 := by
  simp [genCos]

@[simp] theorem genSin_zero_coeff (s : ℝ) : genSin 0 s = s := by
  simp [genSin]

@[simp] theorem genCos_neg (k s : ℝ) : genCos k (-s) = genCos k s := by
  unfold genCos
  split_ifs <;> simp [Real.cos_neg, Real.cosh_neg]

@[simp] theorem genSin_neg (k s : ℝ) : genSin k (-s) = -genSin k s := by
  unfold genSin
  split_ifs <;> simp [Real.sin_neg, Real.sinh_neg, neg_div]

/-- First derivative $\co_k'(s) = -k\,\si_k(s)$ (`\eqref{trig_ders}`, line 712). -/
theorem hasDerivAt_genCos (k s : ℝ) : HasDerivAt (genCos k) (-k * genSin k s) s := by
  by_cases hk1 : 0 < k
  · have hsqrt_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk1).ne'
    have hsq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk1.le
    have hfun : genCos k = fun t ↦ Real.cos (Real.sqrt k * t) :=
      funext fun t ↦ by simp [genCos, hk1]
    rw [hfun]
    have hsin : genSin k s = Real.sin (Real.sqrt k * s) / Real.sqrt k := by simp [genSin, hk1]
    rw [hsin]
    refine ((Real.hasDerivAt_cos (Real.sqrt k * s)).comp s
      ((hasDerivAt_id' s).const_mul (Real.sqrt k))).congr_deriv ?_
    calc -Real.sin (Real.sqrt k * s) * (Real.sqrt k * 1)
        = -(Real.sqrt k * Real.sqrt k) * (Real.sin (Real.sqrt k * s) / Real.sqrt k) := by
          field_simp [hsqrt_ne]
      _ = -k * (Real.sin (Real.sqrt k * s) / Real.sqrt k) := by rw [hsq]
  · by_cases hk2 : k = 0
    · subst hk2
      have hfun : genCos 0 = fun _ ↦ (1 : ℝ) := funext fun _ ↦ by simp [genCos]
      rw [hfun, neg_zero, zero_mul]
      exact hasDerivAt_const s (1 : ℝ)
    · have hk_neg : k < 0 := lt_of_le_of_ne (not_lt.1 hk1) hk2
      have hneg_pos : 0 < -k := neg_pos.2 hk_neg
      have hsqrt_ne : Real.sqrt (-k) ≠ 0 := (Real.sqrt_pos.2 hneg_pos).ne'
      have hsq : Real.sqrt (-k) * Real.sqrt (-k) = -k := Real.mul_self_sqrt hneg_pos.le
      have hfun : genCos k = fun t ↦ Real.cosh (Real.sqrt (-k) * t) :=
        funext fun t ↦ by simp [genCos, hk1, hk2]
      rw [hfun]
      have hsin : genSin k s = Real.sinh (Real.sqrt (-k) * s) / Real.sqrt (-k) := by
        simp [genSin, hk1, hk2]
      rw [hsin]
      refine ((Real.hasDerivAt_cosh (Real.sqrt (-k) * s)).comp s
        ((hasDerivAt_id' s).const_mul (Real.sqrt (-k)))).congr_deriv ?_
      calc Real.sinh (Real.sqrt (-k) * s) * (Real.sqrt (-k) * 1)
          = (Real.sqrt (-k) * Real.sqrt (-k)) *
              (Real.sinh (Real.sqrt (-k) * s) / Real.sqrt (-k)) := by field_simp [hsqrt_ne]
        _ = -k * (Real.sinh (Real.sqrt (-k) * s) / Real.sqrt (-k)) := by rw [hsq]

/-- First derivative $\si_k'(s) = \co_k(s)$ (`\eqref{trig_ders}`, line 712). -/
theorem hasDerivAt_genSin (k s : ℝ) : HasDerivAt (genSin k) (genCos k s) s := by
  by_cases hk1 : 0 < k
  · have hsqrt_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk1).ne'
    have hfun : genSin k = fun t ↦ Real.sin (Real.sqrt k * t) / Real.sqrt k :=
      funext fun t ↦ by simp [genSin, hk1]
    rw [hfun]
    have hcos : genCos k s = Real.cos (Real.sqrt k * s) := by simp [genCos, hk1]
    rw [hcos]
    refine (((Real.hasDerivAt_sin (Real.sqrt k * s)).comp s
      ((hasDerivAt_id' s).const_mul (Real.sqrt k))).div_const (Real.sqrt k)).congr_deriv ?_
    field_simp [hsqrt_ne]
  · by_cases hk2 : k = 0
    · subst hk2
      have hfun : genSin 0 = id := funext fun _ ↦ by simp [genSin]
      rw [hfun, genCos_zero_coeff]
      exact hasDerivAt_id s
    · have hk_neg : k < 0 := lt_of_le_of_ne (not_lt.1 hk1) hk2
      have hneg_pos : 0 < -k := neg_pos.2 hk_neg
      have hsqrt_ne : Real.sqrt (-k) ≠ 0 := (Real.sqrt_pos.2 hneg_pos).ne'
      have hfun : genSin k = fun t ↦ Real.sinh (Real.sqrt (-k) * t) / Real.sqrt (-k) :=
        funext fun t ↦ by simp [genSin, hk1, hk2]
      rw [hfun]
      have hcos : genCos k s = Real.cosh (Real.sqrt (-k) * s) := by simp [genCos, hk1, hk2]
      rw [hcos]
      refine (((Real.hasDerivAt_sinh (Real.sqrt (-k) * s)).comp s
        ((hasDerivAt_id' s).const_mul (Real.sqrt (-k)))).div_const (Real.sqrt (-k))).congr_deriv ?_
      field_simp [hsqrt_ne]

theorem contDiff_genCos (k : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (genCos k) := by
  unfold genCos
  split_ifs
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact contDiff_const
  · exact Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)

theorem contDiff_genSin (k : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (genSin k) := by
  unfold genSin
  split_ifs
  · exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _
  · exact contDiff_id
  · exact (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const _

@[simp] theorem deriv_genCos (k : ℝ) : deriv (genCos k) = fun s ↦ -k * genSin k s :=
  funext fun s ↦ (hasDerivAt_genCos k s).deriv

@[simp] theorem deriv_genSin (k : ℝ) : deriv (genSin k) = genCos k :=
  funext fun s ↦ (hasDerivAt_genSin k s).deriv

theorem deriv_genCos_sub (k r : ℝ) :
    deriv (fun τ ↦ genCos k (τ - r)) = fun τ ↦ -k * genSin k (τ - r) :=
  funext fun τ ↦ by
    have hd := ((hasDerivAt_genCos k (τ - r)).comp τ ((hasDerivAt_id' τ).sub_const r)).deriv
    dsimp only [Function.comp_def] at hd
    linarith

theorem deriv_genSin_sub (k r : ℝ) :
    deriv (fun τ ↦ genSin k (τ - r)) = fun τ ↦ genCos k (τ - r) :=
  funext fun τ ↦ by
    have hd := ((hasDerivAt_genSin k (τ - r)).comp τ ((hasDerivAt_id' τ).sub_const r)).deriv
    dsimp only [Function.comp_def] at hd
    linarith

theorem deriv_genCos_add (k a : ℝ) :
    deriv (fun τ ↦ genCos k (a + τ)) = fun τ ↦ -k * genSin k (a + τ) :=
  funext fun τ ↦ by
    have hd := ((hasDerivAt_genCos k (a + τ)).comp τ ((hasDerivAt_id' τ).const_add a)).deriv
    dsimp only [Function.comp_def] at hd
    linarith

theorem deriv_genSin_add (k a : ℝ) :
    deriv (fun τ ↦ genSin k (a + τ)) = fun τ ↦ genCos k (a + τ) :=
  funext fun τ ↦ by
    have hd := ((hasDerivAt_genSin k (a + τ)).comp τ ((hasDerivAt_id' τ).const_add a)).deriv
    dsimp only [Function.comp_def] at hd
    linarith

/-- Generalized Pythagorean identity $\co_k(s)^2 + k\,\si_k(s)^2 = 1$ (`\eqref{trig_py}`,
line 713). -/
theorem genCos_sq_add_mul_genSin_sq (k s : ℝ) : genCos k s ^ 2 + k * genSin k s ^ 2 = 1 := by
  let g : ℝ → ℝ := fun t ↦ genCos k t ^ 2 + k * genSin k t ^ 2
  have hg : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have h1 := ((hasDerivAt_genCos k t).pow 2).add
      (((hasDerivAt_genSin k t).pow 2).const_mul k)
    refine h1.congr_deriv ?_
    ring
  have hconst : g s = g 0 := is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt)
    (fun t ↦ (hg t).deriv) s 0
  simpa [g] using hconst

/-- Generalized cosine addition formula $\co_k(a + s) = \co_k(a)\co_k(s) - k\,\si_k(a)\si_k(s)$
(`\eqref{add_co}`, line 714). -/
theorem genCos_add (k a s : ℝ) :
    genCos k (a + s) = genCos k a * genCos k s - k * genSin k a * genSin k s := by
  have hne : (univ : Set ℝ).Nontrivial := ⟨0, mem_univ 0, 1, mem_univ 1, zero_ne_one⟩
  let u₁ : ℝ → ℝ := fun t ↦ genCos k (a + t)
  let u₂ : ℝ → ℝ := fun t ↦ genCos k a * genCos k t - k * genSin k a * genSin k t
  have hu₁_cd : ContDiffOn ℝ 2 u₁ univ :=
    ((contDiff_genCos k 2).comp (contDiff_const.add contDiff_id)).contDiffOn
  have hu₂_cd : ContDiffOn ℝ 2 u₂ univ :=
    ((contDiff_const.mul (contDiff_genCos k 2)).sub
      (contDiff_const.mul (contDiff_genSin k 2))).contDiffOn
  have hu₁_d1 (t : ℝ) : HasDerivAt u₁ (-k * genSin k (a + t)) t :=
    ((hasDerivAt_genCos k (a + t)).comp t ((hasDerivAt_id' t).const_add a)).congr_deriv (by ring)
  have hu₂_d1 (t : ℝ) :
      HasDerivAt u₂ (-k * (genCos k a * genSin k t + genSin k a * genCos k t)) t := by
    refine (((hasDerivAt_genCos k t).const_mul (genCos k a)).sub
      ((hasDerivAt_genSin k t).const_mul (k * genSin k a))).congr_deriv ?_
    ring
  exact eq_on_of_monicLinearOp_eq (n := 2) (a := twoTermCoeff 2 0 (fun _ ↦ k))
    convex_univ.ordConnected hne (fun j ↦ by fin_cases j <;> exact continuousOn_const) hu₁_cd hu₂_cd
    (fun t _ ↦ by
      rw [monicLinearOp_twoTermCoeff (by decide), monicLinearOp_twoTermCoeff (by decide)]
      have h1 : iteratedDerivWithin 2 u₁ univ t = -k * u₁ t := by
        rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_univ (hu₁_cd.contDiffAt univ_mem)
          (mem_univ t), iteratedDeriv_succ, iteratedDeriv_one,
          show deriv u₁ = fun τ ↦ -k * genSin k (a + τ) from funext fun τ ↦ (hu₁_d1 τ).deriv,
          deriv_const_mul_field, deriv_genSin_add]
      have h2 : iteratedDerivWithin 2 u₂ univ t = -k * u₂ t := by
        rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_univ (hu₂_cd.contDiffAt univ_mem)
          (mem_univ t), iteratedDeriv_succ, iteratedDeriv_one,
          show deriv u₂ = fun τ ↦ -k * (genCos k a * genSin k τ + genSin k a * genCos k τ) from
            funext fun τ ↦ (hu₂_d1 τ).deriv]
        have hd2 := ((((hasDerivAt_genSin k t).const_mul (genCos k a)).add
          ((hasDerivAt_genCos k t).const_mul (genSin k a))).const_mul (-k)).deriv
        change deriv (fun τ ↦ -k * (genCos k a * genSin k τ + genSin k a * genCos k τ)) t = _ at hd2
        rw [hd2]
        dsimp only [u₂]; ring
      simp only [iteratedDerivWithin_zero]
      linarith)
    (mem_univ 0)
    (fun j hj ↦ by
      interval_cases j
      · simp [u₁, u₂]
      · rw [iteratedDerivWithin_one, iteratedDerivWithin_one,
          derivWithin_of_isOpen isOpen_univ (mem_univ 0),
          derivWithin_of_isOpen isOpen_univ (mem_univ 0), (hu₁_d1 0).deriv, (hu₂_d1 0).deriv]
        simp)
    s (mem_univ s)

/-- Generalized sine addition formula $\si_k(a + s) = \si_k(a)\co_k(s) + \co_k(a)\si_k(s)$
(`\eqref{add_si}`, line 715). -/
theorem genSin_add (k a s : ℝ) :
    genSin k (a + s) = genSin k a * genCos k s + genCos k a * genSin k s := by
  have hne : (univ : Set ℝ).Nontrivial := ⟨0, mem_univ 0, 1, mem_univ 1, zero_ne_one⟩
  let u₁ : ℝ → ℝ := fun t ↦ genSin k (a + t)
  let u₂ : ℝ → ℝ := fun t ↦ genSin k a * genCos k t + genCos k a * genSin k t
  have hu₁_cd : ContDiffOn ℝ 2 u₁ univ :=
    ((contDiff_genSin k 2).comp (contDiff_const.add contDiff_id)).contDiffOn
  have hu₂_cd : ContDiffOn ℝ 2 u₂ univ :=
    ((contDiff_const.mul (contDiff_genCos k 2)).add
      (contDiff_const.mul (contDiff_genSin k 2))).contDiffOn
  have hu₁_d1 (t : ℝ) : HasDerivAt u₁ (genCos k (a + t)) t :=
    ((hasDerivAt_genSin k (a + t)).comp t ((hasDerivAt_id' t).const_add a)).congr_deriv (by ring)
  have hu₂_d1 (t : ℝ) :
      HasDerivAt u₂ (-k * genSin k a * genSin k t + genCos k a * genCos k t) t := by
    refine (((hasDerivAt_genCos k t).const_mul (genSin k a)).add
      ((hasDerivAt_genSin k t).const_mul (genCos k a))).congr_deriv ?_
    ring
  exact eq_on_of_monicLinearOp_eq (n := 2) (a := twoTermCoeff 2 0 (fun _ ↦ k))
    convex_univ.ordConnected hne (fun j ↦ by fin_cases j <;> exact continuousOn_const) hu₁_cd hu₂_cd
    (fun t _ ↦ by
      rw [monicLinearOp_twoTermCoeff (by decide), monicLinearOp_twoTermCoeff (by decide)]
      have h1 : iteratedDerivWithin 2 u₁ univ t = -k * u₁ t := by
        rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_univ (hu₁_cd.contDiffAt univ_mem)
          (mem_univ t), iteratedDeriv_succ, iteratedDeriv_one,
          show deriv u₁ = fun τ ↦ genCos k (a + τ) from funext fun τ ↦ (hu₁_d1 τ).deriv,
          deriv_genCos_add]
      have h2 : iteratedDerivWithin 2 u₂ univ t = -k * u₂ t := by
        rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_univ (hu₂_cd.contDiffAt univ_mem)
          (mem_univ t), iteratedDeriv_succ, iteratedDeriv_one,
          show deriv u₂ = fun τ ↦ -k * genSin k a * genSin k τ + genCos k a * genCos k τ from
            funext fun τ ↦ (hu₂_d1 τ).deriv]
        have hd2 := (((hasDerivAt_genSin k t).const_mul (-k * genSin k a)).add
          ((hasDerivAt_genCos k t).const_mul (genCos k a))).deriv
        change deriv (fun τ ↦ -k * genSin k a * genSin k τ + genCos k a * genCos k τ) t = _ at hd2
        rw [hd2]
        dsimp only [u₂]; ring
      simp only [iteratedDerivWithin_zero]
      linarith)
    (mem_univ 0)
    (fun j hj ↦ by
      interval_cases j
      · simp [u₁, u₂]
      · rw [iteratedDerivWithin_one, iteratedDerivWithin_one,
          derivWithin_of_isOpen isOpen_univ (mem_univ 0),
          derivWithin_of_isOpen isOpen_univ (mem_univ 0), (hu₁_d1 0).deriv, (hu₂_d1 0).deriv]
        simp)
    s (mem_univ s)

theorem genSin_two_mul (k s : ℝ) : genSin k (2 * s) = 2 * genCos k s * genSin k s := by
  rw [two_mul, genSin_add]; ring

theorem genSin_pos_of_pos {k s : ℝ} (hs : 0 < s)
    (hk : k ≤ 0 ∨ s < Real.pi / Real.sqrt k) : 0 < genSin k s := by
  unfold genSin
  split_ifs with hk1 hk2
  · have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.2 hk1
    have hlt : Real.sqrt k * s < Real.pi := by
      rcases hk with hle | hlt
      · linarith
      · exact (lt_div_iff₀' hsqrt_pos).1 hlt
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hsqrt_pos hs) hlt) hsqrt_pos
  · exact hs
  · have hk_neg : k < 0 := lt_of_le_of_ne (not_lt.1 hk1) hk2
    have hsqrt_pos : 0 < Real.sqrt (-k) := Real.sqrt_pos.2 (neg_pos.2 hk_neg)
    exact div_pos (Real.sinh_pos_iff.2 (mul_pos hsqrt_pos hs)) hsqrt_pos

theorem genSin_nonneg_of_nonneg {k s : ℝ} (hs : 0 ≤ s)
    (hk : k ≤ 0 ∨ k ≤ (Real.pi / s) ^ 2) : 0 ≤ genSin k s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · rcases hk with hle | hle
    · exact (genSin_pos_of_pos hs_pos (Or.inl hle)).le
    · by_cases hk_pos : 0 < k
      · have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.2 hk_pos
        have hsqrt_le : Real.sqrt k ≤ Real.pi / s := by
          rw [← Real.sqrt_sq (div_nonneg Real.pi_pos.le hs_pos.le)]
          exact Real.sqrt_le_sqrt hle
        have hmul_le : Real.sqrt k * s ≤ Real.pi := (le_div_iff₀ hs_pos).1 hsqrt_le
        simp only [genSin, hk_pos, ↓reduceIte]
        exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hsqrt_pos.le hs) hmul_le)
          hsqrt_pos.le
      · exact (genSin_pos_of_pos hs_pos (Or.inl (not_lt.1 hk_pos))).le

theorem genCos_pos_of_nonneg {k s : ℝ} (hs : 0 ≤ s)
    (hk : k ≤ 0 ∨ s < Real.pi / (2 * Real.sqrt k)) : 0 < genCos k s := by
  unfold genCos
  split_ifs with hk1 hk2
  · have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.2 hk1
    have hlt : Real.sqrt k * s < Real.pi / 2 := by
      rcases hk with hle | hlt
      · linarith
      · have h1 := (lt_div_iff₀' (by positivity : 0 < 2 * Real.sqrt k)).1 hlt
        linarith
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith [mul_nonneg hsqrt_pos.le hs, Real.pi_pos], hlt⟩
  · exact zero_lt_one
  · exact Real.cosh_pos _

theorem genCos_nonneg_of_nonneg {k s : ℝ} (hs : 0 ≤ s)
    (hk : k ≤ 0 ∨ k ≤ (Real.pi / (2 * s)) ^ 2) : 0 ≤ genCos k s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · rcases hk with hle | hle
    · exact (genCos_pos_of_nonneg hs (Or.inl hle)).le
    · by_cases hk_pos : 0 < k
      · have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.2 hk_pos
        have hsqrt_le : Real.sqrt k ≤ Real.pi / (2 * s) := by
          rw [← Real.sqrt_sq (div_nonneg Real.pi_pos.le (by positivity))]
          exact Real.sqrt_le_sqrt hle
        have hmul_le : Real.sqrt k * s ≤ Real.pi / 2 := by
          have h1 := (le_div_iff₀ (by positivity : 0 < 2 * s)).1 hsqrt_le
          linarith
        simp only [genCos, hk_pos, ↓reduceIte]
        exact Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [mul_nonneg hsqrt_pos.le hs, Real.pi_pos], hmul_le⟩
      · exact (genCos_pos_of_nonneg hs (Or.inl (not_lt.1 hk_pos))).le

end GeneralizedTrigonometry

section ConstantCoefficientKernels

/-- **Proposition 3.8(a) (`\label{prop:cont-kernels}`, lines 736–739):** the Lagrange kernel for
the constant-coefficient second-order operator $y \mapsto y'' + k y$ is
$P_k(s; r) = \si_k(s - r)$. -/
theorem lagrangeKernel_twoTermCoeff_two_zero_const {I : Set ℝ} (hI : I.OrdConnected)
    (hne : I.Nontrivial) (k : ℝ) {r s : ℝ} (hr : r ∈ I) (hs : s ∈ I) :
    lagrangeKernel 2 (twoTermCoeff 2 0 (fun _ ↦ k)) s r = genSin k (s - r) := by
  have hud := ordConnected_uniqueDiffOn hI hne
  let y : ℝ → ℝ := fun u ↦ genSin k (u - r)
  have hy_glob : ContDiff ℝ 2 y := (contDiff_genSin k 2).comp (contDiff_id.sub contDiff_const)
  have hy_d1 (u : ℝ) : HasDerivAt y (genCos k (u - r)) u := by
    have hd := (hasDerivAt_genSin k (u - r)).comp u ((hasDerivAt_id' u).sub_const r)
    exact hd.congr_deriv (by ring)
  refine (eq_lagrangeKernel_of_monicLinearOp_eq_zero (by decide) hI hne
    (fun j ↦ by fin_cases j <;> exact continuousOn_const) hr hy_glob.contDiffOn
    (fun u hu ↦ ?_) (fun j hj ↦ ?_) ?_ s hs).symm
  · rw [monicLinearOp_twoTermCoeff (by decide), iteratedDerivWithin_zero]
    have h2 : iteratedDerivWithin 2 y I u = -k * y u := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hud hy_glob.contDiffAt hu,
        iteratedDeriv_succ, iteratedDeriv_one,
        show deriv y = fun τ ↦ genCos k (τ - r) from funext fun τ ↦ (hy_d1 τ).deriv,
        deriv_genCos_sub]
    linarith
  · interval_cases j
    simp [y]
  · change iteratedDerivWithin 1 y I r = 1
    rw [iteratedDerivWithin_one, (hy_d1 r).hasDerivWithinAt.derivWithin (hud r hr)]
    simp

/-- Forward positivity of the constant-coefficient second-order Lagrange kernel on `[a, b]`
(**Proposition 3.8(a)**, lines 740–742). -/
theorem isForwardPositiveOn_lagrangeKernel_two_zero_const {a b : ℝ} (hab : a < b) {k : ℝ}
    (hk : k ≤ 0 ∨ k ≤ (Real.pi / (b - a)) ^ 2) :
    IsForwardPositiveOn (lagrangeKernel 2 (twoTermCoeff 2 0 (fun _ ↦ k))) (Icc a b) := by
  have hne : (Icc a b).Nontrivial := ⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩
  intro r hr s hs hrs
  rw [lagrangeKernel_twoTermCoeff_two_zero_const ordConnected_Icc hne k hr hs]
  refine genSin_nonneg_of_nonneg (sub_nonneg.2 hrs.le) (hk.imp_right fun hle ↦ hle.trans ?_)
  have h1 : Real.pi / (b - a) ≤ Real.pi / (s - r) :=
    div_le_div_of_nonneg_left Real.pi_pos.le (sub_pos.2 hrs) (by linarith [hr.1, hs.2])
  exact pow_le_pow_left₀ (div_nonneg Real.pi_pos.le (sub_pos.2 hab).le) h1 2

/-- The constant-coefficient third-order Lagrange kernel $Q_k(s; r)$ for $y \mapsto y''' + k y'$
(**Proposition 3.8(b)**, lines 745–748). -/
@[expose] noncomputable def constThirdKernel (k s r : ℝ) : ℝ :=
  if k = 0 then (s - r) ^ 2 / 2 else (1 - genCos k (s - r)) / k

@[simp] theorem constThirdKernel_zero (s r : ℝ) :
    constThirdKernel 0 s r = (s - r) ^ 2 / 2 := by
  simp [constThirdKernel]

theorem constThirdKernel_of_ne_zero {k : ℝ} (hk : k ≠ 0) (s r : ℝ) :
    constThirdKernel k s r = (1 - genCos k (s - r)) / k := by
  simp [constThirdKernel, hk]

/-- First derivative of $s \mapsto Q_k(s; r)$ is $\si_k(s - r)$ for all $k \in \mathbb{R}$. -/
theorem hasDerivAt_constThirdKernel (k s r : ℝ) :
    HasDerivAt (fun u ↦ constThirdKernel k u r) (genSin k (s - r)) s := by
  by_cases hk : k = 0
  · subst hk
    have hfun : (fun u ↦ constThirdKernel 0 u r) = fun u ↦ (u - r) ^ 2 / 2 :=
      funext fun u ↦ constThirdKernel_zero u r
    rw [hfun, genSin_zero_coeff]
    exact (((hasDerivAt_id' s).sub_const r).pow 2 |>.div_const 2).congr_deriv (by ring)
  · have hfun : (fun u ↦ constThirdKernel k u r) = fun u ↦ (1 - genCos k (u - r)) / k :=
      funext fun u ↦ constThirdKernel_of_ne_zero hk u r
    rw [hfun]
    have h1 := (((hasDerivAt_const s (1 : ℝ)).sub
      ((hasDerivAt_genCos k (s - r)).comp s ((hasDerivAt_id' s).sub_const r))).div_const k)
    refine h1.congr_deriv ?_
    field_simp [hk]; ring

theorem contDiff_constThirdKernel (k : ℝ) (n : WithTop ℕ∞) (r : ℝ) :
    ContDiff ℝ n (fun u ↦ constThirdKernel k u r) := by
  unfold constThirdKernel
  split_ifs
  · exact ((contDiff_id.sub contDiff_const).pow 2).div_const 2
  · exact (contDiff_const.sub
      ((contDiff_genCos k n).comp (contDiff_id.sub contDiff_const))).div_const _

/-- **Proposition 3.8(b) (`\label{prop:cont-kernels}`, lines 743–749):** the Lagrange kernel for
$y \mapsto y''' + k y'$ is $Q_k(s; r)$ on every nontrivial order-connected interval $I$. -/
theorem lagrangeKernel_twoTermCoeff_three_one_const {I : Set ℝ} (hI : I.OrdConnected)
    (hne : I.Nontrivial) (k : ℝ) {r s : ℝ} (hr : r ∈ I) (hs : s ∈ I) :
    lagrangeKernel 3 (twoTermCoeff 3 1 (fun _ ↦ k)) s r = constThirdKernel k s r := by
  have hud := ordConnected_uniqueDiffOn hI hne
  let y : ℝ → ℝ := fun u ↦ constThirdKernel k u r
  have hy_glob : ContDiff ℝ 3 y := contDiff_constThirdKernel k 3 r
  refine (eq_lagrangeKernel_of_monicLinearOp_eq_zero (by decide) hI hne
    (fun j ↦ by fin_cases j <;> exact continuousOn_const) hr hy_glob.contDiffOn
    (fun u hu ↦ ?_) (fun j hj ↦ ?_) ?_ s hs).symm
  · rw [monicLinearOp_twoTermCoeff (by decide)]
    have h1 : iteratedDerivWithin 1 y I u = genSin k (u - r) := by
      rw [iteratedDerivWithin_one]
      exact (hasDerivAt_constThirdKernel k u r).hasDerivWithinAt.derivWithin (hud u hu)
    have h3 : iteratedDerivWithin 3 y I u = -k * genSin k (u - r) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hud hy_glob.contDiffAt hu,
        iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
        show deriv y = fun τ ↦ genSin k (τ - r) from
          funext fun τ ↦ (hasDerivAt_constThirdKernel k τ r).deriv,
        deriv_genSin_sub, deriv_genCos_sub]
    rw [h1, h3]; ring
  · interval_cases j
    · simp [y, constThirdKernel]
    · rw [iteratedDerivWithin_one, (hasDerivAt_constThirdKernel k r r).hasDerivWithinAt.derivWithin
        (hud r hr)]
      simp
  · change iteratedDerivWithin 2 y I r = 1
    rw [iteratedDerivWithin_eq_iteratedDeriv hud ((contDiff_constThirdKernel k 2 r).contDiffAt) hr,
      iteratedDeriv_succ, iteratedDeriv_one,
      show deriv y = fun τ ↦ genSin k (τ - r) from
        funext fun τ ↦ (hasDerivAt_constThirdKernel k τ r).deriv,
      deriv_genSin_sub]
    simp

/-- Global nonnegativity $Q_k(s; r) \ge 0$ for all $k, s, r \in \mathbb{R}$, hence forward
positivity on every interval (**Proposition 3.8(b)**, line 750). -/
theorem constThirdKernel_nonneg (k s r : ℝ) : 0 ≤ constThirdKernel k s r := by
  unfold constThirdKernel genCos
  split_ifs with hk0 hkpos
  · positivity
  · exact div_nonneg (sub_nonneg.2 (Real.cos_le_one _)) hkpos.le
  · have hk_neg : k < 0 := lt_of_le_of_ne (not_lt.1 hkpos) hk0
    exact div_nonneg_of_nonpos (sub_nonpos.2 (Real.one_le_cosh _)) hk_neg.le

theorem isForwardPositiveOn_lagrangeKernel_three_one_const_kernel (I : Set ℝ) (k : ℝ) :
    IsForwardPositiveOn (lagrangeKernel 3 (twoTermCoeff 3 1 (fun _ ↦ k))) I := by
  intro r hr s hs hrs
  have hI : (Icc r s).OrdConnected := ordConnected_Icc
  have hne : (Icc r s).Nontrivial := ⟨r, left_mem_Icc.2 hrs.le, s, right_mem_Icc.2 hrs.le, hrs.ne⟩
  rw [lagrangeKernel_twoTermCoeff_three_one_const hI hne k
    (left_mem_Icc.2 hrs.le) (right_mem_Icc.2 hrs.le)]
  exact constThirdKernel_nonneg k s r

end ConstantCoefficientKernels

section SturmAndThirdOrderPositivity

private lemma exists_smallest_zero_of_pos_right {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_pos_near : ∃ δ > 0, ∀ s ∈ Ioo a (min b (a + δ)), 0 < u s)
    (hz : ∃ s ∈ Ioo a b, u s = 0) :
    ∃ bStar ∈ Ioo a b, u bStar = 0 ∧ ∀ s ∈ Ioo a bStar, 0 < u s := by
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := hz
  obtain ⟨δ, hδ_pos, hδ⟩ := hu_pos_near
  let a₁ := min b (a + δ / 2)
  have ha₁_gt : a < a₁ := lt_min hab (by linarith)
  have ha₁_lt_b : a₁ < b := by
    by_cases hle : b ≤ a + δ / 2
    · have : a₁ = b := min_eq_left hle
      exfalso
      have hs₀_in : s₀ ∈ Ioo a (min b (a + δ)) :=
        ⟨hs₀_mem.1, lt_min hs₀_mem.2 (by linarith [hs₀_mem.2])⟩
      exact (hδ s₀ hs₀_in).ne' hs₀_eq
    · push Not at hle
      have : a₁ = a + δ / 2 := min_eq_right hle.le
      linarith
  have ha₁_pos : 0 < u a₁ :=
    hδ a₁ ⟨ha₁_gt, lt_min ha₁_lt_b (by linarith [min_le_right b (a + δ / 2)])⟩
  let Z' := {s ∈ Icc a₁ b | u s = 0}
  have hs₀_ge : a₁ ≤ s₀ := by
    by_contra hlt
    push Not at hlt
    exact (hδ s₀ ⟨hs₀_mem.1, lt_of_lt_of_le hlt (min_le_min_left b (by linarith))⟩).ne' hs₀_eq
  have hZ'_ne : Z'.Nonempty := ⟨s₀, ⟨hs₀_ge, hs₀_mem.2.le⟩, hs₀_eq⟩
  have hZ'_closed : IsClosed Z' := by
    have heq : Z' = Icc a₁ b ∩ (Icc a b ∩ u ⁻¹' {0}) := by
      ext x
      simp only [Z', mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, ⟨⟨ha₁_gt.le.trans h1, h2⟩, h3⟩⟩,
        fun ⟨⟨h1, h2⟩, _, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq]
    exact isClosed_Icc.inter (hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
  have hZ'_bdd : BddBelow Z' := ⟨a₁, fun _ h ↦ h.1.1⟩
  have hbStar_mem : sInf Z' ∈ Z' := hZ'_closed.csInf_mem hZ'_ne hZ'_bdd
  have hbStar_le_s₀ : sInf Z' ≤ s₀ := csInf_le hZ'_bdd ⟨⟨hs₀_ge, hs₀_mem.2.le⟩, hs₀_eq⟩
  refine ⟨sInf Z', ⟨ha₁_gt.trans_le hbStar_mem.1.1, hbStar_le_s₀.trans_lt hs₀_mem.2⟩,
    hbStar_mem.2, ?_⟩
  intro s hs
  by_contra hle
  push Not at hle
  have hs_ge_a₁ : a₁ ≤ s := by
    by_contra hlt
    push Not at hlt
    exact absurd (hδ s ⟨hs.1, lt_of_lt_of_le hlt (min_le_min_left b (by linarith))⟩) (not_lt.2 hle)
  obtain ⟨c, hc_mem, hc_zero⟩ := intermediate_value_Icc' hs_ge_a₁
    (hu_cont.mono (Icc_subset_Icc ha₁_gt.le (hs.2.le.trans hbStar_mem.1.2))) ⟨hle, ha₁_pos.le⟩
  have hc_lt : c < sInf Z' := lt_of_le_of_lt hc_mem.2 hs.2
  exact hc_lt.not_ge (csInf_le hZ'_bdd
    ⟨⟨hc_mem.1, hc_mem.2.trans (hs.2.le.trans hbStar_mem.1.2)⟩, hc_zero⟩)

private lemma ae_Ioo_of_forall_Ioo {a b : ℝ} {P : ℝ → Prop} (hP : ∀ s ∈ Ioo a b, P s) :
    ∀ᵐ s ∂(MeasureTheory.volume.restrict (Icc a b)), P s := by
  have hdiff : (Icc a b \ Ioo a b) ⊆ ({a, b} : Set ℝ) := by
    rintro s ⟨hs_cc, hs_oo⟩
    simp only [mem_Ioo, not_and_or, not_lt] at hs_oo
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases hs_oo with h1 | h2
    · exact Or.inl (le_antisymm h1 hs_cc.1)
    · exact Or.inr (le_antisymm hs_cc.2 h2)
  have hnull : MeasureTheory.volume (Icc a b \ Ioo a b) = 0 :=
    MeasureTheory.measure_mono_null hdiff ((Set.toFinite ({a, b} : Set ℝ)).measure_zero _)
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  have hae : ∀ᵐ s ∂MeasureTheory.volume, s ∉ Icc a b \ Ioo a b :=
    MeasureTheory.ae_iff.2 (by
      have heq : {a_1 | ¬a_1 ∉ Icc a b \ Ioo a b} = Icc a b \ Ioo a b := by
        ext x; exact not_not
      rw [heq]; exact hnull)
  filter_upwards [hae] with s hs_not hs_cc
  by_cases hs_oo : s ∈ Ioo a b
  · exact hP s hs_oo
  · exact absurd ⟨hs_cc, hs_oo⟩ hs_not

/-- **Lemma 3.9(a) (`\label{lem:Sturm}`, lines 766–767):** if $u \in C^2([a, b])$ ($a < b$) solves
$u'' + \varkappa u = 0$ with $\varkappa \le k_0$ on $[a, b]$, $u(a) = 0$, $u'(a) \neq 0$, and
$k_0 \le 0$ or $k_0 \le (\pi / (b - a))^2$, then $u(s) \neq 0$ for all $s \in (a, b)$ (and
$u(s) > 0$ on $(a, b)$ when $u'(a) > 0$). -/
theorem sturm_pos_of_init_zero_of_deriv_pos {a b k₀ : ℝ} (hab : a < b) {κ u : ℝ → ℝ}
    (hκ_cont : ContinuousOn κ (Icc a b)) (hu : ContDiffOn ℝ 2 u (Icc a b))
    (hu_ode : ∀ s ∈ Icc a b, iteratedDerivWithin 2 u (Icc a b) s + κ s * u s = 0)
    (hκ_le : ∀ s ∈ Icc a b, κ s ≤ k₀) (hua : u a = 0)
    (hu'a : 0 < derivWithin u (Icc a b) a)
    (hk₀ : k₀ ≤ 0 ∨ k₀ ≤ (Real.pi / (b - a)) ^ 2) :
    ∀ s ∈ Ioo a b, 0 < u s := by
  have hud := uniqueDiffOn_Icc hab
  have hu'a_has : HasDerivWithinAt u (derivWithin u (Icc a b) a) (Icc a b) a :=
    (hu.differentiableOn (by decide) a (left_mem_Icc.2 hab.le)).hasDerivWithinAt
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ s ∈ Ioo a (min b (a + δ)), 0 < u s := by
    have hlim := hasDerivWithinAt_iff_tendsto_slope.1 hu'a_has
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := hlim (derivWithin u (Icc a b) a / 2) (half_pos hu'a)
    refine ⟨δ, hδ_pos, fun s hs ↦ ?_⟩
    have hs_mem : s ∈ Icc a b \ {a} :=
      ⟨⟨hs.1.le, hs.2.le.trans (min_le_left _ _)⟩, ne_of_gt hs.1⟩
    have hdist : dist s a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]
      linarith [hs.2, min_le_right b (a + δ)]
    have hb := hδ_ball hs_mem hdist
    rw [Real.dist_eq, abs_lt, slope_def_field, hua, sub_zero] at hb
    have hquot : 0 < u s / (s - a) := by linarith [hb.1]
    exact (div_pos_iff_of_pos_right (sub_pos.2 hs.1)).1 hquot
  by_contra hnot
  push Not at hnot
  obtain ⟨s₀, hs₀_mem, hs₀_le⟩ := hnot
  have hz : ∃ s ∈ Ioo a b, u s = 0 := by
    rcases eq_or_lt_of_le hs₀_le with h0 | hneg
    · exact ⟨s₀, hs₀_mem, h0⟩
    · let a₁ := min b (a + δ / 2)
      have ha₁_gt : a < a₁ := lt_min hab (by linarith)
      have ha₁_lt_b : a₁ < b := by
        by_cases hle : b ≤ a + δ / 2
        · exfalso
          exact (hδ s₀ ⟨hs₀_mem.1, lt_min hs₀_mem.2 (by linarith [hs₀_mem.2])⟩).ne'
            (le_antisymm hs₀_le (le_of_lt (hδ s₀
              ⟨hs₀_mem.1, lt_min hs₀_mem.2 (by linarith [hs₀_mem.2])⟩)))
        · push Not at hle
          have : a₁ = a + δ / 2 := min_eq_right hle.le
          linarith
      have ha₁_pos : 0 < u a₁ :=
        hδ a₁ ⟨ha₁_gt, lt_min ha₁_lt_b (by linarith [min_le_right b (a + δ / 2)])⟩
      have ha₁_lt_s₀ : a₁ < s₀ := by
        by_contra hle; push Not at hle
        exact hneg.not_ge (hδ s₀ ⟨hs₀_mem.1, lt_of_le_of_lt hle
          (lt_min ha₁_lt_b (by linarith [min_le_right b (a + δ / 2)]))⟩).le
      obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' ha₁_lt_s₀.le
        (hu.continuousOn.mono (Icc_subset_Icc ha₁_gt.le hs₀_mem.2.le)) ⟨hneg.le, ha₁_pos.le⟩
      exact ⟨c, ⟨ha₁_gt.trans_le hc_mem.1, hc_mem.2.trans_lt hs₀_mem.2⟩, hc_eq⟩
  obtain ⟨bStar, hbStar_mem, hbStar_zero, hbStar_pos⟩ :=
    exists_smallest_zero_of_pos_right hab hu.continuousOn ⟨δ, hδ_pos, hδ⟩ hz
  let c₀ := derivWithin u (Icc a b) a
  let uBar : ℝ → ℝ := fun s ↦ c₀ * genSin k₀ (s - a)
  have huBar_glob : ContDiff ℝ 2 uBar :=
    contDiff_const.mul ((contDiff_genSin k₀ 2).comp (contDiff_id.sub contDiff_const))
  have huBar_d1 (s : ℝ) : HasDerivAt uBar (c₀ * genCos k₀ (s - a)) s := by
    have hd := ((hasDerivAt_genSin k₀ (s - a)).comp s ((hasDerivAt_id' s).sub_const a)).const_mul c₀
    exact hd.congr_deriv (by ring)
  have hcomp := comparison_ge_of_le_coeff (n := 2) (ℓ := 0) hbStar_mem.1 (by decide)
    (hκ_cont.mono (Icc_subset_Icc le_rfl hbStar_mem.2.le))
    continuousOn_const continuousOn_const
    (hu.mono (Icc_subset_Icc le_rfl hbStar_mem.2.le)) huBar_glob.contDiffOn
    (fun s hs ↦ by
      have hsub : Icc a bStar ⊆ Icc a b := Icc_subset_Icc le_rfl hbStar_mem.2.le
      have h2 :
          iteratedDerivWithin 2 u (Icc a bStar) s = iteratedDerivWithin 2 u (Icc a b) s := by
        rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hbStar_mem.1) hud hu hs]
      simp only [iteratedDerivWithin_zero]
      rw [h2]; exact hu_ode s (hsub hs))
    (fun s hs ↦ by
      simp only [iteratedDerivWithin_zero]
      have h2 : iteratedDerivWithin 2 uBar (Icc a bStar) s = -k₀ * uBar s := by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hbStar_mem.1)
            huBar_glob.contDiffAt hs, iteratedDeriv_succ, iteratedDeriv_one,
          show deriv uBar = fun τ ↦ c₀ * genCos k₀ (τ - a) from funext fun τ ↦ (huBar_d1 τ).deriv,
          deriv_const_mul_field, deriv_genCos_sub]
        dsimp only [uBar]; ring
      linarith)
    (fun j hj ↦ by
      interval_cases j
      · simp [uBar, hua]
      · rw [iteratedDerivWithin_one, iteratedDerivWithin_one,
          (huBar_d1 a).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc hbStar_mem.1 a (left_mem_Icc.2 hbStar_mem.1.le))]
        have hd_sub : derivWithin u (Icc a bStar) a = derivWithin u (Icc a b) a :=
          ((hu.differentiableOn (by decide) a (left_mem_Icc.2 hab.le)).hasDerivWithinAt.mono
            (Icc_subset_Icc le_rfl hbStar_mem.2.le)).derivWithin
            (uniqueDiffOn_Icc hbStar_mem.1 a (left_mem_Icc.2 hbStar_mem.1.le))
        simp [hd_sub, c₀])
    (isForwardPositiveOn_lagrangeKernel_two_zero_const hbStar_mem.1
      (hk₀.imp_right fun hle ↦ hle.trans (by
        have h1 : Real.pi / (b - a) ≤ Real.pi / (bStar - a) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (sub_pos.2 hbStar_mem.1)
            (by linarith [hbStar_mem.2])
        exact pow_le_pow_left₀ (div_nonneg Real.pi_pos.le (sub_pos.2 hab).le) h1 2)))
    (ae_Ioo_of_forall_Ioo fun s hs ↦ by simpa [iteratedDerivWithin_zero] using hbStar_pos s hs)
    (fun s hs ↦ hκ_le s ⟨hs.1, hs.2.trans hbStar_mem.2.le⟩)
    bStar (right_mem_Icc.2 hbStar_mem.1.le)
  rw [hbStar_zero] at hcomp
  have huBar_pos : 0 < uBar bStar := by
    refine mul_pos hu'a (genSin_pos_of_pos (sub_pos.2 hbStar_mem.1) ?_)
    rcases hk₀ with hle | hle
    · exact Or.inl hle
    · by_cases hk_pos : 0 < k₀
      · right
        have hsqrt_pos : 0 < Real.sqrt k₀ := Real.sqrt_pos.2 hk_pos
        have hsqrt_le : Real.sqrt k₀ ≤ Real.pi / (b - a) := by
          rw [← Real.sqrt_sq (div_nonneg Real.pi_pos.le (sub_pos.2 hab).le)]
          exact Real.sqrt_le_sqrt hle
        have hba_le : b - a ≤ Real.pi / Real.sqrt k₀ := by
          rw [le_div_iff₀ hsqrt_pos]
          linarith [(le_div_iff₀ (sub_pos.2 hab)).1 hsqrt_le]
        exact (sub_lt_sub_right hbStar_mem.2 a).trans_le hba_le
      · exact Or.inl (not_lt.1 hk_pos)
  linarith

theorem sturm_ne_zero_of_init_zero {a b k₀ : ℝ} (hab : a < b) {κ u : ℝ → ℝ}
    (hκ_cont : ContinuousOn κ (Icc a b)) (hu : ContDiffOn ℝ 2 u (Icc a b))
    (hu_ode : ∀ s ∈ Icc a b, iteratedDerivWithin 2 u (Icc a b) s + κ s * u s = 0)
    (hκ_le : ∀ s ∈ Icc a b, κ s ≤ k₀) (hua : u a = 0)
    (hu'a : derivWithin u (Icc a b) a ≠ 0)
    (hk₀ : k₀ ≤ 0 ∨ k₀ ≤ (Real.pi / (b - a)) ^ 2) :
    ∀ s ∈ Ioo a b, u s ≠ 0 := by
  have hud := uniqueDiffOn_Icc hab
  rcases lt_or_gt_of_ne hu'a with hneg | hpos
  · intro s hs hzero
    have hdn : derivWithin (fun x ↦ -u x) (Icc a b) a = -derivWithin u (Icc a b) a :=
      ((hu.differentiableOn (by decide) a (left_mem_Icc.2 hab.le)).hasDerivWithinAt.neg).derivWithin
        (hud a (left_mem_Icc.2 hab.le))
    have hneg_pos := sturm_pos_of_init_zero_of_deriv_pos hab hκ_cont hu.neg
      (fun t ht ↦ by
        change iteratedDerivWithin 2 (-u) (Icc a b) t + κ t * (-u) t = 0
        rw [iteratedDerivWithin_neg]
        simp only [Pi.neg_apply]; linarith [hu_ode t ht])
      hκ_le (by simp [hua]) (by linarith) hk₀ s hs
    simp [hzero] at hneg_pos
  · exact fun s hs hzero ↦
      (sturm_pos_of_init_zero_of_deriv_pos hab hκ_cont hu hu_ode hκ_le hua hpos hk₀ s hs).ne' hzero

/-- **Lemma 3.9(b) (`\label{lem:Sturm}`, lines 768–769):** if $u \in C^2([a, b])$ ($a < b$) solves
$u'' + \varkappa u = 0$ with $\varkappa \le k_0$ on $[a, b]$, $u(a) \neq 0$, $u'(a) = 0$, and
$k_0 \le 0$ or $k_0 \le (\pi / (2(b - a)))^2$, then $u(s) \neq 0$ for all $s \in (a, b)$ (and
$u(s) > 0$ on $[a, b)$ when $u(a) > 0$). -/
theorem sturm_pos_of_deriv_zero_of_init_pos {a b k₀ : ℝ} (hab : a < b) {κ u : ℝ → ℝ}
    (hκ_cont : ContinuousOn κ (Icc a b)) (hu : ContDiffOn ℝ 2 u (Icc a b))
    (hu_ode : ∀ s ∈ Icc a b, iteratedDerivWithin 2 u (Icc a b) s + κ s * u s = 0)
    (hκ_le : ∀ s ∈ Icc a b, κ s ≤ k₀) (hua : 0 < u a)
    (hu'a : derivWithin u (Icc a b) a = 0)
    (hk₀ : k₀ ≤ 0 ∨ k₀ ≤ (Real.pi / (2 * (b - a))) ^ 2) :
    ∀ s ∈ Ico a b, 0 < u s := by
  have hud := uniqueDiffOn_Icc hab
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ s ∈ Ioo a (min b (a + δ)), 0 < u s := by
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.1
      (hu.continuousOn a (left_mem_Icc.2 hab.le)) (u a / 2) (half_pos hua)
    refine ⟨δ, hδ_pos, fun s hs ↦ ?_⟩
    have hb := hδ_ball ⟨hs.1.le, hs.2.le.trans (min_le_left _ _)⟩ (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]
      linarith [hs.2, min_le_right b (a + δ)])
    rw [Real.dist_eq, abs_lt] at hb; linarith [hb.1]
  by_contra hnot
  push Not at hnot
  obtain ⟨s₀, hs₀_mem, hs₀_le⟩ := hnot
  have hs₀_gt_a : a < s₀ := lt_of_le_of_ne hs₀_mem.1 fun h ↦ by subst h; linarith
  have hz : ∃ s ∈ Ioo a b, u s = 0 := by
    rcases eq_or_lt_of_le hs₀_le with h0 | hneg
    · exact ⟨s₀, ⟨hs₀_gt_a, hs₀_mem.2⟩, h0⟩
    · obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hs₀_gt_a.le
        (hu.continuousOn.mono (Icc_subset_Icc le_rfl hs₀_mem.2.le)) ⟨hneg.le, hua.le⟩
      have hc_gt : a < c := lt_of_le_of_ne hc_mem.1 fun h ↦ by subst h; linarith
      exact ⟨c, ⟨hc_gt, hc_mem.2.trans_lt hs₀_mem.2⟩, hc_eq⟩
  obtain ⟨bStar, hbStar_mem, hbStar_zero, hbStar_pos⟩ :=
    exists_smallest_zero_of_pos_right hab hu.continuousOn ⟨δ, hδ_pos, hδ⟩ hz
  let uBar : ℝ → ℝ := fun s ↦ u a * genCos k₀ (s - a)
  have huBar_glob : ContDiff ℝ 2 uBar :=
    contDiff_const.mul ((contDiff_genCos k₀ 2).comp (contDiff_id.sub contDiff_const))
  have huBar_d1 (s : ℝ) : HasDerivAt uBar (u a * (-k₀ * genSin k₀ (s - a))) s := by
    have hd :=
      ((hasDerivAt_genCos k₀ (s - a)).comp s ((hasDerivAt_id' s).sub_const a)).const_mul (u a)
    exact hd.congr_deriv (by ring)
  have hk₀_half : k₀ ≤ 0 ∨ k₀ ≤ (Real.pi / (bStar - a)) ^ 2 := by
    refine hk₀.imp_right fun hle ↦ hle.trans ?_
    have h1 : Real.pi / (2 * (b - a)) ≤ Real.pi / (bStar - a) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (sub_pos.2 hbStar_mem.1)
        (by linarith [hbStar_mem.1, hbStar_mem.2])
    exact pow_le_pow_left₀ (div_nonneg Real.pi_pos.le (by linarith)) h1 2
  have hcomp := comparison_ge_of_le_coeff (n := 2) (ℓ := 0) hbStar_mem.1 (by decide)
    (hκ_cont.mono (Icc_subset_Icc le_rfl hbStar_mem.2.le))
    continuousOn_const continuousOn_const
    (hu.mono (Icc_subset_Icc le_rfl hbStar_mem.2.le)) huBar_glob.contDiffOn
    (fun s hs ↦ by
      have hsub : Icc a bStar ⊆ Icc a b := Icc_subset_Icc le_rfl hbStar_mem.2.le
      have h2 :
          iteratedDerivWithin 2 u (Icc a bStar) s = iteratedDerivWithin 2 u (Icc a b) s := by
        rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hbStar_mem.1) hud hu hs]
      simp only [iteratedDerivWithin_zero]
      rw [h2]; exact hu_ode s (hsub hs))
    (fun s hs ↦ by
      simp only [iteratedDerivWithin_zero]
      have h2 : iteratedDerivWithin 2 uBar (Icc a bStar) s = -k₀ * uBar s := by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hbStar_mem.1)
            huBar_glob.contDiffAt hs, iteratedDeriv_succ, iteratedDeriv_one,
          show deriv uBar = fun τ ↦ u a * (-k₀ * genSin k₀ (τ - a)) from
            funext fun τ ↦ (huBar_d1 τ).deriv,
          deriv_const_mul_field, deriv_const_mul_field, deriv_genSin_sub]
        dsimp only [uBar]; ring
      linarith)
    (fun j hj ↦ by
      interval_cases j
      · simp [uBar]
      · rw [iteratedDerivWithin_one, iteratedDerivWithin_one,
          (huBar_d1 a).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc hbStar_mem.1 a (left_mem_Icc.2 hbStar_mem.1.le))]
        have hd_sub : derivWithin u (Icc a bStar) a = derivWithin u (Icc a b) a :=
          ((hu.differentiableOn (by decide) a (left_mem_Icc.2 hab.le)).hasDerivWithinAt.mono
            (Icc_subset_Icc le_rfl hbStar_mem.2.le)).derivWithin
            (uniqueDiffOn_Icc hbStar_mem.1 a (left_mem_Icc.2 hbStar_mem.1.le))
        simp [hd_sub, hu'a])
    (isForwardPositiveOn_lagrangeKernel_two_zero_const hbStar_mem.1 hk₀_half)
    (ae_Ioo_of_forall_Ioo fun s hs ↦ by simpa [iteratedDerivWithin_zero] using hbStar_pos s hs)
    (fun s hs ↦ hκ_le s ⟨hs.1, hs.2.trans hbStar_mem.2.le⟩)
    bStar (right_mem_Icc.2 hbStar_mem.1.le)
  rw [hbStar_zero] at hcomp
  have huBar_pos : 0 < uBar bStar := by
    refine mul_pos hua (genCos_pos_of_nonneg (sub_nonneg.2 hbStar_mem.1.le) ?_)
    rcases hk₀ with hle | hle
    · exact Or.inl hle
    · by_cases hk_pos : 0 < k₀
      · right
        have hsqrt_pos : 0 < Real.sqrt k₀ := Real.sqrt_pos.2 hk_pos
        have hsqrt_le : Real.sqrt k₀ ≤ Real.pi / (2 * (b - a)) := by
          rw [← Real.sqrt_sq (div_nonneg Real.pi_pos.le (by linarith))]
          exact Real.sqrt_le_sqrt hle
        have hba_le : b - a ≤ Real.pi / (2 * Real.sqrt k₀) := by
          rw [le_div_iff₀ (by positivity)]
          have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (b - a))).1 hsqrt_le
          linarith
        exact (sub_lt_sub_right hbStar_mem.2 a).trans_le hba_le
      · exact Or.inl (not_lt.1 hk_pos)
  linarith

theorem sturm_ne_zero_of_deriv_zero {a b k₀ : ℝ} (hab : a < b) {κ u : ℝ → ℝ}
    (hκ_cont : ContinuousOn κ (Icc a b)) (hu : ContDiffOn ℝ 2 u (Icc a b))
    (hu_ode : ∀ s ∈ Icc a b, iteratedDerivWithin 2 u (Icc a b) s + κ s * u s = 0)
    (hκ_le : ∀ s ∈ Icc a b, κ s ≤ k₀) (hua : u a ≠ 0)
    (hu'a : derivWithin u (Icc a b) a = 0)
    (hk₀ : k₀ ≤ 0 ∨ k₀ ≤ (Real.pi / (2 * (b - a))) ^ 2) :
    ∀ s ∈ Ioo a b, u s ≠ 0 := by
  have hud := uniqueDiffOn_Icc hab
  rcases lt_or_gt_of_ne hua with hneg | hpos
  · intro s hs hzero
    have hdn : derivWithin (fun x ↦ -u x) (Icc a b) a = -derivWithin u (Icc a b) a :=
      ((hu.differentiableOn (by decide) a (left_mem_Icc.2 hab.le)).hasDerivWithinAt.neg).derivWithin
        (hud a (left_mem_Icc.2 hab.le))
    have hneg_pos := sturm_pos_of_deriv_zero_of_init_pos hab hκ_cont hu.neg
      (fun t ht ↦ by
        change iteratedDerivWithin 2 (-u) (Icc a b) t + κ t * (-u) t = 0
        rw [iteratedDerivWithin_neg]
        simp only [Pi.neg_apply]; linarith [hu_ode t ht])
      hκ_le (by simpa using neg_pos.2 hneg) (by rw [hdn, hu'a, neg_zero])
      hk₀ s ⟨hs.1.le, hs.2⟩
    simp [hzero] at hneg_pos
  · exact fun s hs hzero ↦
      (sturm_pos_of_deriv_zero_of_init_pos hab hκ_cont hu hu_ode hκ_le hpos hu'a hk₀ s
        ⟨hs.1.le, hs.2⟩).ne' hzero

/-- **Theorem 3.10(a) (`\label{thm:3pos_conds}`, line 862):** when $\varkappa \equiv k$ is constant
on an interval $I$, the Lagrange kernel for $y \mapsto y''' + \varkappa y'$ is forward positive
on $I$. -/
theorem isForwardPositiveOn_lagrangeKernel_three_one_of_const {I : Set ℝ} (hI : I.OrdConnected)
    {κ : ℝ → ℝ} {k : ℝ} (hκ : ∀ s ∈ I, κ s = k) :
    IsForwardPositiveOn (lagrangeKernel 3 (twoTermCoeff 3 1 κ)) I := by
  intro r hr s hs hrs
  have hsub : uIcc r s ⊆ I := by
    rw [uIcc_of_le hrs.le]
    exact hI.out hr hs
  have hcongr : lagrangeKernel 3 (twoTermCoeff 3 1 κ) s r =
      lagrangeKernel 3 (twoTermCoeff 3 1 (fun _ ↦ k)) s r := by
    refine lagrangeKernel_congr fun j t ht ↦ ?_
    fin_cases j <;> simp [twoTermCoeff_apply, hκ t (hsub ht)]
  rw [hcongr]
  exact isForwardPositiveOn_lagrangeKernel_three_one_const_kernel I k r hr s hs hrs

/-- **Theorem 3.10(b)–(c) (`\label{thm:3pos_conds}`, lines 863–865):** on a compact interval
$[a, b]$ ($a < b$), if $\varkappa$ is continuous with $\varkappa \le k_1$ on $[a, b]$ and either
$k_1 \le 0$ or $k_1 \le (\pi / (b - a))^2$, then the Lagrange kernel for
$y \mapsto y''' + \varkappa y'$ is forward positive on $[a, b]$. -/
theorem isForwardPositiveOn_lagrangeKernel_three_one_of_le_const {a b k₁ : ℝ} (hab : a < b)
    {κ : ℝ → ℝ} (hκ_cont : ContinuousOn κ (Icc a b)) (hκ_le : ∀ s ∈ Icc a b, κ s ≤ k₁)
    (hk₁ : k₁ ≤ 0 ∨ k₁ ≤ (Real.pi / (b - a)) ^ 2) :
    IsForwardPositiveOn (lagrangeKernel 3 (twoTermCoeff 3 1 κ)) (Icc a b) := by
  intro r hr s hs hrs
  have hsub : Icc r s ⊆ Icc a b := Icc_subset_Icc hr.1 hs.2
  have hne : (Icc r s).Nontrivial := ⟨r, left_mem_Icc.2 hrs.le, s, right_mem_Icc.2 hrs.le, hrs.ne⟩
  have hud := uniqueDiffOn_Icc hrs
  have ha_cont : ∀ j : Fin 3, ContinuousOn (twoTermCoeff 3 1 κ j) (Icc r s) := by
    intro j; fin_cases j
    · exact continuousOn_const
    · exact hκ_cont.mono hsub
    · exact continuousOn_const
  let y : ℝ → ℝ := fun t ↦ lagrangeKernel 3 (twoTermCoeff 3 1 κ) t r
  have hy_cd : ContDiffOn ℝ 3 y (Icc r s) :=
    contDiffOn_lagrangeKernel ordConnected_Icc hne ha_cont (left_mem_Icc.2 hrs.le)
  have hy_ode : ∀ t ∈ Icc r s,
      iteratedDerivWithin 3 y (Icc r s) t + κ t * iteratedDerivWithin 1 y (Icc r s) t = 0 := by
    intro t ht
    have h0 := monicLinearOp_lagrangeKernel (by decide : 1 ≤ 3) ordConnected_Icc hne ha_cont
      (left_mem_Icc.2 hrs.le) ht
    rwa [monicLinearOp_twoTermCoeff (by decide)] at h0
  let u : ℝ → ℝ := derivWithin y (Icc r s)
  have hu_cd : ContDiffOn ℝ 2 u (Icc r s) :=
    hy_cd.derivWithin hud (by decide)
  have hu_ode : ∀ t ∈ Icc r s, iteratedDerivWithin 2 u (Icc r s) t + κ t * u t = 0 := by
    intro t ht
    have h21 : iteratedDerivWithin 2 u (Icc r s) t = iteratedDerivWithin 3 y (Icc r s) t := by
      dsimp only [u]
      rw [← iteratedDerivWithin_succ']
    have h1y : u t = iteratedDerivWithin 1 y (Icc r s) t := by simp [u, iteratedDerivWithin_one]
    rw [h21, h1y]
    exact hy_ode t ht
  have hur : u r = 0 := by
    dsimp only [u]
    rw [← iteratedDerivWithin_one]
    exact iteratedDerivWithin_lagrangeKernel_self_of_lt ordConnected_Icc hne ha_cont
      (left_mem_Icc.2 hrs.le) (by decide : 1 < 3 - 1)
  have hu'r : 0 < derivWithin u (Icc r s) r := by
    have h11 : derivWithin u (Icc r s) r = iteratedDerivWithin 2 y (Icc r s) r := by
      dsimp only [u]
      rw [← iteratedDerivWithin_one, ← iteratedDerivWithin_succ']
    rw [h11, show (2 : ℕ) = 3 - 1 from rfl,
      iteratedDerivWithin_lagrangeKernel_self (by decide : 1 ≤ 3) ordConnected_Icc hne ha_cont
        (left_mem_Icc.2 hrs.le)]
    exact zero_lt_one
  have hk₁_rs : k₁ ≤ 0 ∨ k₁ ≤ (Real.pi / (s - r)) ^ 2 := by
    refine hk₁.imp_right fun hle ↦ hle.trans ?_
    have h1 : Real.pi / (b - a) ≤ Real.pi / (s - r) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (sub_pos.2 hrs) (by linarith [hr.1, hs.2])
    exact pow_le_pow_left₀ (div_nonneg Real.pi_pos.le (sub_pos.2 hab).le) h1 2
  have hu_pos : ∀ t ∈ Ioo r s, 0 < u t :=
    sturm_pos_of_init_zero_of_deriv_pos hrs (hκ_cont.mono hsub) hu_cd hu_ode
      (fun t ht ↦ hκ_le t (hsub ht)) hur hu'r hk₁_rs
  let yBar : ℝ → ℝ := fun t ↦ constThirdKernel k₁ t r
  have hyBar_glob : ContDiff ℝ 3 yBar := contDiff_constThirdKernel k₁ 3 r
  have hyBar_ode : ∀ t ∈ Icc r s,
      iteratedDerivWithin 3 yBar (Icc r s) t + k₁ * iteratedDerivWithin 1 yBar (Icc r s) t = 0 := by
    intro t ht
    have h1 : iteratedDerivWithin 1 yBar (Icc r s) t = genSin k₁ (t - r) := by
      rw [iteratedDerivWithin_one]
      exact (hasDerivAt_constThirdKernel k₁ t r).hasDerivWithinAt.derivWithin (hud t ht)
    have h3 : iteratedDerivWithin 3 yBar (Icc r s) t = -k₁ * genSin k₁ (t - r) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hud hyBar_glob.contDiffAt ht,
        iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
        show deriv yBar = fun τ ↦ genSin k₁ (τ - r) from
          funext fun τ ↦ (hasDerivAt_constThirdKernel k₁ τ r).deriv,
        deriv_genSin_sub, deriv_genCos_sub]
    rw [h1, h3]; ring
  have hcomp := comparison_ge_of_le_coeff (n := 3) (ℓ := 1) hrs (by decide)
    (hκ_cont.mono hsub)
    continuousOn_const continuousOn_const
    hy_cd hyBar_glob.contDiffOn hy_ode hyBar_ode
    (fun j hj ↦ by
      interval_cases j
      · simp only [iteratedDerivWithin_zero, y, yBar, constThirdKernel]
        split_ifs <;>
          simpa using iteratedDerivWithin_lagrangeKernel_self_of_lt ordConnected_Icc hne ha_cont
            (left_mem_Icc.2 hrs.le) (by decide : 0 < 3 - 1)
      · rw [iteratedDerivWithin_one]
        change u r = iteratedDerivWithin 1 yBar (Icc r s) r
        rw [hur, iteratedDerivWithin_one,
          (hasDerivAt_constThirdKernel k₁ r r).hasDerivWithinAt.derivWithin
            (hud r (left_mem_Icc.2 hrs.le))]
        simp
      · rw [iteratedDerivWithin_lagrangeKernel_self (by decide : 1 ≤ 3) ordConnected_Icc hne ha_cont
            (left_mem_Icc.2 hrs.le),
          iteratedDerivWithin_eq_iteratedDeriv hud ((contDiff_constThirdKernel k₁ 2 r).contDiffAt)
            (left_mem_Icc.2 hrs.le),
          iteratedDeriv_succ, iteratedDeriv_one,
          show deriv yBar = fun τ ↦ genSin k₁ (τ - r) from
            funext fun τ ↦ (hasDerivAt_constThirdKernel k₁ τ r).deriv,
          deriv_genSin_sub]
        simp)
    (isForwardPositiveOn_lagrangeKernel_three_one_const_kernel (Icc r s) k₁)
    (ae_Ioo_of_forall_Ioo fun t ht ↦ by
      rw [iteratedDerivWithin_one]
      exact hu_pos t ht)
    (fun t ht ↦ hκ_le t (hsub ht))
    s (right_mem_Icc.2 hrs.le)
  exact (constThirdKernel_nonneg k₁ s r).trans hcomp

/-- **Theorem 3.10(b) (`\label{thm:3pos_conds}`, line 863):** if $\varkappa$ is continuous and
$\varkappa \le 0$ on an order-connected interval $I$, then the Lagrange kernel for
$y \mapsto y''' + \varkappa y'$ is forward positive on $I$. -/
theorem isForwardPositiveOn_lagrangeKernel_three_one_of_nonpos {I : Set ℝ} (hI : I.OrdConnected)
    {κ : ℝ → ℝ} (hκ_cont : ContinuousOn κ I) (hκ_nonpos : ∀ s ∈ I, κ s ≤ 0) :
    IsForwardPositiveOn (lagrangeKernel 3 (twoTermCoeff 3 1 κ)) I := by
  intro r hr s hs hrs
  have hsub : Icc r s ⊆ I := hI.out hr hs
  exact isForwardPositiveOn_lagrangeKernel_three_one_of_le_const (k₁ := 0) hrs
    (hκ_cont.mono hsub) (fun t ht ↦ hκ_nonpos t (hsub ht)) (Or.inl le_rfl)
    r (left_mem_Icc.2 hrs.le) s (right_mem_Icc.2 hrs.le) hrs

/-- **Theorem 3.10(c) (`\label{thm:3pos_conds}`, lines 864–865):** if $\varkappa$ is continuous
on an order-connected interval $I$ of length bounded by $L > 0$, $\varkappa \le k_1$ on $I$, and
$k_1 \le (\pi / L)^2$, then the Lagrange kernel for $y \mapsto y''' + \varkappa y'$ is forward
positive on $I$. -/
theorem isForwardPositiveOn_lagrangeKernel_three_one_of_length_bound {I : Set ℝ}
    (hI : I.OrdConnected) {L k₁ : ℝ} (hL : 0 < L) (hI_len : ∀ r ∈ I, ∀ s ∈ I, s - r ≤ L)
    {κ : ℝ → ℝ} (hκ_cont : ContinuousOn κ I) (hκ_le : ∀ s ∈ I, κ s ≤ k₁)
    (hk₁ : k₁ ≤ (Real.pi / L) ^ 2) :
    IsForwardPositiveOn (lagrangeKernel 3 (twoTermCoeff 3 1 κ)) I := by
  intro r hr s hs hrs
  have hsub : Icc r s ⊆ I := hI.out hr hs
  have h1 : Real.pi / L ≤ Real.pi / (s - r) :=
    div_le_div_of_nonneg_left Real.pi_pos.le (sub_pos.2 hrs) (hI_len r hr s hs)
  have hk₁_rs : k₁ ≤ (Real.pi / (s - r)) ^ 2 :=
    hk₁.trans (pow_le_pow_left₀ (div_nonneg Real.pi_pos.le hL.le) h1 2)
  exact isForwardPositiveOn_lagrangeKernel_three_one_of_le_const hrs
    (hκ_cont.mono hsub) (fun t ht ↦ hκ_le t (hsub ht)) (Or.inr hk₁_rs)
    r (left_mem_Icc.2 hrs.le) s (right_mem_Icc.2 hrs.le) hrs

end SturmAndThirdOrderPositivity

end Papers.arxiv_2302_03809

end
