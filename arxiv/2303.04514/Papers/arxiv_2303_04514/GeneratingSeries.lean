module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michel Waldschmidt, "Lidstone interpolation I. One variable", arXiv:2303.04514v1,
https://arxiv.org/abs/2303.04514v1. Original paper copyright (c) 2023 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2303_04514/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import Papers.arxiv_2303_04514.LidstonePoly

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Generating Series for Univariate Lidstone Polynomials

This module defines the univariate Lidstone generating series $M_1(\zeta, z)$ and $M_0(\zeta, z)$
and the holomorphic kernel $F(\zeta, z) = \sinh(\zeta z) / \sinh(\zeta)$ (extended by
$F(0, z) = z$), establishes the zeros of $\sinh$ and the hyperbolic trigonometric identities
relating $e^{\zeta z}$, $F(\zeta, z)$, and $F(\zeta, 1 - z)$, and gives a direct proof of the
generating series formulas and their absolute and locally uniform convergence on the open disc
$|\zeta| < \pi$.

## Main declarations

- `Lidstone.lidstoneGenSeriesOne`, `Lidstone.lidstoneGenSeriesZero`: the Lidstone generating
  series $M_1(\zeta, z) = \sum_{k \ge 0} \Lambda_{2k, 1}(z)\,\zeta^{2k}$ and
  $M_0(\zeta, z) = \sum_{k \ge 0} \Lambda_{2k, 0}(z)\,\zeta^{2k}$.
- `Lidstone.lidstoneKernelOne`: the kernel $F(\zeta, z) = \sinh(\zeta z) / \sinh(\zeta)$ for
  $\zeta \ne 0$, with $F(0, z) = z$.
- `Lidstone.sinh_eq_zero_iff`, `Lidstone.sinh_ne_zero_of_norm_lt_pi`: characterization of the
  zeros of `Complex.sinh` and nonvanishing on the punctured disc $0 < |\zeta| < \pi$.
- `Lidstone.cexp_mul_eq_sinh_div_add`, `Lidstone.sinh_mul_one_sub_div_sinh_eq`: hyperbolic
  identities for $e^{\zeta z}$ and $\sinh(\zeta(1 - z)) / \sinh(\zeta)$.
- `Lidstone.iteratedDeriv_two_lidstoneKernelOne`, `Lidstone.iteratedDeriv_even_lidstoneKernelOne`,
  `Lidstone.iteratedDeriv_even_lidstoneKernelOne_zero`,
  `Lidstone.iteratedDeriv_even_lidstoneKernelOne_one`: differential equation and boundary even
  derivatives of $z \mapsto F(\zeta, z)$.
- `Lidstone.differentiableOn_lidstoneKernelOne`, `Lidstone.analyticAt_lidstoneKernelOne`:
  holomorphy and analyticity of $\zeta \mapsto F(\zeta, z)$ on `Metric.ball 0 Real.pi`.
- `Lidstone.iteratedDeriv_lidstoneKernelOne_zero_odd`,
  `Lidstone.iteratedDeriv_lidstoneKernelOne_zero_even`: Taylor coefficients of
  $\zeta \mapsto F(\zeta, z)$ at $0$.
- `Lidstone.hasSum_lidstoneGenSeriesOne`, `Lidstone.hasSum_lidstoneGenSeriesZero`,
  `Lidstone.lidstoneGenSeriesOne_eq_lidstoneKernelOne`,
  `Lidstone.lidstoneGenSeriesOne_eq_sinh_div`,
  `Lidstone.lidstoneGenSeriesZero_eq_cosh_sub_sinh_mul_coth`: generating series identities on
  $|\zeta| < \pi$.
- `Lidstone.summable_norm_lidstoneGenSeriesOne`, `Lidstone.summable_norm_lidstoneGenSeriesZero`,
  `Lidstone.hasSumUniformlyOn_lidstoneGenSeriesOne`,
  `Lidstone.hasSumUniformlyOn_lidstoneGenSeriesZero`: absolute convergence on $|\zeta| < \pi$ and
  uniform convergence on every closed disc $|\zeta| \le r < \pi$.
- `Lidstone.cexp_mul_eq_lidstoneGenSeries`, `Lidstone.lidstoneGenSeriesOne_shift_sub`: exponential
  expansion $e^{\zeta z} = M_0(\zeta, z) + e^{\zeta} M_1(\zeta, z)$ and shift identity
  $M_1(\zeta, z + 1) - M_1(\zeta, z - 1) = 2 \cosh(\zeta z)$.

## Source correspondence

Corresponds to the generating series definitions, identities, and direct proof of
`Corollary:generatingseries` in Section 6 of Michel Waldschmidt, *"Lidstone interpolation I. One
variable"*, `arXiv:2303.04514v1`:
- Generating series definitions: `lidstoneGenSeriesOne`, `lidstoneGenSeriesZero`,
  `lidstoneGenSeriesZero_eq_one_sub`.
- `Corollary:generatingseries` (`Equation:SerieGeneratriceUneVariableM1`,
  `Equation:SerieGeneratriceUneVariableM0`): `hasSum_lidstoneGenSeriesOne`,
  `hasSum_lidstoneGenSeriesZero`, `lidstoneGenSeriesOne_eq_lidstoneKernelOne`,
  `lidstoneGenSeriesOne_eq_sinh_div`, `lidstoneGenSeriesZero_eq_cosh_sub_sinh_mul_coth`,
  `sinh_mul_one_sub_div_sinh_eq`.
- `Equation:ExpansionExpzetaz` and shift identity: `cexp_mul_eq_lidstoneGenSeries`,
  `lidstoneGenSeriesOne_shift_sub`.
- Direct proof (`Equation:expzetaz` and kernel $F(\zeta, z)$): `sinh_eq_zero_iff`,
  `sinh_ne_zero_of_norm_lt_pi`, `cexp_mul_eq_sinh_div_add`, `lidstoneKernelOne`,
  `iteratedDeriv_two_lidstoneKernelOne`, `iteratedDeriv_even_lidstoneKernelOne_zero`,
  `iteratedDeriv_even_lidstoneKernelOne_one`, `differentiableOn_lidstoneKernelOne`,
  `analyticAt_lidstoneKernelOne`, `iteratedDeriv_lidstoneKernelOne_zero_even`,
  `iteratedDeriv_lidstoneKernelOne_zero_odd`, `summable_norm_lidstoneGenSeriesOne`,
  `summable_norm_lidstoneGenSeriesZero`, `hasSumUniformlyOn_lidstoneGenSeriesOne`,
  `hasSumUniformlyOn_lidstoneGenSeriesZero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_04514.Lidstone

open scoped Polynomial

/-! ### Definitions and basic symmetries -/

/-- The Lidstone generating series
$M_1(\zeta, z) = \sum_{k = 0}^{\infty} \Lambda_{2k, 1}(z)\,\zeta^{2k}$. -/
noncomputable def lidstoneGenSeriesOne (ζ z : ℂ) : ℂ :=
  ∑' k : ℕ, (lidstonePolyOne k).eval z * ζ ^ (2 * k)

/-- The complementary Lidstone generating series
$M_0(\zeta, z) = \sum_{k = 0}^{\infty} \Lambda_{2k, 0}(z)\,\zeta^{2k}$. -/
noncomputable def lidstoneGenSeriesZero (ζ z : ℂ) : ℂ :=
  ∑' k : ℕ, (lidstonePolyZero k).eval z * ζ ^ (2 * k)

/-- The Lidstone generating kernel $F(\zeta, z) = \sinh(\zeta z) / \sinh(\zeta)$ for $\zeta \ne 0$,
extended continuously by $F(0, z) = z$. -/
noncomputable def lidstoneKernelOne (ζ z : ℂ) : ℂ :=
  if ζ = 0 then z else Complex.sinh (ζ * z) / Complex.sinh ζ

theorem lidstoneGenSeriesOne_def (ζ z : ℂ) :
    lidstoneGenSeriesOne ζ z = ∑' k : ℕ, (lidstonePolyOne k).eval z * ζ ^ (2 * k) := by
  rfl

theorem lidstoneGenSeriesZero_def (ζ z : ℂ) :
    lidstoneGenSeriesZero ζ z = ∑' k : ℕ, (lidstonePolyZero k).eval z * ζ ^ (2 * k) := by
  rfl

theorem lidstoneKernelOne_def (ζ z : ℂ) :
    lidstoneKernelOne ζ z = if ζ = 0 then z else Complex.sinh (ζ * z) / Complex.sinh ζ := by
  rfl

/-- Symmetry relation $M_0(\zeta, z) = M_1(\zeta, 1 - z)$. -/
theorem lidstoneGenSeriesZero_eq_one_sub (ζ z : ℂ) :
    lidstoneGenSeriesZero ζ z = lidstoneGenSeriesOne ζ (1 - z) := by
  simp only [lidstoneGenSeriesZero_def, lidstoneGenSeriesOne_def, lidstonePolyZero_eval_eq_one_sub]

/-- Value at $\zeta = 0$: $M_1(0, z) = z$. -/
@[simp]
theorem lidstoneGenSeriesOne_zero (z : ℂ) : lidstoneGenSeriesOne 0 z = z := by
  rw [lidstoneGenSeriesOne_def]
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    rw [zero_pow (by omega), mul_zero]

/-- Value at $\zeta = 0$: $M_0(0, z) = 1 - z$. -/
@[simp]
theorem lidstoneGenSeriesZero_zero (z : ℂ) : lidstoneGenSeriesZero 0 z = 1 - z := by
  rw [lidstoneGenSeriesZero_eq_one_sub, lidstoneGenSeriesOne_zero]

/-- Value of the kernel at $\zeta = 0$: $F(0, z) = z$. -/
@[simp]
theorem lidstoneKernelOne_zero (z : ℂ) : lidstoneKernelOne 0 z = z := by
  simp [lidstoneKernelOne_def]

/-- For $\zeta \ne 0$, $F(\zeta, z) = \sinh(\zeta z) / \sinh(\zeta)$. -/
theorem lidstoneKernelOne_of_ne_zero {ζ : ℂ} (hζ : ζ ≠ 0) (z : ℂ) :
    lidstoneKernelOne ζ z = Complex.sinh (ζ * z) / Complex.sinh ζ := by
  simp [lidstoneKernelOne_def, hζ]

/-- Evenness of the kernel in $\zeta$: $F(-\zeta, z) = F(\zeta, z)$. -/
@[simp]
theorem lidstoneKernelOne_neg (ζ z : ℂ) : lidstoneKernelOne (-ζ) z = lidstoneKernelOne ζ z := by
  by_cases hζ : ζ = 0
  · simp [hζ]
  · rw [lidstoneKernelOne_of_ne_zero (neg_ne_zero.mpr hζ), lidstoneKernelOne_of_ne_zero hζ,
      neg_mul, Complex.sinh_neg, Complex.sinh_neg, neg_div_neg_eq]

/-- Boundary value $F(\zeta, 0) = 0$ for all $\zeta \in \mathbb{C}$. -/
@[simp]
theorem lidstoneKernelOne_at_zero (ζ : ℂ) : lidstoneKernelOne ζ 0 = 0 := by
  by_cases hζ : ζ = 0
  · simp [hζ]
  · simp [lidstoneKernelOne_of_ne_zero hζ]

/-- Oddness of the kernel in $z$: $F(\zeta, -z) = -F(\zeta, z)$. -/
@[simp]
theorem lidstoneKernelOne_eval_neg (ζ z : ℂ) :
    lidstoneKernelOne ζ (-z) = -lidstoneKernelOne ζ z := by
  by_cases hζ : ζ = 0
  · simp [hζ]
  · rw [lidstoneKernelOne_of_ne_zero hζ, lidstoneKernelOne_of_ne_zero hζ,
      mul_neg, Complex.sinh_neg, neg_div]

/-! ### Zeros of `Complex.sinh` and hyperbolic identities -/

/-- Characterization of the complex zeros of $\sinh$: $\sinh(\zeta) = 0$ if and only if
$\zeta = k \pi i$ for some $k \in \mathbb{Z}$. -/
theorem sinh_eq_zero_iff (ζ : ℂ) :
    Complex.sinh ζ = 0 ↔ ∃ k : ℤ, ζ = (k : ℂ) * Real.pi * Complex.I := by
  have hsin : Complex.sinh ζ = 0 ↔ Complex.sin (ζ * Complex.I) = 0 := by
    rw [Complex.sin_mul_I, mul_eq_zero]
    simp [Complex.I_ne_zero]
  rw [hsin, Complex.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have hmul := congrArg (· * (-Complex.I)) hk
    simp only [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one] at hmul
    rw [hmul, Int.cast_neg]
    ring
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    rw [Int.cast_neg]
    calc (k : ℂ) * Real.pi * Complex.I * Complex.I
        = (k : ℂ) * Real.pi * (Complex.I * Complex.I) := by ring
      _ = (k : ℂ) * Real.pi * (-1) := by rw [Complex.I_mul_I]
      _ = -(k : ℂ) * Real.pi := by ring

/-- For nonzero $\zeta \in \mathbb{C}$ with $\|\zeta\| < \pi$, $\sinh(\zeta) \ne 0$. -/
theorem sinh_ne_zero_of_norm_lt_pi {ζ : ℂ} (h0 : ζ ≠ 0) (hζ : ‖ζ‖ < Real.pi) :
    Complex.sinh ζ ≠ 0 := by
  intro hsinh
  rcases (sinh_eq_zero_iff ζ).mp hsinh with ⟨k, rfl⟩
  have hk0 : k ≠ 0 := by
    intro hk
    apply h0
    simp [hk]
  have hnorm : ‖(k : ℂ) * Real.pi * Complex.I‖ = |(k : ℝ)| * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hge1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    exact_mod_cast Int.one_le_abs hk0
  have hle : Real.pi ≤ ‖(k : ℂ) * Real.pi * Complex.I‖ := by
    rw [hnorm]
    nlinarith [Real.pi_pos]
  linarith

/-- Boundary value $F(\zeta, 1) = 1$ whenever $\sinh(\zeta) \ne 0$. -/
theorem lidstoneKernelOne_at_one_of_sinh_ne_zero {ζ : ℂ} (hζ : Complex.sinh ζ ≠ 0) :
    lidstoneKernelOne ζ 1 = 1 := by
  have h0 : ζ ≠ 0 := by
    intro h
    exact hζ (by simp [h])
  rw [lidstoneKernelOne_of_ne_zero h0, mul_one, div_self hζ]

/-- Boundary value $F(\zeta, 1) = 1$ for all $|\zeta| < \pi$. -/
theorem lidstoneKernelOne_at_one {ζ : ℂ} (hζ : ‖ζ‖ < Real.pi) : lidstoneKernelOne ζ 1 = 1 := by
  by_cases h0 : ζ = 0
  · simp [h0]
  · exact lidstoneKernelOne_at_one_of_sinh_ne_zero (sinh_ne_zero_of_norm_lt_pi h0 hζ)

/-- Hyperbolic identity for $e^{\zeta z}$ when $\sinh(\zeta) \ne 0$:
$e^{\zeta z} = \frac{\sinh(\zeta(1 - z))}{\sinh(\zeta)}
+ e^{\zeta}\frac{\sinh(\zeta z)}{\sinh(\zeta)}$. -/
theorem cexp_mul_eq_sinh_div_add {ζ : ℂ} (hζ : Complex.sinh ζ ≠ 0) (z : ℂ) :
    Complex.exp (ζ * z) =
      Complex.sinh (ζ * (1 - z)) / Complex.sinh ζ +
      Complex.exp ζ * (Complex.sinh (ζ * z) / Complex.sinh ζ) := by
  rw [mul_div_assoc', ← add_div, eq_div_iff hζ]
  have hsinh_eq : ∀ w : ℂ, Complex.sinh w = (Complex.exp w - Complex.exp (-w)) / 2 :=
    fun _ ↦ rfl
  rw [hsinh_eq, hsinh_eq, hsinh_eq]
  have h1 : Complex.exp (ζ * (1 - z)) = Complex.exp ζ * Complex.exp (-(ζ * z)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h2 : Complex.exp (-(ζ * (1 - z))) = Complex.exp (ζ * z) * Complex.exp (-ζ) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [h1, h2]
  have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
  field_simp [h2ne]
  ring

/-- Hyperbolic identity expressing $\sinh(\zeta(1 - z)) / \sinh(\zeta)$ in terms of
$\cosh(\zeta z)$, $\sinh(\zeta z)$, and $\coth(\zeta) = \cosh(\zeta) / \sinh(\zeta)$. -/
theorem sinh_mul_one_sub_div_sinh_eq {ζ : ℂ} (hζ : Complex.sinh ζ ≠ 0) (z : ℂ) :
    Complex.sinh (ζ * (1 - z)) / Complex.sinh ζ =
      Complex.cosh (ζ * z) - Complex.sinh (ζ * z) * (Complex.cosh ζ / Complex.sinh ζ) := by
  rw [mul_sub, mul_one, Complex.sinh_sub]
  field_simp [hζ]

/-! ### Even derivatives of `z ↦ lidstoneKernelOne ζ z` -/

/-- All even-order derivatives of $z \mapsto F(\zeta, z)$ satisfy
$\partial_z^{2k} F(\zeta, z) = \zeta^{2k} F(\zeta, z)$. -/
theorem iteratedDeriv_even_lidstoneKernelOne (ζ : ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv (2 * k) (fun w ↦ lidstoneKernelOne ζ w) z =
      ζ ^ (2 * k) * lidstoneKernelOne ζ z := by
  by_cases hζ : ζ = 0
  · subst hζ
    have hfun : (fun w ↦ lidstoneKernelOne 0 w) = id := funext lidstoneKernelOne_zero
    rw [hfun, iteratedDeriv_id, lidstoneKernelOne_zero]
    cases k with
    | zero => simp
    | succ k => simp [zero_pow (by omega : 2 * (k + 1) ≠ 0)]
  · have hfun : (fun w ↦ lidstoneKernelOne ζ w) =
        fun w ↦ Complex.sinh (ζ * w) / Complex.sinh ζ :=
      funext (lidstoneKernelOne_of_ne_zero hζ)
    rw [hfun, iteratedDeriv_div_const,
      congrFun (iteratedDeriv_comp_const_mul Complex.contDiff_sinh ζ) z,
      Complex.iteratedDeriv_even_sinh, mul_div_assoc, lidstoneKernelOne_of_ne_zero hζ]

/-- The second derivative of $z \mapsto F(\zeta, z)$ satisfies
$\partial_z^2 F(\zeta, z) = \zeta^2 F(\zeta, z)$. -/
theorem iteratedDeriv_two_lidstoneKernelOne (ζ z : ℂ) :
    iteratedDeriv 2 (fun w ↦ lidstoneKernelOne ζ w) z = ζ ^ 2 * lidstoneKernelOne ζ z := by
  simpa using iteratedDeriv_even_lidstoneKernelOne ζ 1 z

/-- All even-order derivatives of $z \mapsto F(\zeta, z)$ vanish at $z = 0$. -/
@[simp]
theorem iteratedDeriv_even_lidstoneKernelOne_zero (ζ : ℂ) (k : ℕ) :
    iteratedDeriv (2 * k) (fun w ↦ lidstoneKernelOne ζ w) 0 = 0 := by
  rw [iteratedDeriv_even_lidstoneKernelOne, lidstoneKernelOne_at_zero, mul_zero]

/-- For $\sinh(\zeta) \ne 0$, the $2k$-th derivative of $z \mapsto F(\zeta, z)$ at $z = 1$ equals
$\zeta^{2k}$. -/
theorem iteratedDeriv_even_lidstoneKernelOne_one {ζ : ℂ} (hζ : Complex.sinh ζ ≠ 0) (k : ℕ) :
    iteratedDeriv (2 * k) (fun w ↦ lidstoneKernelOne ζ w) 1 = ζ ^ (2 * k) := by
  rw [iteratedDeriv_even_lidstoneKernelOne, lidstoneKernelOne_at_one_of_sinh_ne_zero hζ, mul_one]

/-- For $|\zeta| < \pi$, the $2k$-th derivative of $z \mapsto F(\zeta, z)$ at $z = 1$ equals
$\zeta^{2k}$. -/
theorem iteratedDeriv_even_lidstoneKernelOne_one_of_norm_lt_pi {ζ : ℂ} (hζ : ‖ζ‖ < Real.pi)
    (k : ℕ) : iteratedDeriv (2 * k) (fun w ↦ lidstoneKernelOne ζ w) 1 = ζ ^ (2 * k) := by
  rw [iteratedDeriv_even_lidstoneKernelOne, lidstoneKernelOne_at_one hζ, mul_one]

/-! ### Holomorphy of `ζ ↦ lidstoneKernelOne ζ z` on `Metric.ball 0 Real.pi` -/

private lemma dslope_sinh_zero_at_zero : dslope Complex.sinh 0 0 = 1 := by
  rw [dslope_same, Complex.deriv_sinh, Complex.cosh_zero]

private lemma dslope_sinh_zero_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    dslope Complex.sinh 0 w = Complex.sinh w / w := by
  rw [dslope_of_ne _ hw, slope_def_field, sub_zero, Complex.sinh_zero, sub_zero]

private lemma dslope_sinh_zero_ne_zero_of_norm_lt_pi {ζ : ℂ} (hζ : ‖ζ‖ < Real.pi) :
    dslope Complex.sinh 0 ζ ≠ 0 := by
  by_cases h0 : ζ = 0
  · subst h0
    rw [dslope_sinh_zero_at_zero]
    exact one_ne_zero
  · rw [dslope_sinh_zero_of_ne_zero h0]
    exact div_ne_zero (sinh_ne_zero_of_norm_lt_pi h0 hζ) h0

private lemma lidstoneKernelOne_eq_dslope (ζ z : ℂ) :
    lidstoneKernelOne ζ z =
      z * dslope Complex.sinh 0 (ζ * z) / dslope Complex.sinh 0 ζ := by
  by_cases hζ : ζ = 0
  · subst hζ
    simp
  · rw [lidstoneKernelOne_of_ne_zero hζ, dslope_sinh_zero_of_ne_zero hζ]
    by_cases hz : z = 0
    · simp [hz]
    · rw [dslope_sinh_zero_of_ne_zero (mul_ne_zero hζ hz)]
      have hnum : z * (Complex.sinh (ζ * z) / (ζ * z)) = Complex.sinh (ζ * z) / ζ := by
        field_simp [hζ, hz]
      rw [hnum, div_div_div_cancel_right₀ hζ]

private lemma differentiable_dslope_sinh_zero : Differentiable ℂ (dslope Complex.sinh 0) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    Complex.differentiable_sinh.differentiableOn

/-- For every fixed $z \in \mathbb{C}$, the map $\zeta \mapsto F(\zeta, z)$ is complex
differentiable on the open disc $|\zeta| < \pi$. -/
theorem differentiableOn_lidstoneKernelOne (z : ℂ) :
    DifferentiableOn ℂ (fun ζ ↦ lidstoneKernelOne ζ z) (Metric.ball 0 Real.pi) := by
  have heq : (fun ζ ↦ lidstoneKernelOne ζ z) =
      fun ζ ↦ z * dslope Complex.sinh 0 (ζ * z) / dslope Complex.sinh 0 ζ :=
    funext fun ζ ↦ lidstoneKernelOne_eq_dslope ζ z
  rw [heq]
  have hnum : Differentiable ℂ (fun ζ ↦ z * dslope Complex.sinh 0 (ζ * z)) :=
    (differentiable_const z).mul
      (differentiable_dslope_sinh_zero.comp (differentiable_id.mul_const z))
  refine DifferentiableOn.div hnum.differentiableOn
    differentiable_dslope_sinh_zero.differentiableOn ?_
  intro ζ hζ
  exact dslope_sinh_zero_ne_zero_of_norm_lt_pi
    (by simpa [Metric.mem_ball, dist_zero_right] using hζ)

/-- For every fixed $z \in \mathbb{C}$ and every $\zeta \in \mathbb{C}$ with $|\zeta| < \pi$, the
map $\zeta' \mapsto F(\zeta', z)$ is complex analytic at $\zeta$. -/
theorem analyticAt_lidstoneKernelOne {ζ : ℂ} (hζ : ‖ζ‖ < Real.pi) (z : ℂ) :
    AnalyticAt ℂ (fun w ↦ lidstoneKernelOne w z) ζ := by
  have hmem : Metric.ball (0 : ℂ) Real.pi ∈ nhds ζ :=
    Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hζ)
  exact (differentiableOn_lidstoneKernelOne z).analyticAt hmem

/-! ### Identification of Taylor coefficients at `ζ = 0` -/

/-- All odd-order derivatives of $\zeta \mapsto F(\zeta, z)$ vanish at $\zeta = 0$. -/
theorem iteratedDeriv_lidstoneKernelOne_zero_odd (z : ℂ) (k : ℕ) :
    iteratedDeriv (2 * k + 1) (fun ζ ↦ lidstoneKernelOne ζ z) 0 = 0 := by
  have hneg := iteratedDeriv_comp_neg (2 * k + 1) (fun ζ ↦ lidstoneKernelOne ζ z) 0
  have hfun : (fun ζ ↦ lidstoneKernelOne (-ζ) z) = (fun ζ ↦ lidstoneKernelOne ζ z) :=
    funext fun ζ ↦ lidstoneKernelOne_neg ζ z
  rw [hfun, neg_zero, smul_eq_mul, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
    at hneg
  have h2 : (2 : ℂ) * iteratedDeriv (2 * k + 1) (fun ζ ↦ lidstoneKernelOne ζ z) 0 = 0 := by
    calc (2 : ℂ) * iteratedDeriv (2 * k + 1) (fun ζ ↦ lidstoneKernelOne ζ z) 0
        = iteratedDeriv (2 * k + 1) (fun ζ ↦ lidstoneKernelOne ζ z) 0 +
          iteratedDeriv (2 * k + 1) (fun ζ ↦ lidstoneKernelOne ζ z) 0 := by ring
      _ = iteratedDeriv (2 * k + 1) (fun ζ ↦ lidstoneKernelOne ζ z) 0 +
          (-iteratedDeriv (2 * k + 1) (fun ζ ↦ lidstoneKernelOne ζ z) 0) := by
          nth_rw 2 [hneg]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma sinh_mul_lidstoneKernelOne_eq_on_ball (z : ℂ) :
    ∀ ζ ∈ Metric.ball (0 : ℂ) Real.pi,
      Complex.sinh ζ * lidstoneKernelOne ζ z = Complex.sinh (z * ζ) := by
  intro ζ hζ
  by_cases h0 : ζ = 0
  · simp [h0]
  · have hnorm : ‖ζ‖ < Real.pi := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    rw [lidstoneKernelOne_of_ne_zero h0,
      mul_div_cancel₀ _ (sinh_ne_zero_of_norm_lt_pi h0 hnorm), mul_comm]

private lemma sum_range_two_mul_add_two_of_even_zero {f : ℕ → ℂ} (heven : ∀ m, f (2 * m) = 0)
    (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k + 2), f i = ∑ m ∈ Finset.range (k + 1), f (2 * m + 1) := by
  induction k with
  | zero =>
    simp [Finset.sum_range_succ, heven 0]
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      show 2 * k + 2 = 2 * (k + 1) by omega, heven (k + 1), add_zero,
      Finset.sum_range_succ (fun m ↦ f (2 * m + 1)) (k + 1),
      show 2 * (k + 1) + 1 = 2 * k + 3 by omega]

private lemma choose_div_factorial_complex {n i : ℕ} (hi : i ≤ n) :
    ((n.choose i : ℕ) : ℂ) / (n.factorial : ℂ) =
      ((i.factorial : ℂ))⁻¹ * (((n - i).factorial : ℂ))⁻¹ := by
  have h := Nat.choose_mul_factorial_mul_factorial hi
  have h1 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hC : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast h
  field_simp [h1, h2, h3]
  linear_combination hC

private lemma taylorCoeff_lidstoneKernelOne_recurrence (z : ℂ) (k : ℕ) :
    iteratedDeriv (2 * k) (fun ζ ↦ lidstoneKernelOne ζ z) 0 / ((2 * k).factorial : ℂ) =
      (((2 * k + 1).factorial : ℂ))⁻¹ * z ^ (2 * k + 1) -
      ∑ j ∈ Finset.range k,
        (((2 * k - 2 * j + 1).factorial : ℂ))⁻¹ *
          (iteratedDeriv (2 * j) (fun ζ ↦ lidstoneKernelOne ζ z) 0 / ((2 * j).factorial : ℂ)) := by
  set c : ℕ → ℂ := fun j ↦
    iteratedDeriv (2 * j) (fun ζ ↦ lidstoneKernelOne ζ z) 0 / ((2 * j).factorial : ℂ)
  set F : ℂ → ℂ := fun ζ ↦ lidstoneKernelOne ζ z
  have h0mem : Metric.ball (0 : ℂ) Real.pi ∈ nhds (0 : ℂ) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self Real.pi_pos)
  have hev : (Complex.sinh * F) =ᶠ[nhds (0 : ℂ)] fun ζ ↦ Complex.sinh (z * ζ) := by
    filter_upwards [h0mem] with ζ hζ
    exact sinh_mul_lidstoneKernelOne_eq_on_ball z ζ hζ
  have hlhs : iteratedDeriv (2 * k + 1) (Complex.sinh * F) 0 = z ^ (2 * k + 1) := by
    rw [hev.iteratedDeriv_eq (2 * k + 1),
      congrFun (iteratedDeriv_comp_const_mul Complex.contDiff_sinh z) 0,
      Complex.iteratedDeriv_odd_sinh, mul_zero, Complex.cosh_zero, mul_one]
  have hF_cd : ContDiffAt ℂ (2 * k + 1) F 0 :=
    (analyticAt_lidstoneKernelOne (by simpa using Real.pi_pos) z).contDiffAt
  have hmul := iteratedDeriv_mul (Complex.contDiff_sinh.contDiffAt) hF_cd
  rw [hlhs] at hmul
  have heven_zero : ∀ m,
      ((2 * k + 1).choose (2 * m) : ℂ) * iteratedDeriv (2 * m) Complex.sinh 0 *
        iteratedDeriv (2 * k + 1 - 2 * m) F 0 = 0 := by
    intro m
    rw [Complex.iteratedDeriv_even_sinh, Complex.sinh_zero, mul_zero, zero_mul]
  rw [sum_range_two_mul_add_two_of_even_zero heven_zero k] at hmul
  have hodd_simpl :
      ∑ m ∈ Finset.range (k + 1),
        ((2 * k + 1).choose (2 * m + 1) : ℂ) * iteratedDeriv (2 * m + 1) Complex.sinh 0 *
          iteratedDeriv (2 * k + 1 - (2 * m + 1)) F 0 =
      ∑ m ∈ Finset.range (k + 1),
        ((2 * k + 1).choose (2 * m + 1) : ℂ) * iteratedDeriv (2 * (k - m)) F 0 := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    rw [Complex.iteratedDeriv_odd_sinh, Complex.cosh_zero, mul_one,
      show 2 * k + 1 - (2 * m + 1) = 2 * (k - m) by omega]
  rw [hodd_simpl] at hmul
  have hfac_ne : ((2 * k + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdiv :
      (((2 * k + 1).factorial : ℂ))⁻¹ * z ^ (2 * k + 1) =
      ∑ m ∈ Finset.range (k + 1), (((2 * m + 1).factorial : ℂ))⁻¹ * c (k - m) := by
    rw [hmul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    have hch := choose_div_factorial_complex (n := 2 * k + 1) (i := 2 * m + 1) (by omega)
    rw [show 2 * k + 1 - (2 * m + 1) = 2 * (k - m) by omega] at hch
    dsimp only [c]
    calc (((2 * k + 1).factorial : ℂ))⁻¹ *
            (((2 * k + 1).choose (2 * m + 1) : ℂ) * iteratedDeriv (2 * (k - m)) F 0)
        = (((2 * k + 1).choose (2 * m + 1) : ℂ) / ((2 * k + 1).factorial : ℂ)) *
            iteratedDeriv (2 * (k - m)) F 0 := by ring
      _ = (((2 * m + 1).factorial : ℂ))⁻¹ * (((2 * (k - m)).factorial : ℂ))⁻¹ *
            iteratedDeriv (2 * (k - m)) F 0 := by rw [hch]
      _ = (((2 * m + 1).factorial : ℂ))⁻¹ *
            (iteratedDeriv (2 * (k - m)) F 0 / ((2 * (k - m)).factorial : ℂ)) := by ring
  have hrefl :
      ∑ m ∈ Finset.range (k + 1), (((2 * m + 1).factorial : ℂ))⁻¹ * c (k - m) =
      ∑ j ∈ Finset.range (k + 1), (((2 * k - 2 * j + 1).factorial : ℂ))⁻¹ * c j := by
    rw [← Finset.sum_range_reflect (fun j ↦ (((2 * k - 2 * j + 1).factorial : ℂ))⁻¹ * c j) (k + 1)]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    rw [show k + 1 - 1 - m = k - m by omega,
      show 2 * k - 2 * (k - m) + 1 = 2 * m + 1 by omega]
  rw [hrefl, Finset.sum_range_succ] at hdiv
  have hlast : (((2 * k - 2 * k + 1).factorial : ℂ))⁻¹ * c k = c k := by
    simp
  rw [hlast] at hdiv
  exact eq_sub_of_add_eq' hdiv.symm

/-- The $2k$-th Taylor coefficient of $\zeta \mapsto F(\zeta, z)$ at $\zeta = 0$ equals
$\Lambda_{2k, 1}(z)$. -/
theorem iteratedDeriv_lidstoneKernelOne_zero_even (z : ℂ) (k : ℕ) :
    iteratedDeriv (2 * k) (fun ζ ↦ lidstoneKernelOne ζ z) 0 / ((2 * k).factorial : ℂ) =
      (lidstonePolyOne k).eval z := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [taylorCoeff_lidstoneKernelOne_recurrence z k]
    have hpoly := congrArg (Polynomial.eval z) (lidstonePolyOne_recurrence k)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum] at hpoly
    rw [hpoly]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [ih j hj]

/-! ### Generating series convergence and identities (`Corollary:generatingseries`) -/

/-- For $|\zeta| < \pi$ and $z \in \mathbb{C}$, the Lidstone generating series
$\sum_{k \ge 0} \Lambda_{2k, 1}(z)\,\zeta^{2k}$ converges to $F(\zeta, z)$. -/
theorem hasSum_lidstoneGenSeriesOne {ζ : ℂ} (hζ : ‖ζ‖ < Real.pi) (z : ℂ) :
    HasSum (fun k : ℕ ↦ (lidstonePolyOne k).eval z * ζ ^ (2 * k)) (lidstoneKernelOne ζ z) := by
  have htaylor := Complex.hasSum_taylorSeries_on_ball (differentiableOn_lidstoneKernelOne z)
    (by simpa [Metric.mem_ball, dist_zero_right] using hζ)
  have hterm : ∀ k : ℕ,
      (((2 * k).factorial : ℂ)⁻¹ • (ζ - 0) ^ (2 * k) •
        iteratedDeriv (2 * k) (fun w ↦ lidstoneKernelOne w z) 0) =
      (lidstonePolyOne k).eval z * ζ ^ (2 * k) := by
    intro k
    rw [sub_zero, smul_eq_mul, smul_eq_mul, ← iteratedDeriv_lidstoneKernelOne_zero_even z k]
    ring
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := by
    intro a b h
    dsimp only at h
    omega
  have hzero : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ 2 * k) →
      ((n.factorial : ℂ)⁻¹ • (ζ - 0) ^ n •
        iteratedDeriv n (fun w ↦ lidstoneKernelOne w z) 0) = 0 := by
    intro n hn
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exfalso
      exact hn ⟨k, by dsimp only; omega⟩
    · rw [iteratedDeriv_lidstoneKernelOne_zero_odd z k, smul_zero, smul_zero]
  have heven := (hinj.hasSum_iff hzero).mpr htaylor
  simpa only [Function.comp_def, hterm] using heven

/-- For $|\zeta| < \pi$ and $z \in \mathbb{C}$, the complementary Lidstone generating series
$\sum_{k \ge 0} \Lambda_{2k, 0}(z)\,\zeta^{2k}$ converges to $F(\zeta, 1 - z)$. -/
theorem hasSum_lidstoneGenSeriesZero {ζ : ℂ} (hζ : ‖ζ‖ < Real.pi) (z : ℂ) :
    HasSum (fun k : ℕ ↦ (lidstonePolyZero k).eval z * ζ ^ (2 * k))
      (lidstoneKernelOne ζ (1 - z)) := by
  simpa only [lidstonePolyZero_eval_eq_one_sub] using hasSum_lidstoneGenSeriesOne hζ (1 - z)

/-- For $|\zeta| < \pi$ and $z \in \mathbb{C}$, $M_1(\zeta, z) = F(\zeta, z)$. -/
theorem lidstoneGenSeriesOne_eq_lidstoneKernelOne {ζ : ℂ} (hζ : ‖ζ‖ < Real.pi) (z : ℂ) :
    lidstoneGenSeriesOne ζ z = lidstoneKernelOne ζ z :=
  (hasSum_lidstoneGenSeriesOne hζ z).tsum_eq

/-- For $0 < |\zeta| < \pi$ and $z \in \mathbb{C}$,
$M_1(\zeta, z) = \sinh(\zeta z) / \sinh(\zeta)$. -/
theorem lidstoneGenSeriesOne_eq_sinh_div {ζ : ℂ} (h0 : ζ ≠ 0) (hζ : ‖ζ‖ < Real.pi) (z : ℂ) :
    lidstoneGenSeriesOne ζ z = Complex.sinh (ζ * z) / Complex.sinh ζ := by
  rw [lidstoneGenSeriesOne_eq_lidstoneKernelOne hζ z, lidstoneKernelOne_of_ne_zero h0]

/-- For $0 < |\zeta| < \pi$ and $z \in \mathbb{C}$,
$M_0(\zeta, z) = \cosh(\zeta z) - \sinh(\zeta z)\,(\cosh(\zeta) / \sinh(\zeta))$. -/
theorem lidstoneGenSeriesZero_eq_cosh_sub_sinh_mul_coth {ζ : ℂ} (h0 : ζ ≠ 0) (hζ : ‖ζ‖ < Real.pi)
    (z : ℂ) :
    lidstoneGenSeriesZero ζ z =
      Complex.cosh (ζ * z) - Complex.sinh (ζ * z) * (Complex.cosh ζ / Complex.sinh ζ) := by
  rw [lidstoneGenSeriesZero_eq_one_sub, lidstoneGenSeriesOne_eq_sinh_div h0 hζ,
    sinh_mul_one_sub_div_sinh_eq (sinh_ne_zero_of_norm_lt_pi h0 hζ)]

/-! ### Absolute and uniform convergence on compact subdiscs -/

private lemma exists_summable_majorant_lidstoneGenSeriesOne {r : ℝ} (hr : r < Real.pi) (z : ℂ) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ k : ℕ, ∀ ζ ∈ Metric.closedBall (0 : ℂ) r,
        ‖(lidstonePolyOne k).eval z * ζ ^ (2 * k)‖ ≤ u k := by
  set r₀ : ℝ := max r 0
  have hr₀_nonneg : 0 ≤ r₀ := le_max_right r 0
  have hr₀_lt : r₀ < Real.pi := max_lt hr Real.pi_pos
  obtain ⟨r', hr₀_lt_r', hr'_lt_pi⟩ := exists_between hr₀_lt
  have hr'_pos : 0 < r' := lt_of_le_of_lt hr₀_nonneg hr₀_lt_r'
  have hnorm_r' : ‖(r' : ℂ)‖ < Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr'_pos.le]
    exact hr'_lt_pi
  have hsumm := (hasSum_lidstoneGenSeriesOne hnorm_r' z).summable
  have htend : Filter.Tendsto
      (fun k : ℕ ↦ ‖(lidstonePolyOne k).eval z * (r' : ℂ) ^ (2 * k)‖)
      Filter.atTop (nhds 0) := by
    simpa only [norm_zero] using hsumm.tendsto_atTop_zero.norm
  obtain ⟨C, hC⟩ := htend.bddAbove_range
  refine ⟨fun k ↦ C * ((r₀ / r') ^ 2) ^ k, ?_, ?_⟩
  · apply Summable.mul_left
    apply summable_geometric_of_lt_one (sq_nonneg _)
    have hq_nonneg : 0 ≤ r₀ / r' := div_nonneg hr₀_nonneg hr'_pos.le
    have hq_lt : r₀ / r' < 1 := (div_lt_one hr'_pos).mpr hr₀_lt_r'
    nlinarith
  · intro k ζ hζ
    have hζ_le : ‖ζ‖ ≤ r₀ := le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hζ)
      (le_max_left r 0)
    have hbound : ‖(lidstonePolyOne k).eval z * (r' : ℂ) ^ (2 * k)‖ ≤ C :=
      hC ⟨k, rfl⟩
    have hr'_pow_pos : 0 < r' ^ (2 * k) := pow_pos hr'_pos (2 * k)
    have hnorm_eq :
        ‖(lidstonePolyOne k).eval z * (r' : ℂ) ^ (2 * k)‖ =
          ‖(lidstonePolyOne k).eval z‖ * r' ^ (2 * k) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr'_pos.le]
    have hnorm_ζ :
        ‖(lidstonePolyOne k).eval z * ζ ^ (2 * k)‖ =
          ‖(lidstonePolyOne k).eval z‖ * ‖ζ‖ ^ (2 * k) := by
      rw [norm_mul, norm_pow]
    rw [hnorm_ζ]
    have hpow_le : ‖ζ‖ ^ (2 * k) ≤ r₀ ^ (2 * k) := pow_le_pow_left₀ (norm_nonneg _) hζ_le _
    have hratio : r₀ ^ (2 * k) = r' ^ (2 * k) * ((r₀ / r') ^ 2) ^ k := by
      rw [← pow_mul, div_pow, mul_div_cancel₀ _ hr'_pow_pos.ne']
    calc ‖(lidstonePolyOne k).eval z‖ * ‖ζ‖ ^ (2 * k)
        ≤ ‖(lidstonePolyOne k).eval z‖ * r₀ ^ (2 * k) :=
          mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
      _ = (‖(lidstonePolyOne k).eval z‖ * r' ^ (2 * k)) * ((r₀ / r') ^ 2) ^ k := by
          rw [hratio, mul_assoc]
      _ ≤ C * ((r₀ / r') ^ 2) ^ k := by
          rw [← hnorm_eq]
          exact mul_le_mul_of_nonneg_right hbound (pow_nonneg (sq_nonneg _) k)

/-- Absolute convergence of $M_1(\zeta, z)$ on $|\zeta| < \pi$. -/
theorem summable_norm_lidstoneGenSeriesOne {ζ : ℂ} (hζ : ‖ζ‖ < Real.pi) (z : ℂ) :
    Summable (fun k : ℕ ↦ ‖(lidstonePolyOne k).eval z * ζ ^ (2 * k)‖) := by
  obtain ⟨u, hu, hle⟩ := exists_summable_majorant_lidstoneGenSeriesOne hζ z
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hle k ζ ?_) hu
  simp [Metric.mem_closedBall, dist_zero_right]

/-- Absolute convergence of $M_0(\zeta, z)$ on $|\zeta| < \pi$. -/
theorem summable_norm_lidstoneGenSeriesZero {ζ : ℂ} (hζ : ‖ζ‖ < Real.pi) (z : ℂ) :
    Summable (fun k : ℕ ↦ ‖(lidstonePolyZero k).eval z * ζ ^ (2 * k)‖) := by
  simpa only [lidstonePolyZero_eval_eq_one_sub] using summable_norm_lidstoneGenSeriesOne hζ (1 - z)

/-- Uniform convergence of the generating series $M_1(\zeta, z)$ to $F(\zeta, z)$ on every closed
disc $|\zeta| \le r < \pi$. -/
theorem hasSumUniformlyOn_lidstoneGenSeriesOne {r : ℝ} (hr : r < Real.pi) (z : ℂ) :
    HasSumUniformlyOn (fun k ζ ↦ (lidstonePolyOne k).eval z * ζ ^ (2 * k))
      (fun ζ ↦ lidstoneKernelOne ζ z) (Metric.closedBall 0 r) := by
  obtain ⟨u, hu, hle⟩ := exists_summable_majorant_lidstoneGenSeriesOne hr z
  have htsum := HasSumUniformlyOn.of_norm_le_summable hu hle
  refine htsum.congr_right fun ζ hζ ↦ ?_
  have hnorm : ‖ζ‖ < Real.pi :=
    lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hζ) hr
  exact (hasSum_lidstoneGenSeriesOne hnorm z).tsum_eq

/-- Uniform convergence of the complementary generating series $M_0(\zeta, z)$ to $F(\zeta, 1 - z)$
on every closed disc $|\zeta| \le r < \pi$. -/
theorem hasSumUniformlyOn_lidstoneGenSeriesZero {r : ℝ} (hr : r < Real.pi) (z : ℂ) :
    HasSumUniformlyOn (fun k ζ ↦ (lidstonePolyZero k).eval z * ζ ^ (2 * k))
      (fun ζ ↦ lidstoneKernelOne ζ (1 - z)) (Metric.closedBall 0 r) := by
  simpa only [lidstonePolyZero_eval_eq_one_sub] using
    hasSumUniformlyOn_lidstoneGenSeriesOne hr (1 - z)

/-! ### Exponential expansion and shift identity -/

/-- Lidstone expansion of $e^{\zeta z}$ for $|\zeta| < \pi$:
$e^{\zeta z} = M_0(\zeta, z) + e^{\zeta}\,M_1(\zeta, z)$. -/
theorem cexp_mul_eq_lidstoneGenSeries {ζ : ℂ} (hζ : ‖ζ‖ < Real.pi) (z : ℂ) :
    Complex.exp (ζ * z) =
      lidstoneGenSeriesZero ζ z + Complex.exp ζ * lidstoneGenSeriesOne ζ z := by
  by_cases h0 : ζ = 0
  · subst h0
    simp
  · rw [lidstoneGenSeriesZero_eq_one_sub, lidstoneGenSeriesOne_eq_sinh_div h0 hζ,
      lidstoneGenSeriesOne_eq_sinh_div h0 hζ]
    exact cexp_mul_eq_sinh_div_add (sinh_ne_zero_of_norm_lt_pi h0 hζ) z

/-- Shift identity for the Lidstone generating series on $|\zeta| < \pi$:
$M_1(\zeta, z + 1) - M_1(\zeta, z - 1) = 2 \cosh(\zeta z)$. -/
theorem lidstoneGenSeriesOne_shift_sub {ζ : ℂ} (hζ : ‖ζ‖ < Real.pi) (z : ℂ) :
    lidstoneGenSeriesOne ζ (z + 1) - lidstoneGenSeriesOne ζ (z - 1) =
      2 * Complex.cosh (ζ * z) := by
  by_cases h0 : ζ = 0
  · subst h0
    simp
    ring
  · have hsinh : Complex.sinh ζ ≠ 0 := sinh_ne_zero_of_norm_lt_pi h0 hζ
    rw [lidstoneGenSeriesOne_eq_sinh_div h0 hζ, lidstoneGenSeriesOne_eq_sinh_div h0 hζ,
      mul_add, mul_one, mul_sub, mul_one, Complex.sinh_add, Complex.sinh_sub]
    field_simp [hsinh]
    ring

end Papers.arxiv_2303_04514.Lidstone
