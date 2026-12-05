module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Mavlonov, Kh. N. Khushvaktov, G. P.
   Arzikulov, F. H. Haydarov, "On positive fixed points of operator of Hammerstein type with
   degenerate kernel and Gibbs Measures", arXiv:2306.08496 (v1),
   https://arxiv.org/abs/2306.08496. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08496.CubicOperator
public import Papers.arxiv_2306_08496.GibbsMeasures
public import Papers.arxiv_2306_08496.Operators

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Uniqueness of Positive Fixed Points for a Piecewise Trigonometric Degenerate Kernel

This module formalizes Section 5 of I. M. Mavlonov, Kh. N. Khushvaktov, G. P. Arzikulov, and
F. H. Haydarov, *On positive fixed points of operator of Hammerstein type with degenerate kernel
and Gibbs Measures* (`arXiv:2306.08496v1`), analyzing the Hammerstein operator $H_3$ associated with
the rank-two piecewise trigonometric kernel and its correspondence with translation-invariant
splitting Gibbs measures on the $4$-regular Cayley tree.

## Main declarations

- `zeta1`, `zeta2`: the positive continuous piecewise trigonometric functions $\zeta_1, \zeta_2$ on
  $[0, 1]$ defined in Section 5.
- `kernelF1`, `kernelF2`, `tildeKernel`, `trigKernel`: the positive continuous functions
  $F_1(\cdot; a, b)$, $F_2(\cdot; a, b)$, the displayed kernel
  $\tilde{K}(t, u; a, b) = \zeta_1(u) F_1(t; a, b) + \zeta_2(u) F_2(t; a, b)$, and its transposed
  degenerate kernel $K^*(t, u; a, b) = \zeta_1(t) F_1(u; a, b) + \zeta_2(t) F_2(u; a, b)$ used in
  the coefficient and fixed-point computations of Section 5.
- `coeffAlpha11_trig`, `coeffAlpha12_trig`, `coeffAlpha21_trig`, `coeffAlpha22_trig`,
  `coeffBeta11_trig`, `coeffBeta12_trig`, `coeffBeta21_trig`, `coeffBeta22_trig`: exact
  evaluations of the eight cubic integral coefficients via the Fundamental Theorem of Calculus.
- `trigCubicCoeffs`, `trigCubicCoeffs_isPositive`, `degenerateCubicMap_trig_eq`: the resulting
  positive `CubicCoeffs` tuple and identification with `degenerateCubicMap`.
- `criticalRatio`, `quarticPoly_trig_eval`: the critical threshold
  $a / b = \frac{35(44 + 15\pi)}{318}$ and factorization of $P_4(\xi)$.
- `symmetricFixedPoint`, `hammerstein3_tildeKernel_symmetricFixedPoint_ne`,
  `hammerstein3_trigKernel_unique_of_lt`, `hammerstein3_trigKernel_unique_of_eq`,
  `hammerstein3_trigKernel_ncard_ne_two_of_eq`, `hammerstein3_trigKernel_three_of_gt`: exact
  classification of nontrivial positive fixed points of $H_3$ for the trigonometric degenerate
  kernel, including the counterexamples to the displayed variable ordering and critical-threshold
  count.
- `trigPotential`, `interactionKernel_trigPotential`,
  `existsUnique_translationInvariant_splittingGibbsMeasure_of_hammerstein3FixedPoint`,
  `exists_three_translationInvariant_splittingGibbsMeasures_of_gt`: construction of the
  corresponding Hamiltonian potential $\xi(t, u) = \frac{1}{J\beta}\log K^*(t, u; a, b)$ on the
  $4$-regular Cayley tree and unique translation-invariant splitting Gibbs measures for each
  positive fixed point of $H_3$ (three distinct regimes for $a > \mathrm{criticalRatio} \cdot b$).

## Source correspondence

- Piecewise functions $\zeta_1, \zeta_2, F_1, F_2$ and kernel $\tilde{K}(t, u; a, b)$:
  `main.tex`, lines 475–505.
- Exact coefficient integrals $a_{ij}, b_{ij}$: `main.tex`,
  lines 517–528.
- Factorization of $P_4(\xi)$, discriminant analysis, and Theorem `addp2` `(i)`–`(iii)`:
  `main.tex`, lines 506–544.

## Formalization notes

Two discrepancies in Section 5 (`main.tex`, lines 503–544,
`arXiv:2306.08496v1`) are documented in `Papers/arxiv_2306_08496/README.md`
(`## Formalization Notes` and `## Refuted Key Results`):

1. In line 503, $\tilde{K}(t, u; a, b)$ is written with variables $(t, u)$ swapped relative to the
   Section 3 convention $K(t, u) = \varphi_1(t)\psi_1(u) + \varphi_2(t)\psi_2(u)$ (line 347),
   whereas lines 509–544 evaluate $a_{11} = \int_0^1 F_1(u; a, b)\zeta_1^3(u)\,du$ and write the
   fixed point in the span of $\zeta_1, \zeta_2$, which corresponds to
   `trigKernel a b (t, u) = zeta1 t * kernelF1 a b u + zeta2 t * kernelF2 a b u`.
   (`hammerstein3_tildeKernel_symmetricFixedPoint_ne` shows that `symmetricFixedPoint a b` is not a
   fixed point for the literal `tildeKernel a b` when $a > 0, b > 0$.)
2. In Theorem `addp2` `(ii)` (lines 512 and 539–540), the discriminant
   $D = (3a_{21} - a_{11})^2 - 4a_{22}^2$ is factored as
   $(3a_{21} - a_{11} - 2a_{22})(3a_{21} - a_{11} + a_{22})$ (missing a factor of $2$), leading to
   the claim that at $a = \frac{35(44 + 15\pi)}{318} b$ there are two positive fixed points. In
   fact, $3a_{21} - a_{11} + 2a_{22} = 0$ gives $3a_{21} - a_{11} = -2a_{22}$, so the quadratic
   factor becomes $a_{22}(\xi - 1)^2$, $\xi = 1$ is a triple root of
   $P_4(\xi) = a_{22}(\xi + 1)(\xi - 1)^3$, and $H_3$ has a unique positive fixed point
   (`hammerstein3_trigKernel_unique_of_eq`, `hammerstein3_trigKernel_ncard_ne_two_of_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2306_08496

open Polynomial Set

/-! ### Piecewise Trigonometric Basis Functions and Degenerate Kernels -/

/-- The continuous positive piecewise trigonometric weight $\zeta_1$ on $[0, 1]$, given by
$\zeta_1(u) = \frac{1}{2} + \sin(2\pi u)$ for $u \in [0, \frac{1}{2}]$ and
$\zeta_1(u) = \frac{1}{2}$ for $u \in [\frac{1}{2}, 1]$. -/
noncomputable def zeta1 : C(UnitInterval, ℝ) where
  toFun u := if (u : ℝ) ≤ 1 / 2 then 1 / 2 + Real.sin (2 * Real.pi * (u : ℝ)) else 1 / 2
  continuous_toFun := by
    refine Continuous.if_le ?_ continuous_const continuous_subtype_val continuous_const ?_
    · exact continuous_const.add
        (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))
    · intro u hu
      have harg : 2 * Real.pi * (u : ℝ) = Real.pi := by rw [hu]; ring
      rw [harg, Real.sin_pi, add_zero]

@[simp]
theorem zeta1_apply (u : UnitInterval) :
    zeta1 u = if (u : ℝ) ≤ 1 / 2 then 1 / 2 + Real.sin (2 * Real.pi * (u : ℝ)) else 1 / 2 :=
  rfl

/-- Evaluation of $\zeta_1(u)$ for $u \le \frac{1}{2}$. -/
theorem zeta1_apply_of_le_half {u : UnitInterval} (hu : (u : ℝ) ≤ 1 / 2) :
    zeta1 u = 1 / 2 + Real.sin (2 * Real.pi * (u : ℝ)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hu h

/-- Evaluation of $\zeta_1(u)$ for $\frac{1}{2} \le u$. -/
theorem zeta1_apply_of_half_le {u : UnitInterval} (hu : 1 / 2 ≤ (u : ℝ)) :
    zeta1 u = 1 / 2 := by
  rw [zeta1_apply]
  split_ifs with hle
  · have harg : 2 * Real.pi * (u : ℝ) = Real.pi := by rw [le_antisymm hle hu]; ring
    rw [harg, Real.sin_pi, add_zero]
  · rfl

/-- Lower bound $\frac{1}{2} \le \zeta_1(u)$ on $[0, 1]$. -/
theorem one_half_le_zeta1 (u : UnitInterval) : 1 / 2 ≤ zeta1 u := by
  rw [zeta1_apply]
  split_ifs with hle
  · have h0 : 0 ≤ 2 * Real.pi * (u : ℝ) := by have := u.2.1; positivity
    have hpi : 2 * Real.pi * (u : ℝ) ≤ Real.pi := by nlinarith [Real.pi_pos]
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi]
  · exact le_rfl

/-- Strict positivity $0 < \zeta_1(u)$ on $[0, 1]$. -/
theorem zeta1_pos (u : UnitInterval) : 0 < zeta1 u := by linarith [one_half_le_zeta1 u]

/-- $\zeta_1$ belongs to $C_0^+[0, 1]$. -/
theorem zeta1_mem_nonzeroPositiveCone : zeta1 ∈ NonzeroPositiveCone :=
  mem_nonzeroPositiveCone_of_pos zeta1_pos

/-- The continuous positive piecewise trigonometric weight $\zeta_2$ on $[0, 1]$, given by
$\zeta_2(u) = \frac{1}{2}$ for $u \in [0, \frac{1}{2}]$ and
$\zeta_2(u) = \frac{1}{2} - \sin(2\pi u)$ for $u \in [\frac{1}{2}, 1]$. -/
noncomputable def zeta2 : C(UnitInterval, ℝ) where
  toFun u := if (u : ℝ) ≤ 1 / 2 then 1 / 2 else 1 / 2 - Real.sin (2 * Real.pi * (u : ℝ))
  continuous_toFun := by
    refine Continuous.if_le continuous_const ?_ continuous_subtype_val continuous_const ?_
    · exact continuous_const.sub
        (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))
    · intro u hu
      have harg : 2 * Real.pi * (u : ℝ) = Real.pi := by rw [hu]; ring
      rw [harg, Real.sin_pi, sub_zero]

@[simp]
theorem zeta2_apply (u : UnitInterval) :
    zeta2 u = if (u : ℝ) ≤ 1 / 2 then 1 / 2 else 1 / 2 - Real.sin (2 * Real.pi * (u : ℝ)) :=
  rfl

/-- Evaluation of $\zeta_2(u)$ for $u \le \frac{1}{2}$. -/
theorem zeta2_apply_of_le_half {u : UnitInterval} (hu : (u : ℝ) ≤ 1 / 2) :
    zeta2 u = 1 / 2 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hu h

/-- Evaluation of $\zeta_2(u)$ for $\frac{1}{2} \le u$. -/
theorem zeta2_apply_of_half_le {u : UnitInterval} (hu : 1 / 2 ≤ (u : ℝ)) :
    zeta2 u = 1 / 2 - Real.sin (2 * Real.pi * (u : ℝ)) := by
  rw [zeta2_apply]
  split_ifs with hle
  · have harg : 2 * Real.pi * (u : ℝ) = Real.pi := by rw [le_antisymm hle hu]; ring
    rw [harg, Real.sin_pi, sub_zero]
  · rfl

/-- Lower bound $\frac{1}{2} \le \zeta_2(u)$ on $[0, 1]$. -/
theorem one_half_le_zeta2 (u : UnitInterval) : 1 / 2 ≤ zeta2 u := by
  rw [zeta2_apply]
  split_ifs with hle
  · exact le_rfl
  · push Not at hle
    have hpi1 : 0 ≤ 2 * Real.pi * (u : ℝ) - Real.pi := by nlinarith [Real.pi_pos]
    have hpi2 : 2 * Real.pi * (u : ℝ) - Real.pi ≤ Real.pi := by
      have := u.2.2; nlinarith [Real.pi_pos]
    have hsub := Real.sin_nonneg_of_nonneg_of_le_pi hpi1 hpi2
    rw [Real.sin_sub_pi] at hsub
    linarith

/-- Strict positivity $0 < \zeta_2(u)$ on $[0, 1]$. -/
theorem zeta2_pos (u : UnitInterval) : 0 < zeta2 u := by linarith [one_half_le_zeta2 u]

/-- $\zeta_2$ belongs to $C_0^+[0, 1]$. -/
theorem zeta2_mem_nonzeroPositiveCone : zeta2 ∈ NonzeroPositiveCone :=
  mem_nonzeroPositiveCone_of_pos zeta2_pos

/-- The continuous piecewise trigonometric function $F_1(t; a, b)$ on $[0, 1]$, given by
$F_1(t; a, b) = a\cos(\pi t) + b$ for $t \in [0, \frac{1}{2}]$ and
$F_1(t; a, b) = b$ for $t \in [\frac{1}{2}, 1]$. -/
noncomputable def kernelF1 (a b : ℝ) : C(UnitInterval, ℝ) where
  toFun t := if (t : ℝ) ≤ 1 / 2 then a * Real.cos (Real.pi * (t : ℝ)) + b else b
  continuous_toFun := by
    refine Continuous.if_le ?_ continuous_const continuous_subtype_val continuous_const ?_
    · exact (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))).add
        continuous_const
    · intro t ht
      have harg : Real.pi * (t : ℝ) = Real.pi / 2 := by rw [ht]; ring
      rw [harg, Real.cos_pi_div_two, mul_zero, zero_add]

@[simp]
theorem kernelF1_apply (a b : ℝ) (t : UnitInterval) :
    kernelF1 a b t = if (t : ℝ) ≤ 1 / 2 then a * Real.cos (Real.pi * (t : ℝ)) + b else b :=
  rfl

/-- Evaluation of $F_1(t; a, b)$ for $t \le \frac{1}{2}$. -/
theorem kernelF1_apply_of_le_half (a b : ℝ) {t : UnitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    kernelF1 a b t = a * Real.cos (Real.pi * (t : ℝ)) + b :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of $F_1(t; a, b)$ for $\frac{1}{2} \le t$. -/
theorem kernelF1_apply_of_half_le (a b : ℝ) {t : UnitInterval} (ht : 1 / 2 ≤ (t : ℝ)) :
    kernelF1 a b t = b := by
  rw [kernelF1_apply]
  split_ifs with hle
  · have harg : Real.pi * (t : ℝ) = Real.pi / 2 := by rw [le_antisymm hle ht]; ring
    rw [harg, Real.cos_pi_div_two, mul_zero, zero_add]
  · rfl

/-- Lower bound $b \le F_1(t; a, b)$ when $a \ge 0$. -/
theorem le_kernelF1 {a b : ℝ} (ha : 0 ≤ a) (t : UnitInterval) : b ≤ kernelF1 a b t := by
  rw [kernelF1_apply]
  split_ifs with hle
  · have h1 : -(Real.pi / 2) ≤ Real.pi * (t : ℝ) := by have := t.2.1; nlinarith [Real.pi_pos]
    have h2 : Real.pi * (t : ℝ) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hcos : 0 ≤ Real.cos (Real.pi * (t : ℝ)) := Real.cos_nonneg_of_mem_Icc ⟨h1, h2⟩
    nlinarith
  · exact le_rfl

/-- Strict positivity $0 < F_1(t; a, b)$ when $a \ge 0$ and $b > 0$. -/
theorem kernelF1_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (t : UnitInterval) :
    0 < kernelF1 a b t := by linarith [le_kernelF1 (b := b) ha t]

/-- $F_1(\cdot; a, b) \in C_0^+[0, 1]$ when $a \ge 0$ and $b > 0$. -/
theorem kernelF1_mem_nonzeroPositiveCone {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    kernelF1 a b ∈ NonzeroPositiveCone :=
  mem_nonzeroPositiveCone_of_pos (kernelF1_pos ha hb)

/-- The continuous piecewise trigonometric function $F_2(t; a, b)$ on $[0, 1]$, given by
$F_2(t; a, b) = b$ for $t \in [0, \frac{1}{2}]$ and
$F_2(t; a, b) = -a\cos(\pi t) + b$ for $t \in [\frac{1}{2}, 1]$. -/
noncomputable def kernelF2 (a b : ℝ) : C(UnitInterval, ℝ) where
  toFun t := if (t : ℝ) ≤ 1 / 2 then b else -a * Real.cos (Real.pi * (t : ℝ)) + b
  continuous_toFun := by
    refine Continuous.if_le continuous_const ?_ continuous_subtype_val continuous_const ?_
    · exact (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))).add
        continuous_const
    · intro t ht
      have harg : Real.pi * (t : ℝ) = Real.pi / 2 := by rw [ht]; ring
      rw [harg, Real.cos_pi_div_two, mul_zero, zero_add]

@[simp]
theorem kernelF2_apply (a b : ℝ) (t : UnitInterval) :
    kernelF2 a b t = if (t : ℝ) ≤ 1 / 2 then b else -a * Real.cos (Real.pi * (t : ℝ)) + b :=
  rfl

/-- Evaluation of $F_2(t; a, b)$ for $t \le \frac{1}{2}$. -/
theorem kernelF2_apply_of_le_half (a b : ℝ) {t : UnitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    kernelF2 a b t = b :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of $F_2(t; a, b)$ for $\frac{1}{2} \le t$. -/
theorem kernelF2_apply_of_half_le (a b : ℝ) {t : UnitInterval} (ht : 1 / 2 ≤ (t : ℝ)) :
    kernelF2 a b t = -a * Real.cos (Real.pi * (t : ℝ)) + b := by
  rw [kernelF2_apply]
  split_ifs with hle
  · have harg : Real.pi * (t : ℝ) = Real.pi / 2 := by rw [le_antisymm hle ht]; ring
    rw [harg, Real.cos_pi_div_two, mul_zero, zero_add]
  · rfl

/-- Lower bound $b \le F_2(t; a, b)$ when $a \ge 0$. -/
theorem le_kernelF2 {a b : ℝ} (ha : 0 ≤ a) (t : UnitInterval) : b ≤ kernelF2 a b t := by
  rw [kernelF2_apply]
  split_ifs with hle
  · exact le_rfl
  · push Not at hle
    have h1 : Real.pi / 2 ≤ Real.pi * (t : ℝ) := by nlinarith [Real.pi_pos]
    have h2 : Real.pi * (t : ℝ) ≤ Real.pi + Real.pi / 2 := by
      have := t.2.2; nlinarith [Real.pi_pos]
    have hcos : Real.cos (Real.pi * (t : ℝ)) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le h1 h2
    nlinarith

/-- Strict positivity $0 < F_2(t; a, b)$ when $a \ge 0$ and $b > 0$. -/
theorem kernelF2_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (t : UnitInterval) :
    0 < kernelF2 a b t := by linarith [le_kernelF2 (b := b) ha t]

/-- $F_2(\cdot; a, b) \in C_0^+[0, 1]$ when $a \ge 0$ and $b > 0$. -/
theorem kernelF2_mem_nonzeroPositiveCone {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    kernelF2 a b ∈ NonzeroPositiveCone :=
  mem_nonzeroPositiveCone_of_pos (kernelF2_pos ha hb)

/-- The displayed rank-two piecewise trigonometric degenerate kernel
$\tilde{K}(t, u; a, b) = \zeta_1(u) F_1(t; a, b) + \zeta_2(u) F_2(t; a, b)$. -/
noncomputable def tildeKernel (a b : ℝ) : C(UnitInterval × UnitInterval, ℝ) :=
  degenerateKernel (kernelF1 a b) (kernelF2 a b) zeta1 zeta2

@[simp]
theorem tildeKernel_apply (a b : ℝ) (t u : UnitInterval) :
    tildeKernel a b (t, u) = zeta1 u * kernelF1 a b t + zeta2 u * kernelF2 a b t := by
  simp only [tildeKernel, degenerateKernel_apply]
  ring

/-- Strict positivity of $\tilde{K}(t, u; a, b)$ on $[0, 1] \times [0, 1]$ when $a \ge 0$ and
$b > 0$. -/
theorem tildeKernel_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (t u : UnitInterval) :
    0 < tildeKernel a b (t, u) := by
  rw [tildeKernel_apply]
  exact add_pos (mul_pos (zeta1_pos u) (kernelF1_pos ha hb t))
    (mul_pos (zeta2_pos u) (kernelF2_pos ha hb t))

/-- The transposed rank-two trigonometric degenerate kernel
$K^*(t, u; a, b) = \zeta_1(t) F_1(u; a, b) + \zeta_2(t) F_2(u; a, b)$ aligned with the Section 3
degenerate-kernel convention $K(t, u) = \varphi_1(t)\psi_1(u) + \varphi_2(t)\psi_2(u)$. -/
noncomputable def trigKernel (a b : ℝ) : C(UnitInterval × UnitInterval, ℝ) :=
  degenerateKernel zeta1 zeta2 (kernelF1 a b) (kernelF2 a b)

@[simp]
theorem trigKernel_apply (a b : ℝ) (t u : UnitInterval) :
    trigKernel a b (t, u) = zeta1 t * kernelF1 a b u + zeta2 t * kernelF2 a b u :=
  rfl

/-- Symmetry $\tilde{K}(t, u; a, b) = K^*(u, t; a, b)$ between the two variable orderings. -/
theorem tildeKernel_apply_swap (a b : ℝ) (t u : UnitInterval) :
    tildeKernel a b (t, u) = trigKernel a b (u, t) := by
  simp only [tildeKernel_apply, trigKernel_apply]

/-- Strict positivity of $K^*(t, u; a, b)$ on $[0, 1] \times [0, 1]$ when $a \ge 0$ and
$b > 0$. -/
theorem trigKernel_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (t u : UnitInterval) :
    0 < trigKernel a b (t, u) := by
  rw [← tildeKernel_apply_swap]
  exact tildeKernel_pos ha hb u t

/-! ### Reflection Symmetries on $[0, 1]$ -/

private def unitSymm (u : UnitInterval) : UnitInterval :=
  ⟨1 - (u : ℝ), ⟨by linarith [u.2.2], by linarith [u.2.1]⟩⟩

private lemma zeta1_unitSymm (u : UnitInterval) : zeta1 (unitSymm u) = zeta2 u := by
  by_cases hu : (u : ℝ) ≤ 1 / 2
  · have hsymm : 1 / 2 ≤ (unitSymm u : ℝ) := by dsimp only [unitSymm]; linarith
    rw [zeta1_apply_of_half_le hsymm, zeta2_apply_of_le_half hu]
  · push Not at hu
    have hsymm : (unitSymm u : ℝ) ≤ 1 / 2 := by dsimp only [unitSymm]; linarith
    rw [zeta1_apply_of_le_half hsymm, zeta2_apply_of_half_le hu.le]
    dsimp only [unitSymm]
    have harg : 2 * Real.pi * (1 - (u : ℝ)) = 2 * Real.pi - 2 * Real.pi * (u : ℝ) := by ring
    rw [harg, Real.sin_two_pi_sub]
    ring

private lemma zeta2_unitSymm (u : UnitInterval) : zeta2 (unitSymm u) = zeta1 u := by
  by_cases hu : (u : ℝ) ≤ 1 / 2
  · have hsymm : 1 / 2 ≤ (unitSymm u : ℝ) := by dsimp only [unitSymm]; linarith
    rw [zeta2_apply_of_half_le hsymm, zeta1_apply_of_le_half hu]
    dsimp only [unitSymm]
    have harg : 2 * Real.pi * (1 - (u : ℝ)) = 2 * Real.pi - 2 * Real.pi * (u : ℝ) := by ring
    rw [harg, Real.sin_two_pi_sub]
    ring
  · push Not at hu
    have hsymm : (unitSymm u : ℝ) ≤ 1 / 2 := by dsimp only [unitSymm]; linarith
    rw [zeta2_apply_of_le_half hsymm, zeta1_apply_of_half_le hu.le]

private lemma kernelF2_unitSymm (a b : ℝ) (u : UnitInterval) :
    kernelF2 a b (unitSymm u) = kernelF1 a b u := by
  by_cases hu : (u : ℝ) ≤ 1 / 2
  · have hsymm : 1 / 2 ≤ (unitSymm u : ℝ) := by dsimp only [unitSymm]; linarith
    rw [kernelF2_apply_of_half_le a b hsymm, kernelF1_apply_of_le_half a b hu]
    dsimp only [unitSymm]
    have harg : Real.pi * (1 - (u : ℝ)) = Real.pi - Real.pi * (u : ℝ) := by ring
    rw [harg, Real.cos_pi_sub]
    ring
  · push Not at hu
    have hsymm : (unitSymm u : ℝ) ≤ 1 / 2 := by dsimp only [unitSymm]; linarith
    rw [kernelF2_apply_of_le_half a b hsymm, kernelF1_apply_of_half_le a b hu.le]

private lemma integral_unit_symm_eq (f g : UnitInterval → ℝ)
    (h : ∀ u : UnitInterval, f (unitSymm u) = g u) :
    (∫ u in (0 : ℝ)..1, f (Set.projIcc 0 1 zero_le_one u)) =
      ∫ u in (0 : ℝ)..1, g (Set.projIcc 0 1 zero_le_one u) := by
  have hcomp :
      (∫ u in (0 : ℝ)..1, f (Set.projIcc 0 1 zero_le_one (1 - u))) =
        ∫ u in (0 : ℝ)..1, f (Set.projIcc 0 1 zero_le_one u) := by
    simpa using intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun x ↦ f (Set.projIcc 0 1 zero_le_one x)) 1
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  have hsymm01 : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [Set.projIcc_of_mem zero_le_one hsymm01, Set.projIcc_of_mem zero_le_one hu]
  exact h ⟨u, hu⟩

/-! ### Exact Evaluation of Cubic Coefficients via the Fundamental Theorem of Calculus -/

private lemma integral_ftc (F f : ℝ → ℝ) (a b : ℝ)
    (hf : Continuous f) (hderiv : ∀ x, HasDerivAt F (f x) x) :
    ∫ u in a..b, f u = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) (hf.intervalIntegrable a b)

private lemma hasDerivAt_sin_mul (c x : ℝ) :
    HasDerivAt (fun u ↦ Real.sin (c * u)) (Real.cos (c * x) * c) x := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_sin (c * x)).comp x ((hasDerivAt_id x).const_mul c)

private lemma hasDerivAt_cos_mul (c x : ℝ) :
    HasDerivAt (fun u ↦ Real.cos (c * u)) (-Real.sin (c * x) * c) x := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_cos (c * x)).comp x ((hasDerivAt_id x).const_mul c)

private lemma integral_sin_two_pi_zero_half :
    ∫ u in (0 : ℝ)..(1 / 2 : ℝ), Real.sin (2 * Real.pi * u) = 1 / Real.pi := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [integral_ftc (fun u ↦ -(Real.cos (2 * Real.pi * u) / (2 * Real.pi)))
    (fun u ↦ Real.sin (2 * Real.pi * u)) 0 (1 / 2)
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    (fun x ↦ by
      convert ((hasDerivAt_cos_mul (2 * Real.pi) x).div_const (2 * Real.pi)).neg using 1
      field_simp)]
  have h1 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  have h0 : 2 * Real.pi * (0 : ℝ) = 0 := by ring
  rw [h1, h0, Real.cos_pi, Real.cos_zero]
  field_simp
  ring

private lemma integral_sin_two_pi_half_one :
    ∫ u in (1 / 2 : ℝ)..(1 : ℝ), Real.sin (2 * Real.pi * u) = -(1 / Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [integral_ftc (fun u ↦ -(Real.cos (2 * Real.pi * u) / (2 * Real.pi)))
    (fun u ↦ Real.sin (2 * Real.pi * u)) (1 / 2) 1
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    (fun x ↦ by
      convert ((hasDerivAt_cos_mul (2 * Real.pi) x).div_const (2 * Real.pi)).neg using 1
      field_simp)]
  have h1 : 2 * Real.pi * (1 : ℝ) = 2 * Real.pi := by ring
  have h2 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  rw [h1, h2, Real.cos_two_pi, Real.cos_pi]
  field_simp
  ring

private lemma integral_sin_sq_two_pi (a b : ℝ)
    (ha : Real.sin (4 * Real.pi * a) = 0) (hb : Real.sin (4 * Real.pi * b) = 0) :
    ∫ u in a..b, (Real.sin (2 * Real.pi * u)) ^ 2 = (b - a) / 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [integral_ftc (fun u ↦ u / 2 - Real.sin (4 * Real.pi * u) / (8 * Real.pi))
    (fun u ↦ (Real.sin (2 * Real.pi * u)) ^ 2) a b
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)
    (fun x ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) x := by
        simpa using (hasDerivAt_id x).div_const (2 : ℝ)
      convert h1.sub ((hasDerivAt_sin_mul (4 * Real.pi) x).div_const (8 * Real.pi)) using 1
      have h4 : 4 * Real.pi * x = 2 * (2 * Real.pi * x) := by ring
      have hcs : (Real.cos (2 * Real.pi * x)) ^ 2 = 1 - (Real.sin (2 * Real.pi * x)) ^ 2 := by
        linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * x)
      rw [h4, Real.cos_two_mul, hcs]
      field_simp
      ring), ha, hb]
  ring

private lemma hasDerivAt_pow_nat {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    ∀ n : ℕ, HasDerivAt (fun u ↦ (f u) ^ n) ((n : ℝ) * (f x) ^ (n - 1) * f') x
  | 0 => by simpa using hasDerivAt_const x (1 : ℝ)
  | n + 1 => by
    convert (hasDerivAt_pow_nat hf n).mul hf using 1
    · ext u; simp [pow_succ]
    · cases n <;> simp; ring

private lemma integral_sin_cube_two_pi_zero_half :
    ∫ u in (0 : ℝ)..(1 / 2 : ℝ), (Real.sin (2 * Real.pi * u)) ^ 3 = 2 / (3 * Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [integral_ftc
    (fun u ↦ -(Real.cos (2 * Real.pi * u) / (2 * Real.pi)) +
      (Real.cos (2 * Real.pi * u)) ^ 3 / (6 * Real.pi))
    (fun u ↦ (Real.sin (2 * Real.pi * u)) ^ 3) 0 (1 / 2)
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 3)
    (fun x ↦ by
      have hc := hasDerivAt_cos_mul (2 * Real.pi) x
      convert (hc.div_const (2 * Real.pi)).neg.add
        ((hasDerivAt_pow_nat hc 3).div_const (6 * Real.pi)) using 1
      have hcs : (Real.cos (2 * Real.pi * x)) ^ 2 = 1 - (Real.sin (2 * Real.pi * x)) ^ 2 := by
        linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * x)
      norm_num
      rw [hcs]
      field_simp
      ring)]
  have h1 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  have h0 : 2 * Real.pi * (0 : ℝ) = 0 := by ring
  rw [h1, h0, Real.cos_pi, Real.cos_zero]
  field_simp
  ring

private lemma integral_sin_cube_two_pi_half_one :
    ∫ u in (1 / 2 : ℝ)..(1 : ℝ), (Real.sin (2 * Real.pi * u)) ^ 3 = -(2 / (3 * Real.pi)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [integral_ftc
    (fun u ↦ -(Real.cos (2 * Real.pi * u) / (2 * Real.pi)) +
      (Real.cos (2 * Real.pi * u)) ^ 3 / (6 * Real.pi))
    (fun u ↦ (Real.sin (2 * Real.pi * u)) ^ 3) (1 / 2) 1
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 3)
    (fun x ↦ by
      have hc := hasDerivAt_cos_mul (2 * Real.pi) x
      convert (hc.div_const (2 * Real.pi)).neg.add
        ((hasDerivAt_pow_nat hc 3).div_const (6 * Real.pi)) using 1
      have hcs : (Real.cos (2 * Real.pi * x)) ^ 2 = 1 - (Real.sin (2 * Real.pi * x)) ^ 2 := by
        linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * x)
      norm_num
      rw [hcs]
      field_simp
      ring)]
  have h1 : 2 * Real.pi * (1 : ℝ) = 2 * Real.pi := by ring
  have h2 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  rw [h1, h2, Real.cos_two_pi, Real.cos_pi]
  field_simp
  ring

private lemma integral_cos_pi_zero_half :
    ∫ u in (0 : ℝ)..(1 / 2 : ℝ), Real.cos (Real.pi * u) = 1 / Real.pi := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [integral_ftc (fun u ↦ Real.sin (Real.pi * u) / Real.pi)
    (fun u ↦ Real.cos (Real.pi * u)) 0 (1 / 2)
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    (fun x ↦ by
      convert (hasDerivAt_sin_mul Real.pi x).div_const Real.pi using 1
      field_simp)]
  have h1 : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  have h0 : Real.pi * (0 : ℝ) = 0 := by ring
  rw [h1, h0, Real.sin_pi_div_two, Real.sin_zero]
  field_simp
  ring

private lemma integral_cos_pi_mul_sin_two_pi_zero_half :
    ∫ u in (0 : ℝ)..(1 / 2 : ℝ),
      Real.cos (Real.pi * u) * Real.sin (2 * Real.pi * u) = 2 / (3 * Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [integral_ftc (fun u ↦ -(2 * (Real.cos (Real.pi * u)) ^ 3 / (3 * Real.pi)))
    (fun u ↦ Real.cos (Real.pi * u) * Real.sin (2 * Real.pi * u)) 0 (1 / 2)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    (fun x ↦ by
      have hc := hasDerivAt_cos_mul Real.pi x
      convert (((hasDerivAt_pow_nat hc 3).const_mul (2 : ℝ)).div_const (3 * Real.pi)).neg using 1
      have h2 : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
      rw [h2, Real.sin_two_mul]
      norm_num
      field_simp)]
  have h1 : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  have h0 : Real.pi * (0 : ℝ) = 0 := by ring
  rw [h1, h0, Real.cos_pi_div_two, Real.cos_zero]
  field_simp
  ring

private lemma integral_cos_pi_mul_sin_sq_two_pi_zero_half :
    ∫ u in (0 : ℝ)..(1 / 2 : ℝ),
      Real.cos (Real.pi * u) * (Real.sin (2 * Real.pi * u)) ^ 2 = 8 / (15 * Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [integral_ftc
    (fun u ↦ 4 * (Real.sin (Real.pi * u)) ^ 3 / (3 * Real.pi) -
      4 * (Real.sin (Real.pi * u)) ^ 5 / (5 * Real.pi))
    (fun u ↦ Real.cos (Real.pi * u) * (Real.sin (2 * Real.pi * u)) ^ 2) 0 (1 / 2)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2))
    (fun x ↦ by
      have hs := hasDerivAt_sin_mul Real.pi x
      convert (((hasDerivAt_pow_nat hs 3).const_mul (4 : ℝ)).div_const (3 * Real.pi)).sub
        (((hasDerivAt_pow_nat hs 5).const_mul (4 : ℝ)).div_const (5 * Real.pi)) using 1
      have h2x : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
      have hcs : (Real.cos (Real.pi * x)) ^ 2 = 1 - (Real.sin (Real.pi * x)) ^ 2 := by
        linear_combination Real.cos_sq_add_sin_sq (Real.pi * x)
      rw [h2x, Real.sin_two_mul]
      norm_num
      field_simp
      linear_combination 4 * Real.cos (Real.pi * x) * (Real.sin (Real.pi * x)) ^ 2 * hcs)]
  have h1 : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  have h0 : Real.pi * (0 : ℝ) = 0 := by ring
  rw [h1, h0, Real.sin_pi_div_two, Real.sin_zero]
  field_simp
  ring

private lemma integral_cos_pi_mul_sin_cube_two_pi_zero_half :
    ∫ u in (0 : ℝ)..(1 / 2 : ℝ),
      Real.cos (Real.pi * u) * (Real.sin (2 * Real.pi * u)) ^ 3 = 16 / (35 * Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [integral_ftc
    (fun u ↦ -(8 * (Real.cos (Real.pi * u)) ^ 5 / (5 * Real.pi)) +
      8 * (Real.cos (Real.pi * u)) ^ 7 / (7 * Real.pi))
    (fun u ↦ Real.cos (Real.pi * u) * (Real.sin (2 * Real.pi * u)) ^ 3) 0 (1 / 2)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 3))
    (fun x ↦ by
      have hc := hasDerivAt_cos_mul Real.pi x
      convert (((hasDerivAt_pow_nat hc 5).const_mul (8 : ℝ)).div_const (5 * Real.pi)).neg.add
        (((hasDerivAt_pow_nat hc 7).const_mul (8 : ℝ)).div_const (7 * Real.pi)) using 1
      have h2x : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
      have hsc : (Real.sin (Real.pi * x)) ^ 2 = 1 - (Real.cos (Real.pi * x)) ^ 2 := by
        linear_combination Real.cos_sq_add_sin_sq (Real.pi * x)
      rw [h2x, Real.sin_two_mul]
      norm_num
      field_simp
      linear_combination 8 * (Real.cos (Real.pi * x)) ^ 4 * Real.sin (Real.pi * x) * hsc)]
  have h1 : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  have h0 : Real.pi * (0 : ℝ) = 0 := by ring
  rw [h1, h0, Real.cos_pi_div_two, Real.cos_zero]
  field_simp
  ring

private lemma integral_linear_comb4 (a b c₀ c₁ c₂ c₃ : ℝ) :
    (∫ u in a..b,
      c₀ + c₁ * Real.sin (2 * Real.pi * u) + c₂ * (Real.sin (2 * Real.pi * u)) ^ 2 +
        c₃ * (Real.sin (2 * Real.pi * u)) ^ 3) =
      c₀ * (b - a) + c₁ * (∫ u in a..b, Real.sin (2 * Real.pi * u)) +
        c₂ * (∫ u in a..b, (Real.sin (2 * Real.pi * u)) ^ 2) +
        c₃ * (∫ u in a..b, (Real.sin (2 * Real.pi * u)) ^ 3) := by
  have hs : Continuous fun u : ℝ ↦ Real.sin (2 * Real.pi * u) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_add
      (f := fun u ↦ c₀ + c₁ * Real.sin (2 * Real.pi * u) + c₂ * (Real.sin (2 * Real.pi * u)) ^ 2)
      (g := fun u ↦ c₃ * (Real.sin (2 * Real.pi * u)) ^ 3)
      (((continuous_const.add (continuous_const.mul hs)).add
        (continuous_const.mul (hs.pow 2))).intervalIntegrable a b)
      ((continuous_const.mul (hs.pow 3)).intervalIntegrable a b),
    intervalIntegral.integral_add
      (f := fun u ↦ c₀ + c₁ * Real.sin (2 * Real.pi * u))
      (g := fun u ↦ c₂ * (Real.sin (2 * Real.pi * u)) ^ 2)
      ((continuous_const.add (continuous_const.mul hs)).intervalIntegrable a b)
      ((continuous_const.mul (hs.pow 2)).intervalIntegrable a b),
    intervalIntegral.integral_add
      (f := fun _ ↦ c₀) (g := fun u ↦ c₁ * Real.sin (2 * Real.pi * u))
      (continuous_const.intervalIntegrable a b)
      ((continuous_const.mul hs).intervalIntegrable a b),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

private lemma integral_cos_linear_comb4_zero_half (c₀ c₁ c₂ c₃ : ℝ) :
    (∫ u in (0 : ℝ)..(1 / 2 : ℝ),
      c₀ * Real.cos (Real.pi * u) + c₁ * (Real.cos (Real.pi * u) * Real.sin (2 * Real.pi * u)) +
        c₂ * (Real.cos (Real.pi * u) * (Real.sin (2 * Real.pi * u)) ^ 2) +
        c₃ * (Real.cos (Real.pi * u) * (Real.sin (2 * Real.pi * u)) ^ 3)) =
      c₀ * (1 / Real.pi) + c₁ * (2 / (3 * Real.pi)) + c₂ * (8 / (15 * Real.pi)) +
        c₃ * (16 / (35 * Real.pi)) := by
  have hc : Continuous fun u : ℝ ↦ Real.cos (Real.pi * u) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hs : Continuous fun u : ℝ ↦ Real.sin (2 * Real.pi * u) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_add
      (f := fun u ↦ c₀ * Real.cos (Real.pi * u) +
        c₁ * (Real.cos (Real.pi * u) * Real.sin (2 * Real.pi * u)) +
        c₂ * (Real.cos (Real.pi * u) * (Real.sin (2 * Real.pi * u)) ^ 2))
      (g := fun u ↦ c₃ * (Real.cos (Real.pi * u) * (Real.sin (2 * Real.pi * u)) ^ 3))
      ((((continuous_const.mul hc).add (continuous_const.mul (hc.mul hs))).add
        (continuous_const.mul (hc.mul (hs.pow 2)))).intervalIntegrable 0 (1 / 2))
      ((continuous_const.mul (hc.mul (hs.pow 3))).intervalIntegrable 0 (1 / 2)),
    intervalIntegral.integral_add
      (f := fun u ↦ c₀ * Real.cos (Real.pi * u) +
        c₁ * (Real.cos (Real.pi * u) * Real.sin (2 * Real.pi * u)))
      (g := fun u ↦ c₂ * (Real.cos (Real.pi * u) * (Real.sin (2 * Real.pi * u)) ^ 2))
      (((continuous_const.mul hc).add (continuous_const.mul (hc.mul hs))).intervalIntegrable
        0 (1 / 2))
      ((continuous_const.mul (hc.mul (hs.pow 2))).intervalIntegrable 0 (1 / 2)),
    intervalIntegral.integral_add
      (f := fun u ↦ c₀ * Real.cos (Real.pi * u))
      (g := fun u ↦ c₁ * (Real.cos (Real.pi * u) * Real.sin (2 * Real.pi * u)))
      ((continuous_const.mul hc).intervalIntegrable 0 (1 / 2))
      ((continuous_const.mul (hc.mul hs)).intervalIntegrable 0 (1 / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_pi_zero_half, integral_cos_pi_mul_sin_two_pi_zero_half,
    integral_cos_pi_mul_sin_sq_two_pi_zero_half, integral_cos_pi_mul_sin_cube_two_pi_zero_half]

private lemma integral_cos_plus_const_linear_comb4_zero_half (a b c₀ c₁ c₂ c₃ : ℝ) :
    (∫ u in (0 : ℝ)..(1 / 2 : ℝ),
      (a * Real.cos (Real.pi * u) + b) *
        (c₀ + c₁ * Real.sin (2 * Real.pi * u) + c₂ * (Real.sin (2 * Real.pi * u)) ^ 2 +
          c₃ * (Real.sin (2 * Real.pi * u)) ^ 3)) =
      (a * c₀ * (1 / Real.pi) + a * c₁ * (2 / (3 * Real.pi)) +
        a * c₂ * (8 / (15 * Real.pi)) + a * c₃ * (16 / (35 * Real.pi))) +
      (b * c₀ * (1 / 2) + b * c₁ * (1 / Real.pi) +
        b * c₂ * (1 / 4) + b * c₃ * (2 / (3 * Real.pi))) := by
  have hc : Continuous fun u : ℝ ↦ Real.cos (Real.pi * u) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hs : Continuous fun u : ℝ ↦ Real.sin (2 * Real.pi * u) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  let g₁ : ℝ → ℝ := fun u ↦
    (a * c₀) * Real.cos (Real.pi * u) +
      (a * c₁) * (Real.cos (Real.pi * u) * Real.sin (2 * Real.pi * u)) +
      (a * c₂) * (Real.cos (Real.pi * u) * (Real.sin (2 * Real.pi * u)) ^ 2) +
      (a * c₃) * (Real.cos (Real.pi * u) * (Real.sin (2 * Real.pi * u)) ^ 3)
  let g₂ : ℝ → ℝ := fun u ↦
    (b * c₀) + (b * c₁) * Real.sin (2 * Real.pi * u) +
      (b * c₂) * (Real.sin (2 * Real.pi * u)) ^ 2 +
      (b * c₃) * (Real.sin (2 * Real.pi * u)) ^ 3
  have hg₁ : IntervalIntegrable g₁ MeasureTheory.volume 0 (1 / 2) :=
    ((((continuous_const.mul hc).add (continuous_const.mul (hc.mul hs))).add
      (continuous_const.mul (hc.mul (hs.pow 2)))).add
      (continuous_const.mul (hc.mul (hs.pow 3)))).intervalIntegrable 0 (1 / 2)
  have hg₂ : IntervalIntegrable g₂ MeasureTheory.volume 0 (1 / 2) :=
    (((continuous_const.add (continuous_const.mul hs)).add
      (continuous_const.mul (hs.pow 2))).add
      (continuous_const.mul (hs.pow 3))).intervalIntegrable 0 (1 / 2)
  have hrew : (fun u : ℝ ↦
      (a * Real.cos (Real.pi * u) + b) *
        (c₀ + c₁ * Real.sin (2 * Real.pi * u) + c₂ * (Real.sin (2 * Real.pi * u)) ^ 2 +
          c₃ * (Real.sin (2 * Real.pi * u)) ^ 3)) =
      fun u : ℝ ↦ g₁ u + g₂ u := by
    funext u; dsimp only [g₁, g₂]; ring
  have hsin0 : Real.sin (4 * Real.pi * (0 : ℝ)) = 0 := by
    have h0 : 4 * Real.pi * (0 : ℝ) = 0 := by ring
    rw [h0, Real.sin_zero]
  have hsinhalf : Real.sin (4 * Real.pi * (1 / 2 : ℝ)) = 0 := by
    have h2 : 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [h2, Real.sin_two_pi]
  have hsq0 : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), (Real.sin (2 * Real.pi * u)) ^ 2 = 1 / 4 := by
    rw [integral_sin_sq_two_pi 0 (1 / 2) hsin0 hsinhalf]; norm_num
  rw [hrew, intervalIntegral.integral_add hg₁ hg₂,
    integral_cos_linear_comb4_zero_half, integral_linear_comb4,
    integral_sin_two_pi_zero_half, hsq0, integral_sin_cube_two_pi_zero_half]
  ring

private lemma integral_unit_kernelF1_piecewise (a b : ℝ) (g : UnitInterval → ℝ)
    (hg : Continuous g) (c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ : ℝ)
    (h0 : ∀ u : UnitInterval, (u : ℝ) ≤ 1 / 2 →
      g u = c₀ + c₁ * Real.sin (2 * Real.pi * (u : ℝ)) +
        c₂ * (Real.sin (2 * Real.pi * (u : ℝ))) ^ 2 +
        c₃ * (Real.sin (2 * Real.pi * (u : ℝ))) ^ 3)
    (h1 : ∀ u : UnitInterval, 1 / 2 ≤ (u : ℝ) →
      b * g u = d₀ + d₁ * Real.sin (2 * Real.pi * (u : ℝ)) +
        d₂ * (Real.sin (2 * Real.pi * (u : ℝ))) ^ 2 +
        d₃ * (Real.sin (2 * Real.pi * (u : ℝ))) ^ 3) :
    (∫ u in (0 : ℝ)..1,
      kernelF1 a b (Set.projIcc 0 1 zero_le_one u) * g (Set.projIcc 0 1 zero_le_one u)) =
      ((a * c₀ * (1 / Real.pi) + a * c₁ * (2 / (3 * Real.pi)) +
          a * c₂ * (8 / (15 * Real.pi)) + a * c₃ * (16 / (35 * Real.pi))) +
        (b * c₀ * (1 / 2) + b * c₁ * (1 / Real.pi) +
          b * c₂ * (1 / 4) + b * c₃ * (2 / (3 * Real.pi)))) +
      (d₀ * (1 / 2) + d₁ * (-(1 / Real.pi)) + d₂ * (1 / 4) + d₃ * (-(2 / (3 * Real.pi)))) := by
  have hcont : Continuous fun u : ℝ ↦
      kernelF1 a b (Set.projIcc 0 1 zero_le_one u) * g (Set.projIcc 0 1 zero_le_one u) :=
    ((kernelF1 a b).continuous.comp continuous_projIcc).mul (hg.comp continuous_projIcc)
  have hsinhalf : Real.sin (4 * Real.pi * (1 / 2 : ℝ)) = 0 := by
    have h2 : 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [h2, Real.sin_two_pi]
  have hsin1 : Real.sin (4 * Real.pi * (1 : ℝ)) = 0 := by
    have h4 : 4 * Real.pi * (1 : ℝ) = 2 * (2 * Real.pi) := by ring
    rw [h4, Real.sin_two_mul, Real.sin_two_pi]; ring
  have hsq1 : ∫ u in (1 / 2 : ℝ)..(1 : ℝ), (Real.sin (2 * Real.pi * u)) ^ 2 = 1 / 4 := by
    rw [integral_sin_sq_two_pi (1 / 2) 1 hsinhalf hsin1]; norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1),
    ← integral_cos_plus_const_linear_comb4_zero_half]
  congr 1
  · refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
    have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
    rw [Set.projIcc_of_mem zero_le_one hu01, kernelF1_apply_of_le_half a b hu.2, h0 _ hu.2]
  · have hcongr :
        (∫ u in (1 / 2 : ℝ)..1,
          kernelF1 a b (Set.projIcc 0 1 zero_le_one u) * g (Set.projIcc 0 1 zero_le_one u)) =
        ∫ u in (1 / 2 : ℝ)..1,
          d₀ + d₁ * Real.sin (2 * Real.pi * u) + d₂ * (Real.sin (2 * Real.pi * u)) ^ 2 +
            d₃ * (Real.sin (2 * Real.pi * u)) ^ 3 := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hu
      have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
      rw [Set.projIcc_of_mem zero_le_one hu01, kernelF1_apply_of_half_le a b hu.1, h1 _ hu.1]
    rw [hcongr, integral_linear_comb4,
      integral_sin_two_pi_half_one, hsq1, integral_sin_cube_two_pi_half_one]
    ring

/-- Exact value $a_{11} = \int_0^1 F_1(u; a, b)\zeta_1^3(u)\,du =
\frac{527}{280\pi} a + \frac{17}{12\pi} b + \frac{b}{2}$. -/
theorem coeffAlpha11_trig (a b : ℝ) :
    coeffAlpha11 zeta1 (kernelF1 a b) =
      527 / (280 * Real.pi) * a + 17 / (12 * Real.pi) * b + b / 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  change (∫ u in (0 : ℝ)..1,
    kernelF1 a b (Set.projIcc 0 1 zero_le_one u) *
      (zeta1 (Set.projIcc 0 1 zero_le_one u)) ^ 3) = _
  rw [integral_unit_kernelF1_piecewise a b (fun u ↦ (zeta1 u) ^ 3) (zeta1.continuous.pow 3)
    (1 / 8) (3 / 4) (3 / 2) 1 (b / 8) 0 0 0
    (fun u hu ↦ by rw [zeta1_apply_of_le_half hu]; ring)
    (fun u hu ↦ by rw [zeta1_apply_of_half_le hu]; ring)]
  field_simp
  ring

/-- Exact value $a_{12} = \int_0^1 F_1(u; a, b)\zeta_1^2(u)\zeta_2(u)\,du =
\frac{29a}{40\pi} + \frac{3b}{4\pi} + \frac{b}{4}$. -/
theorem coeffAlpha12_trig (a b : ℝ) :
    coeffAlpha12 zeta1 zeta2 (kernelF1 a b) =
      29 * a / (40 * Real.pi) + 3 * b / (4 * Real.pi) + b / 4 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrew :
      coeffAlpha12 zeta1 zeta2 (kernelF1 a b) =
      ∫ u in (0 : ℝ)..1,
        kernelF1 a b (Set.projIcc 0 1 zero_le_one u) *
          ((zeta1 (Set.projIcc 0 1 zero_le_one u)) ^ 2 *
            zeta2 (Set.projIcc 0 1 zero_le_one u)) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hrew, integral_unit_kernelF1_piecewise a b (fun u ↦ (zeta1 u) ^ 2 * zeta2 u)
    ((zeta1.continuous.pow 2).mul zeta2.continuous)
    (1 / 8) (1 / 2) (1 / 2) 0 (b / 8) (-b / 4) 0 0
    (fun u hu ↦ by rw [zeta1_apply_of_le_half hu, zeta2_apply_of_le_half hu]; ring)
    (fun u hu ↦ by rw [zeta1_apply_of_half_le hu, zeta2_apply_of_half_le hu]; ring)]
  field_simp
  ring

/-- Exact value $a_{21} = \int_0^1 F_1(u; a, b)\zeta_1(u)\zeta_2^2(u)\,du =
\frac{7a}{24\pi} + \frac{3b}{4\pi} + \frac{b}{4}$. -/
theorem coeffAlpha21_trig (a b : ℝ) :
    coeffAlpha21 zeta1 zeta2 (kernelF1 a b) =
      7 * a / (24 * Real.pi) + 3 * b / (4 * Real.pi) + b / 4 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrew :
      coeffAlpha21 zeta1 zeta2 (kernelF1 a b) =
      ∫ u in (0 : ℝ)..1,
        kernelF1 a b (Set.projIcc 0 1 zero_le_one u) *
          (zeta1 (Set.projIcc 0 1 zero_le_one u) *
            (zeta2 (Set.projIcc 0 1 zero_le_one u)) ^ 2) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hrew, integral_unit_kernelF1_piecewise a b (fun u ↦ zeta1 u * (zeta2 u) ^ 2)
    (zeta1.continuous.mul (zeta2.continuous.pow 2))
    (1 / 8) (1 / 4) 0 0 (b / 8) (-b / 2) (b / 2) 0
    (fun u hu ↦ by rw [zeta1_apply_of_le_half hu, zeta2_apply_of_le_half hu]; ring)
    (fun u hu ↦ by rw [zeta1_apply_of_half_le hu, zeta2_apply_of_half_le hu]; ring)]
  field_simp
  ring

/-- Exact value $a_{22} = \int_0^1 F_1(u; a, b)\zeta_2^3(u)\,du =
\frac{a}{8\pi} + \frac{17b}{12\pi} + \frac{b}{2}$. -/
theorem coeffAlpha22_trig (a b : ℝ) :
    coeffAlpha22 zeta2 (kernelF1 a b) =
      a / (8 * Real.pi) + 17 * b / (12 * Real.pi) + b / 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  change (∫ u in (0 : ℝ)..1,
    kernelF1 a b (Set.projIcc 0 1 zero_le_one u) *
      (zeta2 (Set.projIcc 0 1 zero_le_one u)) ^ 3) = _
  rw [integral_unit_kernelF1_piecewise a b (fun u ↦ (zeta2 u) ^ 3) (zeta2.continuous.pow 3)
    (1 / 8) 0 0 0 (b / 8) (-3 * b / 4) (3 * b / 2) (-b)
    (fun u hu ↦ by rw [zeta2_apply_of_le_half hu]; ring)
    (fun u hu ↦ by rw [zeta2_apply_of_half_le hu]; ring)]
  field_simp
  ring

/-- Reflection symmetry $b_{11} = a_{22}$. -/
theorem coeffBeta11_trig (a b : ℝ) :
    coeffBeta11 zeta1 (kernelF2 a b) = coeffAlpha22 zeta2 (kernelF1 a b) :=
  integral_unit_symm_eq (fun u ↦ kernelF2 a b u * (zeta1 u) ^ 3)
    (fun u ↦ kernelF1 a b u * (zeta2 u) ^ 3)
    (fun u ↦ by rw [kernelF2_unitSymm, zeta1_unitSymm])

/-- Reflection symmetry $b_{12} = a_{21}$. -/
theorem coeffBeta12_trig (a b : ℝ) :
    coeffBeta12 zeta1 zeta2 (kernelF2 a b) = coeffAlpha21 zeta1 zeta2 (kernelF1 a b) :=
  integral_unit_symm_eq (fun u ↦ kernelF2 a b u * (zeta1 u) ^ 2 * zeta2 u)
    (fun u ↦ kernelF1 a b u * zeta1 u * (zeta2 u) ^ 2)
    (fun u ↦ by rw [kernelF2_unitSymm, zeta1_unitSymm, zeta2_unitSymm]; ring)

/-- Reflection symmetry $b_{21} = a_{12}$. -/
theorem coeffBeta21_trig (a b : ℝ) :
    coeffBeta21 zeta1 zeta2 (kernelF2 a b) = coeffAlpha12 zeta1 zeta2 (kernelF1 a b) :=
  integral_unit_symm_eq (fun u ↦ kernelF2 a b u * zeta1 u * (zeta2 u) ^ 2)
    (fun u ↦ kernelF1 a b u * (zeta1 u) ^ 2 * zeta2 u)
    (fun u ↦ by rw [kernelF2_unitSymm, zeta1_unitSymm, zeta2_unitSymm]; ring)

/-- Reflection symmetry $b_{22} = a_{11}$. -/
theorem coeffBeta22_trig (a b : ℝ) :
    coeffBeta22 zeta2 (kernelF2 a b) = coeffAlpha11 zeta1 (kernelF1 a b) :=
  integral_unit_symm_eq (fun u ↦ kernelF2 a b u * (zeta2 u) ^ 3)
    (fun u ↦ kernelF1 a b u * (zeta1 u) ^ 3)
    (fun u ↦ by rw [kernelF2_unitSymm, zeta2_unitSymm])

/-- The eight explicit cubic operator coefficients $a_{ij}, b_{ij}$ evaluated for the piecewise
trigonometric kernel with parameters $(a, b)$. -/
noncomputable def trigCubicCoeffs (a b : ℝ) : CubicCoeffs where
  a₁₁ := 527 / (280 * Real.pi) * a + 17 / (12 * Real.pi) * b + b / 2
  a₁₂ := 29 * a / (40 * Real.pi) + 3 * b / (4 * Real.pi) + b / 4
  a₂₁ := 7 * a / (24 * Real.pi) + 3 * b / (4 * Real.pi) + b / 4
  a₂₂ := a / (8 * Real.pi) + 17 * b / (12 * Real.pi) + b / 2
  b₁₁ := a / (8 * Real.pi) + 17 * b / (12 * Real.pi) + b / 2
  b₁₂ := 7 * a / (24 * Real.pi) + 3 * b / (4 * Real.pi) + b / 4
  b₂₁ := 29 * a / (40 * Real.pi) + 3 * b / (4 * Real.pi) + b / 4
  b₂₂ := 527 / (280 * Real.pi) * a + 17 / (12 * Real.pi) * b + b / 2

/-- All eight entries of `trigCubicCoeffs a b` are strictly positive when $a \ge 0$ and
$b > 0$. -/
theorem trigCubicCoeffs_isPositive {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (trigCubicCoeffs a b).IsPositive := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [trigCubicCoeffs] <;> positivity

/-- Identification of the degenerate cubic operator of `trigKernel a b` with
`cubicOperator (trigCubicCoeffs a b)`. -/
theorem degenerateCubicMap_trig_eq (a b : ℝ) :
    degenerateCubicMap zeta1 zeta2 (kernelF1 a b) (kernelF2 a b) =
      cubicOperator (trigCubicCoeffs a b) := by
  funext ⟨x, y⟩
  simp only [degenerateCubicMap_apply, cubicOperator_apply, trigCubicCoeffs,
    coeffAlpha11_trig, coeffAlpha12_trig, coeffAlpha21_trig, coeffAlpha22_trig,
    coeffBeta11_trig, coeffBeta12_trig, coeffBeta21_trig, coeffBeta22_trig]

/-! ### Quartic Factorization, Discriminant Threshold, and Main Theorem (`addp2`) -/

/-- The critical parameter ratio $\frac{35(44 + 15\pi)}{318}$ separating uniqueness from
multiplicity of positive fixed points. -/
noncomputable def criticalRatio : ℝ :=
  35 * (44 + 15 * Real.pi) / 318

/-- Strict positivity of `criticalRatio`. -/
theorem criticalRatio_pos : 0 < criticalRatio := by
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold criticalRatio
  positivity

/-- Non-vacuity witness for the subcritical regime $0 < a$, $0 < b$,
$a < \mathrm{criticalRatio} \cdot b$ of Theorem `addp2` `(i)`. -/
theorem exists_trigKernel_subcritical_params :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a < criticalRatio * b := by
  refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold criticalRatio
  linarith

/-- Non-vacuity witness for the critical threshold $0 < a$, $0 < b$,
$a = \mathrm{criticalRatio} \cdot b$ of Theorem `addp2` `(ii)`. -/
theorem exists_trigKernel_critical_params :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a = criticalRatio * b :=
  ⟨criticalRatio, 1, criticalRatio_pos, zero_lt_one, (mul_one _).symm⟩

/-- Non-vacuity witness for the supercritical regime $0 < a$, $0 < b$,
$\mathrm{criticalRatio} \cdot b < a$ of Theorem `addp2` `(iii)`. -/
theorem exists_trigKernel_supercritical_params :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ criticalRatio * b < a :=
  ⟨criticalRatio + 1, 1, by linarith [criticalRatio_pos], zero_lt_one, by linarith⟩

/-- Factorization of the quartic polynomial $P_4(\xi)$ for `trigCubicCoeffs a b`:
$P_4(\xi) = (\xi - 1)(\xi + 1)(a_{22}\xi^2 + (3a_{21} - a_{11})\xi + a_{22})$. -/
theorem quarticPoly_trig_eval (a b ξ : ℝ) :
    (quarticPoly (trigCubicCoeffs a b)).eval ξ =
      (ξ - 1) * (ξ + 1) *
        ((trigCubicCoeffs a b).a₂₂ * ξ ^ 2 +
          (3 * (trigCubicCoeffs a b).a₂₁ - (trigCubicCoeffs a b).a₁₁) * ξ +
          (trigCubicCoeffs a b).a₂₂) := by
  simp only [quarticPoly_eval, trigCubicCoeffs]
  ring

/-- The first factor $3a_{21} - a_{11} - 2a_{22}$ of the quadratic discriminant is strictly
negative for all $a \ge 0$ and $b > 0$. -/
theorem trig_linear_sub_two_a22_neg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    3 * (trigCubicCoeffs a b).a₂₁ - (trigCubicCoeffs a b).a₁₁ -
      2 * (trigCubicCoeffs a b).a₂₂ < 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hid :
      3 * (trigCubicCoeffs a b).a₂₁ - (trigCubicCoeffs a b).a₁₁ -
        2 * (trigCubicCoeffs a b).a₂₂ =
      -(44 / (35 * Real.pi) * a + 2 / Real.pi * b + 3 / 4 * b) := by
    dsimp only [trigCubicCoeffs]
    field_simp
    ring
  rw [hid]
  have hpos : 0 < 44 / (35 * Real.pi) * a + 2 / Real.pi * b + 3 / 4 * b := by positivity
  linarith

/-- Exact formula for the second discriminant factor:
$3a_{21} - a_{11} + 2a_{22} = \frac{318}{420\pi}(\mathrm{criticalRatio} \cdot b - a)$. -/
theorem trig_linear_add_two_a22_eq (a b : ℝ) :
    3 * (trigCubicCoeffs a b).a₂₁ - (trigCubicCoeffs a b).a₁₁ +
      2 * (trigCubicCoeffs a b).a₂₂ =
      318 / (420 * Real.pi) * (criticalRatio * b - a) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp only [trigCubicCoeffs, criticalRatio]
  field_simp
  ring

/-- The explicit symmetric positive fixed point
$f(t) = \left(\frac{177a}{35\pi} + \frac{44 + 15\pi}{6\pi}b\right)^{-1/2}(\zeta_1(t) + \zeta_2(t))$.
-/
noncomputable def symmetricFixedPoint (a b : ℝ) : C(UnitInterval, ℝ) :=
  (1 / Real.sqrt (177 * a / (35 * Real.pi) + (44 + 15 * Real.pi) / (6 * Real.pi) * b)) •
    (zeta1 + zeta2)

private lemma symmetricFixedPoint_denom_eq (a b : ℝ) :
    (trigCubicCoeffs a b).a₁₁ + 3 * (trigCubicCoeffs a b).a₁₂ * 1 +
      3 * (trigCubicCoeffs a b).a₂₁ * 1 ^ 2 + (trigCubicCoeffs a b).a₂₂ * 1 ^ 3 =
      177 * a / (35 * Real.pi) + (44 + 15 * Real.pi) / (6 * Real.pi) * b := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp only [trigCubicCoeffs]
  field_simp
  ring

private lemma symmetricFixedPoint_denom_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 < 177 * a / (35 * Real.pi) + (44 + 15 * Real.pi) / (6 * Real.pi) * b := by
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- The symmetric candidate `symmetricFixedPoint a b` belongs to $C_0^+[0, 1]$ when $a \ge 0$ and
$b > 0$. -/
theorem symmetricFixedPoint_mem_nonzeroPositiveCone {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    symmetricFixedPoint a b ∈ NonzeroPositiveCone := by
  have hscale :
      0 < 1 / Real.sqrt (177 * a / (35 * Real.pi) + (44 + 15 * Real.pi) / (6 * Real.pi) * b) :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (symmetricFixedPoint_denom_pos ha hb))
  exact smul_mem_nonzeroPositiveCone hscale
    (mem_nonzeroPositiveCone_of_pos fun t ↦ add_pos (zeta1_pos t) (zeta2_pos t))

/-- `symmetricFixedPoint a b` is a fixed point of $H_3$ for `trigKernel a b` for all $a \ge 0$
and $b > 0$. -/
theorem hammerstein3_trigKernel_symmetricFixedPoint {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    hammersteinOperator (trigKernel a b) 3 (symmetricFixedPoint a b) =
      symmetricFixedPoint a b := by
  let c := trigCubicCoeffs a b
  have hc : c.IsPositive := trigCubicCoeffs_isPositive ha hb
  have hroot1 : (quarticPoly c).eval 1 = 0 := by rw [quarticPoly_trig_eval]; ring
  have hfp := (cubicFixedPoint_of_pos_root hc zero_lt_one hroot1).2
  have hroot_eq :
      cubicFixedPointOfRoot c 1 =
        (1 / Real.sqrt (177 * a / (35 * Real.pi) + (44 + 15 * Real.pi) / (6 * Real.pi) * b),
         1 / Real.sqrt (177 * a / (35 * Real.pi) + (44 + 15 * Real.pi) / (6 * Real.pi) * b)) := by
    rw [cubicFixedPointOfRoot_eq_inv_sqrt, symmetricFixedPoint_denom_eq]
    simp [one_div]
  rw [← cubicFixedPointOfRoot_apply, hroot_eq] at hfp
  unfold trigKernel symmetricFixedPoint
  rw [smul_add, hammerstein3_smul_add_smul, degenerateCubicMap_trig_eq]
  change (cubicOperator c _).1 • zeta1 + (cubicOperator c _).2 • zeta2 = _
  rw [hfp]

/-- Counterexample to the literal variable ordering of $\tilde{K}(t, u; a, b)$ (`main.tex:503`):
for every $a > 0$ and $b > 0$, the explicit function `symmetricFixedPoint a b` displayed in
Theorem `addp2` `(i)` (`main.tex:509`) is not a fixed point of $H_3$ with kernel `tildeKernel a b`,
since $f(0) = f(1/2)$ while $(H_3 f)(0) > (H_3 f)(1/2)$. -/
theorem hammerstein3_tildeKernel_symmetricFixedPoint_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    hammersteinOperator (tildeKernel a b) 3 (symmetricFixedPoint a b) ≠
      symmetricFixedPoint a b := by
  intro hfix
  let f := symmetricFixedPoint a b
  let t₀ : UnitInterval := ⟨0, by norm_num⟩
  let t₁ : UnitInterval := ⟨1 / 2, by norm_num⟩
  have hfz : f t₀ = f t₁ := by
    change symmetricFixedPoint a b t₀ = symmetricFixedPoint a b t₁
    simp only [symmetricFixedPoint, ContinuousMap.coe_smul, ContinuousMap.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [zeta1_apply_of_le_half (by norm_num : (t₀ : ℝ) ≤ 1 / 2),
      zeta2_apply_of_le_half (by norm_num : (t₀ : ℝ) ≤ 1 / 2),
      zeta1_apply_of_half_le (by norm_num : 1 / 2 ≤ (t₁ : ℝ)),
      zeta2_apply_of_le_half (by norm_num : (t₁ : ℝ) ≤ 1 / 2)]
    have h0 : 2 * Real.pi * (t₀ : ℝ) = 0 := by simp [t₀]
    rw [h0, Real.sin_zero, add_zero]
  have hf_cone : f ∈ NonzeroPositiveCone := symmetricFixedPoint_mem_nonzeroPositiveCone ha.le hb
  have hc₁_pos :
      0 < ∫ u in (0 : ℝ)..1,
        zeta1 (Set.projIcc 0 1 zero_le_one u) * (f (Set.projIcc 0 1 zero_le_one u)) ^ 3 := by
    obtain ⟨u₀, hu₀⟩ := exists_pos_of_mem_nonzeroPositiveCone hf_cone
    refine intervalIntegral_unit_pos_of_continuous
      ((zeta1.continuous.comp continuous_projIcc).mul
        ((f.continuous.comp continuous_projIcc).pow 3))
      (fun u _ ↦ mul_nonneg (zeta1_pos _).le (pow_nonneg (hf_cone.1 _) 3))
      ⟨(u₀ : ℝ), u₀.2, ?_⟩
    rw [Set.projIcc_val]
    exact mul_pos (zeta1_pos u₀) (pow_pos hu₀ 3)
  have hdecomp : hammersteinOperator (tildeKernel a b) 3 f =
      (∫ u in (0 : ℝ)..1,
        zeta1 (Set.projIcc 0 1 zero_le_one u) * (f (Set.projIcc 0 1 zero_le_one u)) ^ 3) •
          kernelF1 a b +
      (∫ u in (0 : ℝ)..1,
        zeta2 (Set.projIcc 0 1 zero_le_one u) * (f (Set.projIcc 0 1 zero_le_one u)) ^ 3) •
          kernelF2 a b :=
    hammerstein3_eq_linear_comb (kernelF1 a b) (kernelF2 a b) zeta1 zeta2 f
  have h0_eq : hammersteinOperator (tildeKernel a b) 3 f t₀ = f t₀ := DFunLike.congr_fun hfix t₀
  have h1_eq : hammersteinOperator (tildeKernel a b) 3 f t₁ = f t₁ := DFunLike.congr_fun hfix t₁
  have hH_eq : hammersteinOperator (tildeKernel a b) 3 f t₀ =
      hammersteinOperator (tildeKernel a b) 3 f t₁ := by
    rw [h0_eq, h1_eq, hfz]
  rw [hdecomp] at hH_eq
  simp only [ContinuousMap.add_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul] at hH_eq
  rw [kernelF1_apply_of_le_half a b (by norm_num : (t₀ : ℝ) ≤ 1 / 2),
    kernelF2_apply_of_le_half a b (by norm_num : (t₀ : ℝ) ≤ 1 / 2),
    kernelF1_apply_of_half_le a b (by norm_num : 1 / 2 ≤ (t₁ : ℝ)),
    kernelF2_apply_of_le_half a b (by norm_num : (t₁ : ℝ) ≤ 1 / 2)] at hH_eq
  have hcos0 : Real.pi * (t₀ : ℝ) = 0 := by simp [t₀]
  rw [hcos0, Real.cos_zero, mul_one] at hH_eq
  nlinarith [mul_pos hc₁_pos ha]

private lemma pos_roots_trig_eq_singleton_of_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hle : a ≤ criticalRatio * b) :
    {ξ : ℝ | 0 < ξ ∧ (quarticPoly (trigCubicCoeffs a b)).eval ξ = 0} = {1} := by
  let c := trigCubicCoeffs a b
  have ha₂₂ : 0 < c.a₂₂ := (trigCubicCoeffs_isPositive ha hb).2.2.2.1
  let B := 3 * c.a₂₁ - c.a₁₁
  have hB_sub : B - 2 * c.a₂₂ < 0 := trig_linear_sub_two_a22_neg ha hb
  have hB_add : 0 ≤ B + 2 * c.a₂₂ := by
    have heq := trig_linear_add_two_a22_eq a b
    have hpi : 0 < Real.pi := Real.pi_pos
    have hfac : 0 < 318 / (420 * Real.pi) := by positivity
    change 0 ≤ B + 2 * c.a₂₂
    rw [heq]
    exact mul_nonneg hfac.le (sub_nonneg.mpr hle)
  ext ξ
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hξ_pos, heval⟩
    rw [quarticPoly_trig_eval] at heval
    rcases mul_eq_zero.mp heval with h12 | hquad
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact sub_eq_zero.mp h1
      · linarith
    · rcases lt_or_eq_of_le hB_add with hgt | heq0
      · have hD_neg : B ^ 2 - 4 * c.a₂₂ ^ 2 < 0 := by
          have hfac : B ^ 2 - 4 * c.a₂₂ ^ 2 = (B - 2 * c.a₂₂) * (B + 2 * c.a₂₂) := by ring
          rw [hfac]
          exact mul_neg_of_neg_of_pos hB_sub hgt
        have hsq : 4 * c.a₂₂ * (c.a₂₂ * ξ ^ 2 + B * ξ + c.a₂₂) =
            (2 * c.a₂₂ * ξ + B) ^ 2 - (B ^ 2 - 4 * c.a₂₂ ^ 2) := by ring
        have hpos : 0 < 4 * c.a₂₂ * (c.a₂₂ * ξ ^ 2 + B * ξ + c.a₂₂) := by
          rw [hsq]
          have hnonneg : 0 ≤ (2 * c.a₂₂ * ξ + B) ^ 2 := sq_nonneg _
          linarith
        change c.a₂₂ * ξ ^ 2 + B * ξ + c.a₂₂ = 0 at hquad
        rw [hquad, mul_zero] at hpos
        exact absurd hpos (lt_irrefl 0)
      · have hB_eq : B = -2 * c.a₂₂ := by linarith
        have hfac : c.a₂₂ * ξ ^ 2 + B * ξ + c.a₂₂ = c.a₂₂ * (ξ - 1) ^ 2 := by rw [hB_eq]; ring
        change c.a₂₂ * ξ ^ 2 + B * ξ + c.a₂₂ = 0 at hquad
        rw [hfac] at hquad
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hquad).resolve_left ha₂₂.ne'))
  · rintro rfl
    exact ⟨zero_lt_one, by rw [quarticPoly_trig_eval]; ring⟩

/-- Uniqueness of the positive fixed point `symmetricFixedPoint a b` for all $a \ge 0$, $b > 0$
with $a \le \mathrm{criticalRatio} \cdot b$. -/
theorem hammerstein3_trigKernel_fixedPoints_eq_singleton_of_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hle : a ≤ criticalRatio * b) :
    {f : C(UnitInterval, ℝ) |
        f ∈ NonzeroPositiveCone ∧ hammersteinOperator (trigKernel a b) 3 f = f} =
      {symmetricFixedPoint a b} := by
  ext f
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hf_cone, hf_fix⟩
    let e₁ := hammerstein3FixedPointEquivCubicFixedPoint
      zeta2_mem_nonzeroPositiveCone (kernelF2_mem_nonzeroPositiveCone ha hb)
      zeta1_pos (kernelF1_pos ha hb)
    let e₂ := cubicFixedPointEquivPosRoot (trigCubicCoeffs_isPositive ha hb)
    have hp_fix : cubicOperator (trigCubicCoeffs a b) (e₁ ⟨f, hf_cone, hf_fix⟩).1 =
        (e₁ ⟨f, hf_cone, hf_fix⟩).1 := by
      rw [← degenerateCubicMap_trig_eq]
      exact (e₁ ⟨f, hf_cone, hf_fix⟩).2.2.2.2
    let p_sub : {p : ℝ × ℝ // p ∈ NonzeroPosCone2 ∧ cubicOperator (trigCubicCoeffs a b) p = p} :=
      ⟨(e₁ ⟨f, hf_cone, hf_fix⟩).1,
        ⟨(e₁ ⟨f, hf_cone, hf_fix⟩).2.1, (e₁ ⟨f, hf_cone, hf_fix⟩).2.2.1,
          (e₁ ⟨f, hf_cone, hf_fix⟩).2.2.2.1⟩, hp_fix⟩
    have hξ_mem : (e₂ p_sub).1 ∈
        {ξ : ℝ | 0 < ξ ∧ (quarticPoly (trigCubicCoeffs a b)).eval ξ = 0} :=
      (e₂ p_sub).2
    rw [pos_roots_trig_eq_singleton_of_le ha hb hle, mem_singleton_iff] at hξ_mem
    have hp_eq : p_sub.1 = cubicFixedPointOfRoot (trigCubicCoeffs a b) 1 := by
      have hsymm : (e₂.symm (e₂ p_sub) : ℝ × ℝ) = p_sub.1 :=
        congrArg Subtype.val (e₂.left_inv p_sub)
      rw [cubicFixedPointEquivPosRoot_symm_apply] at hsymm
      rw [← hsymm, hξ_mem]
    have hf_eq : f = (e₁.symm ⟨p_sub.1, p_sub.2.1.1, p_sub.2.1.2.1, p_sub.2.1.2.2,
        by rw [degenerateCubicMap_trig_eq]; exact p_sub.2.2⟩).1 :=
      (congrArg Subtype.val (e₁.left_inv ⟨f, hf_cone, hf_fix⟩)).symm
    change f = p_sub.1.1 • zeta1 + p_sub.1.2 • zeta2 at hf_eq
    rw [hf_eq, hp_eq, cubicFixedPointOfRoot_eq_inv_sqrt, symmetricFixedPoint_denom_eq]
    unfold symmetricFixedPoint
    simp [one_div, smul_add]
  · rintro rfl
    exact ⟨symmetricFixedPoint_mem_nonzeroPositiveCone ha hb,
      hammerstein3_trigKernel_symmetricFixedPoint ha hb⟩

/-- Theorem `addp2` `(i)`: for $0 < a$, $0 < b$, and $a < \frac{35(44 + 15\pi)}{318} b$, $H_3$
has a unique nontrivial positive fixed point, equal to `symmetricFixedPoint a b`. -/
theorem hammerstein3_trigKernel_unique_of_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlt : a < criticalRatio * b) :
    {f : C(UnitInterval, ℝ) |
        f ∈ NonzeroPositiveCone ∧ hammersteinOperator (trigKernel a b) 3 f = f} =
      {symmetricFixedPoint a b} :=
  hammerstein3_trigKernel_fixedPoints_eq_singleton_of_le ha.le hb hlt.le

/-- Cardinality form of Theorem `addp2` `(i)`: $N_{\mathrm{fix}}^+(H_3) = 1$ for
$a < \mathrm{criticalRatio} \cdot b$. -/
theorem hammerstein3_trigKernel_ncard_eq_one_of_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlt : a < criticalRatio * b) :
    {f : C(UnitInterval, ℝ) |
        f ∈ NonzeroPositiveCone ∧ hammersteinOperator (trigKernel a b) 3 f = f}.ncard = 1 := by
  rw [hammerstein3_trigKernel_unique_of_lt ha hb hlt, Set.ncard_singleton]

/-- Sharp boundary behavior (repaired Theorem `addp2` `(ii)`): at the critical threshold
$a = \frac{35(44 + 15\pi)}{318} b$ ($0 < a, 0 < b$), $\xi = 1$ is a triple root of $P_4(\xi)$ and
$H_3$ still has a unique nontrivial positive fixed point `symmetricFixedPoint a b`. -/
theorem hammerstein3_trigKernel_unique_of_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heq : a = criticalRatio * b) :
    {f : C(UnitInterval, ℝ) |
        f ∈ NonzeroPositiveCone ∧ hammersteinOperator (trigKernel a b) 3 f = f} =
      {symmetricFixedPoint a b} :=
  hammerstein3_trigKernel_fixedPoints_eq_singleton_of_le ha.le hb heq.le

/-- Cardinality form at the critical threshold $a = \mathrm{criticalRatio} \cdot b$:
$N_{\mathrm{fix}}^+(H_3) = 1$. -/
theorem hammerstein3_trigKernel_ncard_eq_one_of_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heq : a = criticalRatio * b) :
    {f : C(UnitInterval, ℝ) |
        f ∈ NonzeroPositiveCone ∧ hammersteinOperator (trigKernel a b) 3 f = f}.ncard = 1 := by
  rw [hammerstein3_trigKernel_unique_of_eq ha hb heq, Set.ncard_singleton]

/-- Counterexample statement to the paper's claim in Theorem `addp2` `(ii)`: at
$a = \mathrm{criticalRatio} \cdot b$ ($0 < a, 0 < b$), $N_{\mathrm{fix}}^+(H_3) \ne 2$. -/
theorem hammerstein3_trigKernel_ncard_ne_two_of_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heq : a = criticalRatio * b) :
    {f : C(UnitInterval, ℝ) |
        f ∈ NonzeroPositiveCone ∧ hammersteinOperator (trigKernel a b) 3 f = f}.ncard ≠ 2 := by
  rw [hammerstein3_trigKernel_ncard_eq_one_of_eq ha hb heq]
  norm_num

private lemma pos_roots_trig_ncard_eq_three_of_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hgt : criticalRatio * b < a) :
    {ξ : ℝ | 0 < ξ ∧ (quarticPoly (trigCubicCoeffs a b)).eval ξ = 0}.ncard = 3 := by
  let c := trigCubicCoeffs a b
  have ha₂₂ : 0 < c.a₂₂ := (trigCubicCoeffs_isPositive ha.le hb).2.2.2.1
  let B := 3 * c.a₂₁ - c.a₁₁
  have hB_sub : B - 2 * c.a₂₂ < 0 := trig_linear_sub_two_a22_neg ha.le hb
  have hB_add : B + 2 * c.a₂₂ < 0 := by
    have heq := trig_linear_add_two_a22_eq a b
    have hpi : 0 < Real.pi := Real.pi_pos
    have hfac : 0 < 318 / (420 * Real.pi) := by positivity
    change B + 2 * c.a₂₂ < 0
    rw [heq]
    exact mul_neg_of_pos_of_neg hfac (sub_neg.mpr hgt)
  let D := B ^ 2 - 4 * c.a₂₂ ^ 2
  have hD_pos : 0 < D := by
    have hfac : D = (B - 2 * c.a₂₂) * (B + 2 * c.a₂₂) := by dsimp only [D]; ring
    rw [hfac]
    exact mul_pos_of_neg_of_neg hB_sub hB_add
  let sD := Real.sqrt D
  have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hD_pos
  have hsD_sq : sD ^ 2 = D := Real.sq_sqrt hD_pos.le
  let ξ₁ := (-B - sD) / (2 * c.a₂₂)
  let ξ₂ := (-B + sD) / (2 * c.a₂₂)
  have hnegB_gt : 2 * c.a₂₂ < -B := by linarith
  have hsD_lt_negB : sD < -B := by
    have hsq_lt : sD ^ 2 < (-B) ^ 2 := by rw [hsD_sq]; dsimp only [D]; nlinarith
    nlinarith
  have hdiff_lt_sD : -B - 2 * c.a₂₂ < sD := by
    have hsq_lt : (-B - 2 * c.a₂₂) ^ 2 < sD ^ 2 := by rw [hsD_sq]; dsimp only [D]; nlinarith
    nlinarith
  have hξ₁_pos : 0 < ξ₁ := div_pos (by linarith) (by positivity)
  have hξ₁_lt_one : ξ₁ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hone_lt_ξ₂ : 1 < ξ₂ := (one_lt_div (by positivity)).mpr (by linarith)
  have hset : {ξ : ℝ | 0 < ξ ∧ (quarticPoly c).eval ξ = 0} = {ξ₁, 1, ξ₂} := by
    ext ξ
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hξ_pos, heval⟩
      rw [quarticPoly_trig_eval] at heval
      rcases mul_eq_zero.mp heval with h12 | hquad
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
        · linarith
      · have hfac :
            4 * c.a₂₂ * (c.a₂₂ * ξ ^ 2 + B * ξ + c.a₂₂) =
              (2 * c.a₂₂ * ξ + B - sD) * (2 * c.a₂₂ * ξ + B + sD) := by
          have : (2 * c.a₂₂ * ξ + B - sD) * (2 * c.a₂₂ * ξ + B + sD) =
              (2 * c.a₂₂ * ξ + B) ^ 2 - sD ^ 2 := by ring
          rw [this, hsD_sq]
          dsimp only [D]
          ring
        change c.a₂₂ * ξ ^ 2 + B * ξ + c.a₂₂ = 0 at hquad
        have hprod0 : (2 * c.a₂₂ * ξ + B - sD) * (2 * c.a₂₂ * ξ + B + sD) = 0 := by
          rw [← hfac, hquad, mul_zero]
        rcases mul_eq_zero.mp hprod0 with hm | hp
        · right; right
          dsimp only [ξ₂]
          rw [eq_div_iff (by positivity)]
          linear_combination hm
        · left
          dsimp only [ξ₁]
          rw [eq_div_iff (by positivity)]
          linear_combination hp
    · rintro (rfl | rfl | rfl)
      · refine ⟨hξ₁_pos, ?_⟩
        rw [quarticPoly_trig_eval]
        have hq : c.a₂₂ * ξ₁ ^ 2 + B * ξ₁ + c.a₂₂ = 0 := by
          dsimp only [ξ₁]
          field_simp [ha₂₂.ne']
          nlinarith [show sD ^ 2 = B ^ 2 - 4 * c.a₂₂ ^ 2 from hsD_sq]
        change (ξ₁ - 1) * (ξ₁ + 1) * (c.a₂₂ * ξ₁ ^ 2 + B * ξ₁ + c.a₂₂) = 0
        rw [hq, mul_zero]
      · exact ⟨zero_lt_one, by rw [quarticPoly_trig_eval]; ring⟩
      · refine ⟨by linarith, ?_⟩
        rw [quarticPoly_trig_eval]
        have hq : c.a₂₂ * ξ₂ ^ 2 + B * ξ₂ + c.a₂₂ = 0 := by
          dsimp only [ξ₂]
          field_simp [ha₂₂.ne']
          nlinarith [show sD ^ 2 = B ^ 2 - 4 * c.a₂₂ ^ 2 from hsD_sq]
        change (ξ₂ - 1) * (ξ₂ + 1) * (c.a₂₂ * ξ₂ ^ 2 + B * ξ₂ + c.a₂₂) = 0
        rw [hq, mul_zero]
  rw [hset, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
  · simp only [mem_singleton_iff]; linarith
  · simp only [mem_insert_iff, mem_singleton_iff]; push Not; exact ⟨by linarith, by linarith⟩

/-- Theorem `addp2` `(iii)`: for $0 < a$, $0 < b$, and $\frac{35(44 + 15\pi)}{318} b < a$, $H_3$
has exactly three nontrivial positive fixed points: $N_{\mathrm{fix}}^+(H_3) = 3$. -/
theorem hammerstein3_trigKernel_three_of_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hgt : criticalRatio * b < a) :
    {f : C(UnitInterval, ℝ) |
        f ∈ NonzeroPositiveCone ∧ hammersteinOperator (trigKernel a b) 3 f = f}.ncard = 3 := by
  have hcard := ncard_cubicFixedPoint_eq (trigCubicCoeffs_isPositive ha.le hb)
  simp only [mem_nonzeroPosCone2, and_assoc] at hcard
  unfold trigKernel
  rw [ncard_hammerstein3FixedPoint_eq
      zeta2_mem_nonzeroPositiveCone (kernelF2_mem_nonzeroPositiveCone ha.le hb)
      zeta1_pos (kernelF1_pos ha.le hb),
    degenerateCubicMap_trig_eq, hcard,
    pos_roots_trig_ncard_eq_three_of_gt ha hb hgt]

/-! ### Synthesis: Translation-Invariant Splitting Gibbs Measures on the $4$-Regular Tree -/

/-- The continuous interaction potential $\xi(t, u) = \frac{1}{J\beta}\log K^*(t, u; a, b)$ on
$[0, 1]^2$ whose Boltzmann kernel $\exp(J \beta \xi(t, u))$ equals $K^*(t, u; a, b)$. -/
noncomputable def trigPotential (J β a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    C(UnitInterval × UnitInterval, ℝ) where
  toFun p := Real.log (trigKernel a b p) / (J * β)
  continuous_toFun := by
    refine Continuous.div_const ?_ (J * β)
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    exact (Real.continuousAt_log (trigKernel_pos ha hb p.1 p.2).ne').comp
      (trigKernel a b).continuous.continuousAt

/-- For $J \ne 0$ and $\beta \ne 0$, the interaction kernel associated with `trigPotential` is
precisely $K^*(t, u; a, b)$. -/
theorem interactionKernel_trigPotential {J β a b : ℝ} (hJ : J ≠ 0) (hβ : β ≠ 0)
    (ha : 0 ≤ a) (hb : 0 < b) :
    interactionKernel J β (trigPotential J β a b ha hb) = trigKernel a b := by
  ext ⟨t, u⟩
  have hJB : J * β ≠ 0 := mul_ne_zero hJ hβ
  simp only [interactionKernel_apply, trigPotential, ContinuousMap.coe_mk]
  rw [mul_div_cancel₀ _ hJB, Real.exp_log (trigKernel_pos ha hb t u)]

/-- Every nontrivial positive fixed point $f \in C_0^+[0, 1]$ of $H_3$ with degenerate kernel
$K^*(t, u; a, b)$ induces a unique translation-invariant splitting Gibbs measure $\mu$ on
$\Omega = [0, 1]^V$ for any locally finite $4$-regular Cayley tree $(V, G)$. -/
theorem existsUnique_translationInvariant_splittingGibbsMeasure_of_hammerstein3FixedPoint
    {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite]
    (hReg : G.IsRegularOfDegree 4) (x₀ : V) {J β a b : ℝ} (hJ : J ≠ 0) (hβ : β ≠ 0)
    (ha : 0 ≤ a) (hb : 0 < b) {f : C(UnitInterval, ℝ)} (hf : f ∈ NonzeroPositiveCone)
    (hfix : hammersteinOperator (trigKernel a b) 3 f = f) :
    let g := (renormFixedPointEquivHammersteinFixedPoint
      (fun t u ↦ trigKernel_pos ha hb t u) (by norm_num : 2 ≤ 3)).symm ⟨f, hf, hfix⟩
    ∃! μ : MeasureTheory.Measure (ConfigSpace V),
      IsSplittingGibbsMeasure hG x₀ J β (trigPotential J β a b ha hb)
        (translationInvariantField x₀ g.1
          (renormOperator_pos_of_fixedPoint
            (fun t u ↦ trigKernel_pos ha hb t u) g.2.1 g.2.2)) μ := by
  intro g
  have hK : interactionKernel J β (trigPotential J β a b ha hb) = trigKernel a b :=
    interactionKernel_trigPotential hJ hβ ha hb
  have hg_fix :
      renormOperator (interactionKernel J β (trigPotential J β a b ha hb)) 3 g.1 = g.1 := by
    rw [hK]
    exact g.2.2
  have hres := existsUnique_translationInvariant_splittingGibbsMeasure_of_fixedPoint
    hG x₀ hReg J β (trigPotential J β a b ha hb) g.2.1 hg_fix
  convert hres using 2

/-- Phase transition on the $4$-regular Cayley tree: for $0 < a$, $0 < b$, and
$\frac{35(44 + 15\pi)}{318} b < a$, there exist three pairwise distinct nontrivial positive fixed
points of $H_3$ with kernel $K^*(t, u; a, b)$, yielding three pairwise distinct
translation-invariant splitting Gibbs measures $\mu_1, \mu_2, \mu_3$ on $\Omega = [0, 1]^V$. -/
theorem exists_three_translationInvariant_splittingGibbsMeasures_of_gt
    {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite]
    (hReg : G.IsRegularOfDegree 4) (x₀ : V) {J β a b : ℝ} (hJ : J ≠ 0) (hβ : β ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hgt : criticalRatio * b < a) :
    ∃ (f₁ f₂ f₃ : C(UnitInterval, ℝ))
      (μ₁ μ₂ μ₃ : MeasureTheory.Measure (ConfigSpace V)),
      f₁ ≠ f₂ ∧ f₁ ≠ f₃ ∧ f₂ ≠ f₃ ∧
      μ₁ ≠ μ₂ ∧ μ₁ ≠ μ₃ ∧ μ₂ ≠ μ₃ ∧
      (∀ (p : C(UnitInterval, ℝ) × MeasureTheory.Measure (ConfigSpace V)),
        p ∈ ({(f₁, μ₁), (f₂, μ₂), (f₃, μ₃)} :
          Set (C(UnitInterval, ℝ) × MeasureTheory.Measure (ConfigSpace V))) →
        ∃ (hf : p.1 ∈ NonzeroPositiveCone)
          (hfix : hammersteinOperator (trigKernel a b) 3 p.1 = p.1),
          let g := (renormFixedPointEquivHammersteinFixedPoint
            (fun t u ↦ trigKernel_pos ha.le hb t u) (by norm_num : 2 ≤ 3)).symm ⟨p.1, hf, hfix⟩
          IsSplittingGibbsMeasure hG x₀ J β (trigPotential J β a b ha.le hb)
            (translationInvariantField x₀ g.1
              (renormOperator_pos_of_fixedPoint
                (fun t u ↦ trigKernel_pos ha.le hb t u) g.2.1 g.2.2)) p.2 ∧
          ∀ ν : MeasureTheory.Measure (ConfigSpace V),
            IsSplittingGibbsMeasure hG x₀ J β (trigPotential J β a b ha.le hb)
              (translationInvariantField x₀ g.1
                (renormOperator_pos_of_fixedPoint
                  (fun t u ↦ trigKernel_pos ha.le hb t u) g.2.1 g.2.2)) ν → ν = p.2) := by
  let S : Set C(UnitInterval, ℝ) := {f : C(UnitInterval, ℝ) |
    f ∈ NonzeroPositiveCone ∧ hammersteinOperator (trigKernel a b) 3 f = f}
  have hcard : S.ncard = 3 := hammerstein3_trigKernel_three_of_gt ha hb hgt
  obtain ⟨f₁, hf₁⟩ := (Set.ncard_pos (Set.finite_of_ncard_ne_zero (by omega))).mp
    (by omega : 0 < S.ncard)
  have hcard2 : (S \ {f₁}).ncard = 2 := by rw [Set.ncard_sdiff_singleton_of_mem hf₁, hcard]
  obtain ⟨f₂, hf₂_diff⟩ := (Set.ncard_pos (Set.finite_of_ncard_ne_zero (by omega))).mp
    (by omega : 0 < (S \ {f₁}).ncard)
  have hcard3 : ((S \ {f₁}) \ {f₂}).ncard = 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem hf₂_diff, hcard2]
  obtain ⟨f₃, hf₃_diff⟩ := (Set.ncard_pos (Set.finite_of_ncard_ne_zero (by omega))).mp
    (by omega : 0 < ((S \ {f₁}) \ {f₂}).ncard)
  obtain ⟨⟨hf₃, h31⟩, h32⟩ := hf₃_diff
  obtain ⟨hf₂, h21⟩ := hf₂_diff
  simp only [mem_singleton_iff] at h31 h32 h21
  let e := renormFixedPointEquivHammersteinFixedPoint
    (fun t u ↦ trigKernel_pos ha.le hb t u) (by norm_num : 2 ≤ 3)
  have hu₁ := existsUnique_translationInvariant_splittingGibbsMeasure_of_hammerstein3FixedPoint
    hG hReg x₀ hJ hβ ha.le hb hf₁.1 hf₁.2
  have hu₂ := existsUnique_translationInvariant_splittingGibbsMeasure_of_hammerstein3FixedPoint
    hG hReg x₀ hJ hβ ha.le hb hf₂.1 hf₂.2
  have hu₃ := existsUnique_translationInvariant_splittingGibbsMeasure_of_hammerstein3FixedPoint
    hG hReg x₀ hJ hβ ha.le hb hf₃.1 hf₃.2
  obtain ⟨μ₁, hμ₁, hμ₁_uniq⟩ := hu₁
  obtain ⟨μ₂, hμ₂, hμ₂_uniq⟩ := hu₂
  obtain ⟨μ₃, hμ₃, hμ₃_uniq⟩ := hu₃
  have hK : interactionKernel J β (trigPotential J β a b ha.le hb) = trigKernel a b :=
    interactionKernel_trigPotential hJ hβ ha.le hb
  have h_ne_meas : ∀ {fa fb : C(UnitInterval, ℝ)}
      (hfa : fa ∈ NonzeroPositiveCone) (hfixa : hammersteinOperator (trigKernel a b) 3 fa = fa)
      (hfb : fb ∈ NonzeroPositiveCone) (hfixb : hammersteinOperator (trigKernel a b) 3 fb = fb)
      (hfab : fa ≠ fb)
      {μa μb : MeasureTheory.Measure (ConfigSpace V)}
      (hμa : IsSplittingGibbsMeasure hG x₀ J β (trigPotential J β a b ha.le hb)
        (translationInvariantField x₀ (e.symm ⟨fa, hfa, hfixa⟩).1
          (renormOperator_pos_of_fixedPoint
            (fun t u ↦ trigKernel_pos ha.le hb t u)
            (e.symm ⟨fa, hfa, hfixa⟩).2.1 (e.symm ⟨fa, hfa, hfixa⟩).2.2)) μa)
      (hμb : IsSplittingGibbsMeasure hG x₀ J β (trigPotential J β a b ha.le hb)
        (translationInvariantField x₀ (e.symm ⟨fb, hfb, hfixb⟩).1
          (renormOperator_pos_of_fixedPoint
            (fun t u ↦ trigKernel_pos ha.le hb t u)
            (e.symm ⟨fb, hfb, hfixb⟩).2.1 (e.symm ⟨fb, hfb, hfixb⟩).2.2)) μb),
      μa ≠ μb := by
    intro fa fb hfa hfixa hfb hfixb hfab μa μb hμa hμb
    have hga : renormOperator (interactionKernel J β (trigPotential J β a b ha.le hb)) 3
        (e.symm ⟨fa, hfa, hfixa⟩).1 = (e.symm ⟨fa, hfa, hfixa⟩).1 := by
      rw [hK]; exact (e.symm ⟨fa, hfa, hfixa⟩).2.2
    have hgb : renormOperator (interactionKernel J β (trigPotential J β a b ha.le hb)) 3
        (e.symm ⟨fb, hfb, hfixb⟩).1 = (e.symm ⟨fb, hfb, hfixb⟩).1 := by
      rw [hK]; exact (e.symm ⟨fb, hfb, hfixb⟩).2.2
    have hgab : (e.symm ⟨fa, hfa, hfixa⟩).1 ≠ (e.symm ⟨fb, hfb, hfixb⟩).1 := by
      intro hgeq
      have hsub_eq : e.symm ⟨fa, hfa, hfixa⟩ = e.symm ⟨fb, hfb, hfixb⟩ := Subtype.ext hgeq
      have hinj := e.symm.injective hsub_eq
      exact hfab (congrArg Subtype.val hinj)
    refine splittingGibbsMeasure_ne_of_renormFixedPoint_ne hG x₀ hReg J β
      (trigPotential J β a b ha.le hb) (e.symm ⟨fa, hfa, hfixa⟩).2.1 hga
      (e.symm ⟨fb, hfb, hfixb⟩).2.1 hgb hgab ?_ ?_
    · convert hμa
    · convert hμb
  refine ⟨f₁, f₂, f₃, μ₁, μ₂, μ₃, Ne.symm h21, Ne.symm h31, Ne.symm h32,
    h_ne_meas hf₁.1 hf₁.2 hf₂.1 hf₂.2 (Ne.symm h21) hμ₁ hμ₂,
    h_ne_meas hf₁.1 hf₁.2 hf₃.1 hf₃.2 (Ne.symm h31) hμ₁ hμ₃,
    h_ne_meas hf₂.1 hf₂.2 hf₃.1 hf₃.2 (Ne.symm h32) hμ₂ hμ₃,
    fun p hp ↦ ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨hf₁.1, hf₁.2, hμ₁, hμ₁_uniq⟩
  · exact ⟨hf₂.1, hf₂.2, hμ₂, hμ₂_uniq⟩
  · exact ⟨hf₃.1, hf₃.2, hμ₃, hμ₃_uniq⟩

end Papers.arxiv_2306_08496
