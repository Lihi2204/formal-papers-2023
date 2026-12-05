module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Z. S. Boxonov, "On dynamical systems of quadratic stochastic operators constructed for bisexual
populations", arXiv:2303.03884, https://arxiv.org/abs/2303.03884. Original paper copyright (c)
2023 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Dynamics.IntervalMap.Sharkovskii
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Section 4.3: Critical-Line 1D Quadratic Dynamics and Diagonal Foliation

This module formalizes the critical-line (`a + c = 1`) dynamical analysis of Section 4.3
(`\ref{T}`–`\ref{wsetT}`, Figure 3, lines 836–970) of Z. S. Boxonov, *On dynamical systems of
quadratic stochastic operators constructed for bisexual populations* (`arXiv:2303.03884`), using
standard Lean axioms and building on `PaperLib.Dynamics.IntervalMap.Sharkovskii`.

## Main declarations

- **1D critical-line quadratic map (`\ref{T}`)**: `Papers.«arxiv-2303.03884».sec4T`,
  `Papers.«arxiv-2303.03884».sec4T_def`, `Papers.«arxiv-2303.03884».sec4T_zero`,
  `Papers.«arxiv-2303.03884».sec4T_one`, `Papers.«arxiv-2303.03884».one_sub_sec4T`,
  `Papers.«arxiv-2303.03884».continuous_sec4T`, `Papers.«arxiv-2303.03884».sec4TDeriv`,
  `Papers.«arxiv-2303.03884».sec4TDeriv_def`, `Papers.«arxiv-2303.03884».hasDerivAt_sec4T`,
  `Papers.«arxiv-2303.03884».sec4T_sub_eq_mul_sec4TDeriv_midpoint`.
- **Invariance of $S^* = [0, 1]$ (Lemma, lines 843–845)**:
  `Papers.«arxiv-2303.03884».sec4T_pos_of_mem_unitInterval`,
  `Papers.«arxiv-2303.03884».sec4T_lt_one_of_mem_unitInterval`,
  `Papers.«arxiv-2303.03884».sec4T_mapsTo_openUnitInterval`,
  `Papers.«arxiv-2303.03884».sec4T_mapsTo_unitInterval`.
- **Fixed points (`\ref{t1t2t3}`, Proposition `\label{T1}` / `\ref{fixT}`)**:
  `Papers.«arxiv-2303.03884».sec4Discrim`, `Papers.«arxiv-2303.03884».sec4Discrim_def`,
  `Papers.«arxiv-2303.03884».sec4Discrim_pos`, `Papers.«arxiv-2303.03884».sec4Discrim_lt_one`,
  `Papers.«arxiv-2303.03884».sec4T1`, `Papers.«arxiv-2303.03884».sec4T2`,
  `Papers.«arxiv-2303.03884».sec4T3`, `Papers.«arxiv-2303.03884».sec4TFixedPt`,
  `Papers.«arxiv-2303.03884».sec4T1_sec4T2_order_of_half_lt`,
  `Papers.«arxiv-2303.03884».sec4T1_sec4T2_order_of_lt_half`,
  `Papers.«arxiv-2303.03884».sec4TFixedPt_mem_openUnitInterval`,
  `Papers.«arxiv-2303.03884».fixedPoints_sec4T_inter_unitInterval`.
- **Attracting fixed point (Proposition `\label{T2}`)**:
  `Papers.«arxiv-2303.03884».sec4TDeriv_sec4T1`,
  `Papers.«arxiv-2303.03884».sec4TDeriv_sec4T3`,
  `Papers.«arxiv-2303.03884».abs_sec4TDeriv_fixedPt_lt_one`.
- **Uniform contraction, absence of higher periods (Proposition `\label{T3}`), and global
  convergence (Theorem `\label{wsetT}`)**:
  `Papers.«arxiv-2303.03884».neg_one_lt_sec4TDeriv_of_mem_unitInterval`,
  `Papers.«arxiv-2303.03884».abs_sec4TDeriv_midpoint_lt_one`,
  `Papers.«arxiv-2303.03884».exists_contraction_factor_sec4T`,
  `Papers.«arxiv-2303.03884».not_isPeriodicPt_sec4T`,
  `Papers.«arxiv-2303.03884».isPeriodicPt_sec4T_iff`,
  `Papers.«arxiv-2303.03884».minimalPeriod_sec4T_le_one`,
  `Papers.«arxiv-2303.03884».sharkovskiiLe_minimalPeriod_sec4T_one`,
  `Papers.«arxiv-2303.03884».tendsto_sec4T_iterate`,
  `Papers.«arxiv-2303.03884».tendsto_sec4T_iterate_diff_fixedPoints`.
- **2D critical-line diagonal foliation (Figure 3, lines 836–837 & 920–970)**:
  `Papers.«arxiv-2303.03884».sec4CritSliceMap`,
  `Papers.«arxiv-2303.03884».sec4CritSliceMap_fst_add_snd`,
  `Papers.«arxiv-2303.03884».sec4CritSliceMap_iterate_fst_add_snd`,
  `Papers.«arxiv-2303.03884».sec4CritSliceMap_mapsTo_box`,
  `Papers.«arxiv-2303.03884».sec4CritSliceMap_on_unitSum`,
  `Papers.«arxiv-2303.03884».sec4CritSliceMap_slice_eq`,
  `Papers.«arxiv-2303.03884».tendsto_sec4CritSliceMap_of_unitSum`.

## Source correspondence

- `main.tex` (`arXiv:2303.03884`, lines 836–970):
  - Equation (`\ref{T}`): `sec4T`, `sec4TDeriv`, `hasDerivAt_sec4T`.
  - Lemma (lines 843–845): `sec4T_mapsTo_unitInterval`, `sec4T_mapsTo_openUnitInterval`.
  - Equation (`\ref{t1t2t3}`) & Proposition (`\label{T1}`, `\ref{fixT}`): `sec4Discrim`, `sec4T1`,
    `sec4T2`, `sec4T3`, `sec4TFixedPt`, `fixedPoints_sec4T_inter_unitInterval`.
  - Proposition (`\label{T2}`): `sec4TDeriv_sec4T1`, `sec4TDeriv_sec4T3`,
    `abs_sec4TDeriv_fixedPt_lt_one`.
  - Proposition (`\label{T3}`): `not_isPeriodicPt_sec4T`, `minimalPeriod_sec4T_le_one`,
    `sharkovskiiLe_minimalPeriod_sec4T_one`.
  - Theorem (`\label{wsetT}`): `tendsto_sec4T_iterate`, `tendsto_sec4T_iterate_diff_fixedPoints`.
  - Invariant diagonal foliation (`x + y = s`, Figure 3, lines 836–837 & 920–970):
    `sec4CritSliceMap`, `sec4CritSliceMap_fst_add_snd`, `sec4CritSliceMap_on_unitSum`,
    `sec4CritSliceMap_slice_eq`, `tendsto_sec4CritSliceMap_of_unitSum`.

## Formalization notes

1. On a general invariant diagonal line $x + y = s$ ($s \neq 0$) when $a + c = 1$, writing
   $(x, y) = (s u, s (1 - u))$ yields $u' = (1 - s) u + s T_{a, a_0 / s, c_0 / s}(u)$
   (`sec4CritSliceMap_slice_eq`), which specializes to $T_{a, a_0, c_0}(u)$ on $s = 1$.
2. In line 878 (`\label{T2}`), evaluating $T'(x) = 2(2a - 1)x + (1 - a)(2 - c_0) - a a_0$ at
   $a = 1/2$, $x = t_3$ gives $(1 - 1/2)(2 - c_0) - (1/2) a_0 = (2 - a_0 - c_0) / 2 \in (0, 1)$
   rather than $(1 - a_0 - c_0) / 2$; the attracting bound $|T'(t_3)| < 1$ still holds.
-/

@[expose] public section

namespace Papers.arxiv_2303_03884

open Dynamics Filter Function Set
open scoped Topology

/-! ### 1. The 1D Critical-Line Quadratic Map `T` -/

/-- The 1D critical-line quadratic map `T` (`\ref{T}`) induced on the slice `x + y = 1` when
`a + c = 1`. -/
def sec4T (a a₀ c₀ x : ℝ) : ℝ :=
  (2 * a - 1) * x ^ 2 + ((1 - a) * (2 - c₀) - a * a₀) * x + a * a₀

/-- Definitional unfolding of `sec4T`. -/
theorem sec4T_def (a a₀ c₀ x : ℝ) :
    sec4T a a₀ c₀ x = (2 * a - 1) * x ^ 2 + ((1 - a) * (2 - c₀) - a * a₀) * x + a * a₀ :=
  rfl

/-- Value of `sec4T` at `0`. -/
@[simp]
theorem sec4T_zero (a a₀ c₀ : ℝ) : sec4T a a₀ c₀ 0 = a * a₀ := by
  dsimp only [sec4T]
  ring

/-- Value of `sec4T` at `1`. -/
@[simp]
theorem sec4T_one (a a₀ c₀ : ℝ) : sec4T a a₀ c₀ 1 = 1 - c₀ * (1 - a) := by
  dsimp only [sec4T]
  ring

/-- Reflection symmetry `1 - T_{a, a₀, c₀}(x) = T_{1 - a, c₀, a₀}(1 - x)`. -/
theorem one_sub_sec4T (a a₀ c₀ x : ℝ) :
    1 - sec4T a a₀ c₀ x = sec4T (1 - a) c₀ a₀ (1 - x) := by
  dsimp only [sec4T]
  ring

/-- Continuity of `sec4T a a₀ c₀`. -/
@[fun_prop]
theorem continuous_sec4T (a a₀ c₀ : ℝ) : Continuous (sec4T a a₀ c₀) := by
  unfold sec4T
  fun_prop

/-- First derivative formula `T'(x)` of `sec4T a a₀ c₀`. -/
def sec4TDeriv (a a₀ c₀ x : ℝ) : ℝ :=
  2 * (2 * a - 1) * x + ((1 - a) * (2 - c₀) - a * a₀)

/-- Definitional unfolding of `sec4TDeriv`. -/
theorem sec4TDeriv_def (a a₀ c₀ x : ℝ) :
    sec4TDeriv a a₀ c₀ x = 2 * (2 * a - 1) * x + ((1 - a) * (2 - c₀) - a * a₀) :=
  rfl

/-- `sec4T a a₀ c₀` is differentiable everywhere with derivative `sec4TDeriv a a₀ c₀`. -/
theorem hasDerivAt_sec4T (a a₀ c₀ x : ℝ) :
    HasDerivAt (sec4T a a₀ c₀) (sec4TDeriv a a₀ c₀ x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (2 * a - 1) * t ^ 2) ((2 * a - 1) * (2 * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul (2 * a - 1)
  have h2 : HasDerivAt (fun t : ℝ ↦ ((1 - a) * (2 - c₀) - a * a₀) * t)
      (((1 - a) * (2 - c₀) - a * a₀) * 1) x :=
    (hasDerivAt_id x).const_mul ((1 - a) * (2 - c₀) - a * a₀)
  have h3 : HasDerivAt (sec4T a a₀ c₀)
      ((2 * a - 1) * (2 * x ^ (2 - 1)) + ((1 - a) * (2 - c₀) - a * a₀) * 1 + 0) x :=
    (h1.fun_add h2).fun_add (hasDerivAt_const x (a * a₀))
  convert h3 using 1
  dsimp only [sec4TDeriv]
  ring

/-- Exact quadratic midpoint-secant identity for `sec4T a a₀ c₀`. -/
theorem sec4T_sub_eq_mul_sec4TDeriv_midpoint (a a₀ c₀ x y : ℝ) :
    sec4T a a₀ c₀ x - sec4T a a₀ c₀ y = (x - y) * sec4TDeriv a a₀ c₀ ((x + y) / 2) := by
  dsimp only [sec4T, sec4TDeriv]
  ring

/-! ### 2. Invariance of $S^* = [0, 1]$ and $(0, 1)$ -/

/-- Strict positivity of `sec4T a a₀ c₀ x` on `S* = [0, 1]` when `a, a₀, c₀ ∈ (0, 1)`. -/
theorem sec4T_pos_of_mem_unitInterval {a a₀ c₀ x : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < sec4T a a₀ c₀ x := by
  rcases ha with ⟨ha_pos, ha_lt⟩
  rcases ha₀ with ⟨ha₀_pos, _⟩
  rcases hc₀ with ⟨_, hc₀_lt⟩
  rcases hx with ⟨hx0, hx1⟩
  have haa₀ : 0 < a * a₀ := mul_pos ha_pos ha₀_pos
  have hc₀a : c₀ * (1 - a) < 1 := by nlinarith
  by_cases h2a : 0 ≤ 2 * a - 1
  · have hquad : 0 ≤ (2 * a - 1) * x ^ 2 := mul_nonneg h2a (sq_nonneg x)
    have hlin : 0 ≤ (1 - a) * (2 - c₀) * x :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hx0
    have hconst : 0 ≤ a * a₀ * (1 - x) := mul_nonneg haa₀.le (by linarith)
    have hsplit : sec4T a a₀ c₀ x =
        (2 * a - 1) * x ^ 2 + (1 - a) * (2 - c₀) * x + a * a₀ * (1 - x) := by
      dsimp only [sec4T]
      ring
    rw [hsplit]
    rcases eq_or_lt_of_le hx1 with rfl | hx_lt
    · have : 0 < (1 - a) * (2 - c₀) * 1 := by nlinarith
      linarith
    · have : 0 < a * a₀ * (1 - x) := mul_pos haa₀ (by linarith)
      linarith
  · push Not at h2a
    have hxsq : x ^ 2 ≤ x := by nlinarith
    have h1 : (2 * a - 1) * x ≤ (2 * a - 1) * x ^ 2 :=
      mul_le_mul_of_nonpos_left hxsq h2a.le
    have hconv : (1 - c₀ * (1 - a)) * x + a * a₀ * (1 - x) ≤ sec4T a a₀ c₀ x := by
      dsimp only [sec4T]
      linarith
    have hpos : 0 < (1 - c₀ * (1 - a)) * x + a * a₀ * (1 - x) := by
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · linarith
      · have h1' : 0 < (1 - c₀ * (1 - a)) * x := mul_pos (by linarith) hx_pos
        have h2' : 0 ≤ a * a₀ * (1 - x) := mul_nonneg haa₀.le (by linarith)
        linarith
    linarith

/-- Strict upper bound `sec4T a a₀ c₀ x < 1` on `S* = [0, 1]` when `a, a₀, c₀ ∈ (0, 1)`. -/
theorem sec4T_lt_one_of_mem_unitInterval {a a₀ c₀ x : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    sec4T a a₀ c₀ x < 1 := by
  have ha' : 1 - a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hx' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hpos := sec4T_pos_of_mem_unitInterval ha' hc₀ ha₀ hx'
  rw [← one_sub_sec4T] at hpos
  linarith

/-- **Lemma (lines 843–845, strict interior form)**: for `a, a₀, c₀ ∈ (0, 1)`, `sec4T a a₀ c₀`
maps `S* = [0, 1]` into `(0, 1)`. -/
theorem sec4T_mapsTo_openUnitInterval {a a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    MapsTo (sec4T a a₀ c₀) (Icc (0 : ℝ) 1) (Ioo (0 : ℝ) 1) :=
  fun _ hx ↦ ⟨sec4T_pos_of_mem_unitInterval ha ha₀ hc₀ hx,
    sec4T_lt_one_of_mem_unitInterval ha ha₀ hc₀ hx⟩

/-- **Lemma (lines 843–845)**: for `a, a₀, c₀ ∈ (0, 1)`, `sec4T a a₀ c₀` maps `S* = [0, 1]` into
itself. -/
theorem sec4T_mapsTo_unitInterval {a a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    MapsTo (sec4T a a₀ c₀) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
  (sec4T_mapsTo_openUnitInterval ha ha₀ hc₀).mono_right Ioo_subset_Icc_self

/-! ### 3. Discriminant and Fixed-Point Classification (Proposition `\label{T1}`) -/

/-- Discriminant `D` (`\ref{t1t2t3}`) of the fixed-point equation `T(x) = x`. -/
def sec4Discrim (a a₀ c₀ : ℝ) : ℝ :=
  (1 + a * a₀ - (1 - a) * (2 - c₀)) ^ 2 - 4 * a * a₀ * (2 * a - 1)

/-- Definitional unfolding of `sec4Discrim`. -/
theorem sec4Discrim_def (a a₀ c₀ : ℝ) :
    sec4Discrim a a₀ c₀ = (1 + a * a₀ - (1 - a) * (2 - c₀)) ^ 2 - 4 * a * a₀ * (2 * a - 1) :=
  rfl

private lemma sec4Discrim_eq_sum_squares (a a₀ c₀ : ℝ) :
    sec4Discrim a a₀ c₀ =
      ((2 * a - 1) - a * a₀) ^ 2 +
        2 * (c₀ * (1 - a)) * ((2 * a - 1) + a * a₀) + (c₀ * (1 - a)) ^ 2 := by
  dsimp only [sec4Discrim]
  ring

/-- Positivity `0 < D` of the fixed-point discriminant for all `a, a₀, c₀ ∈ (0, 1)`. -/
theorem sec4Discrim_pos {a a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    0 < sec4Discrim a a₀ c₀ := by
  by_cases h2a : 0 ≤ 2 * a - 1
  · rw [sec4Discrim_eq_sum_squares]
    have h1 : 0 ≤ ((2 * a - 1) - a * a₀) ^ 2 := sq_nonneg _
    have h2 : 0 < 2 * (c₀ * (1 - a)) * ((2 * a - 1) + a * a₀) := by
      have : 0 < c₀ * (1 - a) := mul_pos hc₀.1 (by linarith [ha.2])
      have : 0 < (2 * a - 1) + a * a₀ := by linarith [mul_pos ha.1 ha₀.1]
      positivity
    have h3 : 0 ≤ (c₀ * (1 - a)) ^ 2 := sq_nonneg _
    linarith
  · push Not at h2a
    dsimp only [sec4Discrim]
    have h1 : 0 ≤ (1 + a * a₀ - (1 - a) * (2 - c₀)) ^ 2 := sq_nonneg _
    have h2 : 0 < 4 * a * a₀ * (1 - 2 * a) := by
      have : 0 < a * a₀ := mul_pos ha.1 ha₀.1
      nlinarith
    linarith

/-- Strict upper bound `D < 1` on the fixed-point discriminant for all `a, a₀, c₀ ∈ (0, 1)`. -/
theorem sec4Discrim_lt_one {a a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    sec4Discrim a a₀ c₀ < 1 := by
  set u : ℝ := 2 * a - 1
  set v : ℝ := a * a₀
  set w : ℝ := c₀ * (1 - a)
  have hD : sec4Discrim a a₀ c₀ = (u + v + w) ^ 2 - 4 * u * v := by
    dsimp only [sec4Discrim, u, v, w]
    ring
  have hw0 : 0 < w := mul_pos hc₀.1 (by linarith [ha.2])
  have hw1 : w < 1 - a := by
    have : c₀ * (1 - a) < 1 * (1 - a) :=
      mul_lt_mul_of_pos_right hc₀.2 (by linarith [ha.2])
    simpa [w] using this
  have h_left : (u + v) ^ 2 - 4 * u * v < 1 := by
    have hdiff : -1 < u - v ∧ u - v < 1 := by
      have hv0 : 0 < v := mul_pos ha.1 ha₀.1
      have hva : v < a := by
        simpa [v] using mul_lt_mul_of_pos_left ha₀.2 ha.1
      constructor <;> dsimp only [u] <;> linarith [ha.1, ha.2]
    have hsq : (u - v) ^ 2 < 1 := by nlinarith
    linarith [show (u + v) ^ 2 - 4 * u * v = (u - v) ^ 2 by ring]
  have h_right : (u + v + (1 - a)) ^ 2 - 4 * u * v < 1 := by
    have h_id : (u + v + (1 - a)) ^ 2 - 4 * u * v =
        1 - ((1 - a₀) * (1 - a ^ 2 * (1 - a₀)) + (2 * a - 1) ^ 2 * a₀) := by
      dsimp only [u, v]
      ring
    rw [h_id]
    have ha2 : a ^ 2 < 1 := by nlinarith [ha.1, ha.2]
    have ha0_1 : 0 < 1 - a₀ := by linarith [ha₀.2]
    have hterm1 : 0 < (1 - a₀) * (1 - a ^ 2 * (1 - a₀)) := by
      have : a ^ 2 * (1 - a₀) < 1 * 1 := by nlinarith [sq_nonneg a, ha₀.1]
      exact mul_pos ha0_1 (by linarith)
    have hterm2 : 0 ≤ (2 * a - 1) ^ 2 * a₀ := mul_nonneg (sq_nonneg _) ha₀.1.le
    linarith
  have hconv : (u + v + w) ^ 2 ≤ (u + v) ^ 2 ∨ (u + v + w) ^ 2 ≤ (u + v + (1 - a)) ^ 2 := by
    by_cases hmid : u + v + w ≤ 0
    · left
      have hle : u + v ≤ u + v + w := by linarith
      nlinarith
    · right
      push Not at hmid
      have hle : u + v + w ≤ u + v + (1 - a) := by linarith
      nlinarith
  rw [hD]
  rcases hconv with hle | hle <;> linarith

/-- First quadratic fixed-point branch `t₁` (`\ref{t1t2t3}`) for `a ≠ 1 / 2`. -/
noncomputable def sec4T1 (a a₀ c₀ : ℝ) : ℝ :=
  (1 + a * a₀ - (1 - a) * (2 - c₀) - Real.sqrt (sec4Discrim a a₀ c₀)) / (2 * (2 * a - 1))

/-- Definitional unfolding of `sec4T1`. -/
theorem sec4T1_def (a a₀ c₀ : ℝ) :
    sec4T1 a a₀ c₀ =
      (1 + a * a₀ - (1 - a) * (2 - c₀) - Real.sqrt (sec4Discrim a a₀ c₀)) / (2 * (2 * a - 1)) :=
  rfl

/-- Second quadratic fixed-point branch `t₂` (`\ref{t1t2t3}`) for `a ≠ 1 / 2`. -/
noncomputable def sec4T2 (a a₀ c₀ : ℝ) : ℝ :=
  (1 + a * a₀ - (1 - a) * (2 - c₀) + Real.sqrt (sec4Discrim a a₀ c₀)) / (2 * (2 * a - 1))

/-- Definitional unfolding of `sec4T2`. -/
theorem sec4T2_def (a a₀ c₀ : ℝ) :
    sec4T2 a a₀ c₀ =
      (1 + a * a₀ - (1 - a) * (2 - c₀) + Real.sqrt (sec4Discrim a a₀ c₀)) / (2 * (2 * a - 1)) :=
  rfl

/-- Critical midpoint fixed point `t₃ = a₀ / (a₀ + c₀)` (`\ref{t1t2t3}`) for `a = 1 / 2`. -/
noncomputable def sec4T3 (a₀ c₀ : ℝ) : ℝ :=
  a₀ / (a₀ + c₀)

/-- Definitional unfolding of `sec4T3`. -/
theorem sec4T3_def (a₀ c₀ : ℝ) : sec4T3 a₀ c₀ = a₀ / (a₀ + c₀) :=
  rfl

/-- Unique interior fixed point `t*` (`\ref{fixT}`) of `sec4T a a₀ c₀` on `S* = [0, 1]`. -/
noncomputable def sec4TFixedPt (a a₀ c₀ : ℝ) : ℝ :=
  if a = 1 / 2 then sec4T3 a₀ c₀ else sec4T1 a a₀ c₀

/-- Definitional unfolding of `sec4TFixedPt`. -/
theorem sec4TFixedPt_def (a a₀ c₀ : ℝ) :
    sec4TFixedPt a a₀ c₀ = if a = 1 / 2 then sec4T3 a₀ c₀ else sec4T1 a a₀ c₀ :=
  rfl

/-- Specialization of `sec4TFixedPt` at `a = 1 / 2`. -/
theorem sec4TFixedPt_eq_sec4T3 {a a₀ c₀ : ℝ} (ha : a = 1 / 2) :
    sec4TFixedPt a a₀ c₀ = sec4T3 a₀ c₀ :=
  ite_eq_left_iff.mpr (fun h ↦ absurd ha h)

/-- Specialization of `sec4TFixedPt` for `a ≠ 1 / 2`. -/
theorem sec4TFixedPt_eq_sec4T1 {a a₀ c₀ : ℝ} (ha : a ≠ 1 / 2) :
    sec4TFixedPt a a₀ c₀ = sec4T1 a a₀ c₀ :=
  ite_eq_right_iff.mpr (fun h ↦ absurd h ha)

/-- Quadratic factorization of `T(x) - x` when `a ≠ 1 / 2` and `0 ≤ D`. -/
theorem sec4T_sub_self_eq_mul {a a₀ c₀ : ℝ} (ha : a ≠ 1 / 2)
    (hD : 0 ≤ sec4Discrim a a₀ c₀) (x : ℝ) :
    sec4T a a₀ c₀ x - x = (2 * a - 1) * (x - sec4T1 a a₀ c₀) * (x - sec4T2 a a₀ c₀) := by
  have h2a : 2 * a - 1 ≠ 0 := fun h ↦ ha (by linarith)
  have hsq : Real.sqrt (sec4Discrim a a₀ c₀) ^ 2 = sec4Discrim a a₀ c₀ := Real.sq_sqrt hD
  dsimp only [sec4T, sec4T1, sec4T2]
  field_simp [h2a]
  ring_nf
  rw [hsq, sec4Discrim_def]
  ring

/-- Linear factorization of `T(x) - x` when `a = 1 / 2` and `a₀ + c₀ ≠ 0`. -/
theorem sec4T_sub_self_half {a₀ c₀ : ℝ} (hac : a₀ + c₀ ≠ 0) (x : ℝ) :
    sec4T (1 / 2) a₀ c₀ x - x = -((a₀ + c₀) / 2) * (x - sec4T3 a₀ c₀) := by
  dsimp only [sec4T, sec4T3]
  field_simp [hac]
  ring

/-- Root ordering `0 < t₁ < 1 < t₂` (`\ref{t1t2t3}`) when `1 / 2 < a < 1`. -/
theorem sec4T1_sec4T2_order_of_half_lt {a a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hgt : 1 / 2 < a) :
    0 < sec4T1 a a₀ c₀ ∧ sec4T1 a a₀ c₀ < 1 ∧ 1 < sec4T2 a a₀ c₀ := by
  have hDpos := sec4Discrim_pos ha ha₀ hc₀
  have hsqrt : 0 < Real.sqrt (sec4Discrim a a₀ c₀) := Real.sqrt_pos.mpr hDpos
  have h2a : 0 < 2 * a - 1 := by linarith
  have hne : a ≠ 1 / 2 := ne_of_gt hgt
  have hlt12 : sec4T1 a a₀ c₀ < sec4T2 a a₀ c₀ := by
    dsimp only [sec4T1, sec4T2]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hprod : 0 < sec4T1 a a₀ c₀ * sec4T2 a a₀ c₀ := by
    have h0 := sec4T_sub_self_eq_mul hne hDpos.le 0
    rw [sec4T_zero] at h0
    have haa₀ : 0 < a * a₀ := mul_pos ha.1 ha₀.1
    nlinarith
  have hsum : 0 < sec4T1 a a₀ c₀ + sec4T2 a a₀ c₀ := by
    have hB : 0 < 1 + a * a₀ - (1 - a) * (2 - c₀) := by
      have : 1 + a * a₀ - (1 - a) * (2 - c₀) = (2 * a - 1) + a * a₀ + c₀ * (1 - a) := by ring
      rw [this]
      have : 0 < a * a₀ := mul_pos ha.1 ha₀.1
      have : 0 < c₀ * (1 - a) := mul_pos hc₀.1 (by linarith [ha.2])
      linarith
    have hsum_eq : sec4T1 a a₀ c₀ + sec4T2 a a₀ c₀ =
        (1 + a * a₀ - (1 - a) * (2 - c₀)) / (2 * a - 1) := by
      dsimp only [sec4T1, sec4T2]
      field_simp [h2a.ne']
      ring
    rw [hsum_eq]
    exact div_pos hB h2a
  have ht1_pos : 0 < sec4T1 a a₀ c₀ := by nlinarith
  have h1 : sec4T a a₀ c₀ 1 - 1 < 0 := by
    rw [sec4T_one]
    have : 0 < c₀ * (1 - a) := mul_pos hc₀.1 (by linarith [ha.2])
    linarith
  have hfac1 := sec4T_sub_self_eq_mul hne hDpos.le 1
  have h12 : (1 - sec4T1 a a₀ c₀) * (1 - sec4T2 a a₀ c₀) < 0 := by nlinarith
  have ht1_lt : sec4T1 a a₀ c₀ < 1 := by nlinarith
  have ht2_gt : 1 < sec4T2 a a₀ c₀ := by nlinarith
  exact ⟨ht1_pos, ht1_lt, ht2_gt⟩

/-- Root ordering `t₂ < 0 < t₁ < 1` (`\ref{t1t2t3}`) when `0 < a < 1 / 2`. -/
theorem sec4T1_sec4T2_order_of_lt_half {a a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hlt : a < 1 / 2) :
    sec4T2 a a₀ c₀ < 0 ∧ 0 < sec4T1 a a₀ c₀ ∧ sec4T1 a a₀ c₀ < 1 := by
  have hDpos := sec4Discrim_pos ha ha₀ hc₀
  have hsqrt : 0 < Real.sqrt (sec4Discrim a a₀ c₀) := Real.sqrt_pos.mpr hDpos
  have h2a : 2 * a - 1 < 0 := by linarith
  have hne : a ≠ 1 / 2 := ne_of_lt hlt
  have hlt21 : sec4T2 a a₀ c₀ < sec4T1 a a₀ c₀ := by
    have hdiff : sec4T1 a a₀ c₀ - sec4T2 a a₀ c₀ =
        Real.sqrt (sec4Discrim a a₀ c₀) / (1 - 2 * a) := by
      dsimp only [sec4T1, sec4T2]
      rw [← sub_div, div_eq_div_iff (by linarith) (by linarith)]
      ring
    have hpos : 0 < Real.sqrt (sec4Discrim a a₀ c₀) / (1 - 2 * a) :=
      div_pos hsqrt (by linarith)
    linarith
  have hprod : sec4T1 a a₀ c₀ * sec4T2 a a₀ c₀ < 0 := by
    have h0 := sec4T_sub_self_eq_mul hne hDpos.le 0
    rw [sec4T_zero] at h0
    have haa₀ : 0 < a * a₀ := mul_pos ha.1 ha₀.1
    nlinarith
  have ht2_neg : sec4T2 a a₀ c₀ < 0 := by nlinarith
  have ht1_pos : 0 < sec4T1 a a₀ c₀ := by nlinarith
  have h1 : sec4T a a₀ c₀ 1 - 1 < 0 := by
    rw [sec4T_one]
    have : 0 < c₀ * (1 - a) := mul_pos hc₀.1 (by linarith [ha.2])
    linarith
  have hfac1 := sec4T_sub_self_eq_mul hne hDpos.le 1
  have h12 : 0 < (1 - sec4T1 a a₀ c₀) * (1 - sec4T2 a a₀ c₀) := by nlinarith
  have ht1_lt : sec4T1 a a₀ c₀ < 1 := by nlinarith
  exact ⟨ht2_neg, ht1_pos, ht1_lt⟩

/-- Inclusion `sec4T3 a₀ c₀ ∈ (0, 1)` for `a₀, c₀ ∈ (0, 1)`. -/
theorem sec4T3_mem_openUnitInterval {a₀ c₀ : ℝ}
    (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    sec4T3 a₀ c₀ ∈ Ioo (0 : ℝ) 1 := by
  dsimp only [sec4T3]
  have hsum : 0 < a₀ + c₀ := by linarith [ha₀.1, hc₀.1]
  exact ⟨div_pos ha₀.1 hsum, (div_lt_one hsum).mpr (by linarith [hc₀.1])⟩

/-- Inclusion `sec4TFixedPt a a₀ c₀ ∈ (0, 1)` for all `a, a₀, c₀ ∈ (0, 1)`. -/
theorem sec4TFixedPt_mem_openUnitInterval {a a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    sec4TFixedPt a a₀ c₀ ∈ Ioo (0 : ℝ) 1 := by
  rcases lt_trichotomy a (1 / 2) with hlt | heq | hgt
  · rw [sec4TFixedPt_eq_sec4T1 (ne_of_lt hlt)]
    rcases sec4T1_sec4T2_order_of_lt_half ha ha₀ hc₀ hlt with ⟨_, h1, h2⟩
    exact ⟨h1, h2⟩
  · rw [sec4TFixedPt_eq_sec4T3 heq]
    exact sec4T3_mem_openUnitInterval ha₀ hc₀
  · rw [sec4TFixedPt_eq_sec4T1 (ne_of_gt hgt)]
    rcases sec4T1_sec4T2_order_of_half_lt ha ha₀ hc₀ hgt with ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩

/-- Inclusion `sec4TFixedPt a a₀ c₀ ∈ [0, 1]` for all `a, a₀, c₀ ∈ (0, 1)`. -/
theorem sec4TFixedPt_mem_unitInterval {a a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    sec4TFixedPt a a₀ c₀ ∈ Icc (0 : ℝ) 1 :=
  Ioo_subset_Icc_self (sec4TFixedPt_mem_openUnitInterval ha ha₀ hc₀)

/-- `sec4TFixedPt a a₀ c₀` is a fixed point of `sec4T a a₀ c₀`. -/
theorem isFixedPt_sec4TFixedPt {a a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    IsFixedPt (sec4T a a₀ c₀) (sec4TFixedPt a a₀ c₀) := by
  rw [IsFixedPt, ← sub_eq_zero]
  by_cases heq : a = 1 / 2
  · subst heq
    rw [sec4TFixedPt_eq_sec4T3 rfl, sec4T_sub_self_half (by linarith [ha₀.1, hc₀.1])]
    ring
  · rw [sec4TFixedPt_eq_sec4T1 heq, sec4T_sub_self_eq_mul heq (sec4Discrim_pos ha ha₀ hc₀).le]
    ring

/-- **Proposition `\label{T1}` (`\ref{fixT}`)**: on `S* = [0, 1]`, the fixed-point set of
`sec4T a a₀ c₀` is the singleton `{sec4TFixedPt a a₀ c₀}`. -/
theorem fixedPoints_sec4T_inter_unitInterval {a a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    fixedPoints (sec4T a a₀ c₀) ∩ Icc (0 : ℝ) 1 = {sec4TFixedPt a a₀ c₀} := by
  ext x
  simp only [mem_inter_iff, mem_fixedPoints, mem_singleton_iff]
  refine ⟨fun ⟨hfix, hx⟩ ↦ ?_, ?_⟩
  · have hsub : sec4T a a₀ c₀ x - x = 0 := sub_eq_zero.mpr hfix
    rcases lt_trichotomy a (1 / 2) with hlt | heq | hgt
    · have hne := ne_of_lt hlt
      rw [sec4TFixedPt_eq_sec4T1 hne]
      rw [sec4T_sub_self_eq_mul hne (sec4Discrim_pos ha ha₀ hc₀).le] at hsub
      rcases sec4T1_sec4T2_order_of_lt_half ha ha₀ hc₀ hlt with ⟨ht2, _, _⟩
      have h2a : 2 * a - 1 ≠ 0 := by linarith
      have hxt2 : x - sec4T2 a a₀ c₀ ≠ 0 := by linarith [hx.1]
      rcases mul_eq_zero.mp hsub with h1 | h2
      · rcases mul_eq_zero.mp h1 with h2a0 | hxt1
        · exact absurd h2a0 h2a
        · exact sub_eq_zero.mp hxt1
      · exact absurd h2 hxt2
    · subst heq
      rw [sec4TFixedPt_eq_sec4T3 rfl]
      rw [sec4T_sub_self_half (by linarith [ha₀.1, hc₀.1])] at hsub
      have hac : -((a₀ + c₀) / 2) ≠ 0 := by linarith [ha₀.1, hc₀.1]
      rcases mul_eq_zero.mp hsub with h1 | h2
      · exact absurd h1 hac
      · exact sub_eq_zero.mp h2
    · have hne := ne_of_gt hgt
      rw [sec4TFixedPt_eq_sec4T1 hne]
      rw [sec4T_sub_self_eq_mul hne (sec4Discrim_pos ha ha₀ hc₀).le] at hsub
      rcases sec4T1_sec4T2_order_of_half_lt ha ha₀ hc₀ hgt with ⟨_, _, ht2⟩
      have h2a : 2 * a - 1 ≠ 0 := by linarith
      have hxt2 : x - sec4T2 a a₀ c₀ ≠ 0 := by linarith [hx.2]
      rcases mul_eq_zero.mp hsub with h1 | h2
      · rcases mul_eq_zero.mp h1 with h2a0 | hxt1
        · exact absurd h2a0 h2a
        · exact sub_eq_zero.mp hxt1
      · exact absurd h2 hxt2
  · rintro rfl
    exact ⟨isFixedPt_sec4TFixedPt ha ha₀ hc₀, sec4TFixedPt_mem_unitInterval ha ha₀ hc₀⟩

/-! ### 4. Derivative at the Fixed Point and Attractiveness (Proposition `\label{T2}`) -/

/-- Closed-form derivative `T'(t₁) = 1 - √D` for `a ≠ 1 / 2`. -/
theorem sec4TDeriv_sec4T1 {a a₀ c₀ : ℝ} (ha : a ≠ 1 / 2) :
    sec4TDeriv a a₀ c₀ (sec4T1 a a₀ c₀) = 1 - Real.sqrt (sec4Discrim a a₀ c₀) := by
  have h2a : 2 * a - 1 ≠ 0 := fun h ↦ ha (by linarith)
  dsimp only [sec4TDeriv, sec4T1]
  field_simp [h2a]
  ring

/-- Closed-form derivative `T'(t₃) = (2 - a₀ - c₀) / 2` for `a = 1 / 2`. -/
theorem sec4TDeriv_sec4T3 (a₀ c₀ : ℝ) :
    sec4TDeriv (1 / 2) a₀ c₀ (sec4T3 a₀ c₀) = (2 - a₀ - c₀) / 2 := by
  dsimp only [sec4TDeriv]
  ring

/-- **Proposition `\label{T2}`**: for all `a, a₀, c₀ ∈ (0, 1)`, the unique interior fixed point
`t* = sec4TFixedPt a a₀ c₀` is attracting (`|T'(t*)| < 1`). -/
theorem abs_sec4TDeriv_fixedPt_lt_one {a a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    |sec4TDeriv a a₀ c₀ (sec4TFixedPt a a₀ c₀)| < 1 := by
  by_cases heq : a = 1 / 2
  · subst heq
    rw [sec4TFixedPt_eq_sec4T3 rfl, sec4TDeriv_sec4T3, abs_lt]
    constructor <;> linarith [ha₀.1, ha₀.2, hc₀.1, hc₀.2]
  · rw [sec4TFixedPt_eq_sec4T1 heq, sec4TDeriv_sec4T1 heq, abs_lt]
    have hsqrt_pos : 0 < Real.sqrt (sec4Discrim a a₀ c₀) :=
      Real.sqrt_pos.mpr (sec4Discrim_pos ha ha₀ hc₀)
    have hsqrt_lt : Real.sqrt (sec4Discrim a a₀ c₀) < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (sec4Discrim_pos ha ha₀ hc₀).le (sec4Discrim_lt_one ha ha₀ hc₀)
    constructor <;> linarith

/-! ### 5. Uniform Contraction, Absence of Higher Periods (`\label{T3}`), and Limit Set -/

/-- Strict lower bound `-1 < T'(u)` across `u ∈ S* = [0, 1]`. -/
theorem neg_one_lt_sec4TDeriv_of_mem_unitInterval {a a₀ c₀ u : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    -1 < sec4TDeriv a a₀ c₀ u := by
  have h0 : -1 < sec4TDeriv a a₀ c₀ 0 := by
    dsimp only [sec4TDeriv]
    have : 1 - a < (1 - a) * (2 - c₀) := by nlinarith [ha.2, hc₀.2]
    have : a * a₀ < a := by nlinarith [ha.1, ha₀.2]
    linarith [ha.2]
  have h1 : -1 < sec4TDeriv a a₀ c₀ 1 := by
    dsimp only [sec4TDeriv]
    have : c₀ * (1 - a) < 1 - a := by nlinarith [ha.2, hc₀.2]
    have : a * a₀ < a := by nlinarith [ha.1, ha₀.2]
    linarith [ha.1]
  have haff : sec4TDeriv a a₀ c₀ u =
      (1 - u) * sec4TDeriv a a₀ c₀ 0 + u * sec4TDeriv a a₀ c₀ 1 := by
    dsimp only [sec4TDeriv]
    ring
  rw [haff]
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · linarith
  · have : -u < u * sec4TDeriv a a₀ c₀ 1 := by nlinarith
    have : -(1 - u) ≤ (1 - u) * sec4TDeriv a a₀ c₀ 0 := by nlinarith [hu.2]
    linarith

private lemma sec4T_gt_self_of_lt_fixedPt {a a₀ c₀ x : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hx0 : 0 ≤ x) (hxlt : x < sec4TFixedPt a a₀ c₀) :
    x < sec4T a a₀ c₀ x := by
  rw [← sub_pos]
  rcases lt_trichotomy a (1 / 2) with hlt | heq | hgt
  · have hne := ne_of_lt hlt
    rw [sec4TFixedPt_eq_sec4T1 hne] at hxlt
    rw [sec4T_sub_self_eq_mul hne (sec4Discrim_pos ha ha₀ hc₀).le]
    rcases sec4T1_sec4T2_order_of_lt_half ha ha₀ hc₀ hlt with ⟨ht2, _, _⟩
    have h2a : 2 * a - 1 < 0 := by linarith
    have hxt1 : x - sec4T1 a a₀ c₀ < 0 := sub_neg.mpr hxlt
    have hxt2 : 0 < x - sec4T2 a a₀ c₀ := by linarith
    exact mul_pos (mul_pos_of_neg_of_neg h2a hxt1) hxt2
  · subst heq
    rw [sec4TFixedPt_eq_sec4T3 rfl] at hxlt
    rw [sec4T_sub_self_half (by linarith [ha₀.1, hc₀.1])]
    have hac : 0 < (a₀ + c₀) / 2 := by linarith [ha₀.1, hc₀.1]
    have hxt3 : x - sec4T3 a₀ c₀ < 0 := sub_neg.mpr hxlt
    nlinarith
  · have hne := ne_of_gt hgt
    rw [sec4TFixedPt_eq_sec4T1 hne] at hxlt
    rw [sec4T_sub_self_eq_mul hne (sec4Discrim_pos ha ha₀ hc₀).le]
    rcases sec4T1_sec4T2_order_of_half_lt ha ha₀ hc₀ hgt with ⟨_, ht1, ht2⟩
    have h2a : 0 < 2 * a - 1 := by linarith
    have hxt1 : x - sec4T1 a a₀ c₀ < 0 := sub_neg.mpr hxlt
    have hxt2 : x - sec4T2 a a₀ c₀ < 0 := by linarith
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h2a hxt1) hxt2

private lemma sec4T_lt_self_of_fixedPt_lt {a a₀ c₀ x : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hxgt : sec4TFixedPt a a₀ c₀ < x) (hx1 : x ≤ 1) :
    sec4T a a₀ c₀ x < x := by
  rw [← sub_neg]
  rcases lt_trichotomy a (1 / 2) with hlt | heq | hgt
  · have hne := ne_of_lt hlt
    rw [sec4TFixedPt_eq_sec4T1 hne] at hxgt
    rw [sec4T_sub_self_eq_mul hne (sec4Discrim_pos ha ha₀ hc₀).le]
    rcases sec4T1_sec4T2_order_of_lt_half ha ha₀ hc₀ hlt with ⟨ht2, _, _⟩
    have h2a : 2 * a - 1 < 0 := by linarith
    have hxt1 : 0 < x - sec4T1 a a₀ c₀ := sub_pos.mpr hxgt
    have hxt2 : 0 < x - sec4T2 a a₀ c₀ := by linarith
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h2a hxt1) hxt2
  · subst heq
    rw [sec4TFixedPt_eq_sec4T3 rfl] at hxgt
    rw [sec4T_sub_self_half (by linarith [ha₀.1, hc₀.1])]
    have hac : 0 < (a₀ + c₀) / 2 := by linarith [ha₀.1, hc₀.1]
    have hxt3 : 0 < x - sec4T3 a₀ c₀ := sub_pos.mpr hxgt
    nlinarith
  · have hne := ne_of_gt hgt
    rw [sec4TFixedPt_eq_sec4T1 hne] at hxgt
    rw [sec4T_sub_self_eq_mul hne (sec4Discrim_pos ha ha₀ hc₀).le]
    rcases sec4T1_sec4T2_order_of_half_lt ha ha₀ hc₀ hgt with ⟨_, _, ht2⟩
    have h2a : 0 < 2 * a - 1 := by linarith
    have hxt1 : 0 < x - sec4T1 a a₀ c₀ := sub_pos.mpr hxgt
    have hxt2 : x - sec4T2 a a₀ c₀ < 0 := by linarith
    exact mul_neg_of_pos_of_neg (mul_pos h2a hxt1) hxt2

/-- Strict secant-slope bound `|T'((x + t*) / 2)| < 1` for every `x ∈ S* = [0, 1]`. -/
theorem abs_sec4TDeriv_midpoint_lt_one {a a₀ c₀ x : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |sec4TDeriv a a₀ c₀ ((x + sec4TFixedPt a a₀ c₀) / 2)| < 1 := by
  set t := sec4TFixedPt a a₀ c₀
  have ht : t ∈ Icc (0 : ℝ) 1 := sec4TFixedPt_mem_unitInterval ha ha₀ hc₀
  have hmid : (x + t) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
  rw [abs_lt]
  refine ⟨neg_one_lt_sec4TDeriv_of_mem_unitInterval ha ha₀ hc₀ hmid, ?_⟩
  have hsec : sec4T a a₀ c₀ x - t =
      (x - t) * sec4TDeriv a a₀ c₀ ((x + t) / 2) := by
    have hfix : sec4T a a₀ c₀ t = t := isFixedPt_sec4TFixedPt ha ha₀ hc₀
    simpa [hfix] using sec4T_sub_eq_mul_sec4TDeriv_midpoint a a₀ c₀ x t
  rcases lt_trichotomy x t with hlt | rfl | hgt
  · have hTx := sec4T_gt_self_of_lt_fixedPt ha ha₀ hc₀ hx.1 hlt
    have hneg : x - t < 0 := sub_neg.mpr hlt
    nlinarith
  · have hhalf : (t + t) / 2 = t := by ring
    rw [hhalf]
    exact (abs_lt.mp (abs_sec4TDeriv_fixedPt_lt_one ha ha₀ hc₀)).2
  · have hTx := sec4T_lt_self_of_fixedPt_lt ha ha₀ hc₀ hgt hx.2
    have hpos : 0 < x - t := sub_pos.mpr hgt
    nlinarith

/-- Uniform contraction factor `ρ ∈ [0, 1)` on `S* = [0, 1]` toward `t* = sec4TFixedPt a a₀ c₀`. -/
theorem exists_contraction_factor_sec4T {a a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        |sec4T a a₀ c₀ x - sec4TFixedPt a a₀ c₀| ≤ ρ * |x - sec4TFixedPt a a₀ c₀| := by
  set t := sec4TFixedPt a a₀ c₀
  let φ : ℝ → ℝ := fun x ↦ |sec4TDeriv a a₀ c₀ ((x + t) / 2)|
  have hcont : Continuous φ := by
    dsimp only [φ, sec4TDeriv]
    fun_prop
  obtain ⟨xmax, hxmax, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  refine ⟨φ xmax, abs_nonneg _, abs_sec4TDeriv_midpoint_lt_one ha ha₀ hc₀ hxmax, fun x hx ↦ ?_⟩
  have hfix : sec4T a a₀ c₀ t = t := isFixedPt_sec4TFixedPt ha ha₀ hc₀
  have hsec : sec4T a a₀ c₀ x - t = (x - t) * sec4TDeriv a a₀ c₀ ((x + t) / 2) := by
    simpa [hfix] using sec4T_sub_eq_mul_sec4TDeriv_midpoint a a₀ c₀ x t
  rw [hsec, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hmax hx) (abs_nonneg _)

private lemma abs_sec4T_iterate_sub_fixedPt_le {a a₀ c₀ ρ x₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hρ0 : 0 ≤ ρ)
    (hcontr : ∀ x ∈ Icc (0 : ℝ) 1,
      |sec4T a a₀ c₀ x - sec4TFixedPt a a₀ c₀| ≤ ρ * |x - sec4TFixedPt a a₀ c₀|)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    |(sec4T a a₀ c₀)^[n] x₀ - sec4TFixedPt a a₀ c₀| ≤
      ρ ^ n * |x₀ - sec4TFixedPt a a₀ c₀| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hiter_mem : (sec4T a a₀ c₀)^[n] x₀ ∈ Icc (0 : ℝ) 1 :=
      (sec4T_mapsTo_unitInterval ha ha₀ hc₀).iterate n hx₀
    rw [iterate_succ_apply']
    calc
      |sec4T a a₀ c₀ ((sec4T a a₀ c₀)^[n] x₀) - sec4TFixedPt a a₀ c₀|
        ≤ ρ * |(sec4T a a₀ c₀)^[n] x₀ - sec4TFixedPt a a₀ c₀| := hcontr _ hiter_mem
      _ ≤ ρ * (ρ ^ n * |x₀ - sec4TFixedPt a a₀ c₀|) := mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ ^ (n + 1) * |x₀ - sec4TFixedPt a a₀ c₀| := by ring

/-- **Proposition `\label{T3}`**: for `a, a₀, c₀ ∈ (0, 1)` and `p ≥ 2`, `sec4T a a₀ c₀` has no
non-fixed periodic points of period `p` in `S* = [0, 1]`. -/
theorem not_isPeriodicPt_sec4T {a a₀ c₀ x : ℝ} {p : ℕ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hp : 2 ≤ p) (hx : x ∈ Icc (0 : ℝ) 1 \ fixedPoints (sec4T a a₀ c₀)) :
    ¬ IsPeriodicPt (sec4T a a₀ c₀) p x := by
  intro hper
  obtain ⟨ρ, hρ0, hρ1, hcontr⟩ := exists_contraction_factor_sec4T ha ha₀ hc₀
  have hle := abs_sec4T_iterate_sub_fixedPt_le ha ha₀ hc₀ hρ0 hcontr hx.1 p
  rw [hper.eq] at hle
  have hpow : ρ ^ p < 1 := pow_lt_one₀ hρ0 hρ1 (by omega)
  have hzero : |x - sec4TFixedPt a a₀ c₀| = 0 := by
    nlinarith [abs_nonneg (x - sec4TFixedPt a a₀ c₀)]
  have heq : x = sec4TFixedPt a a₀ c₀ := sub_eq_zero.mp (abs_eq_zero.mp hzero)
  exact hx.2 (heq ▸ isFixedPt_sec4TFixedPt ha ha₀ hc₀)

/-- Every periodic point of `sec4T a a₀ c₀` in `S* = [0, 1]` of positive period `p ≥ 1` is the
unique fixed point `sec4TFixedPt a a₀ c₀`. -/
theorem isPeriodicPt_sec4T_iff {a a₀ c₀ x : ℝ} {p : ℕ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hp : 1 ≤ p) (hx : x ∈ Icc (0 : ℝ) 1) :
    IsPeriodicPt (sec4T a a₀ c₀) p x ↔ x = sec4TFixedPt a a₀ c₀ := by
  refine ⟨fun hper ↦ ?_, ?_⟩
  · by_cases hfix : IsFixedPt (sec4T a a₀ c₀) x
    · have hmem : x ∈ fixedPoints (sec4T a a₀ c₀) ∩ Icc (0 : ℝ) 1 := ⟨hfix, hx⟩
      rw [fixedPoints_sec4T_inter_unitInterval ha ha₀ hc₀, mem_singleton_iff] at hmem
      exact hmem
    · rcases eq_or_lt_of_le hp with rfl | hp2
      · exact absurd (by simpa [IsPeriodicPt] using hper) hfix
      · exact absurd hper (not_isPeriodicPt_sec4T ha ha₀ hc₀ hp2 ⟨hx, hfix⟩)
  · rintro rfl
    exact (isFixedPt_sec4TFixedPt ha ha₀ hc₀).isPeriodicPt p

/-- Every point `x ∈ S* = [0, 1]` has `minimalPeriod (sec4T a a₀ c₀) x ≤ 1`. -/
theorem minimalPeriod_sec4T_le_one {a a₀ c₀ x : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    minimalPeriod (sec4T a a₀ c₀) x ≤ 1 := by
  by_cases hfix : IsFixedPt (sec4T a a₀ c₀) x
  · rw [minimalPeriod_eq_one_iff_isFixedPt.mpr hfix]
  · have hnot : ¬ ∃ p : ℕ, 0 < p ∧ IsPeriodicPt (sec4T a a₀ c₀) p x := by
      rintro ⟨p, hp0, hper⟩
      have heq := (isPeriodicPt_sec4T_iff ha ha₀ hc₀ hp0 hx).mp hper
      exact hfix (heq ▸ isFixedPt_sec4TFixedPt ha ha₀ hc₀)
    have hzero : minimalPeriod (sec4T a a₀ c₀) x = 0 := by
      by_contra hne
      have hpos : 0 < minimalPeriod (sec4T a a₀ c₀) x := Nat.pos_of_ne_zero hne
      exact hnot ⟨_, hpos, isPeriodicPt_minimalPeriod _ _⟩
    omega

/-- Any periodic point sits at the maximum `1` of Sharkovskii's ordering
`Dynamics.SharkovskiiLe`. -/
theorem sharkovskiiLe_minimalPeriod_sec4T_one {a a₀ c₀ x : ℝ}
    (hpos : 1 ≤ minimalPeriod (sec4T a a₀ c₀) x) :
    SharkovskiiLe (minimalPeriod (sec4T a a₀ c₀) x) 1 :=
  sharkovskiiLe_one hpos

/-- **Theorem `\label{wsetT}` (all initial points in `S* = [0, 1]`)**: for `a, a₀, c₀ ∈ (0, 1)`,
every trajectory `T^[n](x₀)` starting in `S* = [0, 1]` converges to `sec4TFixedPt a a₀ c₀`. -/
theorem tendsto_sec4T_iterate {a a₀ c₀ x₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n ↦ (sec4T a a₀ c₀)^[n] x₀) atTop (𝓝 (sec4TFixedPt a a₀ c₀)) := by
  obtain ⟨ρ, hρ0, hρ1, hcontr⟩ := exists_contraction_factor_sec4T ha ha₀ hc₀
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ abs_sec4T_iterate_sub_fixedPt_le ha ha₀ hc₀ hρ0 hcontr hx₀ n) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const
    |x₀ - sec4TFixedPt a a₀ c₀|

/-- **Theorem `\label{wsetT}`**: for `a, a₀, c₀ ∈ (0, 1)` and any
`x₀ ∈ S* \ Fix(T)`, `lim_{n → ∞} T^n(x₀) = sec4TFixedPt a a₀ c₀`. -/
theorem tendsto_sec4T_iterate_diff_fixedPoints {a a₀ c₀ x₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1 \ fixedPoints (sec4T a a₀ c₀)) :
    Tendsto (fun n ↦ (sec4T a a₀ c₀)^[n] x₀) atTop (𝓝 (sec4TFixedPt a a₀ c₀)) :=
  tendsto_sec4T_iterate ha ha₀ hc₀ hx₀.1

/-! ### 6. Invariant Diagonal Foliation of `W₁` on `S₁` (Figure 3) -/

/-- Critical-line restriction (`c = 1 - a`) of the planar operator `W₁` (`\ref{wxykso}`). -/
def sec4CritSliceMap (a a₀ c₀ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 - (1 - a) * z.1 * (c₀ - z.2) + a * (a₀ - z.1) * z.2,
    z.2 - a * (a₀ - z.1) * z.2 + (1 - a) * z.1 * (c₀ - z.2))

/-- Definitional unfolding of `sec4CritSliceMap`. -/
theorem sec4CritSliceMap_def (a a₀ c₀ : ℝ) (z : ℝ × ℝ) :
    sec4CritSliceMap a a₀ c₀ z =
      (z.1 - (1 - a) * z.1 * (c₀ - z.2) + a * (a₀ - z.1) * z.2,
        z.2 - a * (a₀ - z.1) * z.2 + (1 - a) * z.1 * (c₀ - z.2)) :=
  rfl

/-- Diagonal sum invariance `x' + y' = x + y` along the critical line `a + c = 1`. -/
@[simp]
theorem sec4CritSliceMap_fst_add_snd (a a₀ c₀ : ℝ) (z : ℝ × ℝ) :
    (sec4CritSliceMap a a₀ c₀ z).1 + (sec4CritSliceMap a a₀ c₀ z).2 = z.1 + z.2 := by
  dsimp only [sec4CritSliceMap]
  ring

/-- Iteration invariance of the diagonal slice `x^(n) + y^(n) = x^(0) + y^(0)`. -/
theorem sec4CritSliceMap_iterate_fst_add_snd (a a₀ c₀ : ℝ) (z : ℝ × ℝ) (n : ℕ) :
    ((sec4CritSliceMap a a₀ c₀)^[n] z).1 + ((sec4CritSliceMap a a₀ c₀)^[n] z).2 = z.1 + z.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', sec4CritSliceMap_fst_add_snd, ih]

/-- Forward invariance of the closed rectangle `[0, a₀] × [0, c₀]` under `sec4CritSliceMap`. -/
theorem sec4CritSliceMap_mapsTo_box {a a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    MapsTo (sec4CritSliceMap a a₀ c₀) (Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀)
      (Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) := by
  rintro ⟨x, y⟩ ⟨⟨hx0, hxa₀⟩, ⟨hy0, hyc₀⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 : 0 ≤ x * (1 - (1 - a) * (c₀ - y)) := by
      have : (1 - a) * (c₀ - y) ≤ 1 := by nlinarith [ha.1, ha.2, hc₀.2]
      exact mul_nonneg hx0 (by linarith)
    have h2 : 0 ≤ a * (a₀ - x) * y :=
      mul_nonneg (mul_nonneg ha.1.le (by linarith)) hy0
    dsimp only [sec4CritSliceMap]
    linarith
  · have h1 : 0 ≤ (a₀ - x) * (1 - a * y) := by
      have : a * y ≤ 1 := by nlinarith [ha.1, ha.2, hc₀.2]
      exact mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (1 - a) * x * (c₀ - y) :=
      mul_nonneg (mul_nonneg (by linarith [ha.2]) hx0) (by linarith)
    dsimp only [sec4CritSliceMap]
    linarith
  · have h1 : 0 ≤ y * (1 - a * (a₀ - x)) := by
      have : a * (a₀ - x) ≤ 1 := by nlinarith [ha.1, ha.2, ha₀.2]
      exact mul_nonneg hy0 (by linarith)
    have h2 : 0 ≤ (1 - a) * x * (c₀ - y) :=
      mul_nonneg (mul_nonneg (by linarith [ha.2]) hx0) (by linarith)
    dsimp only [sec4CritSliceMap]
    linarith
  · have h1 : 0 ≤ (c₀ - y) * (1 - (1 - a) * x) := by
      have : (1 - a) * x ≤ 1 := by nlinarith [ha.1, ha.2, ha₀.2]
      exact mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ a * (a₀ - x) * y :=
      mul_nonneg (mul_nonneg ha.1.le (by linarith)) hy0
    dsimp only [sec4CritSliceMap]
    linarith

/-- On the unit-sum diagonal `z.1 + z.2 = 1`, the first coordinate of `sec4CritSliceMap` reduces
to `sec4T a a₀ c₀ z.1`. -/
theorem sec4CritSliceMap_on_unitSum {a a₀ c₀ : ℝ} {z : ℝ × ℝ} (hsum : z.1 + z.2 = 1) :
    (sec4CritSliceMap a a₀ c₀ z).1 = sec4T a a₀ c₀ z.1 := by
  have hz2 : z.2 = 1 - z.1 := by linarith
  dsimp only [sec4CritSliceMap, sec4T]
  rw [hz2]
  ring

/-- Along the unit-sum diagonal `z.1 + z.2 = 1`, the `n`-th iterate of `sec4CritSliceMap` is
`(T^[n](z.1), 1 - T^[n](z.1))`. -/
theorem sec4CritSliceMap_iterate_on_unitSum {a a₀ c₀ : ℝ} {z : ℝ × ℝ}
    (hsum : z.1 + z.2 = 1) (n : ℕ) :
    (sec4CritSliceMap a a₀ c₀)^[n] z =
      ((sec4T a a₀ c₀)^[n] z.1, 1 - (sec4T a a₀ c₀)^[n] z.1) := by
  induction n with
  | zero =>
    ext <;> simp [eq_sub_of_add_eq' hsum]
  | succ n ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply']
    have hsum_n : ((sec4T a a₀ c₀)^[n] z.1) + (1 - (sec4T a a₀ c₀)^[n] z.1) = 1 := by ring
    ext
    · exact sec4CritSliceMap_on_unitSum hsum_n
    · have htot := sec4CritSliceMap_fst_add_snd a a₀ c₀
        ((sec4T a a₀ c₀)^[n] z.1, 1 - (sec4T a a₀ c₀)^[n] z.1)
      rw [sec4CritSliceMap_on_unitSum hsum_n] at htot
      linarith

/-- General diagonal slice reduction (`x + y = s`, `s ≠ 0`): parameterizing the slice by
`(s * u, s * (1 - u))` conjugates `sec4CritSliceMap` to `(1 - s) * u + s * T_{a, a₀/s, c₀/s}(u)`. -/
theorem sec4CritSliceMap_slice_eq {a a₀ c₀ s u : ℝ} (hs : s ≠ 0) :
    sec4CritSliceMap a a₀ c₀ (s * u, s * (1 - u)) =
      (s * ((1 - s) * u + s * sec4T a (a₀ / s) (c₀ / s) u),
        s * (1 - ((1 - s) * u + s * sec4T a (a₀ / s) (c₀ / s) u))) := by
  dsimp only [sec4CritSliceMap, sec4T]
  ext <;> field_simp [hs] <;> ring

/-- `(sec4TFixedPt a a₀ c₀, 1 - sec4TFixedPt a a₀ c₀)` is a fixed point of `sec4CritSliceMap` on
the unit-sum diagonal. -/
theorem isFixedPt_sec4CritSliceMap_unitSum {a a₀ c₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1) :
    IsFixedPt (sec4CritSliceMap a a₀ c₀)
      (sec4TFixedPt a a₀ c₀, 1 - sec4TFixedPt a a₀ c₀) := by
  rw [IsFixedPt]
  have hsum : sec4TFixedPt a a₀ c₀ + (1 - sec4TFixedPt a a₀ c₀) = 1 := by ring
  have hfix : sec4T a a₀ c₀ (sec4TFixedPt a a₀ c₀) = sec4TFixedPt a a₀ c₀ :=
    isFixedPt_sec4TFixedPt ha ha₀ hc₀
  ext
  · rw [sec4CritSliceMap_on_unitSum hsum, hfix]
  · have htot := sec4CritSliceMap_fst_add_snd a a₀ c₀
      (sec4TFixedPt a a₀ c₀, 1 - sec4TFixedPt a a₀ c₀)
    rw [sec4CritSliceMap_on_unitSum hsum, hfix] at htot
    linarith

/-- Convergence along the invariant unit-sum diagonal `z₀.1 + z₀.2 = 1` in `[0, a₀] × [0, c₀]`
(Figure 3): `(sec4CritSliceMap a a₀ c₀)^[n] z₀ → (t*, 1 - t*)`. -/
theorem tendsto_sec4CritSliceMap_of_unitSum {a a₀ c₀ : ℝ} {z₀ : ℝ × ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hz₀ : z₀ ∈ Icc (0 : ℝ) a₀ ×ˢ Icc (0 : ℝ) c₀) (hsum : z₀.1 + z₀.2 = 1) :
    Tendsto (fun n ↦ (sec4CritSliceMap a a₀ c₀)^[n] z₀) atTop
      (𝓝 (sec4TFixedPt a a₀ c₀, 1 - sec4TFixedPt a a₀ c₀)) := by
  have hz1 : z₀.1 ∈ Icc (0 : ℝ) 1 := ⟨hz₀.1.1, hz₀.1.2.trans ha₀.2.le⟩
  have ht1 : Tendsto (fun n ↦ (sec4T a a₀ c₀)^[n] z₀.1) atTop (𝓝 (sec4TFixedPt a a₀ c₀)) :=
    tendsto_sec4T_iterate ha ha₀ hc₀ hz1
  have ht2 : Tendsto (fun n ↦ 1 - (sec4T a a₀ c₀)^[n] z₀.1) atTop
      (𝓝 (1 - sec4TFixedPt a a₀ c₀)) :=
    tendsto_const_nhds.sub ht1
  have hpair := ht1.prodMk_nhds ht2
  refine hpair.congr (fun n ↦ ?_)
  exact (sec4CritSliceMap_iterate_on_unitSum hsum n).symm

end Papers.arxiv_2303_03884
