module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mike Day, "Generalising the Fast Reciprocal Square Root Algorithm", arXiv:2307.15600 (v1),
https://arxiv.org/abs/2307.15600v1. Original paper copyright (c) 2023 Mike Day, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.OrderClosed

/-!
# Pseudolog and the Fast Reciprocal General Root (FRGR) Model

Formalizes the real-number pseudologarithmic model of Mike Day's Fast Reciprocal General Root
(FRGR) algorithm (`arXiv:2307.15600v1`), covering the exponent-mantissa decomposition, the
piecewise-linear pseudolog function $L$ and its inverse $L^{-1}$, the coarse and refined
approximations to $x^{-a/b}$, the auxiliary goodness-of-fit function $z$, its periodicity and
coarse bounds, relative error identities, and the IEEE 754 bit-reinterpretation magic-constant
transformation.

## Main declarations

- `Papers.arxiv_2307_15600.exponent`, `Papers.arxiv_2307_15600.mantissa`,
  `Papers.arxiv_2307_15600.pseudolog`, `Papers.arxiv_2307_15600.pseudologInv`: exponent-mantissa
  decomposition, piecewise-linear pseudolog $L$, and inverse pseudolog $L^{-1}$, together with
  bijectivity, strict monotonicity, continuity, and piecewise-linear derivatives.
- `Papers.arxiv_2307_15600.targetPower`, `Papers.arxiv_2307_15600.pseudologY`,
  `Papers.arxiv_2307_15600.coarseApprox`, `Papers.arxiv_2307_15600.auxZOfX`,
  `Papers.arxiv_2307_15600.auxZ`: the FRGR coarse approximation and auxiliary variable
  $z = x^a y^b$, with its exponent-mantissa formula, continuity, coarse bounds, and
  $b$-periodicity.
- `Papers.arxiv_2307_15600.refinedApprox`,
  `Papers.arxiv_2307_15600.relError`: polynomial-refined approximation
  $\widetilde{y}(x) = y(x) p(z)$ and its exact relative error identities.
- `Papers.arxiv_2307_15600.bitInterpInt`, `Papers.arxiv_2307_15600.bitInterpFloat`,
  `Papers.arxiv_2307_15600.magicConstant`: bit-pattern reinterpretation model, magic-constant
  formula, IEEE 754 single-precision FRSR constant `0x5F200000`, and shift-by-$b$ scaling laws.

## Source correspondence

- Section 3 (`standard_algorithm.tex`, Algorithm `\ref{alg:FRSR}`): piecewise-linear pseudolog
  $L(x)$ and FRSR specialization.
- Section 4.1 (`coarse_approximation.tex`, Eqs. `\eqref{eq:requirements}`, `\eqref{eq:line-XY}`):
  `targetPower`, `pseudologY`, `line_XY`.
- Section 4.2 (`refined_approximation.tex`, Eqs. `\eqref{eq:Em(x)}`–`\eqref{eq:e-tilde}`,
  Algorithm `\ref{alg:FRGR}`): `exponent`, `mantissa`, `pseudolog`, `pseudologInv`, `coarseApprox`,
  `auxZ`, `auxZOfX`, `auxZOfX_eq_zpow_mantissa`, `auxZOfX_coarse_bounds`, `refinedApprox`,
  `relError`, `targetPower_div_coarseApprox`, `relError_eq_one_sub`, `relError_eq_rpow_relError`.
- Section 4.3 (`finding_extrema.tex`, Eq. `\eqref{eq:periodicity}`): `pseudologY_add_b`,
  `auxZOfX_periodic`, `auxZOfX_add_int_mul`, `range_auxZOfX_eq_image_Icc`,
  `image_auxZ_Ioi_eq_image_Icc`.
- Section 9.1 (`implementation.tex`, Eq. `\eqref{eq:C}`): `bitInterpInt`, `bitInterpFloat`,
  `magicConstant`, `bitInterpFloat_magicConstant_eq_coarseApprox`,
  `eq_magicConstant_of_bitInterpFloat_eq`, `magicConstant_frsr_ieee754`, `frsr_ieee754_hex`.
- Section 9.3 (`implementation.tex`, shift of $c$ by $b$): `coarseApprox_add_b`, `auxZ_add_b`.

## Formalization Notes

None.
-/

open scoped Polynomial

namespace Papers.arxiv_2307_15600

@[expose] public section

/-! ### Exponent, mantissa, pseudolog, and inverse pseudolog -/

/-- The binary exponent $E_x = \lfloor \log_2 x \rfloor$ of a real number $x$. -/
noncomputable def exponent (x : ℝ) : ℤ :=
  ⌊Real.logb 2 x⌋

/-- The binary mantissa $m_x = 2^{-E_x} x - 1$ of a real number $x$. -/
noncomputable def mantissa (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(exponent x)) * x - 1

/-- The piecewise-linear pseudolog function $L(x) = E_x + m_x$. -/
noncomputable def pseudolog (x : ℝ) : ℝ :=
  (exponent x : ℝ) + mantissa x

/-- The inverse pseudolog function $L^{-1}(X) = 2^{\lfloor X \rfloor} (1 + \mathrm{fract}(X))$. -/
noncomputable def pseudologInv (X : ℝ) : ℝ :=
  (2 : ℝ) ^ (⌊X⌋ : ℤ) * (1 + Int.fract X)

lemma exponent_def (x : ℝ) : exponent x = ⌊Real.logb 2 x⌋ := rfl

lemma mantissa_def (x : ℝ) : mantissa x = (2 : ℝ) ^ (-(exponent x)) * x - 1 := rfl

lemma pseudolog_def (x : ℝ) : pseudolog x = (exponent x : ℝ) + mantissa x := rfl

lemma pseudologInv_def (X : ℝ) :
    pseudologInv X = (2 : ℝ) ^ (⌊X⌋ : ℤ) * (1 + Int.fract X) := rfl

/-- On positive reals, $2^{E_x} \le x$. -/
lemma two_zpow_exponent_le {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ exponent x ≤ x := by
  rw [exponent_def, ← Real.rpow_intCast]
  exact (Real.le_logb_iff_rpow_le (by norm_num) hx).mp (Int.floor_le (Real.logb 2 x))

/-- On positive reals, $x < 2^{E_x + 1}$. -/
lemma lt_two_zpow_exponent_add_one {x : ℝ} (hx : 0 < x) :
    x < (2 : ℝ) ^ (exponent x + 1) := by
  rw [exponent_def, ← Real.rpow_intCast]
  push_cast
  exact (Real.logb_lt_iff_lt_rpow (by norm_num) hx).mp (Int.lt_floor_add_one (Real.logb 2 x))

/-- The mantissa of any positive real number is nonnegative. -/
lemma mantissa_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ mantissa x := by
  rw [mantissa_def, sub_nonneg]
  have h1 : (2 : ℝ) ^ exponent x ≤ x := two_zpow_exponent_le hx
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(exponent x)) := by positivity
  calc (1 : ℝ) = (2 : ℝ) ^ (-(exponent x)) * (2 : ℝ) ^ exponent x := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
    _ ≤ (2 : ℝ) ^ (-(exponent x)) * x := mul_le_mul_of_nonneg_left h1 hpos.le

/-- The mantissa of any positive real number is strictly less than $1$. -/
lemma mantissa_lt_one {x : ℝ} (hx : 0 < x) : mantissa x < 1 := by
  rw [mantissa_def, sub_lt_iff_lt_add]
  have h1 : x < (2 : ℝ) ^ (exponent x + 1) := lt_two_zpow_exponent_add_one hx
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(exponent x)) := by positivity
  calc (2 : ℝ) ^ (-(exponent x)) * x
      < (2 : ℝ) ^ (-(exponent x)) * (2 : ℝ) ^ (exponent x + 1) :=
        mul_lt_mul_of_pos_left h1 hpos
    _ = (2 : ℝ) ^ (-(exponent x) + (exponent x + 1)) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    _ = 1 + 1 := by
        rw [neg_add_cancel_left, zpow_one]
        norm_num

/-- For $x \in [2^k, 2^{k+1})$, the exponent of $x$ is $k$. -/
lemma exponent_eq_of_mem_Ico {k : ℤ} {x : ℝ}
    (hx1 : (2 : ℝ) ^ k ≤ x) (hx2 : x < (2 : ℝ) ^ (k + 1)) : exponent x = k := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hx1
  rw [exponent_def, Int.floor_eq_iff]
  constructor
  · exact (Real.le_logb_iff_rpow_le (by norm_num) hx).mpr (by simpa [Real.rpow_intCast] using hx1)
  · refine (Real.logb_lt_iff_lt_rpow (by norm_num) hx).mpr ?_
    have hcast : ((k : ℝ) + 1) = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [hcast, Real.rpow_intCast]
    exact hx2

/-- The binary exponent of $2^k$ is $k$. -/
@[simp, grind =]
lemma exponent_two_zpow (k : ℤ) : exponent ((2 : ℝ) ^ k) = k := by
  rw [exponent_def, ← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num),
    Int.floor_intCast]

/-- The binary mantissa of $2^k$ is $0$. -/
@[simp, grind =]
lemma mantissa_two_zpow (k : ℤ) : mantissa ((2 : ℝ) ^ k) = 0 := by
  rw [mantissa_def, exponent_two_zpow, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    neg_add_cancel, zpow_zero, sub_self]

/-- The pseudolog of $2^k$ is $k$. -/
@[simp, grind =]
lemma pseudolog_two_zpow (k : ℤ) : pseudolog ((2 : ℝ) ^ k) = k := by
  rw [pseudolog_def, exponent_two_zpow, mantissa_two_zpow, add_zero]

/-- On each closed dyadic interval $[2^k, 2^{k+1}]$, the pseudolog coincides with the affine
function $x \mapsto k + (2^{-k} x - 1)$. -/
theorem pseudolog_eq_linear_Icc {k : ℤ} {x : ℝ}
    (hx1 : (2 : ℝ) ^ k ≤ x) (hx2 : x ≤ (2 : ℝ) ^ (k + 1)) :
    pseudolog x = (k : ℝ) + ((2 : ℝ) ^ (-k) * x - 1) := by
  rcases lt_or_eq_of_le hx2 with hlt | rfl
  · rw [pseudolog_def, mantissa_def, exponent_eq_of_mem_Ico hx1 hlt]
  · rw [pseudolog_two_zpow, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      neg_add_cancel_left, zpow_one]
    push_cast
    ring

/-- The inverse pseudolog takes strictly positive values everywhere on $\mathbb{R}$. -/
lemma pseudologInv_pos (X : ℝ) : 0 < pseudologInv X := by
  rw [pseudologInv_def]
  have h1 : (0 : ℝ) < (2 : ℝ) ^ (⌊X⌋ : ℤ) := by positivity
  have h2 : (0 : ℝ) < 1 + Int.fract X := by linarith [Int.fract_nonneg X]
  exact mul_pos h1 h2

/-- At an integer $k \in \mathbb{Z}$, $L^{-1}(k) = 2^k$. -/
@[simp, grind =]
lemma pseudologInv_intCast (k : ℤ) : pseudologInv (k : ℝ) = (2 : ℝ) ^ k := by
  rw [pseudologInv_def, Int.floor_intCast, Int.fract_intCast, add_zero, mul_one]

/-- On each closed unit interval $[k, k + 1]$, the inverse pseudolog coincides with the affine
function $X \mapsto 2^k (1 + X - k)$. -/
lemma pseudologInv_eq_linear_Icc {k : ℤ} {X : ℝ}
    (hX1 : (k : ℝ) ≤ X) (hX2 : X ≤ (k : ℝ) + 1) :
    pseudologInv X = (2 : ℝ) ^ k * (1 + (X - (k : ℝ))) := by
  rcases lt_or_eq_of_le hX2 with hlt | rfl
  · have hfl : ⌊X⌋ = k := Int.floor_eq_iff.mpr ⟨hX1, hlt⟩
    rw [pseudologInv_def, Int.fract, hfl]
  · have hcast : ((k : ℝ) + 1) = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [hcast, pseudologInv_intCast, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    push_cast
    ring

/-- $L^{-1}(L(x)) = x$ for every $x > 0$. -/
@[simp, grind =]
theorem pseudologInv_pseudolog {x : ℝ} (hx : 0 < x) : pseudologInv (pseudolog x) = x := by
  have hm0 : 0 ≤ mantissa x := mantissa_nonneg hx
  have hm1 : mantissa x < 1 := mantissa_lt_one hx
  have hfl : ⌊pseudolog x⌋ = exponent x := by
    rw [pseudolog_def, Int.floor_eq_iff]
    exact ⟨by linarith, by linarith⟩
  have hfr : Int.fract (pseudolog x) = mantissa x := by
    rw [Int.fract, hfl, pseudolog_def, add_sub_cancel_left]
  rw [pseudologInv_def, hfl, hfr, mantissa_def]
  have hmul : (2 : ℝ) ^ exponent x * (2 : ℝ) ^ (-(exponent x)) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  calc (2 : ℝ) ^ exponent x * (1 + ((2 : ℝ) ^ (-(exponent x)) * x - 1))
      = ((2 : ℝ) ^ exponent x * (2 : ℝ) ^ (-(exponent x))) * x := by ring
    _ = x := by rw [hmul, one_mul]

/-- $L(L^{-1}(X)) = X$ for every $X \in \mathbb{R}$. -/
@[simp, grind =]
theorem pseudolog_pseudologInv (X : ℝ) : pseudolog (pseudologInv X) = X := by
  have hfr0 : 0 ≤ Int.fract X := Int.fract_nonneg X
  have hfr1 : Int.fract X < 1 := Int.fract_lt_one X
  have hlo : (2 : ℝ) ^ (⌊X⌋ : ℤ) ≤ pseudologInv X := by
    rw [pseudologInv_def]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hhi : pseudologInv X < (2 : ℝ) ^ (⌊X⌋ + 1 : ℤ) := by
    rw [pseudologInv_def, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hexp : exponent (pseudologInv X) = ⌊X⌋ := exponent_eq_of_mem_Ico hlo hhi
  rw [pseudolog_def, mantissa_def, hexp, pseudologInv_def]
  have hmul : (2 : ℝ) ^ (-⌊X⌋) * (2 : ℝ) ^ (⌊X⌋ : ℤ) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
  calc (⌊X⌋ : ℝ) + ((2 : ℝ) ^ (-⌊X⌋) * ((2 : ℝ) ^ (⌊X⌋ : ℤ) * (1 + Int.fract X)) - 1)
      = (⌊X⌋ : ℝ) + (((2 : ℝ) ^ (-⌊X⌋) * (2 : ℝ) ^ (⌊X⌋ : ℤ)) * (1 + Int.fract X) - 1) := by
        ring
    _ = (⌊X⌋ : ℝ) + Int.fract X := by rw [hmul, one_mul]; ring
    _ = X := Int.floor_add_fract X

/-- Shifting the argument of $L^{-1}$ by an integer $k$ scales the output by $2^k$. -/
@[simp, grind =]
theorem pseudologInv_add_int (X : ℝ) (k : ℤ) :
    pseudologInv (X + k) = (2 : ℝ) ^ k * pseudologInv X := by
  rw [pseudologInv_def, pseudologInv_def, Int.floor_add_intCast, Int.fract_add_intCast,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- Scaling a positive input of $L$ by $2^k$ shifts the output by $k$. -/
@[simp, grind =]
theorem pseudolog_two_zpow_mul {x : ℝ} (hx : 0 < x) (k : ℤ) :
    pseudolog ((2 : ℝ) ^ k * x) = k + pseudolog x := by
  have h : (2 : ℝ) ^ k * x = pseudologInv (pseudolog x + k) := by
    rw [pseudologInv_add_int, pseudologInv_pseudolog hx]
  rw [h, pseudolog_pseudologInv, add_comm]

/-- The inverse pseudolog $L^{-1}$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_pseudologInv : StrictMono pseudologInv := by
  intro X Y hXY
  have hfl_le : ⌊X⌋ ≤ ⌊Y⌋ := Int.floor_mono hXY.le
  rcases lt_or_eq_of_le hfl_le with hfl_lt | hfl_eq
  · have hX_lt : pseudologInv X < (2 : ℝ) ^ (⌊X⌋ + 1 : ℤ) := by
      rw [pseudologInv_def, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      exact mul_lt_mul_of_pos_left (by linarith [Int.fract_lt_one X]) (by positivity)
    have hpow_le : (2 : ℝ) ^ (⌊X⌋ + 1 : ℤ) ≤ (2 : ℝ) ^ (⌊Y⌋ : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (Int.add_one_le_iff.mpr hfl_lt)
    have hY_ge : (2 : ℝ) ^ (⌊Y⌋ : ℤ) ≤ pseudologInv Y := by
      rw [pseudologInv_def]
      exact le_mul_of_one_le_right (by positivity) (by linarith [Int.fract_nonneg Y])
    exact lt_of_lt_of_le hX_lt (le_trans hpow_le hY_ge)
  · rw [pseudologInv_def, pseudologInv_def, hfl_eq]
    have hfr_lt : Int.fract X < Int.fract Y := by
      rw [Int.fract, Int.fract, hfl_eq]
      linarith
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- The pseudolog $L$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_pseudolog : StrictMonoOn pseudolog (Set.Ioi 0) := by
  intro x hx y hy hxy
  by_contra h
  push Not at h
  have hle : pseudologInv (pseudolog y) ≤ pseudologInv (pseudolog x) :=
    strictMono_pseudologInv.monotone h
  rw [pseudologInv_pseudolog hx, pseudologInv_pseudolog hy] at hle
  linarith

/-- The inverse pseudolog $L^{-1}$ is continuous on $\mathbb{R}$. -/
theorem continuous_pseudologInv : Continuous pseudologInv := by
  rw [continuous_iff_continuousAt]
  intro X
  set k : ℤ := ⌊X⌋
  have hX_ge : (k : ℝ) ≤ X := Int.floor_le X
  have hX_lt : X < (k : ℝ) + 1 := Int.lt_floor_add_one X
  have hright : ContinuousWithinAt pseudologInv (Set.Ici X) X := by
    have hcon : ContinuousWithinAt (fun t : ℝ ↦ (2 : ℝ) ^ k * (1 + (t - (k : ℝ))))
        (Set.Ici X) X := by
      fun_prop
    refine hcon.congr_of_eventuallyEq ?_ (pseudologInv_eq_linear_Icc hX_ge hX_lt.le)
    filter_upwards [Ico_mem_nhdsGE hX_lt] with t ht
    exact pseudologInv_eq_linear_Icc (le_trans hX_ge ht.1) ht.2.le
  have hleft : ContinuousWithinAt pseudologInv (Set.Iic X) X := by
    rcases lt_or_eq_of_le hX_ge with hgt | heq
    · have hcon : ContinuousWithinAt (fun t : ℝ ↦ (2 : ℝ) ^ k * (1 + (t - (k : ℝ))))
          (Set.Iic X) X := by
        fun_prop
      refine hcon.congr_of_eventuallyEq ?_ (pseudologInv_eq_linear_Icc hX_ge hX_lt.le)
      filter_upwards [Ioc_mem_nhdsLE hgt] with t ht
      exact pseudologInv_eq_linear_Icc ht.1.le (le_trans ht.2 hX_lt.le)
    · have hcon : ContinuousWithinAt
          (fun t : ℝ ↦ (2 : ℝ) ^ (k - 1) * (1 + (t - ((k - 1 : ℤ) : ℝ)))) (Set.Iic X) X := by
        fun_prop
      have hX_eq : X = ((k - 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
      refine hcon.congr_of_eventuallyEq ?_
        (pseudologInv_eq_linear_Icc (k := k - 1) (by push_cast; linarith) (by push_cast; linarith))
      filter_upwards [Ioc_mem_nhdsLE (a := ((k - 1 : ℤ) : ℝ)) (by push_cast; linarith)] with t ht
      exact pseudologInv_eq_linear_Icc (k := k - 1) ht.1.le (by linarith [ht.2])
  exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩

/-- The pseudolog $L$ is continuous on $(0, \infty)$. -/
theorem continuousOn_pseudolog : ContinuousOn pseudolog (Set.Ioi 0) := by
  intro x hx
  have hx_pos : 0 < x := hx
  set k : ℤ := exponent x
  have hx_ge : (2 : ℝ) ^ k ≤ x := two_zpow_exponent_le hx_pos
  have hx_lt : x < (2 : ℝ) ^ (k + 1) := lt_two_zpow_exponent_add_one hx_pos
  have hright : ContinuousWithinAt pseudolog (Set.Ici x) x := by
    have hcon : ContinuousWithinAt (fun t : ℝ ↦ (k : ℝ) + ((2 : ℝ) ^ (-k) * t - 1))
        (Set.Ici x) x := by
      fun_prop
    refine hcon.congr_of_eventuallyEq ?_ (pseudolog_eq_linear_Icc hx_ge hx_lt.le)
    filter_upwards [Ico_mem_nhdsGE hx_lt] with t ht
    exact pseudolog_eq_linear_Icc (le_trans hx_ge ht.1) ht.2.le
  have hleft : ContinuousWithinAt pseudolog (Set.Iic x) x := by
    rcases lt_or_eq_of_le hx_ge with hgt | heq
    · have hcon : ContinuousWithinAt (fun t : ℝ ↦ (k : ℝ) + ((2 : ℝ) ^ (-k) * t - 1))
          (Set.Iic x) x := by
        fun_prop
      refine hcon.congr_of_eventuallyEq ?_ (pseudolog_eq_linear_Icc hx_ge hx_lt.le)
      filter_upwards [Ioc_mem_nhdsLE hgt] with t ht
      exact pseudolog_eq_linear_Icc ht.1.le (le_trans ht.2 hx_lt.le)
    · have hcon : ContinuousWithinAt
          (fun t : ℝ ↦ ((k - 1 : ℤ) : ℝ) + ((2 : ℝ) ^ (-(k - 1)) * t - 1)) (Set.Iic x) x := by
        fun_prop
      have hhi : x ≤ (2 : ℝ) ^ ((k - 1) + 1) := by rw [sub_add_cancel]; exact heq.symm.le
      have hlo : (2 : ℝ) ^ (k - 1) < x := by
        rw [← heq]
        exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
      refine hcon.congr_of_eventuallyEq ?_
        (pseudolog_eq_linear_Icc (k := k - 1) hlo.le hhi)
      filter_upwards [Ioc_mem_nhdsLE hlo] with t ht
      exact pseudolog_eq_linear_Icc (k := k - 1) ht.1.le (le_trans ht.2 hhi)
  exact (continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩).continuousWithinAt

/-- On each open unit interval $(k, k + 1)$, the inverse pseudolog has derivative $2^k$. -/
theorem hasDerivAt_pseudologInv_Ioo {k : ℤ} {X : ℝ} (hX : X ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1)) :
    HasDerivAt pseudologInv ((2 : ℝ) ^ k) X := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ k * (1 + (t - (k : ℝ)))) ((2 : ℝ) ^ k) X := by
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + (t - (k : ℝ))) 1 X := by
      simpa using ((hasDerivAt_id X).sub_const (k : ℝ)).const_add 1
    simpa using hd.const_mul ((2 : ℝ) ^ k)
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hX.1 hX.2] with t ht
  exact pseudologInv_eq_linear_Icc ht.1.le ht.2.le

/-- At every non-integer point $X \in \mathbb{R}$, the inverse pseudolog has derivative
$2^{\lfloor X \rfloor}$. -/
theorem hasDerivAt_pseudologInv_of_not_int {X : ℝ} (hX : ∀ k : ℤ, X ≠ k) :
    HasDerivAt pseudologInv ((2 : ℝ) ^ (⌊X⌋ : ℤ)) X := by
  apply hasDerivAt_pseudologInv_Ioo
  exact ⟨lt_of_le_of_ne (Int.floor_le X) (Ne.symm (hX ⌊X⌋)), Int.lt_floor_add_one X⟩

/-! ### FRGR coarse approximation, auxiliary variable $z$, and periodicity -/

/-- The target reciprocal rational power function $f(x) = x^{-a/b}$. -/
noncomputable def targetPower (a b : ℕ) (x : ℝ) : ℝ :=
  x ^ (-((a : ℝ) / (b : ℝ)))

/-- The affine pseudolog relation $Y(X) = (c - a X) / b$. -/
noncomputable def pseudologY (a b : ℕ) (c X : ℝ) : ℝ :=
  (c - (a : ℝ) * X) / (b : ℝ)

/-- The FRGR coarse approximation $y(x) = L^{-1}((c - a L(x)) / b)$. -/
noncomputable def coarseApprox (a b : ℕ) (c x : ℝ) : ℝ :=
  pseudologInv (pseudologY a b c (pseudolog x))

/-- The auxiliary variable $z$ as a function of $X = L(x)$:
$z(X) = (L^{-1}(X))^a (L^{-1}(Y(X)))^b$. -/
noncomputable def auxZOfX (a b : ℕ) (c X : ℝ) : ℝ :=
  (pseudologInv X) ^ a * (pseudologInv (pseudologY a b c X)) ^ b

/-- The auxiliary goodness-of-fit function $z(x) = x^a y(x)^b$. -/
noncomputable def auxZ (a b : ℕ) (c x : ℝ) : ℝ :=
  x ^ a * (coarseApprox a b c x) ^ b

lemma targetPower_def (a b : ℕ) (x : ℝ) :
    targetPower a b x = x ^ (-((a : ℝ) / (b : ℝ))) := rfl

lemma pseudologY_def (a b : ℕ) (c X : ℝ) :
    pseudologY a b c X = (c - (a : ℝ) * X) / (b : ℝ) := rfl

lemma coarseApprox_def (a b : ℕ) (c x : ℝ) :
    coarseApprox a b c x = pseudologInv (pseudologY a b c (pseudolog x)) := rfl

lemma auxZOfX_def (a b : ℕ) (c X : ℝ) :
    auxZOfX a b c X = (pseudologInv X) ^ a * (pseudologInv (pseudologY a b c X)) ^ b := rfl

lemma auxZ_def (a b : ℕ) (c x : ℝ) :
    auxZ a b c x = x ^ a * (coarseApprox a b c x) ^ b := rfl

/-- The linear pseudolog relation $a X + b Y = c$ holds whenever $b \ne 0$. -/
theorem line_XY {a b : ℕ} (hb : b ≠ 0) (c X : ℝ) :
    (a : ℝ) * X + (b : ℝ) * pseudologY a b c X = c := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  rw [pseudologY_def]
  field_simp [hb']
  ring

/-- The FRGR coarse approximation is strictly positive for all real inputs. -/
lemma coarseApprox_pos (a b : ℕ) (c x : ℝ) : 0 < coarseApprox a b c x :=
  pseudologInv_pos _

/-- For $x > 0$, $z(x)$ equals `auxZOfX a b c (pseudolog x)`. -/
theorem auxZ_eq_auxZOfX {a b : ℕ} {c x : ℝ} (hx : 0 < x) :
    auxZ a b c x = auxZOfX a b c (pseudolog x) := by
  rw [auxZ_def, auxZOfX_def, coarseApprox_def, pseudologInv_pseudolog hx]

/-- `auxZOfX` is strictly positive everywhere. -/
lemma auxZOfX_pos (a b : ℕ) (c X : ℝ) : 0 < auxZOfX a b c X := by
  rw [auxZOfX_def]
  exact mul_pos (pow_pos (pseudologInv_pos _) a) (pow_pos (pseudologInv_pos _) b)

/-- For $x > 0$, $z(x)$ is strictly positive. -/
lemma auxZ_pos {a b : ℕ} {c x : ℝ} (hx : 0 < x) : 0 < auxZ a b c x := by
  rw [auxZ_eq_auxZOfX hx]
  exact auxZOfX_pos a b c (pseudolog x)

/-- Exponent-mantissa decomposition of $z(X)$:
$z(X) = 2^{a \lfloor X \rfloor + b \lfloor Y \rfloor} (1 + \mathrm{fract}(X))^a
(1 + \mathrm{fract}(Y))^b$. -/
theorem auxZOfX_eq_zpow_mantissa (a b : ℕ) (c X : ℝ) :
    auxZOfX a b c X =
      (2 : ℝ) ^ ((a : ℤ) * ⌊X⌋ + (b : ℤ) * ⌊pseudologY a b c X⌋) *
        (1 + Int.fract X) ^ a * (1 + Int.fract (pseudologY a b c X)) ^ b := by
  rw [auxZOfX_def, pseudologInv_def, pseudologInv_def, mul_pow, mul_pow,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_mul', zpow_mul', zpow_natCast, zpow_natCast]
  ring

/-- `auxZOfX a b c` is continuous on $\mathbb{R}$. -/
theorem continuous_auxZOfX (a b : ℕ) (c : ℝ) : Continuous (auxZOfX a b c) := by
  have hY : Continuous (fun X ↦ pseudologY a b c X) := by
    have heq : (fun X ↦ pseudologY a b c X) = (fun X ↦ (c - (a : ℝ) * X) / (b : ℝ)) := by
      ext X; exact pseudologY_def a b c X
    rw [heq]
    fun_prop
  have heq : auxZOfX a b c =
      (fun X ↦ (pseudologInv X) ^ a * (pseudologInv (pseudologY a b c X)) ^ b) := by
    ext X; exact auxZOfX_def a b c X
  rw [heq]
  exact (continuous_pseudologInv.pow a).mul ((continuous_pseudologInv.comp hY).pow b)

/-- Coarse bounds for the auxiliary function $z$: for $a, b > 0$,
$2^{c - a - b} < z(X) < 2^{a + b + c}$ for all $X \in \mathbb{R}$. -/
theorem auxZOfX_coarse_bounds {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c X : ℝ) :
    (2 : ℝ) ^ (c - (a : ℝ) - (b : ℝ)) < auxZOfX a b c X ∧
      auxZOfX a b c X < (2 : ℝ) ^ ((a : ℝ) + (b : ℝ) + c) := by
  set Y : ℝ := pseudologY a b c X
  have hline : (a : ℝ) * X + (b : ℝ) * Y = c := line_XY hb.ne' c X
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hX_lt : X - 1 < (⌊X⌋ : ℝ) := by linarith [Int.lt_floor_add_one X]
  have hX_le : (⌊X⌋ : ℝ) ≤ X := Int.floor_le X
  have hY_lt : Y - 1 < (⌊Y⌋ : ℝ) := by linarith [Int.lt_floor_add_one Y]
  have hY_le : (⌊Y⌋ : ℝ) ≤ Y := Int.floor_le Y
  have hfrX0 : 0 ≤ Int.fract X := Int.fract_nonneg X
  have hfrX1 : Int.fract X < 1 := Int.fract_lt_one X
  have hfrY0 : 0 ≤ Int.fract Y := Int.fract_nonneg Y
  have hfrY1 : Int.fract Y < 1 := Int.fract_lt_one Y
  have hdecomp : auxZOfX a b c X =
      (2 : ℝ) ^ (((a : ℤ) * ⌊X⌋ + (b : ℤ) * ⌊Y⌋ : ℤ) : ℝ) *
        (1 + Int.fract X) ^ a * (1 + Int.fract Y) ^ b := by
    rw [auxZOfX_eq_zpow_mantissa, Real.rpow_intCast]
  constructor
  · rw [hdecomp]
    have hexp_lt : c - (a : ℝ) - (b : ℝ) <
        (((a : ℤ) * ⌊X⌋ + (b : ℤ) * ⌊Y⌋ : ℤ) : ℝ) := by
      push_cast
      nlinarith
    have hpow_lt : (2 : ℝ) ^ (c - (a : ℝ) - (b : ℝ)) <
        (2 : ℝ) ^ (((a : ℤ) * ⌊X⌋ + (b : ℤ) * ⌊Y⌋ : ℤ) : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
    have hmX : (1 : ℝ) ≤ (1 + Int.fract X) ^ a := one_le_pow₀ (by linarith)
    have hmY : (1 : ℝ) ≤ (1 + Int.fract Y) ^ b := one_le_pow₀ (by linarith)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (((a : ℤ) * ⌊X⌋ + (b : ℤ) * ⌊Y⌋ : ℤ) : ℝ) := by positivity
    calc (2 : ℝ) ^ (c - (a : ℝ) - (b : ℝ))
        < (2 : ℝ) ^ (((a : ℤ) * ⌊X⌋ + (b : ℤ) * ⌊Y⌋ : ℤ) : ℝ) := hpow_lt
      _ = (2 : ℝ) ^ (((a : ℤ) * ⌊X⌋ + (b : ℤ) * ⌊Y⌋ : ℤ) : ℝ) * 1 * 1 := by ring
      _ ≤ (2 : ℝ) ^ (((a : ℤ) * ⌊X⌋ + (b : ℤ) * ⌊Y⌋ : ℤ) : ℝ) *
            (1 + Int.fract X) ^ a * (1 + Int.fract Y) ^ b := by
          gcongr
  · rw [hdecomp]
    have hexp_le : (((a : ℤ) * ⌊X⌋ + (b : ℤ) * ⌊Y⌋ : ℤ) : ℝ) ≤ c := by
      push_cast
      nlinarith
    have hpow_le : (2 : ℝ) ^ (((a : ℤ) * ⌊X⌋ + (b : ℤ) * ⌊Y⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ c :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    have hmX : (1 + Int.fract X) ^ a < (2 : ℝ) ^ a :=
      pow_lt_pow_left₀ (by linarith) (by linarith) ha.ne'
    have hmY : (1 + Int.fract Y) ^ b < (2 : ℝ) ^ b :=
      pow_lt_pow_left₀ (by linarith) (by linarith) hb.ne'
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (((a : ℤ) * ⌊X⌋ + (b : ℤ) * ⌊Y⌋ : ℤ) : ℝ) := by positivity
    have hprod_lt : (1 + Int.fract X) ^ a * (1 + Int.fract Y) ^ b <
        (2 : ℝ) ^ a * (2 : ℝ) ^ b := by
      exact mul_lt_mul'' hmX hmY (by positivity) (by positivity)
    calc (2 : ℝ) ^ (((a : ℤ) * ⌊X⌋ + (b : ℤ) * ⌊Y⌋ : ℤ) : ℝ) *
            (1 + Int.fract X) ^ a * (1 + Int.fract Y) ^ b
        = (2 : ℝ) ^ (((a : ℤ) * ⌊X⌋ + (b : ℤ) * ⌊Y⌋ : ℤ) : ℝ) *
            ((1 + Int.fract X) ^ a * (1 + Int.fract Y) ^ b) := by ring
      _ < (2 : ℝ) ^ (((a : ℤ) * ⌊X⌋ + (b : ℤ) * ⌊Y⌋ : ℤ) : ℝ) *
            ((2 : ℝ) ^ a * (2 : ℝ) ^ b) := mul_lt_mul_of_pos_left hprod_lt h2pos
      _ ≤ (2 : ℝ) ^ c * ((2 : ℝ) ^ a * (2 : ℝ) ^ b) := by gcongr
      _ = (2 : ℝ) ^ ((a : ℝ) + (b : ℝ) + c) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num),
            ← Real.rpow_add (by norm_num)]
          ring_nf

/-- Shifting $X$ by $b$ shifts $Y(X)$ by $-a$. -/
@[simp, grind =]
theorem pseudologY_add_b {a b : ℕ} (hb : b ≠ 0) (c X : ℝ) :
    pseudologY a b c (X + (b : ℝ)) = pseudologY a b c X - (a : ℝ) := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  rw [pseudologY_def, pseudologY_def]
  field_simp [hb']
  ring

/-- The auxiliary function $z(X)$ is periodic with period $b$. -/
@[simp, grind =]
theorem auxZOfX_periodic {a b : ℕ} (hb : b ≠ 0) (c X : ℝ) :
    auxZOfX a b c (X + (b : ℝ)) = auxZOfX a b c X := by
  rw [auxZOfX_def, auxZOfX_def, pseudologY_add_b hb]
  have h1 : pseudologInv (X + (b : ℝ)) = (2 : ℝ) ^ (b : ℤ) * pseudologInv X := by
    simpa using pseudologInv_add_int X (b : ℤ)
  have h2 : pseudologInv (pseudologY a b c X - (a : ℝ)) =
      (2 : ℝ) ^ (-(a : ℤ)) * pseudologInv (pseudologY a b c X) := by
    have hsub : pseudologY a b c X - (a : ℝ) = pseudologY a b c X + ((-(a : ℤ) : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hsub, pseudologInv_add_int]
  rw [h1, h2, mul_pow, mul_pow]
  have hcancel : ((2 : ℝ) ^ (b : ℤ)) ^ a * ((2 : ℝ) ^ (-(a : ℤ))) ^ b = 1 := by
    rw [← zpow_natCast ((2 : ℝ) ^ (b : ℤ)), ← zpow_natCast ((2 : ℝ) ^ (-(a : ℤ))),
      ← zpow_mul, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : (b : ℤ) * (a : ℤ) + -(a : ℤ) * (b : ℤ) = 0 := by ring
    rw [hexp, zpow_zero]
  calc ((2 : ℝ) ^ (b : ℤ)) ^ a * (pseudologInv X) ^ a *
          (((2 : ℝ) ^ (-(a : ℤ))) ^ b * (pseudologInv (pseudologY a b c X)) ^ b)
      = (((2 : ℝ) ^ (b : ℤ)) ^ a * ((2 : ℝ) ^ (-(a : ℤ))) ^ b) *
          ((pseudologInv X) ^ a * (pseudologInv (pseudologY a b c X)) ^ b) := by ring
    _ = (pseudologInv X) ^ a * (pseudologInv (pseudologY a b c X)) ^ b := by
        rw [hcancel, one_mul]

/-- The auxiliary function $z(X)$ is invariant under integer multiples of the period $b$. -/
@[simp, grind =]
theorem auxZOfX_add_int_mul {a b : ℕ} (hb : b ≠ 0) (c X : ℝ) (k : ℤ) :
    auxZOfX a b c (X + (k : ℝ) * (b : ℝ)) = auxZOfX a b c X := by
  induction k using Int.induction_on generalizing X with
  | zero => simp
  | succ n ih =>
    have h : X + (((n : ℤ) + 1 : ℤ) : ℝ) * (b : ℝ) =
        (X + ((n : ℤ) : ℝ) * (b : ℝ)) + (b : ℝ) := by
      push_cast
      ring
    rw [h, auxZOfX_periodic hb, ih]
  | pred n ih =>
    have h : X + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (b : ℝ) + (b : ℝ) =
        X + ((-(n : ℤ) : ℤ) : ℝ) * (b : ℝ) := by
      push_cast
      ring
    rw [← auxZOfX_periodic hb c (X + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (b : ℝ)), h, ih]

/-- By $b$-periodicity, the global range of `auxZOfX a b c` equals its image on $[0, b]$. -/
theorem range_auxZOfX_eq_image_Icc {a b : ℕ} (hb : 0 < b) (c : ℝ) :
    Set.range (auxZOfX a b c) = auxZOfX a b c '' Set.Icc 0 (b : ℝ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨X, rfl⟩
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    set q : ℤ := ⌊X / (b : ℝ)⌋
    set X₀ : ℝ := X - (q : ℝ) * (b : ℝ)
    refine ⟨X₀, ⟨?_, ?_⟩, ?_⟩
    · have hq : (q : ℝ) ≤ X / (b : ℝ) := Int.floor_le (X / (b : ℝ))
      have hmul : (q : ℝ) * (b : ℝ) ≤ X := (le_div_iff₀ hb_pos).mp hq
      linarith
    · have hq : X / (b : ℝ) < (q : ℝ) + 1 := Int.lt_floor_add_one (X / (b : ℝ))
      have hmul : X < ((q : ℝ) + 1) * (b : ℝ) := (div_lt_iff₀ hb_pos).mp hq
      linarith
    · have hX : X = X₀ + (q : ℝ) * (b : ℝ) := by simp [X₀]
      rw [hX, auxZOfX_add_int_mul hb.ne']
  · exact Set.image_subset_range _ _

/-- The image of $(0, \infty)$ under $z(x)$ equals the image of $[0, b]$ under `auxZOfX a b c`. -/
theorem image_auxZ_Ioi_eq_image_Icc {a b : ℕ} (hb : 0 < b) (c : ℝ) :
    auxZ a b c '' Set.Ioi 0 = auxZOfX a b c '' Set.Icc 0 (b : ℝ) := by
  rw [← range_auxZOfX_eq_image_Icc hb c]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨pseudolog x, (auxZ_eq_auxZOfX hx).symm⟩
  · rintro _ ⟨X, rfl⟩
    refine ⟨pseudologInv X, pseudologInv_pos X, ?_⟩
    rw [auxZ_eq_auxZOfX (pseudologInv_pos X), pseudolog_pseudologInv]

/-! ### Refined approximation and relative error -/

/-- The polynomial-refined FRGR approximation $\widetilde{y}(x) = y(x) p(z(x))$. -/
noncomputable def refinedApprox (a b : ℕ) (c : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ :=
  coarseApprox a b c x * p.eval (auxZ a b c x)

/-- The relative error $\widetilde{e}(x) = (f(x) - \widetilde{y}(x)) / f(x)$. -/
noncomputable def relError (a b : ℕ) (c : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ :=
  (targetPower a b x - refinedApprox a b c p x) / targetPower a b x

lemma refinedApprox_def (a b : ℕ) (c : ℝ) (p : ℝ[X]) (x : ℝ) :
    refinedApprox a b c p x = coarseApprox a b c x * p.eval (auxZ a b c x) := rfl

lemma relError_def (a b : ℕ) (c : ℝ) (p : ℝ[X]) (x : ℝ) :
    relError a b c p x = (targetPower a b x - refinedApprox a b c p x) / targetPower a b x := rfl

/-- The exact scaling factor $g(x) = f(x) / y(x)$ satisfies $g(x) = z(x)^{-1/b}$. -/
theorem targetPower_div_coarseApprox {a b : ℕ} (hb : 0 < b) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    targetPower a b x / coarseApprox a b c x = (auxZ a b c x) ^ (-(1 / (b : ℝ))) := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hy_pos : 0 < coarseApprox a b c x := coarseApprox_pos a b c x
  rw [targetPower_def, auxZ_def,
    Real.mul_rpow (pow_nonneg hx.le a) (pow_nonneg hy_pos.le b),
    ← Real.rpow_natCast x a, ← Real.rpow_natCast (coarseApprox a b c x) b,
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hy_pos.le]
  have ha_eq : (a : ℝ) * -(1 / (b : ℝ)) = -((a : ℝ) / (b : ℝ)) := by ring
  have hb_eq : (b : ℝ) * -(1 / (b : ℝ)) = -1 := by field_simp [hb_ne]
  rw [ha_eq, hb_eq, Real.rpow_neg_one, div_eq_mul_inv]

/-- The relative error satisfies $\widetilde{e}(x) = 1 - z(x)^{1/b} p(z(x))$. -/
theorem relError_eq_one_sub {a b : ℕ} (hb : 0 < b) (c : ℝ) (p : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    relError a b c p x = 1 - (auxZ a b c x) ^ (1 / (b : ℝ)) * p.eval (auxZ a b c x) := by
  have hf_pos : 0 < targetPower a b x := Real.rpow_pos_of_pos hx _
  have hy_pos : 0 < coarseApprox a b c x := coarseApprox_pos a b c x
  have hz_pos : 0 < auxZ a b c x := auxZ_pos hx
  have hg : targetPower a b x / coarseApprox a b c x = (auxZ a b c x) ^ (-(1 / (b : ℝ))) :=
    targetPower_div_coarseApprox hb c hx
  have hinv : coarseApprox a b c x / targetPower a b x = (auxZ a b c x) ^ (1 / (b : ℝ)) := by
    rw [← inv_div, hg, ← Real.rpow_neg hz_pos.le, neg_neg]
  rw [relError_def, refinedApprox_def, sub_div, div_self hf_pos.ne', mul_div_right_comm, hinv]

/-- The relative error of $\widetilde{y}(x)$ equals the relative error of approximating
$z^{-1/b}$ by $p(z)$ at $z = z(x)$. -/
theorem relError_eq_rpow_relError {a b : ℕ} (hb : 0 < b) (c : ℝ) (p : ℝ[X])
    {x : ℝ} (hx : 0 < x) :
    relError a b c p x =
      ((auxZ a b c x) ^ (-(1 / (b : ℝ))) - p.eval (auxZ a b c x)) /
        (auxZ a b c x) ^ (-(1 / (b : ℝ))) := by
  have hz_pos : 0 < auxZ a b c x := auxZ_pos hx
  have hg_pos : 0 < (auxZ a b c x) ^ (-(1 / (b : ℝ))) := Real.rpow_pos_of_pos hz_pos _
  rw [relError_eq_one_sub hb c p hx, sub_div, div_self hg_pos.ne',
    Real.rpow_neg hz_pos.le, div_inv_eq_mul, mul_comm]

/-! ### Magic constant transformation and shift-by-$b$ scaling -/

/-- The real-valued model $I(x) = 2^{k_{\mathrm{mant}}} (L(x) + k_{\mathrm{bias}})$ of
reinterpreting a positive floating-point number's bit pattern as an integer. -/
noncomputable def bitInterpInt (kMant kBias : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ kMant * (pseudolog x + (kBias : ℝ))

/-- The real-valued model $F(X') = L^{-1}(2^{-k_{\mathrm{mant}}} X' - k_{\mathrm{bias}})$ of
reinterpreting an integer bit pattern as a floating-point number. -/
noncomputable def bitInterpFloat (kMant kBias : ℕ) (X' : ℝ) : ℝ :=
  pseudologInv ((2 : ℝ) ^ (-(kMant : ℤ)) * X' - (kBias : ℝ))

/-- The magic constant $C = (2^{k_{\mathrm{mant}}} / b) (c + k_{\mathrm{bias}} (a + b))$
corresponding to the pseudolog offset $c$. -/
noncomputable def magicConstant (a b kMant kBias : ℕ) (c : ℝ) : ℝ :=
  (2 : ℝ) ^ kMant / (b : ℝ) * (c + (kBias : ℝ) * ((a + b : ℕ) : ℝ))

lemma bitInterpInt_def (kMant kBias : ℕ) (x : ℝ) :
    bitInterpInt kMant kBias x = (2 : ℝ) ^ kMant * (pseudolog x + (kBias : ℝ)) := rfl

lemma bitInterpFloat_def (kMant kBias : ℕ) (X' : ℝ) :
    bitInterpFloat kMant kBias X' =
      pseudologInv ((2 : ℝ) ^ (-(kMant : ℤ)) * X' - (kBias : ℝ)) := rfl

lemma magicConstant_def (a b kMant kBias : ℕ) (c : ℝ) :
    magicConstant a b kMant kBias c =
      (2 : ℝ) ^ kMant / (b : ℝ) * (c + (kBias : ℝ) * ((a + b : ℕ) : ℝ)) := rfl

/-- Applying the integer-space magic-constant affine step and reinterpreting back to floating
point reproduces the exact FRGR coarse approximation. -/
theorem bitInterpFloat_magicConstant_eq_coarseApprox {a b kMant kBias : ℕ} (hb : b ≠ 0)
    (c x : ℝ) :
    bitInterpFloat kMant kBias
        (magicConstant a b kMant kBias c - (a : ℝ) / (b : ℝ) * bitInterpInt kMant kBias x) =
      coarseApprox a b c x := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hpow : (2 : ℝ) ^ (-(kMant : ℤ)) * (2 : ℝ) ^ kMant = 1 := by
    rw [← zpow_natCast (2 : ℝ) kMant, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      neg_add_cancel, zpow_zero]
  rw [bitInterpFloat_def, magicConstant_def, bitInterpInt_def, coarseApprox_def, pseudologY_def]
  congr 1
  have h1 : (2 : ℝ) ^ (-(kMant : ℤ)) *
      ((2 : ℝ) ^ kMant / (b : ℝ) * (c + (kBias : ℝ) * ((a + b : ℕ) : ℝ)) -
        (a : ℝ) / (b : ℝ) * ((2 : ℝ) ^ kMant * (pseudolog x + (kBias : ℝ)))) =
      ((2 : ℝ) ^ (-(kMant : ℤ)) * (2 : ℝ) ^ kMant) *
        ((c + (kBias : ℝ) * ((a + b : ℕ) : ℝ)) / (b : ℝ) -
          (a : ℝ) / (b : ℝ) * (pseudolog x + (kBias : ℝ))) := by
    ring
  rw [h1, hpow, one_mul]
  push_cast
  field_simp [hb']
  ring

/-- The magic constant $C$ is uniquely determined by requiring the bit-reinterpreted coarse
approximation to agree with `coarseApprox a b c x` at any point $x$. -/
theorem eq_magicConstant_of_bitInterpFloat_eq {a b kMant kBias : ℕ} (hb : b ≠ 0) {c C x : ℝ}
    (h : bitInterpFloat kMant kBias
        (C - (a : ℝ) / (b : ℝ) * bitInterpInt kMant kBias x) = coarseApprox a b c x) :
    C = magicConstant a b kMant kBias c := by
  have hlin : bitInterpFloat kMant kBias
      (C - (a : ℝ) / (b : ℝ) * bitInterpInt kMant kBias x) =
      bitInterpFloat kMant kBias
        (magicConstant a b kMant kBias c - (a : ℝ) / (b : ℝ) * bitInterpInt kMant kBias x) := by
    rw [h, bitInterpFloat_magicConstant_eq_coarseApprox hb]
  have harg : (2 : ℝ) ^ (-(kMant : ℤ)) *
        (C - (a : ℝ) / (b : ℝ) * bitInterpInt kMant kBias x) - (kBias : ℝ) =
      (2 : ℝ) ^ (-(kMant : ℤ)) *
        (magicConstant a b kMant kBias c - (a : ℝ) / (b : ℝ) * bitInterpInt kMant kBias x) -
        (kBias : ℝ) := by
    exact strictMono_pseudologInv.injective hlin
  have hpow_ne : (2 : ℝ) ^ (-(kMant : ℤ)) ≠ 0 := by positivity
  have hsub : C - (a : ℝ) / (b : ℝ) * bitInterpInt kMant kBias x =
      magicConstant a b kMant kBias c - (a : ℝ) / (b : ℝ) * bitInterpInt kMant kBias x :=
    mul_left_cancel₀ hpow_ne (sub_left_inj.mp harg)
  linarith

/-- For IEEE 754 single precision ($k_{\mathrm{mant}} = 23$, $k_{\mathrm{bias}} = 127$) and
FRSR ($a = 1$, $b = 2$, $c = -1/2$), the magic constant is $2^{21} \cdot 761$. -/
theorem magicConstant_frsr_ieee754 :
    magicConstant 1 2 23 127 (-1 / 2) = ((2 ^ 21 * 761 : ℕ) : ℝ) := by
  rw [magicConstant_def]
  norm_num

/-- In hexadecimal, $2^{21} \cdot 761 = \mathrm{0x5F200000}$. -/
theorem frsr_ieee754_hex : 2 ^ 21 * 761 = 0x5F200000 := by
  norm_num

/-- Increasing the pseudolog offset $c$ by $b$ doubles the coarse approximation. -/
theorem coarseApprox_add_b {a b : ℕ} (hb : b ≠ 0) (c x : ℝ) :
    coarseApprox a b (c + (b : ℝ)) x = 2 * coarseApprox a b c x := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  rw [coarseApprox_def, coarseApprox_def, pseudologY_def, pseudologY_def]
  have harg : (c + (b : ℝ) - (a : ℝ) * pseudolog x) / (b : ℝ) =
      (c - (a : ℝ) * pseudolog x) / (b : ℝ) + ((1 : ℤ) : ℝ) := by
    push_cast
    field_simp [hb']
    ring
  rw [harg, pseudologInv_add_int, zpow_one]

/-- Increasing the pseudolog offset $c$ by $b$ scales the auxiliary variable $z$ by $2^b$. -/
theorem auxZ_add_b {a b : ℕ} (hb : b ≠ 0) (c x : ℝ) :
    auxZ a b (c + (b : ℝ)) x = (2 : ℝ) ^ b * auxZ a b c x := by
  rw [auxZ_def, auxZ_def, coarseApprox_add_b hb, mul_pow]
  ring

end

end Papers.arxiv_2307_15600
