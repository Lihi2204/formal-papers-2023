/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Esmaily, Dongjie Jia,
   "Stabilized finite element methods for the time-spectral convection-diffusion equation",
   arXiv:2305.12038 (v4), https://arxiv.org/abs/2305.12038v4. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Complex.Sqrt

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Appendix D (Convective Limit): Exact Frequency and Convective Asymptotics of $\hat{\omega}$

This module formalizes the exact 1D nodally-exact frequency $\hat{\omega}_{\rm exact}$, the
complex exponent $\gamma = \sqrt{\alpha^2 + 6i\beta}$, and their convective-limit ($\alpha \to
+\infty$) asymptotic expansions (–) from Appendix D
of Esmaily and Jia (`arXiv:2305.12038v4`).

## Main declarations

* Exact frequency and exponent: `asympGamma`, `asympGamma_def`, `asympOmegaHatExact`,
  `asympOmegaHatExact_def`, `asympGamma_sq`, `asympGamma_re_nonneg`, `asympGamma_zero_zero`,
  `asympGamma_zero_left`, `asympOmegaHatExact_zero_freq`, `asympOmegaHatExact_zero_alpha`,
  `asympOmegaHatExact_zero_beta`.
* Convective limit (`C1`–`C3`): `asympGamma_asymptotic_atTop`, `cosh_asympGamma_asymptotic_atTop`,
  `asympOmegaHatExact_asymptotic_atTop_order3`, `asympOmegaHatExact_asymptotic_atTop`.

## Source correspondence

* `main.tex` (`arXiv:2305.12038v4`, Appendix D):
  * , , –:
    `asympGamma`, `asympOmegaHatExact`, `asympGamma_asymptotic_atTop`,
    `cosh_asympGamma_asymptotic_atTop`, `asympOmegaHatExact_asymptotic_atTop_order3`,
    `asympOmegaHatExact_asymptotic_atTop`.
-/

public section

noncomputable section

open Asymptotics Filter

namespace Papers.arxiv_2305_12038

/-! ### 1. Exact Exponent and Frequency Definitions -/

section AppendixDConvective

/-- Complex exponent parameter $\gamma = \sqrt{\alpha^2 + 6 i \beta}$ (`gamma`). -/
def asympGamma (α β : ℝ) : ℂ :=
  Complex.sqrt ((α : ℂ) ^ 2 + 6 * Complex.I * (β : ℂ))

/-- Definitional unfolding of `asympGamma`. -/
theorem asympGamma_def (α β : ℝ) :
    asympGamma α β = Complex.sqrt ((α : ℂ) ^ 2 + 6 * Complex.I * (β : ℂ)) := by rfl

/-- Exact nodally-exact modified frequency $\hat{\omega}_{\rm exact}$ (`omegahe`). -/
def asympOmegaHatExact (ω α β : ℝ) : ℂ :=
  ((α : ℂ) / (Complex.I * (β : ℂ))) *
    ((Complex.cosh (asympGamma α β) - Complex.cosh (α : ℂ)) /
      (3 * Complex.sinh (α : ℂ))) * (ω : ℂ)

/-- Definitional unfolding of `asympOmegaHatExact`. -/
theorem asympOmegaHatExact_def (ω α β : ℝ) :
    asympOmegaHatExact ω α β =
      ((α : ℂ) / (Complex.I * (β : ℂ))) *
        ((Complex.cosh (asympGamma α β) - Complex.cosh (α : ℂ)) /
          (3 * Complex.sinh (α : ℂ))) * (ω : ℂ) := by rfl

/-- Squaring `asympGamma α β` recovers `α^2 + 6 i β`. -/
@[simp]
theorem asympGamma_sq (α β : ℝ) :
    asympGamma α β ^ 2 = (α : ℂ) ^ 2 + 6 * Complex.I * (β : ℂ) := by
  rw [asympGamma_def, Complex.sq_sqrt]

/-- Nonnegativity of `(asympGamma α β).re`. -/
theorem asympGamma_re_nonneg (α β : ℝ) : 0 ≤ (asympGamma α β).re := by
  rw [asympGamma_def]; exact Complex.sqrt_re_nonneg _

/-- `asympGamma` vanishes at `(0, 0)`. -/
theorem asympGamma_zero_zero : asympGamma 0 0 = 0 := by simp [asympGamma_def]

/-- Evaluation of `asympGamma` at `α = 0`. -/
@[simp] theorem asympGamma_zero_left (β : ℝ) :
    asympGamma 0 β = Complex.sqrt (6 * Complex.I * (β : ℂ)) := by simp [asympGamma_def]

/-- `asympOmegaHatExact` vanishes when `ω = 0`. -/
@[simp] theorem asympOmegaHatExact_zero_freq (α β : ℝ) : asympOmegaHatExact 0 α β = 0 := by
  simp [asympOmegaHatExact_def]

/-- `asympOmegaHatExact` evaluates to `0` at `α = 0` under Lean division totalization. -/
@[simp] theorem asympOmegaHatExact_zero_alpha (ω β : ℝ) : asympOmegaHatExact ω 0 β = 0 := by
  simp [asympOmegaHatExact_def]

/-- `asympOmegaHatExact` evaluates to `0` at `β = 0` under Lean division totalization. -/
@[simp] theorem asympOmegaHatExact_zero_beta (ω α : ℝ) : asympOmegaHatExact ω α 0 = 0 := by
  simp [asympOmegaHatExact_def]

/-! ### 2. Convective-Limit Asymptotics (`α → +∞`) -/

private lemma isBigO_zpow_atTop_of_le {m n : ℤ} (hmn : m ≤ n) :
    (fun α : ℝ ↦ α ^ m) =O[Filter.atTop] (fun α : ℝ ↦ α ^ n) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact zpow_le_zpow_right₀ hα hmn

private lemma isBigO_ofReal_div_pow_atTop (c : ℝ) (k : ℕ) :
    (fun α : ℝ ↦ ((c / α ^ k : ℝ) : ℂ)) =O[Filter.atTop] (fun α : ℝ ↦ α ^ (-(k : ℤ))) := by
  refine IsBigO.of_bound |c| ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hα_pos k),
    Real.norm_of_nonneg (by positivity), zpow_neg, zpow_natCast, div_eq_mul_inv]

private lemma isBigO_zpow_mul_atTop {f : ℝ → ℂ} {m n : ℤ}
    (h : f =O[Filter.atTop] (fun α : ℝ ↦ α ^ m * α ^ n)) :
    f =O[Filter.atTop] (fun α : ℝ ↦ α ^ (m + n)) := by
  refine h.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα
  rw [one_mul, ← zpow_add₀ (lt_of_lt_of_le zero_lt_one hα).ne']

private lemma isBigO_zpow_pow_complex_atTop {f : ℝ → ℂ} {m : ℤ} (k : ℕ)
    (h : f =O[Filter.atTop] (fun α : ℝ ↦ α ^ m)) :
    (fun α ↦ f α ^ k) =O[Filter.atTop] (fun α : ℝ ↦ α ^ (m * (k : ℤ))) := by
  refine (h.pow k).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with α _; rw [← zpow_natCast, ← zpow_mul]

private lemma exp_neg_two_mul_isBigO_zpow (n : ℤ) :
    (fun α : ℝ ↦ Real.exp (-2 * α)) =O[Filter.atTop] (fun α : ℝ ↦ α ^ n) := by
  refine (isLittleO_exp_neg_mul_rpow_atTop (show (0 : ℝ) < 2 by norm_num) (n : ℝ)).isBigO.congr'
    ?_ ?_
  · filter_upwards with α; simp [neg_mul]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α _; exact Real.rpow_intCast α n

private lemma cexp_neg_two_mul (α : ℝ) :
    Complex.exp (-2 * (α : ℂ)) = ((Real.exp (-2 * α) : ℝ) : ℂ) := by
  rw [show -2 * (α : ℂ) = ((-2 * α : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]

/-- Convective asymptotic expansion of $\gamma$ (`C1`):
`γ = α + 3 i (β / α) + 9 β² / (2 α³) + O(α⁻⁵)` as `α → +∞`. -/
theorem asympGamma_asymptotic_atTop (β : ℝ) :
    (fun α : ℝ ↦ asympGamma α β - ((α : ℂ) + 3 * Complex.I * ((β / α : ℝ) : ℂ) +
      ((9 * β ^ 2 / (2 * α ^ 3) : ℝ) : ℂ))) =O[Filter.atTop] (fun α : ℝ ↦ α ^ (-5 : ℤ)) := by
  refine IsBigO.of_bound (27 * |β| ^ 3 + 81 * β ^ 4 / 4) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  set s : ℂ := (α : ℂ) + 3 * Complex.I * ((β / α : ℝ) : ℂ) +
    ((9 * β ^ 2 / (2 * α ^ 3) : ℝ) : ℂ)
  have hs_re : α ≤ s.re := by
    have hre : s.re = α + 9 * β ^ 2 / (2 * α ^ 3) := by dsimp [s]; simp [Complex.mul_re]
    rw [hre]; linarith [show 0 ≤ 9 * β ^ 2 / (2 * α ^ 3) by positivity]
  have hsum_norm : α ≤ ‖asympGamma α β + s‖ := by
    have hre : α ≤ (asympGamma α β + s).re := by
      rw [Complex.add_re]; linarith [asympGamma_re_nonneg α β, hs_re]
    exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hsum_ne : asympGamma α β + s ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hsum_norm; linarith
  have hdiff_sq : asympGamma α β ^ 2 - s ^ 2 =
      -(27 * Complex.I * (β : ℂ) ^ 3 / (α : ℂ) ^ 4 +
        81 * (β : ℂ) ^ 4 / (4 * (α : ℂ) ^ 6)) := by
    rw [asympGamma_sq]; dsimp [s]; push_cast; field_simp [hα_ne]; ring_nf; rw [Complex.I_sq]; ring
  have hfac : asympGamma α β - s = (asympGamma α β ^ 2 - s ^ 2) / (asympGamma α β + s) := by
    field_simp [hsum_ne]; ring
  have hz4 : α ^ (-4 : ℤ) = (α ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have hz6 : α ^ (-6 : ℤ) = (α ^ 6)⁻¹ := by rw [zpow_neg]; norm_cast
  have h1 : ‖27 * Complex.I * (β : ℂ) ^ 3 / (α : ℂ) ^ 4‖ = 27 * |β| ^ 3 * α ^ (-4 : ℤ) := by
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat,
      Real.norm_eq_abs, mul_one, abs_of_pos hα_pos, hz4]; ring
  have h2 : ‖81 * (β : ℂ) ^ 4 / (4 * (α : ℂ) ^ 6)‖ = 81 * β ^ 4 / 4 * α ^ (-6 : ℤ) := by
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs, abs_of_pos hα_pos, hz6,
      show |β| ^ 4 = β ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    ring
  have h64 : α ^ (-6 : ℤ) ≤ α ^ (-4 : ℤ) := zpow_le_zpow_right₀ hα (by norm_num : (-6 : ℤ) ≤ -4)
  have hsq_bound : ‖asympGamma α β ^ 2 - s ^ 2‖ ≤
      (27 * |β| ^ 3 + 81 * β ^ 4 / 4) * α ^ (-4 : ℤ) := by
    rw [hdiff_sq, norm_neg]
    have htri := norm_add_le (27 * Complex.I * (β : ℂ) ^ 3 / (α : ℂ) ^ 4)
      (81 * (β : ℂ) ^ 4 / (4 * (α : ℂ) ^ 6))
    have hm : 81 * β ^ 4 / 4 * α ^ (-6 : ℤ) ≤ 81 * β ^ 4 / 4 * α ^ (-4 : ℤ) :=
      mul_le_mul_of_nonneg_left h64 (by positivity)
    linarith
  rw [hfac, norm_div, Real.norm_of_nonneg (by positivity)]
  calc
    ‖asympGamma α β ^ 2 - s ^ 2‖ / ‖asympGamma α β + s‖
      ≤ ((27 * |β| ^ 3 + 81 * β ^ 4 / 4) * α ^ (-4 : ℤ)) / α :=
        div_le_div₀ (by positivity) hsq_bound hα_pos hsum_norm
    _ = (27 * |β| ^ 3 + 81 * β ^ 4 / 4) * α ^ (-5 : ℤ) := by
        rw [show (-5 : ℤ) = (-4 : ℤ) + (-1 : ℤ) by norm_num, zpow_add₀ hα_pos.ne',
          zpow_neg_one, ← div_eq_mul_inv]; ring

/-- Convective asymptotic expansion of $\cosh\gamma$ (`C2`) as `α → +∞`. -/
theorem cosh_asympGamma_asymptotic_atTop (β : ℝ) :
    (fun α : ℝ ↦ Complex.cosh (asympGamma α β) -
      (1 / 2 : ℂ) * Complex.exp (α : ℂ) *
        (1 + 3 * Complex.I * ((β / α : ℝ) : ℂ) - ((9 * β ^ 2 / (2 * α ^ 2) : ℝ) : ℂ) -
          Complex.I * ((9 * β ^ 3 / (2 * α ^ 3) : ℝ) : ℂ) +
          ((9 * β ^ 2 / (2 * α ^ 3) : ℝ) : ℂ))) =O[Filter.atTop]
      (fun α : ℝ ↦ Real.exp α * α ^ (-4 : ℤ)) := by
  let u : ℝ → ℂ := fun α ↦ 3 * Complex.I * ((β / α : ℝ) : ℂ)
  let v : ℝ → ℂ := fun α ↦ ((9 * β ^ 2 / (2 * α ^ 3) : ℝ) : ℂ)
  let s : ℝ → ℂ := fun α ↦ (α : ℂ) + u α + v α
  let r : ℝ → ℂ := fun α ↦ asympGamma α β - s α
  let δ : ℝ → ℂ := fun α ↦ asympGamma α β - (α : ℂ)
  let vr : ℝ → ℂ := fun α ↦ v α + r α
  have hr : r =O[Filter.atTop] (fun α : ℝ ↦ α ^ (-5 : ℤ)) := asympGamma_asymptotic_atTop β
  have hu : u =O[Filter.atTop] (fun α : ℝ ↦ α ^ (-1 : ℤ)) :=
    ((isBigO_ofReal_div_pow_atTop β 1).const_mul_left (3 * Complex.I)).congr'
      (Eventually.of_forall fun α ↦ by simp [u, mul_assoc]) EventuallyEq.rfl
  have hv : v =O[Filter.atTop] (fun α : ℝ ↦ α ^ (-3 : ℤ)) :=
    (isBigO_ofReal_div_pow_atTop (9 * β ^ 2 / 2) 3).congr'
      (Eventually.of_forall fun α ↦ by simp [v, div_div, mul_comm]) EventuallyEq.rfl
  have hvr : vr =O[Filter.atTop] (fun α : ℝ ↦ α ^ (-3 : ℤ)) :=
    hv.add (hr.trans (isBigO_zpow_atTop_of_le (by norm_num : (-5 : ℤ) ≤ -3)))
  have hδ : δ =O[Filter.atTop] (fun α : ℝ ↦ α ^ (-1 : ℤ)) :=
    (hu.add (hvr.trans (isBigO_zpow_atTop_of_le (by norm_num : (-3 : ℤ) ≤ -1)))).congr'
      (Eventually.of_forall fun α ↦ by dsimp [δ, vr, r, s]; ring) EventuallyEq.rfl
  have hδ_le_one : ∀ᶠ α in Filter.atTop, ‖δ α‖ ≤ 1 :=
    (hδ.trans_tendsto (by simpa [zpow_neg_one] using tendsto_inv_atTop_zero)).norm.eventually
      (Iic_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))
  have hexp_rem : (fun α : ℝ ↦ Complex.exp (δ α) -
      (1 + δ α + δ α ^ 2 / 2 + δ α ^ 3 / 6)) =O[Filter.atTop] (fun α : ℝ ↦ α ^ (-4 : ℤ)) := by
    have h4 : (fun α : ℝ ↦ Complex.exp (δ α) -
        (1 + δ α + δ α ^ 2 / 2 + δ α ^ 3 / 6)) =O[Filter.atTop] (fun α : ℝ ↦ ‖δ α‖ ^ 4) := by
      refine IsBigO.of_bound (5 / 96 : ℝ) ?_
      filter_upwards [hδ_le_one] with α hα1
      have hb := Complex.exp_bound hα1 (n := 4) (by decide)
      have hsum : ∑ m ∈ Finset.range 4, δ α ^ m / (m.factorial : ℂ) =
          1 + δ α + δ α ^ 2 / 2 + δ α ^ 3 / 6 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      rw [hsum] at hb; rw [Real.norm_of_nonneg (by positivity)]
      exact hb.trans_eq (by norm_num [Nat.factorial]; ring)
    exact h4.trans ((hδ.norm_left.pow 4).congr' EventuallyEq.rfl
      (Eventually.of_forall fun α ↦ by simp))
  have h_uvr : (fun α ↦ u α * vr α) =O[Filter.atTop] (fun α : ℝ ↦ α ^ (-4 : ℤ)) :=
    isBigO_zpow_mul_atTop (hu.mul hvr)
  have h_vr2 : (fun α ↦ vr α ^ 2 / 2) =O[Filter.atTop] (fun α : ℝ ↦ α ^ (-4 : ℤ)) :=
    (((isBigO_zpow_pow_complex_atTop 2 hvr).const_mul_left (1 / 2 : ℂ)).congr'
      (Eventually.of_forall fun α ↦ by ring)
      (Eventually.of_forall fun α ↦ by congr 1)).trans (isBigO_zpow_atTop_of_le (by norm_num))
  have h_u2vr : (fun α ↦ 3 * u α ^ 2 * vr α / 6) =O[Filter.atTop] (fun α : ℝ ↦ α ^ (-4 : ℤ)) :=
    ((isBigO_zpow_mul_atTop (((isBigO_zpow_pow_complex_atTop 2 hu).const_mul_left (3 : ℂ)).mul hvr)
      |>.const_mul_left (1 / 6 : ℂ)).congr'
      (Eventually.of_forall fun α ↦ by ring)
      (Eventually.of_forall fun α ↦ by congr 1)).trans (isBigO_zpow_atTop_of_le (by norm_num))
  have h_uvr2 : (fun α ↦ 3 * u α * vr α ^ 2 / 6) =O[Filter.atTop] (fun α : ℝ ↦ α ^ (-4 : ℤ)) :=
    ((isBigO_zpow_mul_atTop ((hu.const_mul_left (3 : ℂ)).mul (isBigO_zpow_pow_complex_atTop 2 hvr))
      |>.const_mul_left (1 / 6 : ℂ)).congr'
      (Eventually.of_forall fun α ↦ by ring)
      (Eventually.of_forall fun α ↦ by congr 1)).trans (isBigO_zpow_atTop_of_le (by norm_num))
  have h_vr3 : (fun α ↦ vr α ^ 3 / 6) =O[Filter.atTop] (fun α : ℝ ↦ α ^ (-4 : ℤ)) :=
    (((isBigO_zpow_pow_complex_atTop 3 hvr).const_mul_left (1 / 6 : ℂ)).congr'
      (Eventually.of_forall fun α ↦ by ring)
      (Eventually.of_forall fun α ↦ by congr 1)).trans (isBigO_zpow_atTop_of_le (by norm_num))
  have h_pos_branch : (fun α : ℝ ↦ Complex.exp (δ α) -
      (1 + 3 * Complex.I * ((β / α : ℝ) : ℂ) - ((9 * β ^ 2 / (2 * α ^ 2) : ℝ) : ℂ) -
        Complex.I * ((9 * β ^ 3 / (2 * α ^ 3) : ℝ) : ℂ) +
        ((9 * β ^ 2 / (2 * α ^ 3) : ℝ) : ℂ))) =O[Filter.atTop]
      (fun α : ℝ ↦ α ^ (-4 : ℤ)) := by
    have hpoly := ((((h_uvr.add h_vr2).add h_u2vr).add h_uvr2).add h_vr3).add
      (hr.trans (isBigO_zpow_atTop_of_le (by norm_num : (-5 : ℤ) ≤ -4)))
    refine (hexp_rem.add hpoly).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one hα).ne'
    have h_u2 : u α ^ 2 / 2 = -((9 * β ^ 2 / (2 * α ^ 2) : ℝ) : ℂ) := by
      dsimp [u]; push_cast; field_simp [hα_ne]; ring_nf; rw [Complex.I_sq]; ring
    have h_u3 : u α ^ 3 / 6 = -(Complex.I * ((9 * β ^ 3 / (2 * α ^ 3) : ℝ) : ℂ)) := by
      dsimp [u]; push_cast; field_simp [hα_ne]; ring_nf; rw [Complex.I_sq]; ring
    have hδ_split : δ α = u α + vr α := by dsimp [δ, vr, r, s]; ring
    have hvr_r : vr α - r α = v α := by dsimp [vr]; ring
    rw [hδ_split]
    linear_combination -h_u2 - h_u3 - hvr_r
  have h_neg_branch : (fun α : ℝ ↦ Complex.exp (-(asympGamma α β))) =O[Filter.atTop]
      (fun α : ℝ ↦ Real.exp α * α ^ (-4 : ℤ)) := by
    have h_exp_δ : (fun α : ℝ ↦ Complex.exp (-(δ α))) =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine IsBigO.of_bound (Real.exp 1) ?_
      filter_upwards [hδ_le_one] with α hα1
      rw [norm_one, mul_one, Complex.norm_exp]
      exact Real.exp_le_exp.mpr
        (((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (by simpa [norm_neg] using hα1))
    obtain ⟨Cm, hCm⟩ := ((isBigO_refl (fun α : ℝ ↦ Real.exp α) Filter.atTop).mul
      (exp_neg_two_mul_isBigO_zpow (-4))).bound
    have h_exp_neg_α : (fun α : ℝ ↦ Complex.exp (-(α : ℂ))) =O[Filter.atTop]
        (fun α : ℝ ↦ Real.exp α * α ^ (-4 : ℤ)) := by
      refine IsBigO.of_bound Cm ?_
      filter_upwards [hCm] with α hCm_α
      rw [show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hlhs : ‖Real.exp α * Real.exp (-2 * α)‖ = Real.exp (-α) := by
        rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add]; congr 1; ring
      rwa [hlhs] at hCm_α
    refine (h_exp_neg_α.mul h_exp_δ).congr' ?_ (Eventually.of_forall fun α ↦ by ring)
    filter_upwards with α
    rw [← Complex.exp_add, show -(α : ℂ) + -(δ α) = -(asympGamma α β) by dsimp [δ]; ring]
  have hpre : (fun α : ℝ ↦ (1 / 2 : ℂ) * Complex.exp (α : ℂ)) =O[Filter.atTop]
      (fun α : ℝ ↦ Real.exp α) :=
    IsBigO.of_bound (1 / 2 : ℝ) (Eventually.of_forall fun α ↦ by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, ← Complex.ofReal_exp,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos α).le])
  refine ((hpre.mul h_pos_branch).add (h_neg_branch.const_mul_left (1 / 2 : ℂ))).congr' ?_
    EventuallyEq.rfl
  filter_upwards with α
  have hcosh_γ : Complex.cosh (asympGamma α β) =
      (Complex.exp (asympGamma α β) + Complex.exp (-(asympGamma α β))) / 2 := by
    linear_combination (Complex.two_cosh (asympGamma α β)) / 2
  rw [hcosh_γ, show asympGamma α β = (α : ℂ) + δ α by dsimp [δ]; ring, Complex.exp_add]; ring

/-- Refined convective asymptotic expansion of `asympOmegaHatExact` retaining
`- 3 i β / (2 α²)` with `O(α⁻³)` remainder (`C3` refinement, line 1286). -/
theorem asympOmegaHatExact_asymptotic_atTop_order3 (ω : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    (fun α : ℝ ↦ asympOmegaHatExact ω α β -
      (1 + 3 * Complex.I * ((β / (2 * α) : ℝ) : ℂ) - ((3 * β ^ 2 / (2 * α ^ 2) : ℝ) : ℂ) -
        3 * Complex.I * ((β / (2 * α ^ 2) : ℝ) : ℂ)) * (ω : ℂ)) =O[Filter.atTop]
      (fun α : ℝ ↦ α ^ (-3 : ℤ)) := by
  let P_num : ℝ → ℂ := fun α ↦ 3 * Complex.I * ((β / α : ℝ) : ℂ) -
    ((9 * β ^ 2 / (2 * α ^ 2) : ℝ) : ℂ) -
    Complex.I * ((9 * β ^ 3 / (2 * α ^ 3) : ℝ) : ℂ) +
    ((9 * β ^ 2 / (2 * α ^ 3) : ℝ) : ℂ)
  let N : ℝ → ℂ := fun α ↦ 2 * Complex.exp (-(α : ℂ)) *
    (Complex.cosh (asympGamma α β) - Complex.cosh (α : ℂ))
  have h_cosh_α : (fun α : ℝ ↦ Complex.cosh (α : ℂ) - (1 / 2 : ℂ) * Complex.exp (α : ℂ)) =O[
      Filter.atTop] (fun α : ℝ ↦ Real.exp α * α ^ (-4 : ℤ)) := by
    obtain ⟨Cm, hCm⟩ := ((isBigO_refl (fun α : ℝ ↦ Real.exp α) Filter.atTop).mul
      ((exp_neg_two_mul_isBigO_zpow (-4)).const_mul_left (1 / 2 : ℝ))).bound
    refine IsBigO.of_bound Cm ?_
    filter_upwards [hCm] with α hCm_α
    have hcosh : Complex.cosh (α : ℂ) = (Complex.exp (α : ℂ) + Complex.exp (-(α : ℂ))) / 2 := by
      linear_combination (Complex.two_cosh (α : ℂ)) / 2
    have hdiff_c : Complex.cosh (α : ℂ) - (1 / 2 : ℂ) * Complex.exp (α : ℂ) =
        ((Real.exp (-α) / 2 : ℝ) : ℂ) := by
      rw [hcosh, show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
        ← Complex.ofReal_exp]; push_cast; ring
    rw [hdiff_c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hlhs : ‖Real.exp α * (1 / 2 * Real.exp (-2 * α))‖ = Real.exp (-α) / 2 := by
      rw [Real.norm_of_nonneg (by positivity), mul_left_comm, ← Real.exp_add,
        show α + -2 * α = -α by ring]; ring
    rwa [hlhs] at hCm_α
  have hC2' : (fun α : ℝ ↦ Complex.cosh (asympGamma α β) -
      (1 / 2 : ℂ) * Complex.exp (α : ℂ) * (1 + P_num α)) =O[Filter.atTop]
      (fun α : ℝ ↦ Real.exp α * α ^ (-4 : ℤ)) :=
    (cosh_asympGamma_asymptotic_atTop β).congr'
      (Eventually.of_forall fun α ↦ by dsimp [P_num]; ring) EventuallyEq.rfl
  have h_diff_cosh : (fun α : ℝ ↦ Complex.cosh (asympGamma α β) - Complex.cosh (α : ℂ) -
      (1 / 2 : ℂ) * Complex.exp (α : ℂ) * P_num α) =O[Filter.atTop]
      (fun α : ℝ ↦ Real.exp α * α ^ (-4 : ℤ)) :=
    (hC2'.sub h_cosh_α).congr' (Eventually.of_forall fun α ↦ by ring) EventuallyEq.rfl
  have hmul_exp : (fun α : ℝ ↦ 2 * Complex.exp (-(α : ℂ))) =O[Filter.atTop]
      (fun α : ℝ ↦ (Real.exp α)⁻¹) :=
    IsBigO.of_bound 2 (Eventually.of_forall fun α ↦ by
      rw [norm_mul, Complex.norm_ofNat, show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.exp_neg, Real.norm_of_nonneg (inv_nonneg.mpr (Real.exp_pos α).le)])
  have hN_sub : (fun α : ℝ ↦ N α - P_num α) =O[Filter.atTop] (fun α : ℝ ↦ α ^ (-4 : ℤ)) := by
    refine (hmul_exp.mul h_diff_cosh).congr' ?_ ?_
    · filter_upwards with α
      have h_exp_prod : 2 * Complex.exp (-(α : ℂ)) * ((1 / 2 : ℂ) * Complex.exp (α : ℂ)) = 1 := by
        rw [mul_assoc, mul_left_comm (Complex.exp (-(α : ℂ))), ← Complex.exp_add, neg_add_cancel,
          Complex.exp_zero, mul_one]; norm_num
      dsimp [N]; linear_combination -P_num α * h_exp_prod
    · filter_upwards with α; rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos α).ne', one_mul]
  have hP_inv1 : P_num =O[Filter.atTop] (fun α : ℝ ↦ α ^ (-1 : ℤ)) := by
    have h1 : (fun α : ℝ ↦ 3 * Complex.I * ((β / α : ℝ) : ℂ)) =O[Filter.atTop]
        (fun α : ℝ ↦ α ^ (-1 : ℤ)) :=
      ((isBigO_ofReal_div_pow_atTop β 1).const_mul_left (3 * Complex.I)).congr'
        (Eventually.of_forall fun α ↦ by simp [mul_assoc]) EventuallyEq.rfl
    have h2 : (fun α : ℝ ↦ ((9 * β ^ 2 / (2 * α ^ 2) : ℝ) : ℂ)) =O[Filter.atTop]
        (fun α : ℝ ↦ α ^ (-1 : ℤ)) :=
      ((isBigO_ofReal_div_pow_atTop (9 * β ^ 2 / 2) 2).congr'
        (Eventually.of_forall fun α ↦ by simp [div_div, mul_comm]) EventuallyEq.rfl).trans
        (isBigO_zpow_atTop_of_le (by norm_num))
    have h3 : (fun α : ℝ ↦ Complex.I * ((9 * β ^ 3 / (2 * α ^ 3) : ℝ) : ℂ)) =O[Filter.atTop]
        (fun α : ℝ ↦ α ^ (-1 : ℤ)) :=
      (((isBigO_ofReal_div_pow_atTop (9 * β ^ 3 / 2) 3).const_mul_left Complex.I).congr'
        (Eventually.of_forall fun α ↦ by simp [div_div, mul_comm]) EventuallyEq.rfl).trans
        (isBigO_zpow_atTop_of_le (by norm_num))
    have h4 : (fun α : ℝ ↦ ((9 * β ^ 2 / (2 * α ^ 3) : ℝ) : ℂ)) =O[Filter.atTop]
        (fun α : ℝ ↦ α ^ (-1 : ℤ)) :=
      ((isBigO_ofReal_div_pow_atTop (9 * β ^ 2 / 2) 3).congr'
        (Eventually.of_forall fun α ↦ by simp [div_div, mul_comm]) EventuallyEq.rfl).trans
        (isBigO_zpow_atTop_of_le (by norm_num))
    exact ((h1.sub h2).sub h3).add h4
  have hN_inv1 : N =O[Filter.atTop] (fun α : ℝ ↦ α ^ (-1 : ℤ)) :=
    ((hN_sub.trans (isBigO_zpow_atTop_of_le (by norm_num : (-4 : ℤ) ≤ -1))).add hP_inv1).congr'
      (Eventually.of_forall fun α ↦ by ring) EventuallyEq.rfl
  have h_e2_div : (fun α : ℝ ↦ Complex.exp (-2 * (α : ℂ)) /
      (1 - Complex.exp (-2 * (α : ℂ)))) =O[Filter.atTop] (fun α : ℝ ↦ α ^ (-4 : ℤ)) := by
    obtain ⟨Ce, hCe⟩ := (exp_neg_two_mul_isBigO_zpow (-4)).bound
    refine IsBigO.of_bound (2 * Ce) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), hCe] with α hα hCe_α
    have he_lt : Real.exp (-2 * α) < 1 / 2 :=
      (Real.exp_le_exp.mpr (by linarith : -2 * α ≤ -1)).trans_lt Real.exp_neg_one_lt_half
    rw [cexp_neg_two_mul, show 1 - ((Real.exp (-2 * α) : ℝ) : ℂ) =
        ((1 - Real.exp (-2 * α) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.exp_pos _), abs_of_pos (by linarith)]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hCe_α
    calc Real.exp (-2 * α) / (1 - Real.exp (-2 * α))
        ≤ Real.exp (-2 * α) / (1 / 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by linarith)
      _ ≤ 2 * (Ce * ‖α ^ (-4 : ℤ)‖) := by linarith
      _ = 2 * Ce * ‖α ^ (-4 : ℤ)‖ := by ring
  have h_N_corr : (fun α : ℝ ↦ N α / (1 - Complex.exp (-2 * (α : ℂ))) - P_num α) =O[Filter.atTop]
      (fun α : ℝ ↦ α ^ (-4 : ℤ)) := by
    have h_tail := (isBigO_zpow_mul_atTop (hN_inv1.mul h_e2_div)).trans
      (isBigO_zpow_atTop_of_le (by norm_num : (-1 : ℤ) + -4 ≤ -4))
    refine (hN_sub.add h_tail).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα
    have he_lt : Real.exp (-2 * α) < 1 / 2 :=
      (Real.exp_le_exp.mpr (by linarith : -2 * α ≤ -1)).trans_lt Real.exp_neg_one_lt_half
    set E : ℂ := Complex.exp (-2 * (α : ℂ))
    have hden_ne : 1 - E ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      rw [show E = Complex.exp (-2 * (α : ℂ)) from rfl, cexp_neg_two_mul, Complex.sub_re,
        Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith
    field_simp [hden_ne]; ring
  have h_fac : (fun α : ℝ ↦ ((α : ℂ) * (ω : ℂ) / (3 * Complex.I * (β : ℂ)))) =O[Filter.atTop]
      (fun α : ℝ ↦ α ^ (1 : ℤ)) :=
    IsBigO.of_bound (|ω| / (3 * |β|)) (Eventually.mono (eventually_ge_atTop (1 : ℝ)) fun α hα ↦ by
      have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Complex.norm_I, mul_one, show ‖(3 : ℂ)‖ = 3 by norm_num,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hα_pos, zpow_one,
        Real.norm_of_nonneg hα_pos.le]
      exact le_of_eq (by ring))
  refine (isBigO_zpow_mul_atTop (h_fac.mul h_N_corr)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have he_lt : Real.exp (-2 * α) < 1 / 2 :=
    (Real.exp_le_exp.mpr (by linarith : -2 * α ≤ -1)).trans_lt Real.exp_neg_one_lt_half
  set E : ℂ := Complex.exp (-2 * (α : ℂ))
  have hden_ne : 1 - E ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    rw [show E = Complex.exp (-2 * (α : ℂ)) from rfl, cexp_neg_two_mul, Complex.sub_re,
      Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hsinh_eq : 3 * Complex.sinh (α : ℂ) = (3 / 2 : ℂ) * Complex.exp (α : ℂ) * (1 - E) := by
    have hs : Complex.sinh (α : ℂ) = (Complex.exp (α : ℂ) - Complex.exp (-(α : ℂ))) / 2 := by
      linear_combination (Complex.two_sinh (α : ℂ)) / 2
    have h_e2 : Complex.exp (-(α : ℂ)) = Complex.exp (α : ℂ) * E := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hs, h_e2]; ring
  have h_e : Complex.exp (α : ℂ) * Complex.exp (-(α : ℂ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h_exact_eq : asympOmegaHatExact ω α β =
      ((α : ℂ) * (ω : ℂ) / (3 * Complex.I * (β : ℂ))) * (N α / (1 - E)) := by
    rw [asympOmegaHatExact_def, hsinh_eq]; dsimp [N]
    have h_num : Complex.cosh (asympGamma α β) - Complex.cosh (α : ℂ) =
        Complex.exp (α : ℂ) * (Complex.exp (-(α : ℂ)) *
          (Complex.cosh (asympGamma α β) - Complex.cosh (α : ℂ))) := by
      rw [← mul_assoc, h_e, one_mul]
    rw [h_num]; field_simp [hden_ne, Complex.exp_ne_zero _, hβ_ne]; rw [h_e, one_mul]
  have h_main_eq : ((α : ℂ) * (ω : ℂ) / (3 * Complex.I * (β : ℂ))) * P_num α =
      (1 + 3 * Complex.I * ((β / (2 * α) : ℝ) : ℂ) - ((3 * β ^ 2 / (2 * α ^ 2) : ℝ) : ℂ) -
        3 * Complex.I * ((β / (2 * α ^ 2) : ℝ) : ℂ)) * (ω : ℂ) := by
    dsimp [P_num]; push_cast; field_simp [hα_ne, hβ_ne]; ring_nf; rw [Complex.I_sq]; ring
  rw [h_exact_eq, ← h_main_eq]; ring

/-- Convective asymptotic expansion of `asympOmegaHatExact` (`C3`):
`ω̂_exact = (1 + 3 i β / (2 α) - 3 β² / (2 α²)) ω + O(α⁻²)` as `α → +∞`. -/
theorem asympOmegaHatExact_asymptotic_atTop (ω : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    (fun α : ℝ ↦ asympOmegaHatExact ω α β -
      (1 + 3 * Complex.I * ((β / (2 * α) : ℝ) : ℂ) -
        ((3 * β ^ 2 / (2 * α ^ 2) : ℝ) : ℂ)) * (ω : ℂ)) =O[Filter.atTop]
      (fun α : ℝ ↦ α ^ (-2 : ℤ)) := by
  have h3 := (asympOmegaHatExact_asymptotic_atTop_order3 ω hβ).trans
    (isBigO_zpow_atTop_of_le (by norm_num : (-3 : ℤ) ≤ -2))
  have hdrop :
      (fun α : ℝ ↦ -(3 * Complex.I * ((β / (2 * α ^ 2) : ℝ) : ℂ) * (ω : ℂ))) =O[Filter.atTop]
        (fun α : ℝ ↦ α ^ (-2 : ℤ)) :=
    (((isBigO_ofReal_div_pow_atTop (β / 2) 2).const_mul_left
      (3 * Complex.I * (ω : ℂ))).neg_left).congr'
      (Eventually.of_forall fun α ↦ by push_cast; ring) EventuallyEq.rfl
  exact (h3.add hdrop).congr' (Eventually.of_forall fun α ↦ by ring) EventuallyEq.rfl

end AppendixDConvective

end Papers.arxiv_2305_12038

end
