/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Glendinning, S. John Hogan, Martin
   Homer, Mike R. Jeffrey, Robert Szalai, "Uncountably many cases of Filippov's sewed focus",
   arXiv:2306.09743v1, https://arxiv.org/abs/2306.09743v1, DOI:
   https://doi.org/10.1007/s00332-023-09910-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2306_09743.ArcUniqueness

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Papers.arxiv_2306_09743.ZeroSetRealization

/-!
# Finite-Time Approach to Filippov's Sewed Focus

Constructs `C^k_*` (`k ∈ ℕ ∪ {∞}`) sewed focuses whose local trajectories reach `(0, 0)` in finite
time (`thm_finitetime`), verifies exact return-map and total-time formulas for the
polynomial-Heaviside family Eq. (13), repairs the `C^∞_*` reviewer example
`repairedReviewerField`, and documents disproofs for Eq. (16).

## Main declarations

* `heaviside`, `powPot`, `sewedFocFiniteField`: the Heaviside function
  Eq. (12), piecewise polynomial potential, and generalized `C^{2p-2}_*` family
  Eq. (13) (`p ≥ 2`).
* `sewedFocFiniteField_two_eq`, `sewedFocFiniteField_isCkStarNearSigma`,
  `sewedFocFiniteField_isForwardSewedFocus`: exact match with Eq. (13) at `p = 2`,
  `C^{2p-2}_*` regularity near `Σ`, and forward sewed-focus verification.
* `sewedFocFiniteField_upperReturnMap`, `sewedFocFiniteField_lowerReturnMap`,
  `sewedFocFiniteField_totalTime`, `sewedFocFiniteField_reachesOrigin`: exact quadratic
  return maps Eq. (14), exact approach time Eq. (15), and finite-time
  approach on `ball 0 (1 / 2)` inside `ball 0 1`.
* `expNegSqLeft`, `reviewerPot`, `repairedReviewerField`: repaired `C^∞_*` example,
  smoothness proofs, branch formulas, and forward sewed-focus verification.
* `thm_finitetime`, `thm_finitetime_local`: for every `k : ℕ∞`, existence of a `C^k_*`
  sewed focus with finite-time approach to `(0, 0)` on a neighborhood of the origin.
* `printedReviewerQMinus`, `printedReviewerQMinus_not_continuousAt_zero`,
  `printedReviewerQPlus_branch_diverges`: disproofs of continuity at `0` for the printed
  Eq. (16) formulas.

## Source correspondence

* Section 3 (`thm:finitetime`, Eq. (12), Eq. (13), Eq. (14),
  Eq. (15), Eq. (16)) in
  `sewedfocusv6.tex` (`arXiv:2306.09743v1`).

## Formalization notes

* In Eq. (16), the third branch of `Q^+` prints `x < 0` in place of `x > 0`
  (and `|-(1 / x^2) exp(-1 / x)| → +∞` as `x → 0⁻`), and the `x < 0` branch of `Q^-` prints
  `exp(-1 / x)` instead of `exp(1 / x)`, making `Q^-` unbounded and discontinuous at `0`
  (`printedReviewerQMinus_not_continuousAt_zero`, `printedReviewerQPlus_branch_diverges`).
-/

@[expose] public section

open Filter Metric Polynomial Set Topology
open scoped ContDiff

namespace Papers.arxiv_2306_09743

/-! ### 1. Heaviside Function and Generalized Finite-`k` Family Eq. (13) -/

/-- The Heaviside step function Eq. (12): `1` for `x ≥ 0` and `0` for `x < 0`. -/
noncomputable def heaviside (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else 0

/-- Explicit defining formula for `heaviside`. -/
theorem heaviside_def (x : ℝ) : heaviside x = if 0 ≤ x then 1 else 0 := rfl

/-- `heaviside x = 1` for `x ≥ 0`. -/
@[simp] theorem heaviside_of_nonneg {x : ℝ} (hx : 0 ≤ x) : heaviside x = 1 := by
  simp [heaviside_def, hx]
/-- `heaviside x = 0` for `x < 0`. -/
@[simp] theorem heaviside_of_neg {x : ℝ} (hx : x < 0) : heaviside x = 0 := by
  simp [heaviside_def, hx]

/-- Piecewise even-power potential generating `sewedFocFiniteField p`: `x^(4p)` for `x < 0` and
`x^(2p)` for `x ≥ 0`. -/
noncomputable def powPot (p : ℕ) (x : ℝ) : ℝ :=
  if x < 0 then x ^ (4 * p) else x ^ (2 * p)

/-- Explicit defining formula for `powPot`. -/
theorem powPot_def (p : ℕ) (x : ℝ) :
    powPot p x = if x < 0 then x ^ (4 * p) else x ^ (2 * p) := rfl

private lemma pow_mul_heaviside_eq_posPartPow {m : ℕ} (x : ℝ) :
    x ^ (m + 2) * heaviside x = posPartPow m x := by
  by_cases hx : 0 ≤ x
  · rw [heaviside_of_nonneg hx, mul_one, posPartPow_of_pos hx]
  · have hlt : x < 0 := lt_of_not_ge hx
    rw [heaviside_of_neg hlt, mul_zero, posPartPow_eq_zero_of_nonpos hlt.le]

private lemma odd_pow_mul_heaviside_neg_eq {m : ℕ} (hm : Odd (m + 2)) (x : ℝ) :
    x ^ (m + 2) * heaviside (-x) = -posPartPow m (-x) := by
  by_cases hx : x ≤ 0
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    rw [posPartPow_of_pos hnx, hm.neg_pow, neg_neg]
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simp
    · rw [heaviside_of_nonneg hnx, mul_one]
  · have hnx : -x < 0 := neg_lt_zero.mpr (lt_of_not_ge hx)
    rw [heaviside_of_neg hnx, mul_zero, posPartPow_eq_zero_of_nonpos hnx.le, neg_zero]

private lemma powPot_eq_posPartPow {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    powPot p x = posPartPow (4 * p - 2) (-x) + posPartPow (2 * p - 2) x := by
  have h4 : 4 * p - 2 + 2 = 4 * p := by omega
  have h2 : 2 * p - 2 + 2 = 2 * p := by omega
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [powPot_def, ite_eq_left hx,
      posPartPow_of_pos (neg_pos.mpr hx).le, posPartPow_eq_zero_of_nonpos hx.le,
      add_zero, h4, (show Even (4 * p) from ⟨2 * p, by omega⟩).neg_pow]
  · simp [powPot_def, posPartPow_eq_zero_of_nonpos le_rfl, zero_pow (by omega : 2 * p ≠ 0)]
  · rw [powPot_def, ite_eq_right (not_lt.mpr hx.le),
      posPartPow_eq_zero_of_nonpos (neg_lt_zero.mpr hx).le, zero_add,
      posPartPow_of_pos hx.le, h2]

/-- The piecewise power potential `powPot p` is `C^{2p-1}` on `ℝ` for every `p ≥ 1`. -/
theorem contDiff_powPot {p : ℕ} (hp : 1 ≤ p) : ContDiff ℝ (2 * p - 1 : ℕ) (powPot p) := by
  have heq : powPot p = fun x ↦ posPartPow (4 * p - 2) (-x) + posPartPow (2 * p - 2) x :=
    funext (powPot_eq_posPartPow hp)
  rw [heq]
  exact (((contDiff_posPartPow (4 * p - 2)).of_le
      (by exact_mod_cast (by omega : 2 * p - 1 ≤ 4 * p - 2 + 1))).comp contDiff_neg).add
    ((contDiff_posPartPow (2 * p - 2)).of_le
      (by exact_mod_cast (by omega : 2 * p - 1 ≤ 2 * p - 2 + 1)))

/-- Global derivative formula for `powPot p` (`p ≥ 1`). -/
theorem hasDerivAt_powPot {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    HasDerivAt (powPot p)
      (2 * (p : ℝ) * x ^ (2 * p - 1) * heaviside x +
        4 * (p : ℝ) * x ^ (4 * p - 1) * heaviside (-x)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : powPot p =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ (4 * p) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      simp [powPot_def, mem_Iio.mp ht]
    have hd := (hasDerivAt_pow (4 * p) x).congr_of_eventuallyEq hev
    rw [heaviside_of_neg hx, heaviside_of_nonneg (neg_nonneg.mpr hx.le)]
    convert hd using 1; push_cast; ring
  · have hdiff : DifferentiableAt ℝ (powPot p) 0 :=
      ((contDiff_powPot hp).of_le (by exact_mod_cast (by omega : 1 ≤ 2 * p - 1))).differentiable
        one_ne_zero 0
    have h2 : HasDerivWithinAt (powPot p) 0 (Ioi (0 : ℝ)) 0 := by
      have hp0 : HasDerivAt (fun t : ℝ ↦ t ^ (2 * p)) 0 0 := by
        simpa [zero_pow (by omega : 2 * p - 1 ≠ 0)] using hasDerivAt_pow (2 * p) (0 : ℝ)
      exact hp0.hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun t ht ↦ by simp [powPot_def, ht.not_gt])
        (by simp [powPot_def])
    have hd0 : deriv (powPot p) 0 = 0 :=
      (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt h2
    have hzero : 2 * (p : ℝ) * (0 : ℝ) ^ (2 * p - 1) * heaviside 0 +
        4 * (p : ℝ) * (0 : ℝ) ^ (4 * p - 1) * heaviside (-0) = 0 := by
      rw [zero_pow (by omega), zero_pow (by omega)]; ring
    rw [hzero]
    exact hdiff.hasDerivAt.congr_deriv hd0
  · have hev : powPot p =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ (2 * p) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      simp [powPot_def, (mem_Ioi.mp ht).not_gt]
    have hd := (hasDerivAt_pow (2 * p) x).congr_of_eventuallyEq hev
    rw [heaviside_of_nonneg hx.le, heaviside_of_neg (neg_lt_zero.mpr hx)]
    convert hd using 1; push_cast; ring

/-- Generalized `C^{2p-2}_*` polynomial-Heaviside sewed focus Eq. (13) (`p ≥ 2`).
For `p = 2` this reproduces `(P⁺, Q⁺) = (1, -4x³ H(x) - 8x⁷ H(-x))`,
`(P⁻, Q⁻) = (-1, -4x³ H(-x) - 8x⁷ H(x))`. -/
noncomputable def sewedFocFiniteField (p : ℕ) : PlanarSwitchedField where
  pPlus _ := 1
  qPlus z := -(2 * (p : ℝ) * z.1 ^ (2 * p - 1) * heaviside z.1 +
    4 * (p : ℝ) * z.1 ^ (4 * p - 1) * heaviside (-z.1))
  pMinus _ := -1
  qMinus z := -(2 * (p : ℝ) * z.1 ^ (2 * p - 1) * heaviside (-z.1) +
    4 * (p : ℝ) * z.1 ^ (4 * p - 1) * heaviside z.1)

/-- First upper component of `sewedFocFiniteField p` is constantly `1`. -/
@[simp] theorem sewedFocFiniteField_pPlus (p : ℕ) (z : ℝ × ℝ) :
    (sewedFocFiniteField p).pPlus z = 1 := rfl
/-- Second upper component of `sewedFocFiniteField p`. -/
@[simp] theorem sewedFocFiniteField_qPlus (p : ℕ) (z : ℝ × ℝ) :
    (sewedFocFiniteField p).qPlus z = -(2 * (p : ℝ) * z.1 ^ (2 * p - 1) * heaviside z.1 +
      4 * (p : ℝ) * z.1 ^ (4 * p - 1) * heaviside (-z.1)) := rfl
/-- First lower component of `sewedFocFiniteField p` is constantly `-1`. -/
@[simp] theorem sewedFocFiniteField_pMinus (p : ℕ) (z : ℝ × ℝ) :
    (sewedFocFiniteField p).pMinus z = -1 := rfl
/-- Second lower component of `sewedFocFiniteField p`. -/
@[simp] theorem sewedFocFiniteField_qMinus (p : ℕ) (z : ℝ × ℝ) :
    (sewedFocFiniteField p).qMinus z = -(2 * (p : ℝ) * z.1 ^ (2 * p - 1) * heaviside (-z.1) +
      4 * (p : ℝ) * z.1 ^ (4 * p - 1) * heaviside z.1) := rfl

/-- At `p = 2`, `sewedFocFiniteField 2` agrees formula-for-formula with Eq. (13). -/
theorem sewedFocFiniteField_two_eq (z : ℝ × ℝ) :
    (sewedFocFiniteField 2).pPlus z = 1 ∧
    (sewedFocFiniteField 2).qPlus z =
      -4 * z.1 ^ 3 * heaviside z.1 - 8 * z.1 ^ 7 * heaviside (-z.1) ∧
    (sewedFocFiniteField 2).pMinus z = -1 ∧
    (sewedFocFiniteField 2).qMinus z =
      -4 * z.1 ^ 3 * heaviside (-z.1) - 8 * z.1 ^ 7 * heaviside z.1 := by
  simp only [sewedFocFiniteField_pPlus, sewedFocFiniteField_qPlus,
    sewedFocFiniteField_pMinus, sewedFocFiniteField_qMinus]
  refine ⟨trivial, ?_, trivial, ?_⟩ <;> · norm_num; ring

private lemma sewedFocFiniteField_qPlus_eq_neg_deriv {p : ℕ} (hp : 1 ≤ p) (z : ℝ × ℝ) :
    (sewedFocFiniteField p).qPlus z = -deriv (powPot p) z.1 := by
  rw [sewedFocFiniteField_qPlus, (hasDerivAt_powPot hp z.1).deriv]

private lemma sewedFocFiniteField_qMinus_eq_deriv_neg {p : ℕ} (hp : 1 ≤ p) (z : ℝ × ℝ) :
    (sewedFocFiniteField p).qMinus z = deriv (powPot p) (-z.1) := by
  have hq := (hasDerivAt_powPot hp (-z.1)).deriv
  have ho1 : Odd (2 * p - 1) := (by omega : 2 * p - 1 = 2 * (p - 1) + 1) ▸ ⟨p - 1, by ring⟩
  have ho2 : Odd (4 * p - 1) := (by omega : 4 * p - 1 = 2 * (2 * p - 1) + 1) ▸ ⟨2 * p - 1, by ring⟩
  rw [sewedFocFiniteField_qMinus, hq, ho1.neg_pow, ho2.neg_pow, neg_neg]; ring

private lemma contDiff_sewedFocFiniteField_upper {p : ℕ} (hp : 2 ≤ p) :
    ContDiff ℝ (2 * p - 2 : ℕ) (sewedFocFiniteField p).upperVec := by
  have h2eq : 2 * p - 1 = 2 * p - 3 + 2 := by omega
  have h4eq : 4 * p - 1 = 4 * p - 3 + 2 := by omega
  have ho4 : Odd (4 * p - 3 + 2) := (by omega : 4 * p - 3 + 2 = 2 * (2 * p - 1) + 1) ▸
    ⟨2 * p - 1, by ring⟩
  have hv : (sewedFocFiniteField p).upperVec = fun z : ℝ × ℝ ↦ ((1 : ℝ),
      -(2 * (p : ℝ) * posPartPow (2 * p - 3) z.1 -
        4 * (p : ℝ) * posPartPow (4 * p - 3) (-z.1))) := by
    ext z <;> simp only [PlanarSwitchedField.upperVec_apply, sewedFocFiniteField_pPlus,
      sewedFocFiniteField_qPlus, h2eq, h4eq, mul_assoc]
    rw [pow_mul_heaviside_eq_posPartPow, odd_pow_mul_heaviside_neg_eq ho4]; ring
  rw [hv]
  exact contDiff_const.prodMk
    ((contDiff_const.mul (((contDiff_posPartPow (2 * p - 3)).of_le
      (by exact_mod_cast (by omega : 2 * p - 2 ≤ 2 * p - 3 + 1))).comp contDiff_fst)).sub
    (contDiff_const.mul (((contDiff_posPartPow (4 * p - 3)).of_le
      (by exact_mod_cast (by omega : 2 * p - 2 ≤ 4 * p - 3 + 1))).comp contDiff_fst.neg))).neg

private lemma contDiff_sewedFocFiniteField_lower {p : ℕ} (hp : 2 ≤ p) :
    ContDiff ℝ (2 * p - 2 : ℕ) (sewedFocFiniteField p).lowerVec := by
  have h2eq : 2 * p - 1 = 2 * p - 3 + 2 := by omega
  have h4eq : 4 * p - 1 = 4 * p - 3 + 2 := by omega
  have ho2 : Odd (2 * p - 3 + 2) := (by omega : 2 * p - 3 + 2 = 2 * (p - 1) + 1) ▸
    ⟨p - 1, by ring⟩
  have hv : (sewedFocFiniteField p).lowerVec = fun z : ℝ × ℝ ↦ ((-1 : ℝ),
      -(4 * (p : ℝ) * posPartPow (4 * p - 3) z.1 -
        2 * (p : ℝ) * posPartPow (2 * p - 3) (-z.1))) := by
    ext z <;> simp only [PlanarSwitchedField.lowerVec_apply, sewedFocFiniteField_pMinus,
      sewedFocFiniteField_qMinus, h2eq, h4eq, mul_assoc]
    rw [pow_mul_heaviside_eq_posPartPow, odd_pow_mul_heaviside_neg_eq ho2]; ring
  rw [hv]
  exact contDiff_const.prodMk
    ((contDiff_const.mul (((contDiff_posPartPow (4 * p - 3)).of_le
      (by exact_mod_cast (by omega : 2 * p - 2 ≤ 4 * p - 3 + 1))).comp contDiff_fst)).sub
    (contDiff_const.mul (((contDiff_posPartPow (2 * p - 3)).of_le
      (by exact_mod_cast (by omega : 2 * p - 2 ≤ 2 * p - 3 + 1))).comp contDiff_fst.neg))).neg

/-- For `p ≥ 2`, `sewedFocFiniteField p` is `C^{2p-2}_*` on a neighborhood of `Σ` (indeed globally
on `ℝ²`). -/
theorem sewedFocFiniteField_isCkStarNearSigma {p : ℕ} (hp : 2 ≤ p) :
    IsCkStarNearSigma (2 * p - 2 : ℕ) (sewedFocFiniteField p) :=
  ⟨univ, subset_univ _, isOpen_univ,
    (contDiff_sewedFocFiniteField_upper hp).contDiffOn,
    (contDiff_sewedFocFiniteField_lower hp).contDiffOn⟩

/-- For `p ≥ 2`, `sewedFocFiniteField p` is a forward sewed focus at the origin. -/
theorem sewedFocFiniteField_isForwardSewedFocus {p : ℕ} (hp : 2 ≤ p) :
    IsForwardSewedFocus (sewedFocFiniteField p) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  refine ⟨by simp, by simp, ?_, ?_, univ, univ_mem, fun x _ hne ↦ ?_⟩
  · simp [zero_pow (by omega : 2 * p - 1 ≠ 0), zero_pow (by omega : 4 * p - 1 ≠ 0)]
  · simp [zero_pow (by omega : 2 * p - 1 ≠ 0), zero_pow (by omega : 4 * p - 1 ≠ 0)]
  · have h4p : 0 < x ^ (4 * p) := Even.pow_pos ⟨2 * p, by ring⟩ hne
    have h2p : 0 < x ^ (2 * p) := Even.pow_pos ⟨p, by ring⟩ hne
    have h4e : x * x ^ (4 * p - 1) = x ^ (4 * p) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h2e : x * x ^ (2 * p - 1) = x ^ (2 * p) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rcases lt_or_gt_of_ne hne with hxn | hxp
    · simp only [sewedFocFiniteField_qPlus, sewedFocFiniteField_qMinus, heaviside_of_neg hxn,
        heaviside_of_nonneg (neg_nonneg.mpr hxn.le), mul_zero, zero_add, add_zero, mul_one]
      exact ⟨by rw [show x * -(4 * (p : ℝ) * x ^ (4 * p - 1)) =
            -(4 * (p : ℝ) * (x * x ^ (4 * p - 1))) by ring, h4e]; nlinarith,
        by rw [show x * -(2 * (p : ℝ) * x ^ (2 * p - 1)) =
            -(2 * (p : ℝ) * (x * x ^ (2 * p - 1))) by ring, h2e]; nlinarith⟩
    · simp only [sewedFocFiniteField_qPlus, sewedFocFiniteField_qMinus, heaviside_of_nonneg hxp.le,
        heaviside_of_neg (neg_lt_zero.mpr hxp), mul_zero, add_zero, zero_add, mul_one]
      exact ⟨by rw [show x * -(2 * (p : ℝ) * x ^ (2 * p - 1)) =
            -(2 * (p : ℝ) * (x * x ^ (2 * p - 1))) by ring, h2e]; nlinarith,
        by rw [show x * -(4 * (p : ℝ) * x ^ (4 * p - 1)) =
            -(4 * (p : ℝ) * (x * x ^ (4 * p - 1))) by ring, h4e]; nlinarith⟩

/-! ### 2. Repaired `C^∞_*` Reviewer Example (`sewedfocusv6.tex:393-410`) -/

/-- Left-half `C^∞` flat bump `exp (-1 / x²)` on `x < 0` and `0` on `x ≥ 0`. -/
noncomputable def expNegSqLeft (x : ℝ) : ℝ :=
  if x ≤ 0 then expNegInvGlue (x ^ 2) else 0

/-- Explicit defining formula for `expNegSqLeft`. -/
theorem expNegSqLeft_def (x : ℝ) :
    expNegSqLeft x = if x ≤ 0 then expNegInvGlue (x ^ 2) else 0 := rfl

private noncomputable def expNegSqMul (p : ℝ[X]) (x : ℝ) : ℝ :=
  if x < 0 then p.eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) else 0

private lemma expNegSqLeft_eq_expNegSqMul : expNegSqLeft = expNegSqMul 1 := by
  ext x
  rw [expNegSqLeft_def, expNegSqMul]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx.ne
    simp [hx, hx.le, expNegInvGlue, hx2.not_ge]
  · simp
  · simp [hx.not_ge, hx.not_gt]

private lemma tendsto_expNegSqMul_zero (p : ℝ[X]) :
    Tendsto (expNegSqMul p) (𝓝 0) (𝓝 0) := by
  let q : ℝ[X] := p.comp (-Polynomial.X)
  let g : ℝ → ℝ := fun x ↦ |q.eval (-x)⁻¹ * expNegInvGlue (-x)|
  have hg : Tendsto g (𝓝 0) (𝓝 0) := by
    have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    simpa [g] using ((expNegInvGlue.tendsto_polynomial_inv_mul_zero q).comp hneg).abs
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hg
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
  by_cases hxn : x < 0
  · have hnx_pos : 0 < -x := neg_pos.mpr hxn
    have hnx_lt : -x < 1 := by linarith [hx.1]
    have hinv_le : (-x)⁻¹ ≤ (x ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_ne_zero hxn.ne) (by nlinarith)
    have hexp_le : Real.exp (-(x ^ 2)⁻¹) ≤ expNegInvGlue (-x) := by
      rw [expNegInvGlue, ite_eq_right (not_le.mpr hnx_pos)]
      exact Real.exp_le_exp.mpr (neg_le_neg hinv_le)
    have hqeq : q.eval (-x)⁻¹ = p.eval x⁻¹ := by simp [q, Polynomial.eval_comp]
    simp only [Real.norm_eq_abs, expNegSqMul, hxn, ↓reduceIte, abs_mul,
      abs_of_pos (Real.exp_pos _), g, hqeq, abs_of_pos (expNegInvGlue.pos_of_pos hnx_pos)]
    exact mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
  · simp only [Real.norm_eq_abs, expNegSqMul, hxn, ↓reduceIte, abs_zero, g]
    exact abs_nonneg _

private lemma hasDerivAt_expNegSqMul (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (expNegSqMul p)
      (expNegSqMul (2 * Polynomial.X ^ 3 * p - Polynomial.X ^ 2 * Polynomial.derivative p) x)
      x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : expNegSqMul p =ᶠ[𝓝 x] fun y ↦ p.eval y⁻¹ * Real.exp (-(y ^ 2)⁻¹) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [expNegSqMul, mem_Iio.mp hy]
    have hd_eval := (p.hasDerivAt x⁻¹).comp x (hasDerivAt_inv hx.ne)
    have hd_exp := ((hasDerivAt_pow 2 x).fun_inv (pow_ne_zero 2 hx.ne)).neg.exp
    have hmul := (hd_eval.mul hd_exp).congr_of_eventuallyEq hev
    dsimp only [Function.comp_apply] at hmul
    simp only [expNegSqMul, hx, ↓reduceIte]
    convert hmul using 1
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      Polynomial.eval_X, inv_pow, Pi.neg_apply]
    field_simp [hx.ne]; ring
  · rw [expNegSqMul, ite_eq_right (lt_irrefl (0 : ℝ)), hasDerivAt_iff_tendsto_slope]
    have hcon : slope (expNegSqMul p) 0 =ᶠ[𝓝[≠] 0] expNegSqMul (p * Polynomial.X) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [mem_compl_singleton_iff] at hy
      rw [slope_def_field, sub_zero,
        show expNegSqMul p 0 = 0 from ite_eq_right (lt_irrefl (0 : ℝ)), sub_zero]
      by_cases hyn : y < 0
      · simp [expNegSqMul, hyn, div_eq_mul_inv]; ring
      · simp [expNegSqMul, hyn]
    exact ((tendsto_expNegSqMul_zero (p * Polynomial.X)).mono_left nhdsWithin_le_nhds).congr'
      hcon.symm
  · have hev : expNegSqMul p =ᶠ[𝓝 x] 0 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [expNegSqMul, (mem_Ioi.mp hy).not_gt]
    simp only [expNegSqMul, hx.not_gt, ↓reduceIte]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

/-- `expNegSqLeft` is globally `C^∞` on `ℝ`. -/
theorem contDiff_expNegSqLeft : ContDiff ℝ ∞ expNegSqLeft := by
  have hall : ∀ (m : ℕ) (p : ℝ[X]), ContDiff ℝ m (expNegSqMul p) := by
    intro m
    induction m with
    | zero =>
      intro p
      exact contDiff_zero.2 <| continuous_iff_continuousAt.2 fun x ↦
        (hasDerivAt_expNegSqMul p x).continuousAt
    | succ m ihm =>
      intro p
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hasDerivAt_expNegSqMul p x).differentiableAt, by simp, ?_⟩
      convert ihm (2 * Polynomial.X ^ 3 * p - Polynomial.X ^ 2 * Polynomial.derivative p) using 2
      exact funext fun x ↦ (hasDerivAt_expNegSqMul p x).deriv
  rw [expNegSqLeft_eq_expNegSqMul]
  exact contDiff_infty.2 fun m ↦ hall m 1

/-- Smooth (`C^∞`) asymmetric potential for `repairedReviewerField`:
`exp (-1 / x²)` for `x < 0`, `0` at `0`, and `exp (-1 / x)` for `x > 0`. -/
noncomputable def reviewerPot (x : ℝ) : ℝ :=
  expNegSqLeft x + expNegInvGlue x

/-- Explicit defining formula for `reviewerPot`. -/
theorem reviewerPot_def (x : ℝ) :
    reviewerPot x = expNegSqLeft x + expNegInvGlue x := rfl

/-- `reviewerPot` is globally `C^∞` on `ℝ`. -/
theorem contDiff_reviewerPot : ContDiff ℝ ∞ reviewerPot :=
  contDiff_expNegSqLeft.add expNegInvGlue.contDiff

private lemma hasDerivAt_reviewerPot_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt reviewerPot ((2 / x ^ 3) * Real.exp (-1 / x ^ 2)) x := by
  have hev : reviewerPot =ᶠ[𝓝 x] expNegSqMul 1 := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [reviewerPot_def, expNegInvGlue.zero_of_nonpos (mem_Iio.mp hy).le, add_zero,
      expNegSqLeft_eq_expNegSqMul]
  have hd := (hasDerivAt_expNegSqMul 1 x).congr_of_eventuallyEq hev
  simp only [expNegSqMul, hx, ↓reduceIte, Polynomial.derivative_one, mul_zero, sub_zero,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X,
    mul_one] at hd
  convert hd using 1; field_simp [hx.ne]

private lemma hasDerivAt_reviewerPot_zero : HasDerivAt reviewerPot 0 0 := by
  have h1 : HasDerivAt expNegSqLeft 0 0 := by
    simpa [expNegSqLeft_eq_expNegSqMul, expNegSqMul] using hasDerivAt_expNegSqMul 1 0
  have h2 : HasDerivAt expNegInvGlue 0 0 := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 0
  exact ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (add_zero 0)

private lemma hasDerivAt_reviewerPot_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt reviewerPot ((1 / x ^ 2) * Real.exp (-1 / x)) x := by
  have hev : reviewerPot =ᶠ[𝓝 x] fun y : ℝ ↦ (1 : ℝ[X]).eval y⁻¹ * expNegInvGlue y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [reviewerPot_def, expNegSqLeft_def, ite_eq_right (not_le.mpr (mem_Ioi.mp hy)), zero_add]
    simp
  have hd := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x).congr_of_eventuallyEq hev
  simp only [expNegInvGlue, hx.not_ge, ↓reduceIte, Polynomial.derivative_one, sub_zero, mul_one,
    Polynomial.eval_pow, Polynomial.eval_X] at hd
  convert hd using 1; simp only [one_div, neg_div, inv_pow]

/-- Repaired `C^∞_*` reviewer sewed focus (`sewedfocusv6.tex:395-408`), generated by
`reviewerPot`. -/
noncomputable def repairedReviewerField : PlanarSwitchedField where
  pPlus _ := 1
  qPlus z := -deriv reviewerPot z.1
  pMinus _ := -1
  qMinus z := deriv reviewerPot (-z.1)

/-- First upper component of `repairedReviewerField` is constantly `1`. -/
@[simp] theorem repairedReviewerField_pPlus (z : ℝ × ℝ) : repairedReviewerField.pPlus z = 1 := rfl
/-- Second upper component of `repairedReviewerField`. -/
@[simp] theorem repairedReviewerField_qPlus (z : ℝ × ℝ) :
    repairedReviewerField.qPlus z = -deriv reviewerPot z.1 := rfl
/-- First lower component of `repairedReviewerField` is constantly `-1`. -/
@[simp] theorem repairedReviewerField_pMinus (z : ℝ × ℝ) :
    repairedReviewerField.pMinus z = -1 := rfl
/-- Second lower component of `repairedReviewerField`. -/
@[simp] theorem repairedReviewerField_qMinus (z : ℝ × ℝ) :
    repairedReviewerField.qMinus z = deriv reviewerPot (-z.1) := rfl

/-- Branch formula for `repairedReviewerField.qPlus` when `x < 0`. -/
theorem repairedReviewerField_qPlus_neg {x : ℝ} (hx : x < 0) (y : ℝ) :
    repairedReviewerField.qPlus (x, y) = -(2 / x ^ 3) * Real.exp (-1 / x ^ 2) := by
  rw [repairedReviewerField_qPlus, (hasDerivAt_reviewerPot_neg hx).deriv]; ring

/-- Value of `repairedReviewerField.qPlus` on `x = 0`. -/
theorem repairedReviewerField_qPlus_zero (y : ℝ) :
    repairedReviewerField.qPlus (0, y) = 0 := by
  rw [repairedReviewerField_qPlus, hasDerivAt_reviewerPot_zero.deriv, neg_zero]

/-- Repaired branch formula for `repairedReviewerField.qPlus` when `x > 0`. -/
theorem repairedReviewerField_qPlus_pos {x : ℝ} (hx : 0 < x) (y : ℝ) :
    repairedReviewerField.qPlus (x, y) = -(1 / x ^ 2) * Real.exp (-1 / x) := by
  rw [repairedReviewerField_qPlus, (hasDerivAt_reviewerPot_pos hx).deriv]; ring

/-- Repaired branch formula for `repairedReviewerField.qMinus` when `x < 0`. -/
theorem repairedReviewerField_qMinus_neg {x : ℝ} (hx : x < 0) (y : ℝ) :
    repairedReviewerField.qMinus (x, y) = (1 / x ^ 2) * Real.exp (1 / x) := by
  rw [repairedReviewerField_qMinus, (hasDerivAt_reviewerPot_pos (neg_pos.mpr hx)).deriv]
  rw [show (-x) ^ 2 = x ^ 2 by ring, show -1 / (-x) = 1 / x by ring]

/-- Value of `repairedReviewerField.qMinus` on `x = 0`. -/
theorem repairedReviewerField_qMinus_zero (y : ℝ) :
    repairedReviewerField.qMinus (0, y) = 0 := by
  rw [repairedReviewerField_qMinus, neg_zero, hasDerivAt_reviewerPot_zero.deriv]

/-- Branch formula for `repairedReviewerField.qMinus` when `x > 0`. -/
theorem repairedReviewerField_qMinus_pos {x : ℝ} (hx : 0 < x) (y : ℝ) :
    repairedReviewerField.qMinus (x, y) = -(2 / x ^ 3) * Real.exp (-1 / x ^ 2) := by
  rw [repairedReviewerField_qMinus, (hasDerivAt_reviewerPot_neg (neg_lt_zero.mpr hx)).deriv]
  rw [show (-x) ^ 3 = -(x ^ 3) by ring, show (-x) ^ 2 = x ^ 2 by ring]; ring

/-- `repairedReviewerField` is `C^∞_*` on a neighborhood of `Σ` (indeed globally on `ℝ²`). -/
theorem repairedReviewerField_isCkStarNearSigma :
    IsCkStarNearSigma ∞ repairedReviewerField := by
  have hd_cd : ContDiff ℝ ∞ (deriv reviewerPot) :=
    contDiff_infty_iff_deriv.mp contDiff_reviewerPot |>.2
  refine ⟨univ, subset_univ _, isOpen_univ, ?_, ?_⟩
  · exact (contDiff_const.prodMk (hd_cd.comp contDiff_fst).neg).contDiffOn
  · exact (contDiff_const.prodMk (hd_cd.comp contDiff_fst.neg)).contDiffOn

/-- `repairedReviewerField` is a forward sewed focus at the origin. -/
theorem repairedReviewerField_isForwardSewedFocus :
    IsForwardSewedFocus repairedReviewerField := by
  refine ⟨by simp, by simp, repairedReviewerField_qPlus_zero 0,
    repairedReviewerField_qMinus_zero 0, univ, univ_mem, fun x _ hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hxn | hxp
  · rw [repairedReviewerField_qPlus_neg hxn 0, repairedReviewerField_qMinus_neg hxn 0]
    have hx3 : x ^ 3 < 0 := Odd.pow_neg (by decide) hxn
    exact ⟨mul_neg_of_neg_of_pos hxn (mul_pos (neg_pos.mpr (div_neg_of_pos_of_neg two_pos hx3))
      (Real.exp_pos _)), mul_neg_of_neg_of_pos hxn (mul_pos (div_pos one_pos
        (sq_pos_of_ne_zero hne)) (Real.exp_pos _))⟩
  · rw [repairedReviewerField_qPlus_pos hxp 0, repairedReviewerField_qMinus_pos hxp 0]
    exact ⟨mul_neg_of_pos_of_neg hxp (mul_neg_of_neg_of_pos (neg_lt_zero.mpr
        (div_pos one_pos (sq_pos_of_ne_zero hne))) (Real.exp_pos _)),
      mul_neg_of_pos_of_neg hxp (mul_neg_of_neg_of_pos (neg_lt_zero.mpr
        (div_pos two_pos (pow_pos hxp 3))) (Real.exp_pos _))⟩

/-! ### 3. Unified Potential-to-Finite-Time Engine and `thm_finitetime` -/

private def IsSymmPot (F : PlanarSwitchedField) (H : ℝ → ℝ) (r : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧ ContDiff ℝ 1 H ∧ H 0 = 0 ∧
  StrictAntiOn H (Icc (-r) 0) ∧ StrictMonoOn H (Icc 0 r) ∧
  (∀ x ∈ Icc 0 r, H (-x) = H (x ^ 2)) ∧
  (∀ z, F.pPlus z = 1) ∧ (∀ z, F.qPlus z = -deriv H z.1) ∧
  (∀ z, F.pMinus z = -1) ∧ (∀ z, F.qMinus z = deriv H (-z.1))

private lemma IsSymmPot.shrink {F : PlanarSwitchedField} {H : ℝ → ℝ} {r r₁ : ℝ}
    (hP : IsSymmPot F H r) (hr₁ : 0 < r₁) (hle : r₁ ≤ r) : IsSymmPot F H r₁ :=
  ⟨hr₁, hle.trans_lt hP.2.1, hP.2.2.1, hP.2.2.2.1,
    hP.2.2.2.2.1.mono (Icc_subset_Icc (neg_le_neg hle) le_rfl),
    hP.2.2.2.2.2.1.mono (Icc_subset_Icc le_rfl hle),
    fun x hx ↦ hP.2.2.2.2.2.2.1 x ⟨hx.1, hx.2.trans hle⟩, hP.2.2.2.2.2.2.2⟩

private lemma IsSymmPot.nonneg {F : PlanarSwitchedField} {H : ℝ → ℝ} {r x : ℝ}
    (hP : IsSymmPot F H r) (hx : |x| ≤ r) : 0 ≤ H x := by
  rcases le_or_gt x 0 with h | h
  · simpa [hP.2.2.2.1] using hP.2.2.2.2.1.antitoneOn ⟨(abs_le.mp hx).1, h⟩
      ⟨(neg_lt_zero.mpr hP.1).le, le_rfl⟩ h
  · simpa [hP.2.2.2.1] using hP.2.2.2.2.2.1.monotoneOn ⟨le_rfl, hP.1.le⟩
      ⟨h.le, (abs_le.mp hx).2⟩ h.le

private noncomputable def iterSeq (a : ℝ) (k : ℕ) : ℝ := a ^ (2 ^ k)
private lemma iterSeq_zero (a : ℝ) : iterSeq a 0 = a := by simp [iterSeq]
private lemma iterSeq_succ (a : ℝ) (k : ℕ) : iterSeq a (k + 1) = (iterSeq a k) ^ 2 := by
  simp [iterSeq, pow_succ, pow_mul]
private lemma iterSeq_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < iterSeq a k := pow_pos ha _
private lemma iterSeq_antitone {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : Antitone (iterSeq a) :=
  fun _ _ hmn ↦ pow_le_pow_of_le_one ha0 ha1 (Nat.pow_le_pow_right two_pos hmn)
private lemma iterSeq_le_self {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (k : ℕ) : iterSeq a k ≤ a := by
  simpa [iterSeq_zero] using iterSeq_antitone ha0 ha1 (Nat.zero_le k)
private lemma summable_iterSeq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : Summable (iterSeq a) :=
  (summable_geometric_of_lt_one ha0 ha1).of_nonneg_of_le (fun _ ↦ pow_nonneg ha0 _) fun _ ↦
    pow_le_pow_of_le_one ha0 ha1.le (Nat.lt_pow_self (by norm_num : 1 < 2)).le
private noncomputable def iterDur (a : ℝ) (k : ℕ) : ℝ := iterSeq a k + iterSeq a (k + 1)
private lemma iterDur_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < iterDur a k :=
  add_pos (iterSeq_pos ha k) (iterSeq_pos ha (k + 1))
private lemma summable_iterDur {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : Summable (iterDur a) :=
  (summable_iterSeq ha0 ha1).add ((summable_iterSeq ha0 ha1).comp_injective Nat.succ_injective)
private lemma tsum_iterDur {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (∑' k : ℕ, iterDur a k) = a + 2 * ∑' r : ℕ, a ^ (2 ^ (r + 1)) := by
  have hs := summable_iterSeq ha0 ha1
  change (∑' k : ℕ, (iterSeq a k + (iterSeq a ∘ Nat.succ) k)) = _
  rw [hs.tsum_add (hs.comp_injective Nat.succ_injective), hs.tsum_eq_zero_add, iterSeq_zero]
  change a + (∑' k : ℕ, a ^ (2 ^ (k + 1))) + ∑' k : ℕ, a ^ (2 ^ (k + 1)) = _; ring
private noncomputable def iterStart (a : ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, iterDur a i
private lemma iterStart_zero (a : ℝ) : iterStart a 0 = 0 := by simp [iterStart]
private lemma iterStart_succ (a : ℝ) (k : ℕ) : iterStart a (k + 1) = iterStart a k + iterDur a k :=
  Finset.sum_range_succ _ k
private lemma iterStart_strictMono {a : ℝ} (ha : 0 < a) : StrictMono (iterStart a) :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [iterStart_succ]; linarith [iterDur_pos ha k]
private lemma iterStart_lt_tsum {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) :
    iterStart a k < ∑' m : ℕ, iterDur a m := by
  have hsum := (summable_iterDur ha0.le ha1).sum_add_tsum_nat_add k
  have htail : 0 < ∑' i : ℕ, iterDur a (i + k) :=
    lt_of_lt_of_le (iterDur_pos ha0 (0 + k))
      (((summable_iterDur ha0.le ha1).comp_injective (add_left_injective k)).le_tsum 0
        fun i _ ↦ (iterDur_pos ha0 _).le)
  change iterStart a k + ∑' i : ℕ, iterDur a (i + k) = _ at hsum; linarith

private noncomputable def iterIndex (a t : ℝ) : ℕ := by
  classical
  exact if h : 0 ≤ t ∧ ∃ m : ℕ, t < iterStart a m then Nat.find h.2 - 1 else 0
private lemma iterIndex_spec {a t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (ht0 : 0 ≤ t) (ht1 : t < ∑' k : ℕ, iterDur a k) :
    iterStart a (iterIndex a t) ≤ t ∧ t < iterStart a (iterIndex a t + 1) := by
  classical
  have hex : ∃ m : ℕ, t < iterStart a m :=
    (((summable_iterDur ha0.le ha1).hasSum.tendsto_sum_nat).eventually (Ioi_mem_nhds ht1)).exists
  have hcond : 0 ≤ t ∧ ∃ m : ℕ, t < iterStart a m := ⟨ht0, hex⟩
  have heq : iterIndex a t = Nat.find hcond.2 - 1 := by simp [iterIndex, hcond]
  have hm_lt : t < iterStart a (Nat.find hcond.2) := Nat.find_spec hcond.2
  have hm_ne : Nat.find hcond.2 ≠ 0 := fun h0 ↦ by rw [h0, iterStart_zero] at hm_lt; linarith
  have hk_add : iterIndex a t + 1 = Nat.find hcond.2 := by rw [heq]; omega
  rw [hk_add]
  exact ⟨by by_contra hlt; exact Nat.find_min hcond.2 (by rw [heq]; omega) (not_le.mp hlt), hm_lt⟩
private lemma iterIndex_eq_of_mem {a t : ℝ} {k : ℕ} (ha0 : 0 < a) (ha1 : a < 1)
    (hk1 : iterStart a k ≤ t) (hk2 : t < iterStart a (k + 1)) : iterIndex a t = k := by
  have ht0 : 0 ≤ t :=
    (iterStart_zero a ▸ (iterStart_strictMono ha0).monotone (Nat.zero_le k)).trans hk1
  have hs := iterIndex_spec ha0 ha1 ht0 (hk2.trans (iterStart_lt_tsum ha0 ha1 (k + 1)))
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (iterStart_strictMono ha0).monotone (Nat.succ_le_of_lt hlt); linarith
  · have := (iterStart_strictMono ha0).monotone (Nat.succ_le_of_lt hgt); linarith
private noncomputable def iterArc (H : ℝ → ℝ) (a : ℝ) (k : ℕ) (s : ℝ) : ℝ × ℝ :=
  if Even k then (-iterSeq a k + s, H (-iterSeq a k) - H (-iterSeq a k + s))
  else (iterSeq a k - s, H (-iterSeq a k + s) - H (-iterSeq a k))
private noncomputable def iterCurve (H : ℝ → ℝ) (a t : ℝ) : ℝ × ℝ :=
  if t < 0 then (-a, 0)
  else if t < ∑' k : ℕ, iterDur a k then
    iterArc H a (iterIndex a t) (t - iterStart a (iterIndex a t))
  else (0, 0)
private lemma iterCurve_end_eq {H : ℝ → ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    iterCurve H a (∑' k : ℕ, iterDur a k) = (0, 0) := by
  have hpos : 0 ≤ ∑' k : ℕ, iterDur a k := (iterStart_zero a ▸ iterStart_lt_tsum ha0 ha1 0).le
  simp [iterCurve, hpos.not_gt]
private lemma iterCurve_eq_iterArc {H : ℝ → ℝ} {a t : ℝ} {k : ℕ}
    (ha0 : 0 < a) (ha1 : a < 1) (hk1 : iterStart a k ≤ t) (hk2 : t < iterStart a (k + 1)) :
    iterCurve H a t = iterArc H a k (t - iterStart a k) := by
  have ht0 : 0 ≤ t :=
    (iterStart_zero a ▸ (iterStart_strictMono ha0).monotone (Nat.zero_le k)).trans hk1
  have ht1 : t < ∑' m : ℕ, iterDur a m := hk2.trans (iterStart_lt_tsum ha0 ha1 (k + 1))
  simp [iterCurve, ht0.not_gt, ht1, iterIndex_eq_of_mem ha0 ha1 hk1 hk2]
private lemma iterCurve_start_snd {H : ℝ → ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) :
    (iterCurve H a (iterStart a k)).2 = 0 := by
  rw [iterCurve_eq_iterArc ha0 ha1 le_rfl ((iterStart_strictMono ha0) (Nat.lt_succ_self k)),
    sub_self]
  by_cases hk : Even k <;> simp [iterArc, hk]

private lemma iterArc_zero_eq_end {F : PlanarSwitchedField} {H : ℝ → ℝ} {a r : ℝ}
    (hP : IsSymmPot F H r) (ha : a ∈ Ioo 0 r) (k : ℕ) :
    iterArc H a k (iterDur a k) = iterArc H a (k + 1) 0 := by
  have hsk_mem : iterSeq a k ∈ Icc 0 r :=
    ⟨(iterSeq_pos ha.1 k).le, (iterSeq_le_self ha.1.le (ha.2.le.trans hP.2.1.le) k).trans ha.2.le⟩
  have hHeq : H (-iterSeq a k) = H (iterSeq a (k + 1)) := by
    rw [iterSeq_succ, hP.2.2.2.2.2.2.1 _ hsk_mem]
  have hdur : -iterSeq a k + iterDur a k = iterSeq a (k + 1) := by rw [iterDur]; ring
  have hdur' : iterSeq a k - iterDur a k = -iterSeq a (k + 1) := by rw [iterDur]; ring
  by_cases hk : Even k
  · have hodd : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
    simp [iterArc, hk, hodd, hdur, hHeq]
  · have heven : Even (k + 1) := Nat.even_add_one.mpr hk
    simp [iterArc, hk, heven, hdur', hdur, hHeq]

private lemma iterArc_continuous {H : ℝ → ℝ} (hH : Continuous H) (a : ℝ) (k : ℕ) :
    Continuous (iterArc H a k) := by
  change Continuous fun s ↦ iterArc H a k s
  by_cases hk : Even k
  · simp only [iterArc, hk, ↓reduceIte]
    exact (continuous_const.add continuous_id).prodMk
      (continuous_const.sub (hH.comp (continuous_const.add continuous_id)))
  · simp only [iterArc, hk, ↓reduceIte]
    exact (continuous_const.sub continuous_id).prodMk
      ((hH.comp (continuous_const.add continuous_id)).sub continuous_const)

private lemma iterArc_bounds {F : PlanarSwitchedField} {H : ℝ → ℝ} {a r : ℝ}
    (hP : IsSymmPot F H r) (ha : a ∈ Ioo 0 r) (k : ℕ) {s : ℝ} (hs : s ∈ Icc 0 (iterDur a k)) :
    |(iterArc H a k s).1| ≤ iterSeq a k ∧
    |(iterArc H a k s).2| ≤ H (-iterSeq a k) ∧
    (s ∈ Ioo 0 (iterDur a k) →
      (Even k → 0 < (iterArc H a k s).2) ∧ (¬ Even k → (iterArc H a k s).2 < 0)) := by
  have hsk_pos : 0 < iterSeq a k := iterSeq_pos ha.1 k
  have hsk_le : iterSeq a k ≤ a := iterSeq_le_self ha.1.le (ha.2.le.trans hP.2.1.le) k
  have hsk1_le : iterSeq a (k + 1) ≤ iterSeq a k :=
    iterSeq_antitone ha.1.le (ha.2.le.trans hP.2.1.le) (Nat.le_succ k)
  have hu_mem : -iterSeq a k + s ∈ Icc (-iterSeq a k) (iterSeq a (k + 1)) :=
    ⟨by linarith [hs.1], by linarith [hs.2, show iterDur a k = iterSeq a k + iterSeq a (k + 1) from
      rfl]⟩
  have hH_le : H (-iterSeq a k + s) ≤ H (-iterSeq a k) := by
    rcases le_or_gt (-iterSeq a k + s) 0 with hu0 | hu0
    · exact hP.2.2.2.2.1.antitoneOn ⟨by linarith [ha.2], (neg_lt_zero.mpr hsk_pos).le⟩
        ⟨by linarith [hu_mem.1, ha.2], hu0⟩ hu_mem.1
    · have h1 := hP.2.2.2.2.2.1.monotoneOn
        ⟨hu0.le, hu_mem.2.trans (hsk1_le.trans (hsk_le.trans ha.2.le))⟩
        ⟨(iterSeq_pos ha.1 (k + 1)).le, hsk1_le.trans (hsk_le.trans ha.2.le)⟩ hu_mem.2
      rwa [iterSeq_succ, ← hP.2.2.2.2.2.2.1 _ ⟨hsk_pos.le, hsk_le.trans ha.2.le⟩] at h1
  have hH_nn : 0 ≤ H (-iterSeq a k + s) :=
    hP.nonneg (abs_le.mpr ⟨by linarith [hu_mem.1, ha.2],
      hu_mem.2.trans (hsk1_le.trans (hsk_le.trans ha.2.le))⟩)
  have h1_bd : |-iterSeq a k + s| ≤ iterSeq a k :=
    abs_le.mpr ⟨by linarith [hu_mem.1], hu_mem.2.trans hsk1_le⟩
  have h2_bd : |H (-iterSeq a k) - H (-iterSeq a k + s)| ≤ H (-iterSeq a k) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hlt : s ∈ Ioo 0 (iterDur a k) → H (-iterSeq a k + s) < H (-iterSeq a k) := fun hs' ↦ by
    have hu_gt : -iterSeq a k < -iterSeq a k + s := by linarith [hs'.1]
    have hu_lt : -iterSeq a k + s < iterSeq a (k + 1) := by rw [iterDur] at hs'; linarith [hs'.2]
    rcases le_or_gt (-iterSeq a k + s) 0 with hu0 | hu0
    · exact hP.2.2.2.2.1 ⟨by linarith [ha.2], (neg_lt_zero.mpr hsk_pos).le⟩
        ⟨by linarith [hu_gt, ha.2], hu0⟩ hu_gt
    · have h1 := hP.2.2.2.2.2.1 ⟨hu0.le, hu_lt.le.trans (hsk1_le.trans (hsk_le.trans ha.2.le))⟩
        ⟨(iterSeq_pos ha.1 (k + 1)).le, hsk1_le.trans (hsk_le.trans ha.2.le)⟩ hu_lt
      rwa [iterSeq_succ, ← hP.2.2.2.2.2.2.1 _ ⟨hsk_pos.le, hsk_le.trans ha.2.le⟩] at h1
  by_cases hk : Even k
  · simp only [iterArc, hk, ↓reduceIte, not_true_eq_false, false_implies, and_true]
    exact ⟨h1_bd, h2_bd, fun hs' _ ↦ sub_pos.mpr (hlt hs')⟩
  · simp only [iterArc, hk, ↓reduceIte, not_false_eq_true, forall_true_left, false_implies,
      true_and]
    exact ⟨by rw [show iterSeq a k - s = -(-iterSeq a k + s) by ring, abs_neg]; exact h1_bd,
      by rw [show H (-iterSeq a k + s) - H (-iterSeq a k) =
        -(H (-iterSeq a k) - H (-iterSeq a k + s)) by ring, abs_neg]; exact h2_bd,
      fun hs' ↦ sub_neg.mpr (hlt hs')⟩

private lemma iterCurve_continuousOn {F : PlanarSwitchedField} {H : ℝ → ℝ} {a r : ℝ}
    (hP : IsSymmPot F H r) (ha : a ∈ Ioo 0 r) :
    ContinuousOn (iterCurve H a) (Icc 0 (∑' k : ℕ, iterDur a k)) := by
  let T := ∑' k : ℕ, iterDur a k
  have ha1 : a < 1 := ha.2.trans hP.2.1
  have hH_cont : Continuous H := hP.2.2.1.continuous
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | htT
  · rw [ContinuousWithinAt, iterCurve_end_eq ha.1 ha1, Metric.tendsto_nhds]
    intro δ hδ
    have hlim_seq : Tendsto (iterSeq a) atTop (𝓝 0) :=
      (summable_iterSeq ha.1.le ha1).tendsto_atTop_zero
    have hlim_H : Tendsto (fun k ↦ H (-iterSeq a k)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun k ↦ -iterSeq a k) atTop (𝓝 0) := by simpa using hlim_seq.neg
      simpa [Function.comp_def, hP.2.2.2.1] using
        (hH_cont.continuousAt (x := 0)).tendsto.comp hneg
    obtain ⟨K, hK⟩ := ((hlim_seq.eventually (Iio_mem_nhds hδ)).and
      (hlim_H.eventually (Iio_mem_nhds hδ))).exists
    have hmem : Ioc (iterStart a K) T ∈ 𝓝[Icc 0 T] T := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Ioi (iterStart a K), Ioi_mem_nhds (iterStart_lt_tsum ha.1 ha1 K), fun _ hs ↦
        ⟨hs.1, hs.2.2⟩⟩
    filter_upwards [hmem] with s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hsT
    · rw [iterCurve_end_eq ha.1 ha1, dist_self]; exact hδ
    · have hs0 : 0 ≤ s := (iterStart_zero a ▸ (iterStart_strictMono ha.1).monotone
        (Nat.zero_le K)).trans hs.1.le
      set m := iterIndex a s
      have hm_spec := iterIndex_spec ha.1 ha1 hs0 hsT
      have hKm : K ≤ m := by
        by_contra hlt
        have := (iterStart_strictMono ha.1).monotone (Nat.succ_le_of_lt (lt_of_not_ge hlt))
        linarith [hs.1, hm_spec.2]
      have hseq_le : iterSeq a m ≤ iterSeq a K := iterSeq_antitone ha.1.le ha1.le hKm
      have hK_le : iterSeq a K ≤ a := iterSeq_le_self ha.1.le ha1.le K
      have hH_le : H (-iterSeq a m) ≤ H (-iterSeq a K) :=
        hP.2.2.2.2.1.antitoneOn
          ⟨by linarith [hK_le, ha.2], (neg_lt_zero.mpr (iterSeq_pos ha.1 K)).le⟩
          ⟨by linarith [iterSeq_le_self ha.1.le ha1.le m, ha.2],
            (neg_lt_zero.mpr (iterSeq_pos ha.1 m)).le⟩ (neg_le_neg hseq_le)
      have hbd := iterArc_bounds hP ha m
        ⟨sub_nonneg.mpr hm_spec.1, by linarith [hm_spec.2, iterStart_succ a m]⟩
      rw [iterCurve_eq_iterArc ha.1 ha1 hm_spec.1 hm_spec.2, Prod.dist_eq, Real.dist_eq,
        Real.dist_eq, sub_zero, sub_zero, max_lt_iff]
      exact ⟨hbd.1.trans_lt (hseq_le.trans_lt hK.1), hbd.2.1.trans_lt (hH_le.trans_lt hK.2)⟩
  · have hk_spec := iterIndex_spec ha.1 ha1 ht.1 htT
    generalize iterIndex a t = k at hk_spec
    rcases eq_or_lt_of_le hk_spec.1 with htk | htk
    · rcases k with _ | m
      · rw [iterStart_zero] at htk
        have hI : Ico 0 (iterStart a 1) ∈ 𝓝[Icc 0 T] t := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          exact ⟨Iio (iterStart a 1), Iio_mem_nhds (by linarith [hk_spec.2]),
            fun _ hs ↦ ⟨hs.2.1, hs.1⟩⟩
        have hc : ContinuousOn (fun s ↦ iterArc H a 0 (s - iterStart a 0))
            (Ico 0 (iterStart a 1)) :=
          ((iterArc_continuous hH_cont a 0).comp (continuous_id.sub continuous_const)).continuousOn
        have hcon : EqOn (iterCurve H a) (fun s ↦ iterArc H a 0 (s - iterStart a 0))
            (Ico 0 (iterStart a 1)) := fun _ hs ↦ iterCurve_eq_iterArc ha.1 ha1 hs.1 hs.2
        exact ((hc.continuousWithinAt ⟨ht.1, by linarith [hk_spec.2]⟩).congr hcon
          (hcon ⟨ht.1, by linarith [hk_spec.2]⟩)).mono_of_mem_nhdsWithin hI
      · have hleft : ContinuousWithinAt (iterCurve H a) (Iio t) t := by
          have hc_at : ContinuousAt (fun s ↦ iterArc H a m (s - iterStart a m)) t :=
            ((iterArc_continuous hH_cont a m).comp
              (continuous_id.sub continuous_const)).continuousAt
          have hsub : t - iterStart a m = iterDur a m := by rw [← htk, iterStart_succ]; ring
          refine (hc_at.continuousWithinAt (s := Iio t)).congr_of_eventuallyEq ?_ ?_
          · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds
              (by rw [← htk]; exact (iterStart_strictMono ha.1) (Nat.lt_succ_self m)))] with s
              hs1 hs2
            exact iterCurve_eq_iterArc ha.1 ha1 hs2.le (by rw [htk]; exact hs1)
          · rw [iterCurve_eq_iterArc ha.1 ha1 hk_spec.1 hk_spec.2, ← htk, sub_self,
              ← iterArc_zero_eq_end hP ha m, ← hsub, ← htk]
        have hright : ContinuousWithinAt (iterCurve H a) (Ioi t) t := by
          have hc_at : ContinuousAt (fun s ↦ iterArc H a (m + 1) (s - iterStart a (m + 1))) t :=
            ((iterArc_continuous hH_cont a (m + 1)).comp
              (continuous_id.sub continuous_const)).continuousAt
          refine (hc_at.continuousWithinAt (s := Ioi t)).congr_of_eventuallyEq ?_ ?_
          · filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (Iio_mem_nhds hk_spec.2)] with s hs1 hs2
            exact iterCurve_eq_iterArc ha.1 ha1 (by rw [htk]; exact hs1.le) hs2
          · exact iterCurve_eq_iterArc ha.1 ha1 hk_spec.1 hk_spec.2
        exact (continuousAt_iff_continuous_left'_right'.mpr ⟨hleft, hright⟩).continuousWithinAt
    · have hc_at : ContinuousAt (fun s ↦ iterArc H a k (s - iterStart a k)) t :=
        ((iterArc_continuous hH_cont a k).comp (continuous_id.sub continuous_const)).continuousAt
      have hev : iterCurve H a =ᶠ[𝓝 t] fun s ↦ iterArc H a k (s - iterStart a k) := by
        filter_upwards [Ioo_mem_nhds htk hk_spec.2] with s hs
        exact iterCurve_eq_iterArc ha.1 ha1 hs.1.le hs.2
      exact (hc_at.congr hev.symm).continuousWithinAt

private lemma iterCurve_hasDerivAt_of_mem_Ioo {F : PlanarSwitchedField} {H : ℝ → ℝ}
    {a r t : ℝ} {k : ℕ} (hP : IsSymmPot F H r) (ha : a ∈ Ioo 0 r)
    (ht : t ∈ Ioo (iterStart a k) (iterStart a (k + 1))) :
    HasDerivAt (iterCurve H a)
      (if Even k then F.upperVec (iterCurve H a t) else F.lowerVec (iterCurve H a t)) t := by
  have ha1 : a < 1 := ha.2.trans hP.2.1
  have hdiffH : Differentiable ℝ H := hP.2.2.1.differentiable one_ne_zero
  have hev : iterCurve H a =ᶠ[𝓝 t] fun s ↦ iterArc H a k (s - iterStart a k) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact iterCurve_eq_iterArc ha.1 ha1 hs.1.le hs.2
  have heq_t := iterCurve_eq_iterArc (H := H) ha.1 ha1 ht.1.le ht.2
  have hdu : HasDerivAt (fun s ↦ -iterSeq a k + (s - iterStart a k)) 1 t := by
    simpa using ((hasDerivAt_id t).sub_const (iterStart a k)).const_add (-iterSeq a k)
  by_cases hk : Even k
  · have hdH : HasDerivAt (fun s ↦ H (-iterSeq a k) - H (-iterSeq a k + (s - iterStart a k)))
        (-deriv H (-iterSeq a k + (t - iterStart a k))) t := by
      simpa using ((hdiffH (-iterSeq a k + (t - iterStart a k))).hasDerivAt.comp t hdu).const_sub
        (H (-iterSeq a k))
    have hev_arc : (fun s ↦ iterArc H a k (s - iterStart a k)) =ᶠ[𝓝 t] fun s ↦
        (-iterSeq a k + (s - iterStart a k),
          H (-iterSeq a k) - H (-iterSeq a k + (s - iterStart a k))) :=
      Eventually.of_forall fun s ↦ by simp [iterArc, hk]
    have hd := (hdu.prodMk hdH).congr_of_eventuallyEq hev_arc
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    ext <;> simp [PlanarSwitchedField.upperVec_apply, hP.2.2.2.2.2.2.2, heq_t, iterArc, hk]
  · have hdx : HasDerivAt (fun s ↦ iterSeq a k - (s - iterStart a k)) (-1) t := by
      simpa using ((hasDerivAt_id t).sub_const (iterStart a k)).const_sub (iterSeq a k)
    have hdH : HasDerivAt (fun s ↦ H (-iterSeq a k + (s - iterStart a k)) - H (-iterSeq a k))
        (deriv H (-iterSeq a k + (t - iterStart a k))) t := by
      simpa using ((hdiffH (-iterSeq a k + (t - iterStart a k))).hasDerivAt.comp t hdu).sub_const
        (H (-iterSeq a k))
    have hev_arc : (fun s ↦ iterArc H a k (s - iterStart a k)) =ᶠ[𝓝 t] fun s ↦
        (iterSeq a k - (s - iterStart a k),
          H (-iterSeq a k + (s - iterStart a k)) - H (-iterSeq a k)) :=
      Eventually.of_forall fun s ↦ by simp [iterArc, hk]
    have hd := (hdx.prodMk hdH).congr_of_eventuallyEq hev_arc
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    ext <;> simp [PlanarSwitchedField.lowerVec_apply, hP.2.2.2.2.2.2.2, heq_t, iterArc, hk]; ring_nf

private lemma iterCurve_isPiecewiseCrossingSol {F : PlanarSwitchedField} {H : ℝ → ℝ}
    {a r : ℝ} (hP : IsSymmPot F H r) (ha : a ∈ Ioo 0 r) :
    IsPiecewiseCrossingSol F (Icc 0 (∑' k : ℕ, iterDur a k)) (iterCurve H a) := by
  let T := ∑' k : ℕ, iterDur a k
  have ha1 : a < 1 := ha.2.trans hP.2.1
  have hmem_Ioo : ∀ {t : ℝ}, t ∈ Icc 0 T → (iterCurve H a t).2 ≠ 0 →
      iterStart a (iterIndex a t) < t ∧ t < iterStart a (iterIndex a t + 1) ∧
      (0 < (iterCurve H a t).2 ↔ Even (iterIndex a t)) := fun {t} ht hne ↦ by
    have htT : t < T :=
      lt_of_le_of_ne ht.2 fun hEq ↦ hne (by rw [hEq, iterCurve_end_eq ha.1 ha1])
    have hk := iterIndex_spec ha.1 ha1 ht.1 htT
    have htk : iterStart a (iterIndex a t) < t := lt_of_le_of_ne hk.1 fun hEq ↦
      hne (by rw [← hEq, iterCurve_start_snd (H := H) ha.1 ha1])
    have hs' : t - iterStart a (iterIndex a t) ∈ Ioo 0 (iterDur a (iterIndex a t)) :=
      ⟨sub_pos.mpr htk, by rw [iterStart_succ] at hk; linarith [hk.2]⟩
    have hbd := iterArc_bounds hP ha (iterIndex a t) (Ioo_subset_Icc_self hs')
    rw [iterCurve_eq_iterArc ha.1 ha1 hk.1 hk.2]
    exact ⟨htk, hk.2, fun hp ↦ by by_contra ho; linarith [(hbd.2.2 hs').2 ho],
      fun he ↦ (hbd.2.2 hs').1 he⟩
  refine ⟨iterCurve_continuousOn hP ha, ?_, ?_, ?_⟩
  · intro t ht hy
    obtain ⟨h1, h2, he⟩ := hmem_Ioo ht hy.ne'
    simpa [he.mp hy] using (iterCurve_hasDerivAt_of_mem_Ioo hP ha ⟨h1, h2⟩).hasDerivWithinAt
  · intro t ht hy
    obtain ⟨h1, h2, he⟩ := hmem_Ioo ht hy.ne
    have hodd : ¬ Even (iterIndex a t) := fun h ↦ absurd (he.mpr h) (not_lt.mpr hy.le)
    simpa [hodd] using (iterCurve_hasDerivAt_of_mem_Ioo hP ha ⟨h1, h2⟩).hasDerivWithinAt
  · intro t ht hy0 hne
    have htT : t < T := lt_of_le_of_ne ht.2 fun hEq ↦ hne (hEq ▸ iterCurve_end_eq ha.1 ha1)
    set k := iterIndex a t
    have hk_spec := iterIndex_spec ha.1 ha1 ht.1 htT
    have hne_on_Ioo : ∀ j s, s ∈ Ioo (iterStart a j) (iterStart a (j + 1)) →
        (iterCurve H a s).2 ≠ 0 := fun j s hs ↦ by
      have hs' : s - iterStart a j ∈ Ioo 0 (iterDur a j) :=
        ⟨sub_pos.mpr hs.1, by rw [iterStart_succ] at hs; linarith [hs.2]⟩
      have hbd := iterArc_bounds hP ha j (Ioo_subset_Icc_self hs')
      rw [iterCurve_eq_iterArc ha.1 ha1 hs.1.le hs.2]
      by_cases hev : Even j
      · exact ((hbd.2.2 hs').1 hev).ne'
      · exact ((hbd.2.2 hs').2 hev).ne
    have htk : t = iterStart a k := by
      by_contra hne_t
      exact absurd hy0 (hne_on_Ioo k t ⟨lt_of_le_of_ne hk_spec.1 (Ne.symm hne_t), hk_spec.2⟩)
    rcases k with _ | m
    · rw [iterStart_zero] at htk
      refine ⟨iterDur a 0, iterDur_pos ha.1 0, fun s hs hst hdist ↦ ?_⟩
      have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (by rwa [← htk, ne_comm])
      rw [htk, sub_zero, abs_of_pos hs_pos] at hdist
      exact hne_on_Ioo 0 s ⟨by simpa [iterStart_zero] using hs_pos,
        by simpa [iterStart_succ, iterStart_zero] using hdist⟩
    · refine ⟨min (iterDur a m) (iterDur a (m + 1)),
        lt_min (iterDur_pos ha.1 m) (iterDur_pos ha.1 (m + 1)), fun s hs hst hdist ↦ ?_⟩
      rw [abs_lt] at hdist
      rcases lt_or_gt_of_ne hst with hsm | hsp
      · refine hne_on_Ioo m s ⟨?_, htk ▸ hsm⟩
        rw [htk, iterStart_succ] at hdist
        linarith [hdist.1, min_le_left (iterDur a m) (iterDur a (m + 1))]
      · refine hne_on_Ioo (m + 1) s ⟨htk ▸ hsp, ?_⟩
        rw [htk] at hdist; rw [iterStart_succ a (m + 1)]
        linarith [hdist.2, min_le_right (iterDur a m) (iterDur a (m + 1))]

private lemma iterCurve_mem_ball {F : PlanarSwitchedField} {H : ℝ → ℝ} {a r ε : ℝ}
    (hP : IsSymmPot F H r) (ha : a ∈ Ioo 0 r) (hε : 0 < ε) (ha_lt : a < ε) (hHa_lt : H (-a) < ε)
    {t : ℝ} (ht : t ∈ Icc 0 (∑' k : ℕ, iterDur a k)) :
    iterCurve H a t ∈ ball (0 : ℝ × ℝ) ε := by
  have ha1 : a < 1 := ha.2.trans hP.2.1
  rcases eq_or_lt_of_le ht.2 with rfl | htT
  · simpa [iterCurve_end_eq ha.1 ha1, mem_ball_zero_iff] using hε
  · set k := iterIndex a t
    have hk_spec := iterIndex_spec ha.1 ha1 ht.1 htT
    have hbd := iterArc_bounds hP ha k
      ⟨sub_nonneg.mpr hk_spec.1, by linarith [hk_spec.2, iterStart_succ a k]⟩
    have hseq_le : iterSeq a k ≤ a := iterSeq_le_self ha.1.le ha1.le k
    have hH_le : H (-iterSeq a k) ≤ H (-a) :=
      hP.2.2.2.2.1.antitoneOn ⟨by linarith [ha.2], (neg_lt_zero.mpr ha.1).le⟩
        ⟨by linarith [hseq_le, ha.2], (neg_lt_zero.mpr (iterSeq_pos ha.1 k)).le⟩
        (neg_le_neg hseq_le)
    rw [iterCurve_eq_iterArc ha.1 ha1 hk_spec.1 hk_spec.2, mem_ball_zero_iff, Prod.norm_def,
      Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
    exact ⟨hbd.1.trans_lt (hseq_le.trans_lt ha_lt), hbd.2.1.trans_lt (hH_le.trans_lt hHa_lt)⟩

private lemma isPiecewiseCrossingSol_neg {F : PlanarSwitchedField} {H : ℝ → ℝ} {r : ℝ}
    (hP : IsSymmPot F H r) {I : Set ℝ} {γ : ℝ → ℝ × ℝ} (hγ : IsPiecewiseCrossingSol F I γ) :
    IsPiecewiseCrossingSol F I (fun t ↦ -γ t) := by
  refine ⟨hγ.1.neg, ?_, ?_, ?_⟩
  · intro t ht hy
    refine (hγ.2.2.1 t ht (by simpa using hy)).neg.congr_deriv ?_
    ext <;> simp [PlanarSwitchedField.upperVec_apply, PlanarSwitchedField.lowerVec_apply,
      hP.2.2.2.2.2.2.2]
  · intro t ht hy
    refine (hγ.2.1 t ht (by simpa using hy)).neg.congr_deriv ?_
    ext <;> simp [PlanarSwitchedField.upperVec_apply, PlanarSwitchedField.lowerVec_apply,
      hP.2.2.2.2.2.2.2]
  · intro t ht hy0 hne
    obtain ⟨ε, hε, hloc⟩ := hγ.2.2.2 t ht (by simpa using hy0) (fun h ↦ hne (by simp [h]))
    exact ⟨ε, hε, fun s hs hst hdist ↦ by simpa using hloc s hs hst hdist⟩

private lemma glue_hasDerivWithinAt_aux {t₀ T₁ : ℝ} {γ₀ γ₁ : ℝ → ℝ × ℝ} {v : ℝ × ℝ → ℝ × ℝ}
    {P : ℝ → Prop} (hP0 : ¬ P 0)
    (h0 : ∀ t ∈ Icc 0 t₀, P (γ₀ t).2 → HasDerivWithinAt γ₀ (v (γ₀ t)) (Icc 0 t₀) t)
    (h1 : ∀ t ∈ Icc 0 T₁, P (γ₁ t).2 → HasDerivWithinAt γ₁ (v (γ₁ t)) (Icc 0 T₁) t)
    (hy : (γ₀ t₀).2 = 0) {t : ℝ} (ht : t ∈ Icc 0 (t₀ + T₁))
    (hPt : P (if t ≤ t₀ then γ₀ t else γ₁ (t - t₀)).2) :
    HasDerivWithinAt (fun s ↦ if s ≤ t₀ then γ₀ s else γ₁ (s - t₀))
      (v (if t ≤ t₀ then γ₀ t else γ₁ (t - t₀))) (Icc 0 (t₀ + T₁)) t := by
  let γ : ℝ → ℝ × ℝ := fun s ↦ if s ≤ t₀ then γ₀ s else γ₁ (s - t₀)
  change HasDerivWithinAt γ (v (γ t)) (Icc 0 (t₀ + T₁)) t
  have hne_t : t ≠ t₀ := fun h ↦ hP0 (by simpa [γ, h, hy] using hPt)
  rcases lt_or_gt_of_ne hne_t with hlt | hgt
  · have hd0 := h0 t ⟨ht.1, hlt.le⟩ (by simpa [γ, hlt.le] using hPt)
    have hev : γ =ᶠ[𝓝[Icc 0 (t₀ + T₁)] t] γ₀ := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
      simp [γ, (mem_Iio.mp hs).le]
    have hmem : Icc 0 t₀ ∈ 𝓝[Icc 0 (t₀ + T₁)] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Iio t₀, Iio_mem_nhds hlt, fun _ hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
    exact ((hd0.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hev
      (by simp [γ, hlt.le])).congr_deriv (by simp [γ, hlt.le])
  · have hd1 := h1 (t - t₀) ⟨sub_nonneg.mpr hgt.le, by linarith [ht.2]⟩
      (by simpa [γ, hgt.not_ge] using hPt)
    have hsub : HasDerivWithinAt (fun s ↦ γ₁ (s - t₀)) (v (γ t)) (Icc t₀ (t₀ + T₁)) t := by
      have hd_sub : HasDerivWithinAt (fun s : ℝ ↦ s - t₀) 1 (Icc t₀ (t₀ + T₁)) t :=
        ((hasDerivAt_id t).sub_const t₀).hasDerivWithinAt
      have hmap : MapsTo (fun s : ℝ ↦ s - t₀) (Icc t₀ (t₀ + T₁)) (Icc 0 T₁) :=
        fun _ hs ↦ ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
      have hc := hd1.scomp t hd_sub hmap
      simpa [γ, hgt.not_ge, Function.comp_def] using hc
    have hev : γ =ᶠ[𝓝[Icc 0 (t₀ + T₁)] t] fun s ↦ γ₁ (s - t₀) := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s hs
      simp [γ, (mem_Ioi.mp hs).not_ge]
    have hmem : Icc t₀ (t₀ + T₁) ∈ 𝓝[Icc 0 (t₀ + T₁)] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Ioi t₀, Ioi_mem_nhds hgt, fun _ hs ↦ ⟨hs.1.le, hs.2.2⟩⟩
    exact (hsub.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hev (by simp [γ, hgt.not_ge])

private lemma glue_isPiecewiseCrossingSol {F : PlanarSwitchedField} {t₀ T₁ : ℝ}
    (ht₀ : 0 < t₀) (hT₁ : 0 ≤ T₁) {γ₀ γ₁ : ℝ → ℝ × ℝ}
    (hγ₀ : IsPiecewiseCrossingSol F (Icc 0 t₀) γ₀)
    (hγ₁ : IsPiecewiseCrossingSol F (Icc 0 T₁) γ₁)
    (hglue : γ₀ t₀ = γ₁ 0) (hy : (γ₀ t₀).2 = 0) (hne : γ₀ t₀ ≠ (0, 0)) :
    IsPiecewiseCrossingSol F (Icc 0 (t₀ + T₁)) (fun t ↦ if t ≤ t₀ then γ₀ t else γ₁ (t - t₀)) := by
  let γ : ℝ → ℝ × ℝ := fun t ↦ if t ≤ t₀ then γ₀ t else γ₁ (t - t₀)
  change IsPiecewiseCrossingSol F (Icc 0 (t₀ + T₁)) γ
  have hcont0 : ContinuousOn γ (Icc 0 t₀) := hγ₀.1.congr fun t ht ↦ by simp [γ, ht.2]
  have hsub_cont : ContinuousOn (fun t : ℝ ↦ t - t₀) (Icc t₀ (t₀ + T₁)) :=
    continuousOn_id.sub continuousOn_const
  have hcont1 : ContinuousOn γ (Icc t₀ (t₀ + T₁)) :=
    (hγ₁.1.comp hsub_cont fun t ht ↦ ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩).congr fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · simp [γ, hglue]
      · simp [γ, hgt.not_ge]
  have hunion : Icc 0 t₀ ∪ Icc t₀ (t₀ + T₁) = Icc 0 (t₀ + T₁) :=
    Icc_union_Icc_eq_Icc ht₀.le (le_add_of_nonneg_right hT₁)
  have hcont : ContinuousOn γ (Icc 0 (t₀ + T₁)) :=
    hunion ▸ hcont0.union_of_isClosed hcont1 isClosed_Icc isClosed_Icc
  refine ⟨hcont,
    fun t ht hy_pos ↦ glue_hasDerivWithinAt_aux (P := (0 < ·)) (lt_irrefl 0) hγ₀.2.1 hγ₁.2.1 hy ht
      hy_pos,
    fun t ht hy_neg ↦ glue_hasDerivWithinAt_aux (P := (· < 0)) (lt_irrefl 0) hγ₀.2.2.1 hγ₁.2.2.1 hy
      ht hy_neg,
    fun t ht hy0 hne_t ↦ ?_⟩
  rcases lt_trichotomy t t₀ with hlt | heq | hgt
  · obtain ⟨ε, hε, hloc⟩ := hγ₀.2.2.2 t ⟨ht.1, hlt.le⟩ (by simpa [γ, hlt.le] using hy0)
      (by simpa [γ, hlt.le] using hne_t)
    refine ⟨min ε (t₀ - t), lt_min hε (sub_pos.mpr hlt), fun s hs hst hd ↦ ?_⟩
    have hs_lt : s < t₀ := by linarith [(abs_lt.mp hd).2, min_le_right ε (t₀ - t)]
    simpa [γ, hs_lt.le] using hloc s ⟨hs.1, hs_lt.le⟩ hst (hd.trans_le (min_le_left _ _))
  · obtain ⟨ε₀, hε₀, hloc₀⟩ := hγ₀.2.2.2 t₀ ⟨ht₀.le, le_rfl⟩ hy hne
    obtain ⟨ε₁, hε₁, hloc₁⟩ := hγ₁.2.2.2 0 ⟨le_rfl, hT₁⟩ (hglue ▸ hy) (hglue ▸ hne)
    refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun s hs hst hd ↦ ?_⟩
    rw [heq] at hst hd
    rcases lt_or_gt_of_ne hst with hslt | hsgt
    · simpa [γ, hslt.le] using hloc₀ s ⟨hs.1, hslt.le⟩ hst (hd.trans_le (min_le_left _ _))
    · simpa [γ, hsgt.not_ge] using hloc₁ (s - t₀) ⟨sub_nonneg.mpr hsgt.le, by linarith [hs.2]⟩
        (sub_ne_zero.mpr hst) (by simpa using hd.trans_le (min_le_right _ _))
  · obtain ⟨ε, hε, hloc⟩ := hγ₁.2.2.2 (t - t₀) ⟨sub_nonneg.mpr hgt.le, by linarith [ht.2]⟩
      (by simpa [γ, hgt.not_ge] using hy0) (by simpa [γ, hgt.not_ge] using hne_t)
    refine ⟨min ε (t - t₀), lt_min hε (sub_pos.mpr hgt), fun s hs hst hd ↦ ?_⟩
    have hs_gt : t₀ < s := by linarith [(abs_lt.mp hd).1, min_le_right ε (t - t₀)]
    simpa [γ, hs_gt.not_ge] using hloc (s - t₀) ⟨sub_nonneg.mpr hs_gt.le, by linarith [hs.2]⟩
      (fun h ↦ hst (by linarith)) (by
        rw [show (s - t₀) - (t - t₀) = s - t by ring]; exact hd.trans_le (min_le_left _ _))

private lemma reachesOrigin_upper_of_symmPotential {F : PlanarSwitchedField} {H : ℝ → ℝ}
    {r ε x₀ y₀ : ℝ} (hP : IsSymmPot F H r) (hε : 0 < ε) (hrε : r < ε) (hHrε : H (-r) < ε)
    (hx₀ : |x₀| < r) (hy₀ : 0 < y₀) (hc₀_lt : y₀ + H x₀ < min (H r) ε) :
    ReachesOriginInFiniteTimeOn F (ball (0 : ℝ × ℝ) ε) (x₀, y₀) := by
  let c₀ := y₀ + H x₀
  have hHx₀_nn := hP.nonneg hx₀.le
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Icc hP.1.le hP.2.2.1.continuous.continuousOn
    (by rw [hP.2.2.2.1]; exact ⟨by linarith, (hc₀_lt.trans_le (min_le_left _ _)).le⟩)
  have hx₁_pos : 0 < x₁ := lt_of_le_of_ne hx₁_mem.1 fun h0 ↦ by
    rw [← h0, hP.2.2.2.1] at hx₁_eq; linarith
  have hx₁_lt : x₁ < r := lt_of_le_of_ne hx₁_mem.2 fun hr ↦ by
    rw [hr] at hx₁_eq; linarith [hc₀_lt.trans_le (min_le_left _ _)]
  have hx₀_lt_x₁ : x₀ < x₁ := by
    rcases le_or_gt x₀ 0 with hx | hx
    · exact hx.trans_lt hx₁_pos
    · by_contra hle
      have := hP.2.2.2.2.2.1.monotoneOn ⟨hx₁_pos.le, hx₁_lt.le⟩ ⟨hx.le, (abs_lt.mp hx₀).2.le⟩
        (not_lt.mp hle)
      change H x₁ = y₀ + H x₀ at hx₁_eq; linarith
  let t₀ := x₁ - x₀
  have ht₀_pos : 0 < t₀ := sub_pos.mpr hx₀_lt_x₁
  have hH_box_lt : ∀ t ∈ Ico 0 t₀, H (x₀ + t) < c₀ := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [c₀, hy₀]
    · rcases le_or_gt (x₀ + t) 0 with hu | hu
      · have := hP.2.2.2.2.1 ⟨(abs_lt.mp hx₀).1.le, by linarith [ht_pos, hu]⟩
          ⟨by linarith [(abs_lt.mp hx₀).1, ht_pos], hu⟩ (by linarith [ht_pos])
        change H (x₀ + t) < H x₀ at this; dsimp [c₀]; linarith
      · have := hP.2.2.2.2.2.1 ⟨hu.le, by linarith [ht.2, hx₁_lt]⟩ ⟨hx₁_pos.le, hx₁_lt.le⟩
          (by dsimp [t₀] at ht; linarith [ht.2])
        linarith
  have hH_box_le : ∀ t ∈ Icc 0 t₀, H (x₀ + t) ≤ c₀ := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rw [show x₀ + t₀ = x₁ by dsimp [t₀]; ring, hx₁_eq]
    · exact (hH_box_lt t ⟨ht.1, hlt⟩).le
  let γ₀ : ℝ → ℝ × ℝ := fun t ↦ (x₀ + t, c₀ - H (x₀ + t))
  have hdiffH : Differentiable ℝ H := hP.2.2.1.differentiable one_ne_zero
  have hγ₀_sol : IsPiecewiseCrossingSol F (Icc 0 t₀) γ₀ := by
    refine ⟨((continuous_const.add continuous_id).prodMk (continuous_const.sub
      (hP.2.2.1.continuous.comp (continuous_const.add continuous_id)))).continuousOn,
      ?_, fun t ht hy_neg ↦ False.elim (by linarith [hH_box_le t ht]), ?_⟩
    · intro t _ _
      have hd1 : HasDerivAt (fun s ↦ x₀ + s) 1 t := by simpa using (hasDerivAt_id t).const_add x₀
      have hd2 : HasDerivAt (fun s ↦ c₀ - H (x₀ + s)) (-deriv H (x₀ + t)) t := by
        simpa using ((hdiffH (x₀ + t)).hasDerivAt.comp t hd1).const_sub c₀
      exact (hd1.prodMk hd2).congr_deriv
        (by ext <;> simp [PlanarSwitchedField.upperVec_apply, hP.2.2.2.2.2.2.2, γ₀])
        |>.hasDerivWithinAt
    · intro t ht hy0 _
      have htt₀ : t = t₀ := by
        by_contra hne; linarith [hH_box_lt t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩]
      exact ⟨t₀, ht₀_pos, fun s hs hst _ ↦ by
        linarith [hH_box_lt s ⟨hs.1, lt_of_le_of_ne hs.2 (by rwa [← htt₀])⟩]⟩
  have hγ₀_ball : ∀ t ∈ Icc 0 t₀, γ₀ t ∈ ball (0 : ℝ × ℝ) ε := fun t ht ↦ by
    have hxt_abs : |x₀ + t| < r := abs_lt.mpr
      ⟨by linarith [(abs_lt.mp hx₀).1, ht.1], by dsimp [t₀] at ht; linarith [ht.2, hx₁_lt]⟩
    rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
    exact ⟨hxt_abs.trans hrε, by
      rw [abs_of_nonneg (sub_nonneg.mpr (hH_box_le t ht))]
      linarith [hc₀_lt.trans_le (min_le_right _ _), hP.nonneg hxt_abs.le]⟩
  let T₁ := ∑' k : ℕ, iterDur x₁ k
  let η : ℝ → ℝ × ℝ := fun s ↦ -iterCurve H x₁ s
  have hη_sol :=
    isPiecewiseCrossingSol_neg hP (iterCurve_isPiecewiseCrossingSol hP ⟨hx₁_pos, hx₁_lt⟩)
  have hHx₁_lt : H (-x₁) < ε :=
    (hP.2.2.2.2.1 ⟨le_rfl, (neg_lt_zero.mpr hP.1).le⟩
      ⟨neg_le_neg hx₁_lt.le, (neg_lt_zero.mpr hx₁_pos).le⟩ (neg_lt_neg hx₁_lt)).trans hHrε
  have hx₁1 : x₁ < 1 := hx₁_lt.trans hP.2.1
  have hη_0 : η 0 = (x₁, 0) := by
    have h0 := iterCurve_eq_iterArc (H := H) hx₁_pos hx₁1 (k := 0) (t := 0)
      (iterStart_zero x₁).le
      (by simpa [iterStart_succ, iterStart_zero] using iterDur_pos hx₁_pos 0)
    simp [η, h0, iterArc, iterStart_zero, iterSeq_zero]
  have hγ₀_end : γ₀ t₀ = (x₁, 0) := by
    dsimp [γ₀, t₀]; rw [add_sub_cancel, hx₁_eq, sub_self]
  have hT₁_nn : 0 ≤ T₁ := tsum_nonneg fun k ↦ (iterDur_pos hx₁_pos k).le
  refine ⟨t₀ + T₁, by linarith, fun t ↦ if t ≤ t₀ then γ₀ t else η (t - t₀),
    glue_isPiecewiseCrossingSol ht₀_pos hT₁_nn hγ₀_sol hη_sol (by rw [hγ₀_end, hη_0])
      (by rw [hγ₀_end]) (by rw [hγ₀_end]; simp [hx₁_pos.ne']),
    by simp [ht₀_pos.le, γ₀, c₀], ?_, ?_⟩
  · have hT₁_pos : 0 < T₁ := lt_of_lt_of_le (iterDur_pos hx₁_pos 0)
      ((summable_iterDur hx₁_pos.le hx₁1).le_tsum 0 fun _ _ ↦ (iterDur_pos hx₁_pos _).le)
    have hnot : ¬ t₀ + T₁ ≤ t₀ := by linarith
    dsimp only [η, T₁]
    rw [ite_eq_right hnot, add_sub_cancel_left, iterCurve_end_eq hx₁_pos hx₁1]; simp
  · intro t ht
    by_cases hle : t ≤ t₀
    · simp [hle, hγ₀_ball t ⟨ht.1, hle⟩]
    · simp only [hle, ↓reduceIte, η, mem_ball_zero_iff, norm_neg]
      exact mem_ball_zero_iff.mp <| iterCurve_mem_ball hP ⟨hx₁_pos, hx₁_lt⟩ hε
        (hx₁_lt.trans hrε) hHx₁_lt ⟨by linarith [not_le.mp hle], by linarith [ht.2]⟩

private lemma reachesOrigin_axis_neg_of_symmPotential {F : PlanarSwitchedField} {H : ℝ → ℝ}
    {a r ε : ℝ} (hP : IsSymmPot F H r) (hε : 0 < ε) (hrε : r < ε) (hHrε : H (-r) < ε)
    (ha : a ∈ Ioo 0 r) :
    ReachesOriginInFiniteTimeOn F (ball (0 : ℝ × ℝ) ε) (-a, 0) := by
  have ha1 : a < 1 := ha.2.trans hP.2.1
  have hHa_lt : H (-a) < ε :=
    (hP.2.2.2.2.1 ⟨le_rfl, (neg_lt_zero.mpr hP.1).le⟩
      ⟨neg_le_neg ha.2.le, (neg_lt_zero.mpr ha.1).le⟩ (neg_lt_neg ha.2)).trans hHrε
  refine ⟨∑' k : ℕ, iterDur a k, tsum_nonneg fun k ↦ (iterDur_pos ha.1 k).le, iterCurve H a,
    iterCurve_isPiecewiseCrossingSol hP ha, ?_, iterCurve_end_eq ha.1 ha1,
    fun _ ht ↦ iterCurve_mem_ball hP ha hε (ha.2.trans hrε) hHa_lt ht⟩
  have h0 := iterCurve_eq_iterArc (H := H) ha.1 ha1 (k := 0) (t := 0)
    (iterStart_zero a).le (by simpa [iterStart_succ, iterStart_zero] using iterDur_pos ha.1 0)
  simp [h0, iterArc, iterStart_zero, iterSeq_zero]

private lemma reachesOrigin_of_symmPotential_box {F : PlanarSwitchedField} {H : ℝ → ℝ}
    {r ε : ℝ} (hP : IsSymmPot F H r) (hε : 0 < ε) (hrε : r < ε) (hHrε : H (-r) < ε)
    {z₀ : ℝ × ℝ} (hx₀ : |z₀.1| < r)
    (hc1 : |z₀.2| + H z₀.1 < min (H r) ε) (hc2 : |z₀.2| + H (-z₀.1) < min (H r) ε) :
    ReachesOriginInFiniteTimeOn F (ball (0 : ℝ × ℝ) ε) z₀ := by
  have neg_sol : ∀ {w : ℝ × ℝ},
      ReachesOriginInFiniteTimeOn F (ball (0 : ℝ × ℝ) ε) (-w) →
      ReachesOriginInFiniteTimeOn F (ball (0 : ℝ × ℝ) ε) w := by
    rintro w ⟨T, hT, γ, hsol, hg0, hgT, hball⟩
    exact ⟨T, hT, fun t ↦ -γ t, isPiecewiseCrossingSol_neg hP hsol,
      by simp [hg0], by simp [hgT], fun t ht ↦ by simpa [mem_ball_zero_iff] using hball t ht⟩
  rcases z₀ with ⟨x, y⟩
  dsimp only at hx₀ hc1 hc2
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · exact neg_sol <| reachesOrigin_upper_of_symmPotential hP hε hrε hHrε
      (by simpa using hx₀) (neg_pos.mpr hy_neg) (by simpa [abs_of_neg hy_neg] using hc2)
  · rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · simpa using reachesOrigin_axis_neg_of_symmPotential hP hε hrε hHrε
        ⟨neg_pos.mpr hx_neg, by simpa [abs_of_neg hx_neg] using hx₀⟩
    · exact ⟨0, le_rfl, fun _ ↦ (0, 0),
        ⟨continuousOn_const, fun _ _ hy ↦ False.elim (lt_irrefl 0 hy),
          fun _ _ hy ↦ False.elim (lt_irrefl 0 hy), fun _ _ _ hne ↦ False.elim (hne rfl)⟩,
        rfl, rfl, fun _ _ ↦ by simpa [mem_ball_zero_iff] using hε⟩
    · exact neg_sol <| by
        simpa using reachesOrigin_axis_neg_of_symmPotential hP hε hrε hHrε
          ⟨hx_pos, by simpa [abs_of_pos hx_pos] using hx₀⟩
  · exact reachesOrigin_upper_of_symmPotential hP hε hrε hHrε hx₀ hy_pos
      (by simpa [abs_of_pos hy_pos] using hc1)

private lemma reachesOriginInFiniteTimeOn_of_symmPotential {F : PlanarSwitchedField} {H : ℝ → ℝ}
    {r : ℝ} (hP : IsSymmPot F H r) :
    ∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∃ U ∈ 𝓝 (0 : ℝ × ℝ), U ⊆ W ∧
      ∀ z₀ ∈ U, ReachesOriginInFiniteTimeOn F W z₀ := by
  intro W hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
  have hr0 : 0 < r := hP.1
  have hH_at0 : Tendsto (fun t ↦ H (-t)) (𝓝 0) (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    simpa [Function.comp_def, hP.2.2.2.1] using
      (hP.2.2.1.continuous.continuousAt (x := 0)).tendsto.comp hneg
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hH_at0.eventually (Iio_mem_nhds hε))
  let r₁ := min (r / 2) (min (ε / 2) (δ / 2))
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hr₁_le_r : r₁ ≤ r := (min_le_left _ _).trans (by linarith)
  have hr₁_ltε : r₁ < ε := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hHr₁_ltε : H (-r₁) < ε := hδ_sub (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hr₁_pos]
    exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith)))
  have hHr₁_pos : 0 < H r₁ := by
    simpa [hP.2.2.2.1] using hP.2.2.2.2.2.1 ⟨le_rfl, hr0.le⟩ ⟨hr₁_pos.le, hr₁_le_r⟩ hr₁_pos
  let m := min (H r₁) ε
  have hm_pos : 0 < m := lt_min hHr₁_pos hε
  have hev1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), |z.2| + H z.1 < m :=
    (continuous_snd.abs.add (hP.2.2.1.continuous.comp continuous_fst)).continuousAt.eventually
      (Iio_mem_nhds (by simpa [hP.2.2.2.1] using hm_pos))
  have hev2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), |z.2| + H (-z.1) < m :=
    (continuous_snd.abs.add (hP.2.2.1.continuous.comp continuous_fst.neg)).continuousAt.eventually
      (Iio_mem_nhds (by simpa [hP.2.2.2.1] using hm_pos))
  obtain ⟨ρ₁, hρ₁, hsub1⟩ := Metric.mem_nhds_iff.mp (hev1.and hev2)
  refine ⟨ball (0 : ℝ × ℝ) (min r₁ ρ₁), ball_mem_nhds 0 (lt_min hr₁_pos hρ₁),
    (ball_subset_ball ((min_le_left _ _).trans hr₁_ltε.le)).trans hball, fun z₀ hz₀ ↦ ?_⟩
  rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hz₀
  have h2 := hsub1 (mem_ball_zero_iff.mpr <| by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
    exact ⟨hz₀.1.trans_le (min_le_right _ _), hz₀.2.trans_le (min_le_right _ _)⟩)
  obtain ⟨T, hT, γ, hsol, hg0, hgT, hball_ε⟩ :=
    reachesOrigin_of_symmPotential_box (hP.shrink hr₁_pos hr₁_le_r) hε hr₁_ltε hHr₁_ltε
      (hz₀.1.trans_le (min_le_left _ _)) h2.1 h2.2
  exact ⟨T, hT, γ, hsol, hg0, hgT, fun t ht ↦ hball (hball_ε t ht)⟩

private lemma returnMaps_of_symmPotential {F : PlanarSwitchedField} {H : ℝ → ℝ} {r x₀ : ℝ}
    (hP : IsSymmPot F H r) (hF_cd_u : ContDiff ℝ 1 F.upperVec) (hF_cd_l : ContDiff ℝ 1 F.lowerVec)
    (hx₀_pos : 0 < x₀) (hx₀_le : x₀ ≤ r) (hx₀_sq_le : x₀ ^ 2 ≤ r) :
    upperReturnMap F (-x₀) = x₀ ^ 2 ∧ lowerReturnMap F x₀ = -(x₀ ^ 2) := by
  have hdiffH : Differentiable ℝ H := hP.2.2.1.differentiable one_ne_zero
  let T := x₀ + x₀ ^ 2
  have hT_pos : 0 < T := by positivity
  have hHeq : H (-x₀) = H (x₀ ^ 2) := hP.2.2.2.2.2.2.1 x₀ ⟨hx₀_pos.le, hx₀_le⟩
  have hpos_arc : ∀ t ∈ Ioo 0 T, 0 < H (-x₀) - H (-x₀ + t) := fun t ht ↦ by
    have hu1 : -x₀ < -x₀ + t := by linarith [ht.1]
    have hu2 : -x₀ + t < x₀ ^ 2 := by dsimp [T] at ht; linarith [ht.2]
    rcases le_or_gt (-x₀ + t) 0 with hu0 | hu0
    · exact sub_pos.mpr (hP.2.2.2.2.1 ⟨neg_le_neg hx₀_le, (neg_lt_zero.mpr hx₀_pos).le⟩
        ⟨by linarith [hu1, hx₀_le], hu0⟩ hu1)
    · have h1 := hP.2.2.2.2.2.1 ⟨hu0.le, hu2.le.trans hx₀_sq_le⟩ ⟨sq_nonneg x₀, hx₀_sq_le⟩ hu2
      rw [← hHeq] at h1; exact sub_pos.mpr h1
  let γu : ℝ → ℝ × ℝ := fun t ↦ (-x₀ + t, H (-x₀) - H (-x₀ + t))
  have hT_eq : -x₀ + T = x₀ ^ 2 := by dsimp [T]; ring
  have hγu : IsUpperOrbitArc F 0 T γu := by
    refine ⟨hT_pos, ((continuous_const.add continuous_id).prodMk
      (continuous_const.sub (hP.2.2.1.continuous.comp
        (continuous_const.add continuous_id)))).continuousOn,
      fun t ht ↦ ⟨hpos_arc t ht, ?_⟩, by simp [γu], by simp [γu, hT_eq, hHeq]⟩
    have hd1 : HasDerivAt (fun s ↦ -x₀ + s) 1 t := by simpa using (hasDerivAt_id t).const_add (-x₀)
    have hd2 : HasDerivAt (fun s ↦ H (-x₀) - H (-x₀ + s)) (-deriv H (-x₀ + t)) t := by
      simpa using ((hdiffH (-x₀ + t)).hasDerivAt.comp t hd1).const_sub (H (-x₀))
    exact (hd1.prodMk hd2).congr_deriv
      (by ext <;> simp [PlanarSwitchedField.upperVec_apply, hP.2.2.2.2.2.2.2, γu])
  let γl : ℝ → ℝ × ℝ := fun t ↦ (x₀ - t, H (-x₀ + t) - H (-x₀))
  have hγl : IsLowerOrbitArc F 0 T γl := by
    refine ⟨hT_pos, ((continuous_const.sub continuous_id).prodMk
      ((hP.2.2.1.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const)).continuousOn,
      fun t ht ↦ ⟨sub_neg.mpr (sub_pos.mp (hpos_arc t ht)), ?_⟩, by simp [γl],
      by simp [γl, hT_eq, hHeq]⟩
    have hd1 : HasDerivAt (fun s ↦ x₀ - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub x₀
    have hd2 : HasDerivAt (fun s ↦ -x₀ + s) 1 t := by simpa using (hasDerivAt_id t).const_add (-x₀)
    have hd3 : HasDerivAt (fun s ↦ H (-x₀ + s) - H (-x₀)) (deriv H (-x₀ + t)) t := by
      simpa using ((hdiffH (-x₀ + t)).hasDerivAt.comp t hd2).sub_const (H (-x₀))
    exact (hd1.prodMk hd3).congr_deriv (by
      ext <;> simp [PlanarSwitchedField.lowerVec_apply, hP.2.2.2.2.2.2.2, γl]; ring_nf)
  exact ⟨(upperReturnMap_eq_of_connects (neg_lt_zero.mpr hx₀_pos) (sq_pos_of_pos hx₀_pos)
      ⟨0, T, γu, hγu, fun _ _ ↦ hF_cd_u.contDiffAt, by simp [γu],
        by simp [γu, hT_eq, hHeq]⟩).1,
    (lowerReturnMap_eq_of_connects hx₀_pos (neg_lt_zero.mpr (sq_pos_of_pos hx₀_pos))
      ⟨0, T, γl, hγl, fun _ _ ↦ hF_cd_l.contDiffAt, by simp [γl],
        by simp [γl, show x₀ - T = -(x₀ ^ 2) by dsimp [T]; ring, hT_eq, hHeq]⟩).1⟩

private lemma powPot_isSymmPot {p : ℕ} (hp : 1 ≤ p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsSymmPot (sewedFocFiniteField p) (powPot p) r := by
  refine ⟨hr0, hr1, (contDiff_powPot hp).of_le (by exact_mod_cast (by omega : 1 ≤ 2 * p - 1)),
    by simp [powPot_def, zero_pow (by omega : 2 * p ≠ 0)], ?_, ?_, ?_,
    sewedFocFiniteField_pPlus p, sewedFocFiniteField_qPlus_eq_neg_deriv hp,
    sewedFocFiniteField_pMinus p, sewedFocFiniteField_qMinus_eq_deriv_neg hp⟩
  · refine strictAntiOn_of_deriv_neg (convex_Icc (-r) 0)
      (contDiff_powPot hp).continuous.continuousOn fun x hx ↦ ?_
    have hx_neg : x < 0 := (interior_Icc.subset hx).2
    rw [(hasDerivAt_powPot hp x).deriv, heaviside_of_neg hx_neg,
      heaviside_of_nonneg (neg_nonneg.mpr hx_neg.le), mul_zero, zero_add, mul_one]
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    exact mul_neg_of_pos_of_neg (by positivity)
      (Odd.pow_neg ⟨2 * p - 1, by omega⟩ hx_neg)
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 r) (contDiff_powPot hp).continuous.continuousOn
      fun x hx ↦ ?_
    have hx_pos : 0 < x := (interior_Icc.subset hx).1
    rw [(hasDerivAt_powPot hp x).deriv, heaviside_of_nonneg hx_pos.le,
      heaviside_of_neg (neg_lt_zero.mpr hx_pos), mul_zero, add_zero, mul_one]
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    exact mul_pos (by positivity) (pow_pos hx_pos _)
  · intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hxp
    · simp [powPot_def]
    · rw [powPot_def, ite_eq_left (neg_lt_zero.mpr hxp),
        powPot_def, ite_eq_right (not_lt.mpr (sq_pos_of_pos hxp).le),
        (show Even (4 * p) from ⟨2 * p, by ring⟩).neg_pow, ← pow_mul,
        show 2 * (2 * p) = 4 * p by ring]

private lemma sewedFocFiniteField_returnMaps {p : ℕ} (hp : 2 ≤ p) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo 0 (1 / 2)) :
    upperReturnMap (sewedFocFiniteField p) (-x₀) = x₀ ^ 2 ∧
    lowerReturnMap (sewedFocFiniteField p) x₀ = -(x₀ ^ 2) := by
  have hp1 : 1 ≤ p := by omega
  have hx₀_sq : x₀ ^ 2 ≤ 3 / 4 := by nlinarith [hx₀.1, hx₀.2]
  exact returnMaps_of_symmPotential
    (powPot_isSymmPot hp1 (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1))
    ((contDiff_sewedFocFiniteField_upper hp).of_le (by exact_mod_cast (by omega : 1 ≤ 2 * p - 2)))
    ((contDiff_sewedFocFiniteField_lower hp).of_le (by exact_mod_cast (by omega : 1 ≤ 2 * p - 2)))
    hx₀.1 (hx₀.2.le.trans (by norm_num)) hx₀_sq

/-- Exact upper half-plane return map Eq. (14) for `sewedFocFiniteField p` (`p ≥ 2`):
`σ⁺(-x₀) = x₀²` for `x₀ ∈ (0, 1 / 2)`. -/
theorem sewedFocFiniteField_upperReturnMap {p : ℕ} (hp : 2 ≤ p) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo 0 (1 / 2)) :
    upperReturnMap (sewedFocFiniteField p) (-x₀) = x₀ ^ 2 :=
  (sewedFocFiniteField_returnMaps hp hx₀).1

/-- Exact lower half-plane return map for `sewedFocFiniteField p` (`p ≥ 2`):
`σ⁻(x₀) = -x₀²` for `x₀ ∈ (0, 1 / 2)`. -/
theorem sewedFocFiniteField_lowerReturnMap {p : ℕ} (hp : 2 ≤ p) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo 0 (1 / 2)) :
    lowerReturnMap (sewedFocFiniteField p) x₀ = -(x₀ ^ 2) :=
  (sewedFocFiniteField_returnMaps hp hx₀).2

/-- Exact finite approach time Eq. (15) for `sewedFocFiniteField p` (`p ≥ 2`): starting
at `(-x₀, 0)` with `x₀ ∈ (0, 1/2)`, a piecewise crossing solution inside `ball 0 1` hits `(0, 0)`
at time `T = x₀ + 2 * ∑' r : ℕ, x₀ ^ (2 ^ (r + 1))`. -/
theorem sewedFocFiniteField_totalTime {p : ℕ} (hp : 2 ≤ p) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo 0 (1 / 2)) :
    let T : ℝ := x₀ + 2 * ∑' r : ℕ, x₀ ^ (2 ^ (r + 1))
    0 < T ∧ ∃ γ : ℝ → ℝ × ℝ,
      IsPiecewiseCrossingSol (sewedFocFiniteField p) (Icc 0 T) γ ∧
      γ 0 = (-x₀, 0) ∧ γ T = (0, 0) ∧
      (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) 1) := by
  have hp1 : 1 ≤ p := by omega
  have hx₀_lt1 : x₀ < 1 := hx₀.2.trans (by norm_num)
  have hT_eq : (∑' k : ℕ, iterDur x₀ k) = x₀ + 2 * ∑' r : ℕ, x₀ ^ (2 ^ (r + 1)) :=
    tsum_iterDur hx₀.1.le hx₀_lt1
  have hT_pos : 0 < x₀ + 2 * ∑' r : ℕ, x₀ ^ (2 ^ (r + 1)) := by
    rw [← hT_eq]
    exact lt_of_lt_of_le (iterDur_pos hx₀.1 0)
      ((summable_iterDur hx₀.1.le hx₀_lt1).le_tsum 0 fun _ _ ↦ (iterDur_pos hx₀.1 _).le)
  have hP := powPot_isSymmPot hp1 (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
  have hx₀_r : x₀ ∈ Ioo 0 (3 / 4 : ℝ) := ⟨hx₀.1, hx₀.2.trans (by norm_num)⟩
  have hHr : powPot p (-x₀) < 1 := by
    rw [powPot_def, ite_eq_left (neg_lt_zero.mpr hx₀.1),
      (show Even (4 * p) from ⟨2 * p, by ring⟩).neg_pow]
    exact pow_lt_one₀ hx₀.1.le hx₀_lt1 (by omega)
  refine ⟨hT_pos, iterCurve (powPot p) x₀, ?_, ?_, ?_, ?_⟩
  · rw [← hT_eq]; exact iterCurve_isPiecewiseCrossingSol hP hx₀_r
  · have h0 := iterCurve_eq_iterArc (H := powPot p) hx₀.1 hx₀_lt1 (k := 0) (t := 0)
      (iterStart_zero x₀).le (by simpa [iterStart_succ, iterStart_zero] using iterDur_pos hx₀.1 0)
    simp [h0, iterArc, iterStart_zero, iterSeq_zero]
  · rw [← hT_eq, iterCurve_end_eq hx₀.1 hx₀_lt1]
  · intro t ht; rw [← hT_eq] at ht; exact iterCurve_mem_ball hP hx₀_r zero_lt_one hx₀_lt1 hHr ht

/-- Every initial point `z₀ ∈ ball 0 (1 / 2)` approaches `(0, 0)` in finite forward time inside
`ball 0 1` under `sewedFocFiniteField p` (`p ≥ 2`). -/
theorem sewedFocFiniteField_reachesOrigin {p : ℕ} (hp : 2 ≤ p) :
    ∀ z₀ ∈ ball (0 : ℝ × ℝ) (1 / 2),
      ReachesOriginInFiniteTimeOn (sewedFocFiniteField p) (ball (0 : ℝ × ℝ) 1) z₀ := by
  have hp1 : 1 ≤ p := by omega
  have hlim1 : Tendsto (fun t : ℝ ↦ t ^ (2 * p)) (𝓝[<] 1) (𝓝 1) := by
    simpa using ((continuous_pow (2 * p)).continuousAt (x := (1 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have h1 : ∀ᶠ r : ℝ in 𝓝[<] 1, 1 / 2 < r := nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
  have h2 : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  have h3 : ∀ᶠ r : ℝ in 𝓝[<] 1, 9 / 16 < r ^ (2 * p) :=
    hlim1.eventually (Ioi_mem_nhds (by norm_num : (9 / 16 : ℝ) < 1))
  obtain ⟨r, ⟨hr_gt_half, hr_lt1⟩, hr_pow⟩ := ((h1.and h2).and h3).exists
  have hr0 : 0 < r := by linarith
  have hP := powPot_isSymmPot hp1 hr0 hr_lt1
  have hHr_lt1 : powPot p (-r) < 1 := by
    rw [powPot_def, ite_eq_left (neg_lt_zero.mpr hr0),
      (show Even (4 * p) from ⟨2 * p, by ring⟩).neg_pow]
    exact pow_lt_one₀ hr0.le hr_lt1 (by omega)
  have hHr_gt : 9 / 16 < powPot p r := by
    rw [powPot_def, ite_eq_right (not_lt.mpr hr0.le)]; exact hr_pow
  have hpot_le : ∀ x : ℝ, |x| < 1 / 2 → powPot p x ≤ 1 / 16 := fun x hx ↦ by
    have hpow : ∀ m : ℕ, 4 ≤ m → |x| ^ m ≤ 1 / 16 := fun m hm ↦
      (pow_le_pow_left₀ (abs_nonneg x) hx.le m).trans
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans (by norm_num))
    rcases lt_or_ge x 0 with hxn | hxp
    · rw [powPot_def, ite_eq_left hxn, ← (show Even (4 * p) from ⟨2 * p, by ring⟩).pow_abs]
      exact hpow (4 * p) (by omega)
    · rw [powPot_def, ite_eq_right (not_lt.mpr hxp),
        ← (show Even (2 * p) from ⟨p, by ring⟩).pow_abs]; exact hpow (2 * p) (by omega)
  intro z₀ hz₀
  rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hz₀
  exact reachesOrigin_of_symmPotential_box hP zero_lt_one hr_lt1 hHr_lt1 (hz₀.1.trans hr_gt_half)
    (lt_min (by linarith [hpot_le z₀.1 hz₀.1, hHr_gt]) (by linarith [hpot_le z₀.1 hz₀.1]))
    (lt_min (by linarith [hpot_le (-z₀.1) (by simpa [abs_neg] using hz₀.1), hHr_gt])
      (by linarith [hpot_le (-z₀.1) (by simpa [abs_neg] using hz₀.1)]))

private lemma reviewerPot_isSymmPot : IsSymmPot repairedReviewerField reviewerPot (1 / 2) := by
  refine ⟨by norm_num, by norm_num, contDiff_reviewerPot.of_le (by simp),
    by simp [reviewerPot_def, expNegSqLeft_def], ?_, ?_, ?_,
    repairedReviewerField_pPlus, fun _ ↦ rfl, repairedReviewerField_pMinus, fun _ ↦ rfl⟩
  · refine strictAntiOn_of_deriv_neg (convex_Icc (-(1 / 2)) 0)
      contDiff_reviewerPot.continuous.continuousOn fun x hx ↦ ?_
    have hx_neg : x < 0 := (interior_Icc.subset hx).2
    rw [(hasDerivAt_reviewerPot_neg hx_neg).deriv]
    exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg two_pos (Odd.pow_neg (by decide) hx_neg))
      (Real.exp_pos _)
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
      contDiff_reviewerPot.continuous.continuousOn fun x hx ↦ ?_
    have hx_pos : 0 < x := (interior_Icc.subset hx).1
    rw [(hasDerivAt_reviewerPot_pos hx_pos).deriv]
    exact mul_pos (div_pos one_pos (sq_pos_of_ne_zero hx_pos.ne')) (Real.exp_pos _)
  · intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hxp
    · simp [reviewerPot_def, expNegSqLeft_def]
    · have hx2 : 0 < x ^ 2 := sq_pos_of_pos hxp
      rw [reviewerPot_def, expNegSqLeft_def, ite_eq_left (neg_lt_zero.mpr hxp).le,
        expNegInvGlue.zero_of_nonpos (neg_lt_zero.mpr hxp).le, add_zero,
        reviewerPot_def, expNegSqLeft_def, ite_eq_right (not_le.mpr hx2), zero_add]
      simp

/-- Local finite-time approach for `repairedReviewerField`: every neighborhood `W` of `(0, 0)`
contains an open neighborhood `U` whose points reach `(0, 0)` in finite time inside `W`. -/
theorem repairedReviewerField_reachesOrigin_local :
    ∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∃ U ∈ 𝓝 (0 : ℝ × ℝ), U ⊆ W ∧
      ∀ z₀ ∈ U, ReachesOriginInFiniteTimeOn repairedReviewerField W z₀ :=
  reachesOriginInFiniteTimeOn_of_symmPotential reviewerPot_isSymmPot

/-- **Theorem `thm:finitetime` (local form)**: for every `k ∈ ℕ ∪ {∞}`, there exists a `C^k_*`
sewed focus such that every target neighborhood `W` of `(0, 0)` contains a neighborhood `U` of
`(0, 0)` from which every point approaches `(0, 0)` in finite forward time inside `W`. -/
theorem thm_finitetime_local (k : ℕ∞) :
    ∃ F : PlanarSwitchedField,
      IsCkStarNearOrigin (k : ℕ∞ω) F ∧
      IsSewedFocus F ∧
      ∀ W ∈ 𝓝 (0 : ℝ × ℝ),
        ∃ U ∈ 𝓝 (0 : ℝ × ℝ), U ⊆ W ∧ ∀ z₀ ∈ U, ReachesOriginInFiniteTimeOn F W z₀ := by
  induction k using ENat.recTopCoe with
  | top =>
    exact ⟨repairedReviewerField,
      repairedReviewerField_isCkStarNearSigma.isCkStarNearOrigin,
      Or.inl repairedReviewerField_isForwardSewedFocus,
      repairedReviewerField_reachesOrigin_local⟩
  | coe m =>
    have hm1 : 1 ≤ m + 2 := by omega
    have hm2 : 2 ≤ m + 2 := by omega
    have hm_le : ((m : ℕ) : ℕ∞ω) ≤ ((2 * (m + 2) - 2 : ℕ) : ℕ∞ω) := by
      exact_mod_cast (by omega : m ≤ 2 * (m + 2) - 2)
    exact ⟨sewedFocFiniteField (m + 2),
      ((sewedFocFiniteField_isCkStarNearSigma hm2).of_le hm_le).isCkStarNearOrigin,
      Or.inl (sewedFocFiniteField_isForwardSewedFocus hm2),
      reachesOriginInFiniteTimeOn_of_symmPotential
        (powPot_isSymmPot hm1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num))⟩

/-- **Theorem `thm:finitetime`**: for every `k ∈ ℕ ∪ {∞}`, there exists a `C^k_*` sewed focus
and a neighborhood `U` of the origin `(0, 0)` such that every trajectory starting in `U` reaches
`(0, 0)` in finite forward time. -/
theorem thm_finitetime (k : ℕ∞) :
    ∃ F : PlanarSwitchedField,
      IsCkStarNearOrigin (k : ℕ∞ω) F ∧
      IsSewedFocus F ∧
      ∃ U ∈ 𝓝 (0 : ℝ × ℝ), ∀ z₀ ∈ U, ReachesOriginInFiniteTimeOn F univ z₀ := by
  obtain ⟨F, hFk, hFf, hloc⟩ := thm_finitetime_local k
  obtain ⟨U, hU, _, hreach⟩ := hloc univ univ_mem
  exact ⟨F, hFk, hFf, U, hU, hreach⟩

/-! ### 4. Disproofs for the Printed Formulas Eq. (16) -/

/-- Literal printed formula for `Q⁻(x, y)` in Eq. (16)
(`sewedfocusv6.tex:402-407`), with `exp(-1 / x)` instead of `exp(1 / x)` on `x < 0`. -/
noncomputable def printedReviewerQMinus (x : ℝ) : ℝ :=
  if x < 0 then (1 / x ^ 2) * Real.exp (-1 / x)
  else if x = 0 then 0
  else -(2 / x ^ 3) * Real.exp (-1 / x ^ 2)

/-- Explicit defining formula for `printedReviewerQMinus`. -/
theorem printedReviewerQMinus_def (x : ℝ) :
    printedReviewerQMinus x =
      if x < 0 then (1 / x ^ 2) * Real.exp (-1 / x)
      else if x = 0 then 0
      else -(2 / x ^ 3) * Real.exp (-1 / x ^ 2) := rfl

private lemma tendsto_inv_sq_mul_exp_neg_inv :
    Tendsto (fun x : ℝ ↦ (1 / x ^ 2) * Real.exp (-1 / x)) (𝓝[<] 0) atTop := by
  have hsq : Tendsto (fun x : ℝ ↦ (x ^ 2)⁻¹) (𝓝[<] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sq_pos_of_ne_zero (mem_Iio.mp hx).ne
  refine tendsto_atTop_mono' (𝓝[<] 0) ?_ hsq
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hpos : 0 < -1 / x := div_pos_of_neg_of_neg (by norm_num) (mem_Iio.mp hx)
  simpa [one_div] using mul_le_mul_of_nonneg_left (Real.one_le_exp hpos.le)
    (inv_nonneg.mpr (sq_nonneg x))

/-- The literal printed formula `printedReviewerQMinus` in Eq. (16) fails to be
continuous at `0` because `(1 / x²) exp (-1 / x) → +∞` as `x → 0⁻`. -/
theorem printedReviewerQMinus_not_continuousAt_zero :
    ¬ ContinuousAt printedReviewerQMinus 0 := by
  intro hc
  have h0 : printedReviewerQMinus 0 = 0 := by simp [printedReviewerQMinus_def]
  have hlim0 : Tendsto printedReviewerQMinus (𝓝[<] 0) (𝓝 0) := by
    simpa [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have htop : Tendsto printedReviewerQMinus (𝓝[<] 0) atTop :=
    tendsto_inv_sq_mul_exp_neg_inv.congr' <| eventually_nhdsWithin_of_forall fun x hx ↦ by
      simp [printedReviewerQMinus_def, mem_Iio.mp hx]
  exact not_tendsto_nhds_of_tendsto_atTop htop 0 hlim0

/-- The literal third branch of `Q⁺` in Eq. (16) (`-(1 / x²) exp (-1 / x)`),
if evaluated on its printed condition `x < 0`, diverges in magnitude to `+∞` as `x → 0⁻`. -/
theorem printedReviewerQPlus_branch_diverges :
    Tendsto (fun x : ℝ ↦ |(1 / x ^ 2) * Real.exp (-1 / x)|) (𝓝[<] 0) atTop :=
  tendsto_inv_sq_mul_exp_neg_inv.congr' <| eventually_nhdsWithin_of_forall fun _ hx ↦
    (abs_of_pos (mul_pos (div_pos one_pos (sq_pos_of_ne_zero (mem_Iio.mp hx).ne))
      (Real.exp_pos _))).symm

end Papers.arxiv_2306_09743
