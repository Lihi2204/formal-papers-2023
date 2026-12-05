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

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd Smooth Zero-Set Realization (`fc`)

Realizes any symmetric compact subset `E ⊆ ℝ` (`E = -E`) and any smoothness order
`k : ℕ∞` as the zero set `E ∪ {0}` of an odd `C^{k+1}` function `f_E : ℝ → ℝ` that is
not `C^{k+2}` when `k < ∞` (generalizing Lemma `fc`). Also supplies global bounds on `|f_E|` and
`|x f_E'(x)|` and strict sign preservation outside `E ∪ {0}` for global prescribed periodic-orbit
realizations, together with counterexamples documenting the issues in Eq. (22) and
Eq. (20).

## Main declarations

* `bumpUnit`: the standard `C^∞` bump Eq. (21) (`exp (-1 / (1 - x²))` on `|x| < 1`).
* `posPartPow`: the `C^{k+1} \ C^{k+2}` one-sided power `(max x 0) ^ (k + 2)`.
* `smoothZeroRealization`: odd `C^∞` function vanishing iff `x ∈ E ∪ {0}` with global
  bounds on `|f x|` and `|x * deriv f x|`.
* `exists_odd_contDiff_zero_iff`: existence of odd `C^{k+1}` `f_E` (not `C^{k+2}` for finite
  `k`) vanishing iff `x ∈ E ∪ {0}`, with global bounds and sign outside `E ∪ {0}` (generalizing
  Lemma `fc`).
* `cinfinityAccSet`, `not_contDiff_one_cinfinityAccFormula`: disproof of `C^1`
  smoothness of Eq. (22) on the symmetric compact set
  `{-1, 1} ∪ {±(1 + 1/(m+1)) | m ∈ ℕ}`.
* `cinfinityFormula_empty_eq_zero`: Eq. (22) collapses identically to `0` when
  `E = ∅` (no bounded complementary intervals).
* `symfunFormula_empty_odd_isSmooth`: Eq. (20) for `E = ∅` and odd `k` equals
  `x ↦ -x ^ (k + 2)` and is `C^∞`.

## Source correspondence

* Lemma `fc` (`exists_odd_contDiff_zero_iff`) and Eq. (21), Eq. (22),
  Eq. (20) in `sewedfocusv6.tex` (`arXiv:2306.09743v1`).

## Formalization notes

* Eq. (22) fails `C¹` convergence at accumulation points of complementary intervals
  (`not_contDiff_one_cinfinityAccFormula`) and collapses to `0` when `E = ∅`
  (`cinfinityFormula_empty_eq_zero`).
* Eq. (20) for `E = ∅` and odd `k` equals `x ↦ -x ^ (k + 2)` and is `C^∞`, so it lacks a
  `C^{k+1} \ C^{k+2}` singularity (`symfunFormula_empty_odd_isSmooth`).
-/

public section

open Filter Metric Set Topology
open scoped ContDiff Nat Pointwise

namespace Papers.arxiv_2306_09743

/-! ### 1. Standard Bump Eq. (21) and Derivative Bounds -/

/-- Standard `C^∞` bump Eq. (21) on `(-1, 1)`: `exp (-1 / (1 - x^2))` for `|x| < 1` and
`0` for `|x| ≥ 1`. -/
noncomputable def bumpUnit (x : ℝ) : ℝ :=
  expNegInvGlue (1 - x ^ 2)

theorem bumpUnit_def (x : ℝ) : bumpUnit x = expNegInvGlue (1 - x ^ 2) := by rfl

theorem contDiff_bumpUnit {n : ℕ∞} : ContDiff ℝ n bumpUnit :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

theorem bumpUnit_nonneg (x : ℝ) : 0 ≤ bumpUnit x :=
  expNegInvGlue.nonneg _

theorem bumpUnit_le_one (x : ℝ) : bumpUnit x ≤ 1 := by
  rw [bumpUnit_def]
  by_cases h : 1 - x ^ 2 ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos h]
    exact zero_le_one
  · have hpos : 0 < 1 - x ^ 2 := lt_of_not_ge h
    simp only [expNegInvGlue, hpos.not_ge, ↓reduceIte]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem bumpUnit_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : bumpUnit x = 0 := by
  rw [bumpUnit_def]
  apply expNegInvGlue.zero_of_nonpos
  have hsq : 1 ≤ x ^ 2 := by simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg x]) hx
  linarith

theorem bumpUnit_pos_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : 0 < bumpUnit x := by
  rw [bumpUnit_def]
  apply expNegInvGlue.pos_of_pos
  have hsq : x ^ 2 < 1 := by simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg x]) hx
  linarith

@[simp]
theorem bumpUnit_zero : bumpUnit 0 = Real.exp (-1) := by
  simp [bumpUnit, expNegInvGlue]

theorem bumpUnit_even (x : ℝ) : bumpUnit (-x) = bumpUnit x := by
  simp [bumpUnit]

theorem deriv_bumpUnit_zero : deriv bumpUnit 0 = 0 := by
  have hd0 : HasDerivAt bumpUnit (deriv bumpUnit 0) 0 :=
    ((contDiff_bumpUnit (n := 1)).differentiable (by simp) 0).hasDerivAt
  have hcomp := hd0.comp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
  have hcongr : bumpUnit ∘ Neg.neg = bumpUnit := funext bumpUnit_even
  rw [hcongr] at hcomp
  have hd : deriv bumpUnit 0 = deriv bumpUnit 0 * -1 := hd0.unique hcomp
  linarith

theorem deriv_bumpUnit_half_ne_zero : deriv bumpUnit (1 / 2) ≠ 0 := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-(1 - x ^ 2)⁻¹)
  have hev : bumpUnit =ᶠ[𝓝 (1 / 2 : ℝ)] g := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    dsimp [g]
    rw [bumpUnit]
    simp only [expNegInvGlue, hpos.not_ge, ↓reduceIte]
  have hd_in : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * (1 / 2)) (1 / 2) := by
    have h := (hasDerivAt_pow 2 (1 / 2 : ℝ)).const_sub 1
    convert h using 1
    ring
  have hne0 : 1 - (1 / 2 : ℝ) ^ 2 ≠ 0 := by norm_num
  have hd_inv : HasDerivAt (fun x : ℝ ↦ -(1 - x ^ 2)⁻¹)
      (-(-(-2 * (1 / 2)) / (1 - (1 / 2 : ℝ) ^ 2) ^ 2)) (1 / 2) :=
    (hd_in.fun_inv hne0).neg
  have hd_g : HasDerivAt g
      (Real.exp (-(1 - (1 / 2 : ℝ) ^ 2)⁻¹) *
        (-(-(-2 * (1 / 2)) / (1 - (1 / 2 : ℝ) ^ 2) ^ 2))) (1 / 2) :=
    hd_inv.exp
  rw [(hd_g.congr_of_eventuallyEq hev).deriv]
  refine mul_ne_zero (Real.exp_pos _).ne' ?_
  norm_num

private lemma exists_bound_iteratedDeriv_bumpUnit (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, ‖iteratedDeriv n bumpUnit t‖ ≤ M := by
  have hc : Continuous (iteratedDeriv n bumpUnit) :=
    (contDiff_bumpUnit (n := n)).continuous_iteratedDeriv n le_rfl
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M₀ 1, by positivity, fun t ↦ ?_⟩
  by_cases ht : |t| ≤ 1
  · exact (hM₀ t (abs_le.mp ht)).trans (le_max_left _ _)
  · have hgt : 1 < |t| := not_le.mp ht
    have hev : bumpUnit =ᶠ[𝓝 t] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
      exact bumpUnit_eq_zero_of_one_le_abs hs.le
    rw [hev.iteratedDeriv_eq n]
    simp only [iteratedDeriv_const_zero, norm_zero]
    exact le_trans zero_le_one (le_max_right _ _)

private lemma exp_neg_inv_mul_inv_pow_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Real.exp (-δ⁻¹) * δ⁻¹ ^ n ≤ (n ! : ℝ) := by
  have hpow : δ⁻¹ ^ n / (n ! : ℝ) ≤ Real.exp (δ⁻¹) :=
    Real.pow_div_factorial_le_exp (δ⁻¹) (by positivity) n
  have h1 : δ⁻¹ ^ n ≤ Real.exp (δ⁻¹) * (n ! : ℝ) :=
    (div_le_iff₀ (by positivity)).mp hpow
  calc
    Real.exp (-δ⁻¹) * δ⁻¹ ^ n ≤ Real.exp (-δ⁻¹) * (Real.exp (δ⁻¹) * (n ! : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (n ! : ℝ) * (Real.exp (-δ⁻¹) * Real.exp (δ⁻¹)) := by ring
    _ = (n ! : ℝ) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma iteratedDeriv_bumpUnit_affine (n : ℕ) (c d x : ℝ) :
    iteratedDeriv n (fun y ↦ bumpUnit (c * y + d)) x =
      c ^ n * iteratedDeriv n bumpUnit (c * x + d) := by
  have hshift : ContDiff ℝ n (fun t : ℝ ↦ bumpUnit (t + d)) :=
    (contDiff_bumpUnit (n := n)).comp (contDiff_id.add contDiff_const)
  have h1 := congr_fun (iteratedDeriv_comp_const_mul hshift c) x
  have h2 := congr_fun (iteratedDeriv_comp_add_const n bumpUnit d) (c * x)
  simpa [h2] using h1

/-! ### 2. Countable Open-Ball Series on `(0, ∞) \ E` -/

private noncomputable def coverDelta (m : ℕ) : ℝ := (1 : ℝ) / (m + 1 : ℝ)

private lemma coverDelta_pos (m : ℕ) : 0 < coverDelta m := by
  dsimp [coverDelta]; positivity

private def IsPosCoverBall (E : Set ℝ) (p : ℚ × ℕ) : Prop :=
  0 < (p.1 : ℝ) - coverDelta p.2 ∧ ball (p.1 : ℝ) (coverDelta p.2) ⊆ Ioi 0 \ E

private lemma exists_isPosCoverBall {E : Set ℝ} (hE_closed : IsClosed E) {x : ℝ}
    (hx : 0 < x) (hxE : x ∉ E) :
    ∃ p : ℚ × ℕ, IsPosCoverBall E p ∧ |x - (p.1 : ℝ)| < coverDelta p.2 := by
  have hU_open : IsOpen (Ioi (0 : ℝ) \ E) := isOpen_Ioi.sdiff hE_closed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x ⟨hx, hxE⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min (half_pos hr) (half_pos hx))
  let δ : ℝ := coverDelta m
  have hδ : 0 < δ := coverDelta_pos m
  have hm' : δ < min (r / 2) (x / 2) := by simpa [δ, coverDelta] using hm
  have hδr : δ < r / 2 := hm'.trans_le (min_le_left _ _)
  have hδx : δ < x / 2 := hm'.trans_le (min_le_right _ _)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : x - δ / 2 < x + δ / 2)
  have hxq : |x - (q : ℝ)| < δ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨(q, m), ⟨by linarith [abs_lt.mp hxq], fun y hy ↦ hball ?_⟩, ?_⟩
  · have hy' : dist y (q : ℝ) < δ := hy
    have hqd : dist (q : ℝ) x < δ / 2 := by simpa [Real.dist_eq, abs_sub_comm] using hxq
    calc
      dist y x ≤ dist y (q : ℝ) + dist (q : ℝ) x := dist_triangle _ _ _
      _ < δ + δ / 2 := add_lt_add hy' hqd
      _ < r / 2 + r / 4 := by linarith
      _ < r := by linarith
  · exact hxq.trans (half_lt_self hδ)

private noncomputable def coverWeight (E : Set ℝ) (p : {p : ℚ × ℕ // IsPosCoverBall E p}) : ℝ :=
  (1 / 2 : ℝ) ^ (Encodable.encode p.1) * Real.exp (-(coverDelta p.1.2)⁻¹) / (1 + (p.1.1 : ℝ))

private lemma coverWeight_pos {E : Set ℝ} (p : {p : ℚ × ℕ // IsPosCoverBall E p}) :
    0 < coverWeight E p := by
  have hden : 0 < 1 + (p.1.1 : ℝ) := by linarith [p.2.1, coverDelta_pos p.1.2]
  have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (Encodable.encode p.1) := by positivity
  have hexp : 0 < Real.exp (-(coverDelta p.1.2)⁻¹) := Real.exp_pos _
  exact div_pos (mul_pos hpow hexp) hden

private noncomputable def coverTerm (E : Set ℝ) (p : {p : ℚ × ℕ // IsPosCoverBall E p})
    (x : ℝ) : ℝ :=
  coverWeight E p * bumpUnit ((x - (p.1.1 : ℝ)) / coverDelta p.1.2)

private lemma contDiff_coverTerm {E : Set ℝ} (p : {p : ℚ × ℕ // IsPosCoverBall E p})
    {n : ℕ∞} : ContDiff ℝ n (coverTerm E p) :=
  contDiff_const.mul <| (contDiff_bumpUnit (n := n)).comp <|
    (contDiff_id.sub contDiff_const).div_const _

private lemma summable_half_pow_encode {E : Set ℝ} :
    Summable fun p : {p : ℚ × ℕ // IsPosCoverBall E p} ↦
      (1 / 2 : ℝ) ^ (Encodable.encode p.1) := by
  have hsum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  exact (hsum.comp_injective Encodable.encode_injective).subtype _

private lemma norm_iteratedDeriv_coverTerm_le {E : Set ℝ} (n : ℕ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ t : ℝ, ‖iteratedDeriv n bumpUnit t‖ ≤ M)
    (p : {p : ℚ × ℕ // IsPosCoverBall E p}) (x : ℝ) :
    ‖iteratedDeriv n (coverTerm E p) x‖ ≤
      (1 / 2 : ℝ) ^ (Encodable.encode p.1) * ((n ! : ℝ) * M) := by
  let a : ℝ := (p.1.1 : ℝ)
  let δ : ℝ := coverDelta p.1.2
  have hδ : 0 < δ := coverDelta_pos p.1.2
  have hden : 1 ≤ 1 + a := by linarith [p.2.1, hδ]
  have hfn : coverTerm E p = fun y ↦ coverWeight E p * bumpUnit (δ⁻¹ * y + (-a / δ)) := by
    ext y
    simp only [coverTerm, a, δ]
    ring_nf
  rw [hfn, iteratedDeriv_const_mul_field, iteratedDeriv_bumpUnit_affine]
  simp only [norm_mul, norm_pow, Real.norm_eq_abs]
  rw [abs_of_pos (inv_pos.mpr hδ), abs_of_pos (coverWeight_pos p)]
  have hw : coverWeight E p ≤ (1 / 2 : ℝ) ^ (Encodable.encode p.1) * Real.exp (-δ⁻¹) :=
    div_le_self (by positivity) hden
  calc
    coverWeight E p * (δ⁻¹ ^ n * |iteratedDeriv n bumpUnit (δ⁻¹ * x + (-a / δ))|)
      ≤ ((1 / 2 : ℝ) ^ (Encodable.encode p.1) * Real.exp (-δ⁻¹)) * (δ⁻¹ ^ n * M) :=
        mul_le_mul hw (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM _)
          (by positivity)) (by positivity) (by positivity)
    _ = (1 / 2 : ℝ) ^ (Encodable.encode p.1) * ((Real.exp (-δ⁻¹) * δ⁻¹ ^ n) * M) := by ring
    _ ≤ (1 / 2 : ℝ) ^ (Encodable.encode p.1) * ((n ! : ℝ) * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (exp_neg_inv_mul_inv_pow_le hδ n) hM0) (by positivity)

/-- Smooth nonnegative function built from rational open balls covering `(0, ∞) \ E`. -/
noncomputable def posZeroBumpSum (E : Set ℝ) (x : ℝ) : ℝ :=
  ∑' p : {p : ℚ × ℕ // IsPosCoverBall E p}, coverTerm E p x

theorem contDiff_posZeroBumpSum (E : Set ℝ) {n : ℕ∞} : ContDiff ℝ n (posZeroBumpSum E) := by
  choose M hM0 hM using exists_bound_iteratedDeriv_bumpUnit
  refine contDiff_tsum (v := fun k p ↦ (1 / 2 : ℝ) ^ (Encodable.encode p.1) * ((k ! : ℝ) * M k))
    (fun p ↦ contDiff_coverTerm p) (fun k _ ↦ ?_) (fun k p x _ ↦ ?_)
  · exact summable_half_pow_encode.mul_right _
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact norm_iteratedDeriv_coverTerm_le k (hM0 k).le (hM k) p x

private lemma summable_coverTerm (E : Set ℝ) (x : ℝ) :
    Summable fun p : {p : ℚ × ℕ // IsPosCoverBall E p} ↦ coverTerm E p x := by
  choose M hM0 hM using exists_bound_iteratedDeriv_bumpUnit
  refine Summable.of_norm_bounded (summable_half_pow_encode.mul_right ((0 ! : ℝ) * M 0))
    fun p ↦ ?_
  simpa using norm_iteratedDeriv_coverTerm_le 0 (hM0 0).le (hM 0) p x

theorem posZeroBumpSum_nonneg (E : Set ℝ) (x : ℝ) : 0 ≤ posZeroBumpSum E x :=
  tsum_nonneg fun p ↦ mul_nonneg (coverWeight_pos p).le (bumpUnit_nonneg _)

theorem posZeroBumpSum_eq_zero_of_nonpos {E : Set ℝ} {x : ℝ} (hx : x ≤ 0) :
    posZeroBumpSum E x = 0 := by
  have hzero : ∀ p : {p : ℚ × ℕ // IsPosCoverBall E p}, coverTerm E p x = 0 := by
    intro p
    have hp := p.2.1
    have hδ : 0 < coverDelta p.1.2 := coverDelta_pos p.1.2
    have harg : 1 ≤ |(x - (p.1.1 : ℝ)) / coverDelta p.1.2| := by
      rw [abs_div, abs_of_pos hδ, le_div_iff₀ hδ, one_mul, abs_of_nonpos (by linarith)]
      linarith
    simp [coverTerm, bumpUnit_eq_zero_of_one_le_abs harg]
  rw [posZeroBumpSum, show (fun p ↦ coverTerm E p x) = fun _ ↦ 0 from funext hzero, tsum_zero]

theorem posZeroBumpSum_eq_zero_of_mem {E : Set ℝ} {x : ℝ} (hx : x ∈ E) :
    posZeroBumpSum E x = 0 := by
  have hzero : ∀ p : {p : ℚ × ℕ // IsPosCoverBall E p}, coverTerm E p x = 0 := by
    intro p
    have hsub := p.2.2
    have hnot : x ∉ ball (p.1.1 : ℝ) (coverDelta p.1.2) := fun hmem ↦ (hsub hmem).2 hx
    rw [Metric.mem_ball, Real.dist_eq, not_lt] at hnot
    have hδ : 0 < coverDelta p.1.2 := coverDelta_pos p.1.2
    have harg : 1 ≤ |(x - (p.1.1 : ℝ)) / coverDelta p.1.2| := by
      rw [abs_div, abs_of_pos hδ, le_div_iff₀ hδ, one_mul]
      exact hnot
    simp [coverTerm, bumpUnit_eq_zero_of_one_le_abs harg]
  rw [posZeroBumpSum, show (fun p ↦ coverTerm E p x) = fun _ ↦ 0 from funext hzero, tsum_zero]

theorem posZeroBumpSum_pos_of_notMem {E : Set ℝ} (hE_closed : IsClosed E) {x : ℝ}
    (hx : 0 < x) (hxE : x ∉ E) : 0 < posZeroBumpSum E x := by
  obtain ⟨p₀, hp₀, hlt⟩ := exists_isPosCoverBall hE_closed hx hxE
  let q : {p : ℚ × ℕ // IsPosCoverBall E p} := ⟨p₀, hp₀⟩
  have hterm_pos : 0 < coverTerm E q x := by
    refine mul_pos (coverWeight_pos q) (bumpUnit_pos_of_abs_lt_one ?_)
    have hδ : 0 < coverDelta p₀.2 := coverDelta_pos p₀.2
    rw [abs_div, abs_of_pos hδ, div_lt_one hδ]
    exact hlt
  rw [posZeroBumpSum]
  exact (summable_coverTerm E x).tsum_pos (fun p ↦ mul_nonneg (coverWeight_pos p).le
    (bumpUnit_nonneg _)) q hterm_pos

private lemma exists_global_bounds_posZeroBumpSum (E : Set ℝ) :
    ∃ C₀ > 0, ∃ C₁ > 0, ∀ x : ℝ,
      |posZeroBumpSum E x| ≤ C₀ ∧ |x * deriv (posZeroBumpSum E) x| ≤ C₁ := by
  choose M hM0 hM using exists_bound_iteratedDeriv_bumpUnit
  have hhalf_sum : Summable fun p : {p : ℚ × ℕ // IsPosCoverBall E p} ↦
      (1 / 2 : ℝ) ^ (Encodable.encode p.1) := summable_half_pow_encode
  let S : ℝ := ∑' p : {p : ℚ × ℕ // IsPosCoverBall E p}, (1 / 2 : ℝ) ^ (Encodable.encode p.1)
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  refine ⟨S + 1, by linarith, 2 * (S + 1) * M 1, by have := hM0 1; positivity, fun x ↦ ?_⟩
  constructor
  · have hpt : ∀ p : {p : ℚ × ℕ // IsPosCoverBall E p},
        ‖coverTerm E p x‖ ≤ (1 / 2 : ℝ) ^ (Encodable.encode p.1) := by
      intro p
      have hδ : 0 < coverDelta p.1.2 := coverDelta_pos p.1.2
      have hden : 1 ≤ 1 + (p.1.1 : ℝ) := by linarith [p.2.1, hδ]
      have hw : coverWeight E p ≤ (1 / 2 : ℝ) ^ (Encodable.encode p.1) :=
        (div_le_self (by positivity) hden).trans
          (mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
      rw [coverTerm, norm_mul, Real.norm_of_nonneg (coverWeight_pos p).le,
        Real.norm_of_nonneg (bumpUnit_nonneg _)]
      exact (mul_le_of_le_one_right (coverWeight_pos p).le (bumpUnit_le_one _)).trans hw
    have hsum0_n : Summable fun p : {p : ℚ × ℕ // IsPosCoverBall E p} ↦ ‖coverTerm E p x‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hhalf_sum
    have hle : ‖posZeroBumpSum E x‖ ≤ S :=
      (norm_tsum_le_tsum_norm hsum0_n).trans (hsum0_n.tsum_le_tsum hpt hhalf_sum)
    rw [← Real.norm_eq_abs]
    linarith
  · have hbound : ∀ p x, ‖deriv (coverTerm E p) x‖ ≤
        (1 / 2 : ℝ) ^ (Encodable.encode p.1) * ((1 ! : ℝ) * M 1) := fun p x ↦ by
      rw [← iteratedDeriv_one]
      exact norm_iteratedDeriv_coverTerm_le 1 (hM0 1).le (hM 1) p x
    have hder_eq : deriv (posZeroBumpSum E) x =
        ∑' p : {p : ℚ × ℕ // IsPosCoverBall E p}, deriv (coverTerm E p) x :=
      deriv_tsum_apply (hhalf_sum.mul_right _)
        (fun p ↦ (contDiff_coverTerm p (n := 1)).differentiable (by simp))
        hbound (summable_coverTerm E x) x
    have hsum_top : Summable fun p : {p : ℚ × ℕ // IsPosCoverBall E p} ↦
        (1 / 2 : ℝ) ^ (Encodable.encode p.1) * (2 * M 1) := hhalf_sum.mul_right _
    have hxterm_bound : ∀ p : {p : ℚ × ℕ // IsPosCoverBall E p},
        ‖x * deriv (coverTerm E p) x‖ ≤ (1 / 2 : ℝ) ^ (Encodable.encode p.1) * (2 * M 1) := by
      intro p
      let a : ℝ := (p.1.1 : ℝ)
      let δ : ℝ := coverDelta p.1.2
      have hδ : 0 < δ := coverDelta_pos p.1.2
      have haδ : δ < a := by linarith [p.2.1]
      by_cases hx_in : |x - a| < δ
      · have hxa : |x| ≤ 2 * (1 + a) := by
          have h1 := abs_lt.mp hx_in
          rw [abs_of_pos (by linarith : 0 < x)]
          linarith
        have hd_bound : ‖deriv (coverTerm E p) x‖ ≤
            (1 / 2 : ℝ) ^ (Encodable.encode p.1) * (1 + a)⁻¹ * M 1 := by
          have hfn : coverTerm E p = fun y ↦ coverWeight E p * bumpUnit (δ⁻¹ * y + (-a / δ)) := by
            ext y; simp only [coverTerm, a, δ]; ring_nf
          rw [hfn, ← iteratedDeriv_one, iteratedDeriv_const_mul_field,
            iteratedDeriv_bumpUnit_affine, norm_mul, norm_mul, pow_one,
            Real.norm_of_nonneg (inv_pos.mpr hδ).le,
            Real.norm_of_nonneg (coverWeight_pos p).le]
          have hw : coverWeight E p =
              (1 / 2 : ℝ) ^ (Encodable.encode p.1) * (1 + a)⁻¹ * Real.exp (-δ⁻¹) := by
            simp only [coverWeight, a, δ]; ring
          rw [hw]
          have ha0 : 0 < 1 + a := by linarith
          calc
            ((1 / 2 : ℝ) ^ (Encodable.encode p.1) * (1 + a)⁻¹ * Real.exp (-δ⁻¹)) *
                (δ⁻¹ * ‖iteratedDeriv 1 bumpUnit (δ⁻¹ * x + (-a / δ))‖)
              = (1 / 2 : ℝ) ^ (Encodable.encode p.1) * (1 + a)⁻¹ *
                  ((Real.exp (-δ⁻¹) * δ⁻¹ ^ 1) *
                    ‖iteratedDeriv 1 bumpUnit (δ⁻¹ * x + (-a / δ))‖) := by ring
            _ ≤ (1 / 2 : ℝ) ^ (Encodable.encode p.1) * (1 + a)⁻¹ * ((1 ! : ℝ) * M 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (exp_neg_inv_mul_inv_pow_le hδ 1)
                  (hM 1 _) (norm_nonneg _) (by positivity)) (by positivity)
            _ = (1 / 2 : ℝ) ^ (Encodable.encode p.1) * (1 + a)⁻¹ * M 1 := by simp
        rw [norm_mul, Real.norm_eq_abs]
        have ha0 : 0 < 1 + a := by linarith
        calc
          |x| * ‖deriv (coverTerm E p) x‖
            ≤ (2 * (1 + a)) * ((1 / 2 : ℝ) ^ (Encodable.encode p.1) * (1 + a)⁻¹ * M 1) :=
              mul_le_mul hxa hd_bound (norm_nonneg _) (by positivity)
          _ = (1 / 2 : ℝ) ^ (Encodable.encode p.1) * (2 * M 1) := by
              have hne : 1 + a ≠ 0 := ha0.ne'
              field_simp [hne]
      · have hnot : δ ≤ |x - a| := not_lt.mp hx_in
        have harg : 1 ≤ |(x - a) / δ| := by rwa [abs_div, abs_of_pos hδ, le_div_iff₀ hδ, one_mul]
        have hzero : coverTerm E p x = 0 := by
          simp [coverTerm, bumpUnit_eq_zero_of_one_le_abs harg, a, δ]
        have hmin : IsLocalMin (coverTerm E p) x :=
          Eventually.of_forall fun y ↦ by
            rw [hzero]; exact mul_nonneg (coverWeight_pos p).le (bumpUnit_nonneg _)
        have hderiv0 : deriv (coverTerm E p) x = 0 := hmin.deriv_eq_zero
        rw [hderiv0, mul_zero, norm_zero]
        have := hM0 1
        positivity
    have hsum_xd_n : Summable fun p : {p : ℚ × ℕ // IsPosCoverBall E p} ↦
        ‖x * deriv (coverTerm E p) x‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hxterm_bound hsum_top
    rw [hder_eq, ← tsum_mul_left, ← Real.norm_eq_abs]
    calc
      ‖∑' p : {p : ℚ × ℕ // IsPosCoverBall E p}, x * deriv (coverTerm E p) x‖
        ≤ ∑' p : {p : ℚ × ℕ // IsPosCoverBall E p}, ‖x * deriv (coverTerm E p) x‖ :=
          norm_tsum_le_tsum_norm hsum_xd_n
      _ ≤ ∑' p : {p : ℚ × ℕ // IsPosCoverBall E p},
            (1 / 2 : ℝ) ^ (Encodable.encode p.1) * (2 * M 1) :=
          hsum_xd_n.tsum_le_tsum hxterm_bound hsum_top
      _ = S * (2 * M 1) := tsum_mul_right
      _ ≤ 2 * (S + 1) * M 1 := by
          have := (hM0 1).le
          nlinarith

/-- Odd `C^∞` function vanishing strictly on `E ∪ {0}` when `E` is symmetric and closed. -/
noncomputable def smoothZeroRealization (E : Set ℝ) (x : ℝ) : ℝ :=
  posZeroBumpSum E (-x) - posZeroBumpSum E x

theorem smoothZeroRealization_def (E : Set ℝ) (x : ℝ) :
    smoothZeroRealization E x = posZeroBumpSum E (-x) - posZeroBumpSum E x := by rfl

theorem contDiff_smoothZeroRealization (E : Set ℝ) {n : ℕ∞} :
    ContDiff ℝ n (smoothZeroRealization E) :=
  ((contDiff_posZeroBumpSum E (n := n)).comp contDiff_neg).sub (contDiff_posZeroBumpSum E (n := n))

theorem smoothZeroRealization_odd (E : Set ℝ) (x : ℝ) :
    smoothZeroRealization E (-x) = -smoothZeroRealization E x := by
  rw [smoothZeroRealization_def, smoothZeroRealization_def, neg_neg]
  ring

theorem smoothZeroRealization_eq_zero_iff {E : Set ℝ} (hE_sym : -E = E) (hE_closed : IsClosed E)
    (x : ℝ) : smoothZeroRealization E x = 0 ↔ x ∈ E ∪ {0} := by
  have hmem_neg : ∀ y : ℝ, -y ∈ E ↔ y ∈ E := fun y ↦ by
    constructor
    · intro hy
      have : -(-y) ∈ -E := neg_mem_neg.mpr hy
      rwa [neg_neg, hE_sym] at this
    · intro hy
      have : -y ∈ -E := neg_mem_neg.mpr hy
      rwa [hE_sym] at this
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [smoothZeroRealization_def, posZeroBumpSum_eq_zero_of_nonpos hx.le, sub_zero]
    have hnpos : 0 < -x := neg_pos.mpr hx
    constructor
    · intro h0
      by_contra hnot
      have hne : -x ∉ E := fun h ↦ hnot (Or.inl ((hmem_neg x).mp h))
      exact (posZeroBumpSum_pos_of_notMem hE_closed hnpos hne).ne' h0
    · rintro (hxE | hx0)
      · exact posZeroBumpSum_eq_zero_of_mem ((hmem_neg x).mpr hxE)
      · exact False.elim (hx.ne hx0)
  · simp [smoothZeroRealization_def]
  · rw [smoothZeroRealization_def, posZeroBumpSum_eq_zero_of_nonpos (by linarith), zero_sub,
      neg_eq_zero]
    constructor
    · intro h0
      by_contra hnot
      have hne : x ∉ E := fun h ↦ hnot (Or.inl h)
      exact (posZeroBumpSum_pos_of_notMem hE_closed hx hne).ne' h0
    · rintro (hxE | hx0)
      · exact posZeroBumpSum_eq_zero_of_mem hxE
      · exact False.elim (hx.ne' hx0)

theorem mul_smoothZeroRealization_neg_of_notMem {E : Set ℝ} (hE_sym : -E = E)
    (hE_closed : IsClosed E) {x : ℝ} (hx : x ∉ E ∪ {0}) :
    x * smoothZeroRealization E x < 0 := by
  have hmem_neg : ∀ y : ℝ, -y ∈ E ↔ y ∈ E := fun y ↦ by
    constructor
    · intro hy
      have : -(-y) ∈ -E := neg_mem_neg.mpr hy
      rwa [neg_neg, hE_sym] at this
    · intro hy
      have : -y ∈ -E := neg_mem_neg.mpr hy
      rwa [hE_sym] at this
  have hne0 : x ≠ 0 := fun h ↦ hx (Or.inr h)
  have hxE : x ∉ E := fun h ↦ hx (Or.inl h)
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · rw [smoothZeroRealization_def, posZeroBumpSum_eq_zero_of_nonpos hlt.le, sub_zero]
    have hpos : 0 < posZeroBumpSum E (-x) :=
      posZeroBumpSum_pos_of_notMem hE_closed (neg_pos.mpr hlt) (mt (hmem_neg x).mp hxE)
    exact mul_neg_of_neg_of_pos hlt hpos
  · rw [smoothZeroRealization_def, posZeroBumpSum_eq_zero_of_nonpos (by linarith), zero_sub]
    have hpos : 0 < posZeroBumpSum E x := posZeroBumpSum_pos_of_notMem hE_closed hgt hxE
    exact mul_neg_of_pos_of_neg hgt (neg_lt_zero.mpr hpos)

theorem exists_global_bounds_smoothZeroRealization (E : Set ℝ) :
    ∃ C₀ > 0, ∃ C₁ > 0, ∀ x : ℝ,
      |smoothZeroRealization E x| ≤ C₀ ∧ |x * deriv (smoothZeroRealization E) x| ≤ C₁ := by
  obtain ⟨C₀, hC₀, C₁, hC₁, hb⟩ := exists_global_bounds_posZeroBumpSum E
  refine ⟨2 * C₀, by positivity, 2 * C₁, by positivity, fun x ↦ ?_⟩
  have hdiff_pos : DifferentiableAt ℝ (posZeroBumpSum E) x :=
    ((contDiff_posZeroBumpSum E (n := 1)).differentiable (by simp)) x
  have hdiff_neg : DifferentiableAt ℝ (fun y ↦ posZeroBumpSum E (-y)) x :=
    (((contDiff_posZeroBumpSum E (n := 1)).comp contDiff_neg).differentiable (by simp)) x
  have hd_neg : deriv (fun y ↦ posZeroBumpSum E (-y)) x = -deriv (posZeroBumpSum E) (-x) := by
    have h := (((contDiff_posZeroBumpSum E (n := 1)).differentiable (by simp)) (-x)).hasDerivAt.comp
      x (hasDerivAt_neg x)
    rw [Function.comp_def] at h
    simpa [smul_eq_mul, mul_neg_one] using h.deriv
  have hd_sub : deriv (smoothZeroRealization E) x =
      -deriv (posZeroBumpSum E) (-x) - deriv (posZeroBumpSum E) x := by
    have heq : (fun y ↦ posZeroBumpSum E (-y)) - posZeroBumpSum E = smoothZeroRealization E :=
      funext fun _ ↦ rfl
    have hsub := hdiff_neg.hasDerivAt.sub hdiff_pos.hasDerivAt
    rw [heq] at hsub
    simpa [hd_neg] using hsub.deriv
  constructor
  · rw [smoothZeroRealization_def]
    calc
      |posZeroBumpSum E (-x) - posZeroBumpSum E x|
        ≤ |posZeroBumpSum E (-x)| + |posZeroBumpSum E x| := abs_sub _ _
      _ ≤ C₀ + C₀ := add_le_add (hb (-x)).1 (hb x).1
      _ = 2 * C₀ := by ring
  · rw [hd_sub]
    calc
      |x * (-deriv (posZeroBumpSum E) (-x) - deriv (posZeroBumpSum E) x)|
        = |(-x) * deriv (posZeroBumpSum E) (-x) - x * deriv (posZeroBumpSum E) x| := by ring_nf
      _ ≤ |(-x) * deriv (posZeroBumpSum E) (-x)| + |x * deriv (posZeroBumpSum E) x| := abs_sub _ _
      _ ≤ C₁ + C₁ := add_le_add (hb (-x)).2 (hb x).2
      _ = 2 * C₁ := by ring

/-! ### 3. The `C^(k+1) \ C^(k+2)` One-Sided Power Function and Lemma `fc` -/

/-- One-sided power `(max x 0) ^ (k + 2)`: globally `C^{k+1}`, strictly positive on `(0, ∞)`,
zero on `(-∞, 0]`, and not `C^{k+2}` at `0`. -/
noncomputable def posPartPow (k : ℕ) (x : ℝ) : ℝ :=
  (max x 0) ^ (k + 2)

theorem posPartPow_def (k : ℕ) (x : ℝ) : posPartPow k x = (max x 0) ^ (k + 2) := by rfl

theorem posPartPow_eq_zero_of_nonpos {k : ℕ} {x : ℝ} (hx : x ≤ 0) : posPartPow k x = 0 := by
  simp [posPartPow, hx]

theorem posPartPow_nonneg (k : ℕ) (x : ℝ) : 0 ≤ posPartPow k x := by
  dsimp [posPartPow]; positivity

theorem posPartPow_of_pos {k : ℕ} {x : ℝ} (hx : 0 ≤ x) : posPartPow k x = x ^ (k + 2) := by
  simp [posPartPow, hx]

private lemma hasDerivAt_max_zero_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max t 0) ^ (n + 2)) ((n + 2 : ℝ) * (max x 0) ^ (n + 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ (max t 0) ^ (n + 2)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      simp [ht.le]
    simpa [hx.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope]
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (max t 0) ^ (n + 2)) (𝓝[≠] 0) (𝓝 0) := by
      have hb : (fun t : ℝ ↦ t⁻¹ * (max t 0) ^ (n + 2)) =ᶠ[𝓝[≠] 0]
          (fun t : ℝ ↦ if 0 ≤ t then t ^ (n + 1) else 0) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        by_cases h0 : 0 ≤ t
        · simp only [h0, ↓reduceIte, max_eq_left h0]
          rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
        · have ht_le : t ≤ 0 := (not_le.mp h0).le
          simp [h0, ht_le]
      refine Tendsto.congr' hb.symm ?_
      have h0 : ContinuousAt (fun t : ℝ ↦ if 0 ≤ t then t ^ (n + 1) else 0) 0 := by
        refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
        · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) 0)
            |>.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp)
          filter_upwards [self_mem_nhdsWithin] with t ht
          simp [not_le.mpr ht]
        · refine ((continuous_pow (n + 1)).continuousAt).continuousWithinAt
            |>.congr_of_eventuallyEq ?_ (by simp)
          filter_upwards [self_mem_nhdsWithin] with t ht
          simp [ht.le]
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    have hlim' : Tendsto (slope (fun t : ℝ ↦ (max t 0) ^ (n + 2)) 0) (𝓝[≠] 0) (𝓝 0) := by
      refine hlim.congr fun t ↦ ?_
      rw [slope_def_field, sub_zero, max_self, zero_pow (by omega : n + 2 ≠ 0), sub_zero,
        div_eq_mul_inv, mul_comm]
    simpa [max_self, zero_pow (by omega : n + 1 ≠ 0), mul_zero] using hlim'
  · have hev : (fun t : ℝ ↦ (max t 0) ^ (n + 2)) =ᶠ[𝓝 x] (fun t : ℝ ↦ t ^ (n + 2)) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      simp [ht.le]
    have hd := (hasDerivAt_pow (n + 2) x).congr_of_eventuallyEq hev
    simpa [hx.le, Nat.cast_add] using hd

private lemma hasDerivAt_max_zero_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max t 0) ^ 2) (2 * max x 0) x := by
  simpa using hasDerivAt_max_zero_pow 0 x

theorem contDiff_posPartPow (k : ℕ) : ContDiff ℝ (k + 1 : ℕ) (posPartPow k) := by
  induction k with
  | zero =>
    rw [zero_add, Nat.cast_one, contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_max_zero_sq x).differentiableAt, ?_⟩
    have hd : deriv (posPartPow 0) = fun x : ℝ ↦ 2 * max x 0 :=
      funext fun x ↦ (hasDerivAt_max_zero_sq x).deriv
    rw [hd]
    fun_prop
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_max_zero_pow (k + 1) x).differentiableAt, by simp, ?_⟩
    have hd : deriv (posPartPow (k + 1)) = fun x : ℝ ↦ ((k + 3 : ℝ) * posPartPow k x) := by
      ext x
      have hd0 := (hasDerivAt_max_zero_pow (k + 1) x).deriv
      rw [show (fun t : ℝ ↦ max t 0 ^ (k + 1 + 2)) = posPartPow (k + 1) from
        funext fun _ ↦ rfl] at hd0
      rw [hd0, posPartPow_def]
      push_cast
      ring
    rw [hd]
    exact contDiff_const.mul ih

private lemma deriv_max_zero_not_differentiableAt :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ max t 0) 0 := by
  intro hd
  have h1 : HasDerivWithinAt (fun t : ℝ ↦ max t 0) 1 (Ioi (0 : ℝ)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt (s := Ioi (0 : ℝ))).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht ↦ by simp [le_of_lt ht]) (by simp)
  have h0 : HasDerivWithinAt (fun t : ℝ ↦ max t 0) 0 (Iio (0 : ℝ)) 0 :=
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt (s := Iio (0 : ℝ))).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht ↦ by simp [le_of_lt ht]) (by simp)
  have e1 : deriv (fun t : ℝ ↦ max t 0) 0 = 1 :=
    (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt h1
  have e0 : deriv (fun t : ℝ ↦ max t 0) 0 = 0 :=
    (uniqueDiffWithinAt_Iio (0 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt h0
  linarith

theorem not_contDiffAt_posPartPow_zero (k : ℕ) : ¬ ContDiffAt ℝ (k + 2 : ℕ) (posPartPow k) 0 := by
  induction k with
  | zero =>
    intro h
    have hc : ContDiffAt ℝ 1 (deriv (posPartPow 0)) 0 :=
      h.derivWithin (m := 1) (by norm_cast)
    have hd : deriv (posPartPow 0) = fun x : ℝ ↦ 2 * max x 0 :=
      funext fun x ↦ (hasDerivAt_max_zero_sq x).deriv
    rw [hd] at hc
    have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ max t 0) 0 := by
      have hcd := hc.differentiableAt one_ne_zero
      simpa [show (fun t : ℝ ↦ max t 0) = fun t ↦ (2⁻¹ : ℝ) * (2 * max t 0) by ext; ring]
        using hcd.const_mul (2⁻¹ : ℝ)
    exact deriv_max_zero_not_differentiableAt hdiff
  | succ k ih =>
    intro h
    have hc : ContDiffAt ℝ (k + 2 : ℕ) (deriv (posPartPow (k + 1))) 0 :=
      h.derivWithin (m := (k + 2 : ℕ)) (by norm_cast)
    have hd : deriv (posPartPow (k + 1)) = fun x : ℝ ↦ (k + 3 : ℝ) * posPartPow k x := by
      ext x
      have hd0 := (hasDerivAt_max_zero_pow (k + 1) x).deriv
      rw [show (fun t : ℝ ↦ max t 0 ^ (k + 1 + 2)) = posPartPow (k + 1) from
        funext fun _ ↦ rfl] at hd0
      rw [hd0, posPartPow_def]
      push_cast
      ring
    rw [hd] at hc
    have hpos : (k + 3 : ℝ) ≠ 0 := by positivity
    have hsc : ContDiffAt ℝ (k + 2 : ℕ) (posPartPow k) 0 := by
      have hmul := (contDiffAt_const (c := (k + 3 : ℝ)⁻¹)).mul hc
      refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      simp [hpos]
    exact ih hsc

/-- **Lemma `fc`** (generalized to arbitrary symmetric compact `E ⊆ ℝ` and `k : ℕ∞`): for any
symmetric compact subset `E ⊆ ℝ` (`-E = E`) and any `k : ℕ∞`, there exists an odd `C^{k+1}` function
`f_E : ℝ → ℝ` (not `C^{k+2}` when `k < ∞`) vanishing iff `x ∈ E ∪ {0}`, satisfying
`x f_E(x) < 0` outside `E ∪ {0}` and uniform global bounds on `|f_E x|` and `|x * deriv f_E x|`. -/
theorem exists_odd_contDiff_zero_iff {E : Set ℝ} (hE_sym : -E = E) (hE_compact : IsCompact E)
    {k : ℕ∞} :
    ∃ f : ℝ → ℝ, (∀ x, f (-x) = -f x) ∧
      ContDiff ℝ (k + 1) f ∧
      (∀ n : ℕ, k = n → ¬ ContDiff ℝ (n + 2 : ℕ) f) ∧
      (∀ x, f x = 0 ↔ x ∈ E ∪ {0}) ∧
      (∀ x, x ∉ E ∪ {0} → x * f x < 0) ∧
      (∃ C₀ > 0, ∃ C₁ > 0, ∀ x, |f x| ≤ C₀ ∧ |x * deriv f x| ≤ C₁) := by
  have hE_closed : IsClosed E := hE_compact.isClosed
  let fInf := smoothZeroRealization E
  rcases eq_or_ne k ⊤ with rfl | hk_top
  · refine ⟨fInf, smoothZeroRealization_odd E, ?_,
      fun n hn ↦ False.elim (WithTop.top_ne_coe hn), ?_, ?_,
      exists_global_bounds_smoothZeroRealization E⟩
    · simpa using contDiff_smoothZeroRealization E (n := ⊤)
    · exact smoothZeroRealization_eq_zero_iff hE_sym hE_closed
    · exact fun x hx ↦ mul_smoothZeroRealization_neg_of_notMem hE_sym hE_closed hx
  · lift k to ℕ using hk_top with k_nat
    classical
    let p₀ : ℝ := if E.Nonempty then max 2 (sSup E + 2) else 2
    have hp₀_gt : ∀ x ∈ E, x < p₀ - 1 := by
      intro x hx
      have hne : E.Nonempty := ⟨x, hx⟩
      have hle : x ≤ sSup E := hE_compact.bddAbove |> fun hb ↦ le_csSup hb hx
      dsimp [p₀]
      split_ifs
      linarith [le_max_right (2 : ℝ) (sSup E + 2)]
    have hp₀_ge2 : 2 ≤ p₀ := by
      dsimp [p₀]
      split_ifs <;> linarith [le_max_left (2 : ℝ) (sSup E + 2)]
    let corner : ℝ → ℝ := fun t ↦ posPartPow k_nat t * bumpUnit (2 * t)
    let hOdd : ℝ → ℝ := fun x ↦ corner (x - p₀) - corner (-x - p₀)
    let fFin : ℝ → ℝ := fun x ↦ fInf x - hOdd x
    have hcorner_cont : ContDiff ℝ (k_nat + 1 : ℕ) corner :=
      (contDiff_posPartPow k_nat).mul
        ((contDiff_bumpUnit (n := (k_nat + 1 : ℕ))).comp (contDiff_const.mul contDiff_id))
    have hh_cont : ContDiff ℝ (k_nat + 1 : ℕ) hOdd :=
      (hcorner_cont.comp (contDiff_id.sub contDiff_const)).sub
        (hcorner_cont.comp (contDiff_neg.sub contDiff_const))
    have hfFin_cont : ContDiff ℝ ((k_nat : ℕ∞) + 1) fFin := by
      have hfi : ContDiff ℝ (k_nat + 1 : ℕ) fInf :=
        contDiff_smoothZeroRealization E (n := (k_nat + 1 : ℕ))
      simpa [Nat.cast_succ] using hfi.sub hh_cont
    have hcorner_supp : ∀ t : ℝ, t ≤ 0 ∨ 1 / 2 ≤ t → corner t = 0 := by
      intro t ht
      rcases ht with ht0 | ht12
      · simp [corner, posPartPow_eq_zero_of_nonpos ht0]
      · have harg : 1 ≤ |2 * t| := by rw [abs_of_nonneg (by linarith)]; linarith
        simp [corner, bumpUnit_eq_zero_of_one_le_abs harg]
    have hcorner_nonneg : ∀ t : ℝ, 0 ≤ corner t := fun t ↦
      mul_nonneg (posPartPow_nonneg k_nat t) (bumpUnit_nonneg _)
    have hh_eq_right : ∀ x : ℝ, 0 ≤ x → hOdd x = corner (x - p₀) := fun x hx ↦ by
      have hle : -x - p₀ ≤ 0 := by linarith
      simp [hOdd, hcorner_supp (-x - p₀) (Or.inl hle)]
    have hmem_corner : ∀ x ∈ E, corner (x - p₀) = 0 := fun x hx ↦
      hcorner_supp _ (Or.inl (by linarith [hp₀_gt x hx]))
    have hnot_c_succ : ∀ n : ℕ, (k_nat : ℕ∞) = n → ¬ ContDiff ℝ (n + 2 : ℕ) fFin := by
      intro n hn hf_sm
      have hn_eq : k_nat = n := ENat.natCast_inj.mp hn
      subst hn_eq
      have hh_sm_at : ContDiffAt ℝ (k_nat + 2 : ℕ) hOdd p₀ := by
        have hinf_at : ContDiffAt ℝ (k_nat + 2 : ℕ) fInf p₀ :=
          (contDiff_smoothZeroRealization E (n := (k_nat + 2 : ℕ))).contDiffAt
        have heq : hOdd = fun x ↦ fInf x - fFin x := by ext x; simp [fFin]
        rw [heq]
        exact hinf_at.sub (hf_sm.contDiffAt)
      have hcorner_shift_at : ContDiffAt ℝ (k_nat + 2 : ℕ) (fun x ↦ corner (x - p₀)) p₀ := by
        refine hh_sm_at.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds (by linarith : (0 : ℝ) < p₀)] with x hx
        exact (hh_eq_right x hx.le).symm
      have hcorner_at0 : ContDiffAt ℝ (k_nat + 2 : ℕ) corner 0 := by
        have hid : ContDiffAt ℝ (k_nat + 2 : ℕ) (fun t : ℝ ↦ t + p₀) 0 :=
          contDiffAt_id.add contDiffAt_const
        have hshift' : ContDiffAt ℝ (k_nat + 2 : ℕ) (fun x ↦ corner (x - p₀)) (0 + p₀) := by
          simpa using hcorner_shift_at
        refine (hshift'.comp (0 : ℝ) hid).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by simp)
      have hdiv_at : ContDiffAt ℝ (k_nat + 2 : ℕ) (posPartPow k_nat) 0 := by
        have hbump_at : ContDiffAt ℝ (k_nat + 2 : ℕ) (fun t : ℝ ↦ bumpUnit (2 * t)) 0 :=
          ((contDiff_bumpUnit (n := (k_nat + 2 : ℕ))).comp
            (contDiff_const.mul contDiff_id)).contDiffAt
        have hbump_inv : ContDiffAt ℝ (k_nat + 2 : ℕ) (fun t : ℝ ↦ (bumpUnit (2 * t))⁻¹) 0 :=
          hbump_at.inv (by simp [Real.exp_ne_zero])
        refine (hcorner_at0.mul hbump_inv).congr_of_eventuallyEq ?_
        have hne : ∀ᶠ t in 𝓝 (0 : ℝ), bumpUnit (2 * t) ≠ 0 := by
          filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0)
            (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
          refine (bumpUnit_pos_of_abs_lt_one ?_).ne'
          rw [abs_lt]
          constructor <;> linarith [ht.1, ht.2]
        filter_upwards [hne] with t ht
        simp [corner, ht]
      exact not_contDiffAt_posPartPow_zero k_nat hdiv_at
    refine ⟨fFin, fun x ↦ ?_, hfFin_cont, hnot_c_succ, fun x ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · have h1 := smoothZeroRealization_odd E x
      have h2 : hOdd (-x) = -hOdd x := by simp [hOdd]
      dsimp [fFin, fInf]
      rw [h1, h2]
      ring
    · have hmem_neg : ∀ y : ℝ, -y ∈ E ↔ y ∈ E := fun y ↦ by
        constructor
        · intro hy; have : -(-y) ∈ -E := neg_mem_neg.mpr hy; rwa [neg_neg, hE_sym] at this
        · intro hy; have : -y ∈ -E := neg_mem_neg.mpr hy; rwa [hE_sym] at this
      have h0_iff := smoothZeroRealization_eq_zero_iff hE_sym hE_closed x
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · have hneg_pos : 0 ≤ -x := by linarith
        have hOdd_neg : hOdd x = -corner (-x - p₀) := by
          have : hOdd (-x) = corner (-x - p₀) := hh_eq_right (-x) hneg_pos
          have hs : hOdd (-x) = -hOdd x := by simp [hOdd]
          linarith
        have hfFin_val : fFin x = -(smoothZeroRealization E (-x) - corner (-x - p₀)) := by
          have hs := smoothZeroRealization_odd E x
          dsimp [fFin, fInf]
          linarith
        have hf_neg_inf : smoothZeroRealization E (-x) ≤ 0 := by
          rw [smoothZeroRealization_def, posZeroBumpSum_eq_zero_of_nonpos (by linarith), zero_sub]
          exact neg_nonpos.mpr (posZeroBumpSum_nonneg E (-x))
        constructor
        · intro h0
          have heq : smoothZeroRealization E (-x) = corner (-x - p₀) := by linarith
          have h00 : smoothZeroRealization E (-x) = 0 :=
            le_antisymm hf_neg_inf (heq ▸ hcorner_nonneg _)
          have hmem := (smoothZeroRealization_eq_zero_iff hE_sym hE_closed (-x)).mp h00
          rcases hmem with hmem | hmem0
          · exact Or.inl ((hmem_neg x).mp hmem)
          · rw [mem_singleton_iff] at hmem0
            exfalso; linarith
        · rintro (hxE | hx0)
          · have h1 : fInf x = 0 := h0_iff.mpr (Or.inl hxE)
            have h2 : corner (-x - p₀) = 0 := hmem_corner (-x) ((hmem_neg x).mpr hxE)
            dsimp [fFin]
            linarith
          · exact False.elim (hx.ne hx0)
      · have h0' : hOdd 0 = 0 := by simp [hOdd]
        have h0'' : fInf 0 = 0 :=
          (smoothZeroRealization_eq_zero_iff hE_sym hE_closed 0).mpr (Or.inr rfl)
        simp [fFin, h0', h0'']
      · have hOdd_eq : hOdd x = corner (x - p₀) := hh_eq_right x hx.le
        have hf_neg_inf : fInf x ≤ 0 := by
          dsimp [fInf]
          rw [smoothZeroRealization_def, posZeroBumpSum_eq_zero_of_nonpos (by linarith), zero_sub]
          exact neg_nonpos.mpr (posZeroBumpSum_nonneg E x)
        constructor
        · intro h0
          have heq : fInf x = corner (x - p₀) := by dsimp [fFin] at h0; linarith
          have h00 : fInf x = 0 := le_antisymm hf_neg_inf (heq ▸ hcorner_nonneg _)
          exact h0_iff.mp h00
        · rintro (hxE | hx0)
          · have h1 : fInf x = 0 := h0_iff.mpr (Or.inl hxE)
            have h2 : corner (x - p₀) = 0 := hmem_corner x hxE
            dsimp [fFin]
            linarith
          · exact False.elim (hx.ne' hx0)
    · have hbase := mul_smoothZeroRealization_neg_of_notMem hE_sym hE_closed hx
      have hx_mul_hOdd : 0 ≤ x * hOdd x := by
        rcases lt_trichotomy x 0 with hlt | rfl | hgt
        · have hs : hOdd x = -corner (-x - p₀) := by
            have := hh_eq_right (-x) (by linarith)
            have hs' : hOdd (-x) = -hOdd x := by simp [hOdd]
            linarith
          rw [hs]
          have hc := hcorner_nonneg (-x - p₀)
          nlinarith
        · simp
        · rw [hh_eq_right x hgt.le]
          exact mul_nonneg hgt.le (hcorner_nonneg _)
      have : x * fFin x = x * fInf x - x * hOdd x := by simp [fFin]; ring
      linarith
    · obtain ⟨C₀, hC₀, C₁, hC₁, hb⟩ := exists_global_bounds_smoothZeroRealization E
      have hh_c1 : ContDiff ℝ 1 hOdd :=
        hh_cont.of_le (by exact_mod_cast Nat.le_add_left 1 k_nat)
      have hh_supp : ∀ x : ℝ, p₀ + 1 ≤ |x| → hOdd x = 0 := by
        intro x hx_abs
        have hc1 : corner (x - p₀) = 0 := by
          by_cases hx0 : x ≤ p₀
          · exact hcorner_supp _ (Or.inl (by linarith))
          · have hx_gt : p₀ < x := lt_of_not_ge hx0
            have hx_ge : p₀ + 1 ≤ x := by
              rw [abs_of_pos (by linarith)] at hx_abs
              exact hx_abs
            exact hcorner_supp _ (Or.inr (by linarith))
        have hc2 : corner (-x - p₀) = 0 := by
          by_cases hx0 : -x ≤ p₀
          · exact hcorner_supp _ (Or.inl (by linarith))
          · have hnx_gt : p₀ < -x := lt_of_not_ge hx0
            have hnx_ge : p₀ + 1 ≤ -x := by
              rw [abs_of_neg (by linarith)] at hx_abs
              exact hx_abs
            exact hcorner_supp _ (Or.inr (by linarith))
        simp [hOdd, hc1, hc2]
      obtain ⟨M₀, hM₀⟩ :=
        (isCompact_Icc (a := -(p₀ + 1)) (b := p₀ + 1)).exists_bound_of_continuousOn
          hh_c1.continuous.continuousOn
      obtain ⟨M₁, hM₁⟩ :=
        (isCompact_Icc (a := -(p₀ + 1)) (b := p₀ + 1)).exists_bound_of_continuousOn
          ((continuous_id.mul (hh_c1.continuous_deriv (by simp))).continuousOn)
      have hh_bound : ∀ x : ℝ, |hOdd x| ≤ max M₀ 0 ∧ |x * deriv hOdd x| ≤ max M₁ 0 := by
        intro x
        by_cases hx : |x| ≤ p₀ + 1
        · exact ⟨(Real.norm_eq_abs _).le.trans ((hM₀ x (abs_le.mp hx)).trans (le_max_left _ _)),
            (Real.norm_eq_abs _).le.trans ((hM₁ x (abs_le.mp hx)).trans (le_max_left _ _))⟩
        · have hx_gt : p₀ + 1 < |x| := not_le.mp hx
          have hev : hOdd =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx_gt] with y hy
            exact hh_supp y hy.le
          have hd0 : deriv hOdd x = 0 := by simpa using hev.deriv_eq
          rw [hh_supp x hx_gt.le, hd0, mul_zero, abs_zero]
          exact ⟨le_max_right _ _, le_max_right _ _⟩
      refine ⟨C₀ + max M₀ 0, by positivity, C₁ + max M₁ 0, by positivity, fun x ↦ ?_⟩
      have hd_fFin : deriv fFin x = deriv fInf x - deriv hOdd x := by
        have hd1 :=
          ((contDiff_smoothZeroRealization E (n := 1)).differentiable (by simp) x).hasDerivAt
        have hd2 := (hh_c1.differentiable one_ne_zero x).hasDerivAt
        have heq : fInf - hOdd = fFin := funext fun _ ↦ rfl
        have hsub := hd1.sub hd2
        rw [heq] at hsub
        exact hsub.deriv
      constructor
      · calc
          |fFin x| = |fInf x - hOdd x| := rfl
          _ ≤ |fInf x| + |hOdd x| := abs_sub _ _
          _ ≤ C₀ + max M₀ 0 := add_le_add (hb x).1 (hh_bound x).1
      · calc
          |x * deriv fFin x| = |x * deriv fInf x - x * deriv hOdd x| := by
            rw [hd_fFin]; ring_nf
          _ ≤ |x * deriv fInf x| + |x * deriv hOdd x| := abs_sub _ _
          _ ≤ C₁ + max M₁ 0 := add_le_add (hb x).2 (hh_bound x).2

/-! ### 4. Formalization-Note Counterexamples for Proof Formulas Eq. (22) and Eq. (20) -/

/-- The formula Eq. (22) summed over bounded complementary intervals
`J_i = (a_i - δ_i, a_i + δ_i)` collapses identically to `0` when `E = ∅` (as `(-∞, 0) ∪ (0, ∞)`
contains no bounded components), failing `f(x) = 0 ↔ x ∈ E ∪ {0}` at every `x ≠ 0`. -/
theorem cinfinityFormula_empty_eq_zero :
    ∀ {ι : Type*} (a δ : ι → ℝ),
      (∀ i, 0 < δ i ∧ Ioo (a i - δ i) (a i + δ i) ⊆ ({(0 : ℝ)} : Set ℝ)ᶜ ∧
        IsConnected (Ioo (a i - δ i) (a i + δ i)) ∧
        a i - δ i ∈ ({(0 : ℝ)} : Set ℝ) ∧ a i + δ i ∈ ({(0 : ℝ)} : Set ℝ)) →
      IsEmpty ι := by
  intro ι a δ h
  refine ⟨fun i ↦ ?_⟩
  have ⟨hδ, _, _, hl, hr⟩ := h i
  rw [mem_singleton_iff] at hl hr
  linarith

/-- Midpoint `a_m` of the `m`-th positive complementary interval `(1 + 1/(m+2), 1 + 1/(m+1))`
of `E = {-1, 1} ∪ {±(1 + 1/(m+1)) | m ∈ ℕ}`. -/
noncomputable def cinfinityAccMid (m : ℕ) : ℝ :=
  1 + ((2 * m + 3 : ℝ) / (2 * (m + 1 : ℝ) * (m + 2 : ℝ)))

/-- Half-length `δ_m` of the `m`-th positive complementary interval `(1 + 1/(m+2), 1 + 1/(m+1))`
of `E = {-1, 1} ∪ {±(1 + 1/(m+1)) | m ∈ ℕ}`. -/
noncomputable def cinfinityAccHalfLen (m : ℕ) : ℝ :=
  1 / (2 * (m + 1 : ℝ) * (m + 2 : ℝ))

/-- Series Eq. (22) restricted to the complementary intervals
`(1 + 1/(m+2), 1 + 1/(m+1))` on `(1, 2)`: equal on `(1, 2)` to the full Eq. (22) sum
over `E`, yet failing `C^1` at `x = 1`. -/
noncomputable def cinfinityAccFormula (x : ℝ) : ℝ :=
  ∑' m : ℕ, -cinfinityAccHalfLen m * bumpUnit ((x - cinfinityAccMid m) / cinfinityAccHalfLen m)

private lemma cinfinityAccHalfLen_pos (m : ℕ) : 0 < cinfinityAccHalfLen m := by
  dsimp [cinfinityAccHalfLen]; positivity

private lemma cinfinityAcc_disjoint (m n : ℕ) (hmn : m ≠ n) {x : ℝ}
    (hm : x ∈ Ioo (cinfinityAccMid m - cinfinityAccHalfLen m)
      (cinfinityAccMid m + cinfinityAccHalfLen m))
    (hn : x ∈ Ioo (cinfinityAccMid n - cinfinityAccHalfLen n)
      (cinfinityAccMid n + cinfinityAccHalfLen n)) : False := by
  have hi_eq : ∀ k : ℕ,
      cinfinityAccMid k - cinfinityAccHalfLen k = 1 + 1 / (k + 2 : ℝ) ∧
      cinfinityAccMid k + cinfinityAccHalfLen k = 1 + 1 / (k + 1 : ℝ) := by
    intro k
    dsimp [cinfinityAccMid, cinfinityAccHalfLen]
    constructor <;> · field_simp; ring
  have hm' := hi_eq m
  have hn' := hi_eq n
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have h1 : (n + 1 : ℝ) ≥ (m + 2 : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.succ_lt_succ hlt)
    have hinv : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (m + 2 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) h1
    linarith [hm.1, hn.2, hm'.1, hn'.2]
  · have h1 : (m + 1 : ℝ) ≥ (n + 2 : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.succ_lt_succ hgt)
    have hinv : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 / (n + 2 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) h1
    linarith [hn.1, hm.2, hn'.1, hm'.2]

/-- Explicit symmetric compact set `E = {-1, 1} ∪ {±(1 + 1/(m+1)) | m ∈ ℕ}` (`0 ∉ E`) witnessing
the Eq. (22) regularity breakdown in `not_contDiff_one_cinfinityAccFormula`. -/
noncomputable def cinfinityAccSet : Set ℝ :=
  let K : Set ℝ := insert (1 : ℝ) (Set.range fun m : ℕ ↦ (1 : ℝ) + 1 / (m + 1 : ℝ))
  K ∪ -K

/-- Verification that `cinfinityAccSet` is symmetric, compact, excludes `0`, and contains all
endpoints of the disjoint complementary intervals `(a_m - δ_m, a_m + δ_m)` in `(1, 2)`. -/
theorem cinfinityAccSet_spec :
    -cinfinityAccSet = cinfinityAccSet ∧ IsCompact cinfinityAccSet ∧
      (0 : ℝ) ∉ cinfinityAccSet ∧
      ∀ m : ℕ, 0 < cinfinityAccMid m ∧
        Ioo (cinfinityAccMid m - cinfinityAccHalfLen m)
          (cinfinityAccMid m + cinfinityAccHalfLen m) ⊆ (cinfinityAccSet ∪ {0})ᶜ ∧
        cinfinityAccMid m - cinfinityAccHalfLen m ∈ cinfinityAccSet ∧
        cinfinityAccMid m + cinfinityAccHalfLen m ∈ cinfinityAccSet := by
  let f : ℕ → ℝ := fun m ↦ 1 + 1 / (m + 1 : ℝ)
  let K : Set ℝ := insert (1 : ℝ) (Set.range f)
  have hf_lim : Tendsto f atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 1 : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
    simpa [f] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have hK_comp : IsCompact K := hf_lim.isCompact_insert_range
  have hKneg_comp : IsCompact (-K) := by
    simpa [image_neg_eq_neg] using hK_comp.image continuous_neg
  have hK_ge1 : ∀ x ∈ K, 1 ≤ x := by
    rintro x (rfl | ⟨m, rfl⟩)
    · exact le_rfl
    · have : (0 : ℝ) ≤ 1 / (m + 1 : ℝ) := by positivity
      linarith
  have hi_eq : ∀ m : ℕ,
      cinfinityAccMid m - cinfinityAccHalfLen m = f (m + 1) ∧
      cinfinityAccMid m + cinfinityAccHalfLen m = f m := fun m ↦ by
    dsimp [cinfinityAccMid, cinfinityAccHalfLen, f]
    constructor <;> · push_cast; field_simp; ring
  refine ⟨?_, hK_comp.union hKneg_comp, ?_, fun m ↦ ⟨?_, fun x hx ↦ ?_, ?_, ?_⟩⟩
  · ext x
    simp only [cinfinityAccSet, Set.mem_neg, mem_union]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr h1) (fun h2 ↦ Or.inl (by simpa using h2)),
      fun h ↦ h.elim (fun h1 ↦ Or.inr (by simpa using h1)) (fun h2 ↦ Or.inl h2)⟩
  · rintro (h0 | h0)
    · linarith [hK_ge1 0 h0]
    · have h0' : (0 : ℝ) ∈ K := by simpa only [neg_zero] using Set.mem_neg.mp h0
      linarith [hK_ge1 0 h0']
  · have := cinfinityAccHalfLen_pos m
    dsimp [cinfinityAccMid, cinfinityAccHalfLen]
    positivity
  · have hm' := hi_eq m
    dsimp [f] at hm'
    push_cast at hm'
    have hadd : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    rw [hadd] at hm'
    have hx_gt1 : 1 < x := by
      have : (0 : ℝ) < 1 / (m + 2 : ℝ) := by positivity
      linarith [hx.1, hm'.1]
    rintro ((hxK | hxKn) | hx0)
    · rcases hxK with rfl | ⟨n, rfl⟩
      · exact lt_irrefl 1 hx_gt1
      · rcases le_or_gt n m with hnm | hmn
        · have h1 : (n + 1 : ℝ) ≤ m + 1 := by exact_mod_cast Nat.succ_le_succ hnm
          have hinv : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 / (n + 1 : ℝ) :=
            one_div_le_one_div_of_le (by positivity) h1
          linarith [hx.2, hm'.2]
        · have h1 : (m + 2 : ℝ) ≤ n + 1 := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.succ_lt_succ hmn)
          have hinv : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (m + 2 : ℝ) :=
            one_div_le_one_div_of_le (by positivity) h1
          linarith [hx.1, hm'.1]
    · have hx' : -x ∈ K := Set.mem_neg.mp hxKn
      linarith [hK_ge1 (-x) hx']
    · rw [mem_singleton_iff] at hx0
      linarith
  · rw [(hi_eq m).1]
    exact Or.inl (Or.inr ⟨m + 1, rfl⟩)
  · rw [(hi_eq m).2]
    exact Or.inl (Or.inr ⟨m, rfl⟩)

/-- Disproof that Eq. (22) produces a `C¹` function for the symmetric compact set
`E = {-1, 1} ∪ {±(1 + 1/(m+1)) | m ∈ ℕ}` (`0 ∉ E`): `deriv cinfinityAccFormula` takes value `0`
at `cinfinityAccMid m → 1` and constant nonzero value `-deriv bumpUnit (1/2)` at
`cinfinityAccMid m + cinfinityAccHalfLen m / 2 → 1`. -/
theorem not_contDiff_one_cinfinityAccFormula :
    ¬ ContDiff ℝ 1 cinfinityAccFormula := by
  intro hc
  let term : ℕ → ℝ → ℝ := fun m x ↦
    -cinfinityAccHalfLen m * bumpUnit ((x - cinfinityAccMid m) / cinfinityAccHalfLen m)
  have heq_local : ∀ m : ℕ, ∀ x ∈ Ioo (cinfinityAccMid m - cinfinityAccHalfLen m)
      (cinfinityAccMid m + cinfinityAccHalfLen m),
      cinfinityAccFormula =ᶠ[𝓝 x] term m := by
    intro m x hx
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    refine tsum_eq_single m fun n hnm ↦ ?_
    have hnot : y ∉ Ioo (cinfinityAccMid n - cinfinityAccHalfLen n)
        (cinfinityAccMid n + cinfinityAccHalfLen n) :=
      fun hny ↦ cinfinityAcc_disjoint m n hnm.symm hy hny
    have hδ : 0 < cinfinityAccHalfLen n := cinfinityAccHalfLen_pos n
    have harg : 1 ≤ |(y - cinfinityAccMid n) / cinfinityAccHalfLen n| := by
      rw [abs_div, abs_of_pos hδ, le_div_iff₀ hδ, one_mul]
      by_contra hlt
      rw [not_le, abs_lt] at hlt
      exact hnot ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
    rw [bumpUnit_eq_zero_of_one_le_abs harg, mul_zero]
  have hmid_mem : ∀ m : ℕ, cinfinityAccMid m ∈
      Ioo (cinfinityAccMid m - cinfinityAccHalfLen m)
        (cinfinityAccMid m + cinfinityAccHalfLen m) := fun m ↦ by
    have := cinfinityAccHalfLen_pos m; exact ⟨by linarith, by linarith⟩
  have hhalf_mem : ∀ m : ℕ, cinfinityAccMid m + cinfinityAccHalfLen m / 2 ∈
      Ioo (cinfinityAccMid m - cinfinityAccHalfLen m)
        (cinfinityAccMid m + cinfinityAccHalfLen m) := fun m ↦ by
    have := cinfinityAccHalfLen_pos m; exact ⟨by linarith, by linarith⟩
  have hderiv_mid : ∀ m : ℕ, deriv cinfinityAccFormula (cinfinityAccMid m) = 0 := by
    intro m
    rw [(heq_local m _ (hmid_mem m)).deriv_eq]
    have hδ : 0 < cinfinityAccHalfLen m := cinfinityAccHalfLen_pos m
    have hd_in : HasDerivAt (fun x : ℝ ↦ (x - cinfinityAccMid m) / cinfinityAccHalfLen m)
        (cinfinityAccHalfLen m)⁻¹ (cinfinityAccMid m) := by
      simpa using (((hasDerivAt_id (cinfinityAccMid m)).sub_const _).div_const _)
    have hd_b : HasDerivAt bumpUnit (deriv bumpUnit 0) 0 :=
      ((contDiff_bumpUnit (n := 1)).differentiable (by simp) 0).hasDerivAt
    have hd_comp : HasDerivAt
        (fun x : ℝ ↦ bumpUnit ((x - cinfinityAccMid m) / cinfinityAccHalfLen m))
        (deriv bumpUnit 0 * (cinfinityAccHalfLen m)⁻¹) (cinfinityAccMid m) := by
      simpa [Function.comp_def] using hd_b.comp_of_eq (cinfinityAccMid m) hd_in (by ring)
    have hd_t : HasDerivAt (term m)
        (-cinfinityAccHalfLen m * (deriv bumpUnit 0 * (cinfinityAccHalfLen m)⁻¹))
        (cinfinityAccMid m) :=
      hd_comp.const_mul (-cinfinityAccHalfLen m)
    rw [hd_t.deriv, deriv_bumpUnit_zero, zero_mul, mul_zero]
  have hderiv_half : ∀ m : ℕ,
      deriv cinfinityAccFormula (cinfinityAccMid m + cinfinityAccHalfLen m / 2) =
        -deriv bumpUnit (1 / 2) := by
    intro m
    let x := cinfinityAccMid m + cinfinityAccHalfLen m / 2
    rw [(heq_local m x (hhalf_mem m)).deriv_eq]
    have hδ : 0 < cinfinityAccHalfLen m := cinfinityAccHalfLen_pos m
    have harg : (x - cinfinityAccMid m) / cinfinityAccHalfLen m = 1 / 2 := by
      dsimp [x]; field_simp [hδ.ne']; ring
    have hd_in : HasDerivAt (fun y : ℝ ↦ (y - cinfinityAccMid m) / cinfinityAccHalfLen m)
        (cinfinityAccHalfLen m)⁻¹ x := by
      simpa using (((hasDerivAt_id x).sub_const _).div_const _)
    have hd_b : HasDerivAt bumpUnit (deriv bumpUnit (1 / 2))
        ((x - cinfinityAccMid m) / cinfinityAccHalfLen m) := by
      rw [harg]
      exact ((contDiff_bumpUnit (n := 1)).differentiable (by simp) (1 / 2)).hasDerivAt
    have hd_t : HasDerivAt (term m)
        (-cinfinityAccHalfLen m * (deriv bumpUnit (1 / 2) * (cinfinityAccHalfLen m)⁻¹)) x :=
      (hd_b.comp x hd_in).const_mul (-cinfinityAccHalfLen m)
    rw [hd_t.deriv]
    field_simp [hδ.ne']
  have htend_mid : Tendsto cinfinityAccMid atTop (𝓝 1) := by
    change Tendsto
      (fun m : ℕ ↦ 1 + (2 * m + 3 : ℝ) / (2 * (m + 1 : ℝ) * (m + 2 : ℝ))) atTop (𝓝 1)
    have hlim0 : Tendsto (fun m : ℕ ↦ (2 * m + 3 : ℝ) / (2 * (m + 1 : ℝ) * (m + 2 : ℝ)))
        atTop (𝓝 0) := by
      have hb : ∀ m : ℕ,
          |(2 * m + 3 : ℝ) / (2 * (m + 1 : ℝ) * (m + 2 : ℝ))| ≤ 2 / (m + 1 : ℝ) := by
        intro m
        have hm1 : (0 : ℝ) < m + 1 := by positivity
        have hm2 : (0 : ℝ) < m + 2 := by positivity
        rw [abs_of_nonneg (by positivity)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (Real.norm_eq_abs _).le.trans (hb m))
          ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
            ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hlim0
  have htend_half : Tendsto (fun m : ℕ ↦ cinfinityAccMid m + cinfinityAccHalfLen m / 2)
      atTop (𝓝 1) := by
    have hδ0 : Tendsto cinfinityAccHalfLen atTop (𝓝 0) := by
      have hb : ∀ m : ℕ, |cinfinityAccHalfLen m| ≤ 1 / (m + 1 : ℝ) := fun m ↦ by
        rw [abs_of_pos (cinfinityAccHalfLen_pos m)]
        dsimp [cinfinityAccHalfLen]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
      exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (Real.norm_eq_abs _).le.trans (hb m))
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds))
    simpa using htend_mid.add (hδ0.div_const 2)
  have hcont_d : Continuous (deriv cinfinityAccFormula) := hc.continuous_deriv le_rfl
  have hlim1 : Tendsto (fun m : ℕ ↦ deriv cinfinityAccFormula (cinfinityAccMid m)) atTop
      (𝓝 (deriv cinfinityAccFormula 1)) :=
    (hcont_d.continuousAt (x := 1)).tendsto.comp htend_mid
  have hlim2 : Tendsto
      (fun m : ℕ ↦ deriv cinfinityAccFormula (cinfinityAccMid m + cinfinityAccHalfLen m / 2))
      atTop (𝓝 (deriv cinfinityAccFormula 1)) :=
    (hcont_d.continuousAt (x := 1)).tendsto.comp htend_half
  simp_rw [hderiv_mid] at hlim1
  simp_rw [hderiv_half] at hlim2
  have h0_eq := tendsto_nhds_unique hlim1 tendsto_const_nhds
  have hhalf_eq := tendsto_nhds_unique hlim2 tendsto_const_nhds
  exact deriv_bumpUnit_half_ne_zero (by linarith)

/-- For `E = ∅` and odd `k : ℕ`, the proof's base function Eq. (20)
(`g_E(x) = -sign(x) |x|^{k+2}`) coincides globally with `x ↦ -(x ^ (k + 2))` and is therefore
`C^∞` (hence `C^{k+2}`). -/
theorem symfunFormula_empty_odd_isSmooth {k : ℕ} (hk : Odd k) :
    let gEmpty : ℝ → ℝ := fun x ↦ -Real.sign x * (|x|) ^ (k + 2)
    ContDiff ℝ ∞ gEmpty ∧ ContDiff ℝ (k + 2 : ℕ) gEmpty := by
  intro gEmpty
  have heq : gEmpty = fun x : ℝ ↦ -(x ^ (k + 2)) := by
    ext x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hsign : Real.sign x = -1 := Real.sign_of_neg hx
      have hodd : Odd (k + 2) := hk.add_even (by decide)
      have hpow : (-x) ^ (k + 2) = -(x ^ (k + 2)) := hodd.neg_pow x
      simp [gEmpty, hsign, abs_of_neg hx, hpow]
    · simp [gEmpty]
    · have hsign : Real.sign x = 1 := Real.sign_of_pos hx
      simp [gEmpty, hsign, abs_of_pos hx]
  rw [heq]
  exact ⟨(contDiff_id.pow (k + 2)).neg,
    ((contDiff_id.pow (k + 2)).neg).of_le (by exact_mod_cast le_top)⟩

end Papers.arxiv_2306_09743
