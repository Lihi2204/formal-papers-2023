/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristina Topalova, Nadia Zlateva,
   "Perturbation Method in Orlicz Sequence Spaces", arXiv:2304.11647v1,
   https://arxiv.org/abs/2304.11647, DOI: https://doi.org/10.1007/s11228-024-00715-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Papers.arxiv_2304_11647.OrliczVariational

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Smooth Bump Penalty, Linear-Slope, and `O(‖h‖^p)` Non-Existence in Orlicz Spaces

This module formalizes the foundational Section 5 setup (`IsNontrivialBump`, `bumpPenalty`, and
the variational minimum extraction) together with Propositions 5.1 and 5.2 (and their `ℓ_1` and
`ℓ_p` (`p ∈ (1, 2]`, `q > p`) corollaries) from H. Topalova and N. Zlateva,
*Perturbation Method in Orlicz Sequence Spaces* (`arXiv:2304.11647v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2304_11647.IsNontrivialBump`, `Papers.arxiv_2304_11647.bumpPenalty`,
  `Papers.arxiv_2304_11647.IsNontrivialBump.isProperOn_bumpPenalty`,
  `Papers.arxiv_2304_11647.IsNontrivialBump.lowerSemicontinuous_bumpPenalty`,
  `Papers.arxiv_2304_11647.IsNontrivialBump.isBounded_dom_bumpPenalty`,
  `Papers.arxiv_2304_11647.IsNontrivialBump.exists_Icc_one_two_and_min_bumpPenalty`: nontrivial
  bump functions, reciprocal-square `EReal` penalty functional, and variational support point
  extraction.
* `Papers.arxiv_2304_11647.limsup_ereal_div_id_pos_iff`,
  `Papers.arxiv_2304_11647.delta2AtZero_of_limsup_div_id_pos`,
  `Papers.arxiv_2304_11647.not_exists_differentiable_nontrivialBump_of_limsup_div_id_pos`,
  `Papers.arxiv_2304_11647.not_exists_differentiable_nontrivialBump_orlicz_power_one`,
  `Papers.arxiv_2304_11647.not_exists_differentiable_nontrivialBump_l1`,
  `Papers.arxiv_2304_11647.not_exists_differentiable_bounded_support_l1`: linear-slope
  generalization and non-existence of Fréchet differentiable bumps on `ℓ_1`.
* `Papers.arxiv_2304_11647.limsup_ereal_div_rpow_eq_top_iff`,
  `Papers.arxiv_2304_11647.isBigO_symmSecondDiff_inv_sq`,
  `Papers.arxiv_2304_11647.not_exists_differentiable_isBigO_rpow_nontrivialBump`,
  `Papers.arxiv_2304_11647.not_exists_differentiable_isBigO_rpow_nontrivialBump_lp`: `O(‖h‖^p)`
  bump non-existence on `ℓ_M` and `O(‖h‖^q)` (`q > p`) bump non-existence on `ℓ_p` (`p ∈ (1, 2]`).

## Source correspondence

Corresponds to Section 5 (`\label{sec:appl}`, lines 569–644) and the first-order smoothness
remarks in Section 1 (lines 91–95) of `main.tex`
(`arXiv:2304.11647v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_11647

open Filter Set Topology Asymptotics PaperLib
open scoped ENNReal NNReal ContDiff

/-! ### Nontrivial Bump Functions and Reciprocal-Square Penalty Functional -/

section BumpAndPenalty

/-- A real-valued function `b : X → ℝ` on a seminormed group is a *nontrivial bump function* if it
is continuous, nonzero at some point, and has bounded support. -/
def IsNontrivialBump {X : Type*} [SeminormedAddCommGroup X] (b : X → ℝ) : Prop :=
  Continuous b ∧ (∃ x : X, b x ≠ 0) ∧ Bornology.IsBounded (Function.support b)

/-- Definitional unfolding of `IsNontrivialBump`. -/
theorem isNontrivialBump_def {X : Type*} [SeminormedAddCommGroup X] (b : X → ℝ) :
    IsNontrivialBump b =
      (Continuous b ∧ (∃ x : X, b x ≠ 0) ∧ Bornology.IsBounded (Function.support b)) :=
  rfl

@[simp, grind =]
theorem isNontrivialBump_iff {X : Type*} [SeminormedAddCommGroup X] {b : X → ℝ} :
    IsNontrivialBump b ↔
      Continuous b ∧ (∃ x : X, b x ≠ 0) ∧ Bornology.IsBounded (Function.support b) :=
  Iff.rfl

/-- Precomposition of a nontrivial bump function with a continuous linear equivalence over `ℝ` is a
nontrivial bump function. -/
theorem IsNontrivialBump.comp_continuousLinearEquiv
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : Y → ℝ} (hb : IsNontrivialBump b) (e : X ≃L[ℝ] Y) :
    IsNontrivialBump (b ∘ e) := by
  obtain ⟨hcont, ⟨y₀, hy₀⟩, hbdd⟩ := hb
  refine ⟨hcont.comp e.continuous, ⟨e.symm y₀, by simp [hy₀]⟩, ?_⟩
  have hsupp : Function.support (b ∘ e) = (e.symm : Y →L[ℝ] X) '' Function.support b := by
    ext x
    simp only [Function.mem_support, Function.comp_apply, mem_image,
      ContinuousLinearEquiv.coe_coe]
    exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa⟩
  rw [hsupp]
  exact (e.symm : Y →L[ℝ] X).lipschitzWith.isBounded_image hbdd

/-- Precomposition of a nontrivial bump function with a linear isometric equivalence over `ℝ` is a
nontrivial bump function. -/
theorem IsNontrivialBump.comp_linearIsometryEquiv
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : Y → ℝ} (hb : IsNontrivialBump b) (e : X ≃ₗᵢ[ℝ] Y) :
    IsNontrivialBump (b ∘ e) :=
  hb.comp_continuousLinearEquiv e.toContinuousLinearEquiv

/-- Equivalence of `IsNontrivialBump (b ∘ e)` and `IsNontrivialBump b` along a linear isometric
equivalence `e`. -/
theorem isNontrivialBump_comp_linearIsometryEquiv_iff
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : Y → ℝ} (e : X ≃ₗᵢ[ℝ] Y) :
    IsNontrivialBump (b ∘ e) ↔ IsNontrivialBump b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_linearIsometryEquiv e⟩
  have hcomp : b = (b ∘ e) ∘ e.symm := funext fun y ↦ by simp
  rw [hcomp]
  exact h.comp_linearIsometryEquiv e.symm

/-- The extended-real reciprocal-square penalty functional associated to `b : X → ℝ`, equal to
`((b x) ^ 2)⁻¹` where `b x ≠ 0` and `⊤` where `b x = 0`. -/
noncomputable def bumpPenalty {X : Type*} (b : X → ℝ) (x : X) : EReal := by
  classical exact if b x ≠ 0 then ((((b x) ^ 2)⁻¹ : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `bumpPenalty`. -/
theorem bumpPenalty_def {X : Type*} (b : X → ℝ) (x : X) :
    bumpPenalty b x =
      by classical exact if b x ≠ 0 then ((((b x) ^ 2)⁻¹ : ℝ) : EReal) else ⊤ :=
  rfl

/-- Evaluation of `bumpPenalty b x` when `b x ≠ 0`. -/
theorem bumpPenalty_of_ne_zero {X : Type*} {b : X → ℝ} {x : X} (hx : b x ≠ 0) :
    bumpPenalty b x = ((((b x) ^ 2)⁻¹ : ℝ) : EReal) := by
  classical rw [bumpPenalty_def, ite_eq_left hx]

/-- Evaluation of `bumpPenalty b x` when `b x = 0`. -/
@[simp, grind =]
theorem bumpPenalty_of_eq_zero {X : Type*} {b : X → ℝ} {x : X} (hx : b x = 0) :
    bumpPenalty b x = ⊤ := by
  classical rw [bumpPenalty_def, ite_eq_right (not_not.mpr hx)]

/-- `bumpPenalty b` never takes the value `⊥`. -/
theorem bumpPenalty_ne_bot {X : Type*} (b : X → ℝ) (x : X) : bumpPenalty b x ≠ ⊥ := by
  by_cases hx : b x = 0
  · simp [hx]
  · rw [bumpPenalty_of_ne_zero hx]
    exact EReal.coe_ne_bot _

/-- Nonnegativity of `bumpPenalty b`. -/
theorem bumpPenalty_nonneg {X : Type*} (b : X → ℝ) (x : X) : (0 : EReal) ≤ bumpPenalty b x := by
  by_cases hx : b x = 0
  · simp [hx]
  · rw [bumpPenalty_of_ne_zero hx]
    exact EReal.coe_nonneg.mpr (by positivity)

/-- Pointwise characterization of `bumpPenalty b x ≠ ⊤`. -/
@[simp, grind =]
theorem bumpPenalty_ne_top_iff {X : Type*} {b : X → ℝ} {x : X} :
    bumpPenalty b x ≠ ⊤ ↔ b x ≠ 0 := by
  by_cases hx : b x = 0
  · simp [hx]
  · simp [hx, bumpPenalty_of_ne_zero hx]

/-- The effective domain `{x | bumpPenalty b x ≠ ⊤}` coincides with `Function.support b`. -/
theorem setOf_bumpPenalty_ne_top {X : Type*} (b : X → ℝ) :
    {x : X | bumpPenalty b x ≠ ⊤} = Function.support b := by
  ext x
  simp [Function.mem_support]

/-- `bumpPenalty b` is bounded below on `Set.univ` by `0`. -/
theorem isBoundedBelowOn_bumpPenalty {X : Type*} (b : X → ℝ) :
    IsBoundedBelowOn Set.univ (bumpPenalty b) :=
  ⟨0, fun x _ ↦ bumpPenalty_nonneg b x⟩

/-- If `b` is continuous, then `bumpPenalty b` is lower semicontinuous on `X`. -/
theorem lowerSemicontinuous_bumpPenalty {X : Type*} [TopologicalSpace X] {b : X → ℝ}
    (hb : Continuous b) : LowerSemicontinuous (bumpPenalty b) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  induction y with
  | bot =>
    convert isOpen_univ
    ext x
    simp only [mem_preimage, mem_Ioi, mem_univ, iff_true, bot_lt_iff_ne_bot]
    exact bumpPenalty_ne_bot b x
  | top =>
    convert isOpen_empty
    ext x
    simp
  | coe r =>
    by_cases hr : r ≤ 0
    · convert isOpen_univ
      ext x
      simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
      by_cases hx : b x = 0
      · simp [hx]
      · rw [bumpPenalty_of_ne_zero hx, EReal.coe_lt_coe_iff]
        exact hr.trans_lt (inv_pos.mpr (sq_pos_of_ne_zero hx))
    · push Not at hr
      have hset : bumpPenalty b ⁻¹' Ioi (r : EReal) = {x : X | (b x) ^ 2 < r⁻¹} := by
        ext x
        simp only [mem_preimage, mem_Ioi, Set.mem_ofPred_eq]
        by_cases hx : b x = 0
        · simp [hx, inv_pos.mpr hr]
        · rw [bumpPenalty_of_ne_zero hx, EReal.coe_lt_coe_iff]
          exact lt_inv_comm₀ hr (sq_pos_of_ne_zero hx)
      rw [hset]
      exact isOpen_lt (hb.pow 2) continuous_const

/-- For any nontrivial bump function `b`, `bumpPenalty b` is proper on `Set.univ`. -/
theorem IsNontrivialBump.isProperOn_bumpPenalty {X : Type*} [SeminormedAddCommGroup X]
    {b : X → ℝ} (hb : IsNontrivialBump b) :
    IsProperOn Set.univ (bumpPenalty b) := by
  obtain ⟨_, ⟨x₀, hx₀⟩, _⟩ := hb
  refine ⟨fun x _ ↦ bumpPenalty_ne_bot b x, x₀, mem_univ x₀, ?_⟩
  rw [bumpPenalty_of_ne_zero hx₀]
  exact EReal.coe_ne_top _

/-- For any nontrivial bump function `b`, `bumpPenalty b` is lower semicontinuous. -/
theorem IsNontrivialBump.lowerSemicontinuous_bumpPenalty {X : Type*} [SeminormedAddCommGroup X]
    {b : X → ℝ} (hb : IsNontrivialBump b) :
    LowerSemicontinuous (bumpPenalty b) :=
  Papers.arxiv_2304_11647.lowerSemicontinuous_bumpPenalty hb.1

/-- For any nontrivial bump function `b`, the effective domain `{x | bumpPenalty b x ≠ ⊤}` is
bounded. -/
theorem IsNontrivialBump.isBounded_dom_bumpPenalty {X : Type*} [SeminormedAddCommGroup X]
    {b : X → ℝ} (hb : IsNontrivialBump b) :
    Bornology.IsBounded {x : X | bumpPenalty b x ≠ ⊤} := by
  rw [setOf_bumpPenalty_ne_top]
  exact hb.2.2

/-- Subtractive Orlicz variational principle specialized to `bumpPenalty b`: if `M` satisfies `Δ₂`
at zero and `b` is a nontrivial bump on `OrliczSeqSpace M`, then there exist `a ∈ ℓ_∞` with
`a n ∈ [1, 2]` for all `n` and `x_bar` with `b x_bar ≠ 0` minimizing
`y ↦ ((b y) ^ 2)⁻¹ - weightedSigma M a y` over `{y | b y ≠ 0}` (and globally in `EReal`). -/
theorem IsNontrivialBump.exists_Icc_one_two_and_min_bumpPenalty
    {M : MusielakOrliczSeq.OrliczFun} (hM : M.Delta2AtZero)
    {b : OrliczSeqSpace M → ℝ} (hb : IsNontrivialBump b) :
    ∃ (a : lp (fun _ : ℕ ↦ ℝ) ⊤) (x_bar : OrliczSeqSpace M),
      (∀ n : ℕ, a n ∈ Set.Icc (1 : ℝ) 2) ∧
      b x_bar ≠ 0 ∧
      (∀ x : OrliczSeqSpace M,
        bumpPenalty b x_bar - (weightedSigma M a x_bar : EReal) ≤
          bumpPenalty b x - (weightedSigma M a x : EReal)) ∧
      ∀ x : OrliczSeqSpace M, b x ≠ 0 →
        weightedSigma M a x - weightedSigma M a x_bar ≤
          ((b x) ^ 2)⁻¹ - ((b x_bar) ^ 2)⁻¹ := by
  obtain ⟨a, ha_mem, x_bar, hne_top, hmin⟩ :=
    exists_Icc_and_forall_le_sub_weightedSigma hM hb.isProperOn_bumpPenalty
      hb.lowerSemicontinuous_bumpPenalty (isBoundedBelowOn_bumpPenalty b)
      hb.isBounded_dom_bumpPenalty zero_lt_one one_lt_two
  have hbx_ne : b x_bar ≠ 0 := bumpPenalty_ne_top_iff.mp hne_top
  refine ⟨a, x_bar, ha_mem, hbx_ne, hmin, fun x hbx ↦ ?_⟩
  have hle := hmin x
  rw [bumpPenalty_of_ne_zero hbx_ne, bumpPenalty_of_ne_zero hbx,
    ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
  linarith

/-- Symmetric midpoint lower bound for an Orlicz function `M`: `2 * M t ≤ M |u + t| + M |u - t|`
whenever `|u| < t`. -/
lemma two_mul_le_symm_of_abs_lt (M : MusielakOrliczSeq.OrliczFun) {u t : ℝ}
    (hut : |u| < t) : 2 * M t ≤ M |u + t| + M |u - t| := by
  obtain ⟨hu_neg, hu_pos⟩ := abs_lt.mp hut
  rw [abs_of_pos (by linarith), ← abs_neg (u - t), neg_sub, abs_of_pos (by linarith)]
  have hc := M.convex_comb_le (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by linarith : 0 ≤ u + t) (by linarith : 0 ≤ t - u)
  rw [show (1 / 2 : ℝ) * (u + t) + (1 / 2 : ℝ) * (t - u) = t by ring] at hc
  linarith

/-- Unconditional nonnegativity of the symmetric second difference
`M |u + t| + M |u - t| - 2 * M |u|` for any `u, t : ℝ`. -/
lemma symmSecondDiff_nonneg (M : MusielakOrliczSeq.OrliczFun) (u t : ℝ) :
    0 ≤ M |u + t| + M |u - t| - 2 * M |u| := by
  have htri : |u| ≤ (1 / 2 : ℝ) * |u + t| + (1 / 2 : ℝ) * |u - t| := by
    have := abs_add_le ((1 / 2 : ℝ) * (u + t)) ((1 / 2 : ℝ) * (u - t))
    have heq : (1 / 2 : ℝ) * (u + t) + (1 / 2 : ℝ) * (u - t) = u := by ring
    rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    exact this
  have hmono := M.monotoneOn (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (by positivity)) htri
  have hcomb := M.convex_comb_le (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (abs_nonneg (u + t)) (abs_nonneg (u - t))
  linarith

end BumpAndPenalty

/-! ### Linear-Slope Orlicz Spaces and Non-Existence of Fréchet Bumps on `ℓ_1` -/

section LinearSlopeAndL1

/-- Monotonicity of the secant slope `t ↦ M t / t` on `(0, ∞)` for any Orlicz function `M`. -/
private lemma div_id_le_div_id_of_le (M : MusielakOrliczSeq.OrliczFun)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    M s / s ≤ M t / t := by
  have ht : 0 < t := hs.trans_le hst
  have hθ : s / t ≤ 1 := (div_le_one ht).mpr hst
  have hmul := M.map_mul_le (div_nonneg hs.le ht.le) hθ ht.le
  rw [div_mul_cancel₀ s ht.ne', div_mul_eq_mul_div, le_div_iff₀ ht] at hmul
  rw [div_le_div_iff₀ hs ht]
  linarith

/-- For a non-degenerate Orlicz function `M`, `limsup_{t → 0⁺} M(t)/t > 0` holds if and only if
there exists `c > 0` such that `c * t ≤ M t` for all `t > 0` (and in that case `M` is equivalent to
`t` near `0`, i.e. `c * t ≤ M t ≤ M 1 * t` on `[0, 1]`). -/
theorem limsup_ereal_div_id_pos_iff (M : MusielakOrliczSeq.OrliczFun) :
    0 < Filter.limsup (fun t : ℝ ↦ ((M t / t : ℝ) : EReal)) (𝓝[>] 0) ↔
      ∃ c > (0 : ℝ), ∀ t > 0, c * t ≤ M t := by
  have hneBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  constructor
  · intro hpos
    set L : EReal := Filter.limsup (fun t : ℝ ↦ ((M t / t : ℝ) : EReal)) (𝓝[>] 0)
    have hL_le : L ≤ ((M 1 : ℝ) : EReal) := by
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      exact EReal.coe_le_coe_iff.mpr ((div_id_le_div_id_of_le M ht0 ht1.le).trans_eq (div_one _))
    have hL_ne_top : L ≠ ⊤ := (hL_le.trans_lt (EReal.coe_lt_top _)).ne
    have hL_ne_bot : L ≠ ⊥ := ((EReal.bot_lt_coe 0).trans hpos).ne'
    lift L to ℝ using ⟨hL_ne_top, hL_ne_bot⟩ with r hr
    have hr_pos : 0 < r := EReal.coe_pos.mp hpos
    refine ⟨r / 2, half_pos hr_pos, fun t ht ↦ ?_⟩
    have hlt_L : ((r / 2 : ℝ) : EReal) < L := by
      rw [← hr]; exact EReal.coe_lt_coe_iff.mpr (half_lt_self hr_pos)
    have hfreq := Filter.frequently_lt_of_lt_limsup
      (u := fun s : ℝ ↦ ((M s / s : ℝ) : EReal)) (f := 𝓝[>] 0) (by isBoundedDefault) hlt_L
    have hev_pos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s ≤ t := by
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs using ⟨hs.1, hs.2.le⟩
    obtain ⟨s, hs_gt, hs_pos, hs_le⟩ := (hfreq.and_eventually hev_pos).exists
    have hslope : r / 2 ≤ M t / t :=
      (EReal.coe_lt_coe_iff.mp hs_gt).le.trans (div_id_le_div_id_of_le M hs_pos hs_le)
    exact (le_div_iff₀ ht).mp hslope
  · rintro ⟨c, hc, hbound⟩
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (c : EReal) ≤ ((M t / t : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ ht).mpr (hbound t ht))
    exact (EReal.coe_pos.mpr hc).trans_le (Filter.le_limsup_of_frequently_le hev.frequently)

/-- Any Orlicz function `M` with `limsup_{t → 0⁺} M(t)/t > 0` is equivalent to `t` on `[0, 1]` and
satisfies `M.Delta2AtZero`. -/
theorem delta2AtZero_of_limsup_div_id_pos {M : MusielakOrliczSeq.OrliczFun}
    (hlim : 0 < Filter.limsup (fun t : ℝ ↦ ((M t / t : ℝ) : EReal)) (𝓝[>] 0)) :
    (∃ c > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, c * t ≤ M t ∧ M t ≤ M 1 * t) ∧
      M.Delta2AtZero := by
  obtain ⟨c, hc, hlow⟩ := (limsup_ereal_div_id_pos_iff M).mp hlim
  have hM1 : 0 < M 1 := M.pos_of_pos zero_lt_one
  have hequiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, c * t ≤ M t ∧ M t ≤ M 1 * t := by
    rintro t ⟨ht0, ht1⟩
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · simp
    · refine ⟨hlow t htpos, ?_⟩
      have hmul := M.map_mul_le ht0 ht1 zero_le_one
      simpa [mul_comm] using hmul
  refine ⟨⟨c, hc, hequiv⟩, ?_⟩
  rw [MusielakOrliczSeq.OrliczFun.delta2AtZero_iff]
  refine ⟨2 * M 1 / c, by positivity, 1 / 2, by norm_num, fun t ⟨ht0, ht_half⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simp
  · have h2t_mem : 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, by linarith⟩
    have hup := (hequiv (2 * t) h2t_mem).2
    have hdn := (hequiv t ht_mem).1
    calc M (2 * t) ≤ M 1 * (2 * t) := hup
      _ = (2 * M 1 / c) * (c * t) := by field_simp [hc.ne']
      _ ≤ (2 * M 1 / c) * M t := mul_le_mul_of_nonneg_left hdn (by positivity)

/-- Symmetric first-order vanish lemma: if `r : X → ℝ` is Fréchet differentiable at `x_bar`, then
`(r (x_bar + h) + r (x_bar - h) - 2 * r x_bar) / ‖h‖ → 0` as `h → 0`. -/
private lemma tendsto_symmSecondDiff_div_norm_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {r : X → ℝ} {x_bar : X}
    (hr : DifferentiableAt ℝ r x_bar) :
    Tendsto (fun h : X ↦ (r (x_bar + h) + r (x_bar - h) - 2 * r x_bar) / ‖h‖) (𝓝 0) (𝓝 0) := by
  set L := fderiv ℝ r x_bar
  have htr : Tendsto (fun h : X ↦ x_bar + h) (𝓝 0) (𝓝 x_bar) := by
    simpa only [add_zero, id_eq] using
      (tendsto_const_nhds (x := x_bar)).add (tendsto_id (x := 𝓝 (0 : X)))
  have ho₁_vec : (fun h : X ↦ r (x_bar + h) - r x_bar - L h) =o[𝓝 0] (fun h : X ↦ h) :=
    (hr.hasFDerivAt.isLittleO.comp_tendsto htr).congr'
      (Eventually.of_forall fun h ↦ by simp [L])
      (Eventually.of_forall fun h ↦ by simp)
  have ho₁ : (fun h : X ↦ r (x_bar + h) - r x_bar - L h) =o[𝓝 0] (fun h : X ↦ ‖h‖) :=
    ho₁_vec.norm_right
  have hneg : Tendsto (fun h : X ↦ -h) (𝓝 (0 : X)) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : X))).tendsto
  have ho₂ : (fun h : X ↦ r (x_bar - h) - r x_bar + L h) =o[𝓝 0] (fun h : X ↦ ‖h‖) :=
    (ho₁.comp_tendsto hneg).congr'
      (Eventually.of_forall fun h ↦ by
        change r (x_bar + -h) - r x_bar - L (-h) = r (x_bar - h) - r x_bar + L h
        rw [← sub_eq_add_neg, map_neg, sub_neg_eq_add])
      (Eventually.of_forall fun h ↦ norm_neg h)
  have hsum : (fun h : X ↦ r (x_bar + h) + r (x_bar - h) - 2 * r x_bar) =o[𝓝 0]
      (fun h : X ↦ ‖h‖) :=
    (ho₁.add ho₂).congr'
      (Eventually.of_forall fun h ↦ by dsimp; ring)
      (Eventually.of_forall fun _ ↦ rfl)
  exact hsum.tendsto_div_nhds_zero

/-- On any Orlicz sequence space `OrliczSeqSpace M` whose Orlicz function satisfies
`limsup_{t → 0⁺} M(t)/t > 0`, there is no nontrivial Fréchet differentiable bump function. -/
theorem not_exists_differentiable_nontrivialBump_of_limsup_div_id_pos
    {M : MusielakOrliczSeq.OrliczFun}
    (hlim : 0 < Filter.limsup (fun t : ℝ ↦ ((M t / t : ℝ) : EReal)) (𝓝[>] 0)) :
    ¬ ∃ b : OrliczSeqSpace M → ℝ, IsNontrivialBump b ∧ Differentiable ℝ b := by
  rintro ⟨b, hb, hdiff⟩
  obtain ⟨c, hc, hlow⟩ := (limsup_ereal_div_id_pos_iff M).mp hlim
  have hM : M.Delta2AtZero := (delta2AtZero_of_limsup_div_id_pos hlim).2
  obtain ⟨a, x_bar, ha_mem, hbx_ne, -, hmin_real⟩ :=
    hb.exists_Icc_one_two_and_min_bumpPenalty hM
  let r : OrliczSeqSpace M → ℝ := fun y ↦ ((b y) ^ 2)⁻¹
  have hr_diff : DifferentiableAt ℝ r x_bar :=
    ((hdiff.differentiableAt.pow 2).inv (pow_ne_zero 2 hbx_ne))
  have hr_tend : Tendsto (fun h : OrliczSeqSpace M ↦
      (r (x_bar + h) + r (x_bar - h) - 2 * r x_bar) / ‖h‖) (𝓝 0) (𝓝 0) :=
    tendsto_symmSecondDiff_div_norm_zero hr_diff
  have hne_open : IsOpen {y : OrliczSeqSpace M | b y ≠ 0} :=
    isOpen_ne_fun hb.1 continuous_const
  obtain ⟨δ₁, hδ₁_pos, hball_ne⟩ := Metric.isOpen_iff.mp hne_open x_bar hbx_ne
  set κ : ℝ := (M.inv 1)⁻¹
  have hκ_pos : 0 < κ := inv_pos.mpr (M.inv_pos_of_pos zero_lt_one)
  have hbound_ev : ∀ᶠ h : OrliczSeqSpace M in 𝓝 0,
      (r (x_bar + h) + r (x_bar - h) - 2 * r x_bar) / ‖h‖ < c / κ :=
    hr_tend.eventually (Iio_mem_nhds (div_pos hc hκ_pos))
  obtain ⟨δ₂, hδ₂_pos, hball_lt⟩ := Metric.eventually_nhds_iff.mp hbound_ev
  set t : ℝ := min δ₁ δ₂ / (2 * κ)
  have ht_pos : 0 < t := div_pos (lt_min hδ₁_pos hδ₂_pos) (by positivity)
  have htκ_lt_δ₁ : t * κ < δ₁ := by
    have h1 : t * κ = min δ₁ δ₂ / 2 := by dsimp [t]; field_simp [hκ_pos.ne']
    linarith [min_le_left δ₁ δ₂]
  have htκ_lt_δ₂ : t * κ < δ₂ := by
    have h1 : t * κ = min δ₁ δ₂ / 2 := by dsimp [t]; field_simp [hκ_pos.ne']
    linarith [min_le_right δ₁ δ₂]
  have htend_Mxn : Tendsto (fun k : ℕ ↦ M |x_bar k|) atTop (𝓝 0) :=
    (summable_M_abs_of_delta2AtZero hM x_bar).tendsto_atTop_zero
  have htend_abs : Tendsto (fun k : ℕ ↦ |x_bar k|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs, norm_zero] using (tendsto_coord_zero x_bar).norm
  have hev_n : ∀ᶠ k : ℕ in atTop, |x_bar k| < t ∧ M |x_bar k| < M t / 2 :=
    (htend_abs.eventually (Iio_mem_nhds ht_pos)).and
      (htend_Mxn.eventually (Iio_mem_nhds (half_pos (M.pos_of_pos ht_pos))))
  obtain ⟨n, hxn_lt, hMxn_lt⟩ := hev_n.exists
  set h : OrliczSeqSpace M := t • basisVec M n
  have hh_norm : ‖h‖ = t * κ := by
    rw [norm_smul, norm_basisVec, Real.norm_of_nonneg ht_pos.le]
  have hh_pos : 0 < ‖h‖ := by rw [hh_norm]; positivity
  have hb_plus : b (x_bar + h) ≠ 0 := hball_ne <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hh_norm]; exact htκ_lt_δ₁
  have hb_minus : b (x_bar - h) ≠ 0 := hball_ne <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hh_norm]; exact htκ_lt_δ₁
  have hle_plus := hmin_real (x_bar + h) hb_plus
  have hle_minus := hmin_real (x_bar - h) hb_minus
  have hga_le_r :
      weightedSigma M a (x_bar + h) + weightedSigma M a (x_bar - h) -
        2 * weightedSigma M a x_bar ≤
      r (x_bar + h) + r (x_bar - h) - 2 * r x_bar := by
    dsimp [r]; linarith
  have hga_eq := weightedSigma_symmSecondDiff_basisVec hM a x_bar t n
  have hmid : 2 * M t ≤ M |x_bar n + t| + M |x_bar n - t| :=
    two_mul_le_symm_of_abs_lt M hxn_lt
  have hdiff_ge : c * t < a n * (M |x_bar n + t| + M |x_bar n - t| - 2 * M |x_bar n|) := by
    have hMt_diff : M t < M |x_bar n + t| + M |x_bar n - t| - 2 * M |x_bar n| := by linarith
    calc c * t ≤ M t := hlow t ht_pos
      _ < M |x_bar n + t| + M |x_bar n - t| - 2 * M |x_bar n| := hMt_diff
      _ ≤ a n * (M |x_bar n + t| + M |x_bar n - t| - 2 * M |x_bar n|) :=
        le_mul_of_one_le_left (by linarith [M.pos_of_pos ht_pos]) (ha_mem n).1
  have hr_gt : c / κ < (r (x_bar + h) + r (x_bar - h) - 2 * r x_bar) / ‖h‖ := by
    rw [hh_norm, div_lt_div_iff₀ hκ_pos (mul_pos ht_pos hκ_pos)]
    nlinarith [mul_le_mul_of_nonneg_right (hga_eq ▸ hga_le_r) hκ_pos.le]
  have hr_lt : (r (x_bar + h) + r (x_bar - h) - 2 * r x_bar) / ‖h‖ < c / κ :=
    hball_lt (by rw [dist_zero_right, hh_norm]; exact htκ_lt_δ₂)
  linarith

/-- On the power Orlicz sequence space `OrliczSeqSpace (OrliczFun.power 1 le_rfl)`, there is no
nontrivial Fréchet differentiable bump function. -/
theorem not_exists_differentiable_nontrivialBump_orlicz_power_one :
    ¬ ∃ b : OrliczSeqSpace (MusielakOrliczSeq.OrliczFun.power 1 le_rfl) → ℝ,
      IsNontrivialBump b ∧ Differentiable ℝ b := by
  refine not_exists_differentiable_nontrivialBump_of_limsup_div_id_pos ?_
  rw [limsup_ereal_div_id_pos_iff]
  refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  simp [Real.rpow_one]

/-- **Non-existence of nontrivial Fréchet differentiable bumps on `ℓ_1`**: on
`lp (fun _ : ℕ ↦ ℝ) 1`, there is no nontrivial Fréchet differentiable bump function. -/
theorem not_exists_differentiable_nontrivialBump_l1 :
    ¬ ∃ b : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ, IsNontrivialBump b ∧ Differentiable ℝ b := by
  rintro ⟨b, hb, hdiff⟩
  refine not_exists_differentiable_nontrivialBump_orlicz_power_one
    ⟨b ∘ l1LinearIsometryEquiv.symm, hb.comp_linearIsometryEquiv l1LinearIsometryEquiv.symm, ?_⟩
  exact hdiff.comp l1LinearIsometryEquiv.symm.differentiable

/-- Variant of `not_exists_differentiable_nontrivialBump_l1` omitting `Continuous b` from the
hypotheses (since `Differentiable ℝ b` automatically supplies continuity). -/
theorem not_exists_differentiable_bounded_support_l1 :
    ¬ ∃ b : lp (fun _ : ℕ ↦ ℝ) 1 → ℝ,
      (∃ x, b x ≠ 0) ∧ Bornology.IsBounded (Function.support b) ∧ Differentiable ℝ b := by
  rintro ⟨b, hne, hbdd, hdiff⟩
  exact not_exists_differentiable_nontrivialBump_l1 ⟨b, ⟨hdiff.continuous, hne, hbdd⟩, hdiff⟩

end LinearSlopeAndL1

/-! ### `O(‖h‖^p)` Taylor-Remainder Bumps in Orlicz and `ℓ_p` Spaces (`p ∈ (1, 2]`) -/

section PowerRemainderAndLp

/-- Characterization of `limsup_{t → 0⁺} (M t / t ^ p : EReal) = ⊤` via frequent arbitrary real
lower bounds on `(0, ∞)`. -/
theorem limsup_ereal_div_rpow_eq_top_iff (M : MusielakOrliczSeq.OrliczFun) (p : ℝ) :
    Filter.limsup (fun t : ℝ ↦ ((M t / t ^ p : ℝ) : EReal)) (𝓝[>] 0) = ⊤ ↔
      ∀ K : ℝ, ∃ᶠ t in 𝓝[>] 0, K < M t / t ^ p := by
  have hneBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  constructor
  · intro htop K
    have hlt : (K : EReal) <
        Filter.limsup (fun t : ℝ ↦ ((M t / t ^ p : ℝ) : EReal)) (𝓝[>] 0) := by
      rw [htop]; exact EReal.coe_lt_top K
    have hfreq := Filter.frequently_lt_of_lt_limsup
      (u := fun t : ℝ ↦ ((M t / t ^ p : ℝ) : EReal)) (f := 𝓝[>] 0) (by isBoundedDefault) hlt
    exact hfreq.mono fun t ht ↦ EReal.coe_lt_coe_iff.mp ht
  · intro hfreq
    rw [eq_top_iff]
    refine le_of_forall_lt fun y hy ↦ ?_
    induction y with
    | bot =>
      have h0 := (hfreq 0).mono fun t ht ↦ EReal.coe_le_coe_iff.mpr ht.le
      exact (EReal.bot_lt_coe 0).trans_le (Filter.le_limsup_of_frequently_le h0)
    | top => exact (lt_irrefl ⊤ hy).elim
    | coe K =>
      have hK := (hfreq (K + 1)).mono fun t ht ↦ EReal.coe_le_coe_iff.mpr ht.le
      have hle : ((K + 1 : ℝ) : EReal) ≤
          Filter.limsup (fun t : ℝ ↦ ((M t / t ^ p : ℝ) : EReal)) (𝓝[>] 0) :=
        Filter.le_limsup_of_frequently_le hK
      exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hle

/-- Algebraic reciprocal-square expansion: for `u₀ ≠ 0` and `u = u₀ + d ≠ 0`,
`(u ^ 2)⁻¹ - (u₀ ^ 2)⁻¹ + 2 * (u₀ ^ 3)⁻¹ * d = d ^ 2 * (3 * u₀ + 2 * d) / (u₀ ^ 3 * u ^ 2)`. -/
private lemma inv_sq_taylor_identity {u₀ d : ℝ} (hu₀ : u₀ ≠ 0) (hu : u₀ + d ≠ 0) :
    ((u₀ + d) ^ 2)⁻¹ - (u₀ ^ 2)⁻¹ + 2 * (u₀ ^ 3)⁻¹ * d =
      d ^ 2 * (3 * u₀ + 2 * d) / (u₀ ^ 3 * (u₀ + d) ^ 2) := by
  field_simp [hu₀, hu]
  ring

/-- If `b : X → ℝ` is Fréchet differentiable at `x_bar` with `b x_bar ≠ 0` and satisfies
`b (x_bar + h) - b x_bar - fderiv ℝ b x_bar h = O(‖h‖ ^ p)` as `h → 0` for some `p ∈ (1, 2]`, then
the symmetric second difference of `r y = ((b y) ^ 2)⁻¹` at `x_bar` is `O(‖h‖ ^ p)` as `h → 0`
(and in particular its ratio with `‖h‖ ^ p` is bounded near `0`). -/
theorem isBigO_symmSecondDiff_inv_sq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : X → ℝ} {x_bar : X} {p : ℝ} (hp : p ∈ Set.Ioc 1 2)
    (hdiff : DifferentiableAt ℝ b x_bar) (hbx : b x_bar ≠ 0)
    (hO : (fun h : X ↦ b (x_bar + h) - b x_bar - fderiv ℝ b x_bar h) =O[𝓝 0]
      (fun h : X ↦ ‖h‖ ^ p)) :
    (fun h : X ↦
        (((b (x_bar + h)) ^ 2)⁻¹ + ((b (x_bar - h)) ^ 2)⁻¹ - 2 * ((b x_bar) ^ 2)⁻¹)) =O[𝓝 0]
      (fun h : X ↦ ‖h‖ ^ p) := by
  set u₀ : ℝ := b x_bar
  set L : X →L[ℝ] ℝ := fderiv ℝ b x_bar
  have hu₀_abs : 0 < |u₀| := abs_pos.mpr hbx
  obtain ⟨C₁, hC₁_ev⟩ := hO.bound
  set C : ℝ := max C₁ 0
  have hC_nn : 0 ≤ C := le_max_right C₁ 0
  -- First-order increment bound `|b (x_bar + h) - u₀| ≤ (‖L‖ + 1) * ‖h‖` and `≤ |u₀| / 2` near `0`.
  have htr : Tendsto (fun h : X ↦ x_bar + h) (𝓝 0) (𝓝 x_bar) := by
    simpa only [add_zero, id_eq] using
      (tendsto_const_nhds (x := x_bar)).add (tendsto_id (x := 𝓝 (0 : X)))
  have ho_diff : (fun h : X ↦ b (x_bar + h) - u₀ - L h) =o[𝓝 0] (fun h : X ↦ h) :=
    (hdiff.hasFDerivAt.isLittleO.comp_tendsto htr).congr'
      (Eventually.of_forall fun h ↦ by simp [u₀, L])
      (Eventually.of_forall fun h ↦ by simp)
  have hev_lip : ∀ᶠ h : X in 𝓝 0, |b (x_bar + h) - u₀| ≤ (‖L‖ + 1) * ‖h‖ := by
    filter_upwards [ho_diff.bound zero_lt_one] with h hh
    rw [Real.norm_eq_abs, one_mul] at hh
    have hL : |L h| ≤ ‖L‖ * ‖h‖ := by simpa only [Real.norm_eq_abs] using L.le_opNorm h
    have htri : |b (x_bar + h) - u₀| ≤ |b (x_bar + h) - u₀ - L h| + |L h| := by
      simpa using abs_add_le (b (x_bar + h) - u₀ - L h) (L h)
    linarith
  have hev_half : ∀ᶠ h : X in 𝓝 0, |b (x_bar + h) - u₀| ≤ |u₀| / 2 := by
    have hshift : Tendsto (fun h : X ↦ b (x_bar + h) - u₀) (𝓝 0) (𝓝 0) := by
      simpa [u₀] using (hdiff.continuousAt.tendsto.comp htr).sub (tendsto_const_nhds (x := u₀))
    filter_upwards [hshift.eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hu₀_abs))] with h hh
    rw [Real.dist_eq, sub_zero] at hh
    exact hh.le
  have hev_norm1 : ∀ᶠ h : X in 𝓝 0, ‖h‖ ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : X) zero_lt_one] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    exact hh.le
  -- Bound the first-order Taylor error of `y ↦ ((b y) ^ 2)⁻¹` at `x_bar + h`.
  set K₁ : ℝ := 2 * (|u₀| ^ 3)⁻¹ * C +
    4 * (‖L‖ + 1) ^ 2 * (4 * |u₀|) / (|u₀| ^ 3 * |u₀| ^ 2)
  have hev_one_side : ∀ᶠ h : X in 𝓝 0,
      |((b (x_bar + h)) ^ 2)⁻¹ - (u₀ ^ 2)⁻¹ + 2 * (u₀ ^ 3)⁻¹ * L h| ≤
        K₁ * ‖h‖ ^ p := by
    filter_upwards [hC₁_ev, hev_lip, hev_half, hev_norm1] with h hR hlip hhalf hh1
    set d : ℝ := b (x_bar + h) - u₀
    set R : ℝ := d - L h
    have hu_eq : b (x_bar + h) = u₀ + d := by dsimp [d]; ring
    have hu_lb : |u₀| / 2 ≤ |u₀ + d| := by
      have htri : |u₀| ≤ |u₀ + d| + |-d| := by
        simpa using abs_add_le (u₀ + d) (-d)
      rw [abs_neg] at htri
      linarith
    have hu_ne : u₀ + d ≠ 0 := abs_pos.mp ((half_pos hu₀_abs).trans_le hu_lb)
    have hid := inv_sq_taylor_identity hbx hu_ne
    have hsplit : ((u₀ + d) ^ 2)⁻¹ - (u₀ ^ 2)⁻¹ + 2 * (u₀ ^ 3)⁻¹ * L h =
        -2 * (u₀ ^ 3)⁻¹ * R + d ^ 2 * (3 * u₀ + 2 * d) / (u₀ ^ 3 * (u₀ + d) ^ 2) := by
      have hdR : d = L h + R := by dsimp [R]; ring
      linarith [hid]
    rw [hu_eq, hsplit]
    have hR_abs : |R| ≤ C * ‖h‖ ^ p := by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) p)] at hR
      exact hR.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0)
        (Real.rpow_nonneg (norm_nonneg h) p))
    have hterm1 : |-2 * (u₀ ^ 3)⁻¹ * R| ≤ 2 * (|u₀| ^ 3)⁻¹ * C * ‖h‖ ^ p := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_inv, abs_pow]
      have hmul := mul_le_mul_of_nonneg_left hR_abs (by positivity : 0 ≤ 2 * (|u₀| ^ 3)⁻¹)
      linarith
    have h3u : |3 * u₀ + 2 * d| ≤ 4 * |u₀| := by
      have htri := abs_add_le (3 * u₀) (2 * d)
      have h3 : |3 * u₀| = 3 * |u₀| := by rw [abs_mul, abs_of_pos (by norm_num)]
      have h2d : |2 * d| = 2 * |d| := by rw [abs_mul, abs_of_pos two_pos]
      linarith
    have hden_lb : |u₀| ^ 3 * (|u₀| ^ 2 / 4) ≤ |u₀ ^ 3 * (u₀ + d) ^ 2| := by
      rw [abs_mul, abs_pow, abs_pow]
      have hsq : |u₀| / 2 * (|u₀| / 2) ≤ |u₀ + d| * |u₀ + d| :=
        mul_le_mul hu_lb hu_lb (by positivity) (by positivity)
      have hsq' : |u₀| ^ 2 / 4 ≤ |u₀ + d| ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_left hsq' (by positivity)
    have hd_sq : d ^ 2 ≤ (‖L‖ + 1) ^ 2 * ‖h‖ ^ 2 := by
      have hsq : |d| * |d| ≤ ((‖L‖ + 1) * ‖h‖) * ((‖L‖ + 1) * ‖h‖) :=
        mul_le_mul hlip hlip (abs_nonneg d) (by positivity)
      have hsq_d : |d| * |d| = d ^ 2 := by rw [← sq, sq_abs]
      linarith
    have hnorm_sq_le_rpow : ‖h‖ ^ 2 ≤ ‖h‖ ^ p := by
      rcases eq_or_lt_of_le (norm_nonneg h) with hh0 | hh_pos
      · rw [← hh0, zero_pow two_ne_zero, Real.zero_rpow (zero_lt_one.trans hp.1).ne']
      · rw [← Real.rpow_natCast ‖h‖ 2]
        exact Real.rpow_le_rpow_of_exponent_ge hh_pos hh1 (by exact_mod_cast hp.2)
    have hterm2 : |d ^ 2 * (3 * u₀ + 2 * d) / (u₀ ^ 3 * (u₀ + d) ^ 2)| ≤
        4 * (‖L‖ + 1) ^ 2 * (4 * |u₀|) / (|u₀| ^ 3 * |u₀| ^ 2) * ‖h‖ ^ p := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg d)]
      have hnum : d ^ 2 * |3 * u₀ + 2 * d| ≤ (‖L‖ + 1) ^ 2 * (4 * |u₀|) * ‖h‖ ^ p := by
        calc d ^ 2 * |3 * u₀ + 2 * d|
            ≤ ((‖L‖ + 1) ^ 2 * ‖h‖ ^ 2) * (4 * |u₀|) :=
              mul_le_mul hd_sq h3u (abs_nonneg _) (by positivity)
          _ = (‖L‖ + 1) ^ 2 * (4 * |u₀|) * ‖h‖ ^ 2 := by ring
          _ ≤ (‖L‖ + 1) ^ 2 * (4 * |u₀|) * ‖h‖ ^ p :=
              mul_le_mul_of_nonneg_left hnorm_sq_le_rpow (by positivity)
      have hden_pos : 0 < |u₀| ^ 3 * (|u₀| ^ 2 / 4) := by positivity
      calc d ^ 2 * |3 * u₀ + 2 * d| / |u₀ ^ 3 * (u₀ + d) ^ 2|
          ≤ d ^ 2 * |3 * u₀ + 2 * d| / (|u₀| ^ 3 * (|u₀| ^ 2 / 4)) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_lb
        _ ≤ ((‖L‖ + 1) ^ 2 * (4 * |u₀|) * ‖h‖ ^ p) / (|u₀| ^ 3 * (|u₀| ^ 2 / 4)) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
        _ = 4 * (‖L‖ + 1) ^ 2 * (4 * |u₀|) / (|u₀| ^ 3 * |u₀| ^ 2) * ‖h‖ ^ p := by
            field_simp [hu₀_abs.ne']
    have htri_sum := abs_add_le (-2 * (u₀ ^ 3)⁻¹ * R)
      (d ^ 2 * (3 * u₀ + 2 * d) / (u₀ ^ 3 * (u₀ + d) ^ 2))
    dsimp [K₁]
    linarith
  -- Symmetrize with `-h` so the linear term `2 * (u₀ ^ 3)⁻¹ * L h` cancels!
  have hneg : Tendsto (fun h : X ↦ -h) (𝓝 (0 : X)) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : X))).tendsto
  have hev_neg_side : ∀ᶠ h : X in 𝓝 0,
      |((b (x_bar - h)) ^ 2)⁻¹ - (u₀ ^ 2)⁻¹ - 2 * (u₀ ^ 3)⁻¹ * L h| ≤
        K₁ * ‖h‖ ^ p := by
    filter_upwards [hneg.eventually hev_one_side] with h hh
    simpa only [← sub_eq_add_neg x_bar h, map_neg, mul_neg, ← sub_eq_add_neg _ (2 * _ * L h),
      norm_neg] using hh
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * K₁, ?_⟩
  filter_upwards [hev_one_side, hev_neg_side] with h h1 h2
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) p)]
  have htri := abs_add_le
    (((b (x_bar + h)) ^ 2)⁻¹ - (u₀ ^ 2)⁻¹ + 2 * (u₀ ^ 3)⁻¹ * L h)
    (((b (x_bar - h)) ^ 2)⁻¹ - (u₀ ^ 2)⁻¹ - 2 * (u₀ ^ 3)⁻¹ * L h)
  have hsum_eq : (((b (x_bar + h)) ^ 2)⁻¹ - (u₀ ^ 2)⁻¹ + 2 * (u₀ ^ 3)⁻¹ * L h) +
      (((b (x_bar - h)) ^ 2)⁻¹ - (u₀ ^ 2)⁻¹ - 2 * (u₀ ^ 3)⁻¹ * L h) =
      ((b (x_bar + h)) ^ 2)⁻¹ + ((b (x_bar - h)) ^ 2)⁻¹ - 2 * ((b x_bar) ^ 2)⁻¹ := by
    dsimp [u₀]; ring
  rw [hsum_eq] at htri
  linarith

/-- **Non-existence of `O(‖h‖^p)` smooth bumps on Orlicz sequence spaces**: if `M` satisfies
`M.Delta2AtZero`, `p ∈ (1, 2]`, and `limsup_{t → 0⁺} M(t)/t^p = +∞`, then on `OrliczSeqSpace M`
there is no nontrivial Fréchet differentiable bump `b` satisfying
`b (x + h) - b x - fderiv ℝ b x h = O(‖h‖ ^ p)` as `h → 0` for every `x : OrliczSeqSpace M`. -/
theorem not_exists_differentiable_isBigO_rpow_nontrivialBump
    {M : MusielakOrliczSeq.OrliczFun} (hM : M.Delta2AtZero)
    {p : ℝ} (hp : p ∈ Set.Ioc 1 2)
    (hlim : Filter.limsup (fun t : ℝ ↦ ((M t / t ^ p : ℝ) : EReal)) (𝓝[>] 0) = ⊤) :
    ¬ ∃ b : OrliczSeqSpace M → ℝ, IsNontrivialBump b ∧ Differentiable ℝ b ∧
      ∀ x : OrliczSeqSpace M,
        (fun h ↦ b (x + h) - b x - fderiv ℝ b x h) =O[𝓝 0] (fun h ↦ ‖h‖ ^ p) := by
  rintro ⟨b, hb, hdiff, hO_all⟩
  obtain ⟨a, x_bar, ha_mem, hbx_ne, -, hmin_real⟩ :=
    hb.exists_Icc_one_two_and_min_bumpPenalty hM
  let r : OrliczSeqSpace M → ℝ := fun y ↦ ((b y) ^ 2)⁻¹
  have hr_O : (fun h : OrliczSeqSpace M ↦ r (x_bar + h) + r (x_bar - h) - 2 * r x_bar) =O[𝓝 0]
      (fun h : OrliczSeqSpace M ↦ ‖h‖ ^ p) :=
    isBigO_symmSecondDiff_inv_sq hp hdiff.differentiableAt hbx_ne (hO_all x_bar)
  obtain ⟨B₀, hB₀_ev⟩ := hr_O.bound
  set B : ℝ := max B₀ 1
  have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_right B₀ 1)
  have hne_open : IsOpen {y : OrliczSeqSpace M | b y ≠ 0} :=
    isOpen_ne_fun hb.1 continuous_const
  obtain ⟨δ₁, hδ₁_pos, hball_ne⟩ := Metric.isOpen_iff.mp hne_open x_bar hbx_ne
  obtain ⟨δ₂, hδ₂_pos, hball_O⟩ := Metric.eventually_nhds_iff.mp hB₀_ev
  set κ : ℝ := (M.inv 1)⁻¹
  have hκ_pos : 0 < κ := inv_pos.mpr (M.inv_pos_of_pos zero_lt_one)
  have hκp_pos : 0 < κ ^ p := Real.rpow_pos_of_pos hκ_pos p
  -- Use `limsup_{t → 0⁺} M(t)/t^p = +∞` to pick `t > 0` with `t * κ < min δ₁ δ₂` and
  -- `M t / t ^ p > B * κ ^ p`.
  have hfreq := (limsup_ereal_div_rpow_eq_top_iff M p).mp hlim (B * κ ^ p)
  have hev_small_t : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < min δ₁ δ₂ / κ := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min hδ₁_pos hδ₂_pos) hκ_pos)] with t ht
    exact ht
  obtain ⟨t, ht_gt, ht_pos, ht_lt_div⟩ := (hfreq.and_eventually hev_small_t).exists
  have htκ_lt : t * κ < min δ₁ δ₂ := (lt_div_iff₀ hκ_pos).mp ht_lt_div
  have hMt_gt : B * (t * κ) ^ p < M t := by
    have hmul := (lt_div_iff₀ (Real.rpow_pos_of_pos ht_pos p)).mp ht_gt
    rwa [Real.mul_rpow ht_pos.le hκ_pos.le, mul_comm (t ^ p) (κ ^ p), ← mul_assoc]
  -- Pick `n` large enough so `|x_bar n| < t` and `2 * M |x_bar n| < M t`.
  have htend_Mxn : Tendsto (fun k : ℕ ↦ M |x_bar k|) atTop (𝓝 0) :=
    (summable_M_abs_of_delta2AtZero hM x_bar).tendsto_atTop_zero
  have htend_abs : Tendsto (fun k : ℕ ↦ |x_bar k|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs, norm_zero] using (tendsto_coord_zero x_bar).norm
  have hgap_pos : 0 < M t - B * (t * κ) ^ p := sub_pos.mpr hMt_gt
  have hMt_pos : 0 < M t := M.pos_of_pos ht_pos
  have hev_n : ∀ᶠ k : ℕ in atTop,
      |x_bar k| < t ∧ M |x_bar k| < (M t + (M t - B * (t * κ) ^ p)) / 2 :=
    (htend_abs.eventually (Iio_mem_nhds ht_pos)).and
      (htend_Mxn.eventually (Iio_mem_nhds (by positivity)))
  obtain ⟨n, hxn_lt, hMxn_lt⟩ := hev_n.exists
  set h : OrliczSeqSpace M := t • basisVec M n
  have hh_norm : ‖h‖ = t * κ := by
    rw [norm_smul, norm_basisVec, Real.norm_of_nonneg ht_pos.le]
  have hb_plus : b (x_bar + h) ≠ 0 := hball_ne <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hh_norm]
    exact htκ_lt.trans_le (min_le_left δ₁ δ₂)
  have hb_minus : b (x_bar - h) ≠ 0 := hball_ne <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hh_norm]
    exact htκ_lt.trans_le (min_le_left δ₁ δ₂)
  have hga_le_r :
      weightedSigma M a (x_bar + h) + weightedSigma M a (x_bar - h) -
        2 * weightedSigma M a x_bar ≤
      r (x_bar + h) + r (x_bar - h) - 2 * r x_bar := by
    dsimp [r]; linarith [hmin_real (x_bar + h) hb_plus, hmin_real (x_bar - h) hb_minus]
  have hga_eq := weightedSigma_symmSecondDiff_basisVec hM a x_bar t n
  have hmid : 2 * M t ≤ M |x_bar n + t| + M |x_bar n - t| :=
    two_mul_le_symm_of_abs_lt M hxn_lt
  have hlow_ga : B * (t * κ) ^ p <
      a n * (M |x_bar n + t| + M |x_bar n - t| - 2 * M |x_bar n|) := by
    have h1 : B * (t * κ) ^ p < M |x_bar n + t| + M |x_bar n - t| - 2 * M |x_bar n| := by linarith
    exact h1.trans_le (le_mul_of_one_le_left (by linarith [show 0 ≤ B * (t * κ) ^ p by positivity])
      (ha_mem n).1)
  have hup_r : r (x_bar + h) + r (x_bar - h) - 2 * r x_bar ≤ B * (t * κ) ^ p := by
    have h1 := hball_O (by
      rw [dist_zero_right, hh_norm]; exact htκ_lt.trans_le (min_le_right δ₁ δ₂))
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) p), hh_norm] at h1
    exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_left B₀ 1)
      (Real.rpow_nonneg (by positivity) p)))
  linarith [hga_eq ▸ hga_le_r]

/-- One-dimensional Schwarz symmetric second-difference affine rigidity lemma: if `g : ℝ → ℝ` is
continuous and `(g (t + s) + g (t - s) - 2 * g t) / s ^ 2 → 0` as `s → 0` (`s ≠ 0`) for every
`t : ℝ`, then `g t = g 0 + t * (g 1 - g 0)` for all `t : ℝ`. -/
private lemma eq_affine_of_tendsto_symmSecondDiff_zero {g : ℝ → ℝ} (hg : Continuous g)
    (hsec : ∀ t : ℝ,
      Tendsto (fun s : ℝ ↦ (g (t + s) + g (t - s) - 2 * g t) / s ^ 2) (𝓝[≠] 0) (𝓝 0)) :
    ∀ t : ℝ, g t = g 0 + t * (g 1 - g 0) := by
  -- Helper: on any compact interval `[a, b]` with `a < b`, if `h` is continuous and has vanishing
  -- symmetric second difference everywhere, then `h t ≤ h a + ((h b - h a) / (b - a)) * (t - a)`.
  have hsub_affine : ∀ {h : ℝ → ℝ}, Continuous h →
      (∀ t : ℝ,
        Tendsto (fun s : ℝ ↦ (h (t + s) + h (t - s) - 2 * h t) / s ^ 2) (𝓝[≠] 0) (𝓝 0)) →
      ∀ {a b t : ℝ}, a < b → t ∈ Set.Icc a b →
        h t ≤ h a + ((h b - h a) / (b - a)) * (t - a) := by
    intro h hcont hlim a b t hab ht
    have h_eps : ∀ ε > (0 : ℝ),
        h t - h a - ((h b - h a) / (b - a)) * (t - a) + ε * (t - a) * (t - b) ≤ 0 := by
      intro ε hε
      let ψ : ℝ → ℝ := fun u ↦
        h u - h a - ((h b - h a) / (b - a)) * (u - a) + ε * (u - a) * (u - b)
      have hψ_cont : ContinuousOn ψ (Set.Icc a b) := by
        refine (((hcont.continuousOn.sub continuousOn_const).sub
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).add
          ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul
            (continuousOn_id.sub continuousOn_const)))
      obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
        isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hψ_cont
      have hψa : ψ a = 0 := by simp [ψ]
      have hψb : ψ b = 0 := by
        dsimp [ψ]
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
        ring
      have hψt₀_le : ψ t₀ ≤ 0 := by
        rcases eq_or_lt_of_le ht₀_mem.1 with rfl | hgt_a
        · exact hψa.le
        · rcases eq_or_lt_of_le ht₀_mem.2 with rfl | hlt_b
          · exact hψb.le
          · -- Interior maximum `t₀ ∈ (a, b)` contradicts positive second difference `2 * ε > 0`.
            exfalso
            have hψ_sec : ∀ s : ℝ, s ≠ 0 →
                (ψ (t₀ + s) + ψ (t₀ - s) - 2 * ψ t₀) / s ^ 2 =
                  (h (t₀ + s) + h (t₀ - s) - 2 * h t₀) / s ^ 2 + 2 * ε := by
              intro s hs
              have hquad : (ε * (t₀ + s - a) * (t₀ + s - b) +
                  ε * (t₀ - s - a) * (t₀ - s - b) -
                  2 * (ε * (t₀ - a) * (t₀ - b))) = 2 * ε * s ^ 2 := by ring
              have hlin : (((h b - h a) / (b - a)) * (t₀ + s - a) +
                  ((h b - h a) / (b - a)) * (t₀ - s - a) -
                  2 * (((h b - h a) / (b - a)) * (t₀ - a))) = 0 := by ring
              have hnum : ψ (t₀ + s) + ψ (t₀ - s) - 2 * ψ t₀ =
                  (h (t₀ + s) + h (t₀ - s) - 2 * h t₀) + 2 * ε * s ^ 2 := by
                dsimp [ψ]; linarith
              rw [hnum, add_div, mul_div_cancel_right₀ (2 * ε) (pow_ne_zero 2 hs)]
            have htend_ψ : Tendsto (fun s : ℝ ↦ (ψ (t₀ + s) + ψ (t₀ - s) - 2 * ψ t₀) / s ^ 2)
                (𝓝[≠] 0) (𝓝 (2 * ε)) := by
              have hadd := (hlim t₀).add (tendsto_const_nhds (x := 2 * ε))
              rw [zero_add] at hadd
              exact hadd.congr' <| by
                filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
                exact (hψ_sec s hs).symm
            set r₀ : ℝ := min (t₀ - a) (b - t₀)
            have hr₀_pos : 0 < r₀ := lt_min (sub_pos.mpr hgt_a) (sub_pos.mpr hlt_b)
            have hev_gt : ∀ᶠ s : ℝ in 𝓝[≠] 0,
                0 < (ψ (t₀ + s) + ψ (t₀ - s) - 2 * ψ t₀) / s ^ 2 :=
              htend_ψ.eventually (Ioi_mem_nhds (by positivity))
            have hev_in : ∀ᶠ s : ℝ in 𝓝[≠] 0, |s| < r₀ := by
              filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hr₀_pos)]
                with s hs
              simpa [Metric.mem_ball, Real.dist_eq] using hs
            obtain ⟨s, ⟨hs_pos_sec, hs_lt_r₀⟩, hs_ne⟩ :=
              ((hev_gt.and hev_in).and self_mem_nhdsWithin).exists
            obtain ⟨hs_neg, hs_pos⟩ := abs_lt.mp hs_lt_r₀
            have hplus_mem : t₀ + s ∈ Set.Icc a b :=
              ⟨by linarith [min_le_left (t₀ - a) (b - t₀)],
               by linarith [min_le_right (t₀ - a) (b - t₀)]⟩
            have hminus_mem : t₀ - s ∈ Set.Icc a b :=
              ⟨by linarith [min_le_left (t₀ - a) (b - t₀)],
               by linarith [min_le_right (t₀ - a) (b - t₀)]⟩
            have hle1 : ψ (t₀ + s) ≤ ψ t₀ := ht₀_max hplus_mem
            have hle2 : ψ (t₀ - s) ≤ ψ t₀ := ht₀_max hminus_mem
            have hnonpos : (ψ (t₀ + s) + ψ (t₀ - s) - 2 * ψ t₀) / s ^ 2 ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg s)
            linarith
      exact (ht₀_max ht).trans hψt₀_le
    -- Let `ε → 0⁺`.
    by_contra hgt
    push Not at hgt
    set gap : ℝ := h t - (h a + ((h b - h a) / (b - a)) * (t - a))
    have hgap_pos : 0 < gap := sub_pos.mpr hgt
    set M_ab : ℝ := (b - a) ^ 2 + 1
    have hM_pos : 0 < M_ab := by positivity
    set ε : ℝ := gap / (2 * M_ab)
    have hε_pos : 0 < ε := div_pos hgap_pos (by positivity)
    have hprod_le : |(t - a) * (t - b)| ≤ (b - a) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.1),
        ← abs_neg (t - b), neg_sub, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      nlinarith [ht.1, ht.2]
    have hε_term : -gap / 2 < ε * (t - a) * (t - b) := by
      have habs : |ε * (t - a) * (t - b)| ≤ ε * (b - a) ^ 2 := by
        rw [mul_assoc, abs_mul, abs_of_pos hε_pos]
        exact mul_le_mul_of_nonneg_left hprod_le hε_pos.le
      have hlt_half : ε * (b - a) ^ 2 < gap / 2 := by
        dsimp [ε]
        have hlt_M : (b - a) ^ 2 < M_ab := by dsimp [M_ab]; linarith
        calc gap / (2 * M_ab) * (b - a) ^ 2
            < gap / (2 * M_ab) * M_ab := mul_lt_mul_of_pos_left hlt_M hε_pos
          _ = gap / 2 := by field_simp [hM_pos.ne']
      linarith [(neg_le_abs _).trans habs]
    have hle0 := h_eps ε hε_pos
    dsimp [gap] at hε_term
    linarith
  have hneg_sec : ∀ t : ℝ,
      Tendsto (fun s : ℝ ↦ ((-g) (t + s) + (-g) (t - s) - 2 * (-g) t) / s ^ 2)
        (𝓝[≠] 0) (𝓝 0) := fun t ↦ by
    have h := (hsec t).neg
    rw [neg_zero] at h
    exact h.congr fun s ↦ by dsimp; ring
  have hchord : ∀ {a b t : ℝ}, a < b → t ∈ Set.Icc a b →
      g t = g a + ((g b - g a) / (b - a)) * (t - a) := by
    intro a b t hab ht
    have h1 := hsub_affine hg hsec hab ht
    have h2 := hsub_affine hg.neg hneg_sec hab ht
    have h2' : -g t ≤ -g a + ((-g b - -g a) / (b - a)) * (t - a) := h2
    have h2'' : g a + ((g b - g a) / (b - a)) * (t - a) ≤ g t := by
      have heq : -g a + ((-g b - -g a) / (b - a)) * (t - a) =
          -(g a + ((g b - g a) / (b - a)) * (t - a)) := by ring
      linarith
    exact le_antisymm h1 h2''
  intro t
  set a : ℝ := min 0 t - 1
  set b : ℝ := max 1 t + 1
  have ha_lt_0 : a < 0 := by dsimp [a]; linarith [min_le_left 0 t]
  have h1_lt_b : 1 < b := by dsimp [b]; linarith [le_max_left 1 t]
  have hab : a < b := ha_lt_0.trans (zero_lt_one.trans h1_lt_b)
  have h0_mem : (0 : ℝ) ∈ Set.Icc a b := ⟨ha_lt_0.le, zero_le_one.trans h1_lt_b.le⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc a b := ⟨(ha_lt_0.trans zero_lt_one).le, h1_lt_b.le⟩
  have ht_mem : t ∈ Set.Icc a b :=
    ⟨by dsimp [a]; linarith [min_le_right 0 t], by dsimp [b]; linarith [le_max_right 1 t]⟩
  have hg0 := hchord hab h0_mem
  have hg1 := hchord hab h1_mem
  have hgt := hchord hab ht_mem
  rw [hg0, hg1, hgt]
  ring

/-- **Non-existence of `O(‖h‖^q)` (`q > p`) smooth bumps on `ℓ_p` (`p ∈ (1, 2]`)**: for every
`p ∈ (1, 2]` and `q > p`, on `lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)` there is no nontrivial
Fréchet differentiable bump `b` satisfying
`b (x + h) - b x - fderiv ℝ b x h = O(‖h‖ ^ q)` as `h → 0` for all `x`. -/
theorem not_exists_differentiable_isBigO_rpow_nontrivialBump_lp
    {p q : ℝ} (hp : p ∈ Set.Ioc 1 2) (hpq : p < q) [Fact (1 ≤ ENNReal.ofReal p)] :
    ¬ ∃ b : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) → ℝ,
      IsNontrivialBump b ∧ Differentiable ℝ b ∧
      ∀ x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p),
        (fun h ↦ b (x + h) - b x - fderiv ℝ b x h) =O[𝓝 0] (fun h ↦ ‖h‖ ^ q) := by
  rintro ⟨b, hb, hdiff, hO⟩
  rcases lt_or_eq_of_le hp.2 with hp_lt2 | rfl
  · -- Case `p ∈ (1, 2)`: set `r = min q 2 ∈ (1, 2]` (`p < r ≤ 2` and `r ≤ q`) and apply Prop 5.2!
    set r : ℝ := min q 2
    have hpr : p < r := lt_min hpq hp_lt2
    have hr_mem : r ∈ Set.Ioc 1 2 := ⟨hp.1.trans hpr, min_le_right q 2⟩
    have hr_le_q : r ≤ q := min_le_left q 2
    let M := MusielakOrliczSeq.OrliczFun.power p hp.1.le
    have hM_delta2 : M.Delta2AtZero :=
      (MusielakOrliczSeq.OrliczFun.globalDelta2_power hp.1.le).delta2AtZero
    have hlim : Filter.limsup (fun t : ℝ ↦ ((M t / t ^ r : ℝ) : EReal)) (𝓝[>] 0) = ⊤ := by
      rw [limsup_ereal_div_rpow_eq_top_iff]
      intro K
      have htend : Tendsto (fun t : ℝ ↦ t ^ (p - r)) (𝓝[>] 0) atTop :=
        tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hpr)
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, K < M t / t ^ r := by
        filter_upwards [self_mem_nhdsWithin, htend.eventually (Ioi_mem_atTop K)]
          with t (ht : 0 < t) htK
        have heq : M t / t ^ r = t ^ (p - r) := by
          simp [M, MusielakOrliczSeq.OrliczFun.power_apply, Real.rpow_sub ht]
        rwa [heq]
      have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
      exact hev.frequently
    let e := lpLinearIsometryEquiv p hp.1.le
    let b' : OrliczSeqSpace M → ℝ := b ∘ e.symm
    have hb' : IsNontrivialBump b' := hb.comp_linearIsometryEquiv e.symm
    have hdiff' : Differentiable ℝ b' := hdiff.comp e.symm.differentiable
    have hO' : ∀ y : OrliczSeqSpace M,
        (fun h ↦ b' (y + h) - b' y - fderiv ℝ b' y h) =O[𝓝 0] (fun h ↦ ‖h‖ ^ r) := by
      intro y
      have hfderiv : ∀ h : OrliczSeqSpace M,
          fderiv ℝ b' y h = fderiv ℝ b (e.symm y) (e.symm h) := fun h ↦ by
        have hcomp : HasFDerivAt b'
            ((fderiv ℝ b (e.symm y)).comp (e.symm : OrliczSeqSpace M →L[ℝ] _)) y :=
          (hdiff (e.symm y)).hasFDerivAt.comp y e.symm.toContinuousLinearEquiv.hasFDerivAt
        rw [hcomp.fderiv]
        rfl
      have hq_to_r : (fun h : OrliczSeqSpace M ↦ ‖e.symm h‖ ^ q) =O[𝓝 0]
          (fun h : OrliczSeqSpace M ↦ ‖h‖ ^ r) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨1, ?_⟩
        filter_upwards [Metric.ball_mem_nhds (0 : OrliczSeqSpace M) zero_lt_one] with h hh
        rw [Metric.mem_ball, dist_zero_right] at hh
        rw [e.symm.norm_map, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) q),
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) r), one_mul]
        rcases eq_or_lt_of_le (norm_nonneg h) with hh0 | hh_pos
        · rw [← hh0, Real.zero_rpow (zero_lt_one.trans (hp.1.trans hpq)).ne',
            Real.zero_rpow (zero_lt_one.trans hr_mem.1).ne']
        · exact Real.rpow_le_rpow_of_exponent_ge hh_pos hh.le hr_le_q
      have hpull : (fun h : OrliczSeqSpace M ↦
          b (e.symm y + e.symm h) - b (e.symm y) - fderiv ℝ b (e.symm y) (e.symm h)) =O[𝓝 0]
          (fun h : OrliczSeqSpace M ↦ ‖e.symm h‖ ^ q) :=
        (hO (e.symm y)).comp_tendsto (by
          simpa using e.symm.continuous.continuousAt (x := (0 : OrliczSeqSpace M)) |>.tendsto)
      refine (hpull.trans hq_to_r).congr'
        (Eventually.of_forall fun h ↦ by
          dsimp [b']
          rw [map_add, hfderiv h])
        (Eventually.of_forall fun _ ↦ rfl)
    exact not_exists_differentiable_isBigO_rpow_nontrivialBump hM_delta2 hr_mem hlim
      ⟨b', hb', hdiff', hO'⟩
  · -- Case `p = 2` (`q > 2`): every directional slice has `O(|s|^q) = o(s^2)` second difference,
    -- hence is affine by `eq_affine_of_tendsto_symmSecondDiff_zero`, and vanishes by bounded
    -- support!
    obtain ⟨hcont_b, ⟨x₀, hx₀⟩, hbdd_supp⟩ := hb
    obtain ⟨R, hR_sub⟩ := hbdd_supp.subset_closedBall (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 2))
    let v : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 2) := lp.single (ENNReal.ofReal 2) 0 (1 : ℝ)
    have hv_norm : ‖v‖ = 1 := by
      have hp0 : (0 : ℝ≥0∞) < ENNReal.ofReal 2 := by positivity
      simp [v, lp.norm_single hp0]
    let g : ℝ → ℝ := fun t ↦ b (x₀ + t • v)
    have hg_cont : Continuous g :=
      hcont_b.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hg_sec : ∀ t : ℝ,
        Tendsto (fun s : ℝ ↦ (g (t + s) + g (t - s) - 2 * g t) / s ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      intro t
      set y := x₀ + t • v
      obtain ⟨C, hC_ev⟩ := (hO y).bound
      have hline_tend : Tendsto (fun s : ℝ ↦ s • v) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ ↦ s • v) := continuous_id.smul continuous_const
        simpa only [zero_smul] using (hc.continuousAt (x := (0 : ℝ))).tendsto
      have hev_plus := hline_tend.eventually hC_ev
      have hneg_line : Tendsto (fun s : ℝ ↦ (-s) • v) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ ↦ (-s) • v) := continuous_neg.smul continuous_const
        simpa only [neg_zero, zero_smul] using (hc.continuousAt (x := (0 : ℝ))).tendsto
      have hev_minus := hneg_line.eventually hC_ev
      have hpow_tend : Tendsto (fun s : ℝ ↦ 2 * max C 0 * |s| ^ (q - 2)) (𝓝[≠] 0) (𝓝 0) := by
        have hrpow0 : Tendsto (fun u : ℝ ↦ u ^ (q - 2)) (𝓝 0) (𝓝 0) := by
          simpa [Real.zero_rpow (sub_pos.mpr hpq).ne'] using
            (Real.continuous_rpow_const (sub_pos.mpr hpq).le).continuousAt (x := 0) |>.tendsto
        have habs0 : Tendsto (fun s : ℝ ↦ |s|) (𝓝[≠] 0) (𝓝 0) := by
          simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
        simpa using (hrpow0.comp habs0).const_mul (2 * max C 0)
      have hev_abs_sec : ∀ᶠ s : ℝ in 𝓝[≠] 0,
          |(g (t + s) + g (t - s) - 2 * g t) / s ^ 2| ≤ 2 * max C 0 * |s| ^ (q - 2) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds hev_plus,
          mem_nhdsWithin_of_mem_nhds hev_minus, self_mem_nhdsWithin] with s hs1 hs2 (hs_ne : s ≠ 0)
        have h1 : |b (y + s • v) - b y - fderiv ℝ b y (s • v)| ≤ max C 0 * |s| ^ q := by
          have hs1' : ‖b (y + s • v) - b y - fderiv ℝ b y (s • v)‖ ≤ C * ‖‖s • v‖ ^ q‖ := hs1
          rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs s, Real.norm_eq_abs,
            Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg s) q)] at hs1'
          exact hs1'.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
            (Real.rpow_nonneg (abs_nonneg s) q))
        have h2 : |b (y + (-s) • v) - b y - fderiv ℝ b y ((-s) • v)| ≤ max C 0 * |s| ^ q := by
          have hs2' : ‖b (y + (-s) • v) - b y - fderiv ℝ b y ((-s) • v)‖ ≤
              C * ‖‖(-s) • v‖ ^ q‖ := hs2
          rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs (-s), abs_neg, Real.norm_eq_abs,
            Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg s) q)] at hs2'
          exact hs2'.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
            (Real.rpow_nonneg (abs_nonneg s) q))
        have hsum_num : g (t + s) + g (t - s) - 2 * g t =
            (b (y + s • v) - b y - fderiv ℝ b y (s • v)) +
              (b (y + (-s) • v) - b y - fderiv ℝ b y ((-s) • v)) := by
          have hp1 : x₀ + (t + s) • v = y + s • v := by simp [y, add_smul, add_assoc]
          have hp2 : x₀ + (t - s) • v = y + (-s) • v := by
            simp [y, sub_eq_add_neg, add_smul, add_assoc]
          dsimp [g]
          rw [hp1, hp2, neg_smul, map_neg]
          ring
        have habs_num : |g (t + s) + g (t - s) - 2 * g t| ≤ 2 * max C 0 * |s| ^ q := by
          rw [hsum_num]
          linarith [abs_add_le (b (y + s • v) - b y - fderiv ℝ b y (s • v))
            (b (y + (-s) • v) - b y - fderiv ℝ b y ((-s) • v))]
        have hs_pos : 0 < |s| := abs_pos.mpr hs_ne
        have hsq : s ^ 2 = |s| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]
        rw [abs_div, abs_of_pos (sq_pos_of_ne_zero hs_ne)]
        calc |g (t + s) + g (t - s) - 2 * g t| / s ^ 2
            ≤ (2 * max C 0 * |s| ^ q) / s ^ 2 :=
              div_le_div_of_nonneg_right habs_num (sq_nonneg s)
          _ = 2 * max C 0 * (|s| ^ q / |s| ^ (2 : ℝ)) := by rw [hsq, mul_div_assoc]
          _ = 2 * max C 0 * |s| ^ (q - 2) := by rw [← Real.rpow_sub hs_pos]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using hpow_tend.neg) hpow_tend
        (hev_abs_sec.mono fun s hs ↦ (abs_le.mp hs).1)
        (hev_abs_sec.mono fun s hs ↦ (abs_le.mp hs).2)
    have hg_aff := eq_affine_of_tendsto_symmSecondDiff_zero hg_cont hg_sec
    -- Evaluate `g` at `T = max R 0 + ‖x₀‖ + 1` and `2 * T`, both outside `closedBall 0 R`.
    set T : ℝ := max R 0 + ‖x₀‖ + 1
    have hT_pos : 0 < T := by positivity
    have hg_zero_outside : ∀ t : ℝ, T ≤ t → g t = 0 := by
      intro t ht
      by_contra hne
      have hmem := mem_closedBall_zero_iff.mp (hR_sub (Function.mem_support.mpr hne))
      have htri : t * ‖v‖ ≤ ‖x₀ + t • v‖ + ‖x₀‖ := by
        have := norm_sub_le (x₀ + t • v) x₀
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hT_pos.le.trans ht)] at this
        linarith
      rw [hv_norm, mul_one] at htri
      have hR_le : R ≤ max R 0 := le_max_left R 0
      dsimp [T] at ht
      linarith
    have hgT : g T = 0 := hg_zero_outside T le_rfl
    have hg2T : g (2 * T) = 0 := hg_zero_outside (2 * T) (by linarith)
    have haff1 := hg_aff T
    have haff2 := hg_aff (2 * T)
    rw [hgT] at haff1
    rw [hg2T] at haff2
    have hg0 : g 0 = 0 := by linarith
    exact hx₀ (by simpa [g] using hg0)

end PowerRemainderAndLp

end Papers.arxiv_2304_11647
