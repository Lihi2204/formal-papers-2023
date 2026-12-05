/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On Orlicz classes defined
   in terms of associated weight functions", arXiv:2301.11594, https://arxiv.org/abs/2301.11594,
   DOI: https://doi.org/10.1007/s00605-024-01991-x. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.NFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.OrliczSobolev.Duality
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# N-Function Theory and Orlicz Growth Relations

Formalization of Section 3.1 together with the Orlicz class and space
definitions from Section 1 of Gerhard Schindl, *On Orlicz classes defined in terms of
associated weight functions* (`arXiv:2301.11594`, `Orlicz.tex`,
lines 124–128 and 259–439).

## Main declarations

* **Right-continuous N-function densities and calculus** (`Section 3.1`):
  `IsNFunctionRightDensity`, `nFunctionOfRightDensity`,
  `nRightDeriv`, `IsNFunctionRightDensity.hasDerivWithinAt`,
  `IsNFunctionRightDensity.nRightDeriv_eq`,
  `IsNFunctionRightDensity.isNFunction`,
  `IsNFunctionRightDensity.isYoungFunction`,
  `IsNFunction.isNFunctionRightDensity_nRightDeriv`,
  `IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv`,
  `isNFunction_iff_exists_rightDensity`, `convexOn_mul_le_of_le_one`,
  `IsNFunction.mul_le_of_le_one`, `IsNFunction.tendsto_div_nhds_zero`,
  `isNFunctionRightDensity_id`, `not_isNFunctionRightDensity_zero`.
* **Orlicz growth relations and Orlicz class/space bridge** (`Section 1` & `Section 3.1`):
  `OrliczPreceqC`, `OrliczEquivC`, `OrliczPreceq`,
  `OrliczEquiv`, `OrliczLittleO`, `OrliczEssStronger`,
  `OrliczCompStronger`, `OrliczRapidlyInc`,
  `orliczClass`, `orliczSpace`,
  `orliczPreceq_imp_orliczClass_subset`,
  `IsNFunction.orliczClass_subset_orliczSpace`, `OrliczPreceqC.comp_mul`,
  `relation_tfae`, `orliczEssStronger_tfae`,
  `orliczEquivC_of_tendsto_div`, `tendsto_div_one_of_abs_diff_le`,
  `orliczPreceqC_of_rightDensity`,
  `orliczEquivC_of_tendsto_rightDensity_div`,
  `orliczPreceqC_iff_rightDeriv`,
  `counterexample_rightderrelationstrong`,
  `orliczEssStronger_iff_rightDeriv`,
  `orliczPreceq_imp_orliczPreceqC`, `orliczEquiv_imp_orliczEquivC`,
  `orliczEssStronger_imp_orliczPreceqC`,
  `orliczEssStronger_imp_orliczPreceq`,
  `orliczCompStronger_imp_orliczPreceq`,
  `orliczLittleO_imp_orliczRapidlyInc`.

## Source correspondence

`Orlicz.tex` (`arXiv:2301.11594`):
* Lines 124–128 (Orlicz class and Orlicz space): `orliczClass`, `orliczSpace`,
  `IsNFunction.orliczClass_subset_orliczSpace`, `IsNFunction.orliczClass_nComplement_nComplement`.
* `\label{Nfctdefsect}`, `\eqref{Ndef}`: `IsNFunctionRightDensity`,
  `nFunctionOfRightDensity`, `nRightDeriv`, `IsNFunctionRightDensity.hasDerivWithinAt`,
  `IsNFunctionRightDensity.isNFunction`, `IsNFunction.isNFunctionRightDensity_nRightDeriv`,
  `IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv`, `isNFunction_iff_exists_rightDensity`.
* `\eqref{equ114}`, `\eqref{equ115116}`: `convexOn_mul_le_of_le_one`,
  `IsNFunction.mul_le_of_le_one`, `IsNFunction.tendsto_div_nhds_zero`
  (together with `MeasureTheory.IsNFunction.tendsto_div_atTop`).
* `\eqref{N-functionrelation}`,
  and lines 421–438: `OrliczPreceqC`, `OrliczEquivC`, `OrliczPreceq`, `OrliczEquiv`,
  `OrliczLittleO`, `OrliczEssStronger`, `OrliczCompStronger`, `OrliczRapidlyInc`,
  `orliczPreceq_imp_orliczClass_subset`, `relation_tfae`, `orliczEssStronger_tfae`,
  `orliczEquivC_of_tendsto_div`, `tendsto_div_one_of_abs_diff_le`,
  `orliczPreceqC_of_rightDensity`, `orliczEquivC_of_tendsto_rightDensity_div`,
  `orliczPreceqC_iff_rightDeriv`, `orliczEssStronger_iff_rightDeriv`,
  `orliczPreceq_imp_orliczPreceqC`, `orliczEquiv_imp_orliczEquivC`,
  `orliczEssStronger_imp_orliczPreceqC`, `orliczEssStronger_imp_orliczPreceq`,
  `orliczCompStronger_imp_orliczPreceq`, `orliczLittleO_imp_orliczRapidlyInc`.

## Formalization Notes

* `\eqref{rightderrelationstrong}` (lines 427–429 of `Orlicz.tex`, `arXiv:2301.11594`):
  The equivalence `F₁ ≼≼_c F₂ ↔ ∀ k > 1, ∃ t₁ > 0, ∀ t ≥ t₁, f₁ t ≤ k * f₂ (k * t)` has a
  quantifier-range discrepancy (`k > 1` instead of `k > 0`): for `F x = |x| ^ 2 / 2`, the
  right-hand side holds for all `k > 1`, whereas `OrliczEssStronger F F` fails at `K = 1 / 2`
  (`counterexample_rightderrelationstrong`). The repaired characterization
  `orliczEssStronger_iff_rightDeriv` uses `∀ k > 0`, and
  `OrliczEssStronger.imp_forall_gt_one_rightDeriv` records the valid forward implication for
  `k > 1`.
-/

@[expose] public noncomputable section

open Filter Set Topology Asymptotics MeasureTheory intervalIntegral

namespace Papers.arxiv_2301_11594

section RightDensityAndNFunctions

/-- A function `f : ℝ → ℝ` is a *right-continuous N-function density* on `[0, ∞)` if it is
right-continuous at every `t ≥ 0`, nondecreasing on `[0, ∞)`, satisfies `f 0 = 0` and `0 < f t` for
all `t > 0`, and tends to `+∞` at `+∞`. -/
def IsNFunctionRightDensity (f : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, ContinuousWithinAt f (Set.Ici t) t) ∧ MonotoneOn f (Set.Ici 0) ∧
    f 0 = 0 ∧ (∀ t > 0, 0 < f t) ∧ Tendsto f atTop atTop
theorem isNFunctionRightDensity_def (f : ℝ → ℝ) :
    IsNFunctionRightDensity f =
      ((∀ t ≥ 0, ContinuousWithinAt f (Set.Ici t) t) ∧ MonotoneOn f (Set.Ici 0) ∧
        f 0 = 0 ∧ (∀ t > 0, 0 < f t) ∧ Tendsto f atTop atTop) := rfl
@[simp, grind =] theorem isNFunctionRightDensity_iff {f : ℝ → ℝ} :
    IsNFunctionRightDensity f ↔
      (∀ t ≥ 0, ContinuousWithinAt f (Set.Ici t) t) ∧ MonotoneOn f (Set.Ici 0) ∧
        f 0 = 0 ∧ (∀ t > 0, 0 < f t) ∧ Tendsto f atTop atTop := Iff.rfl
theorem IsNFunctionRightDensity.continuousWithinAt {f : ℝ → ℝ}
    (hf : IsNFunctionRightDensity f) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt f (Set.Ici t) t := hf.1 t ht
theorem IsNFunctionRightDensity.monotoneOn {f : ℝ → ℝ} (hf : IsNFunctionRightDensity f) :
    MonotoneOn f (Set.Ici 0) := hf.2.1
theorem IsNFunctionRightDensity.map_zero {f : ℝ → ℝ} (hf : IsNFunctionRightDensity f) :
    f 0 = 0 := hf.2.2.1
theorem IsNFunctionRightDensity.pos {f : ℝ → ℝ} (hf : IsNFunctionRightDensity f) {t : ℝ}
    (ht : 0 < t) : 0 < f t := hf.2.2.2.1 t ht
theorem IsNFunctionRightDensity.nonneg {f : ℝ → ℝ} (hf : IsNFunctionRightDensity f) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ f t := hf.map_zero ▸ hf.monotoneOn self_mem_Ici ht ht
theorem IsNFunctionRightDensity.tendsto_atTop {f : ℝ → ℝ} (hf : IsNFunctionRightDensity f) :
    Tendsto f atTop atTop := hf.2.2.2.2
theorem IsNFunctionRightDensity.intervalIntegrable {f : ℝ → ℝ} (hf : IsNFunctionRightDensity f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable f volume a b :=
  (hf.monotoneOn.mono fun x hx ↦ show 0 ≤ x from
    (mem_uIcc.1 hx).elim (fun h ↦ ha.trans h.1) (fun h ↦ hb.trans h.1)).intervalIntegrable

/-- The N-function generated by integrating a right-continuous density `f` from `0` to `|x|`. -/
def nFunctionOfRightDensity (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..|x|, f t
theorem nFunctionOfRightDensity_def (f : ℝ → ℝ) :
    nFunctionOfRightDensity f = fun x ↦ ∫ t in (0 : ℝ)..|x|, f t := rfl
theorem nFunctionOfRightDensity_apply (f : ℝ → ℝ) (x : ℝ) :
    nFunctionOfRightDensity f x = ∫ t in (0 : ℝ)..|x|, f t := rfl
@[simp, grind =] theorem nFunctionOfRightDensity_zero (f : ℝ → ℝ) :
    nFunctionOfRightDensity f 0 = 0 := by simp [nFunctionOfRightDensity_apply]
@[simp, grind =] theorem nFunctionOfRightDensity_neg (f : ℝ → ℝ) (x : ℝ) :
    nFunctionOfRightDensity f (-x) = nFunctionOfRightDensity f x := by
  simp [nFunctionOfRightDensity_apply]
@[simp, grind =] theorem nFunctionOfRightDensity_abs (f : ℝ → ℝ) (x : ℝ) :
    nFunctionOfRightDensity f |x| = nFunctionOfRightDensity f x := by
  simp [nFunctionOfRightDensity_apply]
/-- Evaluation of `nFunctionOfRightDensity` at a nonnegative point `x ≥ 0`. -/
theorem nFunctionOfRightDensity_of_nonneg (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    nFunctionOfRightDensity f x = ∫ t in (0 : ℝ)..x, f t := by
  rw [nFunctionOfRightDensity_apply, abs_of_nonneg hx]

/-- The right-hand derivative `derivWithin F (Set.Ioi t) t` of `F : ℝ → ℝ` at `t`. -/
def nRightDeriv (F : ℝ → ℝ) (t : ℝ) : ℝ := derivWithin F (Set.Ioi t) t
theorem nRightDeriv_def (F : ℝ → ℝ) :
    nRightDeriv F = fun t ↦ derivWithin F (Set.Ioi t) t := rfl
theorem nRightDeriv_apply (F : ℝ → ℝ) (t : ℝ) :
    nRightDeriv F t = derivWithin F (Set.Ioi t) t := rfl

private lemma stronglyMeasurableAtFilter_of_monotoneOn {f : ℝ → ℝ} {t : ℝ}
    (hf : MonotoneOn f (Set.Ici t)) : StronglyMeasurableAtFilter f (𝓝[>] t) := by
  have hint : IntervalIntegrable f volume t (t + 1) :=
    (hf.mono fun x hx ↦ by
      rw [uIcc_of_le (by linarith : t ≤ t + 1)] at hx; exact hx.1).intervalIntegrable
  exact AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hint.1.aestronglyMeasurable
    (Ioc_mem_nhdsGT (by linarith : t < t + 1))

/-- For a right-continuous density `f` satisfying `IsNFunctionRightDensity f`,
`nFunctionOfRightDensity f` is right-differentiable at every `t ≥ 0` with right derivative `f t`. -/
theorem IsNFunctionRightDensity.hasDerivWithinAt {f : ℝ → ℝ}
    (hf : IsNFunctionRightDensity f) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (nFunctionOfRightDensity f) (f t) (Set.Ioi t) t := by
  have h1 : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (f t) (Set.Ici t) t :=
    integral_hasDerivWithinAt_right (hf.intervalIntegrable le_rfl ht)
      (stronglyMeasurableAtFilter_of_monotoneOn (hf.monotoneOn.mono (Ici_subset_Ici.2 ht)))
      ((hf.continuousWithinAt ht).mono Ioi_subset_Ici_self)
  refine (h1.congr_of_eventuallyEq ?_ (nFunctionOfRightDensity_of_nonneg f ht)).mono
    Ioi_subset_Ici_self
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact nFunctionOfRightDensity_of_nonneg f (ht.trans hx)

/-- The right derivative of `nFunctionOfRightDensity f` recovers `f t` for every `t ≥ 0`. -/
theorem IsNFunctionRightDensity.nRightDeriv_eq {f : ℝ → ℝ}
    (hf : IsNFunctionRightDensity f) {t : ℝ} (ht : 0 ≤ t) :
    nRightDeriv (nFunctionOfRightDensity f) t = f t :=
  (hf.hasDerivWithinAt ht).derivWithin (uniqueDiffWithinAt_Ioi t)

private lemma IsNFunctionRightDensity.sub_bounds {f : ℝ → ℝ} (hf : IsNFunctionRightDensity f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    f a * (b - a) ≤ nFunctionOfRightDensity f b - nFunctionOfRightDensity f a ∧
      nFunctionOfRightDensity f b - nFunctionOfRightDensity f a ≤ f b * (b - a) := by
  have hb := ha.trans hab
  rw [nFunctionOfRightDensity_of_nonneg f ha, nFunctionOfRightDensity_of_nonneg f hb,
    integral_interval_sub_left (hf.intervalIntegrable le_rfl hb) (hf.intervalIntegrable le_rfl ha)]
  exact ⟨(by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] :
      f a * (b - a) = ∫ _ in a..b, f a).trans_le
      (integral_mono_on hab intervalIntegrable_const (hf.intervalIntegrable ha hb)
        fun _ hs ↦ hf.monotoneOn ha (ha.trans hs.1) hs.1),
    (integral_mono_on hab (hf.intervalIntegrable ha hb) intervalIntegrable_const
      fun _ hs ↦ hf.monotoneOn (ha.trans hs.1) hb hs.2).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])⟩

/-- For a right-continuous density `f`, `(nFunctionOfRightDensity f t) / t → 0` as `t → 0⁺`. -/
theorem IsNFunctionRightDensity.tendsto_div_nhdsWithin_zero {f : ℝ → ℝ}
    (hf : IsNFunctionRightDensity f) :
    Tendsto (fun t ↦ nFunctionOfRightDensity f t / t) (𝓝[>] 0) (𝓝 0) := by
  have hf0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have h := (hf.continuousWithinAt le_rfl).mono Ioi_subset_Ici_self
    rwa [ContinuousWithinAt, hf.map_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf0 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have h1 := (hf.sub_bounds le_rfl ht.le).1
    simp only [nFunctionOfRightDensity_zero, sub_zero, hf.map_zero, zero_mul] at h1
    exact div_nonneg h1 ht.le
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have h2 := (hf.sub_bounds le_rfl ht.le).2
    simp only [nFunctionOfRightDensity_zero, sub_zero] at h2
    exact (div_le_iff₀ ht).2 h2

/-- For a right-continuous density `f`, `(nFunctionOfRightDensity f t) / t → +∞` as `t → +∞`. -/
theorem IsNFunctionRightDensity.tendsto_div_atTop {f : ℝ → ℝ}
    (hf : IsNFunctionRightDensity f) :
    Tendsto (fun t ↦ nFunctionOfRightDensity f t / t) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    ((hf.tendsto_atTop.comp (tendsto_id.atTop_div_const zero_lt_two)).atTop_div_const zero_lt_two)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have h1 := (hf.sub_bounds le_rfl (half_pos ht).le).1
  have h2 := (hf.sub_bounds (half_pos ht).le (half_le_self ht.le)).1
  simp only [nFunctionOfRightDensity_zero, sub_zero, hf.map_zero, zero_mul] at h1
  dsimp only [Function.comp_def, id_eq]
  rw [le_div_iff₀ ht]; nlinarith

/-- **Every right-continuous N-function density generates an N-function.** -/
theorem IsNFunctionRightDensity.isNFunction {f : ℝ → ℝ} (hf : IsNFunctionRightDensity f) :
    MeasureTheory.IsNFunction (nFunctionOfRightDensity f) := by
  let g : ℝ → ℝ := fun t ↦ if 0 ≤ t then f t else -f (-t)
  have hg_mono : Monotone g := fun a b hab ↦ by
    simp only [g]; split_ifs with ha hb hb
    · exact hf.monotoneOn ha hb hab
    · exact absurd (ha.trans hab) hb
    · linarith [hf.nonneg (neg_nonneg.2 (le_of_not_ge ha)), hf.nonneg hb]
    · rw [neg_le_neg_iff]
      exact hf.monotoneOn (neg_nonneg.2 (le_of_not_ge hb)) (neg_nonneg.2 (le_of_not_ge ha))
        (neg_le_neg hab)
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
    fun a b ↦ (hg_mono.monotoneOn _).intervalIntegrable
  have hF_eq : ∀ u : ℝ, nFunctionOfRightDensity f u = ∫ t in (0 : ℝ)..u, g t := fun u ↦ by
    rcases le_or_gt 0 u with hu | hu
    · rw [nFunctionOfRightDensity_of_nonneg f hu]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hu] at ht
      symm; simp only [g]; rw [ite_eq_left_iff]; exact fun h ↦ absurd ht.1 h
    · rw [nFunctionOfRightDensity_apply, abs_of_neg hu]
      have hneg := intervalIntegral.integral_comp_neg (a := u) (b := 0) (f := f)
      rw [neg_zero] at hneg
      rw [← hneg, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_ge hu.le] at ht
      rcases eq_or_lt_of_le ht.2 with rfl | ht_neg
      · simp [g, hf.map_zero]
      · simp [g, not_le.2 ht_neg]
  have hconv : ConvexOn ℝ univ (nFunctionOfRightDensity f) := by
    rw [convexOn_iff_slope_mono_adjacent]
    refine ⟨convex_univ, fun {x y z} _ _ hxy hyz ↦ ?_⟩
    have hsub : ∀ a b,
        nFunctionOfRightDensity f b - nFunctionOfRightDensity f a = ∫ t in a..b, g t :=
      fun a b ↦ by
        rw [hF_eq a, hF_eq b, intervalIntegral.integral_interval_sub_left (hg_int 0 b) (hg_int 0 a)]
    have hupper : ∫ t in x..y, g t ≤ (y - x) * g y :=
      (intervalIntegral.integral_mono_on hxy.le (hg_int x y) intervalIntegrable_const
        fun _ hs ↦ hg_mono hs.2).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])
    have hlower : (z - y) * g y ≤ ∫ t in y..z, g t :=
      (by rw [intervalIntegral.integral_const, smul_eq_mul] :
        (z - y) * g y = ∫ _ in y..z, g y).trans_le
        (intervalIntegral.integral_mono_on hyz.le intervalIntegrable_const (hg_int y z)
          fun _ hs ↦ hg_mono hs.1)
    rw [hsub x y, hsub y z, div_le_iff₀ (sub_pos.2 hxy), div_mul_eq_mul_div,
      le_div_iff₀ (sub_pos.2 hyz)]; nlinarith
  rw [MeasureTheory.isNFunction_iff]
  refine ⟨nFunctionOfRightDensity_neg f, hconv, fun t ↦ ?_,
    hf.tendsto_div_nhdsWithin_zero, hf.tendsto_div_atTop⟩
  refine ⟨fun h0 ↦ by_contra fun ht ↦ ?_, fun h ↦ by rw [h, nFunctionOfRightDensity_zero]⟩
  have ht_pos : 0 < |t| := abs_pos.2 ht
  have h1 := (hf.sub_bounds le_rfl (half_pos ht_pos).le).1
  have h2 := (hf.sub_bounds (half_pos ht_pos).le (half_le_self ht_pos.le)).1
  rw [nFunctionOfRightDensity_zero, sub_zero, hf.map_zero, zero_mul] at h1
  rw [nFunctionOfRightDensity_abs, h0] at h2
  linarith [mul_pos (hf.pos (half_pos ht_pos)) (show 0 < |t| - |t| / 2 by linarith)]

/-- Every right-continuous N-function density induces an extended Young function via
`MeasureTheory.toYoungFunction`. -/
theorem IsNFunctionRightDensity.isYoungFunction {f : ℝ → ℝ}
    (hf : IsNFunctionRightDensity f) :
    MeasureTheory.IsYoungFunction (MeasureTheory.toYoungFunction (nFunctionOfRightDensity f)) :=
  hf.isNFunction.isYoungFunction

/-- For any convex function `Q` on `S ⊆ ℝ`, its right derivative `nRightDeriv Q` is
right-continuous at every interior point `t ∈ interior S`. -/
theorem convexOn_continuousWithinAt_nRightDeriv {S : Set ℝ} {Q : ℝ → ℝ}
    (hQ : ConvexOn ℝ S Q) {t : ℝ} (ht : t ∈ interior S) :
    ContinuousWithinAt (nRightDeriv Q) (Set.Ici t) t := by
  have ht_nhds : interior S ∈ 𝓝 t := isOpen_interior.mem_nhds ht
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ht_nhds
  have hcont_t : ContinuousAt Q t := hQ.continuousOn_interior.continuousAt ht_nhds
  have hslope_tend : Tendsto (slope Q t) (𝓝[>] t) (𝓝 (nRightDeriv Q t)) := by
    simpa [nRightDeriv_apply, Set.sdiff_singleton_eq_self (notMem_Ioi.2 le_rfl)] using
      hasDerivWithinAt_iff_tendsto_slope.1 (hQ.hasDerivWithinAt_rightDeriv_of_mem_interior ht)
  have h_gt : Tendsto (nRightDeriv Q) (𝓝[>] t) (𝓝 (nRightDeriv Q t)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have hb_ev : ∀ᶠ u in 𝓝[>] t, u ∈ Metric.ball t r :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t hr)
    obtain ⟨u, ⟨hu_ball, hu_gt⟩, hu_lt⟩ := ((hb_ev.and self_mem_nhdsWithin).and
      ((tendsto_order.1 hslope_tend).2 (nRightDeriv Q t + ε / 2) (by linarith))).exists
    have hcont_slope : ContinuousAt (fun s ↦ (Q u - Q s) / (u - s)) t :=
      (continuousAt_const.sub hcont_t).div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.2 hu_gt.ne')
    obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := Metric.eventually_nhds_iff.1
      (hcont_slope.eventually (eventually_lt_nhds (by simpa [slope_def_field] using hu_lt)))
    refine ⟨min (min δ₁ r) (u - t), lt_min (lt_min hδ₁ hr) (sub_pos.2 hu_gt), fun s hs hdist ↦ ?_⟩
    have hs_lt_u : s < u := by
      have := hdist.trans_le (min_le_right _ _)
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs)] at this; linarith
    have hs_int : s ∈ interior S :=
      hball (Metric.mem_ball.2 (hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
    have hlo : nRightDeriv Q t ≤ nRightDeriv Q s := hQ.monotoneOn_rightDeriv ht hs_int hs.le
    have hhi : nRightDeriv Q s ≤ (Q u - Q s) / (u - s) := by
      simpa [nRightDeriv_apply, slope_def_field] using
        hQ.rightDeriv_le_slope_of_mem_interior hs_int (interior_subset (hball hu_ball)) hs_lt_u
    have hbound : (Q u - Q s) / (u - s) < nRightDeriv Q t + ε / 2 :=
      hδ₁_lt (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hlo)]; linarith
  rw [ContinuousWithinAt, show Set.Ici t = insert t (Set.Ioi t) by
    ext x; simp [le_iff_eq_or_lt], nhdsWithin_insert, tendsto_sup]
  exact ⟨tendsto_pure_nhds (nRightDeriv Q) t, h_gt⟩

/-- **Converse integral representation**: for any N-function `F`, its right derivative
`nRightDeriv F` satisfies `IsNFunctionRightDensity (nRightDeriv F)`. -/
theorem IsNFunction.isNFunctionRightDensity_nRightDeriv {F : ℝ → ℝ}
    (hF : MeasureTheory.IsNFunction F) : IsNFunctionRightDensity (nRightDeriv F) := by
  have hmem : ∀ t : ℝ, t ∈ interior (univ : Set ℝ) := fun t ↦ by simp
  have hf_rc : ∀ t ≥ 0, ContinuousWithinAt (nRightDeriv F) (Set.Ici t) t := fun t _ ↦
    convexOn_continuousWithinAt_nRightDeriv hF.convexOn (hmem t)
  have hf_mono : MonotoneOn (nRightDeriv F) (Set.Ici 0) :=
    fun a _ b _ hab ↦ hF.convexOn.monotoneOn_rightDeriv (hmem a) (hmem b) hab
  have hf_zero : nRightDeriv F 0 = 0 := by
    have hslope : Tendsto (slope F 0) (𝓝[>] 0) (𝓝 (nRightDeriv F 0)) := by
      simpa [nRightDeriv_apply, Set.sdiff_singleton_eq_self (notMem_Ioi.2 le_rfl)] using
        hasDerivWithinAt_iff_tendsto_slope.1
          (hF.convexOn.hasDerivWithinAt_rightDeriv_of_mem_interior (hmem 0))
    have hslope_eq : Tendsto (slope F 0) (𝓝[>] 0) (𝓝 0) :=
      hF.tendsto_div_nhdsWithin_zero.congr'
        (eventually_nhdsWithin_of_forall fun _ _ ↦ by simp [slope_def_field, hF.map_zero])
    exact tendsto_nhds_unique hslope hslope_eq
  have hdiv_le : ∀ {t : ℝ}, 0 < t → F t / t ≤ nRightDeriv F t := fun {t} ht ↦ by
    have h1 := hF.convexOn.slope_le_leftDeriv_of_mem_interior (mem_univ 0) (hmem t) ht
    have h2 := hF.convexOn.leftDeriv_le_rightDeriv_of_mem_interior (hmem t)
    simpa [slope_def_field, hF.map_zero, nRightDeriv_apply] using h1.trans h2
  exact ⟨hf_rc, hf_mono, hf_zero, fun t ht ↦ lt_of_lt_of_le
      (div_pos (hF.pos_of_ne_zero ht.ne') ht) (hdiv_le ht),
    tendsto_atTop_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ hdiv_le ht)
      hF.tendsto_div_atTop⟩

/-- Every N-function `F` equals the integral of its right derivative:
`∀ x, F x = nFunctionOfRightDensity (nRightDeriv F) x`. -/
theorem IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv {F : ℝ → ℝ}
    (hF : MeasureTheory.IsNFunction F) (x : ℝ) :
    F x = nFunctionOfRightDensity (nRightDeriv F) x := by
  rw [← hF.abs x, ← nFunctionOfRightDensity_abs _ x,
    nFunctionOfRightDensity_of_nonneg _ (abs_nonneg x)]
  have hint : IntervalIntegrable (nRightDeriv F) volume 0 |x| :=
    (IsNFunction.isNFunctionRightDensity_nRightDeriv hF).intervalIntegrable le_rfl (abs_nonneg x)
  have hftc : ∫ t in (0 : ℝ)..|x|, nRightDeriv F t = F |x| - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (abs_nonneg x)
      hF.continuous.continuousOn
      (fun t _ ↦ hF.convexOn.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)) hint
  rw [hftc, hF.map_zero, sub_zero]

/-- **Integral characterization of N-functions**: `F` is an N-function iff there exists a
right-continuous density `f` satisfying `IsNFunctionRightDensity f` with
`∀ x, F x = nFunctionOfRightDensity f x`. -/
theorem isNFunction_iff_exists_rightDensity {F : ℝ → ℝ} :
    MeasureTheory.IsNFunction F ↔
      ∃ f : ℝ → ℝ, IsNFunctionRightDensity f ∧ ∀ x, F x = nFunctionOfRightDensity f x :=
  ⟨fun hF ↦ ⟨nRightDeriv F, IsNFunction.isNFunctionRightDensity_nRightDeriv hF,
      IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv hF⟩,
    fun ⟨f, hf, hFeq⟩ ↦ by
      rw [show F = nFunctionOfRightDensity f from funext hFeq]; exact hf.isNFunction⟩

/-- Convex star-shaped scaling inequality for any normalized (`F 0 = 0`) convex function on
`[0, ∞)`: `F (t * u) ≤ t * F u` for `0 ≤ t ≤ 1` and `u ≥ 0`. -/
theorem convexOn_mul_le_of_le_one {F : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) F)
    (h0 : F 0 = 0) {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : 0 ≤ u) :
    F (t * u) ≤ t * F u := by
  have hc := hconv.2 self_mem_Ici (mem_Ici.2 hu) (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 t)
  simpa [smul_eq_mul, h0] using hc

/-- Dual convex scaling inequality for `k ≥ 1`: for any normalized (`F 0 = 0`) convex function on
`[0, ∞)`, `k * F u ≤ F (k * u)` for `1 ≤ k` and `u ≥ 0`. -/
theorem convexOn_mul_le_mul_of_one_le {F : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) F)
    (h0 : F 0 = 0) {k u : ℝ} (hk : 1 ≤ k) (hu : 0 ≤ u) :
    k * F u ≤ F (k * u) := by
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  have hle := convexOn_mul_le_of_le_one hconv h0 (inv_nonneg.2 hk_pos.le)
    (inv_le_one_of_one_le₀ hk) (mul_nonneg hk_pos.le hu)
  rw [← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul] at hle
  exact (le_inv_mul_iff₀ hk_pos).1 hle

/-- Convex star-shaped inequality for N-functions: `F (t * u) ≤ t * F u` for `0 ≤ t ≤ 1` and
`u ≥ 0`. -/
theorem IsNFunction.mul_le_of_le_one {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F) {t u : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : 0 ≤ u) : F (t * u) ≤ t * F u :=
  convexOn_mul_le_of_le_one (hF.convexOn.subset (subset_univ _) (convex_Ici 0)) hF.map_zero
    ht0 ht1 hu

/-- Two-sided limit `F t / t → 0` as `t → 0` for any N-function `F`. -/
theorem IsNFunction.tendsto_div_nhds_zero {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F) :
    Tendsto (fun t ↦ F t / t) (𝓝 0) (𝓝 0) := by
  have hlt : Tendsto (fun t ↦ F t / t) (𝓝[<] 0) (𝓝 0) := by
    have hneg_map : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using ((continuous_neg : Continuous fun x : ℝ ↦ -x).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ ht ↦ neg_pos.2 ht)
    simpa [hF.map_neg, div_neg, neg_neg] using (hF.tendsto_div_nhdsWithin_zero.comp hneg_map).neg
  have hne : Tendsto (fun t ↦ F t / t) (𝓝[≠] 0) (𝓝 0) := by
    rw [show ({(0 : ℝ)}ᶜ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 by
        ext x; simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
        exact ne_iff_lt_or_gt,
      nhdsWithin_union]
    exact tendsto_sup.2 ⟨hlt, hF.tendsto_div_nhdsWithin_zero⟩
  have hsup : Tendsto (fun t ↦ F t / t) (pure (0 : ℝ) ⊔ 𝓝[≠] 0) (𝓝 0) :=
    tendsto_sup.2 ⟨by simpa [hF.map_zero] using tendsto_pure_nhds (fun t ↦ F t / t) 0, hne⟩
  rw [← nhdsWithin_insert, show insert (0 : ℝ) {(0 : ℝ)}ᶜ = univ by
      ext x; simp only [mem_insert_iff, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
      exact eq_or_ne x 0,
    nhdsWithin_univ] at hsup
  exact hsup

/-- Positive witness: `id : ℝ → ℝ` is a right-continuous N-function density. -/
theorem isNFunctionRightDensity_id : IsNFunctionRightDensity (fun t : ℝ ↦ t) :=
  ⟨fun _ _ ↦ continuousAt_id.continuousWithinAt, monotoneOn_id, rfl, fun _ ht ↦ ht, tendsto_id⟩

/-- Negative witness: the identically zero function is not a right-continuous N-function density. -/
theorem not_isNFunctionRightDensity_zero : ¬ IsNFunctionRightDensity (fun _ : ℝ ↦ (0 : ℝ)) :=
  fun h ↦ lt_irrefl 0 (h.pos zero_lt_one)

end RightDensityAndNFunctions

section GrowthRelations

/-- Growth-comparison preorder `F₁ ≼_c F₂` (`∃ K > 0, ∃ t₀ > 0, ∀ t ≥ t₀, F₁ t ≤ F₂ (K * t)`). -/
def OrliczPreceqC (F₁ F₂ : ℝ → ℝ) : Prop :=
  ∃ K > 0, ∃ t₀ > 0, ∀ t ≥ t₀, F₁ t ≤ F₂ (K * t)
theorem orliczPreceqC_def (F₁ F₂ : ℝ → ℝ) :
    OrliczPreceqC F₁ F₂ = (∃ K > 0, ∃ t₀ > 0, ∀ t ≥ t₀, F₁ t ≤ F₂ (K * t)) := rfl
@[simp, grind =] theorem orliczPreceqC_iff {F₁ F₂ : ℝ → ℝ} :
    OrliczPreceqC F₁ F₂ ↔ ∃ K > 0, ∃ t₀ > 0, ∀ t ≥ t₀, F₁ t ≤ F₂ (K * t) := Iff.rfl
/-- Mutual growth equivalence `F₁ ∼_c F₂` (`OrliczPreceqC F₁ F₂ ∧ OrliczPreceqC F₂ F₁`). -/
def OrliczEquivC (F₁ F₂ : ℝ → ℝ) : Prop := OrliczPreceqC F₁ F₂ ∧ OrliczPreceqC F₂ F₁
theorem orliczEquivC_def (F₁ F₂ : ℝ → ℝ) :
    OrliczEquivC F₁ F₂ = (OrliczPreceqC F₁ F₂ ∧ OrliczPreceqC F₂ F₁) := rfl
@[simp, grind =] theorem orliczEquivC_iff {F₁ F₂ : ℝ → ℝ} :
    OrliczEquivC F₁ F₂ ↔ OrliczPreceqC F₁ F₂ ∧ OrliczPreceqC F₂ F₁ := Iff.rfl
/-- Asymptotic dominance `F₁ ≼ F₂` (`∃ t₀ > 0, ∃ K ≥ 1, ∀ t ≥ t₀, F₂ t ≤ K * F₁ t`). -/
def OrliczPreceq (F₁ F₂ : ℝ → ℝ) : Prop :=
  ∃ t₀ > 0, ∃ K ≥ (1 : ℝ), ∀ t ≥ t₀, F₂ t ≤ K * F₁ t
theorem orliczPreceq_def (F₁ F₂ : ℝ → ℝ) :
    OrliczPreceq F₁ F₂ = (∃ t₀ > 0, ∃ K ≥ (1 : ℝ), ∀ t ≥ t₀, F₂ t ≤ K * F₁ t) := rfl
@[simp, grind =] theorem orliczPreceq_iff {F₁ F₂ : ℝ → ℝ} :
    OrliczPreceq F₁ F₂ ↔ ∃ t₀ > 0, ∃ K ≥ (1 : ℝ), ∀ t ≥ t₀, F₂ t ≤ K * F₁ t := Iff.rfl
/-- Mutual asymptotic equivalence `F₁ ∼ F₂` (`OrliczPreceq F₁ F₂ ∧ OrliczPreceq F₂ F₁`). -/
def OrliczEquiv (F₁ F₂ : ℝ → ℝ) : Prop := OrliczPreceq F₁ F₂ ∧ OrliczPreceq F₂ F₁
theorem orliczEquiv_def (F₁ F₂ : ℝ → ℝ) :
    OrliczEquiv F₁ F₂ = (OrliczPreceq F₁ F₂ ∧ OrliczPreceq F₂ F₁) := rfl
@[simp, grind =] theorem orliczEquiv_iff {F₁ F₂ : ℝ → ℝ} :
    OrliczEquiv F₁ F₂ ↔ OrliczPreceq F₁ F₂ ∧ OrliczPreceq F₂ F₁ := Iff.rfl
/-- Strict asymptotic dominance `F₁ ◁ F₂`, meaning `F₂ =o[atTop] F₁`. -/
def OrliczLittleO (F₁ F₂ : ℝ → ℝ) : Prop := F₂ =o[atTop] F₁
theorem orliczLittleO_def (F₁ F₂ : ℝ → ℝ) : OrliczLittleO F₁ F₂ = (F₂ =o[atTop] F₁) := rfl
@[simp, grind =] theorem orliczLittleO_iff {F₁ F₂ : ℝ → ℝ} :
    OrliczLittleO F₁ F₂ ↔ F₂ =o[atTop] F₁ := Iff.rfl
/-- Essentially stronger relation `F₁ ≼≼_c F₂` (`F₂` is essentially stronger than `F₁`). -/
def OrliczEssStronger (F₁ F₂ : ℝ → ℝ) : Prop :=
  ∀ K > 0, ∃ t₀ > 0, ∀ t ≥ t₀, F₁ t ≤ F₂ (K * t)
theorem orliczEssStronger_def (F₁ F₂ : ℝ → ℝ) :
    OrliczEssStronger F₁ F₂ = (∀ K > 0, ∃ t₀ > 0, ∀ t ≥ t₀, F₁ t ≤ F₂ (K * t)) := rfl
@[simp, grind =] theorem orliczEssStronger_iff {F₁ F₂ : ℝ → ℝ} :
    OrliczEssStronger F₁ F₂ ↔ ∀ K > 0, ∃ t₀ > 0, ∀ t ≥ t₀, F₁ t ≤ F₂ (K * t) := Iff.rfl
/-- Completely stronger relation (`F₂` is completely stronger than `F₁`). -/
def OrliczCompStronger (F₁ F₂ : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ K > 0, ∃ t₀ > 0, ∀ t ≥ t₀, F₁ t ≤ K * F₂ (ε * t)
theorem orliczCompStronger_def (F₁ F₂ : ℝ → ℝ) :
    OrliczCompStronger F₁ F₂ =
      (∀ ε > 0, ∃ K > 0, ∃ t₀ > 0, ∀ t ≥ t₀, F₁ t ≤ K * F₂ (ε * t)) := rfl
@[simp, grind =] theorem orliczCompStronger_iff {F₁ F₂ : ℝ → ℝ} :
    OrliczCompStronger F₁ F₂ ↔
      ∀ ε > 0, ∃ K > 0, ∃ t₀ > 0, ∀ t ≥ t₀, F₁ t ≤ K * F₂ (ε * t) := Iff.rfl
/-- Increasing-more-rapidly relation (`F₂` increases more rapidly than `F₁`). -/
def OrliczRapidlyInc (F₁ F₂ : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ t₀ > 0, ∀ t ≥ t₀, δ⁻¹ * F₁ (δ * t) ≤ ε * F₂ t
theorem orliczRapidlyInc_def (F₁ F₂ : ℝ → ℝ) :
    OrliczRapidlyInc F₁ F₂ =
      (∀ ε > 0, ∃ δ > 0, ∃ t₀ > 0, ∀ t ≥ t₀, δ⁻¹ * F₁ (δ * t) ≤ ε * F₂ t) := rfl
@[simp, grind =] theorem orliczRapidlyInc_iff {F₁ F₂ : ℝ → ℝ} :
    OrliczRapidlyInc F₁ F₂ ↔
      ∀ ε > 0, ∃ δ > 0, ∃ t₀ > 0, ∀ t ≥ t₀, δ⁻¹ * F₁ (δ * t) ≤ ε * F₂ t := Iff.rfl
/-- The Orlicz class `L_F(μ)` of measurable functions `u : α → ℝ` with `F ∘ u` integrable. -/
def orliczClass (F : ℝ → ℝ) {α : Type*} [MeasurableSpace α] (μ : Measure α) : Set (α → ℝ) :=
  {u | Measurable u ∧ Integrable (fun x ↦ F (u x)) μ}
theorem orliczClass_def (F : ℝ → ℝ) {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    orliczClass F μ = {u | Measurable u ∧ Integrable (fun x ↦ F (u x)) μ} := rfl
@[simp, grind =] theorem mem_orliczClass_iff {F : ℝ → ℝ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : α → ℝ} :
    u ∈ orliczClass F μ ↔ Measurable u ∧ Integrable (fun x ↦ F (u x)) μ := Iff.rfl
/-- The Orlicz space `L^*_F(μ)` of measurable functions `u : α → ℝ` pairing integrably with every
element of `orliczClass (nComplement F) μ`. -/
def orliczSpace (F : ℝ → ℝ) {α : Type*} [MeasurableSpace α] (μ : Measure α) : Set (α → ℝ) :=
  {u | Measurable u ∧ ∀ v ∈ orliczClass (MeasureTheory.nComplement F) μ,
    Integrable (fun x ↦ u x * v x) μ}
theorem orliczSpace_def (F : ℝ → ℝ) {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    orliczSpace F μ = {u | Measurable u ∧ ∀ v ∈ orliczClass (MeasureTheory.nComplement F) μ,
      Integrable (fun x ↦ u x * v x) μ} := rfl
@[simp, grind =] theorem mem_orliczSpace_iff {F : ℝ → ℝ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : α → ℝ} :
    u ∈ orliczSpace F μ ↔ Measurable u ∧
      ∀ v ∈ orliczClass (MeasureTheory.nComplement F) μ, Integrable (fun x ↦ u x * v x) μ := Iff.rfl

/-- Reflexivity of `OrliczPreceqC`. -/
theorem OrliczPreceqC.refl (F : ℝ → ℝ) : OrliczPreceqC F F :=
  ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ ↦ by rw [one_mul]⟩

/-- Transitivity of `OrliczPreceqC`. -/
theorem OrliczPreceqC.trans {F₁ F₂ F₃ : ℝ → ℝ} (h₁₂ : OrliczPreceqC F₁ F₂)
    (h₂₃ : OrliczPreceqC F₂ F₃) : OrliczPreceqC F₁ F₃ := by
  obtain ⟨K₁, hK₁, t₁, ht₁, h12⟩ := h₁₂
  obtain ⟨K₂, hK₂, t₂, ht₂, h23⟩ := h₂₃
  refine ⟨K₂ * K₁, mul_pos hK₂ hK₁, max t₁ (t₂ / K₁), lt_max_of_lt_left ht₁, fun t ht ↦ ?_⟩
  exact (h12 t ((le_max_left _ _).trans ht)).trans
    ((h23 (K₁ * t) ((div_le_iff₀' hK₁).1 ((le_max_right _ _).trans ht))).trans_eq
      (by rw [mul_assoc]))

/-- For `OrliczPreceqC F₁ F₂`, if either `F₁` or `F₂` is nondecreasing on `[0, ∞)`, the scaling
factor can be chosen to be a positive natural number. -/
theorem OrliczPreceqC.exists_nat_pos {F₁ F₂ : ℝ → ℝ}
    (hmono : MonotoneOn F₁ (Set.Ici 0) ∨ MonotoneOn F₂ (Set.Ici 0))
    (h : OrliczPreceqC F₁ F₂) :
    ∃ k : ℕ, 0 < k ∧ ∃ t₀ > 0, ∀ t ≥ t₀, F₁ t ≤ F₂ ((k : ℝ) * t) := by
  obtain ⟨K, hK, t₀, ht₀, hle⟩ := h
  obtain ⟨k, hk⟩ := exists_nat_ge K
  let k' := max k 1
  have hk'_pos : 0 < k' := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right k 1)
  have hKk' : K ≤ (k' : ℝ) := hk.trans (by exact_mod_cast le_max_left k 1)
  have hk'_real : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.2 hk'_pos
  rcases hmono with hm₁ | hm₂
  · refine ⟨k', hk'_pos, t₀, ht₀, fun t ht ↦ ?_⟩
    have hst : t ≤ ((k' : ℝ) / K) * t :=
      le_mul_of_one_le_left (ht₀.le.trans ht) ((one_le_div hK).2 hKk')
    have hs_ge : t₀ ≤ ((k' : ℝ) / K) * t := ht.trans hst
    have hmul : K * (((k' : ℝ) / K) * t) = (k' : ℝ) * t := by field_simp [hK.ne']
    exact (hm₁ (ht₀.le.trans ht) (ht₀.le.trans hs_ge) hst).trans
      ((hle _ hs_ge).trans_eq (by rw [hmul]))
  · refine ⟨k', hk'_pos, t₀, ht₀, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := ht₀.le.trans ht
    exact (hle t ht).trans (hm₂ (mul_nonneg hK.le ht0) (mul_nonneg hk'_real.le ht0)
      (mul_le_mul_of_nonneg_right hKk' ht0))

/-- Scaling compatibility of `OrliczPreceqC` under positive dilations. -/
theorem OrliczPreceqC.comp_mul {F₁ F₂ : ℝ → ℝ} (h : OrliczPreceqC F₁ F₂)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    OrliczPreceqC (fun t ↦ F₁ (k₁ * t)) (fun t ↦ F₂ (k₂ * t)) := by
  obtain ⟨K, hK, t₀, ht₀, hle⟩ := h
  refine ⟨K * k₁ / k₂, div_pos (mul_pos hK hk₁) hk₂, t₀ / k₁, div_pos ht₀ hk₁, fun t ht ↦ ?_⟩
  have h1 := hle (k₁ * t) ((div_le_iff₀' hk₁).1 ht)
  rwa [show K * (k₁ * t) = k₂ * (K * k₁ / k₂ * t) by field_simp [hk₂.ne']] at h1

/-- Any function `F` is `OrliczEquivC`-equivalent to all its positive dilations `t ↦ F (k * t)`. -/
theorem orliczEquivC_comp_mul (F : ℝ → ℝ) {k : ℝ} (hk : 0 < k) :
    OrliczEquivC F (fun t ↦ F (k * t)) :=
  ⟨⟨k⁻¹, inv_pos.2 hk, 1, zero_lt_one, fun t _ ↦ by
      dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]⟩,
    ⟨k, hk, 1, zero_lt_one, fun _ _ ↦ le_rfl⟩⟩

/-- Reflexivity of `OrliczEquivC`. -/
theorem OrliczEquivC.refl (F : ℝ → ℝ) : OrliczEquivC F F :=
  ⟨OrliczPreceqC.refl F, OrliczPreceqC.refl F⟩
/-- Symmetry of `OrliczEquivC`. -/
theorem OrliczEquivC.symm {F₁ F₂ : ℝ → ℝ} (h : OrliczEquivC F₁ F₂) : OrliczEquivC F₂ F₁ :=
  ⟨h.2, h.1⟩
/-- Transitivity of `OrliczEquivC`. -/
theorem OrliczEquivC.trans {F₁ F₂ F₃ : ℝ → ℝ} (h₁₂ : OrliczEquivC F₁ F₂)
    (h₂₃ : OrliczEquivC F₂ F₃) : OrliczEquivC F₁ F₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩
/-- `OrliczEquivC` is an equivalence relation on `ℝ → ℝ`. -/
theorem equivalence_orliczEquivC : Equivalence OrliczEquivC :=
  ⟨OrliczEquivC.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- Reflexivity of `OrliczPreceq`. -/
theorem OrliczPreceq.refl (F : ℝ → ℝ) : OrliczPreceq F F :=
  ⟨1, zero_lt_one, 1, le_rfl, fun _ _ ↦ by rw [one_mul]⟩
/-- Transitivity of `OrliczPreceq`. -/
theorem OrliczPreceq.trans {F₁ F₂ F₃ : ℝ → ℝ} (h₁₂ : OrliczPreceq F₁ F₂)
    (h₂₃ : OrliczPreceq F₂ F₃) : OrliczPreceq F₁ F₃ := by
  obtain ⟨t₁, ht₁, K₁, hK₁, h12⟩ := h₁₂
  obtain ⟨t₂, ht₂, K₂, hK₂, h23⟩ := h₂₃
  refine ⟨max t₁ t₂, lt_max_of_lt_left ht₁, K₂ * K₁, by nlinarith, fun t ht ↦ ?_⟩
  have hA := h23 t ((le_max_right _ _).trans ht)
  have hB := mul_le_mul_of_nonneg_left (h12 t ((le_max_left _ _).trans ht))
    (zero_le_one.trans hK₂)
  exact hA.trans (hB.trans_eq (mul_assoc _ _ _).symm)
/-- Reflexivity of `OrliczEquiv`. -/
theorem OrliczEquiv.refl (F : ℝ → ℝ) : OrliczEquiv F F :=
  ⟨OrliczPreceq.refl F, OrliczPreceq.refl F⟩
/-- Symmetry of `OrliczEquiv`. -/
theorem OrliczEquiv.symm {F₁ F₂ : ℝ → ℝ} (h : OrliczEquiv F₁ F₂) : OrliczEquiv F₂ F₁ :=
  ⟨h.2, h.1⟩
/-- Transitivity of `OrliczEquiv`. -/
theorem OrliczEquiv.trans {F₁ F₂ F₃ : ℝ → ℝ} (h₁₂ : OrliczEquiv F₁ F₂)
    (h₂₃ : OrliczEquiv F₂ F₃) : OrliczEquiv F₁ F₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩
/-- `OrliczEquiv` is an equivalence relation on `ℝ → ℝ`. -/
theorem equivalence_orliczEquiv : Equivalence OrliczEquiv :=
  ⟨OrliczEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private lemma orliczPreceq_imp_orliczClass_subset_aux {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {F₁ F₂ : ℝ → ℝ}
    (hpre : OrliczPreceq F₁ F₂) (heven₁ : Function.Even F₁) (heven₂ : Function.Even F₂)
    (hnn₁ : ∀ t, 0 ≤ F₁ t) (hnn₂ : ∀ t, 0 ≤ F₂ t) (hmeas₂ : Measurable F₂)
    (hbdd₂ : ∀ t₀ > 0, ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 t₀, F₂ t ≤ M) :
    orliczClass F₁ μ ⊆ orliczClass F₂ μ := by
  obtain ⟨t₀, ht₀, K, hK, hle⟩ := hpre
  obtain ⟨M, _, hM_bd⟩ := hbdd₂ t₀ ht₀
  intro u hu
  rw [mem_orliczClass_iff] at hu ⊢
  refine ⟨hu.1, ((integrable_const M).add (hu.2.const_mul K)).mono'
    (hmeas₂.comp hu.1).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)⟩
  have hF₂_abs : F₂ (u x) = F₂ |u x| :=
    (le_or_gt 0 (u x)).elim (fun h ↦ by rw [abs_of_nonneg h])
      (fun h ↦ by rw [abs_of_neg h, heven₂ (u x)])
  have hF₁_abs : F₁ (u x) = F₁ |u x| :=
    (le_or_gt 0 (u x)).elim (fun h ↦ by rw [abs_of_nonneg h])
      (fun h ↦ by rw [abs_of_neg h, heven₁ (u x)])
  rw [Real.norm_of_nonneg (hnn₂ (u x)), hF₂_abs]
  rcases le_or_gt |u x| t₀ with hle_t | hgt_t
  · have h1 : F₂ |u x| ≤ M := hM_bd |u x| ⟨abs_nonneg _, hle_t⟩
    have h2 : 0 ≤ K * F₁ (u x) := mul_nonneg (zero_le_one.trans hK) (hnn₁ (u x))
    dsimp only [Pi.add_apply]; linarith
  · have h1 := hle |u x| hgt_t.le
    rw [← hF₁_abs] at h1
    dsimp only [Pi.add_apply]; linarith [hM_bd 0 ⟨le_rfl, ht₀.le⟩, hnn₂ 0]

/-- On a finite measure space, if `F₁ ≼ F₂`, both `F₁` and `F₂` are even and nonnegative on `ℝ`,
and `F₂` is continuous, then `orliczClass F₁ μ ⊆ orliczClass F₂ μ`. -/
theorem orliczPreceq_imp_orliczClass_subset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {F₁ F₂ : ℝ → ℝ} (hpre : OrliczPreceq F₁ F₂)
    (heven₁ : Function.Even F₁) (heven₂ : Function.Even F₂)
    (hnn₁ : ∀ t, 0 ≤ F₁ t) (hnn₂ : ∀ t, 0 ≤ F₂ t) (hcont₂ : Continuous F₂) :
    orliczClass F₁ μ ⊆ orliczClass F₂ μ :=
  orliczPreceq_imp_orliczClass_subset_aux hpre heven₁ heven₂ hnn₁ hnn₂ hcont₂.measurable
    fun _ ht₀ ↦ by
      obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 ht₀.le⟩
        hcont₂.continuousOn
      exact ⟨max 0 (F₂ x), le_max_left _ _, fun t ht ↦ (hx ht).trans (le_max_right _ _)⟩

/-- Measurable-monotone variant of `orliczPreceq_imp_orliczClass_subset` without continuity. -/
theorem orliczPreceq_imp_orliczClass_subset_of_monotone {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {F₁ F₂ : ℝ → ℝ} (hpre : OrliczPreceq F₁ F₂)
    (heven₁ : Function.Even F₁) (heven₂ : Function.Even F₂)
    (hnn₁ : ∀ t, 0 ≤ F₁ t) (hnn₂ : ∀ t, 0 ≤ F₂ t) (hmeas₂ : Measurable F₂)
    (hmono₂ : MonotoneOn F₂ (Set.Ici 0)) :
    orliczClass F₁ μ ⊆ orliczClass F₂ μ :=
  orliczPreceq_imp_orliczClass_subset_aux hpre heven₁ heven₂ hnn₁ hnn₂ hmeas₂ fun t₀ ht₀ ↦
    ⟨F₂ t₀, hnn₂ t₀, fun _ ht ↦ hmono₂ ht.1 ht₀.le ht.2⟩

/-- On a finite measure space, `OrliczPreceq F₁ F₂` for N-functions `F₁, F₂` implies
`orliczClass F₁ μ ⊆ orliczClass F₂ μ`. -/
theorem IsNFunction.orliczClass_subset_of_orliczPreceq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {F₁ F₂ : ℝ → ℝ}
    (hF₁ : MeasureTheory.IsNFunction F₁) (hF₂ : MeasureTheory.IsNFunction F₂)
    (hpre : OrliczPreceq F₁ F₂) :
    orliczClass F₁ μ ⊆ orliczClass F₂ μ :=
  orliczPreceq_imp_orliczClass_subset hpre hF₁.even hF₂.even hF₁.nonneg hF₂.nonneg hF₂.continuous

/-- Every element of `orliczClass F μ` belongs to `orliczSpace F μ` for any N-function `F`. -/
theorem IsNFunction.orliczClass_subset_orliczSpace {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F) :
    orliczClass F μ ⊆ orliczSpace F μ := fun _ hu ↦ by
  rw [mem_orliczClass_iff] at hu
  refine ⟨hu.1, fun v hv ↦ ?_⟩
  rw [mem_orliczClass_iff] at hv
  exact (hu.2.add hv.2).mono' (hu.1.mul hv.1).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_mul_le_add_nComplement hF _ _)

/-- Biconjugation preserves the Orlicz class of any N-function. -/
theorem IsNFunction.orliczClass_nComplement_nComplement {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F) :
    orliczClass (MeasureTheory.nComplement (MeasureTheory.nComplement F)) μ = orliczClass F μ := by
  rw [hF.nComplement_nComplement]

private lemma tendsto_atTop_of_orlicz_add {F₁ F₂ : ℝ → ℝ} {K C : ℝ} (hK : 0 < K)
    (hF₁ : Tendsto F₁ atTop atTop) (hle : ∀ t ≥ 0, F₁ t ≤ F₂ (K * t) + C) :
    Tendsto F₂ atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    ((hF₁.comp (tendsto_id.atTop_div_const hK)).atTop_add (tendsto_const_nhds (x := -C)))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  have h := hle (u / K) (div_nonneg hu hK.le)
  rw [mul_div_cancel₀ u hK.ne'] at h; dsimp only [Function.comp_def, id_eq]; linarith

/-- Four-way equivalence of growth relations for `OrliczPreceqC`. -/
private lemma convex_mul_absorb {F₁ F₂ : ℝ → ℝ}
    (hconv : (F₁ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F₁) ∨ (F₂ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F₂))
    {K K₁ C t₀ : ℝ} (hK : 0 < K) (hK₁ : 1 ≤ K₁) (hC : 0 ≤ C) (ht₀ : 0 ≤ t₀)
    (hle : ∀ t ≥ t₀, F₁ t ≤ K₁ * F₂ (K * t) + C) :
    ∀ t ≥ t₀, F₁ t ≤ F₂ (K₁ * K * t) + C := fun t ht ↦ by
  have hK₁_pos : 0 < K₁ := zero_lt_one.trans_le hK₁
  rcases hconv with ⟨h0₁, hc₁⟩ | ⟨h0₂, hc₂⟩
  · have hmul := convexOn_mul_le_mul_of_one_le hc₁ h0₁ hK₁ (ht₀.trans ht)
    have h2 := hle (K₁ * t) (ht.trans (le_mul_of_one_le_left (ht₀.trans ht) hK₁))
    have h3 : K₁ * F₁ t ≤ K₁ * F₂ (K₁ * K * t) + C := by
      rw [show K₁ * K * t = K * (K₁ * t) by ring]; exact hmul.trans h2
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hK₁_pos.le)
    rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hK₁_pos.ne', one_mul, one_mul] at h4
    exact h4.trans (add_le_add_right (mul_le_of_le_one_left hC (inv_le_one_of_one_le₀ hK₁)) _)
  · have hmul := convexOn_mul_le_mul_of_one_le hc₂ h0₂ hK₁ (mul_nonneg hK.le (ht₀.trans ht))
    rw [← mul_assoc] at hmul; linarith [hle t ht]

/-- Four-way equivalence of growth relations for `OrliczPreceqC`. -/
theorem relation_tfae {F₁ F₂ : ℝ → ℝ}
    (hm₁ : MonotoneOn F₁ (Set.Ici 0)) (hm₂ : MonotoneOn F₂ (Set.Ici 0))
    (hnn₁ : ∀ t ≥ 0, 0 ≤ F₁ t) (hnn₂ : ∀ t ≥ 0, 0 ≤ F₂ t)
    (hconv : (F₁ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F₁ ∧ Tendsto F₁ atTop atTop) ∨
      (F₂ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F₂ ∧ Tendsto F₂ atTop atTop)) :
    [OrliczPreceqC F₁ F₂,
      ∃ K ≥ (1 : ℝ), ∃ K₁ ≥ (1 : ℝ), ∃ t₀ > 0, ∀ t ≥ t₀, F₁ t ≤ K₁ * F₂ (K * t),
      ∃ C > 0, ∃ K ≥ (1 : ℝ), ∀ t ≥ 0, F₁ t ≤ F₂ (K * t) + C,
      ∃ K ≥ (1 : ℝ), ∃ K₁ ≥ (1 : ℝ), ∃ C > 0, ∀ t ≥ 0, F₁ t ≤ K₁ * F₂ (K * t) + C].TFAE := by
  have hc' : (F₁ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F₁) ∨
      (F₂ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F₂) :=
    hconv.elim (fun h ↦ Or.inl ⟨h.1, h.2.1⟩) (fun h ↦ Or.inr ⟨h.1, h.2.1⟩)
  tfae_have 1 → 2 := by
    rintro ⟨K, hK, t₀, ht₀, hle⟩
    refine ⟨max K 1, le_max_right K 1, 1, le_rfl, t₀, ht₀, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := ht₀.le.trans ht
    rw [one_mul]
    exact (hle t ht).trans (hm₂ (mul_nonneg hK.le ht0)
      (mul_nonneg (zero_le_one.trans (le_max_right K 1)) ht0)
      (mul_le_mul_of_nonneg_right (le_max_left K 1) ht0))
  tfae_have 2 → 1 := by
    rintro ⟨K, hK, K₁, hK₁, t₀, ht₀, hle⟩
    have hK_pos := zero_lt_one.trans_le hK; have hK₁_pos := zero_lt_one.trans_le hK₁
    exact ⟨K₁ * K, mul_pos hK₁_pos hK_pos, t₀, ht₀, by
      simpa only [add_zero] using convex_mul_absorb hc' hK_pos hK₁ le_rfl ht₀.le
        (fun t ht ↦ by simpa only [add_zero] using hle t ht)⟩
  tfae_have 1 → 3 := by
    rintro ⟨K, hK, t₀, ht₀, hle⟩
    refine ⟨F₁ t₀ + 1, add_pos_of_nonneg_of_pos (hnn₁ t₀ ht₀.le) zero_lt_one,
      max K 1, le_max_right K 1, fun t ht ↦ ?_⟩
    have hF₂_mono := hm₂ (mul_nonneg hK.le ht)
      (mul_nonneg (zero_le_one.trans (le_max_right K 1)) ht)
      (mul_le_mul_of_nonneg_right (le_max_left K 1) ht)
    rcases le_or_gt t t₀ with hlt | hgt
    · have h1 := hm₁ ht ht₀.le hlt
      have h2 := hnn₂ _ (mul_nonneg (zero_le_one.trans (le_max_right K 1)) ht); linarith
    · exact (hle t hgt.le).trans (hF₂_mono.trans (le_add_of_nonneg_right
        (add_nonneg (hnn₁ t₀ ht₀.le) zero_le_one)))
  tfae_have 3 → 2 := by
    rintro ⟨C, _, K, hK, hle⟩
    have hK_pos : 0 < K := zero_lt_one.trans_le hK
    have hF₂_top : Tendsto F₂ atTop atTop :=
      hconv.elim (fun h ↦ tendsto_atTop_of_orlicz_add hK_pos h.2.2 hle) (fun h ↦ h.2.2)
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1
      ((hF₂_top.comp (tendsto_id.const_mul_atTop hK_pos)).eventually_ge_atTop C)
    refine ⟨K, hK, 2, by norm_num, max t₀ 1, lt_max_of_lt_right zero_lt_one, fun t ht ↦ ?_⟩
    have hCt : C ≤ F₂ (K * t) := ht₀ t ((le_max_left _ _).trans ht)
    linarith [hle t (zero_le_one.trans ((le_max_right _ _).trans ht))]
  tfae_have 3 → 4 := by
    rintro ⟨C, hC, K, hK, hle⟩
    exact ⟨K, hK, 1, le_rfl, C, hC, fun t ht ↦ by simpa only [one_mul] using hle t ht⟩
  tfae_have 4 → 3 := by
    rintro ⟨K, hK, K₁, hK₁, C, hC, hle⟩
    exact ⟨C, hC, K₁ * K, by nlinarith,
      convex_mul_absorb hc' (zero_lt_one.trans_le hK) hK₁ hC.le le_rfl hle⟩
  tfae_finish

/-- Specialization of `relation_tfae` to N-functions `F₁, F₂`. -/
theorem IsNFunction.relation_tfae {F₁ F₂ : ℝ → ℝ}
    (hF₁ : MeasureTheory.IsNFunction F₁) (hF₂ : MeasureTheory.IsNFunction F₂) :
    [OrliczPreceqC F₁ F₂,
      ∃ K ≥ (1 : ℝ), ∃ K₁ ≥ (1 : ℝ), ∃ t₀ > 0, ∀ t ≥ t₀, F₁ t ≤ K₁ * F₂ (K * t),
      ∃ C > 0, ∃ K ≥ (1 : ℝ), ∀ t ≥ 0, F₁ t ≤ F₂ (K * t) + C,
      ∃ K ≥ (1 : ℝ), ∃ K₁ ≥ (1 : ℝ), ∃ C > 0, ∀ t ≥ 0, F₁ t ≤ K₁ * F₂ (K * t) + C].TFAE :=
  Papers.arxiv_2301_11594.relation_tfae hF₁.strictMonoOn_Ici.monotoneOn
    hF₂.strictMonoOn_Ici.monotoneOn
    (fun t _ ↦ hF₁.nonneg t) (fun t _ ↦ hF₂.nonneg t)
    (Or.inl ⟨hF₁.map_zero, hF₁.convexOn.subset (subset_univ _) (convex_Ici 0), hF₁.tendsto_atTop⟩)

/-- Four-way equivalence of growth relations for `OrliczEssStronger` (`F₁ ≼≼_c F₂`). -/
theorem orliczEssStronger_tfae {F₁ F₂ : ℝ → ℝ} (hm₁ : MonotoneOn F₁ (Set.Ici 0))
    (hnn₁ : ∀ t ≥ 0, 0 ≤ F₁ t) (hnn₂ : ∀ t ≥ 0, 0 ≤ F₂ t)
    (hconv : (F₁ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F₁ ∧ Tendsto F₁ atTop atTop) ∨
      (F₂ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F₂ ∧ Tendsto F₂ atTop atTop)) :
    [OrliczEssStronger F₁ F₂,
      ∃ K₁ ≥ (1 : ℝ), ∀ K > 0, ∃ t₀ > 0, ∀ t ≥ t₀, F₁ t ≤ K₁ * F₂ (K * t),
      ∀ K > 0, ∃ C > 0, ∀ t ≥ 0, F₁ t ≤ F₂ (K * t) + C,
      ∃ K₁ ≥ (1 : ℝ), ∀ K > 0, ∃ C > 0, ∀ t ≥ 0, F₁ t ≤ K₁ * F₂ (K * t) + C].TFAE := by
  have hc' : (F₁ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F₁) ∨
      (F₂ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F₂) :=
    hconv.elim (fun h ↦ Or.inl ⟨h.1, h.2.1⟩) (fun h ↦ Or.inr ⟨h.1, h.2.1⟩)
  tfae_have 1 → 2 := fun h ↦ ⟨1, le_rfl, fun K hK ↦ by simpa only [one_mul] using h K hK⟩
  tfae_have 2 → 1 := by
    rintro ⟨K₁, hK₁, h⟩ K hK
    have hK₁_pos := zero_lt_one.trans_le hK₁
    obtain ⟨t₀, ht₀, hle⟩ := h (K / K₁) (div_pos hK hK₁_pos)
    refine ⟨t₀, ht₀, ?_⟩
    simpa only [add_zero, show K₁ * (K / K₁) = K by field_simp [hK₁_pos.ne']] using
      convex_mul_absorb hc' (div_pos hK hK₁_pos) hK₁ le_rfl ht₀.le
        fun t ht ↦ by simpa only [add_zero] using hle t ht
  tfae_have 1 → 3 := fun h K hK ↦ by
    obtain ⟨t₀, ht₀, hle⟩ := h K hK
    refine ⟨F₁ t₀ + 1, add_pos_of_nonneg_of_pos (hnn₁ t₀ ht₀.le) zero_lt_one, fun t ht ↦ ?_⟩
    rcases le_or_gt t t₀ with hlt | hgt
    · have h1 := hm₁ ht ht₀.le hlt; have h2 := hnn₂ _ (mul_nonneg hK.le ht); linarith
    · exact (hle t hgt.le).trans (le_add_of_nonneg_right
        (add_nonneg (hnn₁ t₀ ht₀.le) zero_le_one))
  tfae_have 3 → 2 := fun h ↦ by
    have hF₂_top : Tendsto F₂ atTop atTop := by
      rcases hconv with ⟨_, _, htop₁⟩ | ⟨_, _, htop₂⟩
      · obtain ⟨C, _, hle⟩ := h 1 zero_lt_one
        exact tendsto_atTop_of_orlicz_add zero_lt_one htop₁ hle
      · exact htop₂
    refine ⟨2, by norm_num, fun K hK ↦ ?_⟩
    obtain ⟨C, _, hle⟩ := h K hK
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1
      ((hF₂_top.comp (tendsto_id.const_mul_atTop hK)).eventually_ge_atTop C)
    refine ⟨max t₀ 1, lt_max_of_lt_right zero_lt_one, fun t ht ↦ ?_⟩
    have hCt : C ≤ F₂ (K * t) := by simpa using ht₀ t ((le_max_left _ _).trans ht)
    linarith [hle t (zero_le_one.trans ((le_max_right _ _).trans ht))]
  tfae_have 3 → 4 := fun h ↦ ⟨1, le_rfl, fun K hK ↦ by simpa only [one_mul] using h K hK⟩
  tfae_have 4 → 3 := by
    rintro ⟨K₁, hK₁, h⟩ K hK
    have hK₁_pos := zero_lt_one.trans_le hK₁
    obtain ⟨C, hC, hle⟩ := h (K / K₁) (div_pos hK hK₁_pos)
    refine ⟨C, hC, ?_⟩
    simpa only [show K₁ * (K / K₁) = K by field_simp [hK₁_pos.ne']] using
      convex_mul_absorb hc' (div_pos hK hK₁_pos) hK₁ hC.le le_rfl hle
  tfae_finish

private lemma orliczEquivC_of_tendsto_div_aux {F₁ F₂ : ℝ → ℝ}
    (hnn₁ : ∀ t ≥ 0, 0 ≤ F₁ t) (hnn₂ : ∀ t ≥ 0, 0 ≤ F₂ t)
    (h0₂ : F₂ 0 = 0) (hc₂ : ConvexOn ℝ (Set.Ici 0) F₂)
    {b : ℝ} (hb : 0 < b) (hlim : Tendsto (fun t ↦ F₁ t / F₂ t) atTop (𝓝 b)) :
    OrliczEquivC F₁ F₂ := by
  have hev : ∀ᶠ t in atTop, b / 2 ≤ F₁ t / F₂ t ∧ F₁ t / F₂ t ≤ 2 * b :=
    hlim.eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hev.and (eventually_gt_atTop (0 : ℝ)))
  have hF₂_pos : ∀ t ≥ T, 0 < F₂ t := fun t ht ↦ by
    have hdiv_pos : 0 < F₁ t / F₂ t := lt_of_lt_of_le (half_pos hb) (hT t ht).1.1
    exact lt_of_le_of_ne (hnn₂ t (hT t ht).2.le) fun h0 ↦ by
      rw [← h0, div_zero] at hdiv_pos; exact lt_irrefl 0 hdiv_pos
  refine ⟨?_, ?_⟩
  · let a := max 1 (2 * b)
    have ha1 : 1 ≤ a := le_max_left _ _
    refine ⟨a, zero_lt_one.trans_le ha1, max T 1, lt_max_of_lt_right zero_lt_one, fun t ht ↦ ?_⟩
    have htT := (le_max_left _ _).trans ht
    have ht0 := zero_le_one.trans ((le_max_right _ _).trans ht)
    have hup := (div_le_iff₀ (hF₂_pos t htT)).1 (hT t htT).1.2
    exact (hup.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hnn₂ t ht0))).trans
      (convexOn_mul_le_mul_of_one_le hc₂ h0₂ ha1 ht0)
  · let a := max 1 (2 / b)
    have ha1 : 1 ≤ a := le_max_left _ _
    refine ⟨a, zero_lt_one.trans_le ha1, max T 1, lt_max_of_lt_right zero_lt_one, fun t ht ↦ ?_⟩
    have htT := (le_max_left _ _).trans ht
    have ht0 := zero_le_one.trans ((le_max_right _ _).trans ht)
    have hatT : T ≤ a * t := htT.trans (le_mul_of_one_le_left ht0 ha1)
    have hlo := (le_div_iff₀ (hF₂_pos (a * t) hatT)).1 (hT (a * t) hatT).1.1
    have hmul := convexOn_mul_le_mul_of_one_le hc₂ h0₂ ha1 ht0
    have h1 : F₂ (a * t) ≤ (2 / b) * F₁ (a * t) := by
      have := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ 2 / b by positivity)
      rwa [← mul_assoc, show 2 / b * (b / 2) = 1 by field_simp [hb.ne'], one_mul] at this
    have h2 : F₂ (a * t) ≤ a * F₁ (a * t) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (hnn₁ _ (mul_nonneg (zero_le_one.trans ha1) ht0)))
    exact le_of_mul_le_mul_left (hmul.trans h2) (zero_lt_one.trans_le ha1)

/-- If `F₁, F₂` are nonnegative on `[0, ∞)`, at least one of them is convex and normalized on
`[0, ∞)`, and `F₁ t / F₂ t → b ∈ (0, ∞)` as `t → +∞`, then `OrliczEquivC F₁ F₂`. -/
theorem orliczEquivC_of_tendsto_div {F₁ F₂ : ℝ → ℝ}
    (hnn₁ : ∀ t ≥ 0, 0 ≤ F₁ t) (hnn₂ : ∀ t ≥ 0, 0 ≤ F₂ t)
    (hconv : (F₁ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F₁) ∨ (F₂ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F₂))
    {b : ℝ} (hb : 0 < b) (hlim : Tendsto (fun t ↦ F₁ t / F₂ t) atTop (𝓝 b)) :
    OrliczEquivC F₁ F₂ := by
  rcases hconv with ⟨h0₁, hc₁⟩ | ⟨h0₂, hc₂⟩
  · have hlim_inv : Tendsto (fun t ↦ F₂ t / F₁ t) atTop (𝓝 b⁻¹) := by
      refine Tendsto.congr' ?_ (hlim.inv₀ hb.ne')
      filter_upwards [hlim.eventually (Ioi_mem_nhds (half_lt_self hb))] with t _
      simp [inv_div]
    exact (orliczEquivC_of_tendsto_div_aux hnn₂ hnn₁ h0₁ hc₁ (inv_pos.2 hb) hlim_inv).symm
  · exact orliczEquivC_of_tendsto_div_aux hnn₁ hnn₂ h0₂ hc₂ hb hlim

/-- If `F₁ t → +∞` as `t → +∞` and `F₁ t - C ≤ F₂ t ≤ F₁ t + D` for all `t ≥ 0`, then
`F₁ t / F₂ t → 1` and `F₂ t / F₁ t → 1` as `t → +∞`. -/
theorem tendsto_div_one_of_abs_diff_le {F₁ F₂ : ℝ → ℝ}
    (hF₁ : Tendsto F₁ atTop atTop) {C D : ℝ}
    (hbound : ∀ t ≥ 0, F₁ t - C ≤ F₂ t ∧ F₂ t ≤ F₁ t + D) :
    Tendsto (fun t ↦ F₁ t / F₂ t) atTop (𝓝 1) ∧ Tendsto (fun t ↦ F₂ t / F₁ t) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t ↦ 1 - C / F₁ t) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hF₁)
  have h2 : Tendsto (fun t ↦ 1 + D / F₁ t) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hF₁)
  rw [sub_zero] at h1; rw [add_zero] at h2
  have h21 : Tendsto (fun t ↦ F₂ t / F₁ t) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ), hF₁.eventually_gt_atTop 0] with t ht hpos
      rw [le_div_iff₀ hpos, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']; exact (hbound t ht).1
    · filter_upwards [eventually_ge_atTop (0 : ℝ), hF₁.eventually_gt_atTop 0] with t ht hpos
      rw [div_le_iff₀ hpos, add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']; exact (hbound t ht).2
  have h12 : Tendsto (fun t ↦ F₁ t / F₂ t) atTop (𝓝 1) := by
    have hinv := h21.inv₀ one_ne_zero; rw [inv_one] at hinv
    exact hinv.congr fun t ↦ inv_div (F₂ t) (F₁ t)
  exact ⟨h12, h21⟩

private lemma orliczPreceqC_of_nFunction_add_mul {G₁ G₂ : ℝ → ℝ}
    (hG₁ : MeasureTheory.IsNFunction G₁) (hG₂ : MeasureTheory.IsNFunction G₂)
    {t₁ K M : ℝ} (ht₁ : 0 < t₁) (hK : 1 ≤ K)
    (hle : ∀ x ≥ t₁, G₁ x ≤ G₁ t₁ + M * G₂ (K * x)) : OrliczPreceqC G₁ G₂ := by
  have h41 := (IsNFunction.relation_tfae hG₁ hG₂).out 4 1
  refine h41.1 ⟨K, hK, max 1 M, le_max_left _ _, G₁ t₁ + 1,
    add_pos_of_nonneg_of_pos (hG₁.nonneg t₁) zero_lt_one, fun x hx ↦ ?_⟩
  rcases le_or_gt x t₁ with hxt | hxt
  · have := hG₁.strictMonoOn_Ici.monotoneOn hx ht₁.le hxt
    have := mul_nonneg (zero_le_one.trans (le_max_left 1 M)) (hG₂.nonneg (K * x)); linarith
  · have := hle x hxt.le
    have := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) M) (hG₂.nonneg (K * x)); linarith

/-- Growth comparison `f₁ ≼_c f₂` of right-continuous N-function densities implies `F₁ ≼_c F₂` for
their generated N-functions. -/
theorem orliczPreceqC_of_rightDensity {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IsNFunctionRightDensity f₁) (hf₂ : IsNFunctionRightDensity f₂)
    (hpre : OrliczPreceqC f₁ f₂) :
    OrliczPreceqC (nFunctionOfRightDensity f₁) (nFunctionOfRightDensity f₂) := by
  obtain ⟨K, hK, t₀, ht₀, hle⟩ := hpre
  let K' := max K 1; have hK'1 : 1 ≤ K' := le_max_right K 1
  have hK'0 : 0 < K' := zero_lt_one.trans_le hK'1
  refine orliczPreceqC_of_nFunction_add_mul hf₁.isNFunction hf₂.isNFunction ht₀ hK'1
    (M := K'⁻¹) fun x hx ↦ ?_
  have hx0 : 0 ≤ x := ht₀.le.trans hx
  rw [nFunctionOfRightDensity_of_nonneg f₁ hx0,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf₁.intervalIntegrable le_rfl ht₀.le) (hf₁.intervalIntegrable ht₀.le hx0),
    ← nFunctionOfRightDensity_of_nonneg f₁ ht₀.le]
  have hmono_int : ∫ s in t₀..x, f₁ s ≤ ∫ s in t₀..x, f₂ (K' * s) :=
    integral_mono_on hx (hf₁.intervalIntegrable ht₀.le hx0)
      ((hf₂.monotoneOn.comp (fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hK'0.le)
        fun _ ha ↦ mul_nonneg hK'0.le (ht₀.le.trans (uIcc_of_le hx ▸ ha).1)).intervalIntegrable)
      fun s hs ↦ (hle s hs.1).trans (hf₂.monotoneOn (mul_nonneg hK.le (ht₀.le.trans hs.1))
        (mul_nonneg hK'0.le (ht₀.le.trans hs.1))
        (mul_le_mul_of_nonneg_right (le_max_left K 1) (ht₀.le.trans hs.1)))
  have hfull : IntervalIntegrable (fun s ↦ f₂ (K' * s)) volume 0 t₀ :=
    (hf₂.monotoneOn.comp (fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hK'0.le)
      fun _ ha ↦ mul_nonneg hK'0.le (uIcc_of_le ht₀.le ▸ ha).1).intervalIntegrable
  have hsub : IntervalIntegrable (fun s ↦ f₂ (K' * s)) volume t₀ x :=
    (hf₂.monotoneOn.comp (fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hK'0.le)
      fun _ ha ↦ mul_nonneg hK'0.le (ht₀.le.trans (uIcc_of_le hx ▸ ha).1)).intervalIntegrable
  have hadj := intervalIntegral.integral_add_adjacent_intervals hfull hsub
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..t₀, f₂ (K' * s) :=
    intervalIntegral.integral_nonneg ht₀.le fun s hs ↦ hf₂.nonneg (mul_nonneg hK'0.le hs.1)
  have hchange : ∫ s in (0 : ℝ)..x, f₂ (K' * s) =
      K'⁻¹ * nFunctionOfRightDensity f₂ (K' * x) := by
    rw [intervalIntegral.integral_comp_mul_left (f := f₂) hK'0.ne', mul_zero, smul_eq_mul,
      nFunctionOfRightDensity_of_nonneg f₂ (mul_nonneg hK'0.le hx0)]
  linarith

/-- If `f₁ t / f₂ t → b ∈ (0, ∞)` for right-continuous N-function densities `f₁, f₂`, then the
generated N-functions satisfy `OrliczEquivC`. -/
theorem orliczEquivC_of_tendsto_rightDensity_div {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IsNFunctionRightDensity f₁) (hf₂ : IsNFunctionRightDensity f₂)
    {b : ℝ} (hb : 0 < b) (hlim : Tendsto (fun t ↦ f₁ t / f₂ t) atTop (𝓝 b)) :
    OrliczEquivC (nFunctionOfRightDensity f₁) (nFunctionOfRightDensity f₂) := by
  have hev : ∀ᶠ t in atTop, b / 2 ≤ f₁ t / f₂ t ∧ f₁ t / f₂ t ≤ 2 * b :=
    hlim.eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hev.and (eventually_gt_atTop (0 : ℝ)))
  let t₁ := max T 1; have ht₁_pos : 0 < t₁ := lt_max_of_lt_right zero_lt_one
  have ht₁ : ∀ t ≥ t₁, (b / 2 ≤ f₁ t / f₂ t ∧ f₁ t / f₂ t ≤ 2 * b) ∧ 0 < t :=
    fun t ht ↦ hT t ((le_max_left _ _).trans ht)
  have hbound : ∀ x ≥ t₁,
      nFunctionOfRightDensity f₁ x ≤ nFunctionOfRightDensity f₁ t₁ +
        (2 * b) * nFunctionOfRightDensity f₂ x ∧
      nFunctionOfRightDensity f₂ x ≤ nFunctionOfRightDensity f₂ t₁ +
        (2 / b) * nFunctionOfRightDensity f₁ x := fun x hx ↦ by
    have hx0 : 0 ≤ x := ht₁_pos.le.trans hx
    have hF₁_split : nFunctionOfRightDensity f₁ x =
        nFunctionOfRightDensity f₁ t₁ + ∫ s in t₁..x, f₁ s := by
      rw [nFunctionOfRightDensity_of_nonneg f₁ hx0, nFunctionOfRightDensity_of_nonneg f₁ ht₁_pos.le,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hf₁.intervalIntegrable le_rfl ht₁_pos.le) (hf₁.intervalIntegrable ht₁_pos.le hx0)]
    have hF₂_split : nFunctionOfRightDensity f₂ x =
        nFunctionOfRightDensity f₂ t₁ + ∫ s in t₁..x, f₂ s := by
      rw [nFunctionOfRightDensity_of_nonneg f₂ hx0, nFunctionOfRightDensity_of_nonneg f₂ ht₁_pos.le,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hf₂.intervalIntegrable le_rfl ht₁_pos.le) (hf₂.intervalIntegrable ht₁_pos.le hx0)]
    have h1 : ∫ s in t₁..x, f₁ s ≤ (2 * b) * ∫ s in t₁..x, f₂ s := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_mono_on hx (hf₁.intervalIntegrable ht₁_pos.le hx0)
        ((hf₂.intervalIntegrable ht₁_pos.le hx0).const_mul (2 * b)) fun s hs ↦
        (div_le_iff₀ (hf₂.pos (ht₁_pos.trans_le hs.1))).1 (ht₁ s hs.1).1.2
    have h2 : ∫ s in t₁..x, f₂ s ≤ (2 / b) * ∫ s in t₁..x, f₁ s := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_mono_on hx (hf₂.intervalIntegrable ht₁_pos.le hx0)
        ((hf₁.intervalIntegrable ht₁_pos.le hx0).const_mul (2 / b)) fun s hs ↦ by
          have hlo := (le_div_iff₀ (hf₂.pos (ht₁_pos.trans_le hs.1))).1 (ht₁ s hs.1).1.1
          have hlo' := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ 2 / b by positivity)
          rwa [← mul_assoc, show 2 / b * (b / 2) = 1 by field_simp [hb.ne'], one_mul] at hlo'
    have hF₁_nn := hf₁.isNFunction.nonneg t₁; have hF₂_nn := hf₂.isNFunction.nonneg t₁
    have hb1 := mul_le_mul_of_nonneg_left (by linarith : ∫ s in t₁..x, f₂ s ≤
      nFunctionOfRightDensity f₂ x) (show (0 : ℝ) ≤ 2 * b by positivity)
    have hb2 := mul_le_mul_of_nonneg_left (by linarith : ∫ s in t₁..x, f₁ s ≤
      nFunctionOfRightDensity f₁ x) (show (0 : ℝ) ≤ 2 / b by positivity)
    exact ⟨by linarith, by linarith⟩
  exact ⟨orliczPreceqC_of_nFunction_add_mul hf₁.isNFunction hf₂.isNFunction ht₁_pos le_rfl
      (M := 2 * b) fun x hx ↦ by simpa only [one_mul] using (hbound x hx).1,
    orliczPreceqC_of_nFunction_add_mul hf₂.isNFunction hf₁.isNFunction ht₁_pos le_rfl
      (M := 2 / b) fun x hx ↦ by simpa only [one_mul] using (hbound x hx).2⟩

private lemma nFunction_integral_rightDeriv_bound_of_mul {F₁ F₂ : ℝ → ℝ}
    (hF₁ : MeasureTheory.IsNFunction F₁) (hF₂ : MeasureTheory.IsNFunction F₂)
    {k t₁ : ℝ} (hk : 0 < k) (ht₁ : 0 < t₁)
    (hle : ∀ t ≥ t₁, nRightDeriv F₁ t ≤ k * nRightDeriv F₂ (k * t)) :
    ∀ x ≥ 0, F₁ x ≤ F₂ (k * x) + (F₁ t₁ + 1) := by
  have hf₁ := IsNFunction.isNFunctionRightDensity_nRightDeriv hF₁
  have hf₂ := IsNFunction.isNFunctionRightDensity_nRightDeriv hF₂
  intro x hx
  rcases le_or_gt x t₁ with hxt | hxt
  · have := hF₁.strictMonoOn_Ici.monotoneOn hx ht₁.le hxt; linarith [hF₂.nonneg (k * x)]
  · rw [IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv hF₁ x,
      IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv hF₁ t₁,
      nFunctionOfRightDensity_of_nonneg _ hx, nFunctionOfRightDensity_of_nonneg _ ht₁.le,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf₁.intervalIntegrable le_rfl ht₁.le) (hf₁.intervalIntegrable ht₁.le hx)]
    have hint₂ : IntervalIntegrable (fun s ↦ k * nRightDeriv F₂ (k * s)) volume t₁ x :=
      (hf₂.monotoneOn.comp (fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hk.le)
        fun _ ha ↦ mul_nonneg hk.le
          (ht₁.le.trans (uIcc_of_le hxt.le ▸ ha).1)).intervalIntegrable.const_mul k
    have hint_full : IntervalIntegrable (fun s ↦ k * nRightDeriv F₂ (k * s)) volume 0 t₁ :=
      (hf₂.monotoneOn.comp (fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hk.le)
        fun _ ha ↦ mul_nonneg hk.le (uIcc_of_le ht₁.le ▸ ha).1).intervalIntegrable.const_mul k
    have hmono_int : ∫ s in t₁..x, nRightDeriv F₁ s ≤
        ∫ s in t₁..x, k * nRightDeriv F₂ (k * s) :=
      integral_mono_on hxt.le (hf₁.intervalIntegrable ht₁.le hx) hint₂ fun s hs ↦ hle s hs.1
    have hnonneg_tail : 0 ≤ ∫ s in (0 : ℝ)..t₁, k * nRightDeriv F₂ (k * s) :=
      intervalIntegral.integral_nonneg ht₁.le fun s hs ↦
        mul_nonneg hk.le (hf₂.nonneg (mul_nonneg hk.le hs.1))
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint_full hint₂
    have hchange : ∫ s in (0 : ℝ)..x, k * nRightDeriv F₂ (k * s) = F₂ (k * x) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (f := nRightDeriv F₂) hk.ne',
        mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul,
        ← nFunctionOfRightDensity_of_nonneg _ (mul_nonneg hk.le hx),
        ← IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv hF₂ (k * x)]
    linarith

private lemma rightDeriv_mul_le_of_orliczPreceq {F₁ F₂ : ℝ → ℝ}
    (hF₁ : MeasureTheory.IsNFunction F₁) (hF₂ : MeasureTheory.IsNFunction F₂)
    {K t₀ : ℝ} (hK : 0 < K) (ht₀ : 0 < t₀) (hle : ∀ t ≥ t₀, F₁ t ≤ F₂ (K * t)) :
    ∀ x ≥ t₀ / 2, nRightDeriv F₁ x ≤ (2 * K) * nRightDeriv F₂ ((2 * K) * x) := by
  have hf₁ := IsNFunction.isNFunctionRightDensity_nRightDeriv hF₁
  have hf₂ := IsNFunction.isNFunctionRightDensity_nRightDeriv hF₂
  intro x hx
  have hx_pos : 0 < x := lt_of_lt_of_le (half_pos ht₀) hx
  have hlow : x * nRightDeriv F₁ x ≤ F₁ (2 * x) := by
    have h1 : x * nRightDeriv F₁ x ≤ ∫ s in x..(2 * x), nRightDeriv F₁ s :=
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring :
        x * nRightDeriv F₁ x = ∫ _ in x..(2 * x), nRightDeriv F₁ x).trans_le
        (integral_mono_on (by linarith) intervalIntegrable_const
          (hf₁.intervalIntegrable hx_pos.le (by linarith)) fun s hs ↦
          hf₁.monotoneOn hx_pos.le (hx_pos.le.trans hs.1) hs.1)
    have h2 : 0 ≤ ∫ s in (0 : ℝ)..x, nRightDeriv F₁ s :=
      intervalIntegral.integral_nonneg hx_pos.le fun s hs ↦ hf₁.nonneg hs.1
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf₁.intervalIntegrable le_rfl hx_pos.le)
      (hf₁.intervalIntegrable hx_pos.le (b := 2 * x) (by linarith))
    have hF₁_2x : F₁ (2 * x) = ∫ s in (0 : ℝ)..(2 * x), nRightDeriv F₁ s := by
      rw [IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv hF₁ (2 * x),
        nFunctionOfRightDensity_of_nonneg _ (by linarith)]
    linarith
  have hhigh : F₂ (2 * K * x) ≤ (2 * K * x) * nRightDeriv F₂ (2 * K * x) := by
    have h2Kx : 0 ≤ 2 * K * x := by positivity
    rw [IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv hF₂ (2 * K * x),
      nFunctionOfRightDensity_of_nonneg _ h2Kx]
    exact (integral_mono_on h2Kx (hf₂.intervalIntegrable le_rfl h2Kx) intervalIntegrable_const
        fun s hs ↦ hf₂.monotoneOn hs.1 h2Kx hs.2).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero])
  have hmid : F₁ (2 * x) ≤ F₂ (2 * K * x) := by
    have h' := hle (2 * x) (by linarith)
    rwa [← mul_assoc, mul_comm K 2] at h'
  exact le_of_mul_le_mul_left (by nlinarith :
    x * nRightDeriv F₁ x ≤ x * ((2 * K) * nRightDeriv F₂ ((2 * K) * x))) hx_pos

/-- **Right-derivative characterization of `OrliczPreceqC`**: for N-functions `F₁, F₂`,
`OrliczPreceqC F₁ F₂ ↔ ∃ k > 1, ∃ t₁ > 0, ∀ t ≥ t₁, nRightDeriv F₁ t ≤ k * nRightDeriv F₂ (k * t)`.
-/
theorem orliczPreceqC_iff_rightDeriv {F₁ F₂ : ℝ → ℝ}
    (hF₁ : MeasureTheory.IsNFunction F₁) (hF₂ : MeasureTheory.IsNFunction F₂) :
    OrliczPreceqC F₁ F₂ ↔
      ∃ k > (1 : ℝ), ∃ t₁ > 0, ∀ t ≥ t₁, nRightDeriv F₁ t ≤ k * nRightDeriv F₂ (k * t) := by
  constructor
  · rintro ⟨K, hK, t₀, ht₀, hle⟩
    have hf₂ := IsNFunction.isNFunctionRightDensity_nRightDeriv hF₂
    let k := max (2 * K) 2
    have hk1 : 1 < k := lt_of_lt_of_le one_lt_two (le_max_right _ _)
    refine ⟨k, hk1, t₀ / 2, half_pos ht₀, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (half_pos ht₀).le.trans ht
    have h1 := rightDeriv_mul_le_of_orliczPreceq hF₁ hF₂ hK ht₀ hle t ht
    have h2 : 2 * K * nRightDeriv F₂ (2 * K * t) ≤ k * nRightDeriv F₂ (k * t) :=
      mul_le_mul (le_max_left _ _)
        (hf₂.monotoneOn (mul_nonneg (by positivity) ht0) (mul_nonneg (zero_le_one.trans hk1.le) ht0)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) ht0))
        (hf₂.nonneg (mul_nonneg (by positivity) ht0)) (zero_le_one.trans hk1.le)
    exact h1.trans h2
  · rintro ⟨k, hk1, t₁, ht₁, hle⟩
    have h31 := (IsNFunction.relation_tfae hF₁ hF₂).out 3 1
    exact h31.1 ⟨F₁ t₁ + 1, add_pos_of_nonneg_of_pos (hF₁.nonneg t₁) zero_lt_one, k, hk1.le,
      nFunction_integral_rightDeriv_bound_of_mul hF₁ hF₂ (zero_lt_one.trans hk1) ht₁ hle⟩

/-- Counterexample showing that replacing `∀ k > 0` by `∀ k > 1` in the right-derivative
characterization of `OrliczEssStronger` fails: for `F x = |x| ^ 2 / 2`,
`∀ k > 1, ∃ t₁ > 0, ∀ t ≥ t₁, nRightDeriv F t ≤ k * nRightDeriv F (k * t)` holds, while
`OrliczEssStronger F F` fails at `K = 1 / 2`. -/
theorem counterexample_rightderrelationstrong :
    let F : ℝ → ℝ := fun x ↦ |x| ^ (2 : ℝ) / 2
    MeasureTheory.IsNFunction F ∧
      (∀ k > (1 : ℝ), ∃ t₁ > 0, ∀ t ≥ t₁, nRightDeriv F t ≤ k * nRightDeriv F (k * t)) ∧
      ¬ OrliczEssStronger F F := by
  intro F
  have hFeq : F = fun x : ℝ ↦ x ^ 2 / 2 := by ext x; simp [F, sq_abs]
  have hderiv : ∀ t : ℝ, nRightDeriv F t = t := fun t ↦ by
    have hd : HasDerivAt F t t := by
      rw [hFeq]; simpa using (hasDerivAt_pow 2 t).div_const 2
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t)
  refine ⟨MeasureTheory.isNFunction_rpow_div one_lt_two, fun k hk ↦ ⟨1, zero_lt_one, fun t ht ↦ ?_⟩,
    fun h ↦ ?_⟩
  · rw [hderiv t, hderiv (k * t)]
    have hk_sq : 1 ≤ k * k := by nlinarith
    nlinarith
  · obtain ⟨t₀, ht₀, hle⟩ := h (1 / 2) (by norm_num)
    have h1 := hle t₀ le_rfl; rw [hFeq] at h1; nlinarith [sq_pos_of_pos ht₀]

/-- **Repaired right-derivative characterization of `OrliczEssStronger`**: for N-functions
`F₁, F₂`, `OrliczEssStronger F₁ F₂` holds iff
`∀ k > 0, ∃ t₁ > 0, ∀ t ≥ t₁, nRightDeriv F₁ t ≤ k * nRightDeriv F₂ (k * t)`. -/
theorem orliczEssStronger_iff_rightDeriv {F₁ F₂ : ℝ → ℝ}
    (hF₁ : MeasureTheory.IsNFunction F₁) (hF₂ : MeasureTheory.IsNFunction F₂) :
    OrliczEssStronger F₁ F₂ ↔
      ∀ k > (0 : ℝ), ∃ t₁ > 0, ∀ t ≥ t₁, nRightDeriv F₁ t ≤ k * nRightDeriv F₂ (k * t) := by
  have htfae := orliczEssStronger_tfae hF₁.strictMonoOn_Ici.monotoneOn
    (fun t _ ↦ hF₁.nonneg t) (fun t _ ↦ hF₂.nonneg t)
    (Or.inl ⟨hF₁.map_zero, hF₁.convexOn.subset (subset_univ _) (convex_Ici 0), hF₁.tendsto_atTop⟩)
  constructor
  · intro h k hk
    obtain ⟨t₀, ht₀, hle⟩ := h (k / 2) (half_pos hk)
    refine ⟨t₀ / 2, half_pos ht₀, fun t ht ↦ ?_⟩
    simpa [show 2 * (k / 2) = k by ring] using
      rightDeriv_mul_le_of_orliczPreceq hF₁ hF₂ (half_pos hk) ht₀ hle t ht
  · intro h
    have h31 := htfae.out 3 1
    refine h31.1 fun K hK ↦ ?_
    obtain ⟨t₁, ht₁, hle⟩ := h K hK
    exact ⟨F₁ t₁ + 1, add_pos_of_nonneg_of_pos (hF₁.nonneg t₁) zero_lt_one,
      nFunction_integral_rightDeriv_bound_of_mul hF₁ hF₂ hK ht₁ hle⟩

/-- The valid forward implication for `k > 1` from `OrliczEssStronger` to right derivatives. -/
theorem OrliczEssStronger.imp_forall_gt_one_rightDeriv {F₁ F₂ : ℝ → ℝ}
    (hF₁ : MeasureTheory.IsNFunction F₁) (hF₂ : MeasureTheory.IsNFunction F₂)
    (h : OrliczEssStronger F₁ F₂) :
    ∀ k > (1 : ℝ), ∃ t₁ > 0, ∀ t ≥ t₁, nRightDeriv F₁ t ≤ k * nRightDeriv F₂ (k * t) :=
  fun k hk ↦ (orliczEssStronger_iff_rightDeriv hF₁ hF₂).1 h k (zero_lt_one.trans hk)

/-- `F₁ ≼ F₂` implies `F₂ ≼_c F₁` whenever at least one of `F₁, F₂` is normalized and convex
on `[0, ∞)`. -/
theorem orliczPreceq_imp_orliczPreceqC {F₁ F₂ : ℝ → ℝ}
    (hconv : (F₁ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F₁) ∨ (F₂ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F₂))
    (h : OrliczPreceq F₁ F₂) : OrliczPreceqC F₂ F₁ := by
  obtain ⟨t₀, ht₀, K, hK, hle⟩ := h
  refine ⟨K, zero_lt_one.trans_le hK, t₀, ht₀, fun t ht ↦ ?_⟩
  rcases hconv with ⟨h0₁, hc₁⟩ | ⟨h0₂, hc₂⟩
  · exact (hle t ht).trans (convexOn_mul_le_mul_of_one_le hc₁ h0₁ hK (ht₀.le.trans ht))
  · have hmul := convexOn_mul_le_mul_of_one_le hc₂ h0₂ hK (ht₀.le.trans ht)
    exact le_of_mul_le_mul_left
      (hmul.trans (hle (K * t) (ht.trans (le_mul_of_one_le_left (ht₀.le.trans ht) hK))))
      (zero_lt_one.trans_le hK)

/-- Mutual asymptotic equivalence `F₁ ∼ F₂` implies `F₁ ∼_c F₂` when both `F₁` and `F₂` are
normalized and convex on `[0, ∞)`. -/
theorem orliczEquiv_imp_orliczEquivC {F₁ F₂ : ℝ → ℝ}
    (hconv₁ : F₁ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F₁)
    (hconv₂ : F₂ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F₂)
    (h : OrliczEquiv F₁ F₂) : OrliczEquivC F₁ F₂ :=
  ⟨orliczPreceq_imp_orliczPreceqC (Or.inl hconv₂) h.2,
    orliczPreceq_imp_orliczPreceqC (Or.inl hconv₁) h.1⟩

/-- If `F₂` is essentially stronger than `F₁`, then `F₁ ≼_c F₂`. -/
theorem orliczEssStronger_imp_orliczPreceqC {F₁ F₂ : ℝ → ℝ}
    (h : OrliczEssStronger F₁ F₂) : OrliczPreceqC F₁ F₂ := ⟨1, zero_lt_one, h 1 zero_lt_one⟩
/-- If `F₂` is essentially stronger than `F₁`, then `F₂ ≼ F₁`. -/
theorem orliczEssStronger_imp_orliczPreceq {F₁ F₂ : ℝ → ℝ}
    (h : OrliczEssStronger F₁ F₂) : OrliczPreceq F₂ F₁ := by
  obtain ⟨t₀, ht₀, hle⟩ := h 1 zero_lt_one
  exact ⟨t₀, ht₀, 1, le_rfl, fun t ht ↦ by simpa only [one_mul] using hle t ht⟩
/-- If `F₂` is completely stronger than `F₁` and `F₂ ≥ 0` on `[0, ∞)`, then `F₂ ≼ F₁`. -/
theorem orliczCompStronger_imp_orliczPreceq {F₁ F₂ : ℝ → ℝ}
    (hnn₂ : ∀ t ≥ 0, 0 ≤ F₂ t) (h : OrliczCompStronger F₁ F₂) : OrliczPreceq F₂ F₁ := by
  obtain ⟨K, _, t₀, ht₀, hle⟩ := h 1 zero_lt_one
  refine ⟨t₀, ht₀, max K 1, le_max_right K 1, fun t ht ↦ ?_⟩
  have h1 := hle t ht; rw [one_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (hnn₂ t (ht₀.le.trans ht)))
/-- If `F₂ ◁ F₁` and `F₂ ≥ 0` on `[0, ∞)`, then `F₂` increases more rapidly than `F₁` (with the
uniform choice `δ = 1`). -/
theorem orliczLittleO_imp_orliczRapidlyInc {F₁ F₂ : ℝ → ℝ}
    (hnn₂ : ∀ t ≥ 0, 0 ≤ F₂ t) (h : OrliczLittleO F₂ F₁) : OrliczRapidlyInc F₁ F₂ := by
  intro ε hε
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ((h.bound hε).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨1, zero_lt_one, max t₀ 1, lt_max_of_lt_right zero_lt_one, fun t ht ↦ ?_⟩
  have h1 := (ht₀ t ((le_max_left _ _).trans ht)).1
  have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_right _ _).trans ht)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hnn₂ t ht0)] at h1
  rw [inv_one, one_mul, one_mul]; exact (le_abs_self (F₁ t)).trans h1
end GrowthRelations

end Papers.arxiv_2301_11594
