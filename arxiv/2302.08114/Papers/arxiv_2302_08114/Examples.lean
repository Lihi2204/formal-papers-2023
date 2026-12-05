/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, Xiaoyan Li, "Energy decay for
   wave equations with a potential and a localized damping", arXiv:2302.08114,
   https://arxiv.org/abs/2302.08114, DOI: https://doi.org/10.1007/s00030-023-00906-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08114.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Explicit Potential Families, Compactly Supported Data, and Critical Exponent

Constructs the two concrete potential families from the introduction (`exampleOnePotential` and
`exampleTwoPotential`), proves they satisfy `(V.1)` and `(V.2)`, and defines the compactly
supported initial-data predicate `(B.1)` and semilinear critical exponent `p*(β) = 5 + 2β`.

## Main declarations

* `exampleOnePotential`, `isPotentialV1_exampleOnePotential`, `isPotentialV2_exampleOnePotential`.
* `exampleTwoPotential`, `isPotentialV1_exampleTwoPotential`, `isPotentialV2_exampleTwoPotential`.
* `IsCompactlySupportedData`, `pStar`, `pStar_two`.

## Source correspondence

From `main.tex` (`arXiv:2302.08114`, compiled lines 183–195,
515–542):

* Section 1 (Examples 1–2): `exampleOnePotential`, `exampleTwoPotential`.
* Section 3 (`(B.1)`–`(B.2)`): `IsCompactlySupportedData`, `pStar`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2302_08114

/-! ### Explicit potential families -/

/-- Short-range `C¹` potential equal to `2 V₀ / L^β - (V₀ / L^{2β}) |x|^β` for `|x| ≤ L` and
`V₀ |x|^{-β}` for `|x| ≥ L`. -/
def exampleOnePotential (L β V₀ x : ℝ) : ℝ :=
  if |x| ≤ L then 2 * V₀ / L ^ β - V₀ / L ^ (2 * β) * |x| ^ β else V₀ * |x| ^ (-β)

theorem exampleOnePotential_def (L β V₀ x : ℝ) :
    exampleOnePotential L β V₀ x =
      if |x| ≤ L then 2 * V₀ / L ^ β - V₀ / L ^ (2 * β) * |x| ^ β else V₀ * |x| ^ (-β) := (rfl)

/-- Evenness of `exampleOnePotential`. -/
@[simp, grind =]
theorem exampleOnePotential_neg (L β V₀ x : ℝ) :
    exampleOnePotential L β V₀ (-x) = exampleOnePotential L β V₀ x := by
  simp only [exampleOnePotential_def, abs_neg]

/-- Evaluation of `exampleOnePotential` on `|x| ≤ L`. -/
theorem exampleOnePotential_abs_le {L β V₀ x : ℝ} (hx : |x| ≤ L) :
    exampleOnePotential L β V₀ x = 2 * V₀ / L ^ β - V₀ / L ^ (2 * β) * |x| ^ β := by
  rw [exampleOnePotential_def]; simp only [hx, ↓reduceIte]

/-- Evaluation of `exampleOnePotential` on `|x| ≥ L` for `L > 0`. -/
theorem exampleOnePotential_abs_ge {L β V₀ x : ℝ} (hL : 0 < L) (hx : L ≤ |x|) :
    exampleOnePotential L β V₀ x = V₀ * |x| ^ (-β) := by
  rw [exampleOnePotential_def]
  split_ifs with hle
  · have hL2 : L ^ (2 * β) = L ^ β * L ^ β := by rw [two_mul, Real.rpow_add hL]
    have hLp : L ^ β ≠ 0 := (Real.rpow_pos_of_pos hL β).ne'
    rw [le_antisymm hle hx, Real.rpow_neg hL.le, hL2]
    field_simp [hLp]; ring
  · rfl

/-- Value of `exampleOnePotential` at the origin `x = 0`. -/
@[simp, grind =]
theorem exampleOnePotential_zero {L β V₀ : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    exampleOnePotential L β V₀ 0 = 2 * V₀ / L ^ β := by
  rw [exampleOnePotential_abs_le (by simpa only [abs_zero] using hL.le), abs_zero,
    Real.zero_rpow hβ.ne', mul_zero, sub_zero]

/-- Strict positivity of `exampleOnePotential` for `L > 0`, `β > 1`, `V₀ > 0`. -/
theorem exampleOnePotential_pos {L β V₀ : ℝ} (hL : 0 < L) (hβ : 1 < β) (hV₀ : 0 < V₀)
    (x : ℝ) : 0 < exampleOnePotential L β V₀ x := by
  have hβ0 : 0 ≤ β := (zero_lt_one.trans hβ).le
  have hLp : 0 < L ^ β := Real.rpow_pos_of_pos hL β
  rw [exampleOnePotential_def]
  split_ifs with hle
  · have hxpow : |x| ^ β ≤ L ^ β := Real.rpow_le_rpow (abs_nonneg x) hle hβ0
    have hL2 : L ^ (2 * β) = L ^ β * L ^ β := by rw [two_mul, Real.rpow_add hL]
    have hterm : V₀ / L ^ (2 * β) * |x| ^ β ≤ V₀ / L ^ β := by
      rw [hL2]
      exact (mul_le_mul_of_nonneg_left hxpow (by positivity)).trans_eq (by field_simp [hLp.ne'])
    have hpos : 0 < V₀ / L ^ β := div_pos hV₀ hLp
    rw [mul_div_assoc]; linarith
  · exact mul_pos hV₀ (Real.rpow_pos_of_pos (hL.trans (lt_of_not_ge hle)) (-β))

/-- Global upper bound `exampleOnePotential L β V₀ x ≤ 2 * V₀ / L ^ β`. -/
theorem exampleOnePotential_le {L β V₀ : ℝ} (hL : 0 < L) (hβ : 1 < β) (hV₀ : 0 < V₀)
    (x : ℝ) : exampleOnePotential L β V₀ x ≤ 2 * V₀ / L ^ β := by
  have hβ0 : 0 ≤ β := (zero_lt_one.trans hβ).le
  have hLp : 0 < L ^ β := Real.rpow_pos_of_pos hL β
  rw [exampleOnePotential_def]
  split_ifs with hle
  · have hterm : 0 ≤ V₀ / L ^ (2 * β) * |x| ^ β := by positivity
    linarith
  · have hpow : |x| ^ (-β) ≤ L ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos hL (lt_of_not_ge hle).le (neg_nonpos.mpr hβ0)
    rw [Real.rpow_neg hL.le] at hpow
    have h1 : V₀ * |x| ^ (-β) ≤ V₀ / L ^ β := by
      simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hpow hV₀.le
    have h2 : 0 ≤ V₀ / L ^ β := div_nonneg hV₀.le hLp.le
    rw [mul_div_assoc]; linarith

private def exampleOneDerivNonneg (L β V₀ x : ℝ) : ℝ :=
  -(if x ≤ L then (V₀ * β / L ^ (2 * β)) * x ^ (β - 1) else (V₀ * β) * x ^ (-β - 1))

private def exampleOneDeriv (L β V₀ x : ℝ) : ℝ :=
  if 0 ≤ x then exampleOneDerivNonneg L β V₀ x else -exampleOneDerivNonneg L β V₀ (-x)

private lemma exampleOne_inner_hasDerivAt_pos {β V₀ : ℝ} (L x : ℝ) (hβ : 1 < β) :
    HasDerivAt (fun t : ℝ ↦ 2 * V₀ / L ^ β - V₀ / L ^ (2 * β) * t ^ β)
      (-(V₀ * β / L ^ (2 * β)) * x ^ (β - 1)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ β) (β * x ^ (β - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inr hβ.le)
  have hdc := (hasDerivAt_const x (2 * V₀ / L ^ β)).sub (hd.const_mul (V₀ / L ^ (2 * β)))
  exact hdc.congr_deriv (by ring)

private lemma exampleOne_outer_hasDerivAt_pos {β V₀ x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ V₀ * t ^ (-β)) (-(V₀ * β) * x ^ (-β - 1)) x :=
  ((Real.hasDerivAt_rpow_const (x := x) (p := -β) (Or.inl hx)).const_mul V₀).congr_deriv (by ring)

private lemma exampleOne_match_at_L {L β V₀ : ℝ} (hL : 0 < L) :
    (V₀ * β / L ^ (2 * β)) * L ^ (β - 1) = (V₀ * β) * L ^ (-β - 1) := by
  have h1 : L ^ (2 * β) = L ^ β * L ^ β := by rw [two_mul, Real.rpow_add hL]
  have h2 : L ^ (β - 1) = L ^ β * L⁻¹ := by rw [sub_eq_add_neg, Real.rpow_add hL, Real.rpow_neg_one]
  have h3 : L ^ (-β - 1) = (L ^ β)⁻¹ * L⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hL, Real.rpow_neg hL.le, Real.rpow_neg_one]
  rw [h1, h2, h3]; field_simp [(Real.rpow_pos_of_pos hL β).ne', hL.ne']

private lemma hasDerivAt_exampleOnePotential_nonneg {L β V₀ x : ℝ} (hL : 0 < L) (hβ : 1 < β)
    (hx : 0 ≤ x) :
    HasDerivAt (exampleOnePotential L β V₀) (exampleOneDerivNonneg L β V₀ x) x := by
  have hβ1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ.ne'
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have hright : HasDerivWithinAt (exampleOnePotential L β V₀) 0 (Set.Ici 0) 0 := by
      have hd := (exampleOne_inner_hasDerivAt_pos (V₀ := V₀) L 0 hβ).hasDerivWithinAt
        (s := Set.Ici 0)
      have hev : exampleOnePotential L β V₀ =ᶠ[𝓝[Set.Ici 0] 0]
          fun t ↦ 2 * V₀ / L ^ β - V₀ / L ^ (2 * β) * t ^ β := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hL), self_mem_nhdsWithin]
          with t ht1 ht2
        have ht0 : 0 ≤ t := Set.mem_Ici.mp ht2
        rw [exampleOnePotential_abs_le
          (abs_le.mpr ⟨(neg_nonpos.mpr hL.le).trans ht0, (Set.mem_Iio.mp ht1).le⟩),
          abs_of_nonneg ht0]
      refine (hd.congr_of_eventuallyEq hev ?_).congr_deriv (by simp [Real.zero_rpow hβ1])
      rw [exampleOnePotential_abs_le (by simp [hL.le]), abs_zero]
    have hleft : HasDerivWithinAt (exampleOnePotential L β V₀) 0 (Set.Iic 0) 0 := by
      have hright' : HasDerivWithinAt (exampleOnePotential L β V₀) 0 (Set.Ici 0) (-0) := by
        simpa only [neg_zero] using hright
      have hcomp := hright'.comp (0 : ℝ) (hasDerivWithinAt_neg 0 (Set.Iic 0))
        (fun t ht ↦ Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp ht)))
      exact (hcomp.congr_deriv (by simp)).congr
        (fun t _ ↦ (exampleOnePotential_neg L β V₀ t).symm)
        (exampleOnePotential_neg L β V₀ 0).symm
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    simpa only [exampleOneDerivNonneg, hL.le, ↓reduceIte, Real.zero_rpow hβ1,
      mul_zero, neg_zero] using hunion
  · rcases lt_trichotomy x L with hxlt | hxL | hxgt
    · have hev : exampleOnePotential L β V₀ =ᶠ[𝓝 x]
          fun t ↦ 2 * V₀ / L ^ β - V₀ / L ^ (2 * β) * t ^ β := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hxpos, hxlt⟩] with t ⟨ht1, ht2⟩
        rw [exampleOnePotential_abs_le
          (abs_le.mpr ⟨(neg_nonpos.mpr hL.le).trans ht1.le, ht2.le⟩), abs_of_pos ht1]
      have hd := (exampleOne_inner_hasDerivAt_pos (V₀ := V₀) L x hβ).congr_of_eventuallyEq hev
      simpa only [exampleOneDerivNonneg, hxlt.le, ↓reduceIte, neg_mul] using hd
    · rw [hxL]
      have hleft : HasDerivWithinAt (exampleOnePotential L β V₀)
          (-(V₀ * β / L ^ (2 * β)) * L ^ (β - 1)) (Set.Iic L) L := by
        have hd := (exampleOne_inner_hasDerivAt_pos (V₀ := V₀) L L hβ).hasDerivWithinAt
          (s := Set.Iic L)
        have hev : exampleOnePotential L β V₀ =ᶠ[𝓝[Set.Iic L] L]
            fun t ↦ 2 * V₀ / L ^ β - V₀ / L ^ (2 * β) * t ^ β := by
          filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hL), self_mem_nhdsWithin]
            with t ht0 htL
          rw [exampleOnePotential_abs_le (abs_le.mpr ⟨(neg_nonpos.mpr hL.le).trans
            (Set.mem_Ioi.mp ht0).le, Set.mem_Iic.mp htL⟩), abs_of_pos (Set.mem_Ioi.mp ht0)]
        refine hd.congr_of_eventuallyEq hev ?_
        rw [exampleOnePotential_abs_le (by rw [abs_of_pos hL]), abs_of_pos hL]
      have hright : HasDerivWithinAt (exampleOnePotential L β V₀)
          (-(V₀ * β) * L ^ (-β - 1)) (Set.Ici L) L := by
        refine ((exampleOne_outer_hasDerivAt_pos (β := β) (V₀ := V₀) hL.ne').hasDerivWithinAt
          (s := Set.Ici L)).congr (fun t ht ↦ ?_) ?_
        · rw [exampleOnePotential_abs_ge hL ((Set.mem_Ici.mp ht).trans (le_abs_self t)),
            abs_of_pos (lt_of_lt_of_le hL (Set.mem_Ici.mp ht))]
        · rw [exampleOnePotential_abs_ge hL (by rw [abs_of_pos hL]), abs_of_pos hL]
      have hunion := hleft.union (hright.congr_deriv (by
        linarith [exampleOne_match_at_L (L := L) (β := β) (V₀ := V₀) hL]))
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      simpa only [exampleOneDerivNonneg, le_rfl, ↓reduceIte, neg_mul] using hunion
    · have hev : exampleOnePotential L β V₀ =ᶠ[𝓝 x] fun t ↦ V₀ * t ^ (-β) := by
        filter_upwards [isOpen_Ioi.mem_nhds hxgt] with t ht
        rw [exampleOnePotential_abs_ge hL ((Set.mem_Ioi.mp ht).le.trans (le_abs_self t)),
          abs_of_pos (hL.trans ht)]
      have hd := (exampleOne_outer_hasDerivAt_pos (β := β) (V₀ := V₀)
        (hL.trans hxgt).ne').congr_of_eventuallyEq hev
      simpa only [exampleOneDerivNonneg, not_le_of_gt hxgt, ↓reduceIte, neg_mul] using hd

private lemma hasDerivAt_exampleOnePotential {L β V₀ : ℝ} (hL : 0 < L) (hβ : 1 < β) (x : ℝ) :
    HasDerivAt (exampleOnePotential L β V₀) (exampleOneDeriv L β V₀ x) x := by
  by_cases hx : 0 ≤ x
  · rw [exampleOneDeriv]; simp only [hx, ↓reduceIte]
    exact hasDerivAt_exampleOnePotential_nonneg hL hβ hx
  · rw [exampleOneDeriv]; simp only [hx, ↓reduceIte]
    have hneg := (hasDerivAt_exampleOnePotential_nonneg (L := L) (β := β) (V₀ := V₀) hL hβ
      (neg_nonneg.mpr (le_of_not_ge hx))).comp x (hasDerivAt_neg x)
    exact (hneg.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (exampleOnePotential_neg L β V₀ t).symm)

private lemma continuous_exampleOneDeriv {L β V₀ : ℝ} (hL : 0 < L) (hβ : 1 < β) :
    Continuous (exampleOneDeriv L β V₀) := by
  have habsD : ContinuousOn (exampleOneDerivNonneg L β V₀) (Set.Ici 0) := by
    have h1 : ContinuousOn (fun r : ℝ ↦ -(V₀ * β / L ^ (2 * β) * r ^ (β - 1))) (Set.Icc 0 L) :=
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦
        Or.inr (sub_nonneg.mpr hβ.le))).neg.continuousOn
    have h2 : ContinuousOn (fun r : ℝ ↦ -(V₀ * β * r ^ (-β - 1))) (Set.Ici L) :=
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun r hr ↦ Or.inl (hL.trans_le hr).ne')).neg
    have hIcc : ContinuousOn (exampleOneDerivNonneg L β V₀) (Set.Icc 0 L) := h1.congr fun r hr ↦ by
      simp only [exampleOneDerivNonneg, hr.2, ↓reduceIte]
    have hIci : ContinuousOn (exampleOneDerivNonneg L β V₀) (Set.Ici L) := h2.congr fun r hr ↦ by
      by_cases hrL : r = L
      · rw [hrL]; simp only [exampleOneDerivNonneg, le_rfl, ↓reduceIte]
        linarith [exampleOne_match_at_L (L := L) (β := β) (V₀ := V₀) hL]
      · simp only [exampleOneDerivNonneg, not_le.mpr (lt_of_le_of_ne hr (Ne.symm hrL)), ↓reduceIte]
    have hcov : Set.Icc (0 : ℝ) L ∪ Set.Ici L = Set.Ici 0 := by
      ext r; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
      exact ⟨by rintro (⟨h0, _⟩ | hL') <;> linarith,
        fun h0 ↦ (le_or_gt r L).imp (fun h ↦ ⟨h0, h⟩) (fun h ↦ h.le)⟩
    have hunion := hIcc.union_of_isClosed hIci isClosed_Icc isClosed_Ici
    rw [hcov] at hunion; exact hunion
  have h1 : ContinuousOn (exampleOneDeriv L β V₀) (Set.Ici 0) :=
    habsD.congr fun x hx ↦ by
      simp only [exampleOneDeriv, Set.mem_Ici.mp hx, ↓reduceIte]
  have h2 : ContinuousOn (exampleOneDeriv L β V₀) (Set.Iic 0) :=
    (habsD.comp continuous_neg.continuousOn fun x hx ↦
      Set.mem_Ici.mpr (neg_nonneg.mpr hx)).neg.congr fun x hx ↦ by
      dsimp only [Function.comp_def, Pi.neg_apply]
      by_cases hx0 : x = 0
      · subst hx0; simp only [exampleOneDeriv, exampleOneDerivNonneg, le_rfl, hL.le, ↓reduceIte,
          neg_zero, Real.zero_rpow (sub_ne_zero.mpr hβ.ne'), mul_zero]
      · simp only [exampleOneDeriv, not_le.mpr (lt_of_le_of_ne hx hx0), ↓reduceIte]
  have hunion := h2.union_of_isClosed h1 isClosed_Iic isClosed_Ici
  rw [Set.Iic_union_Ici, continuousOn_univ] at hunion; exact hunion

/-- Global bound `|deriv (exampleOnePotential L β V₀) x| ≤ V₀ * β / L ^ (β + 1)`. -/
theorem deriv_exampleOnePotential_abs_le {L β V₀ : ℝ} (hL : 0 < L) (hβ : 1 < β) (hV₀ : 0 < V₀)
    (x : ℝ) : |deriv (exampleOnePotential L β V₀) x| ≤ V₀ * β / L ^ (β + 1) := by
  rw [(hasDerivAt_exampleOnePotential hL hβ x).deriv]
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hβ1 : 0 ≤ β - 1 := sub_nonneg.mpr hβ.le
  have hLβ1 : L ^ (β + 1) = L ^ β * L := by rw [Real.rpow_add hL, Real.rpow_one]
  have hL2 : L ^ (2 * β) = L ^ β * L ^ β := by rw [two_mul, Real.rpow_add hL]
  have hLp : 0 < L ^ β := Real.rpow_pos_of_pos hL β
  have hbound : ∀ r : ℝ, 0 ≤ r → |exampleOneDerivNonneg L β V₀ r| ≤ V₀ * β / L ^ (β + 1) := by
    intro r hr
    rw [exampleOneDerivNonneg, abs_neg]
    split_ifs with hrL
    · rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hr _))]
      have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr hrL hβ1)
        (show 0 ≤ V₀ * β / L ^ (2 * β) by positivity)
      refine h1.trans_eq ?_
      rw [hL2, hLβ1, sub_eq_add_neg, Real.rpow_add hL, Real.rpow_neg_one]
      field_simp [hLp.ne', hL.ne']
    · have hLr : L ≤ r := (lt_of_not_ge hrL).le
      rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hr _))]
      have hpow : r ^ (-β - 1) ≤ L ^ (-β - 1) := Real.rpow_le_rpow_of_nonpos hL hLr (by linarith)
      have h1 := mul_le_mul_of_nonneg_left hpow (show 0 ≤ V₀ * β by positivity)
      refine h1.trans_eq ?_
      rw [sub_eq_add_neg, Real.rpow_add hL, Real.rpow_neg hL.le, Real.rpow_neg_one, hLβ1]
      field_simp [hLp.ne', hL.ne']
  by_cases hx : 0 ≤ x
  · rw [exampleOneDeriv]; simp only [hx, ↓reduceIte]; exact hbound x hx
  · rw [exampleOneDeriv]; simp only [hx, ↓reduceIte, abs_neg]
    exact hbound (-x) (neg_nonneg.mpr (le_of_not_ge hx))

/-- `exampleOnePotential` satisfies `IsPotentialV1` whenever `L > 0`, `β > 1`, `V₀ > 0`. -/
theorem isPotentialV1_exampleOnePotential {L β V₀ : ℝ} (hL : 0 < L) (hβ : 1 < β) (hV₀ : 0 < V₀) :
    IsPotentialV1 (exampleOnePotential L β V₀) := by
  have hdiff : Differentiable ℝ (exampleOnePotential L β V₀) := fun x ↦
    (hasDerivAt_exampleOnePotential hL hβ x).differentiableAt
  have hderiv_eq : deriv (exampleOnePotential L β V₀) = exampleOneDeriv L β V₀ :=
    funext fun x ↦ (hasDerivAt_exampleOnePotential hL hβ x).deriv
  have hV_bc : IsBC (exampleOnePotential L β V₀) :=
    (isBC_iff _).mpr ⟨hdiff.continuous, 2 * V₀ / L ^ β, fun x ↦ by
      rw [abs_of_pos (exampleOnePotential_pos hL hβ hV₀ x)]
      exact exampleOnePotential_le hL hβ hV₀ x⟩
  have hdV_bc : IsBC (deriv (exampleOnePotential L β V₀)) := by
    rw [hderiv_eq]
    exact (isBC_iff _).mpr ⟨continuous_exampleOneDeriv hL hβ, V₀ * β / L ^ (β + 1), fun x ↦ by
      rw [← hderiv_eq]; exact deriv_exampleOnePotential_abs_le hL hβ hV₀ x⟩
  exact (isPotentialV1_iff _).mpr
    ⟨(isBC1_iff _).mpr ⟨hdiff, hV_bc, hdV_bc⟩, exampleOnePotential_pos hL hβ hV₀⟩

/-- `exampleOnePotential` satisfies `IsPotentialV2` (`V'(x) x ≤ 0`) whenever `L > 0`, `β > 1`,
`V₀ > 0`. -/
theorem isPotentialV2_exampleOnePotential {L β V₀ : ℝ} (hL : 0 < L) (hβ : 1 < β) (hV₀ : 0 < V₀) :
    IsPotentialV2 (exampleOnePotential L β V₀) := by
  rw [isPotentialV2_iff]
  intro x
  rw [(hasDerivAt_exampleOnePotential hL hβ x).deriv]
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hnonpos : ∀ r : ℝ, 0 ≤ r → exampleOneDerivNonneg L β V₀ r ≤ 0 := fun r hr ↦ by
    rw [exampleOneDerivNonneg]
    refine neg_nonpos.mpr ?_
    split_ifs
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg hr _)
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg hr _)
  by_cases hx : 0 ≤ x
  · rw [exampleOneDeriv]; simp only [hx, ↓reduceIte]
    exact mul_nonpos_of_nonpos_of_nonneg (hnonpos x hx) hx
  · rw [exampleOneDeriv]; simp only [hx, ↓reduceIte]
    exact mul_nonpos_of_nonneg_of_nonpos
      (neg_nonneg.mpr (hnonpos (-x) (neg_nonneg.mpr (le_of_not_ge hx)))) (le_of_not_ge hx)

/-- Gaussian potential `V(x) = V₀ exp(-ν x²)`. -/
def exampleTwoPotential (ν V₀ x : ℝ) : ℝ := V₀ * Real.exp (-ν * x ^ 2)

theorem exampleTwoPotential_def (ν V₀ x : ℝ) :
    exampleTwoPotential ν V₀ x = V₀ * Real.exp (-ν * x ^ 2) := (rfl)

@[simp, grind =]
theorem exampleTwoPotential_zero (ν V₀ : ℝ) : exampleTwoPotential ν V₀ 0 = V₀ := by
  simp [exampleTwoPotential_def]

/-- Strict positivity of `exampleTwoPotential` when `V₀ > 0`. -/
theorem exampleTwoPotential_pos (ν : ℝ) {V₀ : ℝ} (hV₀ : 0 < V₀) (x : ℝ) :
    0 < exampleTwoPotential ν V₀ x := mul_pos hV₀ (Real.exp_pos _)

private lemma hasDerivAt_exampleTwoPotential (ν V₀ x : ℝ) :
    HasDerivAt (exampleTwoPotential ν V₀) (-2 * ν * V₀ * x * Real.exp (-ν * x ^ 2)) x := by
  have h := (((hasDerivAt_pow 2 x).const_mul (-ν)).exp).const_mul V₀
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat]; ring

/-- `exampleTwoPotential` satisfies `IsPotentialV1` whenever `ν > 0` and `V₀ > 0`. -/
theorem isPotentialV1_exampleTwoPotential {ν V₀ : ℝ} (hν : 0 < ν) (hV₀ : 0 < V₀) :
    IsPotentialV1 (exampleTwoPotential ν V₀) := by
  have hdiff : Differentiable ℝ (exampleTwoPotential ν V₀) := fun x ↦
    (hasDerivAt_exampleTwoPotential ν V₀ x).differentiableAt
  have hderiv_eq : deriv (exampleTwoPotential ν V₀) =
      fun x : ℝ ↦ -2 * ν * V₀ * x * Real.exp (-ν * x ^ 2) :=
    funext fun x ↦ (hasDerivAt_exampleTwoPotential ν V₀ x).deriv
  have hV_bc : IsBC (exampleTwoPotential ν V₀) := (isBC_iff _).mpr ⟨hdiff.continuous, V₀, fun x ↦ by
    rw [abs_of_pos (exampleTwoPotential_pos ν hV₀ x), exampleTwoPotential_def]
    have hexp : Real.exp (-ν * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hV₀.le⟩
  have hdV_bc : IsBC (deriv (exampleTwoPotential ν V₀)) := by
    rw [hderiv_eq]
    have hc : Continuous (fun x : ℝ ↦ -2 * ν * V₀ * x * Real.exp (-ν * x ^ 2)) :=
      (continuous_const.mul continuous_id).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
    refine (isBC_iff _).mpr ⟨hc, 2 * ν * V₀ * max 1 ν⁻¹, fun x ↦ ?_⟩
    have hprod : |x| * Real.exp (-ν * x ^ 2) ≤ max 1 ν⁻¹ := by
      rcases le_or_gt |x| 1 with hx1 | hx1
      · have hexp : Real.exp (-ν * x ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
        exact (mul_le_mul hx1 hexp (Real.exp_pos _).le zero_le_one).trans
          (by simpa only [mul_one] using le_max_left 1 ν⁻¹)
      · have hle_sq : |x| ≤ x ^ 2 := by
          simpa only [mul_one, ← sq, sq_abs] using
            mul_le_mul_of_nonneg_left hx1.le (abs_nonneg x)
        have hlin : ν * x ^ 2 ≤ Real.exp (ν * x ^ 2) := by
          linarith [Real.add_one_le_exp (ν * x ^ 2)]
        rw [show -ν * x ^ 2 = -(ν * x ^ 2) by ring, Real.exp_neg]
        have hexp_pos : 0 ≤ (Real.exp (ν * x ^ 2))⁻¹ := inv_nonneg.mpr (Real.exp_pos _).le
        have hmul : |x| * (Real.exp (ν * x ^ 2))⁻¹ ≤ ν⁻¹ := by
          calc
            |x| * (Real.exp (ν * x ^ 2))⁻¹
                ≤ (ν⁻¹ * (ν * x ^ 2)) * (Real.exp (ν * x ^ 2))⁻¹ :=
                  mul_le_mul_of_nonneg_right (hle_sq.trans_eq (by field_simp [hν.ne'])) hexp_pos
            _ ≤ (ν⁻¹ * Real.exp (ν * x ^ 2)) * (Real.exp (ν * x ^ 2))⁻¹ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hν.le)) hexp_pos
            _ = ν⁻¹ := by field_simp [(Real.exp_pos (ν * x ^ 2)).ne']
        exact hmul.trans (le_max_right 1 ν⁻¹)
    rw [show -2 * ν * V₀ * x * Real.exp (-ν * x ^ 2) =
      -(2 * ν * V₀) * (x * Real.exp (-ν * x ^ 2)) by ring, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * ν * V₀), abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  exact (isPotentialV1_iff _).mpr
    ⟨(isBC1_iff _).mpr ⟨hdiff, hV_bc, hdV_bc⟩, exampleTwoPotential_pos ν hV₀⟩

/-- `exampleTwoPotential` satisfies `IsPotentialV2` (`V'(x) x ≤ 0`) whenever `0 ≤ ν` and
`0 ≤ V₀`. -/
theorem isPotentialV2_exampleTwoPotential {ν V₀ : ℝ} (hν : 0 ≤ ν) (hV₀ : 0 ≤ V₀) :
    IsPotentialV2 (exampleTwoPotential ν V₀) := by
  rw [isPotentialV2_iff]
  intro x
  rw [(hasDerivAt_exampleTwoPotential ν V₀ x).deriv,
    show (-2 * ν * V₀ * x * Real.exp (-ν * x ^ 2)) * x =
      -(2 * ν * V₀ * x ^ 2 * Real.exp (-ν * x ^ 2)) by ring]
  exact neg_nonpos.mpr (by positivity)

/-! ### Semilinear initial-data support and critical exponent -/

/-- Compactly supported initial data predicate: `u₀` and `u₁` vanish almost everywhere on
`|x| > R`. -/
def IsCompactlySupportedData (R : ℝ) (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) : Prop :=
  (∀ᵐ x : ℝ, R < |x| → TauCeti.h1ValueL u₀ x = 0) ∧ (∀ᵐ x : ℝ, R < |x| → u₁ x = 0)

theorem isCompactlySupportedData_def (R : ℝ) (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) :
    IsCompactlySupportedData R u₀ u₁ ↔
      (∀ᵐ x : ℝ, R < |x| → TauCeti.h1ValueL u₀ x = 0) ∧ (∀ᵐ x : ℝ, R < |x| → u₁ x = 0) :=
  Iff.rfl

@[simp, grind =]
theorem isCompactlySupportedData_iff (R : ℝ) (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) :
    IsCompactlySupportedData R u₀ u₁ ↔
      (∀ᵐ x : ℝ, R < |x| → TauCeti.h1ValueL u₀ x = 0) ∧ (∀ᵐ x : ℝ, R < |x| → u₁ x = 0) :=
  Iff.rfl

/-- Extract the support condition on `u₀` from `IsCompactlySupportedData`. -/
theorem IsCompactlySupportedData.h1ValueL_ae {R : ℝ}
    {u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (h : IsCompactlySupportedData R u₀ u₁) :
    ∀ᵐ x : ℝ, R < |x| → TauCeti.h1ValueL u₀ x = 0 := h.1

/-- Extract the support condition on `u₁` from `IsCompactlySupportedData`. -/
theorem IsCompactlySupportedData.u1_ae {R : ℝ}
    {u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (h : IsCompactlySupportedData R u₀ u₁) : ∀ᵐ x : ℝ, R < |x| → u₁ x = 0 := h.2

/-- Monotonicity of `IsCompactlySupportedData` under enlarging the radius `R`. -/
theorem IsCompactlySupportedData.mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    {u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (h : IsCompactlySupportedData R₁ u₀ u₁) : IsCompactlySupportedData R₂ u₀ u₁ :=
  ⟨h.1.mono fun _ hx hlt ↦ hx (lt_of_le_of_lt hR hlt),
    h.2.mono fun _ hx hlt ↦ hx (lt_of_le_of_lt hR hlt)⟩

/-- Zero initial data is compactly supported on any ball. -/
theorem isCompactlySupportedData_zero (R : ℝ) : IsCompactlySupportedData R 0 0 :=
  ⟨by filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx _
      rw [map_zero, hx, Pi.zero_apply],
   by filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx _
      rw [hx, Pi.zero_apply]⟩

/-- Sum of compactly supported initial data pairs is compactly supported. -/
theorem IsCompactlySupportedData.add {R : ℝ}
    {u₀₁ u₀₂ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {u₁₁ u₁₂ : Lp ℝ 2 (volume : Measure ℝ)}
    (h₁ : IsCompactlySupportedData R u₀₁ u₁₁) (h₂ : IsCompactlySupportedData R u₀₂ u₁₂) :
    IsCompactlySupportedData R (u₀₁ + u₀₂) (u₁₁ + u₁₂) :=
  ⟨by filter_upwards [h₁.1, h₂.1,
        Lp.coeFn_add (TauCeti.h1ValueL u₀₁) (TauCeti.h1ValueL u₀₂)] with x hx1 hx2 hadd hlt
      rw [map_add, hadd, Pi.add_apply, hx1 hlt, hx2 hlt, add_zero],
   by filter_upwards [h₁.2, h₂.2, Lp.coeFn_add u₁₁ u₁₂] with x hx1 hx2 hadd hlt
      rw [hadd, Pi.add_apply, hx1 hlt, hx2 hlt, add_zero]⟩

/-- Scalar multiple of compactly supported initial data is compactly supported. -/
theorem IsCompactlySupportedData.smul {R : ℝ} (c : ℝ)
    {u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    (h : IsCompactlySupportedData R u₀ u₁) : IsCompactlySupportedData R (c • u₀) (c • u₁) :=
  ⟨by filter_upwards [h.1, Lp.coeFn_smul c (TauCeti.h1ValueL u₀)] with x hx hsmul hlt
      rw [map_smul, hsmul, Pi.smul_apply, smul_eq_mul, hx hlt, mul_zero],
   by filter_upwards [h.2, Lp.coeFn_smul c u₁] with x hx hsmul hlt
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hx hlt, mul_zero]⟩

/-- Critical semilinear exponent `p*(β) = 5 + 2 β`. -/
def pStar (β : ℝ) : ℝ := 5 + 2 * β

theorem pStar_def (β : ℝ) : pStar β = 5 + 2 * β := (rfl)

/-- At `β = 2`, the critical exponent is `p*(2) = 9`. -/
@[simp, grind =]
theorem pStar_two : pStar 2 = 9 := by norm_num [pStar_def]


end Papers.arxiv_2302_08114
