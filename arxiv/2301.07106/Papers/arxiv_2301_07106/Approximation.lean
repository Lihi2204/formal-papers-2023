module

/- Source paper attribution (adapted work): Tristram de Piro, "Non Oscillatory Functions and A
Fourier Inversion Theorem for Some Functions of Very Moderate Decrease", arXiv:2301.07106
(https://arxiv.org/abs/2301.07106), Copyright © 2023 Tristram de Piro, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5);
this Lean 4 formalization is an AI-generated adaptation without endorsement by the author. -/


public import Papers.arxiv_2301_07106.Defs

import Papers.arxiv_2301_07106.HermiteQuintic
import Papers.arxiv_2301_07106.HermiteSeptic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Compactly Supported `C³` Approximating Sequences

This module constructs the explicit `C³` compactly supported approximating sequence
`approxSeq f` from Tristram de Piro's paper on non-oscillatory functions of very moderate
decrease and establishes its `O(m / |k|³)` Bochner--Fourier decay under `IsVeryModerateDecrease f`.

## Main declarations

* `approxSeq`, `approxSeq_isApproxSeq`, `approx1`: explicit `C³` compactly supported
  approximating sequence for `f ∈ C³(ℝ)` with bounded `f, f', f'', f'''` and `O(m / |k|³)` decay
  of its Bochner--Fourier transform under the repaired hypothesis `IsVeryModerateDecrease f`
  (repaired version of `\label{approx1}`).

## Source correspondence

* `main.tex` (`arXiv:2301.07106`):
  * `\label{approx1}`: `approxSeq`, `approxSeq_isApproxSeq`, `approx1` (repaired).

## Formalization Notes

* `\label{approx1}` (`main.tex`, lines 645--649): the `O(m / |k|³)`
  Fourier decay claim fails under the hypotheses of Definition `\label{approx}` alone (for `f = 1`),
  and holds once `IsVeryModerateDecrease f` is assumed.
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2301_07106

/-! ### Explicit `C³` compactly supported approximating sequence -/

private def approxRightTail (f : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  if x ≤ (m : ℝ) then f x else
    hermiteSeptic (m : ℝ) (f m) (iteratedDeriv 1 f m) (iteratedDeriv 2 f m)
      (iteratedDeriv 3 f m) x

/-- Explicit `C³` compactly supported approximating sequence for `f : ℝ → ℝ`: equal to `f` on
`[-m, m]`, glued via `hermiteSeptic` on `[-m - 1 / m, -m]` and `[m, m + 1 / m]`, and vanishing
outside `[-m - 1 / m, m + 1 / m]`. -/
def approxSeq (f : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  if x ≤ -(m : ℝ) then
    hermiteSeptic (m : ℝ) (f (-m)) (-iteratedDeriv 1 f (-m)) (iteratedDeriv 2 f (-m))
      (-iteratedDeriv 3 f (-m)) (-x)
  else approxRightTail f m x

private lemma hasDerivAt_comp_neg {g g' : ℝ → ℝ} {x : ℝ} (h : HasDerivAt g (g' (-x)) (-x)) :
    HasDerivAt (fun t : ℝ ↦ g (-t)) (-g' (-x)) x := by
  have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
  simpa [Function.comp_def] using h.comp x hneg

private lemma contDiff_three_hasDerivAt_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {k : ℕ} (hk : k ≤ 2) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hdiff : Differentiable ℝ (iteratedDeriv k f) :=
    hf.differentiable_iteratedDeriv k (by norm_cast; omega)
  rw [iteratedDeriv_succ]
  exact (hdiff x).hasDerivAt

private lemma approxRightTail_props {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {m : ℕ} (hm : 1 ≤ m) :
    ContDiff ℝ 3 (approxRightTail f m) ∧
      (∀ x ≤ (m : ℝ), approxRightTail f m x = f x) ∧
      (∀ x ≤ (m : ℝ), iteratedDeriv 1 (approxRightTail f m) x = iteratedDeriv 1 f x) ∧
      (∀ x ≤ (m : ℝ), iteratedDeriv 2 (approxRightTail f m) x = iteratedDeriv 2 f x) ∧
      (∀ x ≤ (m : ℝ), iteratedDeriv 3 (approxRightTail f m) x = iteratedDeriv 3 f x) ∧
      (∀ x ≥ (m : ℝ), approxRightTail f m x =
        hermiteSeptic (m : ℝ) (f m) (iteratedDeriv 1 f m) (iteratedDeriv 2 f m)
          (iteratedDeriv 3 f m) x) ∧
      (∀ x ≥ (m : ℝ), iteratedDeriv 3 (approxRightTail f m) x =
        iteratedDeriv 3 (hermiteSeptic (m : ℝ) (f m) (iteratedDeriv 1 f m) (iteratedDeriv 2 f m)
          (iteratedDeriv 3 f m)) x) := by
  let hR := hermiteSeptic (m : ℝ) (f m) (iteratedDeriv 1 f m) (iteratedDeriv 2 f m)
    (iteratedDeriv 3 f m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨hR_cd, hR0, hR1, hR2, hR3, _, _, _, _, _, _, _⟩ :=
    differentialequation hm1 (f m) (iteratedDeriv 1 f m) (iteratedDeriv 2 f m) (iteratedDeriv 3 f m)
  have hR_deriv : ∀ k ≤ 2, ∀ x : ℝ,
      HasDerivAt (iteratedDeriv k hR) (iteratedDeriv (k + 1) hR x) x :=
    fun k hk x ↦ contDiff_three_hasDerivAt_iteratedDeriv hR_cd hk x
  have h_glued := contDiff_three_ite_le
    (u := f) (v := hR)
    (u₁ := iteratedDeriv 1 f) (v₁ := iteratedDeriv 1 hR)
    (u₂ := iteratedDeriv 2 f) (v₂ := iteratedDeriv 2 hR)
    (u₃ := iteratedDeriv 3 f) (v₃ := iteratedDeriv 3 hR)
    (b := (m : ℝ))
    hR0.symm hR1.symm hR2.symm hR3.symm
    (fun x _ ↦ by simpa using contDiff_three_hasDerivAt_iteratedDeriv hf (k := 0) (by omega) x)
    (fun x _ ↦ by simpa using hR_deriv 0 (by omega) x)
    (fun x _ ↦ contDiff_three_hasDerivAt_iteratedDeriv hf (by omega) x)
    (fun x _ ↦ hR_deriv 1 (by omega) x)
    (fun x _ ↦ contDiff_three_hasDerivAt_iteratedDeriv hf (by omega) x)
    (fun x _ ↦ hR_deriv 2 (by omega) x)
    (hf.continuous_iteratedDeriv 3 (by norm_num)).continuousOn
    (hR_cd.continuous_iteratedDeriv 3 (by norm_num)).continuousOn
  rcases h_glued with ⟨hcd, hd1, hd2, hd3⟩
  have hdef : approxRightTail f m = fun t : ℝ ↦ if t ≤ (m : ℝ) then f t else hR t := rfl
  rw [← hdef] at hcd hd1 hd2 hd3
  refine ⟨hcd, fun x hx ↦ ite_eq_left hx, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [iteratedDeriv_eq_iterate, hd1]; dsimp only; exact ite_eq_left hx
  · rw [iteratedDeriv_eq_iterate, hd2]; dsimp only; exact ite_eq_left hx
  · rw [iteratedDeriv_eq_iterate, hd3]; dsimp only; exact ite_eq_left hx
  · rcases hx.eq_or_lt with rfl | hx_lt
    · rw [approxRightTail, ite_eq_left le_rfl, hR0]
    · rw [approxRightTail, ite_eq_right (not_le.mpr hx_lt)]
  · rw [iteratedDeriv_eq_iterate, hd3]; dsimp only
    rcases hx.eq_or_lt with rfl | hx_lt
    · rw [ite_eq_left le_rfl, hR3]
    · rw [ite_eq_right (not_le.mpr hx_lt)]

private lemma approxSeq_props {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {m : ℕ} (hm : 1 ≤ m) :
    ContDiff ℝ 3 (approxSeq f m) ∧
      (∀ x ∈ Set.Icc (-(m : ℝ)) m, approxSeq f m x = f x) ∧
      (∀ x : ℝ, (m : ℝ) + 1 / (m : ℝ) ≤ |x| → approxSeq f m x = 0) ∧
      (∀ x ∈ Set.Ioo (-(m : ℝ)) m, iteratedDeriv 3 (approxSeq f m) x = iteratedDeriv 3 f x) ∧
      (∀ x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1 / (m : ℝ)),
        iteratedDeriv 3 (approxSeq f m) x =
          iteratedDeriv 3 (hermiteSeptic (m : ℝ) (f m) (iteratedDeriv 1 f m)
            (iteratedDeriv 2 f m) (iteratedDeriv 3 f m)) x) ∧
      (∀ x ∈ Set.Icc (-(m : ℝ) - 1 / (m : ℝ)) (-(m : ℝ)),
        iteratedDeriv 3 (approxSeq f m) x =
          -(iteratedDeriv 3 (hermiteSeptic (m : ℝ) (f (-m)) (-iteratedDeriv 1 f (-m))
            (iteratedDeriv 2 f (-m)) (-iteratedDeriv 3 f (-m))) (-x))) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let hL := hermiteSeptic (m : ℝ) (f (-m)) (-iteratedDeriv 1 f (-m)) (iteratedDeriv 2 f (-m))
    (-iteratedDeriv 3 f (-m))
  let hR := hermiteSeptic (m : ℝ) (f m) (iteratedDeriv 1 f m) (iteratedDeriv 2 f m)
    (iteratedDeriv 3 f m)
  obtain ⟨hL_cd, hL0, hL1, hL2, hL3, hL_van, _, _, _, _, _, _⟩ :=
    differentialequation hm1 (f (-m)) (-iteratedDeriv 1 f (-m)) (iteratedDeriv 2 f (-m))
      (-iteratedDeriv 3 f (-m))
  obtain ⟨_, _, _, _, _, hR_van, _, _, _, _, _, _⟩ :=
    differentialequation hm1 (f m) (iteratedDeriv 1 f m) (iteratedDeriv 2 f m) (iteratedDeriv 3 f m)
  obtain ⟨hRT_cd, hRT0, hRT1, hRT2, hRT3, hRT_ge, hRT_d3⟩ := approxRightTail_props hf hm
  have hnm_le : -(m : ℝ) ≤ (m : ℝ) := by linarith
  have h_glued := contDiff_three_ite_le
    (u := fun x : ℝ ↦ hL (-x)) (v := approxRightTail f m)
    (u₁ := fun x : ℝ ↦ -(iteratedDeriv 1 hL (-x))) (v₁ := iteratedDeriv 1 (approxRightTail f m))
    (u₂ := fun x : ℝ ↦ iteratedDeriv 2 hL (-x)) (v₂ := iteratedDeriv 2 (approxRightTail f m))
    (u₃ := fun x : ℝ ↦ -(iteratedDeriv 3 hL (-x))) (v₃ := iteratedDeriv 3 (approxRightTail f m))
    (b := -(m : ℝ))
    (by dsimp [hL]; simp only [neg_neg]; rw [hL0, hRT0 _ hnm_le])
    (by dsimp [hL]; simp only [neg_neg]; rw [hL1, hRT1 _ hnm_le, neg_neg])
    (by dsimp [hL]; simp only [neg_neg]; rw [hL2, hRT2 _ hnm_le])
    (by dsimp [hL]; simp only [neg_neg]; rw [hL3, hRT3 _ hnm_le, neg_neg])
    (fun x _ ↦ by
      have hd := contDiff_three_hasDerivAt_iteratedDeriv hL_cd (k := 0) (by omega) (-x)
      rw [iteratedDeriv_zero] at hd
      exact hasDerivAt_comp_neg hd)
    (fun x _ ↦ by
      have hd := contDiff_three_hasDerivAt_iteratedDeriv hRT_cd (k := 0) (by omega) x
      rwa [iteratedDeriv_zero] at hd)
    (fun x _ ↦ by
      have hd := (hasDerivAt_comp_neg
        (contDiff_three_hasDerivAt_iteratedDeriv hL_cd (k := 1) (by omega) (-x))).neg
      rw [neg_neg] at hd
      exact hd)
    (fun x _ ↦ contDiff_three_hasDerivAt_iteratedDeriv hRT_cd (by omega) x)
    (fun x _ ↦
      hasDerivAt_comp_neg (contDiff_three_hasDerivAt_iteratedDeriv hL_cd (by omega) (-x)))
    (fun x _ ↦ contDiff_three_hasDerivAt_iteratedDeriv hRT_cd (by omega) x)
    ((hL_cd.continuous_iteratedDeriv 3 (by norm_num)).comp continuous_neg).neg.continuousOn
    (hRT_cd.continuous_iteratedDeriv 3 (by norm_num)).continuousOn
  rcases h_glued with ⟨hcd, _, _, hd3⟩
  have hdef : approxSeq f m =
      fun x : ℝ ↦ if x ≤ -(m : ℝ) then hL (-x) else approxRightTail f m x := rfl
  rw [← hdef] at hcd hd3
  refine ⟨hcd, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx.1.eq_or_lt with rfl | hx_gt
    · rw [approxSeq, ite_eq_left le_rfl]; simpa [hL] using hL0
    · rw [approxSeq, ite_eq_right (not_le.mpr hx_gt)]
      exact hRT0 _ hx.2
  · intro x hx
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx
      have hgt : -(m : ℝ) < x := by linarith
      have hm_le : (m : ℝ) ≤ x := by linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]
      rw [approxSeq, ite_eq_right (not_le.mpr hgt), hRT_ge x hm_le]
      exact hR_van x hx
    · rw [abs_of_nonpos hx0] at hx
      have hle : x ≤ -(m : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]
      rw [approxSeq, ite_eq_left hle]
      exact hL_van (-x) hx
  · intro x hx
    rw [iteratedDeriv_eq_iterate, hd3]; dsimp only
    rw [ite_eq_right (not_le.mpr hx.1)]
    exact hRT3 x hx.2.le
  · intro x hx
    rw [iteratedDeriv_eq_iterate, hd3]; dsimp only
    rw [ite_eq_right (not_le.mpr (by linarith [hx.1]))]
    exact hRT_d3 x hx.1
  · intro x hx
    rw [iteratedDeriv_eq_iterate, hd3]; dsimp only
    rw [ite_eq_left hx.2]

/-- Uniform pointwise bound on `approxSeq f m` in terms of uniform bounds on `f, f', f'', f'''`. -/
theorem approxSeq_abs_le {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {B₀ B₁ B₂ B₃ : ℝ}
    (hB₀ : ∀ x : ℝ, |f x| ≤ B₀)
    (hB₁ : ∀ x : ℝ, |iteratedDeriv 1 f x| ≤ B₁)
    (hB₂ : ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ B₂)
    (hB₃ : ∀ x : ℝ, |iteratedDeriv 3 f x| ≤ B₃)
    {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    |approxSeq f m x| ≤
      35 * max 0 B₀ + 15 * max 0 B₁ + (5 / 2) * max 0 B₂ + (1 / 6) * max 0 B₃ + 1 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hB₀' : ∀ t : ℝ, |f t| ≤ max 0 B₀ := fun t ↦ (hB₀ t).trans (le_max_right _ _)
  have hB₁' : ∀ t : ℝ, |iteratedDeriv 1 f t| ≤ max 0 B₁ := fun t ↦ (hB₁ t).trans (le_max_right _ _)
  have hB₂' : ∀ t : ℝ, |iteratedDeriv 2 f t| ≤ max 0 B₂ := fun t ↦ (hB₂ t).trans (le_max_right _ _)
  have hB₃' : ∀ t : ℝ, |iteratedDeriv 3 f t| ≤ max 0 B₃ := fun t ↦ (hB₃ t).trans (le_max_right _ _)
  have hK₀ : 0 ≤ max 0 B₀ := le_max_left _ _
  have hK₁ : 0 ≤ max 0 B₁ := le_max_left _ _
  have hK₂ : 0 ≤ max 0 B₂ := le_max_left _ _
  have hK₃ : 0 ≤ max 0 B₃ := le_max_left _ _
  by_cases hmid : x ∈ Set.Icc (-(m : ℝ)) (m : ℝ)
  · rw [(approxSeq_props hf hm).2.1 x hmid]
    have hx := hB₀' x
    linarith
  · by_cases hout : (m : ℝ) + 1 / (m : ℝ) ≤ |x|
    · rw [(approxSeq_props hf hm).2.2.1 x hout, abs_zero]
      positivity
    · push Not at hout
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmid
      rcases hmid with hx_lt | hx_gt
      · have hL : -(m : ℝ) - 1 / (m : ℝ) < x := by
          have : -(m : ℝ) - 1 / (m : ℝ) < x := by
            by_cases hx0 : x ≤ 0
            · rw [abs_of_nonpos hx0] at hout; linarith
            · linarith
          exact this
        have h1 : -x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) :=
          ⟨by linarith, by linarith [div_le_one_of_le₀ hm1 hm_pos.le]⟩
        have h_tail : approxSeq f m x =
            hermiteSeptic (m : ℝ) (f (-m)) (-iteratedDeriv 1 f (-m)) (iteratedDeriv 2 f (-m))
              (-iteratedDeriv 3 f (-m)) (-x) := by
          rw [approxSeq, ite_eq_left hx_lt.le]
        rw [h_tail]
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hsup, _⟩ :=
          differentialequation hm1 (f (-m)) (-iteratedDeriv 1 f (-m)) (iteratedDeriv 2 f (-m))
            (-iteratedDeriv 3 f (-m))
        calc
          |hermiteSeptic (m : ℝ) (f (-m)) (-iteratedDeriv 1 f (-m)) (iteratedDeriv 2 f (-m))
              (-iteratedDeriv 3 f (-m)) (-x)|
              ≤ 35 * |f (-m)| + 15 * |-iteratedDeriv 1 f (-m)| +
                (5 / 2) * |iteratedDeriv 2 f (-m)| + (1 / 6) * |-iteratedDeriv 3 f (-m)| :=
              hsup (-x) h1
          _ = 35 * |f (-m)| + 15 * |iteratedDeriv 1 f (-m)| +
                (5 / 2) * |iteratedDeriv 2 f (-m)| + (1 / 6) * |iteratedDeriv 3 f (-m)| := by
            simp only [abs_neg]
          _ ≤ 35 * max 0 B₀ + 15 * max 0 B₁ + (5 / 2) * max 0 B₂ + (1 / 6) * max 0 B₃ + 1 := by
            have := hB₀' (-m); have := hB₁' (-m); have := hB₂' (-m); have := hB₃' (-m)
            linarith
      · have hgt : -(m : ℝ) < x := by linarith
        have hR : x < (m : ℝ) + 1 / (m : ℝ) := lt_of_le_of_lt (le_abs_self x) hout
        have h1 : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) :=
          ⟨hx_gt.le, by linarith [div_le_one_of_le₀ hm1 hm_pos.le]⟩
        have h_tail : approxSeq f m x =
            hermiteSeptic (m : ℝ) (f m) (iteratedDeriv 1 f m) (iteratedDeriv 2 f m)
              (iteratedDeriv 3 f m) x := by
          rw [approxSeq, ite_eq_right (not_le.mpr hgt),
            (approxRightTail_props hf hm).2.2.2.2.2.1 x hx_gt.le]
        rw [h_tail]
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hsup, _⟩ :=
          differentialequation hm1 (f m) (iteratedDeriv 1 f m) (iteratedDeriv 2 f m)
            (iteratedDeriv 3 f m)
        calc
          |hermiteSeptic (m : ℝ) (f m) (iteratedDeriv 1 f m) (iteratedDeriv 2 f m)
              (iteratedDeriv 3 f m) x|
              ≤ 35 * |f m| + 15 * |iteratedDeriv 1 f m| + (5 / 2) * |iteratedDeriv 2 f m| +
                (1 / 6) * |iteratedDeriv 3 f m| := hsup x h1
          _ ≤ 35 * max 0 B₀ + 15 * max 0 B₁ + (5 / 2) * max 0 B₂ + (1 / 6) * max 0 B₃ + 1 := by
            have := hB₀' m; have := hB₁' m; have := hB₂' m; have := hB₃' m
            linarith

/-- The sequence `approxSeq f` satisfies the repaired approximating-sequence requirements
`IsApproxSeq f (approxSeq f)` whenever `f ∈ C³(ℝ)` has bounded `f, f', f'', f'''`. -/
theorem approxSeq_isApproxSeq {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hf0 : ∃ B₀ : ℝ, ∀ x : ℝ, |f x| ≤ B₀)
    (hf1 : ∃ B₁ : ℝ, ∀ x : ℝ, |iteratedDeriv 1 f x| ≤ B₁)
    (hf2 : ∃ B₂ : ℝ, ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ B₂)
    (hf3 : ∃ B₃ : ℝ, ∀ x : ℝ, |iteratedDeriv 3 f x| ≤ B₃) :
    IsApproxSeq f (approxSeq f) := by
  obtain ⟨B₀, hB₀⟩ := hf0
  obtain ⟨B₁, hB₁⟩ := hf1
  obtain ⟨B₂, hB₂⟩ := hf2
  obtain ⟨B₃, hB₃⟩ := hf3
  let M : ℝ := 35 * max 0 B₀ + 15 * max 0 B₁ + (5 / 2) * max 0 B₂ + (1 / 6) * max 0 B₃
  have hM_pos : 0 < M + 1 := by
    have : 0 ≤ M := by dsimp [M]; positivity
    linarith
  refine ⟨fun m hm ↦ (approxSeq_props hf hm).1.of_le (by norm_num),
    fun m hm x hx ↦ (approxSeq_props hf hm).2.1 x hx,
    ⟨1, zero_lt_one, fun m hm x hx ↦ ?_⟩,
    ⟨M + 1, hM_pos, M + 1, hM_pos, fun m hm ↦ ?_⟩⟩
  · rw [(approxSeq_props hf hm).2.2.1 x hx.le, abs_zero]
    positivity
  · have hcont_m : Continuous (approxSeq f m) := (approxSeq_props hf hm).1.continuous
    have hbd_all : ∀ x : ℝ, |approxSeq f m x| ≤ M + 1 :=
      approxSeq_abs_le hf hB₀ hB₁ hB₂ hB₃ hm
    constructor
    · have hle_L : -(m : ℝ) - 1 / (m : ℝ) ≤ -(m : ℝ) := by
        linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]
      have hint_L : IntervalIntegrable (fun x : ℝ ↦ |approxSeq f m x|) volume
          (-(m : ℝ) - 1 / (m : ℝ)) (-(m : ℝ)) :=
        hcont_m.abs.intervalIntegrable _ _
      have hint_c : IntervalIntegrable (fun _ : ℝ ↦ M + 1) volume
          (-(m : ℝ) - 1 / (m : ℝ)) (-(m : ℝ)) := intervalIntegrable_const
      calc
        ∫ x in (-(m : ℝ) - 1 / (m : ℝ))..(-(m : ℝ)), |approxSeq f m x|
            ≤ ∫ _ in (-(m : ℝ) - 1 / (m : ℝ))..(-(m : ℝ)), (M + 1) :=
          intervalIntegral.integral_mono_on hle_L hint_L hint_c fun x _ ↦ hbd_all x
        _ = (-(m : ℝ) - (-(m : ℝ) - 1 / (m : ℝ))) • (M + 1) :=
          intervalIntegral.integral_const (M + 1)
        _ = (M + 1) / (m : ℝ) := by rw [smul_eq_mul]; ring
    · have hle_R : (m : ℝ) ≤ (m : ℝ) + 1 / (m : ℝ) := by
        linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]
      have hint_R : IntervalIntegrable (fun x : ℝ ↦ |approxSeq f m x|) volume
          (m : ℝ) ((m : ℝ) + 1 / (m : ℝ)) :=
        hcont_m.abs.intervalIntegrable _ _
      have hint_c : IntervalIntegrable (fun _ : ℝ ↦ M + 1) volume
          (m : ℝ) ((m : ℝ) + 1 / (m : ℝ)) := intervalIntegrable_const
      calc
        ∫ x in (m : ℝ)..((m : ℝ) + 1 / (m : ℝ)), |approxSeq f m x|
            ≤ ∫ _ in (m : ℝ)..((m : ℝ) + 1 / (m : ℝ)), (M + 1) :=
          intervalIntegral.integral_mono_on hle_R hint_R hint_c fun x _ ↦ hbd_all x
        _ = (((m : ℝ) + 1 / (m : ℝ)) - (m : ℝ)) • (M + 1) := intervalIntegral.integral_const (M + 1)
        _ = (M + 1) / (m : ℝ) := by rw [smul_eq_mul]; ring

private lemma intervalIntegral_exp_neg_mul_I_mul_deriv_eq_of_eq_zero {h h' : ℝ → ℝ} {R k : ℝ}
    (hderiv : ∀ x ∈ Set.uIcc (-R) R, HasDerivAt h (h' x) x)
    (hh' : Continuous h') (hL : h (-R) = 0) (hR : h R = 0) :
    ∫ x in (-R)..R, Complex.exp (-(x * k : ℂ) * Complex.I) * (h' x : ℂ) =
      (k : ℂ) * Complex.I *
        ∫ x in (-R)..R, Complex.exp (-(x * k : ℂ) * Complex.I) * (h x : ℂ) := by
  let u : ℝ → ℂ := fun y ↦ (h y : ℂ)
  let u' : ℝ → ℂ := fun y ↦ (h' y : ℂ)
  let v : ℝ → ℂ := fun y ↦ Complex.exp (-(y * k : ℂ) * Complex.I)
  let v' : ℝ → ℂ := fun y ↦ (-(k : ℂ) * Complex.I) * Complex.exp (-(y * k : ℂ) * Complex.I)
  have hu : ∀ y ∈ Set.uIcc (-R) R, HasDerivAt u (u' y) y := fun y hy ↦
    (hderiv y hy).ofReal_comp
  have hv : ∀ y ∈ Set.uIcc (-R) R, HasDerivAt v (v' y) y := by
    intro y _
    have h1 : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) * (k : ℂ)) * Complex.I)
        (-(1 : ℂ) * (k : ℂ) * Complex.I) y := by
      have hid := Complex.ofRealCLM.hasDerivAt (x := y)
      simpa [Complex.ofRealCLM_apply] using ((hid.mul_const (k : ℂ)).neg).mul_const Complex.I
    convert h1.cexp using 1
    dsimp [v']
    ring
  have hu'_int : IntervalIntegrable u' volume (-R) R :=
    (Complex.continuous_ofReal.comp hh').intervalIntegrable (-R) R
  have hv'_int : IntervalIntegrable v' volume (-R) R :=
    (by fun_prop : Continuous v').intervalIntegrable (-R) R
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have hcomm1 : ∫ y in (-R)..R, v y * u' y = ∫ y in (-R)..R, u' y * v y :=
    intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
  have huv_eq : ∫ y in (-R)..R, u y * v' y =
      (-(k : ℂ) * Complex.I) * ∫ y in (-R)..R, v y * u y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp [u, v, v']
    ring
  have hu_end : u R * v R - u (-R) * v (-R) = 0 := by
    simp [u, hR, hL]
  rw [hcomm1]
  have h1 : ∫ y in (-R)..R, u y * v' y =
      u R * v R - u (-R) * v (-R) - ∫ y in (-R)..R, u' y * v y := hibp
  rw [huv_eq, hu_end, zero_sub] at h1
  linear_combination h1

/-- **Lemma `approx1` (repaired)**: for `f ∈ C³(ℝ)` of very moderate decrease with bounded
`f, f', f'', f'''`, `approxSeq f` is an approximating sequence satisfying
`‖bochnerFourier (approxSeq f m) k‖ ≤ C * m / |k| ^ 3` for all `m ≥ 1` and `k ≠ 0`
(and in particular for sufficiently large `m` and `|k| > 1`). -/
theorem approx1 {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hf_vmd : IsVeryModerateDecrease f)
    (hf0 : ∃ B₀ : ℝ, ∀ x : ℝ, |f x| ≤ B₀)
    (hf1 : ∃ B₁ : ℝ, ∀ x : ℝ, |iteratedDeriv 1 f x| ≤ B₁)
    (hf2 : ∃ B₂ : ℝ, ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ B₂)
    (hf3 : ∃ B₃ : ℝ, ∀ x : ℝ, |iteratedDeriv 3 f x| ≤ B₃) :
    IsApproxSeq f (approxSeq f) ∧
      ∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∀ k : ℝ, k ≠ 0 →
        ‖MeasureTheory.bochnerFourier (fun x ↦ (approxSeq f m x : ℂ)) k‖ ≤
          C * (m : ℝ) / |k| ^ 3 := by
  have hseq := approxSeq_isApproxSeq hf hf0 hf1 hf2 hf3
  refine ⟨hseq, ?_⟩
  obtain ⟨C₀, hC₀, hbound⟩ := hf_vmd.exists_bound
  obtain ⟨B₀, hB₀⟩ := hf0
  obtain ⟨B₁, hB₁⟩ := hf1
  obtain ⟨B₂, hB₂⟩ := hf2
  obtain ⟨B₃, hB₃⟩ := hf3
  let K₀ : ℝ := max (max 0 B₀) C₀
  let K₁ : ℝ := max 0 B₁
  let K₂ : ℝ := max 0 B₂
  let K₃ : ℝ := max 0 B₃
  have hK₀_nn : 0 ≤ K₀ := (le_max_left 0 B₀).trans (le_max_left _ _)
  have hK₁_nn : 0 ≤ K₁ := le_max_left 0 B₁
  have hK₂_nn : 0 ≤ K₂ := le_max_left 0 B₂
  have hK₃_nn : 0 ≤ K₃ := le_max_left 0 B₃
  let c₀ : ℝ := (2 * Real.pi) ^ (-(1 / 2 : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  let M_tot : ℝ := 2 * (18480 * K₀ + 9600 * K₁ + 2040 * K₂ + 192 * K₃) + 2 * K₃ + 1
  have hM_tot_pos : 0 < M_tot := by positivity
  refine ⟨c₀ * M_tot, by positivity, fun m hm k hk ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  let R : ℝ := (m : ℝ) + 1 / (m : ℝ)
  have hR_pos : 0 < R := by positivity
  obtain ⟨hcd, _, hvanish, hd3_mid, hd3_R, hd3_L⟩ := approxSeq_props hf hm
  let g := approxSeq f m
  have hsupp_g : ∀ x : ℝ, R ≤ |x| → g x = 0 := hvanish
  have hsupp_deriv : ∀ j ≤ 2, ∀ x : ℝ, R < |x| → iteratedDeriv j g x = 0 := by
    intro j hj x hx
    have h_zero : g =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
      exact hvanish y hy.le
    rw [h_zero.iteratedDeriv_eq]
    simp
  have hzero_end : ∀ j ≤ 2, iteratedDeriv j g (-R) = 0 ∧ iteratedDeriv j g R = 0 := by
    intro j hj
    have hcont_j : Continuous (iteratedDeriv j g) :=
      hcd.continuous_iteratedDeriv j (by norm_cast; omega)
    have hinv_tend : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    constructor
    · have htend : Tendsto (fun n : ℕ ↦ iteratedDeriv j g (-R - 1 / ((n + 1 : ℕ) : ℝ)))
          atTop (𝓝 (iteratedDeriv j g (-R))) := by
        refine hcont_j.continuousAt.tendsto.comp ?_
        simpa using tendsto_const_nhds.sub hinv_tend
      have hev : (fun n : ℕ ↦ iteratedDeriv j g (-R - 1 / ((n + 1 : ℕ) : ℝ))) = 0 :=
        funext fun n ↦ by
          refine hsupp_deriv j hj _ ?_
          have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
          have hneg : -R - 1 / ((n + 1 : ℕ) : ℝ) < 0 := by linarith
          rw [abs_of_neg hneg]
          linarith
      rw [hev] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
    · have htend : Tendsto (fun n : ℕ ↦ iteratedDeriv j g (R + 1 / ((n + 1 : ℕ) : ℝ)))
          atTop (𝓝 (iteratedDeriv j g R)) := by
        refine hcont_j.continuousAt.tendsto.comp ?_
        simpa using tendsto_const_nhds.add hinv_tend
      have hev : (fun n : ℕ ↦ iteratedDeriv j g (R + 1 / ((n + 1 : ℕ) : ℝ))) = 0 :=
        funext fun n ↦ by
          refine hsupp_deriv j hj _ ?_
          have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
          have hpos' : 0 < R + 1 / ((n + 1 : ℕ) : ℝ) := by linarith
          rw [abs_of_pos hpos']
          linarith
      rw [hev] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
  have hboch_eq : MeasureTheory.bochnerFourier (fun x ↦ (g x : ℂ)) k =
      c₀ • ∫ x in (-R)..R, Complex.exp (-(x * k : ℂ) * Complex.I) * (g x : ℂ) := by
    rw [MeasureTheory.bochnerFourier_def, Module.finrank_self]
    congr 1
    · dsimp [c₀]; norm_num
    · have hint_g :
          Integrable (fun x : ℝ ↦ Complex.exp (-(x * k : ℂ) * Complex.I) * (g x : ℂ)) := by
        refine (IsApproxSeq.integrable_ofReal_complex hseq hm).bdd_mul (c := 1)
          (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x ↦ ?_)
        rw [show -(x * k : ℂ) * Complex.I = (((-(x * k) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
        exact (Complex.norm_exp_ofReal_mul_I _).le
      have hcomm : (∫ x : ℝ, Complex.exp (-(⟪x, k⟫_ℝ : ℂ) * Complex.I) • (g x : ℂ)) =
          ∫ x : ℝ, Complex.exp (-(x * k : ℂ) * Complex.I) * (g x : ℂ) := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp [RCLike.inner_apply, smul_eq_mul, mul_comm]
      rw [hcomm, ← integral_add_compl (measurableSet_Ioc (a := -R) (b := R)) hint_g]
      have hcompl_zero : ∫ x in (Set.Ioc (-R) R)ᶜ,
          Complex.exp (-(x * k : ℂ) * Complex.I) * (g x : ℂ) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        have hle : R ≤ |x| := by
          rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
          rcases hx with hx | hx
          · exact le_trans (by linarith) (neg_le_abs x)
          · exact le_trans hx.le (le_abs_self x)
        simp [hsupp_g x hle]
      rw [hcompl_zero, add_zero, intervalIntegral.integral_of_le (by linarith)]
  have hibp1 := intervalIntegral_exp_neg_mul_I_mul_deriv_eq_of_eq_zero
    (h := g) (h' := iteratedDeriv 1 g) (R := R) (k := k)
    (fun x _ ↦ by simpa using contDiff_three_hasDerivAt_iteratedDeriv hcd (k := 0) (by omega) x)
    (hcd.continuous_iteratedDeriv 1 (by norm_num))
    (hzero_end 0 (by omega)).1 (hzero_end 0 (by omega)).2
  have hibp2 := intervalIntegral_exp_neg_mul_I_mul_deriv_eq_of_eq_zero
    (h := iteratedDeriv 1 g) (h' := iteratedDeriv 2 g) (R := R) (k := k)
    (fun x _ ↦ contDiff_three_hasDerivAt_iteratedDeriv hcd (by omega) x)
    (hcd.continuous_iteratedDeriv 2 (by norm_num))
    (hzero_end 1 (by omega)).1 (hzero_end 1 (by omega)).2
  have hibp3 := intervalIntegral_exp_neg_mul_I_mul_deriv_eq_of_eq_zero
    (h := iteratedDeriv 2 g) (h' := iteratedDeriv 3 g) (R := R) (k := k)
    (fun x _ ↦ contDiff_three_hasDerivAt_iteratedDeriv hcd (by omega) x)
    (hcd.continuous_iteratedDeriv 3 (by norm_num))
    (hzero_end 2 (by omega)).1 (hzero_end 2 (by omega)).2
  have h3_eq : ∫ x in (-R)..R,
        Complex.exp (-(x * k : ℂ) * Complex.I) * ((iteratedDeriv 3 g x : ℝ) : ℂ) =
      ((k : ℂ) * Complex.I) ^ 3 *
        ∫ x in (-R)..R, Complex.exp (-(x * k : ℂ) * Complex.I) * (g x : ℂ) := by
    rw [hibp3, hibp2, hibp1]
    ring
  have hnorm_I : ‖((k : ℂ) * Complex.I) ^ 3‖ = |k| ^ 3 := by
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have hnorm_g : |k| ^ 3 * ‖∫ x in (-R)..R, Complex.exp (-(x * k : ℂ) * Complex.I) * (g x : ℂ)‖ ≤
      ∫ x in (-R)..R, |iteratedDeriv 3 g x| := by
    rw [← hnorm_I, ← norm_mul, ← h3_eq]
    have hbd := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := -R) (b := R)
      (f := fun x : ℝ ↦
        Complex.exp (-(x * k : ℂ) * Complex.I) * ((iteratedDeriv 3 g x : ℝ) : ℂ))
      (by linarith)
    refine hbd.trans_eq ?_
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hne : ‖Complex.exp (-(x * k : ℂ) * Complex.I)‖ = 1 := by
      rw [show -(x * k : ℂ) * Complex.I = (((-(x * k) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hne, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hint_g3 : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ ↦ |iteratedDeriv 3 g x|) volume a b :=
    fun a b ↦ (hcd.continuous_iteratedDeriv 3 (by norm_num)).abs.intervalIntegrable a b
  have hsplit_g3 : ∫ x in (-R)..R, |iteratedDeriv 3 g x| =
      (∫ x in (-R)..(-(m : ℝ)), |iteratedDeriv 3 g x|) +
        (∫ x in (-(m : ℝ))..(m : ℝ), |iteratedDeriv 3 g x|) +
        (∫ x in (m : ℝ)..R, |iteratedDeriv 3 g x|) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_g3 (-R) (-(m : ℝ))) (hint_g3 (-(m : ℝ)) (m : ℝ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_g3 (-R) (m : ℝ)) (hint_g3 (m : ℝ) R)
    rw [← h1] at h2
    exact h2.symm
  have hfm_bd : (m : ℝ) ^ 2 * |f m| ≤ K₀ * (m : ℝ) ∧
      (m : ℝ) ^ 2 * |f (-m)| ≤ K₀ * (m : ℝ) := by
    rcases eq_or_lt_of_le hm with rfl | hm_gt
    · have h1 : |f 1| ≤ K₀ := (hB₀ 1).trans ((le_max_right 0 B₀).trans (le_max_left _ _))
      have h2 : |f (-1)| ≤ K₀ := (hB₀ (-1)).trans ((le_max_right 0 B₀).trans (le_max_left _ _))
      simpa using ⟨h1, h2⟩
    · have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm_gt
      have h1_abs : 1 < |(m : ℝ)| := by rwa [abs_of_pos hm_pos]
      have h2_abs : 1 < |-(m : ℝ)| := by rwa [abs_neg, abs_of_pos hm_pos]
      have hf1_le : |f m| ≤ K₀ / (m : ℝ) := by
        calc |f m| ≤ C₀ / |(m : ℝ)| := hbound m h1_abs
          _ = C₀ / (m : ℝ) := by rw [abs_of_pos hm_pos]
          _ ≤ K₀ / (m : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hm_pos.le
      have hf2_le : |f (-m)| ≤ K₀ / (m : ℝ) := by
        calc |f (-m)| ≤ C₀ / |-(m : ℝ)| := hbound (-m) h2_abs
          _ = C₀ / (m : ℝ) := by rw [abs_neg, abs_of_pos hm_pos]
          _ ≤ K₀ / (m : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hm_pos.le
      constructor
      · calc (m : ℝ) ^ 2 * |f m| ≤ (m : ℝ) ^ 2 * (K₀ / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hf1_le (sq_nonneg _)
          _ = K₀ * (m : ℝ) := by field_simp [hm_ne]
      · calc (m : ℝ) ^ 2 * |f (-m)| ≤ (m : ℝ) ^ 2 * (K₀ / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hf2_le (sq_nonneg _)
          _ = K₀ * (m : ℝ) := by field_simp [hm_ne]
  have hbd_R_int : ∫ x in (m : ℝ)..R, |iteratedDeriv 3 g x| ≤
      (18480 * K₀ + 9600 * K₁ + 2040 * K₂ + 192 * K₃) * (m : ℝ) := by
    have hcongr : ∫ x in (m : ℝ)..R, |iteratedDeriv 3 g x| =
        ∫ x in (m : ℝ)..((m : ℝ) + 1 / (m : ℝ)),
          |iteratedDeriv 3 (hermiteSeptic (m : ℝ) (f m) (iteratedDeriv 1 f m)
            (iteratedDeriv 2 f m) (iteratedDeriv 3 f m)) x| := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by dsimp [R]; linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity])] at hx
      rw [hd3_R x hx]
    rw [hcongr]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hL1⟩ :=
      differentialequation hm1 (f m) (iteratedDeriv 1 f m) (iteratedDeriv 2 f m)
        (iteratedDeriv 3 f m)
    refine hL1.trans ?_
    have h1 : (m : ℝ) ^ 2 * |f m| ≤ K₀ * (m : ℝ) := hfm_bd.1
    have h2 : (m : ℝ) * |iteratedDeriv 1 f m| ≤ K₁ * (m : ℝ) :=
      (mul_le_mul_of_nonneg_left ((hB₁ m).trans (le_max_right _ _)) hm_pos.le).trans_eq
        (mul_comm _ _)
    have h3 : |iteratedDeriv 2 f m| ≤ K₂ * (m : ℝ) := by
      calc |iteratedDeriv 2 f m| ≤ K₂ := (hB₂ m).trans (le_max_right _ _)
        _ = K₂ * 1 := (mul_one _).symm
        _ ≤ K₂ * (m : ℝ) := mul_le_mul_of_nonneg_left hm1 hK₂_nn
    have h4 : 192 * |iteratedDeriv 3 f m| / (m : ℝ) ≤ 192 * K₃ * (m : ℝ) := by
      have hm_le : (1 : ℝ) / (m : ℝ) ≤ (m : ℝ) :=
        (div_le_one_of_le₀ hm1 hm_pos.le).trans hm1
      calc 192 * |iteratedDeriv 3 f m| / (m : ℝ) ≤ 192 * K₃ / (m : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left ((hB₃ m).trans (le_max_right _ _)) (by norm_num)) hm_pos.le
        _ = 192 * K₃ * (1 / (m : ℝ)) := by ring
        _ ≤ 192 * K₃ * (m : ℝ) := mul_le_mul_of_nonneg_left hm_le (by positivity)
    linarith
  have hbd_L_int : ∫ x in (-R)..(-(m : ℝ)), |iteratedDeriv 3 g x| ≤
      (18480 * K₀ + 9600 * K₁ + 2040 * K₂ + 192 * K₃) * (m : ℝ) := by
    let hL_sep := hermiteSeptic (m : ℝ) (f (-m)) (-iteratedDeriv 1 f (-m))
      (iteratedDeriv 2 f (-m)) (-iteratedDeriv 3 f (-m))
    have hcongr : ∫ x in (-R)..(-(m : ℝ)), |iteratedDeriv 3 g x| =
        ∫ x in (-R)..(-(m : ℝ)), |iteratedDeriv 3 hL_sep (-x)| := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by dsimp [R]; linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity])] at hx
      rw [show -R = -(m : ℝ) - 1 / (m : ℝ) by dsimp [R]; ring] at hx
      rw [hd3_L x hx, abs_neg]
    have hcomp_neg : (∫ x in (-R)..(-(m : ℝ)), |iteratedDeriv 3 hL_sep (-x)|) =
        ∫ x in (m : ℝ)..R, |iteratedDeriv 3 hL_sep x| := by
      simpa using intervalIntegral.integral_comp_neg
        (f := fun y : ℝ ↦ |iteratedDeriv 3 hL_sep y|) (a := -R) (b := -(m : ℝ))
    rw [hcongr, hcomp_neg]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hL1⟩ :=
      differentialequation hm1 (f (-m)) (-iteratedDeriv 1 f (-m)) (iteratedDeriv 2 f (-m))
        (-iteratedDeriv 3 f (-m))
    refine hL1.trans ?_
    simp only [abs_neg]
    have h1 : (m : ℝ) ^ 2 * |f (-m)| ≤ K₀ * (m : ℝ) := hfm_bd.2
    have h2 : (m : ℝ) * |iteratedDeriv 1 f (-m)| ≤ K₁ * (m : ℝ) :=
      (mul_le_mul_of_nonneg_left ((hB₁ (-m)).trans (le_max_right _ _)) hm_pos.le).trans_eq
        (mul_comm _ _)
    have h3 : |iteratedDeriv 2 f (-m)| ≤ K₂ * (m : ℝ) := by
      calc |iteratedDeriv 2 f (-m)| ≤ K₂ := (hB₂ (-m)).trans (le_max_right _ _)
        _ = K₂ * 1 := (mul_one _).symm
        _ ≤ K₂ * (m : ℝ) := mul_le_mul_of_nonneg_left hm1 hK₂_nn
    have h4 : 192 * |iteratedDeriv 3 f (-m)| / (m : ℝ) ≤ 192 * K₃ * (m : ℝ) := by
      have hm_le : (1 : ℝ) / (m : ℝ) ≤ (m : ℝ) :=
        (div_le_one_of_le₀ hm1 hm_pos.le).trans hm1
      calc 192 * |iteratedDeriv 3 f (-m)| / (m : ℝ) ≤ 192 * K₃ / (m : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left ((hB₃ (-m)).trans (le_max_right _ _)) (by norm_num))
              hm_pos.le
        _ = 192 * K₃ * (1 / (m : ℝ)) := by ring
        _ ≤ 192 * K₃ * (m : ℝ) := mul_le_mul_of_nonneg_left hm_le (by positivity)
    linarith
  have hbd_mid_int : ∫ x in (-(m : ℝ))..(m : ℝ), |iteratedDeriv 3 g x| ≤ 2 * K₃ * (m : ℝ) := by
    have hcongr : ∫ x in (-(m : ℝ))..(m : ℝ), |iteratedDeriv 3 g x| =
        ∫ x in (-(m : ℝ))..(m : ℝ), |iteratedDeriv 3 f x| := by
      have hm_le : -(m : ℝ) ≤ (m : ℝ) := by linarith
      rw [intervalIntegral.integral_of_le hm_le, intervalIntegral.integral_of_le hm_le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [hd3_mid x hx]
    rw [hcongr]
    have hint_lhs : IntervalIntegrable
        (fun x : ℝ ↦ |iteratedDeriv 3 f x|) volume (-(m : ℝ)) (m : ℝ) :=
      (hf.continuous_iteratedDeriv 3 (by norm_num)).abs.intervalIntegrable _ _
    have hint_rhs : IntervalIntegrable (fun _ : ℝ ↦ K₃) volume (-(m : ℝ)) (m : ℝ) :=
      intervalIntegrable_const
    have hle_int := intervalIntegral.integral_mono_on (by linarith) hint_lhs hint_rhs
      fun x _ ↦ (hB₃ x).trans (le_max_right _ _)
    calc
      ∫ x in (-(m : ℝ))..(m : ℝ), |iteratedDeriv 3 f x|
          ≤ ∫ _ in (-(m : ℝ))..(m : ℝ), K₃ := hle_int
      _ = ((m : ℝ) - -(m : ℝ)) • K₃ := intervalIntegral.integral_const K₃
      _ = 2 * K₃ * (m : ℝ) := by rw [smul_eq_mul]; ring
  have htot_g3 : ∫ x in (-R)..R, |iteratedDeriv 3 g x| ≤ M_tot * (m : ℝ) := by
    rw [hsplit_g3]
    calc
      (∫ x in (-R)..(-(m : ℝ)), |iteratedDeriv 3 g x|) +
          (∫ x in (-(m : ℝ))..(m : ℝ), |iteratedDeriv 3 g x|) +
          (∫ x in (m : ℝ)..R, |iteratedDeriv 3 g x|)
          ≤ (18480 * K₀ + 9600 * K₁ + 2040 * K₂ + 192 * K₃) * (m : ℝ) +
            2 * K₃ * (m : ℝ) +
            (18480 * K₀ + 9600 * K₁ + 2040 * K₂ + 192 * K₃) * (m : ℝ) := by
        gcongr
      _ ≤ M_tot * (m : ℝ) := by
        dsimp [M_tot]
        nlinarith [hm_pos]
  rw [hboch_eq, norm_smul, Real.norm_of_nonneg hc₀_pos.le]
  have hk3_pos : 0 < |k| ^ 3 := pow_pos (abs_pos.mpr hk) 3
  have hdiv : ‖∫ x in (-R)..R, Complex.exp (-(x * k : ℂ) * Complex.I) * (g x : ℂ)‖ ≤
      M_tot * (m : ℝ) / |k| ^ 3 := by
    rw [le_div_iff₀ hk3_pos, mul_comm]
    exact hnorm_g.trans htot_g3
  calc
    c₀ * ‖∫ x in (-R)..R, Complex.exp (-(x * k : ℂ) * Complex.I) * (g x : ℂ)‖
        ≤ c₀ * (M_tot * (m : ℝ) / |k| ^ 3) := mul_le_mul_of_nonneg_left hdiv hc₀_pos.le
    _ = c₀ * M_tot * (m : ℝ) / |k| ^ 3 := by ring

end Papers.arxiv_2301_07106
