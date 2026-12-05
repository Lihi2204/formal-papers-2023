module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. V. Sukumar, "Comment on WKB series of
   all orders", arXiv:2302.03515 (v1), https://arxiv.org/abs/2302.03515. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContourCycle
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.Contour.Cycle.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Connected.Basic
import Papers.arxiv_2302_03515.LowOrderQuantization
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Contour.Cycle.Winding

/-!
# Branch-Cut Square Root and Boundary Jump Theory

This module formalizes the single-valued branch-cut square root `wkbBranchSqrt R x₁ x₂` of
`(z - x₁)(z - x₂) R(z)` away from `[x₁, x₂]`, connectedness and uniqueness on punctured
rectangles, boundary jump limits along `(x₁, x₂)`, and local neighborhood existence of the
canonical WKB square-root branch `S₀` from Section 1 (`main.tex:55--58`) of C. V. Sukumar,
*Comment on WKB series of all orders*.

## Main declarations

- `wkbBranchCut`, `wkbBranchCut_def`, `mem_wkbBranchCut_iff`, `isCompact_wkbBranchCut`,
  `isClosed_wkbBranchCut`, `isConnected_wkbBranchCut`: the real branch-cut segment `[x₁, x₂]`
  embedded in `ℂ`.
- `wkbBranchSqrt`, `wkbBranchSqrt_def`, `wkbBranchSqrt_apply`,
  `slitPlane_div_sub_of_not_mem_wkbBranchCut`, `wkbBranchSqrt_sq`, `wkbBranchSqrt_ne_zero`,
  `differentiableOn_wkbBranchSqrt`, `re_wkbBranchSqrt_pos_of_gt`: canonical single-valued branch
  of `√((z - x₁)(z - x₂) R(z))` away from the branch cut.
- `isPreconnected_openRectangle_sdiff_wkbBranchCut`, `eq_neg_wkbBranchSqrt_on_openRectangle`:
  connectedness of a punctured rectangle around `[x₁, x₂]` and uniqueness of the branch `S₀`.
- `tendsto_wkbBranchSqrt_side`, `windingNumber_eq_one_on_wkbBranchCut`,
  `real_parts_of_factor_analytic`, `exists_wkbBranchSqrt_on_neighborhood`,
  `exists_wkbBranchSqrt_rect_on_neighborhood`: boundary jump limits along `(x₁, x₂)`, winding
  constancy on `[x₁, x₂]`, positivity of the analytic cofactor `R` on `[x₁, x₂]`, and existence
  of `S₀` and a rectangular contour cycle on an open rectangle neighborhood of `[x₁, x₂]`.

All declarations are proved under standard Lean axioms.

Source correspondence: `arXiv:2302.03515v1`, Section 1, lines 55--58.
Formalization notes: None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_03515

open Complex Filter Metric Set Topology TauCeti.Contour

section BranchCut

/-- The closed real segment `[x₁, x₂]` embedded into `ℂ` as a branch cut. -/
def wkbBranchCut (x₁ x₂ : ℝ) : Set ℂ :=
  Complex.ofReal '' Set.Icc x₁ x₂

/-- Definitional unfolding of `wkbBranchCut`. -/
theorem wkbBranchCut_def (x₁ x₂ : ℝ) :
    wkbBranchCut x₁ x₂ = Complex.ofReal '' Set.Icc x₁ x₂ := (rfl)

@[simp]
theorem mem_wkbBranchCut_iff {x₁ x₂ : ℝ} {z : ℂ} :
    z ∈ wkbBranchCut x₁ x₂ ↔ z.im = 0 ∧ x₁ ≤ z.re ∧ z.re ≤ x₂ := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨ofReal_im x, hx.1, hx.2⟩
  · rintro ⟨him, h1, h2⟩
    exact ⟨z.re, ⟨h1, h2⟩, Complex.ext rfl him.symm⟩

/-- `wkbBranchCut x₁ x₂` is compact. -/
theorem isCompact_wkbBranchCut (x₁ x₂ : ℝ) : IsCompact (wkbBranchCut x₁ x₂) :=
  isCompact_Icc.image continuous_ofReal

/-- `wkbBranchCut x₁ x₂` is closed in `ℂ`. -/
theorem isClosed_wkbBranchCut (x₁ x₂ : ℝ) : IsClosed (wkbBranchCut x₁ x₂) :=
  (isCompact_wkbBranchCut x₁ x₂).isClosed

/-- For `x₁ ≤ x₂`, `wkbBranchCut x₁ x₂` is connected. -/
theorem isConnected_wkbBranchCut {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) :
    IsConnected (wkbBranchCut x₁ x₂) :=
  (isConnected_Icc h).image Complex.ofReal continuous_ofReal.continuousOn

/-- Canonical single-valued square root of `(z - x₁)(z - x₂) R(z)` off `wkbBranchCut x₁ x₂`,
defined by `((z - x₁) / (z - x₂))^(1/2) * (z - x₂) * R(z)^(1/2)`. -/
def wkbBranchSqrt (R : ℂ → ℂ) (x₁ x₂ : ℝ) (z : ℂ) : ℂ :=
  (((z - (x₁ : ℂ)) / (z - (x₂ : ℂ))) ^ (1 / 2 : ℂ)) * (z - (x₂ : ℂ)) * (R z) ^ (1 / 2 : ℂ)

/-- Function-level unfolding of `wkbBranchSqrt`. -/
theorem wkbBranchSqrt_def (R : ℂ → ℂ) (x₁ x₂ : ℝ) :
    wkbBranchSqrt R x₁ x₂ =
      fun z ↦ (((z - (x₁ : ℂ)) / (z - (x₂ : ℂ))) ^ (1 / 2 : ℂ)) * (z - (x₂ : ℂ)) *
        (R z) ^ (1 / 2 : ℂ) := (rfl)

@[simp]
theorem wkbBranchSqrt_apply (R : ℂ → ℂ) (x₁ x₂ : ℝ) (z : ℂ) :
    wkbBranchSqrt R x₁ x₂ z =
      (((z - (x₁ : ℂ)) / (z - (x₂ : ℂ))) ^ (1 / 2 : ℂ)) * (z - (x₂ : ℂ)) *
        (R z) ^ (1 / 2 : ℂ) := (rfl)

/-- Off the branch cut `[x₁, x₂]`, the ratio `(z - x₁) / (z - x₂)` lies in `Complex.slitPlane`. -/
theorem slitPlane_div_sub_of_not_mem_wkbBranchCut {x₁ x₂ : ℝ} (hx : x₁ < x₂) {z : ℂ}
    (hz : z ∉ wkbBranchCut x₁ x₂) :
    (z - (x₁ : ℂ)) / (z - (x₂ : ℂ)) ∈ slitPlane := by
  rcases lt_trichotomy z.im 0 with him | him | him
  · exact TauCeti.div_mem_slitPlane_of_im_neg
      (by simpa using him) (by simpa using him)
  · rw [mem_wkbBranchCut_iff, not_and, not_and] at hz
    have hre : ¬(x₁ ≤ z.re ∧ z.re ≤ x₂) := fun ⟨h1, h2⟩ ↦ hz him h1 h2
    rcases not_and_or.mp hre with hlt | hgt
    · rw [not_le] at hlt
      exact TauCeti.div_mem_slitPlane_of_re_neg
        (by simpa using sub_neg.mpr (lt_trans hlt hx))
        (by simpa using sub_neg.mpr hlt)
    · rw [not_le] at hgt
      exact TauCeti.div_mem_slitPlane_of_re_pos
        (by simpa using sub_pos.mpr hgt)
        (by simpa using sub_pos.mpr (lt_trans hx hgt))
  · exact TauCeti.div_mem_slitPlane_of_im_pos
      (by simpa using him) (by simpa using him)

private lemma cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  by_cases hw : w = 0
  · subst hw
    simp
  · rw [sq, ← Complex.cpow_add _ _ hw]
    norm_num

private lemma sub_ofReal_ne_zero_of_not_mem {x₁ x₂ : ℝ} (hx : x₁ < x₂) {z : ℂ}
    (hz : z ∉ wkbBranchCut x₁ x₂) :
    z - (x₁ : ℂ) ≠ 0 ∧ z - (x₂ : ℂ) ≠ 0 := by
  refine ⟨fun h ↦ hz ?_, fun h ↦ hz ?_⟩
  · have hzx : z = (x₁ : ℂ) := sub_eq_zero.mp h
    rw [hzx, mem_wkbBranchCut_iff]
    exact ⟨ofReal_im x₁, le_rfl, hx.le⟩
  · have hzx : z = (x₂ : ℂ) := sub_eq_zero.mp h
    rw [hzx, mem_wkbBranchCut_iff]
    exact ⟨ofReal_im x₂, hx.le, le_rfl⟩

/-- Squaring `wkbBranchSqrt R x₁ x₂ z` recovers `(z - x₁) * (z - x₂) * R z` off the branch cut. -/
theorem wkbBranchSqrt_sq {R : ℂ → ℂ} {x₁ x₂ : ℝ} {z : ℂ}
    (hz : z ∉ wkbBranchCut x₁ x₂) (hx : x₁ < x₂) :
    (wkbBranchSqrt R x₁ x₂ z) ^ 2 = (z - (x₁ : ℂ)) * (z - (x₂ : ℂ)) * R z := by
  have hne2 : z - (x₂ : ℂ) ≠ 0 := (sub_ofReal_ne_zero_of_not_mem hx hz).2
  rw [wkbBranchSqrt_apply, mul_pow, mul_pow, cpow_half_sq, cpow_half_sq]
  field_simp

/-- `wkbBranchSqrt R x₁ x₂ z` is nonzero off the cut whenever `R z ≠ 0`. -/
theorem wkbBranchSqrt_ne_zero {R : ℂ → ℂ} {x₁ x₂ : ℝ} (hx : x₁ < x₂) {z : ℂ}
    (hz : z ∉ wkbBranchCut x₁ x₂) (hR : R z ≠ 0) :
    wkbBranchSqrt R x₁ x₂ z ≠ 0 := by
  intro h0
  have hsq := wkbBranchSqrt_sq (R := R) hz hx
  rw [h0, zero_pow two_ne_zero] at hsq
  have ⟨hne1, hne2⟩ := sub_ofReal_ne_zero_of_not_mem hx hz
  exact mul_ne_zero (mul_ne_zero hne1 hne2) hR hsq.symm

/-- `wkbBranchSqrt R x₁ x₂` is complex-differentiable on `U \ wkbBranchCut x₁ x₂`. -/
theorem differentiableOn_wkbBranchSqrt {R : ℂ → ℂ} {U : Set ℂ} {x₁ x₂ : ℝ} (hx : x₁ < x₂)
    (hR_diff : DifferentiableOn ℂ R U) (hR_slit : ∀ z ∈ U, R z ∈ slitPlane) :
    DifferentiableOn ℂ (wkbBranchSqrt R x₁ x₂) (U \ wkbBranchCut x₁ x₂) := by
  have hsub1 : DifferentiableOn ℂ (fun z : ℂ ↦ z - (x₁ : ℂ)) (U \ wkbBranchCut x₁ x₂) :=
    differentiableOn_id.sub (differentiableOn_const _)
  have hsub2 : DifferentiableOn ℂ (fun z : ℂ ↦ z - (x₂ : ℂ)) (U \ wkbBranchCut x₁ x₂) :=
    differentiableOn_id.sub (differentiableOn_const _)
  have hdiv :
      DifferentiableOn ℂ (fun z : ℂ ↦ (z - (x₁ : ℂ)) / (z - (x₂ : ℂ)))
        (U \ wkbBranchCut x₁ x₂) :=
    hsub1.div hsub2 fun z hz ↦ (sub_ofReal_ne_zero_of_not_mem hx hz.2).2
  have hpow1 :
      DifferentiableOn ℂ (fun z : ℂ ↦ ((z - (x₁ : ℂ)) / (z - (x₂ : ℂ))) ^ (1 / 2 : ℂ))
        (U \ wkbBranchCut x₁ x₂) :=
    hdiv.cpow_const fun z hz ↦ slitPlane_div_sub_of_not_mem_wkbBranchCut hx hz.2
  have hpowR :
      DifferentiableOn ℂ (fun z : ℂ ↦ (R z) ^ (1 / 2 : ℂ)) (U \ wkbBranchCut x₁ x₂) :=
    (hR_diff.mono sdiff_subset).cpow_const fun z hz ↦ hR_slit z hz.1
  rw [wkbBranchSqrt_def]
  exact (hpow1.fun_mul hsub2).fun_mul hpowR

/-- For real `x > x₂` where `R(x)` is real and positive, `wkbBranchSqrt R x₁ x₂ x` is real and
positive. -/
theorem re_wkbBranchSqrt_pos_of_gt {R : ℂ → ℂ} {x₁ x₂ x : ℝ} (hx : x₁ < x₂) (hg : x₂ < x)
    (hRim : (R (x : ℂ)).im = 0) (hRpos : 0 < (R (x : ℂ)).re) :
    0 < (wkbBranchSqrt R x₁ x₂ (x : ℂ)).re ∧ (wkbBranchSqrt R x₁ x₂ (x : ℂ)).im = 0 := by
  have hratio_pos : 0 < (x - x₁) / (x - x₂) := div_pos (by linarith) (by linarith)
  have hR_eq : R (x : ℂ) = ((R (x : ℂ)).re : ℂ) := Complex.ext rfl hRim
  have hq : ((x : ℂ) - (x₁ : ℂ)) / ((x : ℂ) - (x₂ : ℂ)) = (((x - x₁) / (x - x₂) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hp1 : (((x : ℂ) - (x₁ : ℂ)) / ((x : ℂ) - (x₂ : ℂ))) ^ (1 / 2 : ℂ) =
      ((((x - x₁) / (x - x₂)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [hq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hratio_pos.le]
  have hp2 : (R (x : ℂ)) ^ (1 / 2 : ℂ) = (((R (x : ℂ)).re ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    conv_lhs => rw [hR_eq]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hRpos.le]
  have hval :
      wkbBranchSqrt R x₁ x₂ (x : ℂ) =
        ((((x - x₁) / (x - x₂)) ^ (1 / 2 : ℝ) * (x - x₂) *
          (R (x : ℂ)).re ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [wkbBranchSqrt_apply, hp1, hp2]
    push_cast
    rfl
  rw [hval, ofReal_re, ofReal_im]
  refine ⟨mul_pos (mul_pos (Real.rpow_pos_of_pos hratio_pos _) (by linarith))
    (Real.rpow_pos_of_pos hRpos _), rfl⟩

end BranchCut

section ConnectednessAndUniqueness

/-- Puncturing an open rectangle containing `[x₁, x₂]` along the branch cut leaves a
preconnected open set. -/
theorem isPreconnected_openRectangle_sdiff_wkbBranchCut {z₀ w₀ : ℂ} {x₁ x₂ : ℝ}
    (hx₁ : z₀.re < x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ < w₀.re)
    (hz_im : z₀.im < 0) (hw_im : 0 < w₀.im) :
    IsPreconnected (Complex.openRectangle z₀ w₀ \ wkbBranchCut x₁ x₂) := by
  let T : Set ℂ := Complex.openRectangle ⟨z₀.re, 0⟩ w₀
  let B : Set ℂ := Complex.openRectangle z₀ ⟨w₀.re, 0⟩
  let L : Set ℂ := Complex.openRectangle z₀ ⟨x₁, w₀.im⟩
  let R : Set ℂ := Complex.openRectangle ⟨x₂, z₀.im⟩ w₀
  have hcov : Complex.openRectangle z₀ w₀ \ wkbBranchCut x₁ x₂ = ((T ∪ L) ∪ B) ∪ R := by
    ext p
    simp only [Set.mem_sdiff, Complex.mem_openRectangle_iff, mem_wkbBranchCut_iff, mem_union,
      T, B, L, R]
    constructor
    · rintro ⟨⟨⟨hzre, hwre⟩, hzim, hwim⟩, hcut⟩
      rcases lt_trichotomy 0 p.im with hp_pos | hp_zero | hp_neg
      · exact Or.inl (Or.inl (Or.inl ⟨⟨hzre, hwre⟩, hp_pos, hwim⟩))
      · have hnot : ¬(x₁ ≤ p.re ∧ p.re ≤ x₂) := fun ⟨h1, h2⟩ ↦ hcut ⟨hp_zero.symm, h1, h2⟩
        rcases not_and_or.mp hnot with hlt | hgt
        · rw [not_le] at hlt
          exact Or.inl (Or.inl (Or.inr ⟨⟨hzre, hlt⟩, hzim, hwim⟩))
        · rw [not_le] at hgt
          exact Or.inr ⟨⟨hgt, hwre⟩, hzim, hwim⟩
      · exact Or.inl (Or.inr ⟨⟨hzre, hwre⟩, hzim, hp_neg⟩)
    · rintro (((⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩) | ⟨⟨h1, h2⟩, h3, h4⟩) |
        ⟨⟨h1, h2⟩, h3, h4⟩)
      · exact ⟨⟨⟨h1, h2⟩, lt_trans hz_im h3, h4⟩, fun h ↦ by linarith [h.1]⟩
      · exact ⟨⟨⟨h1, lt_of_lt_of_le h2 (le_trans hx₁₂ hx₂.le)⟩, h3, h4⟩,
          fun h ↦ by linarith [h.2.1]⟩
      · exact ⟨⟨⟨h1, h2⟩, h3, lt_trans h4 hw_im⟩, fun h ↦ by linarith [h.1]⟩
      · exact ⟨⟨⟨le_trans hx₁.le hx₁₂ |>.trans_lt h1, h2⟩, h3, h4⟩,
          fun h ↦ by linarith [h.2.2]⟩
  rw [hcov]
  have hTL : (T ∩ L).Nonempty := by
    refine ⟨⟨(z₀.re + x₁) / 2, w₀.im / 2⟩, ?_, ?_⟩ <;>
      simp only [Complex.mem_openRectangle_iff, T, L] <;>
      constructor <;> constructor <;> linarith
  have hTLB : ((T ∪ L) ∩ B).Nonempty := by
    refine ⟨⟨(z₀.re + x₁) / 2, z₀.im / 2⟩, Or.inr ?_, ?_⟩ <;>
      simp only [Complex.mem_openRectangle_iff, L, B] <;>
      constructor <;> constructor <;> linarith
  have hTLBR : (((T ∪ L) ∪ B) ∩ R).Nonempty := by
    refine ⟨⟨(x₂ + w₀.re) / 2, w₀.im / 2⟩, Or.inl (Or.inl ?_), ?_⟩ <;>
      simp only [Complex.mem_openRectangle_iff, T, R] <;>
      constructor <;> constructor <;> linarith
  have hpT : IsPreconnected T := Complex.isPreconnected_openRectangle _ _
  have hpL : IsPreconnected L := Complex.isPreconnected_openRectangle _ _
  have hpB : IsPreconnected B := Complex.isPreconnected_openRectangle _ _
  have hpR : IsPreconnected R := Complex.isPreconnected_openRectangle _ _
  exact ((hpT.union' hTL hpL).union' hTLB hpB).union' hTLBR hpR

/-- On a punctured open rectangle around `[x₁, x₂]`, any continuous branch `S₀` of `√Q` that has
negative real part just to the right of `x₂` equals `-wkbBranchSqrt R x₁ x₂`. -/
theorem eq_neg_wkbBranchSqrt_on_openRectangle {z₀ w₀ : ℂ} {x₁ x₂ : ℝ}
    (hx₁ : z₀.re < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < w₀.re)
    (hz_im : z₀.im < 0) (hw_im : 0 < w₀.im) (R Q S₀ : ℂ → ℂ)
    (hR_cont : ContinuousOn R (Complex.openRectangle z₀ w₀))
    (hR_slit : ∀ z ∈ Complex.openRectangle z₀ w₀, R z ∈ slitPlane)
    (hQ : ∀ z ∈ Complex.openRectangle z₀ w₀ \ wkbBranchCut x₁ x₂,
      Q z = (z - (x₁ : ℂ)) * (z - (x₂ : ℂ)) * R z)
    (hRim : ∀ x ∈ Set.Ioo x₂ w₀.re, (R (x : ℂ)).im = 0)
    (hS₀_cont : ContinuousOn S₀ (Complex.openRectangle z₀ w₀ \ wkbBranchCut x₁ x₂))
    (hS₀_sq : ∀ z ∈ Complex.openRectangle z₀ w₀ \ wkbBranchCut x₁ x₂, (S₀ z) ^ 2 = Q z)
    (hS₀_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), (S₀ (((x₂ + t : ℝ) : ℂ))).re < 0) :
    ∀ z ∈ Complex.openRectangle z₀ w₀ \ wkbBranchCut x₁ x₂,
      S₀ z = -wkbBranchSqrt R x₁ x₂ z := by
  let W : Set ℂ := Complex.openRectangle z₀ w₀ \ wkbBranchCut x₁ x₂
  have hW_pre : IsPreconnected W :=
    isPreconnected_openRectangle_sdiff_wkbBranchCut hx₁ hx₁₂.le hx₂ hz_im hw_im
  have : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp hW_pre
  have hsub1 : ContinuousOn (fun z : ℂ ↦ z - (x₁ : ℂ)) W :=
    continuousOn_id.sub continuousOn_const
  have hsub2 : ContinuousOn (fun z : ℂ ↦ z - (x₂ : ℂ)) W :=
    continuousOn_id.sub continuousOn_const
  have hdiv : ContinuousOn (fun z : ℂ ↦ (z - (x₁ : ℂ)) / (z - (x₂ : ℂ))) W :=
    hsub1.div hsub2 fun z hz ↦ (sub_ofReal_ne_zero_of_not_mem hx₁₂ hz.2).2
  have hpow1 :
      ContinuousOn (fun z : ℂ ↦ ((z - (x₁ : ℂ)) / (z - (x₂ : ℂ))) ^ (1 / 2 : ℂ)) W :=
    hdiv.cpow_const fun z hz ↦ slitPlane_div_sub_of_not_mem_wkbBranchCut hx₁₂ hz.2
  have hpowR : ContinuousOn (fun z : ℂ ↦ (R z) ^ (1 / 2 : ℂ)) W :=
    (hR_cont.mono sdiff_subset).cpow_const fun z hz ↦ hR_slit z hz.1
  have hw_cont : ContinuousOn (wkbBranchSqrt R x₁ x₂) W := by
    rw [wkbBranchSqrt_def]
    exact (hpow1.fun_mul hsub2).fun_mul hpowR
  have hw_ne : ∀ z ∈ W, wkbBranchSqrt R x₁ x₂ z ≠ 0 := fun z hz ↦
    wkbBranchSqrt_ne_zero hx₁₂ hz.2 (slitPlane_ne_zero (hR_slit z hz.1))
  let φ : W → ℂ := fun z ↦ S₀ z.1 / wkbBranchSqrt R x₁ x₂ z.1
  have hφ_cont : Continuous φ :=
    (hS₀_cont.comp_continuous continuous_subtype_val fun z ↦ z.2).div
      (hw_cont.comp_continuous continuous_subtype_val fun z ↦ z.2) fun z ↦ hw_ne z.1 z.2
  have hφ_pm : ∀ z : W, φ z = 1 ∨ φ z = -1 := fun z ↦ by
    have hsq : (φ z) ^ 2 = 1 := by
      dsimp only [φ]
      rw [div_pow, hS₀_sq z.1 z.2, hQ z.1 z.2, wkbBranchSqrt_sq z.2.2 hx₁₂]
      have hden : ((z.1 - (x₁ : ℂ)) * (z.1 - (x₂ : ℂ)) * R z.1) ≠ 0 := by
        have ⟨h1, h2⟩ := sub_ofReal_ne_zero_of_not_mem hx₁₂ z.2.2
        exact mul_ne_zero (mul_ne_zero h1 h2) (slitPlane_ne_zero (hR_slit z.1 z.2.1))
      exact div_self hden
    exact sq_eq_one_iff.mp hsq
  let A : Set W := φ ⁻¹' {-1}
  have hA_closed : IsClosed A := isClosed_singleton.preimage hφ_cont
  have hA_eq_compl : A = (φ ⁻¹' {1})ᶜ := by
    ext z
    simp only [A, mem_preimage, mem_singleton_iff, mem_compl_iff]
    rcases hφ_pm z with h1 | h1 <;> rw [h1] <;> norm_num
  have hA_open : IsOpen A := by
    rw [hA_eq_compl]
    exact (isClosed_singleton.preimage hφ_cont).isOpen_compl
  have hA_ne : A.Nonempty := by
    have hIoo : Set.Ioo 0 (w₀.re - x₂) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (sub_pos.mpr hx₂)
    obtain ⟨t, ht_neg, ht_mem⟩ := (hS₀_neg.and hIoo).exists
    let x : ℝ := x₂ + t
    have hx_gt : x₂ < x := by dsimp [x]; linarith [ht_mem.1]
    have hx_lt : x < w₀.re := by dsimp [x]; linarith [ht_mem.2]
    have hx_rect : (x : ℂ) ∈ Complex.openRectangle z₀ w₀ := by
      rw [Complex.mem_openRectangle_iff, ofReal_re, ofReal_im]
      exact ⟨⟨by linarith, hx_lt⟩, hz_im, hw_im⟩
    have hx_not_cut : (x : ℂ) ∉ wkbBranchCut x₁ x₂ := by
      rw [mem_wkbBranchCut_iff, ofReal_re]
      intro ⟨_, _, hle⟩
      linarith
    have hxW : (x : ℂ) ∈ W := ⟨hx_rect, hx_not_cut⟩
    have hRim_x : (R (x : ℂ)).im = 0 := hRim x ⟨hx_gt, hx_lt⟩
    have hRpos_x : 0 < (R (x : ℂ)).re := by
      rcases mem_slitPlane_iff.mp (hR_slit (x : ℂ) hx_rect) with hre | him
      · exact hre
      · exact False.elim (him hRim_x)
    have hsqrt_pos := (re_wkbBranchSqrt_pos_of_gt hx₁₂ hx_gt hRim_x hRpos_x).1
    refine ⟨⟨(x : ℂ), hxW⟩, ?_⟩
    simp only [A, mem_preimage, mem_singleton_iff]
    rcases hφ_pm ⟨(x : ℂ), hxW⟩ with h1 | h1
    · exfalso
      have hEq : S₀ (x : ℂ) = wkbBranchSqrt R x₁ x₂ (x : ℂ) :=
        ((div_eq_iff (hw_ne _ hxW)).mp h1).trans (one_mul _)
      have : (S₀ (x : ℂ)).re = (wkbBranchSqrt R x₁ x₂ (x : ℂ)).re := congrArg Complex.re hEq
      linarith
    · exact h1
  have hA_univ : A = Set.univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩ hA_ne
  intro z hzW
  have hzA : (⟨z, hzW⟩ : W) ∈ A := hA_univ ▸ Set.mem_univ _
  simp only [A, mem_preimage, mem_singleton_iff, φ] at hzA
  exact ((div_eq_iff (hw_ne z hzW)).mp hzA).trans (by ring)

end ConnectednessAndUniqueness

section BranchJumpAndExistence

/-- Boundary limit of `wkbBranchSqrt R x₁ x₂` from above (`sgn = 1`) and below (`sgn = -1`) along
the branch cut `(x₁, x₂)` (`main.tex:57`). -/
theorem tendsto_wkbBranchSqrt_side {R Q : ℂ → ℂ} {x₁ x₂ x : ℝ} (hx : x₁ < x₂)
    (hx_mem : x ∈ Set.Ioo x₁ x₂) (hR_cont : ContinuousAt R (x : ℂ))
    (hRim : (R (x : ℂ)).im = 0) (hRpos : 0 < (R (x : ℂ)).re)
    (hQ : Q (x : ℂ) = ((x : ℂ) - (x₁ : ℂ)) * ((x : ℂ) - (x₂ : ℂ)) * R (x : ℂ))
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    Filter.Tendsto
      (fun δ : ℝ ↦ wkbBranchSqrt R x₁ x₂ ((x : ℂ) + (sgn * δ : ℝ) * Complex.I))
      (𝓝[>] 0)
      (𝓝 (sgn * Complex.I * ((Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ))) := by
  let z : ℝ → ℂ := fun δ ↦ (x : ℂ) + (sgn * δ : ℝ) * Complex.I
  let w : ℝ → ℂ := fun δ ↦ (z δ - (x₁ : ℂ)) / (z δ - (x₂ : ℂ))
  have hz_tend : Filter.Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
    have hz_c : Continuous (fun δ : ℝ ↦ (x : ℂ) + (sgn * δ : ℝ) * Complex.I) :=
      continuous_const.add ((continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)
    have h0 := (hz_c.continuousAt (x := (0 : ℝ))).tendsto
    simpa [z] using h0.mono_left nhdsWithin_le_nhds
  have ha : 0 < x - x₁ := sub_pos.mpr hx_mem.1
  have hb : x - x₂ < 0 := sub_neg.mpr hx_mem.2
  have hxb_ne : ((x : ℂ) - (x₂ : ℂ)) ≠ 0 := by
    intro h
    have : x - x₂ = 0 := by simpa using congrArg Complex.re h
    linarith
  let r₀ : ℝ := (x - x₁) / (x₂ - x)
  have hr₀_pos : 0 < r₀ := div_pos ha (sub_pos.mpr hx_mem.2)
  have hr₀_neg : (-r₀ : ℝ) = (x - x₁) / (x - x₂) := by
    dsimp only [r₀]
    rw [← div_neg, neg_sub]
  have hw_lim_eq : ((x : ℂ) - (x₁ : ℂ)) / ((x : ℂ) - (x₂ : ℂ)) = ((-r₀ : ℝ) : ℂ) := by
    rw [hr₀_neg]
    push_cast
    rfl
  have hw_tend : Filter.Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 ((-r₀ : ℝ) : ℂ)) := by
    rw [← hw_lim_eq]
    exact (hz_tend.sub tendsto_const_nhds).div (hz_tend.sub tendsto_const_nhds) hxb_ne
  have hnorm_tend : Filter.Tendsto (fun δ ↦ ‖w δ‖) (𝓝[>] (0 : ℝ)) (𝓝 r₀) := by
    have h := hw_tend.norm
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr₀_pos] using h
  have hre_div_tend :
      Filter.Tendsto (fun δ ↦ (w δ).re / ‖w δ‖) (𝓝[>] (0 : ℝ)) (𝓝 (-1 : ℝ)) := by
    have hre_tend : Filter.Tendsto (fun δ ↦ (w δ).re) (𝓝[>] (0 : ℝ)) (𝓝 (-r₀)) := by
      have h := Complex.continuous_re.continuousAt.tendsto.comp hw_tend
      rw [ofReal_re] at h
      exact h
    convert hre_tend.div hnorm_tend hr₀_pos.ne' using 1
    rw [neg_div, div_self hr₀_pos.ne']
  have hw_ne_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), w δ ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ_pos : 0 < δ := hδ
    intro hw0
    rcases div_eq_zero_iff.mp hw0 with h1 | h2
    · have him := congrArg Complex.im h1
      simp only [z, sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im,
        mul_one, add_zero, zero_add, sub_zero, zero_im] at him
      rcases hsgn with rfl | rfl <;> linarith
    · have him := congrArg Complex.im h2
      simp only [z, sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im,
        mul_one, add_zero, zero_add, sub_zero, zero_im] at him
      rcases hsgn with rfl | rfl <;> linarith
  have hw_im_formula : ∀ δ : ℝ, 0 < δ →
      (w δ).im = sgn * δ * (x₁ - x₂) / Complex.normSq (z δ - (x₂ : ℂ)) := by
    intro δ _
    have hden_pos : 0 < Complex.normSq (z δ - (x₂ : ℂ)) := by
      rw [Complex.normSq_pos]
      intro h
      have hre := congrArg Complex.re h
      simp only [z, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, zero_re] at hre
      linarith
    rw [show w δ = (z δ - (x₁ : ℂ)) / (z δ - (x₂ : ℂ)) from rfl, Complex.div_im]
    have him1 : (z δ - (x₁ : ℂ)).im = sgn * δ := by
      simp [z]
    have him2 : (z δ - (x₂ : ℂ)).im = sgn * δ := by
      simp [z]
    have hre1 : (z δ - (x₁ : ℂ)).re = x - x₁ := by
      simp [z]
    have hre2 : (z δ - (x₂ : ℂ)).re = x - x₂ := by
      simp [z]
    rw [him1, him2, hre1, hre2]
    ring
  have harg_tend :
      Filter.Tendsto (fun δ ↦ Complex.arg (w δ)) (𝓝[>] (0 : ℝ))
        (𝓝 (-(sgn * Real.pi))) := by
    have harccos :
        Filter.Tendsto (fun δ ↦ Real.arccos ((w δ).re / ‖w δ‖)) (𝓝[>] (0 : ℝ))
          (𝓝 Real.pi) := by
      have h := Real.continuous_arccos.continuousAt.tendsto.comp hre_div_tend
      rw [Real.arccos_neg_one] at h
      exact h
    rcases hsgn with rfl | rfl
    · have hev : (fun δ ↦ Complex.arg (w δ)) =ᶠ[𝓝[>] (0 : ℝ)]
          fun δ ↦ -Real.arccos ((w δ).re / ‖w δ‖) := by
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        have hδ_pos : 0 < δ := hδ
        have hns : 0 < Complex.normSq (z δ - (x₂ : ℂ)) := by
          rw [Complex.normSq_pos]
          intro h
          have hre := congrArg Complex.re h
          simp [z] at hre
          linarith
        have him_neg : (w δ).im < 0 := by
          rw [hw_im_formula δ hδ_pos]
          exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hx)) hns
        exact Complex.arg_of_im_neg him_neg
      simpa using harccos.neg.congr' hev.symm
    · have hev : (fun δ ↦ Complex.arg (w δ)) =ᶠ[𝓝[>] (0 : ℝ)]
          fun δ ↦ Real.arccos ((w δ).re / ‖w δ‖) := by
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        have hδ_pos : 0 < δ := hδ
        have hns : 0 < Complex.normSq (z δ - (x₂ : ℂ)) := by
          rw [Complex.normSq_pos]
          intro h
          have hre := congrArg Complex.re h
          simp [z] at hre
          linarith
        have him_pos : 0 < (w δ).im := by
          rw [hw_im_formula δ hδ_pos]
          exact div_pos (by nlinarith) hns
        exact Complex.arg_of_im_pos him_pos
      simpa using harccos.congr' hev.symm
  have hlog_tend :
      Filter.Tendsto (fun δ ↦ Complex.log (w δ)) (𝓝[>] (0 : ℝ))
        (𝓝 ((Real.log r₀ : ℂ) + (-(sgn * Real.pi) : ℝ) * Complex.I)) := by
    have hreal :
        Filter.Tendsto (fun δ ↦ (Real.log ‖w δ‖ : ℂ)) (𝓝[>] (0 : ℝ))
          (𝓝 (Real.log r₀ : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((Real.continuousAt_log hr₀_pos.ne').tendsto.comp hnorm_tend)
    have himag :
        Filter.Tendsto (fun δ ↦ (Complex.arg (w δ) : ℂ) * Complex.I) (𝓝[>] (0 : ℝ))
          (𝓝 ((-(sgn * Real.pi) : ℝ) * Complex.I)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp harg_tend).mul tendsto_const_nhds
    have hsum := hreal.add himag
    refine hsum.congr' ?_
    filter_upwards with δ
    rw [Complex.log]
  have hpow1_tend :
      Filter.Tendsto (fun δ ↦ (w δ) ^ (1 / 2 : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 (-sgn * Complex.I * (Real.sqrt r₀ : ℂ))) := by
    have hhalf :
        Filter.Tendsto (fun _ : ℝ ↦ (1 / 2 : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℂ)) :=
      tendsto_const_nhds
    have hexp := Complex.continuous_exp.continuousAt.tendsto.comp (hlog_tend.mul hhalf)
    have hev : (fun δ ↦ (w δ) ^ (1 / 2 : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun δ ↦ Complex.exp (Complex.log (w δ) * (1 / 2 : ℂ)) := by
      filter_upwards [hw_ne_ev] with δ hδ
      exact Complex.cpow_def_of_ne_zero hδ (1 / 2 : ℂ)
    have hlim_eq :
        Complex.exp (((Real.log r₀ : ℂ) + (-(sgn * Real.pi) : ℝ) * Complex.I) * (1 / 2 : ℂ)) =
          -sgn * Complex.I * (Real.sqrt r₀ : ℂ) := by
      have hexp_split :
          ((Real.log r₀ : ℂ) + (-(sgn * Real.pi) : ℝ) * Complex.I) * (1 / 2 : ℂ) =
            ((Real.log r₀ / 2 : ℝ) : ℂ) + ((-(sgn * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      have hlog_half : Real.log r₀ / 2 = Real.log (Real.sqrt r₀) := by
        rw [Real.log_sqrt hr₀_pos.le]
      rw [hexp_split, Complex.exp_add, ← Complex.ofReal_exp, hlog_half,
        Real.exp_log (Real.sqrt_pos.mpr hr₀_pos)]
      rcases hsgn with rfl | rfl
      · have harg : ((-(1 * (Real.pi / 2)) : ℝ) : ℂ) = -(Real.pi / 2 : ℂ) := by
          push_cast
          ring
        rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
          Complex.cos_pi_div_two, Complex.sin_pi_div_two]
        push_cast
        ring
      · have harg : ((-(-1 * (Real.pi / 2)) : ℝ) : ℂ) = (Real.pi / 2 : ℂ) := by
          push_cast
          ring
        rw [harg, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
        push_cast
        ring
    rw [hlim_eq] at hexp
    exact hexp.congr' hev.symm
  have hR_slit : R (x : ℂ) ∈ slitPlane := by
    left
    exact hRpos
  have hpowR_tend :
      Filter.Tendsto (fun δ ↦ (R (z δ)) ^ (1 / 2 : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 ((Real.sqrt (R (x : ℂ)).re : ℝ) : ℂ)) := by
    have hR_tend := hR_cont.tendsto.comp hz_tend
    have hc :
        Filter.Tendsto (fun δ ↦ (R (z δ)) ^ (1 / 2 : ℂ)) (𝓝[>] (0 : ℝ))
          (𝓝 ((R (x : ℂ)) ^ (1 / 2 : ℂ))) :=
      (differentiableAt_id.cpow_const (c := (1 / 2 : ℂ)) hR_slit).continuousAt.tendsto.comp
        hR_tend
    have hR_eq : (R (x : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (R (x : ℂ)).re : ℝ) : ℂ) := by
      have hRx : R (x : ℂ) = ((R (x : ℂ)).re : ℂ) := Complex.ext rfl hRim
      conv_lhs => rw [hRx]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow hRpos.le, Real.sqrt_eq_rpow]
    rwa [hR_eq] at hc
  have hprod :=
    (hpow1_tend.mul (hz_tend.sub (tendsto_const_nhds (x := (x₂ : ℂ))))).mul hpowR_tend
  have hQ_re : -(Q (x : ℂ)).re = r₀ * (x₂ - x) ^ 2 * (R (x : ℂ)).re := by
    have hRx : R (x : ℂ) = ((R (x : ℂ)).re : ℂ) := Complex.ext rfl hRim
    have hQ_eq : Q (x : ℂ) =
        (((x - x₁) * (x - x₂) * (R (x : ℂ)).re : ℝ) : ℂ) := by
      rw [hQ, hRx]
      push_cast
      rfl
    rw [hQ_eq, Complex.ofReal_re]
    dsimp only [r₀]
    field_simp [show x₂ - x ≠ 0 by linarith]
    ring
  have hlim_final :
      -sgn * Complex.I * (Real.sqrt r₀ : ℂ) * ((x : ℂ) - (x₂ : ℂ)) *
          ((Real.sqrt (R (x : ℂ)).re : ℝ) : ℂ) =
        sgn * Complex.I * ((Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ) := by
    have hsqrt_eq : Real.sqrt r₀ * (x₂ - x) * Real.sqrt (R (x : ℂ)).re =
        Real.sqrt (-(Q (x : ℂ)).re) := by
      rw [hQ_re, Real.sqrt_mul (mul_nonneg hr₀_pos.le (sq_nonneg _)),
        Real.sqrt_mul hr₀_pos.le, Real.sqrt_sq (sub_pos.mpr hx_mem.2).le]
    have hsub_eq : (x : ℂ) - (x₂ : ℂ) = -((x₂ - x : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hsub_eq, ← hsqrt_eq]
    push_cast
    ring
  simp_rw [wkbBranchSqrt_apply]
  rw [← hlim_final]
  exact hprod

/-- A contour cycle `C` disjoint from `[x₁, x₂]` with winding number `1` about `x₁` has constant
winding number `1` along the entire branch cut `wkbBranchCut x₁ x₂`. -/
theorem windingNumber_eq_one_on_wkbBranchCut {x₁ x₂ : ℝ} (hx₁₂ : x₁ ≤ x₂)
    {C : Cycle} (hC_disj : Disjoint C.trace (wkbBranchCut x₁ x₂))
    (hw₁ : C.windingNumber (x₁ : ℂ) = 1) :
    ∀ z ∈ wkbBranchCut x₁ x₂, C.windingNumber z = 1 := by
  intro z hz
  have hsub : wkbBranchCut x₁ x₂ ⊆ connectedComponentIn (C.trace)ᶜ (x₁ : ℂ) := by
    refine (isConnected_wkbBranchCut hx₁₂).isPreconnected.subset_connectedComponentIn ?_ ?_
    · rw [mem_wkbBranchCut_iff]
      exact ⟨ofReal_im x₁, le_rfl, hx₁₂⟩
    · exact hC_disj.symm.subset_compl_right
  rw [Cycle.windingNumber_eq_of_mem_connectedComponentIn (hsub hz), hw₁]

/-- Along the closed turning-point segment `[x₁, x₂]`, the non-vanishing analytic cofactor `R` in
`Q(z) = (z - x₁)(z - x₂) R(z)` is real and strictly positive when `Q` is real on `U ∩ ℝ` and
strictly negative on `(x₁, x₂)`. -/
theorem real_parts_of_factor_analytic {Q R : ℂ → ℂ} {U : Set ℂ} {x₁ x₂ : ℝ}
    (hx₁₂ : x₁ < x₂) (hcut : wkbBranchCut x₁ x₂ ⊆ U)
    (hR_an : AnalyticOnNhd ℂ R U)
    (hQ_fac : ∀ z : ℂ, Q z = (z - (x₁ : ℂ)) * (z - (x₂ : ℂ)) * R z)
    (hR_ne : ∀ z ∈ U, R z ≠ 0)
    (hQ_real : ∀ x : ℝ, (x : ℂ) ∈ U → (Q (x : ℂ)).im = 0)
    (hQ_neg : ∀ x ∈ Set.Ioo x₁ x₂, (Q (x : ℂ)).re < 0) :
    ∀ x ∈ Set.Icc x₁ x₂, (R (x : ℂ)).im = 0 ∧ 0 < (R (x : ℂ)).re := by
  have hIoo : ∀ x ∈ Set.Ioo x₁ x₂, (R (x : ℂ)).im = 0 ∧ 0 < (R (x : ℂ)).re := by
    intro x hx
    have hxU : (x : ℂ) ∈ U := hcut (mem_wkbBranchCut_iff.mpr ⟨ofReal_im x, hx.1.le, hx.2.le⟩)
    have hQ_eq : Q (x : ℂ) = (((x - x₁) * (x - x₂) : ℝ) : ℂ) * R (x : ℂ) := by
      rw [hQ_fac]
      push_cast
      rfl
    have hprod_neg : (x - x₁) * (x - x₂) < 0 := mul_neg_of_pos_of_neg (by linarith [hx.1])
      (by linarith [hx.2])
    have him0 : (Q (x : ℂ)).im = 0 := hQ_real x hxU
    have hre_neg : (Q (x : ℂ)).re < 0 := hQ_neg x hx
    rw [hQ_eq, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] at him0
    rw [hQ_eq, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hre_neg
    refine ⟨(mul_eq_zero.mp him0).resolve_left hprod_neg.ne, ?_⟩
    nlinarith
  have hR_real_cont : ContinuousOn (fun x : ℝ ↦ R (x : ℂ)) (Set.Icc x₁ x₂) :=
    hR_an.continuousOn.comp continuous_ofReal.continuousOn fun x hx ↦
      hcut (mem_wkbBranchCut_iff.mpr ⟨ofReal_im x, hx.1, hx.2⟩)
  intro x hx
  have hxU : (x : ℂ) ∈ U := hcut (mem_wkbBranchCut_iff.mpr ⟨ofReal_im x, hx.1, hx.2⟩)
  have hx_cl : x ∈ closure (Set.Ioo x₁ x₂) := by
    rw [closure_Ioo hx₁₂.ne]
    exact hx
  have hcl_im : (R (x : ℂ)).im = 0 := by
    have ht : Filter.Tendsto (fun y : ℝ ↦ (R (y : ℂ)).im) (𝓝[Set.Ioo x₁ x₂] x)
        (𝓝 ((R (x : ℂ)).im)) :=
      Complex.continuous_im.continuousAt.tendsto.comp
        ((hR_real_cont x hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self))
    have hzero : Filter.Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[Set.Ioo x₁ x₂] x) (𝓝 0) :=
      tendsto_const_nhds
    have heq : (fun y : ℝ ↦ (R (y : ℂ)).im) =ᶠ[𝓝[Set.Ioo x₁ x₂] x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hIoo y hy).1
    have : Filter.NeBot (𝓝[Set.Ioo x₁ x₂] x) := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
    exact tendsto_nhds_unique ht (hzero.congr' heq.symm)
  have hcl_re : 0 ≤ (R (x : ℂ)).re := by
    have ht : Filter.Tendsto (fun y : ℝ ↦ (R (y : ℂ)).re) (𝓝[Set.Ioo x₁ x₂] x)
        (𝓝 ((R (x : ℂ)).re)) :=
      Complex.continuous_re.continuousAt.tendsto.comp
        ((hR_real_cont x hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self))
    have : Filter.NeBot (𝓝[Set.Ioo x₁ x₂] x) := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
    exact ge_of_tendsto ht
      (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (hIoo y hy).2.le)
  have hne : R (x : ℂ) ≠ 0 := hR_ne (x : ℂ) hxU
  have hre_ne : (R (x : ℂ)).re ≠ 0 := fun h0 ↦ hne (Complex.ext h0 hcl_im)
  exact ⟨hcl_im, lt_of_le_of_ne hcl_re hre_ne.symm⟩

/-- On an open neighborhood `V₀ ⊆ U` of `[x₁, x₂]`, there exists a holomorphic branch `S₀` of
`√Q` on `V₀ \ wkbBranchCut x₁ x₂` having negative real part just to the right of `x₂`. -/
theorem exists_wkbBranchSqrt_on_neighborhood (Q : ℂ → ℂ) (U : Set ℂ) (x₁ x₂ : ℝ)
    (hx₁₂ : x₁ < x₂) (hU : IsOpen U) (hcut : wkbBranchCut x₁ x₂ ⊆ U)
    (hQ_an : AnalyticOnNhd ℂ Q U)
    (hQ_zeros : ∀ z ∈ U, Q z = 0 → z = (x₁ : ℂ) ∨ z = (x₂ : ℂ))
    (hx₁ : Q (x₁ : ℂ) = 0) (hx₂ : Q (x₂ : ℂ) = 0)
    (hd₁ : deriv Q (x₁ : ℂ) ≠ 0) (hd₂ : deriv Q (x₂ : ℂ) ≠ 0)
    (hQ_real : ∀ x : ℝ, (x : ℂ) ∈ U → (Q (x : ℂ)).im = 0)
    (hQ_neg : ∀ x ∈ Set.Ioo x₁ x₂, (Q (x : ℂ)).re < 0) :
    ∃ V₀ : Set ℂ, IsOpen V₀ ∧ V₀ ⊆ U ∧ wkbBranchCut x₁ x₂ ⊆ V₀ ∧
      ∃ S₀ : ℂ → ℂ, DifferentiableOn ℂ S₀ (V₀ \ wkbBranchCut x₁ x₂) ∧
        (∀ z ∈ V₀ \ wkbBranchCut x₁ x₂, (S₀ z) ^ 2 = Q z ∧ S₀ z ≠ 0) ∧
        (∀ᶠ t in 𝓝[>] (0 : ℝ), (S₀ (((x₂ + t : ℝ) : ℂ))).re < 0) := by
  have hx₁U : (x₁ : ℂ) ∈ U := hcut (mem_wkbBranchCut_iff.mpr ⟨ofReal_im x₁, le_rfl, hx₁₂.le⟩)
  have hx₂U : (x₂ : ℂ) ∈ U := hcut (mem_wkbBranchCut_iff.mpr ⟨ofReal_im x₂, hx₁₂.le, le_rfl⟩)
  obtain ⟨R, hR_an, hQ_fac, hR_ne⟩ := factor_analytic_two_zeros Q U (x₁ : ℂ) (x₂ : ℂ)
    (ofReal_injective.ne hx₁₂.ne) hU hx₁U hx₂U hQ_an hQ_zeros hx₁ hx₂ hd₁ hd₂
  have hR_Icc := real_parts_of_factor_analytic hx₁₂ hcut hR_an hQ_fac hR_ne hQ_real hQ_neg
  let V₀ : Set ℂ := U ∩ R ⁻¹' slitPlane
  have hV₀_open : IsOpen V₀ := hR_an.continuousOn.isOpen_inter_preimage hU isOpen_slitPlane
  have hcut_V₀ : wkbBranchCut x₁ x₂ ⊆ V₀ := by
    intro z hz
    rw [mem_wkbBranchCut_iff] at hz
    have hzx : z = (z.re : ℂ) := Complex.ext rfl hz.1
    refine ⟨hcut (mem_wkbBranchCut_iff.mpr hz), ?_⟩
    rw [mem_preimage, hzx, mem_slitPlane_iff]
    exact Or.inl (hR_Icc z.re ⟨hz.2.1, hz.2.2⟩).2
  refine ⟨V₀, hV₀_open, inter_subset_left, hcut_V₀, fun z ↦ -wkbBranchSqrt R x₁ x₂ z, ?_, ?_, ?_⟩
  · exact (differentiableOn_wkbBranchSqrt hx₁₂ (hR_an.differentiableOn.mono inter_subset_left)
      fun _ hz ↦ hz.2).neg
  · intro z hz
    refine ⟨?_, neg_ne_zero.mpr (wkbBranchSqrt_ne_zero hx₁₂ hz.2 (slitPlane_ne_zero hz.1.2))⟩
    rw [neg_sq, wkbBranchSqrt_sq hz.2 hx₁₂, ← hQ_fac z]
  · have hx₂_V₀ : (x₂ : ℂ) ∈ V₀ :=
      hcut_V₀ (mem_wkbBranchCut_iff.mpr ⟨ofReal_im x₂, hx₁₂.le, le_rfl⟩)
    have hcont : Continuous (fun t : ℝ ↦ ((x₂ + t : ℝ) : ℂ)) :=
      continuous_ofReal.comp (continuous_const.add continuous_id)
    have hnhds : ∀ᶠ t in 𝓝[>] (0 : ℝ), ((x₂ + t : ℝ) : ℂ) ∈ V₀ := by
      have h0 : ((x₂ + (0 : ℝ) : ℝ) : ℂ) ∈ V₀ := by simpa using hx₂_V₀
      exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hV₀_open.mem_nhds h0)
    filter_upwards [self_mem_nhdsWithin, hnhds] with t ht_pos ht_V₀
    have ht0 : 0 < t := ht_pos
    have hx_gt : x₂ < x₂ + t := by linarith
    have hQ_eq :
        Q (((x₂ + t : ℝ) : ℂ)) =
          ((((x₂ + t - x₁) * (x₂ + t - x₂) : ℝ) : ℂ)) * R (((x₂ + t : ℝ) : ℂ)) := by
      rw [hQ_fac]
      push_cast
      rfl
    have him0 : (Q (((x₂ + t : ℝ) : ℂ))).im = 0 := hQ_real (x₂ + t) ht_V₀.1
    rw [hQ_eq, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] at him0
    have hprod_pos : 0 < (x₂ + t - x₁) * (x₂ + t - x₂) :=
      mul_pos (by linarith) (by linarith)
    have hRim : (R (((x₂ + t : ℝ) : ℂ))).im = 0 :=
      (mul_eq_zero.mp him0).resolve_left hprod_pos.ne'
    have hRpos : 0 < (R (((x₂ + t : ℝ) : ℂ))).re := by
      rcases mem_slitPlane_iff.mp ht_V₀.2 with hre | him
      · exact hre
      · exact False.elim (him hRim)
    have hsqrt_pos := (re_wkbBranchSqrt_pos_of_gt hx₁₂ hx_gt hRim hRpos).1
    rw [neg_re]
    linarith

private lemma mem_rectangle_iff_of_le {z w p : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im) :
    p ∈ Complex.Rectangle z w ↔ (z.re ≤ p.re ∧ p.re ≤ w.re) ∧ z.im ≤ p.im ∧ p.im ≤ w.im := by
  rw [Complex.Rectangle, mem_reProdIm, uIcc_of_le hre, uIcc_of_le him, mem_Icc, mem_Icc]

/-- On an open rectangle neighborhood `V₀` with `closure V₀ ⊆ U` around `[x₁, x₂]`, there
exist a holomorphic square-root branch `S₀` of `Q` on `V₀ \ wkbBranchCut x₁ x₂` (with
`(S₀ (x₂ + t)).re < 0` for small `t > 0`) and an explicit rectangular contour cycle `C` inside
`V₀ \ wkbBranchCut x₁ x₂` that is null-homologous in both `V₀` and `U` and has winding number `1`
about `x₁` and `x₂`. -/
theorem exists_wkbBranchSqrt_rect_on_neighborhood (Q : ℂ → ℂ) (U : Set ℂ) (x₁ x₂ : ℝ)
    (hx₁₂ : x₁ < x₂) (hU : IsOpen U) (hcut : wkbBranchCut x₁ x₂ ⊆ U)
    (hQ_an : AnalyticOnNhd ℂ Q U)
    (hQ_zeros : ∀ z ∈ U, Q z = 0 → z = (x₁ : ℂ) ∨ z = (x₂ : ℂ))
    (hx₁ : Q (x₁ : ℂ) = 0) (hx₂ : Q (x₂ : ℂ) = 0)
    (hd₁ : deriv Q (x₁ : ℂ) ≠ 0) (hd₂ : deriv Q (x₂ : ℂ) ≠ 0)
    (hQ_real : ∀ x : ℝ, (x : ℂ) ∈ U → (Q (x : ℂ)).im = 0)
    (hQ_neg : ∀ x ∈ Set.Ioo x₁ x₂, (Q (x : ℂ)).re < 0) :
    ∃ V₀ : Set ℂ, IsOpen V₀ ∧ Convex ℝ V₀ ∧ closure V₀ ⊆ U ∧ wkbBranchCut x₁ x₂ ⊆ V₀ ∧
      ∃ S₀ : ℂ → ℂ, DifferentiableOn ℂ S₀ (V₀ \ wkbBranchCut x₁ x₂) ∧
        (∀ z ∈ V₀ \ wkbBranchCut x₁ x₂, (S₀ z) ^ 2 = Q z ∧ S₀ z ≠ 0) ∧
        (∀ᶠ t in 𝓝[>] (0 : ℝ), (S₀ (((x₂ + t : ℝ) : ℂ))).re < 0) ∧
        ∃ C : Cycle, C.IsIn (V₀ \ wkbBranchCut x₁ x₂) ∧
          C.IsNullHomologous V₀ ∧ C.IsNullHomologous U ∧
          C.windingNumber (x₁ : ℂ) = 1 ∧ C.windingNumber (x₂ : ℂ) = 1 := by
  obtain ⟨V_slit, hV_open, hV_sub, hcut_V, S₀, hS₀_diff, hS₀_sq, hS₀_neg⟩ :=
    exists_wkbBranchSqrt_on_neighborhood Q U x₁ x₂ hx₁₂ hU hcut hQ_an hQ_zeros hx₁ hx₂
      hd₁ hd₂ hQ_real hQ_neg
  obtain ⟨δ₁, hδ₁_pos, hthick⟩ :=
    (isCompact_wkbBranchCut x₁ x₂).exists_thickening_subset_open hV_open hcut_V
  let η : ℝ := δ₁ / 5
  let δ₀ : ℝ := δ₁ / 5
  have hη_pos : 0 < η := by positivity
  have hδ₀_pos : 0 < δ₀ := by positivity
  let z₀' : ℂ := ⟨x₁ - 2 * η, -2 * δ₀⟩
  let w₀' : ℂ := ⟨x₂ + 2 * η, 2 * δ₀⟩
  let V₀ : Set ℂ := Complex.openRectangle z₀' w₀'
  have hz₀_re : z₀'.re < w₀'.re := by dsimp [z₀', w₀']; linarith
  have hz₀_im : z₀'.im < w₀'.im := by dsimp [z₀', w₀']; linarith
  have hclV₀_Vslit : closure V₀ ⊆ V_slit := by
    rw [Complex.closure_openRectangle hz₀_re hz₀_im]
    refine Subset.trans (fun p hp ↦ ?_) hthick
    rw [mem_rectangle_iff_of_le hz₀_re.le hz₀_im.le] at hp
    have hx_ex : ∃ x ∈ Set.Icc x₁ x₂, |p.re - x| ≤ 2 * η := by
      rcases lt_trichotomy p.re x₁ with hlt | heq | hgt
      · refine ⟨x₁, ⟨le_rfl, hx₁₂.le⟩, ?_⟩
        rw [abs_of_neg (sub_neg.mpr hlt)]
        dsimp [z₀'] at hp
        linarith [hp.1.1]
      · refine ⟨x₁, ⟨le_rfl, hx₁₂.le⟩, ?_⟩
        rw [heq, sub_self, abs_zero]
        linarith
      · rcases le_total p.re x₂ with hle | hgt2
        · refine ⟨p.re, ⟨hgt.le, hle⟩, ?_⟩
          rw [sub_self, abs_zero]
          linarith
        · refine ⟨x₂, ⟨hx₁₂.le, le_rfl⟩, ?_⟩
          rw [abs_of_nonneg (sub_nonneg.mpr hgt2)]
          dsimp [w₀'] at hp
          linarith [hp.1.2]
    obtain ⟨x, hx_Icc, hx_re⟩ := hx_ex
    rw [mem_thickening_iff]
    refine ⟨(x : ℂ), mem_wkbBranchCut_iff.mpr ⟨ofReal_im x, hx_Icc.1, hx_Icc.2⟩, ?_⟩
    rw [dist_eq_norm_sub]
    have hnorm := Complex.norm_le_abs_re_add_abs_im (p - (x : ℂ))
    have him : |p.im| ≤ 2 * δ₀ := by
      dsimp [z₀', w₀'] at hp
      exact abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at hnorm
    have h45 : 2 * η + 2 * δ₀ < δ₁ := by
      dsimp [η, δ₀]
      linarith
    linarith
  have hV₀_Vslit : V₀ ⊆ V_slit := subset_closure.trans hclV₀_Vslit
  have hclV₀_U : closure V₀ ⊆ U := hclV₀_Vslit.trans hV_sub
  have hcut_V₀ : wkbBranchCut x₁ x₂ ⊆ V₀ := by
    intro z hz
    rw [mem_wkbBranchCut_iff] at hz
    rw [Complex.mem_openRectangle_iff]
    dsimp [z₀', w₀']
    exact ⟨⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩,
      by linarith [hz.1], by linarith [hz.1]⟩
  let z₁' : ℂ := ⟨x₁ - η, -δ₀⟩
  let w₁' : ℂ := ⟨x₂ + η, δ₀⟩
  let D₁ : Set ℂ := Complex.openRectangle z₁' w₁'
  let C : Cycle := Complex.rectCycle z₁' w₁'
  have hz₁_re : z₁'.re < w₁'.re := by dsimp [z₁', w₁']; linarith
  have hz₁_im : z₁'.im < w₁'.im := by dsimp [z₁', w₁']; linarith
  have hDC : Complex.IsDomainContour C D₁ := Complex.isDomainContour_rectCycle hz₁_re hz₁_im
  have hcut_D₁ : wkbBranchCut x₁ x₂ ⊆ D₁ := by
    intro z hz
    rw [mem_wkbBranchCut_iff] at hz
    rw [Complex.mem_openRectangle_iff]
    dsimp [z₁', w₁']
    exact ⟨⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩,
      by linarith [hz.1], by linarith [hz.1]⟩
  have hclD₁_V₀ : closure D₁ ⊆ V₀ := by
    rw [Complex.closure_openRectangle hz₁_re hz₁_im]
    intro p hp
    rw [mem_rectangle_iff_of_le hz₁_re.le hz₁_im.le] at hp
    rw [Complex.mem_openRectangle_iff]
    dsimp [z₀', w₀', z₁', w₁'] at hp ⊢
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hC_in : C.IsIn (V₀ \ wkbBranchCut x₁ x₂) := by
    rw [Cycle.isIn_iff]
    intro z hz
    refine ⟨hclD₁_V₀ (hDC.trace_subset_closure hz), fun hz_cut ↦ ?_⟩
    exact hDC.not_mem_trace_of_mem (hcut_D₁ hz_cut) hz
  refine ⟨V₀, Complex.isOpen_openRectangle z₀' w₀', Complex.convex_openRectangle z₀' w₀',
    hclV₀_U, hcut_V₀, S₀, hS₀_diff.mono (sdiff_subset_sdiff_left hV₀_Vslit), ?_, hS₀_neg,
    C, hC_in, hDC.isNullHomologous_of_closure_subset hclD₁_V₀,
    hDC.isNullHomologous_of_closure_subset (hclD₁_V₀.trans (subset_closure.trans hclV₀_U)),
    ?_, ?_⟩
  · intro z hz
    exact hS₀_sq z ⟨hV₀_Vslit hz.1, hz.2⟩
  · exact hDC.windingNumber_eq_one (x₁ : ℂ)
      (hcut_D₁ (mem_wkbBranchCut_iff.mpr ⟨ofReal_im x₁, le_rfl, hx₁₂.le⟩))
  · exact hDC.windingNumber_eq_one (x₂ : ℂ)
      (hcut_D₁ (mem_wkbBranchCut_iff.mpr ⟨ofReal_im x₂, hx₁₂.le, le_rfl⟩))

end BranchJumpAndExistence

end Papers.arxiv_2302_03515
