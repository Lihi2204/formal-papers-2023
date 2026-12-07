module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Becker, Katharina Rauthmann, Lutz
   Pauli, Philipp Knechtges, "An Eigenvalue-Free Implementation of the Log-Conformation
   Formulation", arXiv:2308.09394 (v2), https://arxiv.org/abs/2308.09394, DOI:
   https://doi.org/10.1016/j.jnnfm.2023.105133. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangular Contour Integrals and Cauchy Integral Formula

This module develops general rectangular contour integration (`rectBoundaryIntegral`) and the
Cauchy integral formula on axis-aligned rectangles for Banach-space-valued functions `ℂ → E`,
matching Mathlib's boundary orientation in
`Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable` (arXiv:2308.09394v2),
using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2308_09394.rectBoundaryIntegral`: positively oriented contour integral of a
  function `f : ℂ → E` along the boundary of the rectangle with opposite corners `z₀, w₀ : ℂ`.
* `Papers.arxiv_2308_09394.RectBoundaryIntegrable`: edgewise interval-integrability predicate
  for a function along the four boundary segments of a rectangle.

## Main results

* `Papers.arxiv_2308_09394.rectBoundaryIntegral_sub_inv`: exact evaluation of the winding
  integral around an interior pole `α`, yielding `2 * Real.pi * Complex.I`.
* `Papers.arxiv_2308_09394.rectBoundaryIntegral_sub_inv_smul`: rectangular Cauchy integral
  formula recovering `G α` from its boundary Cauchy integral.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_09394

open Complex MeasureTheory intervalIntegral Set
open scoped Interval

section Definition

variable {E : Type*} [NormedAddCommGroup E]

/-- Contour integral of `f : ℂ → E` around the positively oriented boundary of the axis-aligned
rectangle with opposite corners `z₀` and `w₀`, matching the orientation of
`Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`. -/
def rectBoundaryIntegral [NormedSpace ℂ E] (z₀ w₀ : ℂ) (f : ℂ → E) : E :=
  (∫ x : ℝ in z₀.re..w₀.re, f (x + z₀.im * Complex.I)) -
    (∫ x : ℝ in z₀.re..w₀.re, f (x + w₀.im * Complex.I)) +
    Complex.I • (∫ y : ℝ in z₀.im..w₀.im, f (w₀.re + y * Complex.I)) -
    Complex.I • (∫ y : ℝ in z₀.im..w₀.im, f (z₀.re + y * Complex.I))

/-- Unapplied definitional unfolding of `rectBoundaryIntegral`. -/
theorem rectBoundaryIntegral_def [NormedSpace ℂ E] :
    (rectBoundaryIntegral : ℂ → ℂ → (ℂ → E) → E) = fun z₀ w₀ f ↦
      (∫ x : ℝ in z₀.re..w₀.re, f (x + z₀.im * Complex.I)) -
        (∫ x : ℝ in z₀.re..w₀.re, f (x + w₀.im * Complex.I)) +
        Complex.I • (∫ y : ℝ in z₀.im..w₀.im, f (w₀.re + y * Complex.I)) -
        Complex.I • (∫ y : ℝ in z₀.im..w₀.im, f (z₀.re + y * Complex.I)) := by
  rfl

/-- Pointwise definitional unfolding of `rectBoundaryIntegral`. -/
theorem rectBoundaryIntegral_apply [NormedSpace ℂ E] (z₀ w₀ : ℂ) (f : ℂ → E) :
    rectBoundaryIntegral z₀ w₀ f =
      (∫ x : ℝ in z₀.re..w₀.re, f (x + z₀.im * Complex.I)) -
        (∫ x : ℝ in z₀.re..w₀.re, f (x + w₀.im * Complex.I)) +
        Complex.I • (∫ y : ℝ in z₀.im..w₀.im, f (w₀.re + y * Complex.I)) -
        Complex.I • (∫ y : ℝ in z₀.im..w₀.im, f (z₀.re + y * Complex.I)) := by
  rfl

/-- A function `f : ℂ → E` is integrable along the boundary of the rectangle with opposite
corners `z₀` and `w₀` if its restrictions to each of the four boundary segments are interval
integrable with respect to Lebesgue measure. -/
structure RectBoundaryIntegrable (z₀ w₀ : ℂ) (f : ℂ → E) : Prop where
  /-- Interval integrability along the bottom horizontal edge `x ↦ f (x + z₀.im * I)`. -/
  bottom : IntervalIntegrable (fun x : ℝ ↦ f (x + z₀.im * Complex.I)) volume z₀.re w₀.re
  /-- Interval integrability along the top horizontal edge `x ↦ f (x + w₀.im * I)`. -/
  top : IntervalIntegrable (fun x : ℝ ↦ f (x + w₀.im * Complex.I)) volume z₀.re w₀.re
  /-- Interval integrability along the right vertical edge `y ↦ f (w₀.re + y * I)`. -/
  right : IntervalIntegrable (fun y : ℝ ↦ f (w₀.re + y * Complex.I)) volume z₀.im w₀.im
  /-- Interval integrability along the left vertical edge `y ↦ f (z₀.re + y * I)`. -/
  left : IntervalIntegrable (fun y : ℝ ↦ f (z₀.re + y * Complex.I)) volume z₀.im w₀.im

end Definition

section Integrability

variable {E : Type*} [NormedAddCommGroup E]

/-- Construct `RectBoundaryIntegrable` from `ContinuousOn` along each of the four parameterized
boundary segments. -/
theorem RectBoundaryIntegrable.of_continuousOn_edges {z₀ w₀ : ℂ} {f : ℂ → E}
    (hb : ContinuousOn (fun x : ℝ ↦ f (x + z₀.im * Complex.I)) [[z₀.re, w₀.re]])
    (ht : ContinuousOn (fun x : ℝ ↦ f (x + w₀.im * Complex.I)) [[z₀.re, w₀.re]])
    (hr : ContinuousOn (fun y : ℝ ↦ f (w₀.re + y * Complex.I)) [[z₀.im, w₀.im]])
    (hl : ContinuousOn (fun y : ℝ ↦ f (z₀.re + y * Complex.I)) [[z₀.im, w₀.im]]) :
    RectBoundaryIntegrable z₀ w₀ f where
  bottom := hb.intervalIntegrable
  top := ht.intervalIntegrable
  right := hr.intervalIntegrable
  left := hl.intervalIntegrable

private lemma continuousOn_horiz_edge {z₀ w₀ : ℂ} {f : ℂ → E} {y₀ : ℝ}
    (hy₀ : y₀ ∈ ({z₀.im, w₀.im} : Set ℝ))
    (hc : ContinuousOn f
      ([[z₀.re, w₀.re]] ×ℂ {z₀.im, w₀.im} ∪ {z₀.re, w₀.re} ×ℂ [[z₀.im, w₀.im]])) :
    ContinuousOn (fun x : ℝ ↦ f (x + y₀ * Complex.I)) [[z₀.re, w₀.re]] := by
  refine hc.comp (Continuous.continuousOn (by fun_prop)) fun x hx ↦ Or.inl ⟨?_, ?_⟩
  · simpa using hx
  · simpa using hy₀

private lemma continuousOn_vert_edge {z₀ w₀ : ℂ} {f : ℂ → E} {x₀ : ℝ}
    (hx₀ : x₀ ∈ ({z₀.re, w₀.re} : Set ℝ))
    (hc : ContinuousOn f
      ([[z₀.re, w₀.re]] ×ℂ {z₀.im, w₀.im} ∪ {z₀.re, w₀.re} ×ℂ [[z₀.im, w₀.im]])) :
    ContinuousOn (fun y : ℝ ↦ f (x₀ + y * Complex.I)) [[z₀.im, w₀.im]] := by
  refine hc.comp (Continuous.continuousOn (by fun_prop)) fun y hy ↦ Or.inr ⟨?_, ?_⟩
  · simpa using hx₀
  · simpa using hy

/-- A function continuous on the four boundary edges of a rectangle is `RectBoundaryIntegrable`. -/
theorem RectBoundaryIntegrable.of_continuousOn_boundary {z₀ w₀ : ℂ} {f : ℂ → E}
    (hc : ContinuousOn f
      ([[z₀.re, w₀.re]] ×ℂ {z₀.im, w₀.im} ∪ {z₀.re, w₀.re} ×ℂ [[z₀.im, w₀.im]])) :
    RectBoundaryIntegrable z₀ w₀ f :=
  .of_continuousOn_edges
    (continuousOn_horiz_edge (Or.inl rfl) hc)
    (continuousOn_horiz_edge (Or.inr rfl) hc)
    (continuousOn_vert_edge (Or.inr rfl) hc)
    (continuousOn_vert_edge (Or.inl rfl) hc)

/-- A function continuous on the closed rectangle `[[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]` is
`RectBoundaryIntegrable`. -/
theorem ContinuousOn.rectBoundaryIntegrable {z₀ w₀ : ℂ} {f : ℂ → E}
    (hc : ContinuousOn f ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]])) :
    RectBoundaryIntegrable z₀ w₀ f := by
  refine .of_continuousOn_boundary (hc.mono ?_)
  rintro ζ (⟨hre, him⟩ | ⟨hre, him⟩)
  · refine ⟨hre, ?_⟩
    rcases him with him | him
    · change ζ.im ∈ [[z₀.im, w₀.im]]
      rw [him]
      exact left_mem_uIcc
    · change ζ.im ∈ [[z₀.im, w₀.im]]
      rw [Set.mem_singleton_iff.mp him]
      exact right_mem_uIcc
  · refine ⟨?_, him⟩
    rcases hre with hre | hre
    · change ζ.re ∈ [[z₀.re, w₀.re]]
      rw [hre]
      exact left_mem_uIcc
    · change ζ.re ∈ [[z₀.re, w₀.re]]
      rw [Set.mem_singleton_iff.mp hre]
      exact right_mem_uIcc

/-- Alias for `ContinuousOn.rectBoundaryIntegrable` in the `RectBoundaryIntegrable` namespace. -/
theorem RectBoundaryIntegrable.of_continuousOn {z₀ w₀ : ℂ} {f : ℂ → E}
    (hc : ContinuousOn f ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]])) :
    RectBoundaryIntegrable z₀ w₀ f :=
  ContinuousOn.rectBoundaryIntegrable hc

/-- Scalar multiples of `RectBoundaryIntegrable` functions are `RectBoundaryIntegrable`. -/
theorem RectBoundaryIntegrable.smul [NormedSpace ℂ E] {z₀ w₀ : ℂ} {f : ℂ → E} (c : ℂ)
    (hf : RectBoundaryIntegrable z₀ w₀ f) :
    RectBoundaryIntegrable z₀ w₀ (fun ζ ↦ c • f ζ) where
  bottom := hf.bottom.smul c
  top := hf.top.smul c
  right := hf.right.smul c
  left := hf.left.smul c

/-- Scalar-valued `RectBoundaryIntegrable` functions multiplied by a constant vector remain
`RectBoundaryIntegrable`. -/
theorem RectBoundaryIntegrable.smul_const [NormedSpace ℂ E] {z₀ w₀ : ℂ} {f : ℂ → ℂ}
    (hf : RectBoundaryIntegrable z₀ w₀ f) (a : E) :
    RectBoundaryIntegrable z₀ w₀ (fun ζ ↦ f ζ • a) where
  bottom := IntervalIntegrable.smul_continuousOn hf.bottom continuousOn_const
  top := IntervalIntegrable.smul_continuousOn hf.top continuousOn_const
  right := IntervalIntegrable.smul_continuousOn hf.right continuousOn_const
  left := IntervalIntegrable.smul_continuousOn hf.left continuousOn_const

/-- Negations of `RectBoundaryIntegrable` functions are `RectBoundaryIntegrable`. -/
theorem RectBoundaryIntegrable.neg {z₀ w₀ : ℂ} {f : ℂ → E}
    (hf : RectBoundaryIntegrable z₀ w₀ f) :
    RectBoundaryIntegrable z₀ w₀ (fun ζ ↦ -f ζ) where
  bottom := hf.bottom.neg
  top := hf.top.neg
  right := hf.right.neg
  left := hf.left.neg

/-- Sums of two `RectBoundaryIntegrable` functions are `RectBoundaryIntegrable`. -/
theorem RectBoundaryIntegrable.add {z₀ w₀ : ℂ} {f g : ℂ → E}
    (hf : RectBoundaryIntegrable z₀ w₀ f) (hg : RectBoundaryIntegrable z₀ w₀ g) :
    RectBoundaryIntegrable z₀ w₀ (fun ζ ↦ f ζ + g ζ) where
  bottom := hf.bottom.add hg.bottom
  top := hf.top.add hg.top
  right := hf.right.add hg.right
  left := hf.left.add hg.left

/-- Differences of two `RectBoundaryIntegrable` functions are `RectBoundaryIntegrable`. -/
theorem RectBoundaryIntegrable.sub {z₀ w₀ : ℂ} {f g : ℂ → E}
    (hf : RectBoundaryIntegrable z₀ w₀ f) (hg : RectBoundaryIntegrable z₀ w₀ g) :
    RectBoundaryIntegrable z₀ w₀ (fun ζ ↦ f ζ - g ζ) where
  bottom := hf.bottom.sub hg.bottom
  top := hf.top.sub hg.top
  right := hf.right.sub hg.right
  left := hf.left.sub hg.left

/-- Finite sums of `RectBoundaryIntegrable` functions are `RectBoundaryIntegrable`. -/
theorem RectBoundaryIntegrable.sum {ι : Type*} {z₀ w₀ : ℂ} {s : Finset ι} {f : ι → ℂ → E}
    (hf : ∀ i ∈ s, RectBoundaryIntegrable z₀ w₀ (f i)) :
    RectBoundaryIntegrable z₀ w₀ (fun ζ ↦ ∑ i ∈ s, f i ζ) where
  bottom := by
    rw [show (fun x : ℝ ↦ ∑ i ∈ s, f i (x + z₀.im * Complex.I)) =
      ∑ i ∈ s, fun x : ℝ ↦ f i (x + z₀.im * Complex.I) by ext x; simp]
    exact IntervalIntegrable.sum s fun i hi ↦ (hf i hi).bottom
  top := by
    rw [show (fun x : ℝ ↦ ∑ i ∈ s, f i (x + w₀.im * Complex.I)) =
      ∑ i ∈ s, fun x : ℝ ↦ f i (x + w₀.im * Complex.I) by ext x; simp]
    exact IntervalIntegrable.sum s fun i hi ↦ (hf i hi).top
  right := by
    rw [show (fun y : ℝ ↦ ∑ i ∈ s, f i (w₀.re + y * Complex.I)) =
      ∑ i ∈ s, fun y : ℝ ↦ f i (w₀.re + y * Complex.I) by ext y; simp]
    exact IntervalIntegrable.sum s fun i hi ↦ (hf i hi).right
  left := by
    rw [show (fun y : ℝ ↦ ∑ i ∈ s, f i (z₀.re + y * Complex.I)) =
      ∑ i ∈ s, fun y : ℝ ↦ f i (z₀.re + y * Complex.I) by ext y; simp]
    exact IntervalIntegrable.sum s fun i hi ↦ (hf i hi).left

/-- `RectBoundaryIntegrable` depends only on the values of the function on the four edges. -/
theorem RectBoundaryIntegrable.congr {z₀ w₀ : ℂ} {f g : ℂ → E}
    (hbot : ∀ x ∈ [[z₀.re, w₀.re]], f (x + z₀.im * Complex.I) = g (x + z₀.im * Complex.I))
    (htop : ∀ x ∈ [[z₀.re, w₀.re]], f (x + w₀.im * Complex.I) = g (x + w₀.im * Complex.I))
    (hright : ∀ y ∈ [[z₀.im, w₀.im]], f (w₀.re + y * Complex.I) = g (w₀.re + y * Complex.I))
    (hleft : ∀ y ∈ [[z₀.im, w₀.im]], f (z₀.re + y * Complex.I) = g (z₀.re + y * Complex.I))
    (hf : RectBoundaryIntegrable z₀ w₀ f) :
    RectBoundaryIntegrable z₀ w₀ g where
  bottom := (intervalIntegrable_congr fun x hx ↦ hbot x (uIoc_subset_uIcc hx)).mp hf.bottom
  top := (intervalIntegrable_congr fun x hx ↦ htop x (uIoc_subset_uIcc hx)).mp hf.top
  right := (intervalIntegrable_congr fun y hy ↦ hright y (uIoc_subset_uIcc hy)).mp hf.right
  left := (intervalIntegrable_congr fun y hy ↦ hleft y (uIoc_subset_uIcc hy)).mp hf.left

end Integrability

section Algebra

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Rectangular contour integral of the zero function is zero. -/
@[simp]
theorem rectBoundaryIntegral_zero (z₀ w₀ : ℂ) :
    rectBoundaryIntegral z₀ w₀ (fun _ ↦ (0 : E)) = 0 := by
  simp [rectBoundaryIntegral_apply]

/-- Rectangular contour integral of a constant function vanishes. -/
@[simp]
theorem rectBoundaryIntegral_const (z₀ w₀ : ℂ) (c : E) :
    rectBoundaryIntegral z₀ w₀ (fun _ ↦ c) = 0 := by
  simp [rectBoundaryIntegral_apply]

/-- Rectangular contour integral commutes with negation. -/
theorem rectBoundaryIntegral_neg (z₀ w₀ : ℂ) (f : ℂ → E) :
    rectBoundaryIntegral z₀ w₀ (fun ζ ↦ -f ζ) = -rectBoundaryIntegral z₀ w₀ f := by
  simp only [rectBoundaryIntegral_apply, intervalIntegral.integral_neg, smul_neg]
  abel

/-- Rectangular contour integral is `ℂ`-homogeneous in the integrand. -/
theorem rectBoundaryIntegral_smul (z₀ w₀ : ℂ) (c : ℂ) (f : ℂ → E) :
    rectBoundaryIntegral z₀ w₀ (fun ζ ↦ c • f ζ) = c • rectBoundaryIntegral z₀ w₀ f := by
  simp only [rectBoundaryIntegral_apply, intervalIntegral.integral_smul, smul_sub, smul_add,
    smul_comm Complex.I c]

/-- Rectangular contour integral of a scalar function times a constant vector pulls out the vector
on the right. -/
theorem rectBoundaryIntegral_smul_const [CompleteSpace E] (z₀ w₀ : ℂ) (f : ℂ → ℂ) (a : E) :
    rectBoundaryIntegral z₀ w₀ (fun ζ ↦ f ζ • a) = rectBoundaryIntegral z₀ w₀ f • a := by
  simp only [rectBoundaryIntegral_apply, intervalIntegral.integral_smul_const, smul_smul,
    sub_smul, add_smul, smul_eq_mul]

/-- Rectangular contour integral is additive under `RectBoundaryIntegrable`. -/
theorem rectBoundaryIntegral_add {z₀ w₀ : ℂ} {f g : ℂ → E}
    (hf : RectBoundaryIntegrable z₀ w₀ f) (hg : RectBoundaryIntegrable z₀ w₀ g) :
    rectBoundaryIntegral z₀ w₀ (fun ζ ↦ f ζ + g ζ) =
      rectBoundaryIntegral z₀ w₀ f + rectBoundaryIntegral z₀ w₀ g := by
  simp only [rectBoundaryIntegral_apply]
  rw [intervalIntegral.integral_add hf.bottom hg.bottom,
    intervalIntegral.integral_add hf.top hg.top,
    intervalIntegral.integral_add hf.right hg.right,
    intervalIntegral.integral_add hf.left hg.left, smul_add, smul_add]
  abel

/-- Rectangular contour integral respects subtraction under `RectBoundaryIntegrable`. -/
theorem rectBoundaryIntegral_sub {z₀ w₀ : ℂ} {f g : ℂ → E}
    (hf : RectBoundaryIntegrable z₀ w₀ f) (hg : RectBoundaryIntegrable z₀ w₀ g) :
    rectBoundaryIntegral z₀ w₀ (fun ζ ↦ f ζ - g ζ) =
      rectBoundaryIntegral z₀ w₀ f - rectBoundaryIntegral z₀ w₀ g := by
  simp only [rectBoundaryIntegral_apply]
  rw [intervalIntegral.integral_sub hf.bottom hg.bottom,
    intervalIntegral.integral_sub hf.top hg.top,
    intervalIntegral.integral_sub hf.right hg.right,
    intervalIntegral.integral_sub hf.left hg.left, smul_sub, smul_sub]
  abel

/-- Rectangular contour integral commutes with finite sums of `RectBoundaryIntegrable`
functions. -/
theorem rectBoundaryIntegral_sum {ι : Type*} {z₀ w₀ : ℂ} {s : Finset ι} {f : ι → ℂ → E}
    (hf : ∀ i ∈ s, RectBoundaryIntegrable z₀ w₀ (f i)) :
    rectBoundaryIntegral z₀ w₀ (fun ζ ↦ ∑ i ∈ s, f i ζ) =
      ∑ i ∈ s, rectBoundaryIntegral z₀ w₀ (f i) := by
  simp only [rectBoundaryIntegral_apply]
  rw [intervalIntegral.integral_finsetSum fun i hi ↦ (hf i hi).bottom,
    intervalIntegral.integral_finsetSum fun i hi ↦ (hf i hi).top,
    intervalIntegral.integral_finsetSum fun i hi ↦ (hf i hi).right,
    intervalIntegral.integral_finsetSum fun i hi ↦ (hf i hi).left,
    Finset.smul_sum, Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

/-- Rectangular contour integral depends only on the values of the integrand along the four
boundary edges. -/
theorem rectBoundaryIntegral_congr {z₀ w₀ : ℂ} {f g : ℂ → E}
    (hbot : ∀ x ∈ [[z₀.re, w₀.re]], f (x + z₀.im * Complex.I) = g (x + z₀.im * Complex.I))
    (htop : ∀ x ∈ [[z₀.re, w₀.re]], f (x + w₀.im * Complex.I) = g (x + w₀.im * Complex.I))
    (hright : ∀ y ∈ [[z₀.im, w₀.im]], f (w₀.re + y * Complex.I) = g (w₀.re + y * Complex.I))
    (hleft : ∀ y ∈ [[z₀.im, w₀.im]], f (z₀.re + y * Complex.I) = g (z₀.re + y * Complex.I)) :
    rectBoundaryIntegral z₀ w₀ f = rectBoundaryIntegral z₀ w₀ g := by
  simp only [rectBoundaryIntegral_apply]
  rw [intervalIntegral.integral_congr hbot, intervalIntegral.integral_congr htop,
    intervalIntegral.integral_congr hright, intervalIntegral.integral_congr hleft]

/-- Rectangular contour integral depends only on values on the union of the four edges. -/
theorem rectBoundaryIntegral_congr_of_eqOn {z₀ w₀ : ℂ} {f g : ℂ → E}
    (h : Set.EqOn f g
      ([[z₀.re, w₀.re]] ×ℂ {z₀.im, w₀.im} ∪ {z₀.re, w₀.re} ×ℂ [[z₀.im, w₀.im]])) :
    rectBoundaryIntegral z₀ w₀ f = rectBoundaryIntegral z₀ w₀ g :=
  rectBoundaryIntegral_congr
    (fun x hx ↦ h (Or.inl ⟨by simpa using hx, by simp⟩))
    (fun x hx ↦ h (Or.inl ⟨by simpa using hx, by simp⟩))
    (fun y hy ↦ h (Or.inr ⟨by simp, by simpa using hy⟩))
    (fun y hy ↦ h (Or.inr ⟨by simp, by simpa using hy⟩))

/-- A continuous `ℂ`-linear map commutes with `rectBoundaryIntegral` under
`RectBoundaryIntegrable`. -/
theorem rectBoundaryIntegral_clm_comp [CompleteSpace E] [CompleteSpace F]
    {z₀ w₀ : ℂ} (T : E →L[ℂ] F) {f : ℂ → E} (hf : RectBoundaryIntegrable z₀ w₀ f) :
    rectBoundaryIntegral z₀ w₀ (fun ζ ↦ T (f ζ)) = T (rectBoundaryIntegral z₀ w₀ f) := by
  simp only [rectBoundaryIntegral_apply]
  rw [T.intervalIntegral_comp_comm hf.bottom, T.intervalIntegral_comp_comm hf.top,
    T.intervalIntegral_comp_comm hf.right, T.intervalIntegral_comp_comm hf.left]
  simp only [map_sub, map_add, map_smul]

end Algebra

section CauchyIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Cauchy-Goursat theorem for a rectangle stated via `rectBoundaryIntegral`. -/
theorem rectBoundaryIntegral_eq_zero_of_differentiable_on_off_countable
    (f : ℂ → E) (z₀ w₀ : ℂ) (s : Set ℂ) (hs : s.Countable)
    (hc : ContinuousOn f ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]))
    (hd : ∀ ζ ∈ Ioo (min z₀.re w₀.re) (max z₀.re w₀.re) ×ℂ
      Ioo (min z₀.im w₀.im) (max z₀.im w₀.im) \ s, DifferentiableAt ℂ f ζ) :
    rectBoundaryIntegral z₀ w₀ f = 0 :=
  Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f z₀ w₀ s hs hc hd

private lemma integral_add_mul_I_inv (x₁ x₂ : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (∫ t : ℝ in x₁..x₂, ((t : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
      (((1 / 2 : ℝ) * Real.log (x₂ ^ 2 + y ^ 2) -
        (1 / 2 : ℝ) * Real.log (x₁ ^ 2 + y ^ 2) : ℝ) : ℂ) -
        ((Real.arctan (x₂ / y) - Real.arctan (x₁ / y) : ℝ) : ℂ) * Complex.I := by
  let F : ℝ → ℂ := fun t ↦
    Complex.ofReal ((1 / 2 : ℝ) * Real.log (t ^ 2 + y ^ 2)) -
      Complex.ofReal (Real.arctan (t / y)) * Complex.I
  have hF : ∀ t : ℝ, HasDerivAt F (((t : ℂ) + (y : ℂ) * Complex.I)⁻¹) t := by
    intro t
    have hpos : 0 < t ^ 2 + y ^ 2 := by positivity
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log (s ^ 2 + y ^ 2))
        (t / (t ^ 2 + y ^ 2)) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 + y ^ 2) (2 * t) t := by
        simpa using ((hasDerivAt_pow 2 t).add_const (y ^ 2))
      convert (hsq.log hpos.ne').const_mul (1 / 2 : ℝ) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.arctan (s / y)) (y / (t ^ 2 + y ^ 2)) t := by
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / y) (1 / y) t := (hasDerivAt_id' t).div_const y
      convert hdiv.arctan using 1
      field_simp
      ring
    have h1c : HasDerivAt (fun s : ℝ ↦ Complex.ofReal ((1 / 2 : ℝ) * Real.log (s ^ 2 + y ^ 2)))
        (Complex.ofReal (t / (t ^ 2 + y ^ 2))) t := by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
    have h2c : HasDerivAt (fun s : ℝ ↦ Complex.ofReal (Real.arctan (s / y)) * Complex.I)
        (Complex.ofReal (y / (t ^ 2 + y ^ 2)) * Complex.I) t := by
      have h2r : HasDerivAt (fun s : ℝ ↦ Complex.ofReal (Real.arctan (s / y)))
          (Complex.ofReal (y / (t ^ 2 + y ^ 2))) t := by
        simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h2
      exact h2r.mul_const Complex.I
    have hcomb := h1c.sub h2c
    have hderiv_eq : Complex.ofReal (t / (t ^ 2 + y ^ 2)) -
        Complex.ofReal (y / (t ^ 2 + y ^ 2)) * Complex.I =
        ((t : ℂ) + (y : ℂ) * Complex.I)⁻¹ := by
      rw [eq_comm]
      refine inv_eq_of_mul_eq_one_right ?_
      have hmul : ((t : ℂ) + (y : ℂ) * Complex.I) *
          (Complex.ofReal (t / (t ^ 2 + y ^ 2)) -
            Complex.ofReal (y / (t ^ 2 + y ^ 2)) * Complex.I) =
          Complex.ofReal ((t ^ 2 + y ^ 2) / (t ^ 2 + y ^ 2)) := by
        push_cast
        ring_nf
        simp only [Complex.I_sq]
        ring
      rw [hmul, div_self hpos.ne', Complex.ofReal_one]
    exact hderiv_eq ▸ hcomb
  have hcont : Continuous (fun t : ℝ ↦ ((t : ℂ) + (y : ℂ) * Complex.I)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun t h0 ↦ ?_
    have him : y = 0 := by simpa using congr_arg Complex.im h0
    exact hy him
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
    (hcont.intervalIntegrable x₁ x₂)]
  simp only [F]
  push_cast
  ring

private lemma I_mul_add_mul_I_inv (x s : ℝ) :
    Complex.I * ((x : ℂ) + (s : ℂ) * Complex.I)⁻¹ =
      ((s : ℂ) + ((-x : ℝ) : ℂ) * Complex.I)⁻¹ := by
  by_cases h0 : (x : ℂ) + (s : ℂ) * Complex.I = 0
  · have hre : x = 0 := by simpa using congr_arg Complex.re h0
    have him : s = 0 := by simpa using congr_arg Complex.im h0
    simp [hre, him]
  · rw [eq_comm]
    refine inv_eq_of_mul_eq_one_right ?_
    calc
      ((s : ℂ) + ((-x : ℝ) : ℂ) * Complex.I) *
          (Complex.I * ((x : ℂ) + (s : ℂ) * Complex.I)⁻¹) =
          (Complex.I * ((s : ℂ) + ((-x : ℝ) : ℂ) * Complex.I)) *
            ((x : ℂ) + (s : ℂ) * Complex.I)⁻¹ := by ring
      _ = ((x : ℂ) + (s : ℂ) * Complex.I) * ((x : ℂ) + (s : ℂ) * Complex.I)⁻¹ := by
          congr 1
          push_cast
          ring_nf
          simp only [Complex.I_sq]
          ring
      _ = 1 := mul_inv_cancel₀ h0

/-- Exact evaluation of the rectangular contour integral of `(ζ - α)⁻¹` for an interior pole
`α ∈ Ioo z₀.re w₀.re ×ℂ Ioo z₀.im w₀.im`. -/
theorem rectBoundaryIntegral_sub_inv {z₀ w₀ α : ℂ}
    (hα : α ∈ Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im) :
    rectBoundaryIntegral z₀ w₀ (fun ζ ↦ (ζ - α)⁻¹) = 2 * Real.pi * Complex.I := by
  rcases hα with ⟨⟨hx₁lt, hx₂gt⟩, ⟨hy₁lt, hy₂gt⟩⟩
  set x₁ : ℝ := z₀.re - α.re
  set x₂ : ℝ := w₀.re - α.re
  set y₁ : ℝ := z₀.im - α.im
  set y₂ : ℝ := w₀.im - α.im
  have hx₁ : x₁ < 0 := sub_neg.mpr hx₁lt
  have hx₂ : 0 < x₂ := sub_pos.mpr hx₂gt
  have hy₁ : y₁ < 0 := sub_neg.mpr hy₁lt
  have hy₂ : 0 < y₂ := sub_pos.mpr hy₂gt
  have hshift_h : ∀ (y₀ : ℝ) (x : ℝ),
      ((x : ℂ) + (y₀ : ℂ) * Complex.I - α)⁻¹ =
        (((x - α.re : ℝ) : ℂ) + ((y₀ - α.im : ℝ) : ℂ) * Complex.I)⁻¹ := by
    intro y₀ x
    congr 1
    apply Complex.ext <;> simp
  have hshift_v : ∀ (x₀ : ℝ) (y : ℝ),
      Complex.I • ((x₀ : ℂ) + (y : ℂ) * Complex.I - α)⁻¹ =
        (((y - α.im : ℝ) : ℂ) + ((-(x₀ - α.re) : ℝ) : ℂ) * Complex.I)⁻¹ := by
    intro x₀ y
    rw [smul_eq_mul]
    have hrew : (x₀ : ℂ) + (y : ℂ) * Complex.I - α =
        ((x₀ - α.re : ℝ) : ℂ) + ((y - α.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hrew, I_mul_add_mul_I_inv]
  rw [rectBoundaryIntegral_apply]
  have hb : (∫ x : ℝ in z₀.re..w₀.re, ((x : ℂ) + (z₀.im : ℂ) * Complex.I - α)⁻¹) =
      ∫ t : ℝ in x₁..x₂, ((t : ℂ) + (y₁ : ℂ) * Complex.I)⁻¹ := by
    simp_rw [hshift_h z₀.im]
    exact intervalIntegral.integral_comp_sub_right
      (fun t : ℝ ↦ ((t : ℂ) + (y₁ : ℂ) * Complex.I)⁻¹) α.re
  have ht : (∫ x : ℝ in z₀.re..w₀.re, ((x : ℂ) + (w₀.im : ℂ) * Complex.I - α)⁻¹) =
      ∫ t : ℝ in x₁..x₂, ((t : ℂ) + (y₂ : ℂ) * Complex.I)⁻¹ := by
    simp_rw [hshift_h w₀.im]
    exact intervalIntegral.integral_comp_sub_right
      (fun t : ℝ ↦ ((t : ℂ) + (y₂ : ℂ) * Complex.I)⁻¹) α.re
  have hr : Complex.I • (∫ y : ℝ in z₀.im..w₀.im, ((w₀.re : ℂ) + (y : ℂ) * Complex.I - α)⁻¹) =
      ∫ s : ℝ in y₁..y₂, ((s : ℂ) + ((-x₂ : ℝ) : ℂ) * Complex.I)⁻¹ := by
    rw [← intervalIntegral.integral_smul]
    simp_rw [hshift_v w₀.re]
    exact intervalIntegral.integral_comp_sub_right
      (fun s : ℝ ↦ ((s : ℂ) + ((-x₂ : ℝ) : ℂ) * Complex.I)⁻¹) α.im
  have hl : Complex.I • (∫ y : ℝ in z₀.im..w₀.im, ((z₀.re : ℂ) + (y : ℂ) * Complex.I - α)⁻¹) =
      ∫ s : ℝ in y₁..y₂, ((s : ℂ) + ((-x₁ : ℝ) : ℂ) * Complex.I)⁻¹ := by
    rw [← intervalIntegral.integral_smul]
    simp_rw [hshift_v z₀.re]
    exact intervalIntegral.integral_comp_sub_right
      (fun s : ℝ ↦ ((s : ℂ) + ((-x₁ : ℝ) : ℂ) * Complex.I)⁻¹) α.im
  rw [hb, ht, hr, hl,
    integral_add_mul_I_inv x₁ x₂ hy₁.ne,
    integral_add_mul_I_inv x₁ x₂ hy₂.ne',
    integral_add_mul_I_inv y₁ y₂ (neg_ne_zero.mpr hx₂.ne'),
    integral_add_mul_I_inv y₁ y₂ (neg_ne_zero.mpr hx₁.ne)]
  have hc22 : Real.arctan (x₂ / y₂) + Real.arctan (y₂ / x₂) = Real.pi / 2 := by
    have hpos : 0 < x₂ / y₂ := div_pos hx₂ hy₂
    have hinv : (x₂ / y₂)⁻¹ = y₂ / x₂ := inv_div x₂ y₂
    rw [← hinv, Real.arctan_inv_of_pos hpos]
    ring
  have hc11 : Real.arctan (x₁ / y₁) + Real.arctan (y₁ / x₁) = Real.pi / 2 := by
    have hpos : 0 < x₁ / y₁ := div_pos_of_neg_of_neg hx₁ hy₁
    have hinv : (x₁ / y₁)⁻¹ = y₁ / x₁ := inv_div x₁ y₁
    rw [← hinv, Real.arctan_inv_of_pos hpos]
    ring
  have hc12 : Real.arctan (x₁ / y₂) + Real.arctan (y₂ / x₁) = -(Real.pi / 2) := by
    have hneg : x₁ / y₂ < 0 := div_neg_of_neg_of_pos hx₁ hy₂
    have hinv : (x₁ / y₂)⁻¹ = y₂ / x₁ := inv_div x₁ y₂
    rw [← hinv, Real.arctan_inv_of_neg hneg]
    ring
  have hc21 : Real.arctan (x₂ / y₁) + Real.arctan (y₁ / x₂) = -(Real.pi / 2) := by
    have hneg : x₂ / y₁ < 0 := div_neg_of_pos_of_neg hx₂ hy₁
    have hinv : (x₂ / y₁)⁻¹ = y₁ / x₂ := inv_div x₂ y₁
    rw [← hinv, Real.arctan_inv_of_neg hneg]
    ring
  have hlog : ∀ a b : ℝ, Real.log (a ^ 2 + (-b) ^ 2) = Real.log (b ^ 2 + a ^ 2) := by
    intro a b
    congr 1
    ring
  have harc : ∀ a b : ℝ, Real.arctan (a / -b) = -Real.arctan (a / b) := by
    intro a b
    rw [div_neg, Real.arctan_neg]
  simp only [hlog, harc]
  have him :
      (-(Real.arctan (x₂ / y₁) - Real.arctan (x₁ / y₁)) +
        (Real.arctan (x₂ / y₂) - Real.arctan (x₁ / y₂)) -
        (-Real.arctan (y₂ / x₂) - -Real.arctan (y₁ / x₂)) +
        (-Real.arctan (y₂ / x₁) - -Real.arctan (y₁ / x₁))) =
      2 * Real.pi := by
    linarith [hc22, hc11, hc12, hc21]
  apply Complex.ext
  · simp
    ring
  · simp
    linarith [him]

/-- **Rectangular Cauchy Integral Formula**: if `G : ℂ → E` is continuous on the closed rectangle
`[[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]` and complex differentiable on its interior
`Ioo z₀.re w₀.re ×ℂ Ioo z₀.im w₀.im`, then for every interior point `α` we recover `G α` as
`(2 * π * I)⁻¹ • rectBoundaryIntegral z₀ w₀ (fun ζ ↦ (ζ - α)⁻¹ • G ζ)`. -/
theorem rectBoundaryIntegral_sub_inv_smul [CompleteSpace E]
    {z₀ w₀ α : ℂ} {G : ℂ → E}
    (hα : α ∈ Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im)
    (hc : ContinuousOn G ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]))
    (hd : ∀ ζ ∈ Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im, DifferentiableAt ℂ G ζ) :
    (2 * Real.pi * Complex.I)⁻¹ • rectBoundaryIntegral z₀ w₀ (fun ζ ↦ (ζ - α)⁻¹ • G ζ) =
      G α := by
  have hx_lt : z₀.re < w₀.re := hα.1.1.trans hα.1.2
  have hy_lt : z₀.im < w₀.im := hα.2.1.trans hα.2.2
  have hrect_nhds : [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]] ∈ nhds α := by
    refine mem_nhds_iff.mpr ⟨Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im, ?_,
      isOpen_Ioo.reProdIm isOpen_Ioo, hα⟩
    rintro ζ ⟨hre, him⟩
    exact ⟨Icc_subset_uIcc (Ioo_subset_Icc_self hre), Icc_subset_uIcc (Ioo_subset_Icc_self him)⟩
  let F : ℂ → E := dslope G α
  have hcF : ContinuousOn F ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]) :=
    (continuousOn_dslope hrect_nhds).2 ⟨hc, hd α hα⟩
  have hdF : ∀ ζ ∈ Ioo (min z₀.re w₀.re) (max z₀.re w₀.re) ×ℂ
      Ioo (min z₀.im w₀.im) (max z₀.im w₀.im) \ {α}, DifferentiableAt ℂ F ζ := by
    rintro ζ ⟨⟨hre, him⟩, hne⟩
    rw [min_eq_left hx_lt.le, max_eq_right hx_lt.le] at hre
    rw [min_eq_left hy_lt.le, max_eq_right hy_lt.le] at him
    exact (differentiableAt_dslope_of_ne hne).2 (hd ζ ⟨hre, him⟩)
  have hzero : rectBoundaryIntegral z₀ w₀ F = 0 :=
    rectBoundaryIntegral_eq_zero_of_differentiable_on_off_countable F z₀ w₀ {α}
      (Set.countable_singleton α) hcF hdF
  have hbot_ne : ∀ x : ℝ, (x : ℂ) + (z₀.im : ℂ) * Complex.I ≠ α := fun x h ↦
    hα.2.1.ne (by simpa using congr_arg Complex.im h)
  have htop_ne : ∀ x : ℝ, (x : ℂ) + (w₀.im : ℂ) * Complex.I ≠ α := fun x h ↦
    hα.2.2.ne' (by simpa using congr_arg Complex.im h)
  have hright_ne : ∀ y : ℝ, (w₀.re : ℂ) + (y : ℂ) * Complex.I ≠ α := fun y h ↦
    hα.1.2.ne' (by simpa using congr_arg Complex.re h)
  have hleft_ne : ∀ y : ℝ, (z₀.re : ℂ) + (y : ℂ) * Complex.I ≠ α := fun y h ↦
    hα.1.1.ne (by simpa using congr_arg Complex.re h)
  have hF_eq : ∀ ζ : ℂ, ζ ≠ α → F ζ = (ζ - α)⁻¹ • G ζ - (ζ - α)⁻¹ • G α := by
    intro ζ hne
    simp only [F, dslope_of_ne _ hne, slope_def_module, smul_sub]
  have hcongr : rectBoundaryIntegral z₀ w₀ F =
      rectBoundaryIntegral z₀ w₀ (fun ζ ↦ (ζ - α)⁻¹ • G ζ - (ζ - α)⁻¹ • G α) :=
    rectBoundaryIntegral_congr
      (fun x _ ↦ hF_eq _ (hbot_ne x))
      (fun x _ ↦ hF_eq _ (htop_ne x))
      (fun y _ ↦ hF_eq _ (hright_ne y))
      (fun y _ ↦ hF_eq _ (hleft_ne y))
  have hinv_int : RectBoundaryIntegrable z₀ w₀ (fun ζ ↦ (ζ - α)⁻¹) := by
    refine .of_continuousOn_edges ?_ ?_ ?_ ?_
    · exact ((Continuous.continuousOn (by fun_prop)).inv₀ fun x _ ↦
        sub_ne_zero.mpr (hbot_ne x))
    · exact ((Continuous.continuousOn (by fun_prop)).inv₀ fun x _ ↦
        sub_ne_zero.mpr (htop_ne x))
    · exact ((Continuous.continuousOn (by fun_prop)).inv₀ fun y _ ↦
        sub_ne_zero.mpr (hright_ne y))
    · exact ((Continuous.continuousOn (by fun_prop)).inv₀ fun y _ ↦
        sub_ne_zero.mpr (hleft_ne y))
  have hG_int : RectBoundaryIntegrable z₀ w₀ (fun ζ ↦ (ζ - α)⁻¹ • G ζ) := by
    refine .of_continuousOn_edges ?_ ?_ ?_ ?_
    · exact (((Continuous.continuousOn (by fun_prop)).inv₀ fun x _ ↦
        sub_ne_zero.mpr (hbot_ne x)).smul
        (hc.comp (Continuous.continuousOn (by fun_prop)) fun x hx ↦
          ⟨by simpa using hx, by simp [left_mem_uIcc]⟩))
    · exact (((Continuous.continuousOn (by fun_prop)).inv₀ fun x _ ↦
        sub_ne_zero.mpr (htop_ne x)).smul
        (hc.comp (Continuous.continuousOn (by fun_prop)) fun x hx ↦
          ⟨by simpa using hx, by simp [right_mem_uIcc]⟩))
    · exact (((Continuous.continuousOn (by fun_prop)).inv₀ fun y _ ↦
        sub_ne_zero.mpr (hright_ne y)).smul
        (hc.comp (Continuous.continuousOn (by fun_prop)) fun y hy ↦
          ⟨by simp [right_mem_uIcc], by simpa using hy⟩))
    · exact (((Continuous.continuousOn (by fun_prop)).inv₀ fun y _ ↦
        sub_ne_zero.mpr (hleft_ne y)).smul
        (hc.comp (Continuous.continuousOn (by fun_prop)) fun y hy ↦
          ⟨by simp [left_mem_uIcc], by simpa using hy⟩))
  have hconst_int : RectBoundaryIntegrable z₀ w₀ (fun ζ ↦ (ζ - α)⁻¹ • G α) :=
    hinv_int.smul_const (G α)
  rw [hzero, rectBoundaryIntegral_sub hG_int hconst_int] at hcongr
  have heq : rectBoundaryIntegral z₀ w₀ (fun ζ ↦ (ζ - α)⁻¹ • G ζ) =
      (2 * Real.pi * Complex.I) • G α := by
    have hsub := sub_eq_zero.mp hcongr.symm
    rw [hsub, rectBoundaryIntegral_smul_const, rectBoundaryIntegral_sub_inv hα]
  rw [heq, inv_smul_smul₀]
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- Unscaled form of the rectangular Cauchy integral formula:
`rectBoundaryIntegral z₀ w₀ (fun ζ ↦ (ζ - α)⁻¹ • G ζ) = (2 * π * I) • G α`. -/
theorem rectBoundaryIntegral_sub_inv_smul_eq [CompleteSpace E]
    {z₀ w₀ α : ℂ} {G : ℂ → E}
    (hα : α ∈ Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im)
    (hc : ContinuousOn G ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]))
    (hd : ∀ ζ ∈ Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im, DifferentiableAt ℂ G ζ) :
    rectBoundaryIntegral z₀ w₀ (fun ζ ↦ (ζ - α)⁻¹ • G ζ) =
      (2 * Real.pi * Complex.I) • G α := by
  rw [← rectBoundaryIntegral_sub_inv_smul hα hc hd, smul_inv_smul₀]
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

end CauchyIntegral

end Papers.arxiv_2308_09394
