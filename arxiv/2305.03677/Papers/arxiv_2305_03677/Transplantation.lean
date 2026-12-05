module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll, Yuji Nakatsukasa, Lloyd
   N. Trefethen, "AAA Rational Approximation on a Continuum", arXiv:2305.03677,
   https://arxiv.org/abs/2305.03677, DOI: https://doi.org/10.1137/23m1570508. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
public import PaperLib.NumericalAnalysis.Approximation.Barycentric.Evaluation
public import PaperLib.Order.Interval.Subdivision
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2305_03677.IntervalAAA

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Möbius Transplantation and Non-Interval Domain Constructions for Continuum AAA

This module formalizes the transplantation identities and non-disk / non-interval domain
constructions from Driscoll, Nakatsukasa, and Trefethen, *AAA Rational Approximation on a
Continuum* (`arXiv:2305.03677`, Sections 2, 4, and 5):

1. **General Möbius pullback of second-kind barycentric rational functions**: exact algebraic
   invariance of `NumericalAnalysis.barycentricPolyQuot` under fractional linear transformations
   `z ↦ (a * z + b) / (c * z + d)` with `a * d - b * c ≠ 0`, weight transformation
   `w j ↦ w j * (c * σ j + d)`, matching limit at infinity at `z = -d / c`, and off-support
   denominator non-vanishing / pole preservation.
2. **Scaled Cayley--Möbius `aaaz`/`aaai` transplant** (Section 4, Eq. `\label{moebius}`):
   `aaaiCayley M w = M * (1 + w) / (1 - w)` and `aaaiCayleyInv M z = (z - M) / (z + M)` with
   default parameter `aaaiDefaultScale = 1.207`, bridged directly to
   `Complex.rightHalfPlaneCayley 0 M` and `Complex.rightHalfPlaneCayleyInv 0 M`, establishing
   special-point and pole-at-`-M` correspondences, open unit disk ↔ open right half-plane
   biholomorphism, unit circle minus `{1}` ↔ imaginary axis (with tangent parametrization
   `θ ↦ M * tan (θ / 2) * I`), exterior disk ↔ left half-plane, right-half-plane analyticity of
   disk-analytic transplanted approximants, and `±I` rotation from the real axis to the imaginary
   axis.
3. **Two-branch-point benchmark and clamped-beam scalarized matrix resolvent** (Section 4,
   Eq. `\label{twopts}` and Fig. 15): analyticity of `twoBranchPointFn` on `{z : ℂ | -1 < z.re}`
   and on the closed right half-plane; analyticity, Hurwitz right-half-plane stability, Schwarz
   reflection symmetry, and a concrete `2 × 2` witness for `scalarResolvent`.
4. **Cody--Meinardus--Varga `[-1, 1] ↔ (-∞, 0]` and `[0, ∞) ↔ [-1, 1]` transplants** (Section 2,
   Fig. 5 and Section 5): strict monotonicity, explicit bijections, exponential boundary limit
   `exp ((x - 1) / (x + 1)) → 0` as `x → -1⁺`, and barycentric rational-degree preservation.
5. **Zolotarev two-interval adaptive subdivision and unit-square boundary non-analyticity**
   (Section 5, Fig. 16): disjoint two-interval sample placement on `[a, b] ∪ [c, d]` using
   `Order.IsStrictIntervalSubdivision` with four initial support nodes `{a, b, c, d}`; and on the
   unit-square boundary `{z : ℂ | max |z.re| |z.im| = 1}`, exact agreement of
   `squareCornerFn z = min (z.re + 1) (z.im + 1)` with its three entire branches (`0`,
   `z + 1 - I`, `1 + I - I * z`), local analytic continuation around `-1 - I`, and genuine
   complex non-differentiability on every neighborhood of the other three corners
   `-1 + I`, `1 + I`, `1 - I`.

## Main declarations

* `Papers.arxiv_2305_03677.mobiusTransform`,
  `Papers.arxiv_2305_03677.barycentric_eval_mobiusTransform`,
  `Papers.arxiv_2305_03677.barycentric_eval_mobiusTransform_node`,
  `Papers.arxiv_2305_03677.barycentric_eval_mobiusTransform_pole`,
  `Papers.arxiv_2305_03677.barycentric_denom_mobiusTransform_eq_zero_iff`: general Möbius
  pullback and pole correspondence for barycentric rational functions.
* `Papers.arxiv_2305_03677.aaaiDefaultScale`, `Papers.arxiv_2305_03677.aaaiCayley`,
  `Papers.arxiv_2305_03677.aaaiCayleyInv`,
  `Papers.arxiv_2305_03677.aaaiCayley_eq_rightHalfPlaneCayley`,
  `Papers.arxiv_2305_03677.aaaiCayleyInv_eq_neg_rightHalfPlaneCayleyInv`,
  `Papers.arxiv_2305_03677.aaaiCayley_exp_mul_I`,
  `Papers.arxiv_2305_03677.aaaiCayley_circle_param_tan`,
  `Papers.arxiv_2305_03677.analyticOnNhd_comp_aaaiCayleyInv`,
  `Papers.arxiv_2305_03677.analyticOnNhd_barycentric_comp_aaaiCayleyInv`,
  `Papers.arxiv_2305_03677.aaaiCayleyInv_neg_I_mul_mem_closedBall`,
  `Papers.arxiv_2305_03677.aaaiCayleyInv_I_mul_mem_closedBall`,
  `Papers.arxiv_2305_03677.analyticOnNhd_barycentric_comp_aaaiCayleyInv_neg_I_mul`,
  `Papers.arxiv_2305_03677.analyticOnNhd_barycentric_comp_aaaiCayleyInv_I_mul`: scaled
  Cayley--Möbius transplant and real-axis `±I` rotation.
* `Papers.arxiv_2305_03677.twoBranchPointFn`,
  `Papers.arxiv_2305_03677.analyticOnNhd_twoBranchPointFn`,
  `Papers.arxiv_2305_03677.scalarResolvent`,
  `Papers.arxiv_2305_03677.analyticAt_scalarResolvent`,
  `Papers.arxiv_2305_03677.analyticOnNhd_scalarResolvent_closedRightHalfPlane`,
  `Papers.arxiv_2305_03677.star_scalarResolvent`,
  `Papers.arxiv_2305_03677.scalarResolvent_two_by_two_witness`: two-branch-point and scalarized
  matrix resolvent examples.
* `Papers.arxiv_2305_03677.cmvMap`, `Papers.arxiv_2305_03677.cmvInv`,
  `Papers.arxiv_2305_03677.tendsto_exp_cmvMap_nhdsGT_neg_one`,
  `Papers.arxiv_2305_03677.halfLineToInterval`, `Papers.arxiv_2305_03677.intervalToHalfLine`:
  Cody--Meinardus--Varga and semi-infinite line Möbius transplants.
* `Papers.arxiv_2305_03677.twoIntervalInitNodes`,
  `Papers.arxiv_2305_03677.twoIntervalSample`,
  `Papers.arxiv_2305_03677.unitSquareBoundary`, `Papers.arxiv_2305_03677.squareCornerFn`,
  `Papers.arxiv_2305_03677.squareCornerFn_eq_zero_on_ball_bottomLeft`,
  `Papers.arxiv_2305_03677.not_differentiableAt_of_agree_squareCornerFn_topLeft`,
  `Papers.arxiv_2305_03677.not_differentiableAt_of_agree_squareCornerFn_topRight`,
  `Papers.arxiv_2305_03677.not_differentiableAt_of_agree_squareCornerFn_bottomRight`: Zolotarev
  two-interval sampling and unit-square boundary non-analyticity.

## Source correspondence

`p.tex`:
* Section 2 (lines 467–497, Fig. 5): `cmvMap`, `cmvInv`, `tendsto_exp_cmvMap_nhdsGT_neg_one`.
* Section 4 (lines 781–882, Eq. `\label{moebius}`, Eq. `\label{twopts}`, Fig. 14–15):
  `mobiusTransform`, `barycentric_eval_mobiusTransform`, `aaaiDefaultScale`, `aaaiCayley`,
  `aaaiCayleyInv`, `twoBranchPointLoc`, `twoBranchPointFn`, `scalarResolvent`, and real-axis
  `±I` rotation (`analyticOnNhd_barycentric_comp_aaaiCayleyInv_neg_I_mul`,
  `analyticOnNhd_barycentric_comp_aaaiCayleyInv_I_mul`).
* Section 5 (lines 883–966, Fig. 16): `halfLineToInterval`, `intervalToHalfLine`,
  `twoIntervalInitNodes`, `twoIntervalSample`, `unitSquareBoundary`, `squareCornerFn`, and
  corner analyticity / non-analyticity theorems.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Matrix Metric Polynomial Set Topology
open scoped ComplexConjugate Matrix Real

namespace Papers.arxiv_2305_03677

open PaperLib.NumericalAnalysis

/-! ### 1. General Möbius Pullback of Barycentric Rational Functions -/

section MobiusPullback

variable {𝕜 ι : Type*} [Field 𝕜]

/-- General fractional linear (Möbius) transformation `z ↦ (a * z + b) / (c * z + d)` over a
field `𝕜`. -/
def mobiusTransform (a b c d z : 𝕜) : 𝕜 := (a * z + b) / (c * z + d)

/-- Definitional expansion of `Papers.arxiv_2305_03677.mobiusTransform`. -/
theorem mobiusTransform_def (a b c d : 𝕜) :
    mobiusTransform a b c d = fun z ↦ (a * z + b) / (c * z + d) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.mobiusTransform`. -/
@[simp, grind =]
theorem mobiusTransform_apply (a b c d z : 𝕜) :
    mobiusTransform a b c d z = (a * z + b) / (c * z + d) := rfl

/-- Difference of two values of a Möbius transformation factors out `a * d - b * c`. -/
theorem mobiusTransform_sub_mobiusTransform {a b c d z₁ z₂ : 𝕜}
    (h₁ : c * z₁ + d ≠ 0) (h₂ : c * z₂ + d ≠ 0) :
    mobiusTransform a b c d z₁ - mobiusTransform a b c d z₂ =
      (a * d - b * c) * (z₁ - z₂) / ((c * z₁ + d) * (c * z₂ + d)) := by
  simp only [mobiusTransform_apply]
  rw [div_sub_div _ _ h₁ h₂]
  congr 1
  ring

/-- A nondegenerate Möbius transformation (`a * d - b * c ≠ 0`) is injective away from its pole
`c * z + d = 0`. -/
theorem mobiusTransform_injOn {a b c d : 𝕜} (hdet : a * d - b * c ≠ 0) :
    Set.InjOn (mobiusTransform a b c d) {z : 𝕜 | c * z + d ≠ 0} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have hsub : mobiusTransform a b c d z₁ - mobiusTransform a b c d z₂ = 0 := sub_eq_zero.mpr hEq
  rw [mobiusTransform_sub_mobiusTransform hz₁ hz₂, div_eq_zero_iff] at hsub
  have hnum := hsub.resolve_right (mul_ne_zero hz₁ hz₂)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left hdet)

/-- Pulling back `NumericalAnalysis.barycentricDen` through a nondegenerate Möbius
transformation scales by `(c * z + d) / (a * d - b * c)` and transforms weights to
`j ↦ w j * (c * σ j + d)`. -/
theorem barycentric_denom_mobiusTransform [Fintype ι] {a b c d : 𝕜} (hdet : a * d - b * c ≠ 0)
    {σ s w : ι → 𝕜} (hσ : ∀ j, c * σ j + d ≠ 0) (hs : ∀ j, s j = mobiusTransform a b c d (σ j))
    {z : 𝕜} (hz : c * z + d ≠ 0) (hzσ : ∀ j, z ≠ σ j) :
    barycentricDen Finset.univ s w (mobiusTransform a b c d z) =
      (c * z + d) / (a * d - b * c) *
        barycentricDen Finset.univ σ (fun j ↦ w j * (c * σ j + d)) z := by
  rw [barycentricDen_def, barycentricDen_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hs j, mobiusTransform_sub_mobiusTransform hz (hσ j)]
  have hzj : z - σ j ≠ 0 := sub_ne_zero.mpr (hzσ j)
  have hσj : c * σ j + d ≠ 0 := hσ j
  field_simp [hdet, hz, hσj, hzj]

/-- Pulling back `NumericalAnalysis.barycentricNum` through a nondegenerate Möbius
transformation scales by `(c * z + d) / (a * d - b * c)` and transforms weights to
`j ↦ w j * (c * σ j + d)`. -/
theorem barycentric_num_mobiusTransform [Fintype ι] {a b c d : 𝕜} (hdet : a * d - b * c ≠ 0)
    {σ s w f : ι → 𝕜} (hσ : ∀ j, c * σ j + d ≠ 0) (hs : ∀ j, s j = mobiusTransform a b c d (σ j))
    {z : 𝕜} (hz : c * z + d ≠ 0) (hzσ : ∀ j, z ≠ σ j) :
    barycentricNum Finset.univ s w f (mobiusTransform a b c d z) =
      (c * z + d) / (a * d - b * c) *
        barycentricNum Finset.univ σ (fun j ↦ w j * (c * σ j + d)) f z := by
  rw [barycentricNum_eq_barycentricDen_mul, barycentricNum_eq_barycentricDen_mul,
    barycentric_denom_mobiusTransform hdet hσ hs hz hzσ]
  congr 1
  rw [barycentricDen_def, barycentricDen_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Off-support Möbius pole correspondence on `NumericalAnalysis.barycentricDen`. -/
theorem barycentric_denom_mobiusTransform_eq_zero_iff [Fintype ι] {a b c d : 𝕜}
    (hdet : a * d - b * c ≠ 0) {σ s w : ι → 𝕜} (hσ : ∀ j, c * σ j + d ≠ 0)
    (hs : ∀ j, s j = mobiusTransform a b c d (σ j)) {z : 𝕜} (hz : c * z + d ≠ 0)
    (hzσ : ∀ j, z ≠ σ j) :
    barycentricDen Finset.univ s w (mobiusTransform a b c d z) = 0 ↔
      barycentricDen Finset.univ σ (fun j ↦ w j * (c * σ j + d)) z = 0 := by
  rw [barycentric_denom_mobiusTransform hdet hσ hs hz hzσ, mul_eq_zero]
  exact or_iff_right (div_ne_zero hz hdet)

/-- Off-support Möbius non-vanishing correspondence on `NumericalAnalysis.barycentricDenPoly`. -/
theorem barycentric_clearedDenomPoly_mobiusTransform_eq_zero_iff [Fintype ι] [DecidableEq ι]
    {a b c d : 𝕜} (hdet : a * d - b * c ≠ 0) {σ s w : ι → 𝕜} (hσ : ∀ j, c * σ j + d ≠ 0)
    (hs : ∀ j, s j = mobiusTransform a b c d (σ j)) {z : 𝕜} (hz : c * z + d ≠ 0)
    (hzσ : ∀ j, z ≠ σ j) :
    (barycentricDenPoly Finset.univ s w).eval (mobiusTransform a b c d z) = 0 ↔
      (barycentricDenPoly Finset.univ σ (fun j ↦ w j * (c * σ j + d))).eval z = 0 := by
  have hms : mobiusTransform a b c d z ∉ s '' ↑(Finset.univ : Finset ι) := by
    rintro ⟨j, -, hEq⟩
    rw [hs j] at hEq
    exact hzσ j (mobiusTransform_injOn hdet hz (hσ j) hEq.symm)
  have hz_not : z ∉ σ '' ↑(Finset.univ : Finset ι) := by
    rintro ⟨j, -, hEq⟩
    exact hzσ j hEq.symm
  rw [barycentricDenPoly_eval_eq_zero_iff w hms, barycentricDenPoly_eval_eq_zero_iff _ hz_not]
  exact barycentric_denom_mobiusTransform_eq_zero_iff hdet hσ hs hz hzσ

/-- **Exact Möbius pullback of barycentric rational evaluation** (off support nodes). -/
theorem barycentric_eval_mobiusTransform [Fintype ι] [DecidableEq ι] {a b c d : 𝕜}
    (hdet : a * d - b * c ≠ 0) {σ s w f : ι → 𝕜} (hσ : ∀ j, c * σ j + d ≠ 0)
    (hs : ∀ j, s j = mobiusTransform a b c d (σ j)) {z : 𝕜} (hz : c * z + d ≠ 0)
    (hzσ : ∀ j, z ≠ σ j) :
    barycentricPolyQuot Finset.univ s w f (mobiusTransform a b c d z) =
      barycentricPolyQuot Finset.univ σ (fun j ↦ w j * (c * σ j + d)) f z := by
  have hms : mobiusTransform a b c d z ∉ s '' ↑(Finset.univ : Finset ι) := by
    rintro ⟨j, -, hEq⟩
    rw [hs j] at hEq
    exact hzσ j (mobiusTransform_injOn hdet hz (hσ j) hEq.symm)
  have hz_not : z ∉ σ '' ↑(Finset.univ : Finset ι) := by
    rintro ⟨j, -, hEq⟩
    exact hzσ j hEq.symm
  have hfac : (c * z + d) / (a * d - b * c) ≠ 0 := div_ne_zero hz hdet
  rw [barycentricPolyQuot_eq_barycentricQuot w f hms,
    barycentricPolyQuot_eq_barycentricQuot _ f hz_not,
    barycentricQuot_def, barycentricQuot_def,
    barycentric_num_mobiusTransform hdet hσ hs hz hzσ,
    barycentric_denom_mobiusTransform hdet hσ hs hz hzσ,
    mul_div_mul_left _ _ hfac]

/-- **Möbius pullback at support nodes**. -/
theorem barycentric_eval_mobiusTransform_node [Fintype ι] [DecidableEq ι] {a b c d : 𝕜}
    (hdet : a * d - b * c ≠ 0) {σ s w f : ι → 𝕜} (hσ_inj : Function.Injective σ)
    (hσ : ∀ j, c * σ j + d ≠ 0) (hs : ∀ j, s j = mobiusTransform a b c d (σ j))
    {j : ι} (hwj : w j ≠ 0) :
    barycentricPolyQuot Finset.univ s w f (mobiusTransform a b c d (σ j)) = f j ∧
      barycentricPolyQuot Finset.univ σ (fun k ↦ w k * (c * σ k + d)) f (σ j) = f j := by
  have hs_inj : Function.Injective s := by
    intro i k hik
    rw [hs i, hs k] at hik
    exact hσ_inj (mobiusTransform_injOn hdet (hσ i) (hσ k) hik)
  refine ⟨?_, ?_⟩
  · rw [← hs j]
    exact barycentricPolyQuot_eval_node hs_inj.injOn f (Finset.mem_univ j) hwj
  · exact barycentricPolyQuot_eval_node hσ_inj.injOn f (Finset.mem_univ j)
      (mul_ne_zero hwj (hσ j))

/-- **Möbius pullback at the pole `z = -d / c` mapped to infinity**. -/
theorem barycentric_eval_mobiusTransform_pole [Fintype ι] [DecidableEq ι] {c d : 𝕜} (hc : c ≠ 0)
    {σ w f : ι → 𝕜} (hσ : ∀ j, c * σ j + d ≠ 0) :
    barycentricPolyQuot Finset.univ σ (fun j ↦ w j * (c * σ j + d)) f (-d / c) =
      (∑ j : ι, w j * f j) / ∑ j : ι, w j := by
  have hne : -d / c ∉ σ '' ↑(Finset.univ : Finset ι) := by
    rintro ⟨j, -, hEq⟩
    apply hσ j
    rw [hEq]
    field_simp [hc]
    ring
  have hsub : ∀ j : ι, -d / c - σ j = -(c * σ j + d) / c := fun j ↦ by
    field_simp [hc]
    ring
  have hnum : barycentricNum Finset.univ σ (fun j ↦ w j * (c * σ j + d)) f (-d / c) =
      (-c) * ∑ j : ι, w j * f j := by
    rw [barycentricNum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsub j]
    have hσj : c * σ j + d ≠ 0 := hσ j
    field_simp [hc, hσj]
  have hden : barycentricDen Finset.univ σ (fun j ↦ w j * (c * σ j + d)) (-d / c) =
      (-c) * ∑ j : ι, w j := by
    rw [barycentricDen_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsub j]
    have hσj : c * σ j + d ≠ 0 := hσ j
    field_simp [hc, hσj]
  rw [barycentricPolyQuot_eq_barycentricQuot _ f hne, barycentricQuot_def, hnum, hden,
    mul_div_mul_left _ _ (neg_ne_zero.mpr hc)]

/-- Over a normed field, `NumericalAnalysis.barycentricPolyQuot` converges along
`Bornology.cobounded` to the pulled-back approximant evaluated at `-d / c`. -/
theorem tendsto_barycentric_eval_cobounded_eq_mobiusTransform_pole {𝕜' ι : Type*}
    [NormedField 𝕜'] [Fintype ι] [DecidableEq ι] {c d : 𝕜'} (hc : c ≠ 0)
    {σ w f : ι → 𝕜'} (s : ι → 𝕜') (hσ : ∀ j, c * σ j + d ≠ 0) (hw : ∑ j : ι, w j ≠ 0) :
    Tendsto (barycentricPolyQuot Finset.univ s w f) (Bornology.cobounded 𝕜')
      (𝓝 (barycentricPolyQuot Finset.univ σ
        (fun j ↦ w j * (c * σ j + d)) f (-d / c))) := by
  rw [barycentric_eval_mobiusTransform_pole hc hσ]
  exact tendsto_barycentricPolyQuot_cobounded f hw

end MobiusPullback

/-! ### 2. Scaled Cayley--Möbius `aaaz`/`aaai` Transplant (Section 4, Eq. `\label{moebius}`) -/

section CayleyTransplant

/-- Default scaling constant `M = 1.207` used in `aaai` Cayley transplantation. -/
def aaaiDefaultScale : ℝ := 1.207

/-- Definitional expansion of `Papers.arxiv_2305_03677.aaaiDefaultScale`. -/
theorem aaaiDefaultScale_def : aaaiDefaultScale = 1.207 := rfl

/-- `aaaiDefaultScale` is strictly positive and distinct from `1`. -/
theorem aaaiDefaultScale_pos_and_ne_one : 0 < aaaiDefaultScale ∧ aaaiDefaultScale ≠ 1 := by
  rw [aaaiDefaultScale_def]
  norm_num

/-- Scaled Cayley--Möbius map `w ↦ M * (1 + w) / (1 - w)`. -/
noncomputable def aaaiCayley (M : ℝ) (w : ℂ) : ℂ := (M : ℂ) * (1 + w) / (1 - w)

/-- Inverse scaled Cayley--Möbius map `z ↦ (z - M) / (z + M)`. -/
noncomputable def aaaiCayleyInv (M : ℝ) (z : ℂ) : ℂ := (z - (M : ℂ)) / (z + (M : ℂ))

/-- Definitional expansion of `Papers.arxiv_2305_03677.aaaiCayley`. -/
theorem aaaiCayley_def (M : ℝ) : aaaiCayley M = fun w ↦ (M : ℂ) * (1 + w) / (1 - w) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.aaaiCayley`. -/
@[simp, grind =]
theorem aaaiCayley_apply (M : ℝ) (w : ℂ) : aaaiCayley M w = (M : ℂ) * (1 + w) / (1 - w) := rfl

/-- Definitional expansion of `Papers.arxiv_2305_03677.aaaiCayleyInv`. -/
theorem aaaiCayleyInv_def (M : ℝ) : aaaiCayleyInv M = fun z ↦ (z - (M : ℂ)) / (z + (M : ℂ)) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.aaaiCayleyInv`. -/
@[simp, grind =]
theorem aaaiCayleyInv_apply (M : ℝ) (z : ℂ) : aaaiCayleyInv M z = (z - (M : ℂ)) / (z + (M : ℂ)) :=
  rfl

/-- `aaaiCayley M` is a Möbius transformation with parameters `(M, M, -1, 1)`. -/
theorem aaaiCayley_eq_mobiusTransform (M : ℝ) (w : ℂ) :
    aaaiCayley M w = mobiusTransform (M : ℂ) (M : ℂ) (-1) 1 w := by
  simp only [aaaiCayley_apply, mobiusTransform_apply]
  ring

/-- `aaaiCayleyInv M` is a Möbius transformation with parameters `(1, -M, 1, M)`. -/
theorem aaaiCayleyInv_eq_mobiusTransform (M : ℝ) (z : ℂ) :
    aaaiCayleyInv M z = mobiusTransform 1 (-(M : ℂ)) 1 (M : ℂ) z := by
  simp only [aaaiCayleyInv_apply, mobiusTransform_apply]
  ring

/-- Bridge between `aaaiCayley M` and `Complex.rightHalfPlaneCayley 0 M`:
`aaaiCayley M w = rightHalfPlaneCayley 0 M (-w)`. -/
theorem aaaiCayley_eq_rightHalfPlaneCayley (M : ℝ) (w : ℂ) :
    aaaiCayley M w = Complex.rightHalfPlaneCayley 0 M (-w) := by
  rw [Complex.rightHalfPlaneCayley_apply]
  simp only [aaaiCayley_apply, ofReal_zero, zero_add, sub_neg_eq_add, ← sub_eq_add_neg]

/-- Bridge between `aaaiCayleyInv M` and `Complex.rightHalfPlaneCayleyInv 0 M`:
`aaaiCayleyInv M z = -rightHalfPlaneCayleyInv 0 M z`. -/
theorem aaaiCayleyInv_eq_neg_rightHalfPlaneCayleyInv (M : ℝ) (z : ℂ) :
    aaaiCayleyInv M z = -Complex.rightHalfPlaneCayleyInv 0 M z := by
  rw [Complex.rightHalfPlaneCayleyInv_apply]
  simp only [aaaiCayleyInv_apply, ofReal_zero, sub_zero, ← neg_div]
  ring_nf

/-- `aaaiCayley M` maps `-1` to `0`. -/
theorem aaaiCayley_neg_one (M : ℝ) : aaaiCayley M (-1) = 0 := by simp [aaaiCayley_apply]

/-- `aaaiCayley M` maps `0` to `M`. -/
theorem aaaiCayley_zero (M : ℝ) : aaaiCayley M 0 = (M : ℂ) := by simp [aaaiCayley_apply]

/-- `aaaiCayleyInv M` maps `0` to `-1` when `M ≠ 0`. -/
theorem aaaiCayleyInv_zero {M : ℝ} (hM : M ≠ 0) : aaaiCayleyInv M 0 = -1 := by
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  simp only [aaaiCayleyInv_apply, zero_sub, zero_add, neg_div]
  rw [div_self hMc]

/-- `aaaiCayleyInv M` maps `M` to `0`. -/
theorem aaaiCayleyInv_scale (M : ℝ) : aaaiCayleyInv M (M : ℂ) = 0 := by simp [aaaiCayleyInv_apply]

/-- Vanishing condition `z + M = 0 ↔ z = -M` for the denominator of `aaaiCayleyInv M`. -/
theorem aaaiCayleyInv_denom_eq_zero_iff (M : ℝ) (z : ℂ) :
    z + (M : ℂ) = 0 ↔ z = -(M : ℂ) := add_eq_zero_iff_eq_neg

/-- Left-inverse identity `aaaiCayleyInv M (aaaiCayley M w) = w`. -/
theorem aaaiCayleyInv_aaaiCayley {M : ℝ} (hM : M ≠ 0) {w : ℂ} (hw : 1 - w ≠ 0) :
    aaaiCayleyInv M (aaaiCayley M w) = w := by
  have h1 : 1 + (-w) ≠ 0 := by simpa [← sub_eq_add_neg] using hw
  rw [aaaiCayleyInv_eq_neg_rightHalfPlaneCayleyInv, aaaiCayley_eq_rightHalfPlaneCayley,
    Complex.rightHalfPlaneCayleyInv_rightHalfPlaneCayley hM h1, neg_neg]

/-- Right-inverse identity `aaaiCayley M (aaaiCayleyInv M z) = z`. -/
theorem aaaiCayley_aaaiCayleyInv {M : ℝ} (hM : M ≠ 0) {z : ℂ} (hz : z + (M : ℂ) ≠ 0) :
    aaaiCayley M (aaaiCayleyInv M z) = z := by
  have hz' : (M : ℂ) + (z - (0 : ℝ)) ≠ 0 := by simpa [add_comm] using hz
  rw [aaaiCayley_eq_rightHalfPlaneCayley, aaaiCayleyInv_eq_neg_rightHalfPlaneCayleyInv, neg_neg,
    Complex.rightHalfPlaneCayley_rightHalfPlaneCayleyInv hM hz']

/-- Real part formula for `aaaiCayley M w`. -/
theorem aaaiCayley_re {M : ℝ} {w : ℂ} (hw : 1 - w ≠ 0) :
    (aaaiCayley M w).re = M * (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  have h1 : 1 + (-w) ≠ 0 := by simpa [← sub_eq_add_neg] using hw
  rw [aaaiCayley_eq_rightHalfPlaneCayley, Complex.rightHalfPlaneCayley_re h1, zero_add, norm_neg]
  simp only [← sub_eq_add_neg]

/-- Norm-squared difference identity for `aaaiCayleyInv M`. -/
theorem norm_add_sq_sub_norm_sub_sq (M : ℝ) (z : ℂ) :
    ‖z + (M : ℂ)‖ ^ 2 - ‖z - (M : ℂ)‖ ^ 2 = 4 * M * z.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, sub_re, ofReal_re, add_im, sub_im, ofReal_im, add_zero, sub_zero]
  ring

private theorem one_sub_ne_zero_of_mem_ball {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    1 - w ≠ 0 := by
  have hlt : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hw
  intro h
  have hw1 : w = 1 := by linear_combination -h
  rw [hw1, norm_one] at hlt
  exact lt_irrefl 1 hlt

private theorem add_scale_ne_zero_of_re_nonneg {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : 0 ≤ z.re) :
    z + (M : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [add_re, ofReal_re, zero_re] at hre
  linarith [hM, hz]

/-- For `M > 0`, `aaaiCayley M` maps `Metric.ball 0 1` into `{z : ℂ | 0 < z.re}`. -/
theorem re_aaaiCayley_pos {M : ℝ} (hM : 0 < M) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    0 < (aaaiCayley M w).re := by
  rw [aaaiCayley_eq_rightHalfPlaneCayley]
  have hneg : -w ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hw
  exact Complex.re_rightHalfPlaneCayley_gt hM hneg

/-- For `M > 0`, `aaaiCayleyInv M` maps `{z : ℂ | 0 < z.re}` into `Metric.ball 0 1`. -/
theorem norm_aaaiCayleyInv_lt_one {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : 0 < z.re) :
    ‖aaaiCayleyInv M z‖ < 1 := by
  rw [aaaiCayleyInv_eq_neg_rightHalfPlaneCayleyInv, norm_neg]
  exact Complex.norm_rightHalfPlaneCayleyInv_lt_one hM hz

/-- `aaaiCayley M` is analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_aaaiCayley (M : ℝ) :
    AnalyticOnNhd ℂ (aaaiCayley M) (Metric.ball (0 : ℂ) 1) := by
  intro w hw
  rw [aaaiCayley_def]
  exact (analyticAt_const.mul (analyticAt_const.add analyticAt_id)).div
    (analyticAt_const.sub analyticAt_id) (one_sub_ne_zero_of_mem_ball hw)

/-- For `M > 0`, `aaaiCayleyInv M` is analytic on `{z : ℂ | 0 ≤ z.re}`. -/
theorem analyticOnNhd_aaaiCayleyInv_closedRightHalfPlane {M : ℝ} (hM : 0 < M) :
    AnalyticOnNhd ℂ (aaaiCayleyInv M) {z : ℂ | 0 ≤ z.re} := by
  intro z hz
  rw [aaaiCayleyInv_def]
  exact (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const)
    (add_scale_ne_zero_of_re_nonneg hM hz)

/-- For `M > 0`, `aaaiCayley M` is a bijection from `Metric.ball 0 1` onto `{z : ℂ | 0 < z.re}`. -/
theorem bijOn_aaaiCayley_ball {M : ℝ} (hM : 0 < M) :
    Set.BijOn (aaaiCayley M) (Metric.ball (0 : ℂ) 1) {z : ℂ | 0 < z.re} := by
  refine ⟨fun w hw ↦ re_aaaiCayley_pos hM hw, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ hEq
    have := congrArg (aaaiCayleyInv M) hEq
    rwa [aaaiCayleyInv_aaaiCayley hM.ne' (one_sub_ne_zero_of_mem_ball hw₁),
      aaaiCayleyInv_aaaiCayley hM.ne' (one_sub_ne_zero_of_mem_ball hw₂)] at this
  · intro z hz
    have hz0 : 0 ≤ z.re := le_of_lt hz
    exact ⟨aaaiCayleyInv M z, by simpa [Metric.mem_ball] using norm_aaaiCayleyInv_lt_one hM hz,
      aaaiCayley_aaaiCayleyInv hM.ne' (add_scale_ne_zero_of_re_nonneg hM hz0)⟩

/-- For `M > 0` and any `t : ℝ`, `‖aaaiCayleyInv M (t * I)‖ = 1` and
`aaaiCayleyInv M (t * I) ≠ 1`. -/
theorem norm_aaaiCayleyInv_mul_I {M : ℝ} (hM : 0 < M) (t : ℝ) :
    ‖aaaiCayleyInv M ((t : ℂ) * I)‖ = 1 ∧ aaaiCayleyInv M ((t : ℂ) * I) ≠ 1 := by
  have hre0 : 0 ≤ ((t : ℂ) * I).re := by simp
  have hden : (t : ℂ) * I + (M : ℂ) ≠ 0 := add_scale_ne_zero_of_re_nonneg hM hre0
  have hsq : ‖(t : ℂ) * I + (M : ℂ)‖ ^ 2 - ‖(t : ℂ) * I - (M : ℂ)‖ ^ 2 = 0 := by
    rw [norm_add_sq_sub_norm_sub_sq]
    simp
  have hnorm_eq : ‖(t : ℂ) * I - (M : ℂ)‖ = ‖(t : ℂ) * I + (M : ℂ)‖ := by
    nlinarith [norm_nonneg ((t : ℂ) * I - (M : ℂ)), norm_nonneg ((t : ℂ) * I + (M : ℂ))]
  refine ⟨?_, ?_⟩
  · rw [aaaiCayleyInv_apply, norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hden)]
  · intro h1
    rw [aaaiCayleyInv_apply, div_eq_one_iff_eq hden] at h1
    have hM0 : (2 : ℂ) * (M : ℂ) = 0 := by linear_combination -h1
    exact hM.ne' (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hM0).resolve_left two_ne_zero))

/-- For `M > 0`, `aaaiCayley M` maps `sphere 0 1 \ {1}` bijectively onto `{z : ℂ | z.re = 0}`. -/
theorem bijOn_aaaiCayley_sphere_diff_one {M : ℝ} (hM : 0 < M) :
    Set.BijOn (aaaiCayley M) (Metric.sphere (0 : ℂ) 1 \ {1}) {z : ℂ | z.re = 0} := by
  refine ⟨?_, ?_, ?_⟩
  · intro w ⟨hwS, hw1⟩
    have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hwS
    change (aaaiCayley M w).re = 0
    rw [aaaiCayley_re (sub_ne_zero.mpr (Ne.symm hw1)), hw_norm]
    simp
  · intro w₁ hw₁ w₂ hw₂ hEq
    have := congrArg (aaaiCayleyInv M) hEq
    rwa [aaaiCayleyInv_aaaiCayley hM.ne' (sub_ne_zero.mpr (Ne.symm hw₁.2)),
      aaaiCayleyInv_aaaiCayley hM.ne' (sub_ne_zero.mpr (Ne.symm hw₂.2))] at this
  · intro z hz
    have hzre : (0 : ℝ) ≤ z.re := le_of_eq (Eq.symm hz)
    have hzeq : z = ((z.im : ℝ) : ℂ) * I := Complex.ext (by simpa using hz) (by simp)
    have ⟨hnorm, hne1⟩ := norm_aaaiCayleyInv_mul_I hM z.im
    rw [← hzeq] at hnorm hne1
    refine ⟨aaaiCayleyInv M z, ⟨?_, hne1⟩,
      aaaiCayley_aaaiCayleyInv hM.ne' (add_scale_ne_zero_of_re_nonneg hM hzre)⟩
    simpa [Metric.mem_sphere] using hnorm

/-- Boundary angle formula: for `θ ∈ (-π, π)`, `1 - (-exp (-θ * I)) ≠ 0` and
`aaaiCayley M (-exp (-θ * I)) = (M * Real.tan (θ / 2)) * I`. -/
theorem aaaiCayley_circle_param_tan (M : ℝ) {θ : ℝ} (hθ₁ : -π < θ) (hθ₂ : θ < π) :
    1 - (-Complex.exp (-(θ : ℂ) * I)) ≠ 0 ∧
      aaaiCayley M (-Complex.exp (-(θ : ℂ) * I)) = ((M * Real.tan (θ / 2) : ℝ) : ℂ) * I := by
  have h := Complex.rightHalfPlaneCayley_exp_mul_I 0 M (θ := -θ) (by linarith) (by linarith)
  refine ⟨by simpa [sub_neg_eq_add] using h.1, ?_⟩
  rw [aaaiCayley_eq_rightHalfPlaneCayley, neg_neg]
  simpa [neg_div, Real.tan_neg] using h.2

/-- Tangent boundary formula for `θ ∈ (-π, π)`:
`aaaiCayley M (Complex.exp (((π - θ : ℝ) : ℂ) * I)) = ((M * Real.tan (θ / 2) : ℝ) : ℂ) * I`. -/
theorem aaaiCayley_exp_mul_I (M : ℝ) {θ : ℝ} (hθ₁ : -π < θ) (hθ₂ : θ < π) :
    aaaiCayley M (Complex.exp (((π - θ : ℝ) : ℂ) * I)) = ((M * Real.tan (θ / 2) : ℝ) : ℂ) * I := by
  have hexp : Complex.exp (((π - θ : ℝ) : ℂ) * I) = -Complex.exp (-(θ : ℂ) * I) := by
    rw [ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_eq_mul_inv,
      ← Complex.exp_neg, neg_mul, neg_mul, one_mul]
  rw [hexp]
  exact (aaaiCayley_circle_param_tan M hθ₁ hθ₂).2

/-- Exterior-disk ↔ left-half-plane bijection for `M > 0`. -/
theorem bijOn_aaaiCayley_exterior {M : ℝ} (hM : 0 < M) :
    Set.BijOn (aaaiCayley M) {w : ℂ | 1 < ‖w‖} {z : ℂ | z.re < 0 ∧ z ≠ -(M : ℂ)} := by
  have h1ne : ∀ {w : ℂ}, w ∈ {w : ℂ | 1 < ‖w‖} → 1 - w ≠ 0 := fun {w} hw h ↦ by
    have : w = 1 := by linear_combination -h
    have hw1 : 1 < ‖w‖ := hw
    rw [this, norm_one] at hw1
    exact lt_irrefl 1 hw1
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have h1w := h1ne hw
    refine ⟨?_, ?_⟩
    · rw [aaaiCayley_re h1w]
      have hnum : 1 - ‖w‖ ^ 2 < 0 := by nlinarith [show (1 : ℝ) < ‖w‖ from hw]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hM hnum)
        (sq_pos_of_pos (norm_pos_iff.mpr h1w))
    · intro hEq
      have hM0 : (2 : ℂ) * (M : ℂ) = 0 := by
        rw [aaaiCayley_apply, div_eq_iff h1w] at hEq
        linear_combination hEq
      exact hM.ne' (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hM0).resolve_left two_ne_zero))
  · intro w₁ hw₁ w₂ hw₂ hEq
    have := congrArg (aaaiCayleyInv M) hEq
    rwa [aaaiCayleyInv_aaaiCayley hM.ne' (h1ne hw₁),
      aaaiCayleyInv_aaaiCayley hM.ne' (h1ne hw₂)] at this
  · intro z ⟨hzre, hzM⟩
    have hden : z + (M : ℂ) ≠ 0 := fun h ↦ hzM ((aaaiCayleyInv_denom_eq_zero_iff M z).mp h)
    have hsq : ‖z + (M : ℂ)‖ ^ 2 < ‖z - (M : ℂ)‖ ^ 2 := by
      have h := norm_add_sq_sub_norm_sub_sq M z
      nlinarith
    have hlt : ‖z + (M : ℂ)‖ < ‖z - (M : ℂ)‖ := by
      nlinarith [norm_nonneg (z + (M : ℂ)), norm_nonneg (z - (M : ℂ))]
    have hnorm : 1 < ‖aaaiCayleyInv M z‖ := by
      rw [aaaiCayleyInv_apply, norm_div, one_lt_div (norm_pos_iff.mpr hden)]
      exact hlt
    exact ⟨aaaiCayleyInv M z, hnorm, aaaiCayley_aaaiCayleyInv hM.ne' hden⟩

/-- For `M > 0`, `aaaiCayleyInv M` maps `{z : ℂ | 0 ≤ z.re}` into `Metric.closedBall 0 1`. -/
theorem aaaiCayleyInv_mem_closedBall_of_re_nonneg {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : 0 ≤ z.re) :
    aaaiCayleyInv M z ∈ Metric.closedBall (0 : ℂ) 1 := by
  have hden := add_scale_ne_zero_of_re_nonneg hM hz
  have hsq : ‖z - (M : ℂ)‖ ^ 2 ≤ ‖z + (M : ℂ)‖ ^ 2 := by
    have h := norm_add_sq_sub_norm_sub_sq M z
    nlinarith
  have hle : ‖z - (M : ℂ)‖ ≤ ‖z + (M : ℂ)‖ := by
    nlinarith [norm_nonneg (z - (M : ℂ)), norm_nonneg (z + (M : ℂ))]
  rw [Metric.mem_closedBall, dist_zero_right, aaaiCayleyInv_apply, norm_div]
  exact (div_le_one (norm_pos_iff.mpr hden)).mpr hle

/-- **Right-half-plane analyticity of disk-analytic transplanted approximants**. -/
theorem analyticOnNhd_comp_aaaiCayleyInv {M : ℝ} (hM : 0 < M) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (fun z ↦ g (aaaiCayleyInv M z)) {z : ℂ | 0 ≤ z.re} := fun z hz ↦
  (hg (aaaiCayleyInv M z) (aaaiCayleyInv_mem_closedBall_of_re_nonneg hM hz)).comp
    (analyticOnNhd_aaaiCayleyInv_closedRightHalfPlane hM z hz)

/-- Corollary for pole-free disk barycentric rational approximants transplanted to `{0 ≤ z.re}`. -/
theorem analyticOnNhd_barycentric_comp_aaaiCayleyInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ} (hM : 0 < M) {σ w : ι → ℂ} (f : ι → ℂ)
    (hpole : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      (barycentricDenPoly Finset.univ σ w).eval u ≠ 0) :
    AnalyticOnNhd ℂ (fun z ↦ barycentricPolyQuot Finset.univ σ w f (aaaiCayleyInv M z))
      {z : ℂ | 0 ≤ z.re} :=
  analyticOnNhd_comp_aaaiCayleyInv hM fun u hu ↦
    analyticAt_barycentricPolyQuot f (hpole u hu)

private theorem re_neg_I_mul_nonneg_iff (z : ℂ) : 0 ≤ ((-I) * z).re ↔ 0 ≤ z.im := by simp

private theorem re_I_mul_nonneg_iff (z : ℂ) : 0 ≤ (I * z).re ↔ z.im ≤ 0 := by simp

/-- Real-axis `-I` rotation: `z ↦ aaaiCayleyInv M (-I * z)` maps the closed upper half-plane
into `Metric.closedBall 0 1`. -/
theorem aaaiCayleyInv_neg_I_mul_mem_closedBall {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : 0 ≤ z.im) :
    aaaiCayleyInv M ((-I) * z) ∈ Metric.closedBall (0 : ℂ) 1 :=
  aaaiCayleyInv_mem_closedBall_of_re_nonneg hM ((re_neg_I_mul_nonneg_iff z).mpr hz)

/-- Real-axis `I` rotation: `z ↦ aaaiCayleyInv M (I * z)` maps the closed lower half-plane
into `Metric.closedBall 0 1`. -/
theorem aaaiCayleyInv_I_mul_mem_closedBall {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : z.im ≤ 0) :
    aaaiCayleyInv M (I * z) ∈ Metric.closedBall (0 : ℂ) 1 :=
  aaaiCayleyInv_mem_closedBall_of_re_nonneg hM ((re_I_mul_nonneg_iff z).mpr hz)

private lemma analyticOnNhd_comp_neg_I_mul {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {w : ℂ | 0 ≤ w.re}) :
    AnalyticOnNhd ℂ (fun z ↦ g ((-I) * z)) {z : ℂ | 0 ≤ z.im} := fun z hz ↦
  (hg _ ((re_neg_I_mul_nonneg_iff z).mpr hz)).comp (analyticAt_const.mul analyticAt_id)

private lemma analyticOnNhd_comp_I_mul {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {w : ℂ | 0 ≤ w.re}) :
    AnalyticOnNhd ℂ (fun z ↦ g (I * z)) {z : ℂ | z.im ≤ 0} := fun z hz ↦
  (hg _ ((re_I_mul_nonneg_iff z).mpr hz)).comp (analyticAt_const.mul analyticAt_id)

/-- Upper-half-plane analyticity of a disk-pole-free barycentric rational approximant
transplanted by the `-I` rotation `z ↦ aaaiCayleyInv M (-I * z)`. -/
theorem analyticOnNhd_barycentric_comp_aaaiCayleyInv_neg_I_mul {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : ℝ} (hM : 0 < M) {σ w : ι → ℂ} (f : ι → ℂ)
    (hpole : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      (barycentricDenPoly Finset.univ σ w).eval u ≠ 0) :
    AnalyticOnNhd ℂ (fun z ↦ barycentricPolyQuot Finset.univ σ w f (aaaiCayleyInv M ((-I) * z)))
      {z : ℂ | 0 ≤ z.im} :=
  analyticOnNhd_comp_neg_I_mul (analyticOnNhd_barycentric_comp_aaaiCayleyInv hM f hpole)

/-- Lower-half-plane analyticity of a disk-pole-free barycentric rational approximant
transplanted by the `I` rotation `z ↦ aaaiCayleyInv M (I * z)`. -/
theorem analyticOnNhd_barycentric_comp_aaaiCayleyInv_I_mul {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : ℝ} (hM : 0 < M) {σ w : ι → ℂ} (f : ι → ℂ)
    (hpole : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      (barycentricDenPoly Finset.univ σ w).eval u ≠ 0) :
    AnalyticOnNhd ℂ (fun z ↦ barycentricPolyQuot Finset.univ σ w f (aaaiCayleyInv M (I * z)))
      {z : ℂ | z.im ≤ 0} :=
  analyticOnNhd_comp_I_mul (analyticOnNhd_barycentric_comp_aaaiCayleyInv hM f hpole)

end CayleyTransplant

/-! ### 3. Two-Branch-Point Benchmark and Clamped-Beam Scalarized Matrix Resolvent -/

section RightHalfPlaneExamples

/-- Branch point `a = -1 + 10 * I` of the two-branch-point right-half-plane benchmark. -/
noncomputable def twoBranchPointLoc : ℂ := -1 + 10 * I

/-- Definitional expansion of `Papers.arxiv_2305_03677.twoBranchPointLoc`. -/
theorem twoBranchPointLoc_def : twoBranchPointLoc = -1 + 10 * I := rfl

/-- Two-branch-point benchmark `z ↦ ((z - a) ^ (1 / 2) * (z - star a) ^ (1 / 2))⁻¹`. -/
noncomputable def twoBranchPointFn (z : ℂ) : ℂ :=
  ((z - twoBranchPointLoc) ^ ((1 / 2 : ℂ)) * (z - star twoBranchPointLoc) ^ ((1 / 2 : ℂ)))⁻¹

/-- Definitional expansion of `Papers.arxiv_2305_03677.twoBranchPointFn`. -/
theorem twoBranchPointFn_def :
    twoBranchPointFn = fun z ↦
      ((z - twoBranchPointLoc) ^ ((1 / 2 : ℂ)) *
        (z - star twoBranchPointLoc) ^ ((1 / 2 : ℂ)))⁻¹ := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.twoBranchPointFn`. -/
@[simp, grind =]
theorem twoBranchPointFn_apply (z : ℂ) :
    twoBranchPointFn z =
      ((z - twoBranchPointLoc) ^ ((1 / 2 : ℂ)) *
        (z - star twoBranchPointLoc) ^ ((1 / 2 : ℂ)))⁻¹ := rfl

/-- For `z` with `-1 < z.re`, both `z - a` and `z - conj a` lie in `Complex.slitPlane`. -/
theorem sub_twoBranchPointLoc_mem_slitPlane {z : ℂ} (hz : -1 < z.re) :
    z - twoBranchPointLoc ∈ Complex.slitPlane ∧
      z - star twoBranchPointLoc ∈ Complex.slitPlane := by
  have hre1 : 0 < (z - twoBranchPointLoc).re := by
    rw [twoBranchPointLoc_def]
    simp only [sub_re, add_re, neg_re, one_re, mul_re, I_re, mul_zero, I_im, mul_one, sub_zero,
      add_zero, re_ofNat, im_ofNat]
    linarith
  have hre2 : 0 < (z - star twoBranchPointLoc).re := by
    rw [twoBranchPointLoc_def]
    simp only [star_def, map_add, map_neg, map_one, map_mul, conj_ofNat, conj_I, mul_neg, sub_re,
      add_re, neg_re, one_re, mul_re, re_ofNat, I_re, mul_zero, im_ofNat, I_im, mul_one, sub_zero,
      neg_zero, add_zero]
    linarith
  exact ⟨Or.inl hre1, Or.inl hre2⟩

/-- `twoBranchPointFn` is holomorphic on `{z : ℂ | -1 < z.re}`. -/
theorem analyticOnNhd_twoBranchPointFn :
    AnalyticOnNhd ℂ twoBranchPointFn {z : ℂ | -1 < z.re} := by
  have hopen : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro z hz
  have ⟨hsp1, hsp2⟩ := sub_twoBranchPointLoc_mem_slitPlane hz
  have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ (w - twoBranchPointLoc) ^ ((1 / 2 : ℂ))) z :=
    (differentiableAt_id.sub (differentiableAt_const _)).cpow_const hsp1
  have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ (w - star twoBranchPointLoc) ^ ((1 / 2 : ℂ))) z :=
    (differentiableAt_id.sub (differentiableAt_const _)).cpow_const hsp2
  have hprod_ne : (z - twoBranchPointLoc) ^ ((1 / 2 : ℂ)) *
      (z - star twoBranchPointLoc) ^ ((1 / 2 : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hsp1)))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hsp2)))
  have hd : DifferentiableAt ℂ twoBranchPointFn z := by
    rw [twoBranchPointFn_def]
    exact (hd1.mul hd2).inv hprod_ne
  exact hd.differentiableWithinAt

/-- `twoBranchPointFn` is analytic on `{z : ℂ | 0 ≤ z.re}` (and hence on the imaginary axis). -/
theorem analyticOnNhd_twoBranchPointFn_closedRightHalfPlane :
    AnalyticOnNhd ℂ twoBranchPointFn {z : ℂ | 0 ≤ z.re} :=
  analyticOnNhd_twoBranchPointFn.mono fun _ hz ↦
    lt_of_lt_of_le (by norm_num) (Set.mem_ofPred.mp hz)

/-- Scalarized matrix resolvent `z ↦ bᵀ (z I - A)⁻¹ c`. -/
noncomputable def scalarResolvent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b c : Fin n → ℂ)
    (z : ℂ) : ℂ :=
  dotProduct b ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ *ᵥ c)

/-- Definitional expansion of `Papers.arxiv_2305_03677.scalarResolvent`. -/
theorem scalarResolvent_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b c : Fin n → ℂ) :
    scalarResolvent A b c =
      fun z ↦ dotProduct b ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ *ᵥ c) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.scalarResolvent`. -/
@[simp, grind =]
theorem scalarResolvent_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b c : Fin n → ℂ) (z : ℂ) :
    scalarResolvent A b c z =
      dotProduct b ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ *ᵥ c) := rfl

/-- Rational polynomial-quotient representation
`scalarResolvent A b c z = P.eval z / A.charpoly.eval z`. -/
theorem scalarResolvent_eq_eval_div_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (b c : Fin n → ℂ) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, scalarResolvent A b c z = P.eval z / A.charpoly.eval z := by
  let P : Polynomial ℂ :=
    ∑ i : Fin n, ∑ j : Fin n, Polynomial.C (b i) * A.charmatrix.adjugate i j * Polynomial.C (c j)
  refine ⟨P, fun z ↦ ?_⟩
  have hchar : A.charpoly.eval z = (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det := by
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, hij]
  have hmap : (Polynomial.evalRingHom z).mapMatrix A.charmatrix =
      z • (1 : Matrix (Fin n) (Fin n) ℂ) - A := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [RingHom.mapMatrix_apply, Matrix.charmatrix, Matrix.scalar_apply]
    · simp [RingHom.mapMatrix_apply, Matrix.charmatrix, Matrix.scalar_apply, hij]
  have hadj : ∀ i j : Fin n,
      (A.charmatrix.adjugate i j).eval z =
        (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).adjugate i j := by
    intro i j
    have hm := RingHom.map_adjugate (Polynomial.evalRingHom z) A.charmatrix
    rw [hmap] at hm
    simpa [RingHom.mapMatrix_apply] using congrFun (congrFun hm i) j
  have hPeval : P.eval z =
      dotProduct b ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).adjugate *ᵥ c) := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hadj,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [scalarResolvent_apply, Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec, dotProduct_smul,
    smul_eq_mul, hPeval, hchar, div_eq_inv_mul]

/-- Away from eigenvalues (`(z • 1 - A).det ≠ 0`), `scalarResolvent A b c` is complex-analytic. -/
theorem analyticAt_scalarResolvent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b c : Fin n → ℂ)
    {z : ℂ} (hdet : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det ≠ 0) :
    AnalyticAt ℂ (scalarResolvent A b c) z := by
  obtain ⟨P, hP⟩ := scalarResolvent_eq_eval_div_charpoly A b c
  rw [show scalarResolvent A b c = fun w ↦ P.eval w / A.charpoly.eval w from funext hP]
  have hchar : A.charpoly.eval z ≠ 0 := by
    rw [Matrix.eval_charpoly]
    convert hdet using 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, hij]
  exact (analyticAt_id.aeval_polynomial P).div (analyticAt_id.aeval_polynomial A.charpoly) hchar

/-- Differentiability corollary for `scalarResolvent` away from eigenvalues. -/
theorem differentiableAt_scalarResolvent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b c : Fin n → ℂ)
    {z : ℂ} (hdet : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det ≠ 0) :
    DifferentiableAt ℂ (scalarResolvent A b c) z :=
  (analyticAt_scalarResolvent A b c hdet).differentiableAt

/-- **Hurwitz stability implies right-half-plane analyticity**. -/
theorem analyticOnNhd_scalarResolvent_closedRightHalfPlane {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (b c : Fin n → ℂ)
    (hHurwitz : ∀ μ : ℂ, A.charpoly.IsRoot μ → μ.re < 0) :
    AnalyticOnNhd ℂ (scalarResolvent A b c) {z : ℂ | 0 ≤ z.re} := by
  intro z (hz : 0 ≤ z.re)
  apply analyticAt_scalarResolvent
  intro hdet
  have hroot : A.charpoly.IsRoot z := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
    convert hdet using 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, hij]
  linarith [hHurwitz z hroot]

/-- **Schwarz reflection symmetry of real-data scalarized resolvents**. -/
theorem star_scalarResolvent {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {b c : Fin n → ℂ}
    (hA : ∀ i j, star (A i j) = A i j) (hb : ∀ i, star (b i) = b i) (hc : ∀ i, star (c i) = c i)
    (z : ℂ) :
    star (scalarResolvent A b c z) = scalarResolvent A b c (star z) := by
  have hmap_mat : (starRingEnd ℂ).mapMatrix (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) =
      star z • (1 : Matrix (Fin n) (Fin n) ℂ) - A := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa [RingHom.mapMatrix_apply, Matrix.one_apply, star_def] using hA i i
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, hij, ↓reduceIte, smul_zero, zero_sub, map_neg]
      simpa [star_def] using congrArg Neg.neg (hA i j)
  have hdet_map : star (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det =
      (star z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det := by
    have hm := RingHom.map_det (starRingEnd ℂ) (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)
    rw [hmap_mat] at hm
    simpa [star_def] using hm
  have hadj_map : ∀ i j,
      star ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).adjugate i j) =
        (star z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).adjugate i j := by
    intro i j
    have hm := RingHom.map_adjugate (starRingEnd ℂ) (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)
    rw [hmap_mat] at hm
    simpa [RingHom.mapMatrix_apply, star_def] using congrFun (congrFun hm i) j
  simp only [scalarResolvent_apply, Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec,
    dotProduct_smul, smul_eq_mul, star_mul', star_inv₀, hdet_map]
  congr 1
  simp only [dotProduct, Matrix.mulVec, star_sum, star_mul']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hb i]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hadj_map i j, hc j]

/-- Concrete `2 × 2` Hurwitz-stable real witness for `scalarResolvent`. -/
theorem scalarResolvent_two_by_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-1, -2]
    let b : Fin 2 → ℂ := ![1, 1]
    (∀ μ : ℂ, A.charpoly.IsRoot μ → μ.re < 0) ∧
      AnalyticOnNhd ℂ (scalarResolvent A b b) {z : ℂ | 0 ≤ z.re} ∧
      (∀ z : ℂ, star (scalarResolvent A b b z) = scalarResolvent A b b (star z)) ∧
      scalarResolvent A b b 0 = 3 / 2 := by
  intro A b
  have hchar : A.charpoly = (Polynomial.X - Polynomial.C (-1 : ℂ)) *
      (Polynomial.X - Polynomial.C (-2 : ℂ)) := by
    simp [A, Matrix.charpoly_diagonal, Fin.prod_univ_two]
  have hHurwitz : ∀ μ : ℂ, A.charpoly.IsRoot μ → μ.re < 0 := by
    intro μ hμ
    rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero, sub_eq_zero] at hμ
    rcases hμ with rfl | rfl <;> norm_num
  have hAreal : ∀ i j, star (A i j) = A i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A]
  have hbreal : ∀ i, star (b i) = b i := fun i ↦ by fin_cases i <;> simp [b]
  refine ⟨hHurwitz, analyticOnNhd_scalarResolvent_closedRightHalfPlane A b b hHurwitz,
    star_scalarResolvent hAreal hbreal hbreal, ?_⟩
  have h0 : (0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A = Matrix.diagonal ![1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hinv : (Matrix.diagonal ![(1 : ℂ), 2])⁻¹ = Matrix.diagonal ![1, (2 : ℂ)⁻¹] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  rw [scalarResolvent_apply, h0, hinv]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.diagonal_apply, b,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  norm_num

end RightHalfPlaneExamples

/-! ### 4. Cody--Meinardus--Varga and Semi-Infinite Line Transplants (Section 2 & Section 5) -/

section RealLineTransplants

/-- Cody--Meinardus--Varga Möbius map `x ↦ (x - 1) / (x + 1)` from `(-1, 1]` onto `(-∞, 0]`. -/
noncomputable def cmvMap (x : ℝ) : ℝ := (x - 1) / (x + 1)

/-- Inverse Cody--Meinardus--Varga Möbius map `s ↦ (1 + s) / (1 - s)`. -/
noncomputable def cmvInv (s : ℝ) : ℝ := (1 + s) / (1 - s)

/-- Definitional expansion of `Papers.arxiv_2305_03677.cmvMap`. -/
theorem cmvMap_def : cmvMap = fun x ↦ (x - 1) / (x + 1) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.cmvMap`. -/
@[simp, grind =] theorem cmvMap_apply (x : ℝ) : cmvMap x = (x - 1) / (x + 1) := rfl

/-- Definitional expansion of `Papers.arxiv_2305_03677.cmvInv`. -/
theorem cmvInv_def : cmvInv = fun s ↦ (1 + s) / (1 - s) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.cmvInv`. -/
@[simp, grind =] theorem cmvInv_apply (s : ℝ) : cmvInv s = (1 + s) / (1 - s) := rfl

/-- `cmvMap` is a Möbius transformation with parameters `(1, -1, 1, 1)`. -/
theorem cmvMap_eq_mobiusTransform (x : ℝ) :
    cmvMap x = mobiusTransform (1 : ℝ) (-1) 1 1 x := by
  simp only [cmvMap_apply, mobiusTransform_apply]
  ring

/-- `cmvInv` is a Möbius transformation with parameters `(1, 1, -1, 1)`. -/
theorem cmvInv_eq_mobiusTransform (s : ℝ) :
    cmvInv s = mobiusTransform (1 : ℝ) 1 (-1) 1 s := by
  simp only [cmvInv_apply, mobiusTransform_apply]
  ring

/-- `cmvMap` is strictly increasing on `(-1, 1]`. -/
theorem strictMonoOn_cmvMap : StrictMonoOn cmvMap (Set.Ioc (-1 : ℝ) 1) := by
  intro x hx y hy hxy
  have hx1 : 0 < x + 1 := by linarith [hx.1]
  have hy1 : 0 < y + 1 := by linarith [hy.1]
  simp only [cmvMap_apply]
  rw [div_lt_div_iff₀ hx1 hy1]
  nlinarith

/-- `cmvInv` is strictly increasing on `(-∞, 0]`. -/
theorem strictMonoOn_cmvInv : StrictMonoOn cmvInv (Set.Iic (0 : ℝ)) := by
  intro s hs t ht hst
  have hs1 : 0 < 1 - s := by linarith [Set.mem_Iic.mp hs]
  have ht1 : 0 < 1 - t := by linarith [Set.mem_Iic.mp ht]
  simp only [cmvInv_apply]
  rw [div_lt_div_iff₀ hs1 ht1]
  nlinarith

/-- Left-inverse identity `cmvInv (cmvMap x) = x` for `x ≠ -1`. -/
theorem cmvInv_cmvMap {x : ℝ} (hx : x ≠ -1) : cmvInv (cmvMap x) = x := by
  have hx1 : x + 1 ≠ 0 := fun h ↦ hx (by linarith)
  simp only [cmvInv_apply, cmvMap_apply]
  field_simp [hx1]
  ring

/-- Right-inverse identity `cmvMap (cmvInv s) = s` for `s ≠ 1`. -/
theorem cmvMap_cmvInv {s : ℝ} (hs : s ≠ 1) : cmvMap (cmvInv s) = s := by
  have hs1 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  simp only [cmvMap_apply, cmvInv_apply]
  field_simp [hs1]
  ring

/-- `cmvMap` is a bijection between `Set.Ioc (-1 : ℝ) 1` and `Set.Iic (0 : ℝ)`. -/
theorem bijOn_cmvMap : Set.BijOn cmvMap (Set.Ioc (-1 : ℝ) 1) (Set.Iic (0 : ℝ)) := by
  refine ⟨?_, strictMonoOn_cmvMap.injOn, ?_⟩
  · intro x hx
    have hx1 : 0 < x + 1 := by linarith [hx.1]
    change (x - 1) / (x + 1) ≤ 0
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hx1.le
  · intro s hs
    have hsle : s ≤ 0 := hs
    have hs1 : 0 < 1 - s := by linarith
    refine ⟨cmvInv s, ⟨?_, ?_⟩, cmvMap_cmvInv (by linarith)⟩
    · rw [cmvInv_apply, lt_div_iff₀ hs1]; linarith
    · rw [cmvInv_apply, div_le_iff₀ hs1]; linarith

/-- `cmvInv` is a bijection between `Set.Iic (0 : ℝ)` and `Set.Ioc (-1 : ℝ) 1`. -/
theorem bijOn_cmvInv : Set.BijOn cmvInv (Set.Iic (0 : ℝ)) (Set.Ioc (-1 : ℝ) 1) := by
  refine ⟨?_, strictMonoOn_cmvInv.injOn, ?_⟩
  · intro s hs
    have hsle : s ≤ 0 := hs
    have hs1 : 0 < 1 - s := by linarith
    exact ⟨by rw [cmvInv_apply, lt_div_iff₀ hs1]; linarith,
      by rw [cmvInv_apply, div_le_iff₀ hs1]; linarith⟩
  · intro x hx
    exact ⟨cmvMap x, bijOn_cmvMap.mapsTo hx, cmvInv_cmvMap (ne_of_gt hx.1)⟩

/-- Boundary limit `Real.exp (cmvMap x) → 0` as `x → -1⁺`. -/
theorem tendsto_exp_cmvMap_nhdsGT_neg_one :
    Tendsto (fun x : ℝ ↦ Real.exp (cmvMap x)) (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
  have hcmv : Tendsto cmvMap (𝓝[>] (-1 : ℝ)) atBot := by
    have hadd : Tendsto (fun x : ℝ ↦ x + 1) (𝓝[>] (-1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : (-1 : ℝ) + 1 = 0 := by norm_num
        have hc : Continuous (fun x : ℝ ↦ x + 1) := continuous_id.add continuous_const
        rw [← h0]
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : -1 < x)
        change 0 < x + 1
        linarith
    have hinv : Tendsto (fun x : ℝ ↦ (x + 1)⁻¹) (𝓝[>] (-1 : ℝ)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hadd
    have hmul : Tendsto (fun x : ℝ ↦ (-2 : ℝ) * (x + 1)⁻¹) (𝓝[>] (-1 : ℝ)) atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) hinv
    have hadd1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) + (-2 : ℝ) * (x + 1)⁻¹) (𝓝[>] (-1 : ℝ)) atBot :=
      Filter.tendsto_atBot_add_const_left (𝓝[>] (-1 : ℝ)) (1 : ℝ) hmul
    refine hadd1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : -1 < x)
    have hx1 : x + 1 ≠ 0 := by linarith
    rw [cmvMap_apply]
    field_simp [hx1]
    ring
  exact Real.tendsto_exp_atBot.comp hcmv

/-- Rational-degree preservation under the Cody--Meinardus--Varga transplant. -/
theorem cmv_barycentric_pullback_degree {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ s w f : ι → ℝ} (hσ : ∀ j, σ j + 1 ≠ 0) (hs : ∀ j, s j = cmvMap (σ j))
    {x : ℝ} (hx : x + 1 ≠ 0) (hxσ : ∀ j, x ≠ σ j) :
    barycentricPolyQuot Finset.univ s w f (cmvMap x) =
        barycentricPolyQuot Finset.univ σ (fun j ↦ w j * (σ j + 1)) f x ∧
      (barycentricNumPoly Finset.univ σ (fun j ↦ w j * (σ j + 1)) f).natDegree ≤
        Fintype.card ι - 1 ∧
      (barycentricDenPoly Finset.univ σ (fun j ↦ w j * (σ j + 1))).natDegree ≤
        Fintype.card ι - 1 := by
  have hdet : (1 : ℝ) * 1 - (-1) * 1 ≠ 0 := by norm_num
  have hσ' : ∀ j, (1 : ℝ) * σ j + 1 ≠ 0 := fun j ↦ by simpa using hσ j
  have hs' : ∀ j, s j = mobiusTransform (1 : ℝ) (-1) 1 1 (σ j) := fun j ↦ by
    rw [hs j, cmvMap_eq_mobiusTransform]
  have hx' : (1 : ℝ) * x + 1 ≠ 0 := by simpa using hx
  refine ⟨?_, by simpa using barycentricNumPoly_natDegree_le Finset.univ _ _ _,
    by simpa using barycentricDenPoly_natDegree_le Finset.univ _ _⟩
  rw [cmvMap_eq_mobiusTransform]
  simpa using barycentric_eval_mobiusTransform hdet hσ' hs' hx' hxσ

/-- Möbius transplant `s ↦ (s - 1) / (s + 1)` from `[0, ∞)` onto `[-1, 1)`. -/
noncomputable def halfLineToInterval (s : ℝ) : ℝ := (s - 1) / (s + 1)

/-- Inverse Möbius transplant `x ↦ (1 + x) / (1 - x)` from `[-1, 1)` onto `[0, ∞)`. -/
noncomputable def intervalToHalfLine (x : ℝ) : ℝ := (1 + x) / (1 - x)

/-- Definitional expansion of `Papers.arxiv_2305_03677.halfLineToInterval`. -/
theorem halfLineToInterval_def : halfLineToInterval = fun s ↦ (s - 1) / (s + 1) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.halfLineToInterval`. -/
@[simp, grind =]
theorem halfLineToInterval_apply (s : ℝ) : halfLineToInterval s = (s - 1) / (s + 1) := rfl

/-- Definitional expansion of `Papers.arxiv_2305_03677.intervalToHalfLine`. -/
theorem intervalToHalfLine_def : intervalToHalfLine = fun x ↦ (1 + x) / (1 - x) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.intervalToHalfLine`. -/
@[simp, grind =]
theorem intervalToHalfLine_apply (x : ℝ) : intervalToHalfLine x = (1 + x) / (1 - x) := rfl

/-- Pointwise identification of `halfLineToInterval` with `cmvMap`. -/
theorem halfLineToInterval_eq_cmvMap (s : ℝ) : halfLineToInterval s = cmvMap s := rfl

/-- Pointwise identification of `intervalToHalfLine` with `cmvInv`. -/
theorem intervalToHalfLine_eq_cmvInv (x : ℝ) : intervalToHalfLine x = cmvInv x := rfl

/-- `halfLineToInterval` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_halfLineToInterval : StrictMonoOn halfLineToInterval (Set.Ici (0 : ℝ)) := by
  intro s hs t ht hst
  have hs1 : 0 < s + 1 := by linarith [Set.mem_Ici.mp hs]
  have ht1 : 0 < t + 1 := by linarith [Set.mem_Ici.mp ht]
  simp only [halfLineToInterval_apply]
  rw [div_lt_div_iff₀ hs1 ht1]
  nlinarith

/-- `intervalToHalfLine` is strictly increasing on `[-1, 1)`. -/
theorem strictMonoOn_intervalToHalfLine : StrictMonoOn intervalToHalfLine (Set.Ico (-1 : ℝ) 1) := by
  intro x hx y hy hxy
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  simp only [intervalToHalfLine_apply]
  rw [div_lt_div_iff₀ hx1 hy1]
  nlinarith

/-- Left-inverse identity `intervalToHalfLine (halfLineToInterval s) = s` for `s ≠ -1`. -/
theorem intervalToHalfLine_halfLineToInterval {s : ℝ} (hs : s ≠ -1) :
    intervalToHalfLine (halfLineToInterval s) = s := cmvInv_cmvMap hs

/-- Right-inverse identity `halfLineToInterval (intervalToHalfLine x) = x` for `x ≠ 1`. -/
theorem halfLineToInterval_intervalToHalfLine {x : ℝ} (hx : x ≠ 1) :
    halfLineToInterval (intervalToHalfLine x) = x := cmvMap_cmvInv hx

/-- `halfLineToInterval` is a bijection between `Set.Ici (0 : ℝ)` and `Set.Ico (-1 : ℝ) 1`. -/
theorem bijOn_halfLineToInterval :
    Set.BijOn halfLineToInterval (Set.Ici (0 : ℝ)) (Set.Ico (-1 : ℝ) 1) := by
  refine ⟨?_, strictMonoOn_halfLineToInterval.injOn, ?_⟩
  · intro s hs
    have hs0 : 0 ≤ s := hs
    have hs1 : 0 < s + 1 := by linarith
    exact ⟨by rw [halfLineToInterval_apply, le_div_iff₀ hs1]; linarith,
      by rw [halfLineToInterval_apply, div_lt_iff₀ hs1]; linarith⟩
  · intro x hx
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    refine ⟨intervalToHalfLine x, ?_, halfLineToInterval_intervalToHalfLine (ne_of_lt hx.2)⟩
    change 0 ≤ (1 + x) / (1 - x)
    exact div_nonneg (by linarith [hx.1]) hx1.le

/-- `intervalToHalfLine` is a bijection between `Set.Ico (-1 : ℝ) 1` and `Set.Ici (0 : ℝ)`. -/
theorem bijOn_intervalToHalfLine :
    Set.BijOn intervalToHalfLine (Set.Ico (-1 : ℝ) 1) (Set.Ici (0 : ℝ)) := by
  refine ⟨?_, strictMonoOn_intervalToHalfLine.injOn, ?_⟩
  · intro x hx
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    change 0 ≤ (1 + x) / (1 - x)
    exact div_nonneg (by linarith [hx.1]) hx1.le
  · intro s hs
    exact ⟨halfLineToInterval s, bijOn_halfLineToInterval.mapsTo hs,
      intervalToHalfLine_halfLineToInterval (by linarith [Set.mem_Ici.mp hs])⟩

end RealLineTransplants

/-! ### 5. Zolotarev Two-Interval Domain and Unit-Square Boundary Non-Analyticity (Section 5) -/

section ZolotarevAndSquare

/-- Four initial support nodes `![a, b, c, d]` for Zolotarev two-interval continuum AAA. -/
def twoIntervalInitNodes (a b c d : ℝ) : Fin 4 → ℝ := ![a, b, c, d]

/-- Definitional expansion of `Papers.arxiv_2305_03677.twoIntervalInitNodes`. -/
theorem twoIntervalInitNodes_def (a b c d : ℝ) :
    twoIntervalInitNodes a b c d = ![a, b, c, d] := rfl

/-- For `a < b < c < d`, the four initial support nodes are strictly increasing and give two
initial 1-cell strict subdivisions of `[a, b]` and `[c, d]`. -/
theorem twoIntervalInitNodes_strictMono_and_subdivisions {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    StrictMono (twoIntervalInitNodes a b c d) ∧
      Order.IsStrictIntervalSubdivision (fun i : Fin 2 ↦ if i = 0 then a else b) a b ∧
      Order.IsStrictIntervalSubdivision (fun i : Fin 2 ↦ if i = 0 then c else d) c d := by
  refine ⟨?_, Order.isStrictIntervalSubdivision_two_iff.mpr hab,
    Order.isStrictIntervalSubdivision_two_iff.mpr hcd⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [twoIntervalInitNodes_def] at hij ⊢
  all_goals linarith

/-- Combined adaptive sample map on `[a, b] ∪ [c, d]`. -/
noncomputable def twoIntervalSample {N₁ N₂ k : ℕ} (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ) :
    (Fin N₁ × Fin k) ⊕ (Fin N₂ × Fin k) → ℝ
  | Sum.inl p => intervalSampleGrid s₁ k p
  | Sum.inr p => intervalSampleGrid s₂ k p

/-- Definitional expansion of `Papers.arxiv_2305_03677.twoIntervalSample`. -/
theorem twoIntervalSample_def {N₁ N₂ k : ℕ} (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ) :
    twoIntervalSample s₁ s₂ =
      fun (idx : (Fin N₁ × Fin k) ⊕ (Fin N₂ × Fin k)) ↦ match idx with
        | Sum.inl p => intervalSampleGrid s₁ k p
        | Sum.inr p => intervalSampleGrid s₂ k p := rfl

/-- Left-interval evaluation formula for `Papers.arxiv_2305_03677.twoIntervalSample`. -/
@[simp, grind =]
theorem twoIntervalSample_inl {N₁ N₂ k : ℕ} (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ)
    (p : Fin N₁ × Fin k) :
    twoIntervalSample s₁ s₂ (Sum.inl p) = intervalSampleGrid s₁ k p := rfl

/-- Right-interval evaluation formula for `Papers.arxiv_2305_03677.twoIntervalSample`. -/
@[simp, grind =]
theorem twoIntervalSample_inr {N₁ N₂ k : ℕ} (s₁ : Fin (N₁ + 1) → ℝ) (s₂ : Fin (N₂ + 1) → ℝ)
    (p : Fin N₂ × Fin k) :
    twoIntervalSample s₁ s₂ (Sum.inr p) = intervalSampleGrid s₂ k p := rfl

/-- **Zolotarev two-interval sample separation theorem**. -/
theorem twoIntervalSample_mem_and_disjoint {N₁ N₂ k : ℕ} {a b c d : ℝ}
    (hbc : b < c) {s₁ : Fin (N₁ + 1) → ℝ} {s₂ : Fin (N₂ + 1) → ℝ}
    (hs₁ : Order.IsStrictIntervalSubdivision s₁ a b)
    (hs₂ : Order.IsStrictIntervalSubdivision s₂ c d)
    (idx : (Fin N₁ × Fin k) ⊕ (Fin N₂ × Fin k)) :
    twoIntervalSample s₁ s₂ idx ∈ Set.Ioo a b ∪ Set.Ioo c d ∧
      twoIntervalSample s₁ s₂ idx ∉ Set.range s₁ ∪ Set.range s₂ ∧
      twoIntervalSample s₁ s₂ idx ∉ Set.Icc b c := by
  cases idx with
  | inl p =>
    have hIoo : intervalSampleGrid s₁ k p ∈ Set.Ioo a b := intervalSampleGrid_mem_Ioo hs₁ k p
    refine ⟨Or.inl hIoo, ?_, fun hgap ↦ not_lt_of_ge hgap.1 hIoo.2⟩
    rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · rw [twoIntervalSample_inl] at hj
      exact intervalSampleGrid_ne_support hs₁ k p j hj.symm
    · rw [twoIntervalSample_inl] at hj
      have hjc : c ≤ s₂ j := (hs₂.isIntervalSubdivision.mem_Icc j).1
      linarith [hIoo.2]
  | inr p =>
    have hIoo : intervalSampleGrid s₂ k p ∈ Set.Ioo c d := intervalSampleGrid_mem_Ioo hs₂ k p
    refine ⟨Or.inr hIoo, ?_, fun hgap ↦ not_lt_of_ge hgap.2 hIoo.1⟩
    rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · rw [twoIntervalSample_inr] at hj
      have hjb : s₁ j ≤ b := (hs₁.isIntervalSubdivision.mem_Icc j).2
      linarith [hIoo.1]
    · rw [twoIntervalSample_inr] at hj
      exact intervalSampleGrid_ne_support hs₂ k p j hj.symm

/-- Boundary of the unit square `[-1, 1] × [-1, 1]` in `ℂ`. -/
def unitSquareBoundary : Set ℂ := {z : ℂ | max |z.re| |z.im| = 1}

/-- Definitional expansion of `Papers.arxiv_2305_03677.unitSquareBoundary`. -/
theorem unitSquareBoundary_def : unitSquareBoundary = {z : ℂ | max |z.re| |z.im| = 1} := rfl

/-- Membership characterization for `Papers.arxiv_2305_03677.unitSquareBoundary`. -/
@[simp, grind =]
theorem mem_unitSquareBoundary_iff (z : ℂ) : z ∈ unitSquareBoundary ↔ max |z.re| |z.im| = 1 :=
  Iff.rfl

/-- Corner benchmark `f(z) = min (Re(z + 1)) (Im(z + 1))` on the unit-square boundary. -/
def squareCornerFn (z : ℂ) : ℝ := min (z.re + 1) (z.im + 1)

/-- Definitional expansion of `Papers.arxiv_2305_03677.squareCornerFn`. -/
theorem squareCornerFn_def : squareCornerFn = fun z ↦ min (z.re + 1) (z.im + 1) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.squareCornerFn`. -/
@[simp, grind =]
theorem squareCornerFn_apply (z : ℂ) : squareCornerFn z = min (z.re + 1) (z.im + 1) := rfl

/-- On the bottom and left edges, `squareCornerFn` agrees with `f₁(z) = 0`. -/
theorem squareCornerFn_eq_zero_on_bottom_or_left {z : ℂ} (hz : z ∈ unitSquareBoundary)
    (hbl : z.re = -1 ∨ z.im = -1) :
    (squareCornerFn z : ℂ) = 0 := by
  have hre_ge : -1 ≤ z.re := (abs_le.mp (le_trans (le_max_left _ _) (le_of_eq hz))).1
  have him_ge : -1 ≤ z.im := (abs_le.mp (le_trans (le_max_right _ _) (le_of_eq hz))).1
  rw [squareCornerFn_apply]
  rcases hbl with hre1 | him1
  · rw [hre1]
    simp [min_eq_left (by linarith : (0 : ℝ) ≤ z.im + 1)]
  · rw [him1]
    simp [min_eq_right (by linarith : (0 : ℝ) ≤ z.re + 1)]

/-- On the top edge (`z.im = 1`), `(squareCornerFn z : ℂ) = z + 1 - I`. -/
theorem squareCornerFn_eq_top_branch {z : ℂ} (hz : z ∈ unitSquareBoundary) (htop : z.im = 1) :
    (squareCornerFn z : ℂ) = z + 1 - I := by
  have hre_le : z.re ≤ 1 := (abs_le.mp (le_trans (le_max_left _ _) (le_of_eq hz))).2
  rw [squareCornerFn_apply, htop, min_eq_left (by linarith)]
  exact Complex.ext (by simp) (by simp [htop])

/-- On the right edge (`z.re = 1`), `(squareCornerFn z : ℂ) = 1 + I - I * z`. -/
theorem squareCornerFn_eq_right_branch {z : ℂ} (hz : z ∈ unitSquareBoundary) (hright : z.re = 1) :
    (squareCornerFn z : ℂ) = 1 + I - I * z := by
  have him_le : z.im ≤ 1 := (abs_le.mp (le_trans (le_max_right _ _) (le_of_eq hz))).2
  rw [squareCornerFn_apply, hright, min_eq_right (by linarith)]
  exact Complex.ext (by simp [add_comm]) (by simp [hright])

/-- **No singularity at `-1 - I`**: on `ball (-1 - I) 2 ∩ unitSquareBoundary`,
`squareCornerFn z = 0`. -/
theorem squareCornerFn_eq_zero_on_ball_bottomLeft {z : ℂ}
    (hzB : z ∈ Metric.ball (-1 - I) 2) (hzS : z ∈ unitSquareBoundary) :
    (squareCornerFn z : ℂ) = 0 := by
  have hdist : ‖z - (-1 - I)‖ < 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hzB
  have hre_lt : z.re < 1 := by
    have h1 := Complex.abs_re_le_norm (z - (-1 - I))
    have hre_sub : (z - (-1 - I)).re = z.re + 1 := by simp
    rw [hre_sub] at h1
    linarith [(abs_lt.mp (lt_of_le_of_lt h1 hdist)).2]
  have him_lt : z.im < 1 := by
    have h1 := Complex.abs_im_le_norm (z - (-1 - I))
    have him_sub : (z - (-1 - I)).im = z.im + 1 := by simp
    rw [him_sub] at h1
    linarith [(abs_lt.mp (lt_of_le_of_lt h1 hdist)).2]
  have hmax : |z.re| = 1 ∨ |z.im| = 1 := max_eq_iff.mp hzS |>.imp And.left And.left
  have hbl : z.re = -1 ∨ z.im = -1 := by
    rcases hmax with h1 | h1
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1 with h | h
      · linarith
      · exact Or.inl h
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1 with h | h
      · linarith
      · exact Or.inr h
  exact squareCornerFn_eq_zero_on_bottom_or_left hzS hbl

private theorem deriv_mul_eq_of_eventually_ray {g : ℂ → ℂ} {z₀ v d : ℂ}
    (hg : DifferentiableAt ℂ g z₀)
    (heq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), g (z₀ + (t : ℂ) * v) = g z₀ + (t : ℂ) * d) :
    deriv g z₀ * v = d := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) (0 : ℝ) := Complex.ofRealCLM.hasDerivAt
  have hray : HasDerivWithinAt (fun t : ℝ ↦ z₀ + (t : ℂ) * v) v (Set.Ioi 0) 0 := by
    have h2 : HasDerivAt (fun t : ℝ ↦ z₀ + (t : ℂ) * v) (0 + 1 * v) (0 : ℝ) :=
      (hasDerivAt_const (0 : ℝ) z₀).add (h1.mul_const v)
    simpa using h2.hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun t : ℝ ↦ g (z₀ + (t : ℂ) * v)) (deriv g z₀ * v)
      (Set.Ioi 0) 0 := by
    have hdg : HasDerivAt g (deriv g z₀) (z₀ + ((0 : ℝ) : ℂ) * v) := by simpa using hg.hasDerivAt
    exact hdg.comp_hasDerivWithinAt 0 hray
  have hlin : HasDerivWithinAt (fun t : ℝ ↦ g z₀ + (t : ℂ) * d) d (Set.Ioi 0) 0 := by
    have h2 : HasDerivAt (fun t : ℝ ↦ g z₀ + (t : ℂ) * d) (0 + 1 * d) (0 : ℝ) :=
      (hasDerivAt_const (0 : ℝ) (g z₀)).add (h1.mul_const d)
    simpa using h2.hasDerivWithinAt
  have hlin' : HasDerivWithinAt (fun t : ℝ ↦ g (z₀ + (t : ℂ) * v)) d (Set.Ioi 0) 0 :=
    hlin.congr_of_eventuallyEq heq (by simp)
  exact (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv (Set.Ioi 0) hcomp hlin'

private theorem eventually_ray_mem_ball_and_square (z₀ v : ℂ) {r : ℝ} (hr : 0 < r) (hv : ‖v‖ = 1)
    (hsq : ∀ t ∈ Set.Ioo (0 : ℝ) 2, z₀ + (t : ℂ) * v ∈ unitSquareBoundary) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), z₀ + (t : ℂ) * v ∈ Metric.ball z₀ r ∩ unitSquareBoundary := by
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr two_pos)] with t ht
  refine ⟨?_, hsq t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hv, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
  exact lt_of_lt_of_le ht.2 (min_le_left _ _)

/-- **Genuine singularity at the top-left corner `-1 + I`**. -/
theorem not_differentiableAt_of_agree_squareCornerFn_topLeft {g : ℂ → ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 (-1 + I))
    (hagree : ∀ z ∈ U ∩ unitSquareBoundary, g z = (squareCornerFn z : ℂ)) :
    ¬ DifferentiableAt ℂ g (-1 + I) := by
  intro hg
  obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hcorner : (-1 + I : ℂ) ∈ unitSquareBoundary := by simp [unitSquareBoundary_def]
  have hg0 : g (-1 + I) = 0 := by
    rw [hagree (-1 + I) ⟨hrU (Metric.mem_ball_self hr_pos), hcorner⟩]
    exact squareCornerFn_eq_zero_on_bottom_or_left hcorner (Or.inl (by simp))
  have htop : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), g ((-1 + I) + (t : ℂ) * 1) = g (-1 + I) + (t : ℂ) * 1 := by
    refine (eventually_ray_mem_ball_and_square (-1 + I) 1 hr_pos norm_one fun t ht ↦ ?_).mono
      fun t ⟨hB, hS⟩ ↦ ?_
    · rw [mem_unitSquareBoundary_iff]
      have hre : ((-1 + I) + (t : ℂ) * 1).re = t - 1 := by simp; ring
      have him : ((-1 + I) + (t : ℂ) * 1).im = 1 := by simp
      rw [hre, him, abs_of_pos zero_lt_one]
      exact max_eq_right (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · rw [hagree _ ⟨hrU hB, hS⟩, squareCornerFn_eq_top_branch hS (by simp), hg0]
      ring
  have hleft : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      g ((-1 + I) + (t : ℂ) * (-I)) = g (-1 + I) + (t : ℂ) * 0 := by
    refine (eventually_ray_mem_ball_and_square (-1 + I) (-I) hr_pos (by simp) fun t ht ↦ ?_).mono
      fun t ⟨hB, hS⟩ ↦ ?_
    · rw [mem_unitSquareBoundary_iff]
      have hre : ((-1 + I) + (t : ℂ) * (-I)).re = -1 := by simp
      have him : ((-1 + I) + (t : ℂ) * (-I)).im = 1 - t := by simp; ring
      rw [hre, him, abs_neg, abs_of_pos zero_lt_one]
      exact max_eq_left (abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    · rw [hagree _ ⟨hrU hB, hS⟩, squareCornerFn_eq_zero_on_bottom_or_left hS (Or.inl (by simp)),
        hg0]
      ring
  have hd1 := deriv_mul_eq_of_eventually_ray hg htop
  have hd2 := deriv_mul_eq_of_eventually_ray hg hleft
  rw [mul_one] at hd1
  rw [hd1, one_mul, neg_eq_zero] at hd2
  exact Complex.I_ne_zero hd2

/-- **Genuine singularity at the top-right corner `1 + I`**. -/
theorem not_differentiableAt_of_agree_squareCornerFn_topRight {g : ℂ → ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 (1 + I))
    (hagree : ∀ z ∈ U ∩ unitSquareBoundary, g z = (squareCornerFn z : ℂ)) :
    ¬ DifferentiableAt ℂ g (1 + I) := by
  intro hg
  obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hcorner : (1 + I : ℂ) ∈ unitSquareBoundary := by simp [unitSquareBoundary_def]
  have hg0 : g (1 + I) = 2 := by
    rw [hagree (1 + I) ⟨hrU (Metric.mem_ball_self hr_pos), hcorner⟩,
      squareCornerFn_eq_top_branch hcorner (by simp)]
    ring
  have htop : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      g ((1 + I) + (t : ℂ) * (-1)) = g (1 + I) + (t : ℂ) * (-1) := by
    refine (eventually_ray_mem_ball_and_square (1 + I) (-1) hr_pos (by simp) fun t ht ↦ ?_).mono
      fun t ⟨hB, hS⟩ ↦ ?_
    · rw [mem_unitSquareBoundary_iff]
      have hre : ((1 + I) + (t : ℂ) * (-1)).re = 1 - t := by simp; ring
      have him : ((1 + I) + (t : ℂ) * (-1)).im = 1 := by simp
      rw [hre, him, abs_of_pos zero_lt_one]
      exact max_eq_right (abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    · rw [hagree _ ⟨hrU hB, hS⟩, squareCornerFn_eq_top_branch hS (by simp), hg0]
      ring
  have hright : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      g ((1 + I) + (t : ℂ) * (-I)) = g (1 + I) + (t : ℂ) * (-1) := by
    refine (eventually_ray_mem_ball_and_square (1 + I) (-I) hr_pos (by simp) fun t ht ↦ ?_).mono
      fun t ⟨hB, hS⟩ ↦ ?_
    · rw [mem_unitSquareBoundary_iff]
      have hre : ((1 + I) + (t : ℂ) * (-I)).re = 1 := by simp
      have him : ((1 + I) + (t : ℂ) * (-I)).im = 1 - t := by simp; ring
      rw [hre, him, abs_of_pos zero_lt_one]
      exact max_eq_left (abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    · rw [hagree _ ⟨hrU hB, hS⟩, squareCornerFn_eq_right_branch hS (by simp), hg0]
      calc 1 + I - I * (1 + I + (t : ℂ) * -I)
          = 1 + I - I - I * I + (t : ℂ) * (I * I) := by ring
        _ = 2 + (t : ℂ) * (-1) := by rw [Complex.I_mul_I]; ring
  have hd1 := deriv_mul_eq_of_eventually_ray hg htop
  have hd2 := deriv_mul_eq_of_eventually_ray hg hright
  have hd_eq : deriv g (1 + I) = 1 := by linear_combination -hd1
  rw [hd_eq, one_mul] at hd2
  have hI1 : I = 1 := by linear_combination -hd2
  have him := congrArg Complex.im hI1
  simp at him

/-- **Genuine singularity at the bottom-right corner `1 - I`**. -/
theorem not_differentiableAt_of_agree_squareCornerFn_bottomRight {g : ℂ → ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 (1 - I))
    (hagree : ∀ z ∈ U ∩ unitSquareBoundary, g z = (squareCornerFn z : ℂ)) :
    ¬ DifferentiableAt ℂ g (1 - I) := by
  intro hg
  obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hcorner : (1 - I : ℂ) ∈ unitSquareBoundary := by simp [unitSquareBoundary_def]
  have hg0 : g (1 - I) = 0 := by
    rw [hagree (1 - I) ⟨hrU (Metric.mem_ball_self hr_pos), hcorner⟩]
    exact squareCornerFn_eq_zero_on_bottom_or_left hcorner (Or.inr (by simp))
  have hbot : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      g ((1 - I) + (t : ℂ) * (-1)) = g (1 - I) + (t : ℂ) * 0 := by
    refine (eventually_ray_mem_ball_and_square (1 - I) (-1) hr_pos (by simp) fun t ht ↦ ?_).mono
      fun t ⟨hB, hS⟩ ↦ ?_
    · rw [mem_unitSquareBoundary_iff]
      have hre : ((1 - I) + (t : ℂ) * (-1)).re = 1 - t := by simp; ring
      have him : ((1 - I) + (t : ℂ) * (-1)).im = -1 := by simp
      rw [hre, him, abs_neg, abs_of_pos zero_lt_one]
      exact max_eq_right (abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    · rw [hagree _ ⟨hrU hB, hS⟩,
        squareCornerFn_eq_zero_on_bottom_or_left hS (Or.inr (by simp)), hg0]
      ring
  have hright : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      g ((1 - I) + (t : ℂ) * I) = g (1 - I) + (t : ℂ) * 1 := by
    refine (eventually_ray_mem_ball_and_square (1 - I) I hr_pos (by simp) fun t ht ↦ ?_).mono
      fun t ⟨hB, hS⟩ ↦ ?_
    · rw [mem_unitSquareBoundary_iff]
      have hre : ((1 - I) + (t : ℂ) * I).re = 1 := by simp
      have him : ((1 - I) + (t : ℂ) * I).im = t - 1 := by simp; ring
      rw [hre, him, abs_of_pos zero_lt_one]
      exact max_eq_left (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · rw [hagree _ ⟨hrU hB, hS⟩, squareCornerFn_eq_right_branch hS (by simp), hg0]
      calc 1 + I - I * (1 - I + (t : ℂ) * I)
          = 1 + (I * I) - (t : ℂ) * (I * I) := by ring
        _ = 0 + (t : ℂ) * 1 := by rw [Complex.I_mul_I]; ring
  have hd1 := deriv_mul_eq_of_eventually_ray hg hbot
  have hd2 := deriv_mul_eq_of_eventually_ray hg hright
  have hd0 : deriv g (1 - I) = 0 := by linear_combination -hd1
  rw [hd0, zero_mul] at hd2
  exact zero_ne_one hd2

end ZolotarevAndSquare

end Papers.arxiv_2305_03677
