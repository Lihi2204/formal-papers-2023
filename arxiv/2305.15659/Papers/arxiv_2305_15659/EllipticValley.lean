module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ali Jadbabaie, Suvrit Sra,
   "How to escape sharp minima with random perturbations", arXiv:2305.15659 (v1),
   https://arxiv.org/abs/2305.15659v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2305_15659.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Compact Elliptic Valley Joint Non-Vacuity Witness

This module constructs a compact, two-dimensional, `n = 2` empirical-risk valley objective on
`EuclideanSpace ℝ (Fin 2)` whose global-minima set is the ellipse `X⋆ = {x | x₁² + 2 x₂² = 2}`.
Because `Metric.cthickening (1 / 4) ellipseXStar` is compact and bounded away from the origin,
this single concrete system simultaneously instantiates `LocalMinimaNeighborhood`,
`SmoothnessBounds`, `EmpiricalRiskLoss` (`n = 2`), `SampleSmoothnessBounds`, flat and non-flat
local minima on `X⋆`, and trajectory-wise nonvanishing sample gradients for Sharpness-Aware
Perturbation under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_15659.ellipseQ`, `Papers.arxiv_2305_15659.ellipsePred`,
  `Papers.arxiv_2305_15659.ellipseLabel`, `Papers.arxiv_2305_15659.ellipseScalarLoss`,
  `Papers.arxiv_2305_15659.ellipseSampleLoss`, `Papers.arxiv_2305_15659.ellipseLoss`:
  the `d = 2, n = 2` empirical risk objective `(5 / 4) * (x₁² + 2 x₂² - 2)²`.
- `Papers.arxiv_2305_15659.ellipseXStar`: the compact ellipse `{x | x₁² + 2 x₂² = 2}`.
- `Papers.arxiv_2305_15659.ellipseFlatPos`, `Papers.arxiv_2305_15659.ellipseSharp`:
  flat local minimum `(√2, 0)` and sharp local minimum `(1, 1 / √2)` on `ellipseXStar`.
- `Papers.arxiv_2305_15659.ellipsePhi`: closed-form negative gradient-flow limit map on
  `{x | x ≠ 0}`.
- `Papers.arxiv_2305_15659.localMinimaNeighborhood_ellipse`,
  `Papers.arxiv_2305_15659.smoothnessBounds_ellipse`,
  `Papers.arxiv_2305_15659.empiricalRiskLoss_ellipse`,
  `Papers.arxiv_2305_15659.sampleSmoothnessBounds_ellipse`: joint Theorem 1 & Theorem 2
  witnesses.
- `Papers.arxiv_2305_15659.isFlatLocalMin_ellipseFlatPos`,
  `Papers.arxiv_2305_15659.not_isFlatLocalMin_ellipseSharp`: flatness classification.
- `Papers.arxiv_2305_15659.samIterate_sampleGrad_ne_zero_ellipse`,
  `Papers.arxiv_2305_15659.ellipticValley_joint_witness`: trajectory-wise Remark 2
  nonvanishing sample gradients and full joint non-vacuity witness.

## Source correspondence

- Local neighborhood assumption, empirical risk,
  well-defined sample gradient direction, and main guarantees: `main_ICML.tex`
  (Sections 2.2, 3, 4, and Appendix A).

## Formalization Notes

None.
-/

open Filter Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

public section

namespace Papers.arxiv_2305_15659

section Definitions

/-- Quadratic form `q(x) = x₁² + 2 x₂²` defining the elliptic valley. -/
@[expose] def ellipseQ (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x.ofLp 0 ^ 2 + 2 * x.ofLp 1 ^ 2
/-- Unfolding lemma for `ellipseQ`. -/
theorem ellipseQ_def :
    ellipseQ = fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 ^ 2 + 2 * x.ofLp 1 ^ 2 := rfl
/-- Evaluation of `ellipseQ`. -/
@[simp] theorem ellipseQ_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ellipseQ x = x.ofLp 0 ^ 2 + 2 * x.ofLp 1 ^ 2 := rfl

/-- Model prediction functions `p₀(x) = q(x)` and `p₁(x) = 2 q(x) + 1`. -/
@[expose] def ellipsePred (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then ellipseQ x else 2 * ellipseQ x + 1
/-- Unfolding lemma for `ellipsePred`. -/
theorem ellipsePred_def : ellipsePred = fun (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) ↦
    if i = 0 then ellipseQ x else 2 * ellipseQ x + 1 := rfl
/-- Evaluation of `ellipsePred` at index `0`. -/
@[simp] theorem ellipsePred_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ellipsePred 0 x = ellipseQ x := rfl
/-- Evaluation of `ellipsePred` at index `1`. -/
@[simp] theorem ellipsePred_one (x : EuclideanSpace ℝ (Fin 2)) :
    ellipsePred 1 x = 2 * ellipseQ x + 1 := rfl

/-- Training labels `y₀ = 2` and `y₁ = 5`. -/
@[expose] def ellipseLabel (i : Fin 2) : ℝ := if i = 0 then 2 else 5
/-- Unfolding lemma for `ellipseLabel`. -/
theorem ellipseLabel_def : ellipseLabel = fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 5 := rfl
/-- Value of `ellipseLabel 0`. -/
@[simp] theorem ellipseLabel_zero : ellipseLabel 0 = 2 := rfl
/-- Value of `ellipseLabel 1`. -/
@[simp] theorem ellipseLabel_one : ellipseLabel 1 = 5 := rfl

/-- Quadratic scalar loss `ℓ(z, y₀) = (1 / 2) * (z - y₀)²`. -/
@[expose] def ellipseScalarLoss (z y0 : ℝ) : ℝ := (1 / 2) * (z - y0) ^ 2
/-- Unfolding lemma for `ellipseScalarLoss`. -/
theorem ellipseScalarLoss_def : ellipseScalarLoss = fun z y0 : ℝ ↦ (1 / 2) * (z - y0) ^ 2 := rfl
/-- Evaluation of `ellipseScalarLoss`. -/
@[simp] theorem ellipseScalarLoss_apply (z y0 : ℝ) :
    ellipseScalarLoss z y0 = (1 / 2) * (z - y0) ^ 2 := rfl

/-- Per-sample loss `fᵢ(x) = ℓ(pᵢ(x), yᵢ)`. -/
@[expose] def ellipseSampleLoss (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ellipseScalarLoss (ellipsePred i x) (ellipseLabel i)
/-- Unfolding lemma for `ellipseSampleLoss`. -/
theorem ellipseSampleLoss_def : ellipseSampleLoss = fun (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) ↦
    ellipseScalarLoss (ellipsePred i x) (ellipseLabel i) := rfl
/-- Closed form of `ellipseSampleLoss 0`. -/
@[simp] theorem ellipseSampleLoss_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ellipseSampleLoss 0 x = (1 / 2) * (ellipseQ x - 2) ^ 2 := rfl
/-- Closed form of `ellipseSampleLoss 1`. -/
@[simp] theorem ellipseSampleLoss_one (x : EuclideanSpace ℝ (Fin 2)) :
    ellipseSampleLoss 1 x = 2 * (ellipseQ x - 2) ^ 2 := by
  simp only [ellipseSampleLoss, ellipseScalarLoss_apply, ellipsePred_one, ellipseLabel_one]; ring

/-- Overall empirical risk loss `f(x) = (1 / 2) * (f₀(x) + f₁(x))`. -/
@[expose] def ellipseLoss (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * (ellipseSampleLoss 0 x + ellipseSampleLoss 1 x)
/-- Unfolding lemma for `ellipseLoss`. -/
theorem ellipseLoss_def : ellipseLoss = fun x : EuclideanSpace ℝ (Fin 2) ↦
    (1 / 2) * (ellipseSampleLoss 0 x + ellipseSampleLoss 1 x) := rfl
/-- Closed form `f(x) = (5 / 4) * (q(x) - 2)²`. -/
@[simp] theorem ellipseLoss_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ellipseLoss x = (5 / 4) * (ellipseQ x - 2) ^ 2 := by
  simp only [ellipseLoss, ellipseSampleLoss_zero, ellipseSampleLoss_one]; ring

/-- Global minima ellipse `X⋆ = {x | x₁² + 2 x₂² = 2}`. -/
@[expose] def ellipseXStar : Set (EuclideanSpace ℝ (Fin 2)) := {x | ellipseQ x = 2}
/-- Unfolding lemma for `ellipseXStar`. -/
theorem ellipseXStar_def : ellipseXStar = {x : EuclideanSpace ℝ (Fin 2) | ellipseQ x = 2} := rfl
/-- Membership characterization for `ellipseXStar`. -/
@[simp] theorem mem_ellipseXStar_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ ellipseXStar ↔ ellipseQ x = 2 := Iff.rfl

/-- Flat local minimum `(√2, 0)` on `ellipseXStar`. -/
@[expose] def ellipseFlatPos : EuclideanSpace ℝ (Fin 2) := !₂[Real.sqrt 2, 0]
/-- Unfolding lemma for `ellipseFlatPos`. -/
theorem ellipseFlatPos_def : ellipseFlatPos = !₂[Real.sqrt 2, 0] := rfl
/-- First coordinate of `ellipseFlatPos`. -/
@[simp] theorem ellipseFlatPos_ofLp_zero : ellipseFlatPos.ofLp 0 = Real.sqrt 2 := rfl
/-- Second coordinate of `ellipseFlatPos`. -/
@[simp] theorem ellipseFlatPos_ofLp_one : ellipseFlatPos.ofLp 1 = 0 := rfl

/-- Sharp (non-flat) local minimum `(1, 1 / √2)` on `ellipseXStar`. -/
@[expose] def ellipseSharp : EuclideanSpace ℝ (Fin 2) := !₂[1, 1 / Real.sqrt 2]
/-- Unfolding lemma for `ellipseSharp`. -/
theorem ellipseSharp_def : ellipseSharp = !₂[1, 1 / Real.sqrt 2] := rfl
/-- First coordinate of `ellipseSharp`. -/
@[simp] theorem ellipseSharp_ofLp_zero : ellipseSharp.ofLp 0 = 1 := rfl
/-- Second coordinate of `ellipseSharp`. -/
@[simp] theorem ellipseSharp_ofLp_one : ellipseSharp.ofLp 1 = 1 / Real.sqrt 2 := rfl

/-- `ellipseFlatPos` lies on `ellipseXStar`. -/
theorem ellipseFlatPos_mem_ellipseXStar : ellipseFlatPos ∈ ellipseXStar := by simp [ellipseQ_apply]
/-- `ellipseSharp` lies on `ellipseXStar`. -/
theorem ellipseSharp_mem_ellipseXStar : ellipseSharp ∈ ellipseXStar := by
  rw [mem_ellipseXStar_iff, ellipseQ_apply, ellipseSharp_ofLp_zero, ellipseSharp_ofLp_one]; norm_num

/-- Closed-form negative gradient-flow limit map `Φ(x)` for `ellipseLoss` on `{x | x ≠ 0}`. -/
@[expose] def ellipsePhi (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let D := x.ofLp 0 ^ 2 + Real.sqrt (x.ofLp 0 ^ 4 + 16 * x.ofLp 1 ^ 2)
  !₂[2 * x.ofLp 0 / Real.sqrt D, 4 * x.ofLp 1 / D]
/-- Unfolding lemma for `ellipsePhi`. -/
theorem ellipsePhi_def : ellipsePhi = fun x : EuclideanSpace ℝ (Fin 2) ↦
    let D := x.ofLp 0 ^ 2 + Real.sqrt (x.ofLp 0 ^ 4 + 16 * x.ofLp 1 ^ 2)
    !₂[2 * x.ofLp 0 / Real.sqrt D, 4 * x.ofLp 1 / D] := rfl
/-- Evaluation of `ellipsePhi`. -/
@[simp] theorem ellipsePhi_apply (x : EuclideanSpace ℝ (Fin 2)) : ellipsePhi x =
    let D := x.ofLp 0 ^ 2 + Real.sqrt (x.ofLp 0 ^ 4 + 16 * x.ofLp 1 ^ 2)
    !₂[2 * x.ofLp 0 / Real.sqrt D, 4 * x.ofLp 1 / D] := rfl

end Definitions

section GeometryAndPhi

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private theorem norm_sq_eq_coords (x : E2) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp

private theorem norm_sub_sq_eq_coords (x y : E2) :
    ‖x - y‖ ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
  rw [norm_sq_eq_coords]; rfl

private theorem norm_bounds_of_mem_ellipseXStar {y : E2} (hy : y ∈ ellipseXStar) :
    1 ≤ ‖y‖ ∧ ‖y‖ ≤ 3 / 2 := by
  have hq : y.ofLp 0 ^ 2 + 2 * y.ofLp 1 ^ 2 = 2 := (mem_ellipseXStar_iff y).mp hy
  have h1 : 1 ≤ ‖y‖ ^ 2 := by rw [norm_sq_eq_coords]; nlinarith [sq_nonneg (y.ofLp 0)]
  have h2 : ‖y‖ ^ 2 ≤ (3 / 2) ^ 2 := by rw [norm_sq_eq_coords]; nlinarith [sq_nonneg (y.ofLp 1)]
  exact ⟨by nlinarith [norm_nonneg y], by nlinarith [norm_nonneg y]⟩

private theorem norm_bounds_of_mem_thickening {x : E2}
    (hx : x ∈ Metric.thickening (1 / 4) ellipseXStar) : 3 / 4 < ‖x‖ ∧ ‖x‖ < 2 := by
  rcases Metric.mem_thickening_iff.mp hx with ⟨y, hy, hxy⟩
  obtain ⟨hy1, hy2⟩ := norm_bounds_of_mem_ellipseXStar hy; rw [dist_eq_norm] at hxy
  have h1 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by simpa [norm_sub_rev] using norm_le_insert' y x
  exact ⟨by linarith, by linarith [norm_le_insert' x y]⟩

private theorem ne_zero_of_mem_thickening {x : E2}
    (hx : x ∈ Metric.thickening (1 / 4) ellipseXStar) : x ≠ 0 := fun h0 ↦ by
  have h := (norm_bounds_of_mem_thickening hx).1; rw [h0, norm_zero] at h; linarith

private theorem rad_pos_of_ne_zero {x : E2} (hx : x ≠ 0) :
    0 < x.ofLp 0 ^ 4 + 16 * x.ofLp 1 ^ 2 := by
  by_contra! hle
  have h0 : x.ofLp 0 = 0 := sq_eq_zero_iff.mp <|
    sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (x.ofLp 1)]) (sq_nonneg _))
  have h1 : x.ofLp 1 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (x.ofLp 0 ^ 2)]) (sq_nonneg _))
  exact hx (by ext i; fin_cases i <;> simp [h0, h1])

private theorem ellipseD_pos {x : E2} (hx : x ≠ 0) :
    0 < x.ofLp 0 ^ 2 + Real.sqrt (x.ofLp 0 ^ 4 + 16 * x.ofLp 1 ^ 2) := by
  linarith [sq_nonneg (x.ofLp 0), Real.sqrt_pos.mpr (rad_pos_of_ne_zero hx)]

/-- `ellipsePhi` maps every nonzero point onto `ellipseXStar`. -/
theorem ellipsePhi_mem_ellipseXStar {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ellipsePhi x ∈ ellipseXStar := by
  have hD := ellipseD_pos hx
  set D := x.ofLp 0 ^ 2 + Real.sqrt (x.ofLp 0 ^ 4 + 16 * x.ofLp 1 ^ 2)
  have hDid : D ^ 2 - 2 * x.ofLp 0 ^ 2 * D = 16 * x.ofLp 1 ^ 2 := by
    have hsq : (D - x.ofLp 0 ^ 2) ^ 2 = x.ofLp 0 ^ 4 + 16 * x.ofLp 1 ^ 2 := by
      dsimp only [D]; rw [add_sub_cancel_left, Real.sq_sqrt (rad_pos_of_ne_zero hx).le]
    linarith
  rw [mem_ellipseXStar_iff, ellipseQ_apply, ellipsePhi_apply]
  change (2 * x.ofLp 0 / Real.sqrt D) ^ 2 + 2 * (4 * x.ofLp 1 / D) ^ 2 = 2
  rw [div_pow, div_pow, Real.sq_sqrt hD.le]
  calc (2 * x.ofLp 0) ^ 2 / D + 2 * ((4 * x.ofLp 1) ^ 2 / D ^ 2)
      = (4 * x.ofLp 0 ^ 2 * D + 2 * (16 * x.ofLp 1 ^ 2)) / D ^ 2 := by field_simp [hD.ne']; ring
    _ = (4 * x.ofLp 0 ^ 2 * D + 2 * (D ^ 2 - 2 * x.ofLp 0 ^ 2 * D)) / D ^ 2 := by rw [hDid]
    _ = 2 := by field_simp [hD.ne']; ring

/-- `ellipsePhi` fixes every point of `ellipseXStar`. -/
theorem ellipsePhi_eq_self_of_mem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ellipseXStar) :
    ellipsePhi x = x := by
  have hq : x.ofLp 0 ^ 2 + 2 * x.ofLp 1 ^ 2 = 2 := (mem_ellipseXStar_iff x).mp hx
  have hx0_le : x.ofLp 0 ^ 2 ≤ 2 := by nlinarith [sq_nonneg (x.ofLp 1)]
  have hD : x.ofLp 0 ^ 2 + Real.sqrt (x.ofLp 0 ^ 4 + 16 * x.ofLp 1 ^ 2) = 4 := by
    rw [show x.ofLp 0 ^ 4 + 16 * x.ofLp 1 ^ 2 = (4 - x.ofLp 0 ^ 2) ^ 2 by linear_combination 8 * hq,
      Real.sqrt_sq (by linarith)]; ring
  have hsqrtD : Real.sqrt (x.ofLp 0 ^ 2 + Real.sqrt (x.ofLp 0 ^ 4 + 16 * x.ofLp 1 ^ 2)) = 2 := by
    rw [hD, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [ellipsePhi_apply]; ext i; fin_cases i
  · change 2 * x.ofLp 0 / Real.sqrt _ = x.ofLp 0; rw [hsqrtD]; ring
  · change 4 * x.ofLp 1 / _ = x.ofLp 1; rw [hD]; ring

/-- `ellipsePhi` is idempotent on `{x | x ≠ 0}`. -/
theorem ellipsePhi_idem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ellipsePhi (ellipsePhi x) = ellipsePhi x :=
  ellipsePhi_eq_self_of_mem (ellipsePhi_mem_ellipseXStar hx)

end GeometryAndPhi

section CalculusAndFlatness

private theorem hasFDerivAt_coord (i : Fin 2) (x : E2) :
    HasFDerivAt (fun y : E2 ↦ y.ofLp i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt

private theorem contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ (fun y : E2 ↦ y.ofLp i) :=
  contDiff_piLp_apply (p := 2) (i := i)

private theorem vec2_eq_basis_sum (a b : ℝ) :
    !₂[a, b] = a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by ext i; fin_cases i <;> simp

private theorem hasDerivAt_vec2 {f g : ℝ → ℝ} {fp gp t : ℝ}
    (hf : HasDerivAt f fp t) (hg : HasDerivAt g gp t) :
    HasDerivAt (fun s ↦ !₂[f s, g s]) !₂[fp, gp] t := by
  rw [show (fun s ↦ !₂[f s, g s]) = fun s ↦ f s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      g s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from funext fun s ↦ vec2_eq_basis_sum _ _]
  exact ((hf.smul_const _).add (hg.smul_const _)).congr_deriv (vec2_eq_basis_sum fp gp).symm

private theorem contDiffAt_vec2 {f g : E2 → ℝ} {x : E2} {n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y ↦ !₂[f y, g y]) x := by
  rw [show (fun y ↦ !₂[f y, g y]) = fun y ↦ f y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      g y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from funext fun y ↦ vec2_eq_basis_sum _ _]
  exact (hf.smul contDiffAt_const).add (hg.smul contDiffAt_const)

private theorem contDiff_ellipseQ : ContDiff ℝ ∞ ellipseQ := by
  rw [ellipseQ_def]
  exact ((contDiff_coord 0).pow 2).add (contDiff_const.mul ((contDiff_coord 1).pow 2))

private theorem contDiff_ellipsePred (i : Fin 2) : ContDiff ℝ ∞ (ellipsePred i) := by
  fin_cases i
  · exact contDiff_ellipseQ
  · exact (contDiff_const.mul contDiff_ellipseQ).add contDiff_const

private theorem contDiff_ellipseSampleLoss (i : Fin 2) : ContDiff ℝ ∞ (ellipseSampleLoss i) := by
  fin_cases i
  · change ContDiff ℝ ∞ (ellipseSampleLoss 0)
    rw [show ellipseSampleLoss 0 = fun x ↦ (1 / 2 : ℝ) * (ellipseQ x - 2) ^ 2 from
      funext ellipseSampleLoss_zero]
    exact contDiff_const.mul ((contDiff_ellipseQ.sub contDiff_const).pow 2)
  · change ContDiff ℝ ∞ (ellipseSampleLoss 1)
    rw [show ellipseSampleLoss 1 = fun x ↦ (2 : ℝ) * (ellipseQ x - 2) ^ 2 from
      funext ellipseSampleLoss_one]
    exact contDiff_const.mul ((contDiff_ellipseQ.sub contDiff_const).pow 2)

private theorem contDiff_ellipseLoss : ContDiff ℝ ∞ ellipseLoss := by
  rw [show ellipseLoss = fun x ↦ (5 / 4 : ℝ) * (ellipseQ x - 2) ^ 2 from
    funext ellipseLoss_apply]
  exact contDiff_const.mul ((contDiff_ellipseQ.sub contDiff_const).pow 2)

private theorem hasFDerivAt_ellipseQ (x : E2) :
    HasFDerivAt ellipseQ ((2 * x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
      (4 * x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
  rw [ellipseQ_def]
  refine (((hasFDerivAt_coord 0 x).pow 2).add
    (((hasFDerivAt_coord 1 x).pow 2).const_mul 2)).congr_fderiv ?_
  ext v; simp [EuclideanSpace.proj]; ring

private theorem hasFDerivAt_quadScaled (c : ℝ) (x : E2) :
    HasFDerivAt (fun y : E2 ↦ c * (ellipseQ y - 2) ^ 2)
      ((4 * c * (ellipseQ x - 2) * x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (8 * c * (ellipseQ x - 2) * x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
  refine ((((hasFDerivAt_ellipseQ x).sub_const 2).pow 2).const_mul c).congr_fderiv ?_
  ext v; simp [EuclideanSpace.proj]; ring

private theorem gradient_of_hasFDerivAt_coords {g : E2 → ℝ} {x : E2} {a b : ℝ}
    (h : HasFDerivAt g (a • EuclideanSpace.proj (𝕜 := ℝ) 0 +
      b • EuclideanSpace.proj (𝕜 := ℝ) 1) x) : gradient g x = !₂[a, b] := by
  apply HasGradientAt.gradient; rw [hasGradientAt_iff_hasFDerivAt]
  refine h.congr_fderiv ?_; ext v; simp [PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.proj]
  ring

/-- Explicit formula for `gradient ellipseQ`. -/
theorem gradient_ellipseQ (x : EuclideanSpace ℝ (Fin 2)) :
    gradient ellipseQ x = !₂[2 * x.ofLp 0, 4 * x.ofLp 1] :=
  gradient_of_hasFDerivAt_coords (hasFDerivAt_ellipseQ x)

/-- Explicit formula for `gradient (ellipsePred i)`. -/
theorem gradient_ellipsePred (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (ellipsePred i) x =
      if i = 0 then !₂[2 * x.ofLp 0, 4 * x.ofLp 1] else !₂[4 * x.ofLp 0, 8 * x.ofLp 1] := by
  fin_cases i
  · exact gradient_ellipseQ x
  · change gradient (ellipsePred 1) x = _
    rw [show ellipsePred 1 = fun y ↦ 2 * ellipseQ y + 1 from funext ellipsePred_one]
    refine gradient_of_hasFDerivAt_coords
      ((((hasFDerivAt_ellipseQ x).const_mul 2).add_const 1).congr_fderiv ?_)
    ext v; simp [EuclideanSpace.proj]; ring

/-- Explicit formula for `gradient (ellipseSampleLoss i)`. -/
theorem gradient_ellipseSampleLoss (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (ellipseSampleLoss i) x =
      if i = 0 then !₂[2 * (ellipseQ x - 2) * x.ofLp 0, 4 * (ellipseQ x - 2) * x.ofLp 1]
      else !₂[8 * (ellipseQ x - 2) * x.ofLp 0, 16 * (ellipseQ x - 2) * x.ofLp 1] := by
  fin_cases i
  · change gradient (ellipseSampleLoss 0) x = _
    rw [show ellipseSampleLoss 0 = fun y ↦ (1 / 2 : ℝ) * (ellipseQ y - 2) ^ 2 from
      funext ellipseSampleLoss_zero, gradient_of_hasFDerivAt_coords (hasFDerivAt_quadScaled _ x)]
    ext j; fin_cases j <;> (dsimp; ring)
  · change gradient (ellipseSampleLoss 1) x = _
    rw [show ellipseSampleLoss 1 = fun y ↦ (2 : ℝ) * (ellipseQ y - 2) ^ 2 from
      funext ellipseSampleLoss_one, gradient_of_hasFDerivAt_coords (hasFDerivAt_quadScaled 2 x)]
    ext j; fin_cases j <;> (dsimp; ring)

/-- Explicit formula for `gradient ellipseLoss`. -/
theorem gradient_ellipseLoss (x : EuclideanSpace ℝ (Fin 2)) :
    gradient ellipseLoss x =
      !₂[5 * (ellipseQ x - 2) * x.ofLp 0, 10 * (ellipseQ x - 2) * x.ofLp 1] := by
  rw [show ellipseLoss = fun y ↦ (5 / 4 : ℝ) * (ellipseQ y - 2) ^ 2 from funext ellipseLoss_apply,
    gradient_of_hasFDerivAt_coords (hasFDerivAt_quadScaled (5 / 4) x)]
  ext j; fin_cases j <;> (dsimp; ring)

/-- `gradient ellipseLoss` vanishes everywhere on `ellipseXStar`. -/
theorem gradient_ellipseLoss_eq_zero_of_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ellipseXStar) : gradient ellipseLoss x = 0 := by
  rw [gradient_ellipseLoss, (mem_ellipseXStar_iff x).mp hx]; ext i; fin_cases i <;> simp

/-- Explicit matrix-vector action of `TauCeti.hessianOperator ellipseLoss x`. -/
theorem hessianOperator_ellipseLoss_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.hessianOperator ellipseLoss x v =
      !₂[(15 * x.ofLp 0 ^ 2 + 10 * x.ofLp 1 ^ 2 - 10) * v.ofLp 0 +
          (20 * x.ofLp 0 * x.ofLp 1) * v.ofLp 1,
        (20 * x.ofLp 0 * x.ofLp 1) * v.ofLp 0 +
          (10 * x.ofLp 0 ^ 2 + 60 * x.ofLp 1 ^ 2 - 20) * v.ofLp 1] := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  let L0 : E2 →L[ℝ] ℝ :=
    (15 * x.ofLp 0 ^ 2 + 10 * x.ofLp 1 ^ 2 - 10) • p0 + (20 * x.ofLp 0 * x.ofLp 1) • p1
  let L1 : E2 →L[ℝ] ℝ :=
    (20 * x.ofLp 0 * x.ofLp 1) • p0 + (10 * x.ofLp 0 ^ 2 + 60 * x.ofLp 1 ^ 2 - 20) • p1
  have hc0 : HasFDerivAt (fun y : E2 ↦ 5 * (ellipseQ y - 2) * y.ofLp 0) L0 x := by
    refine ((((hasFDerivAt_ellipseQ x).sub_const 2).const_mul 5).mul
      (hasFDerivAt_coord 0 x)).congr_fderiv ?_
    ext w; simp [L0, p0, p1, ellipseQ_apply]; ring
  have hc1 : HasFDerivAt (fun y : E2 ↦ 10 * (ellipseQ y - 2) * y.ofLp 1) L1 x := by
    refine ((((hasFDerivAt_ellipseQ x).sub_const 2).const_mul 10).mul
      (hasFDerivAt_coord 1 x)).congr_fderiv ?_
    ext w; simp [L1, p0, p1, ellipseQ_apply]; ring
  have hpi : HasFDerivAt
      (fun y : E2 ↦ ![5 * (ellipseQ y - 2) * y.ofLp 0, 10 * (ellipseQ y - 2) * y.ofLp 1])
      (ContinuousLinearMap.pi ![L0, L1]) x := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> assumption
  have hgrad : HasFDerivAt (gradient ellipseLoss)
      (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi ![L0, L1])) x := by
    rw [show gradient ellipseLoss = fun y ↦
        e.symm ![5 * (ellipseQ y - 2) * y.ofLp 0, 10 * (ellipseQ y - 2) * y.ofLp 1] from by
      ext y i; rw [gradient_ellipseLoss]; rfl]
    exact e.symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  rw [← TauCeti.fderiv_gradient, hgrad.fderiv]; ext i; fin_cases i <;> simp [e, L0, L1, p0, p1]

/-- Closed-form normalized Hessian trace of `ellipseLoss`. -/
@[simp] theorem normalizedHessianTrace_ellipseLoss (x : EuclideanSpace ℝ (Fin 2)) :
    normalizedHessianTrace ellipseLoss x = (25 * x.ofLp 0 ^ 2 + 70 * x.ofLp 1 ^ 2 - 30) / 2 := by
  rw [normalizedHessianTrace_def, finrank_euclideanSpace_fin]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, LinearMap.toMatrix_apply]
  have hr : ∀ w : E2, ∀ i : Fin 2, b.repr w i = w.ofLp i := fun w i ↦ by simp [b]
  rw [hr, hr, show b 0 = EuclideanSpace.single 0 1 by simp [b, EuclideanSpace.basisFun_apply],
    show b 1 = EuclideanSpace.single 1 1 by simp [b, EuclideanSpace.basisFun_apply]]
  change ((TauCeti.hessianOperator ellipseLoss x (EuclideanSpace.single 0 1)).ofLp 0 +
      (TauCeti.hessianOperator ellipseLoss x (EuclideanSpace.single 1 1)).ofLp 1) / (2 : ℕ) = _
  rw [hessianOperator_ellipseLoss_apply, hessianOperator_ellipseLoss_apply]; simp; ring

/-- Simplified normalized Hessian trace along `ellipseXStar`. -/
theorem normalizedHessianTrace_ellipseLoss_of_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ellipseXStar) : normalizedHessianTrace ellipseLoss x = 10 + 10 * x.ofLp 1 ^ 2 := by
  have hq : x.ofLp 0 ^ 2 + 2 * x.ofLp 1 ^ 2 = 2 := (mem_ellipseXStar_iff x).mp hx
  rw [normalizedHessianTrace_ellipseLoss]; linear_combination (25 / 2 : ℝ) * hq

private theorem contDiffAt_ellipsePhi {x : E2} (hx : x ≠ 0) : ContDiffAt ℝ ∞ ellipsePhi x := by
  have hrad := ((contDiff_coord 0).pow 4).add ((contDiff_const (c := (16 : ℝ))).mul
    ((contDiff_coord 1).pow 2))
  have hD := ((contDiff_coord 0).pow 2).contDiffAt.add
    ((Real.contDiffAt_sqrt (rad_pos_of_ne_zero hx).ne').comp x hrad.contDiffAt)
  have hD_ne := (ellipseD_pos hx).ne'
  have hp0 := ((contDiffAt_const (c := (2 : ℝ))).mul (contDiff_coord 0).contDiffAt).div
    ((Real.contDiffAt_sqrt hD_ne).comp x hD) (Real.sqrt_pos.mpr (ellipseD_pos hx)).ne'
  have hp1 := ((contDiffAt_const (c := (4 : ℝ))).mul (contDiff_coord 1).contDiffAt).div hD hD_ne
  rw [show ellipsePhi = fun y : E2 ↦ !₂[2 * y.ofLp 0 /
        Real.sqrt (y.ofLp 0 ^ 2 + Real.sqrt (y.ofLp 0 ^ 4 + 16 * y.ofLp 1 ^ 2)),
        4 * y.ofLp 1 / (y.ofLp 0 ^ 2 + Real.sqrt (y.ofLp 0 ^ 4 + 16 * y.ofLp 1 ^ 2))] from
      funext ellipsePhi_apply]
  exact contDiffAt_vec2 hp0 hp1

private theorem contDiff_normalizedHessianTrace_ellipseLoss :
    ContDiff ℝ ∞ (normalizedHessianTrace ellipseLoss) := by
  rw [show normalizedHessianTrace ellipseLoss =
      fun x : E2 ↦ (25 * x.ofLp 0 ^ 2 + 70 * x.ofLp 1 ^ 2 - 30) / 2 from
    funext normalizedHessianTrace_ellipseLoss]
  exact (((contDiff_const.mul ((contDiff_coord 0).pow 2)).add
    (contDiff_const.mul ((contDiff_coord 1).pow 2))).sub contDiff_const).div_const 2

private theorem gradient_eq_zero_of_fderiv_eq_zero {g : E2 → ℝ} {x : E2}
    (h : fderiv ℝ g x = 0) : gradient g x = 0 := by
  apply ext_inner_right ℝ; intro v; rw [inner_gradient_left, h]; simp

/-- `(√2, 0)` is an exact flat local minimum of `ellipseLoss`. -/
theorem isFlatLocalMin_ellipseFlatPos :
    IsFlatLocalMin ellipseLoss ellipsePhi ellipseXStar ellipseFlatPos := by
  rw [isFlatLocalMin_iff]; refine ⟨ellipseFlatPos_mem_ellipseXStar, ?_⟩
  have hne : ellipseFlatPos ≠ 0 := fun h0 ↦ by
    have h0' : ellipseFlatPos.ofLp 0 = 0 := by rw [h0]; rfl
    simp only [ellipseFlatPos_ofLp_zero, Real.sqrt_eq_zero'] at h0'; norm_num at h0'
  have hloc : IsLocalMin (normalizedHessianTrace ellipseLoss ∘ ellipsePhi) ellipseFlatPos := by
    filter_upwards [isOpen_ne.mem_nhds hne] with z hz
    have hflat : (normalizedHessianTrace ellipseLoss ∘ ellipsePhi) ellipseFlatPos = 10 := by
      rw [Function.comp_apply, ellipsePhi_eq_self_of_mem ellipseFlatPos_mem_ellipseXStar,
        normalizedHessianTrace_ellipseLoss_of_mem ellipseFlatPos_mem_ellipseXStar]; simp
    rw [hflat, Function.comp_apply,
      normalizedHessianTrace_ellipseLoss_of_mem (ellipsePhi_mem_ellipseXStar hz)]
    nlinarith [sq_nonneg ((ellipsePhi z).ofLp 1)]
  exact gradient_eq_zero_of_fderiv_eq_zero hloc.fderiv_eq_zero

/-- `(1, 1 / √2)` lies on `ellipseXStar` but is not a flat local minimum of `ellipseLoss`. -/
theorem not_isFlatLocalMin_ellipseSharp :
    ¬ IsFlatLocalMin ellipseLoss ellipsePhi ellipseXStar ellipseSharp := by
  rw [isFlatLocalMin_iff]; rintro ⟨_, hgrad⟩
  have hne : ellipseSharp ≠ 0 := fun h0 ↦ by
    have h0' : ellipseSharp.ofLp 0 = 0 := by rw [h0]; rfl
    simp only [ellipseSharp_ofLp_zero] at h0'; norm_num at h0'
  let c : ℝ → E2 := fun t ↦ !₂[Real.sqrt 2 * Real.cos t, Real.sin t]
  have hc_mem : ∀ t : ℝ, c t ∈ ellipseXStar := fun t ↦ by
    rw [mem_ellipseXStar_iff, ellipseQ_apply]
    change (Real.sqrt 2 * Real.cos t) ^ 2 + 2 * Real.sin t ^ 2 = 2
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination Real.cos t ^ 2 * hsq + 2 * Real.cos_sq_add_sin_sq t
  have hc_pi4 : c (Real.pi / 4) = ellipseSharp := by
    ext i; fin_cases i
    · change Real.sqrt 2 * Real.cos (Real.pi / 4) = 1
      rw [Real.cos_pi_div_four]; linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · change Real.sin (Real.pi / 4) = 1 / Real.sqrt 2
      rw [Real.sin_pi_div_four]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hc_deriv : HasDerivAt c
      (!₂[-Real.sqrt 2 * Real.sin (Real.pi / 4), Real.cos (Real.pi / 4)]) (Real.pi / 4) :=
    hasDerivAt_vec2
      (((Real.hasDerivAt_cos (Real.pi / 4)).const_mul (Real.sqrt 2)).congr_deriv (by ring))
      (Real.hasDerivAt_sin (Real.pi / 4))
  have hd_trig : HasDerivAt (fun t : ℝ ↦ (normalizedHessianTrace ellipseLoss ∘ ellipsePhi) (c t))
      (20 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) (Real.pi / 4) := by
    rw [show (fun t : ℝ ↦ (normalizedHessianTrace ellipseLoss ∘ ellipsePhi) (c t)) =
        fun t : ℝ ↦ 10 + 10 * Real.sin t ^ 2 from funext fun t ↦ by
      simp only [Function.comp_apply, ellipsePhi_eq_self_of_mem (hc_mem t)]
      rw [normalizedHessianTrace_ellipseLoss_of_mem (hc_mem t)]; rfl]
    exact (((Real.hasDerivAt_sin (Real.pi / 4)).pow 2).const_mul 10 |>.const_add 10).congr_deriv
      (by ring)
  have hdiff_g : DifferentiableAt ℝ (normalizedHessianTrace ellipseLoss ∘ ellipsePhi)
      ellipseSharp :=
    contDiff_normalizedHessianTrace_ellipseLoss.contDiffAt.differentiableAt (by decide) |>.comp
      ellipseSharp ((contDiffAt_ellipsePhi hne).differentiableAt (by decide))
  have hd_chain : HasDerivAt (fun t : ℝ ↦ (normalizedHessianTrace ellipseLoss ∘ ellipsePhi) (c t))
      (fderiv ℝ (normalizedHessianTrace ellipseLoss ∘ ellipsePhi) ellipseSharp
        (!₂[-Real.sqrt 2 * Real.sin (Real.pi / 4), Real.cos (Real.pi / 4)])) (Real.pi / 4) := by
    have hfd : HasFDerivAt (normalizedHessianTrace ellipseLoss ∘ ellipsePhi)
        (fderiv ℝ (normalizedHessianTrace ellipseLoss ∘ ellipsePhi) ellipseSharp)
        (c (Real.pi / 4)) := by rw [hc_pi4]; exact hdiff_g.hasFDerivAt
    exact hfd.comp_hasDerivAt (Real.pi / 4) hc_deriv
  have h_eq := hd_chain.unique hd_trig
  rw [← inner_gradient_left, hgrad, inner_zero_left, Real.sin_pi_div_four,
    Real.cos_pi_div_four] at h_eq
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end CalculusAndFlatness

section GradientFlowAndNeighborhood

private theorem local_pl_ellipseLoss {x : E2}
    (hx : x ∈ Metric.thickening (1 / 4) ellipseXStar) :
    ellipseLoss x - ellipseLoss (ellipsePhi x) ≤ (1 / (2 * 5)) * ‖gradient ellipseLoss x‖ ^ 2 := by
  have hx_norm := (norm_bounds_of_mem_thickening hx).1
  have hphi0 : ellipseLoss (ellipsePhi x) = 0 := by
    rw [ellipseLoss_apply, (mem_ellipseXStar_iff _).mp
      (ellipsePhi_mem_ellipseXStar (ne_zero_of_mem_thickening hx))]; ring
  have hgrad_sq : ‖gradient ellipseLoss x‖ ^ 2 =
      25 * (ellipseQ x - 2) ^ 2 * (x.ofLp 0 ^ 2 + 4 * x.ofLp 1 ^ 2) := by
    rw [norm_sq_eq_coords, gradient_ellipseLoss]
    change (5 * (ellipseQ x - 2) * x.ofLp 0) ^ 2 + (10 * (ellipseQ x - 2) * x.ofLp 1) ^ 2 = _
    ring
  have hcoord_ge : 1 / 2 ≤ x.ofLp 0 ^ 2 + 4 * x.ofLp 1 ^ 2 := by
    have hsq : (1 / 2 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith
    rw [norm_sq_eq_coords] at hsq; linarith [sq_nonneg (x.ofLp 1)]
  rw [hphi0, sub_zero, ellipseLoss_apply, hgrad_sq]; nlinarith [sq_nonneg (ellipseQ x - 2)]

private theorem isClosed_ellipseXStar : IsClosed ellipseXStar := by
  rw [ellipseXStar_def]; exact isClosed_eq contDiff_ellipseQ.continuous continuous_const

private theorem inner_closest_neg_gradient_neg {z y : E2} (hy : y ∈ ellipseXStar)
    (hmin : ∀ w ∈ ellipseXStar, dist z y ≤ dist z w)
    (hpos : 0 < dist z y) (hlt : dist z y < 1 / 4) : ⟪z - y, -gradient ellipseLoss z⟫ < 0 := by
  have hq : y.ofLp 0 ^ 2 + 2 * y.ofLp 1 ^ 2 = 2 := (mem_ellipseXStar_iff y).mp hy
  let w : ℝ → E2 := fun t ↦
    !₂[y.ofLp 0 * Real.cos t - Real.sqrt 2 * y.ofLp 1 * Real.sin t,
      y.ofLp 1 * Real.cos t + (y.ofLp 0 / Real.sqrt 2) * Real.sin t]
  have hw_mem : ∀ t : ℝ, w t ∈ ellipseXStar := fun t ↦ by
    rw [mem_ellipseXStar_iff, ellipseQ_apply]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hc1 : 2 / Real.sqrt 2 - Real.sqrt 2 = 0 := by
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; rw [hsq2]; ring
    have hc2 : 2 * (y.ofLp 0 / Real.sqrt 2) ^ 2 = y.ofLp 0 ^ 2 := by rw [div_pow, hsq2]; ring
    change (y.ofLp 0 * Real.cos t - Real.sqrt 2 * y.ofLp 1 * Real.sin t) ^ 2 +
      2 * (y.ofLp 1 * Real.cos t + (y.ofLp 0 / Real.sqrt 2) * Real.sin t) ^ 2 = 2
    rw [show (y.ofLp 0 * Real.cos t - Real.sqrt 2 * y.ofLp 1 * Real.sin t) ^ 2 +
        2 * (y.ofLp 1 * Real.cos t + (y.ofLp 0 / Real.sqrt 2) * Real.sin t) ^ 2 =
        (y.ofLp 0 ^ 2 + 2 * y.ofLp 1 ^ 2) * Real.cos t ^ 2 +
        (2 * (y.ofLp 0 / Real.sqrt 2) ^ 2 + Real.sqrt 2 ^ 2 * y.ofLp 1 ^ 2) * Real.sin t ^ 2 +
        2 * y.ofLp 0 * y.ofLp 1 * Real.cos t * Real.sin t * (2 / Real.sqrt 2 - Real.sqrt 2) by
      ring, hc1, hc2, hsq2, hq, mul_zero, add_zero]
    linear_combination 2 * Real.cos_sq_add_sin_sq t
  let φ : ℝ → ℝ := fun t ↦ (z.ofLp 0 - (w t).ofLp 0) ^ 2 + (z.ofLp 1 - (w t).ofLp 1) ^ 2
  have hloc : IsLocalMin φ 0 := Filter.Eventually.of_forall fun t ↦ by
    have hsq := pow_le_pow_left₀ dist_nonneg (hmin (w t) (hw_mem t)) 2
    rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_eq_coords, norm_sub_sq_eq_coords] at hsq
    simpa [φ, show w 0 = y by ext i; fin_cases i <;> simp [w]] using hsq
  have hw0 : HasDerivAt (fun t : ℝ ↦ (w t).ofLp 0) (-Real.sqrt 2 * y.ofLp 1) 0 :=
    (((Real.hasDerivAt_cos 0).const_mul _).sub
      ((Real.hasDerivAt_sin 0).const_mul (Real.sqrt 2 * y.ofLp 1))).congr_deriv (by simp)
  have hw1 : HasDerivAt (fun t : ℝ ↦ (w t).ofLp 1) (y.ofLp 0 / Real.sqrt 2) 0 :=
    (((Real.hasDerivAt_cos 0).const_mul _).add
      ((Real.hasDerivAt_sin 0).const_mul (y.ofLp 0 / Real.sqrt 2))).congr_deriv (by simp)
  have hφ_deriv : HasDerivAt φ (2 * (z.ofLp 0 - y.ofLp 0) * (Real.sqrt 2 * y.ofLp 1) +
      2 * (z.ofLp 1 - y.ofLp 1) * (-(y.ofLp 0 / Real.sqrt 2))) 0 := by
    refine ((((hasDerivAt_const 0 _).sub hw0).pow 2).add
      (((hasDerivAt_const 0 _).sub hw1).pow 2)).congr_deriv ?_
    change (2 : ℕ) * (z.ofLp 0 - (w 0).ofLp 0) ^ (2 - 1) * (0 - -Real.sqrt 2 * y.ofLp 1) +
      (2 : ℕ) * (z.ofLp 1 - (w 0).ofLp 1) ^ (2 - 1) * (0 - y.ofLp 0 / Real.sqrt 2) = _
    rw [show (w 0).ofLp 0 = y.ofLp 0 by simp [w], show (w 0).ofLp 1 = y.ofLp 1 by simp [w]]; ring
  have hcross : 2 * y.ofLp 1 * (z.ofLp 0 - y.ofLp 0) = y.ofLp 0 * (z.ofLp 1 - y.ofLp 1) := by
    have hmul : Real.sqrt 2 * (2 * (z.ofLp 0 - y.ofLp 0) * (Real.sqrt 2 * y.ofLp 1) +
        2 * (z.ofLp 1 - y.ofLp 1) * (-(y.ofLp 0 / Real.sqrt 2))) = 0 := by
      rw [hloc.hasDerivAt_eq_zero hφ_deriv, mul_zero]
    rw [show Real.sqrt 2 * (2 * (z.ofLp 0 - y.ofLp 0) * (Real.sqrt 2 * y.ofLp 1) +
          2 * (z.ofLp 1 - y.ofLp 1) * (-(y.ofLp 0 / Real.sqrt 2))) =
          2 * Real.sqrt 2 ^ 2 * y.ofLp 1 * (z.ofLp 0 - y.ofLp 0) -
            2 * y.ofLp 0 * (z.ofLp 1 - y.ofLp 1) by
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; ring,
      Real.sq_sqrt (by norm_num)] at hmul
    linarith
  let denom : ℝ := y.ofLp 0 ^ 2 + 4 * y.ofLp 1 ^ 2
  have hdenom_ge : 2 ≤ denom := by dsimp only [denom]; nlinarith [sq_nonneg (y.ofLp 1)]
  have hdenom_ne : denom ≠ 0 := by linarith
  let μ : ℝ := (y.ofLp 0 * (z.ofLp 0 - y.ofLp 0) + 2 * y.ofLp 1 * (z.ofLp 1 - y.ofLp 1)) / denom
  have hnum : μ * denom = y.ofLp 0 * (z.ofLp 0 - y.ofLp 0) + 2 * y.ofLp 1 * (z.ofLp 1 - y.ofLp 1) :=
    div_mul_cancel₀ _ hdenom_ne
  have hz0_eq : z.ofLp 0 - y.ofLp 0 = μ * y.ofLp 0 := mul_right_cancel₀ hdenom_ne <| by
    linear_combination 2 * y.ofLp 1 * hcross - y.ofLp 0 * hnum
  have hz1_eq : z.ofLp 1 - y.ofLp 1 = 2 * μ * y.ofLp 1 := mul_right_cancel₀ hdenom_ne <| by
    linear_combination -y.ofLp 0 * hcross - 2 * y.ofLp 1 * hnum
  have hdist_sq : dist z y ^ 2 = μ ^ 2 * denom := by
    rw [dist_eq_norm, norm_sub_sq_eq_coords, hz0_eq, hz1_eq]; dsimp only [denom]; ring
  have hmu_ne : μ ≠ 0 := fun h0 ↦ (pow_pos hpos 2).ne' (by rw [hdist_sq, h0]; ring)
  have hmu_sq : μ ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    have hlt_sq := pow_lt_pow_left₀ hlt dist_nonneg (by norm_num : 2 ≠ 0); nlinarith
  have hmu_bounds := abs_lt.mp (by
    simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)] using
      Real.sqrt_lt_sqrt (sq_nonneg μ) hmu_sq)
  have hz0' : z.ofLp 0 = (1 + μ) * y.ofLp 0 := by linarith
  have hz1' : z.ofLp 1 = (1 + 2 * μ) * y.ofLp 1 := by linarith
  have hqz : ellipseQ z - 2 = μ * ((2 + μ) * y.ofLp 0 ^ 2 + 8 * (1 + μ) * y.ofLp 1 ^ 2) := by
    rw [ellipseQ_apply, hz0', hz1']; linear_combination hq
  have hinner : ⟪z - y, -gradient ellipseLoss z⟫ = -5 * μ ^ 2 *
      ((2 + μ) * y.ofLp 0 ^ 2 + 8 * (1 + μ) * y.ofLp 1 ^ 2) *
      ((1 + μ) * y.ofLp 0 ^ 2 + 4 * (1 + 2 * μ) * y.ofLp 1 ^ 2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.neg_apply, PiLp.sub_apply,
      gradient_ellipseLoss]
    change -(5 * (ellipseQ z - 2) * z.ofLp 0) * (z.ofLp 0 - y.ofLp 0) +
        -(10 * (ellipseQ z - 2) * z.ofLp 1) * (z.ofLp 1 - y.ofLp 1) = _
    rw [hqz, hz0_eq, hz1_eq, hz0', hz1']; ring
  rw [hinner]
  have hf1 : 0 < (2 + μ) * y.ofLp 0 ^ 2 + 8 * (1 + μ) * y.ofLp 1 ^ 2 := by
    nlinarith [sq_nonneg (y.ofLp 0), sq_nonneg (y.ofLp 1)]
  have hf2 : 0 < (1 + μ) * y.ofLp 0 ^ 2 + 4 * (1 + 2 * μ) * y.ofLp 1 ^ 2 := by
    nlinarith [sq_nonneg (y.ofLp 0), sq_nonneg (y.ofLp 1)]
  nlinarith [mul_pos (mul_pos (sq_pos_of_ne_zero hmu_ne) hf1) hf2]

private def clamp0R (R s : ℝ) : ℝ := max 0 (min R s)

private theorem abs_clamp0R_sub_le (R s t : ℝ) : |clamp0R R s - clamp0R R t| ≤ |s - t| := by
  have h1 : |max 0 (min R s) - max 0 (min R t)| ≤ |min R s - min R t| := by
    simpa [max_comm] using abs_max_sub_max_le_abs (min R s) (min R t) 0
  have h2 : |min R s - min R t| ≤ |s - t| := by
    rcases le_total R s with hs | hs <;> rcases le_total R t with ht | ht <;>
      simp only [min_eq_left, min_eq_right, hs, ht, abs_le, neg_le] <;>
      exact ⟨by linarith [le_abs_self (s - t), neg_le_abs (s - t)],
        by linarith [le_abs_self (s - t), neg_le_abs (s - t)]⟩
  exact h1.trans h2

private theorem exists_time_eq_of_Icc {u : ℝ → ℝ} (hu : Continuous u) {a b y : ℝ}
    (hy : y ∈ Set.Icc (u a) (u b)) : ∃ s, u s = y := by
  by_cases hab : a ≤ b
  · rcases intermediate_value_Icc hab hu.continuousOn hy with ⟨s, _, hs⟩; exact ⟨s, hs⟩
  · rcases intermediate_value_Icc' (le_of_not_ge hab) hu.continuousOn hy with ⟨s, _, hs⟩
    exact ⟨s, hs⟩

private theorem scalarFlow_of_ne_zero {x : E2} (hx : x ≠ 0) :
    let a := x.ofLp 0; let b := x.ofLp 1
    let D := a ^ 2 + Real.sqrt (a ^ 4 + 16 * b ^ 2); let uInf := 2 / Real.sqrt D
    ∃ u : ℝ → ℝ, Continuous u ∧ u 0 = 1 ∧
      (∀ t ≥ 0, HasDerivAt u (-5 * (a ^ 2 * u t ^ 2 + 2 * b ^ 2 * u t ^ 4 - 2) * u t) t) ∧
      Tendsto u atTop (𝓝 uInf) := by
  intro a b D uInf
  have hD : 0 < D := ellipseD_pos hx
  have huInf_pos : 0 < uInf := div_pos (by norm_num) (Real.sqrt_pos.mpr hD)
  have hphi_q : a ^ 2 * uInf ^ 2 + 2 * b ^ 2 * uInf ^ 4 = 2 := by
    have hmem := (mem_ellipseXStar_iff (ellipsePhi x)).mp (ellipsePhi_mem_ellipseXStar hx)
    rw [ellipseQ_apply, ellipsePhi_apply] at hmem
    change (2 * a / Real.sqrt D) ^ 2 + 2 * (4 * b / D) ^ 2 = 2 at hmem
    rw [show 2 * a / Real.sqrt D = a * uInf by dsimp only [uInf]; ring,
      show 4 * b / D = b * uInf ^ 2 by
        dsimp only [uInf]; rw [div_pow, Real.sq_sqrt hD.le]; ring] at hmem
    linear_combination hmem
  let p : ℝ → ℝ := fun s ↦ a ^ 2 * s ^ 2 + 2 * b ^ 2 * s ^ 4 - 2
  let M : ℝ → ℝ := fun s ↦ (s + uInf) * (a ^ 2 + 2 * b ^ 2 * (s ^ 2 + uInf ^ 2))
  have hp_fac : ∀ s : ℝ, p s = (s - uInf) * M s := fun s ↦ by
    rw [show p s = p s - (a ^ 2 * uInf ^ 2 + 2 * b ^ 2 * uInf ^ 4 - 2) by
      rw [hphi_q, sub_self, sub_zero]]; dsimp only [p, M]; ring
  have hM_ge : ∀ s : ℝ, 0 ≤ s → 2 / uInf ≤ M s := fun s hs ↦ by
    have hbase : a ^ 2 + 2 * b ^ 2 * uInf ^ 2 = 2 / uInf ^ 2 := by
      field_simp [huInf_pos.ne']; linarith
    have h1 : 2 / uInf ^ 2 ≤ a ^ 2 + 2 * b ^ 2 * (s ^ 2 + uInf ^ 2) := by
      rw [← hbase]; nlinarith [sq_nonneg b, sq_nonneg s]
    calc 2 / uInf = uInf * (2 / uInf ^ 2) := by field_simp [huInf_pos.ne']
      _ ≤ M s := mul_le_mul (le_add_of_nonneg_left hs) h1 (by positivity) (by linarith)
  let v0 : ℝ → ℝ := fun s ↦ -5 * p s * s; let R : ℝ := max 1 uInf + 1
  have hR_pos : 0 < R := by positivity
  let vClamp : ℝ → ℝ := fun s ↦ v0 (clamp0R R s)
  let K : ℝ := 5 * (3 * a ^ 2 * R ^ 2 + 10 * b ^ 2 * R ^ 4 + 2)
  have hK_nonneg : 0 ≤ K := by positivity
  have hv_lip : LipschitzWith (Real.toNNReal K) vClamp := by
    have hd : ∀ u : ℝ, HasDerivAt v0 (-5 * (3 * a ^ 2 * u ^ 2 + 10 * b ^ 2 * u ^ 4 - 2)) u :=
      fun u ↦ by
        have hu := hasDerivAt_id' u
        refine (((((hu.pow 2).const_mul (a ^ 2)).add ((hu.pow 4).const_mul (2 * b ^ 2))).sub_const
          2).const_mul (-5) |>.mul hu).congr_deriv (by dsimp; ring)
    have hbd : ∀ u ∈ Set.Icc 0 R, ‖deriv v0 u‖ ≤ K := fun u hu ↦ by
      rw [(hd u).deriv, Real.norm_eq_abs, abs_le]
      have hu2 : u ^ 2 ≤ R ^ 2 := by nlinarith [hu.1, hu.2]
      have hu4 : u ^ 4 ≤ R ^ 4 := by nlinarith [mul_le_mul hu2 hu2 (sq_nonneg u) (sq_nonneg R)]
      constructor <;> dsimp only [K] <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a * u),
        sq_nonneg (b * u ^ 2)]
    apply LipschitzWith.of_dist_le_mul; intro s t
    rw [Real.coe_toNNReal K hK_nonneg, Real.dist_eq, Real.dist_eq]
    have hm := (convex_Icc (0 : ℝ) R).norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ (hd u).differentiableAt) hbd
      ⟨le_max_left 0 _, max_le hR_pos.le (min_le_left R t)⟩
      ⟨le_max_left 0 _, max_le hR_pos.le (min_le_left R s)⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (abs_clamp0R_sub_le R s t) hK_nonneg)
  let u : ℝ → ℝ := ODE.globalSolution vClamp hv_lip 1
  have hu0 : u 0 = 1 := ODE.globalSolution_zero vClamp hv_lip 1
  have hu_ode : ∀ t : ℝ, HasDerivAt u (vClamp (u t)) t :=
    ODE.hasDerivAt_globalSolution vClamp hv_lip 1
  have hu_cont : Continuous u := ODE.continuous_globalSolution_apply vClamp hv_lip 1
  have hclamp_eq : ∀ {s : ℝ}, 0 ≤ s → s ≤ R → clamp0R R s = s := fun hs0 hsR ↦ by
    dsimp only [clamp0R]; rw [min_eq_right hsR, max_eq_right hs0]
  have hconst_eq : ∀ c : ℝ, 0 ≤ c → c ≤ R → v0 c = 0 →
      ODE.globalSolution vClamp hv_lip c = fun _ ↦ c := fun c hc0 hcR hvc ↦ by
    symm; apply ODE.eq_globalSolution vClamp hv_lip; intro t
    simpa [vClamp, hclamp_eq hc0 hcR, hvc] using hasDerivAt_const t c
  have hu_ne_eq : ∀ c : ℝ, 0 ≤ c → c ≤ R → v0 c = 0 → c ≠ 1 → ∀ t : ℝ, u t ≠ c :=
    fun c hc0 hcR hvc hne1 t htc ↦ by
      have heq := ODE.globalSolution_add vClamp hv_lip 1 t (-t)
      rw [add_neg_cancel, ODE.globalSolution_zero] at heq
      change ODE.globalSolution vClamp hv_lip 1 t = c at htc
      rw [htc, hconst_eq c hc0 hcR hvc] at heq; exact hne1 heq.symm
  have hu_pos : ∀ t : ℝ, 0 < u t := fun t ↦ by
    have hne0 := hu_ne_eq 0 le_rfl hR_pos.le (by dsimp only [v0]; ring) (by norm_num)
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hne0 t heq
    · rcases exists_time_eq_of_Icc hu_cont ⟨hlt.le, by rw [hu0]; norm_num⟩ with ⟨s, hs⟩
      exact hne0 s hs
  have hm_bounds : ∃ m : ℝ, 0 < m ∧ (∀ t ≥ 0, m ≤ u t ∧ u t ≤ max 1 uInf) ∧
      (∀ t ≥ 0, HasDerivAt u (v0 (u t)) t) := by
    have hv_uInf : v0 uInf = 0 := by dsimp only [v0]; rw [hp_fac]; ring
    have huInf_leR : uInf ≤ R := by dsimp only [R]; linarith [le_max_right (1 : ℝ) uInf]
    rcases lt_trichotomy 1 uInf with hlt | heq | hgt
    · have hu_lt : ∀ t : ℝ, u t < uInf := fun t ↦ by
        by_contra! hge
        rcases exists_time_eq_of_Icc hu_cont ⟨by rw [hu0]; exact hlt.le, hge⟩ with ⟨s, hs⟩
        exact hu_ne_eq uInf huInf_pos.le huInf_leR hv_uInf hlt.ne' s hs
      have hu_de : ∀ t : ℝ, HasDerivAt u (v0 (u t)) t := fun t ↦
        (hu_ode t).congr_deriv (by
          dsimp only [vClamp]
          rw [hclamp_eq (hu_pos t).le ((hu_lt t).le.trans huInf_leR)])
      have hu_mono : MonotoneOn u (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) hu_cont.continuousOn
          (fun t _ ↦ (hu_de t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
            rw [(hu_de t).deriv]; dsimp only [v0]; rw [hp_fac]
            have hm1 := mul_nonpos_of_nonpos_of_nonneg (sub_neg.mpr (hu_lt t)).le
              (le_trans (by positivity) (hM_ge (u t) (hu_pos t).le))
            linarith [mul_nonpos_of_nonpos_of_nonneg hm1 (hu_pos t).le]
      exact ⟨1, by norm_num, fun t ht ↦
        ⟨hu0 ▸ hu_mono (by simp) ht ht, (hu_lt t).le.trans (le_max_right 1 uInf)⟩,
        fun t _ ↦ hu_de t⟩
    · have hu_const : u = fun _ ↦ uInf := by
        dsimp only [u]; rw [← heq]; exact hconst_eq 1 (by norm_num)
          (by dsimp only [R]; linarith [le_max_left (1 : ℝ) uInf]) (by rw [heq]; exact hv_uInf)
      exact ⟨1, by norm_num, fun t _ ↦ by rw [hu_const, ← heq]; exact ⟨le_rfl, le_max_left 1 _⟩,
        fun t _ ↦ by rw [hu_const, hv_uInf]; exact hasDerivAt_const t uInf⟩
    · have huInf_lt : ∀ t : ℝ, uInf < u t := fun t ↦ by
        by_contra! hle
        rcases exists_time_eq_of_Icc hu_cont ⟨hle, by rw [hu0]; exact hgt.le⟩ with ⟨s, hs⟩
        exact hu_ne_eq uInf huInf_pos.le huInf_leR hv_uInf hgt.ne s hs
      have hu_anti : AntitoneOn u (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0) hu_cont.continuousOn
          (fun t _ ↦ (hu_ode t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
            rw [(hu_ode t).deriv]; dsimp only [vClamp, v0]; rw [hp_fac]
            have hc_ge : uInf ≤ clamp0R R (u t) :=
              (le_min huInf_leR (huInf_lt t).le).trans (le_max_right 0 _)
            have hc_pos : 0 ≤ clamp0R R (u t) := le_max_left 0 _
            have hm1 : 0 ≤ (clamp0R R (u t) - uInf) * M (clamp0R R (u t)) :=
              mul_nonneg (sub_nonneg.mpr hc_ge) (le_trans (by positivity) (hM_ge _ hc_pos))
            linarith [mul_nonneg hm1 hc_pos]
      have hu_le1 : ∀ t ≥ 0, u t ≤ 1 := fun t ht ↦ hu0 ▸ hu_anti (by simp) ht ht
      exact ⟨uInf, huInf_pos,
        fun t ht ↦ ⟨(huInf_lt t).le, (hu_le1 t ht).trans (le_max_left 1 uInf)⟩, fun t ht ↦ by
          have hcl := hclamp_eq (hu_pos t).le
            ((hu_le1 t ht).trans (by dsimp only [R]; linarith [le_max_left (1 : ℝ) uInf]))
          simpa [vClamp, hcl] using hu_ode t⟩
  rcases hm_bounds with ⟨m, hm_pos, hm_range, hu_deriv_exact⟩
  refine ⟨u, hu_cont, hu0, hu_deriv_exact, ?_⟩
  let c : ℝ := 20 * m / uInf; have hc_pos : 0 < c := by positivity
  let ψ : ℝ → ℝ := fun t ↦ (u t - uInf) ^ 2 * Real.exp (c * t)
  have hψ_bound : ∀ t ≥ 0, ψ t ≤ (1 - uInf) ^ 2 := fun T hT ↦ by
    have hψ_cont : ContinuousOn ψ (Icc 0 T) :=
      (((hu_cont.sub continuous_const).pow 2).mul
        ((continuous_const.mul continuous_id).rexp)).continuousOn
    have hψ_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt ψ
        ((c - 10 * u s * M (u s)) * (u s - uInf) ^ 2 * Real.exp (c * s)) s := fun s hs ↦ by
      have hd1 := ((hu_deriv_exact s hs.1.le).sub_const uInf).pow 2
      have hd2 : HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * s)) s :=
        (((hasDerivAt_id' s).const_mul c).exp).congr_deriv (by ring)
      refine (hd1.mul hd2).congr_deriv ?_
      change (2 : ℕ) * (u s - uInf) ^ (2 - 1) * v0 (u s) * Real.exp (c * s) +
          (u s - uInf) ^ 2 * (c * Real.exp (c * s)) = _
      dsimp only [v0]; rw [hp_fac]; ring
    have hψ_anti : AntitoneOn ψ (Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hψ_cont ?_ ?_
      · rw [interior_Icc]
        exact fun s hs ↦ (hψ_deriv s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro s hs; rw [(hψ_deriv s hs).deriv]
        have hprod : c ≤ 10 * u s * M (u s) := by
          calc c = 10 * m * (2 / uInf) := by dsimp only [c]; ring
            _ ≤ 10 * u s * M (u s) := mul_le_mul (by linarith [(hm_range s hs.1.le).1])
              (hM_ge (u s) (hm_pos.le.trans (hm_range s hs.1.le).1)) (by positivity)
              (by linarith [(hm_range s hs.1.le).1])
        have hnonneg : 0 ≤ (u s - uInf) ^ 2 * Real.exp (c * s) := by positivity
        nlinarith
    simpa [ψ, hu0] using hψ_anti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_zero : Tendsto (fun t ↦ (u t - uInf) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t ↦ (1 - uInf) ^ 2 * Real.exp (-c * t)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _), show (u t - uInf) ^ 2 = ψ t * Real.exp (-c * t) by
        dsimp only [ψ]
        rw [mul_assoc, ← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero, mul_one]]
      exact mul_le_mul_of_nonneg_right (hψ_bound t ht) (Real.exp_nonneg _)
    · have hlim : Tendsto (fun t ↦ Real.exp (-c * t)) atTop (𝓝 0) := by
        rw [show (fun t ↦ Real.exp (-c * t)) = (fun s ↦ Real.exp (-s)) ∘ (fun t ↦ c * t) from
          funext fun t ↦ congrArg Real.exp (by ring)]
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc_pos)
      simpa using hlim.const_mul ((1 - uInf) ^ 2)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero; rw [Real.sqrt_zero] at hsqrt
  simpa [Real.norm_eq_abs] using
    hsqrt.congr' (Filter.Eventually.of_forall fun t ↦ Real.sqrt_sq_eq_abs (u t - uInf))

private theorem gradientFlow_ellipse_branch {x : E2}
    (hx : x ∈ Metric.thickening (1 / 4) ellipseXStar) :
    ∃ γ : ℝ → E2, γ 0 = x ∧ (∀ t ≥ 0, HasDerivAt γ (-gradient ellipseLoss (γ t)) t) ∧
      (∀ t ≥ 0, γ t ∈ Metric.thickening (1 / 4) ellipseXStar) ∧
      Tendsto γ atTop (𝓝 (ellipsePhi x)) := by
  have hx_ne : x ≠ 0 := ne_zero_of_mem_thickening hx
  rcases scalarFlow_of_ne_zero hx_ne with ⟨u, hu_cont, hu0, hu_deriv, hu_lim⟩
  let a := x.ofLp 0; let b := x.ofLp 1; let γ : ℝ → E2 := fun t ↦ !₂[a * u t, b * u t ^ 2]
  have hγ0 : γ 0 = x := by ext i; fin_cases i <;> simp [γ, a, b, hu0]
  have hγ_deriv : ∀ t ≥ 0, HasDerivAt γ (-gradient ellipseLoss (γ t)) t := fun t ht ↦ by
    refine (hasDerivAt_vec2 ((hu_deriv t ht).const_mul a)
      (((hu_deriv t ht).pow 2).const_mul b)).congr_deriv ?_
    ext i; fin_cases i <;> rw [PiLp.neg_apply, gradient_ellipseLoss, ellipseQ_apply] <;>
      (dsimp [γ]; ring)
  have hγ_eq : γ = fun t ↦ (a * u t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (b * u t ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    funext fun t ↦ vec2_eq_basis_sum (a * u t) (b * u t ^ 2)
  have hγ_cont : Continuous γ := by
    rw [hγ_eq]; exact ((continuous_const.mul hu_cont).smul continuous_const).add
      ((continuous_const.mul (hu_cont.pow 2)).smul continuous_const)
  have hγ_lim : Tendsto γ atTop (𝓝 (ellipsePhi x)) := by
    let D := a ^ 2 + Real.sqrt (a ^ 4 + 16 * b ^ 2); let uInf := 2 / Real.sqrt D
    have h0 : Tendsto (fun t ↦ a * u t) atTop (𝓝 (2 * a / Real.sqrt D)) := by
      have hm := (tendsto_const_nhds (x := a)).mul hu_lim
      rwa [show a * uInf = 2 * a / Real.sqrt D by dsimp only [uInf]; ring] at hm
    have h1 : Tendsto (fun t ↦ b * u t ^ 2) atTop (𝓝 (4 * b / D)) := by
      have hm := (tendsto_const_nhds (x := b)).mul (hu_lim.pow 2)
      rwa [show b * uInf ^ 2 = 4 * b / D by
        dsimp only [uInf]; rw [div_pow, Real.sq_sqrt (ellipseD_pos hx_ne).le]; ring] at hm
    rw [hγ_eq, show ellipsePhi x =
        (2 * a / Real.sqrt D) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (4 * b / D) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) by
      rw [ellipsePhi_apply]; exact vec2_eq_basis_sum _ _]
    exact (h0.smul_const _).add (h1.smul_const _)
  have hthick : ∀ t ≥ 0, γ t ∈ Metric.thickening (1 / 4) ellipseXStar := by
    have hne_xs : ellipseXStar.Nonempty := ⟨ellipseFlatPos, ellipseFlatPos_mem_ellipseXStar⟩
    let d : ℝ → ℝ := fun t ↦ Metric.infDist (γ t) ellipseXStar
    have hd_cont : Continuous d := (Metric.continuous_infDist_pt ellipseXStar).comp hγ_cont
    rcases Metric.mem_thickening_iff.mp hx with ⟨y0, hy0, hxy0⟩
    have hd0 : d 0 < 1 / 4 := by
      dsimp only [d]; rw [hγ0, Metric.infDist_lt_iff hne_xs]; exact ⟨y0, hy0, hxy0⟩
    intro t₁ ht₁; rw [Metric.mem_thickening_iff, ← Metric.infDist_lt_iff hne_xs]
    change d t₁ < 1 / 4; by_contra! hge
    let r : ℝ := (d 0 + 1 / 4) / 2
    have hr_gt0 : d 0 < r := by dsimp only [r]; linarith
    have hr_lt : r < 1 / 4 := by dsimp only [r]; linarith
    have hr_pos : 0 < r := lt_of_le_of_lt Metric.infDist_nonneg hr_gt0
    let S := {t ∈ Icc 0 t₁ | d t ≤ r}
    have hS_bdd : BddAbove S := ⟨t₁, fun t ht ↦ ht.1.2⟩
    let t₀ := sSup S
    have ht₀_mem : t₀ ∈ S :=
      (isClosed_Icc.inter (isClosed_le hd_cont continuous_const)).csSup_mem
        ⟨0, ⟨le_rfl, ht₁⟩, hr_gt0.le⟩ hS_bdd
    have ht₀_lt : t₀ < t₁ :=
      lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by rw [heq] at ht₀_mem; linarith [ht₀_mem.2]
    have hd_t₀ : d t₀ = r := by
      refine le_antisymm ht₀_mem.2 ?_; by_contra! hlt_r
      rcases Metric.mem_nhds_iff.mp ((isOpen_lt hd_cont continuous_const).mem_nhds hlt_r) with
        ⟨δ, hδ, hball⟩
      let s := min t₁ (t₀ + δ / 2); have hs_gt : t₀ < s := lt_min ht₀_lt (by linarith)
      have hs_dist : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]; linarith [min_le_right t₁ (t₀ + δ / 2)]
      exact not_lt_of_ge (le_csSup hS_bdd
        ⟨⟨ht₀_mem.1.1.trans hs_gt.le, min_le_left _ _⟩, (hball hs_dist).le⟩) hs_gt
    rcases isClosed_ellipseXStar.exists_infDist_eq_dist hne_xs (γ t₀) with ⟨yStar, hyStar, hdist_eq⟩
    have hdist_r : dist (γ t₀) yStar = r := hdist_eq.symm.trans hd_t₀
    have hinner_neg : ⟪γ t₀ - yStar, -gradient ellipseLoss (γ t₀)⟫ < 0 :=
      inner_closest_neg_gradient_neg hyStar
        (fun w hw ↦ by rw [← hdist_eq]; exact Metric.infDist_le_dist_of_mem hw)
        (hdist_r ▸ hr_pos) (hdist_r ▸ hr_lt)
    let g : ℝ → ℝ := fun t ↦ ‖γ t - yStar‖ ^ 2
    have hg_deriv : HasDerivAt g (2 * ⟪γ t₀ - yStar, -gradient ellipseLoss (γ t₀)⟫) t₀ := by
      have hd := (hγ_deriv t₀ ht₀_mem.1.1).sub_const yStar
      rw [show g = fun t ↦ ⟪γ t - yStar, γ t - yStar⟫ from
        funext fun t ↦ (real_inner_self_eq_norm_sq _).symm]
      refine (HasDerivAt.inner ℝ hd hd).congr_deriv ?_
      rw [real_inner_comm (γ t₀ - yStar) (-gradient ellipseLoss (γ t₀))]; ring
    have hev_neg : ∀ᶠ h in 𝓝[>] (0 : ℝ), h⁻¹ • (g (t₀ + h) - g t₀) < 0 :=
      hg_deriv.tendsto_slope_zero_right.eventually
        ((isOpen_lt continuous_id continuous_const).mem_nhds (by dsimp; linarith))
    rcases Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_neg) with ⟨δ, hδ, hball⟩
    let h := min ((t₁ - t₀) / 2) (δ / 2); have hh_pos : 0 < h := lt_min (by linarith) (by linarith)
    have hh_dist : dist h 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
      linarith [min_le_right ((t₁ - t₀) / 2) (δ / 2)]
    have hg_lt : g (t₀ + h) < g t₀ := by
      have hm := mul_lt_mul_of_pos_left
        (by simpa [smul_eq_mul] using hball hh_dist hh_pos) hh_pos
      rw [mul_inv_cancel_left₀ hh_pos.ne', mul_zero] at hm; linarith
    have hdist_lt : dist (γ (t₀ + h)) yStar < r := by
      have hg_t₀ : g t₀ = r ^ 2 := by dsimp only [g]; rw [← dist_eq_norm, hdist_r]
      rw [hg_t₀] at hg_lt; dsimp only [g] at hg_lt; rw [← dist_eq_norm] at hg_lt
      simpa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hr_pos.le] using
        Real.sqrt_lt_sqrt (sq_nonneg _) hg_lt
    linarith [le_csSup hS_bdd ⟨⟨by linarith [ht₀_mem.1.1],
      by linarith [min_le_left ((t₁ - t₀) / 2) (δ / 2)]⟩,
      (Metric.infDist_le_dist_of_mem hyStar).trans hdist_lt.le⟩]
  exact ⟨γ, hγ0, hγ_deriv, hthick, hγ_lim⟩

/-- Verification of `LocalMinimaNeighborhood` for `ellipseLoss`, `ellipsePhi`, and `ellipseXStar`
with radius `ζ = 1 / 4` and PL constant `α = 5`. -/
theorem localMinimaNeighborhood_ellipse :
    LocalMinimaNeighborhood ellipseLoss ellipsePhi ellipseXStar (1 / 4) 5 where
  zeta_pos := by norm_num
  alpha_pos := by norm_num
  xStar_nonempty := ⟨ellipseFlatPos, ellipseFlatPos_mem_ellipseXStar⟩
  gradient_eq_zero_of_mem _ hx := gradient_ellipseLoss_eq_zero_of_mem hx
  contDiffOn_f := (contDiff_ellipseLoss.of_le (by decide)).contDiffOn
  contDiffOn_Phi x hx :=
    ((contDiffAt_ellipsePhi (ne_zero_of_mem_thickening hx)).of_le (by decide)).contDiffWithinAt
  Phi_mem_xStar x hx := ellipsePhi_mem_ellipseXStar (ne_zero_of_mem_thickening hx)
  Phi_idem x hx := ellipsePhi_idem (ne_zero_of_mem_thickening hx)
  Phi_eq_self_of_mem _ hx := ellipsePhi_eq_self_of_mem hx
  gradientFlow_in_neighborhood _ hx := gradientFlow_ellipse_branch hx
  local_pl _ hx := local_pl_ellipseLoss hx

end GradientFlowAndNeighborhood

section BoundsAndEmpiricalRisk

private def ellipseAnnulus : Set E2 := {z : E2 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}

private theorem isCompact_ellipseAnnulus : IsCompact ellipseAnnulus :=
  Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    (Metric.isBounded_iff_subset_closedBall 0 |>.mpr
      ⟨2, fun _ hz ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2⟩)

private theorem thickening_subset_ellipseAnnulus :
    Metric.thickening (1 / 4) ellipseXStar ⊆ ellipseAnnulus := fun _ hx ↦
  let h := norm_bounds_of_mem_thickening hx; ⟨by linarith [h.1], h.2.le⟩

private theorem closedBall_quarter_subset_ellipseAnnulus {x : E2}
    (hx : x ∈ Metric.thickening (1 / 4) ellipseXStar) :
    Metric.closedBall x (1 / 4) ⊆ ellipseAnnulus := fun z hz ↦ by
  have hx_b := norm_bounds_of_mem_thickening hx; rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have h1 : ‖x‖ ≤ ‖z‖ + ‖z - x‖ := by simpa [norm_sub_rev] using norm_le_insert' x z
  have hhigh : ‖z‖ ≤ 2 := by
    rcases Metric.mem_thickening_iff.mp hx with ⟨y, hy, hxy⟩; rw [dist_eq_norm] at hxy
    linarith [(norm_bounds_of_mem_ellipseXStar hy).2, norm_le_insert' x y, norm_le_insert' z x]
  exact ⟨by linarith, hhigh⟩

private theorem ellipseAnnulus_ne_zero {z : E2} (hz : z ∈ ellipseAnnulus) : z ≠ 0 := fun h0 ↦ by
  have h := hz.1; rw [h0, norm_zero] at h; linarith

private theorem phi_bounds :
    (∃ M1 : ℝ, 0 < M1 ∧ ∀ x ∈ ellipseAnnulus, ‖fderiv ℝ ellipsePhi x‖ ≤ M1) ∧
    (∃ M2 : ℝ, 0 < M2 ∧ ∀ x ∈ Metric.thickening (1 / 4) ellipseXStar,
      ∀ y ∈ Metric.thickening (1 / 4) ellipseXStar,
        ‖fderiv ℝ ellipsePhi x - fderiv ℝ ellipsePhi y‖ ≤ M2 * ‖x - y‖) := by
  rcases isCompact_ellipseAnnulus.exists_bound_of_continuousOn fun z hz ↦
      ((contDiffAt_ellipsePhi (ellipseAnnulus_ne_zero hz)).continuousAt_fderiv
        (by decide)).continuousWithinAt with ⟨C1, hC1⟩
  rcases isCompact_ellipseAnnulus.exists_bound_of_continuousOn fun z hz ↦
      (((contDiffAt_ellipsePhi (ellipseAnnulus_ne_zero hz)).fderiv_right (m := 2)
        (by decide)).continuousAt_fderiv (by decide)).continuousWithinAt with ⟨C2, hC2⟩
  let M1 := max C1 1
  have hM1 : ∀ x ∈ ellipseAnnulus, ‖fderiv ℝ ellipsePhi x‖ ≤ M1 :=
    fun x hx ↦ (hC1 x hx).trans (le_max_left C1 1)
  let M2 := max (max C2 1) (8 * M1)
  refine ⟨⟨M1, lt_of_lt_of_le (by norm_num) (le_max_right C1 1), hM1⟩,
    ⟨M2, by positivity, fun x hx y hy ↦ ?_⟩⟩
  by_cases hclose : ‖x - y‖ < 1 / 4
  · have hsub := closedBall_quarter_subset_ellipseAnnulus hx
    have hmvt := (convex_closedBall x (1 / 4)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ ((contDiffAt_ellipsePhi (ellipseAnnulus_ne_zero (hsub hz))).fderiv_right (m := 2)
        (by decide)).differentiableAt (by decide))
      (fun z hz ↦ (hC2 z (hsub hz)).trans
        ((le_max_left C2 1).trans (le_max_left (max C2 1) (8 * M1))))
      (Metric.mem_closedBall_self (by norm_num))
      (by rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hclose.le)
    rw [norm_sub_rev] at hmvt; simpa [norm_sub_rev] using hmvt
  · have hfar : 1 / 4 ≤ ‖x - y‖ := not_lt.mp hclose
    calc ‖fderiv ℝ ellipsePhi x - fderiv ℝ ellipsePhi y‖
        ≤ ‖fderiv ℝ ellipsePhi x‖ + ‖fderiv ℝ ellipsePhi y‖ := norm_sub_le _ _
      _ ≤ 2 * M1 := by
        linarith [hM1 x (thickening_subset_ellipseAnnulus hx),
          hM1 y (thickening_subset_ellipseAnnulus hy)]
      _ = 8 * M1 * (1 / 4) := by ring
      _ ≤ 8 * M1 * ‖x - y‖ := by gcongr
      _ ≤ M2 * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private theorem gradient_eq_toDual_symm_fderiv (g : E2 → ℝ) :
    gradient g = fun x ↦ (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ g x) := by
  ext x; simp [← toDual_gradient]

private theorem thickening_subset_closedBall2 {x : E2}
    (hx : x ∈ Metric.thickening (1 / 4) ellipseXStar) : x ∈ Metric.closedBall (0 : E2) 2 := by
  rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_bounds_of_mem_thickening hx).2.le

private theorem bound_and_lip_on_thickening {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E2 → F} (hh : ContDiff ℝ ∞ h) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ Metric.thickening (1 / 4) ellipseXStar, ‖fderiv ℝ h x‖ ≤ C) ∧
      (∀ x ∈ Metric.thickening (1 / 4) ellipseXStar,
        ∀ y ∈ Metric.thickening (1 / 4) ellipseXStar, ‖h x - h y‖ ≤ C * ‖x - y‖) := by
  rcases (isCompact_closedBall (0 : E2) 2).exists_bound_of_continuousOn
      (hh.fderiv_right (m := ∞) (by simp)).continuous.continuousOn with ⟨C0, hC0⟩
  refine ⟨max C0 1, lt_of_lt_of_le (by norm_num) (le_max_right C0 1),
    fun x hx ↦ (hC0 x (thickening_subset_closedBall2 hx)).trans (le_max_left C0 1),
    fun x hx y hy ↦ by
      simpa using (convex_closedBall (0 : E2) 2).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hh.differentiable (by decide)).differentiableAt)
        (fun z hz ↦ (hC0 z hz).trans (le_max_left C0 1))
        (thickening_subset_closedBall2 hy) (thickening_subset_closedBall2 hx)⟩

private def mkSmoothnessBoundsOfContDiff {g : E2 → ℝ} (hg : ContDiff ℝ ∞ g) :
    SmoothnessBounds g ellipsePhi ellipseXStar (1 / 4) :=
  let hgrad_cd : ContDiff ℝ ∞ (gradient g) := by
    rw [gradient_eq_toDual_symm_fderiv]
    exact (InnerProductSpace.toDual ℝ E2).symm.toContinuousLinearMap.contDiff.comp
      (hg.fderiv_right (m := ∞) (by simp))
  let h2_cd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (gradient g))) :=
    (hgrad_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  let hB1 := bound_and_lip_on_thickening hgrad_cd; let hB2 := bound_and_lip_on_thickening h2_cd
  let hC3_ex := (isCompact_closedBall (0 : E2) 2).exists_bound_of_continuousOn
    h2_cd.continuous.continuousOn
  { beta := Classical.choose hB1, beta_pos := (Classical.choose_spec hB1).1
    lipschitz_gradient := (Classical.choose_spec hB1).2.2
    bound_dPhi := Classical.choose phi_bounds.1
    bound_dPhi_pos := (Classical.choose_spec phi_bounds.1).1
    norm_fderiv_Phi_le := fun x hx ↦
      (Classical.choose_spec phi_bounds.1).2 x (thickening_subset_ellipseAnnulus hx)
    bound_d2Phi := Classical.choose phi_bounds.2
    bound_d2Phi_pos := (Classical.choose_spec phi_bounds.2).1
    lipschitz_fderiv_Phi := (Classical.choose_spec phi_bounds.2).2
    bound_d3f := max (Classical.choose hC3_ex) 1
    bound_d3f_pos := lt_of_lt_of_le (by norm_num) (le_max_right _ 1)
    norm_fderiv2_gradient_le := fun x hx ↦
      (Classical.choose_spec hC3_ex x (thickening_subset_closedBall2 hx)).trans (le_max_left _ 1)
    bound_d4f := Classical.choose hB2, bound_d4f_pos := (Classical.choose_spec hB2).1
    lipschitz_fderiv2_gradient := (Classical.choose_spec hB2).2.2 }

private def sampleBounds0 := mkSmoothnessBoundsOfContDiff (contDiff_ellipseSampleLoss 0)
private def sampleBounds1 := mkSmoothnessBoundsOfContDiff (contDiff_ellipseSampleLoss 1)
private def rawLossBounds := mkSmoothnessBoundsOfContDiff contDiff_ellipseLoss

/-- Concrete `SmoothnessBounds` witness for `ellipseLoss` on
`Metric.thickening (1 / 4) ellipseXStar` with `beta ≥ 64` and `beta ≥ (sampleBounds i).beta`. -/
def smoothnessBounds_ellipse : SmoothnessBounds ellipseLoss ellipsePhi ellipseXStar (1 / 4) :=
  let B := max 64 (max rawLossBounds.beta (max sampleBounds0.beta sampleBounds1.beta))
  have hB : rawLossBounds.beta ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  { beta := B, beta_pos := lt_of_lt_of_le rawLossBounds.beta_pos hB
    lipschitz_gradient := fun x hx y hy ↦ (rawLossBounds.lipschitz_gradient x hx y hy).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    bound_dPhi := rawLossBounds.bound_dPhi, bound_dPhi_pos := rawLossBounds.bound_dPhi_pos
    norm_fderiv_Phi_le := rawLossBounds.norm_fderiv_Phi_le
    bound_d2Phi := rawLossBounds.bound_d2Phi, bound_d2Phi_pos := rawLossBounds.bound_d2Phi_pos
    lipschitz_fderiv_Phi := rawLossBounds.lipschitz_fderiv_Phi
    bound_d3f := rawLossBounds.bound_d3f, bound_d3f_pos := rawLossBounds.bound_d3f_pos
    norm_fderiv2_gradient_le := rawLossBounds.norm_fderiv2_gradient_le
    bound_d4f := rawLossBounds.bound_d4f, bound_d4f_pos := rawLossBounds.bound_d4f_pos
    lipschitz_fderiv2_gradient := rawLossBounds.lipschitz_fderiv2_gradient }

/-- `64 ≤ smoothnessBounds_ellipse.beta`. -/
theorem sixtyFour_le_smoothnessBounds_ellipse_beta : 64 ≤ smoothnessBounds_ellipse.beta :=
  le_max_left 64 _

private theorem gradient_ellipsePred_ne_zero_of_ne_zero (i : Fin 2) {z : E2} (hz : z ≠ 0) :
    gradient (ellipsePred i) z ≠ 0 := fun hg ↦ by
  have hsq0 : ‖gradient (ellipsePred i) z‖ ^ 2 = 0 := by rw [hg, norm_zero]; norm_num
  have hzsq : 0 < z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 := by
    rw [← norm_sq_eq_coords]; exact pow_pos (norm_pos_iff.mpr hz) 2
  have hsq_pos : 0 < ‖gradient (ellipsePred i) z‖ ^ 2 := by
    fin_cases i <;> rw [norm_sq_eq_coords, gradient_ellipsePred] <;> dsimp <;> nlinarith
  linarith

/-- Verification of `EmpiricalRiskLoss` (`n = 2`) for the elliptic valley objective. -/
theorem empiricalRiskLoss_ellipse :
    EmpiricalRiskLoss 2 ellipsePred ellipseLabel ellipseScalarLoss ellipseSampleLoss ellipseLoss
      ellipseXStar where
  n_pos := by norm_num
  fi_eq _ _ := rfl
  f_eq x := by rw [Fin.sum_univ_two]; simp [ellipseLoss]
  ell_min y0 z := by
    rw [ellipseScalarLoss_apply, ellipseScalarLoss_apply, sub_self]; nlinarith [sq_nonneg (z - y0)]
  ell_deriv_eq_zero y0 := by
    have h : HasDerivAt (fun z : ℝ ↦ ellipseScalarLoss z y0) (y0 - y0) y0 :=
      (((hasDerivAt_id' y0).sub_const y0).pow 2 |>.const_mul (1 / 2 : ℝ)).congr_deriv
        (by dsimp; ring)
    rw [h.deriv, sub_self]
  ell_second_deriv_pos y0 := by
    rw [show deriv (fun z : ℝ ↦ ellipseScalarLoss z y0) = fun z : ℝ ↦ z - y0 from funext fun z ↦
      ((((hasDerivAt_id' z).sub_const y0).pow 2 |>.const_mul (1 / 2 : ℝ)).congr_deriv
        (by dsimp; ring)).deriv,
      ((hasDerivAt_id' y0).sub_const y0).deriv]; norm_num
  xStar_eq := by
    ext x; rw [mem_ellipseXStar_iff, Set.mem_ofPred_eq]; constructor
    · intro hq i; fin_cases i
      · change ellipsePred 0 x = ellipseLabel 0; simp only [ellipsePred_zero, ellipseLabel_zero, hq]
      · change ellipsePred 1 x = ellipseLabel 1
        simp only [ellipsePred_one, ellipseLabel_one, hq]; norm_num
    · intro h; simpa using h 0
  gradient_p_ne_zero x hx i := gradient_ellipsePred_ne_zero_of_ne_zero i fun h0 ↦ by
    have hq := (mem_ellipseXStar_iff x).mp hx; rw [h0] at hq; simp [ellipseQ_apply] at hq

private theorem contDiffAt_unitGrad (i : Fin 2) {z : E2} (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (fun w : E2 ↦ (‖gradient (ellipsePred i) w‖⁻¹) • gradient (ellipsePred i) w)
      z := by
  have hgrad_cd : ContDiff ℝ ∞ (gradient (ellipsePred i)) := by
    rw [gradient_eq_toDual_symm_fderiv]
    exact (InnerProductSpace.toDual ℝ E2).symm.toContinuousLinearMap.contDiff.comp
      ((contDiff_ellipsePred i).fderiv_right (m := ∞) (by simp))
  have hne := gradient_ellipsePred_ne_zero_of_ne_zero i hz
  have hgrad2 : ContDiffAt ℝ 2 (gradient (ellipsePred i)) z := hgrad_cd.contDiffAt.of_le (by simp)
  exact ((hgrad2.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hgrad2

/-- Concrete `SampleSmoothnessBounds` witness for `ellipsePred`, `ellipseLabel`,
`ellipseScalarLoss`, `ellipseSampleLoss`, and `smoothnessBounds_ellipse`. -/
def sampleSmoothnessBounds_ellipse :
    SampleSmoothnessBounds 2 ellipsePred ellipseLabel ellipseScalarLoss ellipseSampleLoss
      smoothnessBounds_ellipse :=
  let hD0 := isCompact_ellipseAnnulus.exists_bound_of_continuousOn fun z hz ↦
    ((contDiffAt_unitGrad 0 (ellipseAnnulus_ne_zero hz)).continuousAt_fderiv
      (by decide)).continuousWithinAt
  let hD1 := isCompact_ellipseAnnulus.exists_bound_of_continuousOn fun z hz ↦
    ((contDiffAt_unitGrad 1 (ellipseAnnulus_ne_zero hz)).continuousAt_fderiv
      (by decide)).continuousWithinAt
  let D0 := Classical.choose hD0; let D1 := Classical.choose hD1
  { contDiffOn_fi := fun i ↦ ((contDiff_ellipseSampleLoss i).of_le (by decide)).contDiffOn
    contDiffOn_p := fun i ↦ ((contDiff_ellipsePred i).of_le (by decide)).contDiffOn
    contDiff_ell := fun i ↦ by
      rw [show (fun z : ℝ ↦ ellipseScalarLoss z (ellipseLabel i)) =
          fun z ↦ (1 / 2 : ℝ) * (z - ellipseLabel i) ^ 2 from rfl]
      exact contDiff_const.mul (((contDiff_id (n := 2)).sub contDiff_const).pow 2)
    sampleBounds | ⟨0, _⟩ => sampleBounds0 | ⟨1, _⟩ => sampleBounds1
    beta_sample_le := fun i ↦ by
      fin_cases i
      · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 64 _))
      · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 64 _))
    bound_du := max 1 (max D0 D1), bound_du_pos := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
    differentiableAt_unitGrad_p := fun i x hx ↦
      (contDiffAt_unitGrad i (ne_zero_of_mem_thickening hx)).differentiableAt (by decide)
    norm_fderiv_unitGrad_p_le := fun i x hx ↦ by
      have hxA := thickening_subset_ellipseAnnulus hx
      fin_cases i
      · exact (Classical.choose_spec hD0 x hxA).trans ((le_max_left _ _).trans (le_max_right 1 _))
      · exact (Classical.choose_spec hD1 x hxA).trans
          ((le_max_right _ _).trans (le_max_right 1 _)) }

end BoundsAndEmpiricalRisk

section Remark2AndJointWitness

private theorem samStep_horizontal_axis {η η' ρ eps0 : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 40) (hη'_pos : 0 < η') (hη'_le : η' ≤ 1 / 40)
    {x : E2} (hx1 : x.ofLp 1 = 0) (hx0_lo : Real.sqrt 2 < x.ofLp 0) (hx0_hi : x.ofLp 0 < 2)
    (sample : Fin 2 × ℝ) :
    (samStep ellipseLoss ellipseSampleLoss η η' ρ eps0 x sample).ofLp 1 = 0 ∧
      Real.sqrt 2 < (samStep ellipseLoss ellipseSampleLoss η η' ρ eps0 x sample).ofLp 0 ∧
      (samStep ellipseLoss ellipseSampleLoss η η' ρ eps0 x sample).ofLp 0 ≤ x.ofLp 0 := by
  have hx_sq : 2 < x.ofLp 0 ^ 2 := by
    have hp := pow_lt_pow_left₀ hx0_lo (Real.sqrt_nonneg 2) (by norm_num : (2 : ℕ) ≠ 0)
    rwa [Real.sq_sqrt (by norm_num)] at hp
  have hx0_pos : 0 < x.ofLp 0 := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hx0_lo
  have hgrad_f : gradient ellipseLoss x = !₂[5 * (x.ofLp 0 ^ 2 - 2) * x.ofLp 0, 0] := by
    rw [gradient_ellipseLoss, show ellipseQ x = x.ofLp 0 ^ 2 by simp [ellipseQ_apply, hx1], hx1]
    ext i; fin_cases i <;> simp
  have hgrad_f_ne : gradient ellipseLoss x ≠ 0 := fun h0 ↦ by
    have hc0 : (gradient ellipseLoss x).ofLp 0 = 0 := by rw [h0]; rfl
    rw [hgrad_f] at hc0; change 5 * (x.ofLp 0 ^ 2 - 2) * x.ofLp 0 = 0 at hc0
    nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 5) (sub_pos.mpr hx_sq)) hx0_pos]
  have hstep_axis : ∀ s : ℝ, 0 < s → s ≤ 1 / 40 →
      (x - s • gradient ellipseLoss x).ofLp 1 = 0 ∧
      Real.sqrt 2 < (x - s • gradient ellipseLoss x).ofLp 0 ∧
      (x - s • gradient ellipseLoss x).ofLp 0 ≤ x.ofLp 0 := fun s hs_pos hs_le ↦ by
    let y := x - s • gradient ellipseLoss x
    have hy1 : y.ofLp 1 = 0 := by
      change x.ofLp 1 - s * (gradient ellipseLoss x).ofLp 1 = 0; rw [hgrad_f, hx1]; simp
    have hy0_eq : y.ofLp 0 = x.ofLp 0 - 5 * s * (x.ofLp 0 ^ 2 - 2) * x.ofLp 0 := by
      change x.ofLp 0 - s * (gradient ellipseLoss x).ofLp 0 = _; rw [hgrad_f]; simp; ring
    have hfac_eq : y.ofLp 0 - Real.sqrt 2 =
        (x.ofLp 0 - Real.sqrt 2) * (1 - 5 * s * x.ofLp 0 * (x.ofLp 0 + Real.sqrt 2)) := by
      rw [hy0_eq, show x.ofLp 0 - 5 * s * (x.ofLp 0 ^ 2 - 2) * x.ofLp 0 - Real.sqrt 2 =
          x.ofLp 0 - 5 * s * (x.ofLp 0 ^ 2 - Real.sqrt 2 ^ 2) * x.ofLp 0 - Real.sqrt 2 by
        rw [Real.sq_sqrt (by norm_num)]]; ring
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      have hlt := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < 2 ^ 2)
      rwa [Real.sqrt_sq (by norm_num)] at hlt
    have hprod_lt : 5 * s * x.ofLp 0 * (x.ofLp 0 + Real.sqrt 2) < 1 := by
      have h1 : x.ofLp 0 * (x.ofLp 0 + Real.sqrt 2) < 2 * (2 + 2) := by nlinarith
      nlinarith
    have hsub_pos : 0 < 5 * s * (x.ofLp 0 ^ 2 - 2) * x.ofLp 0 :=
      mul_pos (mul_pos (mul_pos (by norm_num) hs_pos) (sub_pos.mpr hx_sq)) hx0_pos
    exact ⟨hy1,
      by rw [← sub_pos, hfac_eq]; exact mul_pos (sub_pos.mpr hx0_lo) (sub_pos.mpr hprod_lt),
      by rw [hy0_eq]; linarith⟩
  by_cases hle : ‖gradient ellipseLoss x‖ ≤ eps0
  · rw [samStep_of_le hle]
    let gi := gradient (ellipseSampleLoss sample.1) x
    let z := x + (ρ * sample.2) • ((‖gi‖⁻¹) • gi)
    have hgi1 : gi.ofLp 1 = 0 := by
      dsimp only [gi]; rw [gradient_ellipseSampleLoss]; split_ifs <;> simp [hx1]
    have hz1 : z.ofLp 1 = 0 := by
      change x.ofLp 1 + (ρ * sample.2) * (‖gi‖⁻¹ * gi.ofLp 1) = 0; rw [hx1, hgi1]; ring
    have hgz1 : (gradient (ellipseSampleLoss sample.1) z).ofLp 1 = 0 := by
      rw [gradient_ellipseSampleLoss]; split_ifs <;> simp [hz1]
    have hperp :
        projPerp (gradient ellipseLoss x) (gradient (ellipseSampleLoss sample.1) z) = 0 := by
      let u := gradient ellipseLoss x; let v := gradient (ellipseSampleLoss sample.1) z
      have hu1 : u.ofLp 1 = 0 := by dsimp only [u]; rw [hgrad_f]; rfl
      have hu0_ne : u.ofLp 0 ≠ 0 := fun h0 ↦
        hgrad_f_ne (by ext i; fin_cases i <;> [exact h0; exact hu1])
      have hscalar : v = (v.ofLp 0 / u.ofLp 0) • u := by
        ext i; fin_cases i
        · change v.ofLp 0 = (v.ofLp 0 / u.ofLp 0) * u.ofLp 0; field_simp [hu0_ne]
        · change v.ofLp 1 = (v.ofLp 0 / u.ofLp 0) * u.ofLp 1; rw [hgz1, hu1, mul_zero]
      change projPerp u v = 0; rw [hscalar, projPerp_smul, projPerp_self, smul_zero]
    dsimp only; rw [hperp, add_zero]; exact hstep_axis η hη_pos hη_le
  · rw [samStep_of_gt (not_le.mp hle)]; exact hstep_axis η' hη'_pos hη'_le

/-- Along the positive horizontal axis `x₀ = !₂[a₀, 0]` with `√2 < a₀ ≤ √2 + 1 / 8`, every
`samIterate` stays strictly inside `{x | x₂ = 0 ∧ √2 < x₁ ≤ a₀}` and
`Metric.thickening (1 / 4) ellipseXStar`, with nonvanishing sample gradients
`gradient (ellipseSampleLoss i) (samIterate ...) ≠ 0` for all `i : Fin 2` and `t ≤ T` (Remark 2). -/
theorem samIterate_sampleGrad_ne_zero_ellipse
    {η η' ρ eps0 a0 : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 40) (hη'_pos : 0 < η') (hη'_le : η' ≤ 1 / 40)
    (ha0_lo : Real.sqrt 2 < a0) (ha0_hi : a0 ≤ Real.sqrt 2 + 1 / 8)
    {T : ℕ} (samples : Fin T → Fin 2 × ℝ) :
    ∀ t (ht : t ≤ T),
      let xt := samIterate ellipseLoss ellipseSampleLoss η η' ρ eps0 !₂[a0, 0] samples t ht
      xt ∈ Metric.thickening (1 / 4) ellipseXStar ∧
        ∀ i : Fin 2, gradient (ellipseSampleLoss i) xt ≠ 0 := by
  have ha0_lt2 : a0 < 2 := by
    have hlt := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)
    rw [Real.sqrt_sq (by norm_num)] at hlt; linarith
  have hinv : ∀ t (ht : t ≤ T),
      let xt := samIterate ellipseLoss ellipseSampleLoss η η' ρ eps0 !₂[a0, 0] samples t ht
      xt.ofLp 1 = 0 ∧ Real.sqrt 2 < xt.ofLp 0 ∧ xt.ofLp 0 ≤ a0 := by
    intro t; induction t with
    | zero => intro ht; simp only [samIterate_zero]; exact ⟨rfl, ha0_lo, le_rfl⟩
    | succ t ih =>
      intro ht; rw [samIterate_succ]
      rcases ih (Nat.le_of_succ_le ht) with ⟨h1, h0_lo, h0_le⟩
      rcases samStep_horizontal_axis hη_pos hη_le hη'_pos hη'_le h1 h0_lo
          (h0_le.trans_lt ha0_lt2) (samples ⟨t, Nat.lt_of_succ_le ht⟩) with ⟨h1', h0_lo', h0_le'⟩
      exact ⟨h1', h0_lo', h0_le'.trans h0_le⟩
  intro t ht xt; rcases hinv t ht with ⟨h1, h0_lo, h0_le⟩; refine ⟨?_, ?_⟩
  · rw [Metric.mem_thickening_iff]
    refine ⟨ellipseFlatPos, ellipseFlatPos_mem_ellipseXStar, ?_⟩
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), show ‖xt - ellipseFlatPos‖ ^ 2 =
        (xt.ofLp 0 - Real.sqrt 2) ^ 2 by
      rw [norm_sub_sq_eq_coords, h1, ellipseFlatPos_ofLp_one, ellipseFlatPos_ofLp_zero]; ring,
      Real.sqrt_sq (sub_pos.mpr h0_lo).le]
    linarith
  · intro i hg
    have hsq : 2 < xt.ofLp 0 ^ 2 := by
      have hp := pow_lt_pow_left₀ h0_lo (Real.sqrt_nonneg 2) (by norm_num : (2 : ℕ) ≠ 0)
      rwa [Real.sq_sqrt (by norm_num)] at hp
    have hq_gt : 2 < ellipseQ xt := by rw [ellipseQ_apply, h1]; nlinarith
    have hc0 : (gradient (ellipseSampleLoss i) xt).ofLp 0 = 0 := by rw [hg]; rfl
    have hxt0_pos : 0 < xt.ofLp 0 := lt_trans (Real.sqrt_pos.mpr (by norm_num)) h0_lo
    fin_cases i
    · change (gradient (ellipseSampleLoss 0) xt).ofLp 0 = 0 at hc0
      rw [gradient_ellipseSampleLoss] at hc0
      change 2 * (ellipseQ xt - 2) * xt.ofLp 0 = 0 at hc0; nlinarith
    · change (gradient (ellipseSampleLoss 1) xt).ofLp 0 = 0 at hc0
      rw [gradient_ellipseSampleLoss] at hc0
      change 8 * (ellipseQ xt - 2) * xt.ofLp 0 = 0 at hc0; nlinarith

/-- Joint non-vacuity witness demonstrating that all structures and hypotheses of Theorem 1 and
Theorem 2 (`LocalMinimaNeighborhood`, `SmoothnessBounds`, `EmpiricalRiskLoss` with `n = 2`,
`SampleSmoothnessBounds`, flat and sharp local minima, and Remark 2 nonvanishing sample gradients
along `samIterate`) hold simultaneously on a concrete `d = 2, n = 2` compact elliptic valley. -/
theorem ellipticValley_joint_witness :
    ∃ (sb : SmoothnessBounds ellipseLoss ellipsePhi ellipseXStar (1 / 4)),
      LocalMinimaNeighborhood ellipseLoss ellipsePhi ellipseXStar (1 / 4) 5 ∧
      EmpiricalRiskLoss 2 ellipsePred ellipseLabel ellipseScalarLoss ellipseSampleLoss ellipseLoss
        ellipseXStar ∧
      Nonempty (SampleSmoothnessBounds 2 ellipsePred ellipseLabel ellipseScalarLoss
        ellipseSampleLoss sb) ∧
      IsFlatLocalMin ellipseLoss ellipsePhi ellipseXStar ellipseFlatPos ∧
      (ellipseSharp ∈ ellipseXStar ∧
        ¬ IsFlatLocalMin ellipseLoss ellipsePhi ellipseXStar ellipseSharp) ∧
      ∃ x0 ∈ Metric.thickening (1 / 4) ellipseXStar,
        ∀ (T : ℕ) (samples : Fin T → Fin 2 × ℝ) (t : ℕ) (ht : t ≤ T),
          let xt := samIterate ellipseLoss ellipseSampleLoss (1 / 40) (1 / sb.beta) 1 1 x0 samples
            t ht
          xt ∈ Metric.thickening (1 / 4) ellipseXStar ∧
            ∀ i : Fin 2, gradient (ellipseSampleLoss i) xt ≠ 0 := by
  refine ⟨smoothnessBounds_ellipse, localMinimaNeighborhood_ellipse, empiricalRiskLoss_ellipse,
    ⟨sampleSmoothnessBounds_ellipse⟩, isFlatLocalMin_ellipseFlatPos,
    ⟨ellipseSharp_mem_ellipseXStar, not_isFlatLocalMin_ellipseSharp⟩, !₂[Real.sqrt 2 + 1 / 8, 0],
    ?_, ?_⟩
  · rw [Metric.mem_thickening_iff]
    refine ⟨ellipseFlatPos, ellipseFlatPos_mem_ellipseXStar, ?_⟩
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), show
        ‖(!₂[Real.sqrt 2 + 1 / 8, 0] : E2) - ellipseFlatPos‖ ^ 2 = (1 / 8) ^ 2 by
      rw [norm_sub_sq_eq_coords]; simp [ellipseFlatPos], Real.sqrt_sq (by norm_num)]
    norm_num
  · intro T samples t ht
    have hβ := sixtyFour_le_smoothnessBounds_ellipse_beta
    exact samIterate_sampleGrad_ne_zero_ellipse (by norm_num) le_rfl
      (div_pos (by norm_num) smoothnessBounds_ellipse.beta_pos)
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
      (by linarith) le_rfl samples t ht

end Remark2AndJointWitness

end Papers.arxiv_2305_15659
