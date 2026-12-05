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
public import Papers.arxiv_2304_11647.SmoothBumpPenalty

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Smooth Bump Non-Existence Applications in Orlicz and `ℓ_p` Sequence Spaces

This module formalizes Proposition 5.3 (twice Gâteaux differentiable bump non-existence on Orlicz
and `ℓ_p` (`p ∈ (1, 2)`) sequence spaces), the `C²` specialization, and the intended-domain
sharpness witnesses from Section 5 (and Section 1) of H. Topalova and N. Zlateva,
*Perturbation Method in Orlicz Sequence Spaces* (`arXiv:2304.11647v1`), under standard Lean
axioms, building on `Papers.arxiv_2304_11647.SmoothBumpPenalty`.

## Main declarations

* `Papers.arxiv_2304_11647.IsGateauxDifferentiableAt`,
  `Papers.arxiv_2304_11647.IsGateauxDifferentiable`,
  `Papers.arxiv_2304_11647.IsTwiceGateauxDifferentiable`,
  `Papers.arxiv_2304_11647.IsGateauxDifferentiableAt.comp_linearIsometryEquiv`,
  `Papers.arxiv_2304_11647.IsGateauxDifferentiable.comp_linearIsometryEquiv`,
  `Papers.arxiv_2304_11647.IsTwiceGateauxDifferentiable.comp_linearIsometryEquiv`,
  `Papers.arxiv_2304_11647.isTwiceGateauxDifferentiable_comp_linearIsometryEquiv_iff`,
  `Papers.arxiv_2304_11647.ContDiff.isTwiceGateauxDifferentiable`,
  `Papers.arxiv_2304_11647.tendsto_symmSecondDiff_of_hasDerivAt_second`: first and second Gâteaux
  differentiability, isometric invariance, `C²` bridge, and Peano symmetric second-difference
  limit theorem.
* `Papers.arxiv_2304_11647.not_exists_twiceGateauxDifferentiable_nontrivialBump`,
  `Papers.arxiv_2304_11647.not_exists_twiceGateauxDifferentiable_nontrivialBump_lp`,
  `Papers.arxiv_2304_11647.not_exists_contDiff_two_nontrivialBump_lp`: non-existence of nontrivial
  twice Gâteaux differentiable and `C²` bumps on `ℓ_M` (with `M''(t) → +∞`) and `ℓ_p`
  (`p ∈ (1, 2)`).
* `Papers.arxiv_2304_11647.exists_contDiff_top_nontrivialBump_l2`,
  `Papers.arxiv_2304_11647.power_satisfies_smoothBump_obstruction_hypotheses`,
  `Papers.arxiv_2304_11647.power_three_halves_satisfies_smoothBump_obstruction_hypotheses`:
  `ℓ_2` `C^∞` bump sharpness benchmark and joint hypothesis inhabitation for `p ∈ (1, 2)`.

## Source correspondence

Corresponds to Section 5 (`\label{sec:appl}`, Proposition 5.3 `\label{prop:M''}`, lines 647–668)
and the smoothness remarks in Section 1 (lines 95–99) of `main.tex` (`arXiv:2304.11647v1`),
together with the re-exported foundational Section 5 results from `SmoothBumpPenalty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_11647

open Filter Set Topology Asymptotics PaperLib
open scoped ENNReal NNReal ContDiff

/-! ### Twice Gâteaux Differentiable Bumps and Second-Derivative Obstruction -/

section GateauxBumpsAndSecondDeriv

/-- A real-valued function `b : X → ℝ` on a real normed space is *Gâteaux differentiable at `x`*
if there exists a continuous linear functional `L : StrongDual ℝ X` such that `b` has directional
derivative `L v` at `x` along every direction `v : X`. -/
def IsGateauxDifferentiableAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : X → ℝ) (x : X) : Prop :=
  ∃ L : StrongDual ℝ X, ∀ v : X, HasLineDerivAt ℝ b (L v) x v

/-- Definitional unfolding of `IsGateauxDifferentiableAt`. -/
theorem isGateauxDifferentiableAt_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : X → ℝ) (x : X) :
    IsGateauxDifferentiableAt b x =
      ∃ L : StrongDual ℝ X, ∀ v : X, HasLineDerivAt ℝ b (L v) x v :=
  rfl

@[simp, grind =]
theorem isGateauxDifferentiableAt_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : X → ℝ} {x : X} :
    IsGateauxDifferentiableAt b x ↔
      ∃ L : StrongDual ℝ X, ∀ v : X, HasLineDerivAt ℝ b (L v) x v :=
  Iff.rfl

/-- A real-valued function `b : X → ℝ` is *Gâteaux differentiable* if it is Gâteaux differentiable
at every point of `X`. -/
def IsGateauxDifferentiable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : X → ℝ) : Prop :=
  ∀ x : X, IsGateauxDifferentiableAt b x

/-- Definitional unfolding of `IsGateauxDifferentiable`. -/
theorem isGateauxDifferentiable_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : X → ℝ) :
    IsGateauxDifferentiable b = ∀ x : X, IsGateauxDifferentiableAt b x :=
  rfl

@[simp, grind =]
theorem isGateauxDifferentiable_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : X → ℝ} :
    IsGateauxDifferentiable b ↔ ∀ x : X, IsGateauxDifferentiableAt b x :=
  Iff.rfl

/-- A real-valued function `b : X → ℝ` on a real normed space is *twice Gâteaux differentiable* if
it is Gâteaux differentiable everywhere and, at every `x : X`, there exists a continuous bilinear
map `B : X →L[ℝ] X →L[ℝ] ℝ` such that `y ↦ lineDeriv ℝ b y v` has directional derivative `B u v` at
`x` along `u` for all `u, v : X`. -/
def IsTwiceGateauxDifferentiable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : X → ℝ) : Prop :=
  IsGateauxDifferentiable b ∧
    ∀ x : X, ∃ B : X →L[ℝ] X →L[ℝ] ℝ, ∀ u v : X,
      HasLineDerivAt ℝ (fun y ↦ lineDeriv ℝ b y v) (B u v) x u

/-- Definitional unfolding of `IsTwiceGateauxDifferentiable`. -/
theorem isTwiceGateauxDifferentiable_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : X → ℝ) :
    IsTwiceGateauxDifferentiable b =
      (IsGateauxDifferentiable b ∧
        ∀ x : X, ∃ B : X →L[ℝ] X →L[ℝ] ℝ, ∀ u v : X,
          HasLineDerivAt ℝ (fun y ↦ lineDeriv ℝ b y v) (B u v) x u) :=
  rfl

@[simp, grind =]
theorem isTwiceGateauxDifferentiable_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : X → ℝ} :
    IsTwiceGateauxDifferentiable b ↔
      IsGateauxDifferentiable b ∧
        ∀ x : X, ∃ B : X →L[ℝ] X →L[ℝ] ℝ, ∀ u v : X,
          HasLineDerivAt ℝ (fun y ↦ lineDeriv ℝ b y v) (B u v) x u :=
  Iff.rfl

/-- Precomposition with a linear isometric equivalence preserves `IsGateauxDifferentiableAt`. -/
theorem IsGateauxDifferentiableAt.comp_linearIsometryEquiv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : Y → ℝ} {x : X} (e : X ≃ₗᵢ[ℝ] Y) (hb : IsGateauxDifferentiableAt b (e x)) :
    IsGateauxDifferentiableAt (b ∘ e) x := by
  obtain ⟨L, hL⟩ := hb
  refine ⟨L.comp (e : X ≃ₗᵢ[ℝ] Y).toContinuousLinearEquiv.toContinuousLinearMap, fun v ↦ ?_⟩
  have hv : HasDerivAt (fun t : ℝ ↦ b (e x + t • e v)) (L (e v)) 0 := hL (e v)
  change HasDerivAt (fun t : ℝ ↦ b (e (x + t • v))) (L (e v)) 0
  exact hv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [map_add, map_smul])

/-- Precomposition with a linear isometric equivalence preserves `IsGateauxDifferentiable`. -/
theorem IsGateauxDifferentiable.comp_linearIsometryEquiv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : Y → ℝ} (e : X ≃ₗᵢ[ℝ] Y) (hb : IsGateauxDifferentiable b) :
    IsGateauxDifferentiable (b ∘ e) :=
  fun x ↦ (hb (e x)).comp_linearIsometryEquiv e

/-- Precomposition with a linear isometric equivalence preserves `IsTwiceGateauxDifferentiable`. -/
theorem IsTwiceGateauxDifferentiable.comp_linearIsometryEquiv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : Y → ℝ} (e : X ≃ₗᵢ[ℝ] Y) (hb : IsTwiceGateauxDifferentiable b) :
    IsTwiceGateauxDifferentiable (b ∘ e) := by
  obtain ⟨hb₁, hb₂⟩ := hb
  refine ⟨hb₁.comp_linearIsometryEquiv e, fun x ↦ ?_⟩
  obtain ⟨B, hB⟩ := hb₂ (e x)
  let E : X →L[ℝ] Y := e.toContinuousLinearEquiv.toContinuousLinearMap
  let B' : X →L[ℝ] X →L[ℝ] ℝ := (B.comp E).flip.comp E |>.flip
  refine ⟨B', fun u v ↦ ?_⟩
  have hline_eq : ∀ y : X, lineDeriv ℝ (b ∘ e) y v = lineDeriv ℝ b (e y) (e v) := fun y ↦ by
    obtain ⟨L, hL⟩ := hb₁ (e y)
    have h1 : HasLineDerivAt ℝ (b ∘ e) (L (e v)) y v := by
      simpa only [HasLineDerivAt, Function.comp_apply, map_add, map_smul] using hL (e v)
    rw [h1.lineDeriv, (hL (e v)).lineDeriv]
  have hBu := hB (e u) (e v)
  have hB'_app : B' u v = B (e u) (e v) := rfl
  rw [hB'_app]
  simpa only [HasLineDerivAt, hline_eq, map_add, map_smul] using hBu

/-- Equivalence of `IsTwiceGateauxDifferentiable (b ∘ e)` and `IsTwiceGateauxDifferentiable b`
along a linear isometric equivalence `e`. -/
theorem isTwiceGateauxDifferentiable_comp_linearIsometryEquiv_iff
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : Y → ℝ} (e : X ≃ₗᵢ[ℝ] Y) :
    IsTwiceGateauxDifferentiable (b ∘ e) ↔ IsTwiceGateauxDifferentiable b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_linearIsometryEquiv e⟩
  have hcomp : b = (b ∘ e) ∘ e.symm := funext fun y ↦ by simp
  rw [hcomp]
  exact h.comp_linearIsometryEquiv e.symm

/-- Every `C²` real-valued function on a real normed space is twice Gâteaux differentiable. -/
theorem ContDiff.isTwiceGateauxDifferentiable
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : X → ℝ} (hb : ContDiff ℝ 2 b) :
    IsTwiceGateauxDifferentiable b := by
  have hb1 : ContDiff ℝ 1 b := hb.of_le one_le_two
  have hdiff1 : Differentiable ℝ b := hb1.differentiable one_ne_zero
  have hfderiv_cd : ContDiff ℝ 1 (fderiv ℝ b) :=
    hb.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hdiff2 : Differentiable ℝ (fderiv ℝ b) := hfderiv_cd.differentiable one_ne_zero
  have hgateaux1 : IsGateauxDifferentiable b :=
    fun x ↦ ⟨fderiv ℝ b x, fun v ↦ (hdiff1 x).hasFDerivAt.hasLineDerivAt v⟩
  have hline_eq : ∀ y v : X, lineDeriv ℝ b y v = fderiv ℝ b y v :=
    fun y v ↦ ((hdiff1 y).hasFDerivAt.hasLineDerivAt v).lineDeriv
  refine ⟨hgateaux1, fun x ↦ ⟨fderiv ℝ (fderiv ℝ b) x, fun u v ↦ ?_⟩⟩
  have heval : HasFDerivAt (fun y : X ↦ fderiv ℝ b y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ b) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x (hdiff2 x).hasFDerivAt
  have hlu := heval.hasLineDerivAt u
  simpa only [hline_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using hlu

/-- **One-dimensional Peano symmetric second-difference theorem**: if `φ : ℝ → ℝ` has derivative
`φ' s` for `s` in a neighborhood of `0` and `φ'` has derivative `A` at `0`, then
`(φ t + φ (-t) - 2 * φ 0) / t ^ 2 → A` as `t → 0` (`t ≠ 0`). -/
theorem tendsto_symmSecondDiff_of_hasDerivAt_second {φ φ' : ℝ → ℝ} {A : ℝ}
    (hφ : ∀ᶠ s in 𝓝 0, HasDerivAt φ (φ' s) s) (hφ' : HasDerivAt φ' A 0) :
    Tendsto (fun t : ℝ ↦ (φ t + φ (-t) - 2 * φ 0) / t ^ 2) (𝓝[≠] 0) (𝓝 A) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hball_φ⟩ := Metric.eventually_nhds_iff.mp hφ
  have ho := hφ'.isLittleO
  have hbound_φ' : ∀ᶠ s : ℝ in 𝓝 0, |φ' s - φ' 0 - A * s| ≤ (ε / 4) * |s| := by
    filter_upwards [ho.bound (by positivity : 0 < ε / 4)] with s hs
    simpa only [Real.norm_eq_abs, sub_zero, smul_eq_mul, mul_comm s A] using hs
  obtain ⟨δ₂, hδ₂_pos, hball_φ'⟩ := Metric.eventually_nhds_iff.mp hbound_φ'
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht_ne ht_dist ↦ ?_⟩
  have ht_abs_pos : 0 < |t| := abs_pos.mpr (mem_compl_singleton_iff.mp ht_ne)
  have ht_lt_δ₁ : |t| < δ₁ := by
    rw [Real.dist_eq, sub_zero] at ht_dist; exact ht_dist.trans_le (min_le_left δ₁ δ₂)
  have ht_lt_δ₂ : |t| < δ₂ := by
    rw [Real.dist_eq, sub_zero] at ht_dist; exact ht_dist.trans_le (min_le_right δ₁ δ₂)
  -- Apply the mean-value inequality on `[-|t|, |t|]` to
  -- `ψ s = φ s - φ 0 - φ' 0 * s - (A / 2) * s ^ 2`.
  let ψ : ℝ → ℝ := fun s ↦ φ s - φ 0 - φ' 0 * s - (A / 2) * s ^ 2
  let ψ' : ℝ → ℝ := fun s ↦ φ' s - φ' 0 - A * s
  have hψ_deriv : ∀ s ∈ Set.Icc (-|t|) |t|, HasDerivWithinAt ψ (ψ' s) (Set.Icc (-|t|) |t|) s := by
    intro s hs
    have hs_abs : dist s 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.mpr hs).trans_lt ht_lt_δ₁
    have hd1 : HasDerivAt (fun u : ℝ ↦ φ u - φ 0) (φ' s) s := (hball_φ hs_abs).sub_const (φ 0)
    have hd2 : HasDerivAt (fun u : ℝ ↦ φ' 0 * u) (φ' 0) s := by
      simpa using (hasDerivAt_id s).const_mul (φ' 0)
    have hd3 : HasDerivAt (fun u : ℝ ↦ (A / 2) * u ^ 2) (A * s) s := by
      refine (((hasDerivAt_id s).pow 2).const_mul (A / 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      simp; ring
    exact ((hd1.sub hd2).sub hd3).hasDerivWithinAt
  have hψ'_bound : ∀ s ∈ Set.Icc (-|t|) |t|, ‖ψ' s‖ ≤ (ε / 4) * |t| := by
    intro s hs
    have hs_abs_le : |s| ≤ |t| := abs_le.mpr hs
    have hs_dist : dist s 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero]; exact hs_abs_le.trans_lt ht_lt_δ₂
    rw [Real.norm_eq_abs]
    exact (hball_φ' hs_dist).trans (mul_le_mul_of_nonneg_left hs_abs_le (by positivity))
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-|t|) |t| := ⟨by linarith, ht_abs_pos.le⟩
  have ht_mem : t ∈ Set.Icc (-|t|) |t| := abs_le.mp le_rfl
  have hnt_mem : -t ∈ Set.Icc (-|t|) |t| := abs_le.mp (abs_neg t).le
  have hmvt_pos := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    hψ_deriv hψ'_bound h0_mem ht_mem
  have hmvt_neg := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    hψ_deriv hψ'_bound h0_mem hnt_mem
  rw [hψ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt_pos hmvt_neg
  rw [abs_neg] at hmvt_neg
  have hsum_ψ : ψ t + ψ (-t) = (φ t + φ (-t) - 2 * φ 0) - A * t ^ 2 := by
    dsimp [ψ]; ring
  have habs_sum : |(φ t + φ (-t) - 2 * φ 0) - A * t ^ 2| ≤ (ε / 2) * t ^ 2 := by
    have htri := abs_add_le (ψ t) (ψ (-t))
    rw [hsum_ψ] at htri
    have hsq : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
    linarith [mul_le_mul_of_nonneg_left hsq.le (by positivity : 0 ≤ ε / 4)]
  have ht2_pos : 0 < t ^ 2 := by rw [← sq_abs]; positivity
  rw [Real.dist_eq]
  have hquot : (φ t + φ (-t) - 2 * φ 0) / t ^ 2 - A =
      ((φ t + φ (-t) - 2 * φ 0) - A * t ^ 2) / t ^ 2 := by
    rw [sub_div (φ t + φ (-t) - 2 * φ 0) (A * t ^ 2) (t ^ 2),
      mul_div_cancel_right₀ A ht2_pos.ne']
  rw [hquot, abs_div, abs_of_pos ht2_pos]
  calc |(φ t + φ (-t) - 2 * φ 0) - A * t ^ 2| / t ^ 2
      ≤ ((ε / 2) * t ^ 2) / t ^ 2 := div_le_div_of_nonneg_right habs_sum ht2_pos.le
    _ = ε / 2 := mul_div_cancel_right₀ (ε / 2) ht2_pos.ne'
    _ < ε := half_lt_self hε

/-- Directional second-difference formula for `r y = ((b y) ^ 2)⁻¹`: if `b` is continuous and twice
Gâteaux differentiable (with second Gâteaux derivative `B` at `x_bar`) and `b x_bar ≠ 0`, then
along any direction `v : X`, `(r (x_bar + t • v) + r (x_bar - t • v) - 2 * r x_bar) / t ^ 2`
converges as `t → 0` (`t ≠ 0`) to
`6 * (b x_bar)⁻¹ ^ 4 * (lineDeriv ℝ b x_bar v) ^ 2 - 2 * (b x_bar)⁻¹ ^ 3 * B v v`. -/
private lemma tendsto_symmSecondDiff_inv_sq_of_twiceGateaux
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : X → ℝ} (hb_cont : Continuous b) {x_bar : X} (hbx : b x_bar ≠ 0)
    (hb₁ : IsGateauxDifferentiable b)
    {B : X →L[ℝ] X →L[ℝ] ℝ}
    (hB : ∀ u w : X, HasLineDerivAt ℝ (fun y ↦ lineDeriv ℝ b y w) (B u w) x_bar u)
    (v : X) :
    Tendsto (fun t : ℝ ↦
        ((((b (x_bar + t • v)) ^ 2)⁻¹ + ((b (x_bar - t • v)) ^ 2)⁻¹ -
          2 * ((b x_bar) ^ 2)⁻¹) / t ^ 2))
      (𝓝[≠] 0)
      (𝓝 (6 * (b x_bar)⁻¹ ^ 4 * (lineDeriv ℝ b x_bar v) ^ 2 -
        2 * (b x_bar)⁻¹ ^ 3 * B v v)) := by
  let g : ℝ → ℝ := fun s ↦ b (x_bar + s • v)
  let g' : ℝ → ℝ := fun s ↦ lineDeriv ℝ b (x_bar + s • v) v
  have hg_cont : Continuous g :=
    hb_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    obtain ⟨L, hL⟩ := hb₁ (x_bar + s • v)
    have hl : HasDerivAt (fun τ : ℝ ↦ b (x_bar + s • v + τ • v)) (g' s) 0 := by
      dsimp [g']; rw [(hL v).lineDeriv]; exact hL v
    have hshift : HasDerivAt (fun u : ℝ ↦ u - s) (1 : ℝ) s := by
      simpa using (hasDerivAt_id s).sub_const s
    have hcomp := HasDerivAt.comp (h₂ := fun τ : ℝ ↦ b (x_bar + s • v + τ • v))
      (h := fun u : ℝ ↦ u - s) s (by simpa [sub_self] using hl) hshift
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv
      (mul_one _)
    dsimp [g, Function.comp_def]; congr 1; rw [sub_smul]; abel
  have hg'_deriv0 : HasDerivAt g' (B v v) 0 := hB v v
  have hg'_cont0 : ContinuousAt g' 0 := hg'_deriv0.continuousAt
  have hg0_ne : g 0 ≠ 0 := by simpa [g] using hbx
  have hev_gne : ∀ᶠ s : ℝ in 𝓝 0, g s ≠ 0 :=
    hg_cont.continuousAt.eventually_ne hg0_ne
  let φ : ℝ → ℝ := fun s ↦ ((g s) ^ 2)⁻¹
  let φ' : ℝ → ℝ := fun s ↦ -2 * (g s)⁻¹ ^ 3 * g' s
  have hφ_deriv : ∀ᶠ s : ℝ in 𝓝 0, HasDerivAt φ (φ' s) s := by
    filter_upwards [hev_gne] with s hgs
    have hd_sq : HasDerivAt (fun u : ℝ ↦ (g u) ^ 2) (2 * g s ^ 1 * g' s) s :=
      (hg_deriv s).pow 2
    have hd_inv : HasDerivAt φ (-(2 * g s ^ 1 * g' s) / ((g s) ^ 2) ^ 2) s :=
      hd_sq.inv (pow_ne_zero 2 hgs)
    refine hd_inv.congr_deriv ?_
    dsimp [φ']
    field_simp [hgs]
  have hφ'_deriv0 : HasDerivAt φ'
      (6 * (g 0)⁻¹ ^ 4 * (g' 0) ^ 2 - 2 * (g 0)⁻¹ ^ 3 * B v v) 0 := by
    have hd_ginv : HasDerivAt (fun s : ℝ ↦ (g s)⁻¹) (-(g' 0) / (g 0) ^ 2) 0 :=
      (hg_deriv 0).inv hg0_ne
    have hd_cube : HasDerivAt (fun s : ℝ ↦ -2 * (g s)⁻¹ ^ 3)
        (-2 * (3 * (g 0)⁻¹ ^ 2 * (-(g' 0) / (g 0) ^ 2))) 0 :=
      (hd_ginv.pow 3).const_mul (-2)
    have hd_prod := hd_cube.mul hg'_deriv0
    refine hd_prod.congr_deriv ?_
    field_simp [hg0_ne]
    ring
  have hpeano := tendsto_symmSecondDiff_of_hasDerivAt_second hφ_deriv hφ'_deriv0
  have hg0_eq : g 0 = b x_bar := by simp [g]
  have hg'0_eq : g' 0 = lineDeriv ℝ b x_bar v := by simp [g']
  rw [hg0_eq, hg'0_eq] at hpeano
  refine hpeano.congr fun t ↦ ?_
  dsimp [φ, g]
  rw [neg_smul, ← sub_eq_add_neg x_bar (t • v), zero_smul, add_zero]

/-- Auxiliary calculus lemma: if an Orlicz function `M` is twice differentiable on `(0, ∞)` and
`deriv (deriv M) t → +∞` as `t → 0⁺`, then `M t / t ^ 2 → +∞` as `t → 0⁺`. -/
private lemma tendsto_div_sq_atTop_of_tendsto_deriv_deriv_atTop
    {M : MusielakOrliczSeq.OrliczFun}
    (hdiff : ∀ t > 0, DifferentiableAt ℝ M t ∧ DifferentiableAt ℝ (deriv M) t)
    (hlim : Filter.Tendsto (deriv (deriv M)) (𝓝[>] 0) Filter.atTop) :
    Filter.Tendsto (fun t : ℝ ↦ M t / t ^ 2) (𝓝[>] 0) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro K
  set L : ℝ := max K 1
  have hL_pos : 0 < L := zero_lt_one.trans_le (le_max_right K 1)
  have hev_M'' : ∀ᶠ s : ℝ in 𝓝[>] 0, 2 * L ≤ deriv (deriv M) s :=
    hlim.eventually (Filter.eventually_ge_atTop (2 * L))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev_M''
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ⟨ht_pos, ht_lt_δ⟩
  -- Step 1: For every `s ∈ (0, t)`, `2 * L * s ≤ deriv M s`.
  have hderiv_lb : ∀ s ∈ Set.Ioo 0 t, 2 * L * s ≤ deriv M s := by
    rintro s ⟨hs_pos, hst⟩
    by_contra hlt
    push Not at hlt
    set r : ℝ := min (s / 2) ((2 * L * s - deriv M s) / (4 * L))
    have hr_pos : 0 < r := lt_min (half_pos hs_pos) (div_pos (sub_pos.mpr hlt) (by positivity))
    -- Pick `ξ ∈ (r / 2, r)` with `0 ≤ deriv M ξ` by MVT on `[r / 2, r]`.
    obtain ⟨ξ, ⟨hξ_gt, hξ_lt⟩, hξ_eq⟩ :=
      exists_hasDerivAt_eq_slope M (deriv M) (half_lt_self hr_pos)
        (M.continuousOn.mono fun u hu ↦ mem_Ici.mpr ((half_pos hr_pos).le.trans hu.1))
        (fun u hu ↦ (hdiff u ((half_pos hr_pos).trans hu.1)).1.hasDerivAt)
    have hξ_pos : 0 < ξ := (half_pos hr_pos).trans hξ_gt
    have hξ_lt_s : ξ < s := hξ_lt.trans ((min_le_left _ _).trans_lt (half_lt_self hs_pos))
    have hξ_nn : 0 ≤ deriv M ξ := by
      rw [hξ_eq]
      exact div_nonneg (sub_nonneg.mpr (M.monotoneOn (half_pos hr_pos).le hr_pos.le
        (half_lt_self hr_pos).le)) (by linarith)
    -- Apply MVT to `deriv M` on `[ξ, s]`: `deriv M s - deriv M ξ ≥ 2 * L * (s - ξ)`.
    have hcont_M' : ContinuousOn (deriv M) (Set.Icc ξ s) := fun u hu ↦
      ((hdiff u (hξ_pos.trans_le hu.1)).2).continuousAt.continuousWithinAt
    obtain ⟨η, ⟨hη_gt, hη_lt⟩, hη_eq⟩ := exists_hasDerivAt_eq_slope (deriv M)
      (deriv (deriv M)) hξ_lt_s hcont_M'
      (fun u hu ↦ (hdiff u (hξ_pos.trans hu.1)).2.hasDerivAt)
    have hη_mem : η ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 := by
      refine ⟨?_, hξ_pos.trans hη_gt⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hξ_pos.trans hη_gt)]
      exact (hη_lt.trans hst).trans ht_lt_δ
    have hM''_η : 2 * L ≤ deriv (deriv M) η := hball hη_mem
    have hdiff_M' : 2 * L * (s - ξ) ≤ deriv M s - deriv M ξ := by
      rw [hη_eq, le_div_iff₀ (sub_pos.mpr hξ_lt_s)] at hM''_η
      exact hM''_η
    have hξ_le_gap : 2 * L * ξ < (2 * L * s - deriv M s) / 2 := by
      have hξ_lt_div : ξ < (2 * L * s - deriv M s) / (4 * L) :=
        hξ_lt.trans_le (min_le_right _ _)
      have hmul := mul_lt_mul_of_pos_left hξ_lt_div (by positivity : 0 < 2 * L)
      have heq : 2 * L * ((2 * L * s - deriv M s) / (4 * L)) = (2 * L * s - deriv M s) / 2 := by
        field_simp [hL_pos.ne']; ring
      rwa [heq] at hmul
    linarith
  -- Step 2: Apply MVT to `g u = M u - L * u ^ 2` on `[0, t]`.
  let g : ℝ → ℝ := fun u ↦ M u - L * u ^ 2
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    (M.continuousOn.mono Icc_subset_Ici_self).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))
  have hg_deriv : ∀ u ∈ Set.Ioo 0 t, HasDerivAt g (deriv M u - 2 * L * u) u := fun u hu ↦ by
    have hd2 : HasDerivAt (fun v : ℝ ↦ L * v ^ 2) (2 * L * u) u := by
      refine (((hasDerivAt_id u).pow 2).const_mul L).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      simp; ring
    exact (hdiff u hu.1).1.hasDerivAt.sub hd2
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
    (fun u ↦ deriv M u - 2 * L * u) ht_pos hg_cont hg_deriv
  have hc_nn : 0 ≤ deriv M c - 2 * L * c := sub_nonneg.mpr (hderiv_lb c hc_mem)
  have hg_diff_nn : 0 ≤ g t - g 0 := by
    rw [hc_eq, le_div_iff₀ (sub_pos.mpr ht_pos)] at hc_nn
    linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hMt_ge : L * t ^ 2 ≤ M t := by dsimp [g] at hg_diff_nn; linarith
  exact (le_max_left K 1).trans ((le_div_iff₀ (sq_pos_of_pos ht_pos)).mpr hMt_ge)

/-- **Non-existence of twice Gâteaux differentiable bumps on Orlicz sequence spaces**: if `M`
satisfies `M.Delta2AtZero`, is twice differentiable on `(0, ∞)`, and satisfies
`deriv (deriv M) t → +∞` as `t → 0⁺`, then on `OrliczSeqSpace M` there is no nontrivial twice
Gâteaux differentiable bump function. -/
theorem not_exists_twiceGateauxDifferentiable_nontrivialBump
    {M : MusielakOrliczSeq.OrliczFun} (hM : M.Delta2AtZero)
    (hdiff : ∀ t > 0, DifferentiableAt ℝ M t ∧ DifferentiableAt ℝ (deriv M) t)
    (hlim : Filter.Tendsto (deriv (deriv M)) (𝓝[>] 0) Filter.atTop) :
    ¬ ∃ b : OrliczSeqSpace M → ℝ, IsNontrivialBump b ∧ IsTwiceGateauxDifferentiable b := by
  rintro ⟨b, hb, hb₁, hb₂⟩
  obtain ⟨a, x_bar, ha_mem, hbx_ne, -, hmin_real⟩ :=
    hb.exists_Icc_one_two_and_min_bumpPenalty hM
  obtain ⟨L_bar, hL_bar⟩ := hb₁ x_bar
  obtain ⟨B, hB⟩ := hb₂ x_bar
  set κ : ℝ := (M.inv 1)⁻¹
  -- Uniform coordinatewise upper bound `K` on the directional second derivative of
  -- `r y = ((b y) ^ 2)⁻¹` at `x_bar` along `basisVec M n`.
  set K : ℝ := 6 * |(b x_bar)⁻¹| ^ 4 * (‖L_bar‖ * κ) ^ 2 +
    2 * |(b x_bar)⁻¹| ^ 3 * (‖B‖ * κ ^ 2)
  have hK_nn : 0 ≤ K := by positivity
  let r : OrliczSeqSpace M → ℝ := fun y ↦ ((b y) ^ 2)⁻¹
  have hne_open : IsOpen {y : OrliczSeqSpace M | b y ≠ 0} :=
    isOpen_ne_fun hb.1 continuous_const
  obtain ⟨δ₁, hδ₁_pos, hball_ne⟩ := Metric.isOpen_iff.mp hne_open x_bar hbx_ne
  have hκ_pos : 0 < κ := inv_pos.mpr (M.inv_pos_of_pos zero_lt_one)
  -- For every coordinate `n`, compare the symmetric second differences of `g_a` and `r` along
  -- `t • basisVec M n`.
  have hcoord_bound : ∀ n : ℕ, x_bar n ≠ 0 ∧ deriv (deriv M) |x_bar n| ≤ K := by
    intro n
    set v : OrliczSeqSpace M := basisVec M n
    have hv_norm : ‖v‖ = κ := norm_basisVec M n
    have hr_sec := tendsto_symmSecondDiff_inv_sq_of_twiceGateaux hb.1 hbx_ne hb₁ hB v
    set A_n : ℝ := 6 * (b x_bar)⁻¹ ^ 4 * (lineDeriv ℝ b x_bar v) ^ 2 -
      2 * (b x_bar)⁻¹ ^ 3 * B v v
    have hAn_le_K : A_n ≤ K := by
      have hL_eq : lineDeriv ℝ b x_bar v = L_bar v := (hL_bar v).lineDeriv
      have hLv : |lineDeriv ℝ b x_bar v| ≤ ‖L_bar‖ * κ := by
        rw [hL_eq, ← hv_norm, ← Real.norm_eq_abs]
        exact L_bar.le_opNorm v
      have hLv_sq : (lineDeriv ℝ b x_bar v) ^ 2 ≤ (‖L_bar‖ * κ) ^ 2 := by
        have hsq := mul_self_le_mul_self (abs_nonneg _) hLv
        rwa [← sq, sq_abs, ← sq] at hsq
      have hBvv : |B v v| ≤ ‖B‖ * κ ^ 2 := by
        have h1 : |B v v| ≤ ‖B v‖ * κ := by
          simpa only [Real.norm_eq_abs, hv_norm] using (B v).le_opNorm v
        have h2 : ‖B v‖ ≤ ‖B‖ * κ := by simpa only [hv_norm] using B.le_opNorm v
        calc |B v v| ≤ ‖B v‖ * κ := h1
          _ ≤ (‖B‖ * κ) * κ := mul_le_mul_of_nonneg_right h2 hκ_pos.le
          _ = ‖B‖ * κ ^ 2 := by ring
      have ht1 : 6 * (b x_bar)⁻¹ ^ 4 * (lineDeriv ℝ b x_bar v) ^ 2 ≤
          6 * |(b x_bar)⁻¹| ^ 4 * (‖L_bar‖ * κ) ^ 2 := by
        have hp4 : (b x_bar)⁻¹ ^ 4 = |(b x_bar)⁻¹| ^ 4 := by
          have : (4 : ℕ) = 2 * 2 := rfl
          rw [this, pow_mul, pow_mul, sq_abs]
        rw [hp4]
        exact mul_le_mul_of_nonneg_left hLv_sq (by positivity)
      have ht2 : -2 * (b x_bar)⁻¹ ^ 3 * B v v ≤ 2 * |(b x_bar)⁻¹| ^ 3 * (‖B‖ * κ ^ 2) := by
        have habs_prod : |-2 * (b x_bar)⁻¹ ^ 3 * B v v| ≤
            2 * |(b x_bar)⁻¹| ^ 3 * (‖B‖ * κ ^ 2) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_pow]
          exact mul_le_mul_of_nonneg_left hBvv (by positivity)
        exact (le_abs_self _).trans habs_prod
      dsimp [A_n, K]
      linarith
    have hev_ga_le_r : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        (M |x_bar n + t| + M |x_bar n - t| - 2 * M |x_bar n|) / t ^ 2 ≤
          (r (x_bar + t • v) + r (x_bar - t • v) - 2 * r x_bar) / t ^ 2 := by
      have hev_t : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < δ₁ / κ ∧ t ≠ 0 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          (Metric.ball_mem_nhds (0 : ℝ) (div_pos hδ₁_pos hκ_pos)), self_mem_nhdsWithin]
          with t ht ht_ne
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        exact ⟨ht, ht_ne⟩
      filter_upwards [hev_t] with t ⟨ht_lt, ht_ne⟩
      have htv_lt : ‖t • v‖ < δ₁ := by
        rw [norm_smul, Real.norm_eq_abs, hv_norm]
        exact (lt_div_iff₀ hκ_pos).mp ht_lt
      have hb_plus : b (x_bar + t • v) ≠ 0 := hball_ne <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact htv_lt
      have hb_minus : b (x_bar - t • v) ≠ 0 := hball_ne <| by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact htv_lt
      have hga_le : weightedSigma M a (x_bar + t • v) + weightedSigma M a (x_bar - t • v) -
          2 * weightedSigma M a x_bar ≤
          r (x_bar + t • v) + r (x_bar - t • v) - 2 * r x_bar := by
        dsimp [r]; linarith [hmin_real (x_bar + t • v) hb_plus, hmin_real (x_bar - t • v) hb_minus]
      rw [weightedSigma_symmSecondDiff_basisVec hM a x_bar t n] at hga_le
      have h1 : M |x_bar n + t| + M |x_bar n - t| - 2 * M |x_bar n| ≤
          r (x_bar + t • v) + r (x_bar - t • v) - 2 * r x_bar :=
        (le_mul_of_one_le_left (symmSecondDiff_nonneg M (x_bar n) t) (ha_mem n).1).trans hga_le
      exact div_le_div_of_nonneg_right h1 (sq_nonneg t)
    -- Step A: Show `x_bar n ≠ 0` using `M t / t ^ 2 → +∞` as `t → 0⁺`.
    have hsub_ne : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) :=
      fun u (hu : 0 < u) ↦ mem_compl_singleton_iff.mpr hu.ne'
    have hxn_ne : x_bar n ≠ 0 := by
      intro hxn0
      have hdiv_top := tendsto_div_sq_atTop_of_tendsto_deriv_deriv_atTop hdiff hlim
      have hev_gt : ∀ᶠ t : ℝ in 𝓝[>] 0, K + 1 < 2 * M t / t ^ 2 := by
        filter_upwards [hdiv_top.eventually (Filter.eventually_gt_atTop (K + 1)),
          self_mem_nhdsWithin] with t ht (ht_pos : 0 < t)
        have hMt_pos : 0 < M t := M.pos_of_pos ht_pos
        have hle : M t / t ^ 2 ≤ 2 * M t / t ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
        exact ht.trans_le hle
      have hev_r_lt : ∀ᶠ t : ℝ in 𝓝[>] 0,
          (r (x_bar + t • v) + r (x_bar - t • v) - 2 * r x_bar) / t ^ 2 < K + 1 :=
        (hr_sec.mono_left (nhdsWithin_mono 0 hsub_ne)).eventually
          (Iio_mem_nhds (by linarith : A_n < K + 1))
      have hev_le_gt : ∀ᶠ t : ℝ in 𝓝[>] 0,
          (M |x_bar n + t| + M |x_bar n - t| - 2 * M |x_bar n|) / t ^ 2 ≤
            (r (x_bar + t • v) + r (x_bar - t • v) - 2 * r x_bar) / t ^ 2 :=
        hev_ga_le_r.filter_mono (nhdsWithin_mono 0 hsub_ne)
      have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
      obtain ⟨t, ⟨⟨ht_big, ht_small⟩, ht_le⟩, ht_pos⟩ :=
        (((hev_gt.and hev_r_lt).and hev_le_gt).and self_mem_nhdsWithin).exists
      have hsec0 : (M |x_bar n + t| + M |x_bar n - t| - 2 * M |x_bar n|) / t ^ 2 =
          2 * M t / t ^ 2 := by
        rw [hxn0, zero_add, zero_sub, abs_neg, abs_of_pos ht_pos, abs_zero, M.map_zero]
        ring
      rw [hsec0] at ht_le
      linarith
    -- Step B: Since `|x_bar n| > 0`, `(M |x_bar n + t| + M |x_bar n - t| - 2 * M |x_bar n|) / t^2`
    -- converges to `deriv (deriv M) |x_bar n|` as `t → 0` (`t ≠ 0`)!
    refine ⟨hxn_ne, ?_⟩
    set u₀ : ℝ := |x_bar n|
    have hu₀_pos : 0 < u₀ := abs_pos.mpr hxn_ne
    have hM_peano : Tendsto (fun t : ℝ ↦ (M (u₀ + t) + M (u₀ - t) - 2 * M u₀) / t ^ 2)
        (𝓝[≠] 0) (𝓝 (deriv (deriv M) u₀)) := by
      have hφ : ∀ᶠ s : ℝ in 𝓝 0, HasDerivAt (fun w : ℝ ↦ M (u₀ + w)) (deriv M (u₀ + s)) s := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hu₀_pos] with s hs
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
        have hpos : 0 < u₀ + s := by linarith [(abs_lt.mp hs).1]
        have hshift : HasDerivAt (fun w : ℝ ↦ u₀ + w) 1 s := by
          simpa using (hasDerivAt_id s).const_add u₀
        exact ((hdiff (u₀ + s) hpos).1.hasDerivAt.comp s hshift).congr_deriv (mul_one _)
      have hφ' : HasDerivAt (fun s : ℝ ↦ deriv M (u₀ + s)) (deriv (deriv M) u₀) 0 := by
        have hshift : HasDerivAt (fun w : ℝ ↦ u₀ + w) 1 (0 : ℝ) := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add u₀
        have hd0 : HasDerivAt (deriv M) (deriv (deriv M) (u₀ + 0)) (u₀ + 0) := by
          rw [add_zero]; exact (hdiff u₀ hu₀_pos).2.hasDerivAt
        exact (hd0.comp (0 : ℝ) hshift).congr_deriv (by rw [add_zero, mul_one])
      have hp := tendsto_symmSecondDiff_of_hasDerivAt_second hφ hφ'
      exact hp.congr fun t ↦ by simp [sub_eq_add_neg]
    have heq_abs :
        (fun t : ℝ ↦ (M |x_bar n + t| + M |x_bar n - t| - 2 * M |x_bar n|) / t ^ 2) =ᶠ[𝓝[≠] 0]
        (fun t : ℝ ↦ (M (u₀ + t) + M (u₀ - t) - 2 * M u₀) / t ^ 2) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hu₀_pos)] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      obtain ⟨ht_neg, ht_pos⟩ := abs_lt.mp ht
      rcases lt_or_gt_of_ne hxn_ne with hneg_x | hpos_x
      · have hu₀_eq : u₀ = -x_bar n := abs_of_neg hneg_x
        have h1 : |x_bar n + t| = u₀ - t := by
          rw [← abs_neg, neg_add, hu₀_eq, abs_of_pos (by linarith)]; ring
        have h2 : |x_bar n - t| = u₀ + t := by
          rw [← abs_neg, neg_sub, hu₀_eq, abs_of_pos (by linarith)]; ring
        dsimp [u₀] at h1 h2 ⊢
        rw [h1, h2]
        ring
      · have hu₀_eq : u₀ = x_bar n := abs_of_pos hpos_x
        have h1 : |x_bar n + t| = u₀ + t := by rw [hu₀_eq, abs_of_pos (by linarith)]
        have h2 : |x_bar n - t| = u₀ - t := by rw [hu₀_eq, abs_of_pos (by linarith)]
        dsimp [u₀] at h1 h2 ⊢
        rw [h1, h2]
    have htend_lhs := hM_peano.congr' heq_abs.symm
    have hge_lim : deriv (deriv M) u₀ ≤ A_n := by
      have hev_nhdsGT : ∀ᶠ t : ℝ in 𝓝[>] 0,
          (M |x_bar n + t| + M |x_bar n - t| - 2 * M |x_bar n|) / t ^ 2 ≤
            (r (x_bar + t • v) + r (x_bar - t • v) - 2 * r x_bar) / t ^ 2 :=
        hev_ga_le_r.filter_mono (nhdsWithin_mono 0 hsub_ne)
      have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
      exact le_of_tendsto_of_tendsto (htend_lhs.mono_left (nhdsWithin_mono 0 hsub_ne))
        (hr_sec.mono_left (nhdsWithin_mono 0 hsub_ne)) hev_nhdsGT
    exact hge_lim.trans hAn_le_K
  -- Contradict `|x_bar n| → 0` and `deriv (deriv M) t → +∞` as `t → 0⁺`!
  have htend_abs_gt : Tendsto (fun n : ℕ ↦ |x_bar n|) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [Real.norm_eq_abs, norm_zero] using (tendsto_coord_zero x_bar).norm)
      (Eventually.of_forall fun n ↦ abs_pos.mpr (hcoord_bound n).1)
  have htend_top : Tendsto (fun n : ℕ ↦ deriv (deriv M) |x_bar n|) atTop atTop :=
    hlim.comp htend_abs_gt
  obtain ⟨n, hn_gt⟩ := (htend_top.eventually (Filter.eventually_gt_atTop K)).exists
  linarith [(hcoord_bound n).2, mem_Ioi.mp hn_gt]

/-- Derivative formulas for `OrliczFun.power p` on `(0, ∞)`: `M' t = p * t ^ (p - 1)` and
`M'' t = p * (p - 1) * t ^ (p - 2)`. -/
private lemma power_deriv_and_second_deriv {p : ℝ} (hp : 1 ≤ p) :
    (∀ t > 0, DifferentiableAt ℝ (MusielakOrliczSeq.OrliczFun.power p hp) t ∧
      DifferentiableAt ℝ (deriv (MusielakOrliczSeq.OrliczFun.power p hp)) t) ∧
    ∀ᶠ t in 𝓝[>] 0,
      deriv (deriv (MusielakOrliczSeq.OrliczFun.power p hp)) t =
        p * (p - 1) * t ^ (p - 2) := by
  let M := MusielakOrliczSeq.OrliczFun.power p hp
  have hM_fun : (M : ℝ → ℝ) = fun x : ℝ ↦ x ^ p :=
    funext (MusielakOrliczSeq.OrliczFun.power_apply p hp)
  have hd1 : ∀ t > 0, HasDerivAt (M : ℝ → ℝ) (p * t ^ (p - 1)) t := fun t ht ↦ by
    rw [hM_fun]
    exact (Real.hasStrictDerivAt_rpow_const_of_ne ht.ne' p).hasDerivAt
  have hderiv1_eq : ∀ t > 0, deriv (M : ℝ → ℝ) t = p * t ^ (p - 1) := fun t ht ↦ (hd1 t ht).deriv
  have hd2 : ∀ t > 0, HasDerivAt (deriv (M : ℝ → ℝ)) (p * (p - 1) * t ^ (p - 2)) t := fun t ht ↦ by
    have hev : deriv (M : ℝ → ℝ) =ᶠ[𝓝 t] fun s : ℝ ↦ p * s ^ (p - 1) := by
      filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s) using hderiv1_eq s hs
    have hd_rhs : HasDerivAt (fun s : ℝ ↦ p * s ^ (p - 1))
        (p * ((p - 1) * t ^ (p - 1 - 1))) t :=
      ((Real.hasStrictDerivAt_rpow_const_of_ne ht.ne' (p - 1)).hasDerivAt).const_mul p
    exact (hd_rhs.congr_of_eventuallyEq hev).congr_deriv (by ring_nf)
  refine ⟨fun t ht ↦ ⟨(hd1 t ht).differentiableAt, (hd2 t ht).differentiableAt⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (hd2 t ht).deriv

/-- **Non-existence of twice Gâteaux differentiable bumps on `ℓ_p` (`p ∈ (1, 2)`)**: for every
`p ∈ (1, 2)`, on `lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)` there is no nontrivial twice Gâteaux
differentiable bump function. -/
theorem not_exists_twiceGateauxDifferentiable_nontrivialBump_lp
    {p : ℝ} (hp : p ∈ Set.Ioo 1 2) [Fact (1 ≤ ENNReal.ofReal p)] :
    ¬ ∃ b : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) → ℝ,
      IsNontrivialBump b ∧ IsTwiceGateauxDifferentiable b := by
  rintro ⟨b, hb, hbg⟩
  let M := MusielakOrliczSeq.OrliczFun.power p hp.1.le
  have hM : M.Delta2AtZero :=
    (MusielakOrliczSeq.OrliczFun.globalDelta2_power hp.1.le).delta2AtZero
  obtain ⟨hdiff_M, hev_M''⟩ := power_deriv_and_second_deriv hp.1.le
  have hlim_M'' : Tendsto (deriv (deriv M)) (𝓝[>] 0) atTop := by
    have hrpow_top : Tendsto (fun t : ℝ ↦ t ^ (p - 2)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hp.2)
    have hpos_coeff : 0 < p * (p - 1) := mul_pos (zero_lt_one.trans hp.1) (sub_pos.mpr hp.1)
    exact (Tendsto.const_mul_atTop hpos_coeff hrpow_top).congr'
      (EventuallyEq.symm hev_M'')
  let e := lpLinearIsometryEquiv p hp.1.le
  exact not_exists_twiceGateauxDifferentiable_nontrivialBump hM hdiff_M hlim_M''
    ⟨b ∘ e.symm, hb.comp_linearIsometryEquiv e.symm, hbg.comp_linearIsometryEquiv e.symm⟩

/-- Specialization of `not_exists_twiceGateauxDifferentiable_nontrivialBump_lp`: for `p ∈ (1, 2)`,
there is no nontrivial `C²` bump function on `lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)`. -/
theorem not_exists_contDiff_two_nontrivialBump_lp
    {p : ℝ} (hp : p ∈ Set.Ioo 1 2) [Fact (1 ≤ ENNReal.ofReal p)] :
    ¬ ∃ b : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) → ℝ,
      IsNontrivialBump b ∧ ContDiff ℝ 2 b := by
  rintro ⟨b, hb, hcd⟩
  exact not_exists_twiceGateauxDifferentiable_nontrivialBump_lp hp
    ⟨b, hb, ContDiff.isTwiceGateauxDifferentiable hcd⟩

end GateauxBumpsAndSecondDeriv

/-! ### Intended-Domain Joint Satisfiability and Sharpness Benchmarks (`ℓ_2` and `p ∈ (1, 2)`) -/

section BenchmarkWitnesses

/-- Bounded second-derivative Taylor remainder lemma: if `b : X → ℝ` is `C²`, then at every
`x : X` one has `b (x + h) - b x - fderiv ℝ b x h = O(‖h‖ ^ (2 : ℝ))` as `h → 0`. -/
private lemma isBigO_sq_of_contDiff_two {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : X → ℝ} (hb : ContDiff ℝ 2 b) (x : X) :
    (fun h : X ↦ b (x + h) - b x - fderiv ℝ b x h) =O[𝓝 0] (fun h : X ↦ ‖h‖ ^ (2 : ℝ)) := by
  have hb1 : ContDiff ℝ 1 b := hb.of_le one_le_two
  have hdiff1 : Differentiable ℝ b := hb1.differentiable one_ne_zero
  have hfderiv_cd : ContDiff ℝ 1 (fderiv ℝ b) :=
    hb.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hdiff2 : Differentiable ℝ (fderiv ℝ b) := hfderiv_cd.differentiable one_ne_zero
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ b)) :=
    (hfderiv_cd.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  set M_hess : ℝ := ‖fderiv ℝ (fderiv ℝ b) x‖ + 1
  have hM_pos : 0 < M_hess := by positivity
  have hev_hess : ∀ᶠ z : X in 𝓝 x, ‖fderiv ℝ (fderiv ℝ b) z‖ < M_hess :=
    hcont2.continuousAt.norm.eventually (Iio_mem_nhds (by dsimp [M_hess]; linarith))
  obtain ⟨δ, hδ_pos, hball_hess⟩ := Metric.eventually_nhds_iff.mp hev_hess
  rw [Asymptotics.isBigO_iff]
  refine ⟨M_hess, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : X) hδ_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  let g : ℝ → ℝ := fun t ↦ b (x + t • h) - t * fderiv ℝ b x h
  let g' : ℝ → ℝ := fun t ↦ (fderiv ℝ b (x + t • h) - fderiv ℝ b x) h
  have hseg_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (x + t • h) x < δ := fun t ht ↦ by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt hh
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc 0 1) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have hd1 : HasDerivAt (fun s : ℝ ↦ b (x + s • h)) (fderiv ℝ b (x + t • h) h) t :=
      (hdiff1 (x + t • h)).hasFDerivAt.comp_hasDerivAt t hline
    have hd2 : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ b x h) (fderiv ℝ b x h) t := by
      simpa using (hasDerivAt_id t).mul_const (fderiv ℝ b x h)
    exact (hd1.sub hd2).congr_deriv (by simp [g']) |>.hasDerivWithinAt
  have hg'_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g' t‖ ≤ M_hess * ‖h‖ ^ 2 := by
    intro t ht
    let φ : ℝ → ℝ := fun s ↦ (fderiv ℝ b (x + s • h) - fderiv ℝ b x) h
    let φ' : ℝ → ℝ := fun s ↦ fderiv ℝ (fderiv ℝ b) (x + s • h) h h
    have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt φ (φ' s) (Set.Icc 0 t) s := by
      intro s _
      have hline : HasDerivAt (fun u : ℝ ↦ x + u • h) h s := by
        simpa using ((hasDerivAt_id s).smul_const h).const_add x
      have hd_map : HasDerivAt (fun u : ℝ ↦ fderiv ℝ b (x + u • h))
          (fderiv ℝ (fderiv ℝ b) (x + s • h) h) s :=
        (hdiff2 (x + s • h)).hasFDerivAt.comp_hasDerivAt s hline
      have hd_eval : HasDerivAt (fun u : ℝ ↦ fderiv ℝ b (x + u • h) h) (φ' s) s :=
        (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp_hasDerivAt s hd_map
      have hd_sub := hd_eval.sub_const (fderiv ℝ b x h)
      exact (hd_sub.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
        simp [φ])).hasDerivWithinAt
    have hφ'_le : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖φ' s‖ ≤ M_hess * ‖h‖ ^ 2 := by
      intro s hs
      have hnorm_D2 : ‖fderiv ℝ (fderiv ℝ b) (x + s • h)‖ ≤ M_hess :=
        (hball_hess (hseg_ball s ⟨hs.1, hs.2.trans ht.2⟩)).le
      have h1 : ‖fderiv ℝ (fderiv ℝ b) (x + s • h) h h‖ ≤
          ‖fderiv ℝ (fderiv ℝ b) (x + s • h) h‖ * ‖h‖ :=
        (fderiv ℝ (fderiv ℝ b) (x + s • h) h).le_opNorm h
      have h2 : ‖fderiv ℝ (fderiv ℝ b) (x + s • h) h‖ ≤
          ‖fderiv ℝ (fderiv ℝ b) (x + s • h)‖ * ‖h‖ :=
        (fderiv ℝ (fderiv ℝ b) (x + s • h)).le_opNorm h
      calc ‖φ' s‖ ≤ (‖fderiv ℝ (fderiv ℝ b) (x + s • h)‖ * ‖h‖) * ‖h‖ :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg h))
        _ ≤ (M_hess * ‖h‖) * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnorm_D2 (norm_nonneg h)) (norm_nonneg h)
        _ = M_hess * ‖h‖ ^ 2 := by ring
    have hmvt_φ := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      hφ_deriv hφ'_le ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ0, sub_zero, sub_zero, Real.norm_of_nonneg ht.1] at hmvt_φ
    exact hmvt_φ.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have hmvt_g := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv hg'_bound ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hg1_sub_g0 : g 1 - g 0 = b (x + h) - b x - fderiv ℝ b x h := by
    simp only [g, one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero]; ring
  rw [hg1_sub_g0, sub_zero, norm_one, mul_one] at hmvt_g
  simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg ‖h‖)] using hmvt_g

/-- **Existence of a `C^∞` nontrivial bump on `ℓ_2` (joint satisfiability and sharpness witness)**:
on the infinite-dimensional Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2`, there exists a
real-valued function `b` that simultaneously satisfies `IsNontrivialBump b`, `ContDiff ℝ ∞ b`,
`Differentiable ℝ b`, `b (x + h) - b x - fderiv ℝ b x h = O(‖h‖ ^ (2 : ℝ))` for all `x`, and
`IsTwiceGateauxDifferentiable b` (showing sharpness of `q > p` at `p = 2` and `p < 2` for twice
Gâteaux obstructions). -/
theorem exists_contDiff_top_nontrivialBump_l2 :
    ∃ b : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ,
      IsNontrivialBump b ∧
      ContDiff ℝ ∞ b ∧
      Differentiable ℝ b ∧
      (∀ x : lp (fun _ : ℕ ↦ ℝ) 2,
        (fun h ↦ b (x + h) - b x - fderiv ℝ b x h) =O[𝓝 0] (fun h ↦ ‖h‖ ^ (2 : ℝ))) ∧
      IsTwiceGateauxDifferentiable b := by
  let φ : ContDiffBump (0 : lp (fun _ : ℕ ↦ ℝ) 2) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hcd_top : ContDiff ℝ ∞ (φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) := φ.contDiff
  have hcd_two : ContDiff ℝ 2 (φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) := φ.contDiff
  have hdiff : Differentiable ℝ (φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) :=
    (φ.contDiff (n := (1 : ℕ∞)) : ContDiff ℝ 1 _).differentiable one_ne_zero
  have hbump : IsNontrivialBump (φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) := by
    refine ⟨φ.continuous, ⟨0, ?_⟩, ?_⟩
    · rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
      exact one_ne_zero
    · rw [φ.support_eq]
      exact Metric.isBounded_ball
  exact ⟨φ, hbump, hcd_top, hdiff,
    isBigO_sq_of_contDiff_two hcd_two, ContDiff.isTwiceGateauxDifferentiable hcd_two⟩

/-- **Intended-domain joint hypothesis inhabitation for `p ∈ (1, 2)`**: for every `p ∈ (1, 2)`, the
power Orlicz function `M = OrliczFun.power p hp.1.le` simultaneously satisfies `M.Delta2AtZero`,
twice differentiability on `(0, ∞)`, `deriv (deriv M) t → +∞` as `t → 0⁺`, and
`limsup_{t → 0⁺} M(t) / t ^ 2 = +∞`. -/
theorem power_satisfies_smoothBump_obstruction_hypotheses
    {p : ℝ} (hp : p ∈ Set.Ioo 1 2) :
    let M := MusielakOrliczSeq.OrliczFun.power p hp.1.le
    M.Delta2AtZero ∧
      (∀ t > 0, DifferentiableAt ℝ M t ∧ DifferentiableAt ℝ (deriv M) t) ∧
      Filter.Tendsto (deriv (deriv M)) (𝓝[>] 0) Filter.atTop ∧
      Filter.limsup (fun t : ℝ ↦ ((M t / t ^ (2 : ℝ) : ℝ) : EReal)) (𝓝[>] 0) = ⊤ := by
  let M := MusielakOrliczSeq.OrliczFun.power p hp.1.le
  obtain ⟨hdiff_M, hev_M''⟩ := power_deriv_and_second_deriv hp.1.le
  have hlim_M'' : Tendsto (deriv (deriv M)) (𝓝[>] 0) atTop := by
    have hrpow_top : Tendsto (fun t : ℝ ↦ t ^ (p - 2)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hp.2)
    have hpos_coeff : 0 < p * (p - 1) := mul_pos (zero_lt_one.trans hp.1) (sub_pos.mpr hp.1)
    exact (Tendsto.const_mul_atTop hpos_coeff hrpow_top).congr'
      (EventuallyEq.symm hev_M'')
  have hlimsup : Filter.limsup (fun t : ℝ ↦ ((M t / t ^ (2 : ℝ) : ℝ) : EReal)) (𝓝[>] 0) = ⊤ := by
    rw [limsup_ereal_div_rpow_eq_top_iff]
    intro K
    have htend : Tendsto (fun t : ℝ ↦ t ^ (p - 2)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hp.2)
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, K < M t / t ^ (2 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin, htend.eventually (Ioi_mem_atTop K)]
        with t (ht : 0 < t) htK
      have heq : M t / t ^ (2 : ℝ) = t ^ (p - 2) := by
        simp [M, MusielakOrliczSeq.OrliczFun.power_apply, Real.rpow_sub ht]
      rwa [heq]
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
    exact hev.frequently
  exact ⟨(MusielakOrliczSeq.OrliczFun.globalDelta2_power hp.1.le).delta2AtZero,
    hdiff_M, hlim_M'', hlimsup⟩

/-- Concrete parameter-free witness at `p = 3 / 2` instantiating all Section 5 obstruction
hypotheses simultaneously. -/
theorem power_three_halves_satisfies_smoothBump_obstruction_hypotheses :
    let M := MusielakOrliczSeq.OrliczFun.power (3 / 2) (by norm_num)
    M.Delta2AtZero ∧
      (∀ t > 0, DifferentiableAt ℝ M t ∧ DifferentiableAt ℝ (deriv M) t) ∧
      Filter.Tendsto (deriv (deriv M)) (𝓝[>] 0) Filter.atTop ∧
      Filter.limsup (fun t : ℝ ↦ ((M t / t ^ (2 : ℝ) : ℝ) : EReal)) (𝓝[>] 0) = ⊤ :=
  power_satisfies_smoothBump_obstruction_hypotheses ⟨by norm_num, by norm_num⟩

end BenchmarkWitnesses

end Papers.arxiv_2304_11647
