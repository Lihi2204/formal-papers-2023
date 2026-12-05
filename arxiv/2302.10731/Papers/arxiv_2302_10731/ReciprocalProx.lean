module

/- Source paper attribution (adapted work):
Title: Real roots of real cubics and optimization
Authors: Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
Source: arXiv:2302.10731 (v1, staged 230220.tex, Feb 20, 2023), https://arxiv.org/abs/2302.10731v1
Copyright: Copyright (c) 2023 Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# The Proximal Mapping of the Convex Reciprocal Function

This module formalizes Section 5 ("The proximal mapping of $\alpha/x$",
lines 1564–1735) of Bauschke–Lal–Wang (`arXiv:2302.10731v1`, staged `230220.tex`). For `α > 0`,
we define the extended-real convex reciprocal function
`reciprocalFun α x = α / x` for `0 < x` and `⊤` for `x ≤ 0`, establish its properness, epigraph
convexity, and lower semicontinuity, compute its Fenchel conjugate, characterize its proximal
mapping at unit step size via the unique positive root of `x ^ 3 - y * x ^ 2 - α = 0`, and derive
the explicit Cardano and trigonometric closed-form formulas across all three threshold regimes.

## Main declarations

* `Papers.arxiv_2302_10731.reciprocalFun`, `Papers.arxiv_2302_10731.reciprocalFun_def`,
  `Papers.arxiv_2302_10731.reciprocalFun_of_pos`,
  `Papers.arxiv_2302_10731.reciprocalFun_of_nonpos`,
  `Papers.arxiv_2302_10731.reciprocalFun_ne_bot`,
  `Papers.arxiv_2302_10731.reciprocalFun_eq_top_iff`,
  `Papers.arxiv_2302_10731.reciprocalFun_ne_top_iff`: definition and evaluation API for the
  convex reciprocal function.
* `Papers.arxiv_2302_10731.isProper_reciprocalFun`,
  `Papers.arxiv_2302_10731.strictConvexOn_reciprocalFun_Ioi`,
  `Papers.arxiv_2302_10731.convex_epigraph_reciprocalFun`,
  `Papers.arxiv_2302_10731.lowerSemicontinuous_reciprocalFun`: properness, strict convexity on
  `(0, +∞)`, epigraph convexity, and lower semicontinuity.
* `Papers.arxiv_2302_10731.fenchelConjugate_reciprocalFun`,
  `Papers.arxiv_2302_10731.fenchelConjugate_reciprocalFun_of_nonpos`,
  `Papers.arxiv_2302_10731.fenchelConjugate_reciprocalFun_of_pos`: closed-form Fenchel conjugate
  of `reciprocalFun α`.
* `Papers.arxiv_2302_10731.reciprocalThreshold`,
  `Papers.arxiv_2302_10731.reciprocalThreshold_def`,
  `Papers.arxiv_2302_10731.reciprocalThreshold_eq_neg_three_mul_rpow`,
  `Papers.arxiv_2302_10731.reciprocalThreshold_lt_zero`: threshold `y₀ = -3 * (α / 4) ^ (1 / 3)`.
* `Papers.arxiv_2302_10731.proximalMap_reciprocalFun_eq_iff`,
  `Papers.arxiv_2302_10731.proximalMap_reciprocalFun_pos`,
  `Papers.arxiv_2302_10731.proximalMap_reciprocalFun_cubic`: positive cubic-root characterization
  of `TauCeti.proximalMap (reciprocalFun α) 1 y`.
* `Papers.arxiv_2302_10731.proximalMap_reciprocalFun_of_threshold_lt`,
  `Papers.arxiv_2302_10731.proximalMap_reciprocalFun_at_threshold`,
  `Papers.arxiv_2302_10731.proximalMap_reciprocalFun_of_lt_threshold`: closed-form proximal
  formulas in regimes `y₀ < y`, `y = y₀`, and `y < y₀`.
* `Papers.arxiv_2302_10731.fenchelConjugate_reciprocalFun_four_neg_one`,
  `Papers.arxiv_2302_10731.fenchelConjugate_reciprocalFun_four_one`,
  `Papers.arxiv_2302_10731.proximalMap_reciprocalFun_one_zero`,
  `Papers.arxiv_2302_10731.proximalMap_reciprocalFun_four_one`,
  `Papers.arxiv_2302_10731.proximalMap_reciprocalFun_four_neg_three`,
  `Papers.arxiv_2302_10731.proximalMap_reciprocalFun_thirtytwo_neg_thirtyone`,
  `Papers.arxiv_2302_10731.proximalMap_reciprocalFun_two_neg_three`: concrete evaluation witnesses
  across the conjugate branches and all three proximal regimes.

## Source correspondence

Read against `230220.tex` (`arXiv:2302.10731v1`):

* Section `\label{sec:alpha/x}` (lines 1564–1735):
  - Equation `\label{e:alpha/x}` (lines 1569–1575): `reciprocalFun`.
  - Fenchel conjugate formula (lines 1578–1583): `fenchelConjugate_reciprocalFun`.
  - Proposition `\label{p:alpha/x}` (lines 1588–1612): `reciprocalThreshold`,
    `proximalMap_reciprocalFun_eq_iff`, `proximalMap_reciprocalFun_of_threshold_lt`,
    `proximalMap_reciprocalFun_at_threshold`, and `proximalMap_reciprocalFun_of_lt_threshold`.
  - Remark for `α = 1` (lines 1723–1735): `proximalMap_reciprocalFun_one_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_10731

open Set
open scoped Real

/-! ### Convex reciprocal function and regularity -/

section ReciprocalFun

/-- The convex reciprocal function `x ↦ α / x` on `(0, +∞)`, extended by `⊤` on `(-∞, 0]`. -/
noncomputable def reciprocalFun (α x : ℝ) : EReal :=
  if 0 < x then ((α / x : ℝ) : EReal) else ⊤

/-- Definitional expansion of `reciprocalFun`. -/
theorem reciprocalFun_def (α x : ℝ) :
    reciprocalFun α x = if 0 < x then ((α / x : ℝ) : EReal) else ⊤ := rfl

/-- Evaluation of `reciprocalFun` on positive real arguments. -/
@[simp, grind =]
theorem reciprocalFun_of_pos {α x : ℝ} (hx : 0 < x) :
    reciprocalFun α x = ((α / x : ℝ) : EReal) :=
  ite_eq_left hx

/-- Evaluation of `reciprocalFun` on nonpositive real arguments. -/
@[simp, grind =]
theorem reciprocalFun_of_nonpos {α x : ℝ} (hx : x ≤ 0) :
    reciprocalFun α x = ⊤ :=
  ite_eq_right (not_lt_of_ge hx)

/-- `reciprocalFun` never takes the value `⊥`. -/
@[simp]
theorem reciprocalFun_ne_bot (α x : ℝ) : reciprocalFun α x ≠ ⊥ := by
  rw [reciprocalFun_def]
  split_ifs <;> simp

/-- `reciprocalFun α x` equals `⊤` if and only if `x ≤ 0`. -/
@[simp, grind =]
theorem reciprocalFun_eq_top_iff (α x : ℝ) : reciprocalFun α x = ⊤ ↔ x ≤ 0 := by
  rw [reciprocalFun_def]
  split_ifs with hx
  · simp [not_le_of_gt hx]
  · simp [not_lt.1 hx]

/-- `reciprocalFun α x` is finite (not `⊤`) if and only if `0 < x`. -/
theorem reciprocalFun_ne_top_iff (α x : ℝ) : reciprocalFun α x ≠ ⊤ ↔ 0 < x := by
  rw [ne_eq, reciprocalFun_eq_top_iff, not_le]

/-- `reciprocalFun α` is proper for every real parameter `α`. -/
theorem isProper_reciprocalFun (α : ℝ) : TauCeti.IsProper (reciprocalFun α) := by
  rw [TauCeti.isProper_iff]
  exact ⟨reciprocalFun_ne_bot α, ⟨1, by simp⟩⟩

/-- For `0 < α`, the function `x ↦ α / x` is strictly convex on `(0, +∞)`. -/
theorem strictConvexOn_reciprocalFun_Ioi {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ ↦ α / x) := by
  have hinv : StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ ↦ x⁻¹) := by
    simpa only [zpow_neg_one] using
      strictConvexOn_zpow (m := (-1 : ℤ)) (by decide) (by decide)
  refine ⟨hinv.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := hinv.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul, div_eq_mul_inv] at hlt ⊢
  nlinarith [mul_lt_mul_of_pos_left hlt hα]

/-- For `0 < α`, the real epigraph of `reciprocalFun α` is convex. -/
theorem convex_epigraph_reciprocalFun {α : ℝ} (hα : 0 < α) :
    Convex ℝ {p : ℝ × ℝ | reciprocalFun α p.1 ≤ p.2} := by
  have hconv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ ↦ α / x) :=
    (strictConvexOn_reciprocalFun_Ioi hα).convexOn
  rw [TauCeti.convexOn_iff_convex_epigraph_ite] at hconv
  convert hconv using 3 with p
  rw [reciprocalFun_def]
  rfl

/-- For `0 < α`, `reciprocalFun α` is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_reciprocalFun {α : ℝ} (hα : 0 < α) :
    LowerSemicontinuous (reciprocalFun α) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  induction c with
  | bot =>
    have hset : reciprocalFun α ⁻¹' Iic ⊥ = ∅ := by
      ext x
      simp
    rw [hset]
    exact isClosed_empty
  | top =>
    have hset : reciprocalFun α ⁻¹' Iic ⊤ = univ := by
      ext x
      simp
    rw [hset]
    exact isClosed_univ
  | coe r =>
    rcases le_or_gt r 0 with hr | hr
    · have hset : reciprocalFun α ⁻¹' Iic (r : EReal) = ∅ := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
        intro hle
        by_cases hx : 0 < x
        · rw [reciprocalFun_of_pos hx, EReal.coe_le_coe_iff] at hle
          have hpos : 0 < α / x := div_pos hα hx
          linarith
        · rw [reciprocalFun_of_nonpos (not_lt.1 hx)] at hle
          exact not_le_of_gt (EReal.coe_lt_top r) hle
      rw [hset]
      exact isClosed_empty
    · have hset : reciprocalFun α ⁻¹' Iic (r : EReal) = Ici (α / r) := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_Ici]
        constructor
        · intro hle
          by_cases hx : 0 < x
          · rw [reciprocalFun_of_pos hx, EReal.coe_le_coe_iff, div_le_iff₀ hx] at hle
            rw [div_le_iff₀ hr]
            linarith
          · rw [reciprocalFun_of_nonpos (not_lt.1 hx)] at hle
            exact absurd hle (not_le_of_gt (EReal.coe_lt_top r))
        · intro hx
          have hx_pos : 0 < x := lt_of_lt_of_le (div_pos hα hr) hx
          rw [reciprocalFun_of_pos hx_pos, EReal.coe_le_coe_iff, div_le_iff₀ hx_pos]
          rw [div_le_iff₀ hr] at hx
          linarith
      rw [hset]
      exact isClosed_Ici

end ReciprocalFun

/-! ### Fenchel conjugate of the convex reciprocal function -/

section FenchelConjugate

/-- For `0 < α`, the Fenchel conjugate of `reciprocalFun α` equals `-2 * √(-α * y)` on `(-∞, 0]`
and `⊤` on `(0, +∞)`. -/
theorem fenchelConjugate_reciprocalFun {α : ℝ} (hα : 0 < α) (y : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (reciprocalFun α) y =
      if y ≤ 0 then ((-2 * √(-α * y) : ℝ) : EReal) else ⊤ := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [ite_eq_left hy.le]
    have hneg : 0 < -y := neg_pos.2 hy
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_
      rw [innerₗ_apply_apply, Real.inner_apply]
      by_cases hx : 0 < x
      · rw [reciprocalFun_of_pos hx, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hsq_α : √α ^ 2 = α := Real.sq_sqrt hα.le
        have hsq_y : √(-y) ^ 2 = -y := Real.sq_sqrt hneg.le
        have hsqrt_prod : √(-α * y) = √α * √(-y) := by
          rw [show -α * y = α * (-y) by ring, Real.sqrt_mul hα.le]
        have hsq_nonneg : 0 ≤ (x * √(-y) - √α) ^ 2 := sq_nonneg _
        have halg : (x * y - α / x) - (-2 * √(-α * y)) = -((x * √(-y) - √α) ^ 2) / x := by
          rw [hsqrt_prod]
          field_simp [hx.ne']
          ring_nf
          rw [hsq_α, hsq_y]
          ring
        have hle_zero : -((x * √(-y) - √α) ^ 2) / x ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hsq_nonneg) hx.le
        linarith
      · rw [reciprocalFun_of_nonpos (not_lt.1 hx), EReal.sub_top]
        exact bot_le
    · set x₀ : ℝ := √α / √(-y)
      have hx₀ : 0 < x₀ := div_pos (Real.sqrt_pos.2 hα) (Real.sqrt_pos.2 hneg)
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (reciprocalFun α) x₀ y
      rw [innerₗ_apply_apply, Real.inner_apply, reciprocalFun_of_pos hx₀, ← EReal.coe_sub] at hsub
      have hval : x₀ * y - α / x₀ = -2 * √(-α * y) := by
        have hsq_α : √α ^ 2 = α := Real.sq_sqrt hα.le
        have hsq_y : √(-y) ^ 2 = -y := Real.sq_sqrt hneg.le
        have hsqrt_prod : √(-α * y) = √α * √(-y) := by
          rw [show -α * y = α * (-y) by ring, Real.sqrt_mul hα.le]
        have hne_y : √(-y) ≠ 0 := (Real.sqrt_pos.2 hneg).ne'
        have hne_α : √α ≠ 0 := (Real.sqrt_pos.2 hα).ne'
        simp only [x₀]
        rw [hsqrt_prod]
        field_simp [hne_y, hne_α]
        rw [hsq_α, hsq_y]
        ring
      rwa [hval] at hsub
  · simp only [le_refl, ↓reduceIte, mul_zero, Real.sqrt_zero]
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_
      rw [innerₗ_apply_apply, Real.inner_apply, mul_zero]
      by_cases hx : 0 < x
      · rw [reciprocalFun_of_pos hx, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hpos : 0 < α / x := div_pos hα hx
        linarith
      · rw [reciprocalFun_of_nonpos (not_lt.1 hx), EReal.sub_top]
        exact bot_le
    · by_contra hle
      have hlt : TauCeti.fenchelConjugate (innerₗ ℝ) (reciprocalFun α) 0 < ((0 : ℝ) : EReal) :=
        lt_of_not_ge hle
      obtain ⟨r, hconj_lt, hr_lt⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
      rw [EReal.coe_lt_coe_iff] at hr_lt
      have hr_neg : 0 < -r := neg_pos.2 hr_lt
      set x₀ : ℝ := α / (-r)
      have hx₀ : 0 < x₀ := div_pos hα hr_neg
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (reciprocalFun α) x₀ 0
      rw [innerₗ_apply_apply, Real.inner_apply, mul_zero, reciprocalFun_of_pos hx₀,
        ← EReal.coe_sub] at hsub
      have hval : 0 - α / x₀ = r := by
        simp only [x₀]
        field_simp [hr_neg.ne', hα.ne']
        ring
      rw [hval] at hsub
      exact not_lt_of_ge hsub hconj_lt
  · rw [ite_eq_right (not_le_of_gt hy), eq_top_iff]
    by_contra hlt_not
    have hlt_top : TauCeti.fenchelConjugate (innerₗ ℝ) (reciprocalFun α) y < ⊤ :=
      lt_of_not_ge hlt_not
    have hne_bot : TauCeti.fenchelConjugate (innerₗ ℝ) (reciprocalFun α) y ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ)
        ((reciprocalFun_ne_top_iff α 1).2 zero_lt_one) y
    set M : ℝ := (TauCeti.fenchelConjugate (innerₗ ℝ) (reciprocalFun α) y).toReal
    have hM_eq : ((M : ℝ) : EReal) = TauCeti.fenchelConjugate (innerₗ ℝ) (reciprocalFun α) y :=
      EReal.coe_toReal hlt_top.ne hne_bot
    set x₀ : ℝ := max 1 ((M + 1 + α) / y)
    have hx₀_ge_one : 1 ≤ x₀ := le_max_left _ _
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀_ge_one
    have hx₀_ge_bound : (M + 1 + α) / y ≤ x₀ := le_max_right _ _
    have hmul : M + 1 + α ≤ x₀ * y := (div_le_iff₀ hy).1 hx₀_ge_bound
    have hdiv : α / x₀ ≤ α := by
      rw [div_le_iff₀ hx₀_pos]
      nlinarith
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (reciprocalFun α) x₀ y
    rw [innerₗ_apply_apply, Real.inner_apply, reciprocalFun_of_pos hx₀_pos, ← EReal.coe_sub,
      ← hM_eq, EReal.coe_le_coe_iff] at hsub
    linarith

/-- Evaluation of the Fenchel conjugate of `reciprocalFun α` on `(-∞, 0]`. -/
@[simp, grind =]
theorem fenchelConjugate_reciprocalFun_of_nonpos {α y : ℝ} (hα : 0 < α) (hy : y ≤ 0) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (reciprocalFun α) y =
      ((-2 * √(-α * y) : ℝ) : EReal) := by
  rw [fenchelConjugate_reciprocalFun hα y, ite_eq_left hy]

/-- Evaluation of the Fenchel conjugate of `reciprocalFun α` on `(0, +∞)`. -/
@[simp, grind =]
theorem fenchelConjugate_reciprocalFun_of_pos {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (reciprocalFun α) y = ⊤ := by
  rw [fenchelConjugate_reciprocalFun hα y, ite_eq_right (not_le_of_gt hy)]

end FenchelConjugate

/-! ### Threshold and proximal mapping of `reciprocalFun α` -/

section ProximalMap

/-- The critical threshold `y₀ := -3 * Real.signedCbrt (α / 4)` separating the three regimes
for the proximal mapping of `reciprocalFun α`. -/
noncomputable def reciprocalThreshold (α : ℝ) : ℝ :=
  -3 * Real.signedCbrt (α / 4)

/-- Definitional expansion of `reciprocalThreshold`. -/
theorem reciprocalThreshold_def (α : ℝ) :
    reciprocalThreshold α = -3 * Real.signedCbrt (α / 4) := rfl

/-- Real-power expression `reciprocalThreshold α = -3 * (α / 4) ^ (1 / 3)` for `0 ≤ α`. -/
theorem reciprocalThreshold_eq_neg_three_mul_rpow {α : ℝ} (hα : 0 ≤ α) :
    reciprocalThreshold α = -3 * (α / 4) ^ ((1 : ℝ) / 3) := by
  rw [reciprocalThreshold_def, Real.signedCbrt_of_nonneg (by positivity)]

/-- For `0 < α`, the critical threshold `reciprocalThreshold α` is strictly negative. -/
theorem reciprocalThreshold_lt_zero {α : ℝ} (hα : 0 < α) : reciprocalThreshold α < 0 := by
  rw [reciprocalThreshold_def]
  have hpos : 0 < Real.signedCbrt (α / 4) := Real.signedCbrt_pos_iff.2 (by positivity)
  linarith

/-- Characterization of `TauCeti.proximalMap (reciprocalFun α) 1 y = x` via the unique positive
real root of `x ^ 3 - y * x ^ 2 - α = 0`. -/
theorem proximalMap_reciprocalFun_eq_iff {α : ℝ} (hα : 0 < α) (y x : ℝ) :
    TauCeti.proximalMap (reciprocalFun α) 1 y = x ↔ 0 < x ∧ x ^ 3 - y * x ^ 2 - α = 0 := by
  rw [eq_comm, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_reciprocalFun α)
    (convex_epigraph_reciprocalFun hα) (lowerSemicontinuous_reciprocalFun hα) zero_lt_one,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (isProper_reciprocalFun α)
    (convex_epigraph_reciprocalFun hα) zero_lt_one]
  simp only [NNReal.coe_one, inv_one, one_smul]
  constructor
  · intro hmem
    rw [TauCeti.mem_subdifferential_iff] at hmem
    rcases hmem with ⟨-, htop, hineq⟩
    have hx : 0 < x := (reciprocalFun_ne_top_iff α x).1 htop
    set f : ℝ → ℝ := fun z ↦ α * z⁻¹ - (y - x) * z
    have hmin : IsLocalMin f x := by
      refine Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun z hz ↦ ?_
      have hxz := hineq z
      rw [reciprocalFun_of_pos hx, reciprocalFun_of_pos hz, innerₗ_apply_apply,
        Real.inner_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hxz
      simp only [f]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv]
      linarith
    have hderiv : HasDerivAt f (α * (-(x ^ 2)⁻¹) - (y - x) * 1) x :=
      ((hasDerivAt_inv hx.ne').const_mul α).sub ((hasDerivAt_id x).const_mul (y - x))
    have hzero := hmin.hasDerivAt_eq_zero hderiv
    refine ⟨hx, ?_⟩
    field_simp [hx.ne'] at hzero
    linarith
  · rintro ⟨hx, hcubic⟩
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨reciprocalFun_ne_bot α x, (reciprocalFun_ne_top_iff α x).2 hx, fun x' ↦ ?_⟩
    by_cases hx' : 0 < x'
    · rw [reciprocalFun_of_pos hx, reciprocalFun_of_pos hx', innerₗ_apply_apply,
        Real.inner_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hyx : y - x = -(α / x ^ 2) := by
        field_simp [hx.ne']
        linarith
      have hdiff : α / x' - (α / x + (x' - x) * (y - x)) =
          α * (x - x') ^ 2 / (x ^ 2 * x') := by
        rw [hyx]
        field_simp [hx.ne', hx'.ne']
        ring
      have hnonneg : 0 ≤ α * (x - x') ^ 2 / (x ^ 2 * x') := by positivity
      linarith
    · rw [reciprocalFun_of_nonpos (not_lt.1 hx')]
      exact le_top

/-- For `0 < α` and `y : ℝ`, `TauCeti.proximalMap (reciprocalFun α) 1 y` is strictly positive. -/
theorem proximalMap_reciprocalFun_pos {α : ℝ} (hα : 0 < α) (y : ℝ) :
    0 < TauCeti.proximalMap (reciprocalFun α) 1 y :=
  ((proximalMap_reciprocalFun_eq_iff hα y _).1 rfl).1

/-- For `0 < α` and `y : ℝ`, `TauCeti.proximalMap (reciprocalFun α) 1 y` satisfies the cubic
equation `x ^ 3 - y * x ^ 2 - α = 0`. -/
theorem proximalMap_reciprocalFun_cubic {α : ℝ} (hα : 0 < α) (y : ℝ) :
    TauCeti.proximalMap (reciprocalFun α) 1 y ^ 3 -
        y * TauCeti.proximalMap (reciprocalFun α) 1 y ^ 2 - α = 0 :=
  ((proximalMap_reciprocalFun_eq_iff hα y _).1 rfl).2

private lemma add_cube_pos_iff_threshold_lt {α y : ℝ} :
    0 < α / 4 + (y / 3) ^ 3 ↔ reciprocalThreshold α < y := by
  rw [reciprocalThreshold_def]
  have hiff : -(α / 4) < (y / 3) ^ 3 ↔ -Real.signedCbrt (α / 4) < y / 3 := by
    rw [← Real.signedCbrt_neg, ← Real.signedCbrt_lt_signedCbrt_iff, Real.signedCbrt_cube]
  constructor <;> intro h
  · have h1 : -Real.signedCbrt (α / 4) < y / 3 := hiff.1 (by linarith)
    linarith
  · have h1 : -(α / 4) < (y / 3) ^ 3 := hiff.2 (by linarith)
    linarith

private lemma add_cube_neg_iff_lt_threshold {α y : ℝ} :
    α / 4 + (y / 3) ^ 3 < 0 ↔ y < reciprocalThreshold α := by
  rw [reciprocalThreshold_def]
  have hiff : (y / 3) ^ 3 < -(α / 4) ↔ y / 3 < -Real.signedCbrt (α / 4) := by
    rw [← Real.signedCbrt_neg, ← Real.signedCbrt_lt_signedCbrt_iff, Real.signedCbrt_cube]
  constructor <;> intro h
  · have h1 : y / 3 < -Real.signedCbrt (α / 4) := hiff.1 (by linarith)
    linarith
  · have h1 : (y / 3) ^ 3 < -(α / 4) := hiff.2 (by linarith)
    linarith

/-- Explicit Cardano formula for `TauCeti.proximalMap (reciprocalFun α) 1 y` in the regime
`reciprocalThreshold α < y` (Proposition `p:alpha/x`, part (i)). -/
theorem proximalMap_reciprocalFun_of_threshold_lt {α y : ℝ} (hα : 0 < α)
    (hy : reciprocalThreshold α < y) :
    TauCeti.proximalMap (reciprocalFun α) 1 y =
      y / 3 +
        Real.signedCbrt (α / 2 + (y / 3) ^ 3 + √(α * (α / 4 + (y / 3) ^ 3))) +
        Real.signedCbrt (α / 2 + (y / 3) ^ 3 - √(α * (α / 4 + (y / 3) ^ 3))) := by
  set p : ℝ := -(y ^ 2 / 3)
  set q : ℝ := -(α + 2 * (y / 3) ^ 3)
  have hR_eq : Real.depressedCubicRadicand p q = α * (α / 4 + (y / 3) ^ 3) := by
    rw [Real.depressedCubicRadicand_def]
    simp only [p, q]
    ring
  have hR_pos : 0 < Real.depressedCubicRadicand p q := by
    rw [hR_eq]
    exact mul_pos hα (add_cube_pos_iff_threshold_lt.2 hy)
  have hΔ : Real.depressedCubicDiscriminant p q < 0 := by
    have hrel := Real.depressedCubicRadicand_eq_neg_discriminant_div p q
    linarith
  set x : ℝ := TauCeti.proximalMap (reciprocalFun α) 1 y
  have hcubic : x ^ 3 - y * x ^ 2 - α = 0 := proximalMap_reciprocalFun_cubic hα y
  have hdep : Real.depressedCubic p q (x - y / 3) = 0 := by
    rw [Real.depressedCubic_def]
    simp only [p, q]
    linarith [show (x - y / 3) ^ 3 + -(y ^ 2 / 3) * (x - y / 3) + -(α + 2 * (y / 3) ^ 3) =
      x ^ 3 - y * x ^ 2 - α by ring]
  have hroot := (Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hΔ
    (x - y / 3)).1 hdep
  have hq_half : -q / 2 = α / 2 + (y / 3) ^ 3 := by
    simp only [q]
    ring
  rw [Real.cardanoRoot_def, hR_eq, hq_half] at hroot
  linarith

/-- Explicit formula for `TauCeti.proximalMap (reciprocalFun α) 1 (reciprocalThreshold α)` at the
critical threshold `y = y₀` (Proposition `p:alpha/x`, part (ii)). -/
theorem proximalMap_reciprocalFun_at_threshold {α : ℝ} (hα : 0 < α) :
    TauCeti.proximalMap (reciprocalFun α) 1 (reciprocalThreshold α) =
      α ^ ((1 : ℝ) / 3) / (4 : ℝ) ^ ((1 : ℝ) / 3) := by
  set r : ℝ := α ^ ((1 : ℝ) / 3) / (4 : ℝ) ^ ((1 : ℝ) / 3)
  have hr_pos : 0 < r := by positivity
  have hr_cbrt : r = Real.signedCbrt (α / 4) := by
    rw [Real.signedCbrt_div, Real.signedCbrt_of_nonneg hα.le,
      Real.signedCbrt_of_nonneg (by norm_num)]
  have hr3 : r ^ 3 = α / 4 := by
    rw [hr_cbrt, Real.signedCbrt_pow_three]
  have hthresh : reciprocalThreshold α = -3 * r := by
    rw [reciprocalThreshold_def, hr_cbrt]
  have hcubic : r ^ 3 - reciprocalThreshold α * r ^ 2 - α = 0 := by
    rw [hthresh]
    linarith [show r ^ 3 - (-3 * r) * r ^ 2 - α = 4 * r ^ 3 - α by ring, hr3]
  exact (proximalMap_reciprocalFun_eq_iff hα (reciprocalThreshold α) r).2 ⟨hr_pos, hcubic⟩

/-- Explicit trigonometric formula for `TauCeti.proximalMap (reciprocalFun α) 1 y` in the regime
`y < reciprocalThreshold α` (Proposition `p:alpha/x`, part (iii)). -/
theorem proximalMap_reciprocalFun_of_lt_threshold {α y : ℝ} (hα : 0 < α)
    (hy : y < reciprocalThreshold α) :
    TauCeti.proximalMap (reciprocalFun α) 1 y =
      (y / 3) * (1 - 2 * Real.cos ((1 / 3) * Real.arccos (((y / 3) ^ 3 + α / 2) /
        (-(y / 3) ^ 3)))) := by
  set u : ℝ := -(y / 3)
  have hy_neg : y < 0 := lt_trans hy (reciprocalThreshold_lt_zero hα)
  have hu_pos : 0 < u := by simp only [u]; linarith
  have hadd_neg : α / 4 + (y / 3) ^ 3 < 0 := add_cube_neg_iff_lt_threshold.2 hy
  have hu3_eq : -(y / 3) ^ 3 = u ^ 3 := by simp only [u]; ring
  have hu3_gt : α / 4 < u ^ 3 := by linarith
  have hu3_pos : 0 < u ^ 3 := pow_pos hu_pos 3
  set ξ : ℝ := ((y / 3) ^ 3 + α / 2) / (-(y / 3) ^ 3)
  have hξ_eq : ξ = (-u ^ 3 + α / 2) / u ^ 3 := by
    simp only [ξ, u]
    ring
  have hξ_gt : -1 < ξ := by
    rw [hξ_eq, lt_div_iff₀ hu3_pos]
    linarith
  have hξ_lt : ξ < 1 := by
    rw [hξ_eq, div_lt_one hu3_pos]
    linarith
  set θ : ℝ := Real.arccos ξ
  have hθ_pos : 0 < θ := Real.arccos_pos.2 hξ_lt
  have hθ_lt : θ < π := Real.arccos_lt_pi.2 hξ_gt
  have hcos_θ : Real.cos θ = ξ := Real.cos_arccos hξ_gt.le hξ_lt.le
  set φ : ℝ := (1 / 3) * θ
  have hφ_pos : 0 < φ := by positivity
  have hφ_lt : φ < π / 3 := by simp only [φ]; linarith
  have hcos_gt_half : (1 / 2 : ℝ) < Real.cos φ := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨hφ_pos.le, hφ_lt.le.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hφ_lt
  set c : ℝ := Real.cos φ
  set x : ℝ := (y / 3) * (1 - 2 * c)
  have hx_eq : x = u * (2 * c - 1) := by
    simp only [x, u]
    ring
  have hx_pos : 0 < x := by
    rw [hx_eq]
    exact mul_pos hu_pos (by linarith)
  have htriple : 4 * c ^ 3 - 3 * c = ξ := by
    have h3 : 3 * φ = θ := by simp only [φ]; ring
    rw [← hcos_θ, ← h3, Real.cos_three_mul]
  have hξ_add_one : ξ + 1 = (α / 2) / u ^ 3 := by
    rw [hξ_eq]
    field_simp [hu3_pos.ne']
    ring
  have hy_eq : y = -3 * u := by simp only [u]; ring
  have hcubic : x ^ 3 - y * x ^ 2 - α = 0 := by
    calc
      x ^ 3 - y * x ^ 2 - α
          = (u * (2 * c - 1)) ^ 3 - (-3 * u) * (u * (2 * c - 1)) ^ 2 - α := by rw [hx_eq, hy_eq]
      _ = 2 * u ^ 3 * (4 * c ^ 3 - 3 * c + 1) - α := by ring
      _ = 2 * u ^ 3 * (ξ + 1) - α := by rw [htriple]
      _ = 2 * u ^ 3 * ((α / 2) / u ^ 3) - α := by rw [hξ_add_one]
      _ = 0 := by field_simp [hu3_pos.ne']; ring
  exact (proximalMap_reciprocalFun_eq_iff hα y x).2 ⟨hx_pos, hcubic⟩

end ProximalMap

/-! ### Concrete evaluation witnesses -/

section Witnesses

/-- Concrete evaluation witness for the Fenchel conjugate of `reciprocalFun 4` at `y = -1`. -/
theorem fenchelConjugate_reciprocalFun_four_neg_one :
    TauCeti.fenchelConjugate (innerₗ ℝ) (reciprocalFun 4) (-1) = ((-4 : ℝ) : EReal) := by
  rw [fenchelConjugate_reciprocalFun_of_nonpos (by norm_num : (0 : ℝ) < 4) (by norm_num)]
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [hsqrt4]

/-- Concrete evaluation witness for the Fenchel conjugate of `reciprocalFun 4` at `y = 1`. -/
theorem fenchelConjugate_reciprocalFun_four_one :
    TauCeti.fenchelConjugate (innerₗ ℝ) (reciprocalFun 4) 1 = ⊤ :=
  fenchelConjugate_reciprocalFun_of_pos (by norm_num : (0 : ℝ) < 4) (by norm_num)

/-- Concrete evaluation witness (`α = 1`, `y = 0`) in regime (i) `reciprocalThreshold α < y`:
`TauCeti.proximalMap (reciprocalFun 1) 1 0 = 1`. -/
theorem proximalMap_reciprocalFun_one_zero :
    reciprocalThreshold 1 < 0 ∧ TauCeti.proximalMap (reciprocalFun 1) 1 0 = 1 := by
  refine ⟨reciprocalThreshold_lt_zero (by norm_num), ?_⟩
  exact (proximalMap_reciprocalFun_eq_iff (by norm_num : (0 : ℝ) < 1) 0 1).2
    ⟨by norm_num, by norm_num⟩

/-- Concrete evaluation witness (`α = 4`, `y = 1`) in regime (i) `reciprocalThreshold α < y`:
`reciprocalThreshold 4 = -3 < 1` and `TauCeti.proximalMap (reciprocalFun 4) 1 1 = 2`, matching
the Cardano formula at `(α, y) = (4, 1)`. -/
theorem proximalMap_reciprocalFun_four_one :
    reciprocalThreshold 4 = -3 ∧ reciprocalThreshold 4 < 1 ∧
      TauCeti.proximalMap (reciprocalFun 4) 1 1 = 2 ∧
      (1 : ℝ) / 3 +
        Real.signedCbrt (4 / 2 + ((1 : ℝ) / 3) ^ 3 + √(4 * (4 / 4 + ((1 : ℝ) / 3) ^ 3))) +
        Real.signedCbrt (4 / 2 + ((1 : ℝ) / 3) ^ 3 - √(4 * (4 / 4 + ((1 : ℝ) / 3) ^ 3))) = 2 := by
  have hthresh : reciprocalThreshold 4 = -3 := by
    rw [reciprocalThreshold_def]
    norm_num
  have hgt : reciprocalThreshold 4 < 1 := by linarith
  have hprox : TauCeti.proximalMap (reciprocalFun 4) 1 1 = 2 :=
    (proximalMap_reciprocalFun_eq_iff (by norm_num : (0 : ℝ) < 4) 1 2).2
      ⟨by norm_num, by norm_num⟩
  have hform := proximalMap_reciprocalFun_of_threshold_lt (by norm_num : (0 : ℝ) < 4) hgt
  refine ⟨hthresh, hgt, hprox, ?_⟩
  rw [← hform, hprox]

/-- Concrete evaluation witness (`α = 4`, `y = -3`) in regime (ii) `y = reciprocalThreshold α`:
`reciprocalThreshold 4 = -3`, `TauCeti.proximalMap (reciprocalFun 4) 1 (-3) = 1`, and
`(4 : ℝ) ^ ((1 : ℝ) / 3) / (4 : ℝ) ^ ((1 : ℝ) / 3) = 1`. -/
theorem proximalMap_reciprocalFun_four_neg_three :
    reciprocalThreshold 4 = -3 ∧ TauCeti.proximalMap (reciprocalFun 4) 1 (-3) = 1 ∧
      (4 : ℝ) ^ ((1 : ℝ) / 3) / (4 : ℝ) ^ ((1 : ℝ) / 3) = 1 := by
  have hthresh : reciprocalThreshold 4 = -3 := by
    rw [reciprocalThreshold_def]
    norm_num
  have hprox : TauCeti.proximalMap (reciprocalFun 4) 1 (-3) = 1 :=
    (proximalMap_reciprocalFun_eq_iff (by norm_num : (0 : ℝ) < 4) (-3) 1).2
      ⟨by norm_num, by norm_num⟩
  have hform := proximalMap_reciprocalFun_at_threshold (by norm_num : (0 : ℝ) < 4)
  rw [hthresh, hprox] at hform
  exact ⟨hthresh, hprox, hform.symm⟩

/-- Concrete rational evaluation witness (`α = 32`, `y = -31`) in regime (iii)
`y < reciprocalThreshold α`: `reciprocalThreshold 32 = -6 > -31` and
`TauCeti.proximalMap (reciprocalFun 32) 1 (-31) = 1`. -/
theorem proximalMap_reciprocalFun_thirtytwo_neg_thirtyone :
    reciprocalThreshold 32 = -6 ∧ (-31 : ℝ) < reciprocalThreshold 32 ∧
      TauCeti.proximalMap (reciprocalFun 32) 1 (-31) = 1 := by
  have hthresh : reciprocalThreshold 32 = -6 := by
    rw [reciprocalThreshold_def, show (32 : ℝ) / 4 = 2 ^ 3 by norm_num, Real.signedCbrt_cube]
    norm_num
  refine ⟨hthresh, by linarith, ?_⟩
  exact (proximalMap_reciprocalFun_eq_iff (by norm_num : (0 : ℝ) < 32) (-31) 1).2
    ⟨by norm_num, by norm_num⟩

/-- Concrete trigonometric evaluation witness (`α = 2`, `y = -3`) in regime (iii)
`y < reciprocalThreshold α`: `-3 < reciprocalThreshold 2` and
`TauCeti.proximalMap (reciprocalFun 2) 1 (-3) = √3 - 1`. -/
theorem proximalMap_reciprocalFun_two_neg_three :
    (-3 : ℝ) < reciprocalThreshold 2 ∧
      TauCeti.proximalMap (reciprocalFun 2) 1 (-3) = √3 - 1 := by
  have hthresh : (-3 : ℝ) < reciprocalThreshold 2 := by
    rw [reciprocalThreshold_def]
    have hlt : Real.signedCbrt (2 / 4) < Real.signedCbrt 1 :=
      Real.strictMono_signedCbrt (by norm_num)
    rw [Real.signedCbrt_one] at hlt
    linarith
  refine ⟨hthresh, ?_⟩
  rw [proximalMap_reciprocalFun_of_lt_threshold (by norm_num : (0 : ℝ) < 2) hthresh]
  have harg : (((-3 : ℝ) / 3) ^ 3 + (2 : ℝ) / 2) / (-((-3 : ℝ) / 3) ^ 3) = 0 := by norm_num
  rw [harg, Real.arccos_zero, show (1 / 3 : ℝ) * (π / 2) = π / 6 by ring, Real.cos_pi_div_six]
  ring

end Witnesses

end Papers.arxiv_2302_10731

end
