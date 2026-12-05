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
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Convex Analysis of the General Quartic

This module formalizes Section 4 ("Convex Analysis of the general quartic") of Bauschke, Lal,
and Wang, *Real roots of real cubics and optimization* (`arXiv:2302.10731v1`, staged `230220.tex`,
lines 1216–1558).

For a general real quartic `h(x) = α x⁴ + β x³ + γ x² + δ x + ε` with `α ≠ 0`, we establish:
1. The exact convexity characterization `ConvexOn ℝ Set.univ h ↔ 0 < α ∧ 3 * β ^ 2 ≤ 8 * α * γ`,
   together with epigraph convexity, lower semicontinuity, and properness of its `EReal` coercion.
2. The closed-form Fenchel conjugate `h⋆(y)` via Cardano's formula (`Real.signedCbrt`), together
   with a counterexample refuting the printed square exponent `(p / 3) ^ 2` in the source
   preprint's proposition statement and the repaired cubic-exponent theorem.
3. The closed-form proximal operator `prox_h(y)` via Cardano's formula.
4. Explicit simplifications for `h(x) = x⁴ + x³ + x² + x + 1` (documenting and refuting the
   printed `(5 / 4) ^ 3` term in `h⋆` and proving the repaired `(5 / 12) ^ 3` formula alongside
   `prox_h`) and for `h(x) = α x⁴` (`α > 0`), proving
   `h⋆(y) = 3 / (4 * (4 * α) ^ (1 / 3)) * |y| ^ (4 / 3)` (bridged to `(y ^ (1 / 3)) ^ 4` via
   `Real.signedCbrt`) and `prox_h(y)`.

## Main declarations

* `Papers.arxiv_2302_10731.quartic`, `Papers.arxiv_2302_10731.quarticEReal`,
  `Papers.arxiv_2302_10731.hasDerivAt_quartic`, `Papers.arxiv_2302_10731.deriv2_quartic`,
  `Papers.arxiv_2302_10731.continuous_quartic`,
  `Papers.arxiv_2302_10731.continuous_quarticEReal`: general real quartic polynomial, its `EReal`
  coercion, and calculus/continuity API.
* `Papers.arxiv_2302_10731.convexOn_quartic_iff`,
  `Papers.arxiv_2302_10731.convex_epigraph_quarticEReal`,
  `Papers.arxiv_2302_10731.lowerSemicontinuous_quarticEReal`,
  `Papers.arxiv_2302_10731.isProper_quarticEReal`: convexity characterization and variational
  regularity.
* `Papers.arxiv_2302_10731.quarticFenchelP`, `Papers.arxiv_2302_10731.quarticFenchelQ`,
  `Papers.arxiv_2302_10731.quarticFenchelPrintedDelta`,
  `Papers.arxiv_2302_10731.quarticFenchelDelta`,
  `Papers.arxiv_2302_10731.quarticFenchelPrinted_counterexample`,
  `Papers.arxiv_2302_10731.fenchelConjugate_quarticEReal`: Fenchel conjugate of a convex quartic
  and printed-exponent discrepancy witness.
* `Papers.arxiv_2302_10731.quarticProxP`, `Papers.arxiv_2302_10731.quarticProxQ`,
  `Papers.arxiv_2302_10731.quarticProxDelta`,
  `Papers.arxiv_2302_10731.proximalMap_quarticEReal_one`: proximal mapping of a convex quartic.
* `Papers.arxiv_2302_10731.convexOn_unitQuartic`,
  `Papers.arxiv_2302_10731.unitQuarticFenchelPrinted_counterexample`,
  `Papers.arxiv_2302_10731.fenchelConjugate_unitQuarticEReal`,
  `Papers.arxiv_2302_10731.proximalMap_unitQuarticEReal_one`: worked example
  `x⁴ + x³ + x² + x + 1`.
* `Papers.arxiv_2302_10731.convexOn_quarticMonomial`,
  `Papers.arxiv_2302_10731.signedCbrt_pow_four_eq_abs_rpow`,
  `Papers.arxiv_2302_10731.fenchelConjugate_quarticMonomialEReal`,
  `Papers.arxiv_2302_10731.proximalMap_quarticMonomialEReal_one`: worked example `α x⁴` (`α > 0`).

## Source correspondence

Read against `230220.tex` (`arXiv:2302.10731v1`, Section 4, lines 1216–1558):

* `\label{e:genquartic}` (lines 1221–1225): `quartic`, `quarticEReal`.
* `\label{p:convexquartic}`, `\label{e:221214a}` (lines 1228–1257): `convexOn_quartic_iff`,
  `convex_epigraph_quarticEReal`, `lowerSemicontinuous_quarticEReal`, `isProper_quarticEReal`.
* `\label{p:Fenchelquartic}`, `\label{e:theo1}` (lines 1259–1331): `quarticFenchelP`,
  `quarticFenchelQ`, `quarticFenchelPrintedDelta`, `quarticFenchelDelta`,
  `quarticFenchelPrinted_counterexample`, `quarticFenchelP_nonneg`, `quarticFenchelDelta_nonneg`,
  `fenchelConjugate_quarticEReal`.
* `\label{p:proxquartic}`, `\label{e:proxquarticpq}` (lines 1335–1388):
  `quarticProxP`, `quarticProxQ`, `quarticProxDelta`, `quarticProxP_ge_inv_four_mul`,
  `quarticProxP_pos`, `quarticProxDelta_pos`, `proximalMap_quarticEReal_one`.
* `\label{ex:geoquart}`, `\label{e:221215b}` (lines 1392–1462):
  `convexOn_unitQuartic`, `unitQuarticFenchelPrinted_counterexample`,
  `fenchelConjugate_unitQuarticEReal`, `proximalMap_unitQuarticEReal_one`.
* Unlabeled `α x⁴` example, `\label{e:221215a}` (lines 1479–1549):
  `convexOn_quarticMonomial`, `signedCbrt_pow_four_eq_abs_rpow`,
  `fenchelConjugate_quarticMonomialEReal`, `proximalMap_quarticMonomialEReal_one`.

## Formalization Notes

1. In `\label{p:Fenchelquartic}` (`230220.tex:1270`), the printed formula defines
   `Δ := (p / 3) ^ 2 + (q / 2) ^ 2` with exponent `2` on `p / 3`, whereas the proof
   (`230220.tex:1325`) uses `Δ := (p / 3) ^ 3 + (q / 2) ^ 2`. For `α = 1, β = 0, γ = 2, δ = 0,
   ε = 0, y = 8`, `quarticFenchelPrinted_counterexample` proves that the true conjugate is `5`
   while the printed-exponent expression yields a value strictly less than `5`.
   `fenchelConjugate_quarticEReal` formalizes the repaired formula with `(p / 3) ^ 3`.
2. In `\label{ex:geoquart}` (`\label{e:221220b}`, `230220.tex:1406,1408,1429,1435,1440`), the
   step computing `Δ = (p / 3) ^ 3 + (q / 2) ^ 2` from `p = 5 / 16` omits the division of `p` by
   `3`, giving `5 ^ 3 / 16 ^ 3 = (5 / 4) ^ 3 / 64` instead of `(5 / 16 / 3) ^ 3 = (5 / 12) ^ 3 /
   64`. At `y = 13 / 8`, `unitQuarticFenchelPrinted_counterexample` proves that the printed
   `(5 / 4) ^ 3` expression produces a strictly smaller value than the true Fenchel conjugate,
   and `fenchelConjugate_unitQuarticEReal` proves the repaired formula with `(5 / 12) ^ 3`.
-/

@[expose] public section

namespace Papers.arxiv_2302_10731

open Set

/-! ### General quartic polynomial and calculus API -/

section QuarticDef

/-- The general real quartic function `x ↦ α * x ^ 4 + β * x ^ 3 + γ * x ^ 2 + δ * x + ε`. -/
def quartic (α β γ δ ε x : ℝ) : ℝ :=
  α * x ^ 4 + β * x ^ 3 + γ * x ^ 2 + δ * x + ε

/-- Definitional expansion of `quartic` as a function of `x`. -/
theorem quartic_def (α β γ δ ε : ℝ) :
    quartic α β γ δ ε = fun x ↦ α * x ^ 4 + β * x ^ 3 + γ * x ^ 2 + δ * x + ε := rfl

@[simp, grind =]
theorem quartic_apply (α β γ δ ε x : ℝ) :
    quartic α β γ δ ε x = α * x ^ 4 + β * x ^ 3 + γ * x ^ 2 + δ * x + ε := rfl

/-- The `EReal`-valued coercion of the general real quartic `quartic α β γ δ ε`. -/
def quarticEReal (α β γ δ ε x : ℝ) : EReal :=
  (quartic α β γ δ ε x : EReal)

/-- Definitional expansion of `quarticEReal` as a function of `x`. -/
theorem quarticEReal_def (α β γ δ ε : ℝ) :
    quarticEReal α β γ δ ε = fun x ↦ (quartic α β γ δ ε x : EReal) := rfl

@[simp, grind =]
theorem quarticEReal_apply (α β γ δ ε x : ℝ) :
    quarticEReal α β γ δ ε x = (quartic α β γ δ ε x : EReal) := rfl

/-- Continuity of `quartic α β γ δ ε` on `ℝ`. -/
theorem continuous_quartic (α β γ δ ε : ℝ) : Continuous (quartic α β γ δ ε) := by
  rw [quartic_def]
  fun_prop

/-- Continuity of `quarticEReal α β γ δ ε` as a map `ℝ → EReal`. -/
theorem continuous_quarticEReal (α β γ δ ε : ℝ) : Continuous (quarticEReal α β γ δ ε) :=
  continuous_coe_real_ereal.comp (continuous_quartic α β γ δ ε)

/-- First derivative `h'(x) = 4 * α * x ^ 3 + 3 * β * x ^ 2 + 2 * γ * x + δ` of `quartic`. -/
theorem hasDerivAt_quartic (α β γ δ ε x : ℝ) :
    HasDerivAt (quartic α β γ δ ε) (4 * α * x ^ 3 + 3 * β * x ^ 2 + 2 * γ * x + δ) x := by
  rw [quartic_def]
  have h4 : HasDerivAt (fun t : ℝ ↦ α * t ^ 4) (α * (4 * x ^ 3)) x := by
    simpa using (hasDerivAt_pow 4 x).const_mul α
  have h3 : HasDerivAt (fun t : ℝ ↦ β * t ^ 3) (β * (3 * x ^ 2)) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul β
  have h2 : HasDerivAt (fun t : ℝ ↦ γ * t ^ 2) (γ * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul γ
  have h1 : HasDerivAt (fun t : ℝ ↦ δ * t) δ x := by
    simpa using (hasDerivAt_id x).const_mul δ
  have hsum := (((h4.add h3).add h2).add h1).add (hasDerivAt_const x ε)
  refine hsum.congr_deriv ?_
  ring

/-- Global differentiability of `quartic α β γ δ ε` on `ℝ`. -/
theorem differentiable_quartic (α β γ δ ε : ℝ) : Differentiable ℝ (quartic α β γ δ ε) :=
  fun x ↦ (hasDerivAt_quartic α β γ δ ε x).differentiableAt

/-- Explicit derivative formula for `quartic α β γ δ ε`. -/
theorem deriv_quartic (α β γ δ ε x : ℝ) :
    deriv (quartic α β γ δ ε) x = 4 * α * x ^ 3 + 3 * β * x ^ 2 + 2 * γ * x + δ :=
  (hasDerivAt_quartic α β γ δ ε x).deriv

/-- Derivative of `deriv (quartic α β γ δ ε)` at `x`, equal to
`12 * α * x ^ 2 + 6 * β * x + 2 * γ`. -/
theorem hasDerivAt_deriv_quartic (α β γ δ ε x : ℝ) :
    HasDerivAt (deriv (quartic α β γ δ ε)) (12 * α * x ^ 2 + 6 * β * x + 2 * γ) x := by
  have hfun : deriv (quartic α β γ δ ε) =
      fun t : ℝ ↦ 4 * α * t ^ 3 + 3 * β * t ^ 2 + 2 * γ * t + δ :=
    funext (deriv_quartic α β γ δ ε)
  rw [hfun]
  have h3 : HasDerivAt (fun t : ℝ ↦ 4 * α * t ^ 3) (4 * α * (3 * x ^ 2)) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul (4 * α)
  have h2 : HasDerivAt (fun t : ℝ ↦ 3 * β * t ^ 2) (3 * β * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (3 * β)
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * γ * t) (2 * γ) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * γ)
  refine (((h3.add h2).add h1).add (hasDerivAt_const x δ)).congr_deriv ?_
  ring

/-- Global differentiability of `deriv (quartic α β γ δ ε)` on `ℝ`. -/
theorem differentiable_deriv_quartic (α β γ δ ε : ℝ) :
    Differentiable ℝ (deriv (quartic α β γ δ ε)) :=
  fun x ↦ (hasDerivAt_deriv_quartic α β γ δ ε x).differentiableAt

/-- Explicit second derivative formula `h''(x) = 12 * α * x ^ 2 + 6 * β * x + 2 * γ` for
`quartic α β γ δ ε`. -/
theorem deriv2_quartic (α β γ δ ε x : ℝ) :
    deriv^[2] (quartic α β γ δ ε) x = 12 * α * x ^ 2 + 6 * β * x + 2 * γ := by
  change deriv (deriv (quartic α β γ δ ε)) x = _
  exact (hasDerivAt_deriv_quartic α β γ δ ε x).deriv

end QuarticDef

/-! ### Convexity characterization (`p:convexquartic`) -/

section Convexity

/-- Sufficiency of `0 < α` and `3 * β ^ 2 ≤ 8 * α * γ` for convexity of `quartic α β γ δ ε` on
`ℝ`. -/
theorem convexOn_quartic_of_pos {α : ℝ} (hα : 0 < α) {β γ : ℝ}
    (hdisc : 3 * β ^ 2 ≤ 8 * α * γ) (δ ε : ℝ) :
    ConvexOn ℝ Set.univ (quartic α β γ δ ε) := by
  refine convexOn_univ_of_deriv2_nonneg (differentiable_quartic α β γ δ ε)
    (differentiable_deriv_quartic α β γ δ ε) fun x ↦ ?_
  rw [deriv2_quartic]
  have hmul : 0 ≤ 4 * α * (12 * α * x ^ 2 + 6 * β * x + 2 * γ) := by
    have hid : 4 * α * (12 * α * x ^ 2 + 6 * β * x + 2 * γ) =
        3 * (4 * α * x + β) ^ 2 + (8 * α * γ - 3 * β ^ 2) := by ring
    rw [hid]
    have hsq : 0 ≤ 3 * (4 * α * x + β) ^ 2 := by positivity
    linarith
  exact nonneg_of_mul_nonneg_right hmul (by positivity)

private lemma quartic_midpoint_excess (α β γ δ ε x t : ℝ) :
    quartic α β γ δ ε (x + t) + quartic α β γ δ ε (x - t) - 2 * quartic α β γ δ ε x =
      t ^ 2 * (12 * α * x ^ 2 + 6 * β * x + 2 * γ + 2 * α * t ^ 2) := by
  simp only [quartic_apply]
  ring

/-- Characterization of convexity of a general quartic (`α ≠ 0`):
`quartic α β γ δ ε` is convex on `ℝ` if and only if `0 < α` and `3 * β ^ 2 ≤ 8 * α * γ`. -/
theorem convexOn_quartic_iff {α : ℝ} (hα : α ≠ 0) (β γ δ ε : ℝ) :
    ConvexOn ℝ Set.univ (quartic α β γ δ ε) ↔ 0 < α ∧ 3 * β ^ 2 ≤ 8 * α * γ := by
  refine ⟨fun hconv ↦ ?_, fun ⟨hpos, hdisc⟩ ↦ convexOn_quartic_of_pos hpos hdisc δ ε⟩
  have hexcess : ∀ x t : ℝ, t ≠ 0 →
      0 ≤ 12 * α * x ^ 2 + 6 * β * x + 2 * γ + 2 * α * t ^ 2 := by
    intro x t ht
    have hmid := hconv.2 (mem_univ (x + t)) (mem_univ (x - t))
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have hxmid : 2⁻¹ * (x + t) + 2⁻¹ * (x - t) = x := by ring
    rw [hxmid] at hmid
    have hnonneg : 0 ≤ t ^ 2 * (12 * α * x ^ 2 + 6 * β * x + 2 * γ + 2 * α * t ^ 2) := by
      rw [← quartic_midpoint_excess α β γ δ ε x t]
      linarith
    exact nonneg_of_mul_nonneg_right hnonneg (sq_pos_of_ne_zero ht)
  have hpos : 0 < α := by
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · exfalso
      set t : ℝ := √(|γ / α| + 1)
      have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
      have ht_sq : t ^ 2 = |γ / α| + 1 := Real.sq_sqrt (by positivity)
      have h0 := hexcess 0 t ht_pos.ne'
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
        zero_add] at h0
      have h1 : -(γ / α) < t ^ 2 := by
        have hneg_le : -(γ / α) ≤ |γ / α| := neg_le_abs _
        linarith
      have hneg_prod : 0 < (-α) * (t ^ 2 + γ / α) :=
        mul_pos (neg_pos.2 hneg) (by linarith)
      have hrewrite : 2 * γ + 2 * α * t ^ 2 = -(2 * ((-α) * (t ^ 2 + γ / α))) := by
        field_simp [hα]
        ring
      linarith
    · exact hpos
  refine ⟨hpos, ?_⟩
  by_contra hlt
  push Not at hlt
  set c : ℝ := (3 * β ^ 2 - 8 * α * γ) / (4 * α)
  have hc : 0 < c := div_pos (sub_pos.2 hlt) (by positivity)
  set t : ℝ := √(c / (4 * α))
  have ht_pos : 0 < t := Real.sqrt_pos.2 (div_pos hc (by positivity))
  have ht_sq : t ^ 2 = c / (4 * α) := Real.sq_sqrt (div_nonneg hc.le (by positivity))
  have hval := hexcess (-β / (4 * α)) t ht_pos.ne'
  have hquad : 12 * α * (-β / (4 * α)) ^ 2 + 6 * β * (-β / (4 * α)) + 2 * γ = -c := by
    simp only [c]
    field_simp [hpos.ne']
    ring
  have hterm : 2 * α * t ^ 2 = c / 2 := by
    rw [ht_sq]
    field_simp [hpos.ne']
    ring
  linarith

/-- Convexity of the real epigraph `{p : ℝ × ℝ | quarticEReal α β γ δ ε p.1 ≤ (p.2 : EReal)}` when
`0 < α` and `3 * β ^ 2 ≤ 8 * α * γ`. -/
theorem convex_epigraph_quarticEReal {α : ℝ} (hα : 0 < α) {β γ : ℝ}
    (hdisc : 3 * β ^ 2 ≤ 8 * α * γ) (δ ε : ℝ) :
    Convex ℝ {p : ℝ × ℝ | quarticEReal α β γ δ ε p.1 ≤ (p.2 : EReal)} := by
  have heq : {p : ℝ × ℝ | quarticEReal α β γ δ ε p.1 ≤ (p.2 : EReal)} =
      {p : ℝ × ℝ | p.1 ∈ Set.univ ∧ quartic α β γ δ ε p.1 ≤ p.2} := by
    ext p
    simp only [Set.mem_ofPred_eq, quarticEReal_apply, EReal.coe_le_coe_iff, Set.mem_univ,
      true_and]
  rw [heq]
  exact (convexOn_quartic_of_pos hα hdisc δ ε).convex_epigraph

/-- Lower semicontinuity of `quarticEReal α β γ δ ε`. -/
theorem lowerSemicontinuous_quarticEReal (α β γ δ ε : ℝ) :
    LowerSemicontinuous (quarticEReal α β γ δ ε) :=
  (continuous_quarticEReal α β γ δ ε).lowerSemicontinuous

/-- Properness of `quarticEReal α β γ δ ε`. -/
theorem isProper_quarticEReal (α β γ δ ε : ℝ) : TauCeti.IsProper (quarticEReal α β γ δ ε) := by
  rw [quarticEReal_def]
  exact TauCeti.isProper_coe (quartic α β γ δ ε)

end Convexity

/-! ### Algebraic bridge to depressed cubics and subdifferentials -/

section SubdifferentialBridge

private lemma quartic_sub_tangent_identity (α β γ δ ε x x' : ℝ) :
    8 * α * (quartic α β γ δ ε x' - quartic α β γ δ ε x -
        (4 * α * x ^ 3 + 3 * β * x ^ 2 + 2 * γ * x + δ) * (x' - x)) =
      (x' - x) ^ 2 *
        (2 * (2 * α * (x' - x) + 4 * α * x + β) ^ 2 + (4 * α * x + β) ^ 2 +
          (8 * α * γ - 3 * β ^ 2)) := by
  simp only [quartic_apply]
  ring

private lemma mem_subdifferential_quarticEReal_of_deriv_eq {α : ℝ} (hα : 0 < α) {β γ : ℝ}
    (hdisc : 3 * β ^ 2 ≤ 8 * α * γ) (δ ε x y : ℝ)
    (hderiv : 4 * α * x ^ 3 + 3 * β * x ^ 2 + 2 * γ * x + δ = y) :
    y ∈ TauCeti.subdifferential (innerₗ ℝ) (quarticEReal α β γ δ ε) x := by
  rw [quarticEReal_def, TauCeti.mem_subdifferential_coe_iff]
  intro x'
  rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  have hid := quartic_sub_tangent_identity α β γ δ ε x x'
  rw [hderiv] at hid
  have hnonneg : 0 ≤ 8 * α * (quartic α β γ δ ε x' - quartic α β γ δ ε x - y * (x' - x)) := by
    rw [hid]
    have h8 : 0 ≤ 8 * α * γ - 3 * β ^ 2 := sub_nonneg.2 hdisc
    have hsq1 : 0 ≤ (x' - x) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ 2 * (2 * α * (x' - x) + 4 * α * x + β) ^ 2 := by positivity
    have hsq3 : 0 ≤ (4 * α * x + β) ^ 2 := sq_nonneg _
    exact mul_nonneg hsq1 (by linarith)
  have hsub := nonneg_of_mul_nonneg_right hnonneg (by positivity)
  linarith

end SubdifferentialBridge

/-! ### Fenchel conjugate of the general convex quartic (`p:Fenchelquartic`) -/

section FenchelConjugate

/-- Depressed-cubic linear coefficient `p = (8 * α * γ - 3 * β ^ 2) / (16 * α ^ 2)` appearing in
the Fenchel conjugate of a convex quartic. -/
noncomputable def quarticFenchelP (α β γ : ℝ) : ℝ :=
  (8 * α * γ - 3 * β ^ 2) / (16 * α ^ 2)

/-- Definitional expansion of `quarticFenchelP`. -/
theorem quarticFenchelP_def (α β γ : ℝ) :
    quarticFenchelP α β γ = (8 * α * γ - 3 * β ^ 2) / (16 * α ^ 2) := rfl

/-- Depressed-cubic constant term
`q = (8 * α ^ 2 * (δ - y) + β ^ 3 - 4 * α * β * γ) / (32 * α ^ 3)` appearing in the Fenchel
conjugate of a convex quartic. -/
noncomputable def quarticFenchelQ (α β γ δ y : ℝ) : ℝ :=
  (8 * α ^ 2 * (δ - y) + β ^ 3 - 4 * α * β * γ) / (32 * α ^ 3)

/-- Definitional expansion of `quarticFenchelQ`. -/
theorem quarticFenchelQ_def (α β γ δ y : ℝ) :
    quarticFenchelQ α β γ δ y =
      (8 * α ^ 2 * (δ - y) + β ^ 3 - 4 * α * β * γ) / (32 * α ^ 3) := rfl

/-- Printed radicand expression `(p / 3) ^ 2 + (q / 2) ^ 2` with exponent `2` on `p / 3`,
formalizing the printed expression in the source preprint's Fenchel conjugate statement. -/
noncomputable def quarticFenchelPrintedDelta (p q : ℝ) : ℝ :=
  (p / 3) ^ 2 + (q / 2) ^ 2

/-- Definitional expansion of `quarticFenchelPrintedDelta`. -/
theorem quarticFenchelPrintedDelta_def (p q : ℝ) :
    quarticFenchelPrintedDelta p q = (p / 3) ^ 2 + (q / 2) ^ 2 := rfl

/-- Repaired Cardano radicand `(p / 3) ^ 3 + (q / 2) ^ 2` for the Fenchel conjugate of a convex
quartic. -/
noncomputable def quarticFenchelDelta (p q : ℝ) : ℝ :=
  (p / 3) ^ 3 + (q / 2) ^ 2

/-- Definitional expansion of `quarticFenchelDelta`. -/
theorem quarticFenchelDelta_def (p q : ℝ) :
    quarticFenchelDelta p q = (p / 3) ^ 3 + (q / 2) ^ 2 := rfl

/-- Identification of `quarticFenchelDelta p q` with `Real.depressedCubicRadicand p q`. -/
theorem quarticFenchelDelta_eq_depressedCubicRadicand (p q : ℝ) :
    quarticFenchelDelta p q = Real.depressedCubicRadicand p q := by
  rw [quarticFenchelDelta_def, Real.depressedCubicRadicand_def]
  ring

private lemma quarticDeriv_shift_eq_depressedCubic {α : ℝ} (hα : α ≠ 0) (β γ δ y z : ℝ) :
    4 * α * (-β / (4 * α) + z) ^ 3 + 3 * β * (-β / (4 * α) + z) ^ 2 +
        2 * γ * (-β / (4 * α) + z) + δ - y =
      4 * α * Real.depressedCubic (quarticFenchelP α β γ) (quarticFenchelQ α β γ δ y) z := by
  rw [Real.depressedCubic_def, quarticFenchelP_def, quarticFenchelQ_def]
  field_simp [hα]
  ring

/-- Nonnegativity of `quarticFenchelP α β γ` under the quartic convexity hypothesis
`3 * β ^ 2 ≤ 8 * α * γ`. -/
theorem quarticFenchelP_nonneg {α : ℝ} (β γ : ℝ) (hdisc : 3 * β ^ 2 ≤ 8 * α * γ) :
    0 ≤ quarticFenchelP α β γ := by
  rw [quarticFenchelP_def]
  exact div_nonneg (sub_nonneg.2 hdisc) (by positivity)

/-- Nonnegativity of the repaired Cardano radicand `quarticFenchelDelta p q` under `0 < α` and
`3 * β ^ 2 ≤ 8 * α * γ`. -/
theorem quarticFenchelDelta_nonneg {α : ℝ} (hα : 0 < α) {β γ : ℝ}
    (hdisc : 3 * β ^ 2 ≤ 8 * α * γ) (δ y : ℝ) :
    0 ≤ quarticFenchelDelta (quarticFenchelP α β γ) (quarticFenchelQ α β γ δ y) := by
  rw [quarticFenchelDelta_def]
  have hp : 0 ≤ quarticFenchelP α β γ := by
    rw [quarticFenchelP_def]
    exact div_nonneg (sub_nonneg.2 hdisc) (mul_pos (by norm_num) (sq_pos_of_pos hα)).le
  positivity

/-- **Fenchel conjugate of a convex general quartic** (repaired formula with `(p / 3) ^ 3`):
under `0 < α` and `3 * β ^ 2 ≤ 8 * α * γ`,
`h⋆(y) = y * x_y - h(x_y)` where
`x_y = -β / (4 * α) + Real.signedCbrt (-q / 2 + √Δ) + Real.signedCbrt (-q / 2 - √Δ)`. -/
theorem fenchelConjugate_quarticEReal {α : ℝ} (hα : 0 < α) {β γ : ℝ}
    (hdisc : 3 * β ^ 2 ≤ 8 * α * γ) (δ ε y : ℝ) :
    let p := quarticFenchelP α β γ
    let q := quarticFenchelQ α β γ δ y
    let Δ := quarticFenchelDelta p q
    let x := -β / (4 * α) + Real.signedCbrt (-q / 2 + √Δ) + Real.signedCbrt (-q / 2 - √Δ)
    TauCeti.fenchelConjugate (innerₗ ℝ) (quarticEReal α β γ δ ε) y =
      ((y * x - quartic α β γ δ ε x : ℝ) : EReal) := by
  intro p q Δ x
  have hx_cardano : x = -β / (4 * α) + Real.cardanoRoot p q := by
    simp only [x, Δ, quarticFenchelDelta_eq_depressedCubicRadicand, Real.cardanoRoot_def]
    ring
  have hp_nonneg : 0 ≤ p := quarticFenchelP_nonneg β γ hdisc
  have hcubic : Real.depressedCubic p q (Real.cardanoRoot p q) = 0 :=
    (Real.depressedCubic_eq_zero_iff_eq_cardanoRoot hp_nonneg q _).2 rfl
  have hderiv : 4 * α * x ^ 3 + 3 * β * x ^ 2 + 2 * γ * x + δ = y := by
    have hshift := quarticDeriv_shift_eq_depressedCubic hα.ne' β γ δ y (Real.cardanoRoot p q)
    rw [← hx_cardano, hcubic, mul_zero] at hshift
    linarith
  have hsub := mem_subdifferential_quarticEReal_of_deriv_eq hα hdisc δ ε x y hderiv
  rw [TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ ℝ) hsub,
    innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, quarticEReal_apply, ← EReal.coe_sub]

/-- Counterexample refuting the printed exponent `(p / 3) ^ 2` in `quarticFenchelPrintedDelta`:
for `α = 1, β = 0, γ = 2, δ = 0, ε = 0, y = 8`, the true Fenchel conjugate is `5`, whereas
evaluating `y * x_printed - h(x_printed)` at the printed-exponent expression `x_printed` yields a
value strictly less than `5`. -/
theorem quarticFenchelPrinted_counterexample :
    let p := quarticFenchelP 1 0 2
    let q := quarticFenchelQ 1 0 2 0 8
    let Δ_printed := quarticFenchelPrintedDelta p q
    let x_printed := 0 + Real.signedCbrt (-q / 2 + √Δ_printed) +
      Real.signedCbrt (-q / 2 - √Δ_printed)
    TauCeti.fenchelConjugate (innerₗ ℝ) (quarticEReal 1 0 2 0 0) 8 = (5 : EReal) ∧
      ((8 * x_printed - quartic 1 0 2 0 0 x_printed : ℝ) : EReal) < (5 : EReal) := by
  intro p q Δ_printed x_printed
  have hconj_eq : TauCeti.fenchelConjugate (innerₗ ℝ) (quarticEReal 1 0 2 0 0) 8 = (5 : EReal) := by
    have hsub : (8 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (quarticEReal 1 0 2 0 0) 1 :=
      mem_subdifferential_quarticEReal_of_deriv_eq (by norm_num) (by norm_num) 0 0 1 8 (by norm_num)
    rw [TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ ℝ) hsub,
      innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, quarticEReal_apply,
      quartic_apply, ← EReal.coe_sub]
    norm_num
    rfl
  refine ⟨hconj_eq, ?_⟩
  have hp : p = 1 := by simp only [p, quarticFenchelP_def]; norm_num
  have hq : q = -2 := by simp only [q, quarticFenchelQ_def]; norm_num
  have hΔ : Δ_printed = 10 / 9 := by
    simp only [Δ_printed, quarticFenchelPrintedDelta_def, hp, hq]
    norm_num
  set u := Real.signedCbrt (-q / 2 + √Δ_printed)
  set v := Real.signedCbrt (-q / 2 - √Δ_printed)
  have hx_eq : x_printed = u + v := by simp only [x_printed, u, v, zero_add]
  have hu3 : u ^ 3 = 1 + √(10 / 9) := by
    simp only [u, hq, hΔ, Real.signedCbrt_pow_three]
    norm_num
  have hv3 : v ^ 3 = 1 - √(10 / 9) := by
    simp only [v, hq, hΔ, Real.signedCbrt_pow_three]
    norm_num
  have huv3 : (u * v) ^ 3 = -1 / 9 := by
    calc (u * v) ^ 3 = u ^ 3 * v ^ 3 := by ring
      _ = (1 + √(10 / 9)) * (1 - √(10 / 9)) := by rw [hu3, hv3]
      _ = 1 - (√(10 / 9)) ^ 2 := by ring
      _ = 1 - 10 / 9 := by rw [Real.sq_sqrt (by norm_num)]
      _ = -1 / 9 := by norm_num
  have hx_ne : x_printed ≠ 1 := by
    intro hx1
    have huv_sum : u + v = 1 := by linarith
    have hcube : (u + v) ^ 3 = u ^ 3 + v ^ 3 + 3 * (u * v) * (u + v) := by ring
    rw [huv_sum, hu3, hv3] at hcube
    have huv : u * v = -1 / 3 := by linarith
    have huv3' : (u * v) ^ 3 = -1 / 27 := by rw [huv]; norm_num
    linarith
  have hdiff : 5 - (8 * x_printed - quartic 1 0 2 0 0 x_printed) =
      (x_printed - 1) ^ 2 * ((x_printed + 1) ^ 2 + 4) := by
    simp only [quartic_apply]
    ring
  have hpos : 0 < 5 - (8 * x_printed - quartic 1 0 2 0 0 x_printed) := by
    rw [hdiff]
    have h1 : 0 < (x_printed - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hx_ne)
    have h2 : 0 < (x_printed + 1) ^ 2 + 4 := by positivity
    exact mul_pos h1 h2
  rw [show (5 : EReal) = ((5 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff]
  linarith

end FenchelConjugate

/-! ### Proximal mapping of the general convex quartic (`p:proxquartic`) -/

section ProximalMapping

/-- Depressed-cubic linear coefficient `p = (4 * α * (1 + 2 * γ) - 3 * β ^ 2) / (16 * α ^ 2)`
appearing in the proximal mapping of a convex quartic. -/
noncomputable def quarticProxP (α β γ : ℝ) : ℝ :=
  (4 * α * (1 + 2 * γ) - 3 * β ^ 2) / (16 * α ^ 2)

/-- Definitional expansion of `quarticProxP`. -/
theorem quarticProxP_def (α β γ : ℝ) :
    quarticProxP α β γ = (4 * α * (1 + 2 * γ) - 3 * β ^ 2) / (16 * α ^ 2) := rfl

/-- Depressed-cubic constant term
`q = (8 * α ^ 2 * (δ - y) + β ^ 3 - 2 * α * β * (1 + 2 * γ)) / (32 * α ^ 3)` appearing in the
proximal mapping of a convex quartic. -/
noncomputable def quarticProxQ (α β γ δ y : ℝ) : ℝ :=
  (8 * α ^ 2 * (δ - y) + β ^ 3 - 2 * α * β * (1 + 2 * γ)) / (32 * α ^ 3)

/-- Definitional expansion of `quarticProxQ`. -/
theorem quarticProxQ_def (α β γ δ y : ℝ) :
    quarticProxQ α β γ δ y =
      (8 * α ^ 2 * (δ - y) + β ^ 3 - 2 * α * β * (1 + 2 * γ)) / (32 * α ^ 3) := rfl

/-- Cardano radicand `(p / 3) ^ 3 + (q / 2) ^ 2` for the proximal mapping of a convex quartic. -/
noncomputable def quarticProxDelta (p q : ℝ) : ℝ :=
  (p / 3) ^ 3 + (q / 2) ^ 2

/-- Definitional expansion of `quarticProxDelta`. -/
theorem quarticProxDelta_def (p q : ℝ) :
    quarticProxDelta p q = (p / 3) ^ 3 + (q / 2) ^ 2 := rfl

/-- Identification of `quarticProxDelta p q` with `Real.depressedCubicRadicand p q`. -/
theorem quarticProxDelta_eq_depressedCubicRadicand (p q : ℝ) :
    quarticProxDelta p q = Real.depressedCubicRadicand p q := by
  rw [quarticProxDelta_def, Real.depressedCubicRadicand_def]
  ring

private lemma quarticProxP_eq_fenchelP (α β γ : ℝ) :
    quarticProxP α β γ = quarticFenchelP α β (γ + 1 / 2) := by
  rw [quarticProxP_def, quarticFenchelP_def]
  ring

private lemma quarticProxQ_eq_fenchelQ (α β γ δ y : ℝ) :
    quarticProxQ α β γ δ y = quarticFenchelQ α β (γ + 1 / 2) δ y := by
  rw [quarticProxQ_def, quarticFenchelQ_def]
  ring

/-- Lower bound `1 / (4 * α) ≤ quarticProxP α β γ` under `0 < α` and `3 * β ^ 2 ≤ 8 * α * γ`. -/
theorem quarticProxP_ge_inv_four_mul {α : ℝ} (hα : 0 < α) {β γ : ℝ}
    (hdisc : 3 * β ^ 2 ≤ 8 * α * γ) :
    1 / (4 * α) ≤ quarticProxP α β γ := by
  rw [quarticProxP_def]
  have hsplit : (4 * α * (1 + 2 * γ) - 3 * β ^ 2) / (16 * α ^ 2) =
      1 / (4 * α) + (8 * α * γ - 3 * β ^ 2) / (16 * α ^ 2) := by
    field_simp [hα.ne']
    ring
  rw [hsplit]
  have hnonneg : 0 ≤ (8 * α * γ - 3 * β ^ 2) / (16 * α ^ 2) :=
    div_nonneg (sub_nonneg.2 hdisc) (by positivity)
  linarith

/-- Strict positivity `0 < quarticProxP α β γ` under `0 < α` and `3 * β ^ 2 ≤ 8 * α * γ`. -/
theorem quarticProxP_pos {α : ℝ} (hα : 0 < α) {β γ : ℝ} (hdisc : 3 * β ^ 2 ≤ 8 * α * γ) :
    0 < quarticProxP α β γ :=
  lt_of_lt_of_le (by positivity) (quarticProxP_ge_inv_four_mul hα hdisc)

/-- Strict positivity of the proximal Cardano radicand `quarticProxDelta p q` under `0 < α` and
`3 * β ^ 2 ≤ 8 * α * γ`. -/
theorem quarticProxDelta_pos {α : ℝ} (hα : 0 < α) {β γ : ℝ} (hdisc : 3 * β ^ 2 ≤ 8 * α * γ)
    (δ y : ℝ) :
    0 < quarticProxDelta (quarticProxP α β γ) (quarticProxQ α β γ δ y) := by
  rw [quarticProxDelta_def]
  have hp : 0 < quarticProxP α β γ := quarticProxP_pos hα hdisc
  positivity

/-- **Proximal mapping of a convex general quartic**: under `0 < α` and `3 * β ^ 2 ≤ 8 * α * γ`,
`prox_h(y) = -β / (4 * α) + Real.signedCbrt (-q / 2 + √Δ) + Real.signedCbrt (-q / 2 - √Δ)`
with `p = quarticProxP α β γ`, `q = quarticProxQ α β γ δ y`, `Δ = quarticProxDelta p q`. -/
theorem proximalMap_quarticEReal_one {α : ℝ} (hα : 0 < α) {β γ : ℝ}
    (hdisc : 3 * β ^ 2 ≤ 8 * α * γ) (δ ε y : ℝ) :
    let p := quarticProxP α β γ
    let q := quarticProxQ α β γ δ y
    let Δ := quarticProxDelta p q
    TauCeti.proximalMap (quarticEReal α β γ δ ε) 1 y =
      -β / (4 * α) + Real.signedCbrt (-q / 2 + √Δ) + Real.signedCbrt (-q / 2 - √Δ) := by
  intro p q Δ
  set x := -β / (4 * α) + Real.signedCbrt (-q / 2 + √Δ) + Real.signedCbrt (-q / 2 - √Δ)
  have hx_cardano : x = -β / (4 * α) + Real.cardanoRoot p q := by
    simp only [x, Δ, quarticProxDelta_eq_depressedCubicRadicand, Real.cardanoRoot_def]
    ring
  have hp_pos : 0 < p := quarticProxP_pos hα hdisc
  have hcubic : Real.depressedCubic p q (Real.cardanoRoot p q) = 0 :=
    (Real.depressedCubic_eq_zero_iff_eq_cardanoRoot hp_pos.le q _).2 rfl
  have hderiv : 4 * α * x ^ 3 + 3 * β * x ^ 2 + 2 * γ * x + δ = y - x := by
    have hshift := quarticDeriv_shift_eq_depressedCubic hα.ne' β (γ + 1 / 2) δ y
      (Real.cardanoRoot p q)
    rw [← quarticProxP_eq_fenchelP, ← quarticProxQ_eq_fenchelQ] at hshift
    rw [← hx_cardano, hcubic, mul_zero] at hshift
    linarith
  have hsub := mem_subdifferential_quarticEReal_of_deriv_eq hα hdisc δ ε x (y - x) hderiv
  have hres : x ∈ TauCeti.moreauYosidaResolvent (quarticEReal α β γ δ ε) 1 y := by
    refine (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
      (isProper_quarticEReal α β γ δ ε) (convex_epigraph_quarticEReal hα hdisc δ ε)
      zero_lt_one).2 ?_
    simpa using hsub
  have heq := (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    (isProper_quarticEReal α β γ δ ε) (convex_epigraph_quarticEReal hα hdisc δ ε)
    (lowerSemicontinuous_quarticEReal α β γ δ ε) zero_lt_one).2 hres
  exact heq.symm

end ProximalMapping

/-! ### Worked example: `h(x) = x ^ 4 + x ^ 3 + x ^ 2 + x + 1` (`ex:geoquart`) -/

section GeoQuartExample

private lemma signedCbrt_div_eight (t : ℝ) :
    Real.signedCbrt (t / 8) = (1 / 2) * Real.signedCbrt t := by
  have hmul : t / 8 = (1 / 2) ^ 3 * t := by ring
  rw [hmul, Real.signedCbrt_mul, Real.signedCbrt_cube]

/-- Convexity of `x ↦ x ^ 4 + x ^ 3 + x ^ 2 + x + 1`. -/
theorem convexOn_unitQuartic : ConvexOn ℝ Set.univ (quartic 1 1 1 1 1) :=
  convexOn_quartic_of_pos (by norm_num) (by norm_num) 1 1

/-- Explicit Fenchel conjugate of `x ↦ x ^ 4 + x ^ 3 + x ^ 2 + x + 1` (repaired formula with
`(5 / 12) ^ 3`). -/
theorem fenchelConjugate_unitQuarticEReal (y : ℝ) :
    let x := -(1 / 4) +
      (1 / 2) * Real.signedCbrt (y - 5 / 8 + √((y - 5 / 8) ^ 2 + (5 / 12) ^ 3)) +
      (1 / 2) * Real.signedCbrt (y - 5 / 8 - √((y - 5 / 8) ^ 2 + (5 / 12) ^ 3))
    TauCeti.fenchelConjugate (innerₗ ℝ) (quarticEReal 1 1 1 1 1) y =
      ((y * x - quartic 1 1 1 1 1 x : ℝ) : EReal) := by
  have hgen := fenchelConjugate_quarticEReal (α := 1) (by norm_num) (β := 1) (γ := 1)
    (by norm_num) 1 1 y
  have hp : quarticFenchelP 1 1 1 = 5 / 16 := by simp [quarticFenchelP_def]; norm_num
  have hq : quarticFenchelQ 1 1 1 1 y = -(y - 5 / 8) / 4 := by
    simp [quarticFenchelQ_def]; ring
  have hΔ : quarticFenchelDelta (quarticFenchelP 1 1 1) (quarticFenchelQ 1 1 1 1 y) =
      ((y - 5 / 8) ^ 2 + (5 / 12) ^ 3) / 64 := by
    rw [quarticFenchelDelta_def, hp, hq]
    ring
  have hsqrt : √(quarticFenchelDelta (quarticFenchelP 1 1 1) (quarticFenchelQ 1 1 1 1 y)) =
      √((y - 5 / 8) ^ 2 + (5 / 12) ^ 3) / 8 := by
    rw [hΔ, Real.sqrt_div (by positivity), show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hplus : -(quarticFenchelQ 1 1 1 1 y) / 2 +
      √(quarticFenchelDelta (quarticFenchelP 1 1 1) (quarticFenchelQ 1 1 1 1 y)) =
      (y - 5 / 8 + √((y - 5 / 8) ^ 2 + (5 / 12) ^ 3)) / 8 := by
    rw [hsqrt, hq]
    ring
  have hminus : -(quarticFenchelQ 1 1 1 1 y) / 2 -
      √(quarticFenchelDelta (quarticFenchelP 1 1 1) (quarticFenchelQ 1 1 1 1 y)) =
      (y - 5 / 8 - √((y - 5 / 8) ^ 2 + (5 / 12) ^ 3)) / 8 := by
    rw [hsqrt, hq]
    ring
  dsimp only at hgen ⊢
  rw [hplus, hminus, signedCbrt_div_eight, signedCbrt_div_eight,
    show -(1 : ℝ) / (4 * 1) = -(1 / 4) by norm_num] at hgen
  exact hgen

/-- Counterexample refuting the printed `(5 / 4) ^ 3` constant in the Fenchel conjugate of
`x ↦ x ^ 4 + x ^ 3 + x ^ 2 + x + 1`: at `y = 13 / 8`, evaluating `y * x - h(x)` at the printed
expression yields a value strictly smaller than the true Fenchel conjugate. -/
theorem unitQuarticFenchelPrinted_counterexample :
    let x_printed := -(1 / 4) +
      (1 / 2) * Real.signedCbrt (1 + √(1 + (5 / 4) ^ 3)) +
      (1 / 2) * Real.signedCbrt (1 - √(1 + (5 / 4) ^ 3))
    (((13 / 8) * x_printed - quartic 1 1 1 1 1 x_printed : ℝ) : EReal) <
      TauCeti.fenchelConjugate (innerₗ ℝ) (quarticEReal 1 1 1 1 1) (13 / 8) := by
  intro x_printed
  set x_true := -(1 / 4) +
    (1 / 2) * Real.signedCbrt ((13 / 8) - 5 / 8 + √(((13 / 8) - 5 / 8) ^ 2 + (5 / 12) ^ 3)) +
    (1 / 2) * Real.signedCbrt ((13 / 8) - 5 / 8 - √(((13 / 8) - 5 / 8) ^ 2 + (5 / 12) ^ 3))
  have hconj : TauCeti.fenchelConjugate (innerₗ ℝ) (quarticEReal 1 1 1 1 1) (13 / 8) =
      (((13 / 8) * x_true - quartic 1 1 1 1 1 x_true : ℝ) : EReal) :=
    fenchelConjugate_unitQuarticEReal (13 / 8)
  set z_true := x_true + 1 / 4
  have hz_true_cardano : z_true = Real.cardanoRoot (5 / 16) (-1 / 4) := by
    have h1 : ((13 : ℝ) / 8) - 5 / 8 = 1 := by norm_num
    have h2 : (1 + √((1 : ℝ) ^ 2 + (5 / 12) ^ 3)) / 8 =
        -((-1 : ℝ) / 4) / 2 + √(Real.depressedCubicRadicand (5 / 16) (-1 / 4)) := by
      rw [Real.depressedCubicRadicand_def]
      have hrad : ((-1 : ℝ) / 4) ^ 2 / 4 + (5 / 16 : ℝ) ^ 3 / 27 =
          (1 ^ 2 + (5 / 12) ^ 3) / 64 := by norm_num
      rw [hrad, Real.sqrt_div (by positivity), show (64 : ℝ) = 8 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      ring
    have h3 : (1 - √((1 : ℝ) ^ 2 + (5 / 12) ^ 3)) / 8 =
        -((-1 : ℝ) / 4) / 2 - √(Real.depressedCubicRadicand (5 / 16) (-1 / 4)) := by
      rw [Real.depressedCubicRadicand_def]
      have hrad : ((-1 : ℝ) / 4) ^ 2 / 4 + (5 / 16 : ℝ) ^ 3 / 27 =
          (1 ^ 2 + (5 / 12) ^ 3) / 64 := by norm_num
      rw [hrad, Real.sqrt_div (by positivity), show (64 : ℝ) = 8 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      ring
    rw [Real.cardanoRoot_def, ← h2, ← h3, signedCbrt_div_eight, signedCbrt_div_eight]
    simp only [z_true, x_true, h1]
    ring
  have hcubic_true : z_true ^ 3 + (5 / 16) * z_true - 1 / 4 = 0 := by
    have hr := (Real.depressedCubic_eq_zero_iff_eq_cardanoRoot (by norm_num : (0 : ℝ) ≤ 5 / 16)
      (-1 / 4) z_true).2 hz_true_cardano
    rw [Real.depressedCubic_def] at hr
    linarith
  have hderiv_true : 4 * 1 * x_true ^ 3 + 3 * 1 * x_true ^ 2 + 2 * 1 * x_true + 1 = 13 / 8 := by
    have hx_sub : x_true = z_true - 1 / 4 := by simp only [z_true]; ring
    rw [hx_sub]
    linarith [show 4 * 1 * (z_true - 1 / 4) ^ 3 + 3 * 1 * (z_true - 1 / 4) ^ 2 +
        2 * 1 * (z_true - 1 / 4) + 1 - 13 / 8 =
        4 * (z_true ^ 3 + (5 / 16) * z_true - 1 / 4) by ring]
  set u := (1 / 2) * Real.signedCbrt (1 + √(1 + (5 / 4) ^ 3))
  set v := (1 / 2) * Real.signedCbrt (1 - √(1 + (5 / 4) ^ 3))
  have hu3 : u ^ 3 = (1 + √(1 + (5 / 4) ^ 3)) / 8 := by
    simp only [u, mul_pow, Real.signedCbrt_pow_three]
    ring
  have hv3 : v ^ 3 = (1 - √(1 + (5 / 4) ^ 3)) / 8 := by
    simp only [v, mul_pow, Real.signedCbrt_pow_three]
    ring
  have huv3 : (u * v) ^ 3 = (-5 / 16) ^ 3 := by
    calc (u * v) ^ 3 = u ^ 3 * v ^ 3 := by ring
      _ = ((1 + √(1 + (5 / 4) ^ 3)) / 8) * ((1 - √(1 + (5 / 4) ^ 3)) / 8) := by rw [hu3, hv3]
      _ = (1 - (√(1 + (5 / 4) ^ 3)) ^ 2) / 64 := by ring
      _ = (1 - (1 + (5 / 4) ^ 3)) / 64 := by rw [Real.sq_sqrt (by positivity)]
      _ = (-5 / 16) ^ 3 := by norm_num
  have huv : u * v = -5 / 16 := by
    have hinj := congrArg Real.signedCbrt huv3
    simpa [Real.signedCbrt_cube] using hinj
  have hcubic_printed : (x_printed + 1 / 4) ^ 3 + (15 / 16) * (x_printed + 1 / 4) - 1 / 4 = 0 := by
    have hsum : x_printed + 1 / 4 = u + v := by simp only [x_printed, u, v]; ring
    rw [hsum]
    have hcube : (u + v) ^ 3 = u ^ 3 + v ^ 3 + 3 * (u * v) * (u + v) := by ring
    rw [hcube, hu3, hv3, huv]
    ring
  have hx_ne : x_printed ≠ x_true := by
    intro heq
    have hz_eq : x_printed + 1 / 4 = z_true := by simp only [z_true, heq]
    rw [hz_eq] at hcubic_printed
    have hz0 : z_true = 0 := by linarith
    rw [hz0] at hcubic_true
    norm_num at hcubic_true
  have hid := quartic_sub_tangent_identity 1 1 1 1 1 x_true x_printed
  rw [hderiv_true] at hid
  have hpos : 0 < ((13 / 8) * x_true - quartic 1 1 1 1 1 x_true) -
      ((13 / 8) * x_printed - quartic 1 1 1 1 1 x_printed) := by
    have h1 : 0 < (x_printed - x_true) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hx_ne)
    have h2 : 0 < 2 * (2 * 1 * (x_printed - x_true) + 4 * 1 * x_true + 1) ^ 2 +
        (4 * 1 * x_true + 1) ^ 2 + (8 * 1 * 1 - 3 * 1 ^ 2) := by
      have hsq : 0 ≤ 2 * (2 * 1 * (x_printed - x_true) + 4 * 1 * x_true + 1) ^ 2 +
          (4 * 1 * x_true + 1) ^ 2 := by positivity
      linarith
    have hmul : 0 < 8 * 1 * (quartic 1 1 1 1 1 x_printed - quartic 1 1 1 1 1 x_true -
        13 / 8 * (x_printed - x_true)) := by
      rw [hid]
      exact mul_pos h1 h2
    linarith
  rw [hconj, EReal.coe_lt_coe_iff]
  linarith

/-- Explicit proximal mapping of `x ↦ x ^ 4 + x ^ 3 + x ^ 2 + x + 1` at step size `1`. -/
theorem proximalMap_unitQuarticEReal_one (y : ℝ) :
    TauCeti.proximalMap (quarticEReal 1 1 1 1 1) 1 y =
      -(1 / 4) +
        (1 / 2) * Real.signedCbrt (y - 3 / 8 + √((y - 3 / 8) ^ 2 + (3 / 4) ^ 3)) +
        (1 / 2) * Real.signedCbrt (y - 3 / 8 - √((y - 3 / 8) ^ 2 + (3 / 4) ^ 3)) := by
  have hgen := proximalMap_quarticEReal_one (α := 1) (by norm_num) (β := 1) (γ := 1)
    (by norm_num) 1 1 y
  have hp : quarticProxP 1 1 1 = 9 / 16 := by simp [quarticProxP_def]; norm_num
  have hq : quarticProxQ 1 1 1 1 y = -(y - 3 / 8) / 4 := by
    simp [quarticProxQ_def]; ring
  have hΔ : quarticProxDelta (quarticProxP 1 1 1) (quarticProxQ 1 1 1 1 y) =
      ((y - 3 / 8) ^ 2 + (3 / 4) ^ 3) / 64 := by
    rw [quarticProxDelta_def, hp, hq]
    ring
  have hsqrt : √(quarticProxDelta (quarticProxP 1 1 1) (quarticProxQ 1 1 1 1 y)) =
      √((y - 3 / 8) ^ 2 + (3 / 4) ^ 3) / 8 := by
    rw [hΔ, Real.sqrt_div (by positivity), show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hplus : -(quarticProxQ 1 1 1 1 y) / 2 +
      √(quarticProxDelta (quarticProxP 1 1 1) (quarticProxQ 1 1 1 1 y)) =
      (y - 3 / 8 + √((y - 3 / 8) ^ 2 + (3 / 4) ^ 3)) / 8 := by
    rw [hsqrt, hq]
    ring
  have hminus : -(quarticProxQ 1 1 1 1 y) / 2 -
      √(quarticProxDelta (quarticProxP 1 1 1) (quarticProxQ 1 1 1 1 y)) =
      (y - 3 / 8 - √((y - 3 / 8) ^ 2 + (3 / 4) ^ 3)) / 8 := by
    rw [hsqrt, hq]
    ring
  dsimp only at hgen
  rw [hplus, hminus, signedCbrt_div_eight, signedCbrt_div_eight,
    show -(1 : ℝ) / (4 * 1) = -(1 / 4) by norm_num] at hgen
  exact hgen

end GeoQuartExample

/-! ### Worked example: `h(x) = α * x ^ 4` (`α > 0`, `e:alpha4*` and `e:221215a`) -/

section MonomialQuarticExample

/-- Convexity of the monomial quartic `x ↦ α * x ^ 4` for `0 < α`. -/
theorem convexOn_quarticMonomial {α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ Set.univ (quartic α 0 0 0 0) :=
  convexOn_quartic_of_pos hα (by norm_num) 0 0

private lemma quarticMonomial_cardano_simpl {α : ℝ} (hα : 0 < α) (y : ℝ) :
    let p := quarticFenchelP α 0 0
    let q := quarticFenchelQ α 0 0 0 y
    let Δ := quarticFenchelDelta p q;
    -0 / (4 * α) + Real.signedCbrt (-q / 2 + √Δ) + Real.signedCbrt (-q / 2 - √Δ) =
      Real.signedCbrt (y / (4 * α)) := by
  intro p q Δ
  have hp : p = 0 := by simp [p, quarticFenchelP_def]
  have hq : q = -y / (4 * α) := by
    simp only [q, quarticFenchelQ_def]
    field_simp [hα.ne']
    ring
  have hΔ : Δ = (y / (8 * α)) ^ 2 := by
    rw [show Δ = (p / 3) ^ 3 + (q / 2) ^ 2 from rfl, hp, hq]
    ring
  have hsqrt : √Δ = |y| / (8 * α) := by
    rw [hΔ, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 8 * α)]
  have hq2 : -q / 2 = y / (8 * α) := by
    rw [hq]
    ring
  rw [show (-0 : ℝ) / (4 * α) = 0 by ring, zero_add, hq2, hsqrt]
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy, show y / (8 * α) + y / (8 * α) = y / (4 * α) by ring,
      show y / (8 * α) - y / (8 * α) = 0 by ring, Real.signedCbrt_zero, add_zero]
  · rw [abs_of_neg hy, show y / (8 * α) + (-y) / (8 * α) = 0 by ring,
      show y / (8 * α) - (-y) / (8 * α) = y / (4 * α) by ring, Real.signedCbrt_zero, zero_add]

private lemma quarticMonomial_conjugate_value {α : ℝ} (hα : 0 < α) (y : ℝ) :
    y * Real.signedCbrt (y / (4 * α)) - quartic α 0 0 0 0 (Real.signedCbrt (y / (4 * α))) =
      3 / (4 * (4 * α) ^ ((1 : ℝ) / 3)) * |y| ^ ((4 : ℝ) / 3) := by
  set u : ℝ := (4 * α) ^ ((1 : ℝ) / 3)
  set r : ℝ := |y| ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hu3 : u ^ 3 = 4 * α := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hr3 : r ^ 3 = |y| := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_mul (abs_nonneg y)]
    norm_num
  have hr4 : r ^ 4 = |y| ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast r 4, ← Real.rpow_mul (abs_nonneg y)]
    norm_num
  have hx_abs : Real.signedCbrt (|y| / (4 * α)) = r / u := by
    rw [Real.signedCbrt_of_nonneg (div_nonneg (abs_nonneg y) (by positivity)),
      Real.div_rpow (abs_nonneg y) (by positivity)]
  have hmain : |y| * (r / u) - α * (r / u) ^ 4 = 3 / (4 * u) * r ^ 4 := by
    have hu4 : u ^ 4 = 4 * α * u := by
      calc u ^ 4 = u ^ 3 * u := by ring
        _ = 4 * α * u := by rw [hu3]
    rw [← hr3, div_pow, hu4]
    field_simp [hα.ne', hu_pos.ne']
    ring
  simp only [quartic_apply, zero_mul, add_zero]
  rcases le_or_gt 0 y with hy | hy
  · have hx : Real.signedCbrt (y / (4 * α)) = r / u := by
      rw [← abs_of_nonneg hy]
      exact hx_abs
    rw [abs_of_nonneg hy] at hmain
    rw [hx, ← hr4]
    exact hmain
  · have hx : Real.signedCbrt (y / (4 * α)) = -(r / u) := by
      have hneg : y / (4 * α) = -(|y| / (4 * α)) := by rw [abs_of_neg hy]; ring
      rw [hneg, Real.signedCbrt_neg, hx_abs]
    rw [hx, show (-(r / u)) ^ 4 = (r / u) ^ 4 by ring, show y * -(r / u) = (-y) * (r / u) by ring,
      ← abs_of_neg hy, ← hr4]
    exact hmain

/-- Under the real odd-root power `Real.signedCbrt y = y ^ (1 / 3)`, `(y ^ (1 / 3)) ^ 4` equals
`|y| ^ (4 / 3)` for every `y : ℝ` (`\label{e:alpha4*}`, `230220.tex:1488,1522–1528`). -/
theorem signedCbrt_pow_four_eq_abs_rpow (y : ℝ) :
    Real.signedCbrt y ^ 4 = |y| ^ ((4 : ℝ) / 3) := by
  rcases le_or_gt 0 y with hy | hy
  · rw [Real.signedCbrt_of_nonneg hy, abs_of_nonneg hy,
      ← Real.rpow_natCast _ 4, ← Real.rpow_mul hy]
    norm_num
  · have hneg : 0 ≤ -y := by linarith
    rw [Real.signedCbrt_of_neg hy, abs_of_neg hy,
      show (-((-y) ^ ((1 : ℝ) / 3))) ^ 4 = ((-y) ^ ((1 : ℝ) / 3)) ^ 4 by ring,
      ← Real.rpow_natCast _ 4, ← Real.rpow_mul hneg]
    norm_num

/-- **Fenchel conjugate of `x ↦ α * x ^ 4`**: for `0 < α` and any `y : ℝ`,
`(α * · ^ 4)⋆(y) = 3 / (4 * (4 * α) ^ (1 / 3)) * |y| ^ (4 / 3)` (equivalently with
`(Real.signedCbrt y) ^ 4`). -/
theorem fenchelConjugate_quarticMonomialEReal {α : ℝ} (hα : 0 < α) (y : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (quarticEReal α 0 0 0 0) y =
      ((3 / (4 * (4 * α) ^ ((1 : ℝ) / 3)) * |y| ^ ((4 : ℝ) / 3) : ℝ) : EReal) := by
  have hgen := fenchelConjugate_quarticEReal hα (β := 0) (γ := 0) (by norm_num) 0 0 y
  dsimp only at hgen
  rw [quarticMonomial_cardano_simpl hα y, quarticMonomial_conjugate_value hα y] at hgen
  exact hgen

/-- Explicit proximal mapping of `x ↦ α * x ^ 4` (`0 < α`) at step size `1`. -/
theorem proximalMap_quarticMonomialEReal_one {α : ℝ} (hα : 0 < α) (y : ℝ) :
    TauCeti.proximalMap (quarticEReal α 0 0 0 0) 1 y =
      (1 / 2) * Real.signedCbrt (y / α + √((1 + 27 * α * y ^ 2) / (27 * α ^ 3))) +
        (1 / 2) * Real.signedCbrt (y / α - √((1 + 27 * α * y ^ 2) / (27 * α ^ 3))) := by
  have hgen := proximalMap_quarticEReal_one hα (β := 0) (γ := 0) (by norm_num) 0 0 y
  have hp : quarticProxP α 0 0 = 1 / (4 * α) := by
    simp only [quarticProxP_def]
    field_simp [hα.ne']
    ring
  have hq : quarticProxQ α 0 0 0 y = -y / (4 * α) := by
    simp only [quarticProxQ_def]
    field_simp [hα.ne']
    ring
  have hΔ : quarticProxDelta (quarticProxP α 0 0) (quarticProxQ α 0 0 0 y) =
      (1 + 27 * α * y ^ 2) / (27 * α ^ 3) / 64 := by
    rw [quarticProxDelta_def, hp, hq]
    field_simp [hα.ne']
    ring
  have hsqrt : √(quarticProxDelta (quarticProxP α 0 0) (quarticProxQ α 0 0 0 y)) =
      √((1 + 27 * α * y ^ 2) / (27 * α ^ 3)) / 8 := by
    rw [hΔ, Real.sqrt_div (by positivity), show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hplus : -(quarticProxQ α 0 0 0 y) / 2 +
      √(quarticProxDelta (quarticProxP α 0 0) (quarticProxQ α 0 0 0 y)) =
      (y / α + √((1 + 27 * α * y ^ 2) / (27 * α ^ 3))) / 8 := by
    rw [hsqrt, hq]
    ring
  have hminus : -(quarticProxQ α 0 0 0 y) / 2 -
      √(quarticProxDelta (quarticProxP α 0 0) (quarticProxQ α 0 0 0 y)) =
      (y / α - √((1 + 27 * α * y ^ 2) / (27 * α ^ 3))) / 8 := by
    rw [hsqrt, hq]
    ring
  dsimp only at hgen
  rw [hplus, hminus, signedCbrt_div_eight, signedCbrt_div_eight] at hgen
  simpa [zero_div, neg_zero, zero_add] using hgen

end MonomialQuarticExample

end Papers.arxiv_2302_10731

end
